// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Paying a `DRGBLND1` ingress relay through a `PayChannel`.
//!
//! A relay is paid exactly like an inference worker is paid by a channel, and needs no operator
//! bond: `SETTLE_PAY_CHANNEL` pays whatever payee the channel names, so a relay is the payee of the
//! channels its clients open to it and settles them with
//! [`crate::paychannel::submit_channel_settlement`].
//!
//! - **Pay session.** The `32 B` pay session a client puts in its hello is the account address of
//!   a `PayChannel` that pays the ingress relay ([`blind_stream_config`]). Only the ingress relay
//!   reads it; the egress relay and the worker never see it. The ingress already sees the client's
//!   network address, so it learns which channel pays for the streams it carries from that
//!   address, and still never learns the worker.
//! - **Registration and vouchers.** The relay registers a channel after reading its `UserVault`
//!   and `PayChannel` accounts from the chain ([`PayChannelRegistry::register`], refusing a
//!   `unit_price` below the relay's floor) and admits the client's cold Merkle PayWord vouchers
//!   (`DVCH0002`), persisting each before acknowledging it ([`RelayPayDesk`]: the same
//!   `POST /v1/channel/register`, `POST /v1/channel/voucher` and `GET /v1/channel/backlog` a
//!   worker serves).
//! - **Metering.** [`channel_meter`] admits a stream only when its pay session names a registered,
//!   open channel priced at or above the floor. Every `bytes_per_tick` bytes the relay forwards for
//!   the stream, in either direction, are billed one tick of the channel's price before they are
//!   forwarded, and only while the vouchers admitted since registration pay for every tick billed:
//!   a channel is prepaid, never extended credit. Streams on one channel share its prepaid ticks,
//!   and each bill is journaled before the bytes it buys move.
//! - **Settlement.** [`spawn_settlement_watcher`] settles the highest persisted voucher of each
//!   channel whose owner started the close clock or whose unsettled payout reached a threshold.

use std::io::BufReader;
use std::net::{TcpListener, TcpStream};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::thread::{self, JoinHandle};
use std::time::Duration;

use dregg_onion::blind_stream::{
    BlindByteMeter, BlindMeterFactory, BlindStreamConfig, BLIND_DEFAULT_PAD_TO,
};
use dregg_onion::relay_pay::PaySessionId;
use dreggference_sdk::pay_channel::pay_channel_pda;
use solana_address::Address;
use solana_keypair::Keypair;

use crate::chain::{ChainClient, RpcChainClient};
use crate::channel::hex_decode_fixed;
use crate::http_node::{
    read_http_request_keepalive, write_http_response, ChannelRegisterRequest, ChannelVoucherRequest,
};
use crate::paychannel::{decode_hex_vec, settle_due_channels, PayChannelRegistry};

/// Fewest bytes one tick may buy: every tick billed rewrites the channel journal.
pub const MIN_RELAY_BYTES_PER_TICK: u64 = 64 * 1024;
/// Connections the pay desk serves at once.
pub const RELAY_PAY_DESK_MAX_CONNECTIONS: usize = 64;
/// How long the pay desk waits for one request.
const RELAY_PAY_DESK_READ_TIMEOUT: Duration = Duration::from_secs(10);

/// What a paid ingress relay charges.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RelayTickTerms {
    /// Lowest `unit_price` (per tick, in the vault's asset) of a channel the relay serves.
    pub min_tick_price: u64,
    /// Forwarded bytes one tick buys.
    pub bytes_per_tick: u64,
}

impl RelayTickTerms {
    /// `min_tick_price >= 1` and `bytes_per_tick >= `[`MIN_RELAY_BYTES_PER_TICK`].
    pub fn new(min_tick_price: u64, bytes_per_tick: u64) -> Result<Self, String> {
        if min_tick_price == 0 {
            return Err("a paid relay needs a tick price of at least 1".into());
        }
        if bytes_per_tick < MIN_RELAY_BYTES_PER_TICK {
            return Err(format!("bytes per tick {bytes_per_tick} is below {MIN_RELAY_BYTES_PER_TICK}"));
        }
        Ok(Self { min_tick_price, bytes_per_tick })
    }
}

/// The stream parameters a client sends: padded to [`BLIND_DEFAULT_PAD_TO`] and naming the
/// `PayChannel` account that pays the ingress relay, or no pay session for an unmetered ingress.
pub fn blind_stream_config(pay_channel: Option<&Address>) -> Result<BlindStreamConfig, String> {
    let pay_session = match pay_channel {
        None => [0u8; 32],
        Some(channel) if channel.to_bytes() == [0u8; 32] => {
            return Err("the all-zero address names no PayChannel".into())
        }
        Some(channel) => channel.to_bytes(),
    };
    Ok(BlindStreamConfig { pay_session, pad_to: BLIND_DEFAULT_PAD_TO, ..BlindStreamConfig::default() })
}

/// Meter for one stream on one channel: it bills a tick before the bytes the tick buys move.
struct ChannelByteMeter {
    registry: Arc<Mutex<PayChannelRegistry>>,
    channel: [u8; 32],
    bytes_per_tick: u64,
    carried: u64,
    billed_bytes: u64,
}

impl ChannelByteMeter {
    /// Bill one more tick to the channel and journal the bill, if its vouchers pay for it.
    fn bill_tick(&self) -> bool {
        let mut registry = self.registry.lock().unwrap_or_else(|e| e.into_inner());
        let Some(entry) = registry.entry_by_channel_mut(&self.channel) else { return false };
        if entry.serving_refusal().is_some() {
            return false;
        }
        let before = entry.answered_fee;
        let Ok(billed) = entry.billable(entry.unit_price()) else { return false };
        entry.answered_fee = billed;
        if registry.persist_bill(&self.channel).is_err() {
            if let Some(entry) = registry.entry_by_channel_mut(&self.channel) {
                entry.answered_fee = before;
            }
            return false;
        }
        true
    }
}

impl BlindByteMeter for ChannelByteMeter {
    fn admit(&mut self, wire_bytes: usize) -> bool {
        self.carried = self.carried.saturating_add(wire_bytes as u64);
        while self.carried > self.billed_bytes {
            if !self.bill_tick() {
                return false;
            }
            self.billed_bytes = self.billed_bytes.saturating_add(self.bytes_per_tick);
        }
        true
    }
}

/// Meter an ingress relay's streams against the channels of `registry` under `terms`: a stream
/// whose pay session is not the address of a registered channel that is open and priced at or
/// above `terms.min_tick_price` is refused at its hello (`BLIND_STATUS_UNPAID`), and a stream
/// stops when the channel's admitted vouchers no longer pay for the next `bytes_per_tick` bytes.
pub fn channel_meter(registry: Arc<Mutex<PayChannelRegistry>>, terms: RelayTickTerms) -> BlindMeterFactory {
    Arc::new(move |session: &PaySessionId| {
        if *session == [0u8; 32] {
            return None;
        }
        let mut reg = registry.lock().unwrap_or_else(|e| e.into_inner());
        let entry = reg.entry_by_channel_mut(session)?;
        if entry.serving_refusal().is_some() || entry.unit_price() < terms.min_tick_price {
            return None;
        }
        drop(reg);
        Some(Box::new(ChannelByteMeter {
            registry: Arc::clone(&registry),
            channel: *session,
            bytes_per_tick: terms.bytes_per_tick,
            carried: 0,
            billed_bytes: 0,
        }) as Box<dyn BlindByteMeter>)
    })
}

/// Where a paid relay's clients register their channels and send their vouchers.
pub struct RelayPayDesk<C> {
    pub registry: Arc<Mutex<PayChannelRegistry>>,
    /// Reads the `UserVault` and `PayChannel` accounts of a channel being registered.
    pub chain: C,
    pub program: Address,
    /// The relay's settlement address: every channel it serves must name it as payee.
    pub payee: Address,
    pub min_tick_price: u64,
}

fn json_error(msg: impl std::fmt::Display) -> Vec<u8> {
    serde_json::to_vec(&serde_json::json!({ "error": msg.to_string() })).unwrap_or_default()
}

impl<C: ChainClient> RelayPayDesk<C> {
    /// Answer one request: `(status line, JSON body)`.
    pub fn handle(&self, method: &str, path: &str, body: &[u8]) -> (&'static str, Vec<u8>) {
        match (method, path) {
            ("POST", "/v1/channel/register") => self.register(body),
            ("POST", "/v1/channel/voucher") => self.voucher(body),
            ("GET", "/v1/channel/backlog") => {
                let backlog = self.registry.lock().unwrap_or_else(|e| e.into_inner()).backlog();
                ("200 OK", serde_json::to_vec(&backlog).unwrap_or_default())
            }
            _ => ("404 Not Found", json_error("unknown pay desk route")),
        }
    }

    fn register(&self, body: &[u8]) -> (&'static str, Vec<u8>) {
        let req: ChannelRegisterRequest = match serde_json::from_slice(body) {
            Ok(r) => r,
            Err(e) => return ("400 Bad Request", json_error(e)),
        };
        let (vault, channel_id) =
            match (hex_decode_fixed::<32>(&req.vault_hex), hex_decode_fixed::<32>(&req.channel_id_hex)) {
                (Ok(v), Ok(c)) => (Address::new_from_array(v), c),
                (Err(e), _) | (_, Err(e)) => return ("400 Bad Request", json_error(e)),
            };
        let channel = pay_channel_pda(&self.program, &vault, &channel_id).0;
        let read = |address: &Address, what: &str| match self.chain.get_account_info(address) {
            Ok(Some(info)) => Ok(info),
            Ok(None) => Err(("404 Not Found", json_error(format!("{what} {address} missing on chain")))),
            Err(e) => Err(("502 Bad Gateway", json_error(e))),
        };
        let vault_info = match read(&vault, "UserVault") {
            Ok(info) => info,
            Err(reply) => return reply,
        };
        let channel_info = match read(&channel, "PayChannel") {
            Ok(info) => info,
            Err(reply) => return reply,
        };
        let reply = self.registry.lock().unwrap_or_else(|e| e.into_inner()).register(
            &self.program,
            &self.payee,
            &vault,
            &vault_info,
            &channel,
            &channel_info,
            self.min_tick_price,
        );
        match reply {
            Ok(resp) => ("200 OK", serde_json::to_vec(&resp).unwrap_or_default()),
            Err(msg) if msg.contains("already registered") => ("409 Conflict", json_error(msg)),
            Err(msg) if msg.contains("close") || msg.contains("exhausted") => ("410 Gone", json_error(msg)),
            Err(msg) => ("400 Bad Request", json_error(msg)),
        }
    }

    fn voucher(&self, body: &[u8]) -> (&'static str, Vec<u8>) {
        let req: ChannelVoucherRequest = match serde_json::from_slice(body) {
            Ok(r) => r,
            Err(e) => return ("400 Bad Request", json_error(e)),
        };
        let wire = match decode_hex_vec(&req.voucher_hex) {
            Ok(w) => w,
            Err(e) => return ("400 Bad Request", json_error(e)),
        };
        match self.registry.lock().unwrap_or_else(|e| e.into_inner()).admit_voucher_wire(&wire) {
            Ok(ack) => ("200 OK", serde_json::to_vec(&ack).unwrap_or_default()),
            Err(msg) if msg.contains("unknown") => ("404 Not Found", json_error(msg)),
            Err(msg) => ("400 Bad Request", json_error(msg)),
        }
    }

    fn serve_connection(&self, stream: TcpStream) {
        let _ = stream.set_read_timeout(Some(RELAY_PAY_DESK_READ_TIMEOUT));
        let _ = stream.set_write_timeout(Some(RELAY_PAY_DESK_READ_TIMEOUT));
        let Ok(mut writer) = stream.try_clone() else { return };
        let mut reader = BufReader::new(stream);
        while let Ok(Some(req)) = read_http_request_keepalive(&mut reader) {
            let path = req.path.split('?').next().unwrap_or("");
            let (status, body) = self.handle(&req.method, path, &req.body);
            if write_http_response(&mut writer, status, "application/json", &body, req.keep_alive).is_err()
                || !req.keep_alive
            {
                break;
            }
        }
    }
}

impl<C: ChainClient + Send + Sync + 'static> RelayPayDesk<C> {
    /// Serve the desk on `listener`, one thread per connection, at most
    /// [`RELAY_PAY_DESK_MAX_CONNECTIONS`] at once (further connections are closed unanswered).
    pub fn spawn(self, listener: TcpListener) -> JoinHandle<()> {
        let desk = Arc::new(self);
        let active = Arc::new(AtomicUsize::new(0));
        thread::spawn(move || {
            for stream in listener.incoming() {
                let Ok(stream) = stream else { continue };
                if active.fetch_add(1, Ordering::AcqRel) >= RELAY_PAY_DESK_MAX_CONNECTIONS {
                    active.fetch_sub(1, Ordering::AcqRel);
                    continue;
                }
                let (desk, active) = (Arc::clone(&desk), Arc::clone(&active));
                thread::spawn(move || {
                    desk.serve_connection(stream);
                    active.fetch_sub(1, Ordering::AcqRel);
                });
            }
        })
    }
}

/// Every `poll`, settle the channels of `registry` that are due ([`settle_due_channels`]) as
/// `payee`, which also pays the transaction fees.
pub fn spawn_settlement_watcher(
    registry: Arc<Mutex<PayChannelRegistry>>,
    rpc_url: String,
    program: Address,
    payee: Keypair,
    threshold: u64,
    poll: Duration,
) -> JoinHandle<()> {
    thread::spawn(move || loop {
        match RpcChainClient::new(&rpc_url) {
            Ok(mut rpc) => {
                let settled = settle_due_channels(&registry, &mut rpc, &program, &payee, threshold);
                if settled != 0 {
                    eprintln!("[blind-relay] settled {settled} PayChannel(s)");
                }
            }
            Err(e) => eprintln!("[blind-relay] PayChannel watcher RPC setup failed: {e}"),
        }
        thread::sleep(poll);
    })
}

#[cfg(test)]
mod tests {
    use std::collections::HashMap;
    use std::io::{Read, Write};
    use std::net::{SocketAddr, TcpListener, TcpStream};
    use std::path::Path;

    use dregg_onion::blind_stream::{
        BlindEgressRelay, BlindIngressRelay, BlindRelayHandle, BlindRelayPolicy, BlindRoute,
        BlindStreamClient, BlindStreamError, BLIND_CLIENT_HELLO_LEN, BLIND_FRAME_OVERHEAD,
        BLIND_INGRESS_REPLY_LEN, BLIND_LINK_OVERHEAD, BLIND_STATUS_UNPAID,
    };
    use dregg_onion::hornet::{generate_worker_keypair, WorkerPublicKey};
    use dreggference_sdk::pay_channel::user_vault_pda;
    use dreggference_wire::pay_channel::{channel_payer, PayChannel, UserVault};
    use dreggference_wire::tab_voucher::merkle::{
        MerklePaywordPayer, MerkleTabVoucher, MERKLE_VOUCHER_MAX_WIRE_BYTES,
    };
    use solana_instruction::Instruction;

    use super::*;
    use crate::chain::{AccountInfoSummary, ChainError, ProgramAccount, TxReceipt};
    use crate::channel::hex_encode;
    use crate::paychannel::ChannelVoucherResponse;

    /// Chain accounts by address; a pay desk only reads them.
    struct ChannelAccounts(HashMap<Address, AccountInfoSummary>);

    impl ChainClient for ChannelAccounts {
        fn get_slot(&self) -> Result<u64, ChainError> {
            Ok(0)
        }
        fn get_account_info(&self, address: &Address) -> Result<Option<AccountInfoSummary>, ChainError> {
            Ok(self.0.get(address).cloned())
        }
        fn get_account_data(&self, address: &Address) -> Result<Option<Vec<u8>>, ChainError> {
            Ok(self.0.get(address).map(|info| info.data.clone()))
        }
        fn get_account_owner(&self, address: &Address) -> Result<Option<Address>, ChainError> {
            Ok(self.0.get(address).map(|info| info.owner))
        }
        fn get_lamports(&self, address: &Address) -> Result<u64, ChainError> {
            Ok(self.0.get(address).map_or(0, |info| info.lamports))
        }
        fn get_program_accounts(&self, _: &Address, _: &[u8; 8]) -> Result<Vec<ProgramAccount>, ChainError> {
            unreachable!("a pay desk does not scan")
        }
        fn send_and_confirm(&mut self, _: &[Instruction], _: &dyn solana_signer::Signer, _: &[&dyn solana_signer::Signer]) -> Result<TxReceipt, ChainError> {
            unreachable!("a pay desk sends nothing")
        }
        fn request_airdrop(&mut self, _: &Address, _: u64) -> Result<String, ChainError> {
            unreachable!("a pay desk sends nothing")
        }
    }

    /// One open lamport `UserVault` with a 4-tick `PayChannel` to `payee` at `unit_price`.
    struct OpenChannel {
        vault: Address,
        channel_id: [u8; 32],
        channel: Address,
        payer: MerklePaywordPayer,
    }

    fn open_channel(
        chain: &mut ChannelAccounts,
        program: &Address,
        payee: &Address,
        unit_price: u64,
        seed: u8,
    ) -> OpenChannel {
        let owner = Address::new_from_array([seed; 32]);
        let (nonce, channel_id) = ([seed ^ 0x11; 32], [seed ^ 0x22; 32]);
        let (vault, vault_bump) = user_vault_pda(program, &owner, &nonce);
        let vault_state =
            UserVault::opened(owner.to_bytes(), nonce, [0u8; 32], 0, program.to_bytes(), 1_000_000, [vault_bump, 0])
                .unwrap();
        let mut vault_data = vec![0u8; UserVault::LEN];
        vault_state.pack(&mut vault_data).unwrap();
        let (channel, channel_bump) = pay_channel_pda(program, &vault, &channel_id);
        let (payer, seg_root) =
            channel_payer(program.as_array(), vault.as_array(), &channel_id, 0, 2, 4, [seed ^ 0x33; 32]).unwrap();
        let state = PayChannel {
            channel_id,
            payee: payee.to_bytes(),
            seg_root,
            release_commit: [1; 32],
            split_recipient: [0; 32],
            unit_price,
            close_requested_at: 0,
            cap_ticks: 4,
            settled_tick: 0,
            split_bps: 0,
            log2_len: 0,
            log2_chains: 2,
            close_requested: false,
            layer: channel_bump,
        };
        let mut channel_data = vec![0u8; PayChannel::LEN];
        state.pack(&mut channel_data).unwrap();
        let info = |data: Vec<u8>| AccountInfoSummary { owner: *program, lamports: 1_000_000, executable: false, data };
        chain.0.insert(vault, info(vault_data));
        chain.0.insert(channel, info(channel_data));
        OpenChannel { vault, channel_id, channel, payer }
    }

    /// The channel's next cold Merkle voucher, as the client sends it.
    fn next_voucher(payer: &mut MerklePaywordPayer) -> (MerkleTabVoucher, String) {
        let tick = payer.next_tick().unwrap();
        let voucher = MerkleTabVoucher::new(
            tick.frame.tab_id,
            payer.segment().seg_id,
            tick.frame.tick,
            tick.frame.preimage,
            tick.path(),
        )
        .unwrap();
        let mut wire = [0u8; MERKLE_VOUCHER_MAX_WIRE_BYTES];
        let len = voucher.write_wire_bytes(&mut wire);
        (voucher, hex_encode(&wire[..len]))
    }

    fn spawn_echo_worker() -> SocketAddr {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        thread::spawn(move || {
            for conn in listener.incoming() {
                let Ok(mut conn) = conn else { continue };
                thread::spawn(move || {
                    let mut buf = [0u8; 16 * 1024];
                    loop {
                        match conn.read(&mut buf) {
                            Ok(0) | Err(_) => break,
                            Ok(n) if conn.write_all(&buf[..n]).is_err() => break,
                            Ok(_) => {}
                        }
                    }
                });
            }
        });
        addr
    }

    struct Relays {
        ingress: BlindRelayHandle,
        egress: BlindRelayHandle,
        ingress_pk: WorkerPublicKey,
        egress_pk: WorkerPublicKey,
        worker: String,
    }

    fn spawn_relays(meter: Option<BlindMeterFactory>) -> Relays {
        let worker = spawn_echo_worker().to_string();
        let ingress_keypair = generate_worker_keypair();
        let ingress_pk = ingress_keypair.public.clone();
        let egress = BlindEgressRelay::new(generate_worker_keypair(), BlindRelayPolicy::only([worker.clone()]))
            .with_ingress(ingress_pk.clone());
        let egress_pk = egress.public_key().clone();
        let egress = egress.spawn(TcpListener::bind("127.0.0.1:0").unwrap()).unwrap();
        let mut ingress =
            BlindIngressRelay::new(ingress_keypair, BlindRelayPolicy::only([egress.local_addr().to_string()]));
        if let Some(meter) = meter {
            ingress = ingress.with_meter(meter);
        }
        let ingress = ingress.spawn(TcpListener::bind("127.0.0.1:0").unwrap()).unwrap();
        Relays { ingress, egress, ingress_pk, egress_pk, worker }
    }

    /// Send `msg` through the tunnel at `ingress_addr` and read the echo to its end.
    fn echo_once(relays: &Relays, ingress_addr: &str, cfg: &BlindStreamConfig, msg: &[u8]) -> Result<Vec<u8>, BlindStreamError> {
        let egress_addr = relays.egress.local_addr().to_string();
        let route = BlindRoute {
            ingress_addr,
            ingress_pk: &relays.ingress_pk,
            egress_addr: &egress_addr,
            egress_pk: &relays.egress_pk,
            worker_addr: &relays.worker,
        };
        let mut client = BlindStreamClient::connect(&route, cfg)?;
        client.send(msg)?;
        client.finish()?;
        let mut echoed = Vec::new();
        client.read_to_end(&mut echoed).map_err(BlindStreamError::Io)?;
        Ok(echoed)
    }

    const PRICE: u64 = 5;

    /// A paid ingress relay: its journaled registry, its pay desk on loopback, and one channel the
    /// desk has registered.
    struct PaidRelay {
        relays: Relays,
        registry: Arc<Mutex<PayChannelRegistry>>,
        desk: String,
        channel: OpenChannel,
    }

    fn post(url: &str, body: impl serde::Serialize) -> Result<ChannelVoucherResponse, u16> {
        match ureq::post(url).send_json(body) {
            Ok(resp) => Ok(resp.into_json().unwrap()),
            Err(ureq::Error::Status(code, _)) => Err(code),
            Err(e) => panic!("pay desk unreachable: {e}"),
        }
    }

    fn spawn_paid_relay(journal: &Path) -> PaidRelay {
        let program = Address::new_unique();
        let payee = Address::new_unique();
        let mut chain = ChannelAccounts(HashMap::new());
        let channel = open_channel(&mut chain, &program, &payee, PRICE, 0x41);
        let cheap = open_channel(&mut chain, &program, &payee, PRICE - 1, 0x51);
        let other_payee = open_channel(&mut chain, &program, &Address::new_unique(), PRICE, 0x61);
        let registry = Arc::new(Mutex::new(PayChannelRegistry::open(journal).unwrap()));
        let terms = RelayTickTerms::new(PRICE, MIN_RELAY_BYTES_PER_TICK).unwrap();
        let relays = spawn_relays(Some(channel_meter(Arc::clone(&registry), terms)));
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let desk = format!("http://{}", listener.local_addr().unwrap());
        RelayPayDesk { registry: Arc::clone(&registry), chain, program, payee, min_tick_price: PRICE }.spawn(listener);

        let register = |ch: &OpenChannel| {
            post(
                &format!("{desk}/v1/channel/register"),
                ChannelRegisterRequest { vault_hex: hex_encode(ch.vault.as_array()), channel_id_hex: hex_encode(&ch.channel_id) },
            )
        };
        // Below the relay's floor, or paying someone else: never served.
        assert_eq!(register(&cheap), Err(400));
        assert_eq!(register(&other_payee), Err(400));
        let ack = register(&channel).unwrap();
        assert_eq!((ack.highest_tick, ack.accrued_payout), (0, 0));
        PaidRelay { relays, registry, desk, channel }
    }

    impl PaidRelay {
        fn pay_next_tick(&mut self) -> (MerkleTabVoucher, ChannelVoucherResponse) {
            let (voucher, voucher_hex) = next_voucher(&mut self.channel.payer);
            let ack = post(&format!("{}/v1/channel/voucher", self.desk), ChannelVoucherRequest { voucher_hex }).unwrap();
            (voucher, ack)
        }

        fn echo(&self, cfg: &BlindStreamConfig, msg: &[u8]) -> Result<Vec<u8>, BlindStreamError> {
            echo_once(&self.relays, &self.relays.ingress.local_addr().to_string(), cfg, msg)
        }

        fn billed(&self) -> u64 {
            self.registry.lock().unwrap().backlog()[0].answered_fee
        }
    }

    /// GLM-PE-R-1: a relay with a tick price refuses a hello with no pay session, or one naming a
    /// channel it has not registered, at the ingress, and carries no byte of a registered channel
    /// before its vouchers prepay the tick those bytes are billed; each stream then runs only while
    /// the channel's vouchers keep up.
    #[test]
    fn paid_relay_refuses_unpaid_streams_and_carries_only_prepaid_ticks() {
        let dir = tempfile::tempdir().unwrap();
        let mut relay = spawn_paid_relay(&dir.path().join("relay.channels"));
        let paid = blind_stream_config(Some(&relay.channel.channel)).unwrap();

        // The all-zero pay session the shipped client sent, and an unregistered channel.
        let unpaid = blind_stream_config(None).unwrap();
        assert!(matches!(relay.echo(&unpaid, b"free?"), Err(BlindStreamError::IngressRefused(BLIND_STATUS_UNPAID))));
        let stranger = blind_stream_config(Some(&Address::new_unique())).unwrap();
        assert!(matches!(relay.echo(&stranger, b"free?"), Err(BlindStreamError::IngressRefused(BLIND_STATUS_UNPAID))));

        // Registered, nothing prepaid: the first frame through the ingress is refused and unbilled.
        assert!(relay.echo(&paid, b"on credit?").is_err());
        assert_eq!(relay.billed(), 0);

        // One tick prepaid: one stream of less than a tick's bytes, billed one tick.
        let (_, ack) = relay.pay_next_tick();
        assert_eq!((ack.delta_ticks, ack.highest_tick, ack.accrued_payout), (1, 1, PRICE));
        assert_eq!(relay.echo(&paid, b"one tick").unwrap(), b"one tick");
        assert_eq!(relay.billed(), PRICE);
        // That tick is spent: the next stream waits for the next voucher.
        assert!(relay.echo(&paid, b"again").is_err());
        assert_eq!(relay.billed(), PRICE);
        relay.pay_next_tick();
        assert_eq!(relay.echo(&paid, b"again").unwrap(), b"again");
        assert_eq!(relay.billed(), 2 * PRICE);
    }

    /// The vouchers a paid relay admitted, and the ticks it billed against them, are in its journal
    /// before it acknowledges or forwards anything: a reopened registry holds the highest voucher
    /// for settlement and the bill, so a restart neither loses the claim nor re-sells spent ticks.
    #[test]
    fn paid_relay_vouchers_and_bills_survive_registry_reopen() {
        let dir = tempfile::tempdir().unwrap();
        let journal = dir.path().join("relay.channels");
        let mut relay = spawn_paid_relay(&journal);
        let paid = blind_stream_config(Some(&relay.channel.channel)).unwrap();
        relay.pay_next_tick();
        let (highest, _) = relay.pay_next_tick();
        assert_eq!(relay.echo(&paid, &[9u8; 1000]).unwrap(), vec![9u8; 1000]);

        let reopened = PayChannelRegistry::open(&journal).unwrap();
        let (vault, channel_id) = (relay.channel.vault, relay.channel.channel_id);
        assert_eq!(reopened.highest_voucher(vault.as_array(), &channel_id), Some(highest));
        let backlog = reopened.backlog();
        assert_eq!(backlog.len(), 1);
        assert_eq!((backlog[0].highest_tick, backlog[0].answered_fee), (2, PRICE));
        assert_eq!(backlog[0].unclaimed_payout, 2 * PRICE, "both ticks are the relay's to settle");
    }

    /// One transparent TCP proxy recording each direction.
    fn spawn_capture(target: SocketAddr) -> (SocketAddr, JoinHandle<(Vec<u8>, Vec<u8>)>) {
        fn copy(mut from: TcpStream, mut to: TcpStream) -> Vec<u8> {
            let (mut seen, mut buf) = (Vec::new(), [0u8; 16 * 1024]);
            loop {
                match from.read(&mut buf) {
                    Ok(0) | Err(_) => break,
                    Ok(n) => {
                        seen.extend_from_slice(&buf[..n]);
                        if to.write_all(&buf[..n]).is_err() {
                            break;
                        }
                    }
                }
            }
            let _ = to.shutdown(std::net::Shutdown::Write);
            seen
        }
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let join = thread::spawn(move || {
            let (client, _) = listener.accept().unwrap();
            let relay = TcpStream::connect(target).unwrap();
            let (client_rd, relay_wr) = (client.try_clone().unwrap(), relay.try_clone().unwrap());
            let up = thread::spawn(move || copy(client_rd, relay_wr));
            let down = copy(relay, client);
            (up.join().unwrap(), down)
        });
        (addr, join)
    }

    /// GLM-PE-U-5: the client's stream parameters are padded to the traffic-analysis bucket, never
    /// unpadded, and every frame on the client's link has one length whatever it carries (one
    /// byte, a 10,000-byte burst split over three frames, cover, `FIN`).
    #[test]
    fn client_stream_config_is_padded_and_every_link_frame_has_one_length() {
        let unpaid = blind_stream_config(None).unwrap();
        assert_eq!(unpaid.pad_to, BLIND_DEFAULT_PAD_TO);
        assert!(unpaid.pad_to >= 4096);
        assert_eq!(unpaid.pay_session, [0u8; 32]);
        let channel = Address::new_unique();
        let paid = blind_stream_config(Some(&channel)).unwrap();
        assert_eq!((paid.pad_to, paid.pay_session), (BLIND_DEFAULT_PAD_TO, channel.to_bytes()));
        assert!(blind_stream_config(Some(&Address::new_from_array([0u8; 32]))).is_err());

        let relays = spawn_relays(None);
        let (proxy, capture) = spawn_capture(relays.ingress.local_addr());
        let egress_addr = relays.egress.local_addr().to_string();
        let proxy_addr = proxy.to_string();
        let route = BlindRoute {
            ingress_addr: &proxy_addr,
            ingress_pk: &relays.ingress_pk,
            egress_addr: &egress_addr,
            egress_pk: &relays.egress_pk,
            worker_addr: &relays.worker,
        };
        let mut client = BlindStreamClient::connect(&route, &unpaid).unwrap();
        let burst = vec![7u8; 10_000];
        client.send(b"x").unwrap();
        client.send(&burst).unwrap();
        client.send_cover().unwrap();
        client.finish().unwrap();
        let mut echoed = Vec::new();
        client.read_to_end(&mut echoed).unwrap();
        drop(client);
        let mut want = b"x".to_vec();
        want.extend_from_slice(&burst);
        assert!(echoed == want);

        let (up, down) = capture.join().unwrap();
        let link_frame = unpaid.pad_to as usize + BLIND_FRAME_OVERHEAD + BLIND_LINK_OVERHEAD;
        let up_frames = &up[BLIND_CLIENT_HELLO_LEN..];
        assert_eq!(up_frames.len() % link_frame, 0, "a frame of another length left the client");
        assert_eq!(up_frames.len() / link_frame, 1 + 10_000usize.div_ceil(unpaid.pad_to as usize - 4) + 2);
        let down_frames = &down[BLIND_INGRESS_REPLY_LEN..];
        assert_eq!(down_frames.len() % link_frame, 0, "a frame of another length reached the client");
        assert!(down_frames.len() / link_frame >= 3, "open status, echoed data and FIN");
    }
}
