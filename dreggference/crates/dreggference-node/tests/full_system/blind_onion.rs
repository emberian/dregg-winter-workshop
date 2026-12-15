// SPDX-License-Identifier: Apache-2.0 OR MIT
//! A paid `DRGBIN01` inference session carried through a `DRGBLND1` blind stream
//! (client -> ingress relay -> egress relay -> worker), settled on the compiled escrow program.
//!
//! Registration (and the payer's Ed448 query key) goes to the worker's HTTP control plane; every
//! data-plane frame of the session (`PAY_TAB_TICK`, `STAGE_KSK`, `QUERY_COMPACT`) goes through the
//! tunnel. The same payer prepays the ingress relay by byte allowance on a separate PayChannel.
//! Both the relay and worker collect on the shared VM.

use std::net::TcpListener;
use std::sync::{Arc, Mutex};

use dark_pouw::stream_reinspire::{ksk_upload_dispute58_root, DirectStreamSketch};
use dark_pouw::xof::SeedSource;
use dregg_id::ed448::Ed448SigningKey;
use dregg_onion::blind_stream::{
    BlindEgressRelay, BlindIngressRelay, BlindRelayPolicy, BlindRoute, BlindStreamClient, BlindStreamConfig, BlindStreamError,
    BLIND_STATUS_UNPAID,
};
use dregg_onion::hornet::generate_worker_keypair;
use dreggference_node::binwire::{
    encode_pay_tab_tick_req, DrgBinFrame, QueryBinReq, QueryCompactBinResp, SessionSigner, StageKskBin,
    DRGBIN_MAGIC, FLAG_COMPACT_BSTAR_ONLY, OP_ERROR, OP_INFO, OP_PAY_TAB_TICK, OP_QUERY_COMPACT, OP_RESP_BIT,
    OP_STAGE_KSK,
};
use dreggference_node::blind_relay_pay::{blind_stream_config, channel_meter, RelayPayDesk, RelayTickTerms, MIN_RELAY_BYTES_PER_TICK};
use dreggference_node::chain::{ChainClient, RpcChainClient};
use dreggference_node::channel::StreamAnswer;
use dreggference_node::http_node::{qauth_key_bind_message, submit_tab_claim, HttpWorkerClient};
use dreggference_node::inference::{StreamReinsPireClient, DEFAULT_DIM_K};
use dreggference_node::paychannel::{settle_due_channels, ChannelVoucherResponse, PayChannelRegistry, DEFAULT_CHANNEL_SETTLE_THRESHOLD};
use dreggference_node::worker_ed448::WorkerQueryAuth;
use dreggference_sdk::pay_channel::{
    ix_close_pay_channel, ix_open_pay_channel, ix_open_vault, ix_request_channel_close, pay_channel_pda,
    user_vault_pda,
};
use dreggference_wire::pay_channel::{channel_payer, release_commitment, split_payout, ChannelTerms, OpenVaultArgs, UserVault, CHANNEL_CLOSE_GRACE_SLOTS};
use dreggference_wire::protocol::{compute_payment_split, DEFAULT_TREASURY_BPS};
use dreggference_wire::tab_voucher::merkle::{keccak256_block104, merkle_capacity, MerklePaywordPayer};
use ed25519_dalek::{Signer as _, SigningKey};
use solana_address::Address;
use solana_keypair::Keypair;
use solana_signer::Signer;

use super::cluster::Deployment;

const RELAY_PRICE: u64 = 10_000;
const QUERY_FEE: u64 = 20_000;

const CHANNEL_ID: [u8; 32] = [0xC7; 32];
const SIGNATURE_FEE: u64 = 5_000;

fn post(desk: &RelayPayDesk<RpcChainClient>, path: &str, body: serde_json::Value) -> ChannelVoucherResponse {
    let (status, reply) = desk.handle("POST", path, &serde_json::to_vec(&body).unwrap());
    assert_eq!(status, "200 OK", "{}", String::from_utf8_lossy(&reply));
    serde_json::from_slice(&reply).unwrap()
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

/// Fund and register the ingress channel. Exercise the desk's request handlers in
/// process so the test leaves no pay-desk listener running. Account reads go through RPC.
fn open_ingress(
    d: &Deployment,
    owner: &Keypair,
    payee: Address,
    registry: &Arc<Mutex<PayChannelRegistry>>,
    log2_len: u8,
) -> (Address, Address, MerklePaywordPayer, RelayPayDesk<RpcChainClient>) {
    let program = d.program_id;
    let log2_chains = 2;
    let cap_ticks = merkle_capacity(log2_len, log2_chains).unwrap();
    let open = OpenVaultArgs { nonce: [0x56; 32], deposit: RELAY_PRICE * u64::from(cap_ticks), decimals: 9 };
    let vault = user_vault_pda(&program, &owner.pubkey(), &open.nonce).0;
    let channel_id = CHANNEL_ID;
    let channel = pay_channel_pda(&program, &vault, &channel_id).0;
    let (stream, seg_root) = channel_payer(
        program.as_array(), vault.as_array(), &channel_id, log2_len, log2_chains, cap_ticks, [0x78; 32],
    )
    .unwrap();
    let terms = ChannelTerms {
        channel_id,
        payee: payee.to_bytes(),
        seg_root,
        release_commit: release_commitment(vault.as_array(), &channel_id, &[0x5F; 32], keccak256_block104),
        split_recipient: [0; 32],
        unit_price: RELAY_PRICE,
        cap_ticks,
        split_bps: 0,
        log2_len,
        log2_chains,
    };
    {
        let mut ledger = d.rpc.lock();
        ledger.chain.request_airdrop(&payee, 1_000_000).unwrap();
        let ixs = [
            ix_open_vault(&program, &owner.pubkey(), &open, None),
            ix_open_pay_channel(&program, &owner.pubkey(), &vault, &terms),
        ];
        ledger.chain.send_and_confirm(&ixs, owner, &[owner]).unwrap();
    }
    let desk = RelayPayDesk {
        registry: Arc::clone(registry),
        chain: RpcChainClient::new(d.rpc.url()).unwrap(),
        program,
        payee,
        min_tick_price: RELAY_PRICE,
    };
    let ack = post(&desk, "/v1/channel/register", serde_json::json!({
        "vault_hex": hex(vault.as_array()), "channel_id_hex": hex(&channel_id),
    }));
    assert_eq!((ack.highest_tick, ack.accrued_payout), (0, 0));
    (vault, channel, stream, desk)
}

fn prepay_block(desk: &RelayPayDesk<RpcChainClient>, stream: &mut MerklePaywordPayer) {
    let voucher = serde_json::json!({"voucher_hex": hex(&crate::next_channel_voucher(stream))});
    let ack = post(desk, "/v1/channel/voucher", voucher.clone());
    let tick = stream.ticks_emitted();
    assert_eq!((ack.delta_ticks, ack.highest_tick, ack.accrued_payout), (1, tick, u64::from(tick) * RELAY_PRICE));
    if tick == 1 {
        let repeat = post(desk, "/v1/channel/voucher", voucher);
        assert_eq!((repeat.delta_ticks, repeat.accrued_payout), (0, RELAY_PRICE));
        eprintln!("Ingress accepted one {RELAY_PRICE}-lamport voucher. Replaying it added no credit.");
    }
}

/// Keep both loopback listeners alive across independent connections to the same worker.
fn start_relays(
    worker_addr: String,
    registry: Arc<Mutex<PayChannelRegistry>>,
    terms: RelayTickTerms,
) -> impl Fn(&BlindStreamConfig) -> Result<BlindStreamClient, BlindStreamError> {
    let meter = channel_meter(registry, terms);

    // Ingress and egress relays; the egress pins the ingress and reaches only this worker.
    let ingress_keys = generate_worker_keypair();
    let ingress_pk = ingress_keys.public.clone();
    let egress = BlindEgressRelay::new(generate_worker_keypair(), BlindRelayPolicy::only([worker_addr.clone()]))
        .with_ingress(ingress_pk.clone());
    let egress_pk = egress.public_key().clone();
    let egress = egress.spawn(TcpListener::bind("127.0.0.1:0").unwrap()).unwrap();
    let egress_addr = egress.local_addr().to_string();
    let ingress = BlindIngressRelay::new(ingress_keys, BlindRelayPolicy::only([egress_addr.clone()]))
        .with_meter(meter)
        .spawn(TcpListener::bind("127.0.0.1:0").unwrap())
        .unwrap();
    move |config| {
        let route = BlindRoute {
            ingress_addr: &ingress.local_addr().to_string(),
            ingress_pk: &ingress_pk,
            egress_addr: &egress.local_addr().to_string(),
            egress_pk: &egress_pk,
            worker_addr: &worker_addr,
        };
        BlindStreamClient::connect(&route, config)
    }
}

/// `DRGBIN01` request/response over one blind stream.
struct BlindDrgBin {
    stream: BlindStreamClient,
    rx: Vec<u8>,
    next_id: u32,
}

impl BlindDrgBin {
    fn open(stream: BlindStreamClient) -> Self {
        let mut this = Self { stream, rx: Vec::new(), next_id: 1 };
        this.stream.send(&DRGBIN_MAGIC).unwrap();
        this
    }

    /// Send one request frame and return the worker's response payload, or its `OP_ERROR` text.
    fn call(&mut self, op: u8, flags: u8, payload: Vec<u8>) -> Result<Vec<u8>, String> {
        let stream_id = self.next_id;
        self.next_id += 1;
        let mut wire = Vec::new();
        DrgBinFrame { stream_id, op, flags, matrix_idx: 0, payload }.write_to(&mut wire).unwrap();
        self.stream.send(&wire).unwrap();
        let frame = loop {
            let mut cur = &self.rx[..];
            if let Ok(Some(frame)) = DrgBinFrame::read_from(&mut cur) {
                let used = self.rx.len() - cur.len();
                self.rx.drain(..used);
                break frame;
            }
            let chunk = self.stream.recv().unwrap().expect("the worker closed the tunnel");
            self.rx.extend_from_slice(&chunk);
        };
        if frame.op == OP_ERROR {
            return Err(String::from_utf8_lossy(&frame.payload).into_owned());
        }
        assert_eq!((frame.stream_id, frame.op), (stream_id, op | OP_RESP_BIT));
        Ok(frame.payload)
    }
}

/// Acceptance configuration "3-hop `DRGBLND1` onion with a paid query". The control is the
/// decrypted `X W` and the claimed payout; the worker refuses the unbound session the tunnel
/// carries first, so the paid answer is attributable to the escrow, not to an open worker.
#[test]
fn paid_inference_through_drgblnd1_tunnel_claims_on_chain() {
    let d = Deployment::boot();
    let (srv, weights) = d.worker(QUERY_FEE);
    let http = HttpWorkerClient::new(srv.base_url());
    let (owner, mut payer) = d.open_sol_tab(100, 1_000, 10_000, 0x6B);
    let tab = payer.tab();
    let tab_id = tab.to_bytes();

    // The payer binds the Ed448 key its query authorizations are signed with.
    let owner_seed: [u8; 32] = owner.to_bytes()[..32].try_into().unwrap();
    let owner_sk = SigningKey::from_bytes(&owner_seed);
    let query_key = Ed448SigningKey::from_seed([0x6C; 57]);
    let query_pk = query_key.verifying_key().0;
    let bind_sig = owner_sk.sign(&qauth_key_bind_message(&tab_id, &query_pk)).to_bytes();
    http.register_tab_with_qauth(&tab_id, &query_pk, &bind_sig).unwrap();

    let relay = Keypair::new();
    let dir = tempfile::tempdir().unwrap();
    let journal = dir.path().join("relay.channels");
    let registry = Arc::new(Mutex::new(PayChannelRegistry::open(&journal).unwrap()));
    let (vault, channel, mut stream, desk) = open_ingress(&d, &owner, relay.pubkey(), &registry, 2);
    prepay_block(&desk, &mut stream);
    drop(desk);
    // One prepaid 4 MiB block covers both directions of this padded, single-query tunnel.
    let terms = RelayTickTerms::new(RELAY_PRICE, 4 * 1024 * 1024).unwrap();
    let worker_addr = srv.base_url().trim_start_matches("http://").trim_end_matches('/').to_string();
    let connect = start_relays(worker_addr, Arc::clone(&registry), terms);
    assert!(matches!(
        connect(&blind_stream_config(None).unwrap()),
        Err(BlindStreamError::IngressRefused(BLIND_STATUS_UNPAID))
    ));
    assert_eq!(registry.lock().unwrap().backlog()[0].answered_fee, 0);
    eprintln!("Ingress refused an unpaid connection. Opening the padded tunnel with the PayChannel.");
    let paid = blind_stream_config(Some(&channel)).unwrap();
    let mut tunnel = BlindDrgBin::open(connect(&paid).unwrap());

    let sp = http.stream_params().unwrap();
    let (lp, mask) = sp.to_layer_and_mask(false).unwrap();
    let iw = weights.to_int_weight("bonsai").unwrap();
    let sketch = DirectStreamSketch::build(&lp, &iw, &SeedSource::FixedForBenchmark(b"blind-onion")).unwrap();
    let w_int = weights.decode_int_weights().unwrap();
    let min_slot = d.slot();
    let signer = SessionSigner::new(tab_id, owner_sk.clone());
    let sc = StreamReinsPireClient::new(&lp.params, &lp.seed, 1).unwrap();
    let sid = "blind-0";

    // Unbound sessions are refused through the tunnel just as they are directly.
    let err = tunnel
        .call(OP_STAGE_KSK, 0, StageKskBin::encode(sid, sc.upload()).unwrap())
        .unwrap_err();
    assert!(err.contains("stages key material only for a DRGTAB01 escrow"), "{err}");

    let seq = payer.next_seq();
    for tick in &payer.prepay(QUERY_FEE).unwrap() {
        tunnel.call(OP_PAY_TAB_TICK, 0, encode_pay_tab_tick_req(tick).to_vec()).unwrap();
    }
    let mut stage = StageKskBin::encode(sid, sc.upload()).unwrap();
    signer.bind_at(sid, sc.upload(), min_slot).unwrap().append_to(&mut stage);
    tunnel.call(OP_STAGE_KSK, 0, stage).unwrap();

    let x: Vec<i8> = (0..DEFAULT_DIM_K).map(|k| (k % 7) as i8 - 3).collect();
    let (query, stream_query, pending) = sc.encrypt(&lp, &x).unwrap();
    let qauth = WorkerQueryAuth::sign(
        tab_id,
        seq,
        stream_query.dispute58_query_root().unwrap(),
        ksk_upload_dispute58_root(sc.upload()).unwrap(),
        min_slot,
        QUERY_FEE,
        &query_key,
    );
    let req = QueryBinReq {
        tab: tab_id,
        seq,
        fee: QUERY_FEE,
        min_slot,
        m_rows: 1,
        session_id: Some(sid.into()),
        qauth: Some(qauth),
        query,
    };
    let reply = tunnel
        .call(OP_QUERY_COMPACT, FLAG_COMPACT_BSTAR_ONLY, req.encode().unwrap())
        .unwrap();
    let QueryCompactBinResp { receipt, resp } = QueryCompactBinResp::decode(&reply).unwrap();
    let released = payer
        .accept_stream(&StreamAnswer {
            pending: &pending,
            query: &stream_query,
            lp: &lp,
            mask: &mask,
            sketch: &sketch,
            ksk: sc.upload(),
            min_slot,
            max_fee: QUERY_FEE,
            receipt: &receipt,
            resp: &resp,
        })
        .unwrap();
    let clear = sc.verify_and_decrypt(pending, &lp, &resp, &mask, &sketch).unwrap();
    for col in 0..128 {
        let expected: i64 = (0..DEFAULT_DIM_K).map(|k| i64::from(x[k]) * i64::from(w_int[k * 128 + col])).sum();
        assert_eq!(clear[col], expected, "col {col}");
    }
    for tick in &released {
        tunnel.call(OP_PAY_TAB_TICK, 0, encode_pay_tab_tick_req(tick).to_vec()).unwrap();
    }

    drop(tunnel);
    drop(connect);
    drop(registry);
    // Recover the relay's bill and claim directly from the journal after disconnect.
    let recovered = Mutex::new(PayChannelRegistry::open(&journal).unwrap());
    let bill = recovered.lock().unwrap().backlog()[0].clone();
    assert_eq!((bill.answered_fee, bill.unclaimed_payout), (RELAY_PRICE, RELAY_PRICE));

    // One relay watcher pass collects the metered block. A second pass must leave it settled.
    let treasury = Address::new_from_array(d.rpc.lock().chain.fetch_config(&d.program_id).unwrap().builder_treasury);
    let balance = |a: &Address| d.rpc.lock().chain.get_lamports(a).unwrap();
    let (vault_before, relay_before, treasury_before) = (balance(&vault), balance(&relay.pubkey()), balance(&treasury));
    let collect = || settle_due_channels(&recovered, &mut d.rpc.lock().chain, &d.program_id, &relay, RELAY_PRICE);
    assert_eq!(collect(), 1);
    assert_eq!(collect(), 0);
    assert_eq!(crate::pay_channel_at(&d, &channel).settled_tick, 1);
    let split = split_payout(RELAY_PRICE, 0, DEFAULT_TREASURY_BPS).unwrap();
    assert_eq!(balance(&vault), vault_before - RELAY_PRICE);
    assert_eq!(balance(&relay.pubkey()) + SIGNATURE_FEE, relay_before + split.payee);
    assert_eq!(balance(&treasury), treasury_before + split.fee);

    // The worker lands its separate escrow voucher on the same VM.
    let voucher = srv
        .tab_verifier_voucher(tab.as_array(), &payer.open_args().allowance_id)
        .unwrap();
    let ticks = u64::from(voucher.tick);
    assert_eq!(ticks, u64::from(payer.released_ticks()));
    assert_eq!(ticks * 1_000, QUERY_FEE);
    let (tab_before, worker_before) = (balance(&tab), balance(&d.operator.pubkey()));
    let rep = submit_tab_claim(&mut d.rpc.lock().chain, &d.program_id, &d.operator, &tab, &voucher).unwrap();
    assert_eq!((u64::from(rep.claimed_ticks), rep.payout), (ticks, ticks * 1_000));
    let replay = submit_tab_claim(&mut d.rpc.lock().chain, &d.program_id, &d.operator, &tab, &voucher).unwrap();
    assert_eq!((replay.claimed_ticks, replay.payout), (0, 0));
    let worker = compute_payment_split(QUERY_FEE, false, DEFAULT_TREASURY_BPS, 0).unwrap();
    assert_eq!(balance(&tab), tab_before - QUERY_FEE);
    assert_eq!(balance(&d.operator.pubkey()) + SIGNATURE_FEE, worker_before + worker.worker_payout);
    assert_eq!(balance(&treasury), treasury_before + split.fee + worker.treasury_payout);
    eprintln!(
        "One blinded query verified all {} columns. Relay received {} and worker received {} lamports before signature fees. Treasury received {}.",
        clear.len(), split.payee, worker.worker_payout, split.fee + worker.treasury_payout
    );
}

/// Each new tunnel buys its own first 64 KiB allowance. These are 100 short, real metadata
/// exchanges. The 101st stream is interrupted after the protocol header.
#[test]
fn relay_batches_reconnections_and_collects_during_close() {
    let d = Deployment::boot();
    let (srv, _) = d.worker(QUERY_FEE);
    let worker_addr = srv.base_url().trim_start_matches("http://").trim_end_matches('/').to_string();
    let owner = Keypair::new();
    d.rpc.lock().chain.request_airdrop(&owner.pubkey(), 10_000_000).unwrap();
    let relay = Keypair::new();
    let dir = tempfile::tempdir().unwrap();
    let journal = dir.path().join("channels");
    let registry = Arc::new(Mutex::new(PayChannelRegistry::open(&journal).unwrap()));
    let (vault, channel, mut stream, mut desk) = open_ingress(&d, &owner, relay.pubkey(), &registry, 5);
    assert_eq!(stream.remaining_ticks(), 128);
    let paid = blind_stream_config(Some(&channel)).unwrap();
    let terms = RelayTickTerms::new(RELAY_PRICE, MIN_RELAY_BYTES_PER_TICK).unwrap();
    let collect = |registry: &Mutex<PayChannelRegistry>| {
        settle_due_channels(registry, &mut d.rpc.lock().chain, &d.program_id, &relay, DEFAULT_CHANNEL_SETTLE_THRESHOLD)
    };
    let balance = |a: &Address| d.rpc.lock().chain.get_lamports(a).unwrap();
    let treasury = Address::new_from_array(d.rpc.lock().chain.fetch_config(&d.program_id).unwrap().builder_treasury);
    let (start, funds, fees) = (balance(&relay.pubkey()), balance(&vault), balance(&treasury));
    let mut response_bytes = 0;
    {
        let reconnect = start_relays(worker_addr.clone(), Arc::clone(&registry), terms);
        for n in 1..=100 {
            prepay_block(&desk, &mut stream);
            let mut client = BlindDrgBin::open(reconnect(&paid).unwrap());
            let reply = client.call(OP_INFO, 0, Vec::new()).unwrap();
            assert!(serde_json::from_slice::<serde_json::Value>(&reply).unwrap().is_object());
            response_bytes += reply.len();
            assert_eq!(registry.lock().unwrap().backlog()[0].answered_fee, n * RELAY_PRICE);
            if n == 99 {
                assert_eq!(collect(&registry), 0);
            }
        }
    }
    // Discard the live registry before collecting. Only the persisted voucher survives.
    drop(registry);
    drop(desk.registry);
    desk.registry = Arc::new(Mutex::new(PayChannelRegistry::open(&journal).unwrap()));
    let bill = desk.registry.lock().unwrap().backlog()[0].clone();
    assert_eq!((stream.ticks_emitted(), bill.highest_tick, bill.claimed_tick), (100, 100, 0));
    assert_eq!((bill.answered_fee, bill.unclaimed_payout), (1_000_000, 1_000_000));
    assert_eq!(crate::pay_channel_at(&d, &channel).settled_tick, 0);
    assert_eq!(collect(&desk.registry), 1);
    assert_eq!(collect(&desk.registry), 0);
    assert_eq!(crate::pay_channel_at(&d, &channel).settled_tick, 100);
    assert_eq!(balance(&vault), funds - 1_000_000);
    assert_eq!(balance(&treasury), fees + 150_000);
    let net = balance(&relay.pubkey()) - start;
    assert_eq!(net + SIGNATURE_FEE, bill.answered_fee - (balance(&treasury) - fees));
    assert_eq!(net, 845_000);
    eprintln!(
        "100 reconnects bought 100 separate 64 KiB allowances for {response_bytes} bytes of metadata replies. \
         Released {} ticks, delivered {} distinct vouchers, billed {}, settled {} ticks once. Relay net {net} lamports.",
        stream.ticks_emitted(), bill.highest_tick, bill.answered_fee, crate::pay_channel_at(&d, &channel).settled_tick,
    );

    // Open a fresh tunnel and interrupt it after the protocol header, before any query.
    prepay_block(&desk, &mut stream);
    let reconnect = start_relays(worker_addr, Arc::clone(&desk.registry), terms);
    let interrupted = BlindDrgBin::open(reconnect(&paid).unwrap());
    let deadline = std::time::Instant::now() + std::time::Duration::from_secs(5);
    while desk.registry.lock().unwrap().backlog()[0].answered_fee != 101 * RELAY_PRICE {
        assert!(std::time::Instant::now() < deadline, "ingress never billed the stream header");
        std::thread::sleep(std::time::Duration::from_millis(2));
    }
    drop(interrupted);
    assert_eq!(collect(&desk.registry), 0);
    let request = ix_request_channel_close(&d.program_id, &owner.pubkey(), &vault, &CHANNEL_ID);
    d.rpc.lock().chain.send_and_confirm(&[request], &owner, &[&owner]).unwrap();
    let end = crate::pay_channel_at(&d, &channel).close_requested_at + CHANNEL_CLOSE_GRACE_SLOTS;
    assert_eq!(collect(&desk.registry), 1);
    assert!(d.slot() < end);
    assert_eq!(crate::pay_channel_at(&d, &channel).settled_tick, 101);
    assert_eq!(collect(&desk.registry), 0);
    assert_eq!(balance(&vault), funds - 1_010_000);
    assert_eq!(balance(&relay.pubkey()), start + 845_000 + 3_500);
    assert_eq!(balance(&treasury), fees + 151_500);
    let read_vault = || {
        let data = d.rpc.lock().chain.get_account_data(&vault).unwrap().unwrap();
        UserVault::unpack(&data).unwrap()
    };
    let before = read_vault();
    assert_eq!((before.free_balance, before.reserved_balance), (0, 270_000));
    d.warp_to_slot(end);
    let close = ix_close_pay_channel(&d.program_id, &vault, &CHANNEL_ID, &owner.pubkey());
    d.rpc.lock().chain.send_and_confirm(&[close], &owner, &[&owner]).unwrap();
    let after = read_vault();
    assert_eq!((after.free_balance, after.reserved_balance, after.open_channels), (270_000, 0, 0));
    eprintln!("Interrupted stream 101 bought bandwidth without inference. Close triggered collection during grace for 3500 net. The remaining 270000 lamports returned to the vault’s free balance.");
}
