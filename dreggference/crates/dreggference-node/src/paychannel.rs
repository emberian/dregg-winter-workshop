// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Worker-side `UserVault` / `PayChannel` serving rail.
//!
//! A registered channel is pinned to the exact program-owned vault and channel accounts read from
//! the chain. Clients then pay with cold Merkle PayWord vouchers (`DVCH0002`, the Merkle voucher
//! wire format; `DVCH0001` is the older single-chain voucher) whose highest cumulative tick is
//! persisted before admission is acknowledged. The close watcher can therefore restart, scan the
//! channel, and settle the highest voucher it has actually seen inside the close grace.

use std::collections::BTreeMap;
use std::path::PathBuf;

use dreggference_sdk::pay_channel::{
    ix_settle_pay_channel, pay_channel_pda, user_vault_pda, ChannelPayees,
};
use dreggference_sdk::pq_tab::TabToken;
use dreggference_wire::pay_channel::{
    channel_seg_id, channel_verifier, ChannelTerms, PayChannel, SettleChannelArgs, UserVault,
    MAX_SPLIT_BPS,
};
use dreggference_wire::protocol::NATIVE_SOL_MINT;
use dreggference_wire::tab_voucher::merkle::{
    MerklePaywordVerifier, MerkleTabVoucher, MERKLE_VOUCHER_MAX_WIRE_BYTES,
};
use dreggference_wire::tab_voucher::TabTickFrame;
use serde::{Deserialize, Serialize};
use solana_address::Address;
use solana_signer::Signer;

use dregg_id::ed448::PUBLIC_KEY_LEN as ED448_PUBLIC_KEY_LEN;

use crate::chain::{derive_ata, AccountInfoSummary, ChainClient};
use crate::channel::{hex_decode_fixed, hex_encode, write_private_atomic};
use crate::http_node::qauth_key_bind_message;

/// Maximum simultaneously registered channels one worker serves.
pub const MAX_PAY_CHANNELS: usize = 1_024;
/// Default unsettled payout at which the watcher settles even without a close request.
pub const DEFAULT_CHANNEL_SETTLE_THRESHOLD: u64 = 1_000_000;
const PAYCHANNEL_SNAPSHOT_VERSION: u32 = 1;

fn key(vault: &[u8; 32], channel_id: &[u8; 32]) -> ([u8; 32], [u8; 32]) {
    (*vault, *channel_id)
}

/// Terms and chain positions of one registered channel, cloned for a watcher pass.
#[derive(Clone, Copy, Debug)]
pub struct ChannelWatchItem {
    pub vault: [u8; 32],
    pub channel_id: [u8; 32],
    pub channel_address: [u8; 32],
    pub claimed_tick: u32,
    pub close_requested: bool,
    pub close_requested_at: u64,
    pub highest_voucher: Option<MerkleTabVoucher>,
}

/// Public backlog/status of one registered channel.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ChannelBacklog {
    pub vault_hex: String,
    pub channel_hex: String,
    pub channel_id_hex: String,
    pub claimed_tick: u32,
    pub highest_tick: u32,
    pub unit_price: u64,
    pub unclaimed_payout: u64,
    pub close_requested: bool,
    pub close_requested_at: u64,
    /// Fees of the queries this worker answered on the channel since it registered it.
    #[serde(default)]
    pub answered_fee: u64,
}

/// Response to registering or paying one channel voucher.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ChannelVoucherResponse {
    pub delta_ticks: u32,
    pub highest_tick: u32,
    pub accrued_payout: u64,
}

/// One registered channel: its chain terms, its voucher verifier, and what queries have billed it.
///
/// Queries and staged sessions billed to the channel (`QueryBinReq::tab` = the channel's address)
/// are served only while the vouchers admitted since registration pay for every answered fee
/// plus the new one: a channel is prepaid, never extended credit.
pub(crate) struct ChannelEntry {
    program: Address,
    vault: Address,
    channel: Address,
    channel_id: [u8; 32],
    vault_owner: [u8; 32],
    vault_nonce: [u8; 32],
    vault_asset: [u8; 32],
    vault_layer: [u8; 2],
    channel_state: PayChannel,
    verifier: MerklePaywordVerifier,
    highest_voucher: Option<MerkleTabVoucher>,
    claimed_tick: u32,
    /// Channel tick settled when this worker registered the channel: the ticks up to it paid for
    /// earlier service and buy no query here.
    bill_base_tick: u32,
    /// Fees of every query answered on this channel since registration.
    pub(crate) answered_fee: u64,
    /// Sequence number of the latest query answered (`0` before the first).
    pub(crate) last_seq: u64,
    /// The bill the journal holds. Only a charge that persists itself moves it, so a snapshot
    /// written for one channel never records another channel's charge still in flight.
    durable_answered_fee: u64,
    durable_last_seq: u64,
    /// Queries of this channel executing now.
    pub(crate) in_flight: u32,
    /// Sessions staged since the channel's last voucher advance.
    pub(crate) staged_unpaid: u32,
    /// Ed448 query key the vault owner bound, with the owner's Ed25519 signature over
    /// [`qauth_key_bind_message`] of the channel address. Every query must carry a
    /// `WorkerQueryAuth` under it.
    qauth: Option<([u8; ED448_PUBLIC_KEY_LEN], [u8; 64])>,
}

impl ChannelEntry {
    /// The vault owner's Ed25519 key: it signs the channel's session binds and query-key binding.
    pub(crate) fn owner(&self) -> [u8; 32] {
        self.vault_owner
    }

    pub(crate) fn qauth_key(&self) -> Option<&[u8; ED448_PUBLIC_KEY_LEN]> {
        self.qauth.as_ref().map(|(pk, _)| pk)
    }

    pub(crate) fn set_qauth(&mut self, qauth: Option<([u8; ED448_PUBLIC_KEY_LEN], [u8; 64])>) {
        self.qauth = qauth;
    }

    /// What the vouchers admitted since registration pay, before the treasury/split cut.
    pub(crate) fn paid_payout(&self) -> u64 {
        u64::from(self.highest_tick().saturating_sub(self.bill_base_tick))
            .saturating_mul(self.channel_state.unit_price)
    }

    /// The channel's bill after one more charge of `fee`, if its admitted vouchers pay for it.
    pub(crate) fn billable(&self, fee: u64) -> Result<u64, String> {
        let billed = self.answered_fee.saturating_add(fee);
        let paid = self.paid_payout();
        if billed > paid {
            return Err(format!(
                "PayChannel vouchers pay {paid} but {billed} would be billed: send a DVCH0002 voucher covering this query first"
            ));
        }
        Ok(billed)
    }

    /// Why this channel cannot be served now, if it cannot: its owner started the close clock
    /// (the watcher settles it instead), or its segment is spent.
    pub(crate) fn serving_refusal(&self) -> Option<String> {
        if self.channel_state.close_requested {
            return Some("PayChannel close was requested: it is settled, no longer served".into());
        }
        if self.verifier.is_closed() {
            return Some("PayChannel segment is closed".into());
        }
        None
    }

    /// Price of one tick of this channel, as the chain recorded it at registration.
    pub(crate) fn unit_price(&self) -> u64 {
        self.channel_state.unit_price
    }

    fn highest_tick(&self) -> u32 {
        self.verifier.highest_tick()
    }

    fn total_payout(&self) -> u64 {
        u64::from(self.highest_tick()).saturating_mul(self.channel_state.unit_price)
    }

    fn unclaimed_payout(&self) -> u64 {
        u64::from(self.highest_tick().saturating_sub(self.claimed_tick))
            .saturating_mul(self.channel_state.unit_price)
    }
}

#[derive(Serialize, Deserialize)]
struct SnapshotEntry {
    program_hex: String,
    vault_hex: String,
    channel_hex: String,
    channel_id_hex: String,
    vault_owner_hex: String,
    vault_nonce_hex: String,
    vault_asset_hex: String,
    vault_layer: [u8; 2],
    channel_layer: u8,
    payee_hex: String,
    seg_root_hex: String,
    release_commit_hex: String,
    split_recipient_hex: String,
    unit_price: u64,
    close_requested_at: u64,
    cap_ticks: u32,
    settled_tick: u32,
    claimed_tick: u32,
    split_bps: u16,
    log2_len: u8,
    log2_chains: u8,
    close_requested: bool,
    highest_voucher_hex: Option<String>,
    /// Absent in journals written before channels billed queries: the channel's settled tick.
    #[serde(default)]
    bill_base_tick: Option<u32>,
    #[serde(default)]
    answered_fee: u64,
    #[serde(default)]
    last_seq: u64,
    #[serde(default)]
    qauth_ed448_pk_hex: Option<String>,
    #[serde(default)]
    qauth_owner_sig_hex: Option<String>,
}

#[derive(Serialize, Deserialize)]
struct PayChannelSnapshot {
    version: u32,
    entries: Vec<SnapshotEntry>,
}

fn snapshot_entry(entry: &ChannelEntry) -> Result<SnapshotEntry, String> {
    let highest_voucher_hex = match entry.highest_voucher {
        Some(voucher) => {
            let mut wire = [0u8; MERKLE_VOUCHER_MAX_WIRE_BYTES];
            let len = voucher.write_wire_bytes(&mut wire);
            Some(hex_encode(&wire[..len]))
        }
        None => None,
    };
    let ch = &entry.channel_state;
    Ok(SnapshotEntry {
        program_hex: hex_encode(entry.program.as_array()),
        vault_hex: hex_encode(entry.vault.as_array()),
        channel_hex: hex_encode(entry.channel.as_array()),
        channel_id_hex: hex_encode(&entry.channel_id),
        vault_owner_hex: hex_encode(&entry.vault_owner),
        vault_nonce_hex: hex_encode(&entry.vault_nonce),
        vault_asset_hex: hex_encode(&entry.vault_asset),
        vault_layer: entry.vault_layer,
        channel_layer: ch.layer,
        payee_hex: hex_encode(&ch.payee),
        seg_root_hex: hex_encode(&ch.seg_root),
        release_commit_hex: hex_encode(&ch.release_commit),
        split_recipient_hex: hex_encode(&ch.split_recipient),
        unit_price: ch.unit_price,
        close_requested_at: ch.close_requested_at,
        cap_ticks: ch.cap_ticks,
        settled_tick: ch.settled_tick,
        claimed_tick: entry.claimed_tick,
        split_bps: ch.split_bps,
        log2_len: ch.log2_len,
        log2_chains: ch.log2_chains,
        close_requested: ch.close_requested,
        highest_voucher_hex,
        bill_base_tick: Some(entry.bill_base_tick),
        answered_fee: entry.durable_answered_fee,
        last_seq: entry.durable_last_seq,
        qauth_ed448_pk_hex: entry.qauth.map(|(pk, _)| hex_encode(&pk)),
        qauth_owner_sig_hex: entry.qauth.map(|(_, sig)| hex_encode(&sig)),
    })
}

fn decode_snapshot_entry(raw: SnapshotEntry) -> Result<ChannelEntry, String> {
    let bad = |what: &str| format!("bad PayChannel journal entry: {what}");
    let program = Address::new_from_array(hex_decode_fixed::<32>(&raw.program_hex).map_err(|e| bad(&e))?);
    let vault = Address::new_from_array(hex_decode_fixed::<32>(&raw.vault_hex).map_err(|e| bad(&e))?);
    let channel = Address::new_from_array(hex_decode_fixed::<32>(&raw.channel_hex).map_err(|e| bad(&e))?);
    let channel_id = hex_decode_fixed::<32>(&raw.channel_id_hex).map_err(|e| bad(&e))?;
    let state = PayChannel {
        channel_id,
        payee: hex_decode_fixed::<32>(&raw.payee_hex).map_err(|e| bad(&e))?,
        seg_root: hex_decode_fixed::<32>(&raw.seg_root_hex).map_err(|e| bad(&e))?,
        release_commit: hex_decode_fixed::<32>(&raw.release_commit_hex).map_err(|e| bad(&e))?,
        split_recipient: hex_decode_fixed::<32>(&raw.split_recipient_hex).map_err(|e| bad(&e))?,
        unit_price: raw.unit_price,
        close_requested_at: raw.close_requested_at,
        cap_ticks: raw.cap_ticks,
        settled_tick: raw.settled_tick,
        split_bps: raw.split_bps,
        log2_len: raw.log2_len,
        log2_chains: raw.log2_chains,
        close_requested: raw.close_requested,
        layer: raw.channel_layer,
    };
    let vault_owner = hex_decode_fixed::<32>(&raw.vault_owner_hex).map_err(|e| bad(&e))?;
    // A persisted query key counts only with the vault owner's binding signature over it.
    let qauth = match (raw.qauth_ed448_pk_hex.as_deref(), raw.qauth_owner_sig_hex.as_deref()) {
        (None, None) => None,
        (Some(pk), Some(sig)) => {
            let pk = hex_decode_fixed::<ED448_PUBLIC_KEY_LEN>(pk).map_err(|e| bad(&e))?;
            let sig = hex_decode_fixed::<64>(sig).map_err(|e| bad(&e))?;
            ed25519_dalek::VerifyingKey::from_bytes(&vault_owner)
                .and_then(|owner| {
                    owner.verify_strict(
                        &qauth_key_bind_message(channel.as_array(), &pk),
                        &ed25519_dalek::Signature::from_bytes(&sig),
                    )
                })
                .map_err(|_| bad("query key is not bound by the vault owner"))?;
            Some((pk, sig))
        }
        _ => return Err(bad("query key without its binding signature")),
    };
    let entry = ChannelEntry {
        program,
        vault,
        channel,
        channel_id,
        vault_owner,
        vault_nonce: hex_decode_fixed::<32>(&raw.vault_nonce_hex).map_err(|e| bad(&e))?,
        vault_asset: hex_decode_fixed::<32>(&raw.vault_asset_hex).map_err(|e| bad(&e))?,
        vault_layer: raw.vault_layer,
        channel_state: state,
        verifier: channel_verifier(program.as_array(), vault.as_array(), &state)
            .map_err(|e| format!("bad PayChannel journal verifier: {e:?}"))?,
        highest_voucher: None,
        claimed_tick: raw.claimed_tick,
        bill_base_tick: raw.bill_base_tick.unwrap_or(raw.settled_tick),
        answered_fee: raw.answered_fee,
        last_seq: raw.last_seq,
        durable_answered_fee: raw.answered_fee,
        durable_last_seq: raw.last_seq,
        in_flight: 0,
        staged_unpaid: 0,
        qauth,
    };
    Ok(entry)
}

/// Crash-persistent registry of the channels this worker serves.
pub struct PayChannelRegistry {
    entries: BTreeMap<([u8; 32], [u8; 32]), ChannelEntry>,
    journal_path: Option<PathBuf>,
}

impl Default for PayChannelRegistry {
    fn default() -> Self {
        Self::new()
    }
}

impl PayChannelRegistry {
    pub fn new() -> Self {
        Self { entries: BTreeMap::new(), journal_path: None }
    }

    /// Open or create the crash-persistent registry at `path`. The snapshot carries no chain
    /// secrets beyond already-spent voucher preimages, but is still written mode `0600` because an
    /// unsettled preimage is money until the watcher lands it.
    pub fn open(path: impl Into<PathBuf>) -> Result<Self, String> {
        let path = path.into();
        let mut registry = Self { entries: BTreeMap::new(), journal_path: Some(path.clone()) };
        if path.exists() {
            let bytes = std::fs::read(&path).map_err(|e| format!("{}: {e}", path.display()))?;
            let snap: PayChannelSnapshot = serde_json::from_slice(&bytes)
                .map_err(|e| format!("{}: malformed PayChannel journal: {e}", path.display()))?;
            if snap.version != PAYCHANNEL_SNAPSHOT_VERSION {
                return Err(format!("{}: unsupported PayChannel journal version {}", path.display(), snap.version));
            }
            for raw in snap.entries {
                let highest_voucher_hex = raw.highest_voucher_hex.clone();
                let mut entry = decode_snapshot_entry(raw)?;
                if let Some(voucher_hex) = highest_voucher_hex {
                    let voucher_bytes = decode_hex_vec(&voucher_hex)?;
                    let voucher = MerkleTabVoucher::from_wire_bytes(&voucher_bytes)
                        .map_err(|e| format!("bad persisted PayChannel voucher: {e}"))?;
                    let frame = TabTickFrame {
                        tab_id: voucher.tab_id,
                        allowance_id: entry.channel_id,
                        tick: voucher.tick,
                        preimage: voucher.preimage,
                    };
                    entry
                        .verifier
                        .verify_tick_with_path(&frame, voucher.path())
                        .map_err(|e| format!("persisted PayChannel voucher does not verify: {e}"))?;
                    entry.highest_voucher = Some(voucher);
                }
                registry.entries.insert(key(entry.vault.as_array(), &entry.channel_id), entry);
            }
        } else {
            registry.persist()?;
        }
        Ok(registry)
    }

    /// Bind this in-memory registry to a journal path and write its current state.
    pub fn persist_to(&mut self, path: impl Into<PathBuf>) -> Result<(), String> {
        self.journal_path = Some(path.into());
        self.persist()
    }

    pub(crate) fn persist(&self) -> Result<(), String> {
        let Some(path) = &self.journal_path else { return Ok(()); };
        if let Some(parent) = path.parent().filter(|p| !p.as_os_str().is_empty()) {
            std::fs::create_dir_all(parent).map_err(|e| format!("{}: {e}", parent.display()))?;
        }
        let entries = self
            .entries
            .values()
            .map(snapshot_entry)
            .collect::<Result<Vec<_>, _>>()?;
        let snap = PayChannelSnapshot { version: PAYCHANNEL_SNAPSHOT_VERSION, entries };
        let bytes = serde_json::to_vec_pretty(&snap).map_err(|e| e.to_string())?;
        write_private_atomic(path, &bytes).map_err(|e| format!("{}: {e}", path.display()))
    }

    /// Register a channel after checking both accounts, their canonical PDAs, the worker payee,
    /// an open non-closing state, and the split/segment terms. `vault` and `channel` are the
    /// account addresses whose account records are passed in `vault_info` and `channel_info`.
    pub fn register(
        &mut self,
        program: &Address,
        worker: &Address,
        vault: &Address,
        vault_info: &AccountInfoSummary,
        channel: &Address,
        channel_info: &AccountInfoSummary,
        min_unit_price: u64,
    ) -> Result<ChannelVoucherResponse, String> {
        if vault_info.owner != *program {
            return Err(format!("vault account {vault} is owned by {}, not the payment program", vault_info.owner));
        }
        if channel_info.owner != *program {
            return Err(format!("channel account {channel} is owned by {}, not the payment program", channel_info.owner));
        }
        let vault_state = UserVault::unpack(&vault_info.data)
            .ok_or_else(|| format!("vault account {vault} is not a DRGUVLT1 UserVault"))?;
        let channel_state = PayChannel::unpack(&channel_info.data)
            .ok_or_else(|| format!("channel account {channel} is not a DRGPCHN1 PayChannel"))?;
        if vault_state.settle_dom != program.to_bytes() {
            return Err("vault belongs to another settlement program".into());
        }
        let owner = Address::new_from_array(vault_state.owner);
        let (vault_pda, vault_bump) = user_vault_pda(program, &owner, &vault_state.nonce);
        if vault_pda != *vault || vault_bump != vault_state.layer[0] {
            return Err(format!("account {vault} is not the canonical UserVault PDA of its owner and nonce"));
        }
        let (channel_pda, channel_bump) = pay_channel_pda(program, vault, &channel_state.channel_id);
        if channel_pda != *channel || channel_bump != channel_state.layer {
            return Err(format!("account {channel} is not the canonical PayChannel PDA of its vault and channel id"));
        }
        if channel_state.payee != worker.to_bytes() {
            return Err(format!("channel payee {} is not this worker {worker}", Address::new_from_array(channel_state.payee)));
        }
        if channel_state.close_requested || channel_state.close_requested_at != 0 {
            return Err("channel close has already been requested".into());
        }
        if channel_state.settled_tick >= channel_state.cap_ticks {
            return Err("channel is exhausted".into());
        }
        if channel_state.unit_price < min_unit_price {
            return Err(format!(
                "channel unit_price {} is below this worker's floor {min_unit_price}",
                channel_state.unit_price
            ));
        }
        let terms = channel_terms(&channel_state);
        terms.reservation().map_err(|e| format!("invalid channel terms: {e:?}"))?;
        if terms.split_bps > MAX_SPLIT_BPS
            || terms.split_recipient == vault.to_bytes()
            || terms.split_recipient == channel.to_bytes()
        {
            return Err("invalid channel split terms".into());
        }
        let verifier = channel_verifier(program.as_array(), vault.as_array(), &channel_state)
            .map_err(|e| format!("channel verifier: {e:?}"))?;
        let entry = ChannelEntry {
            program: *program,
            vault: *vault,
            channel: *channel,
            channel_id: channel_state.channel_id,
            vault_owner: vault_state.owner,
            vault_nonce: vault_state.nonce,
            vault_asset: vault_state.asset,
            vault_layer: vault_state.layer,
            claimed_tick: channel_state.settled_tick,
            bill_base_tick: channel_state.settled_tick,
            channel_state,
            verifier,
            highest_voucher: None,
            answered_fee: 0,
            last_seq: 0,
            durable_answered_fee: 0,
            durable_last_seq: 0,
            in_flight: 0,
            staged_unpaid: 0,
            qauth: None,
        };
        let k = key(vault.as_array(), &entry.channel_id);
        if self.entries.contains_key(&k) {
            return Err("channel is already registered on this worker".into());
        }
        if self.entries.len() >= MAX_PAY_CHANNELS {
            return Err("PayChannel registry capacity exceeded".into());
        }
        self.entries.insert(k, entry);
        if let Err(e) = self.persist() {
            self.entries.remove(&k);
            return Err(format!("channel verified but not persisted: {e}"));
        }
        let entry = self.entries.get(&k).expect("inserted channel");
        Ok(ChannelVoucherResponse {
            delta_ticks: 0,
            highest_tick: entry.highest_tick(),
            accrued_payout: entry.total_payout(),
        })
    }

    /// Admit one wire-encoded cold Merkle voucher, persist it, and return the cumulative state.
    pub fn admit_voucher_wire(&mut self, wire: &[u8]) -> Result<ChannelVoucherResponse, String> {
        let voucher = MerkleTabVoucher::from_wire_bytes(wire)
            .map_err(|e| format!("malformed Merkle PayWord voucher: {e}"))?;
        let k = self
            .entries
            .iter()
            .find_map(|(k, entry)| {
                let seg = entry.channel_state.segment(
                    entry.vault.as_array(),
                    entry.program.as_array(),
                    dreggference_wire::tab_voucher::merkle::keccak256_block104,
                );
                (voucher.tab_id == *entry.vault.as_array() && voucher.seg_id == seg.seg_id).then_some(*k)
            })
            .ok_or_else(|| "unknown PayChannel voucher segment".to_string())?;
        let entry = self.entries.get_mut(&k).expect("selected channel");
        let seg = entry.channel_state.segment(
            entry.vault.as_array(),
            entry.program.as_array(),
            dreggference_wire::tab_voucher::merkle::keccak256_block104,
        );
        voucher
            .verify(&seg, 0, &[0u8; 32])
            .map_err(|e| format!("Merkle PayWord voucher rejected: {e}"))?;
        let old_tick = entry.highest_tick();
        if voucher.tick < old_tick {
            return Err(format!("voucher tick {} is below the highest admitted tick {old_tick}", voucher.tick));
        }
        if voucher.tick == old_tick {
            return Ok(ChannelVoucherResponse {
                delta_ticks: 0,
                highest_tick: old_tick,
                accrued_payout: entry.total_payout(),
            });
        }
        let old_verifier = entry.verifier;
        let old_voucher = entry.highest_voucher;
        let frame = TabTickFrame {
            tab_id: voucher.tab_id,
            allowance_id: entry.channel_id,
            tick: voucher.tick,
            preimage: voucher.preimage,
        };
        entry
            .verifier
            .verify_tick_with_path(&frame, voucher.path())
            .map_err(|e| format!("Merkle PayWord voucher rejected: {e}"))?;
        entry.highest_voucher = Some(voucher);
        let staged_unpaid = std::mem::take(&mut entry.staged_unpaid);
        let response = ChannelVoucherResponse {
            delta_ticks: voucher.tick - old_tick,
            highest_tick: voucher.tick,
            accrued_payout: entry.total_payout(),
        };
        if let Err(e) = self.persist() {
            let entry = self.entries.get_mut(&k).expect("selected channel");
            entry.verifier = old_verifier;
            entry.highest_voucher = old_voucher;
            entry.staged_unpaid = staged_unpaid;
            return Err(format!("voucher verified but not persisted: {e}"));
        }
        Ok(response)
    }

    /// The registered channel whose account address is `channel`.
    pub(crate) fn entry_by_channel_mut(&mut self, channel: &[u8; 32]) -> Option<&mut ChannelEntry> {
        self.entries.values_mut().find(|e| e.channel.as_array() == channel)
    }

    /// Whether a channel at account address `channel` is registered.
    pub fn contains_channel(&self, channel: &[u8; 32]) -> bool {
        self.entries.values().any(|e| e.channel.as_array() == channel)
    }

    /// Make the current bill of the channel at `channel` the journaled one. Restores the
    /// previous journaled bill if the snapshot cannot be written.
    pub(crate) fn persist_bill(&mut self, channel: &[u8; 32]) -> Result<(), String> {
        let Some(entry) = self.entry_by_channel_mut(channel) else { return Ok(()); };
        let before = (entry.durable_answered_fee, entry.durable_last_seq);
        entry.durable_answered_fee = entry.answered_fee;
        entry.durable_last_seq = entry.last_seq;
        let res = self.persist();
        if res.is_err() {
            if let Some(entry) = self.entry_by_channel_mut(channel) {
                (entry.durable_answered_fee, entry.durable_last_seq) = before;
            }
        }
        res
    }

    /// Highest persisted voucher of `(vault, channel_id)`.
    pub fn highest_voucher(&self, vault: &[u8; 32], channel_id: &[u8; 32]) -> Option<MerkleTabVoucher> {
        self.entries.get(&key(vault, channel_id)).and_then(|e| e.highest_voucher)
    }

    /// Clone the watcher-visible state of every live channel.
    pub fn watch_items(&self) -> Vec<ChannelWatchItem> {
        self.entries
            .values()
            .map(|entry| ChannelWatchItem {
                vault: entry.vault.to_bytes(),
                channel_id: entry.channel_id,
                channel_address: entry.channel.to_bytes(),
                claimed_tick: entry.claimed_tick,
                close_requested: entry.channel_state.close_requested,
                close_requested_at: entry.channel_state.close_requested_at,
                highest_voucher: entry.highest_voucher,
            })
            .collect()
    }

    pub fn backlog(&self) -> Vec<ChannelBacklog> {
        self.entries
            .values()
            .map(|entry| ChannelBacklog {
                vault_hex: hex_encode(entry.vault.as_array()),
                channel_hex: hex_encode(entry.channel.as_array()),
                channel_id_hex: hex_encode(&entry.channel_id),
                claimed_tick: entry.claimed_tick,
                highest_tick: entry.highest_tick(),
                unit_price: entry.channel_state.unit_price,
                unclaimed_payout: entry.unclaimed_payout(),
                close_requested: entry.channel_state.close_requested,
                close_requested_at: entry.channel_state.close_requested_at,
                answered_fee: entry.answered_fee,
            })
            .collect()
    }

    /// Record the chain state observed or produced by a watcher pass. Never lowers the persisted
    /// highest voucher; `claimed_tick` is monotone.
    pub fn note_chain_state(
        &mut self,
        vault: &[u8; 32],
        channel_id: &[u8; 32],
        chain: &PayChannel,
    ) -> Result<(), String> {
        let Some(entry) = self.entries.get_mut(&key(vault, channel_id)) else { return Ok(()); };
        entry.channel_state.close_requested = chain.close_requested;
        entry.channel_state.close_requested_at = chain.close_requested_at;
        entry.channel_state.settled_tick = chain.settled_tick;
        entry.claimed_tick = entry.claimed_tick.max(chain.settled_tick);
        self.persist()
    }

    pub fn mark_settled(
        &mut self,
        vault: &[u8; 32],
        channel_id: &[u8; 32],
        settled_tick: u32,
    ) -> Result<(), String> {
        let Some(entry) = self.entries.get_mut(&key(vault, channel_id)) else { return Ok(()); };
        entry.claimed_tick = entry.claimed_tick.max(settled_tick);
        entry.channel_state.settled_tick = entry.channel_state.settled_tick.max(settled_tick);
        self.persist()
    }

}

pub(crate) fn decode_hex_vec(hex: &str) -> Result<Vec<u8>, String> {
    let clean = hex.strip_prefix("0x").unwrap_or(hex);
    if clean.len() % 2 != 0 {
        return Err("odd-length hex".into());
    }
    (0..clean.len() / 2)
        .map(|i| u8::from_str_radix(&clean[2 * i..2 * i + 2], 16).map_err(|e| e.to_string()))
        .collect()
}

/// What one submitted `SETTLE_PAY_CHANNEL` did, as the channel's tick numbers count it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ChannelSettlementReport {
    pub before_tick: u32,
    pub settled_tick: u32,
    pub claimed_ticks: u32,
    pub payout: u64,
    pub signature: String,
}

/// Submit `voucher` as one `SETTLE_PAY_CHANNEL` for the channel at `(vault, channel_id)`. The
/// worker keypair pays transaction fees; a releaseless settlement is permissionless and still
/// pays only the payee/split/treasury recorded by the channel and config.
pub fn submit_channel_settlement<C: ChainClient>(
    chain: &mut C,
    program: &Address,
    worker: &dyn Signer,
    vault_address: &Address,
    channel_id: &[u8; 32],
    voucher: &MerkleTabVoucher,
) -> Result<ChannelSettlementReport, String> {
    let vault_data = chain
        .get_account_data(vault_address)
        .map_err(|e| e.to_string())?
        .ok_or_else(|| format!("UserVault {vault_address} missing on chain"))?;
    let vault = UserVault::unpack(&vault_data).ok_or_else(|| format!("UserVault {vault_address} does not decode"))?;
    let channel_address = pay_channel_pda(program, vault_address, channel_id).0;
    let channel_data = chain
        .get_account_data(&channel_address)
        .map_err(|e| e.to_string())?
        .ok_or_else(|| format!("PayChannel {channel_address} missing on chain"))?;
    let channel = PayChannel::unpack(&channel_data)
        .ok_or_else(|| format!("PayChannel {channel_address} does not decode"))?;
    if channel.payee != worker.pubkey().to_bytes() {
        return Err(format!("channel payee {} is not this worker", Address::new_from_array(channel.payee)));
    }
    if voucher.tick <= channel.settled_tick {
        return Ok(ChannelSettlementReport {
            before_tick: channel.settled_tick,
            settled_tick: channel.settled_tick,
            claimed_ticks: 0,
            payout: 0,
            signature: String::new(),
        });
    }
    let cfg = chain.fetch_config(program).map_err(|e| e.to_string())?;
    let token = if vault.asset == NATIVE_SOL_MINT {
        None
    } else {
        let mint = Address::new_from_array(vault.asset);
        let token_program = chain
            .get_account_owner(&mint)
            .map_err(|e| e.to_string())?
            .ok_or_else(|| format!("vault mint {mint} missing"))?;
        Some(TabToken { mint, token_program })
    };
    let pays = |recipient: &[u8; 32]| {
        let recipient = Address::new_from_array(*recipient);
        token.map_or(recipient, |token| derive_ata(&recipient, &token.mint, &token.token_program))
    };
    let payees = ChannelPayees {
        owner: Address::new_from_array(vault.owner),
        payee: pays(&channel.payee),
        treasury: pays(&cfg.builder_treasury),
        split: (channel.split_bps != 0).then(|| pays(&channel.split_recipient)),
        payee_authority: Address::new_from_array(channel.payee),
    };
    let args = SettleChannelArgs::new(voucher.tick, voucher.preimage, None, voucher.path())
        .ok_or_else(|| "voucher Merkle path is too long".to_string())?;
    let ix = ix_settle_pay_channel(program, vault_address, channel_id, &payees, &args, token);
    let before = channel.settled_tick;
    let tx = chain
        .send_and_confirm(&[ix], worker, &[worker])
        .map_err(|e| e.to_string())?;
    let claimed_ticks = voucher.tick - before;
    Ok(ChannelSettlementReport {
        before_tick: before,
        settled_tick: voucher.tick,
        claimed_ticks,
        payout: u64::from(claimed_ticks).saturating_mul(channel.unit_price),
        signature: tx.signature,
    })
}

/// Whether a watcher should pay chain fees for this channel now: either the owner started the
/// close clock or the unsettled payout reached `threshold`.
pub fn channel_settlement_due(channel: &PayChannel, highest_tick: u32, threshold: u64) -> bool {
    highest_tick > channel.settled_tick
        && (channel.close_requested
            || u64::from(highest_tick - channel.settled_tick).saturating_mul(channel.unit_price) >= threshold)
}

/// One watcher pass over every channel of `registry` paying `payee`: read each channel from the
/// chain, record its close/settled state, and settle the highest persisted voucher of each channel
/// whose owner started the close clock or whose unsettled payout reached `threshold`
/// ([`channel_settlement_due`]). Returns the number of channels settled.
pub fn settle_due_channels<C: ChainClient>(
    registry: &std::sync::Mutex<PayChannelRegistry>,
    chain: &mut C,
    program: &Address,
    payee: &dyn Signer,
    threshold: u64,
) -> usize {
    let lock = || registry.lock().unwrap_or_else(|e| e.into_inner());
    let items = lock().watch_items();
    let mut settled = 0usize;
    for item in items {
        let channel_address = Address::new_from_array(item.channel_address);
        let data = match chain.get_account_data(&channel_address) {
            Ok(Some(data)) => data,
            Ok(None) => continue,
            Err(e) => {
                eprintln!("[paychannel] watcher read {channel_address}: {e}");
                continue;
            }
        };
        let Some(chain_state) = PayChannel::unpack(&data) else { continue; };
        let (vault, channel_id) = (item.vault, item.channel_id);
        if let Err(e) = lock().note_chain_state(&vault, &channel_id, &chain_state) {
            eprintln!("[paychannel] chain state of {channel_address} not persisted: {e}");
        }
        let Some(voucher) = item.highest_voucher else { continue; };
        if !channel_settlement_due(&chain_state, voucher.tick, threshold) {
            continue;
        }
        match submit_channel_settlement(chain, program, payee, &Address::new_from_array(vault), &channel_id, &voucher) {
            Ok(rep) if rep.claimed_ticks != 0 => {
                if let Err(e) = lock().mark_settled(&vault, &channel_id, rep.settled_tick) {
                    eprintln!("[paychannel] settlement of {channel_address} landed but was not persisted: {e}");
                }
                settled += 1;
            }
            Ok(_) => {}
            Err(e) => eprintln!("[paychannel] settlement of {channel_address} failed: {e}"),
        }
    }
    settled
}

/// Derive the segment id a watcher/endpoint expects for `(vault, channel_id)` on `program`.
/// The terms a PayChannel account was opened under, read back from its on-chain state.
fn channel_terms(ch: &PayChannel) -> ChannelTerms {
    ChannelTerms {
        channel_id: ch.channel_id,
        payee: ch.payee,
        seg_root: ch.seg_root,
        release_commit: ch.release_commit,
        split_recipient: ch.split_recipient,
        unit_price: ch.unit_price,
        cap_ticks: ch.cap_ticks,
        split_bps: ch.split_bps,
        log2_len: ch.log2_len,
        log2_chains: ch.log2_chains,
    }
}

pub fn expected_channel_seg_id(program: &Address, vault: &Address, channel_id: &[u8; 32]) -> [u8; 32] {
    channel_seg_id(
        program.as_array(),
        vault.as_array(),
        channel_id,
        dreggference_wire::tab_voucher::merkle::keccak256_block104,
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use dreggference_wire::pay_channel::channel_payer;

    #[test]
    fn registry_registers_admits_and_reloads_cold_voucher() {
        let program = Address::new_from_array([3; 32]);
        let worker = Address::new_from_array([4; 32]);
        let owner = Address::new_from_array([5; 32]);
        let nonce = [6u8; 32];
        let channel_id = [7u8; 32];
        let (vault, vault_bump) = user_vault_pda(&program, &owner, &nonce);
        let vault_state = UserVault::opened(
            owner.to_bytes(), nonce, [0u8; 32], 0, program.to_bytes(), 1_000, [vault_bump, 0],
        )
        .unwrap();
        let mut vault_data = vec![0u8; UserVault::LEN];
        vault_state.pack(&mut vault_data).unwrap();
        let (channel, channel_bump) = pay_channel_pda(&program, &vault, &channel_id);
        let (mut payer, seg_root) = channel_payer(
            program.as_array(), vault.as_array(), &channel_id, 0, 2, 4, [9u8; 32],
        )
        .unwrap();
        let channel_state = PayChannel {
            channel_id,
            payee: worker.to_bytes(),
            seg_root,
            release_commit: [1; 32],
            split_recipient: [0; 32],
            unit_price: 3,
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
        channel_state.pack(&mut channel_data).unwrap();
        let info = |data: Vec<u8>| AccountInfoSummary {
            owner: program,
            lamports: 1_000_000,
            executable: false,
            data,
        };
        let dir = std::env::temp_dir().join(format!("paychannel-registry-{}", std::process::id()));
        let path = dir.join("channels.json");
        let mut registry = PayChannelRegistry::open(&path).unwrap();
        registry
            .register(&program, &worker, &vault, &info(vault_data), &channel, &info(channel_data), 1)
            .unwrap();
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
        let ack = registry.admit_voucher_wire(&wire[..len]).unwrap();
        assert_eq!(ack.highest_tick, 1);
        drop(registry);
        let reloaded = PayChannelRegistry::open(&path).unwrap();
        assert_eq!(reloaded.highest_voucher(vault.as_array(), &channel_id), Some(voucher));
        let _ = std::fs::remove_file(&path);
        let _ = std::fs::remove_dir(&dir);
    }

    #[test]
    fn voucher_snapshot_roundtrip_preserves_highest() {
        let program = Address::new_from_array([3; 32]);
        let worker = Address::new_from_array([4; 32]);
        let vault = Address::new_from_array([5; 32]);
        let channel_id = [7u8; 32];
        let (mut payer, seg_root) = channel_payer(
            program.as_array(), vault.as_array(), &channel_id, 2, 2, 16, [9u8; 32],
        )
        .unwrap();
        let ch = PayChannel {
            channel_id,
            payee: worker.to_bytes(),
            seg_root,
            release_commit: [1; 32],
            split_recipient: [0; 32],
            unit_price: 3,
            close_requested_at: 0,
            cap_ticks: 16,
            settled_tick: 0,
            split_bps: 0,
            log2_len: 2,
            log2_chains: 2,
            close_requested: false,
            layer: 255,
        };
        let mut verifier = channel_verifier(program.as_array(), vault.as_array(), &ch).unwrap();
        let mut vouchers = Vec::new();
        for _ in 0..3 {
            let tick = payer.next_tick().unwrap();
            verifier.verify_tick_with_path(&tick.frame, tick.path()).unwrap();
            vouchers.push(verifier.cold_voucher().unwrap());
        }
        let voucher = vouchers[2];
        let mut bytes = [0u8; MERKLE_VOUCHER_MAX_WIRE_BYTES];
        let len = voucher.write_wire_bytes(&mut bytes);
        assert_eq!(MerkleTabVoucher::from_wire_bytes(&bytes[..len]).unwrap(), voucher);
        assert_eq!(voucher.tick, 3);
    }
}
