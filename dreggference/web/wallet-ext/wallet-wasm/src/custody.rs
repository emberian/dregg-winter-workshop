// SPDX-License-Identifier: AGPL-3.0-or-later
//! Typed calls of the seven-instruction Solana vault. Review and signing both
//! compile the transaction from the same accounts and the wallet's own pins.
extern crate alloc;
use alloc::{format, string::String, vec, vec::Vec};
use dsig_solana_wire::{bridge_vault as v, keccak::{HostKeccak256 as H, Keccak256Oracle as _}, semvm::last_proof::CHECKED};
use zeroize::Zeroize as _;
use crate::engine::slot_encrypt::{
    L1WindowEpoch, L1WindowKeys, SingleUseTicketColumn, l1_entry_header, l1_window_of_slot,
    l1_window_payload_overhead, l1_window_slab_ticket, seal_l1_window_ticket,
};
use crate::intent::{Effect, Pins, info, pinned, warn};
use crate::json::{Bytes, Hex, Num};
use crate::node::{custody_transaction, derived, with_bump};
use crate::sealed::Column;
use crate::solana::{ASSOCIATED, SYSTEM, TOKEN, TOKEN_2022, base58, sol, units};

type Key = [u8; 32];
type H32 = Hex<32>;

const FEE_LABEL: &str = "Forced entry fee";

#[inline(never)]
fn word(b: &[u8], at: usize) -> u64 {
    u64::from_le_bytes(b[at..at + 8].try_into().unwrap())
}

#[inline(never)]
fn key32(b: &[u8], at: usize) -> Key {
    b[at..at + 32].try_into().unwrap()
}

#[inline(never)]
fn metas(s: &[v::V3AccountMeta]) -> Vec<v::V3AccountMeta> {
    s.to_vec()
}

#[inline(never)]
fn raw_bytes(s: &[u8]) -> Vec<u8> {
    s.to_vec()
}

#[inline(never)]
fn pda(key: &Key, program: &Key, tag: &[u8], seed: &[u8]) -> Key {
    derived(&[tag, key, seed], program)
}

/// Zero-copy validated view over a 424-byte `VaultV3` account using `dsig_solana_wire` offsets.
pub(crate) struct VaultView<'a>(&'a [u8]);

impl<'a> VaultView<'a> {
    #[inline(never)]
    pub(crate) fn parse(pins: &Pins, raw: &'a [u8]) -> Result<(Key, Key, Self), String> {
        let program = pinned(pins.bridge, "bridge")?.0;
        let key = pinned(pins.vault, "vault")?.0;
        if raw.len() != v::VAULT_V3_LEN || &raw[..8] != v::VAULT_SEED || raw[v::V3_FROZEN] > 1 {
            return Err("invalid V3 vault".into());
        }
        let forced_fee = word(raw, v::V3_FORCED_FEE) & 0x00ff_ffff_ffff_ffff;
        let seal_window_log2 = raw[v::V3_SEAL_WINDOW_LOG2];
        if forced_fee > v::MAX_FORCED_FEE_V3 || seal_window_log2 > v::MAX_SEAL_WINDOW_LOG2_V3 {
            return Err("invalid V3 vault".into());
        }
        let a = Self(raw);
        if a.consumed_seq() > a.inbox_seq()
            || with_bump(&[v::VAULT_SEED, &raw[v::V3_AUTHORITY..v::V3_AUTHORITY + 32], &raw[v::V3_NAMESPACE..v::V3_NAMESPACE + 32]], &program)
                != (key, raw[v::V3_BUMP])
        {
            return Err("not the pinned vault".into());
        }
        Ok((program, key, a))
    }

    fn epoch(&self) -> u64 { word(self.0, v::V3_EPOCH) }
    fn batch_seq(&self) -> u64 { word(self.0, v::V3_BATCH_SEQ) }
    fn inbox_seq(&self) -> u64 { word(self.0, v::V3_INBOX_SEQ) }
    pub(crate) fn consumed_seq(&self) -> u64 { word(self.0, v::V3_CONSUMED_SEQ) }
    fn last_settle_slot(&self) -> u64 { word(self.0, v::V3_LAST_SETTLE_SLOT) }
    fn wind_slots(&self) -> u64 { word(self.0, v::V3_WIND_SLOTS) }
    pub(crate) fn sol_reserve(&self) -> u64 { word(self.0, v::V3_SOL_RESERVE) }
    pub(crate) fn frozen(&self) -> bool { self.0[v::V3_FROZEN] == 1 }
    fn forced_fee(&self) -> u64 { word(self.0, v::V3_FORCED_FEE) & 0x00ff_ffff_ffff_ffff }
    /// The members read a sealed entry by its window of 64 slots where the vault asks for no other.
    fn seal_window_log2(&self) -> u8 { match self.0[v::V3_SEAL_WINDOW_LOG2] { 0 => 6, k => k } }
    fn decider_program(&self) -> Key { key32(self.0, v::V3_DECIDER_PROGRAM) }
    pub(crate) fn escape_vk_hash(&self) -> Key { key32(self.0, v::V3_ESCAPE_VK_HASH) }
    fn epoch_enc_key_hash(&self) -> Key { key32(self.0, v::V3_EPOCH_ENC_KEY_HASH) }
    pub(crate) fn state_root(&self) -> Key { key32(self.0, v::V3_STATE_ROOT) }
}

record! {
    pub struct Head {
        epoch: Num, epoch_enc_key_hash: H32, seal_window_log2: u8, inbox_seq: Num, consumed_seq: Num,
        batch_seq: Num, frozen: bool, state_root: H32, decider: H32,
        inbox: H32, outbox: H32,
    }
}

/// The PDAs for record number `seq`, or for the next inbox record by default.
pub fn head(pins: &Pins, raw: &[u8], seq: Option<Num>) -> Result<Head, String> {
    let (program, key, a) = VaultView::parse(pins, raw)?;
    let s = seq.unwrap_or(Num(a.inbox_seq())).0.to_le_bytes();
    Ok(Head {
        epoch: Num(a.epoch()), epoch_enc_key_hash: Hex(a.epoch_enc_key_hash()),
        seal_window_log2: a.seal_window_log2(), inbox_seq: Num(a.inbox_seq()),
        consumed_seq: Num(a.consumed_seq()), batch_seq: Num(a.batch_seq()), frozen: a.frozen(),
        state_root: Hex(a.state_root()), decider: Hex(a.decider_program()),
        inbox: Hex(pda(&key, &program, v::INBOX_V3_SEED, &s)),
        outbox: Hex(pda(&key, &program, v::OUTBOX_V3_SEED, &s)),
    })
}

/// Seal a forced kind-3 L1 entry to the ticket of its clock window (`slot >> seal_window_log2`).
/// `key` is the canonical `SSQWKEY1` preimage of `l1_window_key_hash(&L1WindowKeys)`:
/// `"SSQWKEY1" || epoch_le8 || threshold_le8 || seats_le8 || tickets_log2 || slabs_log2 || first_slab_le8 || seed (32) || roots (32 * seats)`.
/// Only the PDA of an enqueue uses the sequence; sealing binds the vault, epoch, clock window, and 112-byte entry header.
#[allow(clippy::too_many_arguments)]
pub fn seal(
    pins: &Pins,
    raw: &[u8],
    key: &[u8],
    slot: u64,
    columns: &[Column],
    payer: Key,
    plaintext: &[u8],
    random: &Key,
) -> Result<Vec<Bytes>, String> {
    let (_, address, a) = VaultView::parse(pins, raw)?;
    let k = a.seal_window_log2();
    if *random == [0; 32] { return Err("missing randomness".into()); }
    let invalid = "invalid window epoch key";
    if a.frozen() || key.len() < 74 || !key.starts_with(b"SSQWKEY1") || word(key, 8) != a.epoch() {
        return Err("frozen vault or wrong epoch".into());
    }
    let threshold = u32::try_from(word(key, 16)).map_err(|_| invalid)?;
    let n = word(key, 24);
    if !(4..=2048).contains(&n) || key.len() != 74 + 32 * n as usize {
        return Err(invalid.into());
    }
    let tickets_log2 = key[32];
    let slabs_log2 = key[33];
    let first_slab = u32::try_from(word(key, 34)).map_err(|_| invalid)?;
    let seed = key32(key, 42);
    let mut roots = Vec::with_capacity(n as usize);
    let mut at = 74;
    while at < key.len() {
        roots.push(key32(key, at));
        at += 32;
    }
    let keys = L1WindowKeys {
        seed,
        epoch: a.epoch(),
        threshold,
        tickets_log2,
        slabs_log2,
        first_slab,
        roots,
    };
    let w_epoch = L1WindowEpoch::new(keys).map_err(|_| invalid)?;
    if w_epoch.key_hash() != a.epoch_enc_key_hash() {
        return Err("epoch key does not match the vault".into());
    }
    let overhead = l1_window_payload_overhead(n as usize, threshold as usize);
    let max_plain = v::MAX_INBOX_V3_PAYLOAD.saturating_sub(overhead);
    // What one entry does not hold goes in several of the same window, each a piece with the digest of the whole (the runtime's `forced_windows::messages`).
    let most = max_plain.checked_sub(42).ok_or(invalid)?;
    let all = if plaintext.len() <= max_plain { 1 } else { plaintext.len().div_ceil(most) };
    if plaintext.is_empty() || all > MOST_PIECES {
        return Err(format!("an inbox message must hold 1 to {} bytes", most * MOST_PIECES));
    }
    let window = l1_window_of_slot(slot, k);
    let (slab_id, ticket_j) = l1_window_slab_ticket(window, tickets_log2).ok_or("window out of range")?;
    let mut cols = Vec::with_capacity(columns.len());
    for c in columns {
        if c.path.0.len() % 32 != 0 {
            return Err("invalid window column path".into());
        }
        cols.push(SingleUseTicketColumn {
            member: c.member,
            slab_id,
            ticket_j,
            u_bytes: c.key.0.clone(),
            path: c.path.0.as_chunks::<32>().0.to_vec(),
        });
    }
    let ticket = w_epoch.ticket(window, &cols).map_err(|_| "invalid window ticket columns")?;
    let header = l1_entry_header(&SYSTEM, 0, &payer, &payer, v::INBOX_KIND_FORCED_EPOCH_ENVELOPE, 0);
    let of = H.keccak256_slices(&[b"SSQPIECE", plaintext]);
    (0..all).map(|i| {
        let piece = if all == 1 { plaintext.to_vec() } else {
            let bytes = &plaintext[i * most..plaintext.len().min((i + 1) * most)];
            [&b"SSQPIECE"[..], &of, &[i as u8, all as u8], bytes].concat()
        };
        // Each is sealed with randomness of its own.
        let random = H.keccak256_slices(&[b"SSQ piece", random, &[i as u8]]);
        let (payload, mut tape) = seal_l1_window_ticket(&ticket, &address, &header, &piece, &random).map_err(|_| invalid)?;
        tape.zeroize();
        Ok(Bytes(payload))
    }).collect()
}

/// The entries that one message may take.
const MOST_PIECES: usize = 8;

choice! {
    #[derive(Clone, Debug)]
    pub enum Operation {
        /// `seq`: its number in the queue, where others of the same message go before it.
        Force { envelope: Bytes, slot: Num, seq: Option<Num> },
        /// A single paid instruction for this ledger, signed by its payer through the inbox.
        PostProgram { program: H32, message: Bytes, amount: Num },
        Deposit { to: H32, amount: Num, mint: H32, decimals: u8 },
        Claim { batch: Num, index: Num, outbox: Bytes, mint: H32, recipient: H32, amount: Num, decimals: u8, siblings: [H32; 11] },
        Close { seq: Num, record: Bytes },
        Reclaim { seq: Num, record: Bytes, slot: Num },
        Escape { receipt: H32, owner: H32, data: Bytes, slot: Num },
    }
}

record! {
    #[derive(Clone, Debug)]
    pub struct Custody {
        vault: Bytes,
        pub blockhash: H32,
        operation: Operation,
        /// SPL source or destination. Defaults to the owner's associated account.
        token_account: Option<H32>,
        token_2022: Option<bool>,
    }
}

pub struct Built {
    pub wire: Bytes,
    pub effects: Vec<Effect>,
}

impl Custody {
    #[inline(never)]
    fn token_account_of(&self, owner: &Key, mint: &Key, token: &Key) -> Key {
        match self.token_account {
            Some(x) => x.0,
            None => derived(&[owner, token, mint], &ASSOCIATED),
        }
    }

    #[inline(never)]
    fn value_text(&self, mint: Key, amount: u64, decimals: u8) -> Result<String, String> {
        if mint != SYSTEM { return Ok(format!("{} of mint {}", units(amount, decimals), base58(&mint))); }
        if decimals != 0 || self.token_account.is_some() || self.token_2022 == Some(true) {
            return Err("unexpected token fields for SOL".into());
        }
        Ok(sol(amount))
    }

    pub fn build(&self, pins: &Pins, payer: Key) -> Result<Built, String> {
        use Operation::*;
        let (program, key, a) = VaultView::parse(pins, &self.vault.0)?;
        let token = if self.token_2022 == Some(true) { TOKEN_2022 } else { TOKEN };
        let wind = |slot: Num| -> Result<(), String> {
            if a.frozen() || slot.0.saturating_sub(a.last_settle_slot()) > a.wind_slots() { Ok(()) }
            else { Err("the vault is live and still within its settlement window".into()) }
        };
        let mut effects = vec![info("Solana vault", base58(&key))];
        let (accounts, data): (Vec<v::V3AccountMeta>, Vec<u8>) = match &self.operation {
            Force { .. } | PostProgram { .. } | Deposit { .. } => {
                let inbox_seq = match &self.operation {
                    Force { seq: Some(n), .. } if n.0 >= a.inbox_seq() && n.0 - a.inbox_seq() < MOST_PIECES as u64 => n.0,
                    Force { seq: Some(_), .. } => return Err("not a next number of the inbox".into()),
                    _ => a.inbox_seq(),
                };
                if a.frozen() || inbox_seq == u64::MAX { return Err("the inbox is closed".into()); }
                let inbox = pda(&key, &program, v::INBOX_V3_SEED, &inbox_seq.to_le_bytes());
                let (mint, amount, decimals, to, kind, payload) = match &self.operation {
                    Force { envelope, slot, .. } => {
                        let k = a.seal_window_log2();
                        let min_len = l1_window_payload_overhead(4, 2) + 1;
                        if envelope.0.len() < min_len || envelope.0.len() > v::MAX_INBOX_V3_PAYLOAD {
                            return Err("invalid window envelope".into());
                        }
                        let window = word(&envelope.0, 0);
                        let epoch = word(&envelope.0, 8);
                        if epoch != a.epoch() || window != l1_window_of_slot(slot.0, k) {
                            return Err("wrong epoch or clock window".into());
                        }
                        effects.push(warn("Force inclusion", format!(
                            "Post {} encrypted bytes for epoch {}, window {}. Your address will be public. The action may already have reached the node.",
                            envelope.0.len(), a.epoch(), window
                        )));
                        (SYSTEM, 0, 0, payer, v::INBOX_KIND_FORCED_EPOCH_ENVELOPE, envelope.0.as_slice())
                    }
                    PostProgram { program, message, amount } => {
                        if word(a.0, v::V3_LAG_SLOTS) & v::VAULT_FLAG_ALLOW_FORCED_PUBLIC_TX == 0
                            || amount.0 == 0 || message.0.len() > v::MAX_INBOX_V3_PAYLOAD {
                            return Err("no paid program entry".into());
                        }
                        crate::solana::posted(&message.0, pins, &payer, &program.0, &mut effects)?;
                        (SYSTEM, amount.0, 0, payer, v::INBOX_KIND_FORCED_PUBLIC_TX, message.0.as_slice())
                    }
                    Deposit { to, amount, mint, decimals } => {
                        if amount.0 == 0 { return Err("empty deposit".into()); }
                        (mint.0, amount.0, *decimals, to.0, v::INBOX_KIND_DEPOSIT, &[][..])
                    }
                    _ => unreachable!(),
                };
                let text = self.value_text(mint, amount, decimals)?;
                if amount > 0 { effects.push(warn("Deposit", format!("{text} to {}", base58(&to)))); }
                effects.push(warn("You pay rent", format!("Inbox record {} ({} bytes), refundable to {}", inbox_seq, v::INBOX_V3_HEADER_LEN + payload.len(), base58(&payer))));
                if kind != v::INBOX_KIND_DEPOSIT && a.forced_fee() != 0 {
                    effects.push(warn(FEE_LABEL, format!("{} paid to closer", sol(a.forced_fee()))));
                }
                let accts = if mint == SYSTEM {
                    a.sol_reserve().checked_add(amount).ok_or("SOL reserve overflow")?;
                    metas(&v::enqueue_sol_v3_accounts(payer, key, inbox, SYSTEM))
                } else {
                    let source = self.token_account_of(&payer, &mint, &token);
                    effects.push(warn("Token source", format!("{} (you also fund the reserve account if new)", base58(&source))));
                    metas(&v::enqueue_spl_v3_accounts(payer, key, inbox, SYSTEM, source, mint, pda(&key, &program, v::RESERVE_V3_SEED, &mint), token))
                };
                let mut data = raw_bytes(&v::encode_enqueue_v3_header(&mint, amount, &payer, &to, kind, decimals));
                data.extend_from_slice(payload);
                (accts, data)
            }
            Claim { batch, index, outbox, mint, recipient, amount, decimals, siblings } => {
                let ob = &outbox.0;
                if ob.len() != v::OUTBOX_V3_LEN || &ob[..8] != v::OUTBOX_V3_SEED {
                    return Err("invalid outbox".into());
                }
                let exits_count = word(ob, v::OUTBOX_V3_EXITS_COUNT);
                let claimed_count = word(ob, v::OUTBOX_V3_CLAIMED_COUNT);
                let idx = index.0 as usize;
                let claimed = idx < v::MAX_EXITS_V3 && (ob[v::OUTBOX_V3_BITMAP + (idx >> 3)] >> (idx & 7)) & 1 != 0;
                if batch.0 >= a.batch_seq() || exits_count > v::MAX_EXITS_V3 as u64 || index.0 >= exits_count
                    || claimed_count >= exits_count || claimed {
                    return Err("no outstanding exit at that index".into());
                }
                let x = v::ExitV3 { mint: mint.0, recipient: recipient.0, amount: amount.0, decimals: u64::from(*decimals), call_hash: SYSTEM };
                let path = siblings.map(|h| h.0);
                let leaf = v::exit_v3_leaf(&H, &key, index.0, &x);
                if v::exit_v3_root_of_path(&H, leaf, index.0, &path) != key32(ob, v::OUTBOX_V3_MERKLE_ROOT) {
                    return Err("exit proof does not match the outbox".into());
                }
                let opener = key32(ob, v::OUTBOX_V3_OPENER);
                let dest = if x.recipient == v::SETTLER_SENTINEL_V3 { opener } else { x.recipient };
                let record = pda(&key, &program, v::OUTBOX_V3_SEED, &batch.0.to_le_bytes());
                let accts = if x.mint == SYSTEM {
                    metas(&v::claim_exit_sol_v3_accounts(key, record, dest, opener))
                } else {
                    metas(&v::claim_exit_spl_v3_accounts(key, record, self.token_account_of(&dest, &x.mint, &token), opener, pda(&key, &program, v::RESERVE_V3_SEED, &x.mint), x.mint, token))
                };
                effects.push(info("Claim exit", format!("{} to {} from batch {}, exit {}", self.value_text(x.mint, x.amount, *decimals)?, base58(&dest), batch.0, index.0)));
                (accts, raw_bytes(&v::encode_claim_exit_v3(batch.0, index.0, &x, &path)))
            }
            Close { seq, record } | Reclaim { seq, record, .. } => {
                let rec = &record.0;
                if rec.len() < v::INBOX_V3_HEADER_LEN || rec.len() > v::INBOX_V3_HEADER_LEN + v::MAX_INBOX_V3_PAYLOAD
                    || &rec[..8] != v::INBOX_V3_SEED || rec[133..136] != [0; 3] {
                    return Err("invalid inbox record".into());
                }
                let r_seq = word(rec, v::INBOX_V3_SEQ);
                let payload = &rec[v::INBOX_V3_PAYLOAD..];
                if r_seq != seq.0 || r_seq >= a.inbox_seq() || key32(rec, v::INBOX_V3_PAYLOAD_HASH) != v::inbox_payload_hash_v3(&H, payload) {
                    return Err("wrong inbox record or payload".into());
                }
                let r_mint = key32(rec, v::INBOX_V3_MINT);
                let r_amount = word(rec, v::INBOX_V3_AMOUNT);
                let r_refund = key32(rec, v::INBOX_V3_REFUND_TO);
                let r_kind = u32::from_le_bytes(rec[v::INBOX_V3_KIND_AND_DECIMALS..v::INBOX_V3_KIND_AND_DECIMALS + 4].try_into().unwrap());
                let r_decimals = rec[v::INBOX_V3_KIND_AND_DECIMALS + 4];
                let inbox = pda(&key, &program, v::INBOX_V3_SEED, &r_seq.to_le_bytes());
                let refund_b58 = base58(&r_refund);
                effects.push(info("Return rent", format!("Record {r_seq} to {refund_b58}")));
                let fee = if r_kind == v::INBOX_KIND_DEPOSIT { 0 } else { a.forced_fee() };
                if let Reclaim { slot, .. } = self.operation {
                    if fee != 0 { effects.push(info(FEE_LABEL, format!("{} back to {refund_b58}", sol(fee)))); }
                    wind(slot)?;
                    if r_seq < a.consumed_seq() { return Err("already consumed".into()); }
                    effects.push(warn("Freeze and refund", format!("{} to {refund_b58}", self.value_text(r_mint, r_amount, r_decimals)?)));
                    let accts = if r_mint == SYSTEM {
                        metas(&v::reclaim_unconsumed_sol_v3_accounts(key, inbox, r_refund))
                    } else {
                        metas(&v::reclaim_unconsumed_spl_v3_accounts(key, inbox, r_refund, pda(&key, &program, v::RESERVE_V3_SEED, &r_mint), r_mint, self.token_account_of(&r_refund, &r_mint, &token), token))
                    };
                    (accts, raw_bytes(&v::encode_reclaim_unconsumed_inbox_v3()))
                } else {
                    if r_seq >= a.consumed_seq() { return Err("not yet consumed".into()); }
                    if fee != 0 { effects.push(info(FEE_LABEL, format!("{} to you", sol(fee)))); }
                    (metas(&v::close_consumed_inbox_v3_accounts(key, inbox, r_refund, payer)), raw_bytes(&v::encode_close_consumed_inbox_v3()))
                }
            }
            Escape { receipt, owner, data, slot } => {
                wind(*slot)?;
                let d = &data.0;
                if d.len() < v::VERIFIED_RECEIPT_V3_MIN_LEN || owner.0 != a.decider_program() || word(d, 0) != CHECKED
                    || d[136..168] != key || d[168..200] != a.state_root() || d[312..448] != [0; 136]
                    || v::escape_vk_hash_v3(&H, &owner.0, &key32(d, 8), &key) != a.escape_vk_hash() {
                    return Err("invalid escape receipt for this vault and state".into());
                }
                let mint = key32(d, 232);
                let dest = key32(d, 264);
                let decimals = u8::try_from(word(d, 296)).map_err(|_| "invalid decimals")?;
                let amount = word(d, 304);
                let nullifier = pda(&key, &program, v::ESCAPE_SEED, &d[200..232]);
                effects.push(warn("Freeze and escape", format!("{} to {}. You fund the nullifier account.", self.value_text(mint, amount, decimals)?, base58(&dest))));
                let accts = if mint == SYSTEM {
                    metas(&v::escape_frozen_sol_v3_accounts(payer, key, receipt.0, nullifier, dest, SYSTEM))
                } else {
                    metas(&v::escape_frozen_spl_v3_accounts(payer, key, receipt.0, nullifier, self.token_account_of(&dest, &mint, &token), SYSTEM, pda(&key, &program, v::RESERVE_V3_SEED, &mint), mint, token))
                };
                (accts, raw_bytes(&v::encode_escape_frozen_v3()))
            }
        };
        effects.push(warn("Network fee", "0.000005 SOL"));
        let wire = custody_transaction(&payer, &self.blockhash.0, program, &accounts, data);
        if wire.0.len() > if wire.0[0] == 0x81 { 4096 } else { 1232 } { return Err("oversized transaction".into()); }
        Ok(Built { wire, effects })
    }
}
