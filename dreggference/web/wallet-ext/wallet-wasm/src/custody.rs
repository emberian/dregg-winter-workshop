// SPDX-License-Identifier: AGPL-3.0-or-later
//! Typed calls of the seven-instruction Solana vault. Review and signing both
//! compile the transaction from the same accounts and the wallet's own pins.
extern crate alloc;
use alloc::{format, string::String, vec, vec::Vec};
use dsig_solana_wire::{bridge_vault as v, keccak::HostKeccak256 as H, semvm::last_proof::CHECKED};
use crate::engine::slot_encrypt::l1_epoch_envelope::forced_action;
use crate::engine::slot_encrypt::{L1EpochEnvelope, L1EpochPublicKey, RANK, seal_l1_epoch_envelope};
use crate::intent::{Effect, Pins, info, pinned, warn};
use crate::json::{Bytes, Hex, Num};
use crate::node::{custody_transaction, derived, with_bump};
use crate::solana::{ASSOCIATED, SYSTEM, TOKEN, TOKEN_2022, base58, sol, units};

type Key = [u8; 32];
type H32 = Hex<32>;

const NO_WINDOW: &str = "window tickets unsupported";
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
struct VaultView<'a>(&'a [u8]);

impl<'a> VaultView<'a> {
    #[inline(never)]
    fn parse(pins: &Pins, raw: &'a [u8]) -> Result<(Key, Key, Self), String> {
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
    fn consumed_seq(&self) -> u64 { word(self.0, v::V3_CONSUMED_SEQ) }
    fn last_settle_slot(&self) -> u64 { word(self.0, v::V3_LAST_SETTLE_SLOT) }
    fn wind_slots(&self) -> u64 { word(self.0, v::V3_WIND_SLOTS) }
    fn sol_reserve(&self) -> u64 { word(self.0, v::V3_SOL_RESERVE) }
    fn frozen(&self) -> bool { self.0[v::V3_FROZEN] == 1 }
    fn forced_fee(&self) -> u64 { word(self.0, v::V3_FORCED_FEE) & 0x00ff_ffff_ffff_ffff }
    fn seal_window_log2(&self) -> u8 { self.0[v::V3_SEAL_WINDOW_LOG2] }
    fn decider_program(&self) -> Key { key32(self.0, v::V3_DECIDER_PROGRAM) }
    fn escape_vk_hash(&self) -> Key { key32(self.0, v::V3_ESCAPE_VK_HASH) }
    fn epoch_enc_key_hash(&self) -> Key { key32(self.0, v::V3_EPOCH_ENC_KEY_HASH) }
    fn state_root(&self) -> Key { key32(self.0, v::V3_STATE_ROOT) }
}

record! {
    pub struct Head {
        epoch: Num, epoch_enc_key_hash: H32, inbox_seq: Num, consumed_seq: Num,
        batch_seq: Num, frozen: bool, state_root: H32, decider: H32,
        inbox: H32, outbox: H32,
    }
}

/// The PDAs for record number `seq`, or for the next inbox record by default.
pub fn head(pins: &Pins, raw: &[u8], seq: Option<Num>) -> Result<Head, String> {
    let (program, key, a) = VaultView::parse(pins, raw)?;
    let s = seq.unwrap_or(Num(a.inbox_seq())).0.to_le_bytes();
    Ok(Head {
        epoch: Num(a.epoch()), epoch_enc_key_hash: Hex(a.epoch_enc_key_hash()), inbox_seq: Num(a.inbox_seq()),
        consumed_seq: Num(a.consumed_seq()), batch_seq: Num(a.batch_seq()), frozen: a.frozen(),
        state_root: Hex(a.state_root()), decider: Hex(a.decider_program()),
        inbox: Hex(pda(&key, &program, v::INBOX_V3_SEED, &s)),
        outbox: Hex(pda(&key, &program, v::OUTBOX_V3_SEED, &s)),
    })
}

/// The public key is the complete SSQEKEY1 preimage of L1EpochPublicKey::key_hash.
/// Only the PDA of an enqueue uses the sequence. No position enters sealing.
pub fn seal(pins: &Pins, raw: &[u8], key: &[u8], plaintext: &[u8], random: &Key) -> Result<Bytes, String> {
    let (_, address, a) = VaultView::parse(pins, raw)?;
    if a.seal_window_log2() != 0 { return Err(NO_WINDOW.into()); }
    let invalid = "invalid epoch key";
    if a.frozen() || key.len() < 32 || !key.starts_with(b"SSQEKEY1") || word(key, 8) != a.epoch() {
        return Err("frozen vault or wrong epoch".into());
    }
    let n = word(key, 24);
    if !(1..=2048).contains(&n) || key.len() != 64 + 8 * n as usize + RANK * 256 * 4 {
        return Err(invalid.into());
    }
    let offset = 32 + 8 * n as usize;
    let mut seat_weights = Vec::with_capacity(n as usize);
    let mut i = 32;
    while i < offset {
        seat_weights.push(word(key, i));
        i += 8;
    }
    let mut pk_poly = Vec::with_capacity(RANK);
    let mut at = offset + 32;
    for _ in 0..RANK {
        let mut poly = [0i32; 256];
        for c in &mut poly {
            *c = i32::from_le_bytes(key[at..at + 4].try_into().unwrap());
            at += 4;
        }
        pk_poly.push(poly);
    }
    let pk = L1EpochPublicKey {
        epoch: a.epoch(), threshold_weight: word(key, 16),
        seat_weights,
        matrix_seed: key32(key, offset),
        pk_poly,
    };
    if pk.key_hash() != a.epoch_enc_key_hash() {
        return Err("epoch key does not match the vault".into());
    }
    // Fixed-size two-part ciphertext followed by its sealed capsule.
    if forced_action::is_action(plaintext) {
        let parts = forced_action::seal(&pk, &address, plaintext, random).map_err(|_| invalid)?;
        return Ok(Bytes(parts.concat()));
    }
    if plaintext.is_empty() || plaintext.len() > L1EpochEnvelope::MAX_PLAINTEXT {
        return Err("an inbox message must hold 1 to 568 bytes".into());
    }
    let e = seal_l1_epoch_envelope(&pk, &address, plaintext, random).map_err(|_| invalid)?;
    Ok(Bytes(e.to_bytes()))
}

choice! {
    #[derive(Clone, Debug)]
    pub enum Operation {
        Force { envelope: Bytes },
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
            Force { .. } | Deposit { .. } => {
                let inbox_seq = a.inbox_seq();
                if a.frozen() || inbox_seq == u64::MAX { return Err("the inbox is closed".into()); }
                let inbox = pda(&key, &program, v::INBOX_V3_SEED, &inbox_seq.to_le_bytes());
                let (mint, amount, decimals, to, kind, payload) = match &self.operation {
                    Force { envelope } => {
                        if a.seal_window_log2() != 0 { return Err(NO_WINDOW.into()); }
                        if forced_action::is_part(&envelope.0) {
                            effects.push(warn("Force inclusion", "Post one of two public data parts. The third entry submits the sealed action. Each entry costs rent and any forced fee."));
                        } else {
                            let e = L1EpochEnvelope::from_bytes(&envelope.0).map_err(|_| "invalid envelope")?;
                            if e.epoch != a.epoch() || e.key_hash != a.epoch_enc_key_hash() || e.ciphertext.is_empty() {
                                return Err("wrong epoch or empty envelope".into());
                            }
                            effects.push(warn("Force inclusion", format!("Post {} encrypted bytes for epoch {}. Your address will be public. The action may already have reached the node.", e.ciphertext.len(), a.epoch())));
                        }
                        (SYSTEM, 0, 0, payer, v::INBOX_KIND_FORCED_EPOCH_ENVELOPE, envelope.0.as_slice())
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
