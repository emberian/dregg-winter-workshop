// SPDX-License-Identifier: AGPL-3.0-or-later
//! Typed calls of the seven-instruction Solana vault. Review and signing both
//! compile the transaction from the same accounts and the wallet's own pins.
extern crate alloc;
use alloc::{format, string::String, vec, vec::Vec};
use dsig_solana_wire::{bridge_vault as v, keccak::HostKeccak256 as H, semvm::last_proof::CHECKED};
use crate::engine::slot_encrypt::{L1EpochEnvelope, L1EpochPublicKey, RANK, seal_l1_epoch_envelope};
use crate::intent::{Effect, Pins, info, pinned, warn};
use crate::json::{Bytes, Hex, Num};
use crate::node::{custody_transaction, derived, with_bump};
use crate::solana::{ASSOCIATED, SYSTEM, TOKEN, TOKEN_2022, base58, sol, units};

type Key = [u8; 32];
type H32 = Hex<32>;

fn word(b: &[u8], at: usize) -> u64 {
    u64::from_le_bytes(b[at..at + 8].try_into().unwrap())
}

fn vault(pins: &Pins, raw: &[u8]) -> Result<(Key, Key, v::VaultV3), String> {
    let program = pinned(pins.bridge, "bridge")?.0;
    let key = pinned(pins.vault, "vault")?.0;
    let a = v::VaultV3::from_bytes(raw).ok_or("invalid V3 vault")?;
    if a.consumed_seq > a.inbox_seq || with_bump(&[v::VAULT_SEED, &a.authority, &a.namespace], &program) != (key, a.bump) {
        return Err("not the pinned vault".into());
    }
    Ok((program, key, a))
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
    let (program, key, a) = vault(pins, raw)?;
    let record = |tag: &[u8]| Hex(derived(&[tag, &key, &seq.unwrap_or(Num(a.inbox_seq)).0.to_le_bytes()], &program));
    Ok(Head {
        epoch: Num(a.epoch), epoch_enc_key_hash: Hex(a.epoch_enc_key_hash), inbox_seq: Num(a.inbox_seq),
        consumed_seq: Num(a.consumed_seq), batch_seq: Num(a.batch_seq), frozen: a.frozen,
        state_root: Hex(a.state_root), decider: Hex(a.decider_program),
        inbox: record(v::INBOX_V3_SEED), outbox: record(v::OUTBOX_V3_SEED),
    })
}

/// The public key is the complete SSQEKEY1 preimage of L1EpochPublicKey::key_hash.
/// Only the PDA of an enqueue uses the sequence. No position enters sealing.
pub fn seal(pins: &Pins, raw: &[u8], key: &[u8], plaintext: &[u8], random: &Key) -> Result<Bytes, String> {
    let (_, address, a) = vault(pins, raw)?;
    if a.seal_window_log2 != 0 { return Err("this wallet cannot seal window tickets".into()); }
    let invalid = "invalid epoch key";
    if a.frozen || key.len() < 32 || !key.starts_with(b"SSQEKEY1") || word(key, 8) != a.epoch {
        return Err("frozen vault or wrong epoch".into());
    }
    let n = word(key, 24);
    if !(1..=2048).contains(&n) || key.len() != 64 + 8 * n as usize + RANK * 256 * 4 {
        return Err(invalid.into());
    }
    let offset = 32 + 8 * n as usize;
    let pk = L1EpochPublicKey {
        epoch: a.epoch, threshold_weight: word(key, 16),
        seat_weights: (32..offset).step_by(8).map(|i| word(key, i)).collect(),
        matrix_seed: key[offset..offset + 32].try_into().unwrap(),
        pk_poly: key[offset + 32..].chunks_exact(256 * 4).map(|p| {
            core::array::from_fn(|i| i32::from_le_bytes(p[i*4..i*4+4].try_into().unwrap()))
        }).collect(),
    };
    if pk.key_hash() != a.epoch_enc_key_hash {
        return Err("epoch key does not match the vault".into());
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
    pub fn build(&self, pins: &Pins, payer: Key) -> Result<Built, String> {
        use Operation::*;
        let (program, key, a) = vault(pins, &self.vault.0)?;
        let pda = |tag: &[u8], seed: &[u8]| derived(&[tag, &key, seed], &program);
        let token = if self.token_2022 == Some(true) { TOKEN_2022 } else { TOKEN };
        let account = |owner: &Key, mint: &Key| self.token_account.map_or_else(
            || derived(&[owner, &token, mint], &ASSOCIATED), |x| x.0);
        let reserve = |mint: &Key| pda(v::RESERVE_V3_SEED, mint);
        let wind = |slot: Num| -> Result<(), String> {
            if a.frozen || slot.0.saturating_sub(a.last_settle_slot) > a.wind_slots { Ok(()) }
            else { Err("the vault is live and still within its settlement window".into()) }
        };
        let mut effects = vec![info("Solana vault", base58(&key))];
        let value = |mint: Key, amount: u64, decimals: u8| -> Result<String, String> {
            if mint != SYSTEM { return Ok(format!("{} of mint {}", units(amount, decimals), base58(&mint))); }
            if decimals != 0 || self.token_account.is_some() || self.token_2022 == Some(true) {
                return Err("unexpected token fields for SOL".into());
            }
            Ok(sol(amount))
        };
        let (accounts, data): (Vec<v::V3AccountMeta>, Vec<u8>) = match &self.operation {
            Force { .. } | Deposit { .. } => {
                if a.frozen || a.inbox_seq == u64::MAX { return Err("the inbox is closed".into()); }
                let inbox = pda(v::INBOX_V3_SEED, &a.inbox_seq.to_le_bytes());
                let (mint, amount, decimals, to, kind, payload) = match &self.operation {
                    Force { envelope } => {
                        if a.seal_window_log2 != 0 { return Err("this wallet cannot seal window tickets".into()); }
                        let e = L1EpochEnvelope::from_bytes(&envelope.0).map_err(|_| "invalid envelope")?;
                        if e.epoch != a.epoch || e.key_hash != a.epoch_enc_key_hash || e.ciphertext.is_empty() {
                            return Err("wrong epoch or empty envelope".into());
                        }
                        effects.push(warn("Force inclusion", format!("Post {} encrypted bytes for epoch {}. Your address will be public. The action may already have reached the node.", e.ciphertext.len(), a.epoch)));
                        (SYSTEM, 0, 0, payer, v::INBOX_KIND_FORCED_EPOCH_ENVELOPE, envelope.0.as_slice())
                    }
                    Deposit { to, amount, mint, decimals } => {
                        if amount.0 == 0 { return Err("empty deposit".into()); }
                        (mint.0, amount.0, *decimals, to.0, v::INBOX_KIND_DEPOSIT, &[][..])
                    }
                    _ => unreachable!(),
                };
                let text = value(mint, amount, decimals)?;
                if amount > 0 { effects.push(warn("Deposit", format!("{text} to {}", base58(&to)))); }
                effects.push(warn("You pay rent", format!("Inbox record {} ({} bytes), refundable to {}", a.inbox_seq, v::INBOX_V3_HEADER_LEN + payload.len(), base58(&payer))));
                if kind != v::INBOX_KIND_DEPOSIT && a.forced_fee != 0 {
                    effects.push(warn("Forced entry fee", format!("{} into the record, for whoever closes it once the entry is settled", sol(a.forced_fee))));
                }
                let metas = if mint == SYSTEM {
                    a.sol_reserve.checked_add(amount).ok_or("SOL reserve overflow")?;
                    v::enqueue_sol_v3_accounts(payer, key, inbox, SYSTEM).to_vec()
                } else {
                    let source = account(&payer, &mint);
                    effects.push(warn("Token source", format!("{} (you also fund the reserve account if new)", base58(&source))));
                    v::enqueue_spl_v3_accounts(payer, key, inbox, SYSTEM, source, mint, reserve(&mint), token).to_vec()
                };
                let mut data = v::encode_enqueue_v3_header(&mint, amount, &payer, &to, kind, decimals).to_vec();
                data.extend(payload);
                (metas, data)
            }
            Claim { batch, index, outbox, mint, recipient, amount, decimals, siblings } => {
                let ob = v::BatchOutboxV3::from_bytes(&outbox.0).ok_or("invalid outbox")?;
                if batch.0 >= a.batch_seq || ob.exits_count > v::MAX_EXITS_V3 as u64 || index.0 >= ob.exits_count
                    || ob.claimed_count >= ob.exits_count || ob.is_claimed(index.0 as usize) {
                    return Err("no outstanding exit at that index".into());
                }
                let x = v::ExitV3 { mint: mint.0, recipient: recipient.0, amount: amount.0, decimals: u64::from(*decimals), call_hash: SYSTEM };
                let path = siblings.map(|h| h.0);
                let leaf = v::exit_v3_leaf(&H, &key, index.0, &x);
                if v::exit_v3_root_of_path(&H, leaf, index.0, &path) != ob.exits_merkle_root {
                    return Err("exit proof does not match the outbox".into());
                }
                let dest = if x.recipient == v::SETTLER_SENTINEL_V3 { ob.opener } else { x.recipient };
                let record = pda(v::OUTBOX_V3_SEED, &batch.0.to_le_bytes());
                let metas = if x.mint == SYSTEM {
                    v::claim_exit_sol_v3_accounts(key, record, dest, ob.opener).to_vec()
                } else {
                    v::claim_exit_spl_v3_accounts(key, record, account(&dest, &x.mint), ob.opener, reserve(&x.mint), x.mint, token).to_vec()
                };
                effects.push(info("Claim exit", format!("{} to {} from batch {}, exit {}", value(x.mint, x.amount, *decimals)?, base58(&dest), batch.0, index.0)));
                (metas, v::encode_claim_exit_v3(batch.0, index.0, &x, &path).to_vec())
            }
            Close { seq, record } | Reclaim { seq, record, .. } => {
                let (r, payload) = v::InboxRecordV3::from_account_bytes(&record.0).ok_or("invalid inbox record")?;
                if r.seq != seq.0 || r.seq >= a.inbox_seq || r.payload_hash != v::inbox_payload_hash_v3(&H, payload) {
                    return Err("wrong inbox record or payload".into());
                }
                let inbox = pda(v::INBOX_V3_SEED, &r.seq.to_le_bytes());
                effects.push(info("Return rent", format!("Record {} to {}", r.seq, base58(&r.refund_to))));
                let fee = if r.kind == v::INBOX_KIND_DEPOSIT { 0 } else { a.forced_fee };
                if let Reclaim { slot, .. } = self.operation {
                    if fee != 0 { effects.push(info("Forced entry fee", format!("{} back to {}", sol(fee), base58(&r.refund_to)))); }
                    wind(slot)?;
                    if r.seq < a.consumed_seq { return Err("already consumed".into()); }
                    effects.push(warn("Freeze and refund", format!("{} to {}", value(r.mint, r.amount, r.decimals)?, base58(&r.refund_to))));
                    let metas = if r.mint == SYSTEM {
                        v::reclaim_unconsumed_sol_v3_accounts(key, inbox, r.refund_to).to_vec()
                    } else {
                        v::reclaim_unconsumed_spl_v3_accounts(key, inbox, r.refund_to, reserve(&r.mint), r.mint, account(&r.refund_to, &r.mint), token).to_vec()
                    };
                    (metas, v::encode_reclaim_unconsumed_inbox_v3().to_vec())
                } else {
                    if r.seq >= a.consumed_seq { return Err("not yet consumed".into()); }
                    if fee != 0 { effects.push(info("Forced entry fee", format!("{} to you", sol(fee)))); }
                    (v::close_consumed_inbox_v3_accounts(key, inbox, r.refund_to, payer).to_vec(), v::encode_close_consumed_inbox_v3().to_vec())
                }
            }
            Escape { receipt, owner, data, slot } => {
                wind(*slot)?;
                let d = &data.0;
                if d.len() < v::VERIFIED_RECEIPT_V3_MIN_LEN || owner.0 != a.decider_program || word(d, 0) != CHECKED
                    || d[136..168] != key || d[168..200] != a.state_root || d[312..448] != [0; 136]
                    || v::escape_vk_hash_v3(&H, &owner.0, d[8..40].try_into().unwrap(), &key) != a.escape_vk_hash {
                    return Err("invalid escape receipt for this vault and state".into());
                }
                let mint: Key = d[232..264].try_into().unwrap();
                let dest: Key = d[264..296].try_into().unwrap();
                let decimals = u8::try_from(word(d, 296)).map_err(|_| "invalid decimals")?;
                let amount = word(d, 304);
                let nullifier = pda(v::ESCAPE_SEED, &d[200..232]);
                effects.push(warn("Freeze and escape", format!("{} to {}. You fund the nullifier account.", value(mint, amount, decimals)?, base58(&dest))));
                let metas = if mint == SYSTEM {
                    v::escape_frozen_sol_v3_accounts(payer, key, receipt.0, nullifier, dest, SYSTEM).to_vec()
                } else {
                    v::escape_frozen_spl_v3_accounts(payer, key, receipt.0, nullifier, account(&dest, &mint), SYSTEM, reserve(&mint), mint, token).to_vec()
                };
                (metas, v::encode_escape_frozen_v3().to_vec())
            }
        };
        effects.push(warn("Network fee", "0.000005 SOL"));
        let wire = custody_transaction(&payer, &self.blockhash.0, program, &accounts, data);
        if wire.0.len() > if wire.0[0] == 0x81 { 4096 } else { 1232 } { return Err("oversized transaction".into()); }
        Ok(Built { wire, effects })
    }
}
