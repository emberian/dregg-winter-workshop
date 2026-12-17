//! The files Svm's `svm-test mainnet` replays (`Svm/Harness/MainnetBlock.lean`,
//! `BlockCapture.lean`, `SignedDump.lean`):
//!
//! * `block-<slot>.blockctx`: Firedancer's `BlockContext` protobuf (`fd_dump_pb.c`,
//!   `create_block_context_protobuf_from_block`): the transactions (1), the state before the
//!   block of every account it can read (2), and the parent bank (6);
//! * `block-<slot>.wire`: `SVMWIRE1`, then each transaction's signed bytes in block order with a
//!   little-endian `u16` length;
//! * `block-<slot>.footer`: what the replay is checked against and the footer it applies. A
//!   capture from a snapshot and the block's shreds has no Firedancer reward plan, so it is
//!   written in the `SOLCAP01` layout: slot, the bank hash the leader put in the footer, the
//!   accounts lattice hash and capitalization after the block where a snapshot of that slot
//!   gives them, the footer (producer time, reward and finalization certificates as signer
//!   ranks) and the validators of the leader schedule's epoch with their BLS keys.

use std::collections::{BTreeMap, BTreeSet};

use crate::block::{Block, Footer};
use crate::ids::Key;
use crate::snapshot::{Account, EpochStakes, Manifest};
use crate::tx::{Tx, Version};

/// A protobuf message under construction.
#[derive(Default)]
pub struct Pb(pub Vec<u8>);

impl Pb {
    fn tag(&mut self, field: u32, wire: u8) {
        self.var((field as u64) << 3 | wire as u64);
    }
    fn var(&mut self, mut v: u64) {
        while v >= 0x80 {
            self.0.push((v as u8) | 0x80);
            v >>= 7;
        }
        self.0.push(v as u8);
    }
    pub fn uint(&mut self, field: u32, v: u64) -> &mut Self {
        self.tag(field, 0);
        self.var(v);
        self
    }
    pub fn bytes(&mut self, field: u32, b: &[u8]) -> &mut Self {
        self.tag(field, 2);
        self.var(b.len() as u64);
        self.0.extend_from_slice(b);
        self
    }
    pub fn msg(&mut self, field: u32, m: &Pb) -> &mut Self {
        self.bytes(field, &m.0)
    }
    pub fn fixed64(&mut self, field: u32, v: u64) -> &mut Self {
        self.tag(field, 1);
        self.0.extend_from_slice(&v.to_le_bytes());
        self
    }
    pub fn packed(&mut self, field: u32, vs: impl IntoIterator<Item = u64>) -> &mut Self {
        let mut inner = Pb::default();
        for v in vs {
            inner.var(v);
        }
        self.bytes(field, &inner.0)
    }
}

/// A vote account as an epoch's stakes record it, with the fields of its vote state the
/// replay reads (Firedancer `fd_vote_stakes_ele_t`).
#[derive(Clone, Debug)]
pub struct VoteRow {
    pub vote: Key,
    pub node: Key,
    pub stake: u64,
    pub commission_bps: u64,
    pub block_revenue_commission_bps: u64,
    pub pending_delegator_rewards: u64,
    pub inflation_collector: Key,
    pub block_collector: Key,
    pub bls: Option<[u8; 48]>,
    /// The key decompresses to a point of the prime-order subgroup other than infinity.
    pub bls_ok: bool,
}

/// Firedancer's default block revenue commission for a state converted to V4.
const DEFAULT_BLOCK_REVENUE_COMMISSION_BPS: u64 = 10000;

fn bls_valid(k: &[u8; 48]) -> bool {
    k[0] & 0x40 == 0 && bool::from(bls12_381::G1Affine::from_compressed(k).is_some())
}

/// Decode a vote account's state (Svm `Vote.decode`): V4 (tag 3) read in place; V1.14.11 and
/// V3 (tags 1, 2) converted as Firedancer `fd_vsv_try_convert_to_v4` does.
pub fn vote_row(vote: Key, stake: u64, a: &Account) -> Option<VoteRow> {
    let d = &a.data;
    let tag = u32::from_le_bytes(d.get(0..4)?.try_into().ok()?);
    let key = |at: usize| -> Option<Key> { d.get(at..at + 32)?.try_into().ok() };
    match tag {
        3 => {
            let bls = match *d.get(144)? {
                0 => None,
                1 => Some(<[u8; 48]>::try_from(d.get(145..193)?).ok()?),
                _ => return None,
            };
            Some(VoteRow {
                vote,
                node: key(4)?,
                stake,
                inflation_collector: key(68)?,
                block_collector: key(100)?,
                commission_bps: u16::from_le_bytes(d.get(132..134)?.try_into().ok()?) as u64,
                block_revenue_commission_bps: u16::from_le_bytes(d.get(134..136)?.try_into().ok()?) as u64,
                pending_delegator_rewards: u64::from_le_bytes(d.get(136..144)?.try_into().ok()?),
                bls_ok: bls.as_ref().map(bls_valid).unwrap_or(false),
                bls,
            })
        }
        1 | 2 => {
            let node = key(4)?;
            Some(VoteRow {
                vote,
                node,
                stake,
                inflation_collector: vote,
                block_collector: node,
                commission_bps: *d.get(68)? as u64 * 100,
                block_revenue_commission_bps: DEFAULT_BLOCK_REVENUE_COMMISSION_BPS,
                pending_delegator_rewards: 0,
                bls: None,
                bls_ok: false,
            })
        }
        _ => None,
    }
}

/// The staked vote accounts of an epoch's stakes, as Firedancer loads them from a snapshot
/// (`fd_ssload.c`: the T-1 set refuses an entry without stake).
pub fn vote_rows(es: &EpochStakes) -> Vec<VoteRow> {
    let mut rows: Vec<VoteRow> = es
        .vote_accounts
        .iter()
        .filter(|(_, stake, _)| *stake > 0)
        .filter_map(|(k, stake, a)| vote_row(*k, *stake, a))
        .collect();
    rows.sort_by(|a, b| a.vote.cmp(&b.vote));
    rows
}

/// Signer ranks of a `solana-signer-store` bitmap. A base-2 bitmap names its signers; a
/// base-3 one (two vote kinds in one aggregate) names the signers of either kind.
pub fn ranks(bitmap: &[u8]) -> Result<Vec<u16>, String> {
    if bitmap.len() < 3 {
        return Err("bitmap shorter than its header".into());
    }
    let bits = u16::from_le_bytes([bitmap[1], bitmap[2]]) as usize;
    let data = &bitmap[3..];
    let mut out = Vec::new();
    match bitmap[0] {
        0 => {
            if data.len() != bits.div_ceil(8) {
                return Err(format!("base-2 bitmap of {bits} bits in {} bytes", data.len()));
            }
            for i in 0..bits {
                if data[i / 8] >> (i % 8) & 1 == 1 {
                    out.push(i as u16);
                }
            }
        }
        1 => {
            if data.len() != bits.div_ceil(5) {
                return Err(format!("base-3 bitmap of {bits} bits in {} bytes", data.len()));
            }
            for (c, &byte) in data.iter().enumerate() {
                let mut v = byte;
                for j in 0..5 {
                    let i = c * 5 + j;
                    if i >= bits {
                        break;
                    }
                    if v % 3 != 0 {
                        out.push(i as u16);
                    }
                    v /= 3;
                }
            }
        }
        v => return Err(format!("bitmap encoding {v}")),
    }
    Ok(out)
}

/// The footer's certificates as Svm's `Footer` takes them: the reward certificate's signers
/// are those of the skip and the notarization reward aggregates together (Agave
/// `ValidatedRewardCert`), the finalization's those of its aggregates.
pub fn footer_certs(f: &Footer) -> Result<(Option<(u64, Vec<u16>)>, Option<(u64, Vec<u16>)>), String> {
    let mut reward: Option<(u64, BTreeSet<u16>)> = None;
    for c in [&f.skip_reward, &f.notar_reward].into_iter().flatten() {
        let e = reward.get_or_insert((c.slot, BTreeSet::new()));
        if e.0 != c.slot {
            return Err(format!("reward certificates for slots {} and {}", e.0, c.slot));
        }
        e.1.extend(ranks(&c.aggregate.bitmap)?);
    }
    let fin = match &f.final_cert {
        None => None,
        Some(c) => {
            let mut s: BTreeSet<u16> = ranks(&c.finalize.bitmap)?.into_iter().collect();
            if let Some(n) = &c.notarize {
                s.extend(ranks(&n.bitmap)?);
            }
            Some((c.slot, s.into_iter().collect()))
        }
    };
    Ok((reward.map(|(s, r)| (s, r.into_iter().collect())), fin))
}

fn acct_state(k: &Key, a: &Account) -> Pb {
    let mut m = Pb::default();
    m.bytes(1, k).uint(2, a.lamports).uint(4, a.executable as u64).bytes(6, &a.owner).bytes(9, &a.data);
    m
}

fn txn(t: &Tx) -> Pb {
    let mut msg = Pb::default();
    msg.uint(1, (t.version == Version::Legacy) as u64);
    let mut h = Pb::default();
    h.uint(1, t.header[0] as u64).uint(2, t.header[1] as u64).uint(3, t.header[2] as u64);
    msg.msg(2, &h);
    for k in &t.keys {
        msg.bytes(3, k);
    }
    msg.bytes(5, &t.blockhash);
    for ix in &t.instrs {
        let mut i = Pb::default();
        i.uint(1, ix.program as u64).packed(2, ix.accounts.iter().map(|&x| x as u64)).bytes(3, &ix.data);
        msg.msg(6, &i);
    }
    for l in &t.lookups {
        let mut m = Pb::default();
        m.bytes(1, &l.table)
            .packed(2, l.writable.iter().map(|&x| x as u64))
            .packed(3, l.readonly.iter().map(|&x| x as u64));
        msg.msg(7, &m);
    }
    msg.uint(8, match t.version {
        Version::V0 => 0,
        Version::Legacy => 1,
        Version::V1 => 2,
    });
    if t.version == Version::V1 {
        let mut c = Pb::default();
        if let Some(v) = t.config.priority_fee {
            c.uint(1, v);
        }
        if let Some(v) = t.config.compute_unit_limit {
            c.uint(2, v as u64);
        }
        if let Some(v) = t.config.loaded_accounts_data_size_limit {
            c.uint(3, v as u64);
        }
        if let Some(v) = t.config.heap_size {
            c.uint(4, v as u64);
        }
        msg.msg(9, &c);
    }
    let mut out = Pb::default();
    out.msg(1, &msg);
    for s in &t.signatures {
        out.bytes(4, s);
    }
    out
}

fn vote_msg(v: &VoteRow) -> Pb {
    let mut m = Pb::default();
    m.bytes(1, &v.vote)
        .bytes(2, &v.node)
        .uint(3, v.stake)
        .uint(4, v.commission_bps)
        .uint(6, 2)
        .uint(9, v.block_revenue_commission_bps)
        .uint(10, v.pending_delegator_rewards);
    if v.inflation_collector != v.vote {
        m.bytes(7, &v.inflation_collector);
    }
    if v.block_collector != v.node {
        m.bytes(8, &v.block_collector);
    }
    m
}

/// The parent bank and the inputs that are not in it.
pub struct Context<'a> {
    pub block: &'a Block,
    pub parent: &'a Manifest,
    /// The state before the block of every account to include, live ones only.
    pub accounts: &'a BTreeMap<Key, Account>,
    /// Id prefixes of the active features the model knows.
    pub features: Vec<u64>,
    pub t1: &'a [VoteRow],
    pub t2: &'a [VoteRow],
}

pub fn blockctx(c: &Context) -> Pb {
    let mut out = Pb::default();
    for t in c.block.transactions() {
        out.msg(1, &txn(t));
    }
    for (k, a) in c.accounts {
        out.msg(2, &acct_state(k, a));
    }
    let p = c.parent;
    let mut bank = Pb::default();
    for (h, lps, _) in &p.blockhash_queue {
        let mut e = Pb::default();
        e.bytes(1, h).uint(2, *lps);
        bank.msg(1, &e);
    }
    bank.uint(2, p.lamports_per_signature);
    let g = &p.fee_rate_governor;
    let mut frg = Pb::default();
    frg.uint(1, g.target_lamports_per_signature)
        .uint(2, g.target_signatures_per_slot)
        .uint(3, g.min_lamports_per_signature)
        .uint(4, g.max_lamports_per_signature)
        .uint(5, g.burn_percent as u64);
    bank.msg(3, &frg);
    bank.uint(4, c.block.slot).uint(5, c.block.parent_slot).uint(6, p.capitalization);
    bank.bytes(7, &p.ns_per_slot.to_le_bytes());
    let mut infl = Pb::default();
    for (i, v) in p.inflation.iter().enumerate() {
        infl.fixed64(i as u32 + 1, v.to_bits());
    }
    bank.msg(8, &infl);
    bank.uint(9, p.block_height + 1);
    bank.bytes(10, &c.block.entries.last().map(|e| e.hash).unwrap_or_default());
    bank.bytes(11, &p.bank_hash);
    bank.bytes(12, &p.lt_hash);
    bank.uint(13, p.signature_count);
    let mut feats = Pb::default();
    let mut ids = c.features.clone();
    ids.sort_unstable();
    for id in ids {
        feats.fixed64(1, id);
    }
    bank.msg(16, &feats);
    for v in c.t1 {
        bank.msg(17, &vote_msg(v));
    }
    for v in c.t2 {
        bank.msg(18, &vote_msg(v));
    }
    out.msg(6, &bank);
    out
}

pub fn wire(block: &Block) -> Result<Vec<u8>, String> {
    let mut out = b"SVMWIRE1".to_vec();
    for t in block.transactions() {
        let n = u16::try_from(t.wire.len()).map_err(|_| "transaction longer than 65535 bytes")?;
        out.extend_from_slice(&n.to_le_bytes());
        out.extend_from_slice(&t.wire);
    }
    Ok(out)
}

/// The `SOLCAP01` sidecar: slot, expected bank hash, whether the context's parent bank and
/// accounts are the block's parent's (only the first block of a chain), optional lattice hash and capitalization
/// after the block (flag byte, then the value), the footer (flag byte; producer time; reward
/// and finalization certificates each as flag, slot, `u32` count and `u16` ranks), then the
/// validators the ranks index: `u32` count and per validator vote, node, stake, the compressed
/// BLS key (zeros when absent) and whether it is valid.
pub fn sidecar(
    block: &Block,
    expected_bank_hash: &[u8; 32],
    parent_observed: bool,
    after: Option<(&[u8], u64)>,
    validators: &[VoteRow],
) -> Result<Vec<u8>, String> {
    let mut o = b"SOLCAP01".to_vec();
    o.extend_from_slice(&block.slot.to_le_bytes());
    o.extend_from_slice(expected_bank_hash);
    o.push(parent_observed as u8);
    match after {
        Some((lt, cap)) => {
            o.push(1);
            o.extend_from_slice(lt);
            o.push(1);
            o.extend_from_slice(&cap.to_le_bytes());
        }
        None => o.extend_from_slice(&[0, 0]),
    }
    let Some(f) = block.footer() else {
        o.push(0);
        return Ok(o);
    };
    o.push(1);
    o.extend_from_slice(&f.producer_time_nanos.to_le_bytes());
    let (reward, fin) = footer_certs(f)?;
    for cert in [reward, fin] {
        match cert {
            None => o.push(0),
            Some((slot, ranks)) => {
                o.push(1);
                o.extend_from_slice(&slot.to_le_bytes());
                o.extend_from_slice(&(ranks.len() as u32).to_le_bytes());
                for r in ranks {
                    o.extend_from_slice(&r.to_le_bytes());
                }
            }
        }
    }
    o.extend_from_slice(&(validators.len() as u32).to_le_bytes());
    for v in validators {
        o.extend_from_slice(&v.vote);
        o.extend_from_slice(&v.node);
        o.extend_from_slice(&v.stake.to_le_bytes());
        o.extend_from_slice(&v.bls.unwrap_or([0; 48]));
        o.push(v.bls_ok as u8);
    }
    Ok(o)
}

/// `block-<slot>.entries`: `SOLENT01`, the entry count (`u32`), then per entry `num_hashes`
/// (`u64`), the entry hash and its transaction count (`u32`): with the `.wire` file's
/// transactions in order, the block's proof-of-history chain.
pub fn entries(block: &Block) -> Vec<u8> {
    let mut o = b"SOLENT01".to_vec();
    o.extend_from_slice(&(block.entries.len() as u32).to_le_bytes());
    for e in &block.entries {
        o.extend_from_slice(&e.num_hashes.to_le_bytes());
        o.extend_from_slice(&e.hash);
        o.extend_from_slice(&(e.txs.len() as u32).to_le_bytes());
    }
    o
}

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

/// The block's footer and markers in full, with each certificate's BLS aggregate signature,
/// its bitmap as encoded and the ranks it names.
pub fn footer_json(block: &Block) -> Result<serde_json::Value, String> {
    use crate::block::{Aggregate, Marker};
    use serde_json::json;
    let agg = |a: &Aggregate| -> Result<serde_json::Value, String> {
        Ok(json!({ "signature": hex(&a.signature), "bitmap": hex(&a.bitmap), "ranks": ranks(&a.bitmap)? }))
    };
    let mut markers = Vec::new();
    for m in &block.markers {
        markers.push(match m {
            Marker::Header { parent_slot, parent_block_id } => {
                json!({ "header": { "parent_slot": parent_slot, "parent_block_id": crate::ids::show(parent_block_id) } })
            }
            Marker::UpdateParent { parent_slot, parent_block_id } => {
                json!({ "update_parent": { "parent_slot": parent_slot, "parent_block_id": crate::ids::show(parent_block_id) } })
            }
            Marker::Footer(f) => {
                let fin = match &f.final_cert {
                    None => serde_json::Value::Null,
                    Some(c) => json!({
                        "slot": c.slot,
                        "block_id": crate::ids::show(&c.block_id),
                        "finalize": agg(&c.finalize)?,
                        "notarize": match &c.notarize { Some(n) => agg(n)?, None => serde_json::Value::Null },
                    }),
                };
                let reward = |c: &Option<crate::block::RewardCert>| -> Result<serde_json::Value, String> {
                    Ok(match c {
                        None => serde_json::Value::Null,
                        Some(c) => json!({
                            "slot": c.slot,
                            "block_id": c.block_id.as_ref().map(crate::ids::show),
                            "aggregate": agg(&c.aggregate)?,
                        }),
                    })
                };
                json!({ "footer": {
                    "bank_hash": crate::ids::show(&f.bank_hash),
                    "producer_time_nanos": f.producer_time_nanos,
                    "user_agent": String::from_utf8_lossy(&f.user_agent),
                    "final_cert": fin,
                    "skip_reward_cert": reward(&f.skip_reward)?,
                    "notar_reward_cert": reward(&f.notar_reward)?,
                } })
            }
        });
    }
    Ok(json!({
        "slot": block.slot,
        "parent_slot": block.parent_slot,
        "shred_version": block.shred_version,
        "data_shreds": block.shreds,
        "last_batch_root": crate::ids::show(&block.last_batch_root),
        "blockhash": crate::ids::show(&block.entries.last().map(|e| e.hash).unwrap_or_default()),
        "transactions": block.transactions().count(),
        "markers": markers,
    }))
}

#[cfg(test)]
mod tests {
    use super::ranks;
    use bitvec::prelude::*;

    /// Bitmaps made by `solana-signer-store`'s own encoders decode to the ranks set in them,
    /// for one vector (base 2) and for two disjoint ones (base 3, either kind a signer).
    #[test]
    fn signer_store_bitmaps_decode_to_their_ranks() {
        let mut seed = 0x9e3779b97f4a7c15u64;
        let mut next = || {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed
        };
        for n in [1usize, 5, 7, 8, 9, 644, 645, 2000] {
            let a: BitVec<u8, Lsb0> = (0..n).map(|_| next() % 3 == 0).collect();
            let want: Vec<u16> = a.iter_ones().map(|i| i as u16).collect();
            assert_eq!(ranks(&solana_signer_store::encode_base2(&a).unwrap()).unwrap(), want);
            let b: BitVec<u8, Lsb0> = (0..n).map(|i| !a[i] && next() % 2 == 0).collect();
            let want: Vec<u16> = (0..n).filter(|&i| a[i] || b[i]).map(|i| i as u16).collect();
            assert_eq!(ranks(&solana_signer_store::encode_base3(&a, &b).unwrap()).unwrap(), want);
        }
    }
}
