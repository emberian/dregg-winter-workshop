//! A slot's ledger data, decoded from its data shreds.
//!
//! Agave (`ledger/src/blockstore.rs`, `entry/src/block_component.rs`): the data shreds of a slot,
//! in index order, split at every shred flagged data-complete, give one serialized
//! `BlockComponent` per range. A component starts with a `u64` entry count. A non-zero count is
//! an entry batch: per entry `num_hashes: u64`, `hash: [u8; 32]`, a `u64` transaction count and
//! the transactions in wire format. A zero count is a block marker: `u16` version (1), `u8`
//! variant (0 footer, 1 header, 2 update-parent), `u16` byte length, then the variant.
//!
//! The footer (`BlockFooterV1`): bank hash (32), producer time in nanoseconds (`u64`), user
//! agent (`u8` length and bytes), then three options (`u8` tag): the block finalization
//! certificate `{slot, block id, final aggregate, notar aggregate option}` with aggregates
//! `{BLS signature (96), u16 length, bitmap}`; the skip reward certificate
//! `{slot, signature (96), short-u16 length, bitmap}`; the notar reward certificate
//! `{slot, block id, signature (96), short-u16 length, bitmap}`. Bitmaps are as the signers'
//! store encodes them (`solana-signer-store`), decoded in `bitmap`.

use crate::shred::Shred;
use crate::tx::{self, Tx};

pub struct Entry {
    pub num_hashes: u64,
    pub hash: [u8; 32],
    pub txs: Vec<Tx>,
}

#[derive(Clone, Debug)]
pub struct Aggregate {
    pub signature: Vec<u8>,
    pub bitmap: Vec<u8>,
}

#[derive(Clone, Debug)]
pub struct FinalCert {
    pub slot: u64,
    pub block_id: [u8; 32],
    pub finalize: Aggregate,
    pub notarize: Option<Aggregate>,
}

#[derive(Clone, Debug)]
pub struct RewardCert {
    pub slot: u64,
    /// Present for a notarization reward certificate, absent for a skip one.
    pub block_id: Option<[u8; 32]>,
    pub aggregate: Aggregate,
}

#[derive(Clone, Debug)]
pub struct Footer {
    pub bank_hash: [u8; 32],
    pub producer_time_nanos: u64,
    pub user_agent: Vec<u8>,
    pub final_cert: Option<FinalCert>,
    pub skip_reward: Option<RewardCert>,
    pub notar_reward: Option<RewardCert>,
}

#[derive(Clone, Debug)]
pub enum Marker {
    Footer(Footer),
    Header { parent_slot: u64, parent_block_id: [u8; 32] },
    UpdateParent { parent_slot: u64, parent_block_id: [u8; 32] },
}

pub struct Block {
    pub slot: u64,
    pub parent_slot: u64,
    pub shred_version: u16,
    /// Merkle root of the last erasure batch. Every batch chains to the one before it, so this
    /// root commits to the whole slot; it is not Alpenglow's block id, which the snapshot
    /// manifest of the slot and the header of the next block name.
    pub last_batch_root: [u8; 32],
    /// The chained root of the first batch: the parent's last batch root.
    pub first_chained_root: [u8; 32],
    pub entries: Vec<Entry>,
    pub markers: Vec<Marker>,
    pub shreds: usize,
    pub verified: bool,
}

struct Rd<'a> {
    b: &'a [u8],
    at: usize,
}

impl<'a> Rd<'a> {
    fn take(&mut self, n: usize) -> Result<&'a [u8], String> {
        let s = self.b.get(self.at..self.at + n).ok_or_else(|| format!("truncated at byte {}", self.at))?;
        self.at += n;
        Ok(s)
    }
    fn u8(&mut self) -> Result<u8, String> {
        Ok(self.take(1)?[0])
    }
    fn u16(&mut self) -> Result<u16, String> {
        Ok(u16::from_le_bytes(self.take(2)?.try_into().unwrap()))
    }
    fn u64(&mut self) -> Result<u64, String> {
        Ok(u64::from_le_bytes(self.take(8)?.try_into().unwrap()))
    }
    fn h32(&mut self) -> Result<[u8; 32], String> {
        Ok(self.take(32)?.try_into().unwrap())
    }
    /// Solana's compact u16 (`short_vec`): 7 bits per byte, at most three bytes.
    fn short(&mut self) -> Result<usize, String> {
        let mut v = 0usize;
        for k in 0..3 {
            let x = self.u8()?;
            v |= ((x & 0x7f) as usize) << (7 * k);
            if x & 0x80 == 0 {
                return Ok(v);
            }
        }
        Err("short_vec length longer than three bytes".into())
    }
    fn option<T>(&mut self, f: impl FnOnce(&mut Self) -> Result<T, String>) -> Result<Option<T>, String> {
        match self.u8()? {
            0 => Ok(None),
            1 => Ok(Some(f(self)?)),
            t => Err(format!("option tag {t}")),
        }
    }
}

fn aggregate_u16(r: &mut Rd) -> Result<Aggregate, String> {
    let signature = r.take(96)?.to_vec();
    let n = r.u16()? as usize;
    Ok(Aggregate { signature, bitmap: r.take(n)?.to_vec() })
}

fn aggregate_short(r: &mut Rd) -> Result<Aggregate, String> {
    let signature = r.take(96)?.to_vec();
    let n = r.short()?;
    Ok(Aggregate { signature, bitmap: r.take(n)?.to_vec() })
}

fn footer(r: &mut Rd) -> Result<Footer, String> {
    let tag = r.u8()?;
    if tag != 1 {
        return Err(format!("footer version {tag}"));
    }
    let bank_hash = r.h32()?;
    let producer_time_nanos = r.u64()?;
    let n = r.u8()? as usize;
    let user_agent = r.take(n)?.to_vec();
    let final_cert = r.option(|r| {
        Ok(FinalCert { slot: r.u64()?, block_id: r.h32()?, finalize: aggregate_u16(r)?, notarize: r.option(aggregate_u16)? })
    })?;
    let skip_reward = r.option(|r| Ok(RewardCert { slot: r.u64()?, block_id: None, aggregate: aggregate_short(r)? }))?;
    let notar_reward =
        r.option(|r| Ok(RewardCert { slot: r.u64()?, block_id: Some(r.h32()?), aggregate: aggregate_short(r)? }))?;
    Ok(Footer { bank_hash, producer_time_nanos, user_agent, final_cert, skip_reward, notar_reward })
}

fn marker(r: &mut Rd) -> Result<Marker, String> {
    let version = r.u16()?;
    if version != 1 {
        return Err(format!("block marker version {version}"));
    }
    let variant = r.u8()?;
    let len = r.u16()? as usize;
    let body = r.take(len)?;
    let mut m = Rd { b: body, at: 0 };
    let out = match variant {
        0 => Marker::Footer(footer(&mut m)?),
        1 | 2 => {
            let tag = m.u8()?;
            if tag != 1 {
                return Err(format!("parent marker version {tag}"));
            }
            let parent_slot = m.u64()?;
            let parent_block_id = m.h32()?;
            if variant == 1 {
                Marker::Header { parent_slot, parent_block_id }
            } else {
                Marker::UpdateParent { parent_slot, parent_block_id }
            }
        }
        v => return Err(format!("block marker variant {v}")),
    };
    if m.at != body.len() {
        return Err(format!("block marker variant {variant}: {} of {} bytes read", m.at, body.len()));
    }
    Ok(out)
}

impl Block {
    /// Decode a slot from all its data shreds. With `leader`, every shred's leader signature
    /// over its batch's Merkle root is checked.
    pub fn decode(shreds: &[Shred], leader: Option<&[u8; 32]>) -> Result<Block, String> {
        let mut s: Vec<&Shred> = shreds.iter().filter(|s| s.is_data()).collect();
        s.sort_by_key(|s| s.index);
        let first = s.first().ok_or("no data shreds")?;
        let slot = first.slot;
        for (k, x) in s.iter().enumerate() {
            if x.index as usize != k || x.slot != slot {
                return Err(format!("shred {k} of slot {slot} missing (found index {} slot {})", x.index, x.slot));
            }
        }
        let last = s.last().unwrap();
        if !last.last_in_slot() {
            return Err(format!("slot {slot}: shred {} is the highest held and is not the last", last.index));
        }
        // Every shred of an erasure batch proves the same root, and each batch carries the root
        // of the one before it, so the last batch's root (the block id) commits to all of them.
        let mut roots: Vec<(u32, [u8; 32])> = Vec::new();
        for x in &s {
            let root = x.merkle_root()?;
            match roots.last() {
                Some((fec, r)) if *fec == x.fec_set_index => {
                    if *r != root {
                        return Err(format!("slot {slot}: shred {} proves a different root than its batch {fec}", x.index));
                    }
                }
                prev => {
                    if let Some((fec, r)) = prev {
                        if x.chained_root() != *r {
                            return Err(format!("slot {slot}: batch {} does not chain to batch {fec}", x.fec_set_index));
                        }
                    }
                    roots.push((x.fec_set_index, root));
                }
            }
            if let Some(l) = leader {
                x.verify(l)?;
            }
        }
        let mut entries = Vec::new();
        let mut markers = Vec::new();
        let mut buf = Vec::new();
        for x in &s {
            buf.extend_from_slice(x.data()?);
            if !x.data_complete() {
                continue;
            }
            let mut r = Rd { b: &buf, at: 0 };
            let count = r.u64()?;
            if count == 0 {
                markers.push(marker(&mut r)?);
            } else {
                for _ in 0..count {
                    let num_hashes = r.u64()?;
                    let hash = r.h32()?;
                    let ntx = r.u64()?;
                    let mut txs = Vec::with_capacity(ntx as usize);
                    for _ in 0..ntx {
                        let t = tx::parse(&r.b[r.at..])?;
                        r.take(t.wire.len())?;
                        txs.push(t);
                    }
                    entries.push(Entry { num_hashes, hash, txs });
                }
            }
            if r.at != buf.len() {
                return Err(format!("slot {slot}: component ending at shred {} has {} trailing bytes", x.index, buf.len() - r.at));
            }
            buf.clear();
        }
        Ok(Block {
            slot,
            parent_slot: slot - first.parent_offset() as u64,
            shred_version: first.version,
            last_batch_root: roots.last().unwrap().1,
            first_chained_root: s[0].chained_root(),
            entries,
            markers,
            shreds: s.len(),
            verified: leader.is_some(),
        })
    }

    pub fn footer(&self) -> Option<&Footer> {
        self.markers.iter().find_map(|m| match m {
            Marker::Footer(f) => Some(f),
            _ => None,
        })
    }

    pub fn transactions(&self) -> impl Iterator<Item = &Tx> {
        self.entries.iter().flat_map(|e| e.txs.iter())
    }

    pub fn summary(&self) -> String {
        let ntx = self.transactions().count();
        let mut s = format!(
            "slot {} parent {} shred version {} shreds {} leader-verified {}\nlast batch root {} (first batch chains to {})\nentries {} transactions {} blockhash {}\n",
            self.slot,
            self.parent_slot,
            self.shred_version,
            self.shreds,
            self.verified,
            bs58::encode(self.last_batch_root).into_string(),
            bs58::encode(self.first_chained_root).into_string(),
            self.entries.len(),
            ntx,
            self.entries.last().map(|e| bs58::encode(e.hash).into_string()).unwrap_or_default()
        );
        let token = [
            crate::ids::b58("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA"),
            crate::ids::b58("TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb"),
        ];
        for (i, t) in self.transactions().enumerate() {
            let checked: Vec<usize> = t
                .instrs
                .iter()
                .enumerate()
                .filter(|(_, ix)| {
                    t.keys.get(ix.program as usize).is_some_and(|p| token.contains(p)) && ix.data.first() == Some(&12)
                })
                .map(|(j, _)| j)
                .collect();
            if !checked.is_empty() {
                s += &format!(
                    "transaction {i} {}: {:?} {} instructions, TransferChecked at {:?}\n",
                    bs58::encode(t.signatures.first().copied().unwrap_or([0; 64])).into_string(),
                    t.version,
                    t.instrs.len(),
                    checked
                );
            }
        }
        for m in &self.markers {
            match m {
                Marker::Header { parent_slot, parent_block_id } => s += &format!(
                    "header: parent {parent_slot} block id {}\n",
                    bs58::encode(parent_block_id).into_string()
                ),
                Marker::UpdateParent { parent_slot, parent_block_id } => s += &format!(
                    "update parent: {parent_slot} block id {}\n",
                    bs58::encode(parent_block_id).into_string()
                ),
                Marker::Footer(f) => {
                    s += &format!(
                        "footer: bank hash {} producer time {} ns agent {:?}\n",
                        bs58::encode(f.bank_hash).into_string(),
                        f.producer_time_nanos,
                        String::from_utf8_lossy(&f.user_agent)
                    );
                    if let Some(c) = &f.final_cert {
                        s += &format!(
                            "  finalization cert: slot {} bitmap {} bytes, notar aggregate {}\n",
                            c.slot,
                            c.finalize.bitmap.len(),
                            c.notarize.is_some()
                        );
                    }
                    if let Some(c) = &f.skip_reward {
                        s += &format!("  skip reward cert: slot {} bitmap {} bytes\n", c.slot, c.aggregate.bitmap.len());
                    }
                    if let Some(c) = &f.notar_reward {
                        s += &format!("  notar reward cert: slot {} bitmap {} bytes\n", c.slot, c.aggregate.bitmap.len());
                    }
                }
            }
        }
        s
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ed25519_dalek::{Signature, Verifier, VerifyingKey};

    /// Slot 482,658,248 of mainnet, its 544 data shreds as repair served them on 2026-12-17,
    /// and its leader from `getSlotLeaders`.
    fn fixture() -> (Vec<Shred>, [u8; 32]) {
        let z = std::fs::read(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/data/shreds-482658248.bin.zst")).unwrap();
        let raw = zstd::decode_all(&z[..]).unwrap();
        let mut shreds = Vec::new();
        let mut i = 0;
        while i < raw.len() {
            let n = u16::from_le_bytes([raw[i], raw[i + 1]]) as usize;
            shreds.push(Shred::parse(raw[i + 2..i + 2 + n].to_vec()).unwrap());
            i += 2 + n;
        }
        (shreds, crate::ids::b58("F2bVcy3dStjnfWtWhHS9EnvNqNsrzNKAT7eZfPK99z2h"))
    }

    /// The leader's signature over every erasure batch root verifies, so the Merkle layout
    /// (leaf range, proof order, chained root) is the one the leader signed; and every
    /// transaction's signatures verify over the message the parser split off.
    #[test]
    fn a_mainnet_slot_decodes_and_verifies() {
        let (shreds, leader) = fixture();
        let b = Block::decode(&shreds, Some(&leader)).unwrap();
        assert_eq!((b.slot, b.parent_slot, b.shreds), (482658248, 482658247, 544));
        let txs: Vec<&Tx> = b.transactions().collect();
        assert_eq!(txs.len(), 358);
        let mut versions = std::collections::BTreeMap::new();
        for t in &txs {
            *versions.entry(format!("{:?}", t.version)).or_insert(0) += 1;
            for (k, sig) in t.keys.iter().zip(&t.signatures) {
                VerifyingKey::from_bytes(k).unwrap().verify(t.message(), &Signature::from_bytes(sig)).unwrap();
            }
        }
        assert_eq!(versions.len(), 3, "legacy, v0 and v1 transactions: {versions:?}");
        let f = b.footer().expect("a footer");
        assert_eq!(crate::ids::show(&f.bank_hash), "5HBxEk2qPr8AF29XLbxtvDus4WysAzxyH467ZZPhd562");
        // The finalization certificate is for the parent, the reward certificate eight slots back,
        // and their bitmaps name ranks among the epoch's 644 vote accounts.
        let (reward, fin) = crate::blockctx::footer_certs(f).unwrap();
        let (fs, franks) = fin.unwrap();
        let (rs, rranks) = reward.unwrap();
        assert_eq!((fs, rs), (482658247, 482658240));
        assert!(!franks.is_empty() && !rranks.is_empty());
        assert!(franks.iter().chain(&rranks).all(|&r| r < 644));
        assert!(b.markers.iter().any(|m| matches!(m, Marker::Header { parent_slot: 482658247, .. })));
    }

    /// A shred that is not the leader's is refused.
    #[test]
    fn another_key_does_not_verify() {
        let (shreds, _) = fixture();
        let other = crate::ids::b58("5EhGYUyQNrxgUbuYF4vbL2SZDT6RMfhq3yjeyevvULeC");
        assert!(Block::decode(&shreds, Some(&other)).is_err());
    }
}
