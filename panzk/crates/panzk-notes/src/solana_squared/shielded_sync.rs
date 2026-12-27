// SPDX-License-Identifier: AGPL-3.0-or-later
//! Versioned split-key sidecars for the diversified DRGPOOL5 payment.
//! An unextended address and ciphertext retain their original meanings.
//! The sidecar follows the KEM. It is never part of the KEM input.
//! The epoch in an address names the key schedule. Placement can be later.
use super::{Hash, NoteRecord, hash32};
use dsig_realcrypto::mlkem_diversified::{ADDRESS_BYTES, Address, CT_BYTES};
use dsig_realcrypto::pq_multikey_fmd::{
    FmdTag, MirrorReply, MultiKeyFmdPublicKey, MultiKeyFmdSecret, ServerDetectionKey,
    note_flag_seed, payment_digest,
};
use zeroize::Zeroizing;

pub const WIDTH: usize = 32 + 8 + CT_BYTES + 40 + 1 + 24;
const MAGIC: &[u8; 8] = b"SSQFMD01";
const CONTEXT: usize = 8 + 32 + 8;

pub fn epoch_seed(spend: &Hash, vault: &Hash, epoch: u64) -> Zeroizing<Hash> {
    Zeroizing::new(hash32(b"solana2-wallet/fmd/v1", &[spend, vault, &epoch.to_le_bytes()]))
}

pub fn schedule(spend: &Hash, vault: &Hash, epoch: u64, rates: &[u8]) -> Option<MultiKeyFmdSecret> {
    let seed = epoch_seed(spend, vault, epoch);
    MultiKeyFmdSecret::from_seed(&seed, rates)
}

pub fn address(to: &Address, vault: &Hash, epoch: u64, key: &MultiKeyFmdPublicKey) -> Vec<u8> {
    [&to.0[..], MAGIC, vault, &epoch.to_le_bytes(), &key.fmd_detect_tag(), &key.to_bytes()].concat()
}

pub fn base_address(raw: &[u8]) -> Option<Address> {
    let (base, tail) = raw.split_at_checked(ADDRESS_BYTES)?;
    if !tail.is_empty() {
        let count = *tail.get(CONTEXT + 32 + 8)? as usize;
        if !tail.starts_with(MAGIC) || !(2..=32).contains(&count) || tail.len() != CONTEXT + 32 + 41 + count * 8193 { return None; }
    }
    Some(Address(base.try_into().ok()?))
}

pub fn recipient(raw: &[u8]) -> Option<(Address, Option<(&[u8], MultiKeyFmdPublicKey)>)> {
    let (kem, ext) = raw.split_at_checked(ADDRESS_BYTES)?;
    let addr = Address(kem.try_into().ok()?);
    if ext.is_empty() { return Some((addr, None)); }
    let (context, public) = ext.split_at_checked(CONTEXT)?;
    let (pin, bytes) = public.split_at_checked(32)?;
    let key = MultiKeyFmdPublicKey::from_bytes(bytes, pin.try_into().ok()?)?;
    context.starts_with(MAGIC).then_some((addr, Some((context, key))))
}

/// The sender knows the exact encrypted frame and a secret note preimage.
/// Also used with a complete DRGDISC2 frame when publishing a JoinSplit.
pub fn flag(pk: &MultiKeyFmdPublicKey, vault: &Hash, epoch: u64, frame: &[u8], secret: &[u8]) -> Vec<u8> {
    FmdTag::flag_with_seed(pk, &payment_digest(vault, epoch, frame), &note_flag_seed(secret)).to_bytes()
}

pub fn payment(to: &[u8], asset: u64, amount: u64, coins: &Hash) -> Option<(super::DrgPool5Note, NoteRecord, Vec<u8>)> {
    let (addr, extra) = recipient(to)?;
    let (note, record) = super::pay_to(&addr, asset, amount, coins).ok()?;
    let wire = match extra {
        Some((context, key)) => {
            let (vault, epoch) = context_of(context)?;
            tagged(&record, &note, &key, vault, epoch)
        }
        None => record.kem.to_vec(),
    };
    Some((note, record, wire))
}

/// Both external payments and self-deposits use the same sidecar.
pub fn tagged(record: &NoteRecord, note: &super::DrgPool5Note, key: &MultiKeyFmdPublicKey, vault: &Hash, epoch: u64) -> Vec<u8> {
    let mut wire = record.kem.to_vec();
    let frame = [&wire[..], &record.body].concat();
    let tag = flag(key, vault, epoch, &frame, &*Zeroizing::new(note.preimage()));
    wire.extend(MAGIC);
    wire.extend(vault);
    wire.extend(epoch.to_le_bytes());
    wire.extend(tag);
    wire
}

fn context_of(context: &[u8]) -> Option<(&Hash, u64)> {
    let rest = context.strip_prefix(MAGIC)?;
    Some((rest.get(..32)?.try_into().ok()?, u64::from_le_bytes(rest.get(32..)?.try_into().ok()?)))
}

pub fn kem(bytes: &[u8]) -> Option<&[u8; CT_BYTES]> {
    let (base, ext) = bytes.split_at_checked(CT_BYTES)?;
    if !ext.is_empty() {
        let (context, tag) = ext.split_at_checked(CONTEXT)?;
        context_of(context)?;
        // Checking the framing in the spending wallet needs no polynomial expansion.
        let n = usize::from(*tag.get(8)?);
        if !tag.starts_with(b"DRGFMDF2") || !(2..=32).contains(&n) || tag.len() != 9 + 8192 + 4 * n { return None; }
    }
    base.try_into().ok()
}

pub struct Entry {
    pub row: Vec<u8>,
    sidecar: Vec<u8>,
    payment: Hash,
}

impl Entry {
    pub fn new(cm: &Hash, leaf: u64, bytes: &[u8], body: &[u8; 40], sealed: Option<&[u8]>) -> Option<Self> {
        let base = kem(bytes)?;
        let memo = sealed.unwrap_or_default();
        if !matches!(memo.len(), 0 | 16 | 24) || sealed == Some(&[]) { return None; }
        let mut row = [&cm[..], &leaf.to_le_bytes(), base, body, &[memo.len() as u8], memo].concat();
        row.resize(WIDTH, 0);
        let sidecar = bytes[CT_BYTES..].to_vec();
        let payment = if sidecar.is_empty() { [0; 32] } else {
            let (vault, epoch) = context_of(&sidecar[..CONTEXT])?;
            payment_digest(vault, epoch, &[&base[..], body].concat())
        };
        Some(Self { row, sidecar, payment })
    }

    fn tag(&self) -> &[u8] { self.sidecar.get(CONTEXT..).unwrap_or_default() }

    fn current(&self, vault: &Hash, epoch: u64, count: usize) -> bool {
        self.sidecar.get(..CONTEXT).and_then(context_of) == Some((vault, epoch))
            && self.tag().get(8).copied().map(usize::from) == Some(count)
    }
}

/// A read quorum signs exactly these inputs at a certified tip, including
/// the archive that the shielded account commitment alone does not cover.
pub fn snapshot(vault: &Hash, epoch: u64, seq: u64, leaves: &[Hash], spent: &[Hash], entries: &[Entry]) -> Hash {
    let mut root = hash32(b"SSQNOTE1", &[vault, &epoch.to_le_bytes(), &seq.to_le_bytes(),
        leaves.as_flattened(), spent.as_flattened(), &(entries.len() as u64).to_le_bytes()]);
    for e in entries { root = hash32(b"SSQNOTE2", &[&root, &e.row, &e.sidecar]); }
    root
}

pub fn witness(root: &Hash, minute: u64) -> Vec<u8> {
    [&b"SSQNOTW1"[..], &minute.to_le_bytes(), root].concat()
}

pub fn filter(key: &ServerDetectionKey, pin: Hash, entries: &[Entry]) -> MirrorReply {
    key.scan_epoch_bytes(pin, entries.iter().map(|e| (e.tag(), &e.payment)))
}

/// Public GETs must not give a third party the intersection. Each snapshot
/// has a single canonical answer for this key. Mask its words separately
/// for every (key, snapshot, size) using a domain-separated SHAKE stream.
/// The wallet authenticates the entire reply by recomputing it below.
pub fn pack(key: &ServerDetectionKey, r: &MirrorReply) -> Vec<u8> {
    let mut out = vec![r.server as u8];
    out.extend(r.snapshot);
    out.extend((r.records as u64).to_le_bytes());
    let mut mask = Zeroizing::new(vec![0; 8 * r.words.len()]);
    super::shake256_parts(&[b"SSQ/FMD/answer/v1", &key.to_bytes()[..], &out], &mut mask);
    for (word, block) in r.words.iter().zip(mask.chunks_exact(8)) {
        out.extend(word.to_le_bytes().iter().zip(block).map(|(a,b)| a ^ b));
    }
    out
}

/// The client already needs the authenticated setup matrix for its private
/// sketch. Recompute each filter on the certified sidecars to catch omissions
/// too. A shape check alone cannot detect an erased match. Keep legacy rows
/// and rows addressed under a different schedule in the local recovery set.
pub fn candidates(secret: &MultiKeyFmdSecret, pin: Hash, vault: &Hash, epoch: u64,
                  entries: &[Entry], wires: &[&[u8]]) -> Option<Vec<usize>> {
    let keys = secret.detection_keys();
    if wires.len() != keys.len() { return None; }
    let mut replies = Vec::new();
    for (key, wire) in keys.iter().zip(wires) {
        let expected = filter(key, pin, entries);
        if pack(key, &expected) != *wire { return None; }
        replies.push(expected);
    }
    let mut picks = secret.intersect_epoch(&pin, entries.len(), &replies)?;
    picks.extend(entries.iter().enumerate().filter_map(|(i, e)| (!e.current(vault, epoch, keys.len())).then_some(i)));
    picks.sort_unstable();
    picks.dedup();
    Some(picks)
}
