// SPDX-License-Identifier: AGPL-3.0-or-later
//! A reader with the pinned network manifest, an L1 freeze and no local batch archive.
//!
//! Emits compact deterministic binary per-batch delta frames (`SSQEXIT2`) bound by
//! `recovery_delta_digest` (`PanZk.Pool.OobCapabilityAndZodaRecovery`) — eliminating `O(N^2)`
//! cumulative JSON `Told` trailers and carrying fixed-size key-private `CompactSeedEnvelope`s for
//! cacheless 24-word-seed-only wallet recovery. Batches that were published with `SSQEXIT1` frames
//! still read, before or without `SSQEXIT2` ones.
//!
//! A frame says what a batch changed, so a reader begins with the account that the network began
//! with ([`Recovered::begin`]), which has one anchor before there is any note.
//!
//! A frame is part of the data whose digest the members sign, and each makes it itself: all seats
//! of a network change to a build with another frame together (`docs/guide/upgrades.md`).
use futures_util::{StreamExt, stream};
use std::collections::{BTreeMap, HashSet};
use std::time::Duration;

use dsig_field::keccak::turboshake256;
use dsig_solana_wire::bridge_vault::{Handoff, Header, cert_message};
use dsig_solana_wire::keccak::HostKeccak256;
use dsig_solana_wire::note_out::ANCHORS;
use panzk_zkvm::solana_squared::{
    Account, NATIVE,
    batch::{Place, stripes::Collector},
    flow_keeper::FlowClear,
    net,
    oob_capability_note::{
        COMPACT_SEED_ENVELOPE_BYTES, CompactSeedEnvelope, Mnemonic24, OOB_TURBOSHAKE_DOMAIN,
        PendingClearDelta, ProofBoundNoteDelta, SeedRecoveryKeys,
    },
    operator::{certified, follow},
    shielded_amm::Shielded,
    shielded_note::{Hash, Owned, bytes as root_bytes, note_asset},
    step::{Ledger, Root, child::Code, claims::key_of, narrow, settle::header_of},
};
use serde_json::{Value, json};

use crate::{
    below::{Below, Kept},
    book::{DeskState, Held, NoteLog, PoolEnv, accounts_of, address_of, flows_of, programs_of, without_programs},
    config::NetworkManifest,
    l1::L1VaultSnapshot,
    note_history::{History, Keys, Told},
    terms::Shares,
    wire::{BinReader, BinWriter, ShieldedRecordWire},
};

const MAGIC_V1: &[u8; 8] = b"SSQEXIT1";
const MAGIC_V2: &[u8; 8] = b"SSQEXIT2";
const V2_VERSION: u8 = 3;
/// Of frames that have each ledger inside whole whenever it settled. They still read.
const V2_WHOLE_BELOW: u8 = 2;
const MOST: usize = 64 << 20;
const MOST_DELTA_ITEMS: usize = 65_536;
const MOST_RECORD_CT: usize = 64 << 10;
const MOST_SEALED_BYTES: usize = 256;

const GNF_TAG_DOMAIN: &[u8] = b"DRG/GNF-TAG/v2";
const SSQEXIT2_AUX_DOMAIN: &[u8] = b"DRG/SSQEXIT2/AUX/v2";
const SSQEXIT2_DIGEST_DOMAIN: &[u8] = b"DRG/SSQEXIT2/DIGEST/v2";

#[inline]
fn ct_eq_32(a: &Hash, b: &Hash) -> bool {
    let mut diff = 0u8;
    for i in 0..32 {
        diff |= a[i] ^ b[i];
    }
    diff == 0
}

fn shielded_nf_tag(s: &Shielded) -> Hash {
    let shown = s.shown();
    let tail = &shown[shown.len().saturating_sub(66)..];
    let mut msg = Vec::with_capacity(GNF_TAG_DOMAIN.len() + tail.len());
    msg.extend_from_slice(GNF_TAG_DOMAIN);
    msg.extend_from_slice(tail);
    let mut out = [0u8; 32];
    turboshake256(&msg, OOB_TURBOSHAKE_DOMAIN, &mut out);
    out
}

/// Compute the minimal `(drop_count, pushed_suffix)` transforming `pre_anchors` into `post_anchors`.
fn compute_anchor_delta<'a>(pre_anchors: &[Hash], post_anchors: &'a [Hash]) -> (u16, &'a [Hash]) {
    let max_keep = pre_anchors.len().min(post_anchors.len());
    let mut keep = 0usize;
    for k in (1..=max_keep).rev() {
        if pre_anchors[pre_anchors.len() - k..] == post_anchors[..k] {
            keep = k;
            break;
        }
    }
    let drop_count = (pre_anchors.len() - keep) as u16;
    (drop_count, &post_anchors[keep..])
}

/// Compute strictly per-batch `PendingClearDelta` entries (`O(|Δ_pending|)`).
fn compute_pending_deltas(
    pre_pending: &BTreeMap<Hash, FlowClear>,
    post_pending: &BTreeMap<Hash, FlowClear>,
) -> Vec<PendingClearDelta> {
    let mut out = Vec::new();
    for cm in pre_pending.keys() {
        if !post_pending.contains_key(cm) {
            out.push(PendingClearDelta::Clear(*cm));
        }
    }
    for (cm, clear) in post_pending {
        if pre_pending.get(cm) != Some(clear) {
            out.push(PendingClearDelta::Set(*cm, *clear));
        }
    }
    out
}

fn write_compact_record(w: &mut BinWriter, rec: &ShieldedRecordWire) {
    match hex::decode(&rec.commitment_hex).ok().and_then(|b| <[u8; 32]>::try_from(b).ok()) {
        Some(cm) => {
            w.u8(0);
            w.fixed(&cm);
        }
        None => {
            w.u8(1);
            w.bytes(rec.commitment_hex.as_bytes());
        }
    }
    w.u64(rec.leaf_index);
    match hex::decode(&rec.ciphertext_hex) {
        Ok(ct) => {
            w.u8(0);
            w.bytes(&ct);
        }
        Err(_) => {
            w.u8(1);
            w.bytes(rec.ciphertext_hex.as_bytes());
        }
    }
    match hex::decode(&rec.body_hex).ok().and_then(|b| <[u8; 40]>::try_from(b).ok()) {
        Some(body) => {
            w.u8(0);
            w.fixed(&body);
        }
        None => {
            w.u8(1);
            w.bytes(rec.body_hex.as_bytes());
        }
    }
    match &rec.sealed_hex {
        None => w.u8(0),
        Some(s) => match hex::decode(s) {
            Ok(raw) => {
                w.u8(1);
                w.bytes(&raw);
            }
            Err(_) => {
                w.u8(2);
                w.bytes(s.as_bytes());
            }
        },
    }
}

fn read_compact_record(r: &mut BinReader<'_>) -> Option<ShieldedRecordWire> {
    let commitment_hex = match r.u8()? {
        0 => hex::encode(r.fixed::<32>()?),
        1 => String::from_utf8(r.vec(256)?).ok()?,
        _ => return None,
    };
    let leaf_index = r.u64()?;
    let ciphertext_hex = match r.u8()? {
        0 => hex::encode(r.slice(MOST_RECORD_CT)?),
        1 => String::from_utf8(r.vec(MOST_RECORD_CT * 2)?).ok()?,
        _ => return None,
    };
    let body_hex = match r.u8()? {
        0 => hex::encode(r.fixed::<40>()?),
        1 => String::from_utf8(r.vec(256)?).ok()?,
        _ => return None,
    };
    let sealed_hex = match r.u8()? {
        0 => None,
        1 => Some(hex::encode(r.slice(MOST_SEALED_BYTES)?)),
        2 => Some(String::from_utf8(r.vec(MOST_SEALED_BYTES * 2)?).ok()?),
        _ => return None,
    };
    Some(ShieldedRecordWire {
        commitment_hex,
        leaf_index,
        ciphertext_hex,
        body_hex,
        sealed_hex,
    })
}

/// Bind `ProofBoundNoteDelta::recovery_delta_digest` together with `(anchors_drop, anchors_push,
/// compact binary records)` into one deterministic 32-byte `SSQEXIT2` recovery digest.
fn compute_v2_frame_digest(
    delta: &ProofBoundNoteDelta,
    anchors_drop: u16,
    anchors_push: &[Hash],
    records_bytes: &[u8],
) -> Hash {
    let base_digest = delta.recovery_delta_digest();
    let mut aux_msg = Vec::with_capacity(
        SSQEXIT2_AUX_DOMAIN.len() + 2 + 4 + anchors_push.len() * 32 + 4 + records_bytes.len(),
    );
    aux_msg.extend_from_slice(SSQEXIT2_AUX_DOMAIN);
    aux_msg.extend_from_slice(&anchors_drop.to_le_bytes());
    aux_msg.extend_from_slice(&(anchors_push.len() as u32).to_le_bytes());
    for a in anchors_push {
        aux_msg.extend_from_slice(a);
    }
    aux_msg.extend_from_slice(&(records_bytes.len() as u32).to_le_bytes());
    aux_msg.extend_from_slice(records_bytes);
    let mut aux_hash = [0u8; 32];
    turboshake256(&aux_msg, OOB_TURBOSHAKE_DOMAIN, &mut aux_hash);

    let mut final_msg = [0u8; 22 + 32 + 32];
    final_msg[..22].copy_from_slice(SSQEXIT2_DIGEST_DOMAIN);
    final_msg[22..54].copy_from_slice(&base_digest);
    final_msg[54..86].copy_from_slice(&aux_hash);
    let mut out = [0u8; 32];
    turboshake256(&final_msg, OOB_TURBOSHAKE_DOMAIN, &mut out);
    out
}

fn pad_and_frame_roots(mut b: Vec<u8>, magic: &[u8; 8]) -> Vec<Root> {
    let len = b.len() as u64;
    b.resize((b.len() + 16).next_multiple_of(32) - 16, 0);
    b.extend(magic);
    b.extend(len.to_le_bytes());
    b.as_chunks::<32>()
        .0
        .iter()
        .map(|r| std::array::from_fn(|j| u64::from_le_bytes(r[8 * j..8 * j + 8].try_into().unwrap())))
        .collect()
}

/// Core compact deterministic binary `SSQEXIT2` trailer encoder.
#[allow(clippy::too_many_arguments)]
pub(crate) fn encode_v2_trailer(
    pre_seq: u64,
    pre_notes: Option<&Shielded>,
    post_notes: Option<&Shielded>,
    pre_leaves_len: usize,
    post_leaves: &NoteLog<Hash>,
    pre_spent_len: usize,
    post_spent: &NoteLog<(Hash, u64)>,
    post_records: &[ShieldedRecordWire],
    seed_envelopes: &[CompactSeedEnvelope],
    // The ledgers inside as they were, and as they are.
    [had, children]: [&Below; 2],
) -> Result<Vec<Root>, String> {
    if post_leaves.len() < pre_leaves_len || post_spent.len() < pre_spent_len {
        return Err("note history regressed across batch boundary".into());
    }
    // Draft::new resets BatchNotes, so pre.records.pool.len() belongs to the *previous*
    // batch. Work::notes_made assigns every record a slot in the leaves it appends.
    // That cursor works for both the live batch and a log with older batches prepended.
    // Only the old/new partition matters; records within a leg can be out of order.
    let first = pre_leaves_len as u64;
    let end = post_leaves.len() as u64;
    let start = post_records.partition_point(|record| record.leaf_index < first);
    let batch_records = &post_records[start..];
    if batch_records.iter().any(|record| !(first..end).contains(&record.leaf_index)) {
        return Err("payment record outside this batch's note range".into());
    }
    let changed = post_notes.filter(|s| {
        pre_notes.map(|p| p.commitment()) != Some(s.commitment())
            || !batch_records.is_empty()
            || !seed_envelopes.is_empty()
    });
    if changed.is_none() && children == had {
        return Ok(vec![]);
    }
    let mut w = BinWriter::new();
    w.u8(V2_VERSION);
    w.bool(changed.is_some());
    if let Some(s) = changed {
        // The reader has no other account to begin with than the network's first.
        let pre_notes = pre_notes.ok_or("an account of notes with none before it")?;
        let seq = pre_seq.checked_add(1).ok_or("batch sequence overflow")?;
        let epoch = s.epoch();
        let pre_commitment = root_bytes(&pre_notes.commitment());
        let post_commitment = root_bytes(&s.commitment());
        let pre_nf_root = shielded_nf_tag(pre_notes);
        let post_nf_root = shielded_nf_tag(s);
        let reserve = s.reserve();
        let (anchors_drop, anchors_push) = compute_anchor_delta(pre_notes.anchors(), s.anchors());
        let new_leaves: Vec<Hash> = post_leaves.iter().skip(pre_leaves_len).copied().collect();
        let new_spent: Vec<(Hash, u64)> = post_spent.iter().skip(pre_spent_len).copied().collect();
        let pending_deltas = compute_pending_deltas(pre_notes.pending(), s.pending());

        if new_leaves.len() > MOST_DELTA_ITEMS
            || new_spent.len() > MOST_DELTA_ITEMS
            || pending_deltas.len() > MOST_DELTA_ITEMS
            || batch_records.len() > MOST_DELTA_ITEMS
            || seed_envelopes.len() > MOST_DELTA_ITEMS
            || anchors_push.len() > ANCHORS
        {
            return Err("per-batch shielded delta exceeds SSQEXIT2 wire bounds".into());
        }

        let mut rec_w = BinWriter::new();
        rec_w.u32(batch_records.len() as u32);
        for rec in batch_records {
            write_compact_record(&mut rec_w, rec);
        }
        let records_bytes = rec_w.finish();

        let delta = ProofBoundNoteDelta {
            seq,
            epoch,
            reserve,
            pre_pool_root: pre_commitment,
            post_pool_root: post_commitment,
            pre_nullifier_root: pre_nf_root,
            post_nullifier_root: post_nf_root,
            new_commitments: new_leaves,
            new_nullifiers: new_spent,
            pending_clears: pending_deltas,
            seed_recoveries: seed_envelopes.to_vec(),
        };
        let digest = compute_v2_frame_digest(&delta, anchors_drop, anchors_push, &records_bytes);

        w.u64(delta.seq);
        w.u64(delta.epoch);
        w.fixed(&delta.pre_pool_root);
        w.fixed(&delta.post_pool_root);
        w.fixed(&delta.pre_nullifier_root);
        w.fixed(&delta.post_nullifier_root);
        w.u64(delta.reserve[0]);
        w.u64(delta.reserve[1]);
        w.u16(anchors_drop);
        w.u16(anchors_push.len() as u16);
        for a in anchors_push {
            w.fixed(a);
        }
        w.u32(delta.new_commitments.len() as u32);
        for cm in &delta.new_commitments {
            w.fixed(cm);
        }
        w.u32(delta.new_nullifiers.len() as u32);
        for (nf, ep) in &delta.new_nullifiers {
            w.fixed(nf);
            w.u64(*ep);
        }
        w.u32(delta.pending_clears.len() as u32);
        for pc in &delta.pending_clears {
            match *pc {
                PendingClearDelta::Clear(cm) => {
                    w.fixed(&cm);
                    w.u8(0);
                }
                PendingClearDelta::Set(cm, clear) => {
                    w.fixed(&cm);
                    w.u8(1);
                    w.fixed(&clear.to_bytes());
                }
            }
        }
        w.raw(&records_bytes);
        w.u32(delta.seed_recoveries.len() as u32);
        for env in &delta.seed_recoveries {
            w.fixed(&env.to_bytes());
        }
        w.fixed(&digest);
    }
    // What was done to them, and not they: a ledger only grows, and how long a frame is nobody asks before the batch is locked.
    Kept::write_changes(&mut w, children, had);
    Ok(pad_and_frame_roots(w.finish(), MAGIC_V2))
}

/// The step tape updates account commitments. For the accounts whose *contents*
/// are needed at freeze, publish their compact binary per-batch delta (`SSQEXIT2`)
/// bound by `recovery_delta_digest`.
pub(crate) fn beside(pre: &DeskState, post: &DeskState) -> Result<Vec<Root>, String> {
    beside_with_seed_envelopes(pre, post, &[])
}

/// Same as [`beside`], attaching fixed-size key-private `CompactSeedEnvelope`s for
/// 24-word-seed-only wallet recovery directly into the proof-bound `SSQEXIT2` delta digest.
pub(crate) fn beside_with_seed_envelopes(
    pre: &DeskState,
    post: &DeskState,
    seed_envelopes: &[CompactSeedEnvelope],
) -> Result<Vec<Root>, String> {
    encode_v2_trailer(
        pre.seq,
        pre.notes.as_deref(),
        post.notes.as_deref(),
        pre.leaves.len(),
        &post.leaves,
        pre.spent.len(),
        &post.spent,
        &post.records.pool,
        seed_envelopes,
        [&pre.below, &post.below],
    )
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ExtraFrame<'a> {
    Empty,
    V1(&'a [u8]),
    V2(&'a [u8]),
}

fn extra(mut b: &[u8], images: bool) -> Option<ExtraFrame<'_>> {
    let end = |b: &[u8]| usize::try_from(u64::from_le_bytes(*b.last_chunk::<8>()?)).ok();
    if images {
        b = b.get(..b.len().checked_sub(end(b)?.checked_add(1)?.checked_mul(8)?)?)?;
    }
    let b = dsig_solana_wire::ledger_run::before_directory(b)?;
    let Some(tail) = b.last_chunk::<16>() else {
        return Some(ExtraFrame::Empty);
    };
    let is_v2 = if tail[..8] == *MAGIC_V2 {
        true
    } else if tail[..8] == *MAGIC_V1 {
        false
    } else {
        return Some(ExtraFrame::Empty);
    };
    let len = end(b)?;
    if len > MOST {
        return None;
    }
    let padded = len.checked_add(16)?.checked_next_multiple_of(32)?;
    let start = b.len().checked_sub(padded)?;
    let payload_end = start.checked_add(len)?;
    let pad_end = b.len().checked_sub(16)?;
    // Strict zero-padding check for V2 frames (prevents malleable trailing pad bytes).
    if is_v2 && b.get(payload_end..pad_end)?.iter().any(|&x| x != 0) {
        return None;
    }
    let slice = b.get(start..payload_end)?;
    Some(if is_v2 { ExtraFrame::V2(slice) } else { ExtraFrame::V1(slice) })
}

/// An HTTP reply begins with the handovers, header and stake certificate.
/// Reject foreign roots and stale sequences before consuming any stripes.
fn certified_rows<'a>(anchor: &Handoff, seq: u64, prev: &[u8; 50], trail: &[u8; 32], b: &'a [u8]) -> Option<(Header, &'a [u8])> {
    let mut r = BinReader::new(b);
    let walk = crate::core::unpacked_walk(r.slice(16 << 20)?)?;
    let h = Header::from_bytes(&r.fixed()?);
    if h.instance != anchor.instance || h.seq != seq || h.prev_state != *prev || h.trail != *trail {
        return None;
    }
    let cert = crate::core::unpacked(&mut r)?;
    let roster = follow(anchor, &walk)?;
    (h.epoch == roster.epoch && certified(&roster, &cert_message(&h.digest(&HostKeccak256)), &cert)).then_some((h, r.0))
}

#[derive(Default)]
pub struct Recovered {
    pub ledger: Ledger,
    /// How many certified batches were replayed: the fewest that leave the frozen state and are as many
    /// as the vault's settlements. A later batch can leave the same state and inbox, and the vault does
    /// not say which one it settled last, so this suffices to leave by and is not the vault's history.
    pub batches: u64,
    pub below: Below,
    pub held: BTreeMap<[u8; 32], Held>,
    /// The files of the programs that were deployed on the ledger, by address.
    pub programs: BTreeMap<[u8; 32], Vec<u8>>,
    pub bridged_mints: Vec<crate::config::BridgedMint>,
    notes: Option<Told>,
    anchors: Vec<Hash>,
    pending: BTreeMap<[u8; 32], FlowClear>,
    reserve: [u64; 2],
    seed_envelopes: Vec<CompactSeedEnvelope>,
    spent_nullifiers: HashSet<Hash>,
    last_epoch: u64,
    last_notes_commitment: Option<Hash>,
    last_v2_delta_seq: Option<u64>,
    delta_digests: Vec<(u64, Hash)>,
    /// It has the notes and no ledger inside ([`notes_in`]). A frame says what a batch changed in those, so without them that part is passed over.
    notes_alone: bool,
}

fn decode_flow_hex(flow_hex: &str) -> Option<([u64; 2], BTreeMap<Hash, FlowClear>)> {
    if flow_hex.is_empty() {
        return Some(([0; 2], BTreeMap::new()));
    }
    let b = hex::decode(flow_hex).ok()?;
    let mut r = BinReader::new(&b);
    let reserve = [r.u64()?, r.u64()?];
    let mut pending = BTreeMap::new();
    let mut last = [0u8; 32];
    while !r.is_empty() {
        let cm = r.fixed::<32>()?;
        if cm <= last {
            return None;
        }
        let clear = FlowClear::from_bytes(&r.fixed::<33>()?)?;
        pending.insert(cm, clear);
        last = cm;
    }
    Some((reserve, pending))
}

/// What batch `seq` did to the history of the private notes, by the data that it published and the
/// `(anchors, reserve, pending, epoch)` of `prev`, the history before it: [`Told::first`] before batch 0.
/// `Some(None)`: nothing changed. `None`: malformed batch data.
pub(crate) fn notes_in(seq: u64, data: &[u8], prev: &Told) -> Option<Option<Told>> {
    let mut one = Recovered { notes_alone: true, ..Default::default() };
    one.seed_prior_context(prev)?;
    one.extend(seq, extra(without_programs(data)?.0, !accounts_of(data)?.is_empty())?)?;
    let (reserve, pending) = (one.reserve, one.pending);
    Some(one.notes.map(|t| t.with_coded_flow(reserve, &pending)))
}

impl Recovered {
    /// Before the first batch of a network whose private notes, if it has any, are `notes`: an account
    /// without a note has an anchor already, and the first frame says what changes beside it.
    pub(crate) fn begin(ledger: Ledger, bridged_mints: Vec<crate::config::BridgedMint>, notes: Option<&Shielded>) -> Self {
        Recovered {
            ledger,
            bridged_mints,
            anchors: notes.map_or_else(Vec::new, |s| s.anchors().to_vec()),
            ..Default::default()
        }
    }

    /// Pre-populate only the incremental anchor/pending/epoch context from a prior `Told`
    /// without pre-populating `self.notes`, so `extend` returns strictly this batch's delta.
    fn seed_prior_context(&mut self, prev: &Told) -> Option<()> {
        let mut anchors = Vec::with_capacity(prev.anchors.len());
        for a in &prev.anchors {
            let raw = hex::decode(a).ok()?;
            anchors.push(<[u8; 32]>::try_from(raw).ok()?);
        }
        let (reserve, pending) = decode_flow_hex(&prev.flow)?;
        self.anchors = anchors;
        self.reserve = reserve;
        self.pending = pending;
        self.last_epoch = prev.epoch;
        Some(())
    }

    fn extend(&mut self, seq: u64, frame: ExtraFrame<'_>) -> Option<()> {
        match frame {
            ExtraFrame::Empty => Some(()),
            ExtraFrame::V1(bytes) => self.extend_v1(seq, bytes),
            ExtraFrame::V2(bytes) => self.extend_v2(seq, bytes),
        }
    }

    /// Backward-compatible `SSQEXIT1` JSON decoder, for batches published before `SSQEXIT2`.
    fn extend_v1(&mut self, seq: u64, bytes: &[u8]) -> Option<()> {
        if bytes.is_empty() {
            return Some(());
        }
        let mut r = BinReader::new(bytes);
        if r.bool()? {
            let mut next: Told = serde_json::from_slice(r.slice(MOST)?).ok()?;
            if next.seq != seq + 1 || !next.flow.is_empty() || next.epoch < self.last_epoch {
                return None;
            }
            let mut new_anchors = Vec::with_capacity(next.anchors.len());
            for a in &next.anchors {
                let raw = hex::decode(a).ok()?;
                new_anchors.push(<[u8; 32]>::try_from(raw).ok()?);
            }
            for (nf_hex, _) in &next.spent {
                let raw = hex::decode(nf_hex).ok()?;
                self.spent_nullifiers.insert(<[u8; 32]>::try_from(raw).ok()?);
            }
            self.anchors = new_anchors;
            self.last_epoch = next.epoch;
            if let Some(mut old) = self.notes.take() {
                old.leaves.append(&mut next.leaves);
                old.spent.append(&mut next.spent);
                old.records.append(&mut next.records);
                (next.leaves, next.spent, next.records) = (old.leaves, old.spent, old.records);
            }
            self.notes = Some(next);
            self.reserve = [r.u64()?, r.u64()?];
            self.pending.clear();
            let p_len = r.u32()? as usize;
            if p_len > MOST_DELTA_ITEMS {
                return None;
            }
            for _ in 0..p_len {
                if self.pending.insert(r.fixed()?, FlowClear::from_bytes(&r.fixed()?)?).is_some() {
                    return None;
                }
            }
            self.last_notes_commitment = None;
        }
        self.below.extend(Kept::read_all(&mut r)?);
        r.is_empty().then_some(())
    }

    /// Strict proof-bound compact binary `SSQEXIT2` delta decoder.
    /// Validates every field, digest, child state, and trailing-byte check BEFORE mutating `self`
    /// so any failure is 100% atomic.
    fn extend_v2(&mut self, seq: u64, bytes: &[u8]) -> Option<()> {
        if bytes.is_empty() {
            return None;
        }
        let mut r = BinReader::new(bytes);
        let version = r.u8()?;
        if ![V2_VERSION, V2_WHOLE_BELOW].contains(&version) {
            return None;
        }
        let parsed_notes = if r.bool()? {
            let next_seq = r.u64()?;
            if next_seq != seq.checked_add(1)? {
                return None;
            }
            let epoch = r.u64()?;
            if epoch < self.last_epoch {
                return None;
            }
            let pre_commitment = r.fixed::<32>()?;
            let post_commitment = r.fixed::<32>()?;
            let pre_nf_root = r.fixed::<32>()?;
            let post_nf_root = r.fixed::<32>()?;
            if let Some(prev_cm) = self.last_notes_commitment
                && !ct_eq_32(&pre_commitment, &prev_cm)
            {
                return None;
            }
            let reserve = [r.u64()?, r.u64()?];
            let anchors_drop = usize::from(r.u16()?);
            let anchors_push_len = usize::from(r.u16()?);
            if anchors_drop > self.anchors.len() || anchors_push_len > ANCHORS {
                return None;
            }
            let mut anchors_push = Vec::with_capacity(anchors_push_len);
            for _ in 0..anchors_push_len {
                anchors_push.push(r.fixed::<32>()?);
            }
            if (self.anchors.len() - anchors_drop) + anchors_push.len() > ANCHORS {
                return None;
            }

            let leaves_len = r.u32()? as usize;
            if leaves_len > MOST_DELTA_ITEMS {
                return None;
            }
            let mut new_leaves = Vec::with_capacity(leaves_len);
            for _ in 0..leaves_len {
                new_leaves.push(r.fixed::<32>()?);
            }

            let spent_len = r.u32()? as usize;
            if spent_len > MOST_DELTA_ITEMS {
                return None;
            }
            let mut new_spent = Vec::with_capacity(spent_len);
            for _ in 0..spent_len {
                let nf = r.fixed::<32>()?;
                let ep = r.u64()?;
                if ep < self.last_epoch || ep > epoch {
                    return None;
                }
                new_spent.push((nf, ep));
            }

            let pend_len = r.u32()? as usize;
            if pend_len > MOST_DELTA_ITEMS {
                return None;
            }
            let mut pending_deltas = Vec::with_capacity(pend_len);
            for _ in 0..pend_len {
                let cm = r.fixed::<32>()?;
                match r.u8()? {
                    0 => pending_deltas.push(PendingClearDelta::Clear(cm)),
                    1 => {
                        let clear = FlowClear::from_bytes(&r.fixed::<33>()?)?;
                        if !clear.well_formed() {
                            return None;
                        }
                        pending_deltas.push(PendingClearDelta::Set(cm, clear));
                    }
                    _ => return None,
                }
            }

            let rec_slice_start = r.0;
            let rec_len = r.u32()? as usize;
            if rec_len > MOST_DELTA_ITEMS {
                return None;
            }
            let mut new_records = Vec::with_capacity(rec_len);
            for _ in 0..rec_len {
                new_records.push(read_compact_record(&mut r)?);
            }
            let rec_consumed = rec_slice_start.len().checked_sub(r.0.len())?;
            let records_bytes = &rec_slice_start[..rec_consumed];

            let env_len = r.u32()? as usize;
            if env_len > MOST_DELTA_ITEMS {
                return None;
            }
            let mut new_envelopes = Vec::with_capacity(env_len);
            for _ in 0..env_len {
                let raw = r.fixed::<COMPACT_SEED_ENVELOPE_BYTES>()?;
                new_envelopes.push(CompactSeedEnvelope::from_bytes(&raw));
            }

            let claimed_digest = r.fixed::<32>()?;
            let delta = ProofBoundNoteDelta {
                seq: next_seq,
                epoch,
                reserve,
                pre_pool_root: pre_commitment,
                post_pool_root: post_commitment,
                pre_nullifier_root: pre_nf_root,
                post_nullifier_root: post_nf_root,
                new_commitments: new_leaves,
                new_nullifiers: new_spent,
                pending_clears: pending_deltas,
                seed_recoveries: new_envelopes,
            };
            let expected_digest =
                compute_v2_frame_digest(&delta, anchors_drop as u16, &anchors_push, records_bytes);
            if !ct_eq_32(&expected_digest, &claimed_digest) {
                return None;
            }
            Some((delta, anchors_drop, anchors_push, new_records, claimed_digest))
        } else {
            None
        };

        let below = match version {
            _ if self.notes_alone => None,
            V2_WHOLE_BELOW => {
                let mut all = self.below.clone();
                all.extend(Kept::read_all(&mut r)?);
                Some(all)
            }
            _ => Some(Kept::read_changes(&mut r, &self.below)?),
        };
        if below.is_some() && !r.is_empty() {
            return None;
        }

        // All checks (including digest, child states, and zero trailing bytes) passed — commit atomically.
        if let Some((delta, anchors_drop, anchors_push, new_records, claimed_digest)) = parsed_notes {
            self.anchors.drain(..anchors_drop);
            self.anchors.extend_from_slice(&anchors_push);
            self.reserve = delta.reserve;
            for pc in &delta.pending_clears {
                match *pc {
                    PendingClearDelta::Clear(cm) => {
                        self.pending.remove(&cm);
                    }
                    PendingClearDelta::Set(cm, clear) => {
                        self.pending.insert(cm, clear);
                    }
                }
            }
            for &(nf, _) in &delta.new_nullifiers {
                self.spent_nullifiers.insert(nf);
            }
            // Whoever sends an envelope names its note and place, so several may name the same. Only
            // the owner's keys tell which is good: keep all, and take a note once when it is opened.
            self.seed_envelopes.extend_from_slice(&delta.seed_recoveries);

            let mut next_told = Told {
                seq: delta.seq,
                epoch: delta.epoch,
                anchors: self.anchors.iter().map(hex::encode).collect(),
                leaves: delta.new_commitments.iter().map(hex::encode).collect(),
                spent: delta
                    .new_nullifiers
                    .iter()
                    .map(|(nf, ep)| (hex::encode(nf), *ep))
                    .collect(),
                records: new_records,
                flow: String::new(),
            };
            if let Some(mut old) = self.notes.take() {
                old.leaves.append(&mut next_told.leaves);
                old.spent.append(&mut next_told.spent);
                old.records.append(&mut next_told.records);
                (next_told.leaves, next_told.spent, next_told.records) =
                    (old.leaves, old.spent, old.records);
            }
            self.notes = Some(next_told);
            self.last_epoch = delta.epoch;
            self.last_notes_commitment = Some(delta.post_pool_root);
            self.last_v2_delta_seq = Some(seq);
            self.delta_digests.push((seq, claimed_digest));
        }
        if let Some(below) = below {
            self.below = below;
        }
        Some(())
    }

    pub fn seed_envelopes(&self) -> &[CompactSeedEnvelope] {
        &self.seed_envelopes
    }

    pub fn delta_digests(&self) -> &[(u64, Hash)] {
        &self.delta_digests
    }

    pub fn shielded(&self, pool: &PoolEnv, inst: Root) -> Result<(History, Shielded), String> {
        let told = self.notes.as_ref().ok_or("no shielded history in the recovered batches")?;
        let history = History::from_coded(told, self.reserve, &self.pending)?;
        let root = self
            .ledger
            .get(&pool.notes)
            .and_then(Account::as_vk)
            .and_then(|v| narrow(&v.commitment))
            .ok_or("no private notes account at the frozen root")?;
        let s = history.account(pool, inst, &root)?;
        Ok((history, s))
    }

    /// Cacheless seed-only recovery from reconstructed ZODA stripes: validates the restored
    /// `Shielded` account against the frozen ledger root (`History::account`), then recovers 100%
    /// of unspent notes across BOTH compact `CompactSeedEnvelope`s and diversified ML-KEM
    /// `NoteRecord`s while ignoring any malformed/adversarial sender records.
    pub fn recover_unspent_from_seed_keys(
        &self,
        seed_keys: &SeedRecoveryKeys,
        pool: &PoolEnv,
        inst: Root,
    ) -> Result<(Shielded, Vec<Owned>), String> {
        let (history, s) = self.shielded(pool, inst)?;
        let native = note_asset(NATIVE);
        let pool_asset = note_asset(pool.shielded.asset);
        let mut out = Vec::new();
        let mut seen = HashSet::new();

        for env in &self.seed_envelopes {
            let Some(owned) = seed_keys.open_compact_envelope(env) else {
                continue;
            };
            if owned.note.amount == 0
                || (owned.note.asset_id != native && owned.note.asset_id != pool_asset)
            {
                continue;
            }
            let cm = owned.note.commitment();
            let slot_ok = u32::try_from(env.leaf_idx)
                .ok()
                .is_some_and(|idx| s.find(&cm) == Some(idx));
            if !slot_ok {
                continue;
            }
            if s.nullifier(&owned)
                .is_some_and(|nf| !self.spent_nullifiers.contains(&nf))
                && seen.insert(cm)
            {
                out.push(owned);
            }
        }

        let keys = Keys::new(*seed_keys.sk_spend(), seed_keys.nk_view());
        for owned in history.unspent_for_escape(&keys, &s, pool.shielded.asset) {
            if seen.insert(owned.note.commitment()) {
                out.push(owned);
            }
        }
        Ok((s, out))
    }

    /// Cacheless recovery for a user holding ONLY their checksum-verified 24-word mnemonic
    /// (+ optional passphrase), with zero local wallet database or FMD mirror.
    pub fn recover_unspent_from_mnemonic24(
        &self,
        mnemonic: &Mnemonic24,
        passphrase: &str,
        pool: &PoolEnv,
        inst: Root,
    ) -> Result<(Shielded, Vec<Owned>), String> {
        let keys = SeedRecoveryKeys::from_mnemonic24(mnemonic, passphrase);
        self.recover_unspent_from_seed_keys(&keys, pool, inst)
    }

    pub fn account(&self, key: &Root) -> Result<Value, String> {
        let a = self.ledger.get(key).ok_or("no such frozen account")?;
        let held = self.held.get(&address_of(key));
        let page = hex::encode(self.ledger.escape(key, 0).ok_or("no frozen opening")?);
        let bridged = crate::core::bridged_json(&self.ledger, a, &self.bridged_mints);
        let bridge_openings = crate::core::bridge_openings_json(&self.ledger, &self.bridged_mints);
        Ok(json!({
            "lamports": net(&a.holds(), NATIVE).to_string(), "nonce": a.as_vk().map(|v| v.nonce.to_string()),
            "account_hex": hex::encode(a.to_bytes()), "owner_hex": held.map(|h| hex::encode(h.owner)),
            "data_hex": held.map(|h| hex::encode(&h.data)), "number": held.and_then(|h| h.came()).map(|n| n.to_string()),
            "bridged": bridged,
            "bridge_openings": bridge_openings,
            "escape": { "self": page, "one_time": page }
        }))
    }
}

/// Optional owner-provisioned vouchers are scoped to this vault, exact
/// endpoint and sequence. Never follow redirects with payment material.
async fn response(client: &reqwest::Client, vault: &[u8; 32], seq: u64, peer: &str) -> Option<Vec<u8>> {
    let base = peer.trim_end_matches('/');
    let mut get = client.get(format!("{base}/da/zoda/{seq}/stripes"));
    if let Some(dir) = std::env::var_os("SOLANA_SQUARED_ZODA_VOUCHERS") {
        let target = blake3::hash(base.as_bytes()).to_hex();
        let file = std::path::PathBuf::from(dir)
            .join(hex::encode(vault))
            .join(target.as_str())
            .join(format!("{seq}.dtik"));
        match tokio::fs::read(file).await {
            Ok(ticks) if !ticks.is_empty() && ticks.len() <= 8192 * 108 && ticks.len() % 108 == 0 => {
                get = get.body(ticks);
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => (),
            _ => return None,
        }
    }
    let mut r = get.send().await.ok()?.error_for_status().ok()?;
    if r.content_length().is_some_and(|n| n > super::MAX_REPLY as u64) {
        return None;
    }
    let mut data = Vec::new();
    while let Some(chunk) = r.chunk().await.ok()? {
        if chunk.len() > super::MAX_REPLY - data.len() {
            return None;
        }
        data.extend_from_slice(&chunk);
    }
    Some(data)
}

/// Bound concurrent reads. Dropping the stream cancels the other requests
/// as soon as k distinct openings pass, including boundary copies.
async fn fetch(
    client: &reqwest::Client,
    peers: &[String],
    anchor: &Handoff,
    epoch: u64,
    seq: u64,
    prev: &[u8; 50],
    trail: &[u8; 32],
) -> Result<(Header, Vec<u8>), String> {
    let mut replies = stream::iter(peers.iter().map(|url| response(client, &anchor.instance, seq, url))).buffer_unordered(8);
    let mut found = None;
    while let Some(reply) = replies.next().await {
        let Some(b) = reply else { continue };
        let Some((h, packet)) = certified_rows(anchor, seq, prev, trail, &b) else {
            continue;
        };
        if h.epoch != epoch {
            continue;
        }
        let (header, rows) = found.get_or_insert_with(|| (h, Collector::new(&h.zoda)));
        if h == *header && rows.take(packet) {
            break;
        }
    }
    let (h, rows) = found.ok_or_else(|| format!("batch {seq}: no stake-certified header"))?;
    Ok((h, rows.finish().map_err(|e| format!("batch {seq}: {e:?}"))?))
}

/// The least and the most batches that the vault's settlements can cover. A custody vault counts
/// settlements, and each is of one batch or of several of one epoch, whose committee signs it: `n`
/// settlements end no later than the first `n` epochs do. Any other vault counts batches.
pub(crate) fn covered(custody: Option<Shares>, settlements: u64) -> std::ops::RangeInclusive<u64> {
    settlements..=custody.map_or(settlements, |s| s.start(settlements))
}

/// Replay certified batches from genesis to the first that leaves the frozen state and inbox, and ask
/// for none after it. The vault's own count is of settlements ([`covered`]), so it only bounds how many
/// batches that takes. A certificate from after the freeze advances nothing.
pub fn reconstruct_escape_from_zoda_stripes(m: &NetworkManifest, vault: &L1VaultSnapshot, peers: &[String]) -> Result<Recovered, String> {
    if !vault.frozen {
        return Err("the vault has not frozen".into());
    }
    let anchor = m.handoff()?;
    if anchor.instance != m.vault_address()? {
        return Err("the roster names a different vault".into());
    }
    let pool_env = PoolEnv::of(m)?;
    let named: [u8; 32] = crate::config::decode_hex_exact("step_instance_hex", &m.step_instance_hex)?;
    let notes = pool_env.as_ref().map(|p| Shielded::new(p.shielded, dsig_solana_wire::claim_run::dg(&named), p.notes, 0));
    let mut state = Recovered::begin(m.genesis_ledger()?, m.bridged_mints.clone(), notes.as_ref());
    let runtime = tokio::runtime::Builder::new_current_thread()
        .enable_all()
        .build()
        .map_err(|e| e.to_string())?;
    let client = reqwest::Client::builder()
        .redirect(reqwest::redirect::Policy::none())
        .timeout(Duration::from_secs(20))
        .build()
        .map_err(|e| e.to_string())?;
    let (mut trail, mut inbox_chain) = ([0; 32], [0; 32]);
    let covered = covered(m.custody.as_ref().map(|_| m.vault_shares()), vault.seq);
    let frozen = |l: &Ledger| l.commitment().as_slice() == vault.state && l.inbox == vault.inbox;
    while state.batches < *covered.start() || !frozen(&state.ledger) {
        let seq = state.batches;
        // What was taken from the inbox stays taken, so past the vault's count no batch leaves its state.
        if state.ledger.inbox > vault.inbox {
            return Err(format!("recovered ledger differs from the frozen vault: {seq} batches take more from the inbox than it settled"));
        }
        if seq >= *covered.end() {
            return Err(format!("recovered ledger differs from the frozen vault after {seq} batches, the most that {} settlements cover", vault.seq));
        }
        let (h, data) = runtime.block_on(fetch(
            &client,
            peers,
            &anchor,
            m.shares().epoch_of(seq),
            seq,
            &state.ledger.commitment(),
            &trail,
        )).map_err(|e| format!("the frozen state is not reached: {e}"))?;
        let (deposits, exits) = flows_of(&data).ok_or("invalid recovered crossings")?;
        let images = accounts_of(&data).ok_or("invalid recovered account images")?;
        let at = Place {
            instance: h.instance,
            epoch: h.epoch,
            seq,
            inbox_chain,
            tip: h.tip,
            trail,
        };
        if header_of(&at, state.ledger.inbox, &h.prev_state, &h.post_state, &deposits, &exits, h.zoda).ok() != Some(h) {
            return Err(format!("batch {seq} has different crossings"));
        }
        state.ledger.replay(&data).map_err(|e| format!("batch {seq} replay: {e:?}"))?;
        if h.post_state != state.ledger.commitment() {
            return Err(format!("batch {seq} state mismatch"));
        }
        state.programs.extend(programs_of(&data).ok_or("invalid recovered programs")?);
        without_programs(&data)
            .and_then(|d| extra(d.0, !images.is_empty()))
            .and_then(|f| state.extend(seq, f))
            .ok_or("invalid escape data")?;
        // Bind each batch's SSQEXIT2 post_commitment directly against the settled ledger account.
        if state.last_v2_delta_seq == Some(seq)
            && let Some(pool) = &pool_env
            && let Some(claimed_post) = state.last_notes_commitment
        {
            let ledger_post = state
                .ledger
                .get(&pool.notes)
                .and_then(Account::as_vk)
                .and_then(|v| narrow(&v.commitment))
                .map(|r| root_bytes(&r))
                .ok_or_else(|| format!("batch {seq}: missing shielded account in replayed ledger"))?;
            if !ct_eq_32(&claimed_post, &ledger_post) {
                return Err(format!("batch {seq}: SSQEXIT2 post commitment differs from settled ledger"));
            }
        }
        state.held.extend(images);
        state.held.retain(|k, h| state.ledger.data_of(&key_of(k)) == Some(h.digest()));
        (trail, inbox_chain) = (h.leaves(&HostKeccak256), h.inbox_chain);
        state.batches += 1;
    }
    if let Some(tree) = m.execution.tree()? {
        Kept::hold(&state.below, &state.ledger, &Code { tree })?;
    }
    Ok(state)
}

/// The reader that the browser has: what `escape.wasm` makes of the batches when no node is left.
#[cfg(test)]
#[path = "../../../../dreggference/web/wallet-ext/escape-wasm/src/note_frames.rs"]
mod browser;

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cli::{KeygenOptions, generate_cluster_configs};
    use dreggference_wire::pool5::DrgPool5Note;
    use panzk_zkvm::solana_squared::{
        VkAccount,
        batch::{publish, stripes},
        shielded_amm::{Opening, owner_of, pay_to},
        step::wide,
    };

    /// Epochs of 1, 8, 8, ... batches: a settlement is of batches of one epoch.
    #[test]
    fn settlements_cover_no_more_batches_than_their_epochs_have() {
        let uneven = Some(Shares { first: 1, each: 8 });
        for (settlements, most) in [(0, 0), (1, 1), (2, 9), (3, 17)] {
            assert_eq!(covered(uneven, settlements), settlements..=most);
        }
        assert_eq!(covered(None, 2), 2..=2);
        assert_eq!(covered(uneven, u64::MAX), u64::MAX..=u64::MAX);
    }

    fn roots_to_bytes(roots: &[Root]) -> Vec<u8> {
        roots
            .iter()
            .flat_map(|r| r.iter().flat_map(|w| w.to_le_bytes()))
            .collect()
    }

    fn encode_legacy_v1_trailer(
        seq: u64,
        s: &Shielded,
        leaves: &NoteLog<Hash>,
        spent: &NoteLog<(Hash, u64)>,
        records: &[ShieldedRecordWire],
        had: [usize; 3],
    ) -> Vec<Root> {
        let mut w = BinWriter::new();
        w.bool(true);
        let told = Told::of(seq, s, leaves, spent, records.iter(), had);
        w.bytes(&serde_json::to_vec(&told).unwrap());
        for x in s.reserve() {
            w.u64(x);
        }
        w.u32(s.pending().len() as u32);
        for (cm, clear) in s.pending() {
            w.fixed(cm);
            w.fixed(&clear.to_bytes());
        }
        Kept::write_all(&mut w, &Below::new());
        pad_and_frame_roots(w.finish(), MAGIC_V1)
    }

    fn test_pool() -> (PoolEnv, Root) {
        let dir = tempfile::tempdir().unwrap();
        let opts = KeygenOptions {
            max_seqs: 1,
            max_rounds: 1,
            ticket_bits: 0,
            ..KeygenOptions::new(dir.path().join("net"))
        };
        let pool = PoolEnv::of(&generate_cluster_configs(&opts).unwrap().manifest)
            .unwrap()
            .unwrap();
        (pool, [7; 4])
    }

    /// The account of private notes that a network begins with, and a reader before its first batch.
    fn begins(pool: &PoolEnv, inst: Root) -> (Shielded, Recovered) {
        let s = Shielded::new(pool.shielded, inst, pool.notes, 0);
        let r = Recovered::begin(Ledger::default(), vec![], Some(&s));
        (s, r)
    }

    /// A ledger whose account of private notes is `s`.
    fn ledger_of(pool: &PoolEnv, s: &Shielded) -> Ledger {
        let vk = [5; 4];
        let acc = Account::Vk(VkAccount { vk: wide(&vk), floor: None, commitment: wide(&s.commitment()), nonce: 0, port: vec![] });
        Ledger::genesis(vec![(pool.notes, acc)], &[vk]).unwrap()
    }

    /// The account as its own legs leave it, from the first on, with every root that they leave: more of them than it keeps.
    #[test]
    fn notes_come_back_from_the_very_first_frame() {
        let (pool, inst) = test_pool();
        let (mut pre, mut rec) = begins(&pool, inst);
        assert_eq!(pre.anchors().len(), 1, "an account without a note has a root");
        let mut told = Told::first(0, &pre);
        let (mut leaves, spent) = (NoteLog::default(), NoteLog::default());
        for seq in 0..ANCHORS as u64 + 2 {
            let mut salt = [0; 24];
            salt[..8].copy_from_slice(&seq.to_le_bytes());
            let note = DrgPool5Note::standard(note_asset(NATIVE), 1000 + seq, [3; 32], salt);
            let post = pre.shield(vec![note], seq, Opening { exits: vec![], keys: vec![] }, 0).unwrap().after;
            leaves.append(&[note.commitment()]);
            let frame = roots_to_bytes(
                &encode_v2_trailer(seq, Some(&pre), Some(&post), seq as usize, &leaves, 0, &spent, &[], &[], [&Below::new(); 2]).unwrap(),
            );
            rec.extend(seq, extra(&frame, false).unwrap()).unwrap();
            // As a follower goes on, from the first batch too.
            let mut one = Recovered::default();
            one.seed_prior_context(&told).unwrap();
            one.extend(seq, extra(&frame, false).unwrap()).unwrap();
            let (reserve, pending) = (one.reserve, one.pending);
            told.then(one.notes.unwrap().with_coded_flow(reserve, &pending));
            if [0, 1, ANCHORS as u64 - 1, ANCHORS as u64, ANCHORS as u64 + 1].contains(&seq) {
                rec.ledger = ledger_of(&pool, &post);
                let (_, back) = rec.shielded(&pool, inst).unwrap();
                assert_eq!((back.commitment(), back.anchors()), (post.commitment(), post.anchors()), "after batch {seq}");
                let back = History::of(&told).unwrap().account(&pool, inst, &post.commitment()).unwrap();
                assert_eq!(back.anchors(), post.anchors());
            }
            pre = post;
        }
    }

    /// A tape in which an account came down, where it has images, and a program was deployed, where it has programs.
    fn tape(images: bool, programs: bool) -> Vec<u8> {
        let mut words = vec![0u64; 20];
        if images {
            words.extend([13, 0, 0, 0]);
            words.extend([5; 16]);
        }
        if programs {
            words.extend([14, 0, 0, 0]);
            words.extend(dsig_solana_wire::deployed::vk());
            words.extend([6; 16]);
        }
        words.extend([3, 0, 0, 0]);
        words.iter().flat_map(|w| w.to_le_bytes()).collect()
    }

    #[test]
    fn a_directory_cannot_claim_more_words_than_the_batch_has() {
        for mark in [b"ssq-dir2", b"ssq-dir3"] {
            let mut data = tape(false, false);
            data.extend(mark);
            data.extend(u64::MAX.to_le_bytes());
            assert!(extra(&data, false).is_none());
            assert!(browser::frame(&data).is_err());
        }
    }

    /// The browser reads what this writes: old frames and then new ones, more roots than the account keeps, records with a payout's seal, escrows that come
    /// and go and a reserve, under the names' directory, Solana images and deployed programs too. It comes to the history that this reader has.
    /// Whoever deploys a program chooses how its file ends, and this one ends as a frame of notes does.
    #[test]
    fn a_browser_reads_the_frames_of_every_batch() {
        let (pool, inst) = test_pool();
        let (mut pre, mut rec) = begins(&pool, inst);
        let mut there = browser::NoteFrames::new(&pre.note_root());
        let (mut leaves, mut spent) = (NoteLog::<Hash>::default(), NoteLog::<(Hash, u64)>::default());
        let (mut roots, mut waits) = (pre.anchors().to_vec(), BTreeMap::new());
        let clear = FlowClear { tick: 3, price: 13, size: 2, k_buy: 19, k_sell: 256 };
        let hash = |kind: u8, n: u64| -> Hash { std::array::from_fn(|i| if i < 8 { n.to_le_bytes()[i] } else { kind }) };
        for seq in 0..ANCHORS as u64 + 4 {
            let had = [leaves.len(), spent.len(), 0];
            let cm = hash(1, seq);
            leaves.append(&[cm]);
            if seq % 3 == 1 {
                spent.append(&[(hash(2, seq), 0)]);
            }
            roots.push(hash(3, seq));
            roots.drain(..roots.len().saturating_sub(ANCHORS));
            if seq % 2 == 0 { waits.insert(hash(4, seq / 4), clear) } else { waits.pop_first().map(|x| x.1) };
            let all = |l: &NoteLog<Hash>| l.iter().copied().collect::<Vec<_>>();
            let gone: Vec<(Hash, u64)> = spent.iter().copied().collect();
            let mut post = Shielded::restore(pool.shielded, inst, pool.notes, 0, &all(&leaves), roots.clone(), &gone, 0).unwrap();
            post.restore_reserve([seq * 7, seq]);
            post.restore_pending(waits.clone());
            let sealed_hex = (seq % 2 == 1).then(|| hex::encode([seq as u8; 72]));
            let record = ShieldedRecordWire { commitment_hex: hex::encode(cm), leaf_index: seq, ciphertext_hex: "ab".repeat(1200), body_hex: "cd".repeat(40), sealed_hex };
            let records = [record];
            let frame = roots_to_bytes(&if seq < 3 {
                encode_legacy_v1_trailer(seq + 1, &post, &leaves, &spent, &records, had)
            } else {
                encode_v2_trailer(seq, Some(&pre), Some(&post), had[0], &leaves, had[1], &spent, &records, &[], [&Below::new(); 2]).unwrap()
            });
            // Exercise the actual publisher as well as a legacy directory and no directory.
            let part = |end: &[u8; 8]| [&[9u8; 16][..], end, &3u64.to_le_bytes()].concat();
            let (images, programs) = (seq % 4 > 1, seq % 5 > 2);
            let mut data = [tape(images, programs), frame].concat();
            match seq % 3 {
                0 => {}
                1 => data.extend([&[9u8; 24][..], b"ssq-dir2", &3u64.to_le_bytes()].concat()),
                _ => {
                    let mut book = crate::names::Book::default();
                    book.answer([9; 32], crate::names::Outcome::Refused);
                    let directory = book.published();
                    assert!(!directory.is_empty());
                    data.extend(roots_to_bytes(&directory));
                }
            }
            if images { data.extend(part(b"SSQEXIT2")) }
            if programs { data.extend(part(b"SSQEXIT1")) }
            let frame = extra(without_programs(&data).unwrap().0, images).unwrap();
            assert!(!matches!(frame, ExtraFrame::Empty), "lost note frame at {seq}");
            assert!(browser::frame(&data).unwrap().is_some(), "browser lost note frame at {seq}");
            rec.extend(seq, frame).unwrap();
            there.batch(seq, &data).unwrap();
            // A batch in which nothing happened to notes, and what is no batch.
            there.batch(seq, &tape(false, false)).unwrap();
            assert!(there.batch(seq, &[0; 64]).is_err());
            pre = post;
        }
        let told = rec.notes.clone().unwrap().with_coded_flow(rec.reserve, &rec.pending);
        let read = there.finish().unwrap();
        assert_eq!(serde_json::to_value(&read).unwrap(), told.json());
        assert_eq!((read.anchors.len(), read.records.len()), (ANCHORS, ANCHORS + 4));
        // As the page hands it on, it is the account's.
        let back: Told = serde_json::from_value(serde_json::to_value(&read).unwrap()).unwrap();
        History::of(&back).unwrap().account(&pool, inst, &pre.commitment()).unwrap();
    }

    #[test]
    fn a_frame_needs_the_account_before_it() {
        let (pool, inst) = test_pool();
        let (s, _) = begins(&pool, inst);
        let leaves = NoteLog::from(vec![[1; 32]]);
        let post = Shielded::restore(pool.shielded, inst, pool.notes, 0, &[[1; 32]], vec![], &[], 0).unwrap();
        let encode = |pre| encode_v2_trailer(0, pre, Some(&post), 0, &leaves, 0, &NoteLog::default(), &[], &[], [&Below::new(); 2]);
        assert!(encode(None).is_err());
        assert!(encode(Some(&s)).is_ok());
    }

    #[test]
    fn ssqexit2_binary_delta_eliminates_quadratic_bloat_and_rejects_tamper_replay_splice() {
        let (pool, inst) = test_pool();
        let alice = SeedRecoveryKeys::from_mnemonic24(&Mnemonic24::from_entropy([0x21; 32]), "pw");
        let guard = alice.guardian_root(&[1; 8]);
        let mut leaves = NoteLog::<Hash>::default();
        let spent = NoteLog::<(Hash, u64)>::default();
        let mut s_prev = Shielded::new(pool.shielded, inst, pool.notes, 0);
        let mut anchors_acc = Vec::new();
        let mut pending_acc = BTreeMap::new();
        let clear = FlowClear { tick: 3, price: 13, size: 2, k_buy: 19, k_sell: 256 };

        let mut v2_frames = Vec::new();
        let mut v1_sizes = Vec::new();
        let mut v2_sizes = Vec::new();

        // 8 batches, each adding 1 note + 1 anchor + 1 pending escrow; compare V2 delta vs V1 JSON.
        for b in 0u64..8 {
            let pre_leaves_len = leaves.len();
            let note = DrgPool5Note::standard(
                note_asset(NATIVE),
                1000 + b,
                owner_of(alice.sk_spend(), &guard),
                [b as u8 + 1; 24],
            );
            let cm = note.commitment();
            leaves.append(&[cm]);
            anchors_acc.push([b as u8 + 10; 32]);
            pending_acc.insert([b as u8 + 40; 32], clear);
            let mut s_post = Shielded::restore(
                pool.shielded,
                inst,
                pool.notes,
                0,
                &leaves.iter().copied().collect::<Vec<_>>(),
                anchors_acc.clone(),
                &[],
                0,
            )
            .unwrap();
            s_post.restore_pending(pending_acc.clone());
            s_post.restore_reserve([b, b * 2]);
            let env = alice.seal_compact_envelope(&note, &guard, b, [b as u8 + 70; 24]).unwrap();

            let v2 = encode_v2_trailer(
                b,
                Some(&s_prev),
                Some(&s_post),
                pre_leaves_len,
                &leaves,
                0,
                &spent,
                &[],
                &[env],
                [&Below::new(); 2],
            )
            .unwrap();
            let v1 = encode_legacy_v1_trailer(b + 1, &s_post, &leaves, &spent, &[], [pre_leaves_len, 0, 0]);

            let v2_bytes = roots_to_bytes(&v2);
            let v1_bytes = roots_to_bytes(&v1);
            v2_sizes.push(v2_bytes.len());
            v1_sizes.push(v1_bytes.len());
            v2_frames.push(v2_bytes);
            s_prev = s_post;
        }

        // V2 frame size stays O(1) across all 8 batches (strictly per-batch delta), whereas V1 grows!
        assert_eq!(v2_sizes[1], v2_sizes[7], "SSQEXIT2 per-batch delta size must stay constant");
        assert!(v1_sizes[7] > v1_sizes[1], "legacy SSQEXIT1 grows with anchors + pending map");
        assert!(v2_sizes[7] < v1_sizes[7], "SSQEXIT2 must be strictly smaller than SSQEXIT1 JSON");

        // Honest multi-batch fold succeeds.
        let begin = || begins(&pool, inst).1;
        let mut rec = begin();
        for (seq, bytes) in v2_frames.iter().enumerate() {
            let f = extra(bytes, false).unwrap();
            assert!(matches!(f, ExtraFrame::V2(_)));
            rec.extend(seq as u64, f).unwrap();
        }
        assert_eq!(rec.seed_envelopes().len(), 8);
        assert_eq!(rec.delta_digests().len(), 8);

        // 1-bit tamper in the middle of frame 0 breaks recovery_delta_digest!
        let mut tampered = v2_frames[0].clone();
        tampered[40] ^= 1;
        assert!(begin().extend(0, extra(&tampered, false).unwrap()).is_none());

        // Replaying frame 0 at seq 1 (stale / duplicate sequence) must fail!
        let mut replay = begin();
        replay.extend(0, extra(&v2_frames[0], false).unwrap()).unwrap();
        assert!(replay.extend(1, extra(&v2_frames[0], false).unwrap()).is_none());

        // Skipping frame 1 (splicing frame 2 onto frame 0) fails pre_commitment & seq check!
        assert!(replay.extend(1, extra(&v2_frames[2], false).unwrap()).is_none());
        assert!(replay.extend(2, extra(&v2_frames[2], false).unwrap()).is_none());

        // Non-zero trailer padding byte rejected!
        let mut bad_pad = v2_frames[0].clone();
        let payload_len = u64::from_le_bytes(*bad_pad.last_chunk::<8>().unwrap()) as usize;
        assert!(payload_len < bad_pad.len() - 16);
        bad_pad[payload_len] ^= 1;
        assert!(extra(&bad_pad, false).is_none());

        // Trailing garbage inside payload leaves Recovered untouched (atomic refusal)!
        let ExtraFrame::V2(raw_payload) = extra(&v2_frames[0], false).unwrap() else {
            panic!("expected V2");
        };
        let mut with_trailing = raw_payload.to_vec();
        with_trailing.push(0x42);
        let mut atomic_rec = begin();
        assert!(atomic_rec.extend(0, ExtraFrame::V2(&with_trailing)).is_none());
        assert!(atomic_rec.seed_envelopes().is_empty());
        assert!(atomic_rec.delta_digests().is_empty());

        let first = begins(&pool, inst).0;
        let dup_note = DrgPool5Note::standard(note_asset(NATIVE), 55, owner_of(alice.sk_spend(), &guard), [0xfe; 24]);

        // An epoch before the last one's is refused, and the same change without it is not.
        let one_leaf = NoteLog::from(vec![dup_note.commitment()]);
        let at = |anchor, epoch| Shielded::restore(pool.shielded, inst, pool.notes, 0, &[dup_note.commitment()], vec![[anchor; 32]], &[], epoch).unwrap();
        let frame = |seq, pre: &Shielded, post: &Shielded, had| {
            roots_to_bytes(&encode_v2_trailer(seq, Some(pre), Some(post), had, &one_leaf, 0, &spent, &[], &[], [&Below::new(); 2]).unwrap())
        };
        let mut ep_rec = begin();
        ep_rec.extend(0, extra(&frame(0, &first, &at(1, 2), 0), false).unwrap()).unwrap();
        assert!(ep_rec.extend(1, extra(&frame(1, &at(1, 2), &at(2, 1), 1), false).unwrap()).is_none());
        assert!(ep_rec.extend(1, extra(&frame(1, &at(1, 2), &at(2, 2), 1), false).unwrap()).is_some());
    }

    #[test]
    fn ssqexit2_one_new_payment_per_batch_has_linear_total_wire_size() {
        let (pool, inst) = test_pool();
        let mut leaves = NoteLog::default();
        let spent = NoteLog::default();
        let mut records = Vec::new();
        let mut prev = Shielded::new(pool.shielded, inst, pool.notes, 0);
        let mut recovered = begins(&pool, inst).1;
        let mut sizes = Vec::new();
        for seq in 0..8u64 {
            let cm = [seq as u8 + 1; 32];
            leaves.append(&[cm]);
            records.push(ShieldedRecordWire {
                commitment_hex: hex::encode(cm),
                leaf_index: seq,
                ciphertext_hex: hex::encode([seq as u8; 96]),
                body_hex: hex::encode([0x42; 40]),
                sealed_hex: None,
            });
            let next = Shielded::restore(
                pool.shielded, inst, pool.notes, 0, &leaves.iter().copied().collect::<Vec<_>>(),
                vec![[seq as u8 + 10; 32]], &[], 0,
            ).unwrap();
            let encode = |log: &[ShieldedRecordWire]| {
                encode_v2_trailer(
                    seq, Some(&prev), Some(&next), leaves.len() - 1, &leaves,
                    0, &spent, log, &[], [&Below::new(); 2],
                ).unwrap()
            };
            let frame = encode(&records);
            // Same bytes (including digest) with a cumulative log or Draft's reset list.
            assert_eq!(frame, encode(&records[records.len() - 1..]));
            let bytes = roots_to_bytes(&frame);
            sizes.push(bytes.len());
            recovered.extend(seq, extra(&bytes, false).unwrap()).unwrap();
            let got = &recovered.notes.as_ref().unwrap().records;
            assert_eq!(got.len(), records.len());
            assert_eq!(got.last().unwrap().leaf_index, seq);
            assert_eq!(got.last().unwrap().commitment_hex, hex::encode(cm));
            prev = next;
        }
        assert!(sizes.iter().all(|&n| n == sizes[0]), "frame sizes {sizes:?}");
        assert_eq!(sizes.iter().sum::<usize>(), 8 * sizes[0]);
        assert!(encode_v2_trailer(
            8, Some(&prev), Some(&prev), leaves.len() + 1, &leaves, 0, &spent,
            &records, &[], [&Below::new(); 2],
        ).is_err());
    }

    #[test]
    fn ssqexit1_frames_read_before_ssqexit2_ones() {
        let (pool, inst) = test_pool();
        let mut leaves = NoteLog::<Hash>::default();
        let spent = NoteLog::<(Hash, u64)>::default();

        // Batch 0 encoded as legacy SSQEXIT1.
        let cm0 = [0x11; 32];
        leaves.append(&[cm0]);
        let s0 = Shielded::restore(pool.shielded, inst, pool.notes, 0, &[cm0], vec![[0xaa; 32]], &[], 0).unwrap();
        let v1_bytes = roots_to_bytes(&encode_legacy_v1_trailer(1, &s0, &leaves, &spent, &[], [0; 3]));

        // Batch 1 encoded as SSQEXIT2, right after SSQEXIT1.
        let cm1 = [0x22; 32];
        leaves.append(&[cm1]);
        let s1 = Shielded::restore(
            pool.shielded,
            inst,
            pool.notes,
            0,
            &[cm0, cm1],
            vec![[0xaa; 32], [0xbb; 32]],
            &[],
            0,
        )
        .unwrap();
        let v2_bytes = roots_to_bytes(
            &encode_v2_trailer(1, Some(&s0), Some(&s1), 1, &leaves, 0, &spent, &[], &[], [&Below::new(); 2]).unwrap(),
        );

        let mut rec = begins(&pool, inst).1;
        let f0 = extra(&v1_bytes, false).unwrap();
        assert!(matches!(f0, ExtraFrame::V1(_)));
        rec.extend(0, f0).unwrap();
        let f1 = extra(&v2_bytes, false).unwrap();
        assert!(matches!(f1, ExtraFrame::V2(_)));
        rec.extend(1, f1).unwrap();

        let vk = [5; 4];
        let acc = Account::Vk(VkAccount {
            vk: wide(&vk),
            floor: None,
            commitment: wide(&s1.commitment()),
            nonce: 0,
            port: vec![],
        });
        rec.ledger = Ledger::genesis(vec![(pool.notes, acc)], &[vk]).unwrap();
        let (_hist, restored) = rec.shielded(&pool, inst).unwrap();
        assert_eq!(restored.commitment(), s1.commitment());
        assert_eq!(restored.anchors(), s1.anchors());
    }

    #[test]
    fn seed_only_24_word_wallet_recovery_from_reconstructed_zoda_stripes() {
        recover_from_stripes(Bad::Elsewhere);
    }

    /// Where an envelope that does not open names the note and place of one that does.
    #[derive(Clone, Copy, PartialEq)]
    enum Bad {
        Elsewhere,
        Before,
        Beside,
        After,
    }

    #[test]
    fn a_bad_envelope_hides_no_good_one_of_the_same_note() {
        for bad in [Bad::Before, Bad::Beside, Bad::After] {
            recover_from_stripes(bad);
        }
    }

    fn recover_from_stripes(bad: Bad) {
        let (pool, inst) = test_pool();
        let mnemonic = Mnemonic24::from_entropy([0x5a; 32]);
        let alice = SeedRecoveryKeys::from_mnemonic24(&mnemonic, "recovery-passphrase");
        let bob = SeedRecoveryKeys::from_mnemonic24(&Mnemonic24::from_entropy([0x9c; 32]), "");

        // Alice receives 3 notes across batches 0..3:
        // - Note A (batch 0): diversified ML-KEM NoteRecord (later SPENT in batch 1)
        // - Note B (batch 0): CompactSeedEnvelope (remains UNSPENT)
        // - Note C (batch 1): CompactSeedEnvelope + adversarial malformed record injected alongside it (remains UNSPENT)
        // - Note D (batch 2): Bob's note (foreign, must NOT appear in Alice's recovery)
        let alice_addr = alice.payment_address(&[1; 8]);
        let (note_a, rec_a) = pay_to(&alice_addr, NATIVE, 111_000, &[0x11; 32]).unwrap();
        let rec_a_wire = ShieldedRecordWire {
            commitment_hex: hex::encode(rec_a.cm),
            leaf_index: 0,
            ciphertext_hex: hex::encode(rec_a.kem.as_slice()),
            body_hex: hex::encode(rec_a.body),
            sealed_hex: None,
        };
        let guard_b = alice.guardian_root(&[2; 8]);
        let note_b = DrgPool5Note::standard(note_asset(NATIVE), 222_000, owner_of(alice.sk_spend(), &guard_b), [0x22; 24]);
        let env_b = alice.seal_compact_envelope(&note_b, &guard_b, 1, [0x31; 24]).unwrap();

        let guard_c = alice.guardian_root(&[3; 8]);
        let note_c = DrgPool5Note::standard(note_asset(NATIVE), 333_000, owner_of(alice.sk_spend(), &guard_c), [0x33; 24]);
        let env_c = alice.seal_compact_envelope(&note_c, &guard_c, 2, [0x32; 24]).unwrap();

        // Malformed sender-chosen record targeting Alice's commitment with corrupted AEAD tag:
        // must be silently skipped without blocking Note C!
        // It names a place that is nobody's, C's in the batch before C or beside it, or B's in the batch after B.
        let mut malformed_env = if bad == Bad::After { env_b } else { env_c };
        if bad == Bad::Elsewhere {
            malformed_env.leaf_idx = 99;
        }
        malformed_env.aead_ct[0] ^= 0xff;

        let guard_d = bob.guardian_root(&[4; 8]);
        let note_d = DrgPool5Note::standard(note_asset(NATIVE), 444_000, owner_of(bob.sk_spend(), &guard_d), [0x44; 24]);
        let env_d = bob.seal_compact_envelope(&note_d, &guard_d, 3, [0x34; 24]).unwrap();

        let clear = FlowClear { tick: 5, price: 20, size: 4, k_buy: 11, k_sell: 13 };
        let escrow_cm = [0xee; 32];

        // Batch 0: notes [A, B], pending = {escrow_cm -> clear}, reserve = [5, 9]
        let mut leaves = NoteLog::from(vec![note_a.commitment(), note_b.commitment()]);
        let mut spent = NoteLog::<(Hash, u64)>::default();
        let mut s0 = Shielded::restore(
            pool.shielded,
            inst,
            pool.notes,
            0,
            &[note_a.commitment(), note_b.commitment()],
            vec![[0xa0; 32]],
            &[],
            0,
        )
        .unwrap();
        s0.restore_pending(BTreeMap::from([(escrow_cm, clear)]));
        s0.restore_reserve([5, 9]);
        let (genesis, mut recovered) = begins(&pool, inst);
        let (envs_0, envs_1) = match bad {
            Bad::Before => (vec![malformed_env, env_b], vec![env_c]),
            // Twice the bad one, and the good one twice.
            Bad::Beside => (vec![env_b], vec![malformed_env, malformed_env, env_c, env_c]),
            Bad::Elsewhere | Bad::After => (vec![env_b], vec![malformed_env, env_c]),
        };
        let t0 = roots_to_bytes(
            &encode_v2_trailer(0, Some(&genesis), Some(&s0), 0, &leaves, 0, &spent, &[rec_a_wire], &envs_0, [&Below::new(); 2]).unwrap(),
        );

        // Compute Note A's exact nullifier so batch 1 spends Note A.
        let owned_a = rec_a.open(&alice.wallet(), alice.sk_spend()).unwrap();
        let nf_a = s0.nullifier(&owned_a).unwrap();

        // Batch 1: adds Note C, spends Note A, clears escrow_cm, updates reserve = [0, 0]
        leaves.append(&[note_c.commitment()]);
        spent.append(&[(nf_a, 1)]);
        let s1 = Shielded::restore(
            pool.shielded,
            inst,
            pool.notes,
            0,
            &[note_a.commitment(), note_b.commitment(), note_c.commitment()],
            vec![[0xa0; 32], [0xa1; 32]],
            &[(nf_a, 1)],
            1,
        )
        .unwrap();
        let t1 = roots_to_bytes(
            &encode_v2_trailer(
                1,
                Some(&s0),
                Some(&s1),
                2,
                &leaves,
                0,
                &spent,
                &[],
                &envs_1,
                [&Below::new(); 2],
            )
            .unwrap(),
        );

        // Batch 2: adds Bob's Note D
        leaves.append(&[note_d.commitment()]);
        let s2 = Shielded::restore(
            pool.shielded,
            inst,
            pool.notes,
            0,
            &[note_a.commitment(), note_b.commitment(), note_c.commitment(), note_d.commitment()],
            vec![[0xa0; 32], [0xa1; 32], [0xa2; 32]],
            &[(nf_a, 1)],
            1,
        )
        .unwrap();
        let t2 = roots_to_bytes(
            &encode_v2_trailer(2, Some(&s1), Some(&s2), 3, &leaves, 1, &spent, &[], &[env_d], [&Below::new(); 2]).unwrap(),
        );

        // Publish every batch trailer into a real ZODA codeword, drop >50% of stripes, corrupt
        // one stripe, reconstruct raw bytes purely from surviving ZODA stripes, and fold!
        for (seq, raw_trailer) in [t0, t1, t2].iter().enumerate() {
            let (zoda, state) = publish(raw_trailer).unwrap();
            let k = state.plan().rows();
            let n = state.plan().encoded_rows();
            // Keep only every second stripe past k (dropping >50% of encoded rows), plus one corrupted packet.
            let surviving_indices: Vec<usize> = (0..n).step_by(2).take(k + 2).collect();
            let good_pkt = stripes::pack(&state, surviving_indices.into_iter()).unwrap();
            let mut bad_pkt = stripes::pack(&state, 0..1).unwrap();
            bad_pkt[13] ^= 1;
            let reconstructed =
                stripes::reconstruct_escape_from_zoda_stripes(&zoda, [bad_pkt.as_slice(), good_pkt.as_slice()])
                    .unwrap();
            assert_eq!(&reconstructed, raw_trailer);
            let frame = extra(&reconstructed, false).unwrap();
            recovered.extend(seq as u64, frame).unwrap();
        }

        assert_eq!(recovered.seed_envelopes(), [envs_0, envs_1, vec![env_d]].concat());
        assert_eq!(recovered.delta_digests().len(), 3);

        // Attach the final frozen ledger account commitment for pool.notes.
        let vk = [9; 4];
        let notes_acc = Account::Vk(VkAccount {
            vk: wide(&vk),
            floor: None,
            commitment: wide(&s2.commitment()),
            nonce: 0,
            port: vec![],
        });
        recovered.ledger = Ledger::genesis(vec![(pool.notes, notes_acc)], &[vk]).unwrap();

        // Recover Alice's wallet using ONLY her 24-word mnemonic + passphrase (zero local cache!).
        let (restored_s, alice_unspent) = recovered
            .recover_unspent_from_mnemonic24(&mnemonic, "recovery-passphrase", &pool, inst)
            .unwrap();
        assert_eq!(restored_s.commitment(), s2.commitment());
        assert!(restored_s.pending().is_empty(), "escrow_cm cleared in batch 1 must be empty");
        assert_eq!(restored_s.reserve(), [0, 0]);
        let recovered_cms: Vec<Hash> = alice_unspent.iter().map(|o| o.note.commitment()).collect();
        assert_eq!(
            recovered_cms,
            vec![note_b.commitment(), note_c.commitment()],
            "must recover 100% of Alice's unspent notes (B & C), exclude spent (A) & foreign (D)"
        );
        assert_eq!(alice_unspent.iter().map(|o| o.note.amount).sum::<u64>(), 555_000);

        // Wrong passphrase or wrong mnemonic recovers zero of Alice's notes.
        let (_, wrong_pw) = recovered
            .recover_unspent_from_mnemonic24(&mnemonic, "wrong", &pool, inst)
            .unwrap();
        assert!(wrong_pw.is_empty());

        // Bob recovers strictly Note D with his own 24-word mnemonic.
        let (_, bob_unspent) = recovered
            .recover_unspent_from_mnemonic24(&Mnemonic24::from_entropy([0x9c; 32]), "", &pool, inst)
            .unwrap();
        assert_eq!(bob_unspent.len(), 1);
        assert_eq!(bob_unspent[0].note.commitment(), note_d.commitment());
    }
}

#[cfg(all(test, feature = "litesvm-backend"))]
impl Recovered {
    /// What [`reconstruct_escape_from_zoda_stripes`] does with the data of batch `seq`, once it has it.
    pub(crate) fn take(&mut self, seq: u64, data: &[u8]) -> Result<(), String> {
        let images = accounts_of(data).ok_or("invalid recovered account images")?;
        self.ledger.replay(data).map_err(|e| format!("batch {seq} replay: {e:?}"))?;
        without_programs(data)
            .and_then(|d| extra(d.0, !images.is_empty()))
            .and_then(|f| self.extend(seq, f))
            .ok_or("invalid escape data")?;
        self.held.extend(images);
        self.held.retain(|k, h| self.ledger.data_of(&key_of(k)) == Some(h.digest()));
        Ok(())
    }

    /// What it asks at the end.
    pub(crate) fn whole(&self, code: Option<&Code>) -> Result<(), String> {
        code.map_or(Ok(()), |c| Kept::hold(&self.below, &self.ledger, c))
    }
}
