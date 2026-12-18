//! Single-slab weld of `SortedGapNft` run-grouped batch nullifier insertion with the receipt
//! slot circuit of [`crate::receipt_step`] (`S_BATCH` + `SortedGapNft` on one committed bit table).
//!
//! Each [`SheetpanNftBlockProof`] proves inside ONE shared `dsig-slab` commitment (`SlabProver` /
//! `SlabVerifier`) and ONE Fiat-Shamir transcript:
//! 1. `m = nullifiers.len()` receipts (`1..=BATCH_LANES`), each one block of the Lean-emitted slot
//!    circuit under `SimdWordAndCo`: nullifiers strictly ascending inside the block, every
//!    deadline `era` at or after `anchor_era`, and the running balance exact from `pre_net` to
//!    `post_net` (`Wiring` chains the blocks and pins the public values). The remaining
//!    `BATCH_LANES - m` blocks hold a fixed satisfying filler and are wired to nothing.
//! 2. `Wiring` binding ALL 7 limbs (full 400 bits!) of receipt `i`'s `Digest50` nullifier
//!    bit-for-bit onto block nullifier `nf_i` of `nft_batch`, eliminating 64-bit truncation.
//! 3. Full `SortedGapNft` run-grouped batch nullifier insertion `pre_nft_state -> post_nft_state`
//!    where each `50 B` [`NftStateDigest`] cryptographically commits BOTH `(merkle_root, next_free_idx)`
//!    via `TurboShake12("NFT_STATE_V1" || merkle_root_50 || next_free_idx_le8, DOMAIN_NFT_STATE, 50)`.
//!
//! Freshness across blocks is the tree's: a nullifier inserted by an earlier block cannot be
//! inserted again, in any order. The receipts' other words (`bushel_id`, commitments, the step
//! proof tag) are not part of this proof; the receipt chain of [`crate::step`] binds those.
//! These block proofs are verified one by one ([`verify_sheetpan_nft_chain`]); tree insertion is
//! not a constraint of the recursive step. [`crate::block`] pairs one with each step and seals
//! its two tree states into the receipt chain.

use core::cmp::Ordering;

use dsig_binfield::{BinTarget, BinTranscript};
use dsig_field::keccak::{DIGEST_BYTES, DOMAIN_NFT_STATE, Digest, turboshake256};
use dsig_field::rng::XofRng;
use dsig_slab::wiring::{Wiring, WiringProof};
use dsig_slab::word_ops::{SimdWordAndCo, SimdWordAndProof};
use dsig_slab::{Layout, SlabOpening, SlabProver, SlabVerifier};
use crate::sorted_gap_nft::{
    take_blob, take_front, BatchInsertStatement, BatchInsertWitness, Digest50, GapNftCoProofs, GapNftPlan, KEY_MAX,
    KEY_MIN, NftStateDigest, SortedGapTree, cmp_digest50,
};

use crate::circuit::StepError;
use crate::receipt_step::{
    BushelReceipt, ReceiptChainParams, ReceiptChainState, SLOT_AMT_IN, SLOT_AMT_OUT, SLOT_ANCHOR_ERA,
    SLOT_ASSET, SLOT_ERA, SLOT_ERA_GAP, SLOT_GROSS, SLOT_NET, SLOT_NET_NEXT, SLOT_NULLIFIER,
    SLOT_NULLIFIER_CARRY, SLOT_NULLIFIER_GAP, SLOT_NULLIFIER_PREV, SLOT_WORDS, absorb_receipt,
    fill_ascent400_aux, receipt_slot_word_system,
};
use crate::stmt::{BATCH_LANE_VARS, BATCH_LANES, digest_to_words};

/// Canonical Fiat-Shamir protocol label for joint receipt + `SortedGapNft` block proofs.
pub const SHEETPAN_NFT_PROTOCOL_LABEL: &[u8] = b"dsig-sheetpan/sorted-gap-nft-block/v2";

const SHEETPAN_NFT_BLOCK_TAG: &[u8] = b"SHEETPAN_NFT_BLOCK_V2";
const NFT_SEG_PREFIX: &str = "nft_";

/// Public block statement chaining the running balance (`pre_net -> post_net`) of the block's
/// receipts and the single `50 B` `SortedGapNft` state commitment
/// (`pre_nft_state -> post_nft_state`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SheetpanNftBlockStmt {
    pub height: u64,
    pub depth: usize,
    /// Asset of every receipt of the block.
    pub asset_id: u64,
    /// Era the block is ordered at; every receipt's deadline is at least this.
    pub anchor_era: u64,
    /// Value taken in minus value paid out before the block.
    pub pre_net: u64,
    /// The same after the block: `post_net - pre_net` is the fee the block burned.
    pub post_net: u64,
    pub pre_nft_state: NftStateDigest,
    pub post_nft_state: NftStateDigest,
    /// Strictly ascending 400-bit block nullifiers (`1..=BATCH_LANES`), each in `(KEY_MIN, KEY_MAX)`:
    /// nullifier `i` is receipt `i`'s full 50-byte `Digest50`.
    pub nullifiers: Vec<Digest50>,
}

impl SheetpanNftBlockStmt {
    /// Extract the corresponding [`BatchInsertStatement`] for the embedded `SortedGapNft` circuit.
    pub fn nft_statement(&self) -> BatchInsertStatement {
        BatchInsertStatement {
            depth: self.depth,
            pre_state_digest: self.pre_nft_state,
            post_state_digest: self.post_nft_state,
            nullifiers: self.nullifiers.clone(),
        }
    }

    /// Canonical byte encoding absorbed into the `dsig-slab` Fiat-Shamir transcript.
    pub fn to_bytes(&self, run_lengths: &[usize]) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(&self.height.to_le_bytes());
        out.extend_from_slice(&(self.depth as u64).to_le_bytes());
        for word in [self.asset_id, self.anchor_era, self.pre_net, self.post_net] {
            out.extend_from_slice(&word.to_le_bytes());
        }
        out.extend_from_slice(&self.pre_nft_state);
        out.extend_from_slice(&self.post_nft_state);
        out.extend_from_slice(&(self.nullifiers.len() as u64).to_le_bytes());
        for nf in &self.nullifiers {
            out.extend_from_slice(nf);
        }
        out.extend_from_slice(&(run_lengths.len() as u64).to_le_bytes());
        for &m in run_lengths {
            out.extend_from_slice(&(m as u64).to_le_bytes());
        }
        out
    }

    /// Canonical `50 B` block commitment binding `(height, post_net, post_nft_state)` under
    /// `TurboShake12` (`DOMAIN_NFT_STATE`).
    pub fn block_commitment(&self) -> Digest {
        let mut msg = Vec::with_capacity(SHEETPAN_NFT_BLOCK_TAG.len() + 8 + 8 + DIGEST_BYTES);
        msg.extend_from_slice(SHEETPAN_NFT_BLOCK_TAG);
        msg.extend_from_slice(&self.height.to_le_bytes());
        msg.extend_from_slice(&self.post_net.to_le_bytes());
        msg.extend_from_slice(&self.post_nft_state);
        let mut out = [0u8; DIGEST_BYTES];
        turboshake256(&msg, DOMAIN_NFT_STATE, &mut out);
        out
    }
}

/// Complete single-slab proof jointly verifying the block's receipts and `SortedGapNft`'s
/// run-grouped nullifier batch insertion `pre_nft_state -> post_nft_state`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SheetpanNftBlockProof {
    pub stmt: SheetpanNftBlockStmt,
    pub run_lengths: Vec<usize>,
    pub opening: SlabOpening,
    pub exec_batch: SimdWordAndProof,
    pub nft: GapNftCoProofs,
    pub wiring: WiringProof,
}

/// Canonical 4-byte wire tag for [`SheetpanNftBlockProof::to_bytes`].
pub const SHEETPAN_NFT_BLOCK_MAGIC: [u8; 4] = *b"SNB1";

impl SheetpanNftBlockProof {
    /// `SNB1 || height, depth, asset_id, anchor_era, pre_net, post_net (u64 LE) || pre, post
    /// state (50 B each) || u32 count, nullifiers || u32 count, run lengths (u64 LE) || opening,
    /// receipt batch, wiring (each u32 LE length || bytes) || nullifier-tree proofs`.
    pub fn to_bytes(&self) -> Vec<u8> {
        let st = &self.stmt;
        let mut out = Vec::new();
        out.extend_from_slice(&SHEETPAN_NFT_BLOCK_MAGIC);
        for w in [st.height, st.depth as u64, st.asset_id, st.anchor_era, st.pre_net, st.post_net] {
            out.extend_from_slice(&w.to_le_bytes());
        }
        out.extend_from_slice(&st.pre_nft_state);
        out.extend_from_slice(&st.post_nft_state);
        out.extend_from_slice(&(st.nullifiers.len() as u32).to_le_bytes());
        for nf in &st.nullifiers {
            out.extend_from_slice(nf);
        }
        out.extend_from_slice(&(self.run_lengths.len() as u32).to_le_bytes());
        for &m in &self.run_lengths {
            out.extend_from_slice(&(m as u64).to_le_bytes());
        }
        for part in [self.opening.to_bytes(), self.exec_batch.to_bytes(), self.wiring.to_bytes()] {
            out.extend_from_slice(&(part.len() as u32).to_le_bytes());
            out.extend_from_slice(&part);
        }
        out.extend_from_slice(&self.nft.to_bytes());
        out
    }

    /// Decode exactly one [`Self::to_bytes`] encoding. At most [`BATCH_LANES`] nullifiers and
    /// run lengths; trailing bytes are refused.
    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let mut rest = bytes.strip_prefix(SHEETPAN_NFT_BLOCK_MAGIC.as_slice())?;
        let r = &mut rest;
        let u64_at = |r: &mut &[u8]| -> Option<u64> { Some(u64::from_le_bytes(take_front(r, 8)?.try_into().ok()?)) };
        let u32_at = |r: &mut &[u8]| -> Option<usize> { Some(u32::from_le_bytes(take_front(r, 4)?.try_into().ok()?) as usize) };
        let mut words = [0u64; 6];
        for w in &mut words {
            *w = u64_at(&mut *r)?;
        }
        let [height, depth, asset_id, anchor_era, pre_net, post_net] = words;
        let pre_nft_state: Digest50 = take_front(r, DIGEST_BYTES)?.try_into().ok()?;
        let post_nft_state: Digest50 = take_front(r, DIGEST_BYTES)?.try_into().ok()?;
        let n = u32_at(&mut *r)?;
        if n > BATCH_LANES {
            return None;
        }
        let mut nullifiers = Vec::with_capacity(n);
        for _ in 0..n {
            nullifiers.push(take_front(r, DIGEST_BYTES)?.try_into().ok()?);
        }
        let runs = u32_at(&mut *r)?;
        if runs > BATCH_LANES {
            return None;
        }
        let mut run_lengths = Vec::with_capacity(runs);
        for _ in 0..runs {
            run_lengths.push(usize::try_from(u64_at(&mut *r)?).ok()?);
        }
        let opening = SlabOpening::from_bytes(take_blob(r)?)?;
        let exec_batch = SimdWordAndProof::from_bytes(take_blob(r)?)?;
        let wiring = WiringProof::from_bytes(take_blob(r)?)?;
        let (nft, tail) = GapNftCoProofs::take_from_bytes(rest)?;
        if !tail.is_empty() {
            return None;
        }
        Some(Self {
            stmt: SheetpanNftBlockStmt {
                height,
                depth: usize::try_from(depth).ok()?,
                asset_id,
                anchor_era,
                pre_net,
                post_net,
                pre_nft_state,
                post_nft_state,
                nullifiers,
            },
            run_lengths,
            opening,
            exec_batch,
            nft,
            wiring,
        })
    }
}

/// The full 400-bit block nullifier of a receipt (`Digest50`, zero truncation).
pub fn receipt_block_nullifier(receipt: &BushelReceipt) -> Digest50 {
    receipt.nullifier
}

/// Whether `nf` lies in the open 400-bit sorted-gap key range `(KEY_MIN, KEY_MAX)`.
fn is_receipt_nullifier(nf: &Digest50) -> bool {
    cmp_digest50(nf, &KEY_MIN) == Ordering::Greater && cmp_digest50(nf, &KEY_MAX) == Ordering::Less
}

/// A block of the 400-bit slot circuit that satisfies all 22 rows and stands for no receipt.
pub fn filler_slot() -> [u64; SLOT_WORDS] {
    let mut slot = [0u64; SLOT_WORDS];
    let prev = [0u64; 7];
    let next = [1u64, 0, 0, 0, 0, 0, 0];
    let (gap, carries) = fill_ascent400_aux(&prev, &next);
    slot[SLOT_NULLIFIER..SLOT_NULLIFIER + 7].copy_from_slice(&next);
    slot[SLOT_NULLIFIER_GAP..SLOT_NULLIFIER_GAP + 7].copy_from_slice(&gap);
    slot[SLOT_NULLIFIER_CARRY..SLOT_NULLIFIER_CARRY + 6].copy_from_slice(&carries);
    slot
}

fn build_joint_layout(plan: &GapNftPlan) -> Result<Layout, StepError> {
    let exec_sys = receipt_slot_word_system();
    let mut specs: Vec<(String, usize)> = Vec::with_capacity(8);
    specs.push((
        "exec_batch".to_string(),
        SimdWordAndCo::segment_vars(&exec_sys, BATCH_LANE_VARS),
    ));
    specs.extend(plan.segment_specs(NFT_SEG_PREFIX));
    let refs: Vec<(&str, usize)> = specs.iter().map(|(n, v)| (n.as_str(), *v)).collect();
    Layout::new(&refs).map_err(|e| StepError::Prover(format!("joint layout: {e:?}")))
}

fn build_joint_wiring(
    layout: &Layout,
    plan: &GapNftPlan,
    stmt: &SheetpanNftBlockStmt,
) -> Result<Wiring, StepError> {
    let exec_sys = receipt_slot_word_system();
    let exec_co = SimdWordAndCo::new(layout, "exec_batch", &exec_sys, BATCH_LANE_VARS)
        .map_err(|e| StepError::Prover(format!("exec_batch co: {e:?}")))?;
    let m = stmt.nullifiers.len();
    let at = |block: usize, word: usize| exec_co.bit_position(layout, block, word, 0);

    let mut w = Wiring::default();

    // 1. Receipt 0 starts from the public balance, asset and anchor era, with 400-bit prev nullifier = 0.
    //    Its nullifier only has to be strictly above KEY_MIN: the tree, not an earlier block, enforces freshness.
    for j in 0..7 {
        w.fix_word(at(0, SLOT_NULLIFIER_PREV + j), 0, 64);
    }
    w.fix_word(at(0, SLOT_NET), stmt.pre_net, 64);
    w.fix_word(at(0, SLOT_ASSET), stmt.asset_id, 64);
    w.fix_word(at(0, SLOT_ANCHOR_ERA), stmt.anchor_era, 64);
    // 2. Receipt `i + 1` starts where receipt `i` ended (all 7 nullifier limbs + balance/asset/era).
    for i in 0..m.saturating_sub(1) {
        for j in 0..7 {
            w.equal_run(at(i, SLOT_NULLIFIER + j), at(i + 1, SLOT_NULLIFIER_PREV + j), 64);
        }
        for (from, to) in [
            (SLOT_NET_NEXT, SLOT_NET),
            (SLOT_ASSET, SLOT_ASSET),
            (SLOT_ANCHOR_ERA, SLOT_ANCHOR_ERA),
        ] {
            w.equal_run(at(i, from), at(i + 1, to), 64);
        }
    }
    // 3. The last receipt leaves the public balance.
    w.fix_word(at(m - 1, SLOT_NET_NEXT), stmt.post_net, 64);

    // 4. Cross-segment binding: ALL 7 limbs (full 400 bits) of receipt `i`'s nullifier equal
    //    `nft_batch` nullifier `i` bit-for-bit.
    for i in 0..m {
        for j in 0..7 {
            let nf_bit = plan
                .batch_nullifier_bit_position(layout, NFT_SEG_PREFIX, i, j)
                .map_err(|e| StepError::Prover(format!("nft bit pos: {e:?}")))?;
            w.equal_run(at(i, SLOT_NULLIFIER + j), nf_bit, 64);
        }
    }

    // 5. Add all `SortedGapNft` wiring (50 B `NftStateDigest` pins, `state_keccak`, leaf/node bridges).
    let nft_stmt = stmt.nft_statement();
    plan.add_wiring(layout, NFT_SEG_PREFIX, &nft_stmt, &mut w)
        .map_err(|e| StepError::Prover(format!("nft wiring: {e:?}")))?;
    Ok(w)
}

/// Prove one joint receipt + `SortedGapNft` block over a pre-constructed [`BatchInsertWitness`]
/// whose nullifiers are those of `receipts`, in order.
pub fn prove_sheetpan_nft_block(
    height: u64,
    params: &ReceiptChainParams,
    pre_net: u64,
    receipts: &[BushelReceipt],
    nft_witness: &BatchInsertWitness,
    target: BinTarget,
    seed: [u8; 32],
) -> Result<SheetpanNftBlockProof, StepError> {
    prove_sheetpan_nft_block_inner(height, params, pre_net, receipts, nft_witness, target, seed, true)
}

/// Convenience driver: insert the receipts' nullifiers into `tree` in-place and prove the
/// resulting [`SheetpanNftBlockProof`]. `receipts` must be in ascending nullifier order.
pub fn apply_and_prove_sheetpan_nft_block(
    height: u64,
    params: &ReceiptChainParams,
    pre_net: u64,
    tree: &mut SortedGapTree,
    receipts: &[BushelReceipt],
    target: BinTarget,
    seed: [u8; 32],
) -> Result<SheetpanNftBlockProof, StepError> {
    let nullifiers: Vec<Digest50> = receipts.iter().map(receipt_block_nullifier).collect();
    let wit = tree
        .apply_batch(&nullifiers)
        .map_err(|e| StepError::WitnessCheck(format!("sorted_gap_nft apply_batch failed: {e:?}")))?;
    prove_sheetpan_nft_block(height, params, pre_net, receipts, &wit, target, seed)
}

/// The slot words of `receipt` after `state`, and the state it leaves. With `enforce` a receipt
/// that does not extend `state` is an error; without it (a prover that skips its own checks)
/// the words are filled as if it did, and the rows or the wiring reject them.
fn receipt_slot(
    params: &ReceiptChainParams,
    state: &ReceiptChainState,
    receipt: &BushelReceipt,
    index: usize,
    enforce: bool,
) -> Result<([u64; SLOT_WORDS], ReceiptChainState), StepError> {
    match absorb_receipt(params, state, receipt, index) {
        Ok(absorbed) => Ok((absorbed.slot, absorbed.tip.state)),
        Err(e) if enforce => Err(StepError::Receipt(e)),
        Err(_) => {
            let gross = state.net.wrapping_add(receipt.amt_in);
            let net_next = gross.wrapping_sub(receipt.amt_out);
            let prev_nf = digest_to_words(&state.last_nullifier);
            let next_nf = digest_to_words(&receipt.nullifier);
            let (gap, carries) = fill_ascent400_aux(&prev_nf, &next_nf);
            let mut slot = [0u64; SLOT_WORDS];
            slot[SLOT_NULLIFIER_PREV..SLOT_NULLIFIER_PREV + 7].copy_from_slice(&prev_nf);
            slot[SLOT_NULLIFIER..SLOT_NULLIFIER + 7].copy_from_slice(&next_nf);
            slot[SLOT_ANCHOR_ERA] = params.anchor_era;
            slot[SLOT_ERA] = receipt.era;
            slot[SLOT_NET] = state.net;
            slot[SLOT_AMT_IN] = receipt.amt_in;
            slot[SLOT_AMT_OUT] = receipt.amt_out;
            slot[SLOT_NET_NEXT] = net_next;
            slot[SLOT_ASSET] = receipt.asset_id;
            slot[SLOT_NULLIFIER_GAP..SLOT_NULLIFIER_GAP + 7].copy_from_slice(&gap);
            slot[SLOT_NULLIFIER_CARRY..SLOT_NULLIFIER_CARRY + 6].copy_from_slice(&carries);
            slot[SLOT_ERA_GAP] = receipt.era.wrapping_sub(params.anchor_era);
            slot[SLOT_GROSS] = gross;
            Ok((slot, ReceiptChainState { root: state.root, last_nullifier: receipt.nullifier, net: net_next }))
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn prove_sheetpan_nft_block_inner(
    height: u64,
    params: &ReceiptChainParams,
    pre_net: u64,
    receipts: &[BushelReceipt],
    nft_witness: &BatchInsertWitness,
    target: BinTarget,
    seed: [u8; 32],
    enforce_honest_check: bool,
) -> Result<SheetpanNftBlockProof, StepError> {
    let nft_stmt = &nft_witness.statement;
    if nft_stmt.nullifiers.is_empty() || nft_stmt.nullifiers.len() > BATCH_LANES {
        return Err(StepError::BadStatement(
            "nullifier batch length must be in 1..=BATCH_LANES",
        ));
    }
    if receipts.len() != nft_stmt.nullifiers.len() {
        return Err(StepError::BadStatement("one receipt per block nullifier"));
    }
    let run_lengths: Vec<usize> = nft_witness.runs.iter().map(|r| r.nullifiers.len()).collect();
    let total_nfs: usize = run_lengths.iter().sum();
    if total_nfs != nft_stmt.nullifiers.len() {
        return Err(StepError::WitnessCheck(
            "run_lengths sum does not match nullifiers".into(),
        ));
    }
    if enforce_honest_check {
        for (i, (nf, r)) in nft_stmt.nullifiers.iter().zip(receipts).enumerate() {
            if *nf != receipt_block_nullifier(r) || !is_receipt_nullifier(nf) {
                return Err(StepError::WitnessCheck(format!(
                    "receipt {i} nullifier does not match block nullifier {i}"
                )));
            }
        }
    }

    let exec_sys = receipt_slot_word_system();
    let mut state = ReceiptChainState { root: [0; 4], last_nullifier: [0u8; DIGEST_BYTES], net: pre_net };
    let mut exec_blocks: Vec<Vec<u64>> = Vec::with_capacity(BATCH_LANES);
    for (i, r) in receipts.iter().enumerate() {
        let (slot, next) = receipt_slot(params, &state, r, i, enforce_honest_check)?;
        if enforce_honest_check && !exec_sys.eval_check(&slot) {
            return Err(StepError::WitnessCheck(format!("receipt {i} failed the slot circuit")));
        }
        exec_blocks.push(slot.to_vec());
        state = next;
    }
    exec_blocks.resize(BATCH_LANES, filler_slot().to_vec());

    let stmt = SheetpanNftBlockStmt {
        height,
        depth: nft_stmt.depth,
        asset_id: params.asset_id,
        anchor_era: params.anchor_era,
        pre_net,
        post_net: state.net,
        pre_nft_state: nft_stmt.pre_state_digest,
        post_nft_state: nft_stmt.post_state_digest,
        nullifiers: nft_stmt.nullifiers.clone(),
    };

    let plan = GapNftPlan::new(stmt.depth, &run_lengths)
        .map_err(|e| StepError::Prover(format!("gap nft plan: {e:?}")))?;
    let layout = build_joint_layout(&plan)?;
    let mut table_words = vec![0u64; layout.words()];

    let exec_co = SimdWordAndCo::new(&layout, "exec_batch", &exec_sys, BATCH_LANE_VARS)
        .map_err(|e| StepError::Prover(format!("exec_batch co: {e:?}")))?;
    exec_co.fill(&layout, &exec_blocks, &mut table_words);

    plan.fill_table(&layout, NFT_SEG_PREFIX, nft_witness, &mut table_words, enforce_honest_check)
        .map_err(|e| StepError::WitnessCheck(format!("nft fill_table: {e:?}")))?;

    let wiring = build_joint_wiring(&layout, &plan, &stmt)?;
    let mut rng = XofRng::from_seed(seed);
    let mut t = BinTranscript::new(SHEETPAN_NFT_PROTOCOL_LABEL);
    let stmt_bytes = stmt.to_bytes(&run_lengths);

    let mut sp = SlabProver::commit(layout.clone(), table_words, target, dsig_binfield::Destination::Chain, &stmt_bytes, &mut t)
        .map_err(|e| StepError::Prover(format!("slab commit: {e:?}")))?;
    let exec_batch = sp
        .run(&exec_co, &mut rng, &mut t)
        .map_err(|e| StepError::Prover(format!("exec_batch prove: {e:?}")))?;
    let nft = plan
        .prove_coprocessors(&layout, NFT_SEG_PREFIX, &mut sp, &mut rng, &mut t)
        .map_err(|e| StepError::Prover(format!("nft prove: {e:?}")))?;
    let wiring_p = sp
        .run(&wiring, &mut rng, &mut t)
        .map_err(|e| StepError::Prover(format!("wiring prove: {e:?}")))?;
    let opening = sp
        .open(&mut t)
        .map_err(|e| StepError::Prover(format!("slab open: {e:?}")))?;

    Ok(SheetpanNftBlockProof {
        stmt,
        run_lengths,
        opening,
        exec_batch,
        nft,
        wiring: wiring_p,
    })
}

/// Verify a single-slab [`SheetpanNftBlockProof`] against its public [`SheetpanNftBlockStmt`].
pub fn verify_sheetpan_nft_block(
    proof: &SheetpanNftBlockProof,
    target: BinTarget,
) -> Result<(), StepError> {
    let stmt = &proof.stmt;
    if stmt.nullifiers.is_empty() || stmt.nullifiers.len() > BATCH_LANES {
        return Err(StepError::Verifier(
            "nullifier batch length must be in 1..=BATCH_LANES".into(),
        ));
    }
    if !stmt.nullifiers.iter().all(is_receipt_nullifier) {
        return Err(StepError::Verifier("block nullifier outside (KEY_MIN, KEY_MAX)".into()));
    }
    let total_nfs: usize = proof.run_lengths.iter().sum();
    if total_nfs != stmt.nullifiers.len() || proof.run_lengths.contains(&0) {
        return Err(StepError::Verifier(
            "run_lengths do not partition block nullifiers".into(),
        ));
    }

    let plan = GapNftPlan::new(stmt.depth, &proof.run_lengths)
        .map_err(|e| StepError::Verifier(format!("gap nft plan: {e:?}")))?;
    let layout = build_joint_layout(&plan)?;
    let exec_sys = receipt_slot_word_system();
    let exec_co = SimdWordAndCo::new(&layout, "exec_batch", &exec_sys, BATCH_LANE_VARS)
        .map_err(|e| StepError::Verifier(format!("exec_batch co: {e:?}")))?;
    let wiring = build_joint_wiring(&layout, &plan, stmt)?;

    let mut t = BinTranscript::new(SHEETPAN_NFT_PROTOCOL_LABEL);
    let stmt_bytes = stmt.to_bytes(&proof.run_lengths);
    let mut sv = SlabVerifier::new(
        layout.clone(),
        &proof.opening.commitment,
        target,
        dsig_binfield::Destination::Chain,
        &stmt_bytes,
        &mut t,
    )
    .map_err(|e| StepError::Verifier(format!("slab verifier init: {e:?}")))?;

    sv.run(&exec_co, &proof.exec_batch, &mut t)
        .map_err(|e| StepError::Verifier(format!("exec_batch verify: {e:?}")))?;
    plan.verify_coprocessors(&layout, NFT_SEG_PREFIX, &mut sv, &proof.nft, &mut t)
        .map_err(|e| StepError::Verifier(format!("nft verify: {e:?}")))?;
    sv.run(&wiring, &proof.wiring, &mut t)
        .map_err(|e| StepError::Verifier(format!("wiring verify: {e:?}")))?;
    sv.finish(&proof.opening, &mut t)
        .map_err(|e| StepError::Verifier(format!("slab opening verify: {e:?}")))
}

/// Verify an unbroken multi-block chain of [`SheetpanNftBlockProof`]s for one asset and anchor
/// era, starting from `(genesis_net, genesis_nft_state)`, returning the final verified
/// `(post_net, post_nft_state)`.
pub fn verify_sheetpan_nft_chain(
    params: &ReceiptChainParams,
    genesis_net: u64,
    genesis_nft_state: NftStateDigest,
    blocks: &[SheetpanNftBlockProof],
    target: BinTarget,
) -> Result<(u64, NftStateDigest), StepError> {
    if blocks.is_empty() {
        return Err(StepError::BadStatement("block chain must be non-empty"));
    }
    let mut cur_net = genesis_net;
    let mut cur_nft = genesis_nft_state;
    for (idx, block) in blocks.iter().enumerate() {
        if block.stmt.height != idx as u64 {
            return Err(StepError::Verifier(format!(
                "block {idx} height mismatch: got {}",
                block.stmt.height
            )));
        }
        if block.stmt.asset_id != params.asset_id || block.stmt.anchor_era != params.anchor_era {
            return Err(StepError::Verifier(format!("block {idx} is for another asset or anchor era")));
        }
        if block.stmt.pre_net != cur_net {
            return Err(StepError::Verifier(format!(
                "block {idx} pre_net does not chain from previous block"
            )));
        }
        if block.stmt.pre_nft_state != cur_nft {
            return Err(StepError::Verifier(format!(
                "block {idx} pre_nft_state does not chain from previous block"
            )));
        }
        verify_sheetpan_nft_block(block, target)?;
        cur_net = block.stmt.post_net;
        cur_nft = block.stmt.post_nft_state;
    }
    Ok((cur_net, cur_nft))
}

#[cfg(test)]
mod tests {
    use super::*;

    const PARAMS: ReceiptChainParams = ReceiptChainParams {
        asset_id: 3,
        anchor_era: 10,
        nullifier_floor: [0u8; DIGEST_BYTES],
    };

    fn receipt(nullifier: u64, amt_in: u64, amt_out: u64) -> BushelReceipt {
        BushelReceipt {
            nullifier: digest50_from_u64(nullifier),
            asset_id: PARAMS.asset_id,
            amt_in,
            amt_out,
            era: 12,
            ..BushelReceipt::default()
        }
    }

    fn receipt400(hi_byte: u8, lo: u64, amt_in: u64, amt_out: u64) -> BushelReceipt {
        let mut nf = digest50_from_u64(lo);
        nf[49] = hi_byte;
        BushelReceipt {
            nullifier: nf,
            asset_id: PARAMS.asset_id,
            amt_in,
            amt_out,
            era: 12,
            ..BushelReceipt::default()
        }
    }
    use crate::sorted_gap_nft::{
        GapLeaf, GapRun, SlotUpdateWitness, digest50_from_u64, nft_state_digest,
    };

    #[test]
    fn sheetpan_nft_multi_block_multi_nullifier_chain_verifies_end_to_end() {
        let mut tree = SortedGapTree::new(4).unwrap();
        let genesis_nft = tree.state_digest();

        // Block 0: single nullifier into genesis gap `(0, MAX)`.
        let nf0 = [receipt(1000, 500, 0)];
        let b0 = apply_and_prove_sheetpan_nft_block(
            0,
            &PARAMS,
            0,
            &mut tree,
            &nf0,
            BinTarget::Everyday80,
            [0x11; 32],
        )
        .expect("block 0 proves");
        assert_eq!(b0.stmt.pre_nft_state, genesis_nft);
        assert_eq!(b0.stmt.post_nft_state, tree.state_digest());

        // Block 1: multi-nullifier batch (`m = 4` sorted 400-bit nullifiers inside the SAME gap,
        // including full high-byte byte-49 values!).
        let nf1 = [
            receipt(1001, 0, 120),
            receipt(2500, 40, 0),
            receipt(999_999, 0, 400),
            receipt400(0x5A, 0x1234_5678_9ABC, 7, 0),
        ];
        let b1 = apply_and_prove_sheetpan_nft_block(
            1,
            &PARAMS,
            b0.stmt.post_net,
            &mut tree,
            &nf1,
            BinTarget::Everyday80,
            [0x22; 32],
        )
        .expect("block 1 multi-nullifier proves");
        assert_eq!(b1.run_lengths, vec![4]);
        assert_eq!(b1.stmt.pre_nft_state, b0.stmt.post_nft_state);
        assert_eq!(b1.stmt.post_nft_state, tree.state_digest());

        // Block 2: multi-run batch spanning TWO distinct gaps `(0, 1000)` and `(2500, 999_999)`.
        // Its nullifiers are below block 1's: the tree, not ascent across blocks, keeps them fresh.
        let nf2 = [receipt(10, 5, 0), receipt(500, 0, 30), receipt(3000, 1, 2)];
        let b2 = apply_and_prove_sheetpan_nft_block(
            2,
            &PARAMS,
            b1.stmt.post_net,
            &mut tree,
            &nf2,
            BinTarget::Everyday80,
            [0x33; 32],
        )
        .expect("block 2 multi-run proves");
        assert_eq!(b2.run_lengths, vec![2, 1]);
        assert_eq!(b2.stmt.pre_nft_state, b1.stmt.post_nft_state);
        assert_eq!(b2.stmt.post_nft_state, tree.state_digest());

        assert_eq!((b0.stmt.post_net, b1.stmt.post_net, b2.stmt.post_net), (500, 27, 1));
        let (tip_net, tip_nft) = verify_sheetpan_nft_chain(
            &PARAMS,
            0,
            genesis_nft,
            &[b0.clone(), b1.clone(), b2.clone()],
            BinTarget::Everyday80,
        )
        .expect("full 3-block Sheetpan + SortedGapNft chain verifies");
        assert_eq!(tip_net, 1);
        assert_eq!(tip_nft, tree.state_digest());
        assert_ne!(b0.stmt.block_commitment(), b1.stmt.block_commitment());

        // Broken `pre_nft_state` chain between blocks is rejected.
        let mut broken_b1 = b1.clone();
        broken_b1.stmt.pre_nft_state[0] ^= 1;
        assert!(
            verify_sheetpan_nft_chain(
                &PARAMS,
                0,
                genesis_nft,
                &[b0.clone(), broken_b1, b2.clone()],
                BinTarget::Everyday80,
            )
            .is_err(),
            "broken pre_nft_state chain MUST be rejected"
        );

        // A statement that claims another balance, asset, anchor era, or mutated byte-49 nullifier fails!
        let lied = |edit: fn(&mut SheetpanNftBlockStmt)| {
            let mut block = b1.clone();
            edit(&mut block.stmt);
            verify_sheetpan_nft_block(&block, BinTarget::Everyday80)
        };
        assert!(lied(|s| s.post_net += 1).is_err());
        assert!(lied(|s| s.pre_net += 1).is_err());
        assert!(lied(|s| s.asset_id += 1).is_err());
        assert!(lied(|s| s.anchor_era += 3).is_err());
        assert!(lied(|s| s.nullifiers[3][49] ^= 0x01).is_err());
        // The honest prover refuses a block that overdraws the balance or misses the anchor era.
        let mut scratch = tree.clone();
        let overdrawn = [receipt(7000, 0, 2)];
        assert!(matches!(
            apply_and_prove_sheetpan_nft_block(3, &PARAMS, 1, &mut scratch, &overdrawn, BinTarget::Everyday80, [0x34; 32]),
            Err(StepError::Receipt(crate::receipt_step::ReceiptStepError::Overdrawn(0)))
        ));
        let mut scratch = tree.clone();
        let late = [BushelReceipt { era: PARAMS.anchor_era - 1, ..receipt(7001, 0, 0) }];
        assert!(matches!(
            apply_and_prove_sheetpan_nft_block(3, &PARAMS, 1, &mut scratch, &late, BinTarget::Everyday80, [0x35; 32]),
            Err(StepError::Receipt(crate::receipt_step::ReceiptStepError::DeadlinePassed(0)))
        ));
    }

    #[test]
    fn sheetpan_nft_rejects_duplicate_nullifier_and_tx_binding_forgery() {
        let mut tree = SortedGapTree::new(4).unwrap();
        let n10 = digest50_from_u64(10);
        let n20 = digest50_from_u64(20);
        let n30 = digest50_from_u64(30);

        let b0 = apply_and_prove_sheetpan_nft_block(
            0,
            &PARAMS,
            0,
            &mut tree,
            &[receipt(10, 9, 0), receipt(30, 0, 4)],
            BinTarget::Everyday80,
            [0x50; 32],
        )
        .expect("seed block verifies");
        verify_sheetpan_nft_block(&b0, BinTarget::Everyday80).unwrap();

        // 1. Cross-block already-spent nullifier rejected cleanly by honest driver.
        assert!(
            apply_and_prove_sheetpan_nft_block(
                1,
                &PARAMS,
                b0.stmt.post_net,
                &mut tree,
                &[receipt(10, 0, 0)],
                BinTarget::Everyday80,
                [0x51; 32],
            )
            .is_err(),
            "already-spent nullifier from Block 0 MUST be rejected in Block 1"
        );

        // 2. Duplicate in-block nullifier `[20, 20]` rejected BOTH by honest prover AND
        //    unconditionally by `verify_sheetpan_nft_block` on a forged hostile witness!
        {
            let fake_tree = tree.clone();
            let pre_root = fake_tree.root();
            let sib0 = fake_tree.merkle_path(1);
            let upd0_new = GapLeaf { lo: n10, hi: n20 };
            // Recompute roots using public tree paths by building a second fresh witness tree.
            let mut root_sim = SortedGapTree::new(4).unwrap();
            root_sim.apply_batch(&[n10, n30]).unwrap();
            assert_eq!(root_sim.root(), pre_root);

            let upd1_new = GapLeaf { lo: n20, hi: n20 };
            let upd2_new = GapLeaf { lo: n20, hi: n30 };
            let r1 = crate::sorted_gap_nft::merkle_root_from_path(upd0_new.hash(), 1, &sib0);

            // Compute sibling paths after updating slot 1 -> (10, 20) and appending slot 3 -> (20, 20).
            let mut leaves = vec![
                GapLeaf { lo: crate::sorted_gap_nft::KEY_MIN, hi: n10 },
                upd0_new,
                GapLeaf { lo: n30, hi: crate::sorted_gap_nft::KEY_MAX },
            ];
            let build_path_and_root = |leaves: &[GapLeaf], idx: u64| -> (Vec<Digest50>, Digest50) {
                let mut level_nodes: Vec<Digest50> = (0..(1usize << 4))
                    .map(|i| leaves.get(i).copied().unwrap_or(GapLeaf::EMPTY).hash())
                    .collect();
                let mut path = Vec::with_capacity(4);
                let mut cur = idx as usize;
                for _ in 0..4 {
                    path.push(level_nodes[cur ^ 1]);
                    let mut next = Vec::with_capacity(level_nodes.len() / 2);
                    for pair in level_nodes.chunks_exact(2) {
                        next.push(crate::sorted_gap_nft::hash_merkle_node(&pair[0], &pair[1]));
                    }
                    level_nodes = next;
                    cur >>= 1;
                }
                (path, level_nodes[0])
            };
            let (sib1, r1_chk) = build_path_and_root(&leaves, 3);
            assert_eq!(r1_chk, r1);
            leaves.push(upd1_new);
            let (sib2, r2) = build_path_and_root(&leaves, 4);
            leaves.push(upd2_new);
            let (_, post_root) = build_path_and_root(&leaves, 0);

            let forged_wit = BatchInsertWitness {
                statement: BatchInsertStatement {
                    depth: 4,
                    pre_state_digest: nft_state_digest(&pre_root, 3),
                    post_state_digest: nft_state_digest(&post_root, 5),
                    nullifiers: vec![n20, n20],
                },
                pre_root,
                post_root,
                pre_next_free_idx: 3,
                post_next_free_idx: 5,
                runs: vec![GapRun {
                    slot: 1,
                    pre_leaf: GapLeaf { lo: n10, hi: n30 },
                    nullifiers: vec![n20, n20],
                }],
                updates: vec![
                    SlotUpdateWitness {
                        idx: 1,
                        old_leaf: GapLeaf { lo: n10, hi: n30 },
                        new_leaf: upd0_new,
                        siblings: sib0,
                        old_root: pre_root,
                        new_root: r1,
                    },
                    SlotUpdateWitness {
                        idx: 3,
                        old_leaf: GapLeaf::EMPTY,
                        new_leaf: upd1_new,
                        siblings: sib1,
                        old_root: r1,
                        new_root: r2,
                    },
                    SlotUpdateWitness {
                        idx: 4,
                        old_leaf: GapLeaf::EMPTY,
                        new_leaf: upd2_new,
                        siblings: sib2,
                        old_root: r2,
                        new_root: post_root,
                    },
                ],
            };
            let dup_txs = [receipt(20, 0, 0), receipt(20, 0, 0)];
            assert!(
                prove_sheetpan_nft_block(
                    1,
                    &PARAMS,
                    b0.stmt.post_net,
                    &dup_txs,
                    &forged_wit,
                    BinTarget::Everyday80,
                    [0x52; 32],
                )
                .is_err(),
                "honest Sheetpan+NFT prover MUST reject duplicate nullifiers"
            );
            let hostile = prove_sheetpan_nft_block_inner(
                1,
                &PARAMS,
                b0.stmt.post_net,
                &dup_txs,
                &forged_wit,
                BinTarget::Everyday80,
                [0x52; 32],
                false,
            );
            // Two defences overlap here: the second receipt's nullifier is not above the first's
            // (slot circuit) and the tree update is forged. A prover that skips its checks either
            // cannot finish the proof or produces one the verifier rejects.
            if let Ok(hostile) = hostile {
                assert!(
                    verify_sheetpan_nft_block(&hostile, BinTarget::Everyday80).is_err(),
                    "verifier MUST unconditionally reject hostile duplicate-nullifier Sheetpan block proof"
                );
            }
            let _ = fake_tree;
        }

        // 3. Cross-segment receipt-vs-nullifier mismatch forgery: honest NFT witness for `[n20]`,
        //    but receipt 0 of `exec_batch` carries nullifier 21 -> caught by `Wiring`!
        {
            let mut honest_tree = tree.clone();
            let wit = honest_tree.apply_batch(&[n20]).unwrap();
            let mismatched_txs = [receipt(21, 0, 0)];

            assert!(
                prove_sheetpan_nft_block(
                    1,
                    &PARAMS,
                    b0.stmt.post_net,
                    &mismatched_txs,
                    &wit,
                    BinTarget::Everyday80,
                    [0x53; 32],
                )
                .is_err()
            );
            let hostile_mismatch = prove_sheetpan_nft_block_inner(
                1,
                &PARAMS,
                b0.stmt.post_net,
                &mismatched_txs,
                &wit,
                BinTarget::Everyday80,
                [0x53; 32],
                false,
            )
            .expect("hostile prover emits mismatched receipt/nullifier proof");
            assert!(
                verify_sheetpan_nft_block(&hostile_mismatch, BinTarget::Everyday80).is_err(),
                "cross-segment Wiring MUST unconditionally reject a receipt nullifier != nft_batch nullifier"
            );
        }
    }
}
