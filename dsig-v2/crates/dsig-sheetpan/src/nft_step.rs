//! Direct single-slab weld of `SortedGapNft` run-grouped batch nullifier insertion into
//! `dsig-sheetpan` blocks (`S_BATCH` + `SortedGapNft` on one committed bit table). The `S_BATCH`
//! half is the synthetic mixer of [`crate::stmt`]: the nullifiers are real, the "transitions"
//! they are bound to are opaque mixer payloads.
//!
//! Each [`SheetpanNftBlockProof`] proves inside ONE shared `dsig-slab` commitment (`SlabProver` /
//! `SlabVerifier`) and ONE Fiat-Shamir transcript:
//! 1. All `BATCH_LANES = 64` chained `Sheetpan` state transitions `pre_exec_state -> post_exec_state`
//!    (`SimdWordAndCo` over [`crate::stmt::build_synthetic_mixer_word_system`] + lane-to-lane `Wiring`).
//! 2. Cryptographic cross-segment `Wiring` binding every block nullifier `nf_i` (`0..nullifiers.len()`)
//!    inside `nft_batch` bit-for-bit onto `exec_batch` lane `i`'s 256-bit `tx[0..4]` words.
//! 3. Full `SortedGapNft` run-grouped batch nullifier insertion `pre_nft_state -> post_nft_state`
//!    where each `50 B` [`NftStateDigest`] cryptographically commits BOTH `(merkle_root, next_free_idx)`
//!    via `TurboShake12("NFT_STATE_V1" || merkle_root_50 || next_free_idx_le8, DOMAIN_NFT_STATE, 50)`.

use dsig_binfield::{BinTarget, BinTranscript};
use dsig_field::keccak::{DIGEST_BYTES, DOMAIN_NFT_STATE, Digest, turboshake256};
use dsig_field::rng::XofRng;
use dsig_slab::wiring::{Wiring, WiringProof};
use dsig_slab::word_ops::{SimdWordAndCo, SimdWordAndProof};
use dsig_slab::{Layout, SlabOpening, SlabProver, SlabVerifier};
use panzk_zkvm::sorted_gap_nft::{
    BatchInsertStatement, BatchInsertWitness, Digest50, GapNftCoProofs, GapNftPlan,
    NftStateDigest, SortedGapTree, digest50_to_words,
};

use crate::circuit::StepError;
use crate::stmt::{
    BATCH_LANE_VARS, BATCH_LANES, SyntheticMixerTx, build_synthetic_mixer_word_system, execute_synthetic_mixer_batch, state_to_words,
};

/// Canonical Fiat-Shamir protocol label for joint `Sheetpan` + `SortedGapNft` block proofs.
pub const SHEETPAN_NFT_PROTOCOL_LABEL: &[u8] = b"dsig-sheetpan/sorted-gap-nft-block/v1";

const SHEETPAN_NFT_BLOCK_TAG: &[u8] = b"SHEETPAN_NFT_BLOCK_V1";
const NFT_SEG_PREFIX: &str = "nft_";

/// Public block statement chaining BOTH the 256-bit `Sheetpan` transition state
/// (`pre_exec_state -> post_exec_state`) and the single `50 B` `SortedGapNft` state commitment
/// (`pre_nft_state -> post_nft_state`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SheetpanNftBlockStmt {
    pub height: u64,
    pub depth: usize,
    pub pre_exec_state: [u8; 32],
    pub post_exec_state: [u8; 32],
    pub pre_nft_state: NftStateDigest,
    pub post_nft_state: NftStateDigest,
    /// Strictly ascending block nullifiers (`1..=BATCH_LANES`), bound into `exec_batch` lanes `0..len`.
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
        out.extend_from_slice(&self.pre_exec_state);
        out.extend_from_slice(&self.post_exec_state);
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

    /// Canonical `50 B` block commitment binding `(height, post_exec_state, post_nft_state)` under
    /// `TurboShake12` (`DOMAIN_NFT_STATE`).
    pub fn block_commitment(&self) -> Digest {
        let mut msg = Vec::with_capacity(SHEETPAN_NFT_BLOCK_TAG.len() + 8 + 32 + DIGEST_BYTES);
        msg.extend_from_slice(SHEETPAN_NFT_BLOCK_TAG);
        msg.extend_from_slice(&self.height.to_le_bytes());
        msg.extend_from_slice(&self.post_exec_state);
        msg.extend_from_slice(&self.post_nft_state);
        let mut out = [0u8; DIGEST_BYTES];
        turboshake256(&msg, DOMAIN_NFT_STATE, &mut out);
        out
    }
}

/// Complete single-slab proof jointly verifying `Sheetpan`'s 64-lane `S_BATCH` transition and
/// `SortedGapNft`'s run-grouped nullifier batch insertion `pre_nft_state -> post_nft_state`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SheetpanNftBlockProof {
    pub stmt: SheetpanNftBlockStmt,
    pub run_lengths: Vec<usize>,
    pub opening: SlabOpening,
    pub exec_batch: SimdWordAndProof,
    pub nft: GapNftCoProofs,
    pub wiring: WiringProof,
}

/// Build the `BATCH_LANES = 64` transaction payloads for a block inserting `nullifiers`, binding
/// the low 256 bits (`words 0..4`) of each nullifier into lanes `0..nullifiers.len()` and placing
/// optional non-nullifier `extra_txs` in subsequent lanes.
pub fn build_sheetpan_nft_txs(
    nullifiers: &[Digest50],
    extra_txs: &[SyntheticMixerTx],
) -> Result<[SyntheticMixerTx; BATCH_LANES], StepError> {
    if nullifiers.is_empty() || nullifiers.len() > BATCH_LANES {
        return Err(StepError::BadStatement(
            "nullifier batch length must be in 1..=BATCH_LANES",
        ));
    }
    if nullifiers.len() + extra_txs.len() > BATCH_LANES {
        return Err(StepError::BadStatement(
            "nullifiers + extra_txs exceeds BATCH_LANES",
        ));
    }
    let mut txs: [SyntheticMixerTx; BATCH_LANES] = [[0u64; 4]; BATCH_LANES];
    for (i, nf) in nullifiers.iter().enumerate() {
        let w = digest50_to_words(nf);
        txs[i] = [w[0], w[1], w[2], w[3]];
    }
    for (k, &extra) in extra_txs.iter().enumerate() {
        txs[nullifiers.len() + k] = extra;
    }
    Ok(txs)
}

fn build_joint_layout(plan: &GapNftPlan) -> Result<Layout, StepError> {
    let exec_sys = build_synthetic_mixer_word_system();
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
    let exec_sys = build_synthetic_mixer_word_system();
    let exec_co = SimdWordAndCo::new(layout, "exec_batch", &exec_sys, BATCH_LANE_VARS)
        .map_err(|e| StepError::Prover(format!("exec_batch co: {e:?}")))?;

    let mut w = Wiring::default();

    // 1. Pin `pre_exec_state` -> lane 0 `pre[0..4]`.
    let pre_words = state_to_words(&stmt.pre_exec_state);
    for (k, &val) in pre_words.iter().enumerate() {
        w.fix_word(exec_co.bit_position(layout, 0, k, 0), val, 64);
    }
    // 2. Chain lane `l` `post[0..4]` (words 12..16) -> lane `l + 1` `pre[0..4]` (words 0..4).
    for l in 0..(BATCH_LANES - 1) {
        for k in 0..4 {
            w.equal_run(
                exec_co.bit_position(layout, l, 12 + k, 0),
                exec_co.bit_position(layout, l + 1, k, 0),
                64,
            );
        }
    }
    // 3. Pin final lane `post[0..4]` -> `post_exec_state`.
    let post_words = state_to_words(&stmt.post_exec_state);
    for (k, &val) in post_words.iter().enumerate() {
        w.fix_word(exec_co.bit_position(layout, BATCH_LANES - 1, 12 + k, 0), val, 64);
    }

    // 4. Cross-segment binding: wire `exec_batch` lane `i` `tx[0..4]` (words 4..8) directly to the
    //    low 256 bits (`words 0..4`) of `nft_batch` nullifier `i`!
    for i in 0..stmt.nullifiers.len() {
        for k in 0..4 {
            let nf_bit = plan
                .batch_nullifier_bit_position(layout, NFT_SEG_PREFIX, i, k)
                .map_err(|e| StepError::Prover(format!("nft bit pos: {e:?}")))?;
            w.equal_run(exec_co.bit_position(layout, i, 4 + k, 0), nf_bit, 64);
        }
    }

    // 5. Add all `SortedGapNft` wiring (50 B `NftStateDigest` pins, `state_keccak`, leaf/node bridges).
    let nft_stmt = stmt.nft_statement();
    plan.add_wiring(layout, NFT_SEG_PREFIX, &nft_stmt, &mut w)
        .map_err(|e| StepError::Prover(format!("nft wiring: {e:?}")))?;
    Ok(w)
}

/// Prove one joint `Sheetpan` + `SortedGapNft` block step over a pre-constructed
/// [`BatchInsertWitness`] and matching `BATCH_LANES` transactions.
pub fn prove_sheetpan_nft_block(
    height: u64,
    pre_exec_state: [u8; 32],
    txs: &[SyntheticMixerTx; BATCH_LANES],
    nft_witness: &BatchInsertWitness,
    target: BinTarget,
    seed: [u8; 32],
) -> Result<SheetpanNftBlockProof, StepError> {
    prove_sheetpan_nft_block_inner(height, pre_exec_state, txs, nft_witness, target, seed, true)
}

/// Convenience driver: apply a sorted nullifier batch to `tree` in-place, bind the nullifiers into
/// `BATCH_LANES` `Sheetpan` transactions, and prove the resulting [`SheetpanNftBlockProof`].
pub fn apply_and_prove_sheetpan_nft_block(
    height: u64,
    pre_exec_state: [u8; 32],
    tree: &mut SortedGapTree,
    sorted_nullifiers: &[Digest50],
    extra_txs: &[SyntheticMixerTx],
    target: BinTarget,
    seed: [u8; 32],
) -> Result<SheetpanNftBlockProof, StepError> {
    let txs = build_sheetpan_nft_txs(sorted_nullifiers, extra_txs)?;
    let wit = tree
        .apply_batch(sorted_nullifiers)
        .map_err(|e| StepError::WitnessCheck(format!("sorted_gap_nft apply_batch failed: {e:?}")))?;
    prove_sheetpan_nft_block(height, pre_exec_state, &txs, &wit, target, seed)
}

fn prove_sheetpan_nft_block_inner(
    height: u64,
    pre_exec_state: [u8; 32],
    txs: &[SyntheticMixerTx; BATCH_LANES],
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
    let run_lengths: Vec<usize> = nft_witness.runs.iter().map(|r| r.nullifiers.len()).collect();
    let total_nfs: usize = run_lengths.iter().sum();
    if total_nfs != nft_stmt.nullifiers.len() {
        return Err(StepError::WitnessCheck(
            "run_lengths sum does not match nullifiers".into(),
        ));
    }
    if enforce_honest_check {
        for (i, nf) in nft_stmt.nullifiers.iter().enumerate() {
            let w = digest50_to_words(nf);
            if txs[i] != [w[0], w[1], w[2], w[3]] {
                return Err(StepError::WitnessCheck(format!(
                    "exec_batch lane {i} tx does not match nullifier {i}"
                )));
            }
        }
    }

    let (post_exec_state, exec_lanes) = execute_synthetic_mixer_batch(&pre_exec_state, txs);
    let stmt = SheetpanNftBlockStmt {
        height,
        depth: nft_stmt.depth,
        pre_exec_state,
        post_exec_state,
        pre_nft_state: nft_stmt.pre_state_digest,
        post_nft_state: nft_stmt.post_state_digest,
        nullifiers: nft_stmt.nullifiers.clone(),
    };

    let plan = GapNftPlan::new(stmt.depth, &run_lengths)
        .map_err(|e| StepError::Prover(format!("gap nft plan: {e:?}")))?;
    let layout = build_joint_layout(&plan)?;
    let mut table_words = vec![0u64; layout.words()];

    let exec_sys = build_synthetic_mixer_word_system();
    let exec_co = SimdWordAndCo::new(&layout, "exec_batch", &exec_sys, BATCH_LANE_VARS)
        .map_err(|e| StepError::Prover(format!("exec_batch co: {e:?}")))?;
    let exec_lane_vecs: Vec<Vec<u64>> = exec_lanes.iter().map(|w| w.to_vec()).collect();
    if enforce_honest_check {
        for (l, row) in exec_lane_vecs.iter().enumerate() {
            if !exec_sys.eval_check(row) {
                return Err(StepError::WitnessCheck(format!(
                    "exec_batch lane {l} failed WordSystem check"
                )));
            }
        }
    }
    exec_co.fill(&layout, &exec_lane_vecs, &mut table_words);

    plan.fill_table(&layout, NFT_SEG_PREFIX, nft_witness, &mut table_words, enforce_honest_check)
        .map_err(|e| StepError::WitnessCheck(format!("nft fill_table: {e:?}")))?;

    let wiring = build_joint_wiring(&layout, &plan, &stmt)?;
    let mut rng = XofRng::from_seed(seed);
    let mut t = BinTranscript::new(SHEETPAN_NFT_PROTOCOL_LABEL);
    let stmt_bytes = stmt.to_bytes(&run_lengths);

    let mut sp = SlabProver::commit(layout.clone(), table_words, target, &stmt_bytes, &mut t)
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
    let total_nfs: usize = proof.run_lengths.iter().sum();
    if total_nfs != stmt.nullifiers.len() || proof.run_lengths.contains(&0) {
        return Err(StepError::Verifier(
            "run_lengths do not partition block nullifiers".into(),
        ));
    }

    let plan = GapNftPlan::new(stmt.depth, &proof.run_lengths)
        .map_err(|e| StepError::Verifier(format!("gap nft plan: {e:?}")))?;
    let layout = build_joint_layout(&plan)?;
    let exec_sys = build_synthetic_mixer_word_system();
    let exec_co = SimdWordAndCo::new(&layout, "exec_batch", &exec_sys, BATCH_LANE_VARS)
        .map_err(|e| StepError::Verifier(format!("exec_batch co: {e:?}")))?;
    let wiring = build_joint_wiring(&layout, &plan, stmt)?;

    let mut t = BinTranscript::new(SHEETPAN_NFT_PROTOCOL_LABEL);
    let stmt_bytes = stmt.to_bytes(&proof.run_lengths);
    let mut sv = SlabVerifier::new(
        layout.clone(),
        &proof.opening.commitment,
        target,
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
    sv.finish(&proof.opening.pcs, &mut t)
        .map_err(|e| StepError::Verifier(format!("slab opening verify: {e:?}")))
}

/// Verify an unbroken multi-block chain of [`SheetpanNftBlockProof`]s starting from
/// `(genesis_exec_state, genesis_nft_state)`, returning the final verified
/// `(post_exec_state, post_nft_state)`.
pub fn verify_sheetpan_nft_chain(
    genesis_exec_state: [u8; 32],
    genesis_nft_state: NftStateDigest,
    blocks: &[SheetpanNftBlockProof],
    target: BinTarget,
) -> Result<([u8; 32], NftStateDigest), StepError> {
    if blocks.is_empty() {
        return Err(StepError::BadStatement("block chain must be non-empty"));
    }
    let mut cur_exec = genesis_exec_state;
    let mut cur_nft = genesis_nft_state;
    for (idx, block) in blocks.iter().enumerate() {
        if block.stmt.height != idx as u64 {
            return Err(StepError::Verifier(format!(
                "block {idx} height mismatch: got {}",
                block.stmt.height
            )));
        }
        if block.stmt.pre_exec_state != cur_exec {
            return Err(StepError::Verifier(format!(
                "block {idx} pre_exec_state does not chain from previous block"
            )));
        }
        if block.stmt.pre_nft_state != cur_nft {
            return Err(StepError::Verifier(format!(
                "block {idx} pre_nft_state does not chain from previous block"
            )));
        }
        verify_sheetpan_nft_block(block, target)?;
        cur_exec = block.stmt.post_exec_state;
        cur_nft = block.stmt.post_nft_state;
    }
    Ok((cur_exec, cur_nft))
}

#[cfg(test)]
mod tests {
    use super::*;
    use panzk_zkvm::sorted_gap_nft::{
        GapLeaf, GapRun, SlotUpdateWitness, digest50_from_u64, nft_state_digest,
    };

    #[test]
    fn sheetpan_nft_multi_block_multi_nullifier_chain_verifies_end_to_end() {
        let mut tree = SortedGapTree::new(4).unwrap();
        let genesis_exec = [0x42u8; 32];
        let genesis_nft = tree.state_digest();

        // Block 0: single nullifier into genesis gap `(0, MAX)`.
        let nf0 = [digest50_from_u64(1000)];
        let b0 = apply_and_prove_sheetpan_nft_block(
            0,
            genesis_exec,
            &mut tree,
            &nf0,
            &[[0xAA, 0xBB, 0xCC, 0xDD]],
            BinTarget::Classical128,
            [0x11; 32],
        )
        .expect("block 0 proves");
        assert_eq!(b0.stmt.pre_nft_state, genesis_nft);
        assert_eq!(b0.stmt.post_nft_state, tree.state_digest());

        // Block 1: multi-nullifier batch (`m = 4` sorted nullifiers inside the SAME gap `(1000, MAX)`).
        let mut hi_nf = digest50_from_u64(0x1234_5678);
        hi_nf[49] = 0x5A;
        let nf1 = [
            digest50_from_u64(1001),
            digest50_from_u64(2500),
            digest50_from_u64(999_999),
            hi_nf,
        ];
        let b1 = apply_and_prove_sheetpan_nft_block(
            1,
            b0.stmt.post_exec_state,
            &mut tree,
            &nf1,
            &[],
            BinTarget::Classical128,
            [0x22; 32],
        )
        .expect("block 1 multi-nullifier proves");
        assert_eq!(b1.run_lengths, vec![4]);
        assert_eq!(b1.stmt.pre_nft_state, b0.stmt.post_nft_state);
        assert_eq!(b1.stmt.post_nft_state, tree.state_digest());

        // Block 2: multi-run batch spanning TWO distinct gaps `(0, 1000)` and `(2500, 999_999)`.
        let nf2 = [
            digest50_from_u64(10),
            digest50_from_u64(500),
            digest50_from_u64(3000),
        ];
        let b2 = apply_and_prove_sheetpan_nft_block(
            2,
            b1.stmt.post_exec_state,
            &mut tree,
            &nf2,
            &[],
            BinTarget::Classical128,
            [0x33; 32],
        )
        .expect("block 2 multi-run proves");
        assert_eq!(b2.run_lengths, vec![2, 1]);
        assert_eq!(b2.stmt.pre_nft_state, b1.stmt.post_nft_state);
        assert_eq!(b2.stmt.post_nft_state, tree.state_digest());

        let (tip_exec, tip_nft) = verify_sheetpan_nft_chain(
            genesis_exec,
            genesis_nft,
            &[b0.clone(), b1.clone(), b2.clone()],
            BinTarget::Classical128,
        )
        .expect("full 3-block Sheetpan + SortedGapNft chain verifies");
        assert_eq!(tip_exec, b2.stmt.post_exec_state);
        assert_eq!(tip_nft, tree.state_digest());
        assert_ne!(b0.stmt.block_commitment(), b1.stmt.block_commitment());

        // Broken `pre_nft_state` chain between blocks is rejected.
        let mut broken_b1 = b1.clone();
        broken_b1.stmt.pre_nft_state[0] ^= 1;
        assert!(
            verify_sheetpan_nft_chain(
                genesis_exec,
                genesis_nft,
                &[b0, broken_b1, b2],
                BinTarget::Classical128,
            )
            .is_err(),
            "broken pre_nft_state chain MUST be rejected"
        );
    }

    #[test]
    fn sheetpan_nft_rejects_duplicate_nullifier_and_tx_binding_forgery() {
        let mut tree = SortedGapTree::new(4).unwrap();
        let n10 = digest50_from_u64(10);
        let n20 = digest50_from_u64(20);
        let n30 = digest50_from_u64(30);
        let genesis_exec = [0x24u8; 32];

        let b0 = apply_and_prove_sheetpan_nft_block(
            0,
            genesis_exec,
            &mut tree,
            &[n10, n30],
            &[],
            BinTarget::Classical128,
            [0x50; 32],
        )
        .expect("seed block verifies");
        verify_sheetpan_nft_block(&b0, BinTarget::Classical128).unwrap();

        // 1. Cross-block already-spent nullifier rejected cleanly by honest driver.
        assert!(
            apply_and_prove_sheetpan_nft_block(
                1,
                b0.stmt.post_exec_state,
                &mut tree,
                &[n10],
                &[],
                BinTarget::Classical128,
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
            let r1 = panzk_zkvm::sorted_gap_nft::merkle_root_from_path(upd0_new.hash(), 1, &sib0);

            // Compute sibling paths after updating slot 1 -> (10, 20) and appending slot 3 -> (20, 20).
            let mut leaves = vec![
                GapLeaf { lo: panzk_zkvm::sorted_gap_nft::KEY_MIN, hi: n10 },
                upd0_new,
                GapLeaf { lo: n30, hi: panzk_zkvm::sorted_gap_nft::KEY_MAX },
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
                        next.push(panzk_zkvm::sorted_gap_nft::hash_merkle_node(&pair[0], &pair[1]));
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
            let dup_txs = build_sheetpan_nft_txs(&[n20, n20], &[]).unwrap();
            assert!(
                prove_sheetpan_nft_block(
                    1,
                    b0.stmt.post_exec_state,
                    &dup_txs,
                    &forged_wit,
                    BinTarget::Classical128,
                    [0x52; 32],
                )
                .is_err(),
                "honest Sheetpan+NFT prover MUST reject duplicate nullifiers"
            );
            let hostile = prove_sheetpan_nft_block_inner(
                1,
                b0.stmt.post_exec_state,
                &dup_txs,
                &forged_wit,
                BinTarget::Classical128,
                [0x52; 32],
                false,
            )
            .expect("hostile prover emits proof bypassing honest pre-checks");
            assert!(
                verify_sheetpan_nft_block(&hostile, BinTarget::Classical128).is_err(),
                "verifier MUST unconditionally reject hostile duplicate-nullifier Sheetpan block proof"
            );
            let _ = fake_tree;
        }

        // 3. Cross-segment tx-vs-nullifier mismatch forgery: honest NFT witness for `[n20]`,
        //    but tampered `exec_batch` lane 0 `tx` disagrees with `n20` -> caught by `Wiring`!
        {
            let mut honest_tree = tree.clone();
            let wit = honest_tree.apply_batch(&[n20]).unwrap();
            let mut mismatched_txs = build_sheetpan_nft_txs(&[n20], &[]).unwrap();
            mismatched_txs[0][0] ^= 1;

            assert!(
                prove_sheetpan_nft_block(
                    1,
                    b0.stmt.post_exec_state,
                    &mismatched_txs,
                    &wit,
                    BinTarget::Classical128,
                    [0x53; 32],
                )
                .is_err()
            );
            let hostile_mismatch = prove_sheetpan_nft_block_inner(
                1,
                b0.stmt.post_exec_state,
                &mismatched_txs,
                &wit,
                BinTarget::Classical128,
                [0x53; 32],
                false,
            )
            .expect("hostile prover emits mismatched tx/nullifier proof");
            assert!(
                verify_sheetpan_nft_block(&hostile_mismatch, BinTarget::Classical128).is_err(),
                "cross-segment Wiring MUST unconditionally reject exec_batch tx != nft_batch nullifier"
            );
        }
    }
}
