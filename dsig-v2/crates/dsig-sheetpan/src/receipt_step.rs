//! The receipt step: a batch of [`RECEIPT_BATCH`] conservation receipts advancing a receipt chain.
//!
//! The constraints are not written here. They are `sheetpanReceiptBatchCircuit` in
//! `Dsig.Spine.SheetpanReceiptSlabEmit` (Lean), pinned as [`RECEIPT_STEP_SLBC`] and run by
//! `dsig_slab::slab_circuit`. The Lean theorem `sheetpanReceiptBatchCircuit_sound` says what a
//! satisfying witness means; this module only fills that witness and frames the statement.
//!
//! Per receipt the circuit checks: `prev_commit != 0`; `nullifier` strictly above the chain's last
//! nullifier; `asset_id` equal to the step's asset; `anchor_era <= era`; exact 128-bit running
//! totals of `amt_in` and `amt_out`; and the next chain digest, the first 32 bytes of
//! `TurboSHAKE256("sheetpan-rcpt-v1" || digest || receipt, 0x1F)`. The step closes with
//! `sum(amt_in) = sum(amt_out) + fee` over the integers.
//!
//! Not checked: that `prev_commit -> post_commit` is a step of the object the receipt is about.
//! That is the object's own circuit; the two commitments are only bound into the digest. Every
//! receipt of one step has the same asset.
//!
//! A chain of steps is checked by [`verify_bushel_receipt_chain`], one proof per step, each
//! verified in full. These proofs are not folded into the recursive [`crate::step`] proof.

use dsig_binfield::zk_ligero::BinZkProfile;
use dsig_field::rng::XofRng;
use dsig_slab::blinded_port::{TURBOSHAKE12_COMMIT_WORDS, turboshake12_commit_trace};
use dsig_slab::slab_circuit::{
    LoadedSlabCircuit, SlabCircuitError, SlabCircuitProof, prove_slab_circuit, verify_slab_circuit,
};
use dsig_slab::zk::ZkPcsMode;

/// The Lean-emitted step circuit (`SLBC` v1) for [`RECEIPT_BATCH`] receipts.
pub const RECEIPT_STEP_SLBC: &[u8] = include_bytes!("../descriptors/sheetpan_bushel_receipt_step.slbc");

/// Receipts per step in the pinned circuit (`pinnedBatchSize`).
pub const RECEIPT_BATCH: usize = 4;

/// Words per block of the witness: block `0` is the statement, block `k + 1` is receipt `k`.
const BLOCK_WORDS: usize = 343;
/// Offset of the commitment trace inside a receipt block.
const COMMIT_OFF: usize = 17;
/// Offset of the four digest limbs inside a block.
const ROOT_OFF: usize = COMMIT_OFF + 300;
const RECEIPT_TAG: &[u8; 16] = b"sheetpan-rcpt-v1";
const RECEIPT_DOMAIN: u8 = 0x1F;

const _: () = assert!(COMMIT_OFF + TURBOSHAKE12_COMMIT_WORDS == BLOCK_WORDS);

/// One conservation receipt of an object transition or settlement.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BushelReceipt {
    /// Commitment to the object's state before the transition. Non-zero.
    pub prev_commit: u64,
    /// Commitment to the object's state after the transition.
    pub post_commit: u64,
    /// Nullifier of the consumed state. Strictly above every earlier nullifier of the chain.
    pub nullifier: u64,
    pub asset_id: u64,
    /// Value the transition takes in.
    pub amt_in: u64,
    /// Value the transition pays out.
    pub amt_out: u64,
    /// Last era at which the receipt may be ordered.
    pub era: u64,
}

impl BushelReceipt {
    fn words(&self) -> [u64; 7] {
        [self.prev_commit, self.post_commit, self.nullifier, self.asset_id, self.amt_in, self.amt_out, self.era]
    }
}

/// State of a receipt chain: its rolling digest and the last nullifier absorbed.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ReceiptChainState {
    pub root: [u64; 4],
    pub last_nullifier: u64,
}

/// Public statement of one step.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ReceiptStepStmt {
    pub prev: ReceiptChainState,
    pub post: ReceiptChainState,
    pub asset_id: u64,
    /// Era the step is ordered at; every receipt's `era` is at least this.
    pub anchor_era: u64,
    /// Value burned by the step: `sum(amt_in) - sum(amt_out)`.
    pub fee: u64,
}

impl ReceiptStepStmt {
    /// The thirteen public words, in the order of the Lean `stmtWords`.
    pub fn pub_io(&self) -> [u64; 13] {
        let (p, q) = (&self.prev, &self.post);
        [
            p.root[0],
            p.root[1],
            p.root[2],
            p.root[3],
            p.last_nullifier,
            q.root[0],
            q.root[1],
            q.root[2],
            q.root[3],
            q.last_nullifier,
            self.asset_id,
            self.anchor_era,
            self.fee,
        ]
    }
}

/// Why a batch is not a valid step, or a proof does not verify.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ReceiptStepError {
    /// `prev_commit` of this receipt is zero.
    ZeroPrevCommit(usize),
    /// The nullifier of this receipt is not strictly above the chain's last nullifier.
    NullifierNotAscending(usize),
    /// This receipt's asset differs from the step's.
    AssetMismatch(usize),
    /// This receipt's deadline is before the anchor era.
    DeadlinePassed(usize),
    /// `sum(amt_in) != sum(amt_out) + fee` over the integers.
    NotConserved,
    /// A step does not start where the previous one ended.
    BrokenChain(usize),
    /// The circuit rejected the witness, the proof, or the descriptor bytes.
    Circuit(SlabCircuitError),
}

/// Proving parameters of the receipt step.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ReceiptStepParams {
    pub profile: BinZkProfile,
    pub mode: ZkPcsMode,
}

/// Load the pinned step circuit.
pub fn receipt_step_circuit() -> Result<LoadedSlabCircuit, ReceiptStepError> {
    LoadedSlabCircuit::from_slbc_bytes(RECEIPT_STEP_SLBC).map_err(ReceiptStepError::Circuit)
}

/// The commitment trace of absorbing `receipt` into a chain whose digest is `root`.
fn absorb_trace(root: &[u64; 4], receipt: &BushelReceipt) -> Vec<u64> {
    let mut msg = Vec::with_capacity(RECEIPT_TAG.len() + 8 * 11);
    msg.extend_from_slice(RECEIPT_TAG);
    for w in root.iter().chain(receipt.words().iter()) {
        msg.extend_from_slice(&w.to_le_bytes());
    }
    turboshake12_commit_trace(&msg, RECEIPT_DOMAIN).expect("a 104-byte message is one block")
}

/// The chain state after absorbing `receipt` (the Lean `chainAbsorb`).
pub fn absorb_receipt(state: &ReceiptChainState, receipt: &BushelReceipt) -> ReceiptChainState {
    let trace = absorb_trace(&state.root, receipt);
    ReceiptChainState { root: [trace[300], trace[301], trace[302], trace[303]], last_nullifier: receipt.nullifier }
}

/// Check a batch against `prev` and fill the witness of the step circuit.
///
/// Returns the step's statement and the `343 * (RECEIPT_BATCH + 1)` witness words.
pub fn synthesize_receipt_step_witness(
    prev: &ReceiptChainState,
    asset_id: u64,
    anchor_era: u64,
    fee: u64,
    receipts: &[BushelReceipt; RECEIPT_BATCH],
) -> Result<(ReceiptStepStmt, Vec<u64>), ReceiptStepError> {
    let (stmt, w, conserved) = fill_witness(prev, asset_id, anchor_era, fee, receipts)?;
    if conserved { Ok((stmt, w)) } else { Err(ReceiptStepError::NotConserved) }
}

/// The per-receipt checks and the witness words, with the trace of a batch that passes them
/// filled in whether or not it conserves value. The flag says whether it does.
fn fill_witness(
    prev: &ReceiptChainState,
    asset_id: u64,
    anchor_era: u64,
    fee: u64,
    receipts: &[BushelReceipt; RECEIPT_BATCH],
) -> Result<(ReceiptStepStmt, Vec<u64>, bool), ReceiptStepError> {
    let mut w = vec![0u64; BLOCK_WORDS * (RECEIPT_BATCH + 1)];
    w[2] = prev.last_nullifier;
    w[3] = asset_id;
    w[4] = fee;
    w[6] = anchor_era;
    w[7] = 1;
    w[ROOT_OFF..ROOT_OFF + 4].copy_from_slice(&prev.root);

    let mut state = *prev;
    let (mut total_in, mut total_out) = (0u128, 0u128);
    for (k, r) in receipts.iter().enumerate() {
        if r.prev_commit == 0 {
            return Err(ReceiptStepError::ZeroPrevCommit(k));
        }
        if r.nullifier <= state.last_nullifier {
            return Err(ReceiptStepError::NullifierNotAscending(k));
        }
        if r.asset_id != asset_id {
            return Err(ReceiptStepError::AssetMismatch(k));
        }
        if r.era < anchor_era {
            return Err(ReceiptStepError::DeadlinePassed(k));
        }
        let b = BLOCK_WORDS * (k + 1);
        w[b..b + 7].copy_from_slice(&r.words());
        w[b + 7] = r.prev_commit - 1;
        w[b + 8] = state.last_nullifier + 1;
        w[b + 9] = r.nullifier - w[b + 8];
        w[b + 10] = r.era - anchor_era;

        let next_in = total_in + u128::from(r.amt_in);
        w[b + 11] = next_in as u64;
        w[b + 12] = u64::from((total_in as u64).checked_add(r.amt_in).is_none());
        w[b + 13] = (next_in >> 64) as u64;
        total_in = next_in;

        let next_out = total_out + u128::from(r.amt_out);
        w[b + 14] = next_out as u64;
        w[b + 15] = u64::from((total_out as u64).checked_add(r.amt_out).is_none());
        w[b + 16] = (next_out >> 64) as u64;
        total_out = next_out;

        let trace = absorb_trace(&state.root, r);
        w[b + COMMIT_OFF..b + BLOCK_WORDS].copy_from_slice(&trace);
        state = ReceiptChainState { root: [trace[300], trace[301], trace[302], trace[303]], last_nullifier: r.nullifier };
    }
    w[12] = u64::from((total_out as u64).checked_add(fee).is_none());

    let conserved = total_in == total_out + u128::from(fee);
    Ok((ReceiptStepStmt { prev: *prev, post: state, asset_id, anchor_era, fee }, w, conserved))
}

/// A proof that some batch of [`RECEIPT_BATCH`] receipts takes `stmt.prev` to `stmt.post`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReceiptStepProof {
    pub stmt: ReceiptStepStmt,
    pub proof: SlabCircuitProof,
}

/// Prove one step. `context` is bound into the proof's statement.
pub fn prove_bushel_receipt_step(
    circuit: &LoadedSlabCircuit,
    params: ReceiptStepParams,
    prev: &ReceiptChainState,
    asset_id: u64,
    anchor_era: u64,
    fee: u64,
    receipts: &[BushelReceipt; RECEIPT_BATCH],
    context: &[u8],
    rng: &mut XofRng,
) -> Result<ReceiptStepProof, ReceiptStepError> {
    let (stmt, witness) = synthesize_receipt_step_witness(prev, asset_id, anchor_era, fee, receipts)?;
    let proof = prove_slab_circuit(circuit, &stmt.pub_io(), &witness, context, params.profile, params.mode, rng)
        .map_err(ReceiptStepError::Circuit)?;
    Ok(ReceiptStepProof { stmt, proof })
}

/// Verify one step against its own statement.
pub fn verify_bushel_receipt_step(
    circuit: &LoadedSlabCircuit,
    params: ReceiptStepParams,
    step: &ReceiptStepProof,
    context: &[u8],
) -> Result<(), ReceiptStepError> {
    verify_slab_circuit(circuit, &step.stmt.pub_io(), context, params.profile, params.mode, &step.proof)
        .map_err(ReceiptStepError::Circuit)
}

/// Verify a chain of steps from `genesis`: each step verifies and starts where the previous one
/// ended. Returns the tip state. Cost is one full verification per step.
pub fn verify_bushel_receipt_chain(
    circuit: &LoadedSlabCircuit,
    params: ReceiptStepParams,
    genesis: &ReceiptChainState,
    steps: &[ReceiptStepProof],
    context: &[u8],
) -> Result<ReceiptChainState, ReceiptStepError> {
    let mut state = *genesis;
    for (i, step) in steps.iter().enumerate() {
        if step.stmt.prev != state {
            return Err(ReceiptStepError::BrokenChain(i));
        }
        verify_bushel_receipt_step(circuit, params, step, context)?;
        state = step.stmt.post;
    }
    Ok(state)
}

#[cfg(test)]
mod tests {
    use super::*;

    const ASSET: u64 = 7;
    const ANCHOR: u64 = 100;

    fn batch(first_nullifier: u64) -> [BushelReceipt; RECEIPT_BATCH] {
        core::array::from_fn(|k| BushelReceipt {
            prev_commit: 0x1000 + k as u64,
            post_commit: 0x2000 + k as u64,
            nullifier: first_nullifier + 3 * k as u64,
            asset_id: ASSET,
            amt_in: if k % 2 == 0 { 50 } else { 0 },
            amt_out: if k % 2 == 0 { 0 } else { 45 },
            era: ANCHOR + k as u64,
        })
    }

    #[test]
    fn honest_witness_satisfies_the_lean_circuit() {
        let circuit = receipt_step_circuit().unwrap();
        assert_eq!(circuit.num_words(), BLOCK_WORDS * (RECEIPT_BATCH + 1));
        assert_eq!(circuit.pub_io_len(), 13);

        let genesis = ReceiptChainState::default();
        let receipts = batch(1);
        let (stmt, w) = synthesize_receipt_step_witness(&genesis, ASSET, ANCHOR, 10, &receipts).unwrap();
        circuit.check_witness(&stmt.pub_io(), &w).unwrap();
        assert_eq!(stmt.post, receipts.iter().fold(genesis, |s, r| absorb_receipt(&s, r)));
        assert_eq!(stmt.post.last_nullifier, receipts[RECEIPT_BATCH - 1].nullifier);
    }

    #[test]
    fn totals_past_64_bits_do_not_wrap() {
        let circuit = receipt_step_circuit().unwrap();
        let genesis = ReceiptChainState::default();
        // Two inputs of 2^63 and two outputs of 2^63: the totals are 2^64 on both sides.
        let mut receipts = batch(1);
        for (k, r) in receipts.iter_mut().enumerate() {
            (r.amt_in, r.amt_out) = if k < 2 { (1 << 63, 0) } else { (0, 1 << 63) };
        }
        let (stmt, w) = synthesize_receipt_step_witness(&genesis, ASSET, ANCHOR, 0, &receipts).unwrap();
        circuit.check_witness(&stmt.pub_io(), &w).unwrap();

        // Drop the outputs: 2^64 comes in, nothing goes out, no fee. The low word of the input
        // total is 0, so a one-word accumulator would call this balanced.
        for r in receipts.iter_mut().skip(2) {
            r.amt_out = 0;
        }
        assert_eq!(
            synthesize_receipt_step_witness(&genesis, ASSET, ANCHOR, 0, &receipts),
            Err(ReceiptStepError::NotConserved)
        );
        let (stmt, w, conserved) = fill_witness(&genesis, ASSET, ANCHOR, 0, &receipts).unwrap();
        assert!(!conserved);
        assert!(circuit.check_witness(&stmt.pub_io(), &w).is_err());
        // Hiding the carry (receipt 1 is where the low word wraps) does not help: the carry
        // word and the high word are fixed by the rows.
        let b = BLOCK_WORDS * 2;
        assert_eq!((w[b + 11], w[b + 12], w[b + 13]), (0, 1, 1));
        let mut forged = w.clone();
        forged[b + 12] = 0;
        for k in 1..RECEIPT_BATCH {
            forged[BLOCK_WORDS * (k + 1) + 13] = 0;
        }
        assert!(circuit.check_witness(&stmt.pub_io(), &forged).is_err());
    }

    #[test]
    fn invalid_batches_are_refused() {
        let circuit = receipt_step_circuit().unwrap();
        let genesis = ReceiptChainState { root: [1, 2, 3, 4], last_nullifier: 5 };
        let good = batch(6);
        let (stmt, w) = synthesize_receipt_step_witness(&genesis, ASSET, ANCHOR, 10, &good).unwrap();
        circuit.check_witness(&stmt.pub_io(), &w).unwrap();

        let refuse = |edit: fn(&mut [BushelReceipt; RECEIPT_BATCH]), fee: u64| {
            let mut r = good;
            edit(&mut r);
            synthesize_receipt_step_witness(&genesis, ASSET, ANCHOR, fee, &r).unwrap_err()
        };
        assert_eq!(refuse(|r| r[1].prev_commit = 0, 10), ReceiptStepError::ZeroPrevCommit(1));
        assert_eq!(refuse(|r| r[0].nullifier = 5, 10), ReceiptStepError::NullifierNotAscending(0));
        assert_eq!(refuse(|r| r[2].nullifier = r[1].nullifier, 10), ReceiptStepError::NullifierNotAscending(2));
        assert_eq!(refuse(|r| r[3].asset_id = ASSET + 1, 10), ReceiptStepError::AssetMismatch(3));
        assert_eq!(refuse(|r| r[0].era = ANCHOR - 1, 10), ReceiptStepError::DeadlinePassed(0));
        assert_eq!(refuse(|_| {}, 9), ReceiptStepError::NotConserved);

        // Tampering a satisfying witness: a receipt field, the fee, the next digest.
        let b = BLOCK_WORDS;
        for (idx, pub_idx) in [(b + 4, None), (b + 1, None), (b + 6, None), (4, Some(12)), (BLOCK_WORDS * RECEIPT_BATCH + ROOT_OFF, Some(5))] {
            let mut bad = w.clone();
            bad[idx] ^= 1;
            let mut io = stmt.pub_io();
            if let Some(p) = pub_idx {
                io[p] ^= 1;
            }
            assert!(circuit.check_witness(&io, &bad).is_err(), "word {idx}");
        }
    }

    #[test]
    fn two_step_chain_proves_and_verifies() {
        let circuit = receipt_step_circuit().unwrap();
        let params = ReceiptStepParams::default();
        let genesis = ReceiptChainState::default();
        let mut rng = XofRng::from_seed([0x5E; 32]);
        let ctx = b"receipt-chain-test";

        let s0 = prove_bushel_receipt_step(&circuit, params, &genesis, ASSET, ANCHOR, 10, &batch(1), ctx, &mut rng).unwrap();
        let first = s0.stmt.post.last_nullifier + 1;
        let s1 =
            prove_bushel_receipt_step(&circuit, params, &s0.stmt.post, ASSET, ANCHOR, 10, &batch(first), ctx, &mut rng)
                .unwrap();
        let steps = [s0, s1];
        assert_eq!(verify_bushel_receipt_chain(&circuit, params, &genesis, &steps, ctx), Ok(steps[1].stmt.post));

        // Wrong context, a swapped order, and a statement that claims a different fee.
        assert!(verify_bushel_receipt_chain(&circuit, params, &genesis, &steps, b"other").is_err());
        let swapped = [steps[1].clone(), steps[0].clone()];
        assert_eq!(
            verify_bushel_receipt_chain(&circuit, params, &genesis, &swapped, ctx),
            Err(ReceiptStepError::BrokenChain(0))
        );
        let mut lied = steps[0].clone();
        lied.stmt.fee = 0;
        assert!(verify_bushel_receipt_step(&circuit, params, &lied, ctx).is_err());
    }
}
