//! A public counter carried by the existing recursive Sheetpan relation.
//!
//! Each block proves 64 strict increases in an integer nullifier and verifies
//! its predecessor. The genesis floor embeds the four initial words above a
//! zero low limb. The verifier opens the final nullifier at exactly
//! `floor + 64 * steps`. Since each integer gap is at least one, every gap
//! must equal one. Every block boundary therefore projects to one increment
//! of the first word, with the remaining words unchanged.
//!
//! This is a specialization of the transparent Sheetpan chain. Intermediate
//! receipt metadata is existential. Only the counter projection is claimed.

use dsig_binfield::BinTarget;
use dsig_field::keccak::Digest;

use crate::receipt_step::{ABSORB_ASSET, ABSORB_NET_NEXT, ABSORB_WORDS};
use crate::stmt::{state_to_words, words_to_state};
use crate::{
    BATCH_LANES, BushelReceipt, ReceiptChainParams, ReceiptChainState, ReceiptChainTip, SheetpanStepProof, StepError,
    StepVk, prove_sheetpan_step, verify_sheetpan_step,
};

const MAGIC: &[u8; 8] = b"SCTR0001";
const DOMAIN: u64 = u64::from_le_bytes(*b"FPCTR001");
const HEADER_BYTES: usize = MAGIC.len() + 8 * ABSORB_WORDS;
const _: () = assert!(BATCH_LANES == 64);

/// A verifier and prover with a locally constructed recursive step key.
pub struct Counter {
    vk: StepVk,
}

/// A verified tip carries everything an independent successor needs.
/// Construction is restricted to [`Counter::verify`].
#[derive(Debug)]
pub struct VerifiedCounter {
    initial: [u64; 4],
    state: [u64; 4],
    tip: ReceiptChainTip,
    proof: SheetpanStepProof,
    proof_bytes: usize,
}

impl VerifiedCounter {
    pub fn state(&self) -> [u64; 4] {
        self.state
    }

    pub fn steps(&self) -> u64 {
        self.proof.stmt.height + 1
    }

    pub fn root(&self) -> [u8; 32] {
        self.proof.stmt.current_state
    }

    /// Full SSP1 payload including the Merkle canopies used at the next step.
    pub fn proof_bytes(&self) -> usize {
        self.proof_bytes
    }

    /// SSP1 payload size without the two canopy vectors and their lengths.
    pub fn verifier_proof_bytes(&self) -> usize {
        self.proof.verifier_proof_bytes()
    }
}

fn label(initial: [u64; 4], ordinal: u64) -> Digest {
    let mut nf = [0; 50];
    nf[..8].copy_from_slice(&ordinal.to_le_bytes());
    nf[8..40].copy_from_slice(&words_to_state(&initial));
    nf
}

fn genesis(initial: [u64; 4]) -> ReceiptChainTip {
    ReceiptChainParams {
        asset_id: DOMAIN,
        anchor_era: 0,
        nullifier_floor: label(initial, 0),
    }
    .genesis_tip()
}

fn slot(initial: [u64; 4], ordinal: u64) -> BushelReceipt {
    BushelReceipt {
        asset_id: DOMAIN,
        nullifier: label(initial, ordinal),
        ..BushelReceipt::default()
    }
}

fn endpoint(mut initial: [u64; 4], steps: u64) -> Result<[u64; 4], StepError> {
    if !(1..=Counter::MAX_STEPS).contains(&steps) {
        return Err(StepError::BadStatement("counter step count out of range"));
    }
    initial[0] = initial[0]
        .checked_add(steps)
        .ok_or(StepError::BadStatement("counter overflow"))?;
    Ok(initial)
}

// Strict ascent alone permits gaps. Checking this exact ordinal forces
// every predecessor to lie at its own block boundary. Preserve the full
// authenticated opening, including balances and unconstrained metadata.
fn checked_tip(
    initial: [u64; 4],
    ordinal: u64,
    current_state: [u8; 32],
    opening: [u64; ABSORB_WORDS],
) -> Result<ReceiptChainTip, StepError> {
    let tip = ReceiptChainTip {
        state: ReceiptChainState {
            root: state_to_words(&current_state),
            last_nullifier: label(initial, ordinal),
            net: opening[ABSORB_NET_NEXT],
        },
        opening,
    };
    if opening[ABSORB_ASSET] != DOMAIN || !tip.is_consistent() {
        return Err(StepError::BadStatement("wrong final counter opening"));
    }
    Ok(tip)
}

fn next_slots(initial: [u64; 4], count: u64) -> Result<[BushelReceipt; BATCH_LANES], StepError> {
    endpoint(
        initial,
        count
            .checked_add(1)
            .ok_or(StepError::BadStatement("counter count overflow"))?,
    )?;
    let base = count * BATCH_LANES as u64;
    Ok(core::array::from_fn(|i| slot(initial, base + i as u64 + 1)))
}

impl Counter {
    /// Operational ceiling for this counter protocol. The opening schedule is
    /// Sheetpan's fixed Classical128 schedule, with separate history accounting.
    pub const MAX_STEPS: u64 = 1 << 20;

    pub fn new() -> Result<Self, StepError> {
        let vk = StepVk::build();
        let p = &vk.pcs_params;
        if p.target != BinTarget::Classical128
            || p.bit_vars != 28
            || p.log_inv_rate != 3
            || p.fold_schedule != [6, 4]
            || p.final_vars != 12
            || p.queries != 116
            || p.pow_bits != 20
        {
            return Err(StepError::BadStatement("unexpected SCTR0001 PCS parameters"));
        }
        Ok(Self { vk })
    }

    /// Verify the caller's statement from one receipt. The wire prefix is
    /// magic and the full 320-byte opening. A predecessor can have any
    /// authenticated balance and opaque slot fields permitted by Sheetpan.
    /// Keeping them allows the same verifier to accept the predecessor.
    pub fn verify(
        &self,
        bytes: &[u8],
        initial: [u64; 4],
        steps: u64,
        expected: [u64; 4],
    ) -> Result<VerifiedCounter, StepError> {
        if endpoint(initial, steps)? != expected {
            return Err(StepError::BadStatement("wrong counter endpoint"));
        }
        let (header, payload) = bytes.split_at_checked(HEADER_BYTES).ok_or(StepError::Codec)?;
        let encoded = header.strip_prefix(MAGIC).ok_or(StepError::Codec)?;
        let mut opening = [0; ABSORB_WORDS];
        for (word, chunk) in opening.iter_mut().zip(encoded.chunks_exact(8)) {
            *word = u64::from_le_bytes(chunk.try_into().map_err(|_| StepError::Codec)?);
        }
        let proof = SheetpanStepProof::from_bytes(payload).ok_or(StepError::Codec)?;
        let stmt = &proof.stmt;
        let ordinal = steps
            .checked_mul(BATCH_LANES as u64)
            .ok_or(StepError::BadStatement("counter rank overflow"))?;
        if stmt.genesis_state != genesis(initial).state.root_bytes()
            || stmt.height != steps - 1
            || stmt.total_txs != ordinal
        {
            return Err(StepError::BadStatement("wrong counter genesis or rank"));
        }
        let tip = checked_tip(initial, ordinal, stmt.current_state, opening)?;
        if proof.to_bytes() != payload {
            return Err(StepError::Codec);
        }
        verify_sheetpan_step(&self.vk, &proof)?;
        Ok(VerifiedCounter {
            initial,
            state: expected,
            tip,
            proof,
            proof_bytes: payload.len(),
        })
    }

    /// Prove the next increment, bootstrapping from the pinned genesis on
    /// the first call. The updater needs only a verified tip and fresh coins.
    pub fn append(
        &self,
        initial: [u64; 4],
        prior: Option<&VerifiedCounter>,
        seed: [u8; 32],
    ) -> Result<Vec<u8>, StepError> {
        let start = genesis(initial);
        let (prev, parent, count) = match prior {
            Some(p) if p.initial != initial => return Err(StepError::BadParent("counter genesis mismatch")),
            Some(p) => (&p.tip, Some(&p.proof), p.steps()),
            None => (&start, None, 0),
        };
        let receipts = next_slots(initial, count)?;
        let (proof, tip) = prove_sheetpan_step(&self.vk, &start, prev, &receipts, parent, seed)?;
        let payload = proof.to_bytes();
        let mut bytes = Vec::with_capacity(HEADER_BYTES + payload.len());
        bytes.extend_from_slice(MAGIC);
        for word in &tip.opening {
            bytes.extend_from_slice(&word.to_le_bytes());
        }
        bytes.extend_from_slice(&payload);
        Ok(bytes)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::execute_receipt_batch;

    const INITIAL: [u64; 4] = [19, 0x21, 0x43, u64::MAX];

    #[test]
    fn valid_receipt_ascent_with_a_gap_fails_counter_rank() {
        let start = genesis(INITIAL);
        let mut slots = next_slots(INITIAL, 0).unwrap();
        // Skip ordinal 32 and keep strict ascent, ending at 65.
        for (i, receipt) in slots.iter_mut().enumerate().skip(31) {
            receipt.nullifier = label(INITIAL, i as u64 + 2);
        }
        let chain = execute_receipt_batch(&start.params(), &start.state, &slots).unwrap();
        let last = chain.last().unwrap().tip;
        assert!(last.is_consistent());
        assert_eq!(last.state.last_nullifier, label(INITIAL, 65));
        assert!(checked_tip(INITIAL, 64, last.state.root_bytes(), last.opening).is_err());
    }

    #[test]
    fn opened_nonzero_net_is_preserved_across_a_counter_append() {
        let start = genesis(INITIAL);
        let mut slots = next_slots(INITIAL, 0).unwrap();
        slots[0].amt_in = 91;
        slots[63].amt_out = 12;
        slots[63].step_proof_tag = 42;
        let chain = execute_receipt_batch(&start.params(), &start.state, &slots).unwrap();
        let last = chain.last().unwrap().tip;
        let prior = checked_tip(INITIAL, 64, last.state.root_bytes(), last.opening).unwrap();
        assert_eq!(prior, last);
        assert_eq!(prior.state.net, 79);
        let next = execute_receipt_batch(&start.params(), &prior.state, &next_slots(INITIAL, 1).unwrap()).unwrap();
        let end = next.last().unwrap().tip;
        assert_eq!(end.state.net, 79);
        assert_eq!(
            checked_tip(INITIAL, 128, end.state.root_bytes(), end.opening).unwrap(),
            end
        );
        let mut changed = end.opening;
        changed[ABSORB_NET_NEXT] = 0;
        assert!(checked_tip(INITIAL, 128, end.state.root_bytes(), changed).is_err());
    }

    #[test]
    fn checked_counter_horizon_and_first_word() {
        let start = [u64::MAX - 1, 1, 2, 3];
        assert_eq!(endpoint(start, 1).unwrap(), [u64::MAX, 1, 2, 3]);
        assert!(next_slots(start, 1).is_err());
        assert!(endpoint(INITIAL, 0).is_err());
        assert!(endpoint(INITIAL, Counter::MAX_STEPS).is_ok());
        assert!(next_slots(INITIAL, Counter::MAX_STEPS).is_err());
        assert!(next_slots(INITIAL, u64::MAX).is_err());
    }
}
