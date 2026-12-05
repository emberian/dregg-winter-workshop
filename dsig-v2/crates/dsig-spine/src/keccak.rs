//! The Keccak-GKR ([`dsig_keccak_gkr`]) as a coprocessor.
//!
//! The segment holds `instances` (a power of two) permutations in the
//! [`dsig_keccak_gkr::stacked_boundary_words`] layout: `ROW_VARS + log2(instances)` row and
//! instance variables, then one variable selecting `Input` (0) or `Output` (1). The relation is
//! `Output = Keccak-p(Input)` for every instance, with bits `1600..2048` of every state zero.
//! The GKR ends in one claim on each half. Variants with a committed midpoint are refused: the
//! segment has no place for it.

use dsig_binfield::{BinExt, BinTranscript};
use dsig_field::rng::XofRng;
use dsig_keccak_gkr::{Boundary, GkrError, GkrProof, ROW_VARS, State, Variant, WORDS_PER_STATE};

use crate::layout::{Layout, SegId};
use crate::spine::{Claim, CoProver, CoVerifier, Bits};

const STATEMENT: &[u8] = b"dsig-spine/keccak";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct KeccakCo {
    pub variant: Variant,
    pub seg: SegId,
    pub instances: usize,
}

impl KeccakCo {
    /// Variables of the segment for `instances` permutations.
    pub fn vars(instances: usize) -> usize {
        ROW_VARS + instances.trailing_zeros() as usize + 1
    }

    fn lift_claims(&self, layout: &Layout, boundary: Vec<dsig_keccak_gkr::BoundaryClaim>) -> Result<Vec<Claim>, GkrError> {
        boundary
            .into_iter()
            .map(|c| {
                let half = match c.table {
                    Boundary::Input => BinExt::ZERO,
                    Boundary::Output => BinExt::ONE,
                    Boundary::Midpoint => return Err(GkrError::ProofShape),
                };
                let mut point = c.point;
                point.push(half);
                Ok((layout.lift(self.seg, &point), c.value))
            })
            .collect()
    }

    fn claims(&self, layout: &Layout, proof: &GkrProof, t: &mut BinTranscript) -> Result<Vec<Claim>, GkrError> {
        if !self.instances.is_power_of_two() || layout.segment(self.seg).vars != Self::vars(self.instances) {
            return Err(GkrError::InstanceCount);
        }
        let boundary = dsig_keccak_gkr::verify(self.variant, self.instances, STATEMENT, proof, t)?;
        self.lift_claims(layout, boundary)
    }
}

impl CoProver for KeccakCo {
    type Proof = GkrProof;
    type Error = GkrError;

    /// Reads the inputs from the segment's `Input` half. The claims are those the verifier
    /// derives, so an `Output` half that is not the permutation of the inputs yields a claim
    /// that is false of the table.
    fn prove(&self, table: &Bits<'_>, _rng: &mut XofRng, t: &mut BinTranscript) -> Result<(GkrProof, Vec<Claim>), GkrError> {
        if !self.instances.is_power_of_two() || table.layout.segment(self.seg).vars != Self::vars(self.instances) {
            return Err(GkrError::InstanceCount);
        }
        if self.variant == Variant::Keccak24Checkpointed {
            return Err(GkrError::ProofShape);
        }
        let words = table.segment(self.seg);
        let inputs: Vec<State> =
            (0..self.instances).map(|i| core::array::from_fn(|lane| words[i * WORDS_PER_STATE + lane])).collect();
        let (boundary, proof) = dsig_keccak_gkr::prove(self.variant, STATEMENT, &inputs, t);
        let claims = self.lift_claims(table.layout, boundary.claims)?;
        Ok((proof, claims))
    }
}

impl CoVerifier for KeccakCo {
    type Proof = GkrProof;
    type Error = GkrError;

    fn verify(&self, layout: &Layout, proof: &GkrProof, t: &mut BinTranscript) -> Result<Vec<Claim>, GkrError> {
        self.claims(layout, proof, t)
    }
}
