// SPDX-License-Identifier: AGPL-3.0-or-later
use super::plan::Plan;
use super::*;
use dsig_field::rng::XofRng;

impl RvCfgVerifyingKey {
    /// Prove `witness.bin` from this key. For a private witness use
    /// [`RvCfgMode::Hiding`] and a fixed public shape. Use fresh OS randomness for
    /// each proof. The returned output is public and must match the statement.
    pub fn prove(
        &self,
        witness: &[u8],
        shape: &RvCfgShape,
        mode: RvCfgMode,
        rng: &mut XofRng,
    ) -> Result<(Vec<u8>, Vec<u8>)> {
        let w = Witness::decode(self, witness).ok_or(RvCfgError::Witness)?;
        let plan = Plan::new(self, shape, w.output, matches!(mode, RvCfgMode::Hiding(_)))?;
        let proof = plan.book.prove(|r| plan.fill(self, &w, r), mode, rng)?;
        Ok((w.output.to_vec(), proof))
    }

    /// Verify with independently chosen capacities, profile and expected output.
    pub fn verify(
        &self,
        output: &[u8],
        shape: &RvCfgShape,
        mode: RvCfgMode,
        proof: &[u8],
    ) -> Result<()> {
        Plan::new(self, shape, output, matches!(mode, RvCfgMode::Hiding(_)))?
            .book
            .verify(proof, mode)
    }
}
