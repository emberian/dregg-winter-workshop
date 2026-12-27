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
        let plan = Plan::new(self, shape, w.output, matches!(mode, RvCfgMode::Hiding(_)), None)?;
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
        Plan::new(self, shape, output, matches!(mode, RvCfgMode::Hiding(_)), None)?
            .book
            .verify(proof, mode)
    }

    /// Prove an exact stdin length and public prefix, hiding the remainder.
    /// For a deterministic agent the prefix is the entire prompt.
    pub fn prove_bound(
        &self,
        witness: &[u8],
        shape: &RvCfgShape,
        profile: dsig_binfield::BinZkProfile,
        input: (&[u8], usize),
        rng: &mut XofRng,
    ) -> Result<(Vec<u8>, Vec<u8>)> {
        let w = Witness::decode(self, witness).ok_or(RvCfgError::Witness)?;
        if w.input.len() != input.1 || !w.input.starts_with(input.0) {
            return Err(RvCfgError::Witness);
        }
        let plan = Plan::new(self, shape, w.output, true, Some(input))?;
        let proof = plan.book.prove(|r| plan.fill(self, &w, r), RvCfgMode::Hiding(profile), rng)?;
        Ok((w.output.to_vec(), proof))
    }

    /// The receiver supplies both input bounds from its own statement.
    pub fn verify_bound(
        &self,
        output: &[u8],
        shape: &RvCfgShape,
        profile: dsig_binfield::BinZkProfile,
        input: (&[u8], usize),
        proof: &[u8],
    ) -> Result<()> {
        Plan::new(self, shape, output, true, Some(input))?
            .book
            .verify(proof, RvCfgMode::Hiding(profile))
    }
}
