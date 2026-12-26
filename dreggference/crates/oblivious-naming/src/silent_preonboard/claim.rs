// SPDX-License-Identifier: AGPL-3.0-or-later
//! Pre-onboarding policy opening, with the public input order and witness
//! schedule of Dreggference.ObliviousNaming.preonboardClaimCircuit.
use super::*;
use dsig_binfield::{BinZkProfile, Destination};
use dsig_field::keccak::digest50_to_words;
use dsig_realcrypto::sha256::sha256;
use dsig_slab::slab_circuit::{LoadedSlabCircuit, SlabCircuitProof, prove_slab_circuit, verify_slab_circuit};
use std::sync::OnceLock;

const CIRCUIT: &[u8] = include_bytes!("../../artifacts/preonboard_claim_v2.slbc");
const RUN: &[u8] = include_bytes!("../../artifacts/preonboard_claim_v2.slrn");
const CIRCUIT_SHA: [u8; 32] = [
    0xca, 0xb7, 0xeb, 0x8d, 0xd2, 0xfe, 0xef, 0xde, 0xb9, 0xc5, 0x6e, 0x45, 0x0b, 0x72, 0xc8, 0x20, 0x9a, 0x99, 0xc0, 0x9c,
    0xcd, 0x91, 0xd8, 0x83, 0x8a, 0xe7, 0x73, 0x45, 0x4d, 0x7d, 0x65, 0xea,
];
const RUN_SHA: [u8; 32] = [
    0x7b, 0xf6, 0x79, 0xf5, 0x8b, 0x61, 0xfb, 0x59, 0xcf, 0x45, 0xc1, 0x57, 0x8e, 0x7b, 0x4e, 0xb3, 0x75, 0x26, 0x91, 0x19,
    0x21, 0x47, 0x96, 0x04, 0x5d, 0x6b, 0x86, 0x5f, 0xb2, 0x26, 0xec, 0xf7,
];
const BAD: SilentPreOnboardError = SilentPreOnboardError::PolicyProofRejected("invalid policy opening");

fn circuit() -> Result<&'static LoadedSlabCircuit, SilentPreOnboardError> {
    static LOADED: OnceLock<Option<LoadedSlabCircuit>> = OnceLock::new();
    LOADED
        .get_or_init(|| {
            if sha256(CIRCUIT) != CIRCUIT_SHA || sha256(RUN) != RUN_SHA {
                return None;
            }
            let c = LoadedSlabCircuit::from_slbc_bytes(CIRCUIT).ok()?;
            (c.mosaic_cost_counts() == (1638, 1660, 0, 0, 0) && c.pub_io_words().iter().copied().eq(0..20)).then_some(c)
        })
        .as_ref()
        .ok_or(SilentPreOnboardError::PolicyProofRejected("pre-onboarding artifact mismatch"))
}

fn words(b: &[u8]) -> impl Iterator<Item = u64> + '_ {
    b.chunks_exact(8).map(|v| u64::from_le_bytes(v.try_into().unwrap()))
}

impl ModeEClaimRequest {
    fn public_words(&self) -> Vec<u64> {
        let mut public = digest50_to_words(&self.claim_policy_commit).to_vec();
        public.push(self.slot_tag.slot.round);
        public.extend(words(&derive_ek_r_digest(&self.ek_r)));
        public.extend(words(&self.new_principal_pin));
        public.extend(words(&self.claim_nullifier));
        public
    }

    /// What a notary must independently authorize after verifying the origin,
    /// handle, policy opening and destination. The circuit's fact word is private.
    /// Binding the context prevents substitution of an existing proof. The proof
    /// alone cannot authenticate a notary or establish control of a web account.
    pub fn authorization_digest(&self) -> [u8; 32] {
        tshake32(&[
            b"DRGPONB/AUTH/v2",
            &self.gate_key,
            &self.incarnation.to_le_bytes(),
            &self.slot_tag.encode(),
            &self.claim_policy_commit,
            &derive_ek_r_digest(&self.ek_r),
            &self.new_principal_pin,
            &self.claim_nullifier,
            &self.zk_witness.notary_fact_digest,
        ])
    }

    pub(super) fn prove_policy(&self, policy: &SilentPreOnboardPolicy) -> Result<Vec<u8>, SilentPreOnboardError> {
        let public = self.public_words();
        let len = policy.canonical_handle.len();
        let mut values = Zeroizing::new(Vec::with_capacity(46));
        values.extend_from_slice(&public);
        values.extend([policy.origin.origin_code(), len as u64]);
        values.extend(words(&policy.padded_handle_64()));
        values.extend(words(&policy.sender_salt));
        values.extend(words(&self.zk_witness.notary_fact_digest));
        for i in 0..8 {
            values.push(u64::from_le_bytes(std::array::from_fn(|j| u8::from(8 * i + j < len))));
        }
        let c = circuit()?;
        let witness = Zeroizing::new(c.run(RUN, &values).map_err(|_| BAD)?);
        let mut rng = XofRng::from_os().map_err(|e| NamingError::OsEntropyUnavailable(e.to_string()))?;
        Ok(prove_slab_circuit(
            c,
            &public,
            &witness,
            &self.authorization_digest(),
            BinZkProfile::Standard128,
            Destination::Offchain,
            &mut rng,
        )
        .map_err(|_| BAD)?
        .to_wire_bytes())
    }

    /// Verify the opening against this request. Callers must separately check the
    /// notary's authorization of the full request before approving or releasing.
    pub fn verify_policy_proof(&self) -> Result<(), SilentPreOnboardError> {
        self.validate_well_formed()?;
        let proof = SlabCircuitProof::from_wire_bytes(&self.zk_witness.proof_bytes).map_err(|_| BAD)?;
        verify_slab_circuit(
            circuit()?,
            &self.public_words(),
            &self.authorization_digest(),
            BinZkProfile::Standard128,
            Destination::Offchain,
            &proof,
        )
        .map_err(|_| BAD)
    }
}
