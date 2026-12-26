// SPDX-License-Identifier: AGPL-3.0-or-later
//! Pre-onboarding policy opening, with the public input order and witness
//! schedule of Dreggference.ObliviousNaming.preonboardClaimCircuit.
use super::*;
use dsig_binfield::{BinZkProfile, Destination};
use dsig_field::keccak::digest50_to_words;
use dsig_realcrypto::sha256::sha256;
use dsig_slab::slab_circuit::{prove_slab_circuit, verify_slab_circuit, LoadedSlabCircuit, SlabCircuitProof};
use std::sync::OnceLock;

const CIRCUIT: &[u8] = include_bytes!("../../artifacts/preonboard_claim_v2.slbc");
const RUN: &[u8] = include_bytes!("../../artifacts/preonboard_claim_v2.slrn");
const CIRCUIT_SHA: [u8; 32] = [
    0xc6, 0x9b, 0xf7, 0xb7, 0xd5, 0x15, 0x2a, 0xd2, 0x6c, 0x68, 0x7e, 0x4e, 0x46, 0x36, 0xa5, 0x9a, 0xf8,
    0x03, 0xb6, 0xf2, 0x8e, 0x09, 0xe7, 0x93, 0x53, 0x4d, 0xdd, 0x8a, 0xe9, 0x8d, 0xc7, 0xe7,
];
const RUN_SHA: [u8; 32] = [
    0xb0, 0x5f, 0x59, 0x2f, 0x23, 0xf9, 0x77, 0xda, 0xc4, 0x3a, 0x0d, 0xe7, 0x53, 0xd7, 0x5e, 0x07, 0x78,
    0xbc, 0x92, 0x2d, 0x00, 0x30, 0xec, 0x04, 0x05, 0x04, 0x14, 0x09, 0xc5, 0x25, 0xff, 0xb9,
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
            (c.mosaic_cost_counts() == (2295, 2311, 0, 0, 0) && c.pub_io_words().iter().copied().eq(0..27))
                .then_some(c)
        })
        .as_ref()
        .ok_or(SilentPreOnboardError::PolicyProofRejected(
            "pre-onboarding artifact mismatch",
        ))
}

fn words(b: &[u8]) -> impl Iterator<Item = u64> + '_ {
    b.chunks_exact(8)
        .map(|v| u64::from_le_bytes(v.try_into().unwrap()))
}

impl ModeEClaimRequest {
    fn public_words(&self) -> Vec<u64> {
        let mut public = digest50_to_words(&self.claim_policy_commit).to_vec();
        public.extend(words(&self.tag_digest32()));
        public.extend(words(&derive_ek_r_digest(&self.ek_r)));
        public.extend(words(&self.new_principal_pin));
        public.extend(words(&self.claim_nullifier));
        public.extend(words(&self.zk_witness.notary_fact_digest));
        public
    }

    /// Public proof context and stable delivery identity. Neither a fresh proof
    /// nor a new signature on the identical statement changes it.
    pub fn authorization_digest(&self) -> [u8; 32] {
        tshake32(&[
            b"DRGPONB/AUTH/v2",
            &self.tag_digest32(),
            &self.claim_policy_commit,
            &derive_ek_r_digest(&self.ek_r),
            &self.new_principal_pin,
            &self.claim_nullifier,
            &self.zk_witness.notary_fact_digest,
        ])
    }

    pub(super) fn prove_policy(
        &self,
        policy: &SilentPreOnboardPolicy,
    ) -> Result<Vec<u8>, SilentPreOnboardError> {
        let public = self.public_words();
        let len = policy.canonical_handle.len();
        let mut values = Zeroizing::new(Vec::with_capacity(52));
        values.extend_from_slice(&public);
        values.extend(words(&policy.origin.origin_host_digest()));
        values.push(len as u64);
        values.extend(words(&policy.padded_handle_64()));
        values.extend(words(&policy.sender_salt));
        for i in 0..8 {
            values.push(u64::from_le_bytes(std::array::from_fn(|j| {
                u8::from(8 * i + j < len)
            })));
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
