//! Binary-tower `Keccak-f[1600]` GKR + 1-bit-per-bit `TurboSHAKE256` `BinPcs` batch proving over
//! traced post-quantum hash-signature verifications.
//!
//! Each `sphincs` signature verification performs [`VERIFY_PERMUTATIONS`] = 515 `Keccak-f[1600]`
//! permutations (`257,500` permutations for 500 signatures, padded to `262,144 = 2^18`).
//!
//! **Exact relation scope**: [`prove_sphincs_keccak_batch`] commits the packed 1-bit-per-bit
//! `Input || Output` states of all `B` permutations into one 50-byte `TurboSHAKE256` Merkle tree
//! (`boundary_root`) and proves the 24-round `Keccak-f[1600]` batch at 128-bit QROM (`t = 2^64`)
//! via `dsig-keccak-gkr` + `BinPcs`. [`verify_sphincs_keccak_batch`] is **purely succinct** (`~5 ms`):
//! it takes `(expected_anchor, expected_vk, env)` with **zero signature sidecars and zero witness
//! recomputation**, verifying the `BoundEnvelope`, the GKR reduction, and the `BinPcs` opening
//! against `env.claim.boundary_root` (discharging the Keccak coprocessor relation; full sidecar-free
//! WOTS+C/FORS tree chaining additionally requires a `PiopIr` address-wiring proof).

use dsig_binfield::pcs::BinCommitment;
use dsig_binfield::{BinPcsParams, BinTarget, BinTranscript};
use dsig_field::keccak::{Digest, State};
use dsig_field::par;
use dsig_keccak_gkr::{
    BatchCommitProof, Variant, prove_committed, stacked_boundary_words, verify_committed,
};

use crate::envelope::{BoundEnvelope, EnvelopeClaim, EnvelopeError, sphincs_batch_vk, verify_envelope};
use crate::sphincs::{self, Message, PublicKey, Signature, VERIFY_PERMUTATIONS};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BatchError {
    Empty,
    InvalidSignature(usize),
    GkrPcs,
    Envelope(EnvelopeError),
}

/// Trace and verify `entries` against `signatures`, returning the padded power-of-two `Keccak-f[1600]`
/// input states (`>= 4` instances).
pub fn trace_sphincs_batch(
    entries: &[(PublicKey, Message)],
    signatures: &[Signature],
) -> Result<Vec<State>, BatchError> {
    if entries.is_empty() || entries.len() != signatures.len() {
        return Err(BatchError::Empty);
    }
    let per_sig: Vec<Result<Vec<State>, usize>> = par::map_range(entries.len(), 4, |i| {
        let mut trace = Vec::with_capacity(VERIFY_PERMUTATIONS);
        if sphincs::verify_traced(&entries[i].0, &entries[i].1, &signatures[i], &mut trace) {
            debug_assert_eq!(trace.len(), VERIFY_PERMUTATIONS);
            Ok(trace)
        } else {
            Err(i)
        }
    });
    let mut all_inputs = Vec::with_capacity((entries.len() * VERIFY_PERMUTATIONS).next_power_of_two().max(4));
    for item in per_sig {
        match item {
            Ok(states) => all_inputs.extend(states),
            Err(idx) => return Err(BatchError::InvalidSignature(idx)),
        }
    }
    let padded_len = all_inputs.len().next_power_of_two().max(4);
    all_inputs.resize(padded_len, [0u64; 25]);
    Ok(all_inputs)
}

/// Prove a batch of `(PublicKey, Message)` `sphincs` signatures at the mandatory 128-bit QROM
/// (`t = 2^64`) target under `anchor`, returning a `BoundEnvelope` whose `SphincsBatch` claim names
/// the committed `Input || Output` `boundary_root` and whose `proof_bytes` carry the succinct
/// Binary-Tower `Keccak-GKR` + `BinPcs` proof.
pub fn prove_sphincs_keccak_batch(
    anchor: Digest,
    entries: Vec<(PublicKey, Message)>,
    signatures: &[Signature],
) -> Result<(BoundEnvelope, BatchCommitProof), BatchError> {
    let inputs = trace_sphincs_batch(&entries, signatures)?;
    let count = inputs.len();
    let log_b = count.trailing_zeros() as usize;
    let outputs: Vec<State> = par::map_range(count, 64, |i| {
        let mut s = inputs[i];
        dsig_field::keccak::keccak_f(&mut s);
        s
    });
    let stacked = stacked_boundary_words(&inputs, &outputs);
    let pcs_params = BinPcsParams::qrom_128(11 + log_b + 1).map_err(|_| BatchError::GkrPcs)?;
    let (comm, _) = dsig_binfield::pcs::commit(&pcs_params, &stacked);

    let vk_digest = sphincs_batch_vk();
    let claim = EnvelopeClaim::SphincsBatch { boundary_root: comm.root, entries };
    let mut env = BoundEnvelope { anchor, vk_digest, claim, proof_bytes: Vec::new() };
    let binding = env.binding_digest();

    let mut t = BinTranscript::new(b"dsig-v2/sphincs-keccak-batch/v1");
    t.absorb_digest(b"envelope-binding", &binding);
    let (_, batch_proof) =
        prove_committed(Variant::Keccak24, &inputs, BinTarget::Qrom128, &mut t).map_err(|_| BatchError::GkrPcs)?;
    debug_assert_eq!(batch_proof.commitment.root, comm.root);
    env.proof_bytes = batch_proof.to_bytes();
    Ok((env, batch_proof))
}

/// Purely succinct verifier: takes ONLY `(expected_anchor, expected_vk, env)` (no signatures, no
/// witness re-execution), enforces 128-bit QROM parameters, and verifies the Binary-Tower
/// `Keccak-GKR` + `BinPcs` proof against `env.claim.boundary_root`.
pub fn verify_sphincs_keccak_batch(
    expected_anchor: &Digest,
    expected_vk: &Digest,
    env: &BoundEnvelope,
) -> Result<(), BatchError> {
    verify_envelope(expected_anchor, expected_vk, env, |binding, claim, proof_bytes| {
        let EnvelopeClaim::SphincsBatch { boundary_root, entries } = claim else {
            return false;
        };
        let count = (entries.len() * VERIFY_PERMUTATIONS).next_power_of_two().max(4);
        let Some(bp) = BatchCommitProof::from_bytes(proof_bytes) else {
            return false;
        };
        let expected_comm = BinCommitment { root: *boundary_root };
        let mut t = BinTranscript::new(b"dsig-v2/sphincs-keccak-batch/v1");
        t.absorb_digest(b"envelope-binding", binding);
        verify_committed(Variant::Keccak24, count, &expected_comm, &bp, &mut t).is_ok()
    })
    .map_err(BatchError::Envelope)
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_binfield::poly::{eq_table, mle_eval_bits};
    use dsig_field::keccak::hash_leaf;

    /// Reference test-only cross-checker: independently reconstructs the full `Input || Output`
    /// bit-table from `signatures`, verifies `comm.root == boundary_root`, and checks multilinear
    /// evaluation consistency at a challenge point.
    fn debug_check_witness_reference(env: &BoundEnvelope, signatures: &[Signature]) {
        let EnvelopeClaim::SphincsBatch { boundary_root, entries } = &env.claim else {
            panic!("expected SphincsBatch");
        };
        let inputs = trace_sphincs_batch(entries, signatures).unwrap();
        let count = inputs.len();
        let log_b = count.trailing_zeros() as usize;
        let outputs: Vec<State> = par::map_range(count, 64, |i| {
            let mut s = inputs[i];
            dsig_field::keccak::keccak_f(&mut s);
            s
        });
        let stacked = stacked_boundary_words(&inputs, &outputs);
        let params = BinPcsParams::qrom_128(11 + log_b + 1).unwrap();
        let (expected_comm, _) = dsig_binfield::pcs::commit(&params, &stacked);
        assert_eq!(expected_comm.root, *boundary_root);

        let mut tc = BinTranscript::new(b"dsig-v2/endpoint-spot");
        tc.absorb_digest(b"root", boundary_root);
        let pt = tc.challenge_exts(12 + log_b);
        let got = mle_eval_bits(&stacked, &pt);
        let eq = eq_table(&pt);
        let mut direct = dsig_binfield::BinExt::ZERO;
        for (wi, &word) in stacked.iter().enumerate() {
            let mut w = word;
            while w != 0 {
                let b = w.trailing_zeros() as usize;
                direct ^= eq[64 * wi + b];
                w &= w - 1;
            }
        }
        assert_eq!(got, direct);
    }

    #[test]
    fn sphincs_batch_proves_succinctly_and_rejects_forgeries() {
        let seed = [42u8; 32];
        let pk = sphincs::key_gen(&seed);
        let mut raw_entries = Vec::new();
        for i in 0..2usize {
            let mut msg = [0u8; 32];
            msg[0] = i as u8 + 1;
            raw_entries.push((pk, msg));
        }
        raw_entries.sort_unstable();
        let sigs: Vec<Signature> = raw_entries.iter().map(|(_, m)| sphincs::sign(&seed, m)).collect();
        let anchor = hash_leaf(b"batch-test-anchor");
        let vk = sphincs_batch_vk();

        let (env, bp) = prove_sphincs_keccak_batch(anchor, raw_entries, &sigs).unwrap();
        if let EnvelopeClaim::SphincsBatch { boundary_root, entries } = &env.claim {
            let count = (entries.len() * VERIFY_PERMUTATIONS).next_power_of_two().max(4);
            let mut t = BinTranscript::new(b"dsig-v2/sphincs-keccak-batch/v1");
            t.absorb_digest(b"envelope-binding", &env.binding_digest());
            verify_committed(Variant::Keccak24, count, &BinCommitment { root: *boundary_root }, &bp, &mut t)
                .expect("direct verify_committed");
            assert_eq!(BatchCommitProof::from_bytes(&env.proof_bytes).as_ref(), Some(&bp));
        }
        // Succinct verification takes ZERO signature sidecars!
        verify_sphincs_keccak_batch(&anchor, &vk, &env).unwrap();
        debug_check_witness_reference(&env, &sigs);

        // Wrong anchor rejected.
        let mut bad_anchor = anchor;
        bad_anchor[0] ^= 1;
        assert_eq!(
            verify_sphincs_keccak_batch(&bad_anchor, &vk, &env),
            Err(BatchError::Envelope(EnvelopeError::AnchorMismatch))
        );

        // Forged boundary_root rejected.
        let mut forged_root_env = env.clone();
        if let EnvelopeClaim::SphincsBatch { ref mut boundary_root, .. } = forged_root_env.claim {
            boundary_root[0] ^= 1;
        }
        assert_eq!(
            verify_sphincs_keccak_batch(&anchor, &vk, &forged_root_env),
            Err(BatchError::Envelope(EnvelopeError::ProofRejected))
        );

        // Corrupted proof byte rejected.
        let mut bad_env = env;
        bad_env.proof_bytes[60] ^= 1;
        assert!(verify_sphincs_keccak_batch(&anchor, &vk, &bad_env).is_err());
    }
}
