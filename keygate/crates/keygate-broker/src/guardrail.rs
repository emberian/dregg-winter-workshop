//! Post-quantum guardrail receipt verification at broker admission.
//!
//! Every `Caveat::GuardrailPolicy` carried by a presented token is a caveat
//! the broker discharges for one call inside `Broker::prepare`, before ticket creation, budget reservation,
//! `AuditEvent::Begin`, or any upstream network I/O. If a token carries one or
//! more `GuardrailPolicy` caveats and no verifier is configured, admission
//! fails closed with `Code::Denied`.
//!
//! [`PqGuardrailVerifier`] enforces the pinned `AKIA` secret-absence NFA
//! circuit (`dsig_certs::nfa_absence`) paired with a post-quantum XMSS receipt
//! signature (`dsig_agg::xmss`):
//!
//! 1. Checks `policy.descriptor_pin` against [`akia_descriptor_pin()`] (the
//!    Lean-emitted canonical dCBOR pin for `NfaAbsenceCircuit::akia()`).
//! 2. Rejects bodies exceeding [`AKIA_MAX_BODY_BYTES`] (`128` bytes, the circuit
//!    row capacity) so no trailing bytes go unchecked.
//! 3. Decodes [`PqGuardrailReceipt`] strictly (magic `KGR1`, canonical `Fp61`
//!    limbs, exact XMSS key/signature sizes, valid `ZkPiopProof`, zero trailing
//!    bytes).
//! 4. Checks `xmss_pk_pin(&receipt.xmss_pk) == policy.verifier_pk`.
//! 5. Verifies the XMSS signature over `BLAKE3-derive(policy_id || descriptor_pin
//!    || BLAKE3(body) || commitment)` under `receipt.xmss_pk`.
//! 6. Recomputes `commit_akia_bytes(body, &receipt.salt)` and requires equality
//!    with `receipt.commitment`, binding the exact outbound request body to the
//!    zero-knowledge proof.
//! 7. Runs `verify_akia_absent(&receipt.commitment, &receipt.proof)` to verify
//!    `¬ akiaNfa.Lang(body)` under the HVZK WHIR PIOP.

use dsig_agg::sphincs::{Digest, N, V};
use dsig_agg::xmss::{self, XmssKey, XmssPublicKey, XmssSignature, XMSS_HEIGHT};
use dsig_certs::nfa_absence::{
    commit_akia_bytes, prove_akia_absent, verify_akia_absent, NfaAbsenceCircuit, WordCommitment,
    WordSalt,
};
use dsig_field::rng::XofRng;
use dsig_field::Fp;
use dsig_piop::ZkPiopProof;
use keygate_core::token::GuardrailPolicy;
use std::sync::OnceLock;

/// Verifies that a request `body` is accompanied by a valid guardrail `receipt`
/// satisfying `policy`.
pub trait GuardrailVerifier: Send + Sync {
    fn verify(&self, policy: &GuardrailPolicy, body: &[u8], receipt: &[u8]) -> Result<(), String>;
}

/// Wire magic prefix for [`PqGuardrailReceipt`].
pub const RECEIPT_MAGIC: [u8; 4] = *b"KGR1";
/// Domain separation context for binding an `XmssPublicKey` (40 bytes) to the
/// 32-byte `GuardrailPolicy::verifier_pk` token field.
pub const VERIFIER_PK_CONTEXT: &str = "keygate-pq-guardrail/v1 xmss-pk";
/// Domain separation context for the 32-byte XMSS signing digest.
pub const RECEIPT_SIGN_CONTEXT: &str = "keygate-pq-guardrail/v1 xmss-msg";
/// Maximum request body size checked by the single-window AKIA NFA circuit.
pub const AKIA_MAX_BODY_BYTES: usize = 128;
/// Upper bound on decoded binary receipt size.
pub const MAX_RECEIPT_BYTES: usize = 512 << 10;

const XMSS_PK_BYTES: usize = 2 * N + 8;
const XMSS_SIG_BYTES: usize = 4 + 4 + V * N + XMSS_HEIGHT * N;
const WORD_LIMBS_BYTES: usize = 4 * 8;
const RECEIPT_HEADER_BYTES: usize =
    4 + XMSS_PK_BYTES + XMSS_SIG_BYTES + WORD_LIMBS_BYTES + WORD_LIMBS_BYTES + 4;

/// Canonical 32-byte fingerprint of an [`XmssPublicKey`] stored in
/// `GuardrailPolicy::verifier_pk`.
pub fn xmss_pk_pin(pk: &XmssPublicKey) -> [u8; 32] {
    blake3::derive_key(VERIFIER_PK_CONTEXT, &pk.to_bytes())
}

/// Pinned canonical dCBOR digest of the Lean-emitted AKIA NFA-absence circuit.
pub fn akia_descriptor_pin() -> [u8; 32] {
    static PIN: OnceLock<[u8; 32]> = OnceLock::new();
    *PIN.get_or_init(|| *NfaAbsenceCircuit::akia().descriptor().pin())
}

/// Domain-separated 32-byte message signed by the guardrail XMSS key.
pub fn receipt_signing_message(
    policy_id: &[u8; 32],
    descriptor_pin: &[u8; 32],
    body_blake3: &[u8; 32],
    commitment: &WordCommitment,
) -> [u8; 32] {
    let mut input = [0u8; 32 + 32 + 32 + WORD_LIMBS_BYTES];
    input[0..32].copy_from_slice(policy_id);
    input[32..64].copy_from_slice(descriptor_pin);
    input[64..96].copy_from_slice(body_blake3);
    for (i, limb) in commitment.iter().enumerate() {
        input[96 + i * 8..96 + (i + 1) * 8].copy_from_slice(&limb.to_bytes());
    }
    blake3::derive_key(RECEIPT_SIGN_CONTEXT, &input)
}

/// A signed post-quantum NFA-absence guardrail receipt.
#[derive(Clone, Debug)]
pub struct PqGuardrailReceipt {
    pub xmss_pk: XmssPublicKey,
    pub xmss_sig: XmssSignature,
    pub salt: WordSalt,
    pub commitment: WordCommitment,
    pub proof: ZkPiopProof,
}

impl PqGuardrailReceipt {
    /// Prove `¬ akiaNfa.Lang(body)` under `salt` and sign the bound receipt
    /// with XMSS one-time key `leaf`. Returns `Err` if `body` matches the AKIA
    /// secret pattern or exceeds [`AKIA_MAX_BODY_BYTES`].
    pub fn prove_and_sign_akia(
        policy_id: &[u8; 32],
        xmss_key: &XmssKey,
        leaf: u32,
        body: &[u8],
        salt: WordSalt,
        rng: &mut XofRng,
    ) -> Result<Self, String> {
        if body.len() > AKIA_MAX_BODY_BYTES {
            return Err(format!(
                "body length {} exceeds AKIA circuit capacity ({AKIA_MAX_BODY_BYTES} bytes)",
                body.len()
            ));
        }
        let (commitment, proof) = prove_akia_absent(body, &salt, rng).ok_or_else(|| {
            "request body matched the forbidden AKIA credential pattern".to_owned()
        })?;
        let descriptor_pin = akia_descriptor_pin();
        let body_blake3 = *blake3::hash(body).as_bytes();
        let msg = receipt_signing_message(policy_id, &descriptor_pin, &body_blake3, &commitment);
        let xmss_sig = xmss_key.sign(leaf, &msg);
        Ok(PqGuardrailReceipt {
            xmss_pk: xmss_key.public_key(),
            xmss_sig,
            salt,
            commitment,
            proof,
        })
    }

    /// Encode this receipt into its canonical binary wire representation.
    pub fn to_bytes(&self) -> Vec<u8> {
        let proof_bytes = self.proof.to_bytes();
        let mut out = Vec::with_capacity(RECEIPT_HEADER_BYTES + proof_bytes.len());
        out.extend_from_slice(&RECEIPT_MAGIC);
        out.extend_from_slice(&self.xmss_pk.to_bytes());
        out.extend_from_slice(&self.xmss_sig.leaf.to_le_bytes());
        out.extend_from_slice(&self.xmss_sig.counter.to_le_bytes());
        for w in &self.xmss_sig.wots {
            out.extend_from_slice(w);
        }
        for p in &self.xmss_sig.path {
            out.extend_from_slice(p);
        }
        for limb in &self.salt {
            out.extend_from_slice(&limb.to_bytes());
        }
        for limb in &self.commitment {
            out.extend_from_slice(&limb.to_bytes());
        }
        out.extend_from_slice(&(proof_bytes.len() as u32).to_le_bytes());
        out.extend_from_slice(&proof_bytes);
        out
    }

    /// Strictly decode a canonical binary receipt, rejecting malformed lengths,
    /// non-canonical field elements, invalid proofs, and trailing bytes.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, String> {
        if bytes.len() > MAX_RECEIPT_BYTES {
            return Err(format!(
                "guardrail receipt exceeds {MAX_RECEIPT_BYTES}-byte limit"
            ));
        }
        if bytes.len() < RECEIPT_HEADER_BYTES {
            return Err("guardrail receipt is truncated".into());
        }
        let mut cur = bytes;
        fn take<'a>(cur: &mut &'a [u8], n: usize) -> Result<&'a [u8], String> {
            if cur.len() < n {
                return Err("guardrail receipt is truncated".into());
            }
            let (head, tail) = cur.split_at(n);
            *cur = tail;
            Ok(head)
        }

        if take(&mut cur, 4)? != RECEIPT_MAGIC {
            return Err("unknown guardrail receipt version".into());
        }
        let pk_seed: Digest = take(&mut cur, N)?.try_into().expect("N");
        let root: Digest = take(&mut cur, N)?.try_into().expect("N");
        let tree = u64::from_be_bytes(take(&mut cur, 8)?.try_into().expect("8"));
        let xmss_pk = XmssPublicKey {
            pk_seed,
            root,
            tree,
        };

        let leaf = u32::from_le_bytes(take(&mut cur, 4)?.try_into().expect("4"));
        let counter = u32::from_le_bytes(take(&mut cur, 4)?.try_into().expect("4"));
        let mut wots = [[0u8; N]; V];
        for slot in &mut wots {
            slot.copy_from_slice(take(&mut cur, N)?);
        }
        let mut path = [[0u8; N]; XMSS_HEIGHT];
        for slot in &mut path {
            slot.copy_from_slice(take(&mut cur, N)?);
        }
        let xmss_sig = XmssSignature {
            leaf,
            counter,
            wots,
            path,
        };

        let read_word = |cur: &mut &[u8], what: &str| -> Result<[Fp; 4], String> {
            let mut out = [Fp::ZERO; 4];
            for slot in &mut out {
                let raw: [u8; 8] = take(cur, 8)?.try_into().expect("8");
                *slot = Fp::from_bytes(&raw)
                    .ok_or_else(|| format!("non-canonical Fp limb in guardrail {what}"))?;
            }
            Ok(out)
        };
        let salt = read_word(&mut cur, "salt")?;
        let commitment = read_word(&mut cur, "commitment")?;

        let proof_len = u32::from_le_bytes(take(&mut cur, 4)?.try_into().expect("4")) as usize;
        if cur.len() != proof_len {
            return Err("guardrail receipt proof length mismatch or trailing bytes".into());
        }
        let proof = ZkPiopProof::from_bytes(cur)
            .map_err(|e| format!("malformed guardrail ZK proof: {e:?}"))?;

        Ok(PqGuardrailReceipt {
            xmss_pk,
            xmss_sig,
            salt,
            commitment,
            proof,
        })
    }
}

/// Default post-quantum guardrail verifier enforcing the pinned Lean-emitted
/// `AKIA` NFA-absence circuit (`dsig-certs`) and `leanSPHINCS` XMSS receipt
/// signatures (`dsig-agg`).
#[derive(Clone, Copy, Debug, Default)]
pub struct PqGuardrailVerifier;

impl PqGuardrailVerifier {
    pub const fn new() -> Self {
        PqGuardrailVerifier
    }

    /// Pre-load and pin-check the embedded AKIA descriptor so the first
    /// admitted request does not pay one-time dCBOR decoding latency.
    pub fn warm(&self) {
        let _ = akia_descriptor_pin();
        let _ = commit_akia_bytes(b"", &[Fp::ZERO; 4]);
    }
}

impl GuardrailVerifier for PqGuardrailVerifier {
    fn verify(&self, policy: &GuardrailPolicy, body: &[u8], receipt: &[u8]) -> Result<(), String> {
        let expected_pin = akia_descriptor_pin();
        if blake3::Hash::from(policy.descriptor_pin) != blake3::Hash::from(expected_pin) {
            return Err("unsupported guardrail descriptor pin".into());
        }
        if body.len() > AKIA_MAX_BODY_BYTES {
            return Err(format!(
                "request body length {} exceeds AKIA guardrail circuit capacity ({AKIA_MAX_BODY_BYTES} bytes)",
                body.len()
            ));
        }

        let parsed = PqGuardrailReceipt::from_bytes(receipt)?;

        if blake3::Hash::from(xmss_pk_pin(&parsed.xmss_pk))
            != blake3::Hash::from(policy.verifier_pk)
        {
            return Err("guardrail receipt public key does not match policy verifier_pk".into());
        }

        let body_blake3 = *blake3::hash(body).as_bytes();
        let msg = receipt_signing_message(
            &policy.policy_id,
            &policy.descriptor_pin,
            &body_blake3,
            &parsed.commitment,
        );
        if !xmss::verify(&parsed.xmss_pk, &msg, &parsed.xmss_sig) {
            return Err("guardrail XMSS signature verification failed".into());
        }

        let expected_commitment = commit_akia_bytes(body, &parsed.salt);
        if expected_commitment != parsed.commitment {
            return Err("guardrail commitment does not bind request body".into());
        }

        verify_akia_absent(&parsed.commitment, &parsed.proof)
            .map_err(|e| format!("guardrail HVZK NFA-absence proof failed: {e:?}"))?;

        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn test_salt(seed: [u8; 32]) -> WordSalt {
        let mut rng = XofRng::from_seed(seed);
        core::array::from_fn(|_| rng.fp())
    }

    /// #tooth: `PqGuardrailVerifier` accepts an honest XMSS-signed bound AKIA
    /// absence receipt, and rejects every forgery class: leaked AWS access key
    /// (`AKIAIOSFODNN7EXAMPLE`), wrong body, wrong policy id, wrong descriptor
    /// pin, wrong verifier pk, tampered XMSS signature, tampered commitment,
    /// tampered WHIR proof, oversized body, and trailing garbage.
    #[test]
    fn tooth_pq_guardrail_verifier_accepts_clean_and_rejects_all_forgeries() {
        let verifier = PqGuardrailVerifier::new();
        verifier.warm();

        let key = XmssKey::generate(&[0x42; 32], 7);
        let policy_id = [0xAA; 32];
        let policy = GuardrailPolicy {
            policy_id,
            descriptor_pin: akia_descriptor_pin(),
            verifier_pk: xmss_pk_pin(&key.public_key()),
        };

        let clean_body = br#"{"prompt":"deploy us-east-1 ok"}"#;
        let leaked_body = b"aws_access_key_id=AKIAIOSFODNN7EXAMPLE";
        let salt = test_salt([0x19; 32]);
        let mut rng = XofRng::from_seed([0x27; 32]);

        // Proving a leaked body must fail at proof synthesis.
        assert!(
            PqGuardrailReceipt::prove_and_sign_akia(
                &policy_id,
                &key,
                0,
                leaked_body,
                salt,
                &mut rng
            )
            .is_err(),
            "leaked AKIA body must have no honest absence proof"
        );

        let receipt = PqGuardrailReceipt::prove_and_sign_akia(
            &policy_id, &key, 1, clean_body, salt, &mut rng,
        )
        .expect("clean body proves");
        let wire = receipt.to_bytes();
        eprintln!("pq guardrail receipt wire bytes = {}", wire.len());
        verifier
            .verify(&policy, clean_body, &wire)
            .expect("honest receipt verifies");

        // 1. Replaying clean receipt against leaked body fails.
        assert!(verifier.verify(&policy, leaked_body, &wire).is_err());

        // 2. Replaying clean receipt against another clean body fails (body_blake3 + commitment).
        assert!(verifier
            .verify(&policy, b"other clean body", &wire)
            .is_err());

        // 3. Forging a leaked-body XMSS signature paired with clean proof fails commitment check.
        let mut forged_leak_sig = receipt.clone();
        let leak_msg = receipt_signing_message(
            &policy_id,
            &policy.descriptor_pin,
            blake3::hash(leaked_body).as_bytes(),
            &forged_leak_sig.commitment,
        );
        forged_leak_sig.xmss_sig = key.sign(2, &leak_msg);
        let err = verifier
            .verify(&policy, leaked_body, &forged_leak_sig.to_bytes())
            .unwrap_err();
        assert!(err.contains("commitment does not bind"), "{err}");

        // 4. Forging a leaked-body commitment + XMSS signature paired with an empty-word proof
        //    fails the HVZK WHIR verifier.
        let leak_commit = commit_akia_bytes(leaked_body, &salt);
        let circuit = NfaAbsenceCircuit::akia();
        let empty_trace = circuit.trace(&[]).unwrap();
        let forged_whir = circuit.prove_against(&empty_trace, &salt, &leak_commit, &mut rng);
        let leak_msg2 = receipt_signing_message(
            &policy_id,
            &policy.descriptor_pin,
            blake3::hash(leaked_body).as_bytes(),
            &leak_commit,
        );
        let forged_leak_receipt = PqGuardrailReceipt {
            xmss_pk: key.public_key(),
            xmss_sig: key.sign(3, &leak_msg2),
            salt,
            commitment: leak_commit,
            proof: forged_whir,
        };
        let err = verifier
            .verify(&policy, leaked_body, &forged_leak_receipt.to_bytes())
            .unwrap_err();
        assert!(err.contains("HVZK NFA-absence proof failed"), "{err}");

        // 5. Wrong policy_id fails XMSS verification.
        let wrong_policy = GuardrailPolicy {
            policy_id: [0xBB; 32],
            ..policy
        };
        assert!(verifier
            .verify(&wrong_policy, clean_body, &wire)
            .unwrap_err()
            .contains("XMSS"));

        // 6. Wrong descriptor_pin fails closed immediately.
        let wrong_pin = GuardrailPolicy {
            descriptor_pin: [0xCC; 32],
            ..policy
        };
        assert!(verifier
            .verify(&wrong_pin, clean_body, &wire)
            .unwrap_err()
            .contains("descriptor pin"));

        // 7. Wrong verifier_pk fails key-pin check.
        let other_key = XmssKey::generate(&[0x99; 32], 7);
        let wrong_pk = GuardrailPolicy {
            verifier_pk: xmss_pk_pin(&other_key.public_key()),
            ..policy
        };
        assert!(verifier
            .verify(&wrong_pk, clean_body, &wire)
            .unwrap_err()
            .contains("verifier_pk"));

        // 8. Tampered XMSS signature fails.
        let mut bad_sig = receipt.clone();
        bad_sig.xmss_sig.wots[0][0] ^= 1;
        assert!(verifier
            .verify(&policy, clean_body, &bad_sig.to_bytes())
            .unwrap_err()
            .contains("XMSS"));

        // 9. Tampered WHIR proof bytes fail.
        let mut bad_proof_wire = wire.clone();
        let last = bad_proof_wire.len() - 1;
        bad_proof_wire[last] ^= 0x01;
        assert!(verifier
            .verify(&policy, clean_body, &bad_proof_wire)
            .is_err());

        // 10. Trailing bytes or oversized body (> 128 bytes) fail cleanly without panicking.
        let mut trailing = wire.clone();
        trailing.push(0);
        assert!(verifier.verify(&policy, clean_body, &trailing).is_err());
        let too_long = vec![b'a'; AKIA_MAX_BODY_BYTES + 1];
        assert!(verifier
            .verify(&policy, &too_long, &wire)
            .unwrap_err()
            .contains("capacity"));
    }

    /// Release-mode verification latency benchmark (`cargo test --release -- --ignored --nocapture`).
    #[test]
    #[ignore = "benchmark"]
    fn bench_pq_guardrail_verify_latency() {
        let verifier = PqGuardrailVerifier::new();
        verifier.warm();

        let key = XmssKey::generate(&[0x55; 32], 1);
        let policy_id = [0x12; 32];
        let policy = GuardrailPolicy {
            policy_id,
            descriptor_pin: akia_descriptor_pin(),
            verifier_pk: xmss_pk_pin(&key.public_key()),
        };
        let body = br#"{"model":"test","messages":[{"role":"user","content":"hello world"}]}"#;
        let salt = test_salt([0x31; 32]);
        let mut rng = XofRng::from_seed([0x32; 32]);

        let t_prove = std::time::Instant::now();
        let receipt =
            PqGuardrailReceipt::prove_and_sign_akia(&policy_id, &key, 0, body, salt, &mut rng)
                .unwrap();
        let prove_ms = t_prove.elapsed().as_secs_f64() * 1000.0;
        let wire = receipt.to_bytes();

        let runs = 25;
        let mut samples = Vec::with_capacity(runs);
        for _ in 0..runs {
            let start = std::time::Instant::now();
            verifier.verify(&policy, body, &wire).unwrap();
            samples.push(start.elapsed().as_secs_f64() * 1000.0);
        }
        samples.sort_by(|a, b| a.total_cmp(b));
        let min = samples[0];
        let median = samples[runs / 2];
        let max = samples[runs - 1];
        println!(
            "pq_guardrail_verify: receipt_bytes={} prove_ms={prove_ms:.2} verify_ms(min={min:.2}, median={median:.2}, max={max:.2})",
            wire.len()
        );
        assert!(
            median < 30.0,
            "expected median verification < 30 ms, got {median:.2} ms"
        );
    }
}
