//! The guardrail caveats the broker answers itself.
//!
//! A `Caveat::GuardrailPolicy` names a body rule by the pin of its compiled descriptor and the key
//! that must have approved the body. `Broker::prepare` answers it before any ticket, budget
//! reservation, audit `Begin` or upstream I/O; a token carrying one is denied when no verifier is
//! configured.
//!
//! [`PqGuardrailVerifier`] knows one rule, the absence of an `AKIA[A-Z0-9]{4}` access key
//! (`Dsig.Emit.NfaSlab.akiaNfa`, pin [`akia_descriptor_pin`]). It admits a body when
//!
//! 1. the body, of any length, is outside that automaton's language. The broker holds the body, so
//!    it runs the automaton on it and needs no proof of the fact;
//! 2. the [`PqGuardrailReceipt`] is an XMSS signature, under the key `policy.verifier_pk` names, of
//!    the policy id, the pin and the body's digest.
//!
//! `dsig_certs::nfa_absence` proves the same absence about a committed body its verifier does not
//! see.

use dsig_agg::sphincs::{Digest, N, V};
use dsig_agg::xmss::{self, XmssKey, XmssPublicKey, XmssSignature, XMSS_HEIGHT};
use dsig_certs::nfa_absence::{akia_pin, contains_akia};
use keygate_core::token::GuardrailPolicy;

/// Checks that a request `body` and its guardrail `receipt` satisfy `policy`.
pub trait GuardrailVerifier: Send + Sync {
    fn verify(&self, policy: &GuardrailPolicy, body: &[u8], receipt: &[u8]) -> Result<(), String>;
}

/// First bytes of a [`PqGuardrailReceipt`].
pub const RECEIPT_MAGIC: [u8; 4] = *b"KGR2";
/// Context of the 32-byte name [`xmss_pk_pin`] gives an `XmssPublicKey`.
pub const VERIFIER_PK_CONTEXT: &str = "keygate-pq-guardrail/v1 xmss-pk";
/// Context of the 32-byte message a receipt signs.
pub const RECEIPT_SIGN_CONTEXT: &str = "keygate-pq-guardrail/v2 xmss-msg";

const XMSS_PK_BYTES: usize = 2 * N + 8;
/// Size of every receipt.
pub const RECEIPT_BYTES: usize = 4 + XMSS_PK_BYTES + 4 + 4 + V * N + XMSS_HEIGHT * N;

/// The 32-byte name of an [`XmssPublicKey`] in `GuardrailPolicy::verifier_pk`.
pub fn xmss_pk_pin(pk: &XmssPublicKey) -> [u8; 32] {
    blake3::derive_key(VERIFIER_PK_CONTEXT, &pk.to_bytes())
}

/// Pin of the circuit Lean emits for `akiaNfa`, which names the rule in a policy.
pub fn akia_descriptor_pin() -> [u8; 32] {
    akia_pin()
}

/// The message a guardrail key signs to approve `body` under a policy.
pub fn receipt_signing_message(
    policy_id: &[u8; 32],
    descriptor_pin: &[u8; 32],
    body: &[u8],
) -> [u8; 32] {
    let mut input = [0u8; 96];
    input[..32].copy_from_slice(policy_id);
    input[32..64].copy_from_slice(descriptor_pin);
    input[64..].copy_from_slice(blake3::hash(body).as_bytes());
    blake3::derive_key(RECEIPT_SIGN_CONTEXT, &input)
}

/// A guardrail key's approval of one body under one policy.
#[derive(Clone, Debug)]
pub struct PqGuardrailReceipt {
    pub xmss_pk: XmssPublicKey,
    pub xmss_sig: XmssSignature,
}

impl PqGuardrailReceipt {
    /// Approve `body` under the AKIA rule with the one-time key `leaf`, which signs nothing else.
    /// `Err` if the body contains an access key.
    pub fn sign_akia(
        policy_id: &[u8; 32],
        xmss_key: &XmssKey,
        leaf: u32,
        body: &[u8],
    ) -> Result<Self, String> {
        if contains_akia(body) {
            return Err("request body contains an AKIA access key".into());
        }
        let msg = receipt_signing_message(policy_id, &akia_descriptor_pin(), body);
        Ok(PqGuardrailReceipt {
            xmss_pk: xmss_key.public_key(),
            xmss_sig: xmss_key.sign(leaf, &msg),
        })
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(RECEIPT_BYTES);
        out.extend_from_slice(&RECEIPT_MAGIC);
        out.extend_from_slice(&self.xmss_pk.to_bytes());
        out.extend_from_slice(&self.xmss_sig.leaf.to_le_bytes());
        out.extend_from_slice(&self.xmss_sig.counter.to_le_bytes());
        for digest in self.xmss_sig.wots.iter().chain(&self.xmss_sig.path) {
            out.extend_from_slice(digest);
        }
        out
    }

    /// Decode exactly [`RECEIPT_BYTES`] bytes.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, String> {
        if bytes.len() != RECEIPT_BYTES {
            return Err(format!(
                "guardrail receipt is {} bytes, expected {RECEIPT_BYTES}",
                bytes.len()
            ));
        }
        let mut rest = bytes;
        if take(&mut rest) != RECEIPT_MAGIC {
            return Err("unknown guardrail receipt version".into());
        }
        let xmss_pk = XmssPublicKey {
            pk_seed: take(&mut rest),
            root: take(&mut rest),
            tree: u64::from_be_bytes(take(&mut rest)),
        };
        let xmss_sig = XmssSignature {
            leaf: u32::from_le_bytes(take(&mut rest)),
            counter: u32::from_le_bytes(take(&mut rest)),
            wots: core::array::from_fn(|_| take::<N>(&mut rest) as Digest),
            path: core::array::from_fn(|_| take::<N>(&mut rest) as Digest),
        };
        Ok(PqGuardrailReceipt { xmss_pk, xmss_sig })
    }
}

/// The next `K` bytes of a receipt whose total length has been checked.
fn take<const K: usize>(rest: &mut &[u8]) -> [u8; K] {
    let (head, tail) = rest.split_first_chunk().expect("receipt length checked");
    *rest = tail;
    *head
}

/// The broker's default verifier: the AKIA rule and XMSS approvals.
#[derive(Clone, Copy, Debug, Default)]
pub struct PqGuardrailVerifier;

impl PqGuardrailVerifier {
    pub const fn new() -> Self {
        PqGuardrailVerifier
    }
}

impl GuardrailVerifier for PqGuardrailVerifier {
    fn verify(&self, policy: &GuardrailPolicy, body: &[u8], receipt: &[u8]) -> Result<(), String> {
        if policy.descriptor_pin != akia_descriptor_pin() {
            return Err("unsupported guardrail descriptor pin".into());
        }
        let receipt = PqGuardrailReceipt::from_bytes(receipt)?;
        if xmss_pk_pin(&receipt.xmss_pk) != policy.verifier_pk {
            return Err("guardrail receipt public key does not match policy verifier_pk".into());
        }
        let msg = receipt_signing_message(&policy.policy_id, &policy.descriptor_pin, body);
        if !xmss::verify(&receipt.xmss_pk, &msg, &receipt.xmss_sig) {
            return Err("guardrail XMSS signature does not verify for this body and policy".into());
        }
        if contains_akia(body) {
            return Err("request body contains an AKIA access key".into());
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const POLICY_ID: [u8; 32] = [0xAA; 32];

    fn policy_for(key: &XmssKey) -> GuardrailPolicy {
        GuardrailPolicy {
            policy_id: POLICY_ID,
            descriptor_pin: akia_descriptor_pin(),
            verifier_pk: xmss_pk_pin(&key.public_key()),
        }
    }

    fn refusal(policy: &GuardrailPolicy, body: &[u8], receipt: &[u8]) -> String {
        PqGuardrailVerifier::new()
            .verify(policy, body, receipt)
            .unwrap_err()
    }

    /// A model request of ordinary size is admitted, and each condition of admission is needed.
    #[test]
    fn a_body_is_admitted_exactly_under_its_policy_key_and_rule() {
        let key = XmssKey::generate(&[0x42; 32], 7);
        let policy = policy_for(&key);
        let body = [
            br#"{"model":"m","messages":[{"role":"user","content":""#.as_slice(),
            &vec![b'x'; 200_000],
            br#""}]}"#,
        ]
        .concat();
        let receipt = PqGuardrailReceipt::sign_akia(&POLICY_ID, &key, 1, &body).unwrap();
        let wire = receipt.to_bytes();
        assert_eq!(wire.len(), RECEIPT_BYTES);
        PqGuardrailVerifier::new()
            .verify(&policy, &body, &wire)
            .unwrap();

        assert!(refusal(&policy, b"another body", &wire).contains("XMSS"));
        let other_id = GuardrailPolicy {
            policy_id: [0xBB; 32],
            ..policy
        };
        assert!(refusal(&other_id, &body, &wire).contains("XMSS"));
        let other_rule = GuardrailPolicy {
            descriptor_pin: [0xCC; 32],
            ..policy
        };
        assert!(refusal(&other_rule, &body, &wire).contains("descriptor pin"));
        let other_key = policy_for(&XmssKey::generate(&[0x99; 32], 7));
        assert!(refusal(&other_key, &body, &wire).contains("verifier_pk"));

        let mut edited = receipt.clone();
        edited.xmss_sig.wots[0][0] ^= 1;
        assert!(refusal(&policy, &body, &edited.to_bytes()).contains("XMSS"));
        for len in [0, 4, RECEIPT_BYTES - 1] {
            assert!(refusal(&policy, &body, &wire[..len]).contains("bytes, expected"));
        }
        assert!(refusal(&policy, &body, &[&wire[..], &[0]].concat()).contains("bytes, expected"));
    }

    /// The broker reads the rule off the body: the policy key's approval does not stand in for it.
    #[test]
    fn a_signed_body_holding_an_access_key_is_refused() {
        let key = XmssKey::generate(&[0x42; 32], 7);
        let policy = policy_for(&key);
        let mut body = vec![b'.'; 4096];
        body.extend_from_slice(b"aws_access_key_id=AKIAIOSFODNN7EXAMPLE");
        assert!(PqGuardrailReceipt::sign_akia(&POLICY_ID, &key, 0, &body).is_err());

        let msg = receipt_signing_message(&POLICY_ID, &policy.descriptor_pin, &body);
        let receipt = PqGuardrailReceipt {
            xmss_pk: key.public_key(),
            xmss_sig: key.sign(0, &msg),
        };
        assert!(refusal(&policy, &body, &receipt.to_bytes()).contains("access key"));
    }
}
