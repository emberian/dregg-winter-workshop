// SPDX-License-Identifier: AGPL-3.0-or-later
//! The operator's `ML-DSA-44` receipt key: the post-quantum half of every stream-receipt signature
//! ([`dreggference_wire::pq_receipt`]).
//!
//! An operator has one receipt key, derived from the secret *seed* of its `Ed448` node identity (the
//! worker's `--key-file`) with `SHAKE256("dreggference/mldsa44-seed/v1" || seed)`, as
//! `dark-pouw-worker` derives it; `REGISTER_OPERATOR_NODE_ID` pins its `SHA-256`. A node without an
//! `Ed448` identity derives it the same way from its `Ed25519` seed. A quantum adversary recovers an
//! `Ed448` / `Ed25519` secret *scalar* from the public key, not the seed it was hashed from, so it
//! cannot derive the `ML-DSA-44` key.

use dregg_id::ed448::Ed448SigningKey;
use dregg_id::slash::FraudStatement;
use dreggference_wire::mldsa44::{derive_mldsa44_seed, MLDSA44_PK_LEN, WORKER_MLDSA44_SEED_DOMAIN};
use dreggference_wire::pq_receipt::{
    fraud_stmt_digest, fraud_stmt_digest_in, MldsaJobKind, PqAttestation,
};
use dreggference_wire::receipt::{sha256, DeploymentDomain};
use dsig_mldsa::{ml_dsa_keygen_from_seed, ml_dsa_sign_deterministic, MlDsaLevel, MlDsaSigningKey};

pub struct ReceiptPqKey {
    pk: [u8; MLDSA44_PK_LEN],
    sk: MlDsaSigningKey,
}

impl ReceiptPqKey {
    /// `ML-DSA.KeyGen_internal(xi)`.
    pub fn from_xi(xi: &[u8; 32]) -> Self {
        let (pk, sk) = ml_dsa_keygen_from_seed(MlDsaLevel::MlDsa44, xi);
        Self {
            pk: pk.try_into().expect("ML-DSA-44 public key is 1312 B"),
            sk,
        }
    }

    /// The key derived from a classical secret seed (`57 B` `Ed448` or `32 B` `Ed25519`).
    pub fn from_classical_seed(seed: &[u8]) -> Self {
        Self::from_xi(&derive_mldsa44_seed(WORKER_MLDSA44_SEED_DOMAIN, seed))
    }

    /// The key a `dark-pouw-worker` with this `Ed448` identity signs receipts under.
    pub fn from_ed448(sk: &Ed448SigningKey) -> Self {
        Self::from_classical_seed(sk.as_seed())
    }

    /// The key of an operator whose L1 receipts carry this `Ed25519` key.
    pub fn from_ed25519(sk: &ed25519_dalek::SigningKey) -> Self {
        Self::from_classical_seed(&sk.to_bytes())
    }

    pub fn pk(&self) -> &[u8; MLDSA44_PK_LEN] {
        &self.pk
    }

    /// `SHA-256(pk)`, pinned in the operator's `OperatorNodeIdentity`.
    pub fn pk_hash(&self) -> [u8; 32] {
        sha256(&[&self.pk])
    }

    /// Sign an arbitrary short-context protocol statement with this operator's `ML-DSA-44` key.
    /// Callers must use a domain-separated context and a canonical message encoding; this key must
    /// never sign uninterpreted attacker-controlled bytes.
    pub fn sign_message(&self, msg: &[u8], ctx: &[u8]) -> Option<[u8; dreggference_wire::mldsa44::MLDSA44_SIG_LEN]> {
        ml_dsa_sign_deterministic(&self.sk, msg, ctx)
            .map(|sig| sig.try_into().expect("ML-DSA-44 signature is 2420 B"))
    }

    /// Sign the attestation `"DRGCHN/SATTS/v1" || receipt_digest`.
    pub fn attest(&self, receipt_digest: &[u8; 32]) -> PqAttestation {
        self.attest_kind(MldsaJobKind::StreamReceipt, receipt_digest)
    }

    /// Sign a deployment-bound receipt attestation.
    pub fn attest_in(&self, deployment: &DeploymentDomain, receipt_digest: &[u8; 32]) -> PqAttestation {
        self.attest_kind_in(MldsaJobKind::StreamReceipt, deployment, receipt_digest)
    }

    /// Sign the attestation `"DRGCHN/FSTMT/v1" || fraud_stmt_digest(stmt)` of one of the
    /// operator's own fraud statements. `OPEN_ED448_FRAUD_SLASH` only accuses an operator of a
    /// statement carrying this signature, so a statement's holder needs it next to the `Ed448`
    /// signature to ever slash on it. Sign it only for a statement the `Ed448` key signed under
    /// the same anti-equivocation discipline.
    pub fn attest_fraud_statement(&self, stmt: &FraudStatement) -> PqAttestation {
        self.attest_kind(MldsaJobKind::FraudStatement, &fraud_stmt_digest(sha256, &stmt.to_bytes()))
    }

    pub fn attest_fraud_statement_in(
        &self,
        deployment: &DeploymentDomain,
        stmt: &FraudStatement,
    ) -> PqAttestation {
        self.attest_kind_in(
            MldsaJobKind::FraudStatement,
            deployment,
            &fraud_stmt_digest_in(sha256, deployment, &stmt.to_bytes()),
        )
    }

    /// Approve a `DRGPOOL5` ledger effect (a retained ticket or its release) in `deployment`:
    /// `"DRGCHN/LEDGR/v2" || program || genesis || digest`.
    pub fn attest_ledger_in(&self, deployment: &DeploymentDomain, digest: &[u8; 32]) -> PqAttestation {
        self.attest_kind_in(MldsaJobKind::Ledger, deployment, digest)
    }

    /// Sign the receipt of one native-float matrix product
    /// ([`dreggference_wire::hop_slash::HopReceipt`]) in `deployment`.
    pub fn attest_layer_in(
        &self,
        deployment: &DeploymentDomain,
        receipt: &dreggference_wire::hop_slash::HopReceipt,
    ) -> PqAttestation {
        self.attest_kind_in(MldsaJobKind::LayerReceipt, deployment, &receipt.digest_in(sha256, deployment))
    }

    fn attest_kind(&self, kind: MldsaJobKind, digest: &[u8; 32]) -> PqAttestation {
        let sig = ml_dsa_sign_deterministic(&self.sk, &kind.attest_message(digest), kind.ctx())
            .expect("short ML-DSA-44 context");
        PqAttestation {
            pk: self.pk,
            signature: sig.try_into().expect("ML-DSA-44 signature is 2420 B"),
        }
    }

    fn attest_kind_in(
        &self,
        kind: MldsaJobKind,
        deployment: &DeploymentDomain,
        digest: &[u8; 32],
    ) -> PqAttestation {
        let sig = ml_dsa_sign_deterministic(
            &self.sk,
            &kind.attest_message_in(deployment, digest),
            kind.ctx(),
        )
        .expect("short ML-DSA-44 context");
        PqAttestation {
            pk: self.pk,
            signature: sig.try_into().expect("ML-DSA-44 signature is 2420 B"),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn worker_key_matches_the_shared_derivation_vector_and_verifies() {
        // `derive` line of `dark-pouw/qa/mldsa44-kat.txt`: Ed448 seed 00..38.
        let seed: [u8; 57] = core::array::from_fn(|i| i as u8);
        let key = ReceiptPqKey::from_ed448(&Ed448SigningKey::from_seed(seed));
        let mut x = dsig_mldsa::keccak::Shake256::new();
        x.absorb(key.pk());
        x.finalize(0x1f);
        let mut h = [0u8; 32];
        x.squeeze(&mut h);
        let hex: String = h.iter().map(|b| format!("{b:02x}")).collect();
        assert_eq!(hex, "02190984d83012d700e4711e9d59bcccb504c886639b77d4abbe66774275e2c7");
        let att = key.attest(&[7; 32]);
        assert!(att.verify(&[7; 32]));
        assert!(!att.verify(&[8; 32]));
        assert_eq!(att.pk_hash(sha256), key.pk_hash());

        // A fraud-statement attestation verifies for its statement only, and the two kinds of
        // attestation never verify as each other.
        let stmt = FraudStatement {
            kind: dregg_id::slash::FraudKind::CorruptStreamColumn,
            epoch: 3,
            session_id: [1; 32],
            round_or_step: 9,
            accused_operator: dregg_id::node::OperatorId([2; 32]),
            payload_digest: [7; 32],
        };
        let d = fraud_stmt_digest(sha256, &stmt.to_bytes());
        let fatt = key.attest_fraud_statement(&stmt);
        assert!(fatt.verify_fraud_statement(&d));
        assert!(!fatt.verify(&d));
        assert!(!key.attest(&d).verify_fraud_statement(&d));
        let other = FraudStatement { payload_digest: [8; 32], ..stmt };
        assert!(!fatt.verify_fraud_statement(&fraud_stmt_digest(sha256, &other.to_bytes())));
    }

    #[test]
    fn host_receipt_pq_key_roundtrips_v1_and_v2_through_program_mldsa_cursor() {
        use dreggference_wire::mldsa44::{Mldsa44Cursor, MLDSA44_ROWS};

        let key = ReceiptPqKey::from_ed448(&Ed448SigningKey::from_seed([0x42; 57]));
        let domain_a = DeploymentDomain::new([0xA1; 32], [0xA2; 32]);
        let domain_b = DeploymentDomain::new([0xA1; 32], [0xB2; 32]);
        let wrong_program = DeploymentDomain::new([0xC1; 32], [0xA2; 32]);

        let run_program_cursor =
            |att: &PqAttestation, kind: MldsaJobKind, deployment: Option<&DeploymentDomain>, digest: &[u8; 32]| {
                let begun = match deployment {
                    Some(dom) => {
                        let msg = kind.attest_message_in(dom, digest);
                        Mldsa44Cursor::begin(&att.pk, &msg, kind.ctx(), &att.signature)
                    }
                    None => {
                        let msg = kind.attest_message(digest);
                        Mldsa44Cursor::begin(&att.pk, &msg, kind.ctx(), &att.signature)
                    }
                };
                let Some(mut cur) = begun else {
                    return false;
                };
                cur.step_rows(&att.pk, &att.signature, MLDSA44_ROWS);
                cur.finish_in_place(&att.signature)
            };

        // 1. StreamReceipt v1 & v2 envelopes + wrong-deployment / v1-vs-v2 rejection.
        let r_digest_v1 = [0x31; 32];
        let r_digest_v2 = [0x32; 32];
        let r_att_v1 = key.attest(&r_digest_v1);
        let r_att_v2 = key.attest_in(&domain_a, &r_digest_v2);
        assert!(run_program_cursor(&r_att_v1, MldsaJobKind::StreamReceipt, None, &r_digest_v1));
        assert!(!run_program_cursor(&r_att_v1, MldsaJobKind::StreamReceipt, Some(&domain_a), &r_digest_v1));
        assert!(run_program_cursor(&r_att_v2, MldsaJobKind::StreamReceipt, Some(&domain_a), &r_digest_v2));
        assert!(!run_program_cursor(&r_att_v2, MldsaJobKind::StreamReceipt, None, &r_digest_v2));
        assert!(!run_program_cursor(&r_att_v2, MldsaJobKind::StreamReceipt, Some(&domain_b), &r_digest_v2));
        assert!(!run_program_cursor(&r_att_v2, MldsaJobKind::StreamReceipt, Some(&wrong_program), &r_digest_v2));

        // 2. FraudStatement v1 & v2 envelopes + wrong-deployment / v1-vs-v2 rejection.
        let stmt = FraudStatement {
            kind: dregg_id::slash::FraudKind::CorruptStreamColumn,
            epoch: 5,
            session_id: [0x15; 32],
            round_or_step: 12,
            accused_operator: dregg_id::node::OperatorId([0x25; 32]),
            payload_digest: [0x35; 32],
        };
        let f_digest_v1 = fraud_stmt_digest(sha256, &stmt.to_bytes());
        let f_digest_v2 = fraud_stmt_digest_in(sha256, &domain_a, &stmt.to_bytes());
        let f_att_v1 = key.attest_fraud_statement(&stmt);
        let f_att_v2 = key.attest_fraud_statement_in(&domain_a, &stmt);
        assert!(run_program_cursor(&f_att_v1, MldsaJobKind::FraudStatement, None, &f_digest_v1));
        assert!(!run_program_cursor(&f_att_v1, MldsaJobKind::FraudStatement, Some(&domain_a), &f_digest_v1));
        assert!(run_program_cursor(&f_att_v2, MldsaJobKind::FraudStatement, Some(&domain_a), &f_digest_v2));
        assert!(!run_program_cursor(&f_att_v2, MldsaJobKind::FraudStatement, None, &f_digest_v2));
        assert!(!run_program_cursor(&f_att_v2, MldsaJobKind::FraudStatement, Some(&domain_b), &f_digest_v2));
        assert!(!run_program_cursor(&f_att_v2, MldsaJobKind::FraudStatement, Some(&wrong_program), &f_digest_v2));
    }
}
