// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Unified `#![no_std]` zero-alloc fraud statements, SBPFv3-callable Ed448 fraud and
//! equivocation verifiers, and `alloc`-backed `FraudProofEnvelope` codecs.

#[cfg(feature = "alloc")]
use alloc::vec::Vec;

use crate::ed448::{
    Ed448Signature, Ed448SigningKey, Ed448VerifyCursor, Ed448VerifyingKey, ED448_VERIFY_CURSOR_LEN,
};
#[cfg(feature = "alloc")]
use crate::ed448::{PUBLIC_KEY_LEN, SIGNATURE_LEN};
use crate::error::IdError;
use crate::node::OperatorId;

/// RFC 8032 Ed448 signing context for all `FraudStatement` signatures.
pub const SIGN_CONTEXT: &[u8] = b"DRGSLSH1";
/// RFC 8032 Ed448 signing context for deployment-bound fraud statements.
pub const DEPLOYMENT_SIGN_CONTEXT: &[u8] = b"DRGSLSH2";
pub const DEPLOYMENT_STATEMENT_MESSAGE_LEN: usize = 64 + FraudStatement::WIRE_LEN;

/// Verifier-pinned settlement program and cluster genesis of a fraud statement.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StatementDeployment {
    pub program_id: [u8; 32],
    pub cluster_genesis: [u8; 32],
}

impl StatementDeployment {
    pub const fn new(program_id: [u8; 32], cluster_genesis: [u8; 32]) -> Self {
        Self { program_id, cluster_genesis }
    }
}

/// `program_id || cluster_genesis || canonical_DRGSLSH1_statement`, signed under `DRGSLSH2`.
pub fn fraud_statement_message_in(
    deployment: &StatementDeployment,
    stmt: &FraudStatement,
) -> [u8; DEPLOYMENT_STATEMENT_MESSAGE_LEN] {
    let mut out = [0u8; DEPLOYMENT_STATEMENT_MESSAGE_LEN];
    out[..32].copy_from_slice(&deployment.program_id);
    out[32..64].copy_from_slice(&deployment.cluster_genesis);
    out[64..].copy_from_slice(&stmt.to_bytes());
    out
}

/// Maximum accepted `aux_evidence` byte length in `FraudProofEnvelope::from_bytes` (`16 MiB`).
#[cfg(feature = "alloc")]
pub const MAX_AUX_EVIDENCE_LEN: usize = 16 * 1024 * 1024;

/// Slashable fault classification shared across all protocol lanes.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum FraudKind {
    OffCodewordShare = 1,
    Equivocation = 2,
    ForgedKingRoot = 3,
    FalseAccusation = 4,
    CorruptDropletStrip = 5,
    CorruptStreamColumn = 6,
    CorruptQuorumShard = 7,
}

impl FraudKind {
    #[inline]
    pub const fn from_u8(v: u8) -> Result<Self, IdError> {
        match v {
            1 => Ok(Self::OffCodewordShare),
            2 => Ok(Self::Equivocation),
            3 => Ok(Self::ForgedKingRoot),
            4 => Ok(Self::FalseAccusation),
            5 => Ok(Self::CorruptDropletStrip),
            6 => Ok(Self::CorruptStreamColumn),
            7 => Ok(Self::CorruptQuorumShard),
            _ => Err(IdError::InvalidFraudKind),
        }
    }

    /// Whether two conflicting signed statements of this kind for one
    /// `(kind, epoch, session_id, round_or_step, accused_operator)` slot form a self-proving
    /// equivocation fault.
    ///
    /// Request-response / per-reply commitment kinds (`CorruptDropletStrip`, `CorruptQuorumShard`)
    /// and per-receipt accusation kinds (`FalseAccusation`) are excluded so stateless or
    /// multi-query RPC signers can never be tricked into self-proving equivocation; only
    /// slot-unique protocol kinds (`Equivocation`, `OffCodewordShare`, `ForgedKingRoot`,
    /// `CorruptStreamColumn`) are eligible.
    #[inline]
    pub const fn allows_equivocation(self) -> bool {
        matches!(
            self,
            Self::Equivocation
                | Self::OffCodewordShare
                | Self::ForgedKingRoot
                | Self::CorruptStreamColumn
        )
    }
}

/// Canonical fixed-size fraud statement signed under context [`SIGN_CONTEXT`] (`b"DRGSLSH1"`).
///
/// Canonical wire encoding (`WIRE_LEN = 121` bytes):
/// `magic (8 B) || kind (1 B) || epoch (8 B LE) || session_id (32 B) || round_or_step (8 B LE) || accused_operator (32 B) || payload_digest (32 B)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FraudStatement {
    pub kind: FraudKind,
    pub epoch: u64,
    pub session_id: [u8; 32],
    pub round_or_step: u64,
    pub accused_operator: OperatorId,
    pub payload_digest: [u8; 32],
}

impl FraudStatement {
    /// Magic header (`b"DRGSLSH1"`).
    pub const MAGIC: [u8; 8] = *b"DRGSLSH1";
    /// Exact canonical wire length in bytes (`8 + 1 + 8 + 32 + 8 + 32 + 32 = 121`).
    pub const WIRE_LEN: usize = 8 + 1 + 8 + 32 + 8 + 32 + 32;

    /// Serialize into fixed 121-byte zero-alloc canonical form.
    pub fn to_bytes(&self) -> [u8; Self::WIRE_LEN] {
        let mut out = [0u8; Self::WIRE_LEN];
        let mut o = 0usize;
        out[o..o + 8].copy_from_slice(&Self::MAGIC);
        o += 8;
        out[o] = self.kind as u8;
        o += 1;
        out[o..o + 8].copy_from_slice(&self.epoch.to_le_bytes());
        o += 8;
        out[o..o + 32].copy_from_slice(&self.session_id);
        o += 32;
        out[o..o + 8].copy_from_slice(&self.round_or_step.to_le_bytes());
        o += 8;
        out[o..o + 32].copy_from_slice(&self.accused_operator.0);
        o += 32;
        out[o..o + 32].copy_from_slice(&self.payload_digest);
        out
    }

    /// Deserialize from fixed 121-byte canonical form.
    pub fn from_bytes(bytes: &[u8; Self::WIRE_LEN]) -> Result<Self, IdError> {
        let mut o = 0usize;
        if bytes[o..o + 8] != Self::MAGIC {
            return Err(IdError::InvalidMagic);
        }
        o += 8;
        let kind = FraudKind::from_u8(bytes[o])?;
        o += 1;
        let epoch = u64::from_le_bytes([
            bytes[o],
            bytes[o + 1],
            bytes[o + 2],
            bytes[o + 3],
            bytes[o + 4],
            bytes[o + 5],
            bytes[o + 6],
            bytes[o + 7],
        ]);
        o += 8;
        let mut session_id = [0u8; 32];
        session_id.copy_from_slice(&bytes[o..o + 32]);
        o += 32;
        let round_or_step = u64::from_le_bytes([
            bytes[o],
            bytes[o + 1],
            bytes[o + 2],
            bytes[o + 3],
            bytes[o + 4],
            bytes[o + 5],
            bytes[o + 6],
            bytes[o + 7],
        ]);
        o += 8;
        let mut op = [0u8; 32];
        op.copy_from_slice(&bytes[o..o + 32]);
        o += 32;
        let mut payload_digest = [0u8; 32];
        payload_digest.copy_from_slice(&bytes[o..o + 32]);

        Ok(Self {
            kind,
            epoch,
            session_id,
            round_or_step,
            accused_operator: OperatorId(op),
            payload_digest,
        })
    }

    /// Sign this canonical fraud statement under [`SIGN_CONTEXT`] (`b"DRGSLSH1"`).
    pub fn sign(&self, signing_key: &Ed448SigningKey) -> Ed448Signature {
        let encoded = self.to_bytes();
        match signing_key.sign_ctx(SIGN_CONTEXT, &encoded) {
            Ok(sig) => sig,
            Err(_) => unreachable!(),
        }
    }

    /// Sign under `DRGSLSH2` over the verifier-pinned deployment and canonical statement.
    pub fn sign_in(
        &self,
        deployment: &StatementDeployment,
        signing_key: &Ed448SigningKey,
    ) -> Ed448Signature {
        let message = fraud_statement_message_in(deployment, self);
        match signing_key.sign_ctx(DEPLOYMENT_SIGN_CONTEXT, &message) {
            Ok(sig) => sig,
            Err(_) => unreachable!(),
        }
    }
}

/// Zero-alloc, SBPFv3-callable strict Ed448 verification of a single [`FraudStatement`].
#[cfg_attr(target_os = "solana", inline(never))]
pub fn verify_signed_statement(
    pk: &Ed448VerifyingKey,
    stmt: &FraudStatement,
    sig: &Ed448Signature,
) -> Result<(), IdError> {
    let encoded = stmt.to_bytes();
    pk.verify_ctx_strict(SIGN_CONTEXT, &encoded, sig)
}

/// Strict Ed448 verification of a deployment-bound statement.
#[cfg_attr(target_os = "solana", inline(never))]
pub fn verify_signed_statement_in(
    pk: &Ed448VerifyingKey,
    deployment: &StatementDeployment,
    stmt: &FraudStatement,
    sig: &Ed448Signature,
) -> Result<(), IdError> {
    let message = fraud_statement_message_in(deployment, stmt);
    pk.verify_ctx_strict(DEPLOYMENT_SIGN_CONTEXT, &message, sig)
}

/// Structural equivocation check (no signatures): `stmt_a` and `stmt_b` must carry an
/// equivocation-eligible [`FraudKind`] ([`FraudKind::allows_equivocation`]), agree on
/// `(kind, epoch, session_id, round_or_step, accused_operator)`, and differ on `payload_digest`.
pub fn check_equivocation_pair(
    stmt_a: &FraudStatement,
    stmt_b: &FraudStatement,
) -> Result<(), IdError> {
    if !stmt_a.kind.allows_equivocation() {
        return Err(IdError::InvalidFraudKind);
    }
    if stmt_a.kind != stmt_b.kind
        || stmt_a.epoch != stmt_b.epoch
        || stmt_a.session_id != stmt_b.session_id
        || stmt_a.round_or_step != stmt_b.round_or_step
        || stmt_a.accused_operator != stmt_b.accused_operator
    {
        return Err(IdError::EquivocationContextMismatch);
    }
    if stmt_a.payload_digest == stmt_b.payload_digest {
        return Err(IdError::EquivocationSameDigest);
    }
    Ok(())
}

/// Begin a resumable strict verification of `sig` over `stmt` under [`SIGN_CONTEXT`], for
/// runtimes that must split the Ed448 check across several calls (see [`Ed448VerifyCursor`]).
/// Completing the cursor with `Accepted` is equivalent to [`verify_signed_statement`] succeeding.
#[cfg_attr(target_os = "solana", inline(never))]
pub fn begin_statement_cursor<'a>(
    st: &'a mut [u8; ED448_VERIFY_CURSOR_LEN],
    pk: &Ed448VerifyingKey,
    stmt: &FraudStatement,
    sig: &Ed448Signature,
) -> Result<Ed448VerifyCursor<'a>, IdError> {
    let encoded = stmt.to_bytes();
    Ed448VerifyCursor::begin(st, pk, SIGN_CONTEXT, &encoded, sig)
}

/// Re-attach to an [`Ed448VerifyCursor`] begun via [`begin_statement_cursor`], asserting that the
/// cursor's `(context, msg)` binding tag matches `stmt` under [`SIGN_CONTEXT`].
#[cfg_attr(target_os = "solana", inline(never))]
pub fn resume_statement_cursor<'a>(
    st: &'a mut [u8; ED448_VERIFY_CURSOR_LEN],
    stmt: &FraudStatement,
) -> Result<Ed448VerifyCursor<'a>, IdError> {
    let encoded = stmt.to_bytes();
    Ed448VerifyCursor::resume_bound(st, SIGN_CONTEXT, &encoded)
}

/// Begin a resumable verification of a deployment-bound statement.
#[cfg_attr(target_os = "solana", inline(never))]
pub fn begin_statement_cursor_in<'a>(
    st: &'a mut [u8; ED448_VERIFY_CURSOR_LEN],
    pk: &Ed448VerifyingKey,
    deployment: &StatementDeployment,
    stmt: &FraudStatement,
    sig: &Ed448Signature,
) -> Result<Ed448VerifyCursor<'a>, IdError> {
    let message = fraud_statement_message_in(deployment, stmt);
    Ed448VerifyCursor::begin(st, pk, DEPLOYMENT_SIGN_CONTEXT, &message, sig)
}

/// Re-attach to a cursor and prove its deployment and statement binding.
#[cfg_attr(target_os = "solana", inline(never))]
pub fn resume_statement_cursor_in<'a>(
    st: &'a mut [u8; ED448_VERIFY_CURSOR_LEN],
    deployment: &StatementDeployment,
    stmt: &FraudStatement,
) -> Result<Ed448VerifyCursor<'a>, IdError> {
    let message = fraud_statement_message_in(deployment, stmt);
    Ed448VerifyCursor::resume_bound(st, DEPLOYMENT_SIGN_CONTEXT, &message)
}

/// Zero-alloc, SBPFv3-callable strict Ed448 verification of an equivocation pair bound to
/// `OperatorId::derive(pk, pq_root) == stmt_a.accused_operator`.
///
/// Verifies that `(pk, pq_root)` derives `stmt_a.accused_operator`, `stmt_a` and `stmt_b` match on
/// `(kind, epoch, session_id, round_or_step, accused_operator)` while differing on `payload_digest`,
/// and both statements carry strictly valid Ed448 signatures from `pk`.
#[cfg_attr(target_os = "solana", inline(never))]
pub fn verify_equivocation(
    pk: &Ed448VerifyingKey,
    pq_root: &[u8; 32],
    stmt_a: &FraudStatement,
    sig_a: &Ed448Signature,
    stmt_b: &FraudStatement,
    sig_b: &Ed448Signature,
) -> Result<(), IdError> {
    if OperatorId::derive(pk, pq_root) != stmt_a.accused_operator {
        return Err(IdError::OperatorIdMismatch);
    }
    check_equivocation_pair(stmt_a, stmt_b)?;
    verify_signed_statement(pk, stmt_a, sig_a)?;
    verify_signed_statement(pk, stmt_b, sig_b)?;
    Ok(())
}

/// Verify two conflicting statements under one verifier-pinned deployment.
#[cfg_attr(target_os = "solana", inline(never))]
pub fn verify_equivocation_in(
    pk: &Ed448VerifyingKey,
    pq_root: &[u8; 32],
    deployment: &StatementDeployment,
    stmt_a: &FraudStatement,
    sig_a: &Ed448Signature,
    stmt_b: &FraudStatement,
    sig_b: &Ed448Signature,
) -> Result<(), IdError> {
    if OperatorId::derive(pk, pq_root) != stmt_a.accused_operator {
        return Err(IdError::OperatorIdMismatch);
    }
    check_equivocation_pair(stmt_a, stmt_b)?;
    verify_signed_statement_in(pk, deployment, stmt_a, sig_a)?;
    verify_signed_statement_in(pk, deployment, stmt_b, sig_b)?;
    Ok(())
}

/// Post-quantum attestation of a canonical [`FraudStatement`]. Implemented by the wire crate's
/// `ML-DSA-44` attestation without coupling this identity crate to a particular PQ implementation.
pub trait FraudStatementPqAttestation {
    fn verify_fraud_statement(&self, stmt: &FraudStatement) -> bool;
}

/// Post-quantum attestation verified in a particular deployment.
pub trait DeploymentFraudStatementPqAttestation {
    fn verify_fraud_statement_in(
        &self,
        deployment: &StatementDeployment,
        stmt: &FraudStatement,
    ) -> bool;
}

/// Zero-alloc conjunctive verification of `OperatorId::derive(pk, pq_root)`, the strict Ed448
/// signature, and the statement's post-quantum attestation. A classical signature alone is not
/// sufficient evidence for an accused-signed statement.
#[cfg_attr(target_os = "solana", inline(never))]
pub fn verify_accused_signed_statement(
    pk: &Ed448VerifyingKey,
    pq_root: &[u8; 32],
    stmt: &FraudStatement,
    sig: &Ed448Signature,
    pq: &impl FraudStatementPqAttestation,
) -> Result<(), IdError> {
    if OperatorId::derive(pk, pq_root) != stmt.accused_operator {
        return Err(IdError::OperatorIdMismatch);
    }
    verify_signed_statement(pk, stmt, sig)?;
    if pq.verify_fraud_statement(stmt) {
        Ok(())
    } else {
        Err(IdError::InvalidSignature)
    }
}

/// Conjunctive Ed448 + post-quantum verification in a verifier-pinned deployment.
#[cfg_attr(target_os = "solana", inline(never))]
pub fn verify_accused_signed_statement_in(
    pk: &Ed448VerifyingKey,
    pq_root: &[u8; 32],
    deployment: &StatementDeployment,
    stmt: &FraudStatement,
    sig: &Ed448Signature,
    pq: &impl DeploymentFraudStatementPqAttestation,
) -> Result<(), IdError> {
    if OperatorId::derive(pk, pq_root) != stmt.accused_operator {
        return Err(IdError::OperatorIdMismatch);
    }
    verify_signed_statement_in(pk, deployment, stmt, sig)?;
    if pq.verify_fraud_statement_in(deployment, stmt) {
        Ok(())
    } else {
        Err(IdError::InvalidSignature)
    }
}

/// Self-contained variable-length fraud proof envelope for off-chain relaying and on-chain submission.
#[cfg(feature = "alloc")]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FraudProofEnvelope {
    pub accused_pk: Ed448VerifyingKey,
    pub pq_root: [u8; 32],
    pub stmt_a: FraudStatement,
    pub sig_a: Ed448Signature,
    pub equivocation_b: Option<(FraudStatement, Ed448Signature)>,
    pub aux_evidence: Vec<u8>,
}

#[cfg(feature = "alloc")]
impl FraudProofEnvelope {
    /// Wire magic header (`b"DRGENV01"`).
    pub const MAGIC: [u8; 8] = *b"DRGENV01";

    /// Verify `OperatorId` binding and strict Ed448 signature(s) (enforcing conflicting
    /// double-statement verification whenever `equivocation_b` is present or `kind == Equivocation`).
    pub fn verify(&self) -> Result<(), IdError> {
        let derived = OperatorId::derive(&self.accused_pk, &self.pq_root);
        if derived != self.stmt_a.accused_operator {
            return Err(IdError::OperatorIdMismatch);
        }
        match &self.equivocation_b {
            Some((stmt_b, sig_b)) => verify_equivocation(
                &self.accused_pk,
                &self.pq_root,
                &self.stmt_a,
                &self.sig_a,
                stmt_b,
                sig_b,
            ),
            None => {
                if self.stmt_a.kind == FraudKind::Equivocation {
                    return Err(IdError::EquivocationContextMismatch);
                }
                verify_signed_statement(&self.accused_pk, &self.stmt_a, &self.sig_a)
            }
        }
    }

    /// Verify this envelope's Ed448 signatures in a verifier-pinned deployment.
    pub fn verify_in(&self, deployment: &StatementDeployment) -> Result<(), IdError> {
        let derived = OperatorId::derive(&self.accused_pk, &self.pq_root);
        if derived != self.stmt_a.accused_operator {
            return Err(IdError::OperatorIdMismatch);
        }
        match &self.equivocation_b {
            Some((stmt_b, sig_b)) => verify_equivocation_in(
                &self.accused_pk,
                &self.pq_root,
                deployment,
                &self.stmt_a,
                &self.sig_a,
                stmt_b,
                sig_b,
            ),
            None => {
                if self.stmt_a.kind == FraudKind::Equivocation {
                    return Err(IdError::EquivocationContextMismatch);
                }
                verify_signed_statement_in(&self.accused_pk, deployment, &self.stmt_a, &self.sig_a)
            }
        }
    }

    /// Encode into canonical wire bytes.
    pub fn to_bytes(&self) -> Vec<u8> {
        let has_b = self.equivocation_b.is_some();
        let extra_b = if has_b {
            FraudStatement::WIRE_LEN + SIGNATURE_LEN
        } else {
            0
        };
        let cap = 8
            + PUBLIC_KEY_LEN
            + 32
            + FraudStatement::WIRE_LEN
            + SIGNATURE_LEN
            + 1
            + extra_b
            + 4
            + self.aux_evidence.len();
        let mut out = Vec::with_capacity(cap);
        out.extend_from_slice(&Self::MAGIC);
        out.extend_from_slice(&self.accused_pk.0);
        out.extend_from_slice(&self.pq_root);
        out.extend_from_slice(&self.stmt_a.to_bytes());
        out.extend_from_slice(&self.sig_a.0);
        if let Some((stmt_b, sig_b)) = &self.equivocation_b {
            out.push(1u8);
            out.extend_from_slice(&stmt_b.to_bytes());
            out.extend_from_slice(&sig_b.0);
        } else {
            out.push(0u8);
        }
        out.extend_from_slice(&(self.aux_evidence.len() as u32).to_le_bytes());
        out.extend_from_slice(&self.aux_evidence);
        out
    }

    /// Decode from canonical wire bytes, rejecting trailing garbage, invalid flags,
    /// non-canonical/small-order public keys, and oversized auxiliary payloads.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, IdError> {
        let min_fixed = 8 + PUBLIC_KEY_LEN + 32 + FraudStatement::WIRE_LEN + SIGNATURE_LEN + 1 + 4;
        if bytes.len() < min_fixed {
            return Err(IdError::InvalidLength);
        }
        let mut o = 0usize;
        if bytes[o..o + 8] != Self::MAGIC {
            return Err(IdError::InvalidMagic);
        }
        o += 8;

        let mut pk_raw = [0u8; PUBLIC_KEY_LEN];
        pk_raw.copy_from_slice(&bytes[o..o + PUBLIC_KEY_LEN]);
        let accused_pk = Ed448VerifyingKey::from_bytes(pk_raw)?;
        o += PUBLIC_KEY_LEN;

        let mut pq_root = [0u8; 32];
        pq_root.copy_from_slice(&bytes[o..o + 32]);
        o += 32;

        let mut stmt_a_raw = [0u8; FraudStatement::WIRE_LEN];
        stmt_a_raw.copy_from_slice(&bytes[o..o + FraudStatement::WIRE_LEN]);
        let stmt_a = FraudStatement::from_bytes(&stmt_a_raw)?;
        o += FraudStatement::WIRE_LEN;

        let mut sig_a_raw = [0u8; SIGNATURE_LEN];
        sig_a_raw.copy_from_slice(&bytes[o..o + SIGNATURE_LEN]);
        let sig_a = Ed448Signature(sig_a_raw);
        o += SIGNATURE_LEN;

        let has_b = bytes[o];
        o += 1;
        let equivocation_b = match has_b {
            0 => None,
            1 => {
                if bytes.len() < o + FraudStatement::WIRE_LEN + SIGNATURE_LEN + 4 {
                    return Err(IdError::InvalidLength);
                }
                let mut stmt_b_raw = [0u8; FraudStatement::WIRE_LEN];
                stmt_b_raw.copy_from_slice(&bytes[o..o + FraudStatement::WIRE_LEN]);
                let stmt_b = FraudStatement::from_bytes(&stmt_b_raw)?;
                o += FraudStatement::WIRE_LEN;

                let mut sig_b_raw = [0u8; SIGNATURE_LEN];
                sig_b_raw.copy_from_slice(&bytes[o..o + SIGNATURE_LEN]);
                let sig_b = Ed448Signature(sig_b_raw);
                o += SIGNATURE_LEN;

                Some((stmt_b, sig_b))
            }
            _ => return Err(IdError::InvalidEncoding),
        };

        if bytes.len() < o + 4 {
            return Err(IdError::InvalidLength);
        }
        let aux_len =
            u32::from_le_bytes([bytes[o], bytes[o + 1], bytes[o + 2], bytes[o + 3]]) as usize;
        o += 4;
        if aux_len > MAX_AUX_EVIDENCE_LEN {
            return Err(IdError::FrameTooLarge);
        }
        if bytes.len() != o + aux_len {
            return Err(IdError::InvalidLength);
        }
        let aux_evidence = bytes[o..o + aux_len].to_vec();

        Ok(Self {
            accused_pk,
            pq_root,
            stmt_a,
            sig_a,
            equivocation_b,
            aux_evidence,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn deployment_signature_refuses_cross_cluster_replay() {
        let sk = Ed448SigningKey::from_seed([0x41; 57]);
        let pk = sk.verifying_key();
        let domain_a = StatementDeployment::new([0xA1; 32], [0xA2; 32]);
        let domain_b = StatementDeployment::new([0xB1; 32], [0xB2; 32]);
        let stmt = FraudStatement {
            kind: FraudKind::CorruptStreamColumn,
            epoch: 7,
            session_id: [0x55; 32],
            round_or_step: 12,
            accused_operator: OperatorId([0x66; 32]),
            payload_digest: [0x77; 32],
        };
        let sig = stmt.sign_in(&domain_a, &sk);
        assert_eq!(verify_signed_statement_in(&pk, &domain_a, &stmt, &sig), Ok(()));
        assert!(verify_signed_statement_in(&pk, &domain_b, &stmt, &sig).is_err());
        assert!(verify_signed_statement(&pk, &stmt, &sig).is_err());

        let mut cursor_bytes = [0u8; ED448_VERIFY_CURSOR_LEN];
        let mut cursor = begin_statement_cursor_in(&mut cursor_bytes, &pk, &domain_a, &stmt, &sig)
            .expect("begin bound cursor");
        assert_eq!(cursor.step(u32::MAX), crate::ed448::Ed448VerifyStatus::Accepted);
        assert!(resume_statement_cursor_in(&mut cursor_bytes, &domain_b, &stmt).is_err());
    }

    #[test]
    fn verify_equivocation_rejects_valid_ed448_signer_not_deriving_accused_operator() {
        let victim_sk = Ed448SigningKey::from_seed([0x11; 57]);
        let victim_pk = victim_sk.verifying_key();
        let victim_pq_root = [0x22; 32];
        let victim_op = OperatorId::derive(&victim_pk, &victim_pq_root);

        let stranger_sk = Ed448SigningKey::from_seed([0x33; 57]);
        let stranger_pk = stranger_sk.verifying_key();

        let stmt_a = FraudStatement {
            kind: FraudKind::Equivocation,
            epoch: 7,
            session_id: [0x55; 32],
            round_or_step: 12,
            accused_operator: victim_op,
            payload_digest: [0xa1; 32],
        };
        let stmt_b = FraudStatement {
            payload_digest: [0xb2; 32],
            ..stmt_a
        };

        // Stranger validly signs both conflicting statements naming `victim_op`:
        // MUST fail closed with `OperatorIdMismatch` instead of framing `victim_op`.
        let stranger_sig_a = stmt_a.sign(&stranger_sk);
        let stranger_sig_b = stmt_b.sign(&stranger_sk);
        assert_eq!(
            verify_equivocation(
                &stranger_pk,
                &victim_pq_root,
                &stmt_a,
                &stranger_sig_a,
                &stmt_b,
                &stranger_sig_b,
            ),
            Err(IdError::OperatorIdMismatch)
        );

        // Victim validly signs both statements, but caller supplies a mismatched `pq_root`:
        // MUST also fail closed with `OperatorIdMismatch`.
        let victim_sig_a = stmt_a.sign(&victim_sk);
        let victim_sig_b = stmt_b.sign(&victim_sk);
        assert_eq!(
            verify_equivocation(
                &victim_pk,
                &[0x99; 32],
                &stmt_a,
                &victim_sig_a,
                &stmt_b,
                &victim_sig_b,
            ),
            Err(IdError::OperatorIdMismatch)
        );

        // Matching `(victim_pk, victim_pq_root)` verifies cleanly.
        assert_eq!(
            verify_equivocation(
                &victim_pk,
                &victim_pq_root,
                &stmt_a,
                &victim_sig_a,
                &stmt_b,
                &victim_sig_b,
            ),
            Ok(())
        );
    }

    #[test]
    fn equivocation_rejects_stateless_rpc_and_accusation_kinds() {
        let sk = Ed448SigningKey::from_seed([0x44; 57]);
        let pk = sk.verifying_key();
        let pq_root = [0x55; 32];
        let op = OperatorId::derive(&pk, &pq_root);

        for forbidden in [
            FraudKind::CorruptDropletStrip,
            FraudKind::CorruptQuorumShard,
            FraudKind::FalseAccusation,
        ] {
            assert!(!forbidden.allows_equivocation());
            let a = FraudStatement {
                kind: forbidden,
                epoch: 3,
                session_id: [0x11; 32],
                round_or_step: 9,
                accused_operator: op,
                payload_digest: [0xaa; 32],
            };
            let b = FraudStatement {
                payload_digest: [0xbb; 32],
                ..a
            };
            let sa = a.sign(&sk);
            let sb = b.sign(&sk);
            assert_eq!(check_equivocation_pair(&a, &b), Err(IdError::InvalidFraudKind));
            assert_eq!(
                verify_equivocation(&pk, &pq_root, &a, &sa, &b, &sb),
                Err(IdError::InvalidFraudKind)
            );
        }

        for allowed in [
            FraudKind::Equivocation,
            FraudKind::OffCodewordShare,
            FraudKind::ForgedKingRoot,
            FraudKind::CorruptStreamColumn,
        ] {
            assert!(allowed.allows_equivocation());
            let a = FraudStatement {
                kind: allowed,
                epoch: 3,
                session_id: [0x22; 32],
                round_or_step: 9,
                accused_operator: op,
                payload_digest: [0xaa; 32],
            };
            let b = FraudStatement {
                payload_digest: [0xbb; 32],
                ..a
            };
            let sa = a.sign(&sk);
            let sb = b.sign(&sk);
            assert_eq!(check_equivocation_pair(&a, &b), Ok(()));
            assert_eq!(verify_equivocation(&pk, &pq_root, &a, &sa, &b, &sb), Ok(()));
        }
    }
}
