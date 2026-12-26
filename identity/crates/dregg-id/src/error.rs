// SPDX-License-Identifier: AGPL-3.0-or-later
//! Unified `#![no_std]` error type for `dregg-id`.

use core::fmt;

/// Errors returned by `dregg-id` cryptographic, identity, directory, slashing, and transport APIs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum IdError {
    /// Point or structure wire encoding is invalid.
    InvalidEncoding,
    /// Scalar is not in canonical range `[0, L)`.
    NonCanonicalScalar,
    /// Field element is not in canonical range `[0, p)`.
    NonCanonicalFieldElement,
    /// Point lies in the 4-torsion (small-order) subgroup.
    SmallOrderPoint,
    /// Ed448 signature failed strict verification.
    InvalidSignature,
    /// Ed448 context string exceeds the RFC 8032 maximum of 255 bytes.
    ContextTooLong,
    /// X448 Diffie-Hellman output was the all-zero low-order contributory failure value.
    LowOrderSharedSecret,
    /// Wire magic header did not match the expected domain tag.
    InvalidMagic,
    /// Derived `OperatorId` did not match the embedded `OperatorId`.
    OperatorIdMismatch,
    /// Input buffer length did not match the expected wire length.
    InvalidLength,
    /// Operator is not present in the `EpochDirectory`.
    UnknownOperator,
    /// Operator has zero bonded stake (`bonded_dregg == 0`).
    UnbondedOperator,
    /// Duplicate `OperatorId` encountered in directory or cohort selection.
    DuplicateOperator,
    /// Operator does not advertise all required role bitflags.
    MissingRequiredRole,
    /// Cohort has fewer distinct operators than `min_nodes`.
    InsufficientCohortSize,
    /// Cohort exceeds `max_per_operator` concentration cap.
    OperatorConcentrationExceeded,
    /// Cohort exceeds `max_per_domain_bucket` ASN or TEE vendor concentration cap.
    DomainConcentrationExceeded,
    /// Directory Merkle inclusion proof failed verification.
    InvalidMerkleProof,
    /// Unrecognized `FraudKind` discriminant.
    InvalidFraudKind,
    /// Equivocation statements do not match on `(kind, epoch, session_id, round_or_step, accused_operator)`.
    EquivocationContextMismatch,
    /// Equivocation statements carry identical `payload_digest` values (not conflicting).
    EquivocationSameDigest,
    /// Invalid or non-canonical ML-KEM encapsulation or decapsulation key.
    InvalidMlKemKey,
    /// ML-KEM internal operation failed.
    MlKemFailure,
    /// `DRGNET01` handshake failed protocol checks.
    HandshakeFailed,
    /// Remote peer identity did not match the pinned operator or directory policy.
    PeerMismatch,
    /// Authenticated encryption or handshake confirmation failed.
    AuthenticationFailed,
    /// Incoming or outgoing frame exceeds `max_frame_bytes`.
    FrameTooLarge,
    /// Channel frame sequence counter overflowed `u64::MAX`.
    SequenceOverflow,
    /// Underlying I/O error on the transport stream.
    IoError,
    /// Stream reached EOF unexpectedly.
    UnexpectedEof,
    /// The selected cohort's total bond exceeds u64.
    BondOverflow,
}

impl fmt::Display for IdError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let msg = match self {
            Self::InvalidEncoding => "invalid wire or point encoding",
            Self::NonCanonicalScalar => "non-canonical scalar (>= L)",
            Self::NonCanonicalFieldElement => "non-canonical field element (>= p)",
            Self::SmallOrderPoint => "small-order (4-torsion) point rejected",
            Self::InvalidSignature => "invalid Ed448 signature",
            Self::ContextTooLong => "Ed448 context exceeds 255 bytes",
            Self::LowOrderSharedSecret => "X448 shared secret is all-zero (low-order peer key)",
            Self::InvalidMagic => "invalid protocol magic header",
            Self::OperatorIdMismatch => "derived OperatorId mismatch",
            Self::InvalidLength => "invalid wire length",
            Self::UnknownOperator => "operator not registered in epoch directory",
            Self::UnbondedOperator => "operator has zero bonded stake",
            Self::DuplicateOperator => "duplicate operator ID",
            Self::MissingRequiredRole => "operator missing required role flags",
            Self::BondOverflow => "cohort bond total exceeds u64",
            Self::InsufficientCohortSize => "cohort size below minimum threshold",
            Self::OperatorConcentrationExceeded => "operator concentration cap exceeded",
            Self::DomainConcentrationExceeded => {
                "execution domain bucket concentration cap exceeded"
            }
            Self::InvalidMerkleProof => "invalid directory Merkle inclusion proof",
            Self::InvalidFraudKind => "unknown fraud kind discriminant",
            Self::EquivocationContextMismatch => {
                "equivocation statements differ in context fields"
            }
            Self::EquivocationSameDigest => {
                "equivocation statements have identical payload digest"
            }
            Self::InvalidMlKemKey => "invalid or non-canonical ML-KEM key",
            Self::MlKemFailure => "ML-KEM operation failed",
            Self::HandshakeFailed => "DRGNET01 handshake failed",
            Self::PeerMismatch => "remote peer identity mismatch",
            Self::AuthenticationFailed => "frame or handshake authentication failed",
            Self::FrameTooLarge => "frame exceeds max_frame_bytes cap",
            Self::SequenceOverflow => "channel sequence counter overflow",
            Self::IoError => "transport I/O error",
            Self::UnexpectedEof => "unexpected EOF on transport stream",
        };
        f.write_str(msg)
    }
}

#[cfg(not(target_os = "solana"))]
impl From<dsig_realcrypto::mlkem::MlKemError> for IdError {
    fn from(err: dsig_realcrypto::mlkem::MlKemError) -> Self {
        match err {
            dsig_realcrypto::mlkem::MlKemError::InvalidKey
            | dsig_realcrypto::mlkem::MlKemError::InvalidDecapsKey => Self::InvalidMlKemKey,
        }
    }
}

#[cfg(feature = "std")]
impl std::error::Error for IdError {}

#[cfg(feature = "std")]
impl From<std::io::Error> for IdError {
    fn from(err: std::io::Error) -> Self {
        if err.kind() == std::io::ErrorKind::UnexpectedEof {
            Self::UnexpectedEof
        } else {
            Self::IoError
        }
    }
}
