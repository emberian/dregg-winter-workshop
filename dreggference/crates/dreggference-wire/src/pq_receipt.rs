// SPDX-License-Identifier: Apache-2.0 OR MIT
//! The `ML-DSA-44` half of a conjunctive stream-receipt signature, and the on-chain receipt
//! verification job that gates bond-direct `Dispute58` slashing.
//!
//! A receipt's classical signature (`Ed25519` for the L1 [`crate::receipt::StreamReceipt`], `Ed448`
//! for the off-chain worker receipt) and its [`PqAttestation`] sign the same 47-byte
//! `"DRGCHN/SATTS/v1" || digest` message; the `ML-DSA-44` signature uses the context
//! [`STREAM_RECEIPT_MLDSA44_CTX`]. Each operator pins `SHA-256(mldsa44_pk)` once, in its
//! `OperatorNodeIdentity`, and `OPEN_BOND_DISPUTE` only opens a case for a receipt whose
//! `ML-DSA-44` signature verified on chain under that pinned key. Forging the classical signature
//! alone (for example with a quantum computer) therefore cannot slash an operator's bond.
//!
//! The public key and signature (`3,732 B`) exceed one transaction, so a challenger stages them in
//! a job PDA (`[SEED_MLDSA_JOB, receipt_digest, owner]`):
//! 1. `OPEN_MLDSA_RECEIPT_JOB` creates the job for `(operator, receipt_digest)`.
//! 2. `WRITE_MLDSA_RECEIPT_JOB` copies chunks of `pk || signature` into it.
//! 3. `STEP_MLDSA_RECEIPT_JOB` (anyone) checks the key against the operator's pin on its first call,
//!    then runs [`crate::mldsa44::Mldsa44Cursor`] a few rows per transaction until the job is
//!    `ACCEPTED` or `REJECTED`.
//! 4. `OPEN_BOND_DISPUTE` consumes an `ACCEPTED` job; `CLOSE_MLDSA_RECEIPT_JOB` refunds any other.

use crate::mldsa44::{mldsa44_verify, MLDSA44_CURSOR_LEN, MLDSA44_PK_LEN, MLDSA44_SIG_LEN};
use crate::receipt::{stream_attest_message, Hashv};

/// `ML-DSA-44` context string of the stream-receipt attestation.
pub const STREAM_RECEIPT_MLDSA44_CTX: &[u8] = b"dreggference/stream-receipt";

/// `[SEED_MLDSA_JOB, receipt_digest, owner]`: a challenger's staged receipt verification.
pub const SEED_MLDSA_JOB: &[u8] = b"mldsajob";
pub const MLDSA_JOB_DISC: [u8; 8] = *b"DRGMLJB1";

pub mod ix {
    pub const OPEN_MLDSA_RECEIPT_JOB: u8 = 30;
    pub const WRITE_MLDSA_RECEIPT_JOB: u8 = 31;
    pub const STEP_MLDSA_RECEIPT_JOB: u8 = 32;
    pub const CLOSE_MLDSA_RECEIPT_JOB: u8 = 33;
}

pub mod job_state {
    /// `pk || signature` is being written.
    pub const WRITING: u8 = 0;
    /// The key matched the operator's pin; the cursor is running.
    pub const RUNNING: u8 = 1;
    pub const ACCEPTED: u8 = 2;
    pub const REJECTED: u8 = 3;
}

/// Byte offsets of the job account.
pub mod job {
    pub const STATE: usize = 8;
    pub const BUMP: usize = 9;
    pub const OWNER: usize = 10;
    pub const OPERATOR: usize = 42;
    pub const RECEIPT_DIGEST: usize = 74;
    pub const CURSOR: usize = 106;
    /// `pk || signature` ([`super::PqAttestation::LEN`] bytes).
    pub const PAYLOAD: usize = CURSOR + super::MLDSA44_CURSOR_LEN;
    pub const LEN: usize = PAYLOAD + super::PqAttestation::LEN;
}

/// Largest `WRITE_MLDSA_RECEIPT_JOB` chunk that fits one transaction with one signer.
pub const MAX_WRITE_CHUNK: usize = 1000;
/// Most cursor rows one `STEP_MLDSA_RECEIPT_JOB` may run.
pub const MAX_STEP_ROWS: u8 = crate::mldsa44::MLDSA44_ROWS as u8;

/// The `ML-DSA-44` public key and its signature over a receipt attestation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PqAttestation {
    pub pk: [u8; MLDSA44_PK_LEN],
    pub signature: [u8; MLDSA44_SIG_LEN],
}

impl PqAttestation {
    pub const LEN: usize = MLDSA44_PK_LEN + MLDSA44_SIG_LEN;
    /// Placeholder of a receipt that has not been signed yet.
    pub const UNSIGNED: Self = Self {
        pk: [0; MLDSA44_PK_LEN],
        signature: [0; MLDSA44_SIG_LEN],
    };

    /// `SHA-256(pk)`, the value an operator pins.
    pub fn pk_hash(&self, h: Hashv) -> [u8; 32] {
        h(&[&self.pk])
    }

    /// `ML-DSA-44` verification over the attestation of `receipt_digest`.
    pub fn verify(&self, receipt_digest: &[u8; 32]) -> bool {
        mldsa44_verify(
            &self.pk,
            &stream_attest_message(receipt_digest),
            STREAM_RECEIPT_MLDSA44_CTX,
            &self.signature,
        )
    }

    pub fn write(&self, out: &mut [u8]) {
        out[..MLDSA44_PK_LEN].copy_from_slice(&self.pk);
        out[MLDSA44_PK_LEN..Self::LEN].copy_from_slice(&self.signature);
    }

    pub fn read(src: &[u8]) -> Option<Self> {
        if src.len() < Self::LEN {
            return None;
        }
        Some(Self {
            pk: src[..MLDSA44_PK_LEN].try_into().ok()?,
            signature: src[MLDSA44_PK_LEN..Self::LEN].try_into().ok()?,
        })
    }
}

/// Header of a job account (everything before the cursor).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MldsaJobHeader {
    pub state: u8,
    pub bump: u8,
    pub owner: [u8; 32],
    pub operator: [u8; 32],
    pub receipt_digest: [u8; 32],
}

impl MldsaJobHeader {
    pub fn pack(&self, dst: &mut [u8]) -> Option<()> {
        if dst.len() != job::LEN {
            return None;
        }
        dst[..8].copy_from_slice(&MLDSA_JOB_DISC);
        dst[job::STATE] = self.state;
        dst[job::BUMP] = self.bump;
        dst[job::OWNER..job::OWNER + 32].copy_from_slice(&self.owner);
        dst[job::OPERATOR..job::OPERATOR + 32].copy_from_slice(&self.operator);
        dst[job::RECEIPT_DIGEST..job::RECEIPT_DIGEST + 32].copy_from_slice(&self.receipt_digest);
        Some(())
    }

    pub fn unpack(src: &[u8]) -> Option<Self> {
        if src.len() != job::LEN || src[..8] != MLDSA_JOB_DISC || src[job::STATE] > job_state::REJECTED {
            return None;
        }
        Some(Self {
            state: src[job::STATE],
            bump: src[job::BUMP],
            owner: src[job::OWNER..job::OWNER + 32].try_into().ok()?,
            operator: src[job::OPERATOR..job::OPERATOR + 32].try_into().ok()?,
            receipt_digest: src[job::RECEIPT_DIGEST..job::RECEIPT_DIGEST + 32].try_into().ok()?,
        })
    }
}

/// `WRITE_MLDSA_RECEIPT_JOB` body: `offset_le2 || bytes` into the `pk || signature` payload.
pub fn decode_write(body: &[u8]) -> Option<(usize, &[u8])> {
    if body.len() < 3 || body.len() - 2 > MAX_WRITE_CHUNK {
        return None;
    }
    let offset = u16::from_le_bytes([body[0], body[1]]) as usize;
    let bytes = &body[2..];
    (offset + bytes.len() <= PqAttestation::LEN).then_some((offset, bytes))
}
