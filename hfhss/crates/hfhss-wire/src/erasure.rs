// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Single authoritative `#![no_std]` + `alloc` custodian-attested [`ErasureReceipt`] (`1,072 B`
//! `v4` `(program, job_id)`-bound) shared by `hfhss::dark_pcg_custody`, `dreggference-wire`,
//! `dreggference-program` (Solana SBF), and the browser `.wasm` verifiers.

use alloc::boxed::Box;
use alloc::vec::Vec;

use crate::ed25519_strict::verify_ed25519_strict;
use crate::fp61::{ext5_from_canonical_bytes, DecodeError, Ext5, P61};
use crate::keccak::{ds, TurboShake256};

/// Domain byte matching `dark_pcg_custody::turboshake::ds::COMMIT`.
pub const DS_COMMIT: u8 = ds::COMMIT; // 0x23

/// Domain separation string for the 3-custodian Ed25519 settlement attestation digest (`v4`).
pub const ERASURE_ATTEST_DOMAIN: &[u8] = b"dreggference/erasure-attest/v4";

/// Exact binary wire length of the algebraic core (`16 + 3 * (32 + 4 * 40 + 32) = 688` bytes).
pub const ERASURE_RECEIPT_CORE_BYTES: usize = 16 + 3 * (32 + 4 * 40 + 32);

/// Exact binary wire length of the full custodian-attested [`ErasureReceipt`]
/// (`688 + 3 * 32 + 3 * 32 + 3 * 64 = 1,072` bytes).
pub const ERASURE_RECEIPT_BYTES: usize = ERASURE_RECEIPT_CORE_BYTES + 3 * 32 + 3 * 32 + 3 * 64;

/// Alias for [`ERASURE_RECEIPT_BYTES`] (`1,072` bytes).
pub const ERASURE_RECEIPT_ATTESTED_BYTES: usize = ERASURE_RECEIPT_BYTES;

/// Settlement context every custodian binds into its `v4` erasure attestation:
/// the settlement program id and the job id the erasure belongs to.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ErasureScope {
    pub program: [u8; 32],
    pub job_id: u64,
}

/// Transcript binding tag for custodian `id` over every field of [`ErasureReceipt`].
pub fn erasure_transcript_tag(
    id: usize,
    realm: u64,
    target: u64,
    prev_commits: &[[u8; 32]; 3],
    commits: &[[u8; 32]; 3],
    pi: &[[Ext5; 4]; 3],
) -> [u8; 32] {
    let mut h = TurboShake256::new(DS_COMMIT);
    h.absorb(b"hfhss/plastic-memory/erasure-tag/v3")
        .absorb_u64(id as u64)
        .absorb_u64(realm)
        .absorb_u64(target);
    for c in prev_commits.iter().chain(commits) {
        h.absorb(c);
    }
    for row in pi {
        for x in row {
            h.absorb(&x.to_bytes());
        }
    }
    h.digest32()
}

/// `TurboSHAKE256(DS_COMMIT; core_bytes)` commitment over the `688 B` algebraic core.
pub fn erasure_core_commit(core_bytes: &[u8]) -> [u8; 32] {
    let mut h = TurboShake256::new(DS_COMMIT);
    h.absorb(core_bytes);
    h.digest32()
}

/// Canonical 32-byte `v4` attestation digest signed by all 3 custodians:
/// `TurboSHAKE256(0x23; ERASURE_ATTEST_DOMAIN || program || job_id || realm || target ||
/// prev_commits || commits || TurboSHAKE256(0x23; core_688))`.
pub fn erasure_attestation_digest(
    scope: &ErasureScope,
    realm: u64,
    target: u64,
    prev_commits: &[[u8; 32]; 3],
    commits: &[[u8; 32]; 3],
    core_bytes: &[u8],
) -> [u8; 32] {
    debug_assert_eq!(core_bytes.len(), ERASURE_RECEIPT_CORE_BYTES);
    let core_digest = erasure_core_commit(core_bytes);
    let mut h = TurboShake256::new(DS_COMMIT);
    h.absorb(ERASURE_ATTEST_DOMAIN)
        .absorb(&scope.program)
        .absorb_u64(scope.job_id)
        .absorb_u64(realm)
        .absorb_u64(target);
    for c in prev_commits {
        h.absorb(c);
    }
    for c in commits {
        h.absorb(c);
    }
    h.absorb(&core_digest);
    h.digest32()
}

/// Canonical on-chain root anchoring the 3 custodians' active secret-shared state commitments
/// (`TurboSHAKE256(DS_COMMIT; "dreggference/settled-commits/v1" || c0 || c1 || c2)`).
pub fn settled_commits_root(commits: &[[u8; 32]; 3]) -> [u8; 32] {
    let mut h = TurboShake256::new(DS_COMMIT);
    h.absorb(b"dreggference/settled-commits/v1")
        .absorb(&commits[0])
        .absorb(&commits[1])
        .absorb(&commits[2]);
    h.digest32()
}

/// Custodian-attested erasure receipt (`1,072 B` binary = `688 B` algebraic core +
/// `prev_commits` state chain + 3 custodian Ed25519 pubkeys + 3 strict Ed25519 signatures).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ErasureReceipt {
    pub realm: u64,
    pub target: u64,
    pub prev_commits: [[u8; 32]; 3],
    pub commits: [[u8; 32]; 3],
    pub pi: [[Ext5; 4]; 3],
    pub transcript_tags: [[u8; 32]; 3],
    pub custodian_pks: [[u8; 32]; 3],
    pub signatures: [[u8; 64]; 3],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ErasureReject {
    MalformedEncoding,
    TranscriptBinding,
    ValueRelation,
    MacRelation,
    StateMacCheck,
    PrevCommitMismatch,
    CustodianMismatch,
    InvalidSignature,
}

impl ErasureReceipt {
    #[inline(never)]
    pub fn empty_box() -> Box<Self> {
        Box::new(Self {
            realm: 0,
            target: 0,
            prev_commits: [[0u8; 32]; 3],
            commits: [[0u8; 32]; 3],
            pi: [[Ext5::ZERO; 4]; 3],
            transcript_tags: [[0u8; 32]; 3],
            custodian_pks: [[0u8; 32]; 3],
            signatures: [[0u8; 64]; 3],
        })
    }

    fn sum(&self, k: usize) -> Ext5 {
        self.pi[0][k] + self.pi[1][k] + self.pi[2][k]
    }

    /// Checks ONLY the unauthenticated algebraic core (`sum(pi) == 0`, distinct non-zero `commits`,
    /// and unkeyed `transcript_tags`). **NOT sufficient for standalone verification.**
    #[inline(never)]
    pub fn verify_algebraic_core_only(&self) -> Result<(), ErasureReject> {
        if self
            .pi
            .iter()
            .flatten()
            .any(|v| v.0.iter().any(|c| c.value() >= P61))
        {
            return Err(ErasureReject::TranscriptBinding);
        }
        if self.commits.contains(&[0u8; 32]) {
            return Err(ErasureReject::TranscriptBinding);
        }
        if self.commits[0] == self.commits[1]
            || self.commits[1] == self.commits[2]
            || self.commits[0] == self.commits[2]
        {
            return Err(ErasureReject::TranscriptBinding);
        }
        if self.sum(2) == Ext5::ZERO || self.pi.iter().all(|row| row[2] == Ext5::ZERO) {
            return Err(ErasureReject::TranscriptBinding);
        }
        for i in 0..3 {
            if self.transcript_tags[i]
                != erasure_transcript_tag(
                    i,
                    self.realm,
                    self.target,
                    &self.prev_commits,
                    &self.commits,
                    &self.pi,
                )
            {
                return Err(ErasureReject::TranscriptBinding);
            }
        }
        if self.sum(0) != Ext5::ZERO {
            return Err(ErasureReject::ValueRelation);
        }
        if self.sum(1) != Ext5::ZERO {
            return Err(ErasureReject::MacRelation);
        }
        if self.sum(3) != Ext5::ZERO {
            return Err(ErasureReject::StateMacCheck);
        }
        Ok(())
    }

    /// Verifies the algebraic core AND `prev_commits` state transition chaining.
    #[inline(never)]
    pub fn verify_chained(
        &self,
        expected_prev_commits: &[[u8; 32]; 3],
    ) -> Result<(), ErasureReject> {
        self.verify_algebraic_core_only()?;
        if expected_prev_commits.contains(&[0u8; 32])
            || expected_prev_commits[0] == expected_prev_commits[1]
            || expected_prev_commits[1] == expected_prev_commits[2]
            || expected_prev_commits[0] == expected_prev_commits[2]
            || &self.prev_commits != expected_prev_commits
        {
            return Err(ErasureReject::PrevCommitMismatch);
        }
        if (0..3).any(|i| self.commits[i] == self.prev_commits[i]) {
            return Err(ErasureReject::PrevCommitMismatch);
        }
        Ok(())
    }

    /// Strict end-to-end verification over every byte of the `1,072 B` `v4` receipt against `scope`,
    /// `expected_custodians`, and `expected_prev_commits`.
    #[inline(never)]
    pub fn verify(
        &self,
        scope: &ErasureScope,
        expected_custodians: &[[u8; 32]; 3],
        expected_prev_commits: &[[u8; 32]; 3],
    ) -> Result<(), ErasureReject> {
        self.verify_chained(expected_prev_commits)?;
        if expected_custodians.contains(&[0u8; 32])
            || expected_custodians[0] == expected_custodians[1]
            || expected_custodians[1] == expected_custodians[2]
            || expected_custodians[0] == expected_custodians[2]
            || &self.custodian_pks != expected_custodians
        {
            return Err(ErasureReject::CustodianMismatch);
        }
        let msg = self.attestation_digest(scope);
        for (pk, sig) in expected_custodians.iter().zip(&self.signatures) {
            verify_ed25519_strict(pk, &msg, sig).map_err(|_| ErasureReject::InvalidSignature)?;
        }
        Ok(())
    }

    /// [`Self::verify`] plus settlement job-id binding (`realm == target == scope.job_id`).
    #[inline(never)]
    pub fn verify_settlement(
        &self,
        scope: &ErasureScope,
        expected_custodians: &[[u8; 32]; 3],
        expected_prev_commits: &[[u8; 32]; 3],
    ) -> Result<(), ErasureReject> {
        if self.realm != scope.job_id || self.target != scope.job_id {
            return Err(ErasureReject::TranscriptBinding);
        }
        self.verify(scope, expected_custodians, expected_prev_commits)
    }

    pub fn opened_state_fingerprint(&self) -> Ext5 {
        self.sum(2)
    }

    /// Exact `688 B` algebraic core binary encoding.
    pub fn to_core_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(ERASURE_RECEIPT_CORE_BYTES);
        out.extend_from_slice(&self.realm.to_le_bytes());
        out.extend_from_slice(&self.target.to_le_bytes());
        for i in 0..3 {
            out.extend_from_slice(&self.commits[i]);
            for k in 0..4 {
                out.extend_from_slice(&self.pi[i][k].to_bytes());
            }
            out.extend_from_slice(&self.transcript_tags[i]);
        }
        debug_assert_eq!(out.len(), ERASURE_RECEIPT_CORE_BYTES);
        out
    }

    /// Heap-boxed parser for an unattested `688 B` algebraic core (SBF-stack-safe).
    #[inline(never)]
    pub fn from_core_bytes_box(b: &[u8]) -> Result<Box<Self>, ErasureReject> {
        if b.len() != ERASURE_RECEIPT_CORE_BYTES {
            return Err(ErasureReject::MalformedEncoding);
        }
        let mut r = Self::empty_box();
        r.realm = u64::from_le_bytes(b[0..8].try_into().unwrap());
        r.target = u64::from_le_bytes(b[8..16].try_into().unwrap());
        let mut off = 16;
        for i in 0..3 {
            r.commits[i] = b[off..off + 32].try_into().unwrap();
            off += 32;
            for k in 0..4 {
                r.pi[i][k] = ext5_from_canonical_bytes(&b[off..off + 40])
                    .ok_or(ErasureReject::MalformedEncoding)?;
                off += 40;
            }
            r.transcript_tags[i] = b[off..off + 32].try_into().unwrap();
            off += 32;
        }
        Ok(r)
    }

    pub fn from_core_bytes(b: &[u8]) -> Result<Self, ErasureReject> {
        Ok(*Self::from_core_bytes_box(b)?)
    }

    pub fn core_digest(&self) -> [u8; 32] {
        erasure_core_commit(&self.to_core_bytes())
    }

    pub fn attestation_digest(&self, scope: &ErasureScope) -> [u8; 32] {
        let core_bytes = self.to_core_bytes();
        erasure_attestation_digest(
            scope,
            self.realm,
            self.target,
            &self.prev_commits,
            &self.commits,
            &core_bytes,
        )
    }

    /// Full `1,072 B` attested binary wire encoding.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(ERASURE_RECEIPT_BYTES);
        out.extend_from_slice(&self.to_core_bytes());
        for c in &self.prev_commits {
            out.extend_from_slice(c);
        }
        for pk in &self.custodian_pks {
            out.extend_from_slice(pk);
        }
        for sig in &self.signatures {
            out.extend_from_slice(sig);
        }
        debug_assert_eq!(out.len(), ERASURE_RECEIPT_BYTES);
        out
    }

    /// Heap-boxed parser for a full `1,072 B` custodian-attested receipt (SBF-stack-safe).
    #[inline(never)]
    pub fn from_bytes_box(b: &[u8]) -> Result<Box<Self>, ErasureReject> {
        if b.len() != ERASURE_RECEIPT_BYTES {
            return Err(ErasureReject::MalformedEncoding);
        }
        let mut r = Self::from_core_bytes_box(&b[..ERASURE_RECEIPT_CORE_BYTES])?;
        let mut off = ERASURE_RECEIPT_CORE_BYTES;
        for c in &mut r.prev_commits {
            *c = b[off..off + 32].try_into().unwrap();
            off += 32;
        }
        for pk in &mut r.custodian_pks {
            *pk = b[off..off + 32].try_into().unwrap();
            off += 32;
        }
        for sig in &mut r.signatures {
            *sig = b[off..off + 64].try_into().unwrap();
            off += 64;
        }
        debug_assert_eq!(off, ERASURE_RECEIPT_BYTES);
        Ok(r)
    }

    pub fn from_bytes(b: &[u8]) -> Result<Self, ErasureReject> {
        Ok(*Self::from_bytes_box(b)?)
    }

    /// Strict parser distinguishing length errors vs unreduced `Fp61` limbs (for `dark-pcg-custody`).
    pub fn try_from_bytes_strict(b: &[u8]) -> Result<Self, DecodeError> {
        if b.len() != ERASURE_RECEIPT_BYTES {
            return Err(DecodeError::InvalidLength);
        }
        Self::from_bytes(b).map_err(|_| DecodeError::UnreducedElement)
    }

    pub fn verify_algebraic_core_bytes(b: &[u8]) -> Result<Self, ErasureReject> {
        let r = Self::from_core_bytes_box(b)?;
        r.verify_algebraic_core_only()?;
        Ok(*r)
    }

    #[inline(never)]
    pub fn verify_bytes_box(
        b: &[u8],
        scope: &ErasureScope,
        expected_custodians: &[[u8; 32]; 3],
        expected_prev_commits: &[[u8; 32]; 3],
    ) -> Result<Box<Self>, ErasureReject> {
        let r = Self::from_bytes_box(b)?;
        r.verify_settlement(scope, expected_custodians, expected_prev_commits)?;
        Ok(r)
    }

    pub fn verify_bytes(
        b: &[u8],
        scope: &ErasureScope,
        expected_custodians: &[[u8; 32]; 3],
        expected_prev_commits: &[[u8; 32]; 3],
    ) -> Result<Self, ErasureReject> {
        Ok(*Self::verify_bytes_box(b, scope, expected_custodians, expected_prev_commits)?)
    }
}
