// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Canonical `#![no_std]` verifier for custodian-attested `hfhss` [`ErasureReceipt`]
//! (`hfhss/crates/dark-pcg-custody/src/verifiable_unlearn.rs`).
//!
//! Byte-exact wire layouts:
//! - Algebraic core ([`ERASURE_RECEIPT_CORE_BYTES`] = `688 B`):
//!   - `realm: u64` (8 B LE)
//!   - `target: u64` (8 B LE)
//!   - 3 custodians, each:
//!     - `commit: [u8; 32]` (32 B)
//!     - `pi: [Ext5; 4]` (160 B, 4 x 5 canonical `< P61` LE `u64`s)
//!     - `transcript_tag: [u8; 32]` (32 B)
//! - Full custodian-attested [`ErasureReceipt`] ([`ERASURE_RECEIPT_BYTES`] = `1,072 B`):
//!   - `688 B` algebraic core
//!   - `prev_commits: [[u8; 32]; 3]` (`96 B`)
//!   - `custodian_pks: [[u8; 32]; 3]` (`96 B`)
//!   - `signatures: [[u8; 64]; 3]` (`192 B`)

use alloc::boxed::Box;
use alloc::vec::Vec;

use crate::ed25519_strict::verify_ed25519_strict;
use crate::fp::Ext5;
use crate::keccak::TurboShake256;

/// Domain byte matching `hfhss/crates/dark-pcg-custody/src/turboshake.rs::ds::COMMIT`.
pub const DS_COMMIT: u8 = 0x23;

/// Domain separation string for the 3-custodian Ed25519 settlement attestation digest.
pub const ERASURE_ATTEST_DOMAIN: &[u8] = b"dreggference/erasure-attest/v4";

/// Exact binary wire length of the algebraic core (`16 + 3 * (32 + 4 * 40 + 32) = 688` bytes).
pub const ERASURE_RECEIPT_CORE_BYTES: usize = 16 + 3 * (32 + 4 * 40 + 32);

/// Exact binary wire length of the full custodian-attested [`ErasureReceipt`]
/// (`688 + 3 * 32 + 3 * 32 + 3 * 64 = 1,072` bytes), byte-exact with `hfhss`.
pub const ERASURE_RECEIPT_BYTES: usize = ERASURE_RECEIPT_CORE_BYTES + 3 * 32 + 3 * 32 + 3 * 64;

/// Alias for [`ERASURE_RECEIPT_BYTES`] (`1,072` bytes).
pub const ERASURE_RECEIPT_ATTESTED_BYTES: usize = ERASURE_RECEIPT_BYTES;

/// Transcript binding tag over every field of the [`ErasureReceipt`] algebraic core, bit-exact with `hfhss`.
pub fn erasure_transcript_tag(
    id: usize,
    realm: u64,
    target: u64,
    prev_commits: &[[u8; 32]; 3],
    commits: &[[u8; 32]; 3],
    pi: &[[Ext5; 4]; 3],
) -> [u8; 32]{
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

/// `TurboSHAKE256(DS_COMMIT; core_bytes)` commitment over the `688 B` algebraic core,
/// matching `hfhss::silent_pcg::commit(core_receipt_bytes)` bit-for-bit.
pub fn erasure_core_commit(core_bytes: &[u8]) -> [u8; 32] {
    let mut h = TurboShake256::new(DS_COMMIT);
    h.absorb(core_bytes);
    h.digest32()
}

/// Canonical 32-byte attestation digest signed by all 3 custodians over
/// `(realm, target, prev_commits, commits, erasure_core_commit(core_bytes))`,
/// scoped to the settlement program and job.
pub fn erasure_attestation_digest(
    program: &[u8; 32],
    job_id: u64,
    realm: u64,
    target: u64,
    prev_commits: &[[u8; 32]; 3],
    commits: &[[u8; 32]; 3],
    core_bytes: &[u8],
) -> [u8; 32] {
    debug_assert_eq!(core_bytes.len(), ERASURE_RECEIPT_CORE_BYTES);
    let core_digest = erasure_core_commit(core_bytes);
    let mut h = TurboShake256::new(DS_COMMIT);
    h.absorb(ERASURE_ATTEST_DOMAIN).absorb(program).absorb_u64(job_id)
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
/// into `PromptJob::settled_root` (`TurboSHAKE256(DS_COMMIT; "dreggference/settled-commits/v1" || c0 || c1 || c2)`).
pub fn settled_commits_root(commits: &[[u8; 32]; 3]) -> [u8; 32] {
    let mut h = TurboShake256::new(DS_COMMIT);
    h.absorb(b"dreggference/settled-commits/v1")
        .absorb(&commits[0])
        .absorb(&commits[1])
        .absorb(&commits[2]);
    h.digest32()
}

/// Custodian-attested erasure receipt (`1,072 B` binary = `688 B` algebraic core +
/// `prev_commits` state chain + 3 custodian Ed25519 pubkeys + 3 strict Ed25519 signatures),
/// byte-exact with `hfhss::verifiable_unlearn::ErasureReceipt`.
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
    /// and unkeyed `transcript_tags`).
    ///
    /// # Security Warning
    ///
    /// **NOT sufficient for standalone verification!** Because the algebraic sum equations are linear
    /// over `B61Ext5`, an offline adversary without custodian keys can fabricate a receipt passing
    /// this check by choosing arbitrary `pi[0], pi[1]` and setting `pi[2][k] = -(pi[0][k] + pi[1][k])`
    /// for `k in {0, 1, 3}`. Always call [`ErasureReceipt::verify`] against the expected custodian
    /// Ed25519 committee and anchored `expected_prev_commits`.
    #[inline(never)]
    pub fn verify_algebraic_core_only(&self) -> Result<(), ErasureReject> {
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
                != erasure_transcript_tag(i, self.realm, self.target, &self.prev_commits, &self.commits, &self.pi)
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

    /// Verifies the algebraic core AND enforces state-commitment chaining against `expected_prev_commits`:
    /// 1. `self.verify_algebraic_core_only()?`
    /// 2. `expected_prev_commits` are all non-zero, pairwise distinct, and equal `self.prev_commits`.
    /// 3. Every custodian's state commitment transitioned (`commits[i] != prev_commits[i]`).
    #[inline(never)]
    pub fn verify_chained(&self, expected_prev_commits: &[[u8; 32]; 3]) -> Result<(), ErasureReject> {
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

    /// Strict end-to-end verification over EVERY byte of the `1,072 B` receipt, matching
    /// `hfhss::verifiable_unlearn::ErasureReceipt::verify`:
    /// 1. Verifies the algebraic core and `prev_commits` state transition ([`Self::verify_chained`]).
    /// 2. Enforces committee membership (`custodian_pks == expected_custodians`, all distinct non-zero).
    /// 3. Verifies all 3 strict Ed25519 signatures (`verify_strict`, rejecting small-order/malleable
    ///    signatures) over [`erasure_attestation_digest`].
    #[inline(never)]
    pub fn verify(
        &self,
        program: &[u8; 32],
        job_id: u64,
        expected_custodians: &[[u8; 32]; 3],
        expected_prev_commits: &[[u8; 32]; 3],
    ) -> Result<(), ErasureReject> {
        if self.realm != job_id || self.target != job_id {
            return Err(ErasureReject::TranscriptBinding);
        }
        self.verify_chained(expected_prev_commits)?;
        if expected_custodians.contains(&[0u8; 32])
            || expected_custodians[0] == expected_custodians[1]
            || expected_custodians[1] == expected_custodians[2]
            || expected_custodians[0] == expected_custodians[2]
            || &self.custodian_pks != expected_custodians
        {
            return Err(ErasureReject::CustodianMismatch);
        }
        let msg = self.attestation_digest(program, job_id);
        for (pk, sig) in expected_custodians.iter().zip(&self.signatures) {
            verify_ed25519_strict(pk, &msg, sig).map_err(|bad_sig| {
                if bad_sig {
                    ErasureReject::InvalidSignature
                } else {
                    ErasureReject::CustodianMismatch
                }
            })?;
        }
        Ok(())
    }

    pub fn opened_state_fingerprint(&self) -> Ext5 {
        self.sum(2)
    }

    /// Exact `688 B` algebraic core bytes matching `hfhss::verifiable_unlearn::ErasureReceipt::to_core_bytes`.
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
                r.pi[i][k] = Ext5::from_canonical_bytes(&b[off..off + 40])
                    .ok_or(ErasureReject::MalformedEncoding)?;
                off += 40;
            }
            r.transcript_tags[i] = b[off..off + 32].try_into().unwrap();
            off += 32;
        }
        Ok(r)
    }

    /// Parse an unattested `688 B` algebraic core (with zeroed `prev_commits`, `custodian_pks`, `signatures`).
    pub fn from_core_bytes(b: &[u8]) -> Result<Self, ErasureReject> {
        Ok(*Self::from_core_bytes_box(b)?)
    }

    /// Attach `prev_commits` and sign [`Self::attestation_digest`] with all 3 custodian Ed25519 keys.
    #[cfg(feature = "std")]
    pub fn attest_with_signing_keys(
        mut self,
        program: &[u8; 32],
        job_id: u64,
        prev_commits: [[u8; 32]; 3],
        signing_keys: &[&ed25519_dalek::SigningKey; 3],
    ) -> Self {
        use ed25519_dalek::Signer;
        self.prev_commits = prev_commits;
        for i in 0..3 {
            self.custodian_pks[i] = signing_keys[i].verifying_key().to_bytes();
        }
        let msg = self.attestation_digest(program, job_id);
        for i in 0..3 {
            self.signatures[i] = signing_keys[i].sign(&msg).to_bytes();
        }
        self
    }

    /// `TurboSHAKE256(DS_COMMIT; core_688_bytes)` digest of the algebraic core.
    pub fn core_digest(&self) -> [u8; 32] {
        erasure_core_commit(&self.to_core_bytes())
    }

    /// Canonical 32-byte attestation digest signed by all 3 custodians.
    pub fn attestation_digest(&self, program: &[u8; 32], job_id: u64) -> [u8; 32] {
        let core_bytes = self.to_core_bytes();
        erasure_attestation_digest(
            program, job_id, self.realm,
            self.target,
            &self.prev_commits,
            &self.commits,
            &core_bytes,
        )
    }

    /// Full `1,072 B` attested binary wire encoding
    /// (`688 B` core || `prev_commits` || `custodian_pks` || `signatures`),
    /// byte-exact with `hfhss::verifiable_unlearn::ErasureReceipt::to_bytes`.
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

    /// Heap-boxed parser for a full `1,072 B` custodian-attested [`ErasureReceipt`] (SBF-stack-safe).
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

    /// Parse a full `1,072 B` custodian-attested [`ErasureReceipt`].
    pub fn from_bytes(b: &[u8]) -> Result<Self, ErasureReject> {
        Ok(*Self::from_bytes_box(b)?)
    }

    /// Decode a `688 B` algebraic core and run [`Self::verify_algebraic_core_only`].
    pub fn verify_algebraic_core_bytes(
        b: &[u8],
        prev_commits: [[u8; 32]; 3],
    ) -> Result<Box<Self>, ErasureReject> {
        let mut r = Self::from_core_bytes_box(b)?;
        r.prev_commits = prev_commits;
        r.verify_algebraic_core_only()?;
        Ok(r)
    }

    /// Decode a `1,072 B` custodian-attested receipt into a `Box` and run [`Self::verify`] against
    /// `expected_custodians` and `expected_prev_commits` (SBF-stack-safe).
    #[inline(never)]
    pub fn verify_bytes_box(
        b: &[u8],
        program: &[u8; 32],
        job_id: u64,
        expected_custodians: &[[u8; 32]; 3],
        expected_prev_commits: &[[u8; 32]; 3],
    ) -> Result<Box<Self>, ErasureReject> {
        let r = Self::from_bytes_box(b)?;
        r.verify(program, job_id, expected_custodians, expected_prev_commits)?;
        Ok(r)
    }

    /// Decode a `1,072 B` custodian-attested receipt and run [`Self::verify`] against
    /// `expected_custodians` and `expected_prev_commits`.
    pub fn verify_bytes(
        b: &[u8],
        program: &[u8; 32],
        job_id: u64,
        expected_custodians: &[[u8; 32]; 3],
        expected_prev_commits: &[[u8; 32]; 3],
    ) -> Result<Self, ErasureReject> {
        Ok(*Self::verify_bytes_box(
            b,
            program,
            job_id,
            expected_custodians,
            expected_prev_commits,
        )?)
    }
}
