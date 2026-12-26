// SPDX-License-Identifier: AGPL-3.0-or-later
//! Single authoritative `#![no_std]` + `alloc` custodian-attested [`ErasureReceipt`] for an
//! `N`-of-`N` custodian committee (`2 <= N <= MAX_CUSTODIANS`), `(program, job_id)`-bound and
//! attested by strict RFC 8032 Ed448 signatures. Shared by `hfhss::dark_pcg_custody`,
//! `dreggference-wire`, and the browser `.wasm` verifiers.
//!
//! Wire layout (`N` custodians):
//! - core (`17 + 224 N` bytes): `realm u64 || target u64 || N u8 || N x (commit 32 || pi 4 x 40 || tag 32)`;
//! - attested (`core + 203 N` bytes): `core || N x prev_commit 32 || N x Ed448 pk 57 || N x Ed448 sig 114`.

use alloc::vec::Vec;

use dregg_id::ed448::{
    Ed448Signature, Ed448SigningKey, Ed448VerifyingKey, PUBLIC_KEY_LEN, SIGNATURE_LEN,
};

use crate::fp61::{ext5_from_canonical_bytes, DecodeError, Ext5, P61};
use crate::keccak::{ds, TurboShake256};

/// Domain byte matching `dark_pcg_custody::turboshake::ds::COMMIT`.
pub const DS_COMMIT: u8 = ds::COMMIT; // 0x23

/// Domain separation string for the `N`-custodian settlement attestation digest (`v5`).
pub const ERASURE_ATTEST_DOMAIN: &[u8] = b"dreggference/erasure-attest/v5";

/// RFC 8032 Ed448 context string under which every custodian signs the attestation digest.
pub const ERASURE_SIGN_CONTEXT: &[u8] = b"DRGERAS1";

/// Smallest supported custodian committee.
pub const MIN_CUSTODIANS: usize = 2;
/// Largest supported custodian committee (the wire count is one byte).
pub const MAX_CUSTODIANS: usize = 64;

/// Per-custodian algebraic core bytes (`commit 32 || pi 4 x 40 || transcript_tag 32`).
pub const ERASURE_CUSTODIAN_CORE_BYTES: usize = 32 + 4 * 40 + 32;
/// Per-custodian attestation bytes (`prev_commit 32 || Ed448 pk 57 || Ed448 sig 114`).
pub const ERASURE_CUSTODIAN_ATTEST_BYTES: usize = 32 + PUBLIC_KEY_LEN + SIGNATURE_LEN;

/// Exact binary length of the algebraic core for `n` custodians (`17 + 224 n`; `689` for `n = 3`).
pub const fn erasure_receipt_core_bytes(n: usize) -> usize {
    17 + n * ERASURE_CUSTODIAN_CORE_BYTES
}

/// Exact binary length of the full attested receipt for `n` custodians
/// (`17 + 427 n`; `1,298` for `n = 3`, `2,152` for `n = 5`).
pub const fn erasure_receipt_bytes(n: usize) -> usize {
    erasure_receipt_core_bytes(n) + n * ERASURE_CUSTODIAN_ATTEST_BYTES
}

/// Settlement context every custodian binds into its erasure attestation:
/// the settlement program id and the job id the erasure belongs to.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ErasureScope {
    pub program: [u8; 32],
    pub job_id: u64,
}

#[inline]
fn valid_committee_size(n: usize) -> bool {
    (MIN_CUSTODIANS..=MAX_CUSTODIANS).contains(&n)
}

/// True iff every entry is non-zero and pairwise distinct.
fn distinct_nonzero<const K: usize>(items: &[[u8; K]]) -> bool {
    for (i, a) in items.iter().enumerate() {
        if a.iter().all(|&b| b == 0) || items[i + 1..].contains(a) {
            return false;
        }
    }
    true
}

/// Transcript binding tag for custodian `id` over every field of an `N`-custodian [`ErasureReceipt`].
pub fn erasure_transcript_tag(
    id: usize,
    realm: u64,
    target: u64,
    prev_commits: &[[u8; 32]],
    commits: &[[u8; 32]],
    pi: &[[Ext5; 4]],
) -> [u8; 32] {
    let mut h = TurboShake256::new(DS_COMMIT);
    h.absorb(b"hfhss/plastic-memory/erasure-tag/v4")
        .absorb_u64(id as u64)
        .absorb_u64(commits.len() as u64)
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

/// `TurboSHAKE256(DS_COMMIT; core_bytes)` commitment over the algebraic core.
pub fn erasure_core_commit(core_bytes: &[u8]) -> [u8; 32] {
    let mut h = TurboShake256::new(DS_COMMIT);
    h.absorb(core_bytes);
    h.digest32()
}

/// Canonical 32-byte `v5` attestation digest signed by all `N` custodians:
/// `TurboSHAKE256(0x23; ERASURE_ATTEST_DOMAIN || program || job_id || realm || target || N ||
/// prev_commits || commits || TurboSHAKE256(0x23; core))`.
pub fn erasure_attestation_digest(
    scope: &ErasureScope,
    realm: u64,
    target: u64,
    prev_commits: &[[u8; 32]],
    commits: &[[u8; 32]],
    core_bytes: &[u8],
) -> [u8; 32] {
    debug_assert_eq!(core_bytes.len(), erasure_receipt_core_bytes(commits.len()));
    let core_digest = erasure_core_commit(core_bytes);
    let mut h = TurboShake256::new(DS_COMMIT);
    h.absorb(ERASURE_ATTEST_DOMAIN)
        .absorb(&scope.program)
        .absorb_u64(scope.job_id)
        .absorb_u64(realm)
        .absorb_u64(target)
        .absorb_u64(commits.len() as u64);
    for c in prev_commits.iter().chain(commits) {
        h.absorb(c);
    }
    h.absorb(&core_digest);
    h.digest32()
}

/// Ed448 custodian signature over an attestation digest under [`ERASURE_SIGN_CONTEXT`].
pub fn erasure_sign(signing_key: &Ed448SigningKey, attest_digest: &[u8; 32]) -> [u8; SIGNATURE_LEN] {
    match signing_key.sign_ctx(ERASURE_SIGN_CONTEXT, attest_digest) {
        Ok(sig) => sig.0,
        Err(_) => unreachable!("ERASURE_SIGN_CONTEXT is shorter than 256 bytes"),
    }
}

/// Strict Ed448 verification of one custodian signature under [`ERASURE_SIGN_CONTEXT`].
pub fn erasure_verify(
    pk: &[u8; PUBLIC_KEY_LEN],
    attest_digest: &[u8; 32],
    sig: &[u8; SIGNATURE_LEN],
) -> bool {
    Ed448VerifyingKey(*pk)
        .verify_ctx_strict(ERASURE_SIGN_CONTEXT, attest_digest, &Ed448Signature(*sig))
        .is_ok()
}

/// Canonical on-chain root anchoring the `N` custodians' active secret-shared state commitments
/// (`TurboSHAKE256(DS_COMMIT; "dreggference/settled-commits/v2" || N || c_0 || .. || c_{N-1})`).
pub fn settled_commits_root(commits: &[[u8; 32]]) -> [u8; 32] {
    let mut h = TurboShake256::new(DS_COMMIT);
    h.absorb(b"dreggference/settled-commits/v2")
        .absorb_u64(commits.len() as u64);
    for c in commits {
        h.absorb(c);
    }
    h.digest32()
}

/// `N`-custodian attested erasure receipt (algebraic core + `prev_commits` state chain +
/// `N` custodian Ed448 public keys + `N` strict Ed448 signatures). Every per-custodian vector
/// has length `N`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ErasureReceipt {
    pub realm: u64,
    pub target: u64,
    pub prev_commits: Vec<[u8; 32]>,
    pub commits: Vec<[u8; 32]>,
    pub pi: Vec<[Ext5; 4]>,
    pub transcript_tags: Vec<[u8; 32]>,
    pub custodian_pks: Vec<[u8; PUBLIC_KEY_LEN]>,
    pub signatures: Vec<[u8; SIGNATURE_LEN]>,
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

/// A canonical wire receipt with its original core and its digest under one
/// verifier-supplied scope. Decoding alone does not authenticate the receipt.
/// Keep the parts private so verification can only use their joint digest.
pub struct DecodedAttestation<'a> {
    receipt: ErasureReceipt,
    core: &'a [u8],
    digest: [u8; 32],
}

impl<'a> DecodedAttestation<'a> {
    pub fn decode(bytes: &'a [u8], scope: &ErasureScope) -> Result<Self, ErasureReject> {
        // The parser checks the exact length and canonical representation of
        // every field element. The prefix is therefore the unique core encoding.
        let receipt = ErasureReceipt::from_bytes(bytes)?;
        let core = &bytes[..erasure_receipt_core_bytes(receipt.custodians())];
        let digest = erasure_attestation_digest(
            scope,
            receipt.realm,
            receipt.target,
            &receipt.prev_commits,
            &receipt.commits,
            core,
        );
        Ok(Self { receipt, core, digest })
    }

    pub fn core_bytes(&self) -> &'a [u8] {
        self.core
    }

    pub fn digest(&self) -> [u8; 32] {
        self.digest
    }

    /// [`ErasureReceipt::verify`] under the scope supplied to [`Self::decode`].
    pub fn verify(
        &self,
        expected_custodians: &[[u8; PUBLIC_KEY_LEN]],
        expected_prev_commits: &[[u8; 32]],
    ) -> Result<(), ErasureReject> {
        self.receipt.verify_with_digest(expected_custodians, expected_prev_commits, || self.digest)
    }
}

impl ErasureReceipt {
    /// Number of custodians `N` (the length of `commits`).
    #[inline]
    pub fn custodians(&self) -> usize {
        self.commits.len()
    }

    /// Rejects receipts whose per-custodian vectors disagree in length or whose `N` is out of range.
    fn check_shape(&self) -> Result<usize, ErasureReject> {
        let n = self.commits.len();
        if !valid_committee_size(n)
            || self.prev_commits.len() != n
            || self.pi.len() != n
            || self.transcript_tags.len() != n
            || self.custodian_pks.len() != n
            || self.signatures.len() != n
        {
            return Err(ErasureReject::MalformedEncoding);
        }
        Ok(n)
    }

    fn sum(&self, k: usize) -> Ext5 {
        self.pi.iter().fold(Ext5::ZERO, |acc, row| acc + row[k])
    }

    /// Checks ONLY the unauthenticated algebraic core (`sum(pi) == 0`, distinct non-zero `commits`,
    /// and unkeyed `transcript_tags`). **NOT sufficient for standalone verification.**
    pub fn verify_algebraic_core_only(&self) -> Result<(), ErasureReject> {
        let n = self.check_shape()?;
        if self
            .pi
            .iter()
            .flatten()
            .any(|v| v.0.iter().any(|c| c.value() >= P61))
        {
            return Err(ErasureReject::TranscriptBinding);
        }
        if !distinct_nonzero(&self.commits) {
            return Err(ErasureReject::TranscriptBinding);
        }
        if self.sum(2) == Ext5::ZERO || self.pi.iter().all(|row| row[2] == Ext5::ZERO) {
            return Err(ErasureReject::TranscriptBinding);
        }
        for i in 0..n {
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
    pub fn verify_chained(&self, expected_prev_commits: &[[u8; 32]]) -> Result<(), ErasureReject> {
        self.verify_algebraic_core_only()?;
        if !distinct_nonzero(expected_prev_commits) || self.prev_commits != expected_prev_commits {
            return Err(ErasureReject::PrevCommitMismatch);
        }
        if self.commits.iter().zip(&self.prev_commits).any(|(c, p)| c == p) {
            return Err(ErasureReject::PrevCommitMismatch);
        }
        Ok(())
    }

    /// Strict end-to-end verification over every byte of the receipt against `scope`,
    /// the expected ordered Ed448 custodian committee, and `expected_prev_commits`.
    pub fn verify(
        &self,
        scope: &ErasureScope,
        expected_custodians: &[[u8; PUBLIC_KEY_LEN]],
        expected_prev_commits: &[[u8; 32]],
    ) -> Result<(), ErasureReject> {
        self.verify_with_digest(expected_custodians, expected_prev_commits, || self.attestation_digest(scope))
    }

    // Delay encoding a directly constructed receipt until its shape is checked.
    fn verify_with_digest(
        &self,
        expected_custodians: &[[u8; PUBLIC_KEY_LEN]],
        expected_prev_commits: &[[u8; 32]],
        digest: impl FnOnce() -> [u8; 32],
    ) -> Result<(), ErasureReject> {
        self.verify_chained(expected_prev_commits)?;
        if !distinct_nonzero(expected_custodians)
            || self.custodian_pks != expected_custodians
            || expected_custodians
                .iter()
                .any(|pk| Ed448VerifyingKey::from_bytes(*pk).is_err())
        {
            return Err(ErasureReject::CustodianMismatch);
        }
        let msg = digest();
        for (pk, sig) in expected_custodians.iter().zip(&self.signatures) {
            if !erasure_verify(pk, &msg, sig) {
                return Err(ErasureReject::InvalidSignature);
            }
        }
        Ok(())
    }

    /// [`Self::verify`] plus settlement job-id binding (`realm == target == scope.job_id`).
    pub fn verify_settlement(
        &self,
        scope: &ErasureScope,
        expected_custodians: &[[u8; PUBLIC_KEY_LEN]],
        expected_prev_commits: &[[u8; 32]],
    ) -> Result<(), ErasureReject> {
        self.check_job(scope)?;
        self.verify(scope, expected_custodians, expected_prev_commits)
    }

    fn check_job(&self, scope: &ErasureScope) -> Result<(), ErasureReject> {
        if self.realm != scope.job_id || self.target != scope.job_id {
            return Err(ErasureReject::TranscriptBinding);
        }
        Ok(())
    }

    pub fn opened_state_fingerprint(&self) -> Ext5 {
        self.sum(2)
    }

    /// Exact algebraic core binary encoding (`17 + 224 N` bytes).
    ///
    /// # Panics
    /// If the per-custodian vectors are inconsistent or `N` is out of range.
    pub fn to_core_bytes(&self) -> Vec<u8> {
        let n = self.check_shape().expect("well-formed N-custodian ErasureReceipt");
        let mut out = Vec::with_capacity(erasure_receipt_core_bytes(n));
        out.extend_from_slice(&self.realm.to_le_bytes());
        out.extend_from_slice(&self.target.to_le_bytes());
        out.push(n as u8);
        for i in 0..n {
            out.extend_from_slice(&self.commits[i]);
            for k in 0..4 {
                out.extend_from_slice(&self.pi[i][k].to_bytes());
            }
            out.extend_from_slice(&self.transcript_tags[i]);
        }
        debug_assert_eq!(out.len(), erasure_receipt_core_bytes(n));
        out
    }

    /// Reads the custodian count `N` from an encoded core or receipt header.
    fn header_n(b: &[u8]) -> Result<usize, ErasureReject> {
        let n = *b.get(16).ok_or(ErasureReject::MalformedEncoding)? as usize;
        if valid_committee_size(n) {
            Ok(n)
        } else {
            Err(ErasureReject::MalformedEncoding)
        }
    }

    /// Parser for an unattested algebraic core (`prev_commits`, keys and signatures zero-filled).
    pub fn from_core_bytes(b: &[u8]) -> Result<Self, ErasureReject> {
        let n = Self::header_n(b)?;
        if b.len() != erasure_receipt_core_bytes(n) {
            return Err(ErasureReject::MalformedEncoding);
        }
        let mut r = Self {
            realm: u64::from_le_bytes(b[0..8].try_into().unwrap()),
            target: u64::from_le_bytes(b[8..16].try_into().unwrap()),
            prev_commits: alloc::vec![[0u8; 32]; n],
            commits: Vec::with_capacity(n),
            pi: Vec::with_capacity(n),
            transcript_tags: Vec::with_capacity(n),
            custodian_pks: alloc::vec![[0u8; PUBLIC_KEY_LEN]; n],
            signatures: alloc::vec![[0u8; SIGNATURE_LEN]; n],
        };
        let mut off = 17;
        for _ in 0..n {
            r.commits.push(b[off..off + 32].try_into().unwrap());
            off += 32;
            let mut row = [Ext5::ZERO; 4];
            for x in &mut row {
                *x = ext5_from_canonical_bytes(&b[off..off + 40])
                    .ok_or(ErasureReject::MalformedEncoding)?;
                off += 40;
            }
            r.pi.push(row);
            r.transcript_tags.push(b[off..off + 32].try_into().unwrap());
            off += 32;
        }
        Ok(r)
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

    /// Full attested binary wire encoding (`17 + 427 N` bytes).
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = self.to_core_bytes();
        let n = self.custodians();
        out.reserve_exact(n * ERASURE_CUSTODIAN_ATTEST_BYTES);
        for c in &self.prev_commits {
            out.extend_from_slice(c);
        }
        for pk in &self.custodian_pks {
            out.extend_from_slice(pk);
        }
        for sig in &self.signatures {
            out.extend_from_slice(sig);
        }
        debug_assert_eq!(out.len(), erasure_receipt_bytes(n));
        out
    }

    /// Parser for a full custodian-attested receipt of any supported `N`.
    pub fn from_bytes(b: &[u8]) -> Result<Self, ErasureReject> {
        let n = Self::header_n(b)?;
        if b.len() != erasure_receipt_bytes(n) {
            return Err(ErasureReject::MalformedEncoding);
        }
        let core_len = erasure_receipt_core_bytes(n);
        let mut r = Self::from_core_bytes(&b[..core_len])?;
        let mut off = core_len;
        for c in &mut r.prev_commits {
            *c = b[off..off + 32].try_into().unwrap();
            off += 32;
        }
        for pk in &mut r.custodian_pks {
            *pk = b[off..off + PUBLIC_KEY_LEN].try_into().unwrap();
            off += PUBLIC_KEY_LEN;
        }
        for sig in &mut r.signatures {
            *sig = b[off..off + SIGNATURE_LEN].try_into().unwrap();
            off += SIGNATURE_LEN;
        }
        debug_assert_eq!(off, b.len());
        Ok(r)
    }

    /// Strict parser distinguishing length/shape errors vs unreduced `Fp61` limbs (for `dark-pcg-custody`).
    pub fn try_from_bytes_strict(b: &[u8]) -> Result<Self, DecodeError> {
        let n = Self::header_n(b).map_err(|_| DecodeError::InvalidLength)?;
        if b.len() != erasure_receipt_bytes(n) {
            return Err(DecodeError::InvalidLength);
        }
        Self::from_bytes(b).map_err(|_| DecodeError::UnreducedElement)
    }

    pub fn verify_algebraic_core_bytes(b: &[u8]) -> Result<Self, ErasureReject> {
        let r = Self::from_core_bytes(b)?;
        r.verify_algebraic_core_only()?;
        Ok(r)
    }

    /// Parses then [`Self::verify_settlement`]s a full attested receipt.
    pub fn verify_bytes(
        b: &[u8],
        scope: &ErasureScope,
        expected_custodians: &[[u8; PUBLIC_KEY_LEN]],
        expected_prev_commits: &[[u8; 32]],
    ) -> Result<Self, ErasureReject> {
        let decoded = DecodedAttestation::decode(b, scope)?;
        decoded.receipt.check_job(scope)?;
        decoded.verify(expected_custodians, expected_prev_commits)?;
        Ok(decoded.receipt)
    }
}
