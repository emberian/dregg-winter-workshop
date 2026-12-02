// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Canonical `#![no_std]` verifier for `hfhss` `ErasureReceipt`
//! (`hfhss/crates/dark-pcg-custody/src/verifiable_unlearn.rs` @ `55e916c`).
//!
//! Layout (`ERASURE_RECEIPT_BYTES = 688`, expanded from the earlier `592 B` core by adding three
//! `32 B` per-custodian `transcript_tags` in `55e916c` so zero unverified bytes remain):
//! - `realm: u64` (8 B LE)
//! - `target: u64` (8 B LE)
//! - 3 custodians, each:
//!   - `commit: [u8; 32]` (32 B)
//!   - `pi: [Ext5; 4]` (160 B, 4 x 5 canonical `< P61` LE `u64`s)
//!   - `transcript_tag: [u8; 32]` (32 B)

use alloc::vec::Vec;

use crate::fp::Ext5;
use crate::keccak::TurboShake256;

/// Domain byte matching `hfhss/crates/dark-pcg-custody/src/turboshake.rs::ds::COMMIT`.
pub const DS_COMMIT: u8 = 0x23;

/// Exact binary wire length (`16 + 3 * (32 + 4 * 40 + 32) = 688` bytes).
pub const ERASURE_RECEIPT_BYTES: usize = 16 + 3 * (32 + 4 * 40 + 32);

/// Transcript binding tag over every byte of [`ErasureReceipt`], bit-exact with `hfhss` `55e916c`.
pub fn erasure_transcript_tag(
    id: usize,
    realm: u64,
    target: u64,
    commits: &[[u8; 32]; 3],
    pi: &[[Ext5; 4]; 3],
) -> [u8; 32] {
    let mut h = TurboShake256::new(DS_COMMIT);
    h.absorb(b"hfhss/plastic-memory/erasure-tag/v2")
        .absorb_u64(id as u64)
        .absorb_u64(realm)
        .absorb_u64(target);
    for c in commits {
        h.absorb(c);
    }
    for row in pi {
        for x in row {
            h.absorb(&x.to_bytes());
        }
    }
    h.digest32()
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ErasureReceipt {
    pub realm: u64,
    pub target: u64,
    pub commits: [[u8; 32]; 3],
    pub pi: [[Ext5; 4]; 3],
    pub transcript_tags: [[u8; 32]; 3],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ErasureReject {
    MalformedEncoding,
    TranscriptBinding,
    ValueRelation,
    MacRelation,
    StateMacCheck,
}

impl ErasureReceipt {
    fn sum(&self, k: usize) -> Ext5 {
        self.pi[0][k] + self.pi[1][k] + self.pi[2][k]
    }

    /// Strict verification over EVERY byte of the receipt: rejects all-zero receipts,
    /// duplicate/zero state commits, zero masked state fingerprint, any flipped bit in
    /// `realm`, `target`, `commits`, `pi`, or `transcript_tags`, and any broken value/MAC relation.
    pub fn verify(&self) -> Result<(), ErasureReject> {
        if self.commits.iter().any(|c| *c == [0u8; 32]) {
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
                != erasure_transcript_tag(i, self.realm, self.target, &self.commits, &self.pi)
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

    pub fn opened_state_fingerprint(&self) -> Ext5 {
        self.sum(2)
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(ERASURE_RECEIPT_BYTES);
        out.extend_from_slice(&self.realm.to_le_bytes());
        out.extend_from_slice(&self.target.to_le_bytes());
        for i in 0..3 {
            out.extend_from_slice(&self.commits[i]);
            for k in 0..4 {
                out.extend_from_slice(&self.pi[i][k].to_bytes());
            }
            out.extend_from_slice(&self.transcript_tags[i]);
        }
        debug_assert_eq!(out.len(), ERASURE_RECEIPT_BYTES);
        out
    }

    pub fn from_bytes(b: &[u8]) -> Result<Self, ErasureReject> {
        if b.len() != ERASURE_RECEIPT_BYTES {
            return Err(ErasureReject::MalformedEncoding);
        }
        let realm = u64::from_le_bytes(b[0..8].try_into().unwrap());
        let target = u64::from_le_bytes(b[8..16].try_into().unwrap());
        let mut commits = [[0u8; 32]; 3];
        let mut pi = [[Ext5::ZERO; 4]; 3];
        let mut transcript_tags = [[0u8; 32]; 3];
        let mut off = 16;
        for i in 0..3 {
            commits[i] = b[off..off + 32].try_into().unwrap();
            off += 32;
            for k in 0..4 {
                pi[i][k] = Ext5::from_canonical_bytes(&b[off..off + 40])
                    .ok_or(ErasureReject::MalformedEncoding)?;
                off += 40;
            }
            transcript_tags[i] = b[off..off + 32].try_into().unwrap();
            off += 32;
        }
        Ok(Self {
            realm,
            target,
            commits,
            pi,
            transcript_tags,
        })
    }

    pub fn verify_bytes(b: &[u8]) -> Result<Self, ErasureReject> {
        let r = Self::from_bytes(b)?;
        r.verify()?;
        Ok(r)
    }
}
