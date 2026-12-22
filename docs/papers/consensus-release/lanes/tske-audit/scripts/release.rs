//! Release of a slot key: one signed message per validator, bound to the
//! block and certificate that decided the slot; public verification of each
//! share against the commitments made at generation; exact combination.
use crate::dkg::share_leaf;
use crate::field::{Fp, add, fp_dot, fp_sub, mul};
use crate::kem::key_valid;
use crate::params::{KN, Q_BITS, Seat};
use crate::pool::PoolPublic;
use crate::ring::{PolyVec, all_reduced, flat, pack_bits, pack_fq, packed_len, vec_from_flat};
use crate::shamir::fp_poly_eval;
use crate::sig::{SIG_LEN, SigningKey};
use crate::validator::ShareBook;
use pqtr_core::merkle::Path;
use pqtr_core::{Hash, keccak};
use std::collections::BTreeMap;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Release {
    /// `Setup::id` of the pool.
    pub pool: Hash,
    /// Index of the slot in the pool.
    pub slot: u32,
    pub seat: Seat,
    /// The decided block that realises the slot, and its commit certificate.
    pub block: Hash,
    pub cert: Hash,
    pub share: Vec<u32>,
    pub path: Path,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SignedRelease {
    pub rel: Release,
    pub sig: Vec<u8>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ReleaseError {
    Shape,
    Signature,
    /// The validator posted no share commitment at generation.
    NoCommitment,
    /// The share is not the one committed, or the committed one is not on
    /// the key's sharing.
    Share,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CombineError {
    TooFew {
        valid: usize,
        need: usize,
    },
    /// 2f+1 verified shares interpolate to a key that fails the norm check.
    /// Generation soundness rules this out.
    InvalidKey,
}

impl Release {
    pub fn digest(&self) -> Hash {
        let mut enc = vec![];
        enc.extend(self.slot.to_le_bytes());
        enc.extend(self.seat.to_le_bytes());
        enc.extend(self.block);
        enc.extend(self.cert);
        enc.extend((self.share.len() as u32).to_le_bytes());
        pack_bits(self.share.iter().copied(), 32, &mut enc);
        enc.extend(self.path.index.to_le_bytes());
        self.path.siblings.iter().for_each(|h| enc.extend(h));
        keccak(&[b"pqtr/tske/v1/release", &self.pool, &enc])
    }
}

impl SignedRelease {
    /// Bytes on the wire. The signature is listed separately because a
    /// release that rides in a signed vote extension shares the vote's.
    pub fn wire_len(&self) -> (usize, usize) {
        let r = &self.rel;
        (
            32 + 4 + 2 + 64 + packed_len(r.share.len(), Q_BITS) + 5 + 32 * r.path.siblings.len(),
            SIG_LEN,
        )
    }
}

impl ShareBook {
    /// Sign and hand out the share of `slot`, removing it from the book.
    pub fn release(
        &mut self,
        key: &SigningKey,
        slot: usize,
        block: Hash,
        cert: Hash,
    ) -> Option<SignedRelease> {
        let mut share = self.shares.remove(&slot)?;
        let rel = Release {
            pool: self.setup.id,
            slot: slot as u32,
            seat: self.seat,
            block,
            cert,
            share: std::mem::take(&mut share.s),
            path: share.path.clone(),
        };
        let sig = key.sign(&rel.digest());
        Some(SignedRelease { rel, sig })
    }

    /// Destroy the share of a slot that can no longer be released.
    pub fn erase(&mut self, slot: usize) {
        self.shares.remove(&slot);
    }
}

/// The signature is the seat's, and the share is the one the seat committed
/// to at generation and lies on the key's sharing.
pub fn verify_release(pp: &PoolPublic, r: &SignedRelease) -> Result<(), ReleaseError> {
    let setup = &pp.setup;
    let rel = &r.rel;
    let b = rel.slot as usize;
    if rel.pool != setup.id
        || b >= setup.slots.len()
        || rel.seat as usize >= setup.n
        || rel.share.len() != KN
        || !all_reduced(&rel.share)
    {
        return Err(ReleaseError::Shape);
    }
    if !setup.roster[rel.seat as usize].verify(&rel.digest(), &r.sig) {
        return Err(ReleaseError::Signature);
    }
    let root = pp
        .share_roots
        .get(&rel.seat)
        .ok_or(ReleaseError::NoCommitment)?;
    // The mask share is not sent: it is whatever makes the fingerprint hold,
    // and the commitment fixed it before the fingerprint challenge existed.
    let psi: Fp = fp_poly_eval(&pp.psi[b], setup.domain.points[rel.seat as usize]);
    let mu = fp_sub(&psi, &fp_dot(&pp.rho2[b], &rel.share));
    let leaf = share_leaf(setup, b, rel.seat, &rel.share, &mu);
    if rel.path.index != rel.slot || !rel.path.verify(root, setup.slots.len() as u32, leaf) {
        return Err(ReleaseError::Share);
    }
    Ok(())
}

/// Reconstruct the slot key from any 2f+1 verified releases. Releases that
/// fail verification are ignored; the result does not depend on which valid
/// ones are present.
pub fn combine(
    pp: &PoolPublic,
    slot: usize,
    releases: &[SignedRelease],
) -> Result<PolyVec, CombineError> {
    let setup = &pp.setup;
    let mut valid: BTreeMap<Seat, &Release> = BTreeMap::new();
    for r in releases {
        if r.rel.slot as usize == slot
            && !valid.contains_key(&r.rel.seat)
            && verify_release(pp, r).is_ok()
        {
            valid.insert(r.rel.seat, &r.rel);
        }
    }
    let need = setup.d + 1;
    if valid.len() < need {
        return Err(CombineError::TooFew {
            valid: valid.len(),
            need,
        });
    }
    let seats: Vec<Seat> = valid.keys().copied().take(need).collect();
    let lambda = setup.domain.lagrange_at_zero(&seats);
    let mut s = vec![0u32; KN];
    for (seat, l) in seats.iter().zip(&lambda) {
        for (acc, x) in s.iter_mut().zip(&valid[seat].share) {
            *acc = add(*acc, mul(*l, *x));
        }
    }
    let s = vec_from_flat(&s);
    if key_valid(&pp.public_key(slot), &s) {
        Ok(s)
    } else {
        Err(CombineError::InvalidKey)
    }
}

/// A public random value from a released key. Nobody with fewer than 2f+1
/// shares can predict it, and the dealers fixed their contributions before
/// any of them saw another's.
pub fn beacon(pp: &PoolPublic, slot: usize, s: &PolyVec) -> Hash {
    let mut packed = vec![];
    pack_fq(&flat(s).collect::<Vec<_>>(), &mut packed);
    keccak(&[
        b"pqtr/tske/v1/beacon",
        &pp.setup.id,
        &pp.public_key(slot).digest,
        &packed,
    ])
}
