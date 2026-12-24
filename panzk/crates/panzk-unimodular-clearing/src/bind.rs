// SPDX-License-Identifier: AGPL-3.0-or-later
//! What a deposit is for, and that a slot's order is its deposit's.
//!
//! A deposit is a `DRGPOOL5` note whose tag is the digest of its [`Terms`] (Lean `UnimodularPool5.termsTag`): one commitment has one order,
//! one holder and one owner (`one_opening`). A slot of a batch names a deposit and has a masked order, whose mask is shared among the
//! committee. [`verify_bind`] says that they belong together.

use dreggference_wire::pool5::DrgPool5Note;
use dsig_field::keccak::{TurboShake256, shake256_parts};

use crate::account::Market;
use crate::order::MaskedOrderFields;
use crate::unimodular::BasketShape;
use crate::{ClearingError, Hash};

const DOMAIN: u8 = 0x1f;

pub(crate) fn hash(parts: &[&[u8]]) -> Hash {
    let mut h = TurboShake256::new(DOMAIN);
    parts.iter().for_each(|p| {
        h.absorb(p);
    });
    h.digest32()
}

/// What a deposit is for: one order of one batch of one market.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Terms {
    /// [`Market::id`].
    pub market: Hash,
    pub batch: u64,
    /// The pad that hides a fill at the margin until the batch is opened.
    pub pad: u32,
    /// The limit, as a level of the market's table.
    pub limit: u64,
    pub lots: u64,
    pub sell: bool,
    /// The first and the last good of the basket.
    pub basket: (u8, u8),
    /// Whose slot the order may be in.
    pub holder: Hash,
    /// Who takes out what the order comes to.
    pub owner: Hash,
    pub salt_money: [u8; 24],
    pub salt_goods: [u8; 24],
}

impl Terms {
    pub const BYTES: usize = 184;

    /// Lean `Terms.words`. The basket is beside the side: that of the one good of a market of one is zero.
    pub fn to_bytes(&self) -> [u8; Self::BYTES] {
        let side = u64::from(self.sell) | u64::from(self.basket.0) << 8 | u64::from(self.basket.1) << 16;
        let (mut out, mut at) = ([0; Self::BYTES], 0);
        let mut put = |b: &[u8]| {
            out[at..at + b.len()].copy_from_slice(b);
            at += b.len();
        };
        put(&self.market);
        [self.batch, u64::from(self.pad), self.limit, self.lots, side].iter().for_each(|w| put(&w.to_le_bytes()));
        [&self.holder, &self.owner].iter().for_each(|h| put(*h));
        [&self.salt_money, &self.salt_goods].iter().for_each(|s| put(*s));
        out
    }

    /// The tag of the deposit's note (Lean `termsTag`).
    pub fn tag(&self) -> Hash {
        hash(&[b"pqtr/settle/T/v1", &self.to_bytes()])
    }

    pub fn shape(&self) -> BasketShape {
        BasketShape::IntervalBasket { start: self.basket.0.into(), end: self.basket.1.into() }
    }

    /// The deposit's note.
    pub fn note(&self, asset: Hash, amount: u64, salt: [u8; 24]) -> DrgPool5Note {
        DrgPool5Note { asset_id: asset, amount, owner_root: self.owner, app_tag: self.tag(), salt }
    }
}

/// A deposit's nullifier in one deployment (Lean `settleNullifier`), for a receiver that keeps a list of those that left and no table of
/// those that are in (`nullifier_tells_exits`).
pub fn settle_nullifier(commitment: &Hash, scope: &Hash) -> Hash {
    hash(&[b"pqtr/settle/nf/v1", commitment, scope])
}

/// The root of a list's 4-ary tree, padded with zeros.
pub fn root4(leaves: &[Hash]) -> Hash {
    const ZERO: Hash = [0; 32];
    let mut row = leaves.to_vec();
    while row.len() > 1 {
        row = row
            .chunks(4)
            .map(|c| {
                let at = |i: usize| c.get(i).unwrap_or(&ZERO);
                hash(&[b"pqtr/pool5/node4/v1", at(0), at(1), at(2), at(3)])
            })
            .collect();
    }
    row.first().copied().unwrap_or(ZERO)
}

/// The salt of a member's leaf, from the secret the slot's holder shares with it.
pub fn leaf_salt(shared: &Hash, batch: u64, slot: u32) -> [u8; 24] {
    let mut out = [0; 24];
    shake256_parts(&[b"pqtr/frel/v2/settle-salt", shared, &batch.to_le_bytes(), &slot.to_le_bytes()], &mut out);
    out
}

/// A member's leaf: its shares of the order's mask and of the pad's. Members count from one.
pub fn share_leaf(batch: u64, slot: u32, member: u32, shares: [u32; 2], salt: &[u8; 24]) -> Hash {
    hash(&[
        b"pqtr/settle/leaf/v1",
        &batch.to_le_bytes(),
        &slot.to_le_bytes(),
        &member.to_le_bytes(),
        &shares[0].to_le_bytes(),
        &shares[1].to_le_bytes(),
        salt,
    ])
}

/// A slot with its order, as everybody sees it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BindPublic {
    pub batch: u64,
    pub slot: u32,
    pub holder: Hash,
    /// The masked order.
    pub masked: Vec<u8>,
    pub basket: (u8, u8),
    /// The pad less its mask.
    pub shift: u32,
    pub deposit: Hash,
    /// [`root4`] of the members' leaves.
    pub shares: Hash,
}

/// The deposit's opening, the polynomials the masks are shared by, constant term first, and the leaves' salts.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BindWitness {
    pub asset: Hash,
    pub amount: u64,
    pub terms: Terms,
    pub salt: [u8; 24],
    pub order: Vec<u32>,
    pub pad: Vec<u32>,
    pub salts: Vec<[u8; 24]>,
}

/// Check that a slot's masked order is its deposit's, that the deposit holds what the order may cost, and that the slot is the deposit's own
/// holder's: the leaves of the members at `points`, `faulty` of whom may be corrupt.
pub fn verify_bind(p: &BindPublic, w: &BindWitness, market: &Market, faulty: usize, points: &[u32]) -> Result<Vec<Hash>, ClearingError> {
    market.validate()?;
    let (field, t) = (market.shape.field, &w.terms);
    if points.len() <= 2 * faulty || w.salts.len() != points.len() || p.shift >= field.p {
        return Err(ClearingError::InvalidMarketConfig);
    }
    if t.market != market.id() || t.batch != p.batch || t.basket != p.basket || t.pad >= field.p {
        return Err(ClearingError::BindOrderMismatch);
    }
    if t.note(w.asset, w.amount, w.salt).commitment() != p.deposit {
        return Err(ClearingError::InvalidNoteOpening);
    }
    if [&w.order, &w.pad].iter().any(|c| c.is_empty() || c.len() > faulty + 1) {
        return Err(ClearingError::BindPolynomialInvalid);
    }
    let mut leaves = Vec::with_capacity(points.len());
    for (i, &x) in points.iter().enumerate() {
        if x == 0 || x >= field.p || points[..i].contains(&x) {
            return Err(ClearingError::InvalidFieldElement);
        }
        let shares = [field.eval_poly(&w.order, x)?, field.eval_poly(&w.pad, x)?];
        leaves.push(share_leaf(p.batch, p.slot, i as u32 + 1, shares, &w.salts[i]));
    }
    if root4(&leaves) != p.shares {
        return Err(ClearingError::BindPolynomialInvalid);
    }
    let mask = market.shape.unpack_fields(w.order[0])?;
    let masked = MaskedOrderFields::decode(&market.shape, &p.masked)?;
    if masked.invert_with_mask(&market.shape, &mask)? != (t.limit, t.lots, t.sell) || field.add(p.shift, w.pad[0]) != t.pad {
        return Err(ClearingError::BindOrderMismatch);
    }
    let (asset, span, amount) = market.collateral(t)?;
    if (market.note_asset(asset, span), amount) != (w.asset, w.amount) {
        return Err(ClearingError::CollateralMismatch);
    }
    if t.holder != p.holder {
        return Err(ClearingError::SlotHolderMismatch);
    }
    Ok(leaves)
}
