// SPDX-License-Identifier: AGPL-3.0-or-later
//! A committee's admission of a batch's slots (Lean `decideLiveSlots`, `cs2_squatter_cannot_block_honest_holder`).
//!
//! Anybody may reserve a slot that names any deposit. A slot is live when its own holder posted its order, `2f + 1` members confirmed it, and
//! no live slot before it names the same deposit. A member confirms what [`verify_bind`] takes alone, so a slot whose holder is not the
//! deposit's is never live and stands in nobody's way.

use std::collections::BTreeSet;

use crate::account::{Market, State};
use crate::bind::{BindPublic, BindWitness, leaf_salt, share_leaf, verify_bind};
use crate::order::MaskedOrderFields;
use crate::{ClearingError, Hash};

/// A slot's order: masked, its basket, the pad's shift, and the root of the shares.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Posted {
    pub masked: Vec<u8>,
    pub basket: (u8, u8),
    pub shift: u32,
    pub shares: Hash,
}

#[derive(Clone, Debug)]
pub struct Slot {
    pub holder: Hash,
    pub deposit: Hash,
    posted: Option<Posted>,
    confirmed: BTreeSet<usize>,
}

/// What a member of the committee holds of a slot: its place, its shares, and the secret it has with the slot's holder.
#[derive(Clone, Copy, Debug)]
pub struct Member {
    pub index: usize,
    pub shares: [u32; 2],
    pub secret: Hash,
}

/// The slots of one batch.
#[derive(Clone, Debug)]
pub struct Slots {
    batch: u64,
    faulty: usize,
    points: Vec<u32>,
    slots: Vec<Slot>,
}

impl Slots {
    /// For a committee with shares at `points`, `faulty` of whom may be corrupt.
    pub fn new(batch: u64, faulty: usize, points: Vec<u32>) -> Result<Self, ClearingError> {
        if points.len() <= 3 * faulty {
            return Err(ClearingError::InvalidMarketConfig);
        }
        Ok(Slots { batch, faulty, points, slots: Vec::new() })
    }

    pub fn reserve(&mut self, holder: Hash, deposit: Hash) -> u32 {
        self.slots.push(Slot { holder, deposit, posted: None, confirmed: BTreeSet::new() });
        self.slots.len() as u32 - 1
    }

    /// The holder's order, whose signature the caller checked. Once: what members confirm is the order they saw.
    pub fn post(&mut self, market: &Market, slot: u32, order: Posted) -> Result<(), ClearingError> {
        MaskedOrderFields::decode(&market.shape, &order.masked)?;
        if order.shift >= market.shape.field.p {
            return Err(ClearingError::InvalidFieldElement);
        }
        let s = self.slots.get_mut(slot as usize).filter(|s| s.posted.is_none()).ok_or(ClearingError::InvalidSlot)?;
        s.posted = Some(order);
        Ok(())
    }

    /// A member confirms a slot: its deposit waits in the account for this batch, the order is the deposit's, and the member's own shares are
    /// those committed.
    pub fn confirm(&mut self, market: &Market, account: &State, slot: u32, member: &Member, w: &BindWitness) -> Result<(), ClearingError> {
        let s = self.slots.get(slot as usize).ok_or(ClearingError::InvalidSlot)?;
        let order = s.posted.as_ref().ok_or(ClearingError::InvalidSlot)?;
        if !account.waits(&s.deposit, self.batch) {
            return Err(ClearingError::NoSuchDeposit);
        }
        let public = BindPublic {
            batch: self.batch,
            slot,
            holder: s.holder,
            masked: order.masked.clone(),
            basket: order.basket,
            shift: order.shift,
            deposit: s.deposit,
            shares: order.shares,
        };
        let leaves = verify_bind(&public, w, market, self.faulty, &self.points)?;
        let own = share_leaf(self.batch, slot, member.index as u32 + 1, member.shares, &leaf_salt(&member.secret, self.batch, slot));
        if leaves.get(member.index) != Some(&own) {
            return Err(ClearingError::BindPolynomialInvalid);
        }
        self.slots[slot as usize].confirmed.insert(member.index);
        Ok(())
    }

    /// The live slots, each with its deposit.
    pub fn live(&self) -> Vec<(u32, Hash)> {
        let mut taken = BTreeSet::new();
        let live = |s: &Slot| s.posted.is_some() && s.confirmed.len() > 2 * self.faulty;
        self.slots.iter().enumerate().filter(|(_, s)| live(s) && taken.insert(s.deposit)).map(|(i, s)| (i as u32, s.deposit)).collect()
    }
}
