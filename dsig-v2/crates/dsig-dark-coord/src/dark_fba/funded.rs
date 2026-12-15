//! Cleartext reference transition for DirectPayout.lean and OrderLock.lean.
//! The caller supplies a frozen, authenticated sequence of locks for one asset
//! pair, terms and clock. The book root binds order data, not funding or owners.
//! A ledger must enforce globally unique lock consumption and atomic issuance.
//! Returned amounts are private inputs to note construction, not public events.

use super::{
    DREGGFERENCE_FBA_MAX_ORDERS, DarkFbaClearingCert, DarkFbaError, Order, compute_book_root,
};
use std::collections::BTreeSet;

pub mod recovery;

#[derive(Clone, Copy, Debug)]
pub struct Terms {
    pub lot: u64,
    pub base: u64,
    pub step: u64,
}

impl Terms {
    // A tick has at most 8 bits and quantity at most 16, so every product fits u128.
    fn quote(self, tick: u8, quantity: u16) -> u128 {
        (self.base as u128 + tick as u128 * self.step as u128) * quantity as u128
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Holdings {
    pub key: [u8; 32],
    pub owner: [u8; 32],
    pub goods: u64,
    pub quote: u64,
}

#[derive(Clone, Copy, Debug)]
pub struct FundedOrder {
    pub order: Order,
    pub held: Holdings,
    pub expiry: u64,
}

#[derive(Debug, PartialEq, Eq)]
pub enum FundingError {
    InvalidBook,
    DuplicateKey,
    WrongReserve,
    InvalidCertificate(DarkFbaError),
    SpentOrMissing,
    Expired,
    StillLive,
    AmountOverflow,
    Imbalance,
}

pub struct FundedBatch {
    address: [u8; 32],
    root: [u8; 32],
    terms: Terms,
    slots: Vec<Option<FundedOrder>>,
}

impl FundedBatch {
    pub fn freeze(
        address: [u8; 32],
        salt: [u8; 32],
        terms: Terms,
        locks: &[FundedOrder],
    ) -> Result<Self, FundingError> {
        if locks.is_empty() || locks.len() > DREGGFERENCE_FBA_MAX_ORDERS {
            return Err(FundingError::InvalidBook);
        }
        let mut keys = BTreeSet::new();
        let mut packed = Vec::with_capacity(3 * locks.len());
        for &FundedOrder { order, held, .. } in locks {
            if !keys.insert(held.key) {
                return Err(FundingError::DuplicateKey);
            }
            packed.extend_from_slice(
                &order
                    .to_wire_bytes()
                    .map_err(|_| FundingError::InvalidBook)?,
            );
            let reserve = if order.buy {
                (0, terms.quote(order.tick, order.quantity))
            } else {
                (order.quantity as u128 * terms.lot as u128, 0)
            };
            if reserve != (held.goods as u128, held.quote as u128) {
                return Err(FundingError::WrongReserve);
            }
        }
        Ok(Self {
            address,
            root: compute_book_root(&address, locks.len() as u16, &salt, &packed),
            terms,
            slots: locks.iter().copied().map(Some).collect(),
        })
    }

    pub fn recover(&mut self, slot: usize, now: u64) -> Result<Holdings, FundingError> {
        let entry = self
            .slots
            .get_mut(slot)
            .ok_or(FundingError::SpentOrMissing)?;
        let lock = entry.ok_or(FundingError::SpentOrMissing)?;
        if now < lock.expiry {
            return Err(FundingError::StillLive);
        }
        *entry = None;
        Ok(lock.held)
    }

    /// All slots must still be live. Stage outputs before consuming any lock.
    pub fn settle(
        &mut self,
        cert: &DarkFbaClearingCert,
        now: u64,
    ) -> Result<Vec<Holdings>, FundingError> {
        if self.address != cert.batch_address
            || self.root != cert.book_root
            || self.slots.len() != cert.orders.len()
        {
            return Err(FundingError::InvalidBook);
        }
        cert.verify().map_err(FundingError::InvalidCertificate)?;
        let mut issued = Vec::with_capacity(self.slots.len());
        for (i, entry) in self.slots.iter().enumerate() {
            let FundedOrder {
                order,
                held,
                expiry,
            } = entry.ok_or(FundingError::SpentOrMissing)?;
            if now >= expiry {
                return Err(FundingError::Expired);
            }
            if cert.orders[i] != order {
                return Err(FundingError::InvalidBook);
            }
            // The dual sets priority. Price sets consideration. Zero fills
            // multiply the empty-book price sentinel by zero.
            let fill = cert.fills[i];
            let quote = u64::try_from(self.terms.quote(cert.price, fill))
                .map_err(|_| FundingError::AmountOverflow)?;
            let goods = self
                .terms
                .lot
                .checked_mul(fill.into())
                .ok_or(FundingError::AmountOverflow)?;
            let (goods, quote) = if order.buy {
                (
                    goods,
                    held.quote
                        .checked_sub(quote)
                        .ok_or(FundingError::Imbalance)?,
                )
            } else {
                (
                    held.goods
                        .checked_sub(goods)
                        .ok_or(FundingError::Imbalance)?,
                    quote,
                )
            };
            issued.push(Holdings {
                goods,
                quote,
                ..held
            });
        }
        fn total(items: impl Iterator<Item = Holdings>) -> (u128, u128) {
            items.fold((0, 0), |(g, q), h| {
                (g + h.goods as u128, q + h.quote as u128)
            })
        }
        if total(self.slots.iter().flatten().map(|o| o.held)) != total(issued.iter().copied()) {
            return Err(FundingError::Imbalance);
        }
        self.slots.fill(None);
        Ok(issued)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn funded_output_overflow_leaves_every_reserve_recoverable() {
        let terms = Terms {
            lot: 1,
            base: 1 << 63,
            step: 1,
        };
        let locks = [0u8, 1, 2].map(|i| {
            let buy = i != 2;
            FundedOrder {
                order: Order {
                    buy,
                    tick: if buy { 5 } else { 2 },
                    quantity: if buy { 1 } else { 2 },
                },
                held: Holdings {
                    key: [i; 32],
                    owner: [i + 10; 32],
                    goods: if buy { 0 } else { 2 },
                    quote: if buy { terms.base + 5 } else { 0 },
                },
                expiry: 5,
            }
        });
        let mut batch = FundedBatch::freeze([1; 32], [2; 32], terms, &locks).unwrap();
        let cert = DarkFbaClearingCert::from_cleared_book(
            [1; 32],
            [2; 32],
            locks.map(|l| l.order).to_vec(),
            vec![1, 1, 2],
            2,
            2,
            2,
        )
        .unwrap();
        assert_eq!(batch.settle(&cert, 4), Err(FundingError::AmountOverflow));
        for (i, lock) in locks.iter().enumerate() {
            assert_eq!(batch.recover(i, 5), Ok(lock.held));
        }
    }
}
