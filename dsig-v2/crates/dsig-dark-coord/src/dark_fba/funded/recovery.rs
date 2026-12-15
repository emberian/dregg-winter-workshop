//! Branch-specific openings for the cleartext funded auction model.
//! Admission is a trusted transition over authenticated external reserves.
//! Keep this state authoritative and consume the reservation globally on
//! either branch. The wallet never needs the book salt or clearing witness.
//! This is a commitment experiment, not an on-chain proof of issuance.
use super::{DarkFbaClearingCert, FundedBatch, FundedOrder, FundingError, Holdings, Terms};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;

type Word = [u8; 32];

/// Retain only the refund branch. Its salt must be independent of the
/// clearing salt. The owner root is the fixed payee, never a caller choice.
pub struct RefundOpening {
    pub held: Holdings,
    pub expiry: u64,
    pub salt: Word,
}

fn fields(h: &mut Sha256, held: Holdings, expiry: u64) {
    h.update(held.key);
    h.update(held.owner);
    h.update(held.goods.to_le_bytes());
    h.update(held.quote.to_le_bytes());
    h.update(expiry.to_le_bytes());
}

impl RefundOpening {
    fn root(&self, clearing: Word) -> Word {
        let mut h = Sha256::new();
        h.update(b"dreggference/fba/refund/v1");
        h.update(self.salt);
        fields(&mut h, self.held, self.expiry);
        let mut root = Sha256::new();
        root.update(b"dreggference/fba/branches/v1");
        root.update(clearing);
        root.update(h.finalize());
        root.finalize().into()
    }
}

/// Scope must identify the ledger and asset pair. The order-book digest
/// alone omits owners, reserves and deadlines. Bind those in slot order.
fn clearing_digest(scope: Word, book: &FundedBatch, salt: Word, locks: &[FundedOrder]) -> Word {
    let mut h = Sha256::new();
    h.update(b"dreggference/fba/clear/v1");
    h.update(scope);
    h.update(salt);
    h.update(book.root);
    h.update(book.terms.lot.to_le_bytes());
    h.update(book.terms.base.to_le_bytes());
    h.update(book.terms.step.to_le_bytes());
    for lock in locks {
        fields(&mut h, lock.held, lock.expiry);
    }
    h.finalize().into()
}

pub struct CommittedBatch {
    scope: Word,
    clearing: Word,
    live: BTreeMap<Word, Word>,
}

impl CommittedBatch {
    /// Supply fresh independent randomness per lock. Deliver each opening
    /// only to that owner before discarding the admission material.
    pub fn admit(
        scope: Word,
        address: Word,
        salt: Word,
        terms: Terms,
        locks: &[FundedOrder],
        refund_salts: &[Word],
    ) -> Result<(Self, Vec<RefundOpening>), FundingError> {
        if locks.len() != refund_salts.len() {
            return Err(FundingError::InvalidBook);
        }
        let book = FundedBatch::freeze(address, salt, terms, locks)?;
        let clearing = clearing_digest(scope, &book, salt, locks);
        let mut live = BTreeMap::new();
        let mut openings = Vec::with_capacity(locks.len());
        for (lock, &salt) in locks.iter().zip(refund_salts) {
            let opening = RefundOpening {
                held: lock.held,
                expiry: lock.expiry,
                salt,
            };
            live.insert(lock.held.key, opening.root(clearing));
            openings.push(opening);
        }
        Ok((
            Self {
                scope,
                clearing,
                live,
            },
            openings,
        ))
    }

    pub fn recover(&mut self, opening: &RefundOpening, now: u64) -> Result<Holdings, FundingError> {
        let key = opening.held.key;
        if self.live.get(&key) != Some(&opening.root(self.clearing)) {
            return Err(FundingError::SpentOrMissing);
        }
        if now < opening.expiry {
            return Err(FundingError::StillLive);
        }
        self.live.remove(&key);
        Ok(opening.held)
    }

    /// Clearing needs no refund salts. Both branches debit the same live keys.
    pub fn settle(
        &mut self,
        salt: Word,
        terms: Terms,
        locks: &[FundedOrder],
        cert: &DarkFbaClearingCert,
        now: u64,
    ) -> Result<Vec<Holdings>, FundingError> {
        if locks.len() != self.live.len() {
            return Err(FundingError::SpentOrMissing);
        }
        let mut book = FundedBatch::freeze(cert.batch_address, salt, terms, locks)?;
        if clearing_digest(self.scope, &book, salt, locks) != self.clearing {
            return Err(FundingError::InvalidBook);
        }
        let result = book.settle(cert, now)?;
        self.live.clear();
        Ok(result)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::dark_fba::Order;

    fn fixture() -> (Terms, [FundedOrder; 2], DarkFbaClearingCert) {
        let terms = Terms {
            lot: 10,
            base: 100,
            step: 5,
        };
        let locks = [false, true].map(|buy| FundedOrder {
            order: Order {
                buy,
                tick: if buy { 5 } else { 2 },
                quantity: 1,
            },
            held: Holdings {
                key: [3 + buy as u8; 32],
                owner: [5 + buy as u8; 32],
                goods: if buy { 0 } else { 10 },
                quote: if buy { 125 } else { 0 },
            },
            expiry: 20,
        });
        let cert = DarkFbaClearingCert::from_cleared_book(
            [1; 32],
            [2; 32],
            locks.map(|l| l.order).to_vec(),
            vec![1, 1],
            2,
            2,
            1,
        )
        .unwrap();
        (terms, locks, cert)
    }

    fn admitted() -> (CommittedBatch, Vec<RefundOpening>) {
        let (terms, locks, _) = fixture();
        CommittedBatch::admit(
            [9; 32],
            [1; 32],
            [2; 32],
            terms,
            &locks,
            &[[7; 32], [8; 32]],
        )
        .unwrap()
    }

    #[test]
    fn refund_after_book_departure() {
        let (mut batch, mut records) = admitted();
        let mut buyer = records.pop().unwrap();
        assert_eq!(batch.recover(&buyer, 19), Err(FundingError::StillLive));
        buyer.held.quote += 1;
        assert_eq!(batch.recover(&buyer, 20), Err(FundingError::SpentOrMissing));
        buyer.held.quote -= 1;
        assert_eq!(batch.recover(&buyer, 20).unwrap().quote, 125);
        assert_eq!(batch.recover(&buyer, 21), Err(FundingError::SpentOrMissing));
        let (terms, locks, cert) = fixture();
        assert_eq!(
            batch.settle([2; 32], terms, &locks, &cert, 20),
            Err(FundingError::SpentOrMissing)
        );
        assert_eq!(batch.recover(&records[0], 20).unwrap().goods, 10);
    }

    #[test]
    fn clearing_preserves_bound_owners_and_consumes_refunds() {
        let (mut batch, records) = admitted();
        let (terms, locks, cert) = fixture();
        let mut other = locks;
        other[1].held.owner = [55; 32];
        assert_eq!(
            batch.settle([2; 32], terms, &other, &cert, 19),
            Err(FundingError::InvalidBook)
        );
        let issued = batch.settle([2; 32], terms, &locks, &cert, 19).unwrap();
        assert_eq!((issued[1].goods, issued[1].quote), (10, 15));
        for record in records {
            assert_eq!(
                batch.recover(&record, 20),
                Err(FundingError::SpentOrMissing)
            );
        }
    }
}
