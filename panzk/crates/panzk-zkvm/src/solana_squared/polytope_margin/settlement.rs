// SPDX-License-Identifier: AGPL-3.0-or-later
//! A cash-settled portfolio. The funding transaction commits to the signed
//! rows and both beneficiaries. The release reads each finalized partition
//! account in that very transaction, including those whose outcome is failure.
//! A leg statement alone cannot say what another account received.

use dreggference_wire::pool5::DrgPool5Note;
use dsig_realcrypto::mlkem_diversified::{ADDRESS_BYTES, Address};

use super::{Settlement, settle};
use super::super::NATIVE;
use super::super::evidence::{PolytopeEscrow, Proof};
use super::super::partition_market::{MarketKey, Move, Outcome};
use super::super::portfolio::MOST_MARKETS;
use super::super::shielded_amm::Op;
use super::super::shielded_note::{NoteRecord, bytes, pay_to, shield_salt, words};
use super::super::step::{LIMIT, Moves, Root, claims::Claim, tx_of};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Destination {
    Account(Root),
    Note { pool: Root, address: Box<[u8; ADDRESS_BYTES]> },
}

impl Destination {
    pub fn key(&self) -> Root {
        match self {
            Self::Account(k) => *k,
            Self::Note { pool, .. } => *pool,
        }
    }

    fn write(&self, b: &mut Vec<u8>) {
        b.push(u8::from(matches!(self, Self::Note { .. })));
        b.extend(bytes(&self.key()));
        if let Self::Note { address, .. } = self {
            b.extend_from_slice(&address[..]);
        }
    }
}

/// The preimage of the position digest. The old encoding, without payment
/// instructions, can only pay the signing owner. A pool is not a signer.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Position {
    pub salt: Root,
    pub coef: Vec<Vec<i64>>,
    pub prompt: bool,
    /// Claim holder, then refund. The funding signature or note spend
    /// authorizes both, even if one of them will ultimately receive zero.
    pub destinations: Option<[Destination; 2]>,
}

impl Position {
    pub fn digest(&self) -> Root {
        let mut b = bytes(&self.salt).to_vec();
        b.push(u8::from(self.prompt));
        for row in &self.coef {
            b.extend((row.len() as u64).to_le_bytes());
            for n in row {
                b.extend(n.to_le_bytes());
            }
        }
        if let Some(to) = &self.destinations {
            for d in to {
                d.write(&mut b);
            }
            words(&blake3::derive_key("solana-squared polytope position v2", &b))
        } else {
            words(&blake3::derive_key("solana-squared polytope position v1", &b))
        }
    }
}

/// Exactly the original cover preimage. Neither retaining the opening nor
/// recording the result of release changes the address of the deposit.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Cover {
    pub owner: Root,
    pub markets: Vec<Root>,
    pub posted: u64,
    pub separable_collateral: u64,
    pub bands_sets: Option<u64>,
    pub cert_digest: [u8; 32],
    pub position: Root,
}

impl Cover {
    pub fn bytes(&self) -> Vec<u8> {
        let mut b = bytes(&self.owner).to_vec();
        b.extend((self.markets.len() as u32).to_le_bytes());
        for at in &self.markets {
            b.extend(bytes(at));
        }
        b.extend(self.posted.to_le_bytes());
        b.extend(self.separable_collateral.to_le_bytes());
        b.push(u8::from(self.bands_sets.is_some()));
        if let Some(sets) = self.bands_sets {
            b.extend(sets.to_le_bytes());
        }
        b.extend(self.cert_digest);
        b.extend(bytes(&self.position));
        b
    }

    pub fn escrow(&self) -> PolytopeEscrow {
        let cover = words(&blake3::derive_key("solana-squared polytope cover v1", &self.bytes()));
        PolytopeEscrow { cover, posted: self.posted }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Release {
    pub cover: Cover,
    pub position: Position,
}

/// Cash legs in order. Equal account destinations share one receipt and
/// both shielded payments use one pool leg with distinct note commitments.
pub struct Plan {
    pub paid: Settlement,
    /// L1 can credit any address without a leg. Such gifts are the owner's
    /// and never increase the claim or count toward the certified margin.
    pub extra: u64,
    pub accounts: Vec<(Root, u64)>,
    pub pool: Option<Root>,
    pub notes: Vec<DrgPool5Note>,
    pub records: Vec<NoteRecord>,
    pub keys: Vec<Root>,
    pub salt: Root,
}

impl Plan {
    pub fn tx(&self) -> Root {
        tx_of(&self.salt, &[], self.keys.iter().copied())
    }
}

impl Release {
    pub fn plan(&self, inst: &Root, balance: u64, markets: &[(&MarketKey, Option<Outcome>)]) -> Result<Plan, String> {
        let c = &self.cover;
        if c.position != self.position.digest() || c.markets.len() != markets.len() || c.posted >= LIMIT {
            return Err("not the funded polytope position".into());
        }
        let paid = settle(c.posted, &self.position.coef, markets)?;
        let extra = balance.checked_sub(c.posted).filter(|_| balance < LIMIT).ok_or("polytope escrow balance")?;
        let owner_credit = paid.excess_collateral_refund.checked_add(extra).ok_or("polytope refund overflow")?;
        let escrow = c.escrow();
        let default = [Destination::Account(c.owner), Destination::Account(c.owner)];
        let to = self.position.destinations.as_ref().unwrap_or(&default);
        if to[1].key() != c.owner {
            return Err("polytope refund to another owner".into());
        }
        let mut accounts: Vec<(Root, u64)> = vec![];
        let (mut pool, mut notes, mut records) = (None, vec![], vec![]);
        for (i, (d, n)) in to.iter().zip([paid.liability_owed, owner_credit]).enumerate() {
            if n == 0 {
                continue;
            }
            match d {
                Destination::Account(k) => {
                    if let Some((_, total)) = accounts.iter_mut().find(|(key, _)| key == k) {
                        *total = total.checked_add(n).ok_or("polytope credit overflow")?;
                    } else {
                        accounts.push((*k, n));
                    }
                }
                Destination::Note { pool: at, address } => {
                    if pool.replace(*at).is_some_and(|k| k != *at) {
                        return Err("different polytope note pools".into());
                    }
                    // Public shielding, as in Op::Shield. Deterministic records
                    // let every replica reconstruct the wallet's ciphertext.
                    let seed = blake3::derive_key("solana-squared polytope note v1",
                        &[&bytes(inst)[..], &bytes(&escrow.address()), &[i as u8]].concat());
                    let (note, record) = pay_to(&Address(**address), NATIVE, n, &seed)?;
                    notes.push(note);
                    records.push(record);
                }
            }
        }
        let mut keys = vec![escrow.address()];
        keys.extend_from_slice(&c.markets);
        keys.extend(accounts.iter().map(|(k, _)| *k));
        keys.extend(pool);
        let salt = if notes.is_empty() { escrow.closed(paid, extra) } else { shield_salt(&notes, 1) };
        Ok(Plan { paid, extra, accounts, pool, notes, records, keys, salt })
    }

    /// Called only from the batch verifier. It independently verifies each
    /// following partition, signature and shield proof. The transaction hash
    /// fixes order and exits but does not by itself bind individual amounts.
    pub(in super::super) fn check(&self, inst: &Root, claims: &[Claim], proofs: &[Proof]) -> Result<(), String> {
        let escrow = self.cover.escrow();
        let Some(Claim::Leg { tx, key, commitment, moves, before, vk, nonce: 1, slot }) = claims.first() else {
            return Err("polytope escrow is not funded or already settled".into());
        };
        let debit = moves.lamports.unsigned_abs();
        if *vk != escrow.vk() || *key != escrow.address() || *before != escrow.commitment()
            || moves.lamports > 0 || *moves != Moves::lamports(moves.lamports) {
            return Err("wrong polytope debit".into());
        }
        let leg = |i: usize, at: Root, amount: u64| {
            let Some(Claim::Leg { tx: t, key: k, moves: m, slot: s, .. }) = claims.get(i) else { return false };
            t == tx && s == slot && *k == at && *m == Moves::lamports(amount as i64)
        };
        let count = self.cover.markets.len();
        if !(1..=MOST_MARKETS).contains(&count) {
            return Err("polytope market count".into());
        }
        let mut markets = Vec::with_capacity(count);
        for (i, &at) in self.cover.markets.iter().enumerate() {
            let Some(Proof::Partition(p)) = proofs.get(i + 1) else { return Err("missing polytope observation".into()) };
            if !leg(i + 1, at, 0) || !matches!(p.action, Move::Observe) {
                return Err("another market in the polytope settlement".into());
            }
            markets.push((&p.key, p.before.outcome));
        }
        let plan = self.plan(inst, debit, &markets)?;
        if *commitment != escrow.closed(plan.paid, plan.extra) || *tx != plan.tx() {
            return Err("wrong polytope close or transaction".into());
        }
        let mut i = count + 1;
        for (k, n) in &plan.accounts {
            if !leg(i, *k, *n) || !matches!(proofs.get(i), Some(Proof::Signed { .. })) {
                return Err("wrong polytope account receipt".into());
            }
            i += 1;
        }
        if let Some(pool) = plan.pool {
            let Some(Proof::Shielded(p)) = proofs.get(i) else { return Err("missing polytope notes".into()) };
            let amount = plan.notes.iter().try_fold(0u64, |s, n| s.checked_add(n.amount)).ok_or("polytope note sum")?;
            if !leg(i, pool, amount) || !matches!(&p.op, Op::Shield { notes, nonce: 1, .. } if *notes == plan.notes) {
                return Err("wrong polytope notes".into());
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use super::super::super::market_rule::{Bits, Feed, Path, Read, Rule, Stat, Window};
    use super::super::super::partition_key::Basis;
    use dreggference_wire::pool5::pool5_pk_prf;
    use dsig_realcrypto::mlkem_diversified::Wallet;

    #[test]
    fn two_note_credits_are_distinct_bound_and_recoverable() {
        let key = MarketKey {
            basis: Basis::Ranges { cuts: vec![10] }, q: 100, opens: 1, deadline: 5, epoch_slots: 1, hall: None,
            rule: Rule::Path(Path {
                feed: Feed::Solana { chain: [0; 32], address: [4; 32], offset: 0 },
                read: Read::Whole(Bits::word(0)), window: Window { start: 1, every: 1, count: 1 }, stat: Stat::Last,
            }),
        };
        let pool = [4; 4];
        let wallets = [3u8, 5].map(|i| Wallet::from_seed(&[i; 32], &pool5_pk_prf(&[i; 32])));
        let destinations = wallets.each_ref().map(|w| Destination::Note { pool, address: Box::new(w.address(&w.index(&[0; 8])).0) });
        let position = Position { salt: [6; 4], coef: vec![vec![-1, 0]], prompt: true, destinations: Some(destinations) };
        let cover = Cover {
            owner: pool, markets: vec![[8; 4]], posted: 100, separable_collateral: 100,
            bands_sets: None, cert_digest: [2; 32], position: position.digest(),
        };
        let mut release = Release { cover, position };
        let resolved = [(&key, Some(Outcome::Failure))];
        let plan = release.plan(&[1; 4], 100, &resolved).unwrap();
        assert_eq!(plan.pool, Some(pool));
        assert!(plan.accounts.is_empty());
        assert_eq!(plan.records.len(), 2);
        assert_ne!(plan.records[0].cm, plan.records[1].cm);
        for (i, sk) in [3u8, 5].into_iter().enumerate() {
            let owned = plan.records[i].open(&wallets[i], &[sk; 32]).unwrap();
            assert_eq!(owned.note, plan.notes[i]);
            assert_eq!(owned.note.amount, 50);
            assert!(plan.records[1 - i].open(&wallets[i], &[sk; 32]).is_none());
        }
        assert_eq!(plan.tx(), release.plan(&[1; 4], 100, &resolved).unwrap().tx());
        assert!(release.plan(&[1; 4], 99, &resolved).is_err());
        release.position.destinations.as_mut().unwrap().swap(0, 1);
        assert!(release.plan(&[1; 4], 100, &resolved).is_err());
    }
}
