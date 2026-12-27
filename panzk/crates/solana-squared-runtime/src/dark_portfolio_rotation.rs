// SPDX-License-Identifier: AGPL-3.0-or-later
//! Post-admission portfolio clearing for a locked window. The input index
//! comes from the authoritative unspent escrow set. Membership is checked
//! against the actual Pool5 tree. The caller must authenticate the lock,
//! spend authorizations, batch clock and global nullifiers at admission.
//! Private witnesses must stay inside the prover.
#![forbid(unsafe_code)]

use dreggference_wire::pool_spend::quad_path_root;
use dreggference_wire::pool5::{DrgPool5Note, SparsePool5Tree};
use panzk_zkvm::solana_squared::compact_dark_order::{CompactMarket, Hash, OrderTerms};
use panzk_zkvm::solana_squared::dark_portfolio_rotation::{
    DarkPortfolioIntent, LaunchAccount, LaunchSnapshot, Leg, PortfolioSettlement, RotationBook, VenueFill,
    solve_coupled_multi_venue_clearing,
};
use panzk_zkvm::solana_squared::flow_curve::FlowSide;
use panzk_zkvm::solana_squared::flow_keeper::{FlowLadder, clearing_fee};
use panzk_zkvm::solana_squared::shielded_note::hash32;
use std::collections::{BTreeMap, BTreeSet};

pub enum Venue<V> {
    Compact {
        market: CompactMarket,
        ladder: FlowLadder,
        peers: Vec<OrderTerms>,
    },
    Launch(V),
}

/// Use as the type parameter of a window with only compact books.
pub enum PeerOnly {}
impl LaunchAccount for PeerOnly {
    fn snapshot(&self) -> Result<LaunchSnapshot, String> {
        match *self {}
    }
    fn after_rotation(&self, _: u64, _: &Leg, _: &VenueFill) -> Result<Self, String> {
        match *self {}
    }
}

fn books<V: LaunchAccount>(venues: &[Venue<V>]) -> Result<Vec<RotationBook<'_>>, String> {
    venues
        .iter()
        .map(|v| {
            Ok(match v {
                Venue::Compact { market, ladder, peers } => RotationBook::Compact {
                    market: *market,
                    ladder: *ladder,
                    peers,
                },
                Venue::Launch(v) => RotationBook::Launch(Box::new(v.snapshot()?)),
            })
        })
        .collect()
}

/// Separate sponsor principal, charged on submission even on a price miss.
/// The trader can fund a launch rotation with only the asset being sold.
pub fn sponsor_note<V>(
    p: &DarkPortfolioIntent,
    venues: &[Venue<V>],
    owner: Hash,
    salt: [u8; 24],
) -> Result<Option<DrgPool5Note>, String> {
    if p.legs.len() != venues.len() {
        return Err("wrong rotation book count".into());
    }
    let mut due = 0u64;
    for (l, v) in p.legs.iter().zip(venues) {
        if matches!(v, Venue::Launch(_)) && l.side == FlowSide::Buy {
            due = due
                .checked_add(clearing_fee(l.lots, false).ok_or("launch fee overflow")?)
                .ok_or("launch fee overflow")?;
        }
    }
    Ok((due > 0).then(|| DrgPool5Note {
        app_tag: hash32(b"DRGROTATE/FEE/v1", &[&p.escrow_tag()]),
        ..DrgPool5Note::standard([0; 32], due, owner, salt)
    }))
}

/// The committee can freeze this book with only admitted commitments.
pub fn compact_lock(market: CompactMarket, ladder: FlowLadder, escrows: &[Hash]) -> Hash {
    let mut bytes = Vec::new();
    bytes.extend(market.digest());
    for x in [ladder.base, ladder.step, ladder.size, escrows.len() as u64] {
        bytes.extend(x.to_le_bytes());
    }
    bytes.extend(escrows.as_flattened());
    hash32(b"DRGROTATE/BOOK/v1", &[&bytes])
}

/// Bind the actual schedule as well as the venue's own batch identifier.
pub fn launch_lock(s: &LaunchSnapshot) -> Hash {
    let mut bytes = Vec::new();
    bytes.extend(s.market.digest());
    bytes.extend(s.batch_id);
    bytes.extend(s.sol_reserve.to_le_bytes());
    bytes.extend(s.token_reserve.to_le_bytes());
    for t in &s.ticks {
        bytes.extend(t.price.to_le_bytes());
        bytes.extend(t.capacity.into.to_le_bytes());
        bytes.extend(t.capacity.out.to_le_bytes());
    }
    hash32(b"DRGROTATE/CURVE/v1", &[&bytes])
}

/// Before opening, freeze this digest with the consensus-authenticated
/// batch. No leg limits, peer openings or payout salts are needed here.
pub fn sealed_window_digest(epoch: u64, tag: Hash, books: &[Hash], sponsor_cm: Option<Hash>) -> Hash {
    hash32(
        b"DRGROTATE/LOCK/v1",
        &[&epoch.to_le_bytes(), &tag, &sponsor_cm.unwrap_or([0; 32]), books.as_flattened()],
    )
}

fn lock_digest(epoch: u64, p: &DarkPortfolioIntent, books: &[RotationBook<'_>], sponsor: Option<DrgPool5Note>) -> Hash {
    let ids: Vec<_> = books
        .iter()
        .map(|b| match b {
            RotationBook::Compact { market, ladder, peers } => {
                let escrows: Vec<_> = peers.iter().map(|t| t.escrow_note(market).commitment()).collect();
                compact_lock(*market, *ladder, &escrows)
            }
            RotationBook::Launch(s) => launch_lock(s),
        })
        .collect();
    sealed_window_digest(epoch, p.escrow_tag(), &ids, sponsor.map(|n| n.commitment()))
}

/// Recompute the same digest from private openings.
pub fn window_digest<V: LaunchAccount>(
    epoch: u64,
    p: &DarkPortfolioIntent,
    venues: &[Venue<V>],
    sponsor: Option<DrgPool5Note>,
) -> Result<Hash, String> {
    Ok(lock_digest(epoch, p, &books(venues)?, sponsor))
}

/// A tree and its authenticated index, including already consumed commitments.
/// Output positions refer to the same append-only tree as the inputs.
pub struct RotationPool {
    tree: SparsePool5Tree,
    live: BTreeMap<Hash, u32>,
    spent: BTreeSet<Hash>,
    fees: u64,
}

impl RotationPool {
    pub fn from_admitted(tree: SparsePool5Tree, live: BTreeMap<Hash, u32>, spent: BTreeSet<Hash>, fees: u64) -> Result<Self, String> {
        if live.keys().any(|cm| spent.contains(cm)) || live.len() + spent.len() != tree.len() as usize {
            return Err("inconsistent rotation note index".into());
        }
        let s = Self { tree, live, spent, fees };
        for cm in s.live.keys() {
            s.check_input(cm)?;
        }
        Ok(s)
    }

    pub fn tree(&self) -> &SparsePool5Tree {
        &self.tree
    }
    pub fn unspent(&self) -> &BTreeMap<Hash, u32> {
        &self.live
    }
    pub fn spent(&self) -> &BTreeSet<Hash> {
        &self.spent
    }
    pub fn fees(&self) -> u64 {
        self.fees
    }

    fn check_input(&self, cm: &Hash) -> Result<(), String> {
        let index = self.live.get(cm).ok_or("missing or spent rotation note")?;
        let (path, root) = self.tree.opening(*index).ok_or("bad rotation note position")?;
        if quad_path_root(cm, &path) != root {
            return Err("incorrect rotation note opening".into());
        }
        Ok(())
    }

    /// Install every book, note and fee change together. All fallible work,
    /// including the last tree append and a possible LP opening, precedes
    /// the first mutation of an authoritative object.
    pub fn settle_locked<V: LaunchAccount>(
        &mut self,
        lock: Hash,
        epoch: u64,
        p: &DarkPortfolioIntent,
        venues: &mut [Venue<V>],
        sponsor: Option<DrgPool5Note>,
    ) -> Result<PortfolioSettlement, String> {
        let view = books(venues)?;
        if lock_digest(epoch, p, &view, sponsor) != lock {
            return Err("rotation differs from locked batch".into());
        }
        let outcome = solve_coupled_multi_venue_clearing(p, &view)?;
        let (owner, salt) = sponsor.map_or(([0; 32], [0; 24]), |n| (n.owner_root, n.salt));
        if sponsor != sponsor_note(p, venues, owner, salt)? {
            return Err("incorrect launch fee funding".into());
        }
        let fees = self
            .fees
            .checked_add(sponsor.map_or(0, |n| n.amount))
            .ok_or("rotation fee overflow")?;
        let mut consume = BTreeSet::new();
        for cm in p
            .inputs
            .iter()
            .chain(sponsor.iter())
            .map(DrgPool5Note::commitment)
            .chain(outcome.peers.iter().map(|e| e.escrow))
        {
            self.check_input(&cm)?;
            if !consume.insert(cm) {
                return Err("repeated rotation spend".into());
            }
        }

        let mut replacements = Vec::new();
        if let Some(fills) = &outcome.fills {
            for (i, v) in venues.iter().enumerate() {
                if let Venue::Launch(account) = v {
                    replacements.push((i, account.after_rotation(epoch, &p.legs[i], &fills[i])?));
                }
            }
        }
        let mut next = self.tree.clone();
        let mut minted = BTreeMap::new();
        for n in outcome.notes.iter().chain(outcome.peers.iter().flat_map(|e| &e.payouts)) {
            let cm = n.commitment();
            if self.live.contains_key(&cm) || self.spent.contains(&cm) || minted.insert(cm, next.len()).is_some() {
                return Err("duplicate portfolio or peer payout".into());
            }
            next.insert(cm).ok_or("rotation exceeds note tree capacity")?;
        }

        for (i, v) in replacements {
            venues[i] = Venue::Launch(v);
        }
        if outcome.fills.is_some() {
            for v in venues {
                if let Venue::Compact { peers, .. } = v {
                    peers.clear();
                }
            }
        }
        self.tree = next;
        self.fees = fees;
        for cm in consume {
            self.live.remove(&cm);
            self.spent.insert(cm);
        }
        self.live.extend(minted);
        Ok(outcome)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use panzk_zkvm::solana_squared::compact_dark_order::{BatchBorder, KeeperMintCap, OrderWitness};
    use panzk_zkvm::solana_squared::dark_portfolio_rotation::{CrossRate, CurveBorder, OUTPUTS};
    use panzk_zkvm::solana_squared::flow_curve::FlowSide::{Buy, Sell};
    use panzk_zkvm::solana_squared::flow_keeper::GRAINS;

    fn market(id: u8) -> CompactMarket {
        CompactMarket {
            money: [0; 32],
            venue: [id + 20; 32],
            goods: [id; 32],
        }
    }

    fn intent(rate: u64) -> DarkPortfolioIntent {
        let mut p = DarkPortfolioIntent {
            batch_id: [3; 32],
            inputs: vec![DrgPool5Note::standard(market(1).goods, GRAINS, [4; 32], [5; 24])],
            legs: vec![
                Leg {
                    market: market(1),
                    side: Sell,
                    lots: 1,
                    limit_tick: 0,
                },
                Leg {
                    market: market(2),
                    side: Buy,
                    lots: 2,
                    limit_tick: 127,
                },
            ],
            cross: CrossRate {
                source: 0,
                target: 1,
                numerator: rate,
                denominator: 1,
            },
            min_sol_change: 0,
            owner_root: [4; 32],
            salts: std::array::from_fn(|i| [10 + i as u8; 24]),
        };
        p.inputs[0].app_tag = p.escrow_tag();
        p
    }

    fn pool(depth: usize, notes: &[DrgPool5Note]) -> RotationPool {
        let mut tree = SparsePool5Tree::new(depth).unwrap();
        let mut live = BTreeMap::new();
        for n in notes {
            let cm = n.commitment();
            live.insert(cm, tree.insert(cm).unwrap().0);
        }
        RotationPool::from_admitted(tree, live, BTreeSet::new(), 0).unwrap()
    }

    struct TestCurve {
        id: u8,
        fail: bool,
        step: u8,
    }

    impl LaunchAccount for TestCurve {
        fn snapshot(&self) -> Result<LaunchSnapshot, String> {
            Ok(LaunchSnapshot {
                market: market(self.id),
                batch_id: [self.id + self.step; 32],
                sol_reserve: 20000,
                token_reserve: 20000,
                ticks: std::array::from_fn(|i| CurveBorder {
                    price: if self.id == 1 { 14 } else { 7 },
                    capacity: if i < 64 {
                        BatchBorder { out: 1000, into: 0 }
                    } else {
                        BatchBorder { into: 1000, out: 0 }
                    },
                }),
            })
        }

        fn after_rotation(&self, _: u64, _: &Leg, _: &VenueFill) -> Result<Self, String> {
            if self.fail {
                return Err("failed second graduation".into());
            }
            Ok(Self {
                id: self.id,
                step: self.step + 1,
                fail: false,
            })
        }
    }

    fn pair(fail: bool) -> [Venue<TestCurve>; 2] {
        [
            Venue::Launch(TestCurve {
                id: 1,
                fail: false,
                step: 0,
            }),
            Venue::Launch(TestCurve { id: 2, fail, step: 0 }),
        ]
    }

    #[test]
    fn opening_reproduces_a_commitment_only_lock_and_detects_changed_quotes() {
        let p = intent(2);
        let venues = pair(false);
        let fee = sponsor_note(&p, &venues, [52; 32], [6; 24]).unwrap();
        let [Venue::Launch(a), Venue::Launch(b)] = &venues else {
            panic!("launch pair")
        };
        let mut snapshot = a.snapshot().unwrap();
        let mut ids = [launch_lock(&snapshot), launch_lock(&b.snapshot().unwrap())];
        let frozen = sealed_window_digest(8, p.inputs[0].app_tag, &ids, fee.map(|n| n.commitment()));
        assert_eq!(frozen, window_digest(8, &p, &venues, fee).unwrap());
        snapshot.ticks[63].capacity.out -= 1;
        ids[0] = launch_lock(&snapshot);
        assert_ne!(
            frozen,
            sealed_window_digest(8, p.inputs[0].app_tag, &ids, fee.map(|n| n.commitment()))
        );
    }

    #[test]
    fn failure_in_second_book_or_late_append_rolls_back_all_state() {
        for (depth, fail, expected) in [
            (3, true, "failed second graduation"),
            (1, false, "rotation exceeds note tree capacity"),
        ] {
            let p = intent(2);
            let mut v = pair(fail);
            let fee = sponsor_note(&p, &v, [52; 32], [6; 24]).unwrap();
            let mut pool = pool(depth, &[p.inputs[0], fee.unwrap()]);
            let root = pool.tree().root();
            let lock = window_digest(8, &p, &v, fee).unwrap();
            assert_eq!(pool.settle_locked(lock, 8, &p, &mut v, fee).err().as_deref(), Some(expected));
            assert_eq!(pool.tree().root(), root);
            assert_eq!(pool.unspent().len(), 2);
            assert!(pool.spent().is_empty());
            assert_eq!(pool.fees(), 0);
            assert_eq!(lock, window_digest(8, &p, &v, fee).unwrap());
        }
    }

    #[test]
    fn sponsor_is_separate_and_a_refund_cannot_be_spent_twice() {
        for rate in [2, 3] {
            let p = intent(rate);
            let mut v = pair(false);
            let fee = sponsor_note(&p, &v, [52; 32], [6; 24]).unwrap();
            let mut pool = pool(3, &[p.inputs[0], fee.unwrap()]);
            let lock = window_digest(8, &p, &v, fee).unwrap();
            assert!(pool.settle_locked(lock, 9, &p, &mut v, fee).is_err());
            let no_fee = window_digest(8, &p, &v, None).unwrap();
            assert!(pool.settle_locked(no_fee, 8, &p, &mut v, None).is_err());
            let s = pool.settle_locked(lock, 8, &p, &mut v, fee).unwrap();
            assert_eq!(s.fills.is_some(), rate == 2);
            assert_eq!(s.notes[0].amount, if rate == 2 { 0 } else { 256 });
            assert_eq!(s.notes[1].amount, if rate == 2 { 512 } else { 0 });
            assert_eq!(pool.fees(), 10000);
            assert_eq!(pool.tree().len(), 2 + OUTPUTS as u32);
            assert_eq!(pool.spent().len(), 2);
            for n in s.notes {
                assert_ne!(n.asset_id, [0; 32]);
                pool.check_input(&n.commitment()).unwrap();
            }
            let again = window_digest(8, &p, &v, fee).unwrap();
            assert_eq!(again == lock, rate == 3);
            assert!(pool.settle_locked(again, 8, &p, &mut v, fee).is_err());
        }
    }

    #[test]
    fn compact_window_spends_every_escrow_once_and_rejects_a_removed_peer() {
        let p = intent(2);
        let mut notes = p.inputs.clone();
        let mut venues: Vec<Venue<PeerOnly>> = Vec::new();
        for (i, l) in p.legs.iter().enumerate() {
            let ladder = FlowLadder {
                base: if i == 0 { 14 } else { 7 },
                step: 0,
                size: 1,
            };
            let (side, tick) = if i == 0 { (Buy, 127) } else { (Sell, 0) };
            let unit = ladder.collateral(side, tick).unwrap();
            let t = OrderTerms {
                witness: OrderWitness {
                    side,
                    lots: l.lots,
                    limit_tick: tick,
                    flags: 0,
                    blinding: [21; 32],
                },
                cap: KeeperMintCap {
                    collateral_per_lot: unit,
                    escrow_amount: unit * l.lots,
                    fee_cm: [0; 32],
                    money_owner: [8; 32],
                    goods_owner: [9; 32],
                    salt_out: [31 + i as u8; 24],
                    escrow_owner: [22; 32],
                    salt_in: [41 + i as u8; 24],
                },
            };
            notes.push(t.escrow_note(&l.market));
            venues.push(Venue::Compact {
                market: l.market,
                ladder,
                peers: vec![t],
            });
        }
        let mut pool = pool(3, &notes);
        let lock = window_digest(1, &p, &venues, None).unwrap();
        let Venue::Compact { peers, .. } = &mut venues[1] else {
            panic!("expected compact")
        };
        let removed = peers.pop().unwrap();
        assert!(pool.settle_locked(lock, 1, &p, &mut venues, None).is_err());
        let Venue::Compact { peers, .. } = &mut venues[1] else {
            panic!("expected compact")
        };
        peers.push(removed);
        let s = pool.settle_locked(lock, 1, &p, &mut venues, None).unwrap();
        assert_eq!(s.peers.len(), 2);
        assert_eq!(s.notes[1].amount, 512);
        assert_eq!(s.peers[0].payouts[1].amount, 256);
        assert_eq!(s.peers[1].payouts[0].amount, 3584);
        assert_eq!(pool.spent().len(), 3);
        assert_eq!(pool.unspent().len(), OUTPUTS + 4);
        assert_eq!(pool.fees(), 0);
    }
}
