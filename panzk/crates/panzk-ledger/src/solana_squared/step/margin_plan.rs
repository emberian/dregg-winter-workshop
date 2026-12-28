// SPDX-License-Identifier: AGPL-3.0-or-later
//! A position funded and released under one bound key. The account owner
//! chooses the named partitions, coefficients and receipt accounts before
//! funding (`Escrow::new` commits both `system` and `scope` to `posted`).
//!
//! Release is grief-repellent:
//! - Both beneficiaries may sign together (`Escrow::release`), or if one share
//!   is zero only the nonzero beneficiary signs.
//! - Either beneficiary may also release unilaterally (`Escrow::release_unilateral`)
//!   without the other's signature, taking its exact share and locking the
//!   remainder in `H (H terms [posted, 2, tag, left]) other` so the second
//!   beneficiary can collect `left` later in a two-account `Pickup` tx (Action 2).

use super::{Run, header, load, margin};
use crate::sem_vm::{SemTileCounts, SemVmProgram};
use crate::solana_squared::{
    partition_key::{MarketKey, Outcome},
    polytope_margin::{Book, PolytopeMarginCert, Terms, settle, settlement::{Destination, Position}},
    portfolio::MOST_MARKETS,
    step::{LIMIT, Moves, Root, chain, h, tx_of, closing::{Place, ProvenKey, ProvenLeg}, claims::Claim},
};
use crate::verifier_machine::Descriptor;
use std::sync::OnceLock;

const ZERO: Root = [0; 4];
const SCOPE: u64 = 0x4d5247504f533031;
const RELEASE: u64 = 0x4d524752454c3031;
const PARTITION_TAG: u64 = 0x50415254495431;

pub fn book() -> &'static SemVmProgram {
    static BOOK: OnceLock<SemVmProgram> = OnceLock::new();
    BOOK.get_or_init(|| load(include_bytes!("../../../../panzk-zkvm/artifacts/sem_vm/general_margin_vault.semstate"), 17))
}

/// Use the same vault program and room under the separate [`STRIDED_SHAPE`]
/// registration. Only the product copy list changes. In particular an issuer
/// observation must retain its own program identity and rights mark.
pub fn strided(mut run: Run) -> Result<Run, String> {
    if !std::ptr::eq(run.program, book()) {
        return Err("expected a margin vault run".into());
    }
    static STRIDED: OnceLock<SemVmProgram> = OnceLock::new();
    run.program = STRIDED.get_or_init(|| book().clone().with_strided_products());
    Ok(run)
}

pub fn partition_book() -> &'static SemVmProgram {
    // Run::key recognizes this issuer by identity and appends RIGHTS_MARK.
    super::partition_feed::issuer()
}

fn price_digest(prices: &[u64]) -> Root {
    prices.iter().enumerate().fold(ZERO, |d, (i, &p)| h(d, [i as u64, p, 0, 0]))
}

pub fn partition_terms(key: &MarketKey) -> Root {
    let name = super::partition_feed::market_name(key);
    h([PARTITION_TAG, key.basis.legs() as u64, key.q, key.deadline], name)
}

pub fn partition_commitment(terms: Root, sets: u64, settled_prices: Option<&[u64]>) -> Root {
    match settled_prices {
        Some(prices) => h(h(terms, [sets, 1, 0, 0]), price_digest(prices)),
        None => h(h(terms, [sets, 0, 0, 0]), ZERO),
    }
}

/// Which beneficiary initiates a single-signer unilateral release when the
/// counterparty withholds its signature.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UnilateralSide {
    Claimant,
    Refund,
}

/// Action-2 unilateral pickup witness for the remaining beneficiary after a
/// single-signer release. Requires only `[escrow, recipient]` in the tx.
#[derive(Clone, Debug)]
pub struct Pickup {
    terms: Root,
    home: Root,
    posted: u64,
    tag_bit: u64,
    amount: u64,
    recipient: Root,
    before: Root,
    after: Root,
    salt: Root,
    tx: Root,
}

impl Pickup {
    pub fn salt(&self) -> Root { self.salt }
    pub fn tx(&self) -> Root { self.tx }
    pub fn recipient(&self) -> Root { self.recipient }
    pub fn amount(&self) -> u64 { self.amount }
    pub fn before(&self) -> Root { self.before }
    pub fn after(&self) -> Root { self.after }

    pub fn run(&self, place: Place) -> Result<Run, String> {
        if place.key != self.home || place.nonce != 2 || place.tx != self.tx {
            return Err("another margin pickup".into());
        }
        let mut heap = header(place.outs());
        heap[14] = 2;
        heap.extend([0; 4]); // cells 8..9 unused
        heap.extend([self.posted, self.tag_bit, self.amount, 0]); // cell 10..11
        heap.extend(self.recipient); // cell 12..13
        let mut outputs = vec![self.amount, 0u64.wrapping_sub(self.amount), 0];
        outputs.extend(place.outs());
        Ok(Run {
            program: book(),
            terms: self.terms,
            before: self.before,
            after: self.after,
            outputs,
            heap,
        })
    }
}

/// The receiver obtains each key from the named market; no caller supplies
/// an alternate constraint matrix in place of the position.
pub struct Escrow<'a> {
    markets: &'a [(Root, MarketKey)],
    position: &'a Position,
    recipients: [Root; 2],
    posted: u64,
    system: Root,
    scope: Root,
    funding: Run,
}

impl<'a> Escrow<'a> {
    pub fn new(markets: &'a [(Root, MarketKey)], position: &'a Position, posted: u64, cert: &PolytopeMarginCert) -> Result<Self, String> {
        if !(1..=MOST_MARKETS).contains(&markets.len()) || markets.len() != position.coef.len() || posted >= LIMIT {
            return Err("invalid margin position".into());
        }
        let Some([Destination::Account(claim), Destination::Account(refund)]) = &position.destinations else {
            return Err("a bound release needs two named receipt accounts".into());
        };
        let recipients = [*claim, *refund];
        if recipients.contains(&chain(&[[28, 0, 0, 0], ZERO, ZERO, [5, 0, 0, 0]])) {
            return Err("reserved bearer account cannot receive a margin payment".into());
        }
        let mut scope = h([SCOPE, markets.len() as u64, posted, u64::from(position.prompt)], position.salt);
        scope = h(h(scope, *claim), *refund);
        let mut terms = Vec::new();
        for (i, ((key, market), coeff)) in markets.iter().zip(&position.coef).enumerate() {
            if !market.sound() || market.basis.legs() != coeff.len() || recipients.contains(key)
                || markets[..i].iter().any(|x| x.0 == *key) {
                return Err("duplicate, overlapping or invalid margin market".into());
            }
            scope = h(h(scope, *key), [coeff.len() as u64, 0, 0, 0]);
            for (j, &x) in coeff.iter().enumerate() { scope = h(scope, [j as u64, x as u64, 0, 0]); }
            terms.push(Terms::of(market).ok_or("unsupported margin terms")?);
        }
        let model = Book::new(terms, position.coef.clone(), position.prompt).ok_or("invalid margin coefficients")?;
        let funding = margin(&model, posted, cert, [0; 14])?;
        Ok(Self { markets, position, recipients, posted, system: funding.terms, scope, funding })
    }

    /// The Farkas matrix commitment. A signer can recompute the account
    /// from this root and its own ordered position, including both payees.
    pub fn system(&self) -> Root { self.system }
    pub fn terms(&self) -> Root { h(self.system, self.scope) }
    pub fn initial(&self) -> Root { h(self.terms(), ZERO) }
    pub fn funded(&self) -> Root { h(self.terms(), [self.posted, 1, 0, 0]) }
    pub fn closed(&self) -> Root { h(self.terms(), [self.posted, 2, 0, 0]) }

    pub fn key(&self, shape: Root) -> ProvenKey {
        ProvenKey { shapes: vec![shape], terms: self.terms(), asset: 0 }
    }

    fn distinct(&self, home: Root) -> Result<(), String> {
        if self.recipients.contains(&home) || self.markets.iter().any(|x| x.0 == home) {
            return Err("the escrow must be a separate account".into());
        }
        Ok(())
    }

    pub fn fund(&self, place: Place) -> Result<Run, String> {
        self.distinct(place.key)?;
        if place.nonce != 0 { return Err("margin escrow already used".into()); }
        let mut heap = self.funding.heap.clone();
        heap[..14].copy_from_slice(&place.outs());
        heap.resize(heap.len().next_multiple_of(4), 0);
        heap[15] = (heap.len() / 2) as u64;
        heap.extend(self.system);
        heap.extend(self.scope);
        let mut outputs = self.funding.outputs.clone();
        outputs[3..].copy_from_slice(&place.outs());
        Ok(Run { program: book(), terms: self.terms(), before: self.initial(), after: self.funded(), outputs, heap })
    }

    fn build_release(&self, home: Root, resolved: &[Outcome], side: Option<UnilateralSide>) -> Result<(Plan, Option<Pickup>), String> {
        self.distinct(home)?;
        if resolved.len() != self.markets.len() { return Err("one result per market".into()); }
        let markets: Vec<_> = self.markets.iter().zip(resolved).map(|((_, k), o)| (k, Some(*o))).collect();
        let paid = settle(self.posted, &self.position.coef, &markets)?;
        let [claim, refund] = self.recipients;
        let (receipts, out_amt, after, pickup) = if claim == refund {
            (vec![(claim, self.posted)], self.posted, self.closed(), None)
        } else {
            let eff_side = match side {
                Some(s) => Some(s),
                None if paid.liability_owed == 0 => Some(UnilateralSide::Refund),
                None if paid.excess_collateral_refund == 0 => Some(UnilateralSide::Claimant),
                None => None,
            };
            match eff_side {
                None => (
                    vec![(claim, paid.liability_owed), (refund, paid.excess_collateral_refund)],
                    self.posted,
                    self.closed(),
                    None,
                ),
                Some(UnilateralSide::Claimant) => {
                    let out = paid.liability_owed;
                    let left = self.posted - out;
                    if left == 0 {
                        (vec![(claim, out)], out, self.closed(), None)
                    } else {
                        let post = h(h(self.terms(), [self.posted, 2, 1, left]), refund);
                        let closed = self.closed();
                        let salt = chain(&[[RELEASE, 0, 1, 2], home, closed, refund, [left, 0, 0, 0]]);
                        let tx = tx_of(&salt, &[], [home, refund].into_iter());
                        let pu = Pickup {
                            terms: self.terms(), home, posted: self.posted, tag_bit: 1, amount: left,
                            recipient: refund, before: post, after: closed, salt, tx,
                        };
                        (vec![(claim, out)], out, post, Some(pu))
                    }
                }
                Some(UnilateralSide::Refund) => {
                    let out = paid.excess_collateral_refund;
                    let left = self.posted - out;
                    if left == 0 {
                        (vec![(refund, out)], out, self.closed(), None)
                    } else {
                        let post = h(h(self.terms(), [self.posted, 2, 2, left]), claim);
                        let closed = self.closed();
                        let salt = chain(&[[RELEASE, 0, 1, 2], home, closed, claim, [left, 0, 0, 0]]);
                        let tx = tx_of(&salt, &[], [home, claim].into_iter());
                        let pu = Pickup {
                            terms: self.terms(), home, posted: self.posted, tag_bit: 2, amount: left,
                            recipient: claim, before: post, after: closed, salt, tx,
                        };
                        (vec![(refund, out)], out, post, Some(pu))
                    }
                }
            }
        };
        let mut prefix = vec![[RELEASE, self.markets.len() as u64, receipts.len() as u64, 1], home, after];
        let mut keys = vec![home];
        let mut tape = Vec::new();
        for (((key, market), coef), outcome) in self.markets.iter().zip(&self.position.coef).zip(resolved) {
            let pay = market.pays(outcome).ok_or("invalid market result")?;
            prefix.extend([*key, price_digest(&pay)]);
            keys.push(*key);
            tape.extend([pay.len() as u64, 0]);
            for (&x, p) in coef.iter().zip(pay) { tape.extend([x as u64, p]); }
        }
        let mut live = prefix.clone();
        prefix.resize(19, ZERO);
        for &(to, n) in &receipts {
            prefix.extend([to, [n, 0, 0, 0]]);
            live.extend([to, [n, 0, 0, 0]]);
            keys.push(to);
        }
        // The second pair is outside the salt when only one recipient signs.
        if receipts.len() == 1 { prefix.extend([refund, [paid.excess_collateral_refund, 0, 0, 0]]); }
        let salt = chain(&live);
        let tx = tx_of(&salt, &[], keys.iter().copied());
        let mut payload = vec![self.system, [self.posted, u64::from(self.position.prompt), 0, 0], self.position.salt, claim, refund]
            .into_flattened();
        payload.extend(prefix.as_flattened());
        payload.extend(tape);
        let plan = Plan {
            salt, tx, keys, receipts, common: prefix, payload, terms: self.terms(), before: self.funded(),
            after, out_amt,
        };
        Ok((plan, pickup))
    }

    /// Cooperative release when both shares are positive; automatically omits
    /// a zero-payout recipient so a losing side never needs to sign.
    pub fn release(&self, home: Root, resolved: &[Outcome]) -> Result<Plan, String> {
        Ok(self.build_release(home, resolved, None)?.0)
    }

    /// Unilateral single-signer release initiated by `side` when the other
    /// beneficiary withholds its signature. Returns an Action-2 `Pickup` for
    /// the counterparty whenever its remaining share is nonzero.
    pub fn release_unilateral(&self, home: Root, resolved: &[Outcome], side: UnilateralSide) -> Result<(Plan, Option<Pickup>), String> {
        self.build_release(home, resolved, Some(side))
    }
}

/// Same salt and account order for every proof of a release. The plan
/// carries no authority to assert a resolution.
pub struct Plan {
    salt: Root,
    tx: Root,
    keys: Vec<Root>,
    receipts: Vec<(Root, u64)>,
    common: Vec<Root>,
    payload: Vec<u64>,
    terms: Root,
    before: Root,
    after: Root,
    out_amt: u64,
}

impl Plan {
    pub fn salt(&self) -> Root { self.salt }
    pub fn tx(&self) -> Root { self.tx }
    pub fn keys(&self) -> &[Root] { &self.keys }
    pub fn receipts(&self) -> &[(Root, u64)] { &self.receipts }
    pub fn after(&self) -> Root { self.after }
    pub fn out_amount(&self) -> u64 { self.out_amt }

    pub fn release(&self, place: Place) -> Result<Run, String> {
        if place.key != self.keys[0] || place.nonce != 1 || place.tx != self.tx { return Err("another release".into()); }
        let mut heap = header(place.outs());
        heap[14] = 1;
        heap.extend(&self.payload);
        let mut outputs = vec![self.out_amt, 0u64.wrapping_sub(self.out_amt), 0];
        outputs.extend(place.outs());
        Ok(Run { program: book(), terms: self.terms, before: self.before, after: self.after, outputs, heap })
    }

    /// Action 4 of PartitionRightsBook under its own registered key.
    /// Select the market by its index and check its settled commitment.
    pub fn observe(&self, program: &'static SemVmProgram, terms: Root, index: usize, sets: u64, place: Place) -> Result<Run, String> {
        if index >= self.common[0][1] as usize || place.key != self.keys[1 + index] || place.tx != self.tx || sets >= LIMIT {
            return Err("another partition or release".into());
        }
        let digest = self.common[4 + 2 * index];
        let before = h(h(terms, [sets, 1, 0, 0]), digest);
        let mut heap = header(place.outs());
        heap.resize(24, 0);
        heap.extend([4, index as u64, 0, sets]);
        heap.resize(36, 0);
        heap.extend(self.common.as_flattened());
        let mut outputs = vec![sets, 0, 0];
        outputs.extend(place.outs());
        Ok(Run { program, terms, before, after: before, outputs, heap })
    }

    /// Action 6 of PartitionRightsBook: permissionlessly settle an expired
    /// unresolved partition (including `sets == 0`) to deterministic even
    /// failure prices while matching this release plan's committed price digest.
    pub fn expire_observe(&self, program: &'static SemVmProgram, key: &MarketKey, index: usize, sets: u64, place: Place) -> Result<Run, String> {
        if index >= self.common[0][1] as usize || place.key != self.keys[1 + index] || place.tx != self.tx || sets >= LIMIT {
            return Err("another partition or release".into());
        }
        if place.slot < key.deadline {
            return Err("partition has not reached its deadline".into());
        }
        let legs = key.basis.legs();
        if !(2..=16).contains(&legs) || key.q == 0 || key.q >= LIMIT {
            return Err("unsupported partition terms".into());
        }
        let pay = key.pays(&Outcome::Failure).ok_or("no failure payout")?;
        let digest = price_digest(&pay);
        if digest != self.common[4 + 2 * index] {
            return Err("release plan does not expect failure settlement for this partition".into());
        }
        let name = super::partition_feed::market_name(key);
        let terms = h([PARTITION_TAG, legs as u64, key.q, key.deadline], name);
        let before = h(h(terms, [sets, 0, 0, 0]), ZERO);
        let after = h(h(terms, [sets, 1, 0, 0]), digest);
        let mut heap = header(place.outs());
        heap.extend([PARTITION_TAG, legs as u64, key.q, key.deadline]);
        heap.extend(name);
        heap.extend([6, index as u64, 0, sets]);
        heap.resize(36, 0);
        heap.extend(self.common.as_flattened());
        debug_assert_eq!(heap.len(), 128);
        for p in pay {
            heap.extend([p, 0]);
        }
        let mut outputs = vec![sets, 0, 0];
        outputs.extend(place.outs());
        Ok(Run { program, terms, before, after, outputs, heap })
    }

    pub fn bound_observation(&self, program: &'static SemVmProgram, key: ProvenKey, index: usize, sets: u64,
        inst: &Root, claim: &Claim, descriptor: &Descriptor, room: &SemTileCounts, seed: [u8; 32]) -> Result<ProvenLeg, String> {
        let Claim::Leg { before, commitment, moves, vk, .. } = claim else { return Err("expected a partition leg".into()) };
        let run = self.observe(program, key.terms, index, sets, Place::of(inst, claim).ok_or("no partition place")?)?;
        if *before != run.before || *commitment != *before || *moves != Moves::default()
            || key.asset != 0 || *vk != key.bound_vk() || key.shapes != [descriptor.digest(), super::RIGHTS_MARK] {
            return Err("not the settled partition opening".into());
        }
        Ok(ProvenLeg { key, shape: descriptor.clone(), proof: run.prove(room, seed)? })
    }

    pub fn bound_expire_observation(&self, program: &'static SemVmProgram, market: &MarketKey, key: ProvenKey, index: usize, sets: u64,
        inst: &Root, claim: &Claim, descriptor: &Descriptor, room: &SemTileCounts, seed: [u8; 32]) -> Result<ProvenLeg, String> {
        let Claim::Leg { before, commitment, moves, vk, .. } = claim else { return Err("expected a partition leg".into()) };
        let run = self.expire_observe(program, market, index, sets, Place::of(inst, claim).ok_or("no partition place")?)?;
        if *before != run.before || *commitment != run.after || *moves != Moves::default()
            || key.asset != 0 || key.terms != run.terms || *vk != key.bound_vk()
            || key.shapes != [descriptor.digest(), super::RIGHTS_MARK] {
            return Err("not the expired partition opening".into());
        }
        Ok(ProvenLeg { key, shape: descriptor.clone(), proof: run.prove(room, seed)? })
    }
}

/// Original literal wiring, retained for keys that already name it.
pub const SHAPE: &str = "general_margin_vault";
/// Each facet and release item has one four-word product. Instead of
/// 4 * (128 + 64) individual copies the verifier reads eight strides.
/// The transcript changes, so new escrows bind this descriptor separately.
pub const STRIDED_SHAPE: &str = "general_margin_vault_strided";
pub const PARTITION_SHAPE: &str = "general_partition";

pub fn room() -> &'static SemTileCounts {
    static ROOM: OnceLock<SemTileCounts> = OnceLock::new();
    ROOM.get_or_init(|| SemTileCounts {
        // dispatch, facets, columns, end, fund, release, markets, items,
        // certificate, end of each market, payment, unilateral pickup
        activations: vec![1, 128, 16, 1, 1, 1, 8, 64, 1, 8, 1, 1],
        arena_words: 768,
        hash_ops: 320,
    })
}

/// Room for `PartitionRightsBook` covering actions 0..=6 up to 16 legs.
pub fn partition_room() -> &'static SemTileCounts {
    static ROOM: OnceLock<SemTileCounts> = OnceLock::new();
    ROOM.get_or_init(|| SemTileCounts {
        // dispatch, row, account, cells, close, observe, entry, resolve,
        // expire_entry, expire_row, expire_close
        activations: vec![1, 16, 1, 16, 1, 1, 1, 1, 1, 16, 1],
        arena_words: 512,
        hash_ops: 256,
    })
}

/// A concrete opening of the same position is available for checking
/// the registered proof shape, independently of an oracle result.
fn example() -> Result<(Run, Run, Run), String> {
    use crate::solana_squared::{
        market_rule::{Bits, Feed, Path, Read, Rule, Stat, Window},
        partition_key::Basis,
    };
    let market = |cut| MarketKey {
        basis: Basis::Ranges { cuts: vec![cut] }, q: 100, opens: 20, deadline: 30, epoch_slots: 1000, hall: None,
        rule: Rule::Path(Path {
            feed: Feed::Evm { chain: 1, account: [7; 20], slot: [3; 32] },
            read: Read::Whole(Bits::word(0)), window: Window { start: 100, every: 1, count: 3 }, stat: Stat::Last,
        }),
    };
    let markets = [([2; 4], market(100)), ([3; 4], market(200))];
    let position = Position {
        salt: [88; 4], coef: vec![vec![0, -3], vec![0, 1]], prompt: false,
        destinations: Some([Destination::Account([8; 4]), Destination::Account([9; 4])]),
    };
    let terms = markets.iter().map(|(_, m)| Terms::of(m).ok_or("invalid margin fixture")).collect::<Result<Vec<_>, _>>()?;
    let (posted, cert) = Book::new(terms, position.coef.clone(), false).ok_or("invalid margin fixture")?.solve()?;
    let escrow = Escrow::new(&markets, &position, posted, &cert)?;
    let place = Place { tx: [99; 4], nonce: 0, slot: 7, key: [5; 4], inst: [6; 4] };
    let plan = escrow.release(place.key, &[Outcome::Failure, Outcome::Valid(250)])?;
    let obs = plan.expire_observe(
        partition_book(),
        &markets[0].1,
        0,
        0,
        Place { key: markets[0].0, nonce: 0, slot: 30, tx: plan.tx(), inst: place.inst },
    )?;
    Ok((escrow.fund(place)?, plan.release(Place { nonce: 1, tx: plan.tx(), ..place })?, obs))
}

pub fn shape_files() -> Result<Vec<(&'static str, String)>, String> {
    let (fund, release, _) = example()?;
    vault_files(fund, release)
}

pub fn strided_shape_files() -> Result<Vec<(&'static str, String)>, String> {
    let (fund, release, _) = example()?;
    vault_files(strided(fund)?, strided(release)?)
}

fn vault_files(fund: Run, release: Run) -> Result<Vec<(&'static str, String)>, String> {
    if !SemTileCounts::of(&release.execute()?).fits(room()) {
        return Err("the registered margin room cannot release a position".into());
    }
    fund.prove(room(), [74; 32])?.files().map_err(|e| format!("margin vault descriptor: {e:?}"))
}

pub fn partition_shape_files() -> Result<Vec<(&'static str, String)>, String> {
    let (_, _, obs) = example()?;
    obs.prove(partition_room(), [75; 32])?.files().map_err(|e| format!("partition descriptor: {e:?}"))
}

#[test]
fn feed_observation_and_expiry_use_the_live_issuer_key() {
    use super::{partition, partition_feed::Anchor};
    use crate::solana_squared::partition_key::Basis;
    let anchor = Anchor { time: 22, reporters: [[7; 4], [8; 4], [9; 4]] };
    let key = MarketKey {
        basis: Basis::Ranges { cuts: vec![100] }, q: 100, opens: 20, deadline: 30, epoch_slots: 1_000,
        hall: None, rule: anchor.rule(),
    };
    let markets = [([2; 4], key.clone())];
    let position = Position {
        salt: [88; 4], coef: vec![vec![0, -3]], prompt: false,
        destinations: Some([Destination::Account([8; 4]), Destination::Account([9; 4])]),
    };
    let terms = vec![Terms::of(&key).unwrap()];
    let (posted, cert) = Book::new(terms, position.coef.clone(), false).unwrap().solve().unwrap();
    let escrow = Escrow::new(&markets, &position, posted, &cert).unwrap();
    let plan = escrow.release([5; 4], &[Outcome::Failure]).unwrap();
    let place = Place { tx: plan.tx(), nonce: 0, slot: 30, key: markets[0].0, inst: [6; 4] };
    let shape = [21; 4];
    let registered = partition::registration(&key, shape).unwrap();
    assert_eq!(partition_terms(&key), registered.terms);
    let expire = plan.expire_observe(partition_book(), &key, 0, 0, place).unwrap();
    assert_eq!(expire.before_root(), partition::State::default().commitment(&key).unwrap());
    let read = plan.observe(partition_book(), registered.terms, 0, 0, place).unwrap();
    assert_eq!(read.before_root(), expire.after_root());
    for run in [expire, read] {
        assert_eq!(run.key(shape), registered);
        let claim = Claim::Leg { tx: place.tx, key: place.key, before: run.before_root(),
            commitment: run.after_root(), moves: Moves::default(), vk: registered.bound_vk(),
            nonce: place.nonce, slot: place.slot };
        run.check_leg(&place.inst, &claim, shape).unwrap();
        assert!(run.check_leg(&place.inst, &claim, [22; 4]).is_err());
        assert!(SemTileCounts::of(&run.execute().unwrap()).fits(partition_room()));
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::solana_squared::{
        market_rule::{Bits, Feed, Path, Read, Rule, Stat, Window},
        partition_key::Basis,
    };

    fn market(cut: u64) -> MarketKey {
        MarketKey {
            basis: Basis::Ranges { cuts: vec![cut] }, q: 100, opens: 20, deadline: 30, epoch_slots: 1_000, hall: None,
            rule: Rule::Path(Path {
                feed: Feed::Evm { chain: 1, account: [7; 20], slot: [3; 32] },
                read: Read::Whole(Bits::word(0)), window: Window { start: 100, every: 1, count: 3 }, stat: Stat::Last,
            }),
        }
    }

    #[test]
    fn strided_vault_keeps_the_full_certificate_and_rejects_literal_proofs() {
        // Five distinct thresholds on the same observation give 15 rows
        // and six columns. A room cut to 64 facets would lose this position.
        let markets = [1, 2, 3, 4, 5].map(|i| ([i; 4], market(100 * i)));
        let position = Position {
            salt: [88; 4], coef: vec![vec![-1, 0]; markets.len()], prompt: false,
            destinations: Some([Destination::Account([8; 4]), Destination::Account([9; 4])]),
        };
        let terms = markets.iter().map(|(_, m)| Terms::of(m).unwrap()).collect();
        let (posted, cert) = Book::new(terms, position.coef.clone(), false).unwrap().solve().unwrap();
        let escrow = Escrow::new(&markets, &position, posted, &cert).unwrap();
        let place = Place { tx: [99; 4], nonce: 0, slot: 7, key: [7; 4], inst: [6; 4] };
        let fund = escrow.fund(place).unwrap();
        let counts = SemTileCounts::of(&fund.execute().unwrap());
        assert_eq!(counts.activations[1], 90);
        assert!(counts.fits(room()));
        let mut literal = fund.prove(room(), [72; 32]).unwrap();
        let mut compact = strided(fund).unwrap().prove(room(), [72; 32]).unwrap();
        assert_eq!(literal.statement, compact.statement);
        assert_eq!(literal.proof.trace_shape, compact.proof.trace_shape);
        std::mem::swap(&mut literal.program, &mut compact.program);
        assert!(literal.verify().is_err());
        assert!(compact.verify().is_err());

        let (_, _, issuer) = example().unwrap();
        assert!(strided(issuer).is_err());
    }

    #[test]
    fn same_key_funds_and_releases_against_the_exact_observations() {
        let markets = [([2; 4], market(100)), ([3; 4], market(200))];
        let position = Position {
            salt: [88; 4], coef: vec![vec![0, -3], vec![0, 1]], prompt: false,
            destinations: Some([Destination::Account([8; 4]), Destination::Account([9; 4])]),
        };
        let terms = markets.iter().map(|(_, m)| Terms::of(m).unwrap()).collect();
        let (posted, cert) = Book::new(terms, position.coef.clone(), false).unwrap().solve().unwrap();
        assert!(Escrow::new(&markets, &position, posted - 1, &cert).is_err());
        let escrow = Escrow::new(&markets, &position, posted, &cert).unwrap();
        let home = [5; 4];
        let mut place = Place { tx: [99; 4], nonce: 0, slot: 7, key: home, inst: [6; 4] };
        let fund = escrow.fund(place).unwrap();
        let result = fund.execute().unwrap();
        assert_eq!(result.statement.outs[1], posted);
        let plan = escrow.release(home, &[Outcome::Valid(250), Outcome::Valid(250)]).unwrap();
        assert_eq!(plan.receipts(), &[([8; 4], 200), ([9; 4], posted - 200)]);
        place.nonce = 1;
        place.tx = plan.tx();
        let mut release = plan.release(place).unwrap();
        assert_eq!(fund.terms, release.terms);
        assert_eq!(release.before, fund.after);
        let paid = release.execute().unwrap();
        assert_eq!(paid.statement.outs[1], 0u64.wrapping_sub(posted));
        let room = room();
        for r in [&fund, &release] {
            let proof = r.prove(room, [72; 32]).unwrap();
            assert_eq!(proof.statement.args, escrow.terms());
            assert_eq!(proof.proof.trace_shape, book().shape_in_room(room));
        }
        for at in [0, 8, 16, 20, 28, 32, 37, 44, 48, 52, 56, 112, 116, 120, 124, 130, 131] {
            release.heap[at] ^= 1;
            assert!(release.execute().is_err(), "changed release word {at}");
            release.heap[at] ^= 1;
        }
        let partition = partition_book();
        for (i, (address, key)) in markets.iter().enumerate() {
            let terms = partition_terms(key);
            let at = Place { key: *address, nonce: 19, ..place };
            let mut read = plan.observe(partition, terms, i, 5, at).unwrap();
            let e = read.execute().unwrap();
            assert_eq!(e.statement.outs[1..3], [0, 0]);
            assert_eq!(e.statement.pre_root, e.statement.settled_root);
            assert_eq!(e.activation_counts[5], 1);
            read.prove(partition_room(), [33; 32]).unwrap();
            read.before = h(h(terms, [5, 0, 0, 0]), ZERO);
            assert!(read.execute().is_err());
            read.before = e.statement.pre_root;
            read.heap[25] ^= 1;
            assert!(read.execute().is_err());
        }
        // The non-cash read must never be usable as the owner of a
        // bearer issue hidden behind a margin transaction.
        let rights = chain(&[[28, 0, 0, 0], ZERO, ZERO, [5, 0, 0, 0]]);
        let mut fake = plan.observe(partition, [33; 4], 0, 1, Place { key: markets[0].0, ..place }).unwrap();
        let mut entries = plan.common.clone();
        entries[21] = rights;
        entries.drain(7..19);
        let mut touched = plan.keys.clone();
        *touched.last_mut().unwrap() = rights;
        let tx = tx_of(&chain(&entries), &[], touched.into_iter());
        fake.heap[..4].copy_from_slice(&tx);
        fake.heap[120..124].copy_from_slice(&rights);
        fake.outputs[3..7].copy_from_slice(&tx);
        assert!(fake.execute().is_err());
        let different = escrow.release(home, &[Outcome::Failure, Outcome::Valid(250)]).unwrap();
        assert_ne!(plan.tx(), different.tx());
        assert!(different.release(place).is_err());
    }

    #[test]
    fn unilateral_release_succeeds_when_counterparty_withholds_signature() {
        let markets = [([2; 4], market(100)), ([3; 4], market(200))];
        let position = Position {
            salt: [88; 4], coef: vec![vec![0, -3], vec![0, 1]], prompt: false,
            destinations: Some([Destination::Account([8; 4]), Destination::Account([9; 4])]),
        };
        let terms = markets.iter().map(|(_, m)| Terms::of(m).unwrap()).collect();
        let (posted, cert) = Book::new(terms, position.coef.clone(), false).unwrap().solve().unwrap();
        let escrow = Escrow::new(&markets, &position, posted, &cert).unwrap();
        let home = [5; 4];
        let outcome = [Outcome::Valid(250), Outcome::Valid(250)]; // owed=200, refund=posted-200=100

        // Both unilateral directions: Claimant releases alone (Refund picks up later),
        // and Refund releases alone (Claimant picks up later).
        for (side, expected_first, expected_second, expected_second_acct) in [
            (UnilateralSide::Claimant, 200u64, posted - 200, [9; 4]),
            (UnilateralSide::Refund, posted - 200, 200u64, [8; 4]),
        ] {
            let (plan, pickup) = escrow.release_unilateral(home, &outcome, side).unwrap();
            assert_eq!(plan.receipts().len(), 1);
            assert_eq!(plan.out_amount(), expected_first);
            let pickup = pickup.expect("nonzero counterparty share creates a pickup");
            assert_eq!(pickup.recipient(), expected_second_acct);
            assert_eq!(pickup.amount(), expected_second);
            assert_eq!(plan.after(), pickup.before());
            assert_eq!(pickup.after(), escrow.closed());

            let p1 = Place { tx: plan.tx(), nonce: 1, slot: 25, key: home, inst: [6; 4] };
            let r1 = plan.release(p1).unwrap();
            let e1 = r1.execute().unwrap();
            assert_eq!(e1.statement.outs[1], 0u64.wrapping_sub(expected_first));
            r1.prove(room(), [78; 32]).unwrap();

            let p2 = Place { tx: pickup.tx(), nonce: 2, slot: 26, key: home, inst: [6; 4] };
            let mut r2 = pickup.run(p2).unwrap();
            let e2 = r2.execute().unwrap();
            assert_eq!(e2.statement.outs[1], 0u64.wrapping_sub(expected_second));
            assert_eq!(e2.statement.settled_root, escrow.closed());
            assert_eq!(e2.activation_counts[11], 1);
            r2.prove(room(), [79; 32]).unwrap();

            // Negative control: the other beneficiary cannot steal this pickup.
            r2.heap[24] ^= 1;
            assert!(r2.execute().is_err());
        }

        // Zero-payout loser never has to sign: when owed == 0, default release()
        // carries only the refund recipient and closes directly to `escrow.closed()`.
        let zero_owed = [Outcome::Valid(50), Outcome::Valid(250)]; // coef [0,-3]*[100,0]=0, [0,1]*[0,100]=+100 -> owed=0
        let plan_zero = escrow.release(home, &zero_owed).unwrap();
        assert_eq!(plan_zero.receipts(), &[([9; 4], posted)]);
        assert_eq!(plan_zero.after(), escrow.closed());
        let r0 = plan_zero.release(Place { tx: plan_zero.tx(), nonce: 1, slot: 25, key: home, inst: [6; 4] }).unwrap();
        assert_eq!(r0.execute().unwrap().statement.settled_root, escrow.closed());
    }

    #[test]
    fn expired_zero_set_partition_settles_and_releases_margin_escrow() {
        let markets = [([2; 4], market(100)), ([3; 4], market(200))];
        let position = Position {
            salt: [88; 4], coef: vec![vec![0, -3], vec![0, 1]], prompt: false,
            destinations: Some([Destination::Account([8; 4]), Destination::Account([9; 4])]),
        };
        let terms = markets.iter().map(|(_, m)| Terms::of(m).unwrap()).collect();
        let (posted, cert) = Book::new(terms, position.coef.clone(), false).unwrap().solve().unwrap();
        let escrow = Escrow::new(&markets, &position, posted, &cert).unwrap();
        let home = [5; 4];
        let plan = escrow.release(home, &[Outcome::Failure, Outcome::Valid(250)]).unwrap();
        let place = Place { tx: plan.tx(), nonce: 0, slot: 30, key: markets[0].0, inst: [6; 4] };
        let partition = partition_book();
        // Zero bearer sets minted (`sets == 0`), unsettled pre-state, past deadline:
        let exp0 = plan.expire_observe(partition, &markets[0].1, 0, 0, place).unwrap();
        let exec = exp0.execute().unwrap();
        assert_eq!(exec.statement.outs[..3], [0, 0, 0]);
        assert_ne!(exec.statement.pre_root, exec.statement.settled_root);
        assert_eq!(exec.activation_counts[8], 1);
        assert_eq!(exec.activation_counts[9], 2);
        assert_eq!(exec.activation_counts[10], 1);
        exp0.prove(partition_room(), [44; 32]).unwrap();
        // Also works with nonzero sets (preserving sets, zero cash):
        let exp5 = plan.expire_observe(partition, &markets[0].1, 0, 5, place).unwrap();
        assert_eq!(exp5.execute().unwrap().statement.outs[..3], [5, 0, 0]);
        // Negative controls:
        // 1. Refused before deadline (`slot < deadline`):
        let mut early = exp0.heap.clone();
        early[5] = 29;
        let mut early_run = Run { heap: early, ..exp0 };
        early_run.outputs[8] = 29;
        assert!(early_run.execute().is_err());
        // 2. Refused if failure price word is tampered:
        let mut bad_price = plan.expire_observe(partition, &markets[0].1, 0, 0, place).unwrap();
        bad_price.heap[128] += 1;
        bad_price.heap[130] -= 1;
        assert!(bad_price.execute().is_err());
        // 3. Refused if market is already settled (`settled = 1`):
        let mut already = plan.expire_observe(partition, &markets[0].1, 0, 0, place).unwrap();
        already.before = already.after;
        assert!(already.execute().is_err());
    }
}
