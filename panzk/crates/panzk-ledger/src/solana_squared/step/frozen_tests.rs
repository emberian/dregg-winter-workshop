// SPDX-License-Identifier: AGPL-3.0-or-later
//! What the vault's program pays for a right against what its venue pays for it while the ledger lives: the program has its own reading of each venue's
//! committed state, with no allocation. Every opening here is read by the program's own functions ([`Quote::read`]).

use super::*;
use crate::solana_squared::{
    Account, NATIVE,
    autopoietic_venue::{Cohort, Curve, DealerBook, DepthCurve, demo_kernel, lp_kind},
    bounty::KernelTerms,
    bounty_hunter::Weights,
    dark_ladder::{DarkLadderLeg, EntrySide, LadderLot, bin_sub_asset_kind, vault_commitment},
    market_rule::{Bits, Feed, Path, Read, Rule, Stat, Window},
    partition_key::Basis,
    scoring_dealer::dealer_commitment,
    shielded_amm::View,
    step::{Batch, LIMIT, account, home_of, short, claims::vk_of},
};
use crate::solana_squared::evidence::VkDesc;
use dsig_solana_wire::{claim_run::Refused, wind_out::rights::Authority};

const ALICE: Root = [0x51, 1, 2, 3];
const PORT: u64 = 1 << 40;

/// A ledger with `others`, a venue at rest under `key` in the state `commitment` that has `port` lamports, and its rights of the kind `kind`: `debt` are out and
/// Alice has all of them.
fn settled(key: Root, commitment: Root, nonce: u64, kind: u64, debt: u64, port: u64, others: Vec<(Root, Account)>) -> (Ledger, OwingPort) {
    let home = home_of(&key, None, &commitment, 77);
    settled_at(home, key, commitment, nonce, kind, debt, port, others)
}

#[allow(clippy::too_many_arguments)]
fn settled_at(home: Root, key: Root, commitment: Root, nonce: u64, kind: u64, debt: u64, port: u64, others: Vec<(Root, Account)>) -> (Ledger, OwingPort) {
    settled_for(home, key, commitment, nonce, kind, debt, port, others, ALICE, account(&vk_of(&VkDesc::Signer([7; 32])), &[0; 4]))
}

#[allow(clippy::too_many_arguments)]
pub(in crate::solana_squared) fn settled_for(home: Root, key: Root, commitment: Root, nonce: u64, kind: u64, debt: u64, port: u64,
    others: Vec<(Root, Account)>, owner: Root, holder: Account) -> (Ledger, OwingPort) {
    let hers = OwingPort { home, kind, owner };
    let owed = OwingPort { owner: home, ..hers };
    let word = |c: &OwingPort, n: i64| (c.key(), account(&c.vk(), &c.state(n)));
    let mut venue = account(&key, &commitment);
    let Account::Vk(v) = &mut venue else { panic!("an account of a key") };
    v.nonce = nonce;
    let accounts = [others, vec![(home, venue), (owner, holder), word(&hers, debt as i64), word(&owed, -(debt as i64))]].concat();
    let genesis = Ledger::genesis(accounts, &[hers.vk()]).unwrap();
    let mut b = Batch::new([1; 4], &genesis);
    b.deposit(home, port).unwrap();
    (b.ledger().clone(), hers)
}

/// What `units` are paid, and what an opening of them is refused for.
fn paid(l: &Ledger, c: &OwingPort, units: u64, v: Valuation<'_>) -> Result<u64, String> {
    let x = c.frozen_exit(l, units, v)?;
    assert_eq!((x.quote.home, x.quote.vk, x.quote.units), (c.home, c.vk(), units));
    let state = wide(&l.root());
    let read = |d: &[u8]| Quote::read(&state, l.inbox, d);
    assert_eq!(read(&x.issuer), Ok(x.quote));
    // Not a byte of it is the caller's word: with one changed there is no quote, or in the sibling's place none of this state.
    for at in (0..x.issuer.len()).step_by(1 + x.issuer.len() / 97) {
        let mut bad = x.issuer.clone();
        bad[at] ^= 1;
        let got = read(&bad);
        assert!(got.is_err() || (8..16).contains(&at), "byte {at}: {got:?}");
    }
    assert!(read(&[&x.issuer[..], &[0]].concat()).is_err());
    if c.balance(l).is_ok_and(|n| n == units as i64) {
        x.quote.holder(&state, l.inbox, &x.holder, Authority::Signer(&[7; 32])).unwrap();
        assert_eq!(x.quote.holder(&state, l.inbox, &x.holder, Authority::Signer(&[8; 32])), Err(Refused::Signature));
    }
    Ok(x.quote.lamports)
}

pub(in crate::solana_squared) fn market(basis: Basis, q: u64) -> MarketKey {
    let path = Path { feed: Feed::Solana { chain: [0; 32], address: [9; 32], offset: 64 }, read: Read::Whole(Bits { lo: 0, n: 64 }), window: Window { start: 100, every: 1, count: 3 }, stat: Stat::Last };
    MarketKey { basis, q, rule: Rule::Path(path), opens: 200, deadline: 1000, epoch_slots: 100, hall: None }
}

/// Lean `MarketKey.pays` for each kind of market: a unit of a leg has the leg's share of a set, at the outcome, and of a market without one what a failure gives.
#[test]
fn a_frozen_dealer_pays_what_its_market_does() {
    let q = 1 << 20;
    let bases = [
        Basis::Ranges { cuts: vec![100, 200, 200] },
        Basis::Tranches { attach: vec![0, 5, 1_000, 2 << 20] },
        Basis::Waterfall { unit: 3, owed: vec![0, 10, 5_000, 4_000_000] },
        Basis::Escrow,
        Basis::Spline { cells: 5, width: 40, degree: 0 },
        Basis::Spline { cells: 4, width: 37, degree: 2 },
        Basis::Spline { cells: 3, width: 10, degree: 4 },
        Basis::Knots { degree: 0, knots: vec![0, 10, 20, 40], step: 5 },
        Basis::Knots { degree: 1, knots: vec![0, 0, 10, 30, 30], step: 1 },
        Basis::Knots { degree: 2, knots: vec![0, 0, 0, 12, 12, 40, 40, 40], step: 4 },
        Basis::Knots { degree: 3, knots: vec![5, 5, 5, 5, 25, 65, 65, 65, 65], step: 5 },
    ];
    let (debt, units) = (9_000_001, 7_654_321);
    let mut paying = 0;
    for basis in bases {
        let k = market(basis, q);
        assert!(k.sound(), "{:?}", k.basis);
        let legs = k.basis.legs();
        let outcomes = [0, 1, 4, 5, 9, 10, 11, 12, 13, 26, 36, 37, 40, 64, 99, 100, 199, 200, 777, 1_000, 5_000_000, u64::MAX].map(|x| Some(Outcome::Valid(x)));
        for outcome in outcomes.into_iter().chain([None, Some(Outcome::Failure)]) {
            let prices = k.pays(outcome.as_ref().unwrap_or(&Outcome::Failure)).unwrap();
            let state = State { view: View::new(), sets: 3, outcome, hall: None };
            for (kind, price) in prices.iter().enumerate() {
                // The other legs of the dealer have as many out, less what it holds of them.
                let inventory: Vec<u64> = (0..legs as u64).map(|i| if i == kind as u64 { 0 } else { 1_000 * i }).collect();
                let d = ScoringDealerState { b: 1, cash: -5, inventory, states: vec![vec![0; legs]; 2], kappa_bps: 1, kappa_prime_bps: 2 };
                let home = home_of(&short(&k.digest()), None, &[0; 4], 0);
                let dk = DealerKey::of(home, &d, 0);
                let (l, c) = settled(short(&dk.digest()), short(&dealer_commitment(&d)), 3, kind as u64, debt, PORT, vec![(home, account(&short(&k.digest()), &short(&state.commitment())))]);
                let got = paid(&l, &c, units, Valuation::Dealer(&dk, &d, &k, &state));
                let due = (u128::from(units) * u128::from(*price) / u128::from(q)) as u64;
                if due == 0 {
                    assert!(got.is_err());
                } else {
                    assert_eq!(got, Ok(due), "{:?} at {:?}, leg {kind}", k.basis, state.outcome);
                    paying += 1;
                }
            }
        }
    }
    assert!(paying > 300, "{paying}");
}

/// A dealer that could not pay all of its claims at the outcome pays none: who came first would have what others are owed.
#[test]
fn a_dealer_short_of_its_debt_pays_nobody() {
    let k = market(Basis::Escrow, 128);
    let state = State { view: View::new(), sets: 0, outcome: Some(Outcome::Valid(0)), hall: None };
    let d = ScoringDealerState { b: 1, cash: 0, inventory: vec![0, 0], states: vec![vec![0; 2]; 2], kappa_bps: 0, kappa_prime_bps: 0 };
    let home = home_of(&short(&k.digest()), None, &[0; 4], 0);
    let dk = DealerKey::of(home, &d, 0);
    for (port, pays) in [(999, false), (1_000, true)] {
        let (l, c) = settled(short(&dk.digest()), short(&dealer_commitment(&d)), 3, 0, 1_000, port, vec![(home, account(&short(&k.digest()), &short(&state.commitment())))]);
        assert_eq!(paid(&l, &c, 10, Valuation::Dealer(&dk, &d, &k, &state)).is_ok(), pays);
    }
}

pub(in crate::solana_squared) fn venue_key(base: u64, quote: u64, reward: u64) -> VenueKey {
    let (slbc, slrn) = demo_kernel();
    VenueKey {
        base, lot_size: 1_000, quote, reward, prices: vec![100, 200], kappa_bps: 12, kappa_prime_bps: 18, dealer: None, compile_bps: 1_500, keeper_bps: 500,
        reserve_floor: 0, epoch_cap: 0, epoch_slots: 1_000, liquidity: DepthCurve { target: 5_000, per_slot: 0 }, feeds: vec![],
        keeper: Curve { grace: 0, per_slot: 0, cap: 0 },
        kernel: KernelTerms { owner: [0; 32], sponsor: [0; 32], reward: 0, given: 2, weights: Weights::default(), max_steps: 8, max_nodes: 64, number: 0 },
        first_kernel: kernel_digest(&slbc, &slrn), min_shares: 10, start_slot: 0, number: 0,
    }
}

/// [`crate::solana_squared::autopoietic_venue::ShieldedLpVault::worth`], of what is lamports: the ladder's part, the dealer's cash, the fees and what the shares earned since they were bought.
#[test]
fn shares_of_a_frozen_venue_are_worth_what_they_were() {
    let one = u128::from(LIMIT);
    let cohort = |epoch, fee, inc, shares| Cohort { epoch, fee_start: fee, inc_start: inc, shares };
    for (base, quote, reward, dealer) in [(7, NATIVE, 7, false), (7, NATIVE, NATIVE, true), (NATIVE, 7, 8, true), (NATIVE, 7, NATIVE, false), (7, 8, NATIVE, false)] {
        let key = venue_key(base, quote, reward);
        let (slbc, slrn) = demo_kernel();
        let mut v = key.genesis(slbc, slrn).unwrap();
        v.vault.dealer = dealer.then(|| DealerBook { b: 3, cash: 123_457, inventory: vec![5, 6, 7] });
        (v.vault.base_lots, v.vault.quote) = (991, 1_000_003);
        v.vault.cohorts = vec![cohort(3, one / 3, 0, 1_009), cohort(4, 5 * one / 7, one / 9, 2_003)];
        (v.vault.cum_fee, v.vault.cum_inc) = (9 * one + 12_345, 4 * one + one / 5);
        (v.vault.fee_pot, v.vault.inc_pot) = (40_000, 20_000);
        for (epoch, debt, units) in [(3, 1_009, 1_009), (3, 1_009, 17), (4, 2_003, 2_002)] {
            let w = v.vault.worth(epoch, units).unwrap();
            let due = if base == NATIVE { w.base_lots * key.lot_size } else { 0 } + if quote == NATIVE { w.quote + w.fees } else { 0 } + if reward == NATIVE { w.patronage } else { 0 };
            let make = |debt, port| settled(short(&key.digest()), short(&v.commitment()), 9, lp_kind(epoch), debt, port, vec![]);
            let (l, c) = make(debt, PORT);
            assert_eq!(paid(&l, &c, units, Valuation::Venue(&key, &v)), Ok(due));
            // As many are out as the cohort has, and the account has what the books say.
            let (l, c) = make(debt + 1, PORT);
            assert!(paid(&l, &c, units, Valuation::Venue(&key, &v)).is_err());
            let (l, c) = make(debt, 10_000);
            assert!(paid(&l, &c, units, Valuation::Venue(&key, &v)).is_err());
        }
        let (l, c) = settled(short(&key.digest()), short(&v.commitment()), 9, lp_kind(5), 10, PORT, vec![]);
        assert!(paid(&l, &c, 10, Valuation::Venue(&key, &v)).is_err());
    }
}

/// A bin's receipt has the price of each of its lots that was sold. A lot that was not is worth a token of another asset, which this vault does not pay.
#[test]
fn a_bin_of_a_frozen_ladder_has_what_it_sold_for() {
    let kind = |bin| bin_sub_asset_kind(bin, EntrySide::Base);
    let lot = |bin, price| LadderLot { owner: DarkLadderLeg::bin_label(kind(bin)), bin_id: bin, price };
    let ladder = DarkLadderVault::new(vec![lot(1, 10), lot(2, 15), lot(2, 15), lot(3, 40)], 3).unwrap();
    let key = DarkLadderKey { asset: 7, lot_size: 1_000, number: 0 };
    let state = short(&vault_commitment(&ladder));
    for bin in 1..=3 {
        let (l, c) = settled(short(&key.bearer_vk()), state, 9, kind(bin), 1, 40, vec![]);
        let due = ladder.clone().leave_all(DarkLadderLeg::bin_label(kind(bin))).unwrap().quote_out;
        let got = paid(&l, &c, 1, Valuation::Ladder(&key, &ladder));
        if bin == 3 { assert!(due == 0 && got.is_err()) } else { assert_eq!(got, Ok(due)) }
    }
    // The other side of the bin is another right, which nobody was given.
    let (l, c) = settled(short(&key.bearer_vk()), state, 9, kind(1) + 1, 1, 40, vec![]);
    assert!(paid(&l, &c, 1, Valuation::Ladder(&key, &ladder)).is_err());
    let (l, c) = settled(short(&key.bearer_vk()), state, 9, kind(1), 1, 39, vec![]);
    assert!(paid(&l, &c, 1, Valuation::Ladder(&key, &ladder)).is_err());
}

/// A cover's receipt is worth what was posted, until it was given back.
#[test]
fn a_receipt_of_a_frozen_cover_has_what_was_posted() {
    let cover = PolytopeEscrow { cover: [3, 1, 4, 1], posted: 5_000 };
    let key = short(&cover.bearer_vk());
    let home = home_of(&key, None, &cover.commitment(), 0);
    let at = |nonce, state| settled_at(home, key, cover.bearer_state(state).unwrap(), nonce, 0, 1, 5_000, vec![]);
    let (l, c) = at(1, 1);
    assert_eq!(paid(&l, &c, 1, Valuation::Cover(&cover)), Ok(5_000));
    // A later registration shares the asset number and all but the
    // last byte. It cannot take part in live issuance or stop an exit.
    let mut b = Batch::new([1; 4], &l);
    let mut like = c.vk();
    like[3] ^= 1 << 56;
    b.register(like).unwrap();
    assert!(c.balance(b.ledger()).is_err());
    assert_eq!(paid(b.ledger(), &c, 1, Valuation::Cover(&cover)), Ok(5_000));
    assert!(paid(&l, &c, 1, Valuation::Cover(&PolytopeEscrow { posted: 5_001, ..cover })).is_err());
    for (nonce, state) in [(0, 0), (2, 2), (1, 2)] {
        let (l, c) = at(nonce, state);
        assert!(paid(&l, &c, 1, Valuation::Cover(&cover)).is_err());
    }
}

#[test]
fn bearer_bound_issuers_pay_from_their_actual_committed_state() {
    use general::{autopoietic as lp, partition};
    let k = venue_key(7, NATIVE, 7);
    let (code, order) = demo_kernel();
    let initial = k.genesis(code, order).unwrap();
    let v = initial.step(&k, 0, &AutopoieticMove::LockShieldedLp { shares: 12, open_at: Some(1) },
        &[1; 4], &Default::default()).unwrap().after;
    let vk = lp::registration(&k, rights::LP_SHAPE).unwrap().bound_vk();
    let (ledger, cell) = settled(vk, lp::commitment(&k, &v).unwrap(), 1, lp_kind(0), 12, v.vault.quote, vec![]);
    assert_eq!(paid(&ledger, &cell, 12, Valuation::Venue(&k, &v)).unwrap(), v.vault.quote);

    let key = market(Basis::Ranges { cuts: vec![2, 4, 6, 8] }, 100);
    let vk = partition::registration(&key, rights::PARTITION_SHAPE).unwrap().bound_vk();
    for prices in [None, Some(vec![0, 0, 0, 0, 100])] {
        let due = if prices.is_some() { 300 } else { 60 };
        let s = partition::State { sets: 3, prices };
        let (ledger, cell) = settled(vk, s.commitment(&key).unwrap(), 2, 4, 3, 300, vec![]);
        assert_eq!(paid(&ledger, &cell, 3, Valuation::Partition(&key, &s)).unwrap(), due);
    }

    let at = home_of(&short(&key.digest()), None, &[0; 4], 0);
    let market = State { view: View::new(), sets: 0, outcome: Some(Outcome::Valid(10)), hall: None };
    let d = ScoringDealerState::founded(1_003, 1_000_000, 5, 112, 87).unwrap();
    let dk = DealerKey::of(at, &d, 1);
    let reg = crate::solana_squared::step::closing::ProvenKey {
        terms: general::dealer_terms(&dk, &d).unwrap(), shapes: vec![rights::DEALER_SHAPE, general::RIGHTS_MARK], asset: 0,
    };
    let other = vec![(at, account(&short(&key.digest()), &short(&market.commitment())))];
    let (ledger, cell) = settled(reg.bound_vk(), general::dealer_commitment(&d).unwrap(), 3, 4, 99, PORT, other);
    assert_eq!(paid(&ledger, &cell, 99, Valuation::Dealer(&dk, &d, &key, &market)).unwrap(), 99);
}
