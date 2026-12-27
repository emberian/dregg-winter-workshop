// SPDX-License-Identifier: AGPL-3.0-or-later
//! Price the engine's books with the emitted program, then actually pay each
//! receipt in the seven-instruction vault. Use the real note verifier too.
use super::*;
use crate::solana_squared::{
    Account as Record,
    autopoietic_venue::{Cohort, DealerBook, demo_kernel, lp_kind},
    dark_ladder::{DarkLadderKey, DarkLadderLeg, DarkLadderVault, EntrySide, LadderLot, bin_sub_asset_kind, vault_commitment},
    evidence::{PolytopeEscrow, VkDesc},
    partition_key::{Basis, Outcome},
    partition_market::State,
    scoring_dealer::{DealerKey, ScoringDealerState, dealer_commitment},
    shielded_amm::View,
    step::{LIMIT, Ledger, OwingPort, account, claims::vk_of, home_of,
        rights::frozen::{CustodyNote, StepExit, Valuation, tests::{market as partition, settled_for, venue_key}}},
};
use dsig_solana_wire::escape_item::{self as item, rights as wire};

fn signer_record() -> Record {
    let key = Keypair::new_from_array([41; 32]).pubkey().to_bytes();
    account(&vk_of(&VkDesc::Signer(key)), &ZERO)
}

fn stream(c: &mut Chain, body: &[u8]) -> (Address, Vec<u8>) {
    if body.len() <= 2400 {
        return (Address::default(), [&[0][..], body].concat());
    }
    let from = Address::new_from_array([0xf7; 32]);
    c.svm.set_account(from, Account { lamports: 1 << 40, data: body.to_vec(), owner: Address::default(), executable: false, rent_epoch: u64::MAX }).unwrap();
    (from, [&[1][..], &0u32.to_le_bytes(), &(body.len() as u32).to_le_bytes()].concat())
}

fn chain(l: &Ledger) -> (Chain, Pins) {
    let pins = Pins { instance: INST, verifier: VERIFIER.to_bytes(), tier: 1 };
    let mut c = Chain::new(&bytes(&l.root()), &pins);
    c.svm.warp_to_slot(100 + WIND + 1);
    c.svm.airdrop(&BOB.into(), 2_000_000).unwrap();
    (c, pins)
}

fn begin(c: &mut Chain, req: &wire::Request, raw: &[u8]) -> Result<Address, Option<u32>> {
    let (issue, price) = wire::split(req.root, req.inbox, raw).unwrap();
    c.salt += 1;
    let me = c.me();
    let run = Address::find_program_address(&[item::ACCOUNT_SEED, me.as_ref(), &wire::run_salt(c.salt)], &PROGRAM).0;
    let (src, data) = stream(c, issue);
    let first = c.send(PROGRAM, vec![signer(me), rw(run), ro(Address::default()), ro(src)], &req.issue(c.salt, &data))?;
    let (src, data) = stream(c, price);
    let second = c.send(PROGRAM, vec![signer(me), rw(run), ro(src)], &wire::price(&data))?;
    println!("{} lamports, issuer {first} CU, price {second} CU", req.lamports);
    Ok(run)
}

fn pay(l: &Ledger, x: StepExit, due: u64, private: Option<(&Shielded, &Owned)>) {
    pay_next(&mut chain(l), l, x, due, private, [0, 0]);
}

/// The first receipt of a particular holder. Earlier receipts of other
/// holders have already retired some units and charged some lamports.
fn pay_next(chain: &mut (Chain, Pins), l: &Ledger, x: StepExit, due: u64, private: Option<(&Shielded, &Owned)>, [retired, charged]: [u64; 2]) {
    let q = x.quote;
    assert_eq!(q.lamports, due);
    let (c, pins) = chain;
    let owner = x.cell.owner;
    let balance = x.cell.balance(l).unwrap() as u64;
    let (me, vault, root, p) = (c.me(), c.vault, bytes(&l.root()), pins.to_bytes());
    let proof = private.map(|(pool, note)| x.custody_note(vault.as_array(), pool, note, BOB, 1, [82; 32]).unwrap());
    let bundle = x.custody_bundle(proof.as_ref()).unwrap();
    let (issuer, holder, proof) = CustodyNote::read_bundle(&bundle).unwrap();
    let ask = wire::Request { vault: vault.as_array(), root: &root, inbox: l.inbox, pins: &p, to: &BOB, lamports: due };
    assert_eq!(begin(c, &wire::Request { lamports: due + 1, ..ask }, issuer), Err(Some(1629)));
    let run = begin(c, &ask, issuer).unwrap();
    let find = |seeds: &[&[u8]]| Address::find_program_address(seeds, &PROGRAM).0;
    let id = proof.as_ref().map_or_else(|| wire::cell_id(&HostKeccak256, &q.vk, &owner), |n| n.nullifier);
    let share = find(&[item::SHARE_SEED, vault.as_ref(), &root, &id]);
    let counts = wire::counts(&HostKeccak256, &q, &owner).map(|k| find(&[item::COUNT_SEED, vault.as_ref(), &root, &k]));
    let body = [holder, proof.as_ref().map_or(&[][..], |n| n.key.as_slice())].concat();
    let (src, data) = stream(c, &body);
    let mut accounts = vec![signer(me), rw(run), ro(Address::default()), ro(src)];
    if proof.is_none() {
        accounts.extend([signer(me), ro(vault), rw(share)]);
        accounts.extend(counts.map(rw));
    }
    let data = ask.redeem(&id, proof.as_ref().map(|n| &n.anchor), &data);
    for off in [10, 42, 218, 250] {
        let mut changed = data.clone();
        changed[off] ^= 1;
        assert_eq!(c.send(PROGRAM, accounts.clone(), &changed), Err(Some(1630)), "offset {off}");
    }
    println!("holder {} CU", c.send(PROGRAM, accounts, &data).unwrap());
    if let Some(n) = proof {
        let vk = c.seal(1, note_key());
        let stage = c.check(vk, note_key(), &n.proof);
        for block in &n.blocks {
            let (src, data) = stream(c, block);
            c.send(PROGRAM, vec![signer(me), rw(run), ro(src)], &[&[ITEMS][..], &data].concat()).unwrap();
        }
        assert!(c.data(&share).is_empty());
        assert_eq!(c.certify(run, stage), Err(Some(1353)));
        let mut metas = vec![signer(me), rw(run), ro(VERIFIER), rw(stage), ro(vault), ro(Address::default()), rw(share)];
        metas.extend(counts.map(rw));
        assert_eq!(c.send(PROGRAM, metas.clone(), &wire::certify(&q, q.debt + 1)), Err(Some(1638)));
        c.send(PROGRAM, metas, &wire::certify(&q, balance)).unwrap();
    }
    for (at, value) in counts.iter().zip([q.units, retired + q.units, charged + due]) {
        assert_eq!(&c.data(at)[8..], &value.to_le_bytes());
    }
    let before = c.lamports(&BOB);
    assert!(c.escape(run, &id, &EVE).is_err());
    c.escape(run, &id, &BOB).unwrap();
    assert_eq!(c.escape(run, &id, &BOB), Err(Some(22)));
    assert_eq!(c.lamports(&BOB), before + due);
    c.close(run).unwrap();
}

#[test]
fn a_cover_note_leaves_its_pool() {
    let cover = PolytopeEscrow { cover: [3, 1, 4, 1], posted: 5_000 };
    let key_vk = short(&cover.bearer_vk());
    let home = home_of(&key_vk, None, &cover.commitment(), 0);
    let asset = OwingPort { home, kind: 0, owner: NOTES }.asset();
    let mut note = owned(1, 1);
    note.note.asset_id = note_asset(asset);
    let pool = Shielded::new(ShieldedKey { asset, ..key() }, INST, NOTES, 0)
        .shield(vec![note.note], 0, Opening { exits: vec![], keys: vec![] }, 1).unwrap().after;
    let holder = account(&short(&pool.key.digest()), &pool.commitment());
    let (l, c) = settled_for(home, key_vk, cover.bearer_state(1).unwrap(), 1, 0, 1, cover.posted, vec![], NOTES, holder);
    pay(&l, c.frozen_exit(&l, 1, Valuation::Cover(&cover)).unwrap(), cover.posted, Some((&pool, &note)));
}

#[test]
fn the_ladder_pays_sales_only_when_the_whole_book_fits() {
    let kind = |bin| bin_sub_asset_kind(bin, EntrySide::Base);
    let lot = |bin, price| LadderLot { owner: DarkLadderLeg::bin_label(kind(bin)), bin_id: bin, price };
    let ladder = DarkLadderVault::new(vec![lot(1, 10), lot(2, 15), lot(2, 15), lot(3, 40)], 3).unwrap();
    let k = DarkLadderKey { asset: 7, lot_size: 1_000, number: 0 };
    let (vk, state) = (short(&k.bearer_vk()), short(&vault_commitment(&ladder)));
    let home = home_of(&vk, None, &state, 77);
    let make = |port| settled_for(home, vk, state, 9, kind(2), 1, port, vec![], NOTES, signer_record());
    let (l, c) = make(40);
    let due = ladder.clone().leave_all(DarkLadderLeg::bin_label(kind(2))).unwrap().quote_out;
    let x = c.frozen_exit(&l, 1, Valuation::Ladder(&k, &ladder)).unwrap();
    // With 39 the claimant's 30 still fit. The other bin's 10 would not.
    let (low, holder) = make(39);
    assert!(holder.frozen_exit(&low, 1, Valuation::Ladder(&k, &ladder)).is_err());
    let (_, valuation) = wire::split(&bytes(&l.root()), l.inbox, &x.issuer).unwrap();
    let debt = OwingPort { owner: home, ..holder };
    let raw = [&x.issuer[..16], &low.opening(&home).unwrap(), &low.opening(&debt.key()).unwrap(), valuation].concat();
    let (mut net, pins) = chain(&low);
    let vault = net.vault;
    let req = wire::Request { vault: vault.as_array(), root: &bytes(&low.root()), inbox: low.inbox, pins: &pins.to_bytes(), to: &BOB, lamports: due };
    assert_eq!(begin(&mut net, &req, &raw), Err(Some(1614)));
    pay(&l, x, due, None);
}

#[test]
fn native_cohort_components_match_worth() {
    let one = u128::from(LIMIT);
    for (base, quote, reward) in [(7, NATIVE, 7), (7, NATIVE, NATIVE), (NATIVE, 7, 8), (NATIVE, 7, NATIVE), (7, 8, NATIVE)] {
        let k = venue_key(base, quote, reward);
        let (slbc, slrn) = demo_kernel();
        let mut v = k.genesis(slbc, slrn).unwrap();
        v.vault.dealer = Some(DealerBook { b: 3, cash: 123_457, inventory: vec![5, 6, 7] });
        (v.vault.base_lots, v.vault.quote) = (991, 1_000_003);
        v.vault.cohorts = vec![
            Cohort { epoch: 3, fee_start: one / 3, inc_start: 0, shares: 1_009 },
            Cohort { epoch: 4, fee_start: 5 * one / 7, inc_start: one / 9, shares: 2_003 },
        ];
        (v.vault.cum_fee, v.vault.cum_inc) = (9 * one + 12_345, 4 * one + one / 5);
        (v.vault.fee_pot, v.vault.inc_pot) = (40_000, 20_000);
        let w = v.vault.worth(4, 2_003).unwrap();
        let due = if base == NATIVE { w.base_lots * k.lot_size } else { 0 } + if quote == NATIVE { w.quote + w.fees } else { 0 } + if reward == NATIVE { w.patronage } else { 0 };
        let (vk, state) = (short(&k.digest()), short(&v.commitment()));
        let (l, c) = settled_for(home_of(&vk, None, &state, 77), vk, state, 9, lp_kind(4), 2_003, HELD, vec![], NOTES, signer_record());
        pay(&l, c.frozen_exit(&l, 2_003, Valuation::Venue(&k, &v)).unwrap(), due, None);
    }
}

#[test]
fn every_dealer_basis_pays_its_market_price() {
    let q = 1 << 20;
    for (basis, outcome) in [
        (Basis::Ranges { cuts: vec![100, 200, 200] }, Some(Outcome::Valid(200))),
        (Basis::Tranches { attach: vec![0, 5, 1_000, 2 << 20] }, Some(Outcome::Valid(777))),
        (Basis::Waterfall { unit: 3, owed: vec![0, 10, 5_000, 4_000_000] }, Some(Outcome::Valid(36))),
        (Basis::Escrow, Some(Outcome::Valid(0))),
        (Basis::Spline { cells: 4, width: 37, degree: 2 }, Some(Outcome::Valid(36))),
        (Basis::Knots { degree: 2, knots: vec![0, 0, 0, 12, 12, 40, 40, 40], step: 4 }, Some(Outcome::Valid(26))),
        (Basis::Ranges { cuts: vec![10, 20] }, Some(Outcome::Failure)),
        (Basis::Escrow, None),
    ] {
        let k = partition(basis, q);
        let prices = k.pays(outcome.as_ref().unwrap_or(&Outcome::Failure)).unwrap();
        let legs = k.basis.legs();
        let market = home_of(&short(&k.digest()), None, &ZERO, 0);
        let state = State { view: View::new(0), sets: 3, outcome, hall: None };
        let units = 9_000_001;
        let mut paid = 0;
        for (i, price) in prices.iter().enumerate() {
            let due = (u128::from(units) * u128::from(*price) / u128::from(q)) as u64;
            if due == 0 { continue; }
            let inventory = (0..legs).map(|j| if j == i { 0 } else { 1_000 * j as u64 }).collect();
            let d = ScoringDealerState { b: 1, cash: -5, inventory, states: vec![vec![0; legs]; 2], kappa_bps: 1, kappa_prime_bps: 2 };
            let dk = DealerKey::of(market, &d, 0);
            let (vk, cm) = (short(&dk.digest()), short(&dealer_commitment(&d)));
            let others = vec![(market, account(&short(&k.digest()), &short(&state.commitment())))];
            let (l, c) = settled_for(home_of(&vk, None, &cm, 77), vk, cm, 3, i as u64, units, HELD, others, NOTES, signer_record());
            println!("{:?} leg {i}", k.basis);
            pay(&l, c.frozen_exit(&l, units, Valuation::Dealer(&dk, &d, &k, &state)).unwrap(), due, None);
            paid += 1;
        }
        assert!(paid > 0);
    }
}

/// The four and six of FrozenVenueRights.Worked, against an escrow
/// market which resolved in favour of the first leg.
#[test]
fn a_signer_and_a_note_retire_the_same_debt() {
    use crate::solana_squared::step::Batch;
    let k = partition(Basis::Escrow, 1 << 20);
    let market = home_of(&short(&k.digest()), None, &ZERO, 0);
    let state = State { view: View::new(0), sets: 10, outcome: Some(Outcome::Valid(0)), hall: None };
    let d = ScoringDealerState { b: 1, cash: 0, inventory: vec![0, 10], states: vec![vec![0; 2]; 2], kappa_bps: 1, kappa_prime_bps: 2 };
    let dk = DealerKey::of(market, &d, 0);
    let (vk, cm) = (short(&dk.digest()), short(&dealer_commitment(&d)));
    let home = home_of(&vk, None, &cm, 77);
    let public = OwingPort { home, kind: 0, owner: [0x51, 1, 2, 3] };
    let private = OwingPort { owner: NOTES, ..public };
    let debt = OwingPort { owner: home, ..public };
    let asset = private.asset();
    let mut note = owned(2, 6);
    note.note.asset_id = note_asset(asset);
    let pool = Shielded::new(ShieldedKey { asset, ..key() }, INST, NOTES, 0)
        .shield(vec![note.note], 0, Opening { exits: vec![], keys: vec![] }, 1).unwrap().after;
    let word = |c: OwingPort, n: i64| (c.key(), account(&c.vk(), &[n as u64, c.owner[1], c.owner[2], c.owner[3]]));
    let mut dealer = account(&vk, &cm);
    let Record::Vk(rec) = &mut dealer else { unreachable!() };
    rec.nonce = 3;
    let genesis = Ledger::genesis(vec![
        (market, account(&short(&k.digest()), &short(&state.commitment()))), (home, dealer),
        (public.owner, signer_record()), (NOTES, account(&short(&pool.key.digest()), &pool.commitment())),
        word(public, 4), word(private, 6), word(debt, -10),
    ], &[public.vk()]).unwrap();
    let mut batch = Batch::new(INST, &genesis);
    batch.deposit(home, 10).unwrap();
    let l = batch.ledger();
    let ask = |c: OwingPort, n| c.frozen_exit(l, n, Valuation::Dealer(&dk, &d, &k, &state)).unwrap();
    let mut net = chain(l);
    let had = net.0.lamports(&BOB);
    pay_next(&mut net, l, ask(public, 4), 4, None, [0, 0]);
    pay_next(&mut net, l, ask(private, 6), 6, Some((&pool, &note)), [4, 4]);
    assert_eq!(net.0.lamports(&BOB), had + 10);
}
