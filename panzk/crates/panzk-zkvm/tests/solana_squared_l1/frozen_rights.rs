// SPDX-License-Identifier: AGPL-3.0-or-later
//! Bearer rights leave a vault whose committee is gone (Lean `StepWindOut`). A batch settles in which a dealer sells ten million units of a leg to an account, which
//! puts six million of them in a pool of notes. The vault is frozen, and from then on there are the settled ledger, the holders and the Rust vault program: each
//! holder is paid out of the dealer's lamports, once, and nobody else is.
use super::*;
use dreggference_wire::pool5::{POOL5_QUAD_DEPTH, SparsePool5Tree};
use dsig_solana_wire::{claim_run::Refused as Claim, ledger_name, wind_out::rights::{self, Quote}};
use panzk_zkvm::solana_squared::{
    frozen_subasset_unwind::{StepExit, Valuation},
    market_rule::{Bits, Feed, Path, Read, Rule, Stat, Window},
    partition_key::{Basis, MarketKey, Outcome},
    partition_market::State,
    scoring_dealer::{DealerKey, DealerMove, ScoringDealerLeg, dealer_commitment, quote_bearer_fill},
    shielded_amm::{View, shield_salt},
    step::{OwingPort, StepRightsBook, account, home_of, short, wide},
};

/// Whether the program refused the opening or the claim for this reason.
fn refused(r: &TransactionResult, why: Claim) -> bool {
    says(r, &format!("Custom({})", why as u32), &[])
}

impl L1 {
    fn quote_at(&self, salt: u64) -> Pubkey {
        Pubkey::find_program_address(&[rights::QUOTE_SEED, self.vault.as_ref(), self.payer.pubkey().as_ref(), &salt.to_le_bytes()], &PROGRAM).0
    }

    fn price_right(&mut self, salt: u64, opening: &[u8]) -> TransactionResult {
        let evidence = Pubkey::new_from_array([0x96; 32]);
        let lamports = self.svm.minimum_balance_for_rent_exemption(opening.len());
        self.svm.set_account(evidence, SvmAccount { lamports, data: opening.to_vec(), owner: Pubkey::default(), executable: false, rent_epoch: u64::MAX }).unwrap();
        let accounts = vec![AccountMeta::new(self.payer.pubkey(), true), ro(self.vault), rw(self.quote_at(salt)), ro(Pubkey::default()), ro(evidence)];
        let data = [&[rights::QUOTE][..], &salt.to_le_bytes(), &[1], &0u32.to_le_bytes(), &(opening.len() as u32).to_le_bytes()].concat();
        self.send_in(&[self.ix(accounts, data)], false, 1_400_000)
    }

    fn right_counter(&self, x: &StepExit, owner: &Root) -> Pubkey {
        Pubkey::find_program_address(&[rights::BURN_SEED, self.vault.as_ref(), &bytes(&x.quote.vk), &bytes(owner)], &PROGRAM).0
    }

    fn cash_right(&mut self, salt: u64, x: &StepExit, to: Address, note: Option<(&Leaving, u64, Pubkey)>) -> TransactionResult {
        let went = |key: Root| Pubkey::find_program_address(&[l1::WENT_SEED, self.vault.as_ref(), &dsig_solana_wire::ledger_run::bytes(&key)], &PROGRAM).0;
        let mut accounts = vec![AccountMeta::new(self.payer.pubkey(), true), rw(self.vault), rw(self.quote_at(salt)), rw(went(x.cell.home)),
            rw(self.right_counter(x, &x.cell.owner)), rw(self.right_counter(x, &x.cell.home)), rw(Pubkey::new_from_array(to)), ro(Pubkey::default()), ro(Pubkey::default())];
        if let Some((leaving, run, stage)) = note {
            accounts.extend([ro(self.note_run(run)), rw(went(x.cell.owner))]);
            accounts.extend(leaving.nullifiers.map(|nf| rw(Pubkey::find_program_address(&[note_out::MARK_SEED, self.vault.as_ref(), &dsig_solana_wire::ledger_run::bytes(&x.cell.owner), &nf], &PROGRAM).0)));
            accounts.extend([ro(VERIFIER), rw(stage)]);
        }
        self.send_in(&[self.ix(accounts, [&[rights::REDEEM, 0][..], &x.holder].concat())], false, 1_400_000)
    }
}

#[test]
fn frozen_step_bearer_redemption() {
    let world = World::default();
    let mut chain = StepChain { id: [0; 50], profile: E80, solana: None, floors: None };
    let ns = ledger_name::namespace([9; 8], &chain.code(&world).unwrap());
    let user = user(41);
    let signer = VkDesc::Signer(addr(&user));
    let vault = Pubkey::find_program_address(&[l1::VAULT_SEED, &addr(&user), &ns], &PROGRAM).0;
    chain.id = solana_key(&vault.to_bytes());
    let inst = chain.instance();
    let path = Path { feed: Feed::Solana { chain: [0; 32], address: [9; 32], offset: 64 }, read: Read::Whole(Bits { lo: 0, n: 64 }), window: Window { start: 100, every: 1, count: 3 }, stat: Stat::Last };
    let mk = MarketKey { basis: Basis::Ranges { cuts: vec![100] }, q: 128, rule: Rule::Path(path), opens: 200, deadline: 1000, epoch_slots: 100, hall: None };
    let market = State { view: View::new(), sets: 0, outcome: Some(Outcome::Valid(50)), hall: None };
    let mut d = canonical_markets::dealer(&mk, 1 << 23, 0, 0).unwrap();
    let subsidy = u64::try_from(d.cash).unwrap();
    let dk = DealerKey::of([97; 4], &d, 0);
    let (vk, initial) = (short(&dk.digest()), short(&dealer_commitment(&d)));
    let home = home_of(&vk, None, &initial, 0);
    let cell = |owner| OwingPort { home, owner, kind: 0 };
    let (alice, pool) = ([81; 4], root_of(&NOTES));
    let key = ShieldedKey { asset: cell(pool).asset(), pool: wide(&home), slack: [0; 2], floor: 1, epoch_slots: 128, out: Some(WayOut::by(VERIFIER.to_bytes(), TIER)) };
    let sh = Shielded::new(key, inst, pool, 0);
    let genesis = StepLedger::genesis(vec![
        (home, account(&vk, &initial)),
        (dk.market, account(&short(&mk.digest()), &short(&market.commitment()))),
        (alice, account(&claims::vk_of(&signer), &[0; 4])),
        (pool, account(&short(&key.digest()), &sh.commitment())),
    ], &[]).unwrap();
    let execution = dsig_solana_wire::semvm::settle::name(&H, &inst, &LAID);
    let mut l = L1::open_named(&genesis.commitment(), execution, &l1::Mempool::default(), 0, ns, WIND_SLOTS);
    assert_eq!(l.vault, vault);
    let mut b = Batch::new(inst, &genesis);
    for (owner, n) in [(home, subsidy), (alice, 20_000_000)] {
        l.deposit(n, at(&owner));
        b.deposit(owner, n).unwrap();
    }
    let leg = |key, commitment, n| StepLeg { key, commitment, moves: Moves::lamports(n), auth: Auth::Claimed };
    let mut proofs = vec![];
    let mut run = |rights: StepRightsBook, tx: Transaction, proof| {
        let cells = b.transaction_with_rights(&tx, &rights).unwrap();
        let msg = rights.message(&inst, &b.claims()[proofs.len()]).unwrap();
        proofs.push(Proof::Signed { desc: signer.clone(), signature: user.sign(&msg).to_bytes() });
        proofs.push(proof);
        proofs.extend(cells);
    };
    let fill = quote_bearer_fill(&d, vec![0, 0], vec![10_000_000, 0]).unwrap();
    let trade = ScoringDealerLeg { key: dk, before: d, action: DealerMove::Trade { fill } };
    let gain;
    (d, gain) = trade.step().unwrap();
    let mut book = StepRightsBook::default();
    book.issue(home, 0, alice, 10_000_000).unwrap();
    run(book, Transaction { salt: [12; 4], legs: vec![leg(alice, [0; 4], -(gain as i64)), leg(home, short(&dealer_commitment(&d)), gain as i64)], ..Default::default() }, Proof::ScoringDealer(Box::new(trade)));
    let note = DrgPool5Note::standard(note_asset(key.asset), 6_000_000, owner_of(&[9; 32], &[8; 32]), [7; 24]);
    let owned = Owned { note, key: [9; 32], guard: [8; 32] };
    let book = StepRightsBook::transfer(home, 0, alice, pool, note.amount).unwrap();
    let keys = [alice, pool].into_iter().chain(book.keys()).collect();
    let made = sh.shield(vec![note], 0, Named { exits: vec![], keys }, 0).unwrap();
    run(book, Transaction { salt: shield_salt(&[note], 0), legs: vec![leg(alice, [0; 4], 0), leg(pool, made.after.commitment(), 0)], ..Default::default() }, Proof::Shielded(Box::new(made.leg)));
    claims::stripped(&world, &chain, b.claims(), &proofs).unwrap();
    b.proving_tape().run().unwrap();
    let last = b.ledger();
    let h = header_of(&l, &genesis.commitment(), last.commitment(), &[]);
    let check = l.checked(&h);
    l.settle_with(&h, &l.certificate(&h, &[0, 1, 2]), true, &[check]).unwrap();
    let value = || Valuation::Dealer(&dk, &d, &mk, &market);
    let a = cell(alice).frozen_exit(last, 4_000_000, value()).unwrap();
    let p = cell(pool).frozen_exit(last, 6_000_000, value()).unwrap();
    assert_eq!((a.quote.lamports, p.quote.lamports), (4_000_000, 6_000_000));
    // Nobody has more than her cell does, and nobody without one has any.
    assert!(cell(alice).frozen_exit(last, 4_000_001, value()).is_err());
    assert!(cell([82; 4]).frozen_exit(last, 1, value()).is_err());
    assert!(OwingPort { kind: 1, ..cell(alice) }.frozen_exit(last, 1, value()).is_err());

    // While the vault lives its ledger pays.
    assert!(says(&l.price_right(1, &a.issuer), "InvalidAccountData", &[]));
    l.warp(LEASE_SLOTS + WIND_SLOTS + 1);
    l.wind_out().unwrap();

    // The venue owes ten million: there is no quote for more, nor for its debt, its place in the registry or its market's outcome by anybody's word.
    let of = |units: u64, issuer: &[u8]| [&issuer[..8], &units.to_le_bytes(), &issuer[16..]].concat();
    assert!(refused(&l.price_right(2, &of(10_000_001, &a.issuer)), Claim::Amount));
    let opening = wind_out::DATA - 1;
    for (at, why) in [(16 + opening + 96 + 128, Claim::Account), (16 + 2 * opening, Claim::Account), (a.issuer.len() - 12, Claim::Account)] {
        let mut bad = a.issuer.clone();
        bad[at] ^= 1;
        assert_eq!(Quote::read(&last.commitment(), last.inbox, &bad), Err(why));
        assert!(refused(&l.price_right(2, &bad), why));
    }

    let bob = [0xb0; 32];
    let balance = |l: &L1| l.svm.get_balance(&Pubkey::new_from_array(bob)).unwrap_or(0);
    let had = (balance(&l), l.svm.get_balance(&l.vault).unwrap());
    let priced = units(l.price_right(3, &a.issuer));
    // Alice signs. She has four million: not five, not three, and not the pool's six.
    for (salt, n, why) in [(4, 5_000_000, Claim::Account), (5, 3_000_000, Claim::Signature)] {
        units(l.price_right(salt, &of(n, &a.issuer)));
        assert!(refused(&l.cash_right(salt, &a, bob, None), why));
    }
    units(l.price_right(6, &p.issuer));
    let not_hers = StepExit { holder: [&a.holder[..opening], &p.holder[opening..]].concat(), ..p.clone() };
    assert!(refused(&l.cash_right(6, &not_hers, bob, None), Claim::Account));
    // She does not sign for the pool.
    assert!(refused(&l.cash_right(6, &p, bob, None), Claim::Signature));
    assert_eq!((balance(&l), l.svm.get_balance(&l.vault).unwrap()), had);

    let paid = units(l.cash_right(3, &a, bob, None));
    println!("a right out of a frozen vault: the quote {priced} CU, the payment {paid} CU");
    assert_eq!((balance(&l), l.svm.get_balance(&l.vault).unwrap()), (had.0 + 4_000_000, had.1 - 4_000_000));
    // The quote is gone, and with a new one her cell still has nothing left. The venue has the lamports and owes six million more.
    assert!(l.cash_right(3, &a, bob, None).is_err());
    units(l.price_right(7, &a.issuer));
    assert!(refused(&l.cash_right(7, &a, bob, None), Claim::Amount));
    assert_eq!(l.vault_u64(l1::V_ESCAPED), 4_000_000);

    // The note's owner proves its spend, for bob, of this right.
    let mut tree = SparsePool5Tree::new(POOL5_QUAD_DEPTH).unwrap();
    tree.insert(note.commitment()).unwrap();
    let x = p.leave_note(&vault.to_bytes(), &made.after, &tree, &owned, bob, [3; 32]).unwrap();
    let so = std::env::var_os("DSIG_SOLANA_SBF_SO").map_or_else(|| root().join("dsig-v2/crates/dsig-solana-sbf/target/deploy/dsig_solana_sbf.so"), Into::into);
    l.svm.add_program(VERIFIER, &std::fs::read(&so).unwrap_or_else(|e| panic!("{}: {e}", so.display()))).unwrap();
    l.svm.airdrop(&l.payer.pubkey(), 1_000_000_000_000).unwrap();
    let key = l.seal_spend_key();
    let stage = l.stage_proof(key, 71, &x.proof);
    let begun = |x: &Leaving| [&[1][..], &LAID, &chain.shown(&world).unwrap(), &x.shown(), &made.after.key_shown(), &p.holder[..opening]].concat();
    let unspent = made.after.shown_unspent(&x.nullifiers).unwrap();
    let read = |l: &mut L1, salt: u64, x: &Leaving| {
        let accounts = vec![AccountMeta::new(l.payer.pubkey(), true), ro(vault), rw(l.note_run(salt)), ro(Pubkey::default())];
        units(l.send_in(&[l.ix(accounts, [&[rights::OPEN_NOTE][..], &salt.to_le_bytes(), &begun(x)].concat())], false, 1_400_000));
        for item in &unspent {
            units(l.note_item(salt, item));
        }
    };
    read(&mut l, 73, &x);
    // It is no spend of lamports: neither by the run for a right, nor by one of its own.
    assert!(says(&l.note_pay(73, &dsig_solana_wire::ledger_run::bytes(&pool), bob, &x.nullifiers, stage), "MissingRequiredSignature", &[]));
    assert!(no(&l.note_open(74, &begun(&x)), No::Amount));
    // The proof names bob, and six million units.
    let eve = [0xe0; 32];
    assert!(no(&l.cash_right(6, &p, eve, Some((&x, 73, stage))), No::Order));
    let to_eve = Leaving { to: eve, ..x.clone() };
    read(&mut l, 75, &to_eve);
    assert!(no(&l.cash_right(6, &p, eve, Some((&to_eve, 75, stage))), No::Receipt));
    let fewer = Leaving { out: 5_000_000, ..x.clone() };
    read(&mut l, 76, &fewer);
    units(l.price_right(8, &of(5_000_000, &p.issuer)));
    assert!(no(&l.cash_right(8, &p, bob, Some((&fewer, 76, stage))), No::Receipt));
    // The spend of six million is no claim on five.
    assert!(refused(&l.cash_right(8, &p, bob, Some((&x, 73, stage))), Claim::Signature));
    assert_eq!(l.vault_u64(l1::V_ESCAPED), 4_000_000);

    let paid = units(l.cash_right(6, &p, bob, Some((&x, 73, stage))));
    println!("a note of a right out of a frozen vault: the payment {paid} CU");
    assert_eq!((balance(&l), l.svm.get_balance(&l.vault).unwrap()), (had.0 + 10_000_000, had.1 - 10_000_000));
    assert_eq!(l.vault_u64(l1::V_ESCAPED), 10_000_000);
    for (owner, n) in [(alice, 4_000_000), (pool, 6_000_000), (home, 10_000_000)] {
        let b = l.svm.get_account(&l.right_counter(&a, &owner)).unwrap();
        assert_eq!(u64::from_le_bytes(b.data[8..16].try_into().unwrap()), n);
    }
    // The same note, with its proof checked once more and a new quote: the vault has its nullifiers.
    let again = l.stage_proof(key, 72, &x.proof);
    units(l.price_right(9, &p.issuer));
    assert!(says(&l.cash_right(9, &p, bob, Some((&x, 73, again))), "InvalidSeeds", &[]));
    assert_eq!(l.vault_u64(l1::V_ESCAPED), 10_000_000);
    // Who asked for a quote that was not used has its rent back.
    let accounts = vec![AccountMeta::new(l.payer.pubkey(), true), ro(vault), rw(l.quote_at(9))];
    l.send(&[l.ix(accounts, vec![rights::CLOSE])], false).unwrap();
    assert!(l.svm.get_account(&l.quote_at(9)).is_none_or(|a| a.lamports == 0));
}

/// Start from the same frozen snapshot format as an LP lock. The quote
/// opens the issuer and negative cell. The independent spend binds the
/// holder pool, asset, amount, recipient and both nullifiers.
#[test]
fn frozen_bound_lp_note() {
    use panzk_zkvm::solana_squared::{
        autopoietic_venue::{AutopoieticMove, Curve, DepthCurve, VenueKey, demo_kernel, kernel_digest, lp_kind},
        bounty::KernelTerms, venue_circuit::general::autopoietic as lp,
    };
    let world = World::default();
    let mut chain = StepChain { id: [0; 50], profile: E80, solana: None, floors: None };
    let ns = ledger_name::namespace([9; 8], &chain.code(&world).unwrap());
    let vault = Pubkey::find_program_address(&[l1::VAULT_SEED, &addr(&user(41)), &ns], &PROGRAM).0;
    chain.id = solana_key(&vault.to_bytes());
    let inst = chain.instance();
    let (code, order) = demo_kernel();
    let terms = VenueKey {
        base: 7, quote: 0, reward: 7, lot_size: 100_000, prices: vec![100_000, 120_000, 140_000],
        kappa_bps: 120, kappa_prime_bps: 80, dealer: None, compile_bps: 1500, keeper_bps: 500,
        reserve_floor: 100, epoch_cap: 1000, epoch_slots: 8, liquidity: DepthCurve { target: 200, per_slot: 20 },
        feeds: vec![], keeper: Curve { grace: 1, per_slot: 20, cap: 100 },
        kernel: KernelTerms { owner: [0; 32], sponsor: [0; 32], reward: 50, given: 2, weights: Default::default(),
            max_steps: 8, max_nodes: 64, number: 0 },
        first_kernel: kernel_digest(&code, &order), min_shares: 1, start_slot: 0, number: 0,
    };
    let shares = 64;
    let v = terms.genesis(code, order).unwrap().step(&terms, 0,
        &AutopoieticMove::LockShieldedLp { shares, open_at: Some(1) }, &inst, &Default::default()).unwrap().after;
    let vk = lp::registration(&terms, rights::LP_SHAPE).unwrap().bound_vk();
    let com = lp::commitment(&terms, &v).unwrap();
    let home = home_of(&vk, None, &com, 77);
    let pool = root_of(&NOTES);
    let cell = OwingPort { home, kind: lp_kind(0), owner: pool };
    let debt = OwingPort { owner: home, ..cell };
    let word = |c: OwingPort, n: i64| (c.key(), account(&c.vk(), &[n as u64, c.owner[1], c.owner[2], c.owner[3]]));
    let key = ShieldedKey { asset: cell.asset(), pool: wide(&home), slack: [0; 2], floor: 1, epoch_slots: 128,
        out: Some(WayOut::by(VERIFIER.to_bytes(), TIER)) };
    let note = DrgPool5Note::standard(note_asset(key.asset), shares, owner_of(&[9; 32], &[8; 32]), [7; 24]);
    let owned = Owned { note, key: [9; 32], guard: [8; 32] };
    let sh = Shielded::new(key, inst, pool, 0).shield(vec![note], 0, Named { exits: vec![], keys: vec![pool] }, 0).unwrap().after;
    let mut issuer = account(&vk, &com);
    let panzk_zkvm::solana_squared::Account::Vk(a) = &mut issuer else { unreachable!() };
    a.port = vec![(0, 0), (terms.base, i128::from(v.vault.base_lots * terms.lot_size))];
    let genesis = StepLedger::genesis(vec![
        (home, issuer), (pool, account(&short(&key.digest()), &sh.commitment())),
        word(cell, shares as i64), word(debt, -(shares as i64)),
    ], &[cell.vk()]).unwrap();
    let execution = dsig_solana_wire::semvm::settle::name(&H, &inst, &LAID);
    let mut l = L1::open_named(&genesis.commitment(), execution, &l1::Mempool::default(), 0, ns, WIND_SLOTS);
    let mut b = Batch::new(inst, &genesis);
    let cash = v.vault.quote;
    assert_eq!(cash, 6_400_000);
    l.deposit(cash, at(&home));
    b.deposit(home, cash).unwrap();
    let last = b.ledger();
    let h = header_of(&l, &genesis.commitment(), last.commitment(), &[]);
    let check = l.checked(&h);
    l.settle_with(&h, &l.certificate(&h, &[0, 1, 2]), true, &[check]).unwrap();
    l.warp(LEASE_SLOTS + WIND_SLOTS + 1);
    l.wind_out().unwrap();
    let p = cell.frozen_exit(last, shares, Valuation::Venue(&terms, &v)).unwrap();
    assert_eq!((p.quote.debt, p.quote.lamports), (shares, cash));
    let priced = units(l.price_right(6, &p.issuer));
    let bob = [0xb0; 32];
    let mut tree = SparsePool5Tree::new(POOL5_QUAD_DEPTH).unwrap();
    tree.insert(note.commitment()).unwrap();
    let x = p.leave_note(&vault.to_bytes(), &sh, &tree, &owned, bob, [3; 32]).unwrap();
    let so = std::env::var_os("DSIG_SOLANA_SBF_SO").map_or_else(|| root().join("dsig-v2/crates/dsig-solana-sbf/target/deploy/dsig_solana_sbf.so"), Into::into);
    l.svm.add_program(VERIFIER, &std::fs::read(so).unwrap()).unwrap();
    l.svm.airdrop(&l.payer.pubkey(), 1_000_000_000_000).unwrap();
    let key = l.seal_spend_key();
    let stage = l.stage_proof(key, 71, &x.proof);
    let opening = wind_out::DATA - 1;
    let begun = [&[1][..], &LAID, &chain.shown(&world).unwrap(), &x.shown(), &sh.key_shown(), &p.holder[..opening]].concat();
    let salt = 73u64;
    let accounts = vec![AccountMeta::new(l.payer.pubkey(), true), ro(vault), rw(l.note_run(salt)), ro(Pubkey::default())];
    units(l.send_in(&[l.ix(accounts, [&[rights::OPEN_NOTE][..], &salt.to_le_bytes(), &begun].concat())], false, 1_400_000));
    for item in &sh.shown_unspent(&x.nullifiers).unwrap() { units(l.note_item(salt, item)); }
    let recipient = Pubkey::new_from_array(bob);
    let had = l.svm.get_balance(&recipient).unwrap_or_default();
    let paid = units(l.cash_right(6, &p, bob, Some((&x, salt, stage))));
    assert_eq!(l.vault_u64(l1::V_ESCAPED), cash);
    assert_eq!(l.svm.get_balance(&recipient), Some(had + cash));
    assert!(l.cash_right(6, &p, bob, Some((&x, salt, stage))).is_err());
    eprintln!("frozen bound LP note: {priced} quote CU, {paid} payment CU");
}
