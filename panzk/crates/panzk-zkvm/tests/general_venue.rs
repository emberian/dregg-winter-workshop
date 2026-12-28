// SPDX-License-Identifier: AGPL-3.0-or-later
//! Full transactions for every general venue book through the step and closing
//! books. Descriptors are required inputs, including on a freshly emitted tree.

use panzk_zkvm::sem_vm::SemTileCounts;
use panzk_zkvm::solana_squared::{
    Account, NATIVE,
    step::{
        Auth, Batch, Keys as Signers, Ledger, Moves, Root, StepLeg, Transaction, account, chain, tx_of,
        claims::Claim,
        closing::{Place, ProgramCall, ProvenKey, Shown, closing_book, descriptor, room},
        fold::Keys,
    },
};

const ZERO: Root = [0; 4];
const INST: Root = [11, 22, 33, 44];
const POOL: Root = [1, 0, 0, 0];
const BUYER: Root = [2, 0, 0, 0];
const TOKEN: u64 = 77;

fn verifier_dir() -> std::path::PathBuf {
    std::env::var_os("SSQ_VERIFIER_DIR")
        .map(std::path::PathBuf::from)
        .unwrap_or_else(|| {
            std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("artifacts/sem_vm/verifier")
        })
}

/// A sweep crosses more than one old four-lot block. The one-time
/// buyer signs its own leg in the step, leaving only the vault to show.
#[test]
fn general_ladder_closes_one_signed_sweep() {
    use panzk_zkvm::solana_squared::dark_ladder::{DarkLadderKey, DarkLadderVault, LadderLot};
    use panzk_zkvm::solana_squared::venue_circuit::general as venue;

    let dir = verifier_dir();
    let shape = descriptor(&dir, venue::LADDER_SHAPE).unwrap();
    let key = DarkLadderKey { asset: TOKEN, lot_size: 17, number: 1 };
    let vk = ProvenKey { shapes: vec![shape.digest()], terms: venue::ladder_terms(&key), asset: TOKEN }.bound_vk();
    let lots = (1..=21).map(|i| LadderLot { owner: [i as u8; 32], bin_id: i, price: 100 + i }).collect();
    let before = DarkLadderVault::new(lots, 0).unwrap();
    let mut after = before.clone();
    after.move_cursor(13).unwrap();
    let mut market = account(&vk, &venue::ladder_commitment(&key, &before).unwrap());
    let Account::Vk(ref mut v) = market else { unreachable!() };
    v.port = vec![(NATIVE, 0), (TOKEN, i128::from(before.base_x * key.lot_size))];
    let buyer = Signers::new([1; 32]);
    let ledger = Ledger::genesis(vec![(POOL, market), (BUYER, account(&buyer.vk(), &ZERO))], &[]).unwrap();
    let mut b = Batch::new(INST, &ledger);
    b.deposit(BUYER, 50_000).unwrap();
    let salt = [17, 0, 0, 0];
    let tx = tx_of(&salt, &[], [BUYER, POOL].into_iter());
    let pays = Moves { lamports: -(after.quote_y as i64), asset: TOKEN, amount: (13 * key.lot_size) as i64 };
    let signed = buyer.sign(0, &b.leg_digest(&tx, &BUYER, &ZERO, &pays).unwrap()).unwrap();
    let moves = Moves { lamports: -pays.lamports, asset: TOKEN, amount: -pays.amount };
    let legs = vec![
        StepLeg { key: BUYER, commitment: ZERO, moves: pays, auth: Auth::Signed(signed) },
        StepLeg { key: POOL, commitment: venue::ladder_commitment(&key, &after).unwrap(), moves, auth: Auth::Claimed },
    ];
    b.transaction(&Transaction { salt, legs, ..Transaction::default() }).unwrap();
    assert_eq!(b.claims().len(), 1);
    let claim = b.claims()[0].clone();
    let place = Place::of(&INST, &claim).unwrap().outs();
    let run = venue::sweep(&key, &before, &after, place).unwrap();
    let leg = run.bound(&INST, &claim, &shape, venue::ladder_room(), [57; 32]).unwrap();
    let wire = ProgramCall::from_node_bytes(&leg.node_bytes().unwrap()).unwrap();
    wire.check_node(&INST, &claim).unwrap();
    let (batch, _) = b.prove_child("small", [49; 32]).unwrap();
    let (book, keys) = (closing_book(), Keys::read(&dir).unwrap());
    for shown in [Shown::Bound(&claim, &leg), Shown::Transmitted(&claim, &wire)] {
        let exec = book.run(&INST, &keys, &batch, &[shown]).unwrap();
        assert_eq!(exec.statement.outs[1..5], ZERO);
        assert_eq!(exec.activation_counts[18], 1);
        assert!(SemTileCounts::of(&exec).fits(&room()));
    }
    assert!(book.run(&INST, &keys, &batch, &[]).is_err());
    assert!(book.run(&INST, &keys, &batch, &[Shown::Proven(&claim, &leg)]).is_err());
    let mut wrong_gain = claim.clone();
    let Claim::Leg { moves, .. } = &mut wrong_gain else { unreachable!() };
    moves.amount += 1;
    assert!(wire.check_node(&INST, &wrong_gain).is_err());
    for shown in [Shown::Bound(&wrong_gain, &leg), Shown::Transmitted(&wrong_gain, &wire)] {
        assert!(book.run(&INST, &keys, &batch, &[shown]).is_err());
    }
    let mut wrong = claim.clone();
    let Claim::Leg { nonce, .. } = &mut wrong else { unreachable!() };
    *nonce += 1;
    assert!(wire.check_node(&INST, &wrong).is_err());
    assert!(book.run(&INST, &keys, &batch, &[Shown::Bound(&wrong, &leg)]).is_err());
}

/// Variable-arity general `Dealer` closes in `ClosingBook` for both binary
/// (`K = 2`) and quadratic B-spline (`K = 5`) markets under one descriptor,
/// and refuses RED any transaction omitting the reserved `RIGHTS` leg.
#[test]
fn general_dealer_closes_binary_and_bspline_and_refuses_missing_rights_leg() {
    use panzk_zkvm::solana_squared::scoring_dealer::{
        DealerKey, DealerMove, Q62_ONE, ScoringDealerLeg, ScoringDealerState, quote_bearer_fill,
    };
    use panzk_zkvm::solana_squared::venue_circuit::general as venue;

    let dir = verifier_dir();
    let shape = descriptor(&dir, venue::DEALER_SHAPE).unwrap();
    let (book, keys) = (closing_book(), Keys::read(&dir).unwrap());
    let rights_acct = chain(&[[28, 0, 0, 0], ZERO, ZERO, [5, 0, 0, 0]]);
    let q = Q62_ONE;
    let cases: Vec<(&str, ScoringDealerState, Vec<u64>, Vec<u64>, [u8; 32])> = vec![
        (
            "binary_k2",
            ScoringDealerState::founded(1_003, 1_000_000, 2, 112, 87).unwrap(),
            vec![0, 0],
            vec![0, 8_976],
            [61; 32],
        ),
        (
            "bspline_k5",
            ScoringDealerState::founded_with_states(
                1_003,
                1_000_000,
                vec![
                    vec![q / 4, q / 2, q / 4, 0, 0],
                    vec![0, q / 4, q / 2, q / 4, 0],
                    vec![0, 0, q / 4, q / 2, q / 4],
                    vec![q / 4, 0, 0, q / 2, q / 4],
                    vec![q / 8, q / 4, q / 4, q / 4, q / 8],
                ],
                112,
                87,
            )
            .unwrap(),
            vec![1_200, 0, 3_500, 0, 0],
            vec![0, 750, 0, 900, 0],
            [62; 32],
        ),
    ];

    for (label, before, receive, deliver, seed) in cases {
        let key = DealerKey::of([31, 32, 33, 34], &before, 1);
        let fill = quote_bearer_fill(&before, receive, deliver).unwrap();
        let (after, _) = ScoringDealerLeg {
            key,
            before: before.clone(),
            action: DealerMove::Trade { fill: fill.clone() },
        }
        .step()
        .unwrap();
        let dealer_terms = venue::dealer_terms(&key, &before).unwrap();
        let dealer_vk = ProvenKey {
            shapes: vec![shape.digest(), venue::RIGHTS_MARK],
            terms: dealer_terms,
            asset: 0,
        }
        .bound_vk();
        let pre_commit = venue::dealer_commitment(&before).unwrap();
        let post_commit = venue::dealer_commitment(&after).unwrap();
        let buyer = Signers::new([9; 32]);
        let parties = venue::Parties { holder: BUYER, number: 55 };
        let (salt, cell_keys, tx_with_rights) = parties.salt_and_cells(POOL, &fill).unwrap();

        let dealer_acct = account(&dealer_vk, &pre_commit);

        let mut accounts = vec![
            (POOL, dealer_acct.clone()),
            (BUYER, account(&buyer.vk(), &ZERO)),
            (rights_acct, account(&[99; 4], &ZERO)),
        ];
        for &ck in &cell_keys {
            accounts.push((ck, account(&[98; 4], &ZERO)));
        }
        let ledger = Ledger::genesis(accounts.clone(), &[]).unwrap();
        let mut b = Batch::new(INST, &ledger);
        b.deposit(POOL, 500_000).unwrap();
        b.deposit(BUYER, 500_000).unwrap();

        let gain = (i128::from(fill.fee) - fill.debit) as i64;
        let dealer_moves = Moves { lamports: gain, asset: 0, amount: 0 };
        let buyer_moves = Moves { lamports: -gain, asset: 0, amount: 0 };
        let signed = buyer
            .sign(0, &b.leg_digest(&tx_with_rights, &BUYER, &ZERO, &buyer_moves).unwrap())
            .unwrap();
        let mut legs = vec![
            StepLeg { key: POOL, commitment: post_commit, moves: dealer_moves, auth: Auth::Claimed },
            StepLeg { key: BUYER, commitment: ZERO, moves: buyer_moves, auth: Auth::Signed(signed) },
        ];
        for &ck in &cell_keys {
            legs.push(StepLeg { key: ck, commitment: ZERO, moves: Moves::default(), auth: Auth::Claimed });
        }
        legs.push(StepLeg {
            key: rights_acct,
            commitment: ZERO,
            moves: Moves::default(),
            auth: Auth::Claimed,
        });
        b.transaction(&Transaction { salt, legs, ..Transaction::default() }).unwrap();

        // Claims: [dealer_claim, cell_claims..., rights_claim].
        let claims = b.claims().to_vec();
        assert_eq!(claims.len(), 1 + cell_keys.len() + 1, "{label}: expected dealer + cells + RIGHTS claims");
        let dealer_claim = claims[0].clone();
        let place = Place::of(&INST, &dealer_claim).unwrap().outs();
        let run = venue::trade(&key, &before, &after, &fill, parties, place).unwrap();
        let leg = run.bound(&INST, &dealer_claim, &shape, venue::dealer_room(), seed).unwrap();
        let wire = ProgramCall::from_node_bytes(&leg.node_bytes().unwrap()).unwrap();
        wire.check_node(&INST, &dealer_claim).unwrap();

        let (batch, _) = b.prove_child("open", [50; 32]).unwrap();
        let mut shown_bound = vec![Shown::Bound(&dealer_claim, &leg)];
        shown_bound.extend(std::iter::repeat(Shown::Left).take(claims.len() - 1));
        let exec = book.run(&INST, &keys, &batch, &shown_bound).unwrap();
        assert_eq!(exec.activation_counts[18], 1, "{label}: dealer proved in closing lane 18");
        assert!(SemTileCounts::of(&exec).fits(&room()), "{label}: dealer fits closing::room()");
        // Leaving RIGHTS undischarged keeps non-zero remaining claims.
        assert_ne!(exec.statement.outs[1..5], ZERO, "{label}: undischarged RIGHTS leg must stay open");

        let mut shown_tx = vec![Shown::Transmitted(&dealer_claim, &wire)];
        shown_tx.extend(std::iter::repeat(Shown::Left).take(claims.len() - 1));
        let exec_tx = book.run(&INST, &keys, &batch, &shown_tx).unwrap();
        assert_eq!(exec_tx.statement.outs[1..5], exec.statement.outs[1..5]);

        // --- MANDATORY NEGATIVE TEST: omitting the RIGHTS leg is refused RED ---
        // Build a batch transaction identical except the trailing RIGHTS leg is omitted.
        let tx_no_rights = tx_of(
            &salt,
            &[],
            [POOL, BUYER].into_iter().chain(cell_keys.iter().copied()),
        );
        assert_ne!(tx_no_rights, tx_with_rights);

        // Control 1: Dealer.book directly refuses a tx without its RIGHTS leg
        // (and general_venue unit test `dealer_book_refuses_transaction_without_rights_leg`
        // also mutates the raw VM heap/outputs directly to verify Dealer.settle rejects).
        let mut bad_place = place;
        bad_place[..4].copy_from_slice(&tx_no_rights);
        assert!(
            venue::trade(&key, &before, &after, &fill, parties, bad_place).is_err(),
            "{label}: trade() must reject tx without RIGHTS leg"
        );

        // Control 2 & 3: Batch omitting RIGHTS fails check_node and ClosingBook::run
        // when someone attempts to splice the valid Dealer proof onto it.
        let mut b_no_rights = Batch::new(INST, &ledger);
        b_no_rights.deposit(POOL, 500_000).unwrap();
        b_no_rights.deposit(BUYER, 500_000).unwrap();
        let signed_nr = buyer
            .sign(0, &b_no_rights.leg_digest(&tx_no_rights, &BUYER, &ZERO, &buyer_moves).unwrap())
            .unwrap();
        let mut legs_nr = vec![
            StepLeg { key: POOL, commitment: post_commit, moves: dealer_moves, auth: Auth::Claimed },
            StepLeg { key: BUYER, commitment: ZERO, moves: buyer_moves, auth: Auth::Signed(signed_nr) },
        ];
        for &ck in &cell_keys {
            legs_nr.push(StepLeg { key: ck, commitment: ZERO, moves: Moves::default(), auth: Auth::Claimed });
        }
        b_no_rights
            .transaction(&Transaction { salt, legs: legs_nr, ..Transaction::default() })
            .unwrap();
        let nr_claims = b_no_rights.claims().to_vec();
        let nr_dealer_claim = nr_claims[0].clone();
        assert!(
            wire.check_node(&INST, &nr_dealer_claim).is_err(),
            "{label}: check_node must reject splicing Dealer proof onto tx without RIGHTS"
        );
        let (batch_nr, _) = b_no_rights.prove_child("open", [51; 32]).unwrap();
        let mut bad_shown = vec![Shown::Bound(&nr_dealer_claim, &leg)];
        bad_shown.extend(std::iter::repeat(Shown::Left).take(nr_claims.len() - 1));
        assert!(
            book.run(&INST, &keys, &batch_nr, &bad_shown).is_err(),
            "{label}: ClosingBook must refuse Dealer proof on batch omitting RIGHTS leg"
        );
        let mut bad_shown_tx = vec![Shown::Transmitted(&nr_dealer_claim, &wire)];
        bad_shown_tx.extend(std::iter::repeat(Shown::Left).take(nr_claims.len() - 1));
        assert!(
            book.run(&INST, &keys, &batch_nr, &bad_shown_tx).is_err(),
            "{label}: ClosingBook must refuse transmitted Dealer proof on batch omitting RIGHTS leg"
        );
    }
}

/// `MarginVault` funds and releases through `ClosingBook` against both:
/// 1. A settled `Partition` read via Action 4 (`Observe`), and
/// 2. An unresolved expired zero-set (`sets == 0`) `Partition` settled
///    permissionlessly via Action 6 (`expire_observe`).
#[test]
fn general_margin_vault_closes_fund_and_partition_observe_release() {
    margin_vault_cases(false);
}

/// Exercise the ordinary wire path as well as the local bound path. In the
/// original room a local pair can fit even when its transmitted leg cannot.
#[test]
fn general_margin_vault_strided_wire_and_recursive_pairs() {
    margin_vault_cases(true);
}

fn margin_vault_cases(strided: bool) {
    use panzk_zkvm::solana_squared::step::{
        closing::{Companion, Excess, ProgramPlan, ProgramRefusal, ProvenLeg, Resource, Scope},
        fold::Child,
    };
    use panzk_zkvm::solana_squared::{
        market_rule::{Bits, Feed, Path, Read, Rule, Stat, Window},
        partition_key::{Basis, MarketKey, Outcome},
        polytope_margin::{Book, Terms, settlement::{Destination, Position}},
        venue_circuit::general::{self as venue, margin_plan},
    };

    let dir = verifier_dir();
    let original = descriptor(&dir, margin_plan::SHAPE).unwrap();
    let margin_shape = if strided {
        descriptor(&dir, margin_plan::STRIDED_SHAPE).unwrap()
    } else {
        original.clone()
    };
    let vault_run = |run| if strided { margin_plan::strided(run).unwrap() } else { run };
    let part_shape = descriptor(&dir, margin_plan::PARTITION_SHAPE).unwrap();
    let (book, keys) = (closing_book(), Keys::read(&dir).unwrap());

    let market_key = MarketKey {
        basis: Basis::Ranges { cuts: vec![100] },
        q: 100,
        opens: 1,
        deadline: 3,
        epoch_slots: 1_000,
        hall: None,
        rule: Rule::Path(Path {
            feed: Feed::Evm { chain: 1, account: [7; 20], slot: [3; 32] },
            read: Read::Whole(Bits::word(0)),
            window: Window { start: 100, every: 1, count: 3 },
            stat: Stat::Last,
        }),
    };
    let escrow_addr: Root = [5, 0, 0, 0];
    let market_addr: Root = [6, 0, 0, 0];
    let claimant_addr: Root = [8, 0, 0, 0];
    let refund_addr: Root = [9, 0, 0, 0];
    let funder_addr: Root = [10, 0, 0, 0];

    let claimant = Signers::new([8; 32]);
    let refund = Signers::new([9; 32]);
    let funder = Signers::new([10; 32]);

    let markets = [(market_addr, market_key.clone())];
    let position = Position {
        salt: [88; 4],
        coef: vec![vec![0, -3]],
        prompt: false,
        destinations: Some([Destination::Account(claimant_addr), Destination::Account(refund_addr)]),
    };
    let terms_vec = vec![Terms::of(&market_key).unwrap()];
    let (posted, cert) = Book::new(terms_vec, position.coef.clone(), false).unwrap().solve().unwrap();
    let escrow = margin_plan::Escrow::new(&markets, &position, posted, &cert).unwrap();

    let escrow_vk = escrow.key(margin_shape.digest()).bound_vk();
    let original_key = escrow.key(original.digest());
    let original_limit = ProgramRefusal::Limit(Scope::Program, Excess {
        resource: Resource::Lane(7), required: 2386, limit: 2048,
    });
    let small = ProgramPlan::new(&keys, "small", 0).unwrap();
    assert_eq!(small.bound(&original, &original_key, Companion::Raw), Err(original_limit));
    if strided {
        assert_ne!(original_key.bound_vk(), escrow_vk);
        assert_eq!(small.bound(&margin_shape, &original_key, Companion::Raw), Err(ProgramRefusal::Registry));
    }

    // The issuer follows an actual closing. The vault legs sit next to the
    // original batch, with the issuer still to be discharged on release.
    let check_pair = |raw: &str, child: &Child, claim: &Claim, leg: &ProvenLeg, companion: Companion, left: usize| {
        let budget = ProgramPlan::new(&keys, raw, 0).unwrap();
        let (program, wire) = match companion {
            Companion::Raw => {
                let estimate = budget.bound(&margin_shape, &leg.key, companion).unwrap();
                estimate.check_left(left).unwrap();
                (estimate.program, estimate.wire)
            }
            Companion::Closing => leg.key.rights_after_closing(margin_plan::partition_book(), &part_shape, &keys).unwrap(),
            Companion::Fold => unreachable!(),
        };
        let bytes = leg.node_bytes().unwrap();
        let call = ProgramCall::from_node_bytes(&bytes).unwrap();
        call.check_node(&INST, claim).unwrap();
        assert!(!call.requires_first());
        if companion == Companion::Raw {
            let mut wrong = claim.clone();
            let Claim::Leg { vk, .. } = &mut wrong else { panic!("expected a vault claim") };
            *vk = original_key.bound_vk();
            assert!(call.check_node(&INST, &wrong).is_err());
        }
        let measured = budget.program(&call, companion).unwrap();
        assert_eq!(measured.program, program);
        assert_eq!((measured.wire.min, measured.wire.max), (bytes.len(), bytes.len()));
        assert!((wire.min..=wire.max).contains(&bytes.len()));
        let mut shown = vec![Shown::Transmitted(claim, &call)];
        shown.extend(std::iter::repeat_n(Shown::Left, left));
        let exec = book.run(&INST, &keys, child, &shown).unwrap();
        let actual = SemTileCounts::of(&exec);
        assert!(actual.fits(&room()));
        assert_eq!(actual.activations[..9], measured.pair.lanes);
        assert_eq!(actual.activations[13], left);
        assert_eq!(actual.activations[18], 1);
        assert!(actual.arena_words <= measured.pair.arena_words);
        assert_eq!(exec.statement.outs[1..5] == ZERO, left == 0);
        eprintln!("margin {raw} {companion:?} left={left} {measured:?} actual={actual:?}");
        call
    };
    let part_terms = margin_plan::partition_terms(&market_key);
    let part_key = ProvenKey {
        shapes: vec![part_shape.digest(), venue::RIGHTS_MARK],
        terms: part_terms,
        asset: 0,
    };
    let part_vk = part_key.bound_vk();

    // Test all three grief-repellent MarginVault release flows in ClosingBook:
    // With coef = [0, -3] and q = 100 (posted = 300):
    // 1. Valid(250): pays = [0, 100] -> owed = 300, refund = 0 -> Claimant releases
    //    alone (Action 4 Observe) without Refund ever signing.
    // 2. Failure (expired, sets = 0): pays = [50, 50] -> owed = 150, refund = 150 ->
    //    Action 6 permissionless zero-set expiry + cooperative 2-signer release.
    // 3. Failure (settled, sets = 5): owed = 150, refund = 150 -> unilateral
    //    Claimant-only release (Refund withholds signature) followed by Action 2
    //    unilateral Refund pickup in ClosingBook.
    let cases = [
        ("zero_payout_loser_no_sig", false, false, Outcome::Valid(250), 5u64, 1usize, 70u8),
        ("action6_zero_set_expired", true, false, Outcome::Failure, 0u64, 3usize, 80u8),
        ("unilateral_withheld_sig", false, true, Outcome::Failure, 5u64, 1usize, 85u8),
    ];
    // Retain every original case. The last includes all three vault actions.
    let cases = if strided { std::slice::from_ref(&cases[2]) } else { &cases[..] };
    for &(label, is_expired, unilateral, outcome, sets, ticks, seed_base) in cases {
        let pay = market_key.pays(&outcome).unwrap();
        let part_before = if is_expired {
            margin_plan::partition_commitment(part_terms, sets, None)
        } else {
            margin_plan::partition_commitment(part_terms, sets, Some(&pay))
        };
        let part_after = margin_plan::partition_commitment(part_terms, sets, Some(&pay));

        let ledger = Ledger::genesis(
            vec![
                (escrow_addr, account(&escrow_vk, &escrow.initial())),
                (market_addr, account(&part_vk, &part_before)),
                (claimant_addr, account(&claimant.vk(), &ZERO)),
                (refund_addr, account(&refund.vk(), &ZERO)),
                (funder_addr, account(&funder.vk(), &ZERO)),
            ],
            &[],
        )
        .unwrap();

        // Step 1: Fund escrow in ClosingBook (nonce 0 -> 1).
        let mut b1 = Batch::new(INST, &ledger);
        b1.deposit(funder_addr, posted + 10_000).unwrap();
        let fund_salt = [19, 0, 0, 0];
        let fund_tx = tx_of(&fund_salt, &[], [funder_addr, escrow_addr].into_iter());
        let funder_moves = Moves { lamports: -(posted as i64), asset: 0, amount: 0 };
        let escrow_fund_moves = Moves { lamports: posted as i64, asset: 0, amount: 0 };
        let fund_sig = funder
            .sign(0, &b1.leg_digest(&fund_tx, &funder_addr, &ZERO, &funder_moves).unwrap())
            .unwrap();
        b1.transaction(&Transaction {
            salt: fund_salt,
            legs: vec![
                StepLeg { key: funder_addr, commitment: ZERO, moves: funder_moves, auth: Auth::Signed(fund_sig) },
                StepLeg { key: escrow_addr, commitment: escrow.funded(), moves: escrow_fund_moves, auth: Auth::Claimed },
            ],
            ..Transaction::default()
        })
        .unwrap();
        assert_eq!(b1.claims().len(), 1, "{label}");
        let fund_claim = b1.claims()[0].clone();
        let fund_run = vault_run(escrow.fund(Place::of(&INST, &fund_claim).unwrap()).unwrap());
        let fund_leg = fund_run.bound(&INST, &fund_claim, &margin_shape, margin_plan::room(), [seed_base; 32]).unwrap();
        let (batch1, funded_ledger) = b1.prove_child("small", [seed_base + 1; 32]).unwrap();
        let exec1 = book.run(&INST, &keys, &batch1, &[Shown::Bound(&fund_claim, &fund_leg)]).unwrap();
        assert_eq!(exec1.statement.outs[1..5], ZERO, "{label}: fund");
        assert_eq!(exec1.activation_counts[18], 1, "{label}: fund");
        assert!(SemTileCounts::of(&exec1).fits(&room()), "{label}: fund fits");
        if strided {
            check_pair("small", &batch1, &fund_claim, &fund_leg, Companion::Raw, 0);
        } else {
            let call = ProgramCall::from_node_bytes(&fund_leg.node_bytes().unwrap()).unwrap();
            assert_eq!(small.program(&call, Companion::Raw), Err(original_limit));
            assert_eq!(call.check_node(&INST, &fund_claim), Err(original_limit.to_string()));
        }

        // Step 2: Release escrow, then close the partition observation or expiry.
        let mut b2 = Batch::new(INST, &funded_ledger);
        for _ in 0..ticks {
            b2.tick();
        }
        let (plan, pickup) = if unilateral {
            escrow.release_unilateral(escrow_addr, &[outcome], margin_plan::UnilateralSide::Claimant).unwrap()
        } else {
            (escrow.release(escrow_addr, &[outcome]).unwrap(), None)
        };
        if unilateral { assert!(pickup.is_some(), "the waiting beneficiary must have a pickup"); }
        let escrow_rel_moves = Moves { lamports: -(plan.out_amount() as i64), asset: 0, amount: 0 };
        let mut legs = vec![
            StepLeg { key: escrow_addr, commitment: plan.after(), moves: escrow_rel_moves, auth: Auth::Claimed },
            StepLeg { key: market_addr, commitment: part_after, moves: Moves::default(), auth: Auth::Claimed },
        ];
        for &(to, amt) in plan.receipts() {
            let signer = if to == claimant_addr { &claimant } else { &refund };
            let mv = Moves { lamports: amt as i64, asset: 0, amount: 0 };
            let sig = signer.sign(0, &b2.leg_digest(&plan.tx(), &to, &ZERO, &mv).unwrap()).unwrap();
            legs.push(StepLeg { key: to, commitment: ZERO, moves: mv, auth: Auth::Signed(sig) });
        }
        b2.transaction(&Transaction { salt: plan.salt(), legs, ..Transaction::default() }).unwrap();
        assert_eq!(b2.claims().len(), 2, "{label}");
        let esc_claim = b2.claims()[0].clone();
        let part_claim = b2.claims()[1].clone();
        let rel_run = vault_run(plan.release(Place::of(&INST, &esc_claim).unwrap()).unwrap());
        let esc_leg = rel_run.bound(&INST, &esc_claim, &margin_shape, margin_plan::room(), [seed_base + 2; 32]).unwrap();
        let part_leg = if is_expired {
            plan.bound_expire_observation(
                margin_plan::partition_book(),
                &market_key,
                part_key.clone(),
                0,
                sets,
                &INST,
                &part_claim,
                &part_shape,
                margin_plan::partition_room(),
                [seed_base + 3; 32],
            )
            .unwrap()
        } else {
            plan.bound_observation(
                margin_plan::partition_book(),
                part_key.clone(),
                0,
                sets,
                &INST,
                &part_claim,
                &part_shape,
                margin_plan::partition_room(),
                [seed_base + 3; 32],
            )
            .unwrap()
        };
        let (batch2, after_rel_ledger) = b2.prove_child("open", [seed_base + 4; 32]).unwrap();
        let transmitted = strided.then(|| check_pair("open", &batch2, &esc_claim, &esc_leg, Companion::Raw, 1));
        let release = match &transmitted {
            Some(call) => Shown::Transmitted(&esc_claim, call),
            None => Shown::Bound(&esc_claim, &esc_leg),
        };
        let child2a = book
            .prove_child(
                &INST,
                &keys,
                &batch2,
                &[release, Shown::Left],
                [seed_base + 7; 32],
            )
            .unwrap();
        assert_ne!(
            &child2a.statement().outs[1..5],
            &ZERO[..],
            "{label}: leaving partition undischarged must stay open"
        );
        let exec2b = book
            .run(&INST, &keys, &child2a, &[Shown::Bound(&part_claim, &part_leg)])
            .unwrap();
        assert_eq!(exec2b.statement.outs[1..5], ZERO, "{label}: release settled to ZERO");
        assert_eq!(exec2b.activation_counts[18], 1, "{label}: partition leg closed");
        assert!(SemTileCounts::of(&exec2b).fits(&room()), "{label}: partition close fits");
        if strided {
            check_pair("open", &child2a, &part_claim, &part_leg, Companion::Closing, 0);
        }

        // Step 3 (unilateral case): counterparty collects its remaining share via
        // Action 2 `pickup` in ClosingBook without the first party signing or re-observing!
        if let Some(pu) = pickup {
            let mut b3 = Batch::new(INST, &after_rel_ledger);
            let esc_pu_moves = Moves { lamports: -(pu.amount() as i64), asset: 0, amount: 0 };
            let rec_pu_moves = Moves { lamports: pu.amount() as i64, asset: 0, amount: 0 };
            let rec_signer = if pu.recipient() == refund_addr { &refund } else { &claimant };
            let rec_sig = rec_signer
                .sign(0, &b3.leg_digest(&pu.tx(), &pu.recipient(), &ZERO, &rec_pu_moves).unwrap())
                .unwrap();
            b3.transaction(&Transaction {
                salt: pu.salt(),
                legs: vec![
                    StepLeg { key: escrow_addr, commitment: pu.after(), moves: esc_pu_moves, auth: Auth::Claimed },
                    StepLeg { key: pu.recipient(), commitment: ZERO, moves: rec_pu_moves, auth: Auth::Signed(rec_sig) },
                ],
                ..Transaction::default()
            })
            .unwrap();
            assert_eq!(b3.claims().len(), 1, "{label}: pickup");
            let pu_claim = b3.claims()[0].clone();
            let pu_run = vault_run(pu.run(Place::of(&INST, &pu_claim).unwrap()).unwrap());
            let pu_leg = pu_run.bound(&INST, &pu_claim, &margin_shape, margin_plan::room(), [seed_base + 5; 32]).unwrap();
            let (batch3, _) = b3.prove_child("small", [seed_base + 6; 32]).unwrap();
            let exec3 = book.run(&INST, &keys, &batch3, &[Shown::Bound(&pu_claim, &pu_leg)]).unwrap();
            assert_eq!(exec3.statement.outs[1..5], ZERO, "{label}: pickup");
            assert_eq!(exec3.activation_counts[18], 1, "{label}: pickup");
            assert!(SemTileCounts::of(&exec3).fits(&room()), "{label}: pickup fits");
            if strided {
                check_pair("small", &batch3, &pu_claim, &pu_leg, Companion::Raw, 0);
            }
        }
    }
}

/// Fixed-depth `Gauge` and disjoint `Bands` close cleanly to zero remaining
/// claims inside `ClosingBook`.
#[test]
fn general_gauge_and_bands_close_in_closing_book() {
    use panzk_zkvm::solana_squared::{
        autopoietic_venue::{Cohort, Curve, DepthCurve, VenueKey, WatchedFeed, demo_kernel, kernel_digest},
        bounty::KernelTerms,
        bounty_hunter::Weights,
        market_rule::Feed,
        venue_circuit::general as venue,
    };

    let dir = verifier_dir();
    let (book, keys) = (closing_book(), Keys::read(&dir).unwrap());

    // 1. Gauge closing run
    let gauge_shape = descriptor(&dir, venue::GAUGE_SHAPE).unwrap();
    let (slbc, slrn) = demo_kernel();
    let keeper = Curve { grace: 1, per_slot: 20, cap: 100 };
    let feed = Feed::Ledger { inst: [7; 4], key: [8; 4], block: 4, way: vec![] };
    let vkey = VenueKey {
        base: 7, lot_size: 1, quote: 0, reward: 0, prices: vec![100],
        kappa_bps: 12, kappa_prime_bps: 18, dealer: None, compile_bps: 1500, keeper_bps: 500,
        reserve_floor: 100, epoch_cap: 1000, epoch_slots: 8,
        liquidity: DepthCurve { target: 200, per_slot: 20 },
        feeds: vec![WatchedFeed { feed, curve: keeper, slots_per_block: 1, from_block: 0 }],
        keeper,
        kernel: KernelTerms {
            owner: [0; 32], sponsor: [0; 32], reward: 50, given: 2, weights: Weights::default(),
            max_steps: 8, max_nodes: 64, number: 0,
        },
        first_kernel: kernel_digest(&slbc, &slrn),
        min_shares: 1,
        start_slot: 0,
        number: 0,
    };
    let mut gvenue = vkey.genesis(slbc, slrn).unwrap();
    gvenue.gauge.endowment = 10_000;
    gvenue.vault.base_lots = 100;
    gvenue.vault.cohorts.push(Cohort { epoch: 0, shares: 100, fee_start: 0, inc_start: 0 });
    let updates = vec![(1u64, 1_001u64), (1u64, 1_002u64), (1u64, 1_003u64)];
    let preview = venue::gauge(&vkey, &gvenue, 0, &updates, [0; 14]).unwrap();
    let g_vk = preview.key(gauge_shape.digest()).bound_vk();
    let gain = preview.outputs()[1] as i64;
    let payer = Signers::new([12; 32]);
    let ledger = Ledger::genesis(
        vec![
            (POOL, account(&g_vk, &preview.before_root())),
            (BUYER, account(&payer.vk(), &ZERO)),
        ],
        &[],
    )
    .unwrap();
    let mut b = Batch::new(INST, &ledger);
    b.tick();
    b.deposit(BUYER, gain as u64 + 10_000).unwrap();
    let salt = [23, 0, 0, 0];
    let tx = tx_of(&salt, &[], [BUYER, POOL].into_iter());
    let pays = Moves { lamports: -gain, asset: 0, amount: 0 };
    let takes = Moves { lamports: gain, asset: 0, amount: 0 };
    let sig = payer.sign(0, &b.leg_digest(&tx, &BUYER, &ZERO, &pays).unwrap()).unwrap();
    b.transaction(&Transaction {
        salt,
        legs: vec![
            StepLeg { key: BUYER, commitment: ZERO, moves: pays, auth: Auth::Signed(sig) },
            StepLeg { key: POOL, commitment: preview.after_root(), moves: takes, auth: Auth::Claimed },
        ],
        ..Transaction::default()
    })
    .unwrap();
    let claim = b.claims()[0].clone();
    let run = venue::gauge(&vkey, &gvenue, 0, &updates, Place::of(&INST, &claim).unwrap().outs()).unwrap();
    let leg = run.bound(&INST, &claim, &gauge_shape, venue::gauge_room(), [91; 32]).unwrap();
    let (batch, _) = b.prove_child("small", [92; 32]).unwrap();
    let exec = book.run(&INST, &keys, &batch, &[Shown::Bound(&claim, &leg)]).unwrap();
    assert_eq!(exec.statement.outs[1..5], ZERO);
    assert_eq!(exec.activation_counts[18], 1);
    assert!(SemTileCounts::of(&exec).fits(&room()));

    // 2. Bands closing run
    let bands_shape = descriptor(&dir, venue::BANDS_SHAPE).unwrap();
    let b_preview = venue::bands(&[4, 7, 5, 6, 3], 7, [3, 4], [0; 14]).unwrap();
    let b_vk = b_preview.key(bands_shape.digest()).bound_vk();
    let b_ledger = Ledger::genesis(
        vec![
            (POOL, account(&b_vk, &b_preview.before_root())),
            (BUYER, account(&payer.vk(), &ZERO)),
        ],
        &[],
    )
    .unwrap();
    let mut bb = Batch::new(INST, &b_ledger);
    bb.deposit(BUYER, 1_000).unwrap();
    let bsalt = [24, 0, 0, 0];
    let btx = tx_of(&bsalt, &[], [BUYER, POOL].into_iter());
    let bpays = Moves { lamports: -7, asset: 0, amount: 0 };
    let btakes = Moves { lamports: 7, asset: 0, amount: 0 };
    let bsig = payer.sign(0, &bb.leg_digest(&btx, &BUYER, &ZERO, &bpays).unwrap()).unwrap();
    bb.transaction(&Transaction {
        salt: bsalt,
        legs: vec![
            StepLeg { key: BUYER, commitment: ZERO, moves: bpays, auth: Auth::Signed(bsig) },
            StepLeg { key: POOL, commitment: b_preview.after_root(), moves: btakes, auth: Auth::Claimed },
        ],
        ..Transaction::default()
    })
    .unwrap();
    let bclaim = bb.claims()[0].clone();
    let brun = venue::bands(&[4, 7, 5, 6, 3], 7, [3, 4], Place::of(&INST, &bclaim).unwrap().outs()).unwrap();
    let bleg = brun.bound(&INST, &bclaim, &bands_shape, venue::bands_room(), [93; 32]).unwrap();
    let (bbatch, _) = bb.prove_child("small", [94; 32]).unwrap();
    let bexec = book.run(&INST, &keys, &bbatch, &[Shown::Bound(&bclaim, &bleg)]).unwrap();
    assert_eq!(bexec.statement.outs[1..5], ZERO);
    assert_eq!(bexec.activation_counts[18], 1);
    assert!(SemTileCounts::of(&bexec).fits(&room()));
}

/// One real holder, both signed cells and the compulsory rights account.
/// Neither a program proof by itself nor membership of the account in the
/// venue index is evidence that this transaction has closed.
#[test]
fn dealer_and_holder_close_every_claim_together() {
    use panzk_zkvm::solana_squared::{
        scoring_dealer::{DealerKey, DealerMove, ScoringDealerLeg, ScoringDealerState, quote_bearer_fill},
        step::{StepRightsBook, closing::{RIGHTS, RightsLegs}, rights_proof::{self, RightsTx, Signed, said}},
        venue_circuit::general as venue,
    };
    let dir = verifier_dir();
    let descriptor_dealer = descriptor(&dir, venue::DEALER_SHAPE).unwrap();
    let before = ScoringDealerState::founded(1_003, 1_000_000, 2, 112, 87).unwrap();
    let key = DealerKey::of([31, 32, 33, 34], &before, 1);
    let fill = quote_bearer_fill(&before, vec![0, 0], vec![0, 8976]).unwrap();
    let (after, gain) = ScoringDealerLeg { key, before: before.clone(), action: DealerMove::Trade { fill: fill.clone() } }.step().unwrap();
    let reg = ProvenKey { shapes: vec![descriptor_dealer.digest(), venue::RIGHTS_MARK], terms: venue::dealer_terms(&key, &before).unwrap(), asset: 0 };
    let buyer = Signers::new([9; 32]);
    let ledger = Ledger::genesis(vec![
        (POOL, account(&reg.bound_vk(), &venue::dealer_commitment(&before).unwrap())),
        (BUYER, account(&buyer.vk(), &ZERO)),
    ], &[]).unwrap();
    let mut b = Batch::new(INST, &ledger);
    b.deposit(POOL, 1_000_000).unwrap();
    b.deposit(BUYER, 500_000).unwrap();
    let mut cells = StepRightsBook::default();
    cells.issue(POOL, 1, BUYER, 8976).unwrap();
    let parties = venue::Parties { holder: BUYER, number: 55 };
    let dealer = StepLeg { key: POOL, commitment: venue::dealer_commitment(&after).unwrap(), moves: Moves::lamports(gain as i64), auth: Auth::Claimed };
    let holder = StepLeg { key: BUYER, commitment: ZERO, moves: Moves::lamports(-gain as i64 - 5000), auth: Auth::Claimed };
    let tx = RightsTx::new(parties.number, vec![dealer], vec![holder], cells, 5000).unwrap();
    assert_eq!(tx.digest(), parties.transaction(POOL, &fill).unwrap());
    tx.append(&mut b).unwrap();
    let claims = b.claims().to_vec();
    let signed = Signed { by: buyer.sign(0, &said(&INST, &claims[1], 12).unwrap()).unwrap(), until: 12 };
    let auth = rights_proof::prove(&INST, &ZERO, &tx, &claims, &[&reg], &[signed], [27; 32]).unwrap();
    let rights = RightsLegs { claims: 4, shape: descriptor(&dir, RIGHTS).unwrap(), proof: auth };
    let place = Place::of(&INST, &claims[0]).unwrap();
    let run = venue::trade(&key, &before, &after, &fill, parties, place.outs()).unwrap();
    let leg = run.bound(&INST, &claims[0], &descriptor_dealer, venue::dealer_room(), [28; 32]).unwrap();
    let wire = ProgramCall::from_node_bytes(&leg.node_bytes().unwrap()).unwrap();
    let batch = b.prove_child("open", [29; 32]).unwrap().0;
    let keys = Keys::read(&dir).unwrap();
    let shown = [Shown::Transmitted(&claims[0], &wire), Shown::Rights(&rights)];
    let book = closing_book();
    let exec = book.run(&INST, &keys, &batch, &shown).unwrap();
    assert_eq!(exec.activation_counts[18..20], [1, 1]);
    assert_eq!(exec.statement.outs[1..5], ZERO);
    assert!(SemTileCounts::of(&exec).fits(&room()), "{:?}", SemTileCounts::of(&exec));
    assert!(book.run(&INST, &keys, &batch, &[Shown::Left, Shown::Rights(&rights)]).is_ok_and(|e| e.statement.outs[1..5] != ZERO));
    assert!(book.run(&INST, &keys, &batch, &shown[..1]).is_err());
}

#[test]
fn bearer_frozen_pins_are_the_emitted_general_books() {
    use dsig_solana_wire::wind_out::rights;
    for (name, shape) in [
        ("general_autopoietic", rights::LP_SHAPE),
        ("general_dealer", rights::DEALER_SHAPE),
        ("general_partition", rights::PARTITION_SHAPE),
    ] {
        assert_eq!(descriptor(&verifier_dir(), name).unwrap().digest(), shape, "{name}");
        if name == "general_autopoietic" {
            let model = include_str!("../../../lean/PanZk/Zkvm/AutopoieticCrossing.lean");
            let [a, b, c, d] = shape;
            assert!(model.contains(&format!("[pool, ⟨{a}, {b}, {c}, {d}⟩]")), "Lean LP descriptor differs");
        }
    }
}

/// Issue all five legs and retire one set, in a single real batch.
/// Each grouped proof starts at the current chain prefix.
#[test]
fn bearer_partition_mint_merge_and_failure() {
    use panzk_zkvm::solana_squared::{
        market_rule::{Bits, Feed, Path, Read, Rule, Stat, Window},
        partition_key::{Basis, MarketKey},
        step::{OwingPort, rights_proof::{self, RightsTx, Signed}},
        venue_circuit::general::{Parties, margin_plan, partition::{Action, State, plan, registration}},
    };
    let key = MarketKey {
        basis: Basis::Ranges { cuts: vec![10, 20, 30, 40] }, q: 103, opens: 4, deadline: 16,
        epoch_slots: 100, hall: None,
        rule: Rule::Path(Path { feed: Feed::Solana { chain: [0; 32], address: [9; 32], offset: 64 },
            read: Read::Whole(Bits::word(0)), window: Window::at(4), stat: Stat::Last }),
    };
    let descriptor = descriptor(&verifier_dir(), margin_plan::PARTITION_SHAPE).unwrap();
    let reg = registration(&key, descriptor.digest()).unwrap();
    let buyer = Signers::new([9; 32]);
    let mut state = State::default();
    let genesis = Ledger::genesis(vec![
        (POOL, account(&reg.bound_vk(), &state.commitment(&key).unwrap())),
        (BUYER, account(&buyer.vk(), &ZERO)),
    ], &[]).unwrap();
    let mut batch = Batch::new(INST, &genesis);
    batch.deposit(BUYER, 1_000_000).unwrap();
    let there = |nonce, slot| Place { key: POOL, tx: ZERO, inst: INST, nonce, slot };
    let party = |number| Parties { holder: BUYER, number };
    for (i, a, n, outstanding) in [(0, Action::Mint, 3, 3), (1, Action::Merge, 1, 2)] {
        let p = plan(&key, &state, a, n, party(i), there(i, 0)).unwrap();
        let left = StepLeg { key: POOL, commitment: p.run.after_root(), moves: p.moves, auth: Auth::Claimed };
        let holder = StepLeg { key: BUYER, commitment: ZERO, moves: Moves::lamports(-p.moves.lamports), auth: Auth::Claimed };
        let tx = RightsTx::new(i, vec![left], vec![holder], p.rights, 0).unwrap();
        assert_eq!(p.place.tx, tx.digest());
        let first = batch.claims().len();
        tx.append(&mut batch).unwrap();
        let prior = chain(&batch.claims()[..first].iter().map(|c| c.digest(&INST).unwrap()).collect::<Vec<_>>());
        let claims = &batch.claims()[first..];
        let sig = buyer.sign(i, &rights_proof::said(&INST, &claims[1], 5).unwrap()).unwrap();
        let signed = Signed { by: sig, until: 5 };
        let checks = rights_proof::run(&INST, &prior, &tx, claims, &[&reg], &[signed]).unwrap();
        assert!(SemTileCounts::of(&checks).fits(rights_proof::room()));
        p.run.check_leg(&INST, &claims[0], descriptor.digest()).unwrap();
        assert!(SemTileCounts::of(&p.run.execute().unwrap()).fits(margin_plan::partition_room()));
        for kind in 0..5 {
            let value = |owner| OwingPort { home: POOL, kind, owner }.balance(batch.ledger()).unwrap();
            assert_eq!((value(POOL), value(BUYER)), (-outstanding, outstanding));
        }
        state = p.after;
    }
    batch.run().unwrap();
    assert!(plan(&key, &state, Action::Redeem(1), 1, party(2), there(2, 15)).is_err());
    assert!(plan(&key, &state, Action::Mint, 1, party(2), there(2, 16)).is_err());
    let mut total = 0;
    for kind in 0..5 {
        let at = kind as u64 + 2;
        let p = plan(&key, &state, Action::Redeem(kind), 1, party(at), there(at, 16)).unwrap();
        p.run.execute().unwrap();
        total -= p.moves.lamports;
        state = p.after;
    }
    assert_eq!(total, 103);
}

#[test]
fn bearer_reported_partition_resolves_and_missing_publication_expires() {
    use panzk_zkvm::solana_squared::{
        market_evidence::{Seen, show_ledger}, market_rule::Rule,
        partition_key::{Basis, MarketKey},
        venue_circuit::general::{Parties, partition::{self, Action}, partition_feed::Anchor},
    };
    let a = Anchor { time: 9, reporters: [[7; 4], [8; 4], [9; 4]] };
    let k = MarketKey { rule: a.rule(), basis: Basis::Ranges { cuts: vec![200] }, q: 501,
        opens: 7, deadline: 16, epoch_slots: 8, hall: None };
    let feed = Place { key: a.address(), inst: INST, tx: ZERO, nonce: 0, slot: a.time };
    let at = |slot| Place { key: POOL, slot, ..feed };
    let owner = |number| Parties { holder: BUYER, number };
    let mint = partition::plan(&k, &Default::default(), Action::Mint, 2, owner(1), at(3)).unwrap();
    mint.run.execute().unwrap();
    assert!(a.publish(Place { slot: 10, ..feed }, 201, 0).is_err());
    let publish = a.publish(feed, 201, 0).unwrap();
    publish.run.execute().unwrap();
    let vk = a.registration(descriptor(&verifier_dir(), "general_partition_feed").unwrap().digest()).unwrap();
    let mut historical = Ledger::genesis(vec![(feed.key, account(&vk.bound_vk(), &publish.post))], &[]).unwrap();
    historical.slot = 9;
    let Rule::Path(path) = &k.rule else { unreachable!() };
    let proof = show_ledger(&path.feed, 9, &historical, &|_| Some([a.terms(), [201, 9, 1, 0]])).unwrap();
    let mut seen = Seen::default();
    let log = seen.ledgers.entry(INST).or_default();
    log.push(9, historical.root()).unwrap();
    historical.slot = 10;
    log.push(10, historical.root()).unwrap();
    let read = |slot| a.resolve(&k, 2, at(slot), Place { nonce: 1, slot, ..feed }, 2, &proof, &seen);
    assert!(read(16).is_err());
    let resolved = read(10).unwrap();
    assert_eq!(resolved.resolve.before_root(), mint.run.after_root());
    assert_eq!(resolved.observe.before_root(), publish.post);
    resolved.observe.execute().unwrap();
    resolved.resolve.execute().unwrap();
    let settled = partition::State { sets: 2, prices: Some(resolved.prices) };
    let redeem = partition::plan(&k, &settled, Action::Redeem(1), 2, owner(3), at(11)).unwrap();
    assert_eq!(redeem.run.before_root(), resolved.post);
    redeem.run.execute().unwrap();
    assert_eq!(redeem.moves.lamports, -1002);
    let expired = partition::plan(&k, &mint.after, Action::Redeem(1), 2, owner(4), at(16)).unwrap();
    expired.run.execute().unwrap();
    assert_eq!(expired.moves.lamports, -502);
}
