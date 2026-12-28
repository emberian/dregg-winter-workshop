// SPDX-License-Identifier: AGPL-3.0-or-later
//! A batch in which two people trade with a market, settled by one proof (`solana_squared::step::closing`, Lean `SolanaSquaredClosing`).

use panzk_zkvm::solana_squared::fission::{Ask, Pool, PoolKey, Rate, Terms};
use panzk_zkvm::solana_squared::{Account as StepAccount, fission_child};
use panzk_zkvm::solana_squared::step::closing::{self, OrdersLegs, Shown, closing_book};
use panzk_zkvm::solana_squared::step::fold::{self, FoldBook, Keys as TreeKeys};
use panzk_zkvm::solana_squared::step::orders::{self, Filled, Order};

use super::*;

const MARKET: Address = [0xC3; 32];
const TOKEN: u64 = 77;

/// Alice's account buys the market's token and Bob's sells it, by orders they signed with one-time keys; then a part of the first account's lamports leaves for an address on
/// L1. The batch leaves three claims. The proof that L1 is given has taken in the batch's proof, that of the two orders and the market's, and leaves none: L1 settles it as any batch
/// without claims, with no account of claims and nobody's word. A proof of the same batch that leaves them does not settle so.
#[test]
fn a_market_settles_by_one_proof() {
    settle_market(closing::MARKET, [21, 22]);
}

#[test]
fn signed_price_limits_settle_in_the_vault() {
    settle_market(fission_child::CLMM, [23, 24]);
    settle_market(fission_child::ORDERBOOK, [25, 26]);
}

fn settle_market(venue: &str, seeds: [u8; 2]) {
    use fission_child::{CLMM, ORDERBOOK, ProvedPool};
    use panzk_zkvm::solana_squared::fission_clmm::{ClmmKey, ClmmOrder, ClmmPool, Tick};
    use panzk_zkvm::solana_squared::fission_lob::{Answer, LobKey, LobOp, Orderbook, SCALE, Slot};
    let sem_vm = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/artifacts/sem_vm"));
    let dir = sem_vm.join("verifier");
    let keys = TreeKeys::read(&dir).unwrap();
    let root = FoldBook::read_root(sem_vm, &keys).unwrap();
    let (vault, bob) = (L1::vault_address(), addr(&users().bob));
    let terms = Terms { fee: Rate { parts: 30, cap: 1 << 40 }, transfer: Rate { parts: 0, cap: 0 } };
    let shape = closing::descriptor(&dir, venue).unwrap();
    let name = shape.digest();
    let key = PoolKey { terms, asset: TOKEN };
    let market_key = fission_child::key_of(&key, name);
    let pool = Pool { lamports: 1_000_000, tokens: 3_000_000, fees: 0, withheld: 0 };
    let asks = [
        Ask { sell: false, amount: 100_000, least: if venue == closing::MARKET { 200_000 } else { 80_000 } },
        Ask { sell: true, amount: 40_000, least: 10_000 },
    ];
    let (before, after_market, gains, paid, limits, market) = match venue {
        CLMM => {
            let at = ClmmPool {
                reserves: pool, sqrt_price: 1 << 64, liquidity: 2_000_000, tick: 0,
                ticks: vec![Tick { sqrt_price: 1 << 63, net: 2_000_000 }, Tick { sqrt_price: 2 << 64, net: -2_000_000 }],
            };
            let limits = [Some(2u128 << 64), Some(1u128 << 63)];
            let ops = [0, 1].map(|i| ClmmOrder { ask: asks[i], limit: limits[i] });
            let (o, p) = ProvedPool::prove_clmm(&ClmmKey { terms, asset: TOKEN }, name, &at, &ops, [61; 32]).unwrap();
            (at.commitment(), o.after.commitment(), o.gained, o.paid, limits, p)
        }
        ORDERBOOK => {
            let mut at = Orderbook { reserves: pool, next: 2, ..Orderbook::EMPTY };
            let prices = [SCALE + 1, SCALE - 1];
            for i in 0..2 {
                at.slots[i] = Slot { maker: 1, price: prices[i], qty: 200_000, seq: i as u64, owed: 0, ask: i == 0 };
            }
            assert!(at.backed());
            let ops = [0, 1].map(|i| LobOp::Take { ask: asks[i], limit: Some(prices[i]) });
            let k = LobKey { terms, asset: TOKEN, makers: vec![] };
            let (o, p) = ProvedPool::prove_orderbook(&k, name, &at, &ops, [61; 32]).unwrap();
            let paid = o.answers.into_iter().map(|a| match a { Answer::Paid(n) => n, _ => unreachable!() }).collect();
            (at.commitment(), o.after.commitment(), o.gained, paid, prices.map(|n| Some(u128::from(n))), p)
        }
        closing::MARKET => {
            let (o, p) = ProvedPool::prove(&key, name, &pool, &asks, [61; 32]).unwrap();
            (pool.commitment(), o.after.commitment(), o.gained, o.paid, [None; 2], p)
        }
        _ => unreachable!(),
    };
    assert!(paid.iter().all(|p| *p > 0));
    let holding = |a: StepAccount, n: u64| match a {
        StepAccount::Vk(mut v) => {
            v.port = vec![(0, 0), (TOKEN, n as i128)];
            StepAccount::Vk(v)
        }
        other => other,
    };
    let mut c = step_ledger(solana_key(&vault.to_bytes()));
    c.keys = seeds.map(|n| Keys::new([n; 32]));
    let start = [1, 0, 0, 0];
    let accounts = vec![
        (root_of(&A), step::account(&c.keys[0].vk(), &start)),
        (root_of(&B), holding(step::account(&c.keys[1].vk(), &start), 50_000)),
        (root_of(&MARKET), holding(step::account(&market_key.vk(), &before), pool.tokens)),
    ];
    c.ledger = StepLedger::genesis(accounts, &[]).unwrap();
    let (genesis, inst) = (c.ledger.commitment(), c.chain.instance());

    let mut b = c.batch();
    b.deposit(root_of(&MARKET), pool.lamports).unwrap();
    b.deposit(root_of(&A), 5_000_000).unwrap();
    let salt = [900, 7, 0, 0];
    let names = [A, B, MARKET].map(|a| root_of(&a));
    let tx = tx_of(&salt, &[], names.into_iter());
    let filled: Vec<Filled> = (0..2)
        .map(|i| {
            let order = Order { market: names[2], asset: TOKEN, sell: asks[i].sell, amount: asks[i].amount, least: asks[i].least, fee: 0, last: 5 };
            let signature = c.keys[i].sign(0, &order.said_with_limit(&inst, &names[i], 0, limits[i])).unwrap();
            Filled { key: names[i], commitment: start, vk: c.keys[i].vk(), order, limit: limits[i], paid: paid[i], slot: 0, signature }
        })
        .collect();
    let claimed = |key, commitment, moves| StepLeg { key, commitment, moves, auth: Auth::Claimed };
    let mut legs: Vec<StepLeg> = filled.iter().map(|f| claimed(f.key, f.commitment, f.order.moves(f.paid).unwrap())).collect();
    legs.push(claimed(names[2], after_market, Moves { lamports: gains[0], asset: TOKEN, amount: gains[1] }));
    b.transaction(&Transaction { salt, legs, ..Transaction::default() }).unwrap();
    // The market's key signs nothing, and the account's key has signed its order: this is the next one's.
    let t = c.transaction(&b, &[(0, -1_000_000)], vec![Crossing::value(root_of(&bob), 1_000_000)]);
    b.transaction(&t).unwrap();
    let last = b.claims()[2].clone();
    assert_eq!(b.claims().len(), 3);

    let t = Instant::now();
    let order_legs = OrdersLegs { shape: closing::descriptor(&dir, closing::ORDERS).unwrap(), proof: orders::prove(&inst, &tx, &[0; 4], &filled, [62; 32]).unwrap() };
    let leg = if venue == closing::MARKET {
        market.proven(&shape, &last).unwrap()
    } else {
        market.proven_venue(venue, &shape, &last).unwrap()
    };
    let (child, after) = b.prove_child("open", [63; 32]).unwrap();
    let kids = t.elapsed();
    let shown = [Shown::Traded(&order_legs, &last, &leg)];
    let t = Instant::now();
    let all = closing_book().prove_child(&inst, &keys, &child, &shown, [66; 32]).unwrap();
    let closed = t.elapsed();
    let t = Instant::now();
    let proof = root.prove_l1(&inst, &keys, &all, Opening1::EVERYDAY, [64; 32]).unwrap();
    println!("{venue}: the proofs of the batch, the orders and the market in {kids:.1?}; a closing in {closed:.1?} and a root over it in {:.1?}", t.elapsed());
    let left = root.prove_l1(&inst, &keys, &child, Opening1::EVERYDAY, [65; 32]).unwrap();
    let mut ways = vec![("a root over the closing", fold::ROOT, proof, left)];
    // The closing with its keys in it is what L1 checks, and no root is made.
    if venue == closing::MARKET {
        let direct = closing::ClosingBook::read_root(sem_vm, &keys).unwrap();
        assert!(closing_book().prove_l1(&inst, &keys, &child, &shown, Opening1::EVERYDAY, [67; 32]).is_err(), "a closing that carries its keys is no proof for L1");
        let t = Instant::now();
        let proof = direct.prove_l1(&inst, &keys, &child, &shown, Opening1::EVERYDAY, [67; 32]).unwrap();
        println!("{venue}: the closing alone, for L1, in {:.1?}", t.elapsed());
        let left = direct.prove_l1(&inst, &keys, &child, &[Shown::Left; 3], Opening1::EVERYDAY, [68; 32]).unwrap();
        ways.push(("the closing itself", closing::root::ROOT, proof, left));
    }
    for (what, room, proof, left) in ways {
        let programs = room_programs(room);
        let digest = H.keccak256(&[&[0xFF; 4][..], machine::bytes(&proof.key(&programs).unwrap())].concat());
        let mut l = L1::open_with(&genesis, step_name(&c, &[digest]));
        l.svm.airdrop(&l.payer.pubkey(), 1_000_000_000_000).unwrap();
        l.deposit(pool.lamports, MARKET);
        l.deposit(5_000_000, A);
        let key = l.seal(&proof, &programs);
        assert_eq!(key.digest, digest);
        let above = [Exit::pay(bob, 1_000_000)];
        // The same batch with its claims left: the proof is good, and L1 asks for what establishes them.
        let words = left.words().unwrap();
        let (check, _) = l.upload(&key, &words, 91);
        l.check(&key, check, &words).unwrap();
        assert_eq!(l.tell(check, &child.deposits, &child.exits, &[digest]).unwrap_err(), no(Unchecked::Claims));

        let words = proof.words().unwrap();
        let bad = changed(&key.words, &programs.book, &words, words.len() - 2);
        let (mutated, _) = l.upload(&key, &bad, 93);
        assert!(refused_by(l.check(&key, mutated, &bad), Unchecked::Root));
        let (check, opened) = l.upload(&key, &words, 92);
        let (checked, [program, weight, openings]) = l.check(&key, check, &words).unwrap();
        assert!(checked.most <= CRANK_LIMIT as u64);
        let told = l.tell(check, &child.deposits, &child.exits, &[digest]).unwrap();
        let good = header_of(&l, &genesis, after.commitment(), &above);
        let mut settled = Spent::default();
        settled.add(l.settle_with(&good, &l.certificate(&good, &[0, 1, 2]), true, &[check])).unwrap();
        l.claim(&good, &above, 0, 1_000_000).unwrap();
        assert_eq!(l.svm.get_balance(&Pubkey::new_from_array(bob)), Some(1_000_000));
        println!(
            "{venue}, by {what}: {} bytes; {} units in {} transactions ({} written, {program} in the program, {weight} in the ring switch's weight, {openings} in the openings, the most in one {}, {} telling, {} settling); the key {} bytes",
            8 * words.len(), opened.units + checked.units + told.units + settled.units, opened.calls + checked.calls + told.calls + 1,
            opened.units, checked.most, told.units, settled.units, 8 * key.words.len()
        );
    }
}

#[test]
fn one_time_maker_settles_fills_and_reclaims_in_the_vault() {
    use panzk_zkvm::solana_squared::fission_lob::{Answer, LobOp, Orderbook, Quote, SCALE, personal};
    use panzk_zkvm::solana_squared::step::closing::ProvenLeg;

    let sem_vm = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/artifacts/sem_vm"));
    let dir = sem_vm.join("verifier");
    let keys = TreeKeys::read(&dir).unwrap();
    let root = FoldBook::read_root(sem_vm, &keys).unwrap();
    let shape = closing::descriptor(&dir, personal::NAME).unwrap();
    let none = Rate { parts: 0, cap: 0 };
    let key = PoolKey { terms: Terms { fee: none, transfer: none }, asset: TOKEN };
    let registration = fission_child::key_of(&key, shape.digest());
    let mut c = step_ledger(solana_key(&L1::vault_address().to_bytes()));
    c.keys = [71, 72].map(|n| Keys::new([n; 32]));
    let [maker, taker] = [A, B].map(|a| root_of(&a));
    let mut opening = personal::Listing { owner: maker, book: Orderbook::EMPTY };
    let start = [1, 0, 0, 0];
    let funded = |vk: Root, com: Root, tokens: i128| {
        let mut account = step::account(&vk, &com);
        let StepAccount::Vk(v) = &mut account else { unreachable!() };
        v.port = vec![(0, 0), (TOKEN, tokens)];
        account
    };
    c.ledger = StepLedger::genesis(vec![
        (maker, funded(c.keys[0].vk(), start, 100_000)),
        (taker, funded(c.keys[1].vk(), start, 0)),
    ], &[]).unwrap();
    let (inst, genesis) = (c.chain.instance(), c.ledger.commitment());
    let mut b = c.batch();
    b.deposit(taker, 100_000).unwrap();
    b.register(registration.bound_vk()).unwrap();
    let market = b.create(registration.bound_vk(), None, opening.commitment(), 0).unwrap();
    let quote = |qty| LobOp::Quote { maker: 1, quote: Quote { slot: 0, ask: true, price: SCALE, qty } };
    let buy = LobOp::Take { ask: Ask { sell: false, amount: 40_000, least: 40_000 }, limit: Some(SCALE) };
    let mut shown = vec![];
    for (j, (i, op, answer)) in [
        (0, quote(100_000), Answer::Moved([0, -100_000])),
        (1, buy, Answer::Paid(40_000)),
        (0, quote(60_000), Answer::Moved([40_000, 0])),
        (0, quote(0), Answer::Moved([0, 60_000])),
    ].into_iter().enumerate() {
        let actor = [maker, taker][i];
        let nonce = b.ledger().get(&actor).unwrap().as_vk().unwrap().nonce;
        let count = b.ledger().get(&market).unwrap().as_vk().unwrap().nonce;
        let a = personal::Action { market, actor, op, once: nonce };
        let (f, proof) = personal::prove(opening, &key, a, inst, count, b.ledger().slot, [81 + j as u8; 32]).unwrap();
        assert_eq!(f.answer, answer);
        let other = f.other(0).unwrap();
        let word = b.leg_digest_until(&f.tx, &actor, &start, &other, nonce, 4).unwrap();
        let by = Auth::SignedUntil(c.keys[i].sign(nonce, &word).unwrap(), 4);
        let legs = vec![
            StepLeg { key: market, commitment: f.after.commitment(), moves: f.moves, auth: Auth::Claimed },
            StepLeg { key: actor, commitment: start, moves: other, auth: by },
        ];
        b.transaction(&Transaction { salt: f.salt, legs, ..Transaction::default() }).unwrap();
        let leg = ProvenLeg { key: registration.clone(), shape: shape.clone(), proof };
        shown.push(leg);
        opening = f.after;
    }
    assert_eq!(opening.book.holds(), [0, 0]);
    // Withdraw the actual proceeds to L1. No other leg has paid the maker cash.
    let bob = addr(&users().bob);
    let withdrawal = c.transaction(&b, &[(0, -40_000)], vec![Crossing::value(root_of(&bob), 40_000)]);
    b.transaction(&withdrawal).unwrap();
    let claims = b.claims().to_vec();
    let (child, after) = b.prove_child("open", [91; 32]).unwrap();
    let close = closing_book();
    assert!(close.run(&inst, &keys, &child, &[]).is_err());
    assert!(close.run(&inst, &keys, &child,
        &[Shown::Bound(&claims[0], &shown[2]), Shown::Left, Shown::Left, Shown::Left]).is_err());
    let mut all = child.clone();
    for (i, call) in shown.iter().enumerate() {
        let mut one = vec![Shown::Left; shown.len() - i];
        one[0] = Shown::Bound(&claims[i], call);
        all = close.prove_child(&inst, &keys, &all, &one, [92 + i as u8; 32]).unwrap();
    }
    assert!(all.claims.is_empty());
    let proof = root.prove_l1(&inst, &keys, &all, Opening1::EVERYDAY, [96; 32]).unwrap();
    let left = root.prove_l1(&inst, &keys, &child, Opening1::EVERYDAY, [97; 32]).unwrap();
    let programs = room_programs(fold::ROOT);
    let digest = H.keccak256(&[&[0xFF; 4][..], machine::bytes(&proof.key(&programs).unwrap())].concat());
    let mut l = L1::open_with(&genesis, step_name(&c, &[digest]));
    l.svm.airdrop(&l.payer.pubkey(), 1_000_000_000_000).unwrap();
    l.deposit(100_000, B);
    let key = l.seal(&proof, &programs);
    let words = left.words().unwrap();
    let (skip, _) = l.upload(&key, &words, 94);
    l.check(&key, skip, &words).unwrap();
    assert_eq!(l.tell(skip, &child.deposits, &child.exits, &[digest]).unwrap_err(), no(Unchecked::Claims));
    let words = proof.words().unwrap();
    let bad = changed(&key.words, &programs.book, &words, words.len() - 2);
    let (mutated, _) = l.upload(&key, &bad, 95);
    assert!(refused_by(l.check(&key, mutated, &bad), Unchecked::Root));
    let (check, _) = l.upload(&key, &words, 96);
    l.check(&key, check, &words).unwrap();
    l.tell(check, &child.deposits, &child.exits, &[digest]).unwrap();
    let above = [Exit::pay(bob, 40_000)];
    let good = header_of(&l, &genesis, after.commitment(), &above);
    l.settle_with(&good, &l.certificate(&good, &[0, 1, 2]), true, &[check]).unwrap();
    // This withdrawal is below the rent deposit for a new system account.
    let recipient = Pubkey::new_from_array(bob);
    l.svm.airdrop(&recipient, 1_000_000).unwrap();
    let before = l.svm.get_balance(&recipient).unwrap();
    l.claim(&good, &above, 0, 40_000).unwrap();
    assert_eq!(l.svm.get_balance(&recipient), Some(before + 40_000));
}

#[test]
fn shared_book_three_makers_sweep_collect_and_exit() {
    use panzk_zkvm::solana_squared::fission_lob::{Answer, LobOp, Quote, SCALE, shared};
    use panzk_zkvm::solana_squared::step::closing::ProvenLeg;
    let sem_vm = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/artifacts/sem_vm"));
    let dir = sem_vm.join("verifier");
    let keys = TreeKeys::read(&dir).unwrap();
    let root = FoldBook::read_root(sem_vm, &keys).unwrap();
    let shape = closing::descriptor(&dir, shared::NAME).unwrap();
    let none = Rate { parts: 0, cap: 0 };
    let key = PoolKey { terms: Terms { fee: none, transfer: none }, asset: TOKEN };
    let registration = fission_child::key_of(&key, shape.digest());
    let mut c = step_ledger(solana_key(&L1::vault_address().to_bytes()));
    let signers = [71,72,73,74].map(|n| Keys::new([n;32]));
    let actors = [A,[0x41;32],[0x72;32],B].map(|a| root_of(&a));
    let start = [1,0,0,0];
    c.ledger = StepLedger::genesis(actors.into_iter().enumerate().map(|(i,actor)| {
        let mut account = step::account(&signers[i].vk(), &start);
        let StepAccount::Vk(v) = &mut account else { unreachable!() };
        v.port = vec![(0,0),(TOKEN,if i == 3 { 0 } else { 100_000_000 })];
        (actor,account)
    }).collect(), &[]).unwrap();
    let (inst, genesis) = (c.chain.instance(), c.ledger.commitment());
    let mut b = c.batch();
    b.deposit(actors[3],300_000_000).unwrap();
    b.register(registration.bound_vk()).unwrap();
    let mut opening = shared::Book::default();
    let market = b.create(registration.bound_vk(),None,opening.commitment(),0).unwrap();
    let quote = |maker,price,qty| LobOp::Quote { maker, quote: Quote { slot: 0, ask: true, price, qty } };
    let buy = LobOp::Take { ask: Ask { sell: false, amount: 300_000_000, least: 250_000_000 }, limit: Some(2*SCALE) };
    let mut shown = vec![];
    for (j,(i,op,answer)) in [
        (0,quote(1,2*SCALE,100_000_000),Answer::Moved([0,-100_000_000])),
        (1,quote(2,SCALE,100_000_000),Answer::Moved([0,-100_000_000])),
        (2,quote(3,SCALE,100_000_000),Answer::Moved([0,-100_000_000])),
        (3,buy,Answer::Paid(250_000_000)),
        (2,quote(3,0,0),Answer::Moved([100_000_000,0])),
        (0,quote(1,0,0),Answer::Moved([100_000_000,50_000_000])),
        (1,quote(2,0,0),Answer::Moved([100_000_000,0])),
    ].into_iter().enumerate() {
        let actor = actors[i];
        let nonce = b.ledger().get(&actor).unwrap().as_vk().unwrap().nonce;
        let count = b.ledger().get(&market).unwrap().as_vk().unwrap().nonce;
        let action = shared::Action { market, actor, op, once: nonce };
        let timer = Instant::now();
        let (f,proof) = shared::prove(&opening,&key,action,inst,count,b.ledger().slot,[101+j as u8;32]).unwrap();
        let ms = timer.elapsed().as_millis();
        let rows: usize = shared::program().regions().iter().zip(shared::room().activations)
            .map(|(r,n)| r.system.num_rows()*n).sum();
        eprintln!("shared {j} steps={} region_rows={rows} proof_bytes={} prove_ms={ms}",f.steps,proof.proof.to_bytes().len());
        assert_eq!(f.answer,answer);
        if i == 3 { assert_eq!(f.steps,3); }
        let other = f.other(0).unwrap();
        let word = b.leg_digest_until(&f.tx,&actor,&start,&other,nonce,4).unwrap();
        let by = Auth::SignedUntil(signers[i].sign(nonce,&word).unwrap(),4);
        let legs = vec![
            StepLeg { key: market, commitment: f.after.commitment(), moves: f.moves, auth: Auth::Claimed },
            StepLeg { key: actor, commitment: start, moves: other, auth: by },
        ];
        b.transaction(&Transaction { salt: f.salt, legs, ..Transaction::default() }).unwrap();
        shown.push(ProvenLeg { key: registration.clone(), shape: shape.clone(), proof });
        opening = f.after;
    }
    assert_eq!(opening.reserves.holds(),[0,0]);
    let users = users();
    let above = [addr(&users.alice),addr(&users.bob),addr(&users.carol)].map(|addr| Exit::pay(addr,100_000_000));
    let exits: Vec<_> = [addr(&users.alice),addr(&users.bob),addr(&users.carol)].map(|addr| Crossing::value(root_of(&addr),100_000_000)).into();
    let salt = [88,7,0,0];
    let tx = tx_of(&salt,&exits,actors[..3].iter().copied());
    let legs = (0..3).map(|i| {
        let key = actors[i];
        let nonce = b.ledger().get(&key).unwrap().as_vk().unwrap().nonce;
        let moves = Moves::lamports(-100_000_000);
        let word = b.leg_digest(&tx,&key,&start,&moves).unwrap();
        StepLeg { key, commitment: start, moves, auth: Auth::Signed(signers[i].sign(nonce,&word).unwrap()) }
    }).collect();
    b.transaction(&Transaction { salt,legs,exits,..Transaction::default() }).unwrap();
    let claims = b.claims().to_vec();
    let (mut child,after) = b.prove_child("open",[110;32]).unwrap();
    let close = closing_book();
    assert_eq!(claims.len(),shown.len());
    for (i,call) in shown.iter().enumerate() {
        let mut one = vec![Shown::Left;shown.len()-i];
        one[0] = Shown::Bound(&claims[i],call);
        child = close.prove_child(&inst,&keys,&child,&one,[111+i as u8;32]).unwrap();
    }
    assert!(child.claims.is_empty());
    let proof = root.prove_l1(&inst,&keys,&child,Opening1::EVERYDAY,[121;32]).unwrap();
    let programs = room_programs(fold::ROOT);
    let digest = H.keccak256(&[&[0xFF;4][..],machine::bytes(&proof.key(&programs).unwrap())].concat());
    let mut l = L1::open_with(&genesis,step_name(&c,&[digest]));
    l.svm.airdrop(&l.payer.pubkey(),1_000_000_000_000).unwrap();
    l.deposit(300_000_000,B);
    let key = l.seal(&proof,&programs);
    let words = proof.words().unwrap();
    let bad = changed(&key.words,&programs.book,&words,key.words[key_word::STATEMENT] as usize + 11);
    let (mutated,_) = l.upload(&key,&bad,95);
    assert_eq!(Unchecked::Program as u32,202);
    assert!(refused_by(l.check(&key,mutated,&bad),Unchecked::Program));
    let (check,_) = l.upload(&key,&words,96);
    l.check(&key,check,&words).unwrap();
    l.tell(check,&child.deposits,&child.exits,&[digest]).unwrap();
    let good = header_of(&l,&genesis,after.commitment(),&above);
    l.settle_with(&good,&l.certificate(&good,&[0,1,2]),true,&[check]).unwrap();
    for (i,addr) in [addr(&users.alice),addr(&users.bob),addr(&users.carol)].into_iter().enumerate() {
        let recipient = Pubkey::new_from_array(addr);
        l.svm.airdrop(&recipient,1_000_000).unwrap();
        let before = l.svm.get_balance(&recipient).unwrap();
        l.claim(&good,&above,i,100_000_000).unwrap();
        assert_eq!(l.svm.get_balance(&recipient),Some(before+100_000_000));
    }
}

/// The positive and refusal controls go through the same deployed root
/// verifier. Change the post-state word and refresh the transcript nonce
/// as in the existing proof tests, so that the failure is Program (202).
#[test]
fn bearer_vault_lp_lock() { settle_bearer("general_autopoietic"); }

#[test]
fn bearer_vault_hall_offer() { settle_bearer("general_partition_hall"); }

#[test]
fn bearer_vault_five_column_dealer() { settle_bearer("general_dealer"); }

fn settle_bearer(name: &str) {
    use panzk_zkvm::solana_squared::{
        autopoietic_venue::{AutopoieticMove, Curve, DepthCurve, VenueKey, WatchedFeed, demo_kernel, kernel_digest},
        bounty::KernelTerms,
        market_rule::Feed,
        scoring_dealer::{DealerKey, DealerMove, ScoringDealerLeg, ScoringDealerState, quote_bearer_fill},
        step::{StepRightsBook, closing::{Place, ProgramCall, RightsLegs}, rights_proof::{self, RightsTx, Signed}},
        venue_circuit::general::{self as venue, autopoietic as lp, hall},
    };
    let sem_vm = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/artifacts/sem_vm"));
    let dir = sem_vm.join("verifier");
    let desc = closing::descriptor(&dir, name).unwrap();
    let keys = TreeKeys::read(&dir).unwrap();
    let root = FoldBook::read_root(sem_vm, &keys).unwrap();
    let mut c = step_ledger(solana_key(&L1::vault_address().to_bytes()));
    let (home, holder, inst) = (root_of(&MARKET), root_of(&A), c.chain.instance());
    let zero = [0; 4];
    let place = Place { key: home, inst, nonce: 0, slot: 0, tx: zero };
    let parties = venue::Parties { holder, number: 55 };
    let mut accounts = vec![];
    let mut registered = vec![];
    let (run, moves, rights, number, room, subsidy) = match name {
        venue::DEALER_SHAPE => {
            let before = ScoringDealerState::founded(1_003, 1_000_000, 5, 112, 87).unwrap();
            let key = DealerKey::of([31, 32, 33, 34], &before, 1);
            let fill = quote_bearer_fill(&before, vec![0; 5], vec![0, 0, 0, 0, 8976]).unwrap();
            let (after, _) = ScoringDealerLeg { key, before: before.clone(), action: DealerMove::Trade { fill: fill.clone() } }.step().unwrap();
            let mut rights = StepRightsBook::default();
            rights.issue(home, 4, holder, 8976).unwrap();
            let at = Place { tx: parties.transaction(home, &fill).unwrap(), ..place };
            let run = venue::trade(&key, &before, &after, &fill, parties, at.outs()).unwrap();
            let gain = i64::try_from(i128::from(fill.fee) - fill.debit).unwrap();
            (run, Moves::lamports(gain), rights, parties.number, venue::dealer_room(), 1_000_000)
        }
        lp::SHAPE => {
            let (slbc, slrn) = demo_kernel();
            let keeper = Curve { grace: 1, per_slot: 20, cap: 100 };
            let key = VenueKey {
                base: TOKEN, lot_size: 100_000, quote: 0, reward: TOKEN, prices: vec![100_000, 120_000, 140_000],
                kappa_bps: 120, kappa_prime_bps: 80, dealer: None, compile_bps: 1500, keeper_bps: 500,
                reserve_floor: 100, epoch_cap: 1000, epoch_slots: 8,
                liquidity: DepthCurve { target: 200, per_slot: 20 },
                feeds: vec![WatchedFeed { feed: Feed::Ledger { inst: [7; 4], key: [8; 4], block: 4, way: vec![] },
                    curve: keeper, slots_per_block: 1, from_block: 0 }],
                keeper, kernel: KernelTerms {
                    owner: [0; 32], sponsor: [0; 32], reward: 50, given: 2, weights: Default::default(),
                    max_steps: 8, max_nodes: 64, number: 0,
                },
                first_kernel: kernel_digest(&slbc, &slrn), min_shares: 1, start_slot: 0, number: 0,
            };
            let initial = key.genesis(slbc, slrn).unwrap();
            let action = AutopoieticMove::LockShieldedLp { shares: 8, open_at: Some(1) };
            let p = lp::plan(&key, &initial, &action, place, lp::Payment::Shares(parties)).unwrap();
            (p.run, p.moves, p.rights, parties.number, lp::room(), 0)
        }
        hall::SHAPE => {
            let issuer = root_of(&B);
            let key = hall::BatchKey { issuer, q: 5, lot: 2, closes: 10, deadline: 20 };
            let mut cells = StepRightsBook::default();
            cells.issue(issuer, 0, holder, 4).unwrap();
            registered.push(cells.0[0].0.vk());
            for (cell, n) in cells.0 {
                let state = [n as u64, cell.owner[1], cell.owner[2], cell.owner[3]];
                accounts.push((cell.key(), step::account(&cell.vk(), &state)));
            }
            let a = hall::Action::Offer(hall::Order { owner: holder, mask: 1, lots: 2, limit: 5 });
            let p = hall::plan(&key, &hall::State::default(), &a, place).unwrap();
            (p.run, p.moves, p.rights, p.number, hall::room(), 0)
        }
        _ => unreachable!(),
    };
    let vk = run.key(desc.digest());
    let mut user = step::account(&c.keys[0].vk(), &zero);
    if moves.amount > 0 {
        let StepAccount::Vk(a) = &mut user else { unreachable!() };
        a.port = vec![(0, 0), (moves.asset, i128::from(moves.amount))];
    }
    accounts.extend([(home, step::account(&vk.bound_vk(), &run.before_root())), (holder, user)]);
    c.ledger = StepLedger::genesis(accounts, &registered).unwrap();
    let genesis = c.ledger.commitment();
    let mut batch = c.batch();
    if subsidy > 0 { batch.deposit(home, subsidy).unwrap(); }
    batch.deposit(holder, 5_000_000).unwrap();
    let left = StepLeg { key: home, commitment: run.after_root(), moves, auth: Auth::Claimed };
    let right = StepLeg { key: holder, commitment: zero, moves: Moves {
        lamports: -moves.lamports, asset: moves.asset, amount: -moves.amount,
    }, auth: Auth::Claimed };
    let tx = RightsTx::new(number, vec![left], vec![right], rights, 0).unwrap();
    tx.append(&mut batch).unwrap();
    batch.run().unwrap();
    let claims = batch.claims().to_vec();
    let by = c.keys[0].sign(0, &rights_proof::said(&inst, &claims[1], 5).unwrap()).unwrap();
    let signed = Signed { by, until: 5 };
    run.check_leg(&inst, &claims[0], desc.digest()).unwrap();
    run.execute().unwrap();
    rights_proof::run(&inst, &zero, &tx, &claims, &[&vk], std::slice::from_ref(&signed)).unwrap();
    eprintln!("{name}: batch, venue and rights executed");
    let leg = run.bound(&inst, &claims[0], &desc, room, [71; 32]).unwrap();
    let program = ProgramCall::from_node_bytes(&leg.node_bytes().unwrap()).unwrap();
    program.check_node(&inst, &claims[0]).unwrap();
    let auth = rights_proof::prove(&inst, &zero, &tx, &claims, &[&vk], &[signed], [72; 32]).unwrap();
    auth.verify().unwrap();
    let rights = RightsLegs { claims: claims.len() - 1, shape: keys.rights().clone(), proof: auth };
    let (child, after) = batch.prove_child("open", [73; 32]).unwrap();
    let shown = [Shown::Transmitted(&claims[0], &program), Shown::Rights(&rights)];
    let all = closing_book().prove_child(&inst, &keys, &child, &shown, [74; 32]).unwrap_or_else(|error| {
        let mut alone = vec![Shown::Left; claims.len()];
        let run = |parts: &[Shown<'_>]| closing_book().run(&inst, &keys, &child, parts).map(|e| e.statement.outs);
        let plain = run(&alone);
        alone[0] = Shown::Transmitted(&claims[0], &program);
        let bound = run(&alone);
        let suffix = run(&[Shown::Left, Shown::Rights(&rights)]);
        panic!("{name} closing: {error:?}, step only {plain:?}, program {bound:?}, signed suffix {suffix:?}");
    });
    assert!(all.claims.is_empty());
    eprintln!("{name}: zero outstanding claims");
    let proof = root.prove_l1(&inst, &keys, &all, Opening1::EVERYDAY, [75; 32]).unwrap();
    let programs = room_programs(fold::ROOT);
    let digest = H.keccak256(&[&[0xFF; 4][..], machine::bytes(&proof.key(&programs).unwrap())].concat());
    let mut l = L1::open_with(&genesis, step_name(&c, &[digest]));
    l.svm.airdrop(&l.payer.pubkey(), 1_000_000_000_000).unwrap();
    if subsidy > 0 { l.deposit(subsidy, MARKET); }
    l.deposit(5_000_000, A);
    let key = l.seal(&proof, &programs);
    let words = proof.words().unwrap();
    let bad = changed(&key.words, &programs.book, &words, key.words[key_word::STATEMENT] as usize + 11);
    let (wrong, _) = l.upload(&key, &bad, 95);
    assert_eq!(Unchecked::Program as u32, 202);
    assert!(refused_by(l.check(&key, wrong, &bad), Unchecked::Program));
    let (check, _) = l.upload(&key, &words, 96);
    let (cost, _) = l.check(&key, check, &words).unwrap();
    l.tell(check, &child.deposits, &child.exits, &[digest]).unwrap();
    let good = header_of(&l, &genesis, after.commitment(), &[]);
    l.settle_with(&good, &l.certificate(&good, &[0, 1, 2]), true, &[check]).unwrap();
    eprintln!("{name}: Custom(202) on changed post, settled {} bytes in {} check calls, {} CU", words.len()*8, cost.calls, cost.units);
}
