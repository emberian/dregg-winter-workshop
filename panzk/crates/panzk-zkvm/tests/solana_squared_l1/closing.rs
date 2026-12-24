// SPDX-License-Identifier: AGPL-3.0-or-later
//! A batch in which two people trade with a market, settled by one proof (`solana_squared::step::closing`, Lean `SolanaSquaredClosing`).

use panzk_zkvm::solana_squared::fission::{Ask, Pool, PoolKey, Rate, Terms};
use panzk_zkvm::solana_squared::{Account as StepAccount, fission_child};
use panzk_zkvm::solana_squared::step::closing::{self, OrdersLegs, ProvenKey, ProvenLeg, Shown, closing_book};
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
    let sem_vm = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/artifacts/sem_vm"));
    let dir = sem_vm.join("verifier");
    let keys = TreeKeys::read(&dir).unwrap();
    let root = FoldBook::read_root(sem_vm, &keys).unwrap();
    let (vault, bob) = (L1::vault_address(), addr(&users().bob));
    let terms = Terms { fee: Rate { parts: 30, cap: 1 << 40 }, transfer: Rate { parts: 0, cap: 0 } };
    let market_key = ProvenKey {
        shapes: vec![closing::descriptor(&dir, closing::MARKET).unwrap().digest()],
        terms: [terms.fee.parts, terms.fee.cap, terms.transfer.parts, terms.transfer.cap],
        asset: TOKEN,
    };
    let pool = Pool { lamports: 1_000_000, tokens: 3_000_000, fees: 0, withheld: 0 };
    let holding = |a: StepAccount, n: u64| match a {
        StepAccount::Vk(mut v) => {
            v.port = vec![(0, 0), (TOKEN, n as i128)];
            StepAccount::Vk(v)
        }
        other => other,
    };
    let mut c = step_ledger(solana_key(&vault.to_bytes()));
    let start = [1, 0, 0, 0];
    let accounts = vec![
        (root_of(&A), step::account(&c.keys[0].vk(), &start)),
        (root_of(&B), holding(step::account(&c.keys[1].vk(), &start), 50_000)),
        (root_of(&MARKET), holding(step::account(&market_key.vk(), &pool.commitment()), pool.tokens)),
    ];
    c.ledger = StepLedger::genesis(accounts, &[]).unwrap();
    let (genesis, inst) = (c.ledger.commitment(), c.chain.instance());

    let mut b = c.batch();
    b.deposit(root_of(&MARKET), pool.lamports).unwrap();
    b.deposit(root_of(&A), 5_000_000).unwrap();
    let asks = [Ask { sell: false, amount: 100_000, least: 200_000 }, Ask { sell: true, amount: 40_000, least: 10_000 }];
    let (out, market) = fission_child::prove(&PoolKey { terms, asset: TOKEN }, &pool, &asks, [61; 32]).unwrap();
    assert!(out.paid.iter().all(|p| *p > 0));
    let salt = [900, 7, 0, 0];
    let names = [A, B, MARKET].map(|a| root_of(&a));
    let tx = tx_of(&salt, &[], names.into_iter());
    let filled: Vec<Filled> = (0..2)
        .map(|i| {
            let order = Order { market: names[2], asset: TOKEN, sell: asks[i].sell, amount: asks[i].amount, least: asks[i].least, fee: 0, last: 5 };
            let signature = c.keys[i].sign(0, &order.said(&inst, &names[i], 0)).unwrap();
            Filled { key: names[i], commitment: start, vk: c.keys[i].vk(), order, paid: out.paid[i], slot: 0, signature }
        })
        .collect();
    let claimed = |key, commitment, moves| StepLeg { key, commitment, moves, auth: Auth::Claimed };
    let mut legs: Vec<StepLeg> = filled.iter().map(|f| claimed(f.key, f.commitment, f.order.moves(f.paid).unwrap())).collect();
    legs.push(claimed(names[2], out.after.commitment(), Moves { lamports: out.gained[0], asset: TOKEN, amount: out.gained[1] }));
    b.transaction(&Transaction { salt, legs, ..Transaction::default() }).unwrap();
    // The market's key signs nothing, and the account's key has signed its order: this is the next one's.
    let t = c.transaction(&b, &[(0, -1_000_000)], vec![Crossing::value(root_of(&bob), 1_000_000)]);
    b.transaction(&t).unwrap();
    let last = b.claims()[2].clone();
    assert_eq!(b.claims().len(), 3);

    let t = Instant::now();
    let order_legs = OrdersLegs { shape: closing::descriptor(&dir, closing::ORDERS).unwrap(), proof: orders::prove(&inst, &tx, &[0; 4], &filled, [62; 32]).unwrap() };
    let leg = ProvenLeg { key: market_key, shape: closing::descriptor(&dir, closing::MARKET).unwrap(), proof: market };
    let (child, after) = b.prove_child("open", [63; 32]).unwrap();
    let kids = t.elapsed();
    let t = Instant::now();
    let all = closing_book().prove_child(&inst, &keys, &child, &[Shown::Traded(&order_legs, &last, &leg)], [66; 32]).unwrap();
    let closed = t.elapsed();
    let t = Instant::now();
    let proof = root.prove_l1(&inst, &keys, &all, Opening1::EVERYDAY, [64; 32]).unwrap();
    let proved = t.elapsed();
    let left = root.prove_l1(&inst, &keys, &child, Opening1::EVERYDAY, [65; 32]).unwrap();

    let programs = room_programs(fold::ROOT);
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
        "a market with two traders: the three proofs in {kids:.1?}, one of them in {closed:.1?}, the root in {proved:.1?}, {} bytes; {} units in {} transactions ({} written, {program} in the program, {weight} in the ring switch's weight, {openings} in the openings, at most {} a call; {} told, {} settled); a key of {} bytes",
        8 * words.len(), opened.units + checked.units + told.units + settled.units, opened.calls + checked.calls + told.calls + 1,
        opened.units, checked.most, told.units, settled.units, 8 * key.words.len()
    );
}
