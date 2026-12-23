// SPDX-License-Identifier: AGPL-3.0-or-later
//! A batch of messages that the queue ordered, runs of the Token program's bytecode among them, settles by its proof alone (`solana_squared::step::closed`, Lean `closed_settles_on_l1`): its proof leaves no
//! claims, so nothing is carried out on L1 and no account of claims is opened.
use super::*;
use panzk_zkvm::solana_squared::evidence::step_account;
use panzk_zkvm::solana_squared::step::closed::{CLOSED, Closed, Opening, Order, ROOM, TokenTransfer, Transfer, order, order_tokens};

const BOB: Address = [0xB0; 32];

/// Alice's account of the dollar, and Bob's.
const FROM: Address = [0x71; 32];
const TO: Address = [0x72; 32];
/// What a Token account has to have.
const RENT: u64 = 2_039_280;

struct Orders {
    of: StepChain,
    names: Opening,
    genesis: StepLedger,
    alice: Keypair,
    orders: Vec<Order>,
    batch: Batch,
}

#[derive(Clone, Copy)]
enum Ask {
    Lamports(u64),
    Tokens(u64),
}

/// Alice deposits a million lamports, and what two Token accounts need, hers with 1,000 tokens and Bob's with 5. Then she orders `asks` of Bob's, each with 10,000
/// lamports more for what it pays. A transfer of tokens is run here by the bytecode of mainnet's Token program, and the batch has what that left.
fn orders(asks: &[Ask]) -> Orders {
    let mut world = World::default();
    let id = solana_key(&L1::vault_address().to_bytes());
    let deployed = vec![(TOKEN, load_elf(&root().join("solana-lift/programs/spl_token.so")))];
    let programs = Programs { deployed, token: TOKEN, reserved: Reserved::runtime(), rent: panzk_zkvm::sbpf_zk_exec::cpi::RENT };
    let chain = Chain { id, assets: BTreeMap::new(), bridged: Default::default(), programs, profile: E80 };
    let of = StepChain { id, profile: E80, solana: Some(world.add(chain.clone())), floors: None };
    let names = Opening::of(&of).unwrap();
    assert_eq!(names.instance(), of.instance());
    let alice = Keypair::new_from_array([0x61; 32]);
    let who = alice.pubkey().to_bytes();
    let of_tokens = |k: Address, owner: Address, lamports, n| AccountInfoSnapshot { lamports, ..of_token(k, token_bytes(&USD_MINT, &owner, n)) };
    let genesis = [of_tokens(FROM, who, 0, 1_000), of_tokens(TO, BOB, 0, 5)].map(|a| (root_of(&a.pubkey), step_account(&a).unwrap()));
    let genesis = StepLedger::genesis(genesis.into(), &[]).unwrap();
    let mut batch = Batch::new(of.instance(), &genesis);
    batch.deposit(root_of(&who), 1_000_000).unwrap();
    [FROM, TO].iter().for_each(|k| batch.deposit(root_of(k), RENT).unwrap());
    let (mut lamports, mut left, mut more) = (1_000_000, 1_000, 5);
    let mut made = Vec::new();
    for (i, ask) in asks.iter().enumerate() {
        let nonce = i as u64;
        lamports += 10_000 - FEE;
        match *ask {
            Ask::Lamports(n) => {
                // The message any wallet makes, and the transfer it is.
                let m = message(&chain, nonce, &who, &[transfer(who, true, BOB, n)]);
                let t = Transfer::read(&m).expect("a transfer");
                assert_eq!(t.life, names.life(nonce));
                order(&mut batch, &t, 10_000).unwrap();
                made.push(Order { message: m, accounts: vec![] });
                lamports -= n;
            }
            Ask::Tokens(n) => {
                let accounts = vec![(FROM, false, true), (TO, false, true), (who, true, false)];
                let m = message(&chain, nonce, &who, &[Instruction { program: TOKEN, accounts, data: [&[3][..], &n.to_le_bytes()].concat() }]);
                let t = TokenTransfer::read(&m).expect("a transfer of tokens");
                let before = vec![of_tokens(FROM, who, RENT, left), of_tokens(TO, BOB, RENT, more)];
                // The program's bytecode, on the accounts as they are.
                let all = [vec![wallet(who, lamports + FEE)], before.clone()].concat();
                let (run, _, _) = claims::solana_run(&chain, m.clone(), vec![], all, &Default::default(), vec![]).unwrap();
                order_tokens(&mut batch, &t, 10_000).unwrap();
                let writes: Vec<_> = run.writes.iter().map(|(k, a)| (*k, batch.ledger().get(k) == Some(a))).collect();
                assert_eq!(writes, [who, FROM, TO].map(|k| (root_of(&k), true)), "what the bytecode leaves is what the batch has");
                let Claim::Evidence { tx, fee, .. } = batch.claims().last().unwrap() else { panic!("evidence") };
                assert_eq!((*tx, *fee), (run.digest(), run.fee));
                made.push(Order { message: m, accounts: before });
                (left, more) = (left - n, more + n);
            }
        }
    }
    assert_eq!(batch.claims().len(), asks.len());
    Orders { of, names, genesis, alice, orders: made, batch }
}

/// Post a message with 10,000 lamports for its payer, who signs the transaction.
fn post(l: &mut L1, by: &Keypair, m: &[u8]) {
    let record = l.record(l1::DEPOSIT_SEED, l.vault_u64(l1::V_DEPOSITS));
    let accounts = vec![AccountMeta::new(by.pubkey(), true), rw(l.vault), rw(record), ro(Pubkey::default()), AccountMeta::new_readonly(by.pubkey(), true)];
    let ix = l.ix(accounts, [&[l1::POST][..], &10_000u64.to_le_bytes(), &by.pubkey().to_bytes(), m].concat());
    l.svm.expire_blockhash();
    let config = v1::TransactionConfig::empty().with_compute_unit_limit(400_000).with_loaded_accounts_data_size_limit(64 << 20);
    let m = v1::Message::try_compile_with_config(&by.pubkey(), &[ix], l.svm.latest_blockhash(), config).unwrap();
    l.svm.send_transaction(VersionedTransaction::try_new(VersionedMessage::V1(m), &[by]).unwrap()).unwrap();
}

/// The deposits and the orders of the batch, made on L1.
fn fund(l: &mut L1, o: &Orders) {
    l.deposit(1_000_000, o.alice.pubkey().to_bytes());
    l.deposit(RENT, FROM);
    l.deposit(RENT, TO);
    o.orders.iter().for_each(|x| post(l, &o.alice, &x.message));
}

#[test]
fn a_batch_of_orders_settles_without_its_claims() {
    let o = orders(&[Ask::Lamports(300_000), Ask::Tokens(400), Ask::Lamports(250_000), Ask::Tokens(600)]);
    // What the step book leaves of this batch, L1 would have to establish.
    let step = o.batch.clone().prove(E80, [1; 32]).unwrap().0;
    assert_eq!(step.claims.len(), 4);
    let closed = Closed::new(o.batch.clone(), o.names, &o.orders).unwrap();
    let t = Instant::now();
    let (proof, after) = closed.prove_l1(Opening1::of_room(ROOM), &CLOSED.counts().unwrap(), [5; 32]).unwrap();
    println!("four orders proved in {:?}", t.elapsed());
    assert_eq!(proof.statement.outs[1..5], [0; 4]);
    let (programs, words) = (room_programs(ROOM), proof.words().unwrap());

    // A vault that names this key and no other.
    let digest = H.keccak256(&[&[0xFF; 4][..], machine::bytes(&proof.key(&programs).unwrap())].concat());
    let mut l = L1::open_with(&o.genesis.commitment(), settle::name(&H, &o.of.instance(), &digest));
    l.svm.airdrop(&l.payer.pubkey(), 1_000_000_000_000).unwrap();
    l.svm.airdrop(&o.alice.pubkey(), 1_000_000_000).unwrap();
    fund(&mut l, &o);
    let deposits: Vec<Crossing> = l.queue().iter().map(|d| d.crossing().unwrap()).collect();
    assert_eq!(deposits.len(), 7);

    let key = l.seal(&proof, &programs);
    assert_eq!(key.digest, digest);
    let (check, made) = l.upload(&key, &words, 50);
    let (checked, parts) = l.check(&key, check, &words).unwrap();
    // A deposit that was not made, or one left out, is not what the proof took in.
    let told = l.tell(check, &deposits, &[], &[digest]).unwrap();

    // The whole committee signs a header under which Bob has more; and the batch's own.
    let h = header_of(&l, &o.genesis.commitment(), after.commitment(), &[]);
    let all = [0, 1, 2, 3];
    let mut other = o.genesis.clone();
    other.vault = 1;
    let theft = Header { post_state: other.commitment(), ..h.clone() };
    assert_eq!(error_of(l.settle_with(&theft, &l.certificate(&theft, &all), true, &[check])), DENIED);
    let settled = l.settle_with(&h, &l.certificate(&h, &all), true, &[check]).unwrap().compute_units_consumed;
    assert_eq!(l.vault_u64(l1::V_INBOX), 7);
    println!(
        "closed: key {} bytes, book {} bytes, proof {} bytes; check {} units in {} transactions {parts:?}, flows and settlement {} units in {}; no transaction about a claim",
        8 * key.words.len(), 8 * programs.book.len(), 8 * words.len(), checked.units, checked.calls + made.calls, told.units + settled, told.calls + 1
    );
    assert!(matches!(after.get(&root_of(&BOB)), Some(Account::Svm { lamports: 550_000, .. })));
    assert!(matches!(after.get(&root_of(&TO)), Some(Account::Svm { token: Some((_, 1_005)), lamports: RENT, .. })));
}

/// The step book's own proof of the batch, under a vault that takes it, does not settle by itself: what a closed proof is for.
#[test]
fn the_steps_proof_of_orders_waits_for_its_claims() {
    let o = orders(&[Ask::Tokens(400)]);
    let (counts, programs) = room("queue");
    let (proof, _) = o.batch.clone().prove_l1(Opening1::of_room("queue"), &counts, [5; 32]).unwrap();
    let words = proof.words().unwrap();
    let digest = H.keccak256(&[&[0xFF; 4][..], machine::bytes(&proof.key(&programs).unwrap())].concat());
    let mut l = L1::open_with(&o.genesis.commitment(), settle::name(&H, &o.of.instance(), &digest));
    l.svm.airdrop(&l.payer.pubkey(), 1_000_000_000_000).unwrap();
    l.svm.airdrop(&o.alice.pubkey(), 1_000_000_000).unwrap();
    fund(&mut l, &o);
    let deposits: Vec<Crossing> = l.queue().iter().map(|d| d.crossing().unwrap()).collect();
    let key = l.seal(&proof, &programs);
    let (check, _) = l.upload(&key, &words, 50);
    l.check(&key, check, &words).unwrap();
    assert_eq!(l.tell(check, &deposits, &[], &[digest]).unwrap_err(), no(Unchecked::Claims));
}
