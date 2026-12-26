// SPDX-License-Identifier: AGPL-3.0-or-later
//! A batch of messages that the queue ordered, runs of the Token program's bytecode among them, settles by its proof alone (`solana_squared::step::closed`, Lean `closed_settles_on_l1`): its proof leaves no
//! claims, so nothing is carried out on L1 and no account of claims is opened. So does one with legs and changes of key that several keys agree to.
use super::*;
use panzk_zkvm::solana_squared::evidence::step_account;
use panzk_zkvm::solana_squared::atomic::book::Outcome;
use panzk_zkvm::solana_squared::atomic::panel;
use panzk_zkvm::solana_squared::step::closed::{self, Closed, KeyList, Opening, Order, Shown, TokenTransfer, Transfer, consent_of, key_of_several, order, order_tokens};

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
/// lamports more for what it pays. A transfer of tokens is run here by the bytecode of mainnet's Token program, and the batch has what that left. The ledger began
/// with the accounts `holders` and the keys `registry` too.
fn orders(asks: &[Ask], holders: Vec<(Root, Account)>, registry: &[Root]) -> Orders {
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
    let genesis = StepLedger::genesis(genesis.into_iter().chain(holders).collect(), registry).unwrap();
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

/// Settle the batch by its proof in the room `name`, `shown` being what shows its claims, on L1 where `after_orders` lamports were deposited after what
/// [`fund`] does. The committee's word for each ledger of `others` in place of the one after the batch is refused. Returns that ledger.
fn settles(name: &str, o: &Orders, shown: &[Shown], after_orders: &[(u64, Address)], exits: &[Exit], others: &[Digest]) -> StepLedger {
    // What the step book leaves of this batch, L1 would have to establish.
    let step = o.batch.clone().prove(E80, [1; 32]).unwrap().0;
    assert_eq!(step.claims.len(), shown.len());
    let room = closed::ROOMS.iter().find(|r| r.0 == name).unwrap().1.counts().unwrap();
    let closed = Closed::of(o.batch.clone(), o.names, shown).unwrap();
    let t = Instant::now();
    let (proof, after) = closed.prove_l1(Opening1::of_room(name), &room, [5; 32]).unwrap();
    println!("{} claims proved in {:?}", shown.len(), t.elapsed());
    assert_eq!(proof.statement.outs[1..5], [0; 4]);
    let (programs, words) = (room_programs(name), proof.words().unwrap());

    // A vault that names this key and no other.
    let digest = H.keccak256(&[&[0xFF; 4][..], machine::bytes(&proof.key(&programs).unwrap())].concat());
    let mut l = L1::open_with(&o.genesis.commitment(), settle::name(&H, &o.of.instance(), &digest));
    l.svm.airdrop(&l.payer.pubkey(), 1_000_000_000_000).unwrap();
    l.svm.airdrop(&o.alice.pubkey(), 1_000_000_000).unwrap();
    fund(&mut l, o);
    after_orders.iter().for_each(|(n, to)| l.deposit(*n, *to));
    let deposits: Vec<Crossing> = l.queue().iter().map(|d| d.crossing().unwrap()).collect();
    assert_eq!(deposits.len(), 3 + o.orders.len() + after_orders.len());
    let paid: Vec<Crossing> = exits.iter().map(|e| Crossing::value(root_of(&e.recipient), e.amount)).collect();

    let key = l.seal(&proof, &programs);
    assert_eq!(key.digest, digest);
    let (check, made) = l.upload(&key, &words, 50);
    let (checked, parts) = l.check(&key, check, &words).unwrap();
    // One lamport more in the last entry of the queue, or that entry left out, is not what the proof took in.
    let before = l.svm.get_account(&check).unwrap();
    let mut more = deposits.clone();
    more.last_mut().unwrap().n += 1;
    for other in [&more[..], &deposits[..deposits.len() - 1]] {
        assert_eq!(l.tell(check, other, &paid, &[digest]).unwrap_err(), no(Unchecked::Flows));
        l.svm.set_account(check, before.clone()).unwrap();
    }
    let told = l.tell(check, &deposits, &paid, &[digest]).unwrap();

    // The whole committee signs a header of another ledger; and the batch's own.
    let h = header_of(&l, &o.genesis.commitment(), after.commitment(), exits);
    let all = [0, 1, 2, 3];
    for other in others {
        assert_ne!(*other, h.post_state);
        let theft = Header { post_state: *other, ..h.clone() };
        assert_eq!(error_of(l.settle_with(&theft, &l.certificate(&theft, &all), true, &[check])), DENIED);
    }
    let settled = l.settle_with(&h, &l.certificate(&h, &all), true, &[check]).unwrap().compute_units_consumed;
    assert_eq!(l.vault_u64(l1::V_INBOX), deposits.len() as u64);
    println!(
        "{name}: key {} bytes, book {} bytes, proof {} bytes; check {} units in {} transactions {parts:?}, flows and settlement {} units in {}; no transaction about a claim",
        8 * key.words.len(), 8 * programs.book.len(), 8 * words.len(), checked.units, checked.calls + made.calls, told.units + settled, told.calls + 1
    );
    for (i, e) in exits.iter().enumerate() {
        l.claim(&h, exits, i, e.amount).unwrap();
        assert_eq!(l.svm.get_balance(&Pubkey::new_from_array(e.recipient)), Some(e.amount));
    }
    after
}

#[test]
fn a_batch_of_orders_settles_without_its_claims() {
    let o = orders(&[Ask::Lamports(300_000), Ask::Tokens(400), Ask::Lamports(250_000), Ask::Tokens(600)], vec![], &[]);
    let shown: Vec<Shown> = o.orders.iter().cloned().map(Shown::Order).collect();
    // Another ledger than the one the batch leaves.
    let mut other = o.genesis.clone();
    other.vault = 1;
    let after = settles("closed", &o, &shown, &[], &[], &[other.commitment()]);
    assert!(matches!(after.get(&root_of(&BOB)), Some(Account::Svm { lamports: 550_000, .. })));
    assert!(matches!(after.get(&root_of(&TO)), Some(Account::Svm { token: Some((_, 1_005)), lamports: RENT, .. })));
}

/// A treasury under a key of five, of whom three sign, and under a floor that lists the keys it may have; and an account under a key of one.
const TREASURY: Address = [0x7A; 32];
const ONE: Address = [0x1E; 32];
/// Whom the treasury pays on L1.
const PAYEE: Address = [0x9E; 32];

/// The treasury pays the other account, and a payee on L1; then both have another key, the treasury's one that its floor lists. In the same batch Alice's order runs.
/// All of it settles by one proof, and nothing about a key is carried out on L1.
#[test]
fn a_batch_of_what_keys_say_settles_without_its_claims() {
    let members: Vec<Keys> = (21..26).map(|n| Keys::new([n; 32])).collect();
    let (one, next) = (Keys::new([31; 32]), Keys::new([32; 32]).vk());
    let list = KeyList::new(&[[9; 4], next]).unwrap();
    let vk = key_of_several(3, &members.iter().map(Keys::vk).collect::<Vec<_>>()).unwrap();
    let (treasury, other) = (root_of(&TREASURY), root_of(&ONE));
    let floored = Account::Vk(VkAccount { vk: step::wide(&vk), floor: Some(step::wide(&list.floor())), commitment: step::wide(&[0; 4]), port: Vec::new(), nonce: 0 });
    let mut o = orders(&[Ask::Lamports(300_000)], vec![(treasury, floored), (other, step::account(&one.vk(), &[0; 4]))], &[next]);
    // What the members `who` show of `m`, each signing with the key's number `nonce`.
    let several = |m: &Root, nonce: u64, who: [usize; 3]| Shown::Several {
        threshold: 3,
        members: members.iter().enumerate().map(|(i, k)| (k.vk(), who.contains(&i).then(|| k.sign(nonce, m).unwrap()))).collect(),
    };

    let b = &mut o.batch;
    b.deposit(treasury, 5_000_000).unwrap();
    let exits = [Exit::pay(PAYEE, 2_000_000)];
    let paid = vec![Crossing::value(root_of(&PAYEE), 2_000_000)];
    let salt = [70, 0, 0, 0];
    let tx = tx_of(&salt, &paid, [treasury, other].into_iter());
    let (pays, gets) = (Moves::lamports(-2_300_005), Moves::lamports(300_000));
    let leg = b.leg_digest(&tx, &treasury, &[1, 0, 0, 0], &pays).unwrap();
    let signed = one.sign(0, &b.leg_digest(&tx, &other, &[2, 0, 0, 0], &gets).unwrap()).unwrap();
    let legs = vec![
        StepLeg { key: treasury, commitment: [1, 0, 0, 0], moves: pays, auth: Auth::Claimed },
        StepLeg { key: other, commitment: [2, 0, 0, 0], moves: gets, auth: Auth::Signed(signed) },
    ];
    b.transaction(&Transaction { salt, legs, exits: paid, fee: 5, ..Transaction::default() }).unwrap();
    // The ledger before either key is changed: what the committee would have the treasury be.
    let unchanged = b.ledger().commitment();
    let agreed = consent_of(b, &treasury, &next).unwrap();
    b.upgrade(treasury, next, Auth::Claimed).unwrap();
    let consent = consent_of(b, &other, &next).unwrap();
    b.upgrade(other, next, Auth::Claimed).unwrap();
    assert!(matches!(b.claims(), [Claim::Evidence { .. }, Claim::Leg { .. }, Claim::Consent { .. }, Claim::Floor { .. }, Claim::Consent { .. }]));
    let shown = [
        Shown::Order(o.orders[0].clone()),
        several(&leg, 0, [0, 2, 4]),
        several(&agreed, 1, [1, 2, 3]),
        list.shows(&next).unwrap(),
        Shown::Signed(one.sign(1, &consent).unwrap()),
    ];
    // The room of orders alone has no place for it.
    let closed = Closed::of(o.batch.clone(), o.names, &shown).unwrap();
    assert!(closed.prove_l1(Opening1::of_room("closed"), &closed::ROOMS[0].1.counts().unwrap(), [5; 32]).is_err());

    let after = settles("keyed", &o, &shown, &[(5_000_000, TREASURY)], &exits, &[unchanged, o.genesis.commitment()]);
    let key = |a: &Root| after.get(a).and_then(Account::as_vk).map(|v| (v.vk, v.nonce));
    // Each changed its key at its nonce 1, so its next one-time keys are of another generation.
    let first = dsig_solana_wire::ledger_run::next_first(1).unwrap();
    assert_eq!((key(&treasury), key(&other)), (Some((step::wide(&next), first)), Some((step::wide(&next), first))));
    assert!(matches!(after.get(&root_of(&BOB)), Some(Account::Svm { lamports: 300_000, .. })));
}

/// What one party gives in a step across instances is in an account that three arbiters let go, two of whom decide. The vault takes proofs and no committee's word for a claim: the batch in which the account pays, by what two of
/// them accepted in the second view, settles by its proof.
#[test]
fn an_account_that_a_panel_lets_go_settles_without_its_claims() {
    let [own, payee] = [31, 33].map(|n| Keys::new([n; 32]));
    let trees: Vec<Keys> = (41..44).map(|n| Keys::new([n; 32])).collect();
    let sealers = panel::Sealers { answers: 2, trees: trees.iter().map(Keys::vk).collect() };
    let terms = panel::PanelTerms { root: sealers.root(), step: [8; 4], payee: payee.vk(), payer: own.vk(), lamports: 2_000_000, asset: 0, amount: 0 };
    let (escrow, other) = (root_of(&TREASURY), root_of(&ONE));
    let mut o = orders(&[], vec![(escrow, step::account(&terms.vk(), &panel::OPEN)), (other, step::account(&own.vk(), &[0; 4]))], &[]);
    let b = &mut o.batch;
    b.deposit(other, 5_000_000).unwrap();
    let mut shown = Vec::new();
    let mut before = Vec::new();
    for (nonce, moved, after) in [(0, 2_000_000, panel::OPEN), (1, -2_000_000, panel::DONE)] {
        before.push(b.ledger().commitment());
        let salt = [90 + nonce, 0, 0, 0];
        let tx = tx_of(&salt, &[], [escrow, other].into_iter());
        let (mine, others) = (Moves::lamports(moved), Moves::lamports(-moved));
        let leg = b.leg_digest(&tx, &escrow, &after, &mine).unwrap();
        let action = if nonce == 0 {
            panel::PanelMove::Fund
        } else {
            let seals = [0, 2].map(|i| (i, trees[i as usize].sign(1, &panel::sealed(&terms.step, 1, Outcome::Commit, i)).unwrap())).to_vec();
            panel::PanelMove::Take { certificate: panel::Certificate { sealers: sealers.clone(), view: 1, outcome: Outcome::Commit, seals }, signature: payee.sign(0, &leg).unwrap() }
        };
        shown.push(Shown::from(&panel::PanelLeg { terms, action }));
        let signed = own.sign(nonce, &b.leg_digest(&tx, &other, &[2, 0, 0, 0], &others).unwrap()).unwrap();
        let legs = vec![
            StepLeg { key: escrow, commitment: after, moves: mine, auth: Auth::Claimed },
            StepLeg { key: other, commitment: [2, 0, 0, 0], moves: others, auth: Auth::Signed(signed) },
        ];
        b.transaction(&Transaction { salt, legs, ..Transaction::default() }).unwrap();
    }
    // The ledger in which the account has not paid is not the one that the proof is of.
    let after = settles("panel", &o, &shown, &[(5_000_000, ONE)], &[], &[before[1], o.genesis.commitment()]);
    assert!(matches!(after.get(&escrow), Some(Account::Vk(v)) if v.commitment == step::wide(&panel::DONE) && net(&v.port, 0) == 0));
}

/// The step book's own proof of the batch, under a vault that takes it, does not settle by itself: what a closed proof is for.
#[test]
fn the_steps_proof_of_orders_waits_for_its_claims() {
    let o = orders(&[Ask::Tokens(400)], vec![], &[]);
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
