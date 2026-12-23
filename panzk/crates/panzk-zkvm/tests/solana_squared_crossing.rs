// SPDX-License-Identifier: AGPL-3.0-or-later
//! A program's account that came down from Solana, on the instance: the program that was deployed there runs on it here, by the same bytes, and
//! gives it back (Lean `PanZk.Zkvm.AccountHomes`). The program is `crossing-counter-sbf`.

use std::collections::BTreeMap;

use dsig_binfield::BinZkProfile;
use dsig_solana_wire::crossing::{AWAY_LEN, BELOW, SIGNER_SEED, marked, sealed, strict_elf};
use dsig_solana_wire::ledger_run::{ACCOUNT, Crossing, EMPTY_DATA, carried};
use ed25519_dalek::{Signer as _, SigningKey};

use panzk_zkvm::solana_squared::evidence::{
    Address, Aside, BRIDGE_PROGRAM, Chain, Instruction, Marks, Proof, SolanaProof, StepChain, StepProof, VkDesc, World, deposit_data, down_data, message, message_accounts, release_data, step_account_of, up_data,
};
use panzk_zkvm::solana_squared::step::claims::{Claim, ClaimBundle, EvItem, discharge, solana_run, solana_transaction, vk_of};
use panzk_zkvm::solana_squared::step::{self, Auth, Batch, BatchZk, Ledger, Moves, Root, StepLeg, Transaction, l1_claims, wide};
use panzk_zkvm::solana_squared::{Account, solana_key};
use panzk_zkvm::sbpf_zk_exec::SbpfVersion;
use panzk_zkvm::sbpf_zk_exec::cpi::{Program, Programs, Reserved, derive_address};
use panzk_zkvm::solana_slot::account_proof::AccountInfoSnapshot;

const COUNTER_PROGRAM: Address = [0xC0; 32];
const COUNTER: Address = [0xC1; 32];
const SYSTEM: Address = [0; 32];
const MARK: u64 = 7;

fn program() -> Program {
    let elf = include_bytes!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../../dsig-v2/crates/crossing-counter-sbf/artifacts/crossing_counter.so"));
    let (code, ro, entry) = strict_elf(elf).expect("an ELF of the third version");
    let code = code.chunks(8).map(|w| u64::from_le_bytes(w.try_into().unwrap())).collect();
    Program::new(SbpfVersion::V3, code, entry as usize, ro.to_vec())
}

fn signing_address() -> (Address, u8) {
    (0..=255).rev().find_map(|b| Some((derive_address(&[SIGNER_SEED.to_vec(), vec![b]], &COUNTER_PROGRAM)?, b))).unwrap()
}

fn counter(holder: &Address, n: u64) -> AccountInfoSnapshot {
    let data = [&holder[..], &n.to_le_bytes()].concat();
    AccountInfoSnapshot { pubkey: COUNTER, lamports: 5_000_000, owner: COUNTER_PROGRAM, executable: false, data }
}

fn chain() -> Chain {
    let programs = Programs { deployed: vec![(COUNTER_PROGRAM, program())], token: [6; 32], reserved: Reserved::runtime() };
    Chain { id: solana_key(&[0x11; 32]), assets: BTreeMap::new(), bridged: Default::default(), programs, profile: BinZkProfile::Everyday80 }
}

fn count(n: u8, holder: Address) -> Instruction {
    Instruction { program: COUNTER_PROGRAM, accounts: vec![(COUNTER, false, true), (holder, true, false)], data: vec![n] }
}

/// The program's own instruction for the crossing. What only Solana's bridge asks for is the System program's address here.
fn leave(holder: Address, to: Address) -> Instruction {
    let (signs, bump) = signing_address();
    let mut accounts = vec![(COUNTER, false, true), (signs, false, false), (holder, true, true), (SYSTEM, false, false), (to, false, false)];
    accounts.extend([(SYSTEM, false, false); 3].into_iter().chain([(BRIDGE_PROGRAM, false, false), (holder, true, true)]));
    Instruction { program: COUNTER_PROGRAM, accounts, data: [&b"SSQcross"[..], &[0, bump]].concat() }
}

/// The bridge's instruction by which the counter goes home as `holder`'s at `n`.
fn release(holder: &Address, n: u64) -> Instruction {
    let x = marked(MARK, &COUNTER_PROGRAM, &counter(holder, n).data);
    Instruction { program: BRIDGE_PROGRAM, accounts: vec![(COUNTER, false, true)], data: release_data(5_000_000, &x) }
}

/// What a message did: the transaction, and the counter after, with its number if it has one still.
struct Did {
    transaction: Transaction,
    counter: AccountInfoSnapshot,
    record: Account,
}

/// Run `instructions` in the ledger, by the proof off chain and by the L1 program's own run of them, which must find the same claim.
fn run(by: &SigningKey, at: &AccountInfoSnapshot, instructions: &[Instruction]) -> Result<Did, String> {
    let (chain, holder) = (chain(), by.verifying_key().to_bytes());
    let mut world = World::default();
    let of = StepChain { id: chain.id, profile: chain.profile, solana: Some(world.add(chain.clone())), floors: None };
    let m = message(&chain, 0, &holder, instructions);
    let wallet = AccountInfoSnapshot { pubkey: holder, lamports: 1_000_000, owner: SYSTEM, executable: false, data: Vec::new() };
    let named = message_accounts(&m)?;
    let before: Vec<_> = [wallet, at.clone()].into_iter().filter(|a| named.contains(&a.pubkey)).collect();
    let marks = Marks::from([(COUNTER, MARK)]);
    let (transaction, proof, after) = solana_transaction(&chain, m.clone(), vec![by.sign(&m).to_bytes()], before.clone(), &marks.clone().into(), Vec::new(), [3; 32])?;
    let old = |k: &Root| before.iter().find(|a| step::short(&solana_key(&a.pubkey)) == *k).map(|a| step_account_of(a, &marks).unwrap());
    let writes = transaction.writes.iter().map(|(key, new)| EvItem::Write { key: *key, old: old(key), new: new.clone() });
    let items = writes.chain(transaction.exits.iter().map(|x| EvItem::Exit(*x))).collect();
    let claims = [Claim::Evidence { tx: transaction.digest(), slot: 4, fee: transaction.fee, items }];
    let proofs = [proof];
    discharge(&world, &of, &claims, &ClaimBundle { proofs: proofs.to_vec(), pq: None })?;
    // Evidence without a proof, for who runs the message itself: the same transaction, and as much is refused.
    let (again, ran, _) = solana_run(&chain, m.clone(), vec![by.sign(&m).to_bytes()], before.clone(), &marks.clone().into(), Vec::new())?;
    assert_eq!((again.digest(), &again.writes, again.fee), (transaction.digest(), &transaction.writes, transaction.fee));
    let shown = |p: Proof| discharge(&world, &of, &claims, &ClaimBundle { proofs: vec![p], pq: None });
    shown(ran.clone())?;
    let Proof::Solana(p) = ran else { panic!("a transaction's evidence") };
    let changes: [fn(&mut SolanaProof); 4] =
        [|p| p.signatures[0][3] ^= 1, |p| p.before[1].lamports += 1, |p| p.before[0].lamports += 1, |p| p.aside.marks.clear()];
    for change in changes {
        let mut other = p.clone();
        change(&mut other);
        assert!(shown(Proof::Solana(other)).is_err());
    }
    let script = l1_claims::script(&world, &of, &claims, &proofs, &Default::default())?;
    assert_eq!(l1_claims::rehearse(&world, &of, &script, &Default::default()), Ok(l1_claims::digest(&of, &claims).unwrap()), "L1 finds another claim");
    let record = transaction.writes.iter().find(|w| w.0 == step::short(&solana_key(&COUNTER))).unwrap().1.clone();
    Ok(Did { transaction, counter: after.into_iter().find(|a| a.pubkey == COUNTER).unwrap(), record })
}

fn holder(n: u8) -> (SigningKey, Address) {
    let k = SigningKey::from_bytes(&[n; 32]);
    let a = k.verifying_key().to_bytes();
    (k, a)
}

fn of(x: Root) -> Account {
    Account::Svm { lamports: 5_000_000, token: None, data: wide(&x) }
}

#[test]
fn the_deployed_program_counts_on_an_account_that_came_down() {
    let (alice, hers) = holder(1);
    let did = run(&alice, &counter(&hers, 40), &[count(2, hers)]).unwrap();
    assert_eq!(did.counter, counter(&hers, 42));
    // The ledger's record has the number the account came down under.
    assert_eq!(did.record, of(marked(MARK, &COUNTER_PROGRAM, &did.counter.data)));
    assert_ne!(did.record, step_account_of(&did.counter, &Marks::new()).unwrap());
    // Another's counter does not count for her.
    let (bob, his) = holder(2);
    assert!(run(&bob, &counter(&hers, 40), &[count(2, his)]).is_err());
}

#[test]
fn it_gives_the_account_to_the_bridge_and_can_no_longer_count() {
    let (alice, hers) = holder(1);
    let did = run(&alice, &counter(&hers, 40), &[count(2, hers), leave(hers, BRIDGE_PROGRAM)]).unwrap();
    let data = counter(&hers, 42).data;
    assert_eq!((did.counter.owner, did.counter.lamports, did.transaction.exits.len()), (BRIDGE_PROGRAM, 5_000_000, 0));
    assert_eq!(did.record, of(sealed(MARK, &BRIDGE_PROGRAM, &COUNTER_PROGRAM, &data)));
    assert!(run(&alice, &did.counter, &[count(1, hers)]).is_err(), "it is not the program's any more");
    // Only its holder sends it away.
    let (bob, his) = holder(2);
    assert!(run(&bob, &counter(&hers, 40), &[leave(his, BRIDGE_PROGRAM)]).is_err());

    // Anybody sees it home: with its lamports, as it was when it was given up, and the place is free again.
    let home = run(&bob, &did.counter, &[release(&hers, 42)]).unwrap();
    let x = Crossing { to: step::short(&solana_key(&COUNTER)), n: 5_000_000, kind: ACCOUNT, data: marked(MARK, &COUNTER_PROGRAM, &data) };
    assert_eq!(home.transaction.exits, [x]);
    assert_eq!(home.record, Account::Svm { lamports: 0, token: None, data: wide(&EMPTY_DATA) });
    // Not as something else, and not while it is still its program's.
    assert!(run(&bob, &did.counter, &[release(&hers, 43)]).is_err());
    assert!(run(&bob, &counter(&hers, 42), &[release(&hers, 42)]).is_err());
    // All of it can be one message.
    let all = run(&alice, &counter(&hers, 40), &[count(2, hers), leave(hers, BRIDGE_PROGRAM), release(&hers, 42)]).unwrap();
    assert_eq!((all.transaction.exits, all.record), (home.transaction.exits, home.record));
}

/// Two instances, one settled on the other, with the counter's program on both.
struct Nested {
    world: World,
    above: StepChain,
    chain: Chain,
    below: StepChain,
    inner: Chain,
}

const INNER: Address = [0xCC; 32];

fn nested() -> Nested {
    let mut world = World::default();
    let chain = chain();
    let inner = Chain { id: solana_key(&INNER), ..chain.clone() };
    let above = StepChain { id: chain.id, profile: chain.profile, solana: Some(world.add(chain.clone())), floors: None };
    let below = StepChain { id: inner.id, profile: chain.profile, solana: Some(world.add(inner.clone())), floors: None };
    world.add_step(below);
    Nested { world, above, chain, below, inner }
}

fn at(k: &Address) -> Root {
    step::short(&solana_key(k))
}

/// What the parent runs, with the leg of the instance below in it: the lamports it moves, and its state after.
struct Parent<'a> {
    n: &'a Nested,
    b: Batch,
    proofs: Vec<Proof>,
    images: BTreeMap<Address, AccountInfoSnapshot>,
    marks: Marks,
}

impl Parent<'_> {
    fn try_send(&mut self, by: &SigningKey, ixs: &[Instruction], brought: &[(Address, Vec<u8>)], leg: Option<(BatchZk, ClaimBundle, i64)>) -> Result<(), String> {
        let m = message(&self.n.chain, self.proofs.len() as u64, &by.verifying_key().to_bytes(), ixs);
        let (key, mut legs, mut shown) = (at(&INNER), vec![], vec![]);
        if let Some((batch, claims, lamports)) = leg {
            legs.push(StepLeg { key, commitment: batch.post, moves: Moves::lamports(lamports), auth: Auth::Claimed });
            shown.push(Proof::Step(Box::new(StepProof { chain: self.n.below.digest(), message: m.clone(), called: vec![key], batch, claims })));
        }
        let before = message_accounts(&m)?.iter().filter_map(|k| self.images.get(k).cloned()).collect();
        let aside = Aside { marks: self.marks.clone(), brought: brought.iter().cloned().collect() };
        let (t, p, after) = solana_transaction(&self.n.chain, m.clone(), vec![by.sign(&m).to_bytes()], before, &aside, legs, [3; 32])?;
        self.b.transaction(&t).map_err(|e| format!("{e:?}"))?;
        self.proofs.extend(shown.into_iter().chain([p]));
        self.images.extend(after.into_iter().map(|a| (a.pubkey, a)));
        Ok(())
    }
}

/// A batch of the instance below: the counter there is `was`, or arrives as `comes`; `ixs` run on it; the batch proved, and what shows its claims.
fn inner_batch(n: &Nested, l: &mut Ledger, by: &SigningKey, comes: Option<&AccountInfoSnapshot>, was: AccountInfoSnapshot, ixs: &[Instruction]) -> (BatchZk, ClaimBundle, AccountInfoSnapshot) {
    let holder = by.verifying_key().to_bytes();
    let mut b = Batch::new(n.below.instance(), l);
    if let Some(a) = comes {
        b.deposit_back(at(&holder), 100_000, at(&holder)).unwrap();
        b.arrive(at(&COUNTER), a.lamports, at(&COUNTER), marked(MARK, &a.owner, &a.data)).unwrap();
    }
    let purse = match b.ledger().get(&at(&holder)) {
        Some(Account::Svm { lamports, .. }) => *lamports,
        _ => panic!("a purse"),
    };
    let wallet = AccountInfoSnapshot { pubkey: holder, lamports: purse, owner: SYSTEM, executable: false, data: Vec::new() };
    let m = message(&n.inner, purse, &holder, ixs);
    let (t, p, after) = solana_transaction(&n.inner, m.clone(), vec![by.sign(&m).to_bytes()], vec![wallet, was], &Marks::from([(COUNTER, MARK)]).into(), vec![], [5; 32]).unwrap();
    b.transaction(&t).unwrap();
    let (z, after_l) = b.prove(n.chain.profile, [6; 32]).unwrap();
    *l = after_l;
    (z, ClaimBundle { proofs: vec![p], pq: None }, after.into_iter().find(|a| a.pubkey == COUNTER).unwrap())
}

fn into_inner(src: Address, amount: u64, to: Address) -> Instruction {
    Instruction { program: BRIDGE_PROGRAM, accounts: vec![(src, true, true), (INNER, false, true)], data: deposit_data(amount, &solana_key(&to)) }
}

/// The bridge's instructions for the counter and the instance below.
fn between(data: Vec<u8>) -> Instruction {
    Instruction { program: BRIDGE_PROGRAM, accounts: vec![(COUNTER, false, true), (INNER, false, true)], data }
}

/// An account that came down from Solana goes on into an instance of the instance, is counted there by the same bytes, comes back up, is counted again, and
/// goes home: every step in one proof each of the two ledgers and one of each claim. While it is below, its place above is nobody's.
#[test]
fn an_account_goes_two_levels_down_and_comes_home() {
    let (alice, hers) = holder(1);
    let n = nested();
    let mark = |c: u64| marked(MARK, &COUNTER_PROGRAM, &counter(&hers, c).data);
    let mut inner = Ledger::genesis(vec![], &[]).unwrap();
    let vk = vk_of(&VkDesc::Step(n.below.digest()));
    let genesis = Ledger::genesis(vec![(at(&INNER), step::account(&vk, &inner.root()))], &[vk]).unwrap();
    let mut b = Batch::new(n.above.instance(), &genesis);
    b.deposit(at(&hers), 1_000_000).unwrap();
    b.arrive(at(&COUNTER), 5_000_000, [9; 4], mark(40)).unwrap();
    let wallet = AccountInfoSnapshot { pubkey: hers, lamports: 1_000_000, owner: SYSTEM, executable: false, data: Vec::new() };
    let images = [wallet, counter(&hers, 40)].map(|a| (a.pubkey, a)).into();
    let mut p = Parent { n: &n, b, proofs: vec![], images, marks: Marks::from([(COUNTER, MARK)]) };

    // Counted to 42, given up for the instance below, and there, where it is counted to 45 in the same transaction.
    let (z, shown, there) = inner_batch(&n, &mut inner, &alice, Some(&counter(&hers, 42)), counter(&hers, 42), &[count(3, hers)]);
    assert_eq!(there, counter(&hers, 45));
    let down = between(down_data(5_000_000, &mark(42)));
    let asked = [count(2, hers), leave(hers, INNER), into_inner(hers, 100_000, hers), down.clone()];
    let left = Some((z, shown, 5_100_000));
    // Not as something else, and not without the instance that takes it.
    let other = [asked[0].clone(), asked[1].clone(), asked[2].clone(), between(down_data(5_000_000, &mark(43)))];
    assert!(p.try_send(&alice, &other, &[], left.clone()).is_err());
    assert!(p.try_send(&alice, &[count(2, hers), leave(hers, INNER), down.clone()], &[], None).is_err());
    p.try_send(&alice, &asked, &[], left).unwrap();

    // Its place above holds nothing, runs nothing, goes nowhere, and does not go down again though somebody pays into it.
    let shell = p.images[&COUNTER].clone();
    assert_eq!((shell.owner, shell.lamports, shell.data.len()), (BELOW, 0, AWAY_LEN));
    assert!(p.try_send(&alice, &[count(1, hers)], &[], None).is_err(), "it is not here");
    assert!(p.try_send(&alice, &[release(&hers, 42)], &[], None).is_err(), "nor can it go home from here");

    // Below it is counted to 50 and given up; it comes back as that and as nothing else, is counted to 51 and goes home.
    let (z, shown, gone) = inner_batch(&n, &mut inner, &alice, None, there, &[count(5, hers), leave(hers, BRIDGE_PROGRAM), release(&hers, 50)]);
    assert_eq!(gone.lamports, 0);
    let up = |c: u64| between(up_data(5_000_000, &mark(c)));
    let back = |c: u64| [(COUNTER, counter(&hers, c).data)];
    let settles = Some((z, shown, -5_000_000));
    assert!(p.try_send(&alice, &[down], &[], settles.clone()).is_err(), "it is down already");
    assert!(p.try_send(&alice, &[up(50)], &[], settles.clone()).is_err(), "without its data");
    assert!(p.try_send(&alice, &[up(50)], &back(42), settles.clone()).is_err(), "with other data");
    p.try_send(&alice, &[up(50), count(1, hers), leave(hers, BRIDGE_PROGRAM), release(&hers, 51)], &back(50), settles).unwrap();

    // One proof of the instance's batch, and one of each claim, the two batches below among them.
    let (claims, exits) = (p.b.claims().to_vec(), p.b.exits().to_vec());
    let home = Crossing { to: at(&COUNTER), n: 5_000_000, kind: ACCOUNT, data: mark(51) };
    assert_eq!(exits, [home]);
    let bundle = |proofs: &[Proof]| ClaimBundle { proofs: proofs.to_vec(), pq: None };
    discharge(&n.world, &n.above, &claims, &bundle(&p.proofs)).unwrap();
    // The exit below is not what the parent's message says it is: a parent that brings the account back as it was finds no proof of it.
    let mut lies = p.proofs.clone();
    let Some(Proof::Step(s)) = lies.iter_mut().rev().find(|p| matches!(p, Proof::Step(_))) else { panic!("a batch below") };
    s.message = message(&n.chain, 9, &hers, &[up(42)]);
    assert!(discharge(&n.world, &n.above, &claims, &bundle(&lies)).is_err());
    let (deposits, before) = ([Crossing { data: carried(&at(&hers), &[0; 4]), ..Crossing::value(at(&hers), 1_000_000) }, Crossing { to: at(&COUNTER), n: 5_000_000, kind: ACCOUNT, data: carried(&[9; 4], &mark(40)) }], genesis.root());
    let (z, _) = p.b.prove(n.chain.profile, [7; 32]).unwrap();
    step::verify_batch_zk(&n.above.instance(), &before, &deposits, &exits, n.chain.profile, &z).unwrap();
}
