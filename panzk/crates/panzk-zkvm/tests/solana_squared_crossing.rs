// SPDX-License-Identifier: AGPL-3.0-or-later
//! A program's account that came down from Solana, on the instance: the program that was deployed there runs on it here, by the same bytes, and
//! gives it back (Lean `PanZk.Zkvm.AccountHomes`). The program is `crossing-counter-sbf`.

use std::collections::BTreeMap;

use dsig_binfield::BinZkProfile;
use dsig_solana_wire::claim_run::TOKEN;
use dsig_solana_wire::crossing::{AWAY_LEN, BELOW, SEND_TOKEN, SIGNER_SEED, TOKEN_LEN, marked, sealed, strict_elf};
use dsig_solana_wire::ledger_run::{ACCOUNT, Crossing, EMPTY_DATA, carried};
use ed25519_dalek::{Signer as _, SigningKey};

use panzk_zkvm::solana_squared::evidence::{
    Address, Aside, BRIDGE_PROGRAM, Chain, Instruction, Marks, Proof, SolanaProof, StepChain, StepProof, VkDesc, World, deposit_data, down_data, message, message_accounts, release_data, step_account_of, up_data,
};
use panzk_zkvm::solana_squared::step::claims::{Claim, ClaimBundle, EvItem, discharge, solana_run, solana_transaction, vk_of};
use panzk_zkvm::solana_squared::step::{self, Auth, Batch, BatchZk, Ledger, Moves, Root, StepLeg, Transaction, l1_claims, wide};
use panzk_zkvm::solana_squared::{Account, solana_key};
use panzk_zkvm::sbpf_zk_exec::{self, SbpfVersion};
use panzk_zkvm::sbpf_zk_exec::cpi::{self, Program, Programs, RENT, Reserved, derive_address};
use panzk_zkvm::solana_slot::account_proof::AccountInfoSnapshot;

#[path = "solana_squared_l1/elf.rs"]
mod elf;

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

/// The token program of mainnet.
fn token_program() -> Program {
    static LOADED: std::sync::OnceLock<Program> = std::sync::OnceLock::new();
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../../solana-lift/programs/spl_token.so");
    LOADED.get_or_init(|| elf::load_elf(std::path::Path::new(path))).clone()
}

fn signing_address() -> (Address, u8) {
    (0..=255).rev().find_map(|b| Some((derive_address(&[SIGNER_SEED.to_vec(), vec![b]], &COUNTER_PROGRAM)?, b))).unwrap()
}

fn counter(holder: &Address, n: u64) -> AccountInfoSnapshot {
    let data = [&holder[..], &n.to_le_bytes()].concat();
    AccountInfoSnapshot { pubkey: COUNTER, lamports: 5_000_000, owner: COUNTER_PROGRAM, executable: false, data }
}

fn chain() -> Chain {
    let programs = Programs { deployed: vec![(COUNTER_PROGRAM, program()), (TOKEN, token_program())], token: [6; 32], reserved: Reserved::runtime(), rent: RENT };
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

/// Run `instructions` in the ledger, by the proof off chain and by the L1 program's own run of them, which must find the same claim. `at` came down.
fn run(by: &SigningKey, at: &AccountInfoSnapshot, instructions: &[Instruction]) -> Result<Did, String> {
    run_at(by, at, Marks::from([(at.pubkey, MARK)]), instructions)
}

fn run_at(by: &SigningKey, at: &AccountInfoSnapshot, marks: Marks, instructions: &[Instruction]) -> Result<Did, String> {
    let (transaction, after) = run_on(by, std::slice::from_ref(at), marks, instructions)?;
    let record = transaction.writes.iter().find(|w| w.0 == step::short(&solana_key(&at.pubkey))).unwrap().1.clone();
    Ok(Did { transaction, counter: after.into_iter().find(|a| a.pubkey == at.pubkey).unwrap(), record })
}

/// The same with several accounts: the transaction, and the accounts after.
fn run_on(by: &SigningKey, accounts: &[AccountInfoSnapshot], marks: Marks, instructions: &[Instruction]) -> Result<(Transaction, Vec<AccountInfoSnapshot>), String> {
    let (chain, holder) = (chain(), by.verifying_key().to_bytes());
    let mut world = World::default();
    let of = StepChain { id: chain.id, profile: chain.profile, solana: Some(world.add(chain.clone())), floors: None };
    let m = message(&chain, 0, &holder, instructions);
    let wallet = AccountInfoSnapshot { pubkey: holder, lamports: 1_000_000, owner: SYSTEM, executable: false, data: Vec::new() };
    let named = message_accounts(&m)?;
    let before: Vec<_> = std::iter::once(&wallet).chain(accounts).cloned().filter(|a| named.contains(&a.pubkey) && (a.lamports != 0 || marks.contains_key(&a.pubkey))).collect();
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
    // Without numbers there are none to leave out.
    for change in &changes[..if marks.is_empty() { 3 } else { 4 }] {
        let mut other = p.clone();
        change(&mut other);
        assert!(shown(Proof::Solana(other)).is_err());
    }
    let script = l1_claims::script(&world, &of, &claims, &proofs, &Default::default())?;
    assert_eq!(l1_claims::rehearse(&world, &of, &script, &Default::default()), Ok(l1_claims::digest(&of, &claims).unwrap()), "L1 finds another claim");
    Ok((transaction, after))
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
    let above = StepChain { id: chain.id, profile: chain.profile, solana: Some(world.add(chain.clone())), floors: None };
    let inner = Chain { id: above.child_id(&solana_key(&INNER)), ..chain.clone() };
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
    fn try_send(&mut self, by: &SigningKey, ixs: &[Instruction], brought: &[(Address, (Address, Vec<u8>))], leg: Option<(BatchZk, ClaimBundle, i64)>) -> Result<(), String> {
        let m = message(&self.n.chain, self.proofs.len() as u64, &by.verifying_key().to_bytes(), ixs);
        let (key, mut legs, mut shown) = (at(&INNER), vec![], vec![]);
        if let Some((batch, claims, lamports)) = leg {
            legs.push(StepLeg { key, commitment: batch.post, moves: Moves::lamports(lamports), auth: Auth::Claimed });
            shown.push(Proof::Step(Box::new(StepProof { chain: self.n.below.code(&self.n.world).unwrap(), message: m.clone(), called: vec![key], batch, claims, l1_proof: None })));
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

/// A batch of the instance below: the counter there is `was`, or arrives as `comes`, with lamports for alice; `ixs` run on it; the batch proved, and what shows its claims.
fn inner_batch(n: &Nested, l: &mut Ledger, by: &SigningKey, comes: Option<(&AccountInfoSnapshot, u64)>, was: AccountInfoSnapshot, ixs: &[Instruction]) -> (BatchZk, ClaimBundle, AccountInfoSnapshot) {
    let holder = by.verifying_key().to_bytes();
    let mut b = Batch::new(n.below.instance(), l);
    let k = was.pubkey;
    if let Some((a, purse)) = comes {
        b.deposit_back(at(&holder), purse, at(&holder)).unwrap();
        b.arrive(at(&k), a.lamports, at(&k), marked(MARK, &a.owner, &a.data)).unwrap();
    }
    let purse = match b.ledger().get(&at(&holder)) {
        Some(Account::Svm { lamports, .. }) => *lamports,
        _ => panic!("a purse"),
    };
    let wallet = AccountInfoSnapshot { pubkey: holder, lamports: purse, owner: SYSTEM, executable: false, data: Vec::new() };
    let m = message(&n.inner, purse, &holder, ixs);
    let (t, p, after) = solana_transaction(&n.inner, m.clone(), vec![by.sign(&m).to_bytes()], vec![wallet, was], &Marks::from([(k, MARK)]).into(), vec![], [5; 32]).unwrap();
    b.transaction(&t).unwrap();
    let (z, after_l) = b.prove(n.chain.profile, [6; 32]).unwrap();
    *l = after_l;
    (z, ClaimBundle { proofs: vec![p], pq: None }, after.into_iter().find(|a| a.pubkey == k).unwrap())
}

fn into_inner(src: Address, amount: u64, to: Address) -> Instruction {
    Instruction { program: BRIDGE_PROGRAM, accounts: vec![(src, true, true), (INNER, false, true)], data: deposit_data(amount, &solana_key(&to)) }
}

/// The bridge's instructions for the counter and the instance below.
fn between(data: Vec<u8>) -> Instruction {
    between_of(COUNTER, data)
}

fn between_of(k: Address, data: Vec<u8>) -> Instruction {
    Instruction { program: BRIDGE_PROGRAM, accounts: vec![(k, false, true), (INNER, false, true)], data }
}

/// An account that came down from Solana goes on into an instance of the instance, is counted there by the same bytes, comes back up, is counted again, and
/// goes home: every step in one proof each of the two ledgers and one of each claim. While it is below, its place above is nobody's.
#[test]
fn an_account_goes_two_levels_down_and_comes_home() {
    let (alice, hers) = holder(1);
    let n = nested();
    let mark = |c: u64| marked(MARK, &COUNTER_PROGRAM, &counter(&hers, c).data);
    let mut inner = Ledger::genesis(vec![], &[]).unwrap();
    let vk = vk_of(&VkDesc::Step(n.below.code(&n.world).unwrap()));
    let genesis = Ledger::genesis(vec![(at(&INNER), step::account(&vk, &inner.root()))], &[vk]).unwrap();
    let mut b = Batch::new(n.above.instance(), &genesis);
    b.deposit(at(&hers), 1_000_000).unwrap();
    b.arrive(at(&COUNTER), 5_000_000, [9; 4], mark(40)).unwrap();
    let wallet = AccountInfoSnapshot { pubkey: hers, lamports: 1_000_000, owner: SYSTEM, executable: false, data: Vec::new() };
    let images = [wallet, counter(&hers, 40)].map(|a| (a.pubkey, a)).into();
    let mut p = Parent { n: &n, b, proofs: vec![], images, marks: Marks::from([(COUNTER, MARK)]) };

    // Counted to 42, given up for the instance below, and there, where it is counted to 45 in the same transaction.
    let (z, shown, there) = inner_batch(&n, &mut inner, &alice, Some((&counter(&hers, 42), 100_000)), counter(&hers, 42), &[count(3, hers)]);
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
    let back = |c: u64| [(COUNTER, (COUNTER_PROGRAM, counter(&hers, c).data))];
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

// --- Accounts made on the instance ---

/// Where the program has the counter of `holder`.
fn place(holder: &Address) -> (Address, u8) {
    (0..=255).rev().find_map(|b| Some((derive_address(&[b"counter".to_vec(), holder.to_vec(), vec![b]], &COUNTER_PROGRAM)?, b))).unwrap()
}

fn nothing(k: Address, lamports: u64) -> AccountInfoSnapshot {
    AccountInfoSnapshot { pubkey: k, lamports, owner: SYSTEM, executable: false, data: Vec::new() }
}

/// The program makes its counter, `how` it does on Solana.
fn make(holder: Address, how: u8) -> Instruction {
    let (k, bump) = place(&holder);
    Instruction { program: COUNTER_PROGRAM, accounts: vec![(k, false, true), (holder, true, true), (SYSTEM, false, false)], data: vec![how, bump] }
}

fn counts(holder: Address, data: &[u8]) -> Instruction {
    Instruction { program: COUNTER_PROGRAM, accounts: vec![(place(&holder).0, false, true), (holder, true, true)], data: data.to_vec() }
}

/// The program sends its empty address home.
fn send_empty(holder: Address) -> Instruction {
    let (k, bump) = place(&holder);
    let none = (SYSTEM, false, false);
    let accounts = vec![(k, false, true), (holder, true, true), none, (BRIDGE_PROGRAM, false, false), none, none, (BRIDGE_PROGRAM, false, false), (holder, true, true)];
    Instruction { program: COUNTER_PROGRAM, accounts, data: [&b"SSQcross\x02"[..], &[bump]].concat() }
}

fn home(k: Address, amount: u64, owner: &Address, data: &[u8]) -> Instruction {
    Instruction { program: BRIDGE_PROGRAM, accounts: vec![(k, false, true)], data: release_data(amount, &marked(MARK, owner, data)) }
}

/// What a counter has to have on Solana.
fn rent() -> u64 {
    (128 + 40) * u64::from_le_bytes(RENT[..8].try_into().unwrap())
}

#[test]
fn a_program_makes_its_account_at_an_address_that_came_down() {
    let (alice, hers) = holder(1);
    let (k, _) = place(&hers);
    // In either way that programs do it, with the lamport it came down with and with more than it needs.
    for (how, held) in [(0, 1), (1, 1), (1, 900_000)] {
        let did = run(&alice, &nothing(k, held), &[make(hers, how), counts(hers, &[7])]).unwrap();
        assert_eq!((did.counter.owner, did.counter.lamports, &did.counter.data), (COUNTER_PROGRAM, held.max(rent()), &counter(&hers, 7).data));
        assert_eq!(did.record, Account::Svm { lamports: held.max(rent()), token: None, data: wide(&marked(MARK, &COUNTER_PROGRAM, &did.counter.data)) });
        // It is made once.
        assert!(run(&alice, &did.counter, &[make(hers, how)]).is_err());
    }
    // At an address that did not come down none is, by the same instruction, whether somebody paid into it or not.
    for (how, held) in [(0, 0), (1, 0), (0, 1), (1, 1)] {
        assert!(run_at(&alice, &nothing(k, held), Marks::new(), &[make(hers, how)]).is_err(), "{how} with {held}");
    }
    // Nor at another's.
    let (bob, his) = holder(2);
    let theirs = Instruction { accounts: vec![(k, false, true), (his, true, true), (SYSTEM, false, false)], ..make(hers, 0) };
    assert!(run(&bob, &nothing(k, 1), &[theirs]).is_err());
}

#[test]
fn an_account_closed_below_is_an_empty_address_that_goes_home() {
    let (alice, hers) = holder(1);
    let (k, _) = place(&hers);
    let nine = AccountInfoSnapshot { pubkey: k, ..counter(&hers, 9) };
    let did = run(&alice, &nine, &[counts(hers, &[])]).unwrap();
    assert_eq!(did.counter, nothing(k, 0));
    let none = |lamports: u64, x: Root| Account::Svm { lamports, token: None, data: wide(&x) };
    assert_eq!(did.record, none(0, marked(MARK, &SYSTEM, &[])), "it is still the address that came down");
    // The program makes one there again, which counts from nothing.
    let again = run(&alice, &did.counter, &[make(hers, 1), counts(hers, &[1])]).unwrap();
    assert_eq!(again.counter.data, counter(&hers, 1).data);
    // Or it sends the address home, for its holder alone.
    let (bob, his) = holder(2);
    assert!(run(&bob, &did.counter, &[Instruction { accounts: send_empty(hers).accounts.into_iter().map(|a| if a.0 == hers { (his, a.1, a.2) } else { a }).collect(), ..send_empty(hers) }]).is_err());
    let gone = run(&alice, &did.counter, &[send_empty(hers)]).unwrap();
    assert_eq!(gone.record, none(1, sealed(MARK, &BRIDGE_PROGRAM, &SYSTEM, &[])));
    let x = Crossing { to: at(&k), n: 1, kind: ACCOUNT, data: marked(MARK, &SYSTEM, &[]) };
    let left = run(&bob, &gone.counter, &[home(k, 1, &SYSTEM, &[])]).unwrap();
    assert_eq!((left.transaction.exits, left.record), (vec![x], none(0, EMPTY_DATA)));
    // A counter that is there does not leave as nothing, and an address that did not come down does not leave.
    assert!(run(&alice, &nine, &[send_empty(hers)]).is_err());
    assert!(run_at(&alice, &nothing(k, 5), Marks::new(), &[send_empty(hers)]).is_err());
    // All of it in one message: made, counted, closed, made again, and home as it is then.
    let (signs, bump) = signing_address();
    let mut leaves = leave(hers, BRIDGE_PROGRAM);
    (leaves.accounts[0].0, leaves.accounts[1].0) = (k, signs);
    assert_eq!(leaves.data.last(), Some(&bump));
    let data = counter(&hers, 3).data;
    let all = [make(hers, 0), counts(hers, &[8]), counts(hers, &[]), make(hers, 1), counts(hers, &[3]), leaves, home(k, rent(), &COUNTER_PROGRAM, &data)];
    let did = run(&alice, &nothing(k, 1), &all).unwrap();
    assert_eq!(did.transaction.exits, [Crossing { to: at(&k), n: rent(), kind: ACCOUNT, data: marked(MARK, &COUNTER_PROGRAM, &data) }]);
}

/// The System program's instructions in a message, for the address of a key that came down.
#[test]
fn a_holder_makes_an_account_by_the_system_program() {
    let (alice, hers) = holder(1);
    let system = |data: Vec<u8>, accounts: Vec<(Address, bool, bool)>| Instruction { program: SYSTEM, accounts, data };
    let me = nothing(hers, 1_000_000);
    let marks = || Marks::from([(hers, MARK)]);
    let allocate = |n: u64| system([&[8, 0, 0, 0][..], &n.to_le_bytes()].concat(), vec![(hers, true, true)]);
    let assign = |to: &Address| system([&[1, 0, 0, 0][..], to].concat(), vec![(hers, true, true)]);
    let did = |ixs: &[Instruction], marks: Marks| {
        let m = message(&chain(), 0, &hers, ixs);
        solana_transaction(&chain(), m.clone(), vec![alice.sign(&m).to_bytes()], vec![me.clone()], &marks.into(), vec![], [3; 32]).map(|(t, ..)| t)
    };
    // The payer's own address, so that the fee is out of it: 5,000.
    let t = did(&[allocate(40), assign(&COUNTER_PROGRAM)], marks()).unwrap();
    assert_eq!(t.writes[0].1, Account::Svm { lamports: 995_000, token: None, data: wide(&marked(MARK, &COUNTER_PROGRAM, &[0; 40])) });
    assert!(did(&[allocate(40), assign(&COUNTER_PROGRAM)], Marks::new()).is_err(), "an address that did not come down");
    assert!(did(&[allocate(40), allocate(40)], marks()).is_err(), "twice");
    // Not to what only the bridge has, nor to a token program, whose tokens the ledger would not see.
    for to in [BELOW, BRIDGE_PROGRAM, dsig_solana_wire::claim_run::TOKEN] {
        assert!(did(&[allocate(40), assign(&to)], marks()).is_err());
    }
    // The address of a key leaves by the bridge's instruction, which it signs.
    let none = (SYSTEM, false, false);
    let take = Instruction { program: BRIDGE_PROGRAM, accounts: vec![(hers, true, true), (hers, true, true), none, none, (BRIDGE_PROGRAM, false, false)], data: vec![dsig_solana_wire::crossing::TAKE] };
    let t = did(&[take.clone()], marks()).unwrap();
    assert_eq!(t.writes[0].1, Account::Svm { lamports: 995_000, token: None, data: wide(&sealed(MARK, &BRIDGE_PROGRAM, &SYSTEM, &[])) });
    assert!(did(&[take], Marks::new()).is_err());
}

/// The program looks for its address as Anchor's do, and makes its counter there or finds the one that is there; but at an address that did not come down it is told
/// nothing: there may be a counter above, and it would make a second.
#[test]
fn a_program_that_looks_for_its_address_makes_one_counter() {
    // Holders whose addresses are found at the first trial, and after some.
    let bumps: Vec<(u8, u8)> = (1..60).map(|n| (n, place(&holder(n).1).1)).collect();
    let far = bumps.iter().min_by_key(|b| b.1).unwrap();
    assert!(far.1 <= 251, "{bumps:?}");
    for n in [bumps.iter().find(|b| b.1 == 255).unwrap().0, far.0] {
        let (alice, hers) = holder(n);
        let (k, bump) = place(&hers);
        let find = |n: u8| Instruction { program: COUNTER_PROGRAM, accounts: vec![(k, false, true), (hers, true, true), (SYSTEM, false, false)], data: vec![4, n] };
        let did = run(&alice, &nothing(k, 1), &[find(7), find(2)]).unwrap();
        assert_eq!((did.counter.owner, &did.counter.data), (COUNTER_PROGRAM, &counter(&hers, 9).data), "bump {bump}");
        for held in [0, 1] {
            assert!(run_at(&alice, &nothing(k, held), Marks::new(), &[find(7)]).is_err(), "its address was not sent");
        }
        // Not at another address than the one it finds.
        let other = AccountInfoSnapshot { pubkey: COUNTER, ..nothing(k, 1) };
        assert!(run(&alice, &other, &[Instruction { accounts: vec![(COUNTER, false, true), (hers, true, true), (SYSTEM, false, false)], ..find(7) }]).is_err());
    }
}

/// Whoever is shown the run checks the search by the squares: another number, another address or another root is refused.
#[test]
fn a_search_is_shown_and_not_believed() {
    let hers = (1..60).map(|n| holder(n).1).min_by_key(|k| place(k).1).unwrap();
    let (k, bump) = place(&hers);
    let programs = chain().programs;
    let of = |a: AccountInfoSnapshot| cpi::Account { lamports: a.lamports, data: a.data, owner: a.owner, executable: a.executable };
    let five = AccountInfoSnapshot { pubkey: k, ..counter(&hers, 5) };
    let mut txn = cpi::Txn { keys: vec![k, hers, COUNTER_PROGRAM], accounts: vec![of(five), of(nothing(hers, 1_000_000)), cpi::Account { lamports: 1, data: vec![], owner: [2; 32], executable: true }], stack: vec![], trace: 0, resize: 0, came: Some(vec![true, false, false].into()) };
    let role = |index, writable| cpi::InstrAccount { index, writable, signer: index == 1 };
    let instr = cpi::Instr { program: 2, accounts: vec![role(0, true), role(1, true)], data: vec![4, 1] };
    txn.push(&instr).unwrap();
    let e80 = BinZkProfile::Everyday80;
    let (good, (after, _)) = cpi::prove_run(&programs, &txn, &instr, 200_000, e80, [1; 32]).unwrap();
    assert_eq!(after.accounts[0].data, counter(&hers, 6).data);
    let check = |run: &cpi::RunProof| cpi::verify_run(&programs, &txn, &instr, 200_000, e80, run);
    assert_eq!(check(&good).unwrap().0, after);
    let cpi::CalleeProof::Address(roots) = &good.calls[0].1 else { panic!("a search") };
    assert_eq!((good.calls.len(), roots.len()), (1, 256 - bump as usize));
    let no = Err(cpi::CpiError::Record("not the address that the runtime finds"));
    let with = |change: &dyn Fn(&mut Vec<[u8; 32]>)| {
        let mut run = good.clone();
        let cpi::CalleeProof::Address(roots) = &mut run.calls[0].1 else { panic!("a search") };
        change(roots);
        check(&run)
    };
    assert_eq!(with(&|r| r[0][3] ^= 1), no);
    assert_eq!(with(&|r| r.swap(0, 1)), no);
    assert_eq!(with(&|r| drop(r.pop())), no);
    assert_eq!(with(&|r| r.push([0; 32])), no);
    // The records are in the proof's statement, so one that was changed is not even that of the run.
    let mut other = good.clone();
    other.calls[0].0.writes[1].1[0] -= 1;
    assert_eq!(check(&other), Err(cpi::CpiError::Statement("call records")));
}

// --- Token accounts ---

const MINT: Address = [0x31; 32];
const HERS: Address = [0x32; 32];
const HIS: Address = [0x33; 32];

fn token_account(k: Address, owner: &Address, amount: u64) -> AccountInfoSnapshot {
    let mut data = vec![0; TOKEN_LEN];
    data[..32].copy_from_slice(&MINT);
    data[32..64].copy_from_slice(owner);
    data[64..72].copy_from_slice(&amount.to_le_bytes());
    data[108] = 1;
    AccountInfoSnapshot { pubkey: k, lamports: (128 + 165) * u64::from_le_bytes(RENT[..8].try_into().unwrap()), owner: TOKEN, executable: false, data }
}

fn pays(from: Address, to: Address, by: Address, n: u64) -> Instruction {
    Instruction { program: TOKEN, accounts: vec![(from, false, true), (to, false, true), (by, true, false)], data: [&[3][..], &n.to_le_bytes()].concat() }
}

/// The owner sends the account to `to`, by the instruction that sends it on Solana.
fn sends(k: Address, owner: Address, to: Address) -> Instruction {
    let none = (SYSTEM, false, false);
    Instruction { program: BRIDGE_PROGRAM, accounts: vec![(k, false, true), (owner, true, false), (owner, true, false), none, (to, false, false)], data: vec![SEND_TOKEN] }
}

#[test]
fn token_accounts_pay_each_other_below_and_leave_with_what_they_have() {
    let ((alice, hers), (_, his)) = (holder(1), holder(2));
    let (a, b) = (token_account(HERS, &hers, 100), token_account(HIS, &his, 5));
    let marks = Marks::from([(HERS, MARK), (HIS, MARK + 1)]);
    let both = [a.clone(), b.clone()];
    let now = token_account(HERS, &hers, 70);
    let out = Instruction { program: BRIDGE_PROGRAM, accounts: vec![(HERS, false, true)], data: release_data(now.lamports, &marked(MARK, &TOKEN, &now.data)) };
    let (t, after) = run_on(&alice, &both, marks.clone(), &[pays(HERS, HIS, hers, 30), sends(HERS, hers, BRIDGE_PROGRAM), out.clone()]).unwrap();
    assert_eq!(t.exits, [Crossing { to: at(&HERS), n: now.lamports, kind: ACCOUNT, data: marked(MARK, &TOKEN, &now.data) }]);
    assert_eq!(after.iter().find(|x| x.pubkey == HIS).unwrap(), &token_account(HIS, &his, 35));
    // As it left, or with more, it does not go home.
    assert!(run_on(&alice, &both, marks.clone(), &[sends(HERS, hers, BRIDGE_PROGRAM), out]).is_err());
    // It is for its owner to send, and not while somebody else may spend from it. One that did not come down does not leave.
    let alone = || Marks::from([(HERS, MARK)]);
    run_on(&alice, &both[..1], alone(), &[sends(HERS, hers, BRIDGE_PROGRAM)]).unwrap();
    assert!(run_on(&alice, &[token_account(HERS, &his, 100)], alone(), &[sends(HERS, hers, BRIDGE_PROGRAM)]).is_err());
    assert!(run_on(&alice, &both[..1], Marks::new(), &[sends(HERS, hers, BRIDGE_PROGRAM)]).is_err());
    let approve = Instruction { program: TOKEN, accounts: vec![(HERS, false, true), (his, false, false), (hers, true, false)], data: [&[4][..], &9u64.to_le_bytes()].concat() };
    let bobs = nothing(his, 1_000_000);
    let revoke = Instruction { program: TOKEN, accounts: vec![(HERS, false, true), (hers, true, false)], data: vec![5] };
    run_on(&alice, &[a.clone(), bobs.clone()], alone(), &[approve.clone(), revoke, sends(HERS, hers, BRIDGE_PROGRAM)]).unwrap();
    assert!(run_on(&alice, &[a.clone(), bobs], alone(), &[approve, sends(HERS, hers, BRIDGE_PROGRAM)]).is_err());
    // It is not closed here: on Solana it is a token account all the while.
    let empty = token_account(HERS, &hers, 0);
    let close = Instruction { program: TOKEN, accounts: vec![(HERS, false, true), (hers, true, true), (hers, true, false)], data: vec![9] };
    assert!(run_on(&alice, std::slice::from_ref(&empty), alone(), &[close.clone()]).is_err());
    // One of the ledger's own is.
    run_on(&alice, &[empty], Marks::new(), &[close]).unwrap();
}

/// Tokens that came down stay among the accounts that did: the ledger counts those of its own accounts, and no batch with a payment from one kind to the other has a proof.
#[test]
fn tokens_that_came_down_do_not_mix_with_the_ledgers_own() {
    let ((alice, hers), (_, his)) = (holder(1), holder(2));
    for (marks, balanced) in [(Marks::from([(HERS, MARK), (HIS, MARK + 1)]), true), (Marks::from([(HERS, MARK)]), false), (Marks::from([(HIS, MARK)]), false), (Marks::new(), true)] {
        // The ledger's own begin with it, and hold no lamports.
        let mut pair = [token_account(HERS, &hers, 100), token_account(HIS, &his, 5)];
        pair.iter_mut().filter(|a| !marks.contains_key(&a.pubkey)).for_each(|a| a.lamports = 0);
        let (own, came): (Vec<_>, Vec<_>) = pair.iter().partition(|a| !marks.contains_key(&a.pubkey));
        let supply: u64 = own.iter().map(|a| u64::from_le_bytes(a.data[64..72].try_into().unwrap())).sum();
        let mut mint = AccountInfoSnapshot { pubkey: MINT, lamports: 0, owner: TOKEN, executable: false, data: vec![0; 82] };
        mint.data[36..44].copy_from_slice(&supply.to_le_bytes());
        mint.data[45] = 1;
        let first = own.into_iter().chain([&mint]).map(|a| (at(&a.pubkey), step_account_of(a, &marks).unwrap())).collect();
        let mut batch = Batch::new(nested().above.instance(), &Ledger::genesis_with(first, &[], &[at(&MINT)]).unwrap());
        batch.deposit(at(&hers), 1_000_000).unwrap();
        for a in came {
            batch.arrive(at(&a.pubkey), a.lamports, [9; 4], marked(marks[&a.pubkey], &TOKEN, &a.data)).unwrap();
        }
        let m = message(&chain(), 0, &hers, &[pays(HERS, HIS, hers, 30)]);
        let before = [vec![nothing(hers, 1_000_000)], pair.to_vec()].concat();
        let (t, ..) = solana_transaction(&chain(), m.clone(), vec![alice.sign(&m).to_bytes()], before, &marks.clone().into(), vec![], [3; 32]).unwrap();
        // The batch writes down whatever it is told; the ledger's program adds up, and has no run where an asset does not come to nothing.
        batch.transaction(&t).unwrap();
        let r = batch.prove(BinZkProfile::Everyday80, [6; 32]).map(|_| ()).map_err(|e| format!("{e:?}"));
        println!("{marks:?}: {r:?}");
        assert_eq!(r.is_ok(), balanced, "{marks:?}");
    }
}

/// A token account goes on into an instance of the instance, where its owner lets somebody close it, and comes up as that.
#[test]
fn a_token_account_goes_two_levels_down() {
    let ((alice, hers), (_, his)) = (holder(1), holder(2));
    let n = nested();
    let mut inner = Ledger::genesis(vec![], &[]).unwrap();
    let vk = vk_of(&VkDesc::Step(n.below.code(&n.world).unwrap()));
    let genesis = Ledger::genesis(vec![(at(&INNER), step::account(&vk, &inner.root()))], &[vk]).unwrap();
    let mut b = Batch::new(n.above.instance(), &genesis);
    let was = token_account(HERS, &hers, 100);
    let mut now = was.clone();
    now.data[129] = 1;
    now.data[133..165].copy_from_slice(&his);
    let (held, x, y) = (was.lamports, marked(MARK, &TOKEN, &was.data), marked(MARK, &TOKEN, &now.data));
    b.deposit(at(&hers), 3_000_000).unwrap();
    b.arrive(at(&HERS), held, [9; 4], x).unwrap();
    let images = [nothing(hers, 3_000_000), was.clone()].map(|a| (a.pubkey, a)).into();
    let mut p = Parent { n: &n, b, proofs: vec![], images, marks: Marks::from([(HERS, MARK)]) };

    let lets = Instruction { program: TOKEN, accounts: vec![(HERS, false, true), (hers, true, false)], data: [&[6, 3, 1][..], &his].concat() };
    let (z, shown, there) = inner_batch(&n, &mut inner, &alice, Some((&was, 1_000_000)), was.clone(), &[lets]);
    assert_eq!(there, now);
    p.try_send(&alice, &[sends(HERS, hers, INNER), into_inner(hers, 1_000_000, hers), between_of(HERS, down_data(held, &x))], &[], Some((z, shown, 1_000_000 + held as i64))).unwrap();
    assert!(p.try_send(&alice, &[sends(HERS, hers, INNER)], &[], None).is_err(), "it is below");

    let out = Instruction { program: BRIDGE_PROGRAM, accounts: vec![(HERS, false, true)], data: release_data(held, &y) };
    let (z, shown, _) = inner_batch(&n, &mut inner, &alice, None, there, &[sends(HERS, hers, BRIDGE_PROGRAM), out]);
    let (settles, up) = (Some((z, shown, -(held as i64))), between_of(HERS, up_data(held, &y)));
    // Not as another program's, nor as it left.
    assert!(p.try_send(&alice, &[up.clone()], &[(HERS, (COUNTER_PROGRAM, now.data.clone()))], settles.clone()).is_err());
    assert!(p.try_send(&alice, &[up.clone()], &[(HERS, (TOKEN, was.data))], settles.clone()).is_err());
    p.try_send(&alice, &[up], &[(HERS, (TOKEN, now.data.clone()))], settles).unwrap();
    assert_eq!(p.images[&HERS], now);
}

/// A program is told the rent that the instance's configuration has, and a run that was told another is none of the instance's.
#[test]
fn the_rent_is_the_instances() {
    let (_, hers) = holder(1);
    let (k, bump) = place(&hers);
    let programs = chain().programs;
    let of = |a: AccountInfoSnapshot| cpi::Account { lamports: a.lamports, data: a.data, owner: a.owner, executable: a.executable };
    let program = cpi::Account { lamports: 1, data: vec![], owner: [2; 32], executable: true };
    let mut txn = cpi::Txn {
        keys: vec![k, hers, SYSTEM, COUNTER_PROGRAM],
        accounts: vec![of(nothing(k, 1)), of(nothing(hers, 1_000_000)), program.clone(), program],
        stack: vec![],
        trace: 0,
        resize: 0,
        came: Some(vec![true, false, false, false].into()),
    };
    let role = |index, both| cpi::InstrAccount { index, writable: both, signer: index == 1 };
    let instr = cpi::Instr { program: 3, accounts: vec![role(0, true), role(1, true), role(2, false)], data: vec![0, bump] };
    txn.push(&instr).unwrap();
    let e80 = BinZkProfile::Everyday80;
    let (run, (after, _)) = cpi::prove_run(&programs, &txn, &instr, 200_000, e80, [1; 32]).unwrap();
    assert_eq!(after.accounts[0].lamports, rent());
    assert_eq!(cpi::verify_run(&programs, &txn, &instr, 200_000, e80, &run).unwrap().0, after);
    let mut other = programs.clone();
    other.rent[0] ^= 1;
    assert_eq!(cpi::verify_run(&other, &txn, &instr, 200_000, e80, &run).unwrap_err(), cpi::CpiError::Record("not what rent is"));
}

/// An address goes on empty into an instance of the instance; the program makes its counter there; and it comes up as that, and is counted again.
#[test]
fn an_account_is_made_two_levels_down() {
    let (alice, hers) = holder(1);
    let (k, _) = place(&hers);
    let n = nested();
    let mut inner = Ledger::genesis(vec![], &[]).unwrap();
    let vk = vk_of(&VkDesc::Step(n.below.code(&n.world).unwrap()));
    let genesis = Ledger::genesis(vec![(at(&INNER), step::account(&vk, &inner.root()))], &[vk]).unwrap();
    let mut b = Batch::new(n.above.instance(), &genesis);
    let empty = marked(MARK, &SYSTEM, &[]);
    b.deposit(at(&hers), 3_000_000).unwrap();
    b.arrive(at(&k), 1, [9; 4], empty).unwrap();
    let images = [nothing(hers, 3_000_000), nothing(k, 1)].map(|a| (a.pubkey, a)).into();
    let mut p = Parent { n: &n, b, proofs: vec![], images, marks: Marks::from([(k, MARK)]) };

    let (z, shown, there) = inner_batch(&n, &mut inner, &alice, Some((&nothing(k, 1), 1_000_000)), nothing(k, 1), &[make(hers, 0), counts(hers, &[6])]);
    let six = AccountInfoSnapshot { pubkey: k, lamports: rent(), ..counter(&hers, 6) };
    assert_eq!(there, six);
    let mut sends = send_empty(hers);
    sends.accounts[3].0 = INNER;
    p.try_send(&alice, &[sends, into_inner(hers, 1_000_000, hers), between_of(k, down_data(1, &empty))], &[], Some((z, shown, 1_000_001))).unwrap();
    assert!(p.try_send(&alice, &[make(hers, 0)], &[], None).is_err(), "the address is below");

    let (mut leaves, x) = (leave(hers, BRIDGE_PROGRAM), marked(MARK, &COUNTER_PROGRAM, &six.data));
    leaves.accounts[0].0 = k;
    let (z, shown, _) = inner_batch(&n, &mut inner, &alice, None, there, &[leaves, home(k, rent(), &COUNTER_PROGRAM, &six.data)]);
    let settles = Some((z, shown, -(rent() as i64)));
    let up = between_of(k, up_data(rent(), &x));
    // It is not what it left as, nor another program's.
    assert!(p.try_send(&alice, &[up.clone()], &[(k, (SYSTEM, vec![]))], settles.clone()).is_err());
    assert!(p.try_send(&alice, &[up.clone()], &[(k, (SYSTEM, six.data.clone()))], settles.clone()).is_err());
    p.try_send(&alice, &[up, counts(hers, &[1])], &[(k, (COUNTER_PROGRAM, six.data))], settles).unwrap();
    assert_eq!(p.images[&k].data, counter(&hers, 7).data);
    let claims = p.b.claims().to_vec();
    discharge(&n.world, &n.above, &claims, &ClaimBundle { proofs: p.proofs.clone(), pq: None }).unwrap();
}
