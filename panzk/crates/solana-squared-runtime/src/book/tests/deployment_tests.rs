// SPDX-License-Identifier: AGPL-3.0-or-later
//! A stranger deploys a Solana program on a ledger that runs, and somebody else calls it from the next batch on.

use panzk_zkvm::sbpf_zk_exec::cpi::derive_address;
use panzk_zkvm::solana_squared::deployed;
use panzk_zkvm::solana_squared::evidence::{Instruction, message};

use super::*;
use crate::book::deployments::{ReservedAddress, quote};

const SOL: u64 = 1_000_000_000;

fn counter() -> Vec<u8> {
    std::fs::read(concat!(env!("CARGO_MANIFEST_DIR"), "/../../../dsig-v2/crates/crossing-counter-sbf/artifacts/crossing_counter.so")).expect("scripts/emit-all panzk/crossing-counter-sbf")
}

fn token() -> Vec<u8> {
    include_bytes!("../../../../../../solana-lift/programs/spl_token.so").to_vec()
}

/// A ledger whose chain names no program, with the configuration to run those that come.
fn network(dir: &Path) -> Two {
    let o = KeygenOptions { max_seqs: 1, max_rounds: 1, ticket_bits: 0, pool: false, execution: L1ExecutionKind::in_room(crate::cli::ROOM), ..KeygenOptions::new(dir.join("net")) };
    let m = generate_cluster_configs(&o).unwrap().manifest;
    let env = |n: u8| {
        let mut e = Env::local_steps(&m, &dir.join(n.to_string()));
        let chain = crate::config::deployed_chain(e.of.id, e.of.profile, &[]).unwrap().unwrap();
        e.of.solana = Some(chain.digest());
        e.inst = e.of.instance();
        e.world.chains.insert(chain.digest(), chain.clone());
        e.world.add_step(e.of);
        e.solana = Some(chain);
        e
    };
    let (sequencer, member) = (env(1), env(2));
    let state = DeskState::genesis(&member, &m).unwrap();
    Two::new(sequencer, member, state)
}

/// Whoever pays, under one-time keys.
struct Payer {
    keys: Keys,
    at: Root,
}

impl Payer {
    fn new(seed: u8) -> Self {
        let keys = Keys::new([seed; 32]);
        Payer { at: home_of(&keys.vk(), None, &PLAIN, 0), keys }
    }

    fn opens(&self) -> MempoolAction {
        MempoolAction::CreateAccount { vk: self.keys.vk(), commitment: PLAIN, number: 0, signer_pubkey_hex: None }
    }

    fn signs(&self, t: &Two, tx: Root, commitment: Root, lamports: i64) -> String {
        let nonce = t.state.ledger.get(&self.at).and_then(Account::as_vk).map_or(0, |v| v.nonce);
        let leg = Claim::Leg { tx, key: self.at, commitment, moves: Moves::lamports(lamports), before: PLAIN, vk: self.keys.vk(), nonce, slot: t.state.tip.slot + 1 };
        hex::encode(self.keys.sign(nonce, &leg.digest(&t.member.inst).unwrap()).unwrap().to_bytes())
    }

    /// The deployment of `elf` for `fee`, at an address of its own or at that of `at`.
    fn deploys(&self, t: &Two, elf: &[u8], number: u64, fee: u64, at: Option<&Payer>) -> MempoolAction {
        let (_, q) = quote(elf, number, at.map(|a| a.at)).unwrap();
        let tx = tx_of(&q.salt, &[], std::iter::once(self.at).chain(at.map(|a| a.at)));
        MempoolAction::DeployProgram {
            elf_hex: hex::encode(elf), number, fee, payer: self.at, payer_new_commitment: PLAIN, auth_hex: self.signs(t, tx, PLAIN, -(fee as i64)), signer_pubkey_hex: None,
            at: at.map(|a| ReservedAddress {
                account: a.at,
                auth_hex: a.signs(t, tx, q.name, 0),
                key_auth_hex: hex::encode(a.keys.changes(&a.at, &deployed::vk(), 1, &t.member.inst).unwrap().to_bytes()),
            }),
        }
    }
}

fn why_not(a: &Assembled) -> Vec<&str> {
    a.results.iter().map(|r| r.as_ref().map_or_else(|e| e.as_str(), |_| "")).collect()
}

fn signed(m: Vec<u8>, by: &SigningKey) -> MempoolAction {
    MempoolAction::Message { signatures_hex: vec![hex::encode(by.sign(&m).to_bytes())], message_hex: hex::encode(m) }
}

/// The holder's counter under the program at `program`, which the program looks for, and makes where none is.
fn counts(program: [u8; 32], holder: [u8; 32], add: u8) -> ([u8; 32], Instruction) {
    let at = (0..=255u8).rev().find_map(|b| derive_address(&[b"counter".to_vec(), holder.to_vec(), vec![b]], &program)).unwrap();
    (at, Instruction { program, accounts: vec![(at, false, true), (holder, true, true), (SYSTEM_PROGRAM_ID, false, false)], data: vec![4, add] })
}

#[test]
fn a_stranger_deploys_and_another_calls() {
    let dir = tempfile::tempdir().unwrap();
    let mut t = network(dir.path());
    let name_of_the_ledger = (t.member.inst, t.member.solana.as_ref().unwrap().digest());
    let (elf, p) = (counter(), Payer::new(0x21));
    let price = deployed::price(elf.len());
    let caller = SigningKey::from_bytes(&[0x61; 32]);
    let hers = caller.verifying_key().to_bytes();
    let a = t.batch(&[(address_of(&p.at), SOL), (hers, SOL)], vec![p.opens()], &[]);
    assert_eq!(why_not(&a), [""]);

    // It is called in the batch that deploys it, which is refused, and from the next one on.
    let (_, q) = quote(&elf, 0, None).unwrap();
    let program = address_of(&q.account);
    let chain = t.member.solana.clone().unwrap();
    let (at, five) = counts(program, hers, 5);
    let call = signed(message(&chain, 0, &hers, &[five]), &caller);
    let fees = t.state.ledger.fees;
    let a = t.batch(&[], vec![p.deploys(&t, &elf, 0, price, None), call.clone()], &[]);
    assert_eq!(a.results[0].as_ref().unwrap()["address_hex"], hex::encode(program));
    assert!(a.results[1].is_err(), "a program runs from the batch after its own");
    assert_eq!(t.state.ledger.fees, fees + price);
    assert!(a.batch.claims().is_empty(), "nothing about a deployment is left for a receiver to be shown");
    assert_eq!(programs_of(&a.data).unwrap(), [(program, elf.clone())], "whoever has the published data has the program");
    let v = t.state.ledger.get(&q.account).unwrap().as_vk().unwrap();
    assert_eq!((v.vk, v.commitment), (wide(&deployed::vk()), wide(&q.name)));

    let a = t.batch(&[], vec![call], &[]);
    assert_eq!(why_not(&a), [""]);
    let counted = |n: u64| [&hers[..], &n.to_le_bytes()].concat();
    assert_eq!(t.state.svm, BTreeMap::from([(at, Held { owner: program, data: counted(5), mark: Held::BORN })]));
    assert_eq!(accounts_of(&a.data).unwrap(), [(at, t.state.svm[&at].clone())]);
    // And again, in a batch of two.
    let (_, one) = counts(program, hers, 1);
    let a = t.batch(&[], vec![signed(message(&chain, 1, &hers, &[one.clone()]), &caller), signed(message(&chain, 2, &hers, &[one]), &caller)], &[]);
    assert_eq!(why_not(&a), ["", ""]);
    assert_eq!(t.state.svm[&at].data, counted(7));
    assert_eq!((t.member.inst, t.member.solana.as_ref().unwrap().digest()), name_of_the_ledger, "the ledger has the name that it had");
    assert_eq!(t.member.solana_now.as_ref().unwrap().digest(), name_of_the_ledger.1);

    // What L1's queue orders for it goes back, by what L1 can check without the program.
    let m = message(&chain, 3, &hers, &[counts(program, hers, 1).1]);
    let forced = Entry { of: Deposit { asset: NATIVE, amount: 50_000, to: solana_key(&hers), kind: CALL, back: hers, what: message_salt(&m) }, brings: m };
    let a = t.take(vec![forced], vec![], &[]);
    assert_eq!((a.exits.len(), &t.state.svm[&at].data), (1, &counted(7)));

    // So does one that names the program and does not call it: a payment to its address, and one to somebody else with the address beside.
    let to_program = |nonce: u64, to: [u8; 32], more: &[[u8; 32]]| {
        let accounts = [(hers, true, true), (to, false, true)].into_iter().chain(more.iter().map(|k| (*k, false, false))).collect();
        message(&chain, nonce, &hers, &[Instruction { program: SYSTEM_PROGRAM_ID, accounts, data: [&2u32.to_le_bytes()[..], &700u64.to_le_bytes()].concat() }])
    };
    for (i, m) in [to_program(5, program, &[]), to_program(6, [0x5d; 32], &[program])].into_iter().enumerate() {
        let forced = Entry { of: Deposit { asset: NATIVE, amount: 50_000, to: solana_key(&hers), kind: CALL, back: hers, what: message_salt(&m) }, brings: m };
        let a = t.take(vec![forced], vec![], &[]);
        assert_eq!(a.exits.len(), 1, "message {i} goes back");
    }

    // One that names an account of it and does not call it runs, as it does above: a payment into the counter.
    let pays = Instruction { program: SYSTEM_PROGRAM_ID, accounts: vec![(hers, true, true), (at, false, true)], data: [&2u32.to_le_bytes()[..], &700u64.to_le_bytes()].concat() };
    let m = message(&chain, 4, &hers, &[pays]);
    let had = net(&t.state.ledger.get(&key_of(&at)).unwrap().holds(), NATIVE);
    let forced = Entry { of: Deposit { asset: NATIVE, amount: 50_000, to: solana_key(&hers), kind: CALL, back: hers, what: message_salt(&m) }, brings: m };
    let a = t.take(vec![forced], vec![], &[]);
    assert!(a.exits.is_empty(), "it ran");
    assert_eq!((net(&t.state.ledger.get(&key_of(&at)).unwrap().holds(), NATIVE), &t.state.svm[&at].data), (had + 700, &counted(7)));

    // A state has the files, and one without them, or with another's, is none.
    assert!(DeskState::from_bytes(&t.member, &t.state.to_bytes()).is_ok());
    let mut other = t.state.clone();
    other.programs = Default::default();
    assert!(DeskState::from_bytes(&t.member, &other.to_bytes()).map(drop).unwrap_err().contains("whose file is not here"));
    let (checked, _) = quote(&token(), 0, None).unwrap();
    other.programs = Arc::new(BTreeMap::from([(program, Arc::new(deployments::Deployed { elf: token(), checked }))]));
    assert!(DeskState::from_bytes(&t.member, &other.to_bytes()).is_err());
}

/// A prover proves the batch of a deployment without the program's file, which is published after what it proved. The members check that proof against their own making of the batch.
#[test]
fn the_proof_of_a_deployment_is_taken_with_the_file_beside_it() {
    use panzk_zkvm::solana_squared::step::{claims::ClaimBundle, settle::Settled};
    let dir = tempfile::tempdir().unwrap();
    let mut t = network(dir.path());
    let (elf, p) = (counter(), Payer::new(0x2a));
    assert_eq!(why_not(&t.batch(&[(address_of(&p.at), SOL)], vec![p.opens()], &[])), [""]);
    let pre = t.state.ledger.commitment();
    let a = t.batch(&[], vec![p.deploys(&t, &elf, 0, deployed::price(elf.len()), None)], &[]);
    assert_eq!(why_not(&a), [""]);
    let proved = a.tape.published().len();
    assert!(a.data.len() - proved > elf.len());
    let batch = crate::core::prove_batch(&a.tape, t.member.profile(), false).unwrap();
    let s = Settled::new(&a.place, a.inbox, &pre, batch, ClaimBundle { proofs: vec![], pq: None }, a.deposits.clone(), a.exits.clone(), a.data.clone()).unwrap();
    assert!(s.header == a.header);
    let check = |s: &Settled, proved| s.verify_with_trailer(&t.member.world, &t.member.of, &a.place, a.inbox, &pre, proved);
    check(&s, proved).unwrap();
    // The file is under the header all the same, and what is no whole run is none.
    let mut other = s.clone();
    *other.data.last_mut().unwrap() ^= 1;
    assert_eq!(check(&other, proved).unwrap_err(), "the header commits to other data");
    assert!(check(&s, proved - 32).is_err());
    println!("with the file in the run: {:?}", check(&s, a.data.len()));
}

#[test]
fn an_address_is_taken_once_and_what_was_paid_there_stays() {
    let dir = tempfile::tempdir().unwrap();
    let mut t = network(dir.path());
    let (elf, p) = (counter(), Payer::new(0x22));
    let price = deployed::price(elf.len());
    let (_, q) = quote(&elf, 0, None).unwrap();
    // Somebody paid into the address before there was anything.
    let a = t.batch(&[(address_of(&p.at), 3 * SOL), (address_of(&q.account), 77_000)], vec![p.opens()], &[]);
    assert_eq!(why_not(&a), [""]);
    let cheap = t.batch(&[], vec![p.deploys(&t, &elf, 0, price - 1, None)], &[]);
    assert!(why_not(&cheap)[0].contains("costs"), "{:?}", cheap.results);
    assert_eq!(why_not(&t.batch(&[], vec![p.deploys(&t, &elf, 0, price, None)], &[])), [""]);
    assert_eq!(net(&t.state.ledger.get(&q.account).unwrap().holds(), NATIVE), 77_000);
    // The same again, by anybody; and under another number, which is another address.
    let again = t.batch(&[], vec![p.deploys(&t, &elf, 0, price, None)], &[]);
    assert!(why_not(&again)[0].contains("deployed already"), "{:?}", again.results);
    assert_eq!(why_not(&t.batch(&[], vec![p.deploys(&t, &elf, 1, price, None)], &[])), [""]);
    assert_eq!(t.state.programs.len(), 2);
    // A payment signed for one program pays for no other.
    let mut other = p.deploys(&t, &elf, 2, price, None);
    let MempoolAction::DeployProgram { number, .. } = &mut other else { unreachable!() };
    *number = 3;
    assert!(t.batch(&[], vec![other], &[]).results[0].is_err());
    assert_eq!(t.state.programs.len(), 2);
}

/// The key of programs is given by a deployment and by nothing else, so no name stands in the ledger whose program nobody has.
#[test]
fn nobody_names_a_program_without_its_file() {
    let dir = tempfile::tempdir().unwrap();
    let mut t = network(dir.path());
    let p = Payer::new(0x23);
    let bare = |vk| MempoolAction::CreateAccount { vk, commitment: [5, 6, 7, 8], number: 0, signer_pubkey_hex: None };
    let a = t.batch(&[(address_of(&p.at), SOL)], vec![p.opens(), bare(deployed::vk()), bare([9; 4])], &[]);
    assert!(a.results[0].is_ok() && a.results[2].is_ok(), "{:?}", a.results);
    assert!(why_not(&a)[1].contains("send the program's file"));
    let inst = t.member.inst;
    let change = |next: Root| MempoolAction::ChangeKey { account: p.at, next, auth_hex: hex::encode(p.keys.changes(&p.at, &next, 0, &inst).unwrap().to_bytes()), then: None };
    let a = t.batch(&[], vec![change(deployed::vk())], &[]);
    assert!(why_not(&a)[0].contains("send the program's file"), "{:?}", a.results);
    let a = t.batch(&[], vec![change([9; 4])], &[]);
    assert_eq!(why_not(&a), [""], "the same change to another key is one");
}

/// A program that has its address compiled in: the address is there first, and its key is gone after the deployment.
#[test]
fn a_program_goes_to_an_address_that_was_made_for_it() {
    let dir = tempfile::tempdir().unwrap();
    let mut t = network(dir.path());
    let (elf, p, place) = (counter(), Payer::new(0x24), Payer::new(0x25));
    let price = deployed::price(elf.len());
    let caller = SigningKey::from_bytes(&[0x64; 32]);
    let hers = caller.verifying_key().to_bytes();
    assert_eq!(why_not(&t.batch(&[(address_of(&p.at), SOL), (hers, SOL)], vec![p.opens(), place.opens()], &[])), ["", ""]);
    let a = t.batch(&[], vec![p.deploys(&t, &elf, 0, price, Some(&place))], &[]);
    assert_eq!(why_not(&a), [""]);
    let program = address_of(&place.at);
    assert_eq!(programs_of(&a.data).unwrap(), [(program, elf.clone())]);
    // Its old key signs for nothing any more.
    let tx = tx_of(&[1; 4], &[], std::iter::once(place.at));
    let back = MempoolAction::AcrossInstances { salt: [1; 4], fee: 0, legs: vec![AcrossLeg {
        account: place.at, commitment: PLAIN, lamports: 0, asset: NATIVE, amount: 0, shown: AcrossProof::OneTime(hex::encode(place.keys.sign(2, &tx).unwrap().to_bytes())),
    }] };
    assert!(t.batch(&[], vec![back], &[]).results[0].is_err());
    let (at, two) = counts(program, hers, 2);
    let chain = t.member.solana.clone().unwrap();
    assert_eq!(why_not(&t.batch(&[], vec![signed(message(&chain, 0, &hers, &[two]), &caller)], &[])), [""]);
    assert_eq!(t.state.svm[&at].owner, program);
}

/// An address that came down has an account above, or may have: a program that is here alone gets none there. And one that is above gets none at an address that did not come down.
#[test]
fn a_deployed_program_gets_no_account_that_lives_above() {
    let dir = tempfile::tempdir().unwrap();
    let mut t = network(dir.path());
    let (elf, p) = (counter(), Payer::new(0x26));
    let caller = SigningKey::from_bytes(&[0x66; 32]);
    let hers = caller.verifying_key().to_bytes();
    let (_, q) = quote(&elf, 0, None).unwrap();
    let program = address_of(&q.account);
    let place = SigningKey::from_bytes(&[0x67; 32]);
    let free = SigningKey::from_bytes(&[0x68; 32]);
    let down = place.verifying_key().to_bytes();
    let entry = |of: Deposit| Entry { of, brings: vec![] };
    let came = Entry {
        of: Deposit { asset: NATIVE, amount: 1, to: solana_key(&down), kind: ACCOUNT, back: hers, what: marked(2, &SYSTEM_PROGRAM_ID, &[]) },
        brings: SYSTEM_PROGRAM_ID.to_vec(),
    };
    let a = t.take(vec![entry(Deposit::value(SOL, solana_key(&address_of(&p.at)))), entry(Deposit::value(SOL, solana_key(&hers))), came], vec![p.opens()], &[]);
    assert_eq!(why_not(&a), [""]);
    assert_eq!(why_not(&t.batch(&[], vec![p.deploys(&t, &elf, 0, deployed::price(elf.len()), None)], &[])), [""]);
    let chain = t.member.solana.clone().unwrap();
    let makes = |at: [u8; 32], owner: [u8; 32], lamports: u64| Instruction {
        program: SYSTEM_PROGRAM_ID,
        accounts: vec![(hers, true, true), (at, true, true)],
        data: [&0u32.to_le_bytes()[..], &lamports.to_le_bytes(), &40u64.to_le_bytes(), &owner].concat(),
    };
    let named = |mut i: Instruction| { i.accounts.push((program, false, false)); i };
    let by = |k: &SigningKey, nonce: u64, i: Instruction| {
        let m = message(&chain, nonce, &hers, &[i]);
        let order = message_accounts(&m).unwrap();
        let sign = |a: &[u8; 32]| if *a == hers { caller.sign(&m) } else { k.sign(&m) };
        MempoolAction::Message { signatures_hex: order[..2].iter().map(|a| hex::encode(sign(a).to_bytes())).collect(), message_hex: hex::encode(&m) }
    };
    let word = |i: usize| u64::from_le_bytes(chain.programs.rent[i..i + 8].try_into().unwrap());
    let rent = (128 + 40) * dsig_solana_wire::crossing::per_byte([word(0), word(8)]).unwrap();
    let at = free.verifying_key().to_bytes();
    let a = t.batch(&[], vec![
        // Whether the message names the program or not.
        by(&place, 0, named(makes(down, program, rent))),
        by(&place, 4, makes(down, program, rent)),
        by(&free, 1, named(makes(at, [0x77; 32], rent))),
        by(&free, 2, named(makes(at, program, rent - 1))),
        by(&free, 3, named(makes(at, program, rent))),
    ], &[]);
    assert_eq!(a.results.iter().map(Result::is_ok).collect::<Vec<_>>(), [false, false, false, false, true], "{:?}", a.results);
    assert_eq!(t.state.svm.get(&at), Some(&Held { owner: program, data: vec![0; 40], mark: Held::BORN }));
}

/// L1 does not know what was deployed here, so its queue gives an address that came down to a deployed program where a node's own door does not. That account stays: the bridge takes it from nobody.
#[test]
fn what_the_queue_gives_a_deployed_program_does_not_leave() {
    use panzk_zkvm::solana_squared::evidence::{BRIDGE_PROGRAM, release_data};
    let dir = tempfile::tempdir().unwrap();
    let mut t = network(dir.path());
    let (elf, p) = (counter(), Payer::new(0x29));
    let (caller, place) = (SigningKey::from_bytes(&[0x6b; 32]), SigningKey::from_bytes(&[0x6c; 32]));
    let (hers, at) = (caller.verifying_key().to_bytes(), place.verifying_key().to_bytes());
    let value = |n, k: [u8; 32]| Entry { of: Deposit::value(n, solana_key(&k)), brings: vec![] };
    let came = Entry { of: Deposit { asset: NATIVE, amount: 5_000_000, to: solana_key(&at), kind: ACCOUNT, back: hers, what: marked(2, &SYSTEM_PROGRAM_ID, &[]) }, brings: SYSTEM_PROGRAM_ID.to_vec() };
    t.take(vec![value(SOL, address_of(&p.at)), value(SOL, hers), came], vec![p.opens()], &[]);
    let program = address_of(&quote(&elf, 0, None).unwrap().1.account);
    assert_eq!(why_not(&t.batch(&[], vec![p.deploys(&t, &elf, 0, deployed::price(elf.len()), None)], &[])), [""]);
    let chain = t.member.solana.clone().unwrap();
    let system = |data: Vec<u8>| Instruction { program: SYSTEM_PROGRAM_ID, accounts: vec![(at, true, true)], data };
    let gives = |nonce| message(&chain, nonce, &at, &[system([&8u32.to_le_bytes()[..], &40u64.to_le_bytes()].concat()), system([&1u32.to_le_bytes()[..], &program].concat())]);
    let a = t.batch(&[], vec![signed(gives(0), &place)], &[]);
    assert!(a.results[0].is_err(), "at a node's door");
    let m = gives(1);
    let forced = Entry { of: Deposit { asset: NATIVE, amount: 50_000, to: solana_key(&at), kind: CALL, back: at, what: message_salt(&m) }, brings: m };
    assert!(t.take(vec![forced], vec![], &[]).exits.is_empty(), "by the queue, as it runs on L1");
    assert_eq!(t.state.svm[&at], Held { owner: program, data: vec![0; 40], mark: 2 });
    // The program works with it, and gives it up to nobody.
    let begins = Instruction { program, accounts: vec![(at, false, true), (hers, true, false)], data: vec![0] };
    assert_eq!(why_not(&t.batch(&[], vec![signed(message(&chain, 2, &hers, &[begins]), &caller)], &[])), [""]);
    let (signs, bump) = (0..=255u8).rev().find_map(|b| Some((derive_address(&[dsig_solana_wire::crossing::SIGNER_SEED.to_vec(), vec![b]], &program)?, b))).unwrap();
    let none = (SYSTEM_PROGRAM_ID, false, false);
    let accounts = vec![(at, false, true), (signs, false, false), (hers, true, true), none, (BRIDGE_PROGRAM, false, false), none, none, none, (BRIDGE_PROGRAM, false, false), (hers, true, true)];
    let leave = Instruction { program, accounts, data: [&b"SSQcross"[..], &[0, bump]].concat() };
    let held = t.state.svm[&at].clone();
    let lamports = net(&t.state.ledger.get(&key_of(&at)).unwrap().holds(), NATIVE) as u64;
    let release = Instruction { program: BRIDGE_PROGRAM, accounts: vec![(at, false, true)], data: release_data(lamports, &held.digest()) };
    let a = t.batch(&[], vec![signed(message(&chain, 3, &hers, &[leave, release]), &caller)], &[]);
    assert!(a.results[0].is_err() && a.exits.is_empty(), "{:?}", a.results);
    println!("it does not leave: {}", why_not(&a)[0]);
    assert_eq!(t.state.svm[&at], held);
}

/// An account that a deployed program made is at an address without a number. One that then arrives from Solana for the same address finds it taken, and goes back: it neither replaces the other nor adds to it.
#[test]
fn an_account_from_solana_does_not_land_on_a_programs_own() {
    let dir = tempfile::tempdir().unwrap();
    let mut t = network(dir.path());
    let (elf, p) = (counter(), Payer::new(0x27));
    let caller = SigningKey::from_bytes(&[0x69; 32]);
    let hers = caller.verifying_key().to_bytes();
    t.batch(&[(address_of(&p.at), SOL), (hers, SOL)], vec![p.opens()], &[]);
    let program = address_of(&quote(&elf, 0, None).unwrap().1.account);
    assert_eq!(why_not(&t.batch(&[], vec![p.deploys(&t, &elf, 0, deployed::price(elf.len()), None)], &[])), [""]);
    let chain = t.member.solana.clone().unwrap();
    let (at, five) = counts(program, hers, 5);
    assert_eq!(why_not(&t.batch(&[], vec![signed(message(&chain, 0, &hers, &[five]), &caller)], &[])), [""]);
    let (had, holds) = (t.state.svm.clone(), t.state.ledger.get(&key_of(&at)).cloned());
    let index = t.state.ledger.inbox;
    let data = [&hers[..], &99u64.to_le_bytes()].concat();
    let what = marked(index, &program, &data);
    let arrives = Entry { of: Deposit { asset: NATIVE, amount: 5_000_000, to: solana_key(&at), kind: ACCOUNT, back: [0x5e; 32], what }, brings: [&program[..], &data].concat() };
    let a = t.take(vec![arrives], vec![], &[]);
    assert_eq!(a.exits, [Exit::of(&Crossing::given_back(key_of(&[0x5e; 32]), 5_000_000, index))]);
    assert_eq!((&t.state.svm, t.state.ledger.get(&key_of(&at)).cloned()), (&had, holds));
    // The program goes on with what it had.
    let (_, one) = counts(program, hers, 1);
    assert_eq!(why_not(&t.batch(&[], vec![signed(message(&chain, 1, &hers, &[one]), &caller)], &[])), [""]);
    assert_eq!(t.state.svm[&at].data, [&hers[..], &6u64.to_le_bytes()].concat());
}

/// A batch runs messages up to its compute units, whatever each of them pays, and what did not fit is good in the next.
#[test]
fn a_batch_runs_programs_up_to_its_units() {
    let dir = tempfile::tempdir().unwrap();
    let mut t = network(dir.path());
    let (elf, p) = (counter(), Payer::new(0x28));
    let caller = SigningKey::from_bytes(&[0x6a; 32]);
    let hers = caller.verifying_key().to_bytes();
    t.batch(&[(address_of(&p.at), SOL), (hers, SOL)], vec![p.opens()], &[]);
    let program = address_of(&quote(&elf, 0, None).unwrap().1.account);
    t.batch(&[], vec![p.deploys(&t, &elf, 0, deployed::price(elf.len()), None)], &[]);
    let chain = t.member.solana.clone().unwrap();
    // Forty instructions in a message: each looks for its address again, which is most of what it uses.
    let many = |nonce: u64| signed(message(&chain, nonce, &hers, &vec![counts(program, hers, 1).1; 40]), &caller);
    let mut nonce = 0;
    let mut calls = |n: u64| { let l = (nonce..nonce + n).map(many).collect::<Vec<_>>(); nonce += n; l };
    let a = t.batch(&[], calls(60), &[]);
    let ran = a.results.iter().filter(|r| r.is_ok()).count();
    let e = why_not(&a)[ran];
    assert!(ran > 0 && ran < 60 && e.contains("compute units"), "{ran} ran, and then: {e}");
    assert_eq!(t.state.svm[&counts(program, hers, 1).0].data[32..], (40 * ran as u64).to_le_bytes());
    assert_eq!(why_not(&t.batch(&[], calls(1), &[])), [""]);
}

/// The batch takes so many bytes of programs, and what did not fit goes in the next.
#[test]
fn a_batch_takes_programs_up_to_its_room() {
    let dir = tempfile::tempdir().unwrap();
    let mut t = network(dir.path());
    let mut elf = token();
    // The loader does not read what is after the last section.
    elf.resize(deployed::MOST_ELF - 1, 0);
    let price = deployed::price(elf.len());
    let payers: Vec<Payer> = (0..3).map(|i| Payer::new(0x30 + i)).collect();
    let deposits: Vec<_> = payers.iter().map(|p| (address_of(&p.at), 10 * SOL)).collect();
    t.batch(&deposits, payers.iter().map(Payer::opens).collect(), &[]);
    let asks = |t: &Two, from: usize| payers[from..].iter().enumerate().map(|(i, p)| p.deploys(t, &elf, (from + i) as u64, price, None)).collect::<Vec<_>>();
    let a = t.batch(&[], asks(&t, 0), &[]);
    assert!(a.results[0].is_ok() && a.results[1].is_ok() && why_not(&a)[2].contains("for the next"), "{:?}", why_not(&a));
    // The proof of the batch has the programs' names, and whoever reads the batch has the files after it: no room for a proof has a place for a megabyte.
    let names = a.tape.published().len();
    assert!(names < 1 << 17 && a.data.len() > names + 2 * (deployed::MOST_ELF - 1), "{names} bytes are proved of {}", a.data.len());
    assert_eq!(programs_of(&a.data).unwrap().len(), 2);
    assert!(names_of(&a.data).is_some() && accounts_of(&a.data).unwrap().is_empty());
    assert_eq!(why_not(&t.batch(&[], asks(&t, 2), &[])), [""]);
}

/// The page makes a call's message itself (`wallet-ext/src/programs.ts`), and both are held against one that neither made.
#[test]
fn a_call_is_the_same_bytes_here_and_in_the_page() {
    let v: Value = serde_json::from_str(include_str!("../../../../../../dreggference/web/wallet-ext/fixtures/program-call.json")).unwrap();
    let bytes = |v: &Value| unhex("the fixture", v.as_str().unwrap()).unwrap();
    let address = |v: &Value| -> [u8; 32] { bytes(v).try_into().unwrap() };
    let accounts = v["accounts"].as_array().unwrap().iter().map(|a| (address(&a["address"]), a["signer"] == true, a["writable"] == true)).collect();
    let mut chain = crate::config::deployed_chain([0; 50], BinZkProfile::Everyday80, &[]).unwrap().unwrap();
    chain.id = [3; 50];
    let i = Instruction { program: address(&v["program"]), accounts, data: bytes(&v["data"]) };
    let mut m = message(&chain, u64::from_le_bytes(bytes(&v["nonce"]).try_into().unwrap()), &address(&v["payer"]), &[i]);
    // The fixture has another chain's digest, whose first 24 bytes stand after the accounts.
    let at = 4 + 32 * usize::from(m[3]);
    m[at..at + 24].copy_from_slice(&bytes(&v["chain"])[..24]);
    assert_eq!(hex::encode(m), v["message"].as_str().unwrap());
}

#[path = "../../../../panzk-zkvm/tests/sbpf_evidence_book/maker.rs"]
mod maker;

/// The queue assigns a new account and a different payer asks the program to grow it.
/// Both posted messages must be provable from their own batch's initial state.
#[test]
fn paid_inbox_uses_the_deployment_before_the_batch() {
    use crate::config::ProgramEntry;
    use crate::core::executions::checked_at;
    use crate::l1::clean::{Kind, Record};
    use panzk_zkvm::solana_slot::partial_zk::SPL_TOKEN_PROGRAM_ID as TOKEN;

    let dir = tempfile::tempdir().unwrap();
    let mut m = generate_cluster_configs(&KeygenOptions {
        custody: true, pool: false, relays: Some(0), tickets: 0, ticket_bits: 0, max_seqs: 8, max_rounds: 4,
        execution: crate::config::KeygenRoom::Pinned(L1ExecutionKind::custody_span_of(&hex::encode([1; 32])).unwrap()),
        programs: vec![ProgramEntry { address_hex: hex::encode(TOKEN), elf_hex: hex::encode(token()) }],
        ..KeygenOptions::new(dir.path().join("net"))
    }).unwrap().manifest;
    let mut t = Two::proof(&m, dir.path());
    let genesis = m.programs_chain().unwrap();
    let (elf, p) = (maker::elf(), Payer::new(0x28));
    let key = quote(&elf, 0, None).unwrap().1.account;
    let program = address_of(&key);
    assert_ne!(program, TOKEN);
    assert!(t.state.ledger.get(&key).is_none());
    let [new, payer] = [0x62, 0x61].map(|b| SigningKey::from_bytes(&[b; 32]));
    let [n, h] = [&new, &payer].map(|k| k.verifying_key().to_bytes());
    let posted = |seq, recipient, amount, ix| Record {
        seq, posted_slot: 1, mint: [0; 32], amount, refund: recipient, recipient, kind: Kind::Public, decimals: 0, chain: [0; 32],
        payload: message(&genesis, seq, &recipient, &[ix]),
    }.wire_in(true).to_entry().unwrap();
    let assign = posted(1, n, 5_005_000, Instruction {
        program: SYSTEM_PROGRAM_ID, accounts: vec![(n, true, true)], data: [&1u32.to_le_bytes()[..], &program].concat(),
    });
    let call = posted(2, h, 5_000_000, Instruction {
        program, accounts: vec![(n, false, true), (h, true, false)], data: vec![9],
    });
    let ask = |env: &Env, s: &DeskState, e: &Entry| checked_at(env, s, &e.brings, e.of.amount);
    let refuses = |env: &mut Env, s: &DeskState, e: &Entry| {
        assert!(ask(env, s, e).is_err());
        assert!(Draft::new(env, s, std::slice::from_ref(e)).is_err());
    };

    assert_eq!(why_not(&t.batch(&[(address_of(&p.at), SOL)], vec![p.opens()], &[])), [""]);
    let before = t.state.clone();
    refuses(&mut t.member, &before, &assign);
    let deploy = p.deploys(&t, &elf, 0, deployed::price(elf.len()), None);
    // Even after the deploy action succeeds on the draft's tape, its program cannot take this entry.
    let mut draft = Draft::new(&mut t.member, &before, &[]).unwrap();
    draft.offer(&mut t.member, deploy.clone().into()).unwrap();
    assert!(draft.w.batch.ledger().get(&key).is_some());
    assert!(draft.w.take_in(&mut t.member, before.ledger.inbox, &assign).is_err());
    assert_eq!(draft.w.batch.ledger().inbox, before.ledger.inbox);
    let installed = t.batch(&[], vec![deploy], &[]);
    assert_eq!(programs_of(&installed.data).unwrap(), [(program, elf)]);
    // The last draft predates the program. Sender preflight must use the *current* state.
    let start = t.state.clone();
    assert_eq!(ask(&t.member, &start, &assign).unwrap()["fee"], 5000);
    let mut wrong = start.clone();
    wrong.programs = Default::default();
    refuses(&mut t.member, &wrong, &assign);
    wrong.programs = start.programs.clone();
    wrong.ledger = before.ledger.clone();
    refuses(&mut t.member, &wrong, &assign);
    wrong.ledger = Ledger::genesis(vec![(key, panzk_zkvm::solana_squared::step::account(&deployed::vk(), &[7; 4]))], &[deployed::vk()]).unwrap();
    refuses(&mut t.member, &wrong, &assign);
    let direct = signed(assign.brings.clone(), &new);
    assert!(!t.member.takes_calls());
    assert!(Draft::new(&mut t.member, &start, &[]).unwrap().offer(&mut t.member, direct.into()).unwrap_err().contains(POST_IT));
    let given = t.take(vec![assign.clone()], vec![], &[]);
    assert_eq!(given.tape.pre, start.ledger.root());
    assert_eq!(t.state.svm[&n], Held { owner: program, data: vec![], mark: Held::BORN });
    let first = t.state.clone();
    // The instruction fits the execution child. The standalone open step
    // has no slots for a paid call, while the recursive open step does.
    let span = t.member.room.replace(crate::core::room("open").unwrap());
    let refused = ask(&t.member, &first, &call).unwrap_err();
    assert!(refused.contains("the call alone does not fit the batch"), "{refused}");
    assert!(Draft::new(&mut t.member, &first, std::slice::from_ref(&call)).is_err());
    t.member.room = span;
    let preview = ask(&t.member, &first, &call).unwrap();
    assert_eq!(preview["fee"], 5000);
    let mut expected = vec![0u8; 16];
    expected[0] = 9;
    assert_eq!(preview["accounts"][1]["data_hex"], hex::encode(&expected));
    let mut poor = call.clone();
    poor.of.amount = 1;
    refuses(&mut t.member, &first, &poor);
    let mut altered = call.clone();
    altered.brings[0] ^= 1;
    assert!(Draft::new(&mut t.member, &first, &[altered]).is_err());
    let made = t.take(vec![call.clone()], vec![], &[]);
    assert_eq!(made.tape.pre, first.ledger.root());
    assert_eq!(t.state.svm[&n], Held { owner: program, data: expected, mark: Held::BORN });
    assert_eq!(net(&t.state.ledger.get(&key_of(&h)).unwrap().holds(), NATIVE), 4_995_000);
    assert_eq!(net(&t.state.ledger.get(&key_of(&n)).unwrap().holds(), NATIVE), 5_000_000);
    assert!(ask(&t.member, &t.state, &call).is_err());
    assert_eq!(t.member.solana.as_ref().unwrap().digest(), genesis.digest());
    assert!(!t.member.solana.as_ref().unwrap().is_deployed_here(&program));
    // A later check of this batch sees the programs of that batch, then restores the previous view.
    t.member.runs(&before.programs);
    for (a, pre) in [(&given, &start), (&made, &first)] {
        let public = a.settlement_public().unwrap();
        a.provable(&mut t.member, &public).unwrap();
        assert!(!t.member.posted_chain().unwrap().is_deployed_here(&program));
        a.replays(&mut t.sequencer, pre, &public, &[], NonZeroU64::new(1).unwrap()).unwrap();
    }
    m.custody.as_mut().unwrap().allow_forced_public_tx = false;
    let mut disabled = Env::new(&m, None, dir.path()).unwrap();
    refuses(&mut disabled, &start, &assign);
    refuses(&mut disabled, &first, &call);
}
