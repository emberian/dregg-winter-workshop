// SPDX-License-Identifier: AGPL-3.0-or-later
//! A program's account that came down from Solana, on the instance: the program that was deployed there runs on it here, by the same bytes, and
//! gives it back (Lean `PanZk.Zkvm.AccountHomes`). The program is `crossing-counter-sbf`.

use std::collections::BTreeMap;

use dsig_binfield::BinZkProfile;
use dsig_solana_wire::crossing::{SIGNER_SEED, marked, sealed, strict_elf};
use dsig_solana_wire::ledger_run::{ACCOUNT, Crossing, EMPTY_DATA};
use ed25519_dalek::{Signer as _, SigningKey};

use panzk_zkvm::solana_squared::evidence::{Address, BRIDGE_PROGRAM, Chain, Instruction, Marks, StepChain, World, message, message_accounts, release_data, step_account_of};
use panzk_zkvm::solana_squared::step::claims::{Claim, ClaimBundle, EvItem, discharge, solana_transaction};
use panzk_zkvm::solana_squared::step::{self, Root, Transaction, l1_claims, wide};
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
    let (transaction, proof, after) = solana_transaction(&chain, m.clone(), vec![by.sign(&m).to_bytes()], before.clone(), &marks, Vec::new(), [3; 32])?;
    let old = |k: &Root| before.iter().find(|a| step::short(&solana_key(&a.pubkey)) == *k).map(|a| step_account_of(a, &marks).unwrap());
    let writes = transaction.writes.iter().map(|(key, new)| EvItem::Write { key: *key, old: old(key), new: new.clone() });
    let items = writes.chain(transaction.exits.iter().map(|x| EvItem::Exit(*x))).collect();
    let claims = [Claim::Evidence { tx: transaction.digest(), slot: 4, fee: transaction.fee, items }];
    let proofs = [proof];
    discharge(&world, &of, &claims, &ClaimBundle { proofs: proofs.to_vec(), pq: None })?;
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
