// SPDX-License-Identifier: AGPL-3.0-or-later
//! A Solana key, an Ed25519 key and a tree of one-time keys each have their lamports out of a frozen vault that settled by proofs, by the programs that Lean writes: `vault_node.so` and `escape_item.so`. What the
//! verifier leaves of the one batch is laid here, so the statement is the batch's and no proof is made.

use super::*;
use crate::book::{DeskState, Env, PLAIN, PublicPart, assemble};
use crate::cli::{KeygenOptions, bootstrap_l1_with_verifier, generate_cluster_configs};
use crate::vault_program;
use dsig_solana_wire::claim_run::{book_vk, bytes, dg};
use dsig_solana_wire::ledger_run::ZERO;
use dsig_solana_wire::semvm::last_proof;
use panzk_zkvm::solana_squared::Account;
use panzk_zkvm::solana_squared::step::child::Code;
use panzk_zkvm::solana_squared::step::l1_claims::LastUpdate;
use panzk_zkvm::solana_squared::step::{Batch, Ledger, account, short};
use panzk_zkvm::vk_refine::{CircuitDesc, Gate, Wire};
use panzk_zkvm::solana_squared::evidence::VkDesc;
use panzk_zkvm::solana_squared::step::claims::vk_of;

#[test]
fn each_owner_has_theirs_out_of_a_frozen_proof_vault() {
    let dir = tempfile::tempdir().unwrap();
    let mut made = generate_cluster_configs(&KeygenOptions {
        pool: false,
        custody: true,
        execution: L1ExecutionKind::in_room(format!("open:{}", hex::encode([7; 32]))),
        max_rounds: 1,
        max_seqs: 4,
        ticket_bits: 0,
        tickets: 0,
        relays: Some(0),
        ..KeygenOptions::new(dir.path().join("net"))
    })
    .unwrap();
    let m = &mut made.manifest;
    // What keygen does for a network that names its batches' circuit alone. One that names both has one program for both.
    assert_eq!(pinned(m, [1; 32], [2; 32], || unreachable!()).unwrap(), ([2; 32], None));
    let (name, program) = pinned(m, [1; 32], [0; 32], || Ok([0x5E; 32])).unwrap();
    assert_eq!((name, program), (escape_pins(m).unwrap().circuit_id(), Some([0x5E; 32])));
    let p = m.custody.as_mut().unwrap();
    (p.batch_circuit, p.escape_circuit, p.escape_verifier) = ([1; 32], name, program);
    let p = p.clone();
    let l = bootstrap_l1_with_verifier(m, vault_program::LEAN, &made.keys_dir, Some(vault_program::LEAN)).unwrap();

    // A Solana key's own address, and the addresses of the accounts that two other keys would make.
    let (ann, signs, tree) = (Keypair::new_from_array([11; 32]), Keypair::new_from_array([12; 32]), Keys::new([13; 32]));
    let of = |vk, number| Unmade { vk, floor: None, commitment: PLAIN, number };
    let (hers, his) = (of(vk_of(&VkDesc::Signer(signs.pubkey().to_bytes())), 0), of(tree.vk(), 3));
    let all: [(Address, u64); 3] = [(ann.pubkey().to_bytes(), 12_000_000), (*bytes(&hers.address()), 5_000_000), (*bytes(&his.address()), 7_000_000)];
    for (to, n) in all {
        l.enqueue(clean::Kind::Deposit, to, n, None, &[], None).unwrap();
    }
    let mut env = Env::new(m, None, &made.keys_dir).unwrap();
    let genesis = DeskState::genesis(&env, m).unwrap();
    let s = l.observe_vault().unwrap();
    let entries = s.pending_deposits.iter().map(|d| hex::encode(d.to_entry().unwrap().to_bytes())).collect();
    let public = PublicPart { slot: 1, inbox: s.inbox, deposits: entries, prices: [1, 1, 1_000], ..PublicPart::default() };
    let a = assemble(&mut env, &genesis, &public, &[], false).unwrap();
    let frame = a.root_public_frame(&l, None).unwrap();
    let payer = l.payer().unwrap().pubkey().to_bytes();
    l.rpc.put(&[0x81; 32], &p.decider, frame.statement.to_verified_receipt(&p.batch_circuit, &[1; 32], &[2; 32], &payer).to_vec()).unwrap();
    l.settle_receipt([0x81; 32], &frame).unwrap();
    // One more comes, and no batch.
    l.enqueue(clean::Kind::Deposit, [0xA1; 32], 900_000, None, &[], None).unwrap();

    let ledger = &a.after.ledger;
    let to = [0xB0; 32];
    let opened = all.map(|(k, _)| ledger.escape(&dg(&k), SELF).unwrap().split_off(1));
    let signature = |k: &Keypair, key: &Root, to: &Address| <[u8; 64]>::from(k.sign_message(&wide(&wind_out::consent(&l.vault_address, key, to))));
    let out = |i: usize, to: Address, unmade: Option<&Unmade>, holder: Holder<'_>| l.way_out(m, &WayOut { key: dg(&all[i].0), to, opening: &opened[i], unmade, holder });
    assert!(out(0, to, None, Holder::Itself(&ann)).unwrap_err().contains("still settles"));
    l.warp_slots(m.wind_slots + 1).unwrap();

    let (reserve, had) = (l.head().unwrap().reserve, l.balance(&to).unwrap());
    // Another's key, and one that signed for somebody else.
    assert!(out(0, to, None, Holder::Itself(&signs)).is_err());
    assert!(out(1, to, Some(&hers), Holder::Signer(signature(&ann, &hers.address(), &to), ann.pubkey().to_bytes())).is_err());
    assert!(out(1, to, Some(&hers), Holder::Signer(signature(&signs, &hers.address(), &[0xE0; 32]), signs.pubkey().to_bytes())).is_err());
    assert_eq!((l.head().unwrap().frozen, l.head().unwrap().reserve), (false, reserve));

    let mut paid = 0;
    let by = |i: usize| match i {
        0 => Holder::Itself(&ann),
        1 => Holder::Signer(signature(&signs, &hers.address(), &to), signs.pubkey().to_bytes()),
        _ => Holder::OneTime(&tree),
    };
    for (i, unmade) in [None, Some(&hers), Some(&his)].into_iter().enumerate() {
        println!("{i}: {} units", out(i, to, unmade, by(i)).unwrap());
        paid += all[i].1;
        assert_eq!((l.balance(&to).unwrap(), l.head().unwrap().reserve, l.head().unwrap().frozen), (had + paid, reserve - paid, true));
        l.warp_slots(1).unwrap();
        assert!(out(i, to, unmade, by(i)).unwrap_err().contains("already paid"), "once");
    }
    // What is left is the entry that no batch took, and it goes back.
    assert_eq!(l.head().unwrap().reserve, 900_000);
    l.reclaim(3, None).unwrap();
    assert_eq!(l.head().unwrap().reserve, 0);
}

/// A vault that settles by proofs, of a network with ledgers inside it, whose counters cross by `crossing.so`: `(directory, manifest, client)`. The verifier is what lays its receipts here.
fn vault_with_a_counter(bridge: Address, counters: Address) -> (tempfile::TempDir, NetworkManifest, InMemoryLiteSvmL1) {
    let dir = tempfile::tempdir().unwrap();
    let mut made = generate_cluster_configs(&KeygenOptions {
        pool: false,
        custody: true,
        execution: L1ExecutionKind::in_room(format!("open:{}", hex::encode([7; 32]))),
        max_rounds: 1,
        max_seqs: 4,
        ticket_bits: 0,
        tickets: 0,
        relays: Some(0),
        ..KeygenOptions::new(dir.path().join("net"))
    })
    .unwrap();
    let m = &mut made.manifest;
    let (name, program) = pinned(m, [1; 32], [0; 32], || Ok([0x5E; 32])).unwrap();
    let p = m.custody.as_mut().unwrap();
    (p.batch_circuit, p.escape_circuit, p.escape_verifier, p.crossing) = ([1; 32], name, program, Some(bridge));
    let l = bootstrap_l1_with_verifier(m, vault_program::LEAN, &made.keys_dir, Some(vault_program::LEAN)).unwrap();
    let counter = std::fs::read(concat!(env!("CARGO_MANIFEST_DIR"), "/../../../dsig-v2/crates/crossing-counter-sbf/artifacts/crossing_counter.so")).expect("scripts/emit-all panzk/crossing-counter-sbf");
    if l.account(&Pubkey::new_from_array(bridge)).unwrap().is_none() {
        l.rpc.add_program(&bridge, &vault_program::crossing_of(None).unwrap().expect("scripts/emit-all solift/crossing")).unwrap();
    }
    l.rpc.add_program(&counters, &counter).unwrap();
    (dir, made.manifest, l)
}

/// The settled state is `ledger` from now on: a batch that took in the whole queue, on a receipt that the verifier's program is said to have written.
fn settled(l: &InMemoryLiteSvmL1, m: &NetworkManifest, ledger: &Ledger) {
    let h = l.head().unwrap();
    assert_eq!(ledger.inbox, h.total, "a state's root has how many entries it took in");
    let p = m.custody.as_ref().unwrap();
    let frame = l.frame_to_sign(&h, *bytes(&ledger.root()), &[], h.total, None).unwrap();
    let payer = l.payer().unwrap().pubkey().to_bytes();
    l.rpc.put(&[0x82; 32], &p.decider, frame.statement.to_verified_receipt(&p.batch_circuit, &[1; 32], &[2; 32], &payer).to_vec()).unwrap();
    l.settle_receipt([0x82; 32], &frame).unwrap();
}

/// `3 a = w` and `in + w = out`: an update of a treasury releases what three divides.
fn circuit() -> CircuitDesc {
    CircuitDesc { rows: 1, gates: vec![Gate::Mul(Wire::Wit(0), Wire::Lit(3), Wire::Wit(1)), Gate::Add(Wire::Inp, Wire::Wit(1), Wire::Out)] }
}

/// A treasury by its updates, an account under a book's key by the proofs that L1 checked, and an account of each kind in a ledger inside: each by the client's own calls, for once, with what stays in it left behind.
#[test]
fn by_steps_and_from_a_ledger_inside() {
    let (_dir, m, l) = vault_with_a_counter([0x6F; 32], [0xC0; 32]);
    let (owner, floor, name) = (Keypair::new_from_array([21; 32]), [0x33; 50], [0x44; 32]);
    let treasury = vk_of(&VkDesc::Vault { floor, circuit: circuit().digest(), owner: owner.pubkey().to_bytes() });
    // The words of a statement that no proof may choose are the key's, with the program and the circuit.
    let prover = [0x1A; 32];
    let words = |st: &Root| -> [u64; 32] { core::array::from_fn(|i| match i { 4..8 => st[i - 4], 0..4 | 10 => 70 + i as u64, _ => 0 }) };
    let book = book_vk(&last_proof::key(&HostKeccak256, &prover, &name, &words(&ZERO)));
    let released = panzk_zkvm::solana_squared::vault::commitment(1_000);
    let first = [short(&released), [8; 4]];
    let [of_treasury, of_book] = [[1; 4], [2; 4]];
    let accounts = |more: Vec<(Root, Account)>| [vec![(of_treasury, account(&treasury, &first[0])), (of_book, account(&book, &first[1]))], more].concat();

    // The ledger inside has the same two accounts, at the same addresses, and a Solana key's lamports.
    let ann = Keypair::new_from_array([11; 32]);
    let mut b = Batch::new([9; 4], &Ledger::genesis(accounts(vec![]), &[]).unwrap());
    for (k, n) in [(of_treasury, 9_000_000), (of_book, 5_000_000), (dg(ann.pubkey().as_array()), 4_000_000)] {
        b.deposit(k, n).unwrap();
    }
    let inner = b.ledger().clone();
    let code = Code { tree: [52, 5, 5, 5] };
    let at: Root = [90, 6, 6, 6];
    let mut b = Batch::new(m.step_chain().unwrap().instance(), &Ledger::genesis(accounts(vec![(at, account(&code.vk(), &inner.root()))]), &[]).unwrap());
    for (k, n) in [(of_treasury, 9_000_000), (of_book, 5_000_000), (at, 18_000_000)] {
        l.enqueue(clean::Kind::Deposit, *bytes(&k), n, None, &[], None).unwrap();
        b.deposit(k, n).unwrap();
    }
    let ledger = b.ledger().clone();
    settled(&l, &m, &ledger);
    l.warp_slots(m.wind_slots + 1).unwrap();

    let opens = |of: &Ledger, k: &Root| of.escape(k, SELF).unwrap().split_off(1);
    let top = opens(&ledger, &at);
    let below = Below { keys: vec![*bytes(&at)], way: vec![item::Down { opening: &top, program: Code::program(), tree: code.tree, inbox: inner.inbox }] };
    let vault_ = l.vault_address;
    let to = [0xB0; 32];
    l.airdrop(&to, 1_000_000).unwrap();
    let updates = |name: &Address, all: &[u64]| -> Vec<Update> {
        let mut paid = 0;
        all.iter().enumerate().map(|(i, &lamports)| {
            let (c, from) = (circuit(), 1_000 + paid);
            let shows = LastUpdate { floor: &floor, circuit: &c, settled: 1_000, paid, lamports }.data(&c.solve(from, from + lamports).unwrap()).unwrap();
            paid += lamports;
            let message = wide(&item::release(name, &of_treasury, &to, from, from + lamports, i + 1 == all.len())).to_vec();
            Update { signature: <[u8; 64]>::from(owner.sign_message(&message)), by: owner.pubkey().to_bytes(), message, shows, lamports }
        }).collect()
    };
    // What the program of last proofs leaves of each leg.
    let head = l.head().unwrap();
    let legs = |name: &Address, seed: u8, all: &[u64]| -> Vec<Leg> {
        let mut before = first[1];
        all.iter().enumerate().map(|(i, &lamports)| {
            let after = [100 + i as u64; 4];
            let tx = item::exit_tx(name, &of_book, &to, i + 1 == all.len());
            let nonce = ledger.get(&of_book).unwrap().as_vk().unwrap().nonce + i as u64;
            let st = wind_out::leg_named(&tx, name, &of_book, &book, &before, &after, lamports, nonce, inner_or(name == &vault_, &ledger, &inner).slot + (head.slot - head.last_settle));
            let mut d = vec![0u8; 500];
            d[..8].copy_from_slice(&last_proof::CHECKED.to_le_bytes());
            d[8..40].copy_from_slice(&[0x44; 32]);
            d[136..392].copy_from_slice(&words(&st).iter().flat_map(|w| w.to_le_bytes()).collect::<Vec<u8>>());
            let checked = [seed + i as u8; 32];
            l.rpc.put(&checked, &prover, d).unwrap();
            before = after;
            Leg { checked, after, lamports, slot: head.slot }
        }).collect()
    };
    let out = |key: Root, of: &Ledger, below: Option<&Below<'_>>, holder: Holder<'_>| l.way_out_along(
        &m, &WayOut { key, to, opening: &opens(of, &key), unmade: None, holder },
        below.map_or(&[], |b| b.keys.as_slice()), below.map_or(&[], |b| b.way.as_slice()),
    );
    let inside = crossing::name_along(&vault_, &below.keys);

    // What is signed for one ledger is not for the other, and one that is stopped leaves nothing behind it.
    assert!(out(of_treasury, &inner, Some(&below), Holder::Updates(&updates(&vault_, &[300]))).is_err());
    assert!(out(of_treasury, &ledger, None, Holder::Updates(&updates(&inside, &[300]))).is_err());
    // A last step that is not signed as one.
    let mut short = updates(&vault_, &[300, 600]);
    short.pop();
    assert!(out(of_treasury, &ledger, None, Holder::Updates(&short)).is_err());
    assert!(out(of_treasury, &ledger, None, Holder::Updates(&[])).is_err());
    let had = l.balance(&to).unwrap();
    assert_eq!(had, 1_000_000);

    let (here, there) = (updates(&vault_, &[3_000_000, 1_500_000]), updates(&inside, &[6_000_000, 3_000_000]));
    let (mine, theirs) = (legs(&vault_, 0xA0, &[0, 5_000_000]), legs(&inside, 0xA8, &[2_000_000, 1_000_000]));
    let mut paid = 0;
    let mut leaves = |what: &str, n: u64, go: &dyn Fn() -> Result<u64, String>| {
        println!("{what}: {} units", go().unwrap());
        paid += n;
        assert_eq!(l.balance(&to).unwrap(), had + paid, "{what}");
        l.warp_slots(1).unwrap();
        assert!(go().unwrap_err().contains("already paid"), "{what}: once");
        assert_eq!(l.balance(&to).unwrap(), had + paid, "{what}");
    };
    leaves("a treasury, of which half stays", 4_500_000, &|| out(of_treasury, &ledger, None, Holder::Updates(&here)));
    leaves("a book's account", 5_000_000, &|| out(of_book, &ledger, None, Holder::Legs(&mine)));
    leaves("a treasury inside", 9_000_000, &|| out(of_treasury, &inner, Some(&below), Holder::Updates(&there)));
    leaves("a book's account inside, of which part stays", 3_000_000, &|| out(of_book, &inner, Some(&below), Holder::Legs(&theirs)));
    leaves("a Solana key's inside", 4_000_000, &|| out(dg(ann.pubkey().as_array()), &inner, Some(&below), Holder::Itself(&ann)));
    // What stays is in the vault for good: 4,500,000 of the one treasury and 2,000,000 of the account inside.
    assert_eq!(l.head().unwrap().reserve, 6_500_000);
}

fn inner_or<'a>(top: bool, ledger: &'a Ledger, inner: &'a Ledger) -> &'a Ledger {
    if top { ledger } else { inner }
}

/// The account of a program goes down through `crossing.so`, its ledger settles it as something else, the vault dies, and the client brings it home: the last state's bytes, at its own address, for its program to fetch.
#[test]
fn a_programs_account_comes_home_out_of_a_frozen_proof_vault() {
    counter_home(false);
}

#[test]
fn a_programs_account_comes_home_from_a_child() {
    counter_home(true);
}

fn counter_home(child: bool) {
    // Where the counter's program looks for the bridge.
    let (bridge, counters) = ([97; 32], [0xC0; 32]);
    let (_dir, m, l) = vault_with_a_counter(bridge, counters);
    let (cross, program, payer) = (Pubkey::new_from_array(bridge), Pubkey::new_from_array(counters), l.payer().unwrap());
    let (k, alice) = (Keypair::new_from_array([0x61; 32]), Keypair::new_from_array([0x62; 32]));
    let count = |n: u64| [alice.pubkey().as_ref(), &n.to_le_bytes()].concat();
    let find = |seeds: &[&[u8]]| Pubkey::find_program_address(seeds, &cross).0;
    let send = |program_id: Pubkey, accounts: Vec<AccountMeta>, data: Vec<u8>, who: &[&Keypair]| {
        let all = [&[payer][..], who].concat();
        l.send(&[Instruction { program_id, accounts, data }], &all, HEAVY_UNITS).unwrap()
    };
    const HELD: u64 = 5_000_000;
    l.send(&[solana_system_interface::instruction::create_account(&payer.pubkey(), &k.pubkey(), HELD, 40, &program)], &[payer, &k], CALL_UNITS).unwrap();
    let by = AccountMeta::new_readonly(alice.pubkey(), true);
    [0, 3].into_iter().for_each(|n| { send(program, vec![rw(k.pubkey()), by.clone()], vec![n], &[&alice]); });

    // The mint of the vault's tickets, the record that this program's accounts cross, and an account for tickets.
    let authority = load_solana_keypair(_dir.path().join("net/keys/authority.key")).unwrap();
    let (mint, mover, shell) = (find(&[crossing::TICKET_SEED, &l.vault_address]), find(&[crossing::MOVER_SEED, &l.vault_address, &counters]), find(&[crossing::SHELL_SEED, k.pubkey().as_ref()]));
    let loader = Pubkey::from_str_const("BPFLoaderUpgradeab1e11111111111111111111111");
    let code = Pubkey::find_program_address(&[&counters], &loader).0;
    l.airdrop(&authority.pubkey().to_bytes(), 1_000_000_000).unwrap();
    let whose = |accounts: Vec<AccountMeta>, op: u8| l.send(&[Instruction { program_id: cross, accounts, data: vec![op] }], &[&authority], HEAVY_UNITS).unwrap();
    whose(vec![signer(&authority), ro(l.vault()), rw(mint), ro(SYSTEM), ro(TOKEN)], crossing::OPEN);
    whose(vec![signer(&authority), ro(l.vault()), rw(mover), ro(program), ro(code), ro(SYSTEM)], crossing::MOVER);
    let tickets = [0xA7; 32];
    let mut held = vec![0u8; 165];
    held[..32].copy_from_slice(mint.as_ref());
    held[32..64].copy_from_slice(payer.pubkey().as_ref());
    held[108] = 1;
    l.rpc.put(&tickets, TOKEN.as_array(), held).unwrap();

    let (signs, bump) = Pubkey::find_program_address(&[crossing::SIGNER_SEED], &program);
    let accounts = vec![rw(k.pubkey()), ro(signs), signer(payer), rw(shell), ro(l.vault()), ro(mover), ro(SYSTEM), ro(SYSTEM), ro(cross), by];
    send(program, accounts, [&b"SSQcross"[..], &[0, bump]].concat(), &[&alice]);
    let entry = |i: u64| l.pda(&[vault::INBOX_V3_SEED, &l.vault_address, &i.to_le_bytes()]);
    let reserve = l.pda(&[vault::RESERVE_V3_SEED, &l.vault_address, mint.as_ref()]);
    let accounts = vec![
        signer(payer), rw(k.pubkey()), rw(shell), rw(l.vault()), rw(entry(0)), rw(entry(1)), ro(SYSTEM), rw(mint), rw(Pubkey::new_from_array(tickets)), rw(reserve), ro(TOKEN), ro(l.program()),
    ];
    send(cross, accounts, vec![crossing::SEND], &[]);

    // In the ledger it counted to 9 and paid two lamports. A departure is two entries of the queue, and one account.
    let key = dg(k.pubkey().as_array());
    let mark = 1;
    let mut genesis = Ledger::genesis(vec![], &[]).unwrap();
    genesis.inbox = 1;
    let mut b = Batch::new(m.step_chain().unwrap().instance(), &genesis);
    b.arrive(key, HELD - 2, [1; 4], crossing::marked(mark, &counters, &count(9))).unwrap();
    let child_key = [90, 6, 6, 6];
    let code = Code { tree: [52, 5, 5, 5] };
    let gone: [u8; 96] = [&bytes(&child_key)[..], &counters, bytes(&crossing::marked(mark, &counters, &count(3)))].concat().try_into().unwrap();
    let above = Ledger::genesis(vec![
        (key, Account::Svm { lamports: 0, token: None, data: wide(&crossing::marked(mark, &crossing::BELOW, &gone)) }),
        (child_key, account(&code.vk(), &b.ledger().root())),
    ], &[]).unwrap();
    let mut parent = Batch::new(m.step_chain().unwrap().instance(), &above);
    parent.deposit(child_key, HELD).unwrap();
    let mut top = parent.ledger().clone();
    top.inbox = 2;
    settled(&l, &m, if child { &top } else { b.ledger() });
    l.warp_slots(m.wind_slots + 1).unwrap();

    let (at, opening) = (k.pubkey().to_bytes(), b.ledger().escape(&key, SELF).unwrap().split_off(1));
    let home = |to: Address, n: u64| {
        let data = count(n);
        let child_opening = top.escape(&child_key, SELF).unwrap().split_off(1);
        let parent = top.escape(&key, SELF).unwrap().split_off(1);
        let below = Below { keys: vec![*bytes(&child_key)], way: vec![item::Down { opening: &child_opening, program: Code::program(), tree: code.tree, inbox: b.ledger().inbox }] };
        let holder = if child {
            Holder::Home { number: mark, owner: counters, data: &data, parent: &parent, gone: std::slice::from_ref(&gone), openings: std::slice::from_ref(&opening) }
        } else { Holder::Guest { number: mark, owner: counters, data: &data } };
        l.way_out_along(&m, &WayOut { key, to, opening: &opening, unmade: None, holder },
            if child { &below.keys } else { &[] }, if child { &below.way } else { &[] })
    };
    assert!(home([0xB0; 32], 9).is_err(), "to its own address");
    assert!(home(at, 3).is_err(), "as it left, which it is no more");
    println!("a program's account: {} units", home(at, 9).unwrap());
    let there = l.account(&shell).unwrap().unwrap().data;
    assert_eq!((there[crossing::S_PHASE], &there[crossing::S_DATA..]), (crossing::HOME, &count(9)[..]));
    l.warp_slots(1).unwrap();
    assert!(home(at, 9).unwrap_err().contains("already paid"), "once");
    // Its program has it.
    let me = payer.pubkey();
    send(program, vec![rw(k.pubkey()), ro(signs), rw(shell), rw(me), rw(me), ro(cross)], [&b"SSQcross"[..], &[1, bump]].concat(), &[]);
    let a = l.account(&k.pubkey()).unwrap().unwrap();
    assert_eq!((a.owner, a.data, a.lamports), (counters, count(9), HELD - 2));
}

/// Run the command against the saved light-client output. An incorrect display
/// amount, token quantity or destination must fail before the first payment.
#[test]
fn command_pays_the_spl_owner_once() {
    use crate::ops::leaving::{By, leave};
    let (dir, m, l) = vault_with_a_counter([0x6F; 32], [0xC0; 32]);
    let owner = Keypair::new_from_array([21; 32]);
    let address = Pubkey::new_from_array([0x41; 32]);
    let key = dg(address.as_ref());
    let mut raw = [0u8; 165];
    raw[..32].fill(7);
    raw[32..64].copy_from_slice(owner.pubkey().as_ref());
    raw[108] = 1;
    let x = dsig_field::keccak::digest50_framed(b"solana-squared.account/v1", &[&dsig_solana_wire::claim_run::TOKEN, &[0], &raw]);
    let a = Account::Svm { lamports: 0, token: Some((1, 11)), data: wide(&short(&x)) };
    let mut batch = Batch::new(m.step_chain().unwrap().instance(), &Ledger::genesis(vec![(key, a)], &[]).unwrap());
    let amount = 5_000_000;
    l.enqueue(clean::Kind::Deposit, address.to_bytes(), amount, None, &[], None).unwrap();
    batch.deposit(key, amount).unwrap();
    let ledger = batch.ledger();
    settled(&l, &m, ledger);
    l.warp_slots(m.wind_slots + 1).unwrap();
    let input = |n: u64| serde_json::json!({
        "lamports": n.to_string(), "account_hex": hex::encode(ledger.get(&key).unwrap().to_bytes()),
        "escape": { "self": hex::encode(ledger.escape(&key, SELF).unwrap()) }
    });
    let signer = dir.path().join("owner.key");
    let file = dir.path().join("token.raw");
    std::fs::write(&signer, [21u8; 32]).unwrap();
    std::fs::write(&file, raw).unwrap();
    let by = By { signer_key: Some(&signer), spl_account: Some(&file), ..Default::default() };
    let go = |n, to| leave(&m, &l, address, to, by, None, Some(&input(n)));
    let had = l.balance(owner.pubkey().as_array()).unwrap();
    assert!(go(amount + 1, None).unwrap_err().contains("amount"));
    assert!(go(amount, Some(address)).unwrap_err().contains("signing SPL owner"));
    assert!(go(amount, None).unwrap_err().contains("quantity"));
    assert_eq!(l.balance(owner.pubkey().as_array()).unwrap(), had);
    raw[64..72].copy_from_slice(&11u64.to_le_bytes());
    std::fs::write(&file, raw).unwrap();
    go(amount, Some(owner.pubkey())).unwrap();
    assert!(go(amount, None).unwrap_err().contains("already paid"));
    assert_eq!(l.balance(owner.pubkey().as_array()).unwrap(), had + amount);
}

/// Exercise the command's path constructor and the child counter with an SPL
/// owner different from both the fee payer and the token account address.
#[test]
fn command_pays_the_spl_owner_below_once() {
    use crate::ops::leaving::{By, Inside, leave};
    let (dir, mut m, l) = vault_with_a_counter([0x6F; 32], [0xC0; 32]);
    let code = Code { tree: [52, 5, 5, 5] };
    let L1ExecutionKind::L1ZkProof { tree, .. } = &mut m.execution else { unreachable!() };
    *tree = Some(hex::encode(bytes(&code.tree)));
    let owner = Keypair::new_from_array([61; 32]);
    let address = Pubkey::new_from_array([0x46; 32]);
    let key = dg(address.as_ref());
    let mut raw = [0u8; 165];
    raw[..32].fill(7);
    raw[32..64].copy_from_slice(owner.pubkey().as_ref());
    raw[108] = 1;
    let x = dsig_field::keccak::digest50_framed(b"solana-squared.account/v1", &[&dsig_solana_wire::claim_run::TOKEN, &[0], &raw]);
    let a = Account::Svm { lamports: 0, token: Some((1, 11)), data: wide(&short(&x)) };
    let mut b = Batch::new([9; 4], &Ledger::genesis(vec![(key, a)], &[]).unwrap());
    let amount = 5_000_000;
    b.deposit(key, amount).unwrap();
    let first = crate::below::Kept { batches: 1, ledger: b.ledger().clone(), below: Default::default() };
    let child = [90, 6, 6, 6];
    let mut top = Batch::new(m.step_chain().unwrap().instance(), &Ledger::genesis(vec![(child, account(&code.vk(), &first.ledger.root()))], &[]).unwrap());
    l.enqueue(clean::Kind::Deposit, *bytes(&child), amount, None, &[], None).unwrap();
    top.deposit(child, amount).unwrap();
    settled(&l, &m, top.ledger());
    l.warp_slots(m.wind_slots + 1).unwrap();
    let inside = Inside::of(&m, &[*bytes(&child)], &first, top.ledger().escape(&child, SELF).unwrap().split_off(1)).unwrap();
    let signer = dir.path().join("owner.key");
    let file = dir.path().join("token.raw");
    raw[64..72].copy_from_slice(&11u64.to_le_bytes());
    std::fs::write(&signer, [61u8; 32]).unwrap();
    std::fs::write(&file, raw).unwrap();
    let by = By { signer_key: Some(&signer), spl_account: Some(&file), ..Default::default() };
    let go = |to| leave(&m, &l, address, to, by, Some(&inside), None);
    let had = l.balance(owner.pubkey().as_array()).unwrap();
    assert!(go(Some(address)).unwrap_err().contains("signing SPL owner"));
    assert_eq!(l.balance(owner.pubkey().as_array()).unwrap(), had);
    go(None).unwrap();
    assert!(go(None).unwrap_err().contains("already paid"));
    assert_eq!(l.balance(owner.pubkey().as_array()).unwrap(), had + amount);
    assert_eq!(l.head().unwrap().reserve, 0);
}

#[test]
fn command_pays_a_program_key_with_and_without_a_floor() {
    use crate::ops::leaving::{By, leave};
    use dsig_field::keccak::digest50_framed;
    let (dir, m, l) = vault_with_a_counter([0x6F; 32], [0xC0; 32]);
    let owner = Keypair::new_from_array([21; 32]).pubkey().to_bytes();
    let code = [&[4, 1][..], &5u64.to_le_bytes(), &[0, 0, 4, 0, 0, 1], &5u64.to_le_bytes()].concat();
    let prog = digest50_framed(b"panzk.vk-refine.program", &[&code]);
    let circuit = [0x32; 50];
    let vk = vk_of(&VkDesc::Program { prog, circuit, owner });
    let cm = short(&panzk_zkvm::solana_squared::vault::commitment(9));
    let plain = account(&vk, &cm);
    let mut floor = plain.clone();
    if let Account::Vk(v) = &mut floor { v.floor = Some(wide(&[6; 4])); }
    let keys = [[81; 4], [82; 4]];
    let mut batch = Batch::new(m.step_chain().unwrap().instance(), &Ledger::genesis(vec![(keys[0], plain), (keys[1], floor)], &[]).unwrap());
    for k in keys {
        l.enqueue(clean::Kind::Deposit, *bytes(&k), 5_000_000, None, &[], None).unwrap();
        batch.deposit(k, 5_000_000).unwrap();
    }
    let ledger = batch.ledger();
    settled(&l, &m, ledger);
    l.warp_slots(m.wind_slots + 1).unwrap();
    let to = Pubkey::new_from_array([0xA4; 32]);
    let signer = dir.path().join("owner.key");
    let file = dir.path().join("program.json");
    std::fs::write(&signer, [21u8; 32]).unwrap();
    let by = By { signer_key: Some(&signer), program_key: Some(&file), ..Default::default() };
    for (i, k) in keys.iter().enumerate() {
        let input = serde_json::json!({
            "lamports": "5000000", "account_hex": hex::encode(ledger.get(k).unwrap().to_bytes()),
            "escape": { "self": hex::encode(ledger.escape(k, SELF).unwrap()) }
        });
        let go = || leave(&m, &l, Pubkey::new_from_array(*bytes(k)), Some(to), by, None, Some(&input));
        let write = |v| std::fs::write(&file, serde_json::to_vec(&v).unwrap()).unwrap();
        write(serde_json::json!({"program":hex::encode([0; 50]), "circuit":hex::encode(circuit)}));
        assert!(go().is_err());
        write(if i == 0 { serde_json::json!({"program":hex::encode(prog), "circuit":hex::encode(circuit)}) }
            else { serde_json::json!({"code":hex::encode(&code), "circuit":hex::encode(circuit), "state":9}) });
        let had = l.balance(to.as_array()).unwrap();
        go().unwrap();
        assert!(go().unwrap_err().contains("already paid"));
        assert_eq!(l.balance(to.as_array()).unwrap(), had + 5_000_000);
    }
}
