// SPDX-License-Identifier: AGPL-3.0-or-later
//! Actual wallet signing code, three on-chain consent runs, escape_item.so and vault_node.so.
//! Only the starting ledger is a fixture. No proof, signature, receipt or counter is installed.
use super::*;
use dsig_solana_wire::escape_item::port::{Exit, key};
use dsig_solana_wire::ledger_run::{KEY_DEPTH, LEG_KEYS, home_of};

type Root = Dg;
fn h(x: Dg, y: Dg) -> Dg { compress(&x, &y) }

#[allow(dead_code)]
#[path = "../../../../../panzk/crates/panzk-orders/src/solana_squared/step/keys.rs"]
pub(super) mod step;

fn ix(program_id: Address, accounts: Vec<AccountMeta>, data: Vec<u8>) -> Instruction {
    Instruction { program_id, accounts, data }
}

/// Enforce the packet limit including the payer signature, even on a permissive simulator.
pub(super) fn submit(n: &mut Net, ops: Vec<Instruction>) -> Sent {
    n.svm.expire_blockhash();
    let limit = ix(Address::from_str_const("ComputeBudget111111111111111111111111111111"), vec![],
        [&[2u8][..], &1_400_000u32.to_le_bytes()].concat());
    let all: Vec<_> = std::iter::once(limit).chain(ops).collect();
    let tx = Transaction::new_signed_with_payer(&all, Some(&n.payer.pubkey()), &[&n.payer], n.svm.latest_blockhash());
    assert_eq!(tx.signatures.len(), 1);
    let size = wincode::serialize(&tx).unwrap().len();
    assert!(size <= 1232, "{size} bytes");
    n.svm.send_transaction(tx).map(|m| {
        if all.len() > 2 { println!("{}+{}: {size} bytes, {} CU", all[1].data[0], all[2].data[0], m.compute_units_consumed); }
        m.compute_units_consumed
    }).map_err(|e| {
        let said = format!("{:?}", e.err);
        let code = said.split("Custom(").nth(1).and_then(|t| t.split(')').next()?.parse::<u32>().ok()).map(|n| n - 1);
        assert!(code.is_some(), "{said}: {:?}", e.meta.logs);
        code
    })
}

pub(super) fn vault(n: &Net) -> v::VaultV3 { v::VaultV3::from_bytes(&n.data(&n.vault)).unwrap() }

/// Latch the freeze without depending on somebody else's exit or leaving a deposit.
pub(super) fn freeze(n: &mut Net) {
    let before = vault(n);
    assert!(!before.frozen);
    let me = n.payer.pubkey().to_bytes();
    let v = n.vault.to_bytes();
    let entry = Address::find_program_address(&[v::INBOX_V3_SEED, &v, &before.inbox_seq.to_le_bytes()], &VAULT_PROGRAM).0;
    let post = ix(VAULT_PROGRAM, metas(&v::enqueue_sol_v3_accounts(me, v, entry.to_bytes(), [0; 32])),
        v::encode_enqueue_v3(&[0; 32], 0, &me, &me, 0, 0, &[]).to_vec());
    let reclaim = ix(VAULT_PROGRAM, metas(&v::reclaim_unconsumed_sol_v3_accounts(v, entry.to_bytes(), me)),
        v::encode_reclaim_unconsumed_inbox_v3().to_vec());
    submit(n, vec![post, reclaim]).unwrap();
    let after = vault(n);
    assert!(after.frozen);
    assert_eq!((after.state_root, after.sol_reserve, after.consumed_seq), (before.state_root, before.sol_reserve, before.consumed_seq));
    assert_eq!(n.lamports(&entry), 0);
}

#[test]
fn port_probe_distinguishes_an_unknown_instruction_before_signing() {
    let n = Net::frozen(&[notes()]);
    let me = n.payer.pubkey();
    let probe = |op: u8| {
        let ix = ix(PROGRAM, vec![signer(me)], vec![op]);
        let mut tx = Transaction::new_signed_with_payer(&[ix], Some(&me), &[&n.payer], n.svm.latest_blockhash());
        tx.signatures[0] = Default::default();
        let refused = n.svm.clone().with_sigverify(false).simulate_transaction(tx).unwrap_err();
        format!("{:?}", refused.err)
    };
    assert_eq!(probe(255), "InstructionError(0, Custom(9))");
    assert_eq!(probe(item::port::PORT), "InstructionError(0, Custom(1411))");
    assert!(!vault(&n).frozen);
}

#[test]
fn latch_before_signing() {
    let mut n = Net::frozen(&[notes()]);
    freeze(&mut n);
}

pub(super) fn buffer(n: &mut Net, body: &[u8]) -> Address {
    let me = n.payer.pubkey();
    n.salt += 1;
    let buf = Address::find_program_address(&[item::BUFFER_SEED, me.as_ref(), &n.salt.to_le_bytes()], &PROGRAM).0;
    for (i, part) in body.chunks(850).enumerate() {
        let data = item::buffer_data(n.salt, body.len() as u32, (i * 850) as u32, part);
        submit(n, vec![ix(PROGRAM, vec![signer(me), rw(buf), ro(SYSTEM)], data)]).unwrap();
    }
    buf
}

pub(super) fn run(n: &mut Net, e: &Exit<'_>, k: &step::Keys, instance: Address, finish: bool) -> Address {
    let me = n.payer.pubkey();
    let m = consent(instance.as_array(), &e.scope, &e.payee);
    assert!(k.sign(LAST_KEY, &m).is_none() && k.sign_change(LAST_KEY, &m).is_none());
    let s = step::Signature::from_bytes(&k.sign_last(&m).to_bytes()).unwrap();
    assert!(step::sig_ok(&k.vk(), LAST_KEY, &m, &s));
    n.salt += 1;
    let run = Address::find_program_address(&[b"SSQRUN01", instance.as_ref(), me.as_ref(), &n.salt.to_le_bytes()], &PROGRAM).0;
    let open = item::consent_data(n.salt, instance.as_array(), &e.scope, &k.vk(), &e.payee, s.salt, 0);
    submit(n, vec![ix(PROGRAM, vec![signer(me), rw(run), ro(SYSTEM)], open)]).unwrap();
    let posts = vec![signer(me), rw(run)];
    for some in s.shown.chunks(24) {
        let data = [&[item::CONSENT_ITEMS, SHOWN, some.len() as u8][..], &le(some.as_flattened())].concat();
        submit(n, vec![ix(PROGRAM, posts.clone(), data)]).unwrap();
    }
    if finish {
        let path = [&[item::CONSENT_ITEMS, KEY_PATH][..], &le(s.path.as_flattened())].concat();
        submit(n, vec![ix(PROGRAM, posts, path)]).unwrap();
    }
    run
}

pub(super) fn issue(n: &mut Net, e: &Exit<'_>, buf: Address, runs: [Address; 3]) -> Instruction {
    let me = n.payer.pubkey();
    n.salt += 1;
    let receipt = Address::find_program_address(&[ACCOUNT_SEED, me.as_ref(), &n.salt.to_le_bytes()], &PROGRAM).0;
    let id = account_id(&H, &e.account);
    assert_eq!(e.share().id(&H), Some(id));
    let pda = |tag: &[u8], name: &[u8]| Address::find_program_address(&[tag, n.vault.as_ref(), &n.root, name], &PROGRAM).0;
    let share = pda(item::SHARE_SEED, &id);
    let count = pda(item::COUNT_SEED, bytes(&e.account));
    let mut a = vec![signer(me), rw(receipt), ro(SYSTEM), ro(buf), ro(n.vault), rw(share), rw(count)];
    a.extend(runs.map(ro));
    ix(PROGRAM, a, e.data(n.salt, &pins()))
}

pub(super) fn pay(n: &Net, issue: &Instruction, id: [u8; 32], dest: Address) -> Instruction {
    let used = Address::find_program_address(&[b"SSQESCAP", n.vault.as_ref(), &id], &VAULT_PROGRAM).0;
    let a = v::escape_frozen_sol_v3_accounts(n.payer.pubkey().to_bytes(), n.vault.to_bytes(), issue.accounts[1].pubkey.to_bytes(), used.to_bytes(), dest.to_bytes(), [0; 32]);
    ix(VAULT_PROGRAM, metas(&a), v::encode_escape_frozen_v3().to_vec())
}

#[test]
fn three_devices_exit_once_at_the_fixed_payee() {
    let devices = [21, 22, 23].map(|i| step::Keys::new([i; 32]));
    let [a, b, c] = devices.each_ref().map(step::Keys::vk);
    let terms = [[11; 4], a, b, c, dg(TO.as_ref()), [3, 1, 3, 9], [20, 40, 7, 9]];
    let vk = key(&terms);
    let first = chain_from(ZERO, &[[13; 4], ZERO, ZERO, ZERO]);
    let account = home_of(&vk, None, &first, 0);
    // Live leaves exhausted, wallet frozen and lifetime drawdown used up.
    // The words that the live program does not read are not zero here, in the policy and in the state: that is no reason to keep the money.
    let state = [[14; 4], [4, 24, 40, 5], [1, 2, 3, 4], [1, 1, 1, 1]];
    let cm = chain_from(ZERO, &state);
    let rec = [account, vk, [5, LEG_KEYS, 0, 0], ZERO, cm, [1, HELD, 0, 0]];
    let records = [rec];
    let mut n = Net::at_state(registered_state_at(&records, [2; 4], 0));
    let (v, root, opening) = (n.vault, n.root, n.opened[0].clone());
    let e = Exit::open(v.as_array(), &root, 0, &opening, terms, state).unwrap();
    assert_eq!((e.account, e.vk, e.commitment, e.nonce, e.lamports, e.slot), (account, vk, cm, LEG_KEYS, HELD, SLOT));
    assert_eq!(e.message, consent(v.as_array(), &e.scope, TO.as_array()));
    assert!(Exit::open(v.as_array(), &root, 1, &opening, terms, state).is_err());
    let mut wrong = state;
    wrong[2][3] ^= 1;
    assert!(Exit::open(v.as_array(), &root, 0, &opening, terms, wrong).is_err());

    let buf = buffer(&mut n, &e.payload());
    let early = issue(&mut n, &e, buf, [SYSTEM; 3]);
    assert_eq!(submit(&mut n, vec![early]), Err(Some(1760)));
    freeze(&mut n);
    let runs = devices.each_ref().map(|k| run(&mut n, &e, k, v, true));
    let good = issue(&mut n, &e, buf, runs);
    let count = good.accounts[6].pubkey;
    let share = good.accounts[5].pubkey;
    let refuse = |n: &mut Net, op: Instruction, err| {
        assert_eq!(submit(n, vec![op]), Err(Some(err)));
        assert!(n.data(&count).is_empty() && n.data(&share).is_empty());
    };
    for i in 0..3 {
        let mut duplicate = good.clone();
        duplicate.accounts[7 + i] = ro(runs[(i + 1) % 3]);
        refuse(&mut n, duplicate, 889);
    }
    for (foreign, done, err) in [(v, true, 889), (EVE, true, 887), (v, false, 886)] {
        let k = step::Keys::new([if !done { 26 } else if foreign == v { 24 } else { 25 }; 32]);
        let mut wrong = good.clone();
        wrong.accounts[9] = ro(run(&mut n, &e, &k, foreign, done));
        refuse(&mut n, wrong, err);
    }
    // These are genuine signatures by the three right devices, but the
    // authenticated root is different. Replay only the identical signed word.
    let mut later = Net::at_state(registered_state_at(&records, [3; 4], 0));
    freeze(&mut later);
    let newer = Exit::open(v.as_array(), &later.root, 0, &opening, terms, state);
    assert!(newer.is_err(), "the old opening cannot open a different root");
    let updated = later.opened[0].clone();
    let newer = Exit::open(v.as_array(), &later.root, 0, &updated, terms, state).unwrap();
    assert_ne!(newer.message, e.message);
    let old_runs = devices.each_ref().map(|k| run(&mut later, &e, k, v, true));
    let later_buf = buffer(&mut later, &newer.payload());
    let stale = issue(&mut later, &newer, later_buf, old_runs);
    assert_eq!(submit(&mut later, vec![stale]), Err(Some(888)));
    let mut missing = good.clone();
    missing.accounts.pop();
    refuse(&mut n, missing, 1410);
    // Pin bytes, destination, whole amount and commitment selector.
    let to = 82 + item::PINS;
    for (at, err) in [(82, 1704), (to, 1755), (to + 32, 1413), (to + 72, 1758)] {
        let mut wrong = good.clone();
        wrong.data[at] ^= 1;
        refuse(&mut n, wrong, err);
    }
    for (at, err) in [(96 + 72, 341), (opening.len() + 32, 1757), (opening.len() + 224, 1758)] {
        let mut body = e.payload();
        body[at] ^= 1;
        let mut wrong = good.clone();
        wrong.accounts[3] = ro(buffer(&mut n, &body));
        refuse(&mut n, wrong, err);
    }

    let mut zero = good.clone();
    zero.data[to..to + 32].fill(0);
    refuse(&mut n, zero, 1411);
    let mut duplicate_keys = e.payload();
    duplicate_keys[opening.len() + 64..opening.len() + 96].copy_from_slice(bytes(&a));
    let mut wrong = good.clone();
    wrong.accounts[3] = ro(buffer(&mut n, &duplicate_keys));
    refuse(&mut n, wrong, 1754);
    let id = account_id(&H, &account);
    let before = (n.lamports(&v), n.lamports(&TO), vault(&n).sol_reserve);
    let misdirect = pay(&n, &good, id, EVE);
    assert_eq!(submit(&mut n, vec![good.clone(), misdirect]), Err(Some(722)));
    assert!(n.data(&count).is_empty() && n.data(&share).is_empty());
    let competitor = issue(&mut n, &e, buf, runs);
    let pay_once = pay(&n, &good, id, TO);
    let pay_again = pay(&n, &competitor, id, TO);
    submit(&mut n, vec![good.clone(), pay_once.clone()]).unwrap();
    assert_eq!(submit(&mut n, vec![competitor.clone(), pay_again]), Err(Some(22)));
    assert_eq!(submit(&mut n, vec![pay_once]), Err(Some(22)));
    // Nor for another payer, with a buffer, runs and a receipt of its own.
    let other_payer = Keypair::new_from_array([77; 32]);
    n.svm.airdrop(&other_payer.pubkey(), 1 << 36).unwrap();
    let first_payer = std::mem::replace(&mut n.payer, other_payer);
    let buf2 = buffer(&mut n, &e.payload());
    let runs2 = devices.each_ref().map(|k| run(&mut n, &e, k, v, true));
    let theirs = issue(&mut n, &e, buf2, runs2);
    let pay_theirs = pay(&n, &theirs, id, TO);
    assert_eq!(submit(&mut n, vec![theirs, pay_theirs]), Err(Some(22)));
    n.payer = first_payer;
    // A receipt may be re-created after a crash. Its nullifier and counter survive.
    n.close(good.accounts[1].pubkey);
    submit(&mut n, vec![competitor.clone()]).unwrap();
    assert_eq!(n.escape(competitor.accounts[1].pubkey, &id, &TO), Err(Some(22)));
    assert_eq!(&n.data(&count)[8..], &HELD.to_le_bytes());
    assert_eq!((n.lamports(&v), n.lamports(&TO), vault(&n).sol_reserve), (before.0 - HELD, before.1 + HELD, before.2 - HELD));
    assert_eq!(vault(&n).state_root, root);
}
