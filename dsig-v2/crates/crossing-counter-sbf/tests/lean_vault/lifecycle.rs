// SPDX-License-Identifier: AGPL-3.0-or-later
//! One vault from its opening to its end, with every part of the program: deposits, an order from another chain, an account that goes down and comes home, a batch settled on a proof that the
//! program of `SolanaLift.LastProof` checks in its two calls, exits, and what a frozen vault gives back.
//!
//! The proof is of a sample circuit whose statement is the batch's words: it says that this statement was checked, and nothing of a ledger.
use super::life::*;
use super::settle::*;
use super::*;
use dsig_lastproof::circuit::sample;
use dsig_lastproof::prover::Plan;
use dsig_lastproof::wired::{Key, prove, statement_bytes};
use dsig_solana_wire::bridge_vault::*;
use dsig_solana_wire::claim_run::dg;
use dsig_solana_wire::crossing::{LAND, marked};
use dsig_solana_wire::keccak::Digest;
use dsig_solana_wire::ledger_run::{ACCOUNT, Crossing, ZERO, bytes};
use dsig_solana_wire::semvm::last_proof::{CHECK_WORDS, P_STATEMENT};

const PROOF: Address = Address::new_from_array([0xA8; 32]);
const STATE: Address = Address::new_from_array([0xA9; 32]);

fn artifact(name: &str) -> Vec<u8> {
    let p = format!("{}/../dsig-lastproof/artifacts/{name}", env!("CARGO_MANIFEST_DIR"));
    std::fs::read(&p).unwrap_or_else(|e| panic!("{p}: {e}"))
}

/// The entry `i` of the queue as the ledger takes it in.
fn queued(b: &Both, i: u64) -> Crossing {
    let r = b.get(&sealed::entry(b, i)).data;
    Crossing { to: dg(&r[D_TO..]), n: word(&r, D_AMOUNT), kind: word(&r, D_KIND), data: dg(&r[D_DATA..]) }
}

/// The data of a claim of exit `i` of those whose record is at the number `seq`.
pub fn claim_of(b: &Both, seq: u64, exits: &[Crossing], i: usize) -> Vec<u8> {
    let mut row: Vec<Digest> = exits.iter().enumerate().map(|(i, x)| exit_leaf(&H, b.vault.as_array(), seq, i as u32, x)).collect();
    let (mut at, mut zero, mut path) = (i, [0; 32], vec![]);
    for _ in 0..EXIT_DEPTH {
        path.push(row.get(at ^ 1).copied().unwrap_or(zero));
        row = row.chunks(2).map(|c| exit_node(&H, &c[0], c.get(1).unwrap_or(&zero))).collect();
        (at, zero) = (at / 2, exit_node(&H, &zero, &zero));
    }
    let x = &exits[i];
    [&seq.to_le_bytes()[..], &(i as u32).to_le_bytes(), &x.n.to_le_bytes(), &x.kind.to_le_bytes(), &bytes(&x.data)[..], path.as_flattened()].concat()
}

/// The proof of the batch's statement, checked by the program that is Lean's too.
fn proved(b: &mut Both, key: &Key, state_len: usize, of: &Batch) {
    let statement = of.statement();
    let (circuit, mut streams) = sample(9, 400);
    circuit.statement.iter().zip(statement).for_each(|(at, x)| streams[0][*at as usize] = x);
    let (table, said) = key.circuit.fill(&streams).unwrap();
    assert_eq!(said, statement);
    b.put(PROOF, CHECKER, 2_000_000_000, [&[0; P_STATEMENT][..], &statement_bytes(&said), &prove(key, &table, &said)].concat());
    b.put(STATE, CHECKER, 1_000_000_000, vec![0; state_len]);
    b.put(CHECK, PROGRAM, 10_000_000, vec![0; 8 * CHECK_WORDS]);
    let payer = b.payer.pubkey();
    assert!(b.send_to(CHECKER, &[], vec![ro(PROOF), rw(STATE), by(payer)], vec![0], &[]).is_ok());
    assert!(take_of(b, STATE).is_err(), "half a check");
    assert!(b.send_to(CHECKER, &[], vec![ro(PROOF), rw(STATE)], vec![1], &[]).is_ok());
}

#[test]
fn a_vaults_whole_life() {
    let plan = String::from_utf8(artifact("wired-9.plan")).unwrap();
    let state_len: usize = plan.lines().nth(2).unwrap().split(' ').nth(3).unwrap().parse().unwrap();
    let key = Key::new(Plan::read(&plan).unwrap(), sample(9, 400).0).unwrap();
    let circuit: [u8; 32] = key.name;

    let mut b = vault(Kind::Committee, &circuit);
    for svm in b.each() {
        svm.add_program(CHECKER, &artifact("wired-9.so")).unwrap();
    }
    let rent = b.get(&b.vault).lamports;
    crossing::counters(&mut b);

    // Four entries: two deposits, one that an order from another chain asked for, and an account.
    deposit(&mut b, 5_000_000, who(1), None).unwrap();
    deposit(&mut b, 3_000_000, who(2), None).unwrap();
    let invoice = orders::invoice(&b);
    orders::fill(&mut b, &orders::terms(&invoice), &invoice.encode(), &orders::PAYEE).unwrap();
    crossing::leave(&mut b).unwrap();
    let deposits: Vec<Crossing> = (0..4).map(|i| queued(&b, i)).collect();
    assert_eq!((deposits[2].n, deposits[3].kind, b.get(&crossing::COUNTER).owner), (orders::AMOUNT, ACCOUNT, PROGRAM));
    let paid: u64 = deposits.iter().map(|x| x.n).sum();
    assert_eq!(b.get(&b.vault).lamports, rent + paid);

    // Below, the counter counted to nine, one account keeps lamports, and two exits are paid.
    let nine = crossing::at_count(9);
    let exits = vec![
        Crossing::value(dg(who(2).as_ref()), 1_000_000), Crossing::value(dg(&SETTLER), 500_000),
        Crossing { to: dg(crossing::COUNTER.as_ref()), n: crossing::LAMPORTS, kind: ACCOUNT, data: marked(3, crossing::COUNTERS.as_array(), &nine) },
    ];
    let (state, opening) = crossing::state_of(4, &[[dg(who(1).as_ref()), [2; 4], [1, 4_000_000, 0, 0], ZERO, ZERO, ZERO]]);
    let of = Batch { pre: [0x5151; 4], post: dg(&state), acts: 9, claims: ZERO, deposits, exits: exits.clone() };
    proved(&mut b, &key, state_len, &of);
    take_of(&mut b, STATE).unwrap();
    told(&mut b, &of, &circuit).unwrap();
    let h = header(&b, &of);
    b.clock(150, 1_000);
    println!("settle:");
    settle(&mut b, &h).unwrap();
    assert_eq!(b.get(&b.vault).data[V_STATE..V_LAST_BATCH], state);

    // The exits: to whom one names, to who carried the check, and the account home to its program.
    let batch = at(&[BATCH_SEED, b.vault.as_ref(), &0u64.to_le_bytes()]);
    for (i, whom) in [(0, who(2)), (1, b.payer.pubkey())] {
        let (a, d) = (claiming(&b, batch, whom), [&[CLAIM][..], &claim_of(&b, 0, &exits, i)].concat());
        b.send(&[], a.clone(), d.clone(), &[]).unwrap();
        assert_eq!(b.send(&[], a, d, &[]), Err(Some(275)));
    }
    let (a, d) = (crossing::landing(&b, batch, SYSTEM, &[]), [&[LAND][..], &claim_of(&b, 0, &exits, 2), &crossing::here(crossing::COUNTERS, &nine)].concat());
    b.send(&[], a, d, &[]).unwrap();
    crossing::fetch(&mut b).unwrap();
    let home = b.get(&crossing::COUNTER);
    assert_eq!((home.owner, home.lamports, home.data), (crossing::COUNTERS, crossing::LAMPORTS, nine));
    assert_eq!((b.get(&batch).lamports, b.get(&who(2)).lamports), (0, 1_000_000));

    // An entry that no batch takes, and the end.
    deposit(&mut b, 2_000_000, who(3), None).unwrap();
    b.clock(651, 1_000);
    freeze(&mut b).unwrap();
    assert_eq!(settle(&mut b, &h), Err(Some(13)));
    let back = vec![rw(b.vault), rw(sealed::entry(&b, 4)), rw(who(3)), rw(b.payer.pubkey())];
    b.send(&[], back, vec![RECLAIM], &[]).unwrap();
    let places = at(&[ESCAPE_SEED, b.vault.as_ref(), &(u32::from_le_bytes([1; 4]) >> ESCAPE_BITS).to_le_bytes()]);
    let leaves = vec![by(b.payer.pubkey()), rw(b.vault), rw(places), rw(who(1)), ro(SYSTEM)];
    b.send(&[], leaves.clone(), [&[ESCAPE, 0][..], &opening[0]].concat(), &[]).unwrap();
    assert_eq!(b.send(&[], leaves, [&[ESCAPE, 0][..], &opening[0]].concat(), &[]), Err(Some(352)));
    assert_eq!((b.get(&who(3)).lamports, b.get(&who(1)).lamports), (2_000_000, 4_000_000));
    // What is left is what the ledger held beyond that account.
    assert_eq!(b.get(&b.vault).lamports, rent + paid - 1_500_000 - crossing::LAMPORTS - 4_000_000);
}
