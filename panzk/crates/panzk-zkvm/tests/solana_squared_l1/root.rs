// SPDX-License-Identifier: AGPL-3.0-or-later
//! Batches settled by one proof of their proofs (`solana_squared::step::fold`, Lean `SolanaSquaredFold`).

use panzk_zkvm::solana_squared::step::fold::{self, FoldBook, Keys as FoldKeys, fold_book};

use super::*;

/// Four batches of two rooms, 27 transactions, each proved by itself; two folds of them; and the root over the two folds, whose proof is
/// all that L1 is given. The vault goes from the root before the first batch to the root after the last, and every batch's exits are
/// claimed under the one settlement. A header that stops at a root in the middle is refused, and so is a check that is told one exit less.
#[test]
fn a_fold_of_folds_settles() {
    let sem_vm = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/artifacts/sem_vm"));
    let keys = FoldKeys::read(&sem_vm.join("verifier")).unwrap();
    let root = FoldBook::read_root(sem_vm, &keys).unwrap();
    let (vault, bob) = (L1::vault_address(), addr(&users().bob));
    let id = solana_key(&vault.to_bytes());
    let genesis = step_ledger(id).ledger;
    let mut c = step_ledger(id);
    let inst = c.chain.instance();
    let (mut kids, mut deposits, mut exits, mut roots) = (Vec::new(), Vec::new(), Vec::new(), Vec::new());
    for (i, (name, n)) in [("small", 1), ("large", 10), ("large", 2), ("small", 1)].into_iter().enumerate() {
        let p = paid(&mut c, n, bob);
        let (kid, after) = p.batch.prove_child(name, [i as u8 + 70; 32]).unwrap();
        (deposits.extend(p.deposits), exits.extend(p.exits), roots.push(after.commitment()));
        c.ledger = after;
        kids.push(kid);
    }
    let folds: Vec<fold::Child> = kids.chunks(2).zip(80..).map(|(k, seed)| fold_book().prove_child(&inst, &keys, &[&k[0], &k[1]], [seed; 32]).unwrap()).collect();
    let t = Instant::now();
    let proof = root.prove_l1(&inst, &keys, &[&folds[0], &folds[1]], Opening1::COMMON, [90; 32]).unwrap();
    let proved = t.elapsed();
    let programs = room_programs(fold::ROOT);
    let digest = H.keccak256(&[&[0xFF; 4][..], machine::bytes(&proof.key(&programs).unwrap())].concat());
    let mut l = L1::open_with(&genesis.commitment(), step_name(&c, &[digest]));
    l.svm.airdrop(&l.payer.pubkey(), 1_000_000_000_000).unwrap();
    deposits.iter().for_each(|d| l.deposit(d.n, A));
    let key = l.seal(&proof, &programs);
    assert_eq!(key.digest, digest);
    let words = proof.words().unwrap();
    let above: Vec<Exit> = exits.iter().map(|e| Exit::pay(bob, e.n)).collect();
    // One exit less than the batches paid.
    let (check, _) = l.upload(&key, &words, 91);
    l.check(&key, check, &words).unwrap();
    assert_eq!(l.tell(check, &deposits, &exits[1..], &[digest]).unwrap_err(), no(Unchecked::Flows));
    let (check, opened) = l.upload(&key, &words, 92);
    let (checked, [program, weight, openings]) = l.check(&key, check, &words).unwrap();
    assert!(checked.most <= CRANK_LIMIT as u64);
    let told = l.tell(check, &deposits, &exits, &[digest]).unwrap();
    let good = header_of(&l, &genesis.commitment(), *roots.last().unwrap(), &above);
    let h = Header { post_state: roots[1], ..good };
    assert_eq!(error_of(l.settle_with(&h, &l.certificate(&h, &[0, 1, 2]), true, &[check])), DENIED);
    let mut settled = Spent::default();
    settled.add(l.settle_with(&good, &l.certificate(&good, &[0, 1, 2]), true, &[check])).unwrap();
    for i in 0..exits.len() {
        l.claim(&good, &above, i, 1_000_000).unwrap();
    }
    assert_eq!(l.svm.get_balance(&Pubkey::new_from_array(bob)), Some(1_000_000 * exits.len() as u64));
    println!(
        "a fold of folds: {} exits of four batches; proved in {proved:.1?}, {} bytes; {} units in {} transactions ({} written, {program} in the program, {weight} in the ring switch's weight, {openings} in the openings, at most {} a call; {} told, {} settled); a key of {} bytes",
        exits.len(), 8 * words.len(), opened.units + checked.units + told.units + settled.units, opened.calls + checked.calls + told.calls + 1,
        opened.units, checked.most, told.units, settled.units, 8 * key.words.len()
    );
}
