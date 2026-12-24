// SPDX-License-Identifier: AGPL-3.0-or-later
//! Batches settled by one proof of their proofs, and ledgers inside a ledger in the same proof (`solana_squared::step::{fold, closing}`, Lean `SolanaSquaredClosingTree`).

use panzk_zkvm::solana_squared::step::child::{self, Code, Settles, landing};
use panzk_zkvm::solana_squared::step::closing::{BelowLeg, Shown, closing_book};
use panzk_zkvm::solana_squared::step::fold::{self, FoldBook, Keys as FoldKeys, fold_book};

use super::*;

impl L1 {
    /// Settle `h` by `check`, and with it the batches with the digests `between` before it.
    fn settle_all(&mut self, h: &Header, between: &[[u8; 32]], check: Pubkey) -> TransactionResult {
        self.warp(h.tip.slot.saturating_sub(self.slot()));
        let cert = self.certificate(h, &[0, 1, 2]);
        let ix = self.settle_ix(h, &[&[0], cert.members.as_flattened(), between.as_flattened()].concat(), true, &[check]);
        self.send(&[Self::signed(&cert, &cert_message(&h.digest(&H))), ix], true)
    }
}

/// Four batches of two rooms, 27 transactions, each proved by itself; two folds of them, and the fold of those; and the root over that, whose proof is
/// all that L1 is given, with the certificate of the last batch and the digests of the others. The vault goes from the root before the first batch to the
/// root after the last, has the digest of each, and every batch's exits are claimed under the one settlement. What is refused: a header that stops at a root in
/// the middle, a batch left out, two in another order, another batch than the one that the last header names, and a check that is told one exit less.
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
    let (mut kids, mut deposits, mut exits, mut made) = (Vec::new(), Vec::new(), Vec::new(), Vec::<(Digest, Vec<Crossing>, u64)>::new());
    for (i, (name, n)) in [("small", 1), ("open", 10), ("open", 2), ("small", 1)].into_iter().enumerate() {
        let p = paid(&mut c, n, bob);
        let (kid, after) = p.batch.prove_child(name, [i as u8 + 70; 32]).unwrap();
        deposits.extend(p.deposits);
        made.push((after.commitment(), p.exits.clone(), deposits.len() as u64));
        exits.extend(p.exits);
        c.ledger = after;
        kids.push(kid);
    }
    let folds: Vec<fold::Child> = kids.chunks(2).zip(80..).map(|(k, seed)| fold_book().prove_child(&inst, &keys, &[&k[0], &k[1]], [seed; 32]).unwrap()).collect();
    let all = fold_book().prove_child(&inst, &keys, &[&folds[0], &folds[1]], [85; 32]).unwrap();
    let t = Instant::now();
    let proof = root.prove_l1(&inst, &keys, &all, Opening1::EVERYDAY, [90; 32]).unwrap();
    let proved = t.elapsed();
    let programs = room_programs(fold::ROOT);
    let of_proof = proof.key(&programs).unwrap();
    let kept = std::fs::read(sem_vm.join("solana_squared_l1").join(fold::ROOT).join(fold::KEY_FILE)).unwrap();
    assert!(kept == machine::bytes(&of_proof), "the key that was emitted is another than this proof's");
    let digest = H.keccak256(&[&[0xFF; 4][..], machine::bytes(&of_proof)].concat());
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
    // The headers of the four, each of what its own batch did, as its committee signed it.
    let mut headers: Vec<Header> = Vec::new();
    for (i, (post, paid, inbox)) in made.iter().enumerate() {
        let own: Vec<Exit> = paid.iter().map(|e| Exit::pay(bob, e.n)).collect();
        let before = headers.last().map_or((genesis.commitment(), l.next_tip(), [0; 32]), |h| (h.post_state, h.tip.block(h.tip.slot + 1).unwrap(), h.leaves(&H)));
        let inbox_chain = if *inbox == 0 { [0; 32] } else { l.svm.get_account(&l.record(l1::DEPOSIT_SEED, inbox - 1)).unwrap().data[l1::D_CHAIN..l1::D_SUM].try_into().unwrap() };
        headers.push(Header {
            seq: i as u64, prev_state: before.0, tip: before.1, trail: before.2, inbox: *inbox, inbox_chain, exits_root: exit_tree(&l.vault.to_bytes(), i as u64, &own).0,
            ..header_of(&l, &before.0, *post, &own)
        });
    }
    let digests: Vec<[u8; 32]> = headers.iter().map(|h| h.digest(&H)).collect();
    let good = headers[3];
    assert_eq!(error_of(l.settle_all(&headers[1], &digests[..1], check)), DENIED);
    assert!(bad_state(l.settle_all(&good, &[digests[0], digests[2], digests[1]], check), &[497]));
    assert!(bad_state(l.settle_all(&good, &[digests[0], [7; 32], digests[2]], check), &[497]));
    assert!(bad_state(l.settle_all(&Header { seq: 2, ..good }, &[digests[0], digests[2]], check), &[497]));
    assert!(bad_state(l.settle_all(&Header { trail: headers[2].trail, ..good }, &digests[..3], check), &[497]));
    let mut settled = Spent::default();
    settled.add(l.settle_all(&good, &digests[..3], check)).unwrap();
    assert_eq!((l.vault_u64(l1::V_SEQ), l.vault_32(l1::V_LAST_BATCH)), (4, good.leaves(&H)));
    // Each is among the settled ones as it was certified, and a promise of any of them is judged by that.
    let v = l.svm.get_account(&l.vault).unwrap().data;
    for (seq, digest) in (0..).zip(&digests) {
        assert_eq!(l1::settled_digest(&v, seq), Some(*digest));
        let p = dsig_solana_wire::samasika::Preconf { instance: good.instance, slot: good.tip.slot, seq, digest: *digest };
        assert!(!p.broken(&v) && dsig_solana_wire::samasika::Preconf { digest: [9; 32], ..p }.broken(&v));
    }
    for i in 0..exits.len() {
        l.claim(&headers[0], &above, i, 1_000_000).unwrap();
    }
    assert_eq!(l.svm.get_balance(&Pubkey::new_from_array(bob)), Some(1_000_000 * exits.len() as u64));
    println!(
        "a fold of folds: {} exits of four batches; proved in {proved:.1?}, {} bytes; {} units in {} transactions ({} written, {program} in the program, {weight} in the ring switch's weight, {openings} in the openings, at most {} a call; {} told, {} settled); a key of {} bytes",
        exits.len(), 8 * words.len(), opened.units + checked.units + told.units + settled.units, opened.calls + checked.calls + told.calls + 1,
        opened.units, checked.most, told.units, settled.units, 8 * key.words.len()
    );
}

/// Alice sends 2,000,000 lamports into a ledger inside this one, and in the same batch of it 1,200,000 of them come out again: 200,000 for her account here and 1,000,000 for an address on L1. The proof that L1 is given has
/// taken in the ledger's with the batch's. L1 checks it as it checks any batch without claims, hears of no ledger, and pays what came out. The same batch with the ledger's leg left is not taken.
#[test]
fn a_ledger_inside_settles_in_the_same_proof() {
    let sem_vm = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/artifacts/sem_vm"));
    let keys = FoldKeys::read(&sem_vm.join("verifier")).unwrap();
    let root = FoldBook::read_root(sem_vm, &keys).unwrap();
    let (vault, bob) = (L1::vault_address(), addr(&users().bob));
    const INSIDE: Address = [0xC4; 32];
    let code = Code { tree: keys.digest() };
    let mut c = step_ledger(solana_key(&vault.to_bytes()));
    let (start, inst) = ([1, 0, 0, 0], c.chain.instance());
    let hers = (root_of(&A), step::account(&c.keys[0].vk(), &start));
    let empty = StepLedger::genesis(vec![hers.clone()], &[]).unwrap();
    c.ledger = StepLedger::genesis(vec![hers, (root_of(&INSIDE), step::account(&code.vk(), &empty.root()))], &[]).unwrap();
    let genesis = c.ledger.commitment();

    let signs = |b: &step::Batch, tx: &Root, moves: Moves| Auth::Signed(c.keys[0].sign(0, &b.leg_digest(tx, &root_of(&A), &start, &moves).unwrap()).unwrap());
    let mut k = step::Batch::new(child::below(&c.chain, &root_of(&INSIDE)).instance(), &empty);
    k.deposit_back(root_of(&A), 2_000_000, root_of(&A)).unwrap();
    let out = vec![landing(root_of(&A), 200_000), Crossing::value(root_of(&bob), 1_000_000)];
    let (salt, moves) = ([3, 0, 0, 0], Moves::lamports(-1_200_000));
    let auth = signs(&k, &tx_of(&salt, &out, [root_of(&A)].into_iter()), moves);
    k.transaction(&Transaction { salt, legs: vec![StepLeg { key: root_of(&A), commitment: start, moves, auth }], exits: out, ..Transaction::default() }).unwrap();
    let mut b = c.batch();
    b.deposit(root_of(&A), 5_000_000).unwrap();
    let s = Settles { key: root_of(&INSIDE), number: 0, touched: vec![root_of(&INSIDE), root_of(&A)], deposits: vec![child::entry(root_of(&A), 2_000_000, &root_of(&A))], exits: k.exits().to_vec() };
    let moves = Moves::lamports(-1_800_000);
    let auth = signs(&b, &s.tx(), moves);
    b.transaction(&s.transaction(k.ledger().root(), vec![StepLeg { key: root_of(&A), commitment: start, moves, auth }], 0).unwrap()).unwrap();
    let claim = b.claims()[0].clone();
    assert_eq!(b.claims().len(), 1);

    let t = Instant::now();
    let by = BelowLeg { settles: s, program: Code::program(), span: k.prove_child("open", [71; 32]).unwrap().0 };
    let (batch, after) = b.prove_child("open", [72; 32]).unwrap();
    let kids = t.elapsed();
    let t = Instant::now();
    let both = closing_book().prove_child(&inst, &keys, &batch, &[Shown::Below(&claim, &by)], [75; 32]).unwrap();
    let closed = t.elapsed();
    let t = Instant::now();
    let proof = root.prove_l1(&inst, &keys, &both, Opening1::EVERYDAY, [73; 32]).unwrap();
    let proved = t.elapsed();
    let left = root.prove_l1(&inst, &keys, &batch, Opening1::EVERYDAY, [74; 32]).unwrap();
    let programs = room_programs(fold::ROOT);
    let digest = H.keccak256(&[&[0xFF; 4][..], machine::bytes(&proof.key(&programs).unwrap())].concat());
    let mut l = L1::open_with(&genesis, step_name(&c, &[digest]));
    l.svm.airdrop(&l.payer.pubkey(), 1_000_000_000_000).unwrap();
    l.deposit(5_000_000, A);
    let key = l.seal(&proof, &programs);
    let words = left.words().unwrap();
    let (check, _) = l.upload(&key, &words, 91);
    l.check(&key, check, &words).unwrap();
    assert_eq!(l.tell(check, &batch.deposits, &batch.exits, &[digest]).unwrap_err(), no(Unchecked::Claims));
    let words = proof.words().unwrap();
    let (check, opened) = l.upload(&key, &words, 92);
    let (checked, _) = l.check(&key, check, &words).unwrap();
    let told = l.tell(check, &batch.deposits, &batch.exits, &[digest]).unwrap();
    let above = [Exit::pay(bob, 1_000_000)];
    let good = header_of(&l, &genesis, after.commitment(), &above);
    let mut settled = Spent::default();
    settled.add(l.settle_with(&good, &l.certificate(&good, &[0, 1, 2]), true, &[check])).unwrap();
    l.claim(&good, &above, 0, 1_000_000).unwrap();
    println!(
        "a batch with a ledger inside: two proofs in {kids:.1?}, one of both in {closed:.1?}, the root in {proved:.1?}, {} bytes; {} units in {} transactions",
        8 * words.len(), opened.units + checked.units + told.units + settled.units, opened.calls + checked.calls + told.calls + 1
    );
}
