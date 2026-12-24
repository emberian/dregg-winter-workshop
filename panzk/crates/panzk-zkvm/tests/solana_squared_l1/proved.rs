// SPDX-License-Identifier: AGPL-3.0-or-later
//! An account under a book's key in a vault whose committee is gone (Lean `every_vk_account_can_escape_frozen_vault`): it goes on by proofs under its key, one leg after
//! another, and nothing else moves it. The checks of the proofs are written here as the program leaves a finished one; what makes one is `solana_squared_l1`'s other tests'.
use super::*;
use dsig_solana_wire::claim_run::book_vk;
use dsig_solana_wire::semvm::machine::{CHECK_MAGIC, DONE, PROGRAM as CHECKING, STATEMENT_WORDS, c};
use dsig_solana_wire::wind_out::{PROOF_AGE, PROVED, exit_leg};

const BOOK: [u8; 32] = [0xB0; 32];
const HELD: u64 = 5_000_000;

/// The program refuses it, and for this reason.
fn refuses(r: TransactionResult, why: Unshown, checks: &[u32]) {
    let e = error_of(r);
    assert!(refused_with(&e, &unshown(why), checks), "{why:?}: {e}");
}

impl L1 {
    /// An account of the program with a check in `phase`, under the key `book`, of the statement `st`.
    fn put_check(&mut self, book: &[u8; 32], phase: u64, st: &Root) -> Pubkey {
        let mut w = vec![0u64; c::LEN + STATEMENT_WORDS];
        w[c::MAGIC] = CHECK_MAGIC;
        w[c::KEY..c::PHASE].copy_from_slice(&claimed::dg(book));
        w[c::PHASE] = phase;
        w[c::LEN + 4..c::LEN + 8].copy_from_slice(st);
        let data: Vec<u8> = w.iter().flat_map(|w| w.to_le_bytes()).collect();
        let key = Pubkey::new_unique();
        let lamports = self.svm.minimum_balance_for_rent_exemption(data.len());
        self.svm.set_account(key, SvmAccount { lamports, data, owner: PROGRAM, executable: false, rent_epoch: 0 }).unwrap();
        key
    }

    fn leave(&mut self, place: u32, to: Address, data: &[u8], check: Pubkey) -> TransactionResult {
        let went = Pubkey::find_program_address(&[l1::WENT_SEED, self.vault.as_ref(), &place.to_le_bytes()], &PROGRAM).0;
        let accounts = vec![
            AccountMeta::new(self.payer.pubkey(), true), rw(self.vault), rw(went), rw(Pubkey::new_from_array(to)), ro(Pubkey::default()), ro(check),
        ];
        self.send_in(&[self.ix(accounts, [&[l1::ESCAPE][..], data].concat())], false, 1_000_000)
    }
}

#[test]
fn a_books_account_leaves_a_frozen_vault_by_its_proofs() {
    let (u, vault) = (users(), L1::vault_address());
    let (bob, thief) = (addr(&u.bob), user(68));
    let thief = addr(&thief);
    let mut chain = step_ledger(solana_key(&vault.to_bytes()));
    let genesis = chain.ledger.clone();
    let vk = book_vk(&BOOK);
    let key = step::home_of(&vk, None, &[1; 4], 0);
    let mut b = chain.batch();
    b.register(vk).unwrap();
    b.create(vk, None, [1; 4], 0).unwrap();
    b.deposit(key, HELD).unwrap();
    let first = ByProof::of(b);
    let mut l = first.vault(&chain.chain.instance(), &genesis);
    l.deposit(HELD, at(&key));
    let r = first.checked(&mut l, 50, &[entry(key, HELD)], &[]);
    let last = first.last.clone();
    let h = Header { inbox: 1, ..header_of(&l, &genesis.commitment(), last.commitment(), &[]) };
    l.settle_with(&h, &l.certificate(&h, &[0, 1, 2]), true, &[r]).unwrap();
    let settled = l.vault_u64(l1::V_SETTLED);

    let at = settled + LEASE_SLOTS + WIND_SLOTS + 1;
    let (place, path) = (key[0] as u32, last.escape(&key, PROVED).unwrap());
    let vault = l.vault.to_bytes();
    let data = |after: &Root, n: u64, at: u64| [&path[..], claimed::bytes(after), &n.to_le_bytes(), &at.to_le_bytes()].concat();
    let leg = |to: &Address, before: &Root, after: &Root, n: u64, nonce: u64| exit_leg(&vault, &key, &vk, to, before, after, n, nonce, last.slot + (at - settled));
    let (s0, s1, s2, s3) = ([1; 4], [2; 4], [3; 4], [4; 4]);
    let first = l.put_check(&BOOK, DONE, &leg(&bob, &s0, &s1, 0, 0));

    // Not before the freeze.
    l.warp(LEASE_SLOTS + WIND_SLOTS + 1);
    assert!(bad_state(l.leave(place, bob, &data(&s1, 0, at), first), &[14]));
    l.wind_out().unwrap();
    // One leg changes the state alone, and is not shown twice.
    l.leave(place, bob, &data(&s1, 0, at), first).unwrap();
    refuses(l.leave(place, bob, &data(&s1, 0, at), first), Unshown::Signature, &[768]);
    // The next one pays, to whom it names and as much as it says, by a check that is finished, of this book, in an account of the program.
    let proof = leg(&bob, &s1, &s2, 2_000_000, 1);
    let second = l.put_check(&BOOK, DONE, &proof);
    let good = data(&s2, 2_000_000, at);
    let (unfinished, other) = (l.put_check(&BOOK, CHECKING, &proof), l.put_check(&[0xB1; 32], DONE, &proof));
    refuses(l.leave(place, thief, &good, second), Unshown::Signature, &[768]);
    refuses(l.leave(place, bob, &data(&s2, 2_000_001, at), second), Unshown::Signature, &[768]);
    refuses(l.leave(place, bob, &good, unfinished), Unshown::Signature, &[763]);
    refuses(l.leave(place, bob, &good, other), Unshown::Signature, &[769]);
    let forged = Pubkey::new_unique();
    let copy = SvmAccount { owner: Pubkey::default(), ..l.svm.get_account(&second).unwrap() };
    l.svm.set_account(forged, copy).unwrap();
    assert!(refused_with(&error_of(l.leave(place, bob, &good, forged)), "InvalidInstructionData", &[760]));
    // Nor is a book's account anybody's to take whole.
    let whole = last.escape(&key, wind_out::SELF).unwrap();
    refuses(l.escape(place, bob, &whole, None, None), Unshown::Rule, &[607]);
    let had = (l.svm.get_balance(&Pubkey::new_from_array(bob)).unwrap_or(0), l.svm.get_balance(&l.vault).unwrap());
    l.leave(place, bob, &good, second).unwrap();
    // More than is left does not leave; what is left does.
    let much = l.put_check(&BOOK, DONE, &leg(&bob, &s2, &s3, 3_000_001, 2));
    refuses(l.leave(place, bob, &data(&s3, 3_000_001, at), much), Unshown::Amount, &[766]);
    let third = l.put_check(&BOOK, DONE, &leg(&bob, &s2, &s3, 3_000_000, 2));
    l.warp(PROOF_AGE);
    let r = l.leave(place, bob, &data(&s3, 3_000_000, at), third).unwrap();
    println!("one proved leg out of a frozen vault: {} CU", r.compute_units_consumed);
    assert_eq!(l.svm.get_balance(&Pubkey::new_from_array(bob)).unwrap(), had.0 + HELD);
    assert_eq!(l.svm.get_balance(&l.vault).unwrap(), had.1 - HELD);
    // A proof that is too old is none.
    let old = l.put_check(&BOOK, DONE, &leg(&bob, &s3, &s0, 0, 3));
    l.warp(1);
    refuses(l.leave(place, bob, &data(&s0, 0, at), old), Unshown::State, &[764]);
}

/// A leg under a book's key in the live ledger is a claim that L1 establishes by a finished check of its proof (Lean `Call.provenLeg`), and by nothing less.
#[test]
fn a_books_leg_is_a_claim_l1_establishes() {
    use dsig_solana_wire::ledger_run::{ZERO, chain_from, compress};
    let of = step_ledger(solana_key(&L1::vault_address().to_bytes())).chain;
    let mut l = L1::open_with(&[0; 50], claimed::bytes(&of.instance()).to_owned());
    let script = l1_claims::Script { shows: vec![], stack: 0, heap: 0, space: claimed::space(0, 0, 0, 0) };
    let (claims, r) = l.open_claims(&l1_claims::opening(&World::default(), &of, &script).unwrap(), &script, &[], 70);
    r.unwrap();
    let head = |l: &L1| {
        let d = l.svm.get_account(&claims).unwrap().data;
        let h = claimed::head(&d).unwrap();
        (h.claims, h.count)
    };
    let vk = book_vk(&BOOK);
    let (tx, before, after) = ([7; 4], [1; 4], [2; 4]);
    let statement = |lamports: u64| chain_from(ZERO, &[tx, root_of(&HOLDER), after, [lamports, 0, 0, 0], before, vk, of.instance(), [1, 5, 9, 0]]);
    let mut show = |l: &mut L1, lamports: u64, check: Pubkey| {
        let words = [&tx[..], &root_of(&HOLDER), &after, &[lamports, 0, 0], &before, &vk, &[5, 9]].concat();
        let data: Vec<u8> = std::iter::once(l1::CLAIMS_PROVED).chain(words.iter().flat_map(|w| w.to_le_bytes())).collect();
        let accounts = vec![AccountMeta::new(l.payer.pubkey(), true), rw(claims), ro(check)];
        l.send(&[l.ix(accounts, data)], false)
    };
    let out = 3_000u64.wrapping_neg();
    let (good, unfinished, other) = (l.put_check(&BOOK, DONE, &statement(out)), l.put_check(&BOOK, CHECKING, &statement(out)), l.put_check(&[1; 32], DONE, &statement(out)));
    for (n, check) in [(out - 1, good), (out, unfinished), (out, other)] {
        refuses(show(&mut l, n, check), Unshown::Signature, &[783, 786, 787]);
        assert_eq!(head(&l), (ZERO, 0));
    }
    show(&mut l, out, good).unwrap();
    assert_eq!(head(&l), (compress(&ZERO, &statement(out)), 1));
}
