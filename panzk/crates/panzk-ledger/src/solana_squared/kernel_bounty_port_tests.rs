// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;
use crate::solana_squared::bounty_hunter::{Upgrade, supercompile_for_bounty, supercompile_slbc_slrn};
use crate::solana_squared::step::closing::descriptor;
use std::path::PathBuf;
use std::process::Command;

const PRICED_SLBC: &[u8] = include_bytes!("../../../../../dsig-v2/crates/dsig-slab/descriptors/structured_priced_lengths.slbc");
const PRICED_SLRN: &[u8] = include_bytes!("../../../../../dsig-v2/crates/dsig-slab/descriptors/structured_priced_lengths.slrn");

fn priced_terms() -> KernelTerms {
    let c = Circuit::decode(PRICED_SLBC).unwrap();
    let o = Order::decode(PRICED_SLRN).unwrap();
    KernelTerms {
        owner: [0x55; 32],
        sponsor: [0x56; 32],
        reward: 10_000_000,
        given: 3,
        weights: crate::solana_squared::bounty_hunter::Weights { mul: 16, and: 0, shifted: 0, shout: 0 },
        max_steps: o.defs.len() as u64,
        max_nodes: c.nodes(&o),
        number: 0,
    }
}

fn two_lots_kernel() -> (Vec<u8>, Vec<u8>, KernelTerms) {
    use dsig_slab::word_ops::ShiftOp;
    let w = |i: u32| Form { k: 0, terms: vec![(i, ShiftOp::Id)] };
    let d = |i: u32| Form { k: 0, terms: vec![(i, ShiftOp::Sll(1))] };
    let sum_row = Row([
        Form { k: 0, terms: vec![(5, ShiftOp::Sll(1)), (7, ShiftOp::Sll(1))] },
        Form { k: 0, terms: vec![(3, ShiftOp::Sll(1)), (7, ShiftOp::Sll(1))] },
        Form {
            k: 0,
            terms: vec![
                (3, ShiftOp::Sll(1)),
                (5, ShiftOp::Sll(1)),
                (3, ShiftOp::Id),
                (5, ShiftOp::Id),
                (7, ShiftOp::Sll(1)),
                (7, ShiftOp::Id),
            ],
        },
    ]);
    let _ = d;
    let muls = vec![Mul([w(0), w(1), w(3), w(4)]), Mul([w(2), w(0), w(5), w(6)])];
    let mut raw = b"SLBC".to_vec();
    for x in [1u32, 8, 4, 1, 2, 0, 0] {
        raw.extend(x.to_le_bytes());
    }
    for p in [0u32, 1, 2, 7] {
        raw.extend(p.to_le_bytes());
    }
    let put_form = |out: &mut Vec<u8>, f: &Form| {
        out.extend(f.k.to_le_bytes());
        out.extend((f.terms.len() as u32).to_le_bytes());
        for &(word, op) in &f.terms {
            out.extend(word.to_le_bytes());
            let (tag, arg) = op.encode_lean_tag().unwrap();
            out.extend([tag, arg]);
        }
    };
    for f in &sum_row.0 {
        put_form(&mut raw, f);
    }
    for m in &muls {
        for f in &m.0 {
            put_form(&mut raw, f);
        }
    }
    let c = Circuit::decode(&raw).unwrap();
    let order = Order {
        inputs: vec![(0, 0), (1, 1), (2, 2)],
        defs: vec![Def::Mul { row: 0 }, Def::Mul { row: 1 }, Def::Word { kind: Kind::Sum, x: 7, row: 0 }],
    };
    let slrn = order.encode(&c);
    let terms = KernelTerms {
        owner: [0x11; 32],
        sponsor: [0x22; 32],
        reward: 1_000,
        given: 3,
        weights: crate::solana_squared::bounty_hunter::Weights { mul: 16, and: 4, shifted: 1, shout: 8 },
        max_steps: order.defs.len() as u64,
        max_nodes: c.nodes(&order),
        number: 7,
    };
    (raw, slrn, terms)
}

fn artifact_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../panzk-zkvm/artifacts/sem_vm/kernel_bounty")
}

fn load_books() -> Vec<&'static SemVmProgram> {
    let dir = artifact_root();
    if BOOKS.iter().any(|name| !dir.join(format!("{name}.semstate")).is_file()) {
        let lean = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../lean");
        let exe = lean.join(".lake/build/bin/ssq-contract-emit");
        assert!(exe.is_file(), "missing {} (run scripts/emit-all panzk/kernel-bounty-books)", exe.display());
        let status = Command::new(&exe).arg("--kernel-bounty").arg(&dir).status().unwrap();
        assert!(status.success(), "ssq-contract-emit --kernel-bounty failed");
    }
    BOOKS
        .into_iter()
        .map(|name| {
            let bytes = std::fs::read(dir.join(format!("{name}.semstate"))).unwrap();
            let book = SemVmProgram::from_lean_state_book_bytes(&bytes).unwrap();
            Box::leak(Box::new(book)) as &'static SemVmProgram
        })
        .collect()
}

#[test]
#[ignore = "requires emitted kernel_bounty SemVM books"]
fn compact_executions_and_tamper_controls() {
    let books = load_books();
    let vk = [0x42; 4];
    let inst = [0x99; 4];
    let finder = [0x57; 32];

    // 1. Primary journey kernel: `structured_priced_lengths` (Above payout).
    let terms = priced_terms();
    let first = KernelContract::new(PRICED_SLBC.to_vec(), PRICED_SLRN.to_vec());
    let key = address(vk, &terms, &first).unwrap();
    let fund_salt = [11; 4];
    let sponsor_key = [12; 4];
    let fund_place = Place {
        inst,
        key,
        nonce: 0,
        slot: 5,
        tx: tx_of(&fund_salt, &[], [sponsor_key, key].into_iter()),
    };
    let fund = Transition::fund(vk, terms, &first, 20_000_000, 200_000_000, fund_place).unwrap();
    let exec_f = fund.execute(books[0]).unwrap();
    fund.room(books[0], &exec_f).unwrap();

    // Tamper controls on `fund`: mutated amount, mutated terms, mutated pre-state.
    let mut bad_fund = fund.clone();
    bad_fund.tape[22] += 1;
    assert!(bad_fund.execute(books[0]).is_err(), "tampered fund bounty must be rejected");
    let mut bad_fund_terms = fund.clone();
    bad_fund_terms.tape[24 + 17] ^= 1;
    assert!(bad_fund_terms.execute(books[0]).is_err(), "tampered terms frame must be rejected");

    let funded = fund.after().clone();
    let up = supercompile_for_bounty(
        &funded.slbc,
        &funded.slrn,
        &terms.weights,
        terms.given as usize,
        terms.max_steps,
        terms.max_nodes,
    )
    .unwrap()
    .unwrap();
    let cert = up.certificate(&funded.slbc, &funded.slrn, &finder);
    let imp_salt = [21; 4];
    let prize = 16 * terms.reward;
    let imp_place = Place {
        inst,
        key,
        nonce: 1,
        slot: 8,
        tx: tx_of(&imp_salt, &[Crossing::value(key_of(&finder), prize)], std::iter::once(key)),
    };
    let imp = Transition::improve(
        vk,
        terms,
        &funded,
        up.slbc.clone(),
        up.slrn.clone(),
        &cert,
        finder,
        imp_salt,
        KernelPayout::Above,
        imp_place,
    )
    .unwrap();
    let exec_i = imp.execute(books[1]).unwrap();
    imp.room(books[1], &exec_i).unwrap();

    // Tamper controls on `improve`:
    // (a) redirect finder payout
    let mut bad_finder = imp.clone();
    bad_finder.tape[18] ^= 1;
    assert!(bad_finder.execute(books[1]).is_err(), "redirected finder must be rejected");
    // (b) inflate prize / alter bounty
    let mut bad_bounty = imp.clone();
    bad_bounty.tape[27] += 1;
    assert!(bad_bounty.execute(books[1]).is_err(), "forged bounty balance must be rejected");
    // (c) corrupt new SLBC in-tape (breaks kernel frame hash or pass check)
    let mut bad_slbc = imp.clone();
    let nfw = bad_slbc.tape[30] as usize;
    bad_slbc.tape[nfw + 6] ^= 1;
    assert!(bad_slbc.execute(books[1]).is_err(), "corrupted new SLBC must be rejected");
    // (d) corrupt topological birth witness
    let mut bad_birth = imp.clone();
    let tw = bad_birth.tape[31] as usize;
    let bw = bad_birth.tape[tw + 10] as usize;
    bad_birth.tape[bw] = 99;
    assert!(bad_birth.execute(books[1]).is_err(), "forged birth witness must be rejected");
    // (e) zero newDefOffW sentinel bypass attempt (Kimi finding #1)
    let mut zero_def_off = imp.clone();
    zero_def_off.tape[tw + 8] = 0;
    assert!(zero_def_off.execute(books[1]).is_err(), "newDefOffW == 0 must be rejected");
    // (f) old_defs > max_steps must be rejected both by host and directly by the Lean book (Kimi #2)
    let mut low_steps_terms = terms;
    low_steps_terms.max_steps = 34; // old_defs == 35 > 34
    assert!(
        Transition::improve(
            vk,
            low_steps_terms,
            &funded,
            up.slbc.clone(),
            up.slrn.clone(),
            &cert,
            finder,
            imp_salt,
            KernelPayout::Above,
            imp_place,
        )
        .is_err(),
        "old_defs > max_steps must be rejected by host"
    );
    let mut book_low_steps = imp.clone();
    book_low_steps.terms = low_steps_terms;
    write_bytes_le_at(&mut book_low_steps.tape, 32, &terms_frame(&low_steps_terms));
    assert!(
        book_low_steps.execute(books[1]).is_err(),
        "old_defs > max_steps must be rejected directly by Lean ssq_kernel_improve book"
    );
    // (g) bound creation must reject lane-18-incompatible (table-using or oversized) kernels (Kimi #3/R2-1)
    let mut bad_tables_slbc = PRICED_SLBC.to_vec();
    bad_tables_slbc[24..28].copy_from_slice(&1u32.to_le_bytes());
    let bad_tables = KernelContract::new(bad_tables_slbc, PRICED_SLRN.to_vec());
    assert!(address(vk, &terms, &bad_tables).is_err(), "table-using kernel must fail address()");
    // Sponge boundary: 30 activations fits (4079 B -> 30 acts), 31 activations rejected (4080 B -> 31 acts).
    assert_eq!(sponge_activations(4079), 30);
    assert_eq!(sponge_activations(4080), 31);
    // Construct a minimal valid-syntax oversized SLBC with 190 words -> 2*190 + 12 = 392 > 384 linearLoop budget.
    let mut big_slbc = b"SLBC".to_vec();
    for x in [1u32, 190, 0, 0, 0, 0, 0] {
        big_slbc.extend(x.to_le_bytes());
    }
    let mut empty_slrn = b"SLRN".to_vec();
    for x in [1u32, 0, 0] {
        empty_slrn.extend(x.to_le_bytes());
    }
    assert!(lane18_compatible(&big_slbc, &empty_slrn).is_err(), "oversized linearLoop kernel must be rejected");
    assert!(
        lane18_pair_compatible(&big_slbc, &empty_slrn, &big_slbc, &empty_slrn, KernelPayout::Above).is_err(),
        "oversized aggregate linearLoop pair must be rejected"
    );

    // 2. Second independent circuit: `two_lots` with `KernelPayout::Here(signer_home)`!
    let (slbc2, slrn2, terms2) = two_lots_kernel();
    let first2 = KernelContract::new(slbc2, slrn2);
    let key2 = address(vk, &terms2, &first2).unwrap();
    let f2_place = Place { inst, key: key2, nonce: 0, slot: 3, tx: tx_of(&[31; 4], &[], std::iter::once(key2)) };
    let fund2 = Transition::fund(vk, terms2, &first2, 5_000, 50_000, f2_place).unwrap();
    fund2.execute(books[0]).unwrap();
    let funded2 = fund2.after().clone();
    let up2 = supercompile_slbc_slrn(&funded2.slbc, &funded2.slrn, &terms2.weights).unwrap().unwrap();
    let cert2 = up2.certificate(&funded2.slbc, &funded2.slrn, &finder);
    let finder_home = home_of(&vk_of(&VkDesc::Signer(finder)), None, &[0; 4], 0);
    let salt2 = [32; 4];
    let imp2_place = Place {
        inst,
        key: key2,
        nonce: 1,
        slot: 4,
        tx: tx_of(&salt2, &[], [key2, finder_home].into_iter()),
    };
    let imp2 = Transition::improve(
        vk,
        terms2,
        &funded2,
        up2.slbc,
        up2.slrn,
        &cert2,
        finder,
        salt2,
        KernelPayout::Here(finder_home),
        imp2_place,
    )
    .unwrap();
    let exec_i2 = imp2.execute(books[1]).unwrap();
    imp2.room(books[1], &exec_i2).unwrap();
}

/// The first commitment of a signer's account as wallets make it.
const MADE: Root = [1, 0, 0, 0];

/// The owner takes principal and the sponsor takes back what no prize can reach. The book refuses each of them more than that, a
/// transaction in which the owner (the sponsor) has no leg, and an account of somebody else's in their place.
#[test]
#[ignore = "requires emitted kernel_bounty SemVM books"]
fn the_owner_is_paid_and_the_sponsor_refunded_by_consent() {
    let books = load_books();
    let (vk, inst, to) = ([0x42; 4], [0x99; 4], [0xaa; 4]);
    let terms = priced_terms();
    let mut held = KernelContract::new(PRICED_SLBC.to_vec(), PRICED_SLRN.to_vec());
    let key = address(vk, &terms, &held).unwrap();
    let kept = terms.reward * u64::try_from(held.weight(&terms).unwrap()).unwrap();
    (held.principal, held.bounty) = (20_000_000, kept + 5_000);
    let release = |entry, lamports| Transition::release(entry, vk, terms, &held, lamports, to, MADE, [7; 4], inst, key, 3, 9);

    let pay = release(Entry::Pay, held.principal).unwrap();
    let refund = release(Entry::Refund, 5_000).unwrap();
    for (t, holder, left) in [
        (&pay, terms.owner, (0, held.bounty)),
        (&refund, terms.sponsor, (held.principal, kept)),
    ] {
        let book = books[t.entry().index()];
        let exec = t.execute(book).unwrap();
        t.room(book, &exec).unwrap();
        assert_eq!((t.after().principal, t.after().bounty), left);
        let exits = [Crossing::value(to, t.gain().unsigned_abs())];
        assert_eq!(t.place.tx, tx_of(&[7; 4], &exits, [key, signer_home(&holder, &MADE)].into_iter()));

        // A transaction that does not touch the holder's account, and one that touches another's.
        for keys in [vec![key], vec![key, signer_home(&[0x77; 32], &MADE)], vec![signer_home(&holder, &MADE), key]] {
            let mut forged = t.clone();
            forged.place.tx = tx_of(&[7; 4], &exits, keys.into_iter());
            forged.tape[..14].copy_from_slice(&forged.place.outs());
            assert!(forged.execute(book).is_err(), "consent of nobody");
        }
        // The tape names somebody else as the holder, with a transaction and a key frame that fit them.
        let mut forged = t.clone();
        forged.place.tx = tx_of(&[7; 4], &exits, [key, signer_home(&[0x77; 32], &MADE)].into_iter());
        forged.tape[..14].copy_from_slice(&forged.place.outs());
        write_bytes_le_at(&mut forged.tape, 76, &signer_frame(&[0x77; 32]));
        assert!(forged.execute(book).is_err(), "another signer in the holder's place");
        // The other book takes neither the tape nor the claim.
        assert!(t.execute(books[5 - t.entry().index()]).is_err(), "the owner and the sponsor are two");
    }

    // One lamport more than there is, on a tape whose commitments and transaction all fit it.
    assert!(release(Entry::Pay, held.principal + 1).is_err() && release(Entry::Refund, 5_001).is_err());
    for (t, more) in [(&pay, held.principal + 1), (&refund, 5_001)] {
        let mut forged = t.clone();
        let exits = [Crossing::value(to, more)];
        let holder = if t.entry() == Entry::Pay { terms.owner } else { terms.sponsor };
        forged.gain = -i64::try_from(more).unwrap();
        forged.place.tx = tx_of(&[7; 4], &exits, [key, signer_home(&holder, &MADE)].into_iter());
        forged.tape[..14].copy_from_slice(&forged.place.outs());
        forged.tape[21] = more;
        forged.tape[26..30].copy_from_slice(&owed(&exits));
        let mut after = held.clone();
        if t.entry() == Entry::Pay {
            after.principal = after.principal.wrapping_sub(more);
        } else {
            after.bounty -= more;
        }
        forged.post = short(&after.commitment(&terms).unwrap());
        assert!(forged.execute(books[t.entry().index()]).is_err(), "more than the {:?} may take", t.entry());
    }
}

#[test]
#[ignore = "proves the lane-18 kernel bounty books and checks wire + tamper controls"]
fn compact_proofs() {
    let dir = artifact_root();
    let books = load_books();
    let shapes: Vec<Descriptor> = BOOKS.iter().map(|n| descriptor(&dir, n).unwrap()).collect();
    let terms = priced_terms();
    let key_desc = proven_key(shapes.iter().map(|d| d.digest()).collect(), &terms);
    let vk = key_desc.bound_vk();
    let inst = [0x99; 4];
    let finder = [0x57; 32];
    let first = KernelContract::new(PRICED_SLBC.to_vec(), PRICED_SLRN.to_vec());
    let key = address(vk, &terms, &first).unwrap();

    let fund_salt = [11; 4];
    let fund_place = Place { inst, key, nonce: 0, slot: 5, tx: tx_of(&fund_salt, &[], [[12; 4], key].into_iter()) };
    let fund = Transition::fund(vk, terms, &first, 20_000_000, 200_000_000, fund_place).unwrap();
    let fund_claim = fund.claim();
    let fund_leg = fund.prove_book(books[0], &key_desc, &shapes[0], &fund_claim, [1; 32]).unwrap();

    // Tamper check on transmitted proof claim.
    let fund_bytes = fund_leg.node_bytes().unwrap();
    let mut wrong_claim = fund_claim.clone();
    if let Claim::Leg { slot, .. } = &mut wrong_claim {
        *slot += 1;
    }
    assert!(ProgramCall::from_node_bytes(&fund_bytes).unwrap().check_node(&inst, &wrong_claim).is_err());

    let funded = fund.after().clone();
    let up = supercompile_for_bounty(
        &funded.slbc,
        &funded.slrn,
        &terms.weights,
        terms.given as usize,
        terms.max_steps,
        terms.max_nodes,
    )
    .unwrap()
    .unwrap();
    let cert = up.certificate(&funded.slbc, &funded.slrn, &finder);
    let imp_salt = [21; 4];
    let prize = 16 * terms.reward;
    let imp_place = Place {
        inst,
        key,
        nonce: 1,
        slot: 8,
        tx: tx_of(&imp_salt, &[Crossing::value(key_of(&finder), prize)], std::iter::once(key)),
    };
    let imp = Transition::improve(
        vk,
        terms,
        &funded,
        up.slbc,
        up.slrn,
        &cert,
        finder,
        imp_salt,
        KernelPayout::Above,
        imp_place,
    )
    .unwrap();
    let imp_claim = imp.claim();
    let imp_leg = imp.prove_book(books[1], &key_desc, &shapes[1], &imp_claim, [2; 32]).unwrap();
    let imp_bytes = imp_leg.node_bytes().unwrap();
    let mut bad_inst = inst;
    bad_inst[0] ^= 1;
    assert!(ProgramCall::from_node_bytes(&imp_bytes).unwrap().check_node(&bad_inst, &imp_claim).is_err());
    let mut bad_tx = imp_claim.clone();
    if let Claim::Leg { tx, .. } = &mut bad_tx {
        tx[0] ^= 1;
    }
    assert!(ProgramCall::from_node_bytes(&imp_bytes).unwrap().check_node(&inst, &bad_tx).is_err());

    let kept = terms.reward * u64::try_from(first.weight(&terms).unwrap()).unwrap();
    let held = KernelContract { principal: 20_000_000, bounty: kept + 1, ..first.clone() };
    for (entry, lamports) in [(Entry::Pay, 20_000_000), (Entry::Refund, 1)] {
        let t = Transition::release(entry, vk, terms, &held, lamports, [5; 4], MADE, [22; 4], inst, key, 1, 8).unwrap();
        let i = entry.index();
        let claim = t.claim();
        let bytes = t.prove_book(books[i], &key_desc, &shapes[i], &claim, [3; 32]).unwrap().node_bytes().unwrap();
        println!("{}: {} bytes on the wire", entry.name(), bytes.len());
        let mut more = claim.clone();
        if let Claim::Leg { moves, .. } = &mut more {
            moves.lamports -= 1;
        }
        assert!(ProgramCall::from_node_bytes(&bytes).unwrap().check_node(&inst, &more).is_err());
    }
}

/// An `SLBC` of rows alone, whose terms are bare words.
fn rows_slbc(words: u32, public: &[u32], rows: &[[&[u32]; 3]]) -> Vec<u8> {
    let mut raw = b"SLBC".to_vec();
    for x in [1, words, public.len() as u32, rows.len() as u32, 0, 0, 0] {
        raw.extend(x.to_le_bytes());
    }
    for p in public {
        raw.extend(p.to_le_bytes());
    }
    for form in rows.iter().flatten() {
        raw.extend(0u64.to_le_bytes());
        raw.extend((form.len() as u32).to_le_bytes());
        for word in form.iter() {
            raw.extend(word.to_le_bytes());
            raw.extend([0u8, 0]);
        }
    }
    raw
}

fn order_slrn(slbc: &[u8], defs: Vec<Def>) -> Vec<u8> {
    Order { inputs: vec![(0, 0), (1, 1), (2, 2)], defs }.encode(&Circuit::decode(slbc).unwrap())
}

/// The public words are `p0..p3`, the first three given, and word 4 is private. Every kernel here says `p3 = p0 ^ p1`.
const SUM: [&[u32]; 3] = [&[], &[], &[3, 0, 1]];
/// `x = p0 & p1`.
const AND: [&[u32]; 3] = [&[0], &[1], &[4]];
/// `x = p2`.
const SAME: [&[u32]; 3] = [&[], &[], &[4, 2]];

fn sum_terms(slbc: &[u8], slrn: &[u8]) -> KernelTerms {
    let (c, o) = (Circuit::decode(slbc).unwrap(), Order::decode(slrn).unwrap());
    KernelTerms {
        owner: [0x31; 32],
        sponsor: [0x32; 32],
        reward: 1_000,
        given: 3,
        weights: crate::solana_squared::bounty_hunter::Weights { mul: 16, and: 4, shifted: 1, shout: 8 },
        max_steps: o.defs.len() as u64,
        max_nodes: c.nodes(&o),
        number: 3,
    }
}

/// A kernel that also asserts `p2 = p0 & p1`, by a private word that two rows determine, pays nobody for a kernel that
/// has forgotten the assertion. The host's passes cannot say that the two are one statement (deleting either row leaves
/// the word read by the other); the tables on the book's tape could, by naming both rows as the deleted definition of the
/// word. The control is the kernel without the second row, whose one deletion the book takes from tables of the same shape.
#[test]
#[ignore = "requires emitted kernel_bounty SemVM books"]
fn two_deleted_definitions_of_one_word_are_refused() {
    let books = load_books();
    let (vk, inst, finder) = ([0x42; 4], [0x99; 4], [0x57; 32]);
    let define = |row: u32| Def::Word { kind: Kind::Row, x: 4, row };
    let output = |row: u32| Def::Word { kind: Kind::Row, x: 3, row };
    let new_slbc = rows_slbc(4, &[0, 1, 2, 3], &[SUM]);
    let new_slrn = order_slrn(&new_slbc, vec![output(0)]);
    // (live, new place, rank of deletion, factor) of each old word: the public ones stay and word 4 goes.
    let word_info = vec![1, 0, 0, 0, 1, 1, 0, 0, 1, 2, 0, 0, 1, 3, 0, 0, 0, 0, 1, 0];
    let improve = |old_slbc: Vec<u8>, old_slrn: Vec<u8>, old_row_tag: Vec<u64>, kept: u64| {
        let terms = sum_terms(&old_slbc, &old_slrn);
        let first = KernelContract::new(old_slbc, old_slrn);
        let key = address(vk, &terms, &first).unwrap();
        let before = KernelContract { principal: 5_000, bounty: 50_000, ..first };
        let weights = [
            before.weight(&terms).unwrap() as u64,
            KernelInput::new(&new_slbc, &new_slrn).weight(&terms.weights).unwrap() as u64,
        ];
        let witness = PassWitness {
            word_info: word_info.clone(),
            old_row_tag,
            old_mul_tag: vec![],
            new_row_back: vec![0, kept],
            new_mul_back: vec![],
            // The deleted definition of word 4 is old row 0.
            dead_def: vec![0; 10],
            factors: vec![],
            n_factors: 0,
        };
        let salt = [41; 4];
        let prize = (weights[0] - weights[1]) * terms.reward;
        let tx = tx_of(&salt, &[Crossing::value(key_of(&finder), prize)], std::iter::once(key));
        let place = Place { inst, key, nonce: 1, slot: 6, tx };
        let made = Transition::improve_with(
            vk, terms, &before, new_slbc.clone(), new_slrn.clone(), weights, &witness, finder, salt, KernelPayout::Above, place,
        );
        (terms, before, place, made.unwrap())
    };

    // Control: row 0 alone determines word 4 and nothing reads it. Rows are (deleted, word, kind) or (kept, new row, 0).
    let alone = rows_slbc(5, &[0, 1, 2, 3], &[AND, SUM]);
    let alone_slrn = order_slrn(&alone, vec![define(0), output(1)]);
    let (_, _, _, honest) = improve(alone, alone_slrn, vec![1, 4, 0, 0, 0, 0], 1);
    honest.execute(books[1]).expect("CONTROL-REFUSED: one deleted definition of a word that nothing reads");

    // The assertion: row 1 determines word 4 as well.
    let asserting = rows_slbc(5, &[0, 1, 2, 3], &[AND, SAME, SUM]);
    let asserting_slrn = order_slrn(&asserting, vec![define(0), output(2)]);
    let (terms, before, place, forged) = improve(asserting.clone(), asserting_slrn.clone(), vec![1, 4, 0, 1, 4, 0, 0, 0, 0], 2);
    // At (p0, p1, p2, p3) = (1, 1, 0, 0) the old kernel has no witness (`x = 1` by row 0, `x = 0` by row 1) and the new one has.
    let (p0, p1, p2, p3) = (1u64, 1u64, 0u64, 0u64);
    assert!((p0 & p1) != p2 && p3 == (p0 ^ p1));
    // The host refuses the passes that the tables stand for.
    let old = Circuit::decode(&asserting).unwrap();
    let passes = vec![
        Pass::Dead { x: 4, kind: Kind::Row, row: old.rows[0].clone() },
        Pass::Dead { x: 4, kind: Kind::Row, row: old.rows[1].clone() },
        Pass::Subst(vec![]),
    ];
    let up = Upgrade {
        slbc: new_slbc.clone(),
        slrn: new_slrn.clone(),
        passes,
        before: old.cost(),
        after: Circuit::decode(&new_slbc).unwrap().cost(),
        words: [5, 4],
    };
    let cert = up.certificate(&asserting, &asserting_slrn, &finder);
    let host = Transition::improve(
        vk, terms, &before, new_slbc.clone(), new_slrn.clone(), &cert, finder, [41; 4], KernelPayout::Above, place,
    );
    let why = host.err().expect("the host took passes that delete two definitions of one word");
    assert!(why.contains("its passes do not lead there"), "{why}");
    // So does the book.
    match forged.execute(books[1]) {
        Ok(_) => panic!("FORGED-ACCEPTED: the book took a kernel that no longer asserts p2 = p0 & p1"),
        Err(why) => eprintln!("the book refuses it: {why}"),
    }
}
