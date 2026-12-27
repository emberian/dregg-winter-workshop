// SPDX-License-Identifier: AGPL-3.0-or-later
//! The hiding child checked against the ledger's rooms.
pub use panzk_orders::solana_squared::step::last_wire::hiding::*;

#[cfg(test)]
use super::{E, STREAM_ROW, ROW_VALUES};
#[cfg(test)]
use dsig_binfield::{BinExt192, ChallengeField, GF2_64};
#[cfg(test)]
use dsig_field::duplex::DUPLEX_RATE;
#[cfg(test)]
use dsig_slab::slab_circuit::{LoadedSlabCircuit, SlabCircuitProof, machine};
#[cfg(test)]
use crate::sem_vm::SemVmProgram;

#[cfg(test)]
pub(crate) fn assert_child(
    name: &str, c: &LoadedSlabCircuit, public: &[u64], context: &[u8], proof: &SlabCircuitProof<BinExt192>,
) {
    use crate::sem_vm::SemOutcome;
    use crate::verifier_machine::DIGEST_WORDS;
    let desc = super::tests::descriptor(name);
    let dir = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../panzk-zkvm")).join("artifacts/sem_vm/verifier");
    for (file, expected) in files(c, context.len()).unwrap() {
        assert_eq!(std::fs::read_to_string(dir.join(name).join(file)).unwrap(), expected, "stale shape for {name}");
    }
    let rec = machine::record(c, public, context, proof).unwrap();
    let sh = machine::shape(c, context.len()).unwrap();
    println!("{name}: {} proof bytes, {} absorbed, {} drawn, header {} lanes {} blocks {}, {} descriptor words",
        proof.to_bytes().len(), rec.tap.absorbed.len(), rec.tap.squeezed.len(), rec.header_words, rec.lanes, rec.blocks, desc.words().len());
    assert_eq!(rec.header_words, sh.header.len());
    assert_eq!(rec.tap.absorbed[sh.public_at..][..public.len()], *public);
    let calls: Vec<_> = rec.tap.calls.iter().map(|k| (k.blk_len, k.is_squeeze)).collect();
    let expected = desc.calls().collect::<Vec<_>>();
    assert_eq!(calls, expected);
    let mut ss = streams(c, public, context, proof).unwrap();
    assert_eq!(ss[1], super::tests::drawn(&ss[0], &calls).into_flattened());
    let zero = BinExt192([GF2_64(0); 3]);
    for checks in desc.checks(&ss).unwrap() {
        let bad = checks.iter().enumerate().filter(|(_, x)| **x != zero).map(|(i, _)| i).collect::<Vec<_>>();
        assert!(bad.is_empty(), "{name}: nonzero checks {bad:?} of {}", checks.len());
    }
    let path = dir.join("verifier.sembook");
    let book = SemVmProgram::from_lean_book_bytes(&std::fs::read(path).unwrap()).unwrap();
    let run = |s| book.execute(0, 0, 0, 1 << 40, [0; 4], s);
    let rejected = |streams: &[Vec<u64>; 4]| {
        let block = desc.main_block(streams).unwrap();
        !matches!(run(block), Ok(e) if e.statement.outcome == SemOutcome::Ok)
    };
    // Change a grinding bit above the tree height in both the draw and
    // its packed decomposition. The decomposition still agrees. Exactly
    // the additional high-bit constraint must now fail.
    let height = rec.params.stage_leaf_bits()[0];
    if rec.params.pow_bits as usize > height {
        let prefix = 64 * public.len() + if context.len() % 8 == 0 { 0 } else { 128 + 8 * (context.len() % 8) };
        let base = (4 * prefix).saturating_sub(1).next_multiple_of(STREAM_ROW);
        let high = (1 + rec.params.queries).next_multiple_of(E::WORDS) * height;
        let at = base + high / ROW_VALUES * STREAM_ROW + high % ROW_VALUES * E::WORDS;
        let grind = DUPLEX_RATE * (rec.blocks + 1 + rec.params.word_vars);
        ss[1][grind] ^= 1 << height;
        ss[2][at] ^= 1;
        assert_eq!(desc.checks(&ss).unwrap().iter().flatten().filter(|x| **x != zero).count(), 1);
        assert!(rejected(&ss), "{name}: grinding");
        ss[1][grind] ^= 1 << height;
        ss[2][at] ^= 1;
    }
    if context.len() % 8 != 0 {
        let end = rec.header_words - 6;
        ss[0][end] ^= 1 << 63;
        assert!(desc.checks(&ss).unwrap().iter().flatten().any(|x| *x != zero), "unused context bytes");
        assert!(rejected(&ss), "{name}: context padding");
        ss[0][end] ^= 1 << 63;
    }
    let block = desc.main_block(&ss).unwrap();
    let e = run(block.clone()).unwrap();
    println!("{name}: {:?} activations", e.activation_counts);
    assert_eq!(e.statement.outcome, SemOutcome::Ok);
    let out = 2 * e.statement.ret0 as usize;
    assert_eq!(block[out..out + DIGEST_WORDS], desc.digest());
    let stated = &block[out + DIGEST_WORDS..];
    assert_eq!(stated[..public.len()], *public);
    for (i, bytes) in context.chunks(8).enumerate() {
        let mut w = [0; 8];
        w[..bytes.len()].copy_from_slice(bytes);
        assert_eq!(stated[public.len() + i], u64::from_le_bytes(w));
    }
    drop(e);
    drop(block);
    // Recompute all registers for each changed input, without going through
    // the native verifier. Test the arithmetic separately from duplex replay.
    // The first two words after the header are pinned by word checks.
    // The next is the first padded cubic message. Only field zero checks
    // are returned by Descriptor::checks; the machine enforces all three
    // kinds of constraint (field, word and tree).
    for (stream, index, field) in [
        (0, sh.public_at, true),
        (0, rec.header_words, false),
        (0, rec.header_words + 2, true),
        (0, rec.lanes, true),
        (2, 0, true),
        (3, 5, false),
    ] {
        ss[stream][index] ^= 1;
        if field {
            assert!(desc.checks(&ss).unwrap().iter().flatten().any(|x| *x != zero), "{name}: stream {stream} at {index}");
        }
        assert!(rejected(&ss), "{name}: stream {stream} at {index}");
        ss[stream][index] ^= 1;
    }
}

#[test]
fn hiding_machine_pool5() {
    use crate::solana_squared::shielded_note::{Owned, Spending, owner_of};
    use crate::solana_squared::shielded_spend::{Proven, Spend, spend_circuit};
    use dreggference_wire::pool5::{DrgPool5Note, POOL5_QUAD_DEPTH, SparsePool5Tree};
    let (key, guard, scope, binding) = ([1; 32], [2; 32], [3; 32], [4; 32]);
    let note = |n, salt| DrgPool5Note::standard([0; 32], n, owner_of(&key, &guard), [salt; 24]);
    let owned = Owned { key, guard, note: note(1000, 5) };
    let mut tree = SparsePool5Tree::new(POOL5_QUAD_DEPTH).unwrap();
    let (at, _) = tree.insert(owned.note.commitment()).unwrap();
    let spending = Spending::new(scope, binding, &owned, at, &tree, [note(600, 7), note(0, 8), note(0, 9)], 400).unwrap();
    let raw = spending.prove_machine([6; 32]).unwrap().to_bytes();
    let spend = Spend::from_bytes(&raw).unwrap();
    assert_eq!(raw, spend.to_bytes());
    spend.check_machine(&scope, (&[0; 32], 400), &binding).unwrap();
    assert!(spend.check_machine(&scope, (&[0; 32], 400), &[1; 32]).is_err());
    let Proven::Machine(p) = &spend.proof else { panic!() };
    assert_child("pool5", spend_circuit(), &spend.words(&scope, 400, &binding), &binding, p);
}

#[test]
fn hiding_machine_move() {
    use crate::solana_squared::collection::{move_program, word_guest::WordGuest};
    let source = move_program();
    let dir = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../panzk-zkvm")).join("artifacts/rvlift_art/gen_art_move");
    let key = std::fs::read(dir.join("guest.words.slbc")).unwrap();
    let order = std::fs::read(dir.join("guest.words.slrn")).unwrap();
    let pin = WordGuest::registration(source, &key, &order);
    let guest = WordGuest::load(source, &key, &order, &pin).unwrap();
    let input = [1; 12];
    let trace = guest.run(&input).unwrap();
    let c = guest.circuit();
    let public = c.pub_io_words().iter().map(|&i| trace[i]).collect::<Vec<_>>();
    let written = public.iter().map(|&x| u8::try_from(x).unwrap()).collect::<Vec<_>>();
    let binding = [123; 50];
    let p = guest.prove(&input, &written, &binding, [9; 32]).unwrap();
    guest.verify(&written, &binding, &p).unwrap();
    assert_child("move", c, &public, &binding, &p);
}
