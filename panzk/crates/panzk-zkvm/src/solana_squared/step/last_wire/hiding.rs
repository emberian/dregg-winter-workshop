// SPDX-License-Identifier: AGPL-3.0-or-later
//! A ZKU1 child. The registration files depend on the pinned circuit and ABI
//! alone. The machine checks the opening, duplex and all bank equations in one
//! program, so the exports carry only bit decompositions.
//!
//! To register an SLBC, run `record_hiding DIR CIRCUIT CONTEXT_BYTES`, then
//! `panzk-verifier-emit --hiding DIR`. Pin the resulting descriptor digest
//! in the parent. Pass [`streams`] to the descriptor's `main_block`. At
//! `2 * ret0` the machine states the four-word digest, the circuit's public
//! words in order and the context packed little-endian with zero padding.
//! The parent compares all three with its own expected values. A credential
//! child establishes the slab statement only. The surrounding credential
//! policy still has to authenticate the issuer, holder and freshness.
//!
//! The registered Pool5 context is the spend binding (32 bytes). The
//! credential example uses the presentation domain followed by a 32-byte
//! binding (62 bytes total). A different length needs its own descriptor.
use super::*;
use dsig_slab::slab_circuit::{LoadedSlabCircuit, SlabCircuitProof, machine};
use dsig_slab::zk::ZkSlabOpening;

fn refused(e: dsig_slab::slab_circuit::SlabCircuitError) -> SemVmError {
    SemVmError::Opening(format!("hiding slab child: {e:?}"))
}

/// The four streams for [`crate::verifier_machine::Descriptor::main_block`].
pub fn streams(
    circuit: &LoadedSlabCircuit, public: &[u64], context: &[u8], proof: &SlabCircuitProof<BinExt192>,
) -> Result<[Vec<u64>; 4], SemVmError> {
    let machine::Recording { tap, params, header_words, lanes, blocks } =
        machine::record(circuit, public, context, proof).map_err(refused)?;
    let ZkSlabOpening::Uniform(o) = &proof.opening;
    let view = OpeningView {
        absorbed: &tap.absorbed, squeezed: &tap.squeezed, lanes, blocks, header: header_words,
        root: &o.commitment.root, pcs: &o.pcs,
    };
    let schedule = view.schedule(&params, tap.calls.iter().map(|c| (c.blk_len, c.is_squeeze)).collect())?;
    let trees = view.opened(&schedule, &params)?;
    let mut exports = Vec::new();
    for w in public {
        for b in 0..64 {
            exports.extend([w >> b & 1, 0, 0, 0]);
        }
    }
    if context.len() % 8 != 0 {
        // Three words ending at the last, partial context word. Its high
        // bytes must vanish even though the context is a free input.
        let end = header_words - 5;
        for (i, w) in tap.absorbed[end-3..end].iter().enumerate() {
            for b in 0..if i == 2 { 8 * (context.len() % 8) } else { 64 } {
                exports.extend([w >> b & 1, 0, 0, 0]);
            }
        }
    }
    view.append_given(&mut exports, &schedule)?;
    Ok([tap.absorbed, tap.squeezed.into_flattened(), exports, trees])
}

/// Write these files into one directory for `panzk-verifier-emit --hiding <dir>`.
/// The statement lists the public words, then the context in little-endian words.
pub fn files(circuit: &LoadedSlabCircuit, context_bytes: usize) -> Result<Vec<(&'static str, String)>, SemVmError> {
    let sh = machine::shape(circuit, context_bytes).map_err(refused)?;
    let mut shape = String::new();
    opening_shape(&mut shape, &sh.params)?;
    writeln!(shape, "statement {} {} {}", sh.public_at, circuit.pub_io_words().len(), context_bytes).unwrap();
    for (key, words) in [
        ("binding", sh.header), ("products", sh.products), ("linear", sh.linear), ("wiring", sh.wiring),
        ("runs", sh.public_runs), ("tiling", sh.tiling), ("bank", sh.bank),
    ] {
        shape.push_str(key);
        for w in words {
            write!(shape, " {w}").unwrap();
        }
        shape.push('\n');
    }
    Ok(vec![("shape.txt", shape)])
}

#[cfg(test)]
pub(crate) fn assert_child(
    name: &str, c: &LoadedSlabCircuit, public: &[u64], context: &[u8], proof: &SlabCircuitProof<BinExt192>,
) {
    use crate::sem_vm::SemOutcome;
    use crate::verifier_machine::DIGEST_WORDS;
    let desc = super::tests::descriptor(name);
    let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("artifacts/sem_vm/verifier");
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
    let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("artifacts/rvlift_art/gen_art_move");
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
