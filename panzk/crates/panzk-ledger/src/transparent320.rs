// SPDX-License-Identifier: AGPL-3.0-or-later
//! Standard128 hiding slab receiver. Registration depends on the circuit and ABI only.
//! The proof on the wire stays merged. The heap holds each path in draw order,
//! including repeated queries and symbols recovered from the preceding stage.
//!
//! Generate the registration with `scripts/emit-all panzk/recorded-320 panzk/verifier320`.
//! Load `verifier.desc` as [`crate::verifier_machine::Descriptor320`], then pass
//! [`wallet_streams`] to its `main_block` and run `verifier.sembook` at region 0.
//! On success the record at relative word `2 * ret0` contains the six-word descriptor
//! name, 37 statement words and the four little-endian words of the binding.
//! The parent checks these against its registered name and expected spend.
//! The outer proof and its security policy are separate from this receiver.

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::fmt::Write as _;

use dsig_binfield::pcs::OpenedFibers;
use dsig_binfield::{BinDigest, BinExt, GF2_64};
use dsig_field::binmerkle::bin_leaf_addr;
use dsig_field::duplex::DUPLEX_RATE;
use dsig_field::keccak::{DOMAIN_LEAF, DOMAIN_NODE, turboshake256};
use dsig_field::merkle::octopus_root_from_opening;
use dsig_slab::slab_circuit::{LoadedSlabCircuit, SlabCircuitError, SlabCircuitProof, machine};
use dsig_slab::zk::{ZkSlabOpening, ZkUniformOpening};

use crate::sem_vm::SemVmError;
use crate::solana_squared::shielded_spend::{Proven, Spend, spend_circuit};

fn refused(e: SlabCircuitError) -> SemVmError {
    SemVmError::Opening(format!("Standard128 slab: {e:?}"))
}

/// Shape for the five-word Lean emitter. The context is a 32-byte binding.
pub fn shape(circuit: &LoadedSlabCircuit) -> Result<String, SemVmError> {
    let sh = machine::shape320(circuit, 32).map_err(refused)?;
    let p = sh.params;
    let mut out = String::new();
    writeln!(out, "standard128 {} {} {} {} {}", p.log_inv_rate, p.pow_bits, p.queries, p.final_vars, p.digest_width().words()).unwrap();
    writeln!(out, "statement {} {} 32", sh.public_at, circuit.pub_io_words().len()).unwrap();
    for (key, words) in [
        ("folds", p.fold_schedule.into_iter().map(|x| x as u64).collect()),
        ("binding", sh.header), ("products", sh.products), ("linear", sh.linear),
        ("wiring", sh.wiring), ("runs", sh.public_runs), ("tiling", sh.tiling), ("bank", sh.bank),
    ] {
        out.push_str(key);
        for w in words {
            write!(out, " {w}").unwrap();
        }
        out.push('\n');
    }
    Ok(out)
}

fn bad(reason: &str) -> SemVmError {
    SemVmError::Opening(format!("Standard128 slab: {reason}"))
}

fn digest(d: &BinDigest) -> impl Iterator<Item = u64> + '_ {
    d.chunks_exact(8).map(|w| u64::from_le_bytes(w.try_into().expect("eight bytes")))
}

/// A sponge record is its whole message and all 17 rate words of the last permutation.
/// SemVM checks the whole record, including the 11 unused rate words.
fn sponge(out: &mut Vec<u64>, domain: u8, words: impl IntoIterator<Item = u64>) {
    let start = out.len();
    out.extend(words);
    let bytes: Vec<_> = out[start..].iter().flat_map(|x| x.to_le_bytes()).collect();
    let mut block = [0; DUPLEX_RATE * 8];
    turboshake256(&bytes, domain, &mut block);
    out.extend(block.chunks_exact(8).map(|b| u64::from_le_bytes(b.try_into().expect("eight bytes"))));
}

fn coin(block: &[u64], i: usize) -> BinExt {
    BinExt(std::array::from_fn(|j| GF2_64(block[5*i+j])))
}

/// Rebuild the omitted symbols once per distinct fiber. Use the native merged
/// tree walk to index the two children of every visited parent. No assumption
/// that the next sibling is necessarily a digest from the wire is valid here.
fn trees(rec: &machine::Recording, opening: &ZkUniformOpening) -> Result<Vec<u64>, SemVmError> {
    let (p, pcs) = (&rec.params, &opening.pcs);
    let hash = p.merkle_hash();
    let blocks = &rec.tap.squeezed[rec.blocks + 1..];
    let folds = blocks[..p.total_folds()].iter().map(|b| (coin(b, 0), coin(b, 1))).collect::<Vec<_>>();
    let heights = p.stage_leaf_bits();
    let mask = (1u64 << heights[0]) - 1;
    let drawn: Vec<_> = blocks[p.word_vars..].as_flattened()[1..=p.queries].iter().map(|x| (x & mask) as usize).collect();
    let mut places = drawn.clone();
    places.sort_unstable();
    places.dedup();
    let fibers = OpenedFibers::rebuild(p, pcs, places, &folds, &p.subspaces(p.word_vars + 1))
        .map_err(|e| bad(&format!("merged fibers: {e:?}")))?;
    let mut parents = Vec::new();
    for (s, stage) in fibers.stages.iter().enumerate() {
        let width = 1 << p.fold_schedule[s];
        let tree = s as u64;
        let leaves: Vec<_> = stage.queries.iter().enumerate().map(|(i, &pos)| {
            let at = i * width..(i+1)*width;
            let d = if s == 0 {
                hash.hash_field_leaf(tree, pos as u64, &pcs.openings[0].base_fibers[at])
            } else {
                hash.hash_field_leaf(tree, pos as u64, &stage.fibers[at])
            };
            (pos, d)
        }).collect();
        let nodes = RefCell::new(BTreeMap::new());
        let root = octopus_root_from_opening(heights[s], &leaves, &pcs.openings[s].siblings, |level, index, left, right| {
            nodes.borrow_mut().insert((level as usize, index as usize), (*left, *right));
            hash.hash_node(tree, level, index, left, right)
        });
        let expected = if s == 0 { opening.commitment.root } else { pcs.inner_roots[s-1] };
        if root != Some(expected) {
            return Err(bad("merged opening has another root"));
        }
        parents.push(nodes.into_inner());
    }
    let mut out = Vec::new();
    for mut place in drawn {
        for (s, stage) in fibers.stages.iter().enumerate() {
            let width = 1 << p.fold_schedule[s];
            // Draws already index stage-0 fibers. Match OpenedFibers::rebuild_from.
            if s != 0 { place >>= p.fold_schedule[s]; }
            let i = stage.queries.binary_search(&place).map_err(|_| bad("missing fiber"))?;
            let at = i * width..(i+1)*width;
            let addr = bin_leaf_addr(s as u64, place as u64);
            if s == 0 {
                let fiber = &pcs.openings[0].base_fibers[at];
                sponge(&mut out, DOMAIN_LEAF, fiber.iter().map(|x| x.0).chain([addr]));
            } else {
                let fiber = &stage.fibers[at];
                sponge(&mut out, DOMAIN_LEAF, fiber.iter().flat_map(|x| x.0.map(|w| w.0)).chain([addr]));
            }
            for level in 1..=heights[s] {
                let index = place >> level;
                let (left, right) = parents[s].get(&(level, index)).ok_or_else(|| bad("missing parent"))?;
                let words = digest(left).chain(digest(right)).chain([s as u64, level as u64, index as u64]);
                sponge(&mut out, DOMAIN_NODE, words);
            }
        }
    }
    Ok(out)
}

/// Record a verified wallet proof for `Descriptor320::main_block`. The
/// circuit, public statement and binding come from the receiver.
pub fn streams(
    circuit: &LoadedSlabCircuit, public: &[u64], binding: &[u8; 32], proof: &SlabCircuitProof,
) -> Result<[Vec<u64>; 4], SemVmError> {
    if public.len() != 37 || circuit.pub_io_len() != public.len() {
        return Err(bad("expected 37 public words"));
    }
    let rec = machine::record320(circuit, public, binding, proof).map_err(refused)?;
    let ZkSlabOpening::Uniform(o) = &proof.opening;
    let tree_words = trees(&rec, o)?;
    let mut exports = Vec::new();
    for w in public {
        for i in 0..64 {
            exports.extend([w >> i & 1, 0, 0, 0, 0, 0]);
        }
    }
    let draw = rec.blocks + 1 + rec.params.word_vars;
    for w in &rec.tap.squeezed[draw..].as_flattened()[..=rec.params.queries] {
        for i in 0..64 {
            exports.extend([w >> i & 1, 0, 0, 0, 0]);
        }
    }
    Ok([rec.tap.absorbed, rec.tap.squeezed.into_flattened(), exports, tree_words])
}

/// The receiver supplies the scope, withdrawal and binding. Only the
/// existing Offchain wallet variant is admissible at this entry point.
/// Pin the descriptor and compare all 37 returned words and the binding
/// in the parent, as with any other SemVM child.
pub fn wallet_streams(
    spend: &Spend, scope: &[u8; 32], withdrawal: (&[u8; 32], u64), binding: &[u8; 32],
) -> Result<[Vec<u64>; 4], SemVmError> {
    let Proven::Here(proof) = &spend.proof else {
        return Err(bad("expected the Offchain wallet proof"));
    };
    streams(spend_circuit(), &spend.words_of(scope, withdrawal, binding), binding, proof)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::sem_vm::{SemOutcome, SemVmProgram};
    use crate::solana_squared::shielded_note::{Owned, Spending, owner_of};
    use crate::transparent_child::duplex_call;
    use crate::verifier_machine::{Descriptor, Descriptor320};
    use dreggference_wire::pool5::{DrgPool5Note, POOL5_QUAD_DEPTH, SparsePool5Tree};
    use dsig_binfield::{BinZkProfile, pcs::OpeningEncoding};

    fn replay(desc: &Descriptor320, words: &[u64]) -> Vec<u64> {
        let mut input = words.iter();
        let mut state = [0; 25];
        let mut draws = Vec::new();
        for (n, draw) in desc.calls() {
            assert!(duplex_call(&mut state, n, &mut input));
            if draw {
                draws.extend_from_slice(&state[..DUPLEX_RATE]);
            }
        }
        assert!(input.next().is_none());
        draws
    }

    /// Corrupt just the last byte of a sibling, then rehash the full
    /// branch. Only the comparison with the pinned root should fail.
    fn change_path(ss: &mut [Vec<u64>; 4], rec: &machine::Recording) {
        let p = &rec.params;
        let height = p.stage_leaf_bits()[0];
        let mut index = ss[1][17*(rec.blocks + 1 + p.word_vars)+1] as usize;
        let mut at = (1usize << p.fold_schedule[0]) + 1 + DUPLEX_RATE;
        let words = &mut ss[3];
        for level in 0..height {
            if level == 0 {
                words[at + 6*((index & 1)^1) + 5] ^= 1 << 63;
            } else {
                words.copy_within(at-17..at-11, at+6*(index & 1));
            }
            let mut record = Vec::new();
            sponge(&mut record, DOMAIN_NODE, words[at..at+15].iter().copied());
            words[at..at+32].copy_from_slice(&record);
            index >>= 1;
            at += 32;
        }
    }

    #[test]
    fn standard128_pool5_receiver() {
        let dir = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../panzk-zkvm")).join("artifacts/sem_vm/verifier320");
        let bytes = std::fs::read(dir.join("verifier.desc")).unwrap();
        let desc = Descriptor320::from_bytes(&bytes).unwrap();
        assert!(Descriptor::from_bytes(&bytes).is_err());
        let book = SemVmProgram::from_lean_book_bytes(&std::fs::read(dir.join("verifier.sembook")).unwrap()).unwrap();
        let (key, guard, scope, binding) = ([1; 32], [2; 32], [3; 32], [4; 32]);
        let note = |n, salt| DrgPool5Note::standard([0; 32], n, owner_of(&key, &guard), [salt; 24]);
        let owned = Owned { key, guard, note: note(1000, 5) };
        let mut tree = SparsePool5Tree::new(POOL5_QUAD_DEPTH).unwrap();
        let (at, _) = tree.insert(owned.note.commitment()).unwrap();
        let spending = Spending::new(scope, binding, &owned, at, &tree, [note(600, 7), note(0, 8), note(0, 9)], 400).unwrap();
        let raw = spending.prove(BinZkProfile::Standard128, [6; 32]).unwrap().to_bytes();
        let spend = Spend::from_bytes(&raw).unwrap();
        assert_eq!(spend.to_bytes(), raw);
        let c = spend_circuit();
        let public = spend.words(&scope, 400, &binding);
        assert_eq!((c.num_words(), public.len()), (12378, 37));
        let Proven::Here(proof) = &spend.proof else { panic!("expected the wallet's native proof") };
        let rec = machine::record320(c, &public, &binding, proof).unwrap();
        let sh = machine::shape320(c, binding.len()).unwrap();
        assert_eq!(sh.header.len(), rec.header_words);
        assert_eq!(rec.params.target, dsig_binfield::BinTarget::Qrom128);
        assert!(rec.params.is_row());
        assert_eq!(rec.params.encoding, OpeningEncoding::Merged);
        assert_eq!(rec.params.digest_width().words(), 6);
        assert_eq!(rec.tap.calls.iter().map(|k| (k.blk_len, k.is_squeeze)).collect::<Vec<_>>(), desc.calls().collect::<Vec<_>>());
        let ss = wallet_streams(&spend, &scope, (&[0; 32], 400), &binding).unwrap();
        assert_eq!(ss[1], replay(&desc, &ss[0]));
        let bad_checks = |s: &[Vec<u64>; 4]| desc.checks(s).unwrap().into_iter().flatten().enumerate()
            .filter_map(|(i, x)| (x != BinExt([GF2_64(0); 5])).then_some(i)).collect::<Vec<_>>();
        let bad = bad_checks(&ss);
        assert!(bad.is_empty(), "{} nonzero checks starting at {:?}", bad.len(), bad.iter().take(20).collect::<Vec<_>>());
        // The descriptor is relative to its parent block. Start after
        // a four-word prefix to exercise alignment and relocation.
        let run = |base, block| book.execute(0, 0, base, 1 << 40, [0; 4], block);
        let mut block = vec![0xdead_beef; 4];
        let base = desc.append_main_block(&mut block, &ss).unwrap();
        assert_eq!(base, 4); // cells
        let e = run(base, block.clone()).unwrap();
        println!("{} proof bytes, {} descriptor words, {} heap words, activations {:?}",
            proof.byte_len(), desc.words().len(), block.len(), e.activation_counts);
        assert_eq!(e.statement.outcome, SemOutcome::Ok);
        let at = 2 * (base + e.statement.ret0) as usize;
        assert_eq!(block[at..at+6], desc.digest());
        assert_eq!(block[at+6..at+43], public);
        assert_eq!(block[at+43..at+47], [u64::from_le_bytes([4; 8]); 4]);
        drop(e);
        drop(block);

        // Flip a public word, a folding polynomial, and the opened value
        // of the masked product check. Locate the actual mask opening from
        // its five words, independently of the run's schedule.
        let z = proof.and_proof.opened()[0].0.map(|x| x.0);
        let positions = ss[0].windows(5).enumerate().filter_map(|(i,w)| (w == z).then_some(i)).collect::<Vec<_>>();
        assert_eq!(positions.len(), 1);
        let round = rec.lanes + 320;
        let ZkSlabOpening::Uniform(o) = &proof.opening;
        assert_eq!(ss[0][round..round+5], o.pcs.sumcheck[0][0].0.map(|x| x.0));
        for (name, i) in [("public", sh.public_at), ("round", round+4), ("mask", positions[0]+4), ("path", 0)] {
            let mut changed = ss.clone();
            if name == "path" {
                change_path(&mut changed, &rec);
            } else {
                changed[0][i] ^= 1;
                changed[1] = replay(&desc, &changed[0]);
            }
            assert!(!bad_checks(&changed).is_empty(), "arithmetic accepted {name}");
            let block = desc.main_block(&changed).unwrap();
            assert_eq!(run(0, block).unwrap().statement.outcome, SemOutcome::Trap, "expected a trap for {name}");
        }

        // Test refusal before recording too, using the native proof fields.
        assert!(wallet_streams(&spend, &scope, (&[0; 32], 400), &[8; 32]).is_err());
        let mut wrong = public.clone();
        wrong[0] ^= 1;
        assert!(streams(c, &wrong, &binding, proof).is_err());
        for part in 0..3 {
            let mut changed = proof.clone();
            match part {
                0 => changed.and_proof.tamper_for_test(|_, _, _, opened| opened[0].0[4].0 ^= 1),
                1 => {
                    let ZkSlabOpening::Uniform(o) = &mut changed.opening;
                    o.pcs.sumcheck[0][0].0[4].0 ^= 1;
                }
                _ => {
                    let ZkSlabOpening::Uniform(o) = &mut changed.opening;
                    o.pcs.openings[0].siblings[0][47] ^= 0x80;
                }
            }
            assert!(streams(c, &public, &binding, &changed).is_err());
        }
    }
}
