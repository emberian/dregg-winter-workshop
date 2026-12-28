// SPDX-License-Identifier: AGPL-3.0-or-later
use super::super::l1::tests::batch;
use super::super::l1::{ROOMS, shape_is};
use super::*;
use crate::sem_vm::{SemBinPcsPolicy, SemOutcome, SemProveOptions, SemVmProgram, TableOpening};
use crate::transparent_child::Form;
use dsig_binfield::{BinTarget, pcs::OpeningEncoding};
use dsig_field::duplex::DUPLEX_RATE;
use crate::verifier_machine::{DIGEST_WORDS, Descriptor};

fn room(name: &str) -> Room {
    ROOMS.iter().find(|r| r.0 == name).unwrap().1
}

/// What the duplex exposes on `absorbed` under the calls `calls`.
pub(crate) fn drawn(absorbed: &[u64], calls: &[(usize, bool)]) -> Vec<[u64; DUPLEX_RATE]> {
    let (mut state, mut words) = ([0u64; 25], absorbed.iter());
    let mut out = Vec::new();
    for &(n, exposes) in calls {
        (0..n).for_each(|i| state[i] ^= words.next().unwrap());
        state[n] ^= 0x30;
        state[16] ^= 1 << 63;
        dsig_field::keccak::keccak_p12(&mut state);
        if exposes {
            out.push(state[..DUPLEX_RATE].try_into().unwrap());
        }
    }
    assert!(words.next().is_none());
    out
}

/// The sponge of a tree's call, from its definition: blocks of 17 words, the last one padded.
fn sponge(words: &[u64], domain: u8) -> [u64; 25] {
    let mut state = [0u64; 25];
    let whole = words.len() / DUPLEX_RATE * DUPLEX_RATE;
    for block in words[..whole].chunks(DUPLEX_RATE) {
        block.iter().enumerate().for_each(|(i, w)| state[i] ^= w);
        dsig_field::keccak::keccak_p12(&mut state);
    }
    words[whole..].iter().enumerate().for_each(|(i, w)| state[i] ^= w);
    state[words.len() - whole] ^= domain as u64;
    state[16] ^= 1 << 63;
    dsig_field::keccak::keccak_p12(&mut state);
    state
}

/// Proofs in two rooms: the native verifier takes them, and their streams are what its transcript and its trees hash, call by call. A
/// changed word that is absorbed changes every block drawn after it.
#[test]
fn the_streams_are_what_a_verifier_hashes() {
    for (name, n) in [("small", 1), ("large", 10)] {
        let (p, _) = batch(n).prove_last_wire(LastOpening::ROOM, &room(name).counts().unwrap(), [7; 32]).unwrap();
        p.verify().unwrap();
        let (t, _, parts) = p.recorded().unwrap();
        let (s, params) = (p.schedule().unwrap(), p.params().unwrap());
        let view = p.view(&t, &parts);
        let trees = view.opened(&s, &params).unwrap();

        // The transcript is one duplex from the zero state.
        assert_eq!(s.duplex.iter().map(|c| c.0).sum::<usize>(), t.absorbed.len());
        assert_eq!(s.duplex.iter().filter(|c| c.1).count(), t.squeezed.len());
        assert_eq!(drawn(&t.absorbed, &s.duplex), t.squeezed);
        for at in (0..t.absorbed.len()).step_by(t.absorbed.len() / 24).chain([t.absorbed.len() - 1]) {
            let mut other = t.absorbed.clone();
            other[at] ^= 1 << (at % 64);
            // The call that takes the word, and the blocks exposed before it.
            let mut taken = 0;
            let call = s.duplex.iter().position(|c| { taken += c.0; taken > at }).unwrap();
            let before = s.duplex[..call].iter().filter(|c| c.1).count();
            let blocks = drawn(&other, &s.duplex);
            assert_eq!(blocks[..before], t.squeezed[..before], "{name}: word {at}");
            assert!(blocks[before..].iter().zip(&t.squeezed[before..]).all(|(a, b)| a != b), "{name}: word {at}");
            assert!(before < blocks.len());
        }

        // Each call of the trees is a sponge of its words, whose digest is beside them and is in the calls that name it.
        assert_eq!(trees.len(), s.tree_words());
        let place = |q: usize| t.squeezed.as_flattened()[s.places.0 + q] & ((1 << s.places.1) - 1);
        let (mut at, mut digests, dw) = (0, Vec::<Vec<u64>>::new(), s.digest);
        for c in &s.calls {
            let (words, state) = trees[at..][..c.words(dw) + DUPLEX_RATE].split_at(c.words(dw));
            at += words.len() + DUPLEX_RATE;
            let domain = if matches!(c, TreeCall::Leaf { .. }) { 0x1A } else { 0x1B };
            assert_eq!(sponge(words, domain)[..DUPLEX_RATE], *state);
            assert_eq!(c.permutations(dw), words.len() / DUPLEX_RATE + 1);
            match *c {
                TreeCall::Canopy { tree, level, index, below } => {
                    assert_eq!(words[2 * dw..], [tree as u64, level as u64, index as u64]);
                    assert!(below.is_none_or(|b| words[..2 * dw] == [&digests[b][..], &digests[b + 1]].concat()));
                }
                TreeCall::Leaf { query, tree, .. } => assert_eq!(words[words.len() - 1], (tree as u64) << 56 | place(query) >> s.trees[tree].shift),
                TreeCall::Node { query, tree, level, below, bit } => {
                    assert_eq!(words[2 * dw..], [tree as u64, level as u64, place(query) >> (bit + 1)]);
                    assert_eq!(words[dw * (place(query) >> bit & 1) as usize..][..dw], digests[below]);
                }
            }
            digests.push(state[..dw].to_vec());
        }
        // The values the opening's program is given are the drawn words' bits.
        let given = view.given(&s).unwrap();
        let (bits, words) = (s.places.1, 3 * ((s.queries + 3) / 3));
        assert_eq!(given.len(), words * bits + words / 3 * (64 - bits));
        for w in 0..words {
            let bit = |i: usize| if i < bits { given[bits * w + i][0] } else { given[bits * words + (64 - bits) * (w / 3) + i - bits][w % 3] };
            assert_eq!((0..64).fold(0, |x, i| x | bit(i) << i), t.squeezed.as_flattened()[s.places.0 - 1 + w]);
        }

        // The third stream: the runs' claims, the statement's bits, and from a row of their own the values given.
        crate::sem_vm::PLAIN_LAYOUTS.set(0);
        let [absorbed, exposed, exports, words] = p.streams().unwrap();
        assert_eq!(crate::sem_vm::PLAIN_LAYOUTS.get(), 1);
        let files = p.files().unwrap();
        let form = Form::of(p.program, &p.opening.policy(), &p.statement, &p.proof.trace_shape).unwrap();
        let expected = form.fixture_files(&t, p.proof.to_bytes().len()).unwrap();
        for (name, content) in expected {
            let actual = &files.iter().find(|f| f.0 == name).unwrap().1;
            if name == "shape.txt" {
                assert!(actual.starts_with(&content));
            } else {
                assert_eq!(actual, &content);
            }
        }
        assert_eq!((&absorbed, &exposed[..], &words), (&t.absorbed, t.squeezed.as_flattened(), &trees));
        let claims = t.exports().0;
        assert_eq!(exports[..claims.len()], claims);
        let varying: Vec<u64> = (0..).zip(absorbed.windows(32).find(|w| w[4..8] == p.statement.pre_root).unwrap()).filter(|(i, _)| *i > 3 && *i != 10).map(|(_, w)| *w).collect();
        for (i, w) in varying.iter().enumerate() {
            let at = |b: usize| &exports[claims.len() + 4 * (64 * i + b)..][..3];
            assert!((0..64).all(|b| *at(b) == [w >> b & 1, 0, 0]));
        }
        let from = (claims.len() + 256 * varying.len() - 1).next_multiple_of(25);
        given.iter().enumerate().for_each(|(v, x)| assert_eq!(exports[from + 25 * (v / 8) + 3 * (v % 8)..][..3], *x));

        // The counts are the schedule's.
        let n = p.permutations().unwrap();
        assert_eq!((n.transcript(), n.trees()), (s.duplex.len(), s.calls.iter().map(|c| c.permutations(dw)).sum()));

        // A changed word of a tree's opening is under no root, and the verifier refuses the proof.
        let mut other = p.clone();
        other.proof.opening.pcs.openings[1].siblings[3][9] ^= 4;
        assert!(other.verify().is_err() && other.streams().is_err() && other.view(&t, &parts).opened(&s, &params).is_err());
        other = p.clone();
        other.proof.opening.pcs.inner_roots.push(other.proof.opening.commitment.root);
        assert!(other.view(&t, &parts).schedule(&params, s.duplex.clone()).is_err());
        // A receiver of another opening refuses it.
        other = p.clone();
        other.opening.shape.grinding += 1;
        assert!(other.verify().is_err());
        println!("{name}: {n:?}, {} permutations; streams of {}, {}, {}, {} words, the given values from {from}", n.total(), absorbed.len(), exposed.len(), exports.len(), words.len());
    }
}

/// The files the emitter reads are the rooms' (`<room>-last` beside the room's own),
/// which `record_shapes <dir> last` writes.
#[test]
#[ignore = "no job of scripts/artifacts.tsv writes the directories"]
fn the_shapes_are_the_rooms() {
    for name in ["small", "large"] {
        shape_is(&format!("{name}-last"), room(name).last_wire_files(LastOpening::ROOM).unwrap());
    }
}

/// A proof in the room `large` as the files a last proof's prover reads, written to `SSQ_LAST_STREAMS`: each stream its length and its
/// words, little-endian.
#[test]
#[ignore = "writes a file"]
fn the_streams_of_a_proof_as_a_file() {
    let (p, _) = batch(10).prove_last_wire(LastOpening::ROOM, &room("large").counts().unwrap(), [8; 32]).unwrap();
    p.verify().unwrap();
    let of = |s: Vec<u64>| (s.len() as u32).to_le_bytes().into_iter().chain(s.iter().flat_map(|w| w.to_le_bytes())).collect::<Vec<u8>>();
    let streams = p.streams().unwrap();
    println!("streams of {:?} words", streams.each_ref().map(Vec::len));
    std::fs::write(std::env::var_os("SSQ_LAST_STREAMS").expect("a file to write"), streams.map(of).concat()).unwrap();
}

fn listed<const N: usize>(var: &str, default: &str) -> Vec<[usize; N]> {
    let text = std::env::var(var).unwrap_or(default.into());
    text.split_whitespace().map(|o| o.split(',').map(|n| n.parse().unwrap()).collect::<Vec<_>>().try_into().unwrap()).collect()
}

fn shaped([log_inv_rate, grinding, final_vars, first_fold, fold]: [usize; 5]) -> TableOpening {
    TableOpening { log_inv_rate, final_vars, grinding: grinding as u32, first_fold, fold }
}

/// The trees' permutations and the values a verifier folds, for a table of `2^LAST_WIRE_VARS` bits, under every shape of opening: no
/// proof is made. For each rate and grinding, the three least by rows, a permutation counted as 27 of them, a fold of a pair as one and a
/// term of the last polynomial as one.
#[test]
#[ignore = "a survey; prints"]
fn what_the_openings_of_a_table_hash() {
    let vars = std::env::var("LAST_WIRE_VARS").map_or(28, |v| v.parse().unwrap());
    for log_inv_rate in 2..=9 {
        for grinding in [20, 24, 28, 32] {
            let mut all = Vec::new();
            for final_vars in 6..=9 {
                for first in 4..=8 {
                    for fold in 2..=7 {
                        let Ok(p) = SemBinPcsPolicy::<dsig_binfield::BinExt>::table_params(vars, BinTarget::Common128, shaped([log_inv_rate, grinding, final_vars, first, fold])) else { continue };
                        let n = Permutations::of_trees(&p, None);
                        // Its transcript: the lanes, the rounds, the roots with the round after them, the last polynomial, the grinding and places.
                        let last = 3 * ((1 << final_vars) + 1);
                        let opening = 12 + p.total_folds() + (last + 6usize).div_ceil(16) + final_vars - 1 + (2 + p.queries).div_ceil(17);
                        let folded: usize = p.queries * p.fold_schedule.iter().map(|k| (1 << k) - 1).sum::<usize>();
                        let rows = 27 * (n.trees() + opening) + folded + (p.queries << final_vars);
                        all.push((rows, n.trees() + opening, p.queries, p.fold_schedule.clone(), final_vars, n, folded, p.queries << final_vars));
                    }
                }
            }
            all.sort_by_key(|a| (a.0, a.3.clone(), a.4));
            all.dedup_by(|a, b| a.3 == b.3 && a.4 == b.4);
            for (rows, total, q, folds, final_vars, n, folded, last) in all.into_iter().take(3) {
                println!("2^-{log_inv_rate} grinding {grinding}: {q} queries, folds {folds:?} final {final_vars}: {rows} rows; {total} = {} leaves + {} nodes + {} canopies + {} transcript; {folded} folds, {last} terms of the last polynomial", n.leaves, n.nodes, n.canopies, total - n.trees());
            }
        }
    }
}

/// Proofs in the room `LAST_WIRE_ROOM` under the openings `LAST_WIRE_OPENINGS`, each `rate,grinding,final,first,fold`: what a verifier
/// hashes, the bytes, and the prover's time and the most memory the process has had by then.
#[test]
#[ignore = "a survey; prints"]
fn what_a_last_proof_would_hash() {
    let name = std::env::var("LAST_WIRE_ROOM").unwrap_or("large".into());
    let counts = room(&name).counts().unwrap();
    let encodings = if std::env::var_os("LAST_WIRE_MERGED").is_some() { &[OpeningEncoding::CanopyPaths, OpeningEncoding::Merged][..] } else { &[OpeningEncoding::CanopyPaths] };
    for o in listed::<5>("LAST_WIRE_OPENINGS", "4,20,6,5,4 6,20,6,5,4 8,20,6,5,4") {
        for &encoding in encodings {
            let exec = batch(if name == "small" { 1 } else { 10 }).run().unwrap();
            let t = std::time::Instant::now();
            let p = LastWireProof::of(step_book(), exec, LastOpening { encoding, ..LastOpening::paths(shaped(o)) }, &counts, [3; 32]).unwrap();
            let proved = t.elapsed();
            let taken = p.verify();
            let (n, params) = (p.permutations().unwrap(), p.params().unwrap());
            let peak = std::fs::read_to_string("/proc/self/status").ok().and_then(|s| s.lines().find(|l| l.starts_with("VmHWM")).map(|l| l[6..].trim().to_string()));
            let absorbed = p.transcript().unwrap().absorbed.len();
            println!(
                "ROW {name} {encoding:?} 2^-{} grinding {} folds {:?} final {}: {} queries; {n:?}; transcript {} trees {} total {}; {absorbed} words absorbed; {} bytes; proved in {:.2} s, peak {}; {}",
                params.log_inv_rate, params.pow_bits, params.fold_schedule, params.final_vars, params.queries, n.transcript(), n.trees(), n.total(),
                p.proof.to_bytes().len(), proved.as_secs_f64(), peak.unwrap_or_default(), if taken.is_ok() { "accepted" } else { "REFUSED" }
            );
        }
    }
}

fn verifier(name: &str) -> Vec<u8> {
    let at = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../panzk-zkvm")).join("artifacts/sem_vm/verifier").join(name);
    std::fs::read(&at).unwrap_or_else(|e| panic!("{}: {e} (scripts/emit-all panzk/verifier)", at.display()))
}

/// The descriptor emitted for the shape `name`.
pub(crate) fn descriptor(name: &str) -> Descriptor {
    Descriptor::from_bytes(&verifier(&format!("{name}/verifier.desc"))).unwrap()
}

/// The one verifier, Lean's `TransparentMachine.machineBook`, accepts `p` by the descriptor of the shape `name`, the opening with it,
/// and returns where the descriptor's name and the statement are. It does not accept when a word of anything it reads is changed.
pub(crate) fn one_verifier_takes(name: &str, p: &LastWireProof) {
    let book = SemVmProgram::from_lean_book_bytes(&verifier("verifier.sembook")).unwrap();
    let descriptor = descriptor(name);
    let streams = p.streams().unwrap();
    let block = descriptor.main_block(&streams).unwrap();
    // A preceding odd cell needs padding. All addresses in the descriptor stay block-relative.
    let mut heap = vec![7, 9];
    assert_eq!(descriptor.append_main_block(&mut heap, &streams).unwrap(), 2);
    assert_eq!(&heap[..4], &[7, 9, 0, 0]);
    assert_eq!(&heap[4..], block.as_slice());
    drop(heap);
    drop(streams);
    let run = |heap: Vec<u64>| book.execute(0, 0, 0, 1 << 40, [0; 4], heap);
    let exec = run(block.clone()).unwrap();
    for (r, lanes) in book.regions().iter().zip(&exec.activation_counts) {
        println!("{name} {:<20} {lanes:>6} lanes of {:>4} words, {:>3} reads", r.name, r.system.word_count, r.arena_ports.len());
    }
    println!("{name}: a descriptor of {} words, a heap of {}", descriptor.words().len(), block.len());
    assert_eq!(exec.statement.outcome, SemOutcome::Ok, "{name}");
    let out = 2 * exec.statement.ret0 as usize;
    assert_eq!(block[out..out + DIGEST_WORDS], descriptor.digest());
    // The statement follows the name: the roots, the run's words, the arguments and the outputs.
    let s = &p.statement;
    let said = &block[out + DIGEST_WORDS..];
    assert_eq!((&said[4..8], &said[11..15]), (&s.pre_root[..], &s.settled_root[..]));
    assert_eq!(said[15..15 + s.args.len()], s.args[..]);
    assert_eq!(said[15 + s.args.len()..][..s.outs.len()], s.outs[..]);

    let head = |i: usize| block[i] as usize;
    for (what, at) in [
        ("a call", head(2) + 3),
        ("the header", head(4) + 20),
        ("a message", head(4) + 900),
        ("a drawn word", head(5) + 40),
        ("an export", head(10) + 2),
        ("a tree's block", head(13) + 5),
        ("a digest", head(13) + 11),
        ("a column", head(15) + 7),
        ("a register", 2 * head(8) + 4 * 9),
        ("a gate", 2 * block[2 * head(6) + 8 + 2] as usize + 5),
        ("the name", out + 1),
        ("the statement", out + DIGEST_WORDS + 5),
    ] {
        let mut changed = block.clone();
        changed[at] ^= 1 << 3;
        assert!(!matches!(run(changed), Ok(e) if e.statement.outcome == SemOutcome::Ok), "{name}: {what} was changed");
    }
}

/// One book takes proofs in the rooms whose batches are folded, each by its room's descriptor: other programs, transcripts, folds and trees.
#[test]
fn one_verifier_reads_the_shape_of_its_proof() {
    let rooms = super::super::fold::ROOMS;
    for (name, n) in rooms.into_iter().zip([1, 10]) {
        let (p, _) = batch(n).prove_last_wire(LastOpening::ROOM, &super::super::fold::room(name).unwrap().counts().unwrap(), [7; 32]).unwrap();
        one_verifier_takes(name, &p);
    }
    assert_ne!(descriptor(rooms[0]).digest(), descriptor(rooms[1]).digest());
}

/// What it costs to prove that the verifier accepted a proof, transparent, and what the proof is.
#[test]
#[ignore = "a measurement; prints"]
fn what_a_verified_proof_costs() {
    let name = std::env::var("VERIFIER_ROOM").unwrap_or("open".into());
    let book = SemVmProgram::from_lean_book_bytes(&verifier("verifier.sembook")).unwrap();
    let (p, _) = batch(if name == "small" { 1 } else { 10 }).prove_last_wire(LastOpening::ROOM, &super::super::fold::room(&name).unwrap().counts().unwrap(), [7; 32]).unwrap();
    let block = descriptor(&name).main_block(&p.streams().unwrap()).unwrap();
    let exec = book.execute(0, 0, 0, 1 << 40, [0; 4], block).unwrap();
    let table = book.assemble_plain_table(&exec, false).unwrap();
    println!("{name}: committed {} bits, a table of 2^{}", table.layout.committed_data_bits(), table.layout.committed_vars());
    drop(table);
    let t = std::time::Instant::now();
    let proof = book.prove(&exec, &SemProveOptions::new(super::super::fold::policy(), [5; 32])).unwrap();
    let proved = t.elapsed();
    let t = std::time::Instant::now();
    book.verify(&exec.statement, &proof, &super::super::fold::policy()).unwrap();
    let peak = std::fs::read_to_string("/proc/self/status").ok().and_then(|s| s.lines().find(|l| l.starts_with("VmHWM")).map(|l| l[6..].trim().to_string()));
    println!("{name}: proved in {proved:.1?}, {} bytes, verified in {:.1?}, peak {}", proof.to_bytes().len(), t.elapsed(), peak.unwrap_or_default());
}
