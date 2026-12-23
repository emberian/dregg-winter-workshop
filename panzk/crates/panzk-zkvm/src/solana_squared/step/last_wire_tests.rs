// SPDX-License-Identifier: AGPL-3.0-or-later
use super::super::l1::ROOMS;
use super::super::l1::tests::batch;
use super::*;

fn room(name: &str) -> Room {
    ROOMS.iter().find(|r| r.0 == name).unwrap().1
}

/// What the duplex exposes on `absorbed` under the calls `calls`.
fn drawn(absorbed: &[u64], calls: &[(usize, bool)]) -> Vec<[u64; DUPLEX_RATE]> {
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
    let shape = TableOpening { log_inv_rate: 4, final_vars: 6, grinding: 16, first_fold: 5, fold: 4 };
    for (name, n) in [("small", 1), ("large", 10)] {
        let (p, _) = batch(n).prove_last_wire(LastOpening::paths(shape), &room(name).counts().unwrap(), [7; 32]).unwrap();
        p.verify().unwrap();
        let (t, s) = (p.transcript().unwrap(), p.schedule().unwrap());
        let trees = p.opened(&t, &s).unwrap();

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
            let (words, digest) = trees[at..][..c.words(dw) + dw].split_at(c.words(dw));
            at += words.len() + dw;
            let domain = if matches!(c, TreeCall::Leaf { .. }) { 0x1A } else { 0x1B };
            assert_eq!(sponge(words, domain)[..dw], *digest);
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
            digests.push(digest.to_vec());
        }
        // The counts are the schedule's.
        let n = p.permutations().unwrap();
        assert_eq!((n.transcript(), n.trees()), (s.duplex.len(), s.calls.iter().map(|c| c.permutations(dw)).sum()));

        // A changed word of a tree's opening is under no root, and the verifier refuses the proof.
        let mut other = p.clone();
        other.proof.opening.pcs.openings[1].siblings[3][9] ^= 4;
        assert!(other.verify().is_err() && other.opened(&t, &s).is_err());
        // A receiver of another opening refuses it.
        other = p.clone();
        other.opening.shape.grinding += 1;
        assert!(other.verify().is_err());
        println!("{name}: {n:?}, {} permutations; streams of {}, {}, {} words", n.total(), t.absorbed.len(), 17 * t.squeezed.len(), trees.len());
    }
}

fn listed<const N: usize>(var: &str, default: &str) -> Vec<[usize; N]> {
    let text = std::env::var(var).unwrap_or(default.into());
    text.split_whitespace().map(|o| o.split(',').map(|n| n.parse().unwrap()).collect::<Vec<_>>().try_into().unwrap()).collect()
}

fn shaped([log_inv_rate, grinding, final_vars, first_fold, fold]: [usize; 5]) -> TableOpening {
    TableOpening { log_inv_rate, final_vars, grinding: grinding as u32, first_fold, fold }
}

/// The trees' permutations and the values a verifier folds, for a table of `2^LAST_WIRE_VARS` bits, under every shape of opening: no
/// proof is made. For each rate and grinding, the least by permutations and what else is near it.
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
                        all.push((n.trees() + opening, p.queries, p.fold_schedule.clone(), final_vars, n, folded, p.queries << final_vars));
                    }
                }
            }
            all.sort_by_key(|a| (a.0, a.5));
            all.dedup_by(|a, b| a.2 == b.2 && a.3 == b.3);
            for (total, q, folds, final_vars, n, folded, last) in all.into_iter().take(3) {
                println!("2^-{log_inv_rate} grinding {grinding}: {q} queries, folds {folds:?} final {final_vars}: {total} = {} leaves + {} nodes + {} canopies + {} transcript; {folded} folds, {last} terms of the last polynomial", n.leaves, n.nodes, n.canopies, total - n.trees());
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
            let p = LastWireProof::of(step_book(), exec, LastOpening { shape: shaped(o), encoding }, &counts, [3; 32]).unwrap();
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
