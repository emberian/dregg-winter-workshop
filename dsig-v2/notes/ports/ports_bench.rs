//! One port connected three ways on the slab, alone: the same host and record, linked by a lookup
//! (`PointerLinkCo`, with its pointer segment) or by the adjacent / aligned check. Counts (with
//! `--features dsig-field/opcount`) and times of the link's prover and verifier, its proof bytes and
//! the bits it adds to the committed table.
//!
//! `ports_bench exec <lane_vars>`: lanes of 16 words, record `(en, a, b, c, d, e, f, g)` at words
//! 0..8, a call port at words 8..16 (column 0 its `en`), every lane but the last of a chain calling
//! the next. `ports_bench perm <lane_vars>`: lanes of 64 words, a state at 0..25 and its
//! permutation at 32..57, a `KeccakCo` companion of `2^lane_vars` instances.

use std::time::Instant;

use dsig_binfield::{BinTarget, BinTranscript};
use dsig_field::keccak::keccak_p;
use dsig_field::opcount::{ENABLED, OPS, snapshot};
use dsig_field::rng::XofRng;
use dsig_slab::adjacent_link::{AdjacentHost, AdjacentLinkCo, RecordSource, StaticSource, StaticTarget};
use dsig_slab::aligned_link::{AlignedHost, AlignedLinkCo, AlignedPort};
use dsig_slab::keccak::{KeccakCo, Variant};
use dsig_slab::pointer_link::{LinkHost, LinkPort, LinkTarget, PointerLinkCo, TargetPart};
use dsig_slab::{CoProver, CoVerifier, Layout, SegId, SlabProver, SlabVerifier};

fn ops(before: [u64; OPS.len()]) -> String {
    let a = snapshot();
    OPS.iter().zip(before.iter().zip(a)).filter(|(_, (b, a))| *a > **b).map(|(o, (b, a))| format!("{o:?}={}", a - b)).collect::<Vec<_>>().join(" ")
}

/// Run `co` alone on the table (prove, open, verify) `reps` times; print its counts and times.
fn bench<C>(label: &str, layout: &Layout, words: &[u64], co: &C, bytes: impl Fn(&<C as CoProver>::Proof) -> usize, extra_bits: usize)
where
    C: CoProver + CoVerifier<Proof = <C as CoProver>::Proof>,
    <C as CoProver>::Error: core::fmt::Debug,
    <C as CoVerifier>::Error: core::fmt::Debug,
{
    let reps: usize = std::env::var("REPS").ok().and_then(|v| v.parse().ok()).unwrap_or(3);
    let (mut tp, mut tv) = (f64::MAX, f64::MAX);
    let (mut op_p, mut op_v, mut nb) = (String::new(), String::new(), 0);
    for rep in 0..reps {
        let mut t = BinTranscript::new(b"ports-bench");
        let mut sp = SlabProver::commit(layout.clone(), words.to_vec(), BinTarget::Classical128, dsig_binfield::Destination::Offchain, b"", &mut t).unwrap();
        let b = snapshot();
        let t0 = Instant::now();
        let proof = sp.run(co, &mut XofRng::from_seed([1; 32]), &mut t).unwrap();
        tp = tp.min(t0.elapsed().as_secs_f64() * 1e3);
        if rep == 0 {
            op_p = ops(b);
            nb = bytes(&proof);
        }
        let opening = sp.open(&mut t).unwrap();
        let mut t = BinTranscript::new(b"ports-bench");
        let mut sv = SlabVerifier::new(layout.clone(), &opening.commitment, BinTarget::Classical128, dsig_binfield::Destination::Offchain, b"", &mut t).unwrap();
        let b = snapshot();
        let t1 = Instant::now();
        sv.run(co, &proof, &mut t).unwrap();
        tv = tv.min(t1.elapsed().as_secs_f64() * 1e3);
        if rep == 0 {
            op_v = ops(b);
        }
        sv.finish(&opening, &mut t).unwrap();
    }
    println!("{label}: proof {nb} B, committed +{extra_bits} bits, prove {tp:.3} ms, verify {tv:.3} ms (min of {reps})");
    if ENABLED {
        println!("  prove ops: {op_p}");
        println!("  verify ops: {op_v}");
    }
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let lv: usize = args[1].parse().unwrap();
    let lanes = 1usize << lv;
    match args[0].as_str() {
        "exec" => {
            let port = LinkPort { en_word: 8, addr_word: None, val_words: (8..16).collect() };
            let pv = 0; // one port: a pointer segment of one word per lane
            let layout = Layout::new(&[("host", lv + 10), ("ptr", lv + 6 + pv)]).unwrap();
            let mut words = vec![0u64; layout.words()];
            let hb = layout.word_range(SegId(0)).start;
            let rec = |u: usize| -> [u64; 8] { core::array::from_fn(|c| if c == 0 { u64::MAX } else { (u as u64) * 31 + c as u64 }) };
            for u in 0..lanes {
                words[hb + 16 * u..hb + 16 * u + 8].copy_from_slice(&rec(u));
                if u + 1 < lanes && u % 64 != 63 {
                    words[hb + 16 * u + 8..hb + 16 * u + 16].copy_from_slice(&rec(u + 1));
                }
            }
            let host = SegId(0);
            let target = LinkTarget::records(vec![TargetPart { seg: host, entry_vars: lv, slot_vars: 10, columns: (0..8).map(|c| c << 6).collect() }]);
            let lk = PointerLinkCo::new(&layout, target, vec![LinkHost { seg: host, lane_vars: lv, stride_vars: 10, ptr_seg: SegId(1), ports: vec![port.clone()] }]).unwrap();
            lk.fill_pointers(&layout, &mut words);
            bench("exec lookup (PointerLinkCo)", &layout, &words, &lk, |p| p.to_bytes().len(), 64 << lv);
            let adj = AdjacentLinkCo::new(&layout, vec![AdjacentHost { seg: host, lane_vars: lv, stride_vars: 10, target: StaticTarget::Shift(1), source: RecordSource::Host, record: (0..8).collect(), ports: vec![port] }]).unwrap();
            bench("exec adjacent (AdjacentLinkCo)", &layout, &words, &adj, |p| p.to_bytes().len(), 0);
        }
        "static" => {
            // Lane `u` of a host of `2^lv` lanes reads an 8-column record of a source of `2^lvb`
            // lanes (`lvb = lv - 4`): row 5 of it for every lane (a broadcast), or lane `u + 3` of a
            // source of `2^lv` lanes (a link across regions).
            let port = LinkPort { en_word: 8, addr_word: None, val_words: (8..16).collect() };
            let rec = |v: usize| -> [u64; 8] { core::array::from_fn(|c| if c == 0 { u64::MAX } else { (v as u64) * 31 + c as u64 }) };
            for (label, lvb, target) in [("static row 5", lv - 4, StaticTarget::Row(5)), ("static cross shift 3", lv, StaticTarget::Shift(3))] {
                let layout = Layout::new(&[("host", lv + 10), ("src", lvb + 10)]).unwrap();
                let mut words = vec![0u64; layout.words()];
                let (hb, sb) = (layout.word_range(SegId(0)).start, layout.word_range(SegId(1)).start);
                for v in 0..1usize << lvb {
                    words[sb + 16 * v..sb + 16 * v + 8].copy_from_slice(&rec(v));
                }
                for u in 0..lanes {
                    let v = match target {
                        StaticTarget::Shift(s) => u + s,
                        StaticTarget::Row(r) => r,
                    };
                    if v < 1usize << lvb {
                        words[hb + 16 * u + 8..hb + 16 * u + 16].copy_from_slice(&rec(v));
                    }
                }
                let source = RecordSource::Segment(StaticSource { seg: SegId(1), lane_vars: lvb, stride_vars: 10 });
                let co = AdjacentLinkCo::new(&layout, vec![AdjacentHost { seg: SegId(0), lane_vars: lv, stride_vars: 10, target, source, record: (0..8).collect(), ports: vec![port.clone()] }]).unwrap();
                bench(label, &layout, &words, &co, |p| p.to_bytes().len(), 0);
            }
        }
        "perm" => {
            let kv = KeccakCo::vars(lanes);
            let layout = Layout::new(&[("host", lv + 12), ("perm", kv), ("ptr", lv + 6)]).unwrap();
            let mut words = vec![0u64; layout.words()];
            let (hb, kb) = (layout.word_range(SegId(0)).start, layout.word_range(SegId(1)).start);
            let half = 32usize << lv;
            for u in 0..lanes {
                let mut s: [u64; 25] = core::array::from_fn(|j| (u as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ j as u64);
                words[hb + 64 * u..hb + 64 * u + 25].copy_from_slice(&s);
                words[kb + 32 * u..kb + 32 * u + 25].copy_from_slice(&s);
                keccak_p(&mut s, 12);
                words[hb + 64 * u + 32..hb + 64 * u + 57].copy_from_slice(&s);
                words[kb + half + 32 * u..kb + half + 32 * u + 25].copy_from_slice(&s);
            }
            let slot_vars = KeccakCo::vars(1) - 1;
            let upper = 1usize << (slot_vars + lv);
            let part = TargetPart { seg: SegId(1), entry_vars: lv, slot_vars, columns: (0..25).map(|j| j << 6).chain((0..25).map(|j| upper + (j << 6))).collect() };
            let vals: Vec<usize> = (0..25).chain(32..57).collect();
            // A lookup needs an enable: word 63 of every lane is `!0`.
            for u in 0..lanes {
                words[hb + 64 * u + 63] = u64::MAX;
            }
            let lk = PointerLinkCo::new(
                &layout,
                LinkTarget::records(vec![part.clone()]),
                vec![LinkHost { seg: SegId(0), lane_vars: lv, stride_vars: 12, ptr_seg: SegId(2), ports: vec![LinkPort { en_word: 63, addr_word: None, val_words: vals.clone() }] }],
            )
            .unwrap();
            lk.fill_pointers(&layout, &mut words);
            bench("perm lookup, 50 columns (PointerLinkCo)", &layout, &words, &lk, |p| p.to_bytes().len(), 64 << lv);
            let al = AlignedLinkCo::new(&layout, vec![AlignedHost { seg: SegId(0), lane_vars: lv, stride_vars: 12, ports: vec![AlignedPort { val_words: vals, target: part }] }]).unwrap();
            bench("perm aligned (AlignedLinkCo)", &layout, &words, &al, |p| p.to_bytes().len(), 0);
            let kco = KeccakCo { variant: Variant::TurboShake12, seg: SegId(1), instances: lanes };
            bench("perm companion (KeccakCo, both kinds)", &layout, &words, &kco, |p| p.to_bytes().len(), 0);
            let ip = dsig_slab::keccak_in_place::KeccakInPlaceCo::new(
                &layout,
                Variant::TurboShake12,
                vec![dsig_slab::keccak_in_place::PermHost {
                    seg: SegId(0),
                    lane_vars: lv,
                    stride_vars: 12,
                    ports: vec![dsig_slab::keccak_in_place::PermPort { in_words: (0..25).collect(), out_words: (32..57).collect() }],
                }],
            )
            .unwrap();
            bench("perm in place (KeccakInPlaceCo)", &layout, &words, &ip, |p| p.to_bytes().len(), 0);
        }
        "carry" => {
            // Lanes of 128 words: record `(en, 32 words)` at 0..33; the port (en, values) at
            // 64..97 holds the next lane's record (the shape of a call carrying a 25-word state).
            let layout = Layout::new(&[("host", lv + 13)]).unwrap();
            let mut words = vec![0u64; layout.words()];
            for u in 0..lanes {
                words[128 * u] = u64::MAX;
                for j in 1..33 {
                    words[128 * u + j] = (u as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ (j as u64) << 7;
                }
            }
            for u in 0..lanes - 1 {
                for j in 0..33 {
                    words[128 * u + 64 + j] = words[128 * (u + 1) + j];
                }
            }
            let port = LinkPort { en_word: 64, addr_word: None, val_words: (64..97).collect() };
            let adj = AdjacentLinkCo::new(&layout, vec![AdjacentHost { seg: SegId(0), lane_vars: lv, stride_vars: 13, target: StaticTarget::Shift(1), source: RecordSource::Host, record: (0..33).collect(), ports: vec![port] }]).unwrap();
            bench("carry adjacent, 33 columns (AdjacentLinkCo)", &layout, &words, &adj, |p| p.to_bytes().len(), 0);
        }
        _ => panic!("exec|perm|carry"),
    }
}
