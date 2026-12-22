// SPDX-License-Identifier: AGPL-3.0-or-later
//! Variable 64-bit shifts and sub-word stores by [`BinaryRouterCo`], beside the same operations as
//! circuits of AND rows ([`RaggedSimdWordAndCo`]).
//!
//! `binary_router <log2 lanes> <reps>`: one operation a lane, at `GF(2^192)` and `GF(2^320)`. Each router
//! runs on lanes of the size its circuit needs, so a pair compares provers on tables of one size; the AND
//! rows and the bits committed beyond the operands and the result are printed beside them.
//!
//! * `barrel_srl`: six rows, each amount bit spread over a word by a shift of the amount word, five
//!   intermediate words. It does logical right shifts only; the router's shifts take four kinds.
//! * `store_and`: the source moved to its byte offset in three rows, the byte mask in three, and
//!   `out = mask & (old ^ moved)` in one; six intermediate words.
//!
//! Prints the fastest of `reps`: the coprocessor's prover alone, its verifier alone, and the opening.
//! `DSIG_THREADS` sets the worker count.

use std::time::Instant;

use dsig_binfield::{BinExt, BinExt192, BinTarget, BinTranscript, Destination};
use dsig_field::rng::XofRng;
use dsig_slab::intmul::MulField;
use dsig_slab::twist::one_hot::LaneHost;
use dsig_slab::word_ops::{BitAndEntry, ShiftOp, WordLin};
use dsig_slab::{
    BinaryRouterCo, CoProver, CoVerifier, Layout, MaskCode, RaggedRegionSpec, RaggedSimdWordAndCo, Routing, Selector, SlabProver, SlabVerifier, WordSystem,
};

/// `x_(i+1) = x_i ^ (m_i & (x_i ^ (x_i >> 2^i)))`: words 0 the input, 1 the amount, 2..7 the stages, 7
/// the output.
fn barrel() -> WordSystem {
    let at = |i: usize| if i == 0 { 0 } else { i + 1 };
    WordSystem::from_entries(
        8,
        (0..6).map(|i| BitAndEntry {
            a: WordLin::shifted(1, ShiftOp::Rsm { rot: i as u8 + 1, ash: 63, mask: MaskCode { k: 6, start: 0, lenm1: 63 } }),
            b: WordLin::word(at(i)).xor_with(&WordLin::shifted(at(i), ShiftOp::Srl(1 << i))),
            c: WordLin::word(at(i)).xor_with(&WordLin::word(at(i + 1))),
        }),
    )
}

/// Words: 0 the old word, 1 the register, 2 the offset, 3 the width (one-hot by its log), 4..7 the
/// register's stages, 7..10 the mask's, 10 `old ^ new`.
fn store_circuit() -> WordSystem {
    let spread = |word: usize, bit: usize, start: usize, len: usize| {
        WordLin::shifted(word, ShiftOp::Rsm { rot: bit as u8 + 1, ash: 63, mask: MaskCode { k: 6, start: start as u8, lenm1: len as u8 - 1 } })
    };
    // The mask of the width at offset `by / 8`, for `by` 0 or 8.
    let mask = |by: usize| (1..4).fold(spread(3, 0, by, 8), |m, t| m.xor_with(&spread(3, t, by, (8usize << t).min(64 - by))));
    let word = |first: WordLin, at: usize, i: usize| if i == 0 { first } else { WordLin::word(at + i - 1) };
    let mut rows = Vec::new();
    for i in 0..3 {
        let by = 8usize << i;
        let bit = spread(2, i, 0, 64);
        let from = if i == 0 { 1 } else { 3 + i };
        rows.push(BitAndEntry {
            a: bit.clone(),
            b: WordLin::word(from).xor_with(&WordLin::shifted(from, ShiftOp::Sll(by as u8))),
            c: WordLin::word(from).xor_with(&WordLin::word(4 + i)),
        });
        let before = word(mask(0), 7, i);
        let moved = if i == 0 { mask(8) } else { WordLin::shifted(6 + i, ShiftOp::Sll(by as u8)) };
        rows.push(BitAndEntry { a: bit, b: before.xor_with(&moved), c: before.xor_with(&WordLin::word(7 + i)) });
    }
    rows.push(BitAndEntry { a: WordLin::word(9), b: WordLin::word(0).xor_with(&WordLin::word(6)), c: WordLin::word(10) });
    WordSystem::from_entries(16, rows.into_iter())
}

fn measure<E, C>(name: &str, lane_vars: usize, layout: &Layout, table: &[u64], co: &C, needs: &str, reps: usize)
where
    E: MulField,
    C: CoProver<E> + CoVerifier<E, Proof = <C as CoProver<E>>::Proof>,
    <C as CoProver<E>>::Error: core::fmt::Debug,
    <C as CoVerifier<E>>::Error: core::fmt::Debug,
{
    let (target, dest) = (BinTarget::Everyday80, Destination::Offchain);
    let mut best = [f64::MAX; 3];
    for _ in 0..reps {
        let mut t = BinTranscript::new(b"bench");
        let mut sp = SlabProver::commit(layout.clone(), table.to_vec(), target, dest, b"", &mut t).unwrap().over::<E>();
        let start = Instant::now();
        let proof = sp.run(co, &mut XofRng::from_seed([1; 32]), &mut t).unwrap();
        best[0] = best[0].min(start.elapsed().as_secs_f64());
        let start = Instant::now();
        let opening = sp.open(&mut t).unwrap();
        best[2] = best[2].min(start.elapsed().as_secs_f64());
        let mut t = BinTranscript::new(b"bench");
        let mut sv = SlabVerifier::new(layout.clone(), &opening.commitment, target, dest, b"", &mut t).unwrap().over::<E>();
        let start = Instant::now();
        sv.run(co, &proof, &mut t).unwrap();
        best[1] = best[1].min(start.elapsed().as_secs_f64());
        sv.finish(&opening, &mut t).unwrap();
    }
    let lanes = 1usize << lane_vars;
    println!(
        "ROW field={} {name:<15} lanes={lanes} prove_ms={:.3} Mops_s={:.2} verify_us={:.1} open_ms={:.1} {needs}",
        E::BITS,
        best[0] * 1e3,
        lanes as f64 / best[0] / 1e6,
        best[1] * 1e6,
        best[2] * 1e3
    );
}

/// A table of `2^lane_vars` lanes of `2^word_vars` words.
fn lanes(word_vars: usize, lane_vars: usize) -> (Layout, LaneHost) {
    let layout = Layout::new(&[("w", 6 + word_vars + lane_vars)]).unwrap();
    let host = LaneHost { seg: layout.id("w").unwrap(), word_vars, lane_vars };
    (layout, host)
}

fn circuit<E: MulField>(name: &str, word_vars: usize, lane_vars: usize, system: &WordSystem, needs: &str, reps: usize, fill: impl Fn(&mut [u64], &mut XofRng)) {
    let (layout, host) = lanes(word_vars, lane_vars);
    let mut rng = XofRng::from_seed([9; 32]);
    let mut table = vec![0u64; layout.words()];
    table.chunks_exact_mut(1 << word_vars).for_each(|lane| fill(lane, &mut rng));
    let and = RaggedSimdWordAndCo::new(&layout, &[RaggedRegionSpec::new(host.seg, lane_vars, system)]).unwrap().over::<E>();
    measure::<E, _>(name, lane_vars, &layout, &table, &and, needs, reps);
}

/// Output 0, sources 1 and 2, amount or offset in word 3, one-hot fields in word 4.
fn router<E: MulField>(name: &str, word_vars: usize, lane_vars: usize, routing: Routing, selectors: Vec<Selector>, needs: &str, reps: usize) {
    let (layout, host) = lanes(word_vars, lane_vars);
    let mut rng = XofRng::from_seed([9; 32]);
    let co = BinaryRouterCo::new(&layout, host, routing, 0, (1..=routing.sources()).collect(), selectors).unwrap();
    let mut table = vec![0u64; layout.words()];
    for lane in table.chunks_exact_mut(1 << word_vars) {
        (lane[1], lane[2]) = (rng.next_u64(), rng.next_u64());
        let r = rng.next_u64() as usize;
        let log = r % 4;
        co.select(lane, if routing == Routing::Shift64 { r % 256 } else { Routing::store(log, (r >> 8) % (9 - (1 << log))) });
        co.solve(lane);
    }
    measure::<E, _>(name, lane_vars, &layout, &table, &co.over::<E>(), needs, reps);
}

fn field<E: MulField>(lane_vars: usize, reps: usize) {
    circuit::<E>("barrel_srl", 3, lane_vars, &barrel(), "and_rows=6 extra_bits=320", reps, |lane, rng| {
        (lane[0], lane[1]) = (rng.next_u64(), rng.next_u64() % 64);
        let mut x = lane[0];
        for i in 0..6 {
            x = if lane[1] >> i & 1 == 1 { x >> (1 << i) } else { x };
            lane[i + 2] = x;
        }
        assert_eq!(x, lane[0] >> lane[1]);
    });
    let kind = Selector::OneHot { at: 272, vars: 2 };
    let bits = |n: usize| (192..192 + n).map(|at| Selector::Bit { at });
    router::<E>("shift_bits", 3, lane_vars, Routing::Shift64, bits(6).chain([kind]).collect(), "and_rows=0 extra_bits=4", reps);
    let fields = vec![Selector::OneHot { at: 256, vars: 3 }, Selector::OneHot { at: 264, vars: 3 }, kind];
    router::<E>("shift_8x8", 3, lane_vars, Routing::Shift64, fields, "and_rows=0 extra_bits=20", reps);

    circuit::<E>("store_and", 4, lane_vars, &store_circuit(), "and_rows=7 extra_bits=388", reps, |lane, rng| {
        let r = rng.next_u64() as usize;
        let log = r % 4;
        let offset = (r >> 8) % (9 - (1 << log));
        (lane[0], lane[1], lane[2], lane[3]) = (rng.next_u64(), rng.next_u64(), offset as u64, 1 << log);
        let (mut x, mut mask) = (lane[1], u64::MAX >> (64 - (8 << log)));
        for i in 0..3 {
            if offset >> i & 1 == 1 {
                (x, mask) = (x << (8 << i), mask << (8 << i));
            }
            (lane[4 + i], lane[7 + i]) = (x, mask);
        }
        lane[10] = mask & (lane[0] ^ x);
        let (mut new, from) = (lane[0].to_le_bytes(), lane[1].to_le_bytes());
        new[offset..offset + (1 << log)].copy_from_slice(&from[..1 << log]);
        assert_eq!(lane[10], lane[0] ^ u64::from_le_bytes(new));
    });
    let store: Vec<Selector> = [Selector::OneHot { at: 256, vars: 2 }].into_iter().chain(bits(3)).collect();
    router::<E>("store_same_lane", 4, lane_vars, Routing::Store64, store.clone(), "and_rows=0 extra_bits=4", reps);
    router::<E>("store", 3, lane_vars, Routing::Store64, store, "and_rows=0 extra_bits=4", reps);
}

fn main() {
    let args: Vec<usize> = std::env::args().skip(1).map(|a| a.parse().expect("a number")).collect();
    let (lane_vars, reps) = (args.first().copied().unwrap_or(16), args.get(1).copied().unwrap_or(3));
    println!("threads={} debug_assertions={}", dsig_field::par::threads(), cfg!(debug_assertions));
    field::<BinExt192>(lane_vars, reps);
    field::<BinExt>(lane_vars, reps);
}
