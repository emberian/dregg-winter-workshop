//! Where the committed bits of a `sem_vm` table go, and what committing a dense tiling of it
//! costs (`dsig-v2/notes/tiling.md`).
//!
//! `cargo run --profile test -p panzk-zkvm --example sem_vm_tiling [tree|merkle] [sizes...] [bench [nogrind] [runs=N]] [qrom]`
//!
//! For each workload:
//! * **Bits.** Every segment of the plain table, and of the hiding layout
//!   ([`SemVmProgram::zk_layout`]), split into data, padding inside an instance (the unused words
//!   of a lane, unused ports, the unused rows of a sponge state, the arena's tail), padding
//!   instances (lanes and sponge instances past the activation count), blinding halves, and the
//!   final power of two.
//! * **Tiling.** Each segment of the plain table is described by its axes (bits of a word, words
//!   or ports or rows, instances, halves) with the live extent of each. Its live box is cut into
//!   aligned power-of-two pieces (an axis by the binary digits of its live extent, or whole), and
//!   one committed padding instance stands for all the padding instances of the segment
//!   (a broadcast piece, weight `sum_{l >= n} eq(z, l) = 1 + prefix(z, n)`). The pieces are the
//!   segments of a dense [`Layout`]. Checked: at random points every segment's extension equals
//!   `sum_T c_T(z) W~(pi_T(z))` over its pieces, a bit flipped inside a piece changes it, and a bit
//!   flipped in a segment's zero padding does not.
//! * **bench**: the same synthetic claims (two per segment, at random points, with their true
//!   values) committed, batched and opened on the padded table and on the dense one, the dense
//!   side taking each piece's value as a claim (split claims) after checking that the pieces
//!   recompose the segment's value; and a proxy for a commitment that encodes only the live
//!   lanes of the dense table (one lane committed and timed, times the live lanes).

use std::time::Instant;

use dsig_binfield::pcs::{self, BinPcsParams};
use dsig_binfield::poly::mle_eval_bits;
use dsig_binfield::{BIN_EXT_BYTES, BinExt, BinTarget, BinTranscript, GF2_64};
use dsig_field::rng::XofRng;
use dsig_slab::{Claim, Layout, SegId, SlabProver, SlabVerifier};
use panzk_zkvm::sem_vm::{HashSpongeKind, SemExecution, SemVmProgram};

/// What the entries of an axis past its live extent hold.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Past {
    /// Zeros (unused words, ports, state rows, the arena's tail).
    Zero,
    /// Copies of one padding instance (a region's `en = 0` lanes, zero-message sponge instances).
    Copy,
    /// A hiding segment's blinding half: entry `1` of a one-variable axis, uniform random.
    Blind,
}

/// One axis of a segment's index (least significant first): `vars` index bits, of which the
/// first `live` entries hold data.
#[derive(Clone, Copy, Debug)]
struct Axis {
    vars: usize,
    live: usize,
    past: Past,
}

const fn axis(vars: usize, live: usize, past: Past) -> Axis {
    Axis { vars, live, past }
}

/// The 64 bits of a word: always whole.
const BITS: Axis = axis(6, 64, Past::Zero);

#[derive(Clone, Debug)]
struct SegPlan {
    seg: SegId,
    name: String,
    axes: Vec<Axis>,
}

/// Bits of one segment by kind.
#[derive(Clone, Copy, Debug, Default)]
struct Bits {
    data: u64,
    pad_inside: u64,
    pad_instances: u64,
    blind: u64,
}

impl Bits {
    fn add(&mut self, o: Bits) {
        self.data += o.data;
        self.pad_inside += o.pad_inside;
        self.pad_instances += o.pad_instances;
        self.blind += o.blind;
    }

    fn total(&self) -> u64 {
        self.data + self.pad_inside + self.pad_instances + self.blind
    }
}

impl SegPlan {
    fn vars(&self) -> usize {
        self.axes.iter().map(|a| a.vars).sum()
    }

    fn bits(&self) -> Bits {
        let total = 1u64 << self.vars();
        let of = |past: Past, f: &dyn Fn(&Axis) -> u64| -> u64 { self.axes.iter().filter(|a| a.past == past).map(f).product() };
        // Data and padding live only in the entries of the blinding axes below their `live`.
        let blind_live = of(Past::Blind, &|a| a.live as u64);
        let (inst_live, inst_all) = (of(Past::Copy, &|a| a.live as u64), of(Past::Copy, &|a| 1u64 << a.vars));
        let (other_live, other_all) = (of(Past::Zero, &|a| a.live as u64), of(Past::Zero, &|a| 1u64 << a.vars));
        Bits {
            data: blind_live * inst_live * other_live,
            pad_inside: blind_live * inst_live * (other_all - other_live),
            pad_instances: blind_live * (inst_all - inst_live) * other_all,
            blind: total - blind_live * inst_all * other_all,
        }
    }
}

/// How a piece covers one axis.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Cover {
    /// Entries `offset .. offset + 2^free`, `offset` a multiple of `2^free`.
    Block { free: usize, offset: usize },
    /// Entries `live .. 2^vars`, all copies of entry `live`.
    Copy { live: usize },
}

#[derive(Clone, Debug)]
struct Piece {
    plan: usize,
    covers: Vec<Cover>,
}

impl Piece {
    fn vars(&self) -> usize {
        self.covers.iter().map(|c| if let Cover::Block { free, .. } = c { *free } else { 0 }).sum()
    }
}

/// `sum_{l < n} eq(z, l)` (`z` least significant first).
fn prefix_weight(z: &[BinExt], n: usize) -> BinExt {
    if n >= 1usize << z.len() {
        return BinExt::ONE;
    }
    let (mut same, mut total) = (BinExt::ONE, BinExt::ZERO);
    for (b, &r) in z.iter().enumerate().rev() {
        if (n >> b) & 1 == 1 {
            total ^= same * (BinExt::ONE ^ r);
            same *= r;
        } else {
            same *= BinExt::ONE ^ r;
        }
    }
    total
}

/// `eq(z, k)` for the Boolean point of the bits of `k`.
fn eq_bits(z: &[BinExt], k: usize) -> BinExt {
    z.iter().enumerate().fold(BinExt::ONE, |acc, (i, &r)| acc * if (k >> i) & 1 == 1 { r } else { BinExt::ONE ^ r })
}

/// The blocks of the binary digits of `live` in decreasing size, each at the canonical offset
/// (the sum of the larger digits).
fn digit_blocks(vars: usize, live: usize) -> Vec<Cover> {
    let mut out = Vec::new();
    let mut offset = 0usize;
    for b in (0..=vars).rev() {
        if (live >> b) & 1 == 1 {
            out.push(Cover::Block { free: b, offset });
            offset += 1 << b;
        }
    }
    out
}

/// Which axes a tiling cuts by the digits of their live extent.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Policy {
    /// Every axis but the bits of a word.
    All,
    /// Only instance axes (lanes, sponge instances) and the arena; words, ports and rows whole.
    Instances,
}

fn pieces_of(plans: &[SegPlan], policy: Policy) -> Vec<Piece> {
    let mut out = Vec::new();
    for (pi, p) in plans.iter().enumerate() {
        let mut combos: Vec<Vec<Cover>> = vec![Vec::new()];
        for (ai, a) in p.axes.iter().enumerate() {
            assert_ne!(a.past, Past::Blind, "the plain table has no blinding halves");
            let split = ai > 0 && (policy == Policy::All || a.past == Past::Copy || p.name == "arena");
            let mut options = if split { digit_blocks(a.vars, a.live) } else { vec![Cover::Block { free: a.vars, offset: 0 }] };
            if split && a.past == Past::Copy && a.live < 1 << a.vars {
                options.push(Cover::Copy { live: a.live });
            }
            combos = combos.iter().flat_map(|c| options.iter().map(move |o| [c.clone(), vec![*o]].concat())).collect();
        }
        out.extend(combos.into_iter().map(|covers| Piece { plan: pi, covers }));
    }
    out
}

/// The tiled table: the dense layout (piece `i` is segment `i`) and its words.
struct Tiled {
    pieces: Vec<Piece>,
    layout: Layout,
    words: Vec<u64>,
}

fn tile(plans: &[SegPlan], src: &Layout, src_words: &[u64], policy: Policy) -> Tiled {
    let pieces = pieces_of(plans, policy);
    let names: Vec<String> = (0..pieces.len()).map(|i| format!("t{i}")).collect();
    let specs: Vec<(&str, usize)> = pieces.iter().zip(&names).map(|(p, n)| (n.as_str(), p.vars())).collect();
    let layout = Layout::new(&specs).expect("dense layout");
    let mut words = vec![0u64; layout.words()];
    for (i, p) in pieces.iter().enumerate() {
        let plan = &plans[p.plan];
        let seg_words = &src_words[src.word_range(plan.seg)];
        let dst = &mut words[layout.word_range(SegId(i))];
        for (s, slot) in dst.iter_mut().enumerate() {
            // Mixed radix over the word axes: each covered axis takes `free` bits of `s`.
            let (mut rest, mut logical, mut shift) = (s, 0usize, 0usize);
            for (a, c) in plan.axes.iter().zip(&p.covers).skip(1) {
                let entry = match *c {
                    Cover::Block { free, offset } => {
                        let e = offset + (rest & ((1 << free) - 1));
                        rest >>= free;
                        e
                    }
                    Cover::Copy { live } => live,
                };
                logical |= entry << shift;
                shift += a.vars;
            }
            *slot = seg_words[logical];
        }
    }
    Tiled { pieces, layout, words }
}

/// `c_T(z)` and `pi_T(z)` of piece `p` at the segment point `z`.
fn weight_and_point(plan: &SegPlan, p: &Piece, z: &[BinExt]) -> (BinExt, Vec<BinExt>) {
    let (mut c, mut pt, mut at) = (BinExt::ONE, Vec::new(), 0usize);
    for (a, cov) in plan.axes.iter().zip(&p.covers) {
        let za = &z[at..at + a.vars];
        match *cov {
            Cover::Block { free, offset } => {
                pt.extend_from_slice(&za[..free]);
                c *= eq_bits(&za[free..], offset >> free);
            }
            Cover::Copy { live } => c *= BinExt::ONE ^ prefix_weight(za, live),
        }
        at += a.vars;
    }
    (c, pt)
}

fn rand_ext(rng: &mut XofRng) -> BinExt {
    BinExt(core::array::from_fn(|_| GF2_64(rng.next_u64())))
}

/// The segment's extension at `z` recomposed from the dense table.
fn recompose(t: &Tiled, plans: &[SegPlan], plan_idx: usize, z: &[BinExt]) -> BinExt {
    t.pieces
        .iter()
        .enumerate()
        .filter(|(_, p)| p.plan == plan_idx)
        .fold(BinExt::ZERO, |acc, (i, p)| {
            let (c, pt) = weight_and_point(&plans[plan_idx], p, z);
            acc ^ (c * mle_eval_bits(&t.words[t.layout.word_range(SegId(i))], &pt))
        })
}

/// The axes of the plain table's segments, from the program and the execution.
fn plain_plans(prog: &SemVmProgram, exec: &SemExecution, layout: &Layout) -> Vec<SegPlan> {
    let lane_vars = |n: usize| n.next_power_of_two().trailing_zeros() as usize;
    layout
        .segments()
        .iter()
        .enumerate()
        .map(|(i, s)| {
            let n = s.name.as_str();
            let region = |k: usize| (&prog.regions[k], exec.activation_counts[k]);
            let axes = if let Some(k) = n.strip_prefix('r').and_then(|k| k.parse::<usize>().ok()) {
                let (r, acts) = region(k);
                let wv = r.system.transparent_word_vars();
                vec![BITS, axis(wv, r.system.word_count, Past::Zero), axis(lane_vars(acts), acts, Past::Copy)]
            } else if n == "arena" {
                vec![BITS, axis(s.vars - 6, exec.arena_words.len(), Past::Zero)]
            } else if n == "keccak" {
                let lh = s.vars - 12;
                vec![BITS, axis(5, 25, Past::Zero), axis(lh, exec.hash_ops.len(), Past::Copy), axis(1, 2, Past::Zero)]
            } else if let Some((kind, k)) = n
                .strip_prefix('p')
                .map(|k| ('p', k))
                .or_else(|| n.strip_prefix('q').map(|k| ('q', k)))
                .or_else(|| n.strip_prefix('c').map(|k| ('c', k)))
                .and_then(|(kind, k)| Some((kind, k.parse::<usize>().ok()?)))
            {
                let (r, acts) = region(k);
                let ports = match kind {
                    'p' => r.arena_ports.len(),
                    'q' => r.hash_ports.len(),
                    _ => r.exec_ports.len(),
                };
                let pv = ports.max(1).next_power_of_two().trailing_zeros() as usize;
                vec![BITS, axis(pv, ports, Past::Zero), axis(lane_vars(acts), acts, Past::Copy)]
            } else {
                // The entry and its pointer segments (one instance each), the multiplier: whole.
                vec![BITS, axis(s.vars - 6, 1 << (s.vars - 6), Past::Zero)]
            };
            let plan = SegPlan { seg: SegId(i), name: s.name.clone(), axes };
            assert_eq!(plan.vars(), s.vars, "axes of segment {n}");
            plan
        })
        .collect()
}

/// The axes of the hiding layout's segments ([`SemVmProgram::zk_layout`]): regions are tiled
/// `WordSystem`s over `2^lv` slots with a blinding half, the sponge is the tiled 25-word-per-round
/// system with a blinding half, the links' blinding segments are all blinding.
fn zk_plans(prog: &SemVmProgram, exec: &SemExecution, layout: &Layout) -> Vec<SegPlan> {
    let lane_vars = |n: usize| n.next_power_of_two().trailing_zeros() as usize;
    layout
        .segments()
        .iter()
        .enumerate()
        .map(|(i, s)| {
            let n = s.name.as_str();
            let blind = axis(1, 1, Past::Blind);
            let axes = if let Some(k) = n.strip_prefix('r').and_then(|k| k.parse::<usize>().ok()) {
                let (r, acts) = (&prog.regions[k], exec.activation_counts[k]);
                let wv = r.system.transparent_word_vars();
                let lv = lane_vars(acts);
                // `tile_lanes` words: `2^lv` slots of `2^wv`, at least `2^6` words.
                let extra = (lv + wv).max(6) - lv - wv;
                let mut a = vec![BITS, axis(wv, r.system.word_count, Past::Zero), axis(lv, acts, Past::Copy)];
                if extra > 0 {
                    a.push(axis(extra, 1, Past::Zero));
                }
                a.push(blind);
                a
            } else if n == "arena" {
                vec![BITS, axis(s.vars - 6, exec.arena_words.len(), Past::Zero)]
            } else if n == "keccak" {
                let words = 25 * (prog.hash_kind.rounds() + 1);
                let wv = words.next_power_of_two().trailing_zeros() as usize;
                let lh = s.vars - 7 - wv;
                vec![BITS, axis(wv, words, Past::Zero), axis(lh, exec.hash_ops.len(), Past::Copy), blind]
            } else if n.ends_with("_blind") {
                vec![BITS, axis(s.vars - 6, 0, Past::Blind)]
            } else if let Some((kind, k)) = n
                .strip_prefix('p')
                .map(|k| ('p', k))
                .or_else(|| n.strip_prefix('q').map(|k| ('q', k)))
                .or_else(|| n.strip_prefix('c').map(|k| ('c', k)))
                .and_then(|(kind, k)| Some((kind, k.parse::<usize>().ok()?)))
            {
                let (r, acts) = (&prog.regions[k], exec.activation_counts[k]);
                let ports = match kind {
                    'p' => r.arena_ports.len(),
                    'q' => r.hash_ports.len(),
                    _ => r.exec_ports.len(),
                };
                let pv = ports.max(1).next_power_of_two().trailing_zeros() as usize;
                let lanes = s.vars - 6 - pv;
                vec![BITS, axis(pv, ports, Past::Zero), axis(lanes, acts, Past::Copy)]
            } else if n == "entry" || n == "intmul" {
                vec![BITS, axis(s.vars - 7, 1 << (s.vars - 7), Past::Zero), blind]
            } else {
                vec![BITS, axis(s.vars - 6, 1 << (s.vars - 6), Past::Zero)]
            };
            let plan = SegPlan { seg: SegId(i), name: s.name.clone(), axes };
            assert_eq!(plan.vars(), s.vars, "axes of hiding segment {n}");
            plan
        })
        .collect()
}

fn mbit(b: u64) -> String {
    format!("{:.3}M", b as f64 / 1e6)
}

fn pct(a: u64, b: u64) -> String {
    format!("{:.1}%", 100.0 * a as f64 / b as f64)
}

fn log2_ceil(x: u64) -> usize {
    x.max(1).next_power_of_two().trailing_zeros() as usize
}

/// Print the bits of a layout by kind and per segment; returns the totals.
fn report_bits(title: &str, layout: &Layout, plans: &[SegPlan]) -> Bits {
    let table = 1u64 << layout.bit_vars();
    let mut sum = Bits::default();
    println!("  {title}: table 2^{} = {} bits", layout.bit_vars(), mbit(table));
    println!(
        "    {:<12} {:>9} {:>10} {:>10} {:>10} {:>10}",
        "segment", "vars", "data", "in-inst", "pad-inst", "blind"
    );
    for p in plans {
        let b = p.bits();
        sum.add(b);
        println!(
            "    {:<12} {:>9} {:>10} {:>10} {:>10} {:>10}",
            p.name,
            p.vars(),
            mbit(b.data),
            mbit(b.pad_inside),
            mbit(b.pad_instances),
            mbit(b.blind)
        );
    }
    let final_pad = table - sum.total();
    println!(
        "    total: data {} ({}), padding inside instances {} ({}), padding instances {} ({}), blinding {} ({}), between segments 0, final power of two {} ({})",
        mbit(sum.data),
        pct(sum.data, table),
        mbit(sum.pad_inside),
        pct(sum.pad_inside, table),
        mbit(sum.pad_instances),
        pct(sum.pad_instances, table),
        mbit(sum.blind),
        pct(sum.blind, table),
        mbit(final_pad),
        pct(final_pad, table)
    );
    sum
}

/// The first fold of the plan row at `bit_vars` (the lane count of an interleaved first stage).
fn first_fold(bit_vars: usize, target: BinTarget) -> usize {
    BinPcsParams::for_target(bit_vars, target).map_or(5, |p| p.fold_schedule[0])
}

struct Timing {
    commit: f64,
    batch: f64,
    open: f64,
    verify: f64,
    bytes: usize,
}

fn min_of(runs: usize, mut f: impl FnMut() -> Timing) -> Timing {
    let mut best: Option<Timing> = None;
    for _ in 0..runs {
        let t = f();
        best = Some(match best {
            None => t,
            Some(b) => Timing {
                commit: b.commit.min(t.commit),
                batch: b.batch.min(t.batch),
                open: b.open.min(t.open),
                verify: b.verify.min(t.verify),
                bytes: t.bytes,
            },
        });
    }
    best.expect("one run")
}

fn ms(start: Instant) -> f64 {
    start.elapsed().as_secs_f64() * 1e3
}

/// The opening's parameters at `bit_vars`: the plan row, or with `nogrind` the row's shape
/// without grinding (sized by the accounting, so a few more queries), which takes the nonce
/// search (a geometric number of hashes that depends on the transcript) out of the timings.
fn slab_params(bit_vars: usize, target: BinTarget, nogrind: bool) -> BinPcsParams {
    let row = BinPcsParams::for_target(bit_vars, target).expect("plan row");
    if !nogrind {
        return row;
    }
    BinPcsParams::new_with_schedule(bit_vars, row.log_inv_rate, row.fold_schedule.clone(), row.final_vars, target, 0)
        .expect("the row's shape without grinding")
}

/// Commit `words` under `layout`, push `claims`, open; then verify. Times (the claim batch also
/// alone, on a scratch transcript) and opening bytes.
fn run_slab(layout: &Layout, words: &[u64], claims: &[Claim], target: BinTarget, nogrind: bool) -> Timing {
    const STMT: &[u8] = b"sem_vm_tiling bench";
    let params = slab_params(layout.bit_vars(), target, nogrind);
    let w = words.to_vec();
    let mut t = BinTranscript::new(b"sem_vm_tiling");
    let s0 = Instant::now();
    let mut sp = SlabProver::commit_with_params(layout.clone(), w, params.clone(), STMT, &mut t).expect("commit");
    let commit = ms(s0);
    sp.push_claims(claims.iter().cloned()).expect("claims");
    let sb = Instant::now();
    let _ = dsig_slab::claim_batch::prove_claim_batch(words, claims, &mut BinTranscript::new(b"scratch")).expect("batch");
    let batch = ms(sb);
    let s1 = Instant::now();
    let opening = sp.open(&mut t).expect("open");
    let open = ms(s1);
    let mut tv = BinTranscript::new(b"sem_vm_tiling");
    let s2 = Instant::now();
    let mut sv = SlabVerifier::new_with_params(layout.clone(), &opening.commitment, params, STMT, &mut tv).expect("verifier");
    sv.push_claims(claims.iter().cloned()).expect("claims");
    sv.finish(&opening, &mut tv).expect("the opening verifies");
    let verify = ms(s2);
    Timing { commit, batch, open, verify, bytes: opening.byte_len() }
}

#[allow(clippy::too_many_arguments)]
fn bench(
    label: &str,
    layout: &Layout,
    words: &[u64],
    plans: &[SegPlan],
    tiled: &Tiled,
    target: BinTarget,
    runs: usize,
    nogrind: bool,
    rng: &mut XofRng,
) {
    // Two claims per segment at random points, with their true values.
    let mut logical: Vec<(usize, Vec<BinExt>, BinExt)> = Vec::new();
    for (pi, p) in plans.iter().enumerate() {
        for _ in 0..2 {
            let z: Vec<BinExt> = (0..p.vars()).map(|_| rand_ext(rng)).collect();
            let v = mle_eval_bits(&words[layout.word_range(p.seg)], &z);
            logical.push((pi, z, v));
        }
    }
    let padded_claims: Vec<Claim> = logical.iter().map(|(pi, z, v)| (layout.lift(plans[*pi].seg, z), *v)).collect();

    // Split claims: the prover's piece values, and the verifier's recomposition check.
    let s_split = Instant::now();
    let mut split: Vec<(Vec<(BinExt, Claim)>, BinExt)> = Vec::new();
    for (pi, z, v) in &logical {
        let parts = tiled
            .pieces
            .iter()
            .enumerate()
            .filter(|(_, p)| p.plan == *pi)
            .map(|(i, p)| {
                let (c, pt) = weight_and_point(&plans[*pi], p, z);
                let val = mle_eval_bits(&tiled.words[tiled.layout.word_range(SegId(i))], &pt);
                (c, (tiled.layout.lift(SegId(i), &pt), val))
            })
            .collect();
        split.push((parts, *v));
    }
    let split_prove = ms(s_split);
    let s_check = Instant::now();
    for (parts, v) in &split {
        let got = parts.iter().fold(BinExt::ZERO, |acc, (c, (_, val))| acc ^ (*c * *val));
        assert_eq!(got, *v, "the pieces recompose the claim");
    }
    let split_check = ms(s_check);
    let dense_claims: Vec<Claim> = split.iter().flat_map(|(parts, _)| parts.iter().map(|(_, cl)| cl.clone())).collect();

    let a = min_of(runs, || run_slab(layout, words, &padded_claims, target, nogrind));
    let b = min_of(runs, || run_slab(&tiled.layout, &tiled.words, &dense_claims, target, nogrind));
    let piece_bytes = dense_claims.len() * BIN_EXT_BYTES;
    println!(
        "  bench {label} ({target:?}{}, min of {runs}, {} threads):",
        if nogrind { ", rows without grinding" } else { "" },
        dsig_field::par::threads()
    );
    println!(
        "    padded 2^{}: {} claims; commit {:.1} ms, batch {:.1} ms, batch+open {:.1} ms, verify {:.2} ms; opening {} B",
        layout.bit_vars(),
        padded_claims.len(),
        a.commit,
        a.batch,
        a.open,
        a.verify,
        a.bytes
    );
    println!(
        "    dense  2^{}: {} piece claims; commit {:.1} ms, batch {:.1} ms, batch+open {:.1} ms, verify {:.2} ms (+{:.2} ms recompose); opening {} B + {} B piece values (split claims)",
        tiled.layout.bit_vars(),
        dense_claims.len(),
        b.commit,
        b.batch,
        b.open,
        b.verify,
        split_check,
        b.bytes,
        piece_bytes
    );
    println!("    piece values computed in {split_prove:.1} ms");
    // The opening's expected bytes at each size (the measured ones vary with the sampled queries),
    // plus the claim batch's rounds.
    let expected = |n: usize| {
        let p = BinPcsParams::for_target(n, target).expect("row");
        p.expected_proof_bytes(1).total() + ((2 * n + 1) * BIN_EXT_BYTES) as f64
    };
    println!(
        "    expected opening bytes: padded 2^{} {:.0} B, dense 2^{} {:.0} B",
        layout.bit_vars(),
        expected(layout.bit_vars()),
        tiled.layout.bit_vars(),
        expected(tiled.layout.bit_vars())
    );

    // A commitment of the live lanes only: one lane of the dense table committed at the dense
    // table's rate, with a first fold of the plan row's, timed, times the live lanes.
    let n = tiled.layout.bit_vars();
    let used: u64 = tiled.layout.segments().iter().map(|s| 1u64 << s.vars).sum();
    let k = first_fold(n, target);
    let lane_bits = n - k;
    let live_lanes = used.div_ceil(1u64 << lane_bits);
    let full = BinPcsParams::for_target(n, target).expect("row");
    let f0 = full.fold_schedule[0];
    let folds = lane_bits.saturating_sub(12);
    let lane_params = if folds >= f0 {
        let mut schedule = vec![f0];
        let mut left = folds - f0;
        while left > 0 {
            schedule.push(left.min(8));
            left -= left.min(8);
        }
        BinPcsParams::new_with_schedule(lane_bits, full.log_inv_rate, schedule, 6, target, 0)
    } else {
        Err(dsig_binfield::BinPcsError::Size)
    };
    match lane_params {
        Ok(lp) => {
            let lane: Vec<u64> = tiled.words[..1 << (lane_bits - 6)].to_vec();
            let mut best = f64::INFINITY;
            for _ in 0..runs {
                let s = Instant::now();
                let _ = pcs::commit(&lp, &lane);
                best = best.min(ms(s));
            }
            println!(
                "    live-lane commit proxy: 2^{k} lanes of 2^{lane_bits} bits, {live_lanes} live; one lane {best:.1} ms -> {:.1} ms (dense padded commit {:.1} ms)",
                best * live_lanes as f64,
                b.commit
            );
        }
        Err(e) => println!("    live-lane commit proxy: no lane parameters ({e:?})"),
    }
}

fn report(label: &str, prog: &SemVmProgram, exec: &SemExecution, target: BinTarget, bench_runs: Option<usize>, nogrind: bool) {
    println!("\n=== {label} ===");
    println!(
        "activations {:?}, arena words {}, hash ops {}",
        exec.activation_counts,
        exec.arena_words.len(),
        exec.hash_ops.len()
    );
    let table = prog.assemble_plain_table(exec, false).expect("assemble");
    let plans = plain_plans(prog, exec, &table.layout);
    let sum = report_bits("plain", &table.layout, &plans);

    let mut rng = XofRng::from_seed([0x71; 32]);
    for policy in [Policy::All, Policy::Instances] {
        let tiled = tile(&plans, &table.layout, &table.words, policy);
        let dense: u64 = tiled.layout.segments().iter().map(|s| 1u64 << s.vars).sum();
        let n2 = tiled.layout.bit_vars();
        let k = first_fold(n2, target);
        let lane = 1u64 << (n2 - k);
        let live_lanes = dense.div_ceil(lane);
        println!(
            "  tiled ({policy:?}): {} pieces, {} bits in pieces (data {} + padding {}), dense table 2^{} ({}); 2^{k} lanes of 2^{} bits, {} live ({} of the dense table)",
            tiled.pieces.len(),
            mbit(dense),
            mbit(sum.data),
            mbit(dense - sum.data),
            n2,
            pct(dense, 1u64 << n2),
            n2 - k,
            live_lanes,
            pct(live_lanes * lane, 1u64 << n2)
        );
        // Every segment's extension is recomposed from its pieces.
        for (pi, p) in plans.iter().enumerate() {
            for _ in 0..3 {
                let z: Vec<BinExt> = (0..p.vars()).map(|_| rand_ext(&mut rng)).collect();
                let want = mle_eval_bits(&table.words[table.layout.word_range(p.seg)], &z);
                assert_eq!(recompose(&tiled, &plans, pi, &z), want, "segment {} recomposed at a random point", p.name);
            }
        }
        // A bit flipped inside a piece changes its segment; one flipped in a segment's zero
        // padding changes the segment but not the tiling, which reads zeros there.
        let mut flipped = Tiled { pieces: tiled.pieces.clone(), layout: tiled.layout.clone(), words: tiled.words.clone() };
        let victim = (rng.next_u64() as usize) % tiled.pieces.len();
        let wr = tiled.layout.word_range(SegId(victim));
        flipped.words[wr.start + (rng.next_u64() as usize) % wr.len()] ^= 1 << (rng.next_u64() % 64);
        let pi = tiled.pieces[victim].plan;
        let z: Vec<BinExt> = (0..plans[pi].vars()).map(|_| rand_ext(&mut rng)).collect();
        assert_ne!(recompose(&flipped, &plans, pi, &z), recompose(&tiled, &plans, pi, &z), "a flipped piece bit is seen");
        if policy == Policy::All
            && let Some((pi, p)) = plans.iter().enumerate().find(|(_, p)| p.axes.get(1).is_some_and(|a| a.past == Past::Zero && a.live < 1 << a.vars))
        {
            let mut words = table.words.clone();
            let seg = table.layout.word_range(p.seg);
            words[seg.start + p.axes[1].live] ^= 1;
            let z: Vec<BinExt> = (0..p.vars()).map(|_| rand_ext(&mut rng)).collect();
            let doctored = mle_eval_bits(&words[seg.clone()], &z);
            assert_ne!(doctored, recompose(&tiled, &plans, pi, &z), "the tiling reads zeros in the padding");
        }
        println!("    recomposition at random points: every segment equal; a flipped piece bit changes it; padding is read as zero");
        if policy == Policy::All
            && let Some(runs) = bench_runs
        {
            bench(label, &table.layout, &table.words, &plans, &tiled, target, runs, nogrind, &mut rng);
        }
    }

    let zl = prog.zk_layout(exec).expect("hiding layout");
    let zplans = zk_plans(prog, exec, &zl);
    let zsum = report_bits("hiding (data half; the commitment adds the b = 1 half)", &zl, &zplans);
    // Blinding halves (one variable) become one uniform piece each; the links' own blinding
    // segments stay whole.
    let blinded = zplans.iter().filter(|p| p.axes.iter().any(|a| a.past == Past::Blind && a.vars == 1)).count() as u64;
    let link_blind: u64 = zplans.iter().filter(|p| p.name.ends_with("_blind")).map(|p| 1u64 << p.vars()).sum();
    let copies = zplans.iter().filter(|p| p.axes.iter().any(|a| a.past == Past::Copy && a.live < 1 << a.vars)).count() as u64;
    // A tiling of the hiding table: the data, one padding instance per segment with padding
    // instances, a 2^11-bit uniform piece per blinding half, and the links' blinding segments.
    let inst_bits: u64 = zplans
        .iter()
        .filter(|p| p.axes.iter().any(|a| a.past == Past::Copy && a.live < 1 << a.vars))
        .map(|p| p.axes.iter().filter(|a| a.past == Past::Zero).map(|a| a.live as u64).product::<u64>())
        .sum();
    let tiled_zk = zsum.data + inst_bits + blinded * 2048 + link_blind;
    println!(
        "  hiding tiled (estimate): data {} + {} padding instances ({}) + {} blinding pieces of 2^11 bits + link blinding {} = {} bits (2^{} padded; {} of today's data half)",
        mbit(zsum.data),
        copies,
        mbit(inst_bits),
        blinded,
        mbit(link_blind),
        mbit(tiled_zk),
        log2_ceil(tiled_zk),
        pct(tiled_zk, 1u64 << zl.bit_vars())
    );
}

fn alloc_cons(arena: &mut Vec<u64>, fst: u64, snd: u64) -> u64 {
    let ptr = (arena.len() / 2) as u64;
    arena.push(fst);
    arena.push(snd);
    ptr
}

/// A hash record: cells `p` and `p ^ 1`, so `p` is even (an odd next cell is skipped).
fn alloc_hash(arena: &mut Vec<u64>, h: [u64; 4]) -> u64 {
    if !(arena.len() / 2).is_multiple_of(2) {
        arena.extend([0, 0]);
    }
    let ptr = (arena.len() / 2) as u64;
    arena.extend_from_slice(&h);
    ptr
}

fn sample_tree(arena: &mut Vec<u64>, depth: usize, seed: u64) -> u64 {
    if depth == 0 {
        return alloc_cons(arena, 0, seed);
    }
    let lp = sample_tree(arena, depth - 1, seed.wrapping_mul(17).wrapping_add(3));
    let rp = sample_tree(arena, depth - 1, seed.wrapping_mul(31).wrapping_add(11));
    let pair = alloc_cons(arena, lp, rp);
    alloc_cons(arena, 1, pair)
}

fn merkle_path(arena: &mut Vec<u64>, depth: usize) -> (u64, u64) {
    alloc_cons(arena, 0, 0);
    let leaf_ptr = alloc_hash(arena, [0xAA01, 0xBB02, 0xCC03, 0xDD04]);
    let mut next = 0u64;
    for d in (0..depth).rev() {
        let d = d as u64;
        let sib = alloc_hash(arena, [0x1000 + d, 0x2000 + 3 * d, 0x3000 + 7 * d, 0x4000 + 11 * d]);
        let meta = alloc_cons(arena, d & 1, sib);
        next = alloc_cons(arena, meta, next);
    }
    (leaf_ptr, next)
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let target = if args.iter().any(|a| a == "qrom") { BinTarget::Qrom128 } else { BinTarget::Classical128 };
    let runs = args.iter().find_map(|a| a.strip_prefix("runs=").and_then(|n| n.parse().ok())).unwrap_or(3);
    let bench_runs = args.iter().any(|a| a == "bench").then_some(runs);
    let nogrind = args.iter().any(|a| a == "nogrind");
    let which = args.iter().find(|a| matches!(a.as_str(), "tree" | "merkle" | "both")).map_or("both", String::as_str);
    let sizes: Vec<usize> = args.iter().filter_map(|s| s.parse().ok()).collect();

    if which == "tree" || which == "both" {
        let prog = SemVmProgram::embedded_recursive_tree().expect("tree book");
        for depth in if sizes.is_empty() { vec![10, 13] } else { sizes.clone() } {
            let mut arena = Vec::new();
            let root = sample_tree(&mut arena, depth, 0x1234_5678_9ABC_DEF0);
            let exec = prog.execute(0, root, 0, 1 << 40, [1, 2, 3, 4], arena).expect("execute");
            report(&format!("tree {depth}"), &prog, &exec, target, bench_runs, nogrind);
        }
    }
    if which == "merkle" || which == "both" {
        let prog = SemVmProgram::embedded_lazy_merkle_loop(HashSpongeKind::Keccak256).expect("merkle book");
        for depth in if sizes.is_empty() { vec![512, 4096] } else { sizes } {
            let mut arena = Vec::new();
            let (leaf, head) = merkle_path(&mut arena, depth);
            let exec = prog.execute(0, leaf, head, 1 << 40, [5, 6, 7, 8], arena).expect("execute");
            report(&format!("merkle {depth}"), &prog, &exec, target, bench_runs, nogrind);
        }
    }
}
