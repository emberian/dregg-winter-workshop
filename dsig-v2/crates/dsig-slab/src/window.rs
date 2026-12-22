//! Windows of committed runs checked against each other by one identity ([`WindowCo`]): the
//! compare of two read-only runs (`memcmp` of account keys, call data against code, ...) with no
//! work per word beyond one pass of a sum-check, and nothing committed beside the runs.
//!
//! Lean leads: `Dsig.Piop.SpanRlc` (two runs of `n` words that agree in
//! `rlc(a, r) = Σ r^i a_i` at a random `r` are equal except with probability `(n - 1) / 2^320`:
//! `rlc_roots_le_binExt320`, `rlc_map_roots_le` for words embedded injectively) and
//! `Dsig.Piop.SpanWindow` (the weights, their extension and the claim's value: `mle_powLt`,
//! `mle_window`, `window_sum`; compare from the hinted first difference: `firstDiff_of_hint`,
//! `window_eq_of_rlc`).
//!
//! **Relation.** Each [`Fill`] states that `len` words from `w.at` all equal `value` (a set into a
//! run; the expected sum is the verifier's, `r^at value Σ_{i<len} r^i`). Each [`WindowPair`] states that `len` words of one segment from word `a.at` equal
//! `len` words of a segment (the same or another) from word `b.at`: a window of a run against a
//! window of a run, or a lane's word against the run's word at the hinted index (a window of one).
//!
//! **Protocol** (after the commitment). The pairs are public and absorbed. Draw `r` and `beta`.
//! With `F_s(y)` word `y` of segment `s` embedded in `GF(2^320)` (`BinExt::from_gf64`, injective
//! and linear in the word's bits), pair `k` with windows at `a` and `b` contributes
//! `beta^k (r^b Σ_{y ∈ A} r^y F(y) + r^a Σ_{y ∈ B} r^y F(y))`, which is
//! `beta^k r^(a+b) (rlc(A, r) + rlc(B, r))` (`window_sum`): zero for every `k` exactly when the
//! identities hold (characteristic 2). Per segment `s` the prover sends `c_s = Σ_y W_s(y) F_s(y)`,
//! `W_s` the pairs' weights on that segment; the verifier checks `Σ_s c_s = 0`; one degree-2
//! sum-check per segment reduces `c_s` to `W_s~(rho) F_s~(rho)`, and the prover sends `F_s~(rho)`.
//! The verifier evaluates `W_s~(rho)` itself: a window at `a` of length `n` with coefficient `g` is
//! `g (P(a + n) + P(a))`, `P(m) = pow_prefix(rho, m, r)` the extension of `[x < m] r^x` (Lean
//! `powPrefix`, `mle_powLt`, `mle_window`), `O(k^2)` field operations. `F_s~(rho)` is one claim on
//! the bit table: with `c_j = X^(2^j)`, `F(y) = Σ_u bit(u, y) Π_j c_j^(u_j)`, so
//! `F~(rho) = Π_j (1 + c_j) · m~(z, rho)` at `z_j = c_j / (1 + c_j)`.
//!
//! **Soundness.** If some pair differs, `Σ_k beta^k r^(a+b) (rlc(A) + rlc(B))` is a nonzero
//! polynomial in `beta` for all but the `r` that hide that pair (at most `n - 1` of them), so the
//! sum is nonzero except with probability `(n - 1 + #pairs) / 2^320`; then some `c_s` is false
//! and its sum-check ends at a false claim except on a `2k / 2^320` fraction of its points.
//!
//! **Several tables.** The parts of the protocol after its challenges are one table's alone: the
//! sum-check of `Σ_y W(y) F(y)` ([`prove_sum`], [`verify_sum`]) and the claim it leaves
//! ([`word_claim`]). A protocol over several commitments (`panzk-zkvm`'s span seam) runs them once a
//! table, on the least aligned block of words that holds its windows ([`Block`]), with a weight of
//! many windows evaluated through [`WindowPowers`].
//!
//! **Limit: hiding.** The pairs' offsets and lengths are public (view words) and the `F_s~(rho)`
//! are sent in the clear. That is fine for public chain data; a hiding use needs another design.

use dsig_binfield::ext::{dot_gf64, fold_gf64_slice, pair_products_c02_gf64};
use dsig_binfield::{BinExt, BinTranscript, GF2_64};
use dsig_field::rng::XofRng;
use dsig_field::par;
use dsig_field::poly::eq_table;
use dsig_field::sumcheck::{bind, quadratic_message, reduce_round};

use crate::layout::{Layout, SegId};
use crate::slab::{Bits, Claim, CoProver, CoVerifier};

const LABEL: &[u8] = b"dsig-spine/window/v1";
const LABEL_SUMS: &[u8] = b"dsig-spine/window/sums";
const LABEL_ROUND: &[u8] = b"dsig-spine/window/round";
const LABEL_FINAL: &[u8] = b"dsig-spine/window/final";

/// Bit-in-word variables.
const BIT_VARS: usize = 6;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WindowError {
    /// A window outside its segment, a segment of no whole word, or a proof of the wrong size.
    Shape,
    /// The segments' sums do not add to zero.
    Sum,
    /// A sum-check does not end at `W~(rho) F~(rho)`.
    Final,
}

/// A window's start: word `at` of segment `seg`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct At {
    pub seg: SegId,
    pub at: usize,
}

/// `len` words from `a` equal `len` words from `b`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WindowPair {
    pub a: At,
    pub b: At,
    pub len: usize,
}

/// `len` words from `w` all equal `value` (a set: `memset`, a zeroed buffer).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Fill {
    pub w: At,
    pub len: usize,
    pub value: u64,
}

/// Window identities.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WindowCo {
    pairs: Vec<WindowPair>,
    fills: Vec<Fill>,
    /// The segments the windows are on, ascending, with their word variables.
    segs: Vec<(SegId, usize)>,
}

/// One segment's part of the proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SegProof {
    pub rounds: Vec<Vec<BinExt>>,
    /// `F_s~(rho)`.
    pub value: BinExt,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WindowProof {
    /// `c_s` per segment, in the order of [`WindowCo`]'s segments.
    pub sums: Vec<BinExt>,
    pub segs: Vec<SegProof>,
}

/// Where keyed runs sit in one runs segment (svmexec's layout: one segment per block, run by run in
/// key order, each run's input its aligned buffer; a program's read-only data once, keyed by
/// program). Keys are byte addresses of 8-byte cells: a run of `len` words from key `base` holds
/// the cells `base, base + 8, ..`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RunIndex {
    seg: SegId,
    /// `(base key, first word, words)`, ascending by key, the key ranges disjoint.
    runs: Vec<(u64, usize, usize)>,
    words: usize,
}

impl RunIndex {
    /// Runs of the given lengths, laid one after another in ascending key order.
    pub fn new(seg: SegId, mut runs: Vec<(u64, usize)>) -> Result<Self, WindowError> {
        runs.sort_by_key(|&(k, _)| k);
        let mut laid = Vec::with_capacity(runs.len());
        let mut next = 0usize;
        for (i, &(base, len)) in runs.iter().enumerate() {
            let end = base.checked_add(8 * len as u64).ok_or(WindowError::Shape)?;
            if runs.get(i + 1).is_some_and(|&(b, _)| b < end) {
                return Err(WindowError::Shape);
            }
            laid.push((base, next, len));
            next = next.checked_add(len).ok_or(WindowError::Shape)?;
        }
        Ok(Self { seg, runs: laid, words: next })
    }

    /// Words the runs take: the segment needs at least this many.
    pub fn words(&self) -> usize {
        self.words
    }

    /// The first word of each run, by its base key.
    pub fn starts(&self) -> impl Iterator<Item = (u64, usize)> + '_ {
        self.runs.iter().map(|&(k, s, _)| (k, s))
    }

    /// The window of `len` cells from `key`: inside one run and at a cell boundary.
    pub fn window(&self, key: u64, len: usize) -> Option<At> {
        let i = self.runs.partition_point(|&(b, _, _)| b <= key).checked_sub(1)?;
        let (base, start, n) = self.runs[i];
        let off = key - base;
        (off % 8 == 0 && (off / 8) as usize + len <= n).then(|| At { seg: self.seg, at: start + (off / 8) as usize })
    }
}

/// `r^e`.
fn pow(r: BinExt, mut e: usize) -> BinExt {
    let (mut acc, mut base) = (BinExt::ONE, r);
    while e > 0 {
        if e & 1 == 1 {
            acc *= base;
        }
        base *= base;
        e >>= 1;
    }
    acc
}

/// `eq(z, k)` at the bits of `k`, least significant first; zero when `k ≥ 2^|z|` (Lean
/// `Tiling.eqAt`).
fn eq_at(z: &[BinExt], k: usize) -> BinExt {
    z.iter()
        .enumerate()
        .fold(BinExt::ONE, |acc, (i, &zi)| acc * if (k >> i) & 1 == 1 { zi } else { BinExt::ONE ^ zi })
        * BinExt::from_bit(k >> z.len() == 0)
}

/// The extension of `[x < n] r^x` at `z` (Lean `SpanWindow.powPrefix`, `mle_powLt`).
pub fn pow_prefix(z: &[BinExt], n: usize, r: BinExt) -> BinExt {
    match z.split_first() {
        None => BinExt::from_bit(n != 0),
        Some((&z0, z)) => {
            let (q, rr) = (n / 2, r * r);
            let b = pow_prefix(z, q, rr);
            let a = if n % 2 == 1 { b ^ (pow(rr, q) * eq_at(z, q)) } else { b };
            a ^ (z0 * ((r * b) ^ a))
        }
    }
}

/// `Σ_{i<n} r^i`, by halving: `G(2m) = G(m) (1 + r^m)`, `G(2m + 1) = G(2m) + r^(2m)`.
fn geom(r: BinExt, n: usize) -> BinExt {
    if n == 0 {
        return BinExt::ZERO;
    }
    let half = geom(r, n / 2) * (BinExt::ONE ^ pow(r, n / 2));
    if n % 2 == 1 { half ^ pow(r, n - 1) } else { half }
}

/// `c_j = X^(2^j)` in `GF(2^64)`, embedded.
fn lane_c(j: usize) -> BinExt {
    BinExt::from_gf64(GF2_64(1u64 << (1 << j)))
}

impl WindowCo {
    /// Pairs whose windows fit their segments.
    pub fn new(layout: &Layout, pairs: Vec<WindowPair>, fills: Vec<Fill>) -> Result<Self, WindowError> {
        let mut segs: Vec<(SegId, usize)> = Vec::new();
        let windows = pairs.iter().flat_map(|p| [(p.a, p.len), (p.b, p.len)]).chain(fills.iter().map(|f| (f.w, f.len)));
        for (w, len) in windows {
            let vars = layout.segments().get(w.seg.0).ok_or(WindowError::Shape)?.vars;
            let wv = vars.checked_sub(BIT_VARS).ok_or(WindowError::Shape)?;
            if !w.at.checked_add(len).is_some_and(|e| e <= 1 << wv) {
                return Err(WindowError::Shape);
            }
            if !segs.iter().any(|&(s, _)| s == w.seg) {
                segs.push((w.seg, wv));
            }
        }
        segs.sort_by_key(|&(s, _)| s.0);
        Ok(Self { pairs, fills, segs })
    }

    pub fn fills(&self) -> &[Fill] {
        &self.fills
    }

    /// What the segments' sums add to: `Σ_f beta^(#pairs + f) r^at value Σ_{i<len} r^i`
    /// (`SpanRlc.rlc_replicate_succ`), zero for pairs.
    fn target(&self, r: BinExt, beta: BinExt) -> BinExt {
        let mut g = pow(beta, self.pairs.len());
        self.fills.iter().fold(BinExt::ZERO, |acc, f| {
            let term = g * pow(r, f.w.at) * BinExt::from_gf64(GF2_64(f.value)) * geom(r, f.len);
            g *= beta;
            acc ^ term
        })
    }

    pub fn pairs(&self) -> &[WindowPair] {
        &self.pairs
    }

    fn bind(&self, t: &mut BinTranscript) -> (BinExt, BinExt) {
        let mut words = vec![self.pairs.len() as u64, self.fills.len() as u64];
        for p in &self.pairs {
            words.extend([p.a.seg.0 as u64, p.a.at as u64, p.b.seg.0 as u64, p.b.at as u64, p.len as u64]);
        }
        for f in &self.fills {
            words.extend([f.w.seg.0 as u64, f.w.at as u64, f.len as u64, f.value]);
        }
        t.absorb_words(LABEL, &words);
        (t.challenge_ext(), t.challenge_ext())
    }

    /// Each window with its coefficient `beta^k r^(other start)`: `(start, len, coefficient)` on
    /// segment `seg`.
    fn windows(&self, seg: SegId, r: BinExt, beta: BinExt) -> Vec<(usize, usize, BinExt)> {
        let mut out = Vec::new();
        let mut g = BinExt::ONE;
        for p in &self.pairs {
            for (w, other) in [(p.a, p.b), (p.b, p.a)] {
                if w.seg == seg {
                    out.push((w.at, p.len, g * pow(r, other.at)));
                }
            }
            g *= beta;
        }
        for f in &self.fills {
            if f.w.seg == seg {
                out.push((f.w.at, f.len, g));
            }
            g *= beta;
        }
        out
    }

    /// `W_s` over the segment's words.
    fn weights(&self, seg: SegId, words: usize, r: BinExt, beta: BinExt) -> Vec<BinExt> {
        let mut w = vec![BinExt::ZERO; words];
        for (s, n, g) in self.windows(seg, r, beta) {
            let mut c = g * pow(r, s);
            for x in &mut w[s..s + n] {
                *x ^= c;
                c *= r;
            }
        }
        w
    }

    /// `W_s~(rho)`, the verifier's.
    fn weight_eval(&self, seg: SegId, rho: &[BinExt], r: BinExt, beta: BinExt) -> BinExt {
        self.windows(seg, r, beta)
            .into_iter()
            .fold(BinExt::ZERO, |acc, (s, n, g)| acc ^ (g * (pow_prefix(rho, s + n, r) ^ pow_prefix(rho, s, r))))
    }
}

/// The table claim of `F~(rho) = value` for the words of the aligned block `sub` of `2^|rho|` words
/// of segment `seg`: with `c_j = X^(2^j)`, `m~(z, rho) = value / Π_j (1 + c_j)`.
pub fn word_claim(layout: &Layout, seg: SegId, sub: usize, rho: &[BinExt], value: BinExt) -> Claim {
    let mut scale = BinExt::ONE;
    let mut point = Vec::with_capacity(BIT_VARS + rho.len());
    for j in 0..BIT_VARS {
        let c = lane_c(j);
        let d = BinExt::ONE ^ c;
        point.push(c * d.inverse());
        scale *= d;
    }
    point.extend_from_slice(rho);
    (layout.lift_sub(seg, &point, sub), value * scale.inverse())
}

/// The aligned block of `2^vars` words, number `sub` among those of its size, of a segment.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Block {
    pub vars: usize,
    pub sub: usize,
}

impl Block {
    /// The least block holding the words `lo .. hi` (`lo < hi`).
    pub fn around(lo: usize, hi: usize) -> Self {
        assert!(lo < hi, "a block holds a word");
        let vars = (usize::BITS - (lo ^ (hi - 1)).leading_zeros()) as usize;
        Block { vars, sub: lo >> vars }
    }

    pub fn start(&self) -> usize {
        self.sub << self.vars
    }

    pub fn words(&self) -> usize {
        1 << self.vars
    }
}

/// `Σ_y w(y) words(y)`, the words embedded.
pub fn weighted_sum(w: &[BinExt], words: &[u64]) -> BinExt {
    assert_eq!(w.len(), words.len());
    const CHUNK: usize = 1 << 10;
    par::fold_range(
        w.len().div_ceil(CHUNK),
        4,
        || BinExt::ZERO,
        |acc, c| {
            let r = CHUNK * c..(CHUNK * (c + 1)).min(w.len());
            w[r.clone()].iter().zip(&words[r]).filter(|(w, _)| **w != BinExt::ZERO).fold(acc, |acc, (w, &x)| acc ^ w.mul_gf64(GF2_64(x)))
        },
        |a, b| a ^ b,
    )
}

/// Variables of the blocks [`prove_sum`] keeps or drops whole.
const LIVE_VARS: usize = 10;

/// Prove `sum = Σ_y w(y) words(y)` (absorbed by the caller) by the degree-2 sum-check, and send
/// `F~(rho)`. Returns the proof and `rho`.
///
/// A weight of windows is zero on most of its table. The first [`LIVE_VARS`] rounds run on the blocks of
/// that many variables where `w` is not zero; the words elsewhere enter only `F~(rho)`, folded at once.
pub fn prove_sum(sum: BinExt, w: &[BinExt], words: &[u64], t: &mut BinTranscript) -> (SegProof, Vec<BinExt>) {
    assert!(w.len() == words.len() && w.len().is_power_of_two());
    let vars = w.len().trailing_zeros() as usize;
    let live_vars = vars.min(LIVE_VARS);
    let size = 1usize << live_vars;
    let mut rounds = Vec::with_capacity(vars);
    let mut rho = Vec::with_capacity(vars);
    let mut claim = sum;
    // The message is the round polynomial `c0 + c1 X + c2 X^2` at the first and the third node (the
    // verifier has its value at the second from the claim), sent from `c0`, `c2` and the claim.
    let mut round = |[c0, c2]: [BinExt; 2]| {
        let at = |x: BinExt| c0 ^ (x * ((claim ^ c2) ^ (c2 * x)));
        let msg = [c0, at(BinExt::from_gf64(GF2_64(2)))];
        t.absorb_ext(LABEL_ROUND, &msg);
        rounds.push(msg.to_vec());
        let r = t.challenge_ext();
        claim = at(r);
        r
    };
    let live: Vec<bool> = par::map_range(w.len() / size, 16, |b| w[b * size..][..size].iter().any(|x| *x != BinExt::ZERO));
    let kept: Vec<usize> = (0..live.len()).filter(|&b| live[b]).collect();
    let mut a: Vec<BinExt> = kept.iter().flat_map(|&b| &w[b * size..][..size]).copied().collect();
    let mut f: Vec<BinExt> = Vec::new();
    if live_vars > 0 {
        let g: Vec<GF2_64> = kept.iter().flat_map(|&b| &words[b * size..][..size]).map(|&x| GF2_64(x)).collect();
        const CHUNK: usize = 1 << 10;
        let c02 = par::fold_range(
            g.len().div_ceil(CHUNK),
            4,
            || [BinExt::ZERO; 2],
            |acc, c| {
                let r = CHUNK * c..(CHUNK * (c + 1)).min(g.len());
                let [x, y] = pair_products_c02_gf64(&a[r.clone()], &g[r]);
                [acc[0] ^ x, acc[1] ^ y]
            },
            |a, b| [a[0] ^ b[0], a[1] ^ b[1]],
        );
        let r = round(c02);
        rho.push(r);
        f = vec![BinExt::ZERO; g.len() / 2];
        par::for_each_chunk_mut(&mut f, CHUNK, |at, part| fold_gf64_slice(&g[2 * at..][..2 * part.len()], r, part));
        bind(core::slice::from_mut(&mut a), r);
    } else {
        f.extend(kept.iter().map(|&b| BinExt::from_gf64(GF2_64(words[b]))));
    }
    let mut tables = [a, f];
    for _ in 1..live_vars {
        let r = round(quadratic_message(&tables[0], &tables[1]));
        rho.push(r);
        bind(&mut tables, r);
    }
    // One entry a block from here: the kept blocks' folds, and the dropped blocks' words folded at the
    // rounds' point.
    let eq = eq_table(&rho);
    let mut full = [vec![BinExt::ZERO; live.len()], vec![BinExt::ZERO; live.len()]];
    par::for_each_chunk_mut(&mut full[1], 16, |at, part| {
        for (b, x) in (at..).zip(part).filter(|(b, _)| !live[*b]) {
            let g: Vec<GF2_64> = words[b * size..][..size].iter().map(|&x| GF2_64(x)).collect();
            *x = dot_gf64(&eq, &g);
        }
    });
    for (i, &b) in kept.iter().enumerate() {
        (full[0][b], full[1][b]) = (tables[0][i], tables[1][i]);
    }
    for _ in live_vars..vars {
        let r = round(quadratic_message(&full[0], &full[1]));
        rho.push(r);
        bind(&mut full, r);
    }
    let value = full[1][0];
    t.absorb_ext(LABEL_FINAL, &[value]);
    (SegProof { rounds, value }, rho)
}

/// Check a [`prove_sum`] of `sum` over `2^vars` words whose weight's extension the verifier
/// evaluates itself (`weight_at`). Returns `rho`; `sp.value` is then the claimed `F~(rho)`.
pub fn verify_sum(
    vars: usize,
    sum: BinExt,
    sp: &SegProof,
    weight_at: impl FnOnce(&[BinExt]) -> BinExt,
    t: &mut BinTranscript,
) -> Result<Vec<BinExt>, WindowError> {
    if sp.rounds.len() != vars {
        return Err(WindowError::Shape);
    }
    let mut claim = sum;
    let mut rho = Vec::with_capacity(vars);
    for msg in &sp.rounds {
        t.absorb_ext(LABEL_ROUND, msg);
        let x = t.challenge_ext();
        claim = reduce_round(claim, msg, 2, x).ok_or(WindowError::Shape)?;
        rho.push(x);
    }
    t.absorb_ext(LABEL_FINAL, &[sp.value]);
    if claim != weight_at(&rho) * sp.value { Err(WindowError::Final) } else { Ok(rho) }
}

/// `r^e` for `e < 2^bits` by two table reads and a product.
pub struct Powers {
    low: Vec<BinExt>,
    high: Vec<BinExt>,
}

impl Powers {
    pub fn new(r: BinExt, bits: usize) -> Self {
        let run = |r: BinExt, n: usize| core::iter::successors(Some(BinExt::ONE), |p| Some(*p * r)).take(n).collect::<Vec<_>>();
        let lb = bits.div_ceil(2);
        Powers { low: run(r, 1 << lb), high: run(pow(r, 1 << lb), 1 << (bits - lb)) }
    }

    pub fn at(&self, e: usize) -> BinExt {
        self.low[e % self.low.len()] * self.high[e / self.low.len()]
    }
}

/// [`pow_prefix`] at one `(z, r)` and many bounds: `Σ_{x<n} r^x eq(z, x)` for `n ≤ 2^|z|` in two
/// products after `O(2^(|z|/2))` of set-up. With the low `l` variables apart, the sum below
/// `n = 2^l h + m` is that of the first `h` whole blocks and `r^(2^l h) eq(z_high, h)` times the
/// low sum below `m`.
pub struct WindowPowers {
    /// `Σ_{x<m} r^x eq(z_low, x)` for `m ≤ 2^l`.
    low: Vec<BinExt>,
    /// `r^(2^l h) eq(z_high, h)`.
    block: Vec<BinExt>,
    /// The sum over the first `h` blocks.
    before: Vec<BinExt>,
}

impl WindowPowers {
    pub fn new(z: &[BinExt], r: BinExt) -> Self {
        let (zl, zh) = z.split_at(z.len() / 2);
        let sums = |terms: &[BinExt], scale: BinExt| {
            let mut acc = BinExt::ZERO;
            let mut out = vec![acc];
            out.extend(terms.iter().map(|&x| {
                acc ^= x * scale;
                acc
            }));
            out
        };
        let geometric = |z: &[BinExt], r: BinExt| {
            let mut p = BinExt::ONE;
            let mut e = eq_table(z);
            for x in &mut e {
                *x *= p;
                p *= r;
            }
            e
        };
        let low = sums(&geometric(zl, r), BinExt::ONE);
        let block = geometric(zh, pow(r, 1 << zl.len()));
        let before = sums(&block, low[low.len() - 1]);
        WindowPowers { low, block, before }
    }

    pub fn prefix(&self, n: usize) -> BinExt {
        let size = self.low.len() - 1;
        let (h, m) = (n / size, n % size);
        if m == 0 { self.before[h] } else { self.before[h] ^ (self.block[h] * self.low[m]) }
    }

    /// The extension of `[a ≤ x < a + n] r^x` (Lean `mle_window`).
    pub fn window(&self, a: usize, n: usize) -> BinExt {
        self.prefix(a + n) ^ self.prefix(a)
    }
}

impl CoProver for WindowCo {
    type Proof = WindowProof;
    type Error = WindowError;

    fn prove(&self, table: &Bits<'_>, _rng: &mut XofRng, t: &mut BinTranscript) -> Result<(WindowProof, Vec<Claim>), WindowError> {
        let (r, beta) = self.bind(t);
        let mut tables = Vec::with_capacity(self.segs.len());
        let mut sums = Vec::with_capacity(self.segs.len());
        for &(seg, wv) in &self.segs {
            let w = self.weights(seg, 1 << wv, r, beta);
            sums.push(weighted_sum(&w, table.segment(seg)));
            tables.push((seg, w));
        }
        t.absorb_ext(LABEL_SUMS, &sums);
        let mut segs = Vec::with_capacity(tables.len());
        let mut claims = Vec::with_capacity(tables.len());
        for ((seg, w), &sum) in tables.into_iter().zip(&sums) {
            let (sp, rho) = prove_sum(sum, &w, table.segment(seg), t);
            claims.push(word_claim(table.layout, seg, 0, &rho, sp.value));
            segs.push(sp);
        }
        Ok((WindowProof { sums, segs }, claims))
    }
}

impl CoVerifier for WindowCo {
    type Proof = WindowProof;
    type Error = WindowError;

    fn verify(&self, layout: &Layout, proof: &WindowProof, t: &mut BinTranscript) -> Result<Vec<Claim>, WindowError> {
        if proof.sums.len() != self.segs.len() || proof.segs.len() != self.segs.len() {
            return Err(WindowError::Shape);
        }
        let (r, beta) = self.bind(t);
        t.absorb_ext(LABEL_SUMS, &proof.sums);
        if proof.sums.iter().fold(BinExt::ZERO, |a, &b| a ^ b) != self.target(r, beta) {
            return Err(WindowError::Sum);
        }
        let mut claims = Vec::with_capacity(self.segs.len());
        for ((&(seg, wv), &sum), sp) in self.segs.iter().zip(&proof.sums).zip(&proof.segs) {
            let rho = verify_sum(wv, sum, sp, |rho| self.weight_eval(seg, rho, r, beta), t)?;
            claims.push(word_claim(layout, seg, 0, &rho, sp.value));
        }
        Ok(claims)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::slab::{SlabProver, SlabVerifier};
    use dsig_binfield::BinTarget;

    /// `pow_prefix` is the extension of `[x < n] r^x`: at a Boolean point it is `r^x` below `n`
    /// and zero above, and it is multilinear.
    fn random_ext(rng: &mut XofRng) -> BinExt {
        BinExt(core::array::from_fn(|_| GF2_64(rng.next_u64())))
    }

    #[test]
    fn pow_prefix_is_the_extension_of_the_window_weight() {
        let mut rng = XofRng::from_seed([5; 32]);
        let r = random_ext(&mut rng);
        let k = 5;
        for n in [0, 1, 7, 16, 31, 32, 40] {
            for x in 0..1usize << k {
                let z: Vec<BinExt> = (0..k).map(|i| BinExt::from_bit((x >> i) & 1 == 1)).collect();
                let want = if x < n { pow(r, x) } else { BinExt::ZERO };
                assert_eq!(pow_prefix(&z, n, r), want, "n = {n}, x = {x}");
            }
            let z: Vec<BinExt> = (0..k).map(|_| random_ext(&mut rng)).collect();
            let sum = (0..1usize << k).fold(BinExt::ZERO, |acc, x| {
                acc ^ (if x < n { pow(r, x) } else { BinExt::ZERO } * eq_at(&z, x))
            });
            assert_eq!(pow_prefix(&z, n, r), sum, "n = {n} at a random point");
        }
    }

    /// [`WindowPowers`] and [`Powers`] against [`pow_prefix`] and [`pow`].
    #[test]
    fn window_powers_are_pow_prefix() {
        let mut rng = XofRng::from_seed([6; 32]);
        let r = random_ext(&mut rng);
        let powers = Powers::new(r, 7);
        assert!((0..128).all(|e| powers.at(e) == pow(r, e)));
        for k in [1, 2, 5, 8] {
            let z: Vec<BinExt> = (0..k).map(|_| random_ext(&mut rng)).collect();
            let wp = WindowPowers::new(&z, r);
            for n in 0..=1usize << k {
                assert_eq!(wp.prefix(n), pow_prefix(&z, n, r), "{k} variables, n = {n}");
            }
            assert_eq!(wp.window(1, (1 << k) - 1), pow_prefix(&z, 1 << k, r) ^ pow_prefix(&z, 1, r));
        }
    }

    /// [`prove_sum`] sends the plain sum-check's messages, for weights on none, some and all blocks.
    #[test]
    fn prove_sum_is_the_plain_sum_check() {
        let mut rng = XofRng::from_seed([4; 32]);
        for (vars, windows) in [(0, vec![(0, 1)]), (1, vec![(1, 1)]), (7, vec![(3, 40)]), (13, vec![]), (13, vec![(1020, 9), (5000, 1), (8191, 1)]), (12, vec![(0, 4096)])] {
            let words: Vec<u64> = (0..1usize << vars).map(|_| rng.next_u64()).collect();
            let mut w = vec![BinExt::ZERO; words.len()];
            for (a, n) in windows {
                w[a..a + n].iter_mut().for_each(|x| *x = random_ext(&mut rng));
            }
            let f: Vec<BinExt> = words.iter().map(|&x| BinExt::from_gf64(GF2_64(x))).collect();
            let sum = weighted_sum(&w, &words);
            let (mut t, mut plain) = (BinTranscript::new(b"sum"), BinTranscript::new(b"sum"));
            let (sp, rho) = prove_sum(sum, &w, &words, &mut t);
            let mut rounds = Vec::new();
            let (point, finals) = dsig_field::sumcheck::prove_product_with(vec![w.clone(), f], |msg: &[BinExt]| {
                plain.absorb_ext(LABEL_ROUND, msg);
                rounds.push(msg.to_vec());
                plain.challenge_ext()
            });
            assert_eq!((&sp.rounds, &rho, sp.value), (&rounds, &point, finals[1]), "{vars} variables");
            let weight = dsig_field::poly::eq_table(&rho).iter().zip(&w).fold(BinExt::ZERO, |a, (e, w)| a ^ (*e * *w));
            assert_eq!(verify_sum(vars, sum, &sp, |_| weight, &mut BinTranscript::new(b"sum")), Ok(rho));
        }
    }

    #[test]
    fn a_block_is_the_least_aligned_one() {
        assert_eq!(Block::around(5, 6), Block { vars: 0, sub: 5 });
        assert_eq!(Block::around(8, 12), Block { vars: 2, sub: 2 });
        assert_eq!(Block::around(8, 13), Block { vars: 3, sub: 1 });
        assert_eq!(Block::around(7, 9), Block { vars: 4, sub: 0 });
    }

    /// Runs in segment "runs", and a lane segment "lanes" holding the hinted words of two
    /// compares: pairs inside "runs" and pairs from "lanes" to "runs".
    fn setup(differ: bool) -> (Layout, Vec<u64>, WindowCo) {
        let layout = Layout::new(&[("lanes", 6 + 4), ("runs", 6 + 10)]).unwrap();
        let (lanes, runs) = (layout.id("lanes").unwrap(), layout.id("runs").unwrap());
        let mut rng = XofRng::from_seed([9; 32]);
        let mut words: Vec<u64> = (0..layout.words()).map(|_| rng.next_u64()).collect();
        let at = |seg, at| At { seg, at };
        let pairs = vec![
            WindowPair { a: at(runs, 3), b: at(runs, 500), len: 37 },
            WindowPair { a: at(runs, 100), b: at(runs, 101), len: 1 },
            WindowPair { a: at(runs, 700), b: at(runs, 900), len: 124 },
            WindowPair { a: at(lanes, 5), b: at(runs, 40), len: 1 },
            WindowPair { a: at(lanes, 9), b: at(runs, 41), len: 2 },
        ];
        for p in &pairs {
            for i in 0..p.len {
                let src = layout.word_range(p.a.seg).start + p.a.at + i;
                words[layout.word_range(p.b.seg).start + p.b.at + i] = words[src];
            }
        }
        if differ {
            words[layout.word_range(runs).start + 900 + 77] ^= 1 << 40;
        }
        let fills = vec![Fill { w: at(runs, 200), len: 60, value: 0 }, Fill { w: at(lanes, 12), len: 3, value: 0xfeed }];
        for f in &fills {
            let base = layout.word_range(f.w.seg).start + f.w.at;
            words[base..base + f.len].fill(f.value);
        }
        (layout.clone(), words, WindowCo::new(&layout, pairs, fills).unwrap())
    }

    /// A set whose run holds one other word does not verify.
    #[test]
    fn a_fill_with_one_other_word_does_not_verify() {
        let (layout, mut words, co) = setup(false);
        let runs = layout.id("runs").unwrap();
        words[layout.word_range(runs).start + 259] = 1;
        assert!(roundtrip_with(layout, words, co).is_err());
    }

    #[test]
    fn run_index_finds_windows_inside_one_run() {
        let seg = SegId(0);
        let ix = RunIndex::new(seg, vec![(0x4_0000_0000 | 1 << 48, 10), (0x4_0000_0000, 4), (0x1_0000_0000, 3)]).unwrap();
        assert_eq!(ix.words(), 17);
        assert_eq!(ix.window(0x1_0000_0008, 2), Some(At { seg, at: 1 }));
        assert_eq!(ix.window(0x4_0000_0000, 4), Some(At { seg, at: 3 }));
        assert_eq!(ix.window(0x4_0000_0000, 5), None, "past its run");
        assert_eq!(ix.window(0x4_0000_0004, 1), None, "inside a cell");
        assert_eq!(ix.window((1 << 48) | 0x4_0000_0010, 8), Some(At { seg, at: 9 }));
        assert!(RunIndex::new(seg, vec![(0, 2), (8, 1)]).is_err(), "overlapping runs");
    }

    #[test]
    fn geom_is_the_sum_of_powers() {
        let mut rng = XofRng::from_seed([3; 32]);
        let r = random_ext(&mut rng);
        for n in 0..40 {
            assert_eq!(geom(r, n), (0..n).fold(BinExt::ZERO, |a, i| a ^ pow(r, i)));
        }
    }

    /// A lane's hinted word that is not the run's word is caught across segments.
    #[test]
    fn a_lane_word_that_differs_from_its_run_does_not_verify() {
        let (layout, mut words, co) = setup(false);
        let lanes = layout.id("lanes").unwrap();
        words[layout.word_range(lanes).start + 10] ^= 1;
        assert!(roundtrip_with(layout, words, co).is_err());
    }

    fn roundtrip(differ: bool) -> Result<(), String> {
        let (layout, words, co) = setup(differ);
        roundtrip_with(layout, words, co)
    }

    fn roundtrip_with(layout: Layout, words: Vec<u64>, co: WindowCo) -> Result<(), String> {
        let mut t = BinTranscript::new(b"window-test");
        let mut sp = SlabProver::commit(layout.clone(), words, BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"win", &mut t).map_err(|e| format!("{e:?}"))?;
        let proof = sp.run(&co, &mut XofRng::from_seed([1; 32]), &mut t).map_err(|e| format!("{e:?}"))?;
        let opening = sp.open(&mut t).map_err(|e| format!("{e:?}"))?;
        let mut tv = BinTranscript::new(b"window-test");
        let mut sv = SlabVerifier::new(layout, &opening.commitment, BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"win", &mut tv).map_err(|e| format!("{e:?}"))?;
        sv.run(&co, &proof, &mut tv).map_err(|e| format!("{e:?}"))?;
        sv.finish(&opening, &mut tv).map_err(|e| format!("{e:?}"))
    }

    #[test]
    fn equal_windows_prove_and_open() {
        roundtrip(false).unwrap();
    }

    #[test]
    fn a_window_that_differs_in_one_bit_does_not_verify() {
        assert!(roundtrip(true).is_err());
    }
}
