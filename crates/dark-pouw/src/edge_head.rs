// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Client-side language-model head and a constant-shape speculative verify batcher.
//!
//! ## Trust boundary (open weights only)
//! [`EdgeSovereignHead`] holds the `vocab x hidden` output projection in the clear on the client. That is sound only for
//! an open-weight model: the weights are public, so holding them reveals nothing, and the logits (hence the sampled
//! token, the draft and the acceptance decision) never leave the client. A model whose head is itself a secret needs the
//! shared `argmax` of the three-custodian path instead. The server side sees only what the trunk protocol already shows:
//! the rows of a verify batch, as shares.
//!
//! ## What the constant batch closes, and what it does not
//! [`SpecBatcher`] always submits exactly `T` rows with one fixed ancestry (`TreeShape`, depth-4 / branch-2 for `T = 8`),
//! whatever the drafter produced and however many drafted tokens the last step accepted: slots without a candidate are
//! filled with a pad token. The batch size, the ancestry mask and the relative positions are functions of
//! `(T, depth, branch)` alone ([`VerifyBatch::server_view`]), so the per-step batch size and cadence carry no information
//! about the acceptance length, and nothing of variable length is returned to the server.
//!
//! The channel that remains is outside the batch: the committed prefix length. After a step the server keeps the KV rows of
//! the accepted path, and the next batch starts at the position after them (positions are public in the RoPE
//! coefficients), so its increments are the per-step accepted lengths. Closing that needs the committed length hidden
//! (secret positions) or a fixed-advance commit policy; neither is part of this module.

use crate::bonsai_ternary_pouw::{f16_to_f32, signed_fwht_f32, BonsaiPacked, GROUP, HADAMARD_BLOCK};
use crate::par::par_map;

/// Default verify batch size: a depth-4 / branch-2 tree of eight rows.
pub const DEFAULT_T: usize = 8;
/// Default tree depth (drafted tokens on the longest path).
pub const DEFAULT_DEPTH: usize = 4;
/// Default branching.
pub const DEFAULT_BRANCH: usize = 2;

// =====================================================================================================================
// The head
// =====================================================================================================================

/// A ternary projection `W[j, c] = t[j, c] s[j, c / 128]`, `vocab x hidden`, two bits per weight (the pack's own words:
/// `words[j * hidden / 16 + w]` holds inputs `16 w .. 16 w + 16` of output `j`, lane `l` at bits `2l, 2l + 1`,
/// `code = t + 1`), group scales in `f32` (the pack's `f16`, widened), and the input rotation `H_1024 (signs * x) / 32`
/// applied like every other projection of the model. A `5120 x 248,320` head is `318 MB` of words plus `32 MB` of scales.
pub struct EdgeHeadWeights {
    words: Vec<u32>,
    scales: Vec<f32>,
    signs: Vec<i8>,
    vocab: usize,
    hidden: usize,
}

impl EdgeHeadWeights {
    /// From the pack as stored (`BonsaiPacked`: affine 2-bit words and `f16` scales / biases), with the same validation as
    /// [`BonsaiPacked::ternary`] (every bias is `-scale`, no code 3) done on the words, without expanding them.
    pub fn from_packed(p: &BonsaiPacked, signs: &[i8]) -> Result<Self, String> {
        let (n, k) = (p.rows, p.cols);
        if k % HADAMARD_BLOCK != 0 || k % GROUP != 0 {
            return Err(format!("{k} inputs: not a multiple of the rotation block {HADAMARD_BLOCK}"));
        }
        if p.words.len() != n * k / 16 || p.scales.len() != n * k / GROUP || p.biases.len() != p.scales.len() {
            return Err("tensor shapes do not match".into());
        }
        if signs.len() != k {
            return Err(format!("{} signs for {k} inputs", signs.len()));
        }
        for (&s, &b) in p.scales.iter().zip(p.biases) {
            if s ^ 0x8000 != b && !(s & 0x7fff == 0 && b & 0x7fff == 0) {
                return Err("bias != -scale: not a ternary affine block".into());
            }
        }
        if p.words.iter().any(|&w| w & (w >> 1) & 0x5555_5555 != 0) {
            return Err("code 3 present: not ternary".into());
        }
        Ok(Self { words: p.words.to_vec(), scales: p.scales.iter().map(|&h| f16_to_f32(h)).collect(), signs: signs.to_vec(), vocab: n, hidden: k })
    }

    /// From ternary codes (`vocab x hidden`, row-major, in `{-1, 0, 1}`) and `f32` group scales (`vocab x hidden / 128`).
    pub fn from_ternary(codes: &[i8], scales: &[f32], signs: &[i8], vocab: usize, hidden: usize) -> Result<Self, String> {
        if hidden % HADAMARD_BLOCK != 0 || codes.len() != vocab * hidden || scales.len() != vocab * hidden / GROUP || signs.len() != hidden {
            return Err("shapes do not match".into());
        }
        if codes.iter().any(|&c| !(-1..=1).contains(&c)) {
            return Err("not ternary".into());
        }
        let words = codes
            .chunks_exact(16)
            .map(|lane| lane.iter().enumerate().fold(0u32, |w, (l, &c)| w | (((c + 1) as u32) << (2 * l))))
            .collect();
        Ok(Self { words, scales: scales.to_vec(), signs: signs.to_vec(), vocab, hidden })
    }

    pub fn vocab(&self) -> usize {
        self.vocab
    }

    pub fn hidden(&self) -> usize {
        self.hidden
    }

    /// Bytes held (words, scales, signs).
    pub fn bytes(&self) -> usize {
        4 * self.words.len() + 4 * self.scales.len() + self.signs.len()
    }

    /// Ternary weights of output row `j`, in `{-1, 0, 1}`.
    pub fn row_codes(&self, j: usize, out: &mut [i8]) {
        assert_eq!(out.len(), self.hidden);
        let wpr = self.hidden / 16;
        for (w, &word) in self.words[j * wpr..(j + 1) * wpr].iter().enumerate() {
            for lane in 0..16 {
                out[16 * w + lane] = ((word >> (2 * lane)) & 3) as i8 - 1;
            }
        }
    }

    /// `y = x W^T` for already-rotated `x` (`t x hidden`): group sums in `f32`, groups combined in `f64` (the arithmetic of
    /// the model's other projections, bit for bit).
    pub fn apply(&self, x: &[f32], t: usize) -> Vec<f32> {
        assert_eq!(x.len(), t * self.hidden);
        let (n, k, g) = (self.vocab, self.hidden, self.hidden / GROUP);
        let blocks = par_map(n.div_ceil(64), |cb| {
            let (n0, n1) = (cb * 64, ((cb + 1) * 64).min(n));
            let mut out = vec![0f32; t * (n1 - n0)];
            let mut cr = vec![0i8; k];
            for j in n0..n1 {
                self.row_codes(j, &mut cr);
                let sr = &self.scales[j * g..(j + 1) * g];
                for r in 0..t {
                    let xr = &x[r * k..(r + 1) * k];
                    let mut acc = 0f64;
                    for gi in 0..g {
                        let mut s = 0f32;
                        for c in gi * GROUP..(gi + 1) * GROUP {
                            s += cr[c] as f32 * xr[c];
                        }
                        acc += s as f64 * sr[gi] as f64;
                    }
                    out[r * (n1 - n0) + (j - n0)] = acc as f32;
                }
            }
            out
        });
        let mut y = vec![0f32; t * n];
        for (cb, blk) in blocks.into_iter().enumerate() {
            let (n0, n1) = (cb * 64, ((cb + 1) * 64).min(n));
            for r in 0..t {
                y[r * n + n0..r * n + n1].copy_from_slice(&blk[r * (n1 - n0)..(r + 1) * (n1 - n0)]);
            }
        }
        y
    }

    /// Rotate each row (`H_1024 (signs * x) / 32`), then [`EdgeHeadWeights::apply`].
    pub fn apply_rotated(&self, x: &[f32], t: usize) -> Vec<f32> {
        assert_eq!(x.len(), t * self.hidden);
        let mut xr = x.to_vec();
        for r in 0..t {
            signed_fwht_f32(&mut xr[r * self.hidden..(r + 1) * self.hidden], &self.signs, HADAMARD_BLOCK);
        }
        self.apply(&xr, t)
    }
}

/// `x / sqrt(mean(x^2) + eps) * w` per row (`w` as stored: the pack keeps `1 + w`).
pub fn rmsnorm_rows(x: &[f32], w: &[f32], eps: f32) -> Vec<f32> {
    let d = w.len();
    assert!(d > 0 && x.len() % d == 0);
    let mut out = Vec::with_capacity(x.len());
    for row in x.chunks_exact(d) {
        let ms = row.iter().map(|&v| (v as f64).powi(2)).sum::<f64>() / d as f64;
        let inv = 1.0 / (ms + eps as f64).sqrt();
        out.extend(row.iter().zip(w).map(|(&v, &g)| (v as f64 * inv * g as f64) as f32));
    }
    out
}

/// The client's output head: optional final RMSNorm, then the rotated ternary projection, then local `argmax` / `top-k`.
pub struct EdgeSovereignHead {
    pub weights: EdgeHeadWeights,
    /// `(w, eps)` of the final RMSNorm applied to the trunk's hidden rows, if the trunk does not return them normalized.
    pub final_norm: Option<(Vec<f32>, f32)>,
}

impl EdgeSovereignHead {
    pub fn new(weights: EdgeHeadWeights, final_norm: Option<(Vec<f32>, f32)>) -> Self {
        if let Some((w, _)) = &final_norm {
            assert_eq!(w.len(), weights.hidden(), "final norm width");
        }
        Self { weights, final_norm }
    }

    /// Logits (`t x vocab`) of `t` hidden rows.
    pub fn logits(&self, hidden: &[f32], t: usize) -> Vec<f32> {
        match &self.final_norm {
            Some((w, eps)) => self.weights.apply_rotated(&rmsnorm_rows(hidden, w, *eps), t),
            None => self.weights.apply_rotated(hidden, t),
        }
    }

    /// Greedy token of each hidden row.
    pub fn argmax_rows(&self, hidden: &[f32], t: usize) -> Vec<u32> {
        let v = self.weights.vocab();
        self.logits(hidden, t).chunks_exact(v).map(argmax).collect()
    }

    /// The `k` best `(token, logit)` of one hidden row, best first.
    pub fn top_k(&self, hidden_row: &[f32], k: usize) -> Vec<(u32, f32)> {
        top_k(&self.logits(hidden_row, 1), k)
    }
}

/// Ordering key of a logit: NaN ranks below every number.
fn key(v: f32) -> f32 {
    if v.is_nan() {
        f32::NEG_INFINITY
    } else {
        v
    }
}

/// Index of the largest logit; the lowest index among equals, NaN never wins over a number.
pub fn argmax(logits: &[f32]) -> u32 {
    let mut best = 0usize;
    for (i, &v) in logits.iter().enumerate() {
        if key(v) > key(logits[best]) {
            best = i;
        }
    }
    best as u32
}

/// The `k` largest `(index, logit)` pairs, largest first, ties by lower index (so `top_k(l, 1)[0].0 == argmax(l)`).
pub fn top_k(logits: &[f32], k: usize) -> Vec<(u32, f32)> {
    let k = k.min(logits.len());
    let mut best: Vec<(u32, f32)> = Vec::with_capacity(k + 1);
    for (i, &v) in logits.iter().enumerate() {
        if best.len() == k && key(v) <= key(best[k - 1].1) {
            continue;
        }
        let at = best.partition_point(|&(_, b)| key(b) >= key(v));
        best.insert(at, (i as u32, v));
        best.truncate(k);
    }
    best
}

// =====================================================================================================================
// Constant-shape speculative batch
// =====================================================================================================================

/// The fixed ancestry of a verify batch: row 0 is the root (the last emitted token, not yet in the cache), every other row
/// a drafted token whose parent is an earlier row. Built from `(rows, max_depth, branch)` alone.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TreeShape {
    parents: Vec<u32>,
    depths: Vec<u8>,
    max_depth: usize,
    branch: usize,
}

impl TreeShape {
    /// `rows` nodes: the longest spine the depth allows (`root, d1, d2, ...`), then siblings and further children in breadth-first
    /// order of the parents (shallow first, lower index first) while a parent has fewer than `branch` children and its
    /// depth is below `max_depth`. Panics if the tree cannot hold `rows` nodes.
    pub fn new(rows: usize, max_depth: usize, branch: usize) -> Self {
        assert!(rows >= 1 && branch >= 1 && max_depth >= 1);
        let mut parents = vec![u32::MAX];
        let mut depths = vec![0u8];
        let mut children = vec![0usize];
        while parents.len() < rows && depths[parents.len() - 1] < max_depth as u8 {
            let last = parents.len() - 1;
            children[last] += 1;
            parents.push(last as u32);
            depths.push(depths[last] + 1);
            children.push(0);
        }
        while parents.len() < rows {
            let p = (0..parents.len()).find(|&i| children[i] < branch && (depths[i] as usize) < max_depth).expect("the tree cannot hold that many rows");
            children[p] += 1;
            parents.push(p as u32);
            depths.push(depths[p] + 1);
            children.push(0);
        }
        Self { parents, depths, max_depth, branch }
    }

    /// Eight rows, depth 4, branch 2.
    pub fn default_tree() -> Self {
        Self::new(DEFAULT_T, DEFAULT_DEPTH, DEFAULT_BRANCH)
    }

    pub fn rows(&self) -> usize {
        self.parents.len()
    }

    pub fn max_depth(&self) -> usize {
        self.max_depth
    }

    pub fn parents(&self) -> &[u32] {
        &self.parents
    }

    pub fn depths(&self) -> &[u8] {
        &self.depths
    }

    /// Rows whose parent is `i`, in row order.
    pub fn children(&self, i: usize) -> Vec<usize> {
        (0..self.rows()).filter(|&c| self.parents[c] == i as u32).collect()
    }
}

/// What the server sees of a verify batch besides the (secret-shared) row contents: row count, ancestry, depths. Equal for
/// every batch of a given `(T, depth, branch)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ServerView<'a> {
    pub rows: usize,
    pub parents: &'a [u32],
    pub depths: &'a [u8],
}

/// One verify batch: exactly `T` token rows on the fixed ancestry. `tokens` stay on the client (they are embedded and
/// shared); `real[i]` is false for pad rows and never leaves the client either.
#[derive(Clone, Debug)]
pub struct VerifyBatch {
    shape: TreeShape,
    tokens: Vec<u32>,
    real: Vec<bool>,
}

impl VerifyBatch {
    pub fn tokens(&self) -> &[u32] {
        &self.tokens
    }

    pub fn is_real(&self, row: usize) -> bool {
        self.real[row]
    }

    pub fn shape(&self) -> &TreeShape {
        &self.shape
    }

    pub fn server_view(&self) -> ServerView<'_> {
        ServerView { rows: self.shape.rows(), parents: &self.shape.parents, depths: &self.shape.depths }
    }
}

/// A draft model: continuation candidates of a path, best first.
pub trait Drafter {
    /// Up to `n` next tokens after `path` (`path[0]` the root token, then the drafted tokens down to the node), best first.
    /// Fewer than `n` (or none) is fine: the missing slots are padded.
    fn candidates(&mut self, path: &[u32], n: usize) -> Vec<u32>;
}

/// The result of verifying one batch against the trunk's hidden rows.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Verified {
    /// Tokens emitted this step: the accepted drafts, then the bonus token (the head's greedy token at the last accepted row).
    pub emitted: Vec<u32>,
    /// Rows whose KV is kept: the root, then the accepted drafts' rows (ancestor order).
    pub kept_rows: Vec<usize>,
}

impl Verified {
    /// Drafted tokens accepted (`emitted.len() - 1`).
    pub fn accepted(&self) -> usize {
        self.emitted.len() - 1
    }

    /// The next step's root: the bonus token.
    pub fn next_root(&self) -> u32 {
        *self.emitted.last().expect("a step emits at least the bonus token")
    }
}

/// Plans and verifies constant-shape speculative batches (module doc).
pub struct SpecBatcher {
    shape: TreeShape,
    pad_token: u32,
}

impl SpecBatcher {
    pub fn new(shape: TreeShape, pad_token: u32) -> Self {
        Self { shape, pad_token }
    }

    pub fn shape(&self) -> &TreeShape {
        &self.shape
    }

    /// The step's batch: row 0 the `root` token, every other row the drafter's candidate of its rank among its parent's
    /// children (rank 0 the best), or the pad token where the parent is a pad row or the drafter has no such candidate.
    /// Always `T` rows on the fixed ancestry.
    pub fn plan(&self, root: u32, drafter: &mut dyn Drafter) -> VerifyBatch {
        let n = self.shape.rows();
        let mut tokens = vec![self.pad_token; n];
        let mut real = vec![false; n];
        tokens[0] = root;
        real[0] = true;
        let mut paths: Vec<Vec<u32>> = vec![Vec::new(); n];
        paths[0] = vec![root];
        let mut cands: Vec<Option<Vec<u32>>> = vec![None; n];
        let mut rank = vec![0usize; n];
        for i in 1..n {
            let p = self.shape.parents[i] as usize;
            let r = rank[p];
            rank[p] += 1;
            if !real[p] {
                paths[i] = Vec::new();
                continue;
            }
            let list = cands[p].get_or_insert_with(|| drafter.candidates(&paths[p], self.shape.branch));
            if let Some(&t) = list.get(r) {
                tokens[i] = t;
                real[i] = true;
                let mut path = paths[p].clone();
                path.push(t);
                paths[i] = path;
            }
        }
        VerifyBatch { shape: self.shape.clone(), tokens, real }
    }

    /// Verify a batch against the trunk's hidden rows (`T x hidden`, row `i` the output at batch row `i`): walk from the root,
    /// at each accepted row take the head's greedy token and descend to the child that carries it; the walk ends at a row
    /// with no matching child, and that row's greedy token is the bonus.
    pub fn verify(&self, batch: &VerifyBatch, head: &EdgeSovereignHead, hidden: &[f32]) -> Verified {
        let n = self.shape.rows();
        assert_eq!(batch.shape, self.shape);
        assert_eq!(hidden.len(), n * head.weights.hidden(), "a verify batch has exactly T hidden rows");
        let greedy = head.argmax_rows(hidden, n);
        let mut emitted = Vec::new();
        let mut kept = vec![0usize];
        let mut at = 0usize;
        loop {
            let g = greedy[at];
            emitted.push(g);
            match self.shape.children(at).into_iter().find(|&c| batch.tokens[c] == g) {
                Some(c) => {
                    kept.push(c);
                    at = c;
                }
                None => break,
            }
        }
        Verified { emitted, kept_rows: kept }
    }
}

// =====================================================================================================================
// Tests
// =====================================================================================================================

#[cfg(test)]
mod tests {
    use super::*;

    struct Rng(u64);
    impl Rng {
        fn next(&mut self) -> u64 {
            self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            self.0 >> 33
        }
        fn f32(&mut self) -> f32 {
            (self.next() % 20001) as f32 / 10000.0 - 1.0
        }
    }

    /// `f16` bits of a value that is exactly representable (`m 2^e`, `m < 2^11`).
    fn f16_bits(v: f32) -> u16 {
        if v == 0.0 {
            return 0;
        }
        let b = v.abs().to_bits();
        let e = ((b >> 23) & 0xff) as i32 - 127;
        assert!((-14..=15).contains(&e) && b & 0x1fff == 0, "{v} is not an exact f16");
        (((v < 0.0) as u16) << 15) | (((e + 15) as u16) << 10) | ((b >> 13) & 0x3ff) as u16
    }

    struct Fixture {
        codes: Vec<i8>,
        scales: Vec<f32>,
        signs: Vec<i8>,
        words: Vec<u32>,
        s16: Vec<u16>,
        b16: Vec<u16>,
        vocab: usize,
        hidden: usize,
    }

    fn fixture(vocab: usize, hidden: usize, seed: u64) -> Fixture {
        let mut r = Rng(seed);
        let codes: Vec<i8> = (0..vocab * hidden).map(|_| (r.next() % 3) as i8 - 1).collect();
        let scales: Vec<f32> = (0..vocab * hidden / GROUP).map(|_| (1 + r.next() % 15) as f32 / 64.0).collect();
        let signs: Vec<i8> = (0..hidden).map(|_| if r.next() % 2 == 0 { 1 } else { -1 }).collect();
        let words = codes.chunks_exact(16).map(|l| l.iter().enumerate().fold(0u32, |w, (i, &c)| w | (((c + 1) as u32) << (2 * i)))).collect();
        let s16: Vec<u16> = scales.iter().map(|&s| f16_bits(s)).collect();
        let b16 = s16.iter().map(|&s| s ^ 0x8000).collect();
        Fixture { codes, scales, signs, words, s16, b16, vocab, hidden }
    }

    fn head_of(f: &Fixture) -> EdgeHeadWeights {
        EdgeHeadWeights::from_packed(&BonsaiPacked { rows: f.vocab, cols: f.hidden, words: &f.words, scales: &f.s16, biases: &f.b16 }, &f.signs).unwrap()
    }

    /// The dense reference: expand the pack with the repo's own `BonsaiPacked::ternary`, rotate with the repo's rotation.
    fn dense_logits(f: &Fixture, x: &[f32], t: usize) -> (Vec<f32>, Vec<f64>) {
        let (codes, scales) = BonsaiPacked { rows: f.vocab, cols: f.hidden, words: &f.words, scales: &f.s16, biases: &f.b16 }.ternary().unwrap();
        assert_eq!(codes, f.codes);
        let g = f.hidden / GROUP;
        let (mut exact, mut wide) = (Vec::new(), Vec::new());
        for r in 0..t {
            let mut xr = x[r * f.hidden..(r + 1) * f.hidden].to_vec();
            signed_fwht_f32(&mut xr, &f.signs, HADAMARD_BLOCK);
            for j in 0..f.vocab {
                // The projections' arithmetic: group sums in f32, groups combined in f64.
                let mut acc = 0f64;
                for gi in 0..g {
                    let mut s = 0f32;
                    for c in gi * GROUP..(gi + 1) * GROUP {
                        s += codes[j * f.hidden + c] as f32 * xr[c];
                    }
                    acc += s as f64 * scales[j * g + gi] as f64;
                }
                exact.push(acc as f32);
                // The mathematical value: W x in f64 with no intermediate rounding.
                wide.push((0..f.hidden).map(|c| codes[j * f.hidden + c] as f64 * scales[j * g + c / GROUP] as f64 * xr[c] as f64).sum::<f64>());
            }
        }
        (exact, wide)
    }

    #[test]
    fn head_logits_equal_the_dense_reference() {
        for (vocab, hidden, t) in [(200usize, 1024usize, 3usize), (67, 2048, 1), (130, 1024, 8)] {
            let f = fixture(vocab, hidden, 7 + vocab as u64);
            let head = EdgeSovereignHead::new(head_of(&f), None);
            let mut r = Rng(99);
            let x: Vec<f32> = (0..t * hidden).map(|_| r.f32() * 3.0).collect();
            let got = head.logits(&x, t);
            let (exact, wide) = dense_logits(&f, &x, t);
            assert_eq!(got.iter().map(|v| v.to_bits()).collect::<Vec<_>>(), exact.iter().map(|v| v.to_bits()).collect::<Vec<_>>(), "logits differ from the unpacked reference bit for bit");
            let worst = got.iter().zip(&wide).map(|(&a, &b)| (a as f64 - b).abs()).fold(0.0, f64::max);
            assert!(worst < 1e-3, "{worst} from the f64 value");
            // from_ternary builds the same words.
            let w2 = EdgeHeadWeights::from_ternary(&f.codes, &f.scales, &f.signs, vocab, hidden).unwrap();
            assert_eq!(w2.words, head.weights.words);
            assert_eq!(head.argmax_rows(&x, t), got.chunks(vocab).map(argmax).collect::<Vec<_>>());
        }
    }

    #[test]
    fn head_applies_the_final_norm() {
        let f = fixture(50, 1024, 3);
        let mut r = Rng(5);
        let nw: Vec<f32> = (0..1024).map(|_| 1.0 + r.f32() * 0.25).collect();
        let x: Vec<f32> = (0..2 * 1024).map(|_| r.f32() * 5.0).collect();
        let a = EdgeSovereignHead::new(head_of(&f), Some((nw.clone(), 1e-6))).logits(&x, 2);
        let normed = rmsnorm_rows(&x, &nw, 1e-6);
        let b = EdgeSovereignHead::new(head_of(&f), None).logits(&normed, 2);
        assert_eq!(a, b);
        // The norm is what the model's `x / sqrt(mean(x^2) + eps) * w` says.
        for (row, out) in x.chunks(1024).zip(normed.chunks(1024)) {
            let ms: f64 = row.iter().map(|&v| (v as f64).powi(2)).sum::<f64>() / 1024.0;
            for c in 0..1024 {
                let want = row[c] as f64 / (ms + 1e-6).sqrt() * nw[c] as f64;
                assert!((out[c] as f64 - want).abs() < 1e-5 * want.abs().max(1.0));
            }
        }
    }

    #[test]
    fn head_rejects_non_ternary_packs() {
        let f = fixture(4, 1024, 1);
        let mut bad = f.words.clone();
        bad[0] |= 3;
        assert!(EdgeHeadWeights::from_packed(&BonsaiPacked { rows: 4, cols: 1024, words: &bad, scales: &f.s16, biases: &f.b16 }, &f.signs).is_err());
        let mut b2 = f.b16.clone();
        b2[0] ^= 0x0400;
        assert!(EdgeHeadWeights::from_packed(&BonsaiPacked { rows: 4, cols: 1024, words: &f.words, scales: &f.s16, biases: &b2 }, &f.signs).is_err());
        assert!(EdgeHeadWeights::from_packed(&BonsaiPacked { rows: 4, cols: 1024, words: &f.words, scales: &f.s16, biases: &f.b16 }, &f.signs[1..]).is_err());
    }

    #[test]
    fn argmax_and_top_k_match_a_sort() {
        let mut r = Rng(11);
        for trial in 0..50 {
            let n = 1 + (r.next() % 300) as usize;
            // Few distinct values: many ties.
            let mut l: Vec<f32> = (0..n).map(|_| (r.next() % 12) as f32 - 6.0).collect();
            if trial % 5 == 0 {
                l[(r.next() as usize) % n] = f32::NAN;
            }
            let mut order: Vec<usize> = (0..n).collect();
            order.sort_by(|&a, &b| key(l[b]).total_cmp(&key(l[a])).then(a.cmp(&b)));
            assert_eq!(argmax(&l) as usize, order[0]);
            for k in [1usize, 3, 10, n, n + 4] {
                let got: Vec<u32> = top_k(&l, k).iter().map(|x| x.0).collect();
                assert_eq!(got, order.iter().take(k).map(|&i| i as u32).collect::<Vec<_>>(), "k {k}");
            }
        }
    }

    #[test]
    fn tree_shapes() {
        let t = TreeShape::default_tree();
        assert_eq!(t.rows(), 8);
        assert_eq!(*t.depths().iter().max().unwrap(), 4);
        assert!((0..8).all(|i| t.children(i).len() <= 2));
        assert!((1..8).all(|i| (t.parents()[i] as usize) < i));
        assert_eq!(TreeShape::new(8, 7, 1).depths(), &[0, 1, 2, 3, 4, 5, 6, 7]);
        assert_eq!(TreeShape::new(16, 4, 2).rows(), 16);
        assert_eq!(TreeShape::new(3, 4, 2).depths(), &[0, 1, 2]);
    }

    /// A toy target: the trunk's hidden row at a path is a fixed pseudorandom vector of the path; the next token is the head's
    /// greedy token of it. A scripted drafter proposes the true next token on the true path for `n_ok` levels, then wrong ones.
    struct World {
        head: EdgeSovereignHead,
        hidden: usize,
        vocab: usize,
    }

    impl World {
        fn hidden_of(&self, path: &[u32]) -> Vec<f32> {
            let mut h = 0xcbf29ce484222325u64;
            for &t in path {
                h = (h ^ t as u64 ^ 0x9e37).wrapping_mul(0x100000001b3);
            }
            let mut r = Rng(h);
            (0..self.hidden).map(|_| r.f32() * 4.0).collect()
        }

        fn next(&self, path: &[u32]) -> u32 {
            self.head.argmax_rows(&self.hidden_of(path), 1)[0]
        }

        /// The trunk's output on a batch: row `i` is the hidden row of the full path root..i (with the committed context).
        fn serve(&self, ctx: &[u32], batch: &VerifyBatch) -> Vec<f32> {
            let mut out = Vec::new();
            let shape = batch.shape();
            for i in 0..shape.rows() {
                let mut chain = vec![i];
                while shape.parents()[*chain.last().unwrap()] != u32::MAX {
                    chain.push(shape.parents()[*chain.last().unwrap()] as usize);
                }
                let mut path = ctx.to_vec();
                path.extend(chain.iter().rev().map(|&r| batch.tokens()[r]));
                out.extend(self.hidden_of(&path));
            }
            out
        }
    }

    struct Scripted<'a> {
        w: &'a World,
        ctx: Vec<u32>,
        n_ok: usize,
        /// Number of drafter queries (a pad parent must not be queried).
        queries: usize,
    }

    impl Drafter for Scripted<'_> {
        fn candidates(&mut self, path: &[u32], n: usize) -> Vec<u32> {
            self.queries += 1;
            let mut full = self.ctx.clone();
            full.extend_from_slice(path);
            let truth = self.w.next(&full);
            let level = path.len() - 1;
            let on_true_path = {
                // The true path continues through `truth` at every level up to `n_ok`.
                let mut p = self.ctx.clone();
                p.push(path[0]);
                let mut ok = true;
                for l in 1..path.len() {
                    ok &= self.w.next(&p) == path[l];
                    p.push(path[l]);
                }
                ok
            };
            let v = self.w.vocab as u32;
            if on_true_path && level < self.n_ok {
                vec![truth, (truth + 1) % v][..n.min(2)].to_vec()
            } else {
                vec![(truth + 1) % v, (truth + 2) % v][..n.min(2)].to_vec()
            }
        }
    }

    fn world() -> World {
        let f = fixture(64, 1024, 21);
        World { head: EdgeSovereignHead::new(head_of(&f), None), hidden: 1024, vocab: 64 }
    }

    /// Whatever the acceptance length, every step submits `T` rows on one ancestry; the emitted tokens are the target's own
    /// greedy continuation (speculation changes cost, not output).
    fn run_acceptance(shape: TreeShape, max_accept: usize) {
        let w = world();
        let sb = SpecBatcher::new(shape.clone(), 0);
        let canonical = (shape.rows(), shape.parents().to_vec(), shape.depths().to_vec());
        for n_ok in 0..=max_accept {
            let mut ctx: Vec<u32> = vec![5, 9];
            let mut root = w.next(&ctx);
            ctx.push(root);
            // `ctx` holds the committed tokens; the root is the last of them, not yet in the server's cache.
            let mut accepted_seen = Vec::new();
            for _step in 0..3 {
                let committed: Vec<u32> = ctx[..ctx.len() - 1].to_vec();
                let mut d = Scripted { w: &w, ctx: committed.clone(), n_ok, queries: 0 };
                let batch = sb.plan(root, &mut d);
                let v = batch.server_view();
                assert_eq!((v.rows, v.parents.to_vec(), v.depths.to_vec()), canonical, "server view depends on the draft (n_ok {n_ok})");
                assert_eq!(batch.tokens().len(), shape.rows());
                let hidden = w.serve(&committed, &batch);
                assert_eq!(hidden.len(), shape.rows() * 1024, "the reply has a fixed length");
                let ver = sb.verify(&batch, &w.head, &hidden);
                assert_eq!(ver.accepted(), n_ok, "scripted acceptance");
                assert_eq!(ver.kept_rows.len(), n_ok + 1);
                assert_eq!(ver.emitted.len(), n_ok + 1, "emitted 1..=T tokens");
                // Output equals the target's own greedy decode.
                let mut truth_ctx = ctx.clone();
                for &e in &ver.emitted {
                    let t = w.next(&truth_ctx);
                    assert_eq!(e, t);
                    truth_ctx.push(t);
                }
                accepted_seen.push(ver.accepted());
                ctx = truth_ctx;
                root = ver.next_root();
            }
            assert!(accepted_seen.iter().all(|&a| a == n_ok));
        }
    }

    #[test]
    fn batch_is_constant_for_every_acceptance_length() {
        // Depth-4 / branch-2, T = 8: accepted drafts 0..=4, emitted 1..=5.
        run_acceptance(TreeShape::default_tree(), 4);
        // A chain of T = 8: accepted 0..=7, so a step emits up to T tokens.
        run_acceptance(TreeShape::new(8, 7, 1), 7);
        // T = 16.
        run_acceptance(TreeShape::new(16, 4, 2), 4);
    }

    /// Pad rows: with a drafter that offers nothing, or only one candidate, the batch still has `T` rows, the same
    /// ancestry, and pad children of pad parents are not queried.
    #[test]
    fn pad_rows_have_the_shape_of_real_rows() {
        struct Empty;
        impl Drafter for Empty {
            fn candidates(&mut self, _: &[u32], _: usize) -> Vec<u32> {
                Vec::new()
            }
        }
        struct One(u32);
        impl Drafter for One {
            fn candidates(&mut self, _: &[u32], _: usize) -> Vec<u32> {
                vec![self.0]
            }
        }
        let sb = SpecBatcher::new(TreeShape::default_tree(), 17);
        let none = sb.plan(3, &mut Empty);
        let one = sb.plan(3, &mut One(4));
        let w = world();
        let mut full = Scripted { w: &w, ctx: vec![1], n_ok: 4, queries: 0 };
        let all = sb.plan(3, &mut full);
        for b in [&none, &one, &all] {
            assert_eq!(b.tokens().len(), 8);
            assert_eq!(b.server_view(), all.server_view());
        }
        assert_eq!(none.tokens(), &[3, 17, 17, 17, 17, 17, 17, 17]);
        assert_eq!((0..8).filter(|&i| none.is_real(i)).count(), 1);
        // One candidate per query: rank-1 slots are pads, and only real parents were ever asked.
        assert!((1..=4).all(|i| one.is_real(i)) && (5..8).all(|i| !one.is_real(i)), "spine rows are rank 0, the extra siblings rank 1");
        let mut counted = Scripted { w: &w, ctx: vec![1], n_ok: 0, queries: 0 };
        let b = sb.plan(3, &mut counted);
        assert!(counted.queries <= b.tokens().len());
        // A batch of the root and pads emits just the greedy token at the root, unless that token is the pad token itself.
        let hidden = w.serve(&[1], &none);
        let v = sb.verify(&none, &w.head, &hidden);
        let truth = w.next(&[1, 3]);
        if truth != 17 {
            assert_eq!(v.emitted, vec![truth]);
        }
    }
}
