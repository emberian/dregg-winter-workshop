//! Word-streamed degree-2 product sumcheck `sum_x m(x) w(x)` over a bit-packed table.
//!
//! Variables `0..6` of the table select a bit inside a `u64` word, the others select the word.
//! `m` is the table's bits. `w` is a sum of *entries* `(word, profile, coeff)`, each adding
//! `coeff * P[b]` at bit `b` of `word` for one of a few 64-entry profiles `P` (a row's column
//! weights, a shifted `eq` table, a unit vector). The first six rounds read the packed words and
//! the entries directly through byte lookup tables; after the sixth bind `m` and `w` are
//! materialized at one field element per word and the remaining rounds fold them. No table with
//! a field element per bit is built, so the prover holds `O(words + profiles)` field elements
//! instead of `O(bits)`.
//!
//! Round `k < 6` with challenges `r_0 .. r_{k-1}` bound: write a bit of a word as
//! `b = u + c 2^k + y 2^(k+1)` (`u < 2^k`, `c` the round variable, `y` the free in-word
//! variables). The folded tables at `(c, y)` are `m_k(c, y) = sum_u eq(r, u) m(b)` and
//! `P_k(c, y) = sum_u eq(r, u) P(b)`, linear in `c` (`f(X) = (1 + X) f(0) + X f(1)` at the
//! node `X`). So the round message `g(c) = sum_y m_k(c, y) w_k(c, y)` of one entry is a linear
//! form in the word's bits, with weights `eq(r, u) P_k(c, y)` (`c in {0, 1}`) or
//! `eq(r, u) lambda_c P_k(X, y)` (`lambda_0 = 1 + X`, `lambda_1 = X`), read eight bits at a time.
//!
//! [`WordStreamOracle::new_ct`] computes the same messages in constant time with respect to the
//! table's bits: a word's linear form is a masked sum over its 64 bits instead of byte table
//! lookups, no word or trailing run of `m` is skipped for being zero, and the dense phase runs on
//! the CPU. Only the weights' positions and coefficients (public) decide what is visited.

use dsig_binfield::BinExt;
use dsig_binfield::ext::{dot, dot3_shared_lhs, mul_slice};
use dsig_binfield::poly::{WordBitMap, eq_table, fold};
use dsig_binfield::zk_sumcheck::RoundOracle;
use dsig_field::sumcheck::pair_products;
use dsig_field::{Field, par};

/// Variables that select a bit inside a word.
pub(crate) const WORD_BITS_VARS: usize = 6;

/// The bits of a table of `words` words: `head` from word 0, `tail` from word `tail_at`, zero
/// elsewhere.
#[derive(Clone, Copy)]
pub(crate) struct PackedBits<'a> {
    head: &'a [u64],
    tail_at: usize,
    tail: &'a [u64],
    words: usize,
}

impl<'a> PackedBits<'a> {
    pub(crate) fn new(words: &'a [u64]) -> Self {
        Self { head: words, tail_at: words.len(), tail: &[], words: words.len() }
    }

    pub(crate) fn with_tail(head: &'a [u64], tail_at: usize, tail: &'a [u64], words: usize) -> Self {
        assert!(head.len() <= tail_at && tail_at + tail.len() <= words);
        Self { head, tail_at, tail, words }
    }

    #[inline(always)]
    pub(crate) fn word(&self, i: usize) -> u64 {
        if i < self.head.len() {
            self.head[i]
        } else if i >= self.tail_at && i - self.tail_at < self.tail.len() {
            self.tail[i - self.tail_at]
        } else {
            0
        }
    }

    pub(crate) fn words(&self) -> usize {
        self.words
    }

    /// Words past this index are zero.
    pub(crate) fn nonzero_end(&self) -> usize {
        if self.tail.is_empty() { self.head.len() } else { self.tail_at + self.tail.len() }
    }
}

/// The weight table `w` as entries over 64-entry profiles.
pub(crate) trait WordWeights: Sync {
    fn profiles(&self) -> &[[BinExt; 64]];
    /// Number of independent pieces of the entry list (each a bounded number of entries).
    fn pieces(&self) -> usize;
    /// Call `f(word, profile, coeff)` for every entry of `piece`.
    fn visit(&self, piece: usize, f: impl FnMut(usize, usize, BinExt));
}

/// `sum_b weights[b] * bit_b(word)` for a word (backed by a 2.5 KiB GFNI+VBMI bit-matrix on
/// AVX-512+GFNI CPUs and a sparse-aware 8-byte lookup table elsewhere).
pub(crate) struct ByteLut(WordBitMap);

impl ByteLut {
    pub(crate) fn new(weights: &[BinExt; 64]) -> Self {
        Self(WordBitMap::new(weights))
    }

    #[inline(always)]
    pub(crate) fn eval(&self, word: u64) -> BinExt {
        self.0.eval(word)
    }

    #[inline(always)]
    pub(crate) fn eval8(&self, words: &[u64; 8]) -> [BinExt; 8] {
        self.0.eval8(words)
    }

    #[inline(always)]
    pub(crate) fn eval8_pair(a: &Self, b: &Self, words: &[u64; 8]) -> ([BinExt; 8], [BinExt; 8]) {
        WordBitMap::eval8_pair(&a.0, &b.0, words)
    }

    #[inline(always)]
    pub(crate) fn eval8_triple(
        a: &Self,
        b: &Self,
        c: &Self,
        words: &[u64; 8],
    ) -> ([BinExt; 8], [BinExt; 8], [BinExt; 8]) {
        WordBitMap::eval8_triple(&a.0, &b.0, &c.0, words)
    }
}

/// The three bit-weight vectors of profile `p` in round `k` (module docs): the coefficients of
/// the word's bits in `g(0)`, `g(1)` and `g(X)`.
fn round_weights(p: &[BinExt; 64], eq_pref: &[BinExt], k: usize) -> [[BinExt; 64]; 3] {
    let x = BinExt::domain_node(2);
    let lambda = [BinExt::ONE ^ x, x];
    let half = 1usize << k;
    let mut out = [[BinExt::ZERO; 64]; 3];
    for base in (0..64).step_by(2 * half) {
        let mut pk = [BinExt::ZERO; 2];
        for (c, acc) in pk.iter_mut().enumerate() {
            for u in 0..half {
                *acc ^= eq_pref[u] * p[base + (c << k) + u];
            }
        }
        let pk_x = (lambda[0] * pk[0]) ^ (lambda[1] * pk[1]);
        for c in 0..2 {
            for u in 0..half {
                let b = base + (c << k) + u;
                out[c][b] = eq_pref[u] * pk[c];
                out[2][b] = eq_pref[u] * lambda[c] * pk_x;
            }
        }
    }
    out
}

/// `[g(0), g(1), g(X)]` of `sum m(x) w(x)` over dense tables, trailing all-zero pairs of `m` skipped.
pub(crate) fn dense_round(w: &[BinExt], m: &[BinExt]) -> Vec<BinExt> {
    let zero_tail = m.chunks_exact(2).rev().take_while(|p| p[0] == BinExt::ZERO && p[1] == BinExt::ZERO).count();
    let live = m.len() - 2 * zero_tail;
    dense_round_all(&w[..live], &m[..live])
}

/// [`dense_round`] over every pair, whatever the values.
fn dense_round_all(w: &[BinExt], m: &[BinExt]) -> Vec<BinExt> {
    let [c0, c1, c2] = pair_products(w, m);
    // `sum m(X) w(X) = c0 + X (c0 + c1 + c2) + X^2 c2`.
    vec![c0, c1, c0 + (c0 + c1 + c2).mul_node(2) + c2.mul_node(4)]
}

/// `sum_b bit_b(v) p[b]` with a mask per bit: no branch or memory access depends on `v`.
#[inline]
fn ct_word_dot(p: &[BinExt; 64], v: u64) -> BinExt {
    let mut acc = [0u64; 5];
    for (b, pb) in p.iter().enumerate() {
        let mask = 0u64.wrapping_sub((v >> b) & 1);
        for (a, limb) in acc.iter_mut().zip(&pb.0) {
            *a ^= limb.0 & mask;
        }
    }
    BinExt(acc.map(dsig_binfield::GF2_64))
}

/// Entries per batch when scattering `w` into its per-word table.
const SCATTER_BATCH: usize = 64;

/// Dense `(w, m)` sumcheck state after the 6 in-word variables are bound.
/// On `--features vulkan` builds, tables selected by [`crate::gpu`] (automatically from
/// `AUTO_GPU_MIN_ROWS` words, or any table above the Chimera handoff threshold inside
/// `with_vulkan_device`) stay resident in GPU VRAM across rounds and download only `120 B` per
/// round before handing off the `<= 1,024`-element tail to CPU.
pub(crate) enum DenseOracle {
    Cpu(Vec<BinExt>, Vec<BinExt>),
    /// CPU tables whose rounds read every pair (constant time in `m`).
    CpuCt(Vec<BinExt>, Vec<BinExt>),
    #[cfg(feature = "vulkan")]
    Gpu {
        session: dsig_vulkan::sumcheck::GpuDenseSumcheck<std::rc::Rc<dsig_vulkan::Device>>,
        /// Host tables and bound challenges of an automatically dispatched session, from which
        /// the CPU finishes the sumcheck after a Vulkan error. `None` inside an explicit scope.
        replay: Option<DenseReplay>,
    },
}

#[cfg(feature = "vulkan")]
pub(crate) struct DenseReplay {
    w: Vec<BinExt>,
    m: Vec<BinExt>,
    bound: Vec<BinExt>,
}

#[cfg(feature = "vulkan")]
impl DenseReplay {
    /// The `(w, m)` tables after every challenge bound so far.
    fn into_tables(self) -> (Vec<BinExt>, Vec<BinExt>) {
        let Self { mut w, mut m, bound } = self;
        for r in bound {
            w = fold(&w, r);
            m = fold(&m, r);
        }
        (w, m)
    }
}

impl DenseOracle {
    pub(crate) fn new(w: Vec<BinExt>, m: Vec<BinExt>) -> Self {
        #[cfg(feature = "vulkan")]
        if let Some((session, auto)) = crate::gpu::maybe_start_dense_gpu(&w, &m) {
            let replay = auto.then(|| DenseReplay { w, m, bound: Vec::new() });
            return Self::Gpu { session, replay };
        }
        Self::Cpu(w, m)
    }

    /// Replace a failed GPU session by the CPU state it had reached. Panics inside an explicit
    /// `with_vulkan_device` scope, which has no CPU fallback.
    #[cfg(feature = "vulkan")]
    fn recover_on_cpu(&mut self, what: &str, e: dsig_vulkan::Error) {
        let Self::Gpu { replay, .. } = self else { return };
        let Some(replay) = replay.take() else {
            panic!("Vulkan dense sumcheck {what} failed inside with_vulkan_device scope: {e}")
        };
        let (w, m) = replay.into_tables();
        crate::gpu::record_cpu_fallback();
        *self = Self::Cpu(w, m);
    }

    pub(crate) fn round_evals(&mut self) -> Vec<BinExt> {
        #[cfg(feature = "vulkan")]
        if let Self::Gpu { session, .. } = self {
            match session.round_evals_checked() {
                Ok(evals) => return evals,
                Err(e) => self.recover_on_cpu("round", e),
            }
        }
        match self {
            Self::Cpu(w, m) => dense_round(w, m),
            Self::CpuCt(w, m) => dense_round_all(w, m),
            #[cfg(feature = "vulkan")]
            Self::Gpu { .. } => unreachable!("a failed GPU session is replaced by its CPU state"),
        }
    }

    pub(crate) fn bind(&mut self, r: BinExt) {
        #[cfg(feature = "vulkan")]
        if let Self::Gpu { session, replay } = self {
            match session.bind_checked(r) {
                Ok(()) => {
                    if let Some(replay) = replay {
                        replay.bound.push(r);
                    }
                    return;
                }
                Err(e) => self.recover_on_cpu("bind", e),
            }
        }
        match self {
            Self::Cpu(w, m) | Self::CpuCt(w, m) => {
                *w = fold(w, r);
                *m = fold(m, r);
            }
            #[cfg(feature = "vulkan")]
            Self::Gpu { .. } => unreachable!("a failed GPU session is replaced by its CPU state"),
        }
    }

    pub(crate) fn final_m(&self) -> Option<BinExt> {
        match self {
            Self::Cpu(_, m) | Self::CpuCt(_, m) if m.len() == 1 => Some(m[0]),
            #[cfg(feature = "vulkan")]
            Self::Gpu { session, .. } => session.final_m(),
            _ => None,
        }
    }
}

#[cfg(feature = "vulkan")]
impl Drop for DenseOracle {
    fn drop(&mut self) {
        if let Self::Gpu { session, .. } = self {
            crate::gpu::record_dense_session_stats(session.stats());
        }
    }
}

/// The word-streamed product sumcheck oracle (module docs).
pub(crate) struct WordStreamOracle<'a, W: WordWeights> {
    bits: PackedBits<'a>,
    weights: W,
    rho: Vec<BinExt>,
    /// `(w, m)` at one entry per word, once six variables are bound.
    dense: Option<DenseOracle>,
    /// Constant time in the table's bits (module docs).
    ct: bool,
}

impl<'a, W: WordWeights> WordStreamOracle<'a, W> {
    pub(crate) fn new(bits: PackedBits<'a>, weights: W) -> Self {
        assert!(bits.words() >= 2 && bits.words().is_power_of_two());
        Self { bits, weights, rho: Vec::with_capacity(WORD_BITS_VARS), dense: None, ct: false }
    }

    /// The same oracle, constant time in the table's bits (module docs).
    #[cfg(test)]
    pub(crate) fn new_ct(bits: PackedBits<'a>, weights: W) -> Self {
        Self { ct: true, ..Self::new(bits, weights) }
    }

    /// `m~` at the bound point, after every variable is bound.
    pub(crate) fn final_m(&self) -> BinExt {
        self.dense.as_ref().and_then(DenseOracle::final_m).expect("every variable is bound")
    }

    /// [`Self::streamed_round`] in constant time: every visited word goes through the masked sum.
    fn streamed_round_ct(&self) -> Vec<BinExt> {
        let k = self.rho.len();
        let eq_pref = eq_table(&self.rho);
        let weights = &self.weights;
        let rw: Vec<[[BinExt; 64]; 3]> =
            par::map_range(weights.profiles().len(), 1, |pid| round_weights(&weights.profiles()[pid], &eq_pref, k));
        let bits = self.bits;
        let [s0, s1, s2] = par::fold_range(
            weights.pieces(),
            1,
            || [BinExt::ZERO; 3],
            |mut acc, piece| {
                weights.visit(piece, |word, pid, coeff| {
                    if coeff == BinExt::ZERO {
                        return;
                    }
                    let v = bits.word(word);
                    for (a, p) in acc.iter_mut().zip(&rw[pid]) {
                        *a ^= coeff * ct_word_dot(p, v);
                    }
                });
                acc
            },
            |a, b| [a[0] ^ b[0], a[1] ^ b[1], a[2] ^ b[2]],
        );
        vec![s0, s1, s2]
    }

    fn streamed_round(&self) -> Vec<BinExt> {
        const DOT_BATCH: usize = 64;
        let k = self.rho.len();
        let eq_pref = eq_table(&self.rho);
        let weights = &self.weights;
        let luts: Vec<[ByteLut; 3]> = par::map_range(weights.profiles().len(), 1, |pid| {
            let [w0, w1, w2] = round_weights(&weights.profiles()[pid], &eq_pref, k);
            [ByteLut::new(&w0), ByteLut::new(&w1), ByteLut::new(&w2)]
        });
        let bits = self.bits;
        let [s0, s1, s2] = par::fold_range(
            weights.pieces(),
            1,
            || [BinExt::ZERO; 3],
            |mut acc, piece| {
                let mut c_buf = [BinExt::ZERO; DOT_BATCH];
                let mut v0_buf = [BinExt::ZERO; DOT_BATCH];
                let mut v1_buf = [BinExt::ZERO; DOT_BATCH];
                let mut v2_buf = [BinExt::ZERO; DOT_BATCH];
                let mut len = 0usize;

                let mut run_pid = 0usize;
                let mut run_w = [0u64; 8];
                let mut run_c = [BinExt::ZERO; 8];
                let mut run_len = 0usize;

                let flush_dot = |len: &mut usize,
                                 c_buf: &[BinExt; DOT_BATCH],
                                 v0_buf: &[BinExt; DOT_BATCH],
                                 v1_buf: &[BinExt; DOT_BATCH],
                                 v2_buf: &[BinExt; DOT_BATCH],
                                 acc: &mut [BinExt; 3]| {
                    let n = *len;
                    if n != 0 {
                        let [p0, p1, p2] = dot3_shared_lhs(&c_buf[..n], &v0_buf[..n], &v1_buf[..n], &v2_buf[..n]);
                        acc[0] ^= p0;
                        acc[1] ^= p1;
                        acc[2] ^= p2;
                        *len = 0;
                    }
                };

                let flush_run = |run_pid: usize,
                                 run_w: &mut [u64; 8],
                                 run_c: &[BinExt; 8],
                                 run_len: &mut usize,
                                 len: &mut usize,
                                 c_buf: &mut [BinExt; DOT_BATCH],
                                 v0_buf: &mut [BinExt; DOT_BATCH],
                                 v1_buf: &mut [BinExt; DOT_BATCH],
                                 v2_buf: &mut [BinExt; DOT_BATCH],
                                 acc: &mut [BinExt; 3]| {
                    let m = *run_len;
                    if m == 0 {
                        return;
                    }
                    if *len + m > DOT_BATCH {
                        flush_dot(len, c_buf, v0_buf, v1_buf, v2_buf, acc);
                    }
                    let l = &luts[run_pid];
                    let off = *len;
                    if m == 1 {
                        let w = run_w[0];
                        c_buf[off] = run_c[0];
                        v0_buf[off] = l[0].eval(w);
                        v1_buf[off] = l[1].eval(w);
                        v2_buf[off] = l[2].eval(w);
                    } else {
                        for slot in &mut run_w[m..8] {
                            *slot = 0;
                        }
                        let (o0, o1, o2) = ByteLut::eval8_triple(&l[0], &l[1], &l[2], run_w);
                        c_buf[off..off + m].copy_from_slice(&run_c[..m]);
                        v0_buf[off..off + m].copy_from_slice(&o0[..m]);
                        v1_buf[off..off + m].copy_from_slice(&o1[..m]);
                        v2_buf[off..off + m].copy_from_slice(&o2[..m]);
                    }
                    *len = off + m;
                    *run_len = 0;
                };

                weights.visit(piece, |word, pid, coeff| {
                    let v = bits.word(word);
                    if v == 0 || coeff == BinExt::ZERO {
                        return;
                    }
                    if run_len > 0 && (pid != run_pid || run_len == 8) {
                        flush_run(
                            run_pid,
                            &mut run_w,
                            &run_c,
                            &mut run_len,
                            &mut len,
                            &mut c_buf,
                            &mut v0_buf,
                            &mut v1_buf,
                            &mut v2_buf,
                            &mut acc,
                        );
                    }
                    run_pid = pid;
                    run_w[run_len] = v;
                    run_c[run_len] = coeff;
                    run_len += 1;
                });
                flush_run(
                    run_pid,
                    &mut run_w,
                    &run_c,
                    &mut run_len,
                    &mut len,
                    &mut c_buf,
                    &mut v0_buf,
                    &mut v1_buf,
                    &mut v2_buf,
                    &mut acc,
                );
                flush_dot(&mut len, &c_buf, &v0_buf, &v1_buf, &v2_buf, &mut acc);
                acc
            },
            |a, b| [a[0] ^ b[0], a[1] ^ b[1], a[2] ^ b[2]],
        );
        vec![s0, s1, s2]
    }

    fn materialize(&mut self) {
        let eq6 = eq_table(&self.rho);
        let eq6: &[BinExt; 64] = eq6.as_slice().try_into().expect("six bound variables");
        let lut = ByteLut::new(eq6);
        let bits = self.bits;
        let words = bits.words();
        let nonzero = bits.nonzero_end().min(words);
        let mut m = vec![BinExt::ZERO; words];
        let ct = self.ct;
        par::for_each_chunk_mut(&mut m[..nonzero], 1 << 12, |off, part| {
            if ct {
                for (i, x) in part.iter_mut().enumerate() {
                    *x = ct_word_dot(eq6, bits.word(off + i));
                }
                return;
            }
            let mut i = 0usize;
            while i + 8 <= part.len() {
                let w8: [u64; 8] = core::array::from_fn(|k| bits.word(off + i + k));
                if (w8[0] | w8[1] | w8[2] | w8[3] | w8[4] | w8[5] | w8[6] | w8[7]) != 0 {
                    part[i..i + 8].copy_from_slice(&lut.eval8(&w8));
                }
                i += 8;
            }
            while i < part.len() {
                let v = bits.word(off + i);
                if v != 0 {
                    part[i] = lut.eval(v);
                }
                i += 1;
            }
        });
        let weights = &self.weights;
        let pi: Vec<BinExt> = weights.profiles().iter().map(|p| dot(p, eq6)).collect();
        let mut w = vec![BinExt::ZERO; words];
        let pieces = weights.pieces();
        let batch = SCATTER_BATCH.max(par::threads());
        for start in (0..pieces).step_by(batch) {
            let end = (start + batch).min(pieces);
            let parts: Vec<Vec<(usize, BinExt)>> = par::map_range(end - start, 1, |j| {
                const MUL_BATCH: usize = 64;
                let mut out = Vec::new();
                let mut w_buf = [0usize; MUL_BATCH];
                let mut c_buf = [BinExt::ZERO; MUL_BATCH];
                let mut p_buf = [BinExt::ZERO; MUL_BATCH];
                let mut prod_buf = [BinExt::ZERO; MUL_BATCH];
                let mut n = 0usize;
                weights.visit(start + j, |word, pid, coeff| {
                    w_buf[n] = word;
                    c_buf[n] = coeff;
                    p_buf[n] = pi[pid];
                    n += 1;
                    if n == MUL_BATCH {
                        mul_slice(&c_buf, &p_buf, &mut prod_buf);
                        for k in 0..MUL_BATCH {
                            out.push((w_buf[k], prod_buf[k]));
                        }
                        n = 0;
                    }
                });
                if n > 0 {
                    mul_slice(&c_buf[..n], &p_buf[..n], &mut prod_buf[..n]);
                    for k in 0..n {
                        out.push((w_buf[k], prod_buf[k]));
                    }
                }
                out
            });
            for part in parts {
                for (word, v) in part {
                    w[word] ^= v;
                }
            }
        }
        self.dense = Some(if self.ct { DenseOracle::CpuCt(w, m) } else { DenseOracle::new(w, m) });
    }
}

impl<W: WordWeights> RoundOracle for WordStreamOracle<'_, W> {
    fn round_evals(&mut self, degree: usize) -> Vec<BinExt> {
        assert_eq!(degree, 2);
        match &mut self.dense {
            Some(d) => d.round_evals(),
            None if self.ct => self.streamed_round_ct(),
            None => self.streamed_round(),
        }
    }

    fn bind(&mut self, r: BinExt) {
        if let Some(d) = &mut self.dense {
            d.bind(r);
            return;
        }
        self.rho.push(r);
        if self.rho.len() == WORD_BITS_VARS {
            self.materialize();
        }
    }
}

/// Split `0..n` into pieces of at most `size`: piece `i` is `i * size .. min((i + 1) * size, n)`.
#[inline]
pub(crate) fn piece_range(i: usize, size: usize, n: usize) -> core::ops::Range<usize> {
    i * size..((i + 1) * size).min(n)
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_field::rng::XofRng;

    /// Weights given as an explicit entry list.
    struct Listed {
        profiles: Vec<[BinExt; 64]>,
        entries: Vec<(usize, usize, BinExt)>,
    }

    impl WordWeights for Listed {
        fn profiles(&self) -> &[[BinExt; 64]] {
            &self.profiles
        }
        fn pieces(&self) -> usize {
            self.entries.len().div_ceil(7)
        }
        fn visit(&self, piece: usize, mut f: impl FnMut(usize, usize, BinExt)) {
            for &(w, p, c) in &self.entries[piece_range(piece, 7, self.entries.len())] {
                f(w, p, c);
            }
        }
    }

    fn ext(rng: &mut XofRng) -> BinExt {
        BinExt(core::array::from_fn(|_| dsig_binfield::GF2_64(rng.next_u64())))
    }

    /// The streamed oracle sends exactly the messages of the dense bit-table oracle.
    #[test]
    fn streamed_rounds_equal_dense_rounds() {
        let mut rng = XofRng::from_seed([0x5b; 32]);
        for (words, tail) in [(8usize, false), (32, true), (2, false)] {
            let head: Vec<u64> = (0..words / 2).map(|_| rng.next_u64() & rng.next_u64()).collect();
            let tail_words: Vec<u64> = (0..words / 4).map(|_| rng.next_u64()).collect();
            let bits = if tail {
                PackedBits::with_tail(&head, words / 2, &tail_words, words)
            } else {
                PackedBits::with_tail(&head, words / 2, &[], words)
            };
            let profiles: Vec<[BinExt; 64]> =
                (0..5).map(|p| core::array::from_fn(|b| if (b + p) % 3 == 0 { BinExt::ZERO } else { ext(&mut rng) })).collect();
            let entries: Vec<(usize, usize, BinExt)> =
                (0..40).map(|i| ((i * 7 + 3) % words, i % 5, if i % 9 == 0 { BinExt::ZERO } else { ext(&mut rng) })).collect();
            let vars = words.trailing_zeros() as usize + 6;
            let mut m: Vec<BinExt> = (0..words << 6).map(|i| BinExt::from_bit((bits.word(i >> 6) >> (i & 63)) & 1 == 1)).collect();
            let mut w = vec![BinExt::ZERO; words << 6];
            for &(wd, p, c) in &entries {
                for b in 0..64 {
                    w[(wd << 6) | b] ^= c * profiles[p][b];
                }
            }
            let listed = Listed { profiles: profiles.clone(), entries: entries.clone() };
            let mut oracle = WordStreamOracle::new(bits, Listed { profiles, entries });
            let mut oracle_ct = WordStreamOracle::new_ct(bits, listed);
            for _ in 0..vars {
                let want = dense_round(&w, &m);
                assert_eq!(oracle.round_evals(2), want);
                assert_eq!(oracle_ct.round_evals(2), want);
                let r = ext(&mut rng);
                oracle.bind(r);
                oracle_ct.bind(r);
                w = fold(&w, r);
                m = fold(&m, r);
            }
            assert_eq!(oracle.final_m(), m[0]);
            assert_eq!(oracle_ct.final_m(), m[0]);
        }
    }
}
