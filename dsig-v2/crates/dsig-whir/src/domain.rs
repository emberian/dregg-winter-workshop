//! Reed–Solomon encoding and the multilinear/univariate dictionary WHIR runs on.
//!
//! A multilinear polynomial in `m` variables with monomial coefficients `c` (little-endian: bit
//! `i` of the index is variable `i`) is the univariate `c(x) = sum_i c_i x^i`, and
//! `c(x) = mle(x, x^2, x^4, ..., x^(2^(m-1)))`. Domains are the subgroups `L = <w>` of `F_p^*`
//! with `w = Fp::two_adic_generator(log |L|)`; [`encode`] returns a codeword in bit-reversed
//! order (`code[bit_reverse(i)] = c(w^i)`), which makes every fiber a contiguous block. The fiber (leaf) `j` of a fold by `2^k` is
//! `{w^j zeta^s : s < 2^k}`, `zeta = w^(|L| / 2^k)`, all mapping to `y_j = w^(j 2^k)`.

use core::ops::{Add, Mul, Sub};

use dsig_field::{Ext5, Fp, par};

/// Run `f(offset, part)` in parallel over parts of `data` whose lengths are multiples of
/// `block` (and at least `min_len` long unless `data` is shorter), using the shared persistent
/// thread pool.
pub fn for_each_block_mut<T: Send>(data: &mut [T], block: usize, min_len: usize, f: impl Fn(usize, &mut [T]) + Sync) {
    let blocks = data.len() / block;
    let per = blocks.div_ceil(par::threads()).max(min_len.div_ceil(block)).max(1);
    if per >= blocks {
        f(0, data);
        return;
    }
    let chunks = blocks.div_ceil(per);
    let ptr = data.as_mut_ptr() as usize;
    let total_len = data.len();
    par::for_each_worker(chunks, |k| {
        let start = k * per * block;
        let len = (per * block).min(total_len - start);
        // SAFETY: chunks `[start, start + len)` are pairwise disjoint sub-slices of `data`
        // spanning `0..total_len`, and `T: Send`.
        let part = unsafe { core::slice::from_raw_parts_mut((ptr as *mut T).add(start), len) };
        f(start, part);
    });
}

/// Hypercube evaluations to monomial coefficients (in place, base field).
pub fn mobius(v: &mut [Fp]) {
    let n = v.len();
    let mut bit = 1;
    while bit < n {
        for_each_block_mut(v, 2 * bit, 1 << 14, |_, chunk| {
            for block in chunk.chunks_exact_mut(2 * bit) {
                let (lo, hi) = block.split_at_mut(bit);
                for (h, l) in hi.iter_mut().zip(lo.iter()) {
                    *h -= *l;
                }
            }
        });
        bit <<= 1;
    }
}

/// Monomial coefficients to hypercube evaluations (in place, extension field).
pub fn zeta(v: &mut [Ext5]) {
    let n = v.len();
    let mut bit = 1;
    while bit < n {
        for_each_block_mut(v, 2 * bit, 1 << 12, |_, chunk| {
            for block in chunk.chunks_exact_mut(2 * bit) {
                let (lo, hi) = block.split_at_mut(bit);
                for (h, l) in hi.iter_mut().zip(lo.iter()) {
                    *h += *l;
                }
            }
        });
        bit <<= 1;
    }
}

/// `prod_{i in bits(h)} point_i` for `h < len` (the monomial weights of `point`).
pub fn mono_table(point: &[Ext5], len: usize) -> Vec<Ext5> {
    let mut table = Vec::with_capacity(len.max(1));
    table.push(Ext5::ONE);
    for p in point {
        if table.len() >= len {
            break;
        }
        let cur = table.len();
        for j in 0..cur.min(len - cur) {
            let v = if *p == Ext5::ZERO || table[j] == Ext5::ZERO { Ext5::ZERO } else { table[j] * *p };
            table.push(v);
        }
    }
    table.truncate(len);
    table
}

/// The nonzero entries `(h, prod_{i in bits(h)} point_i)` of [`mono_table`], `h < len`, in
/// increasing `h`. A coordinate equal to zero adds none and a coordinate equal to one copies the
/// weights, so a point whose high coordinates are Boolean (a column or block index) has
/// `2^(dense coordinates + ones)` entries instead of `len`.
pub fn mono_entries(point: &[Ext5], len: usize) -> Vec<(usize, Ext5)> {
    if len == 0 {
        return Vec::new();
    }
    let mut entries = vec![(0usize, Ext5::ONE)];
    for (i, p) in point.iter().enumerate() {
        let bit = 1usize << i;
        if bit >= len {
            break;
        }
        if *p == Ext5::ZERO {
            continue;
        }
        for j in 0..entries.len() {
            let (h, w) = entries[j];
            if h | bit < len {
                entries.push((h | bit, if *p == Ext5::ONE { w } else { w * *p }));
            }
        }
    }
    entries.retain(|&(_, w)| w != Ext5::ZERO);
    entries
}

/// `(y, y^2, y^4, ...)` of length `len`.
pub fn pow_point(y: Ext5, len: usize) -> Vec<Ext5> {
    core::iter::successors(Some(y), |v| Some(v.square())).take(len).collect()
}

/// `(y, y^2, ..., y^(2^(len-1)))` over the base field.
pub fn pow_point_base(y: Fp, len: usize) -> Vec<Fp> {
    core::iter::successors(Some(y), |v| Some(*v * *v)).take(len).collect()
}

/// The multilinear polynomial with monomial coefficients `coeffs` (zero beyond) at `point`.
pub fn mle_eval_coeffs(coeffs: &[Ext5], point: &[Ext5]) -> Ext5 {
    if coeffs.len() <= 1 || point.is_empty() {
        return coeffs.first().copied().unwrap_or(Ext5::ZERO);
    }
    // The first fold reads the caller's slice. The remaining folds can overwrite
    // consumed pairs, carrying an unpaired low coefficient to the next round.
    let mut cur = crate::sumcheck::fold_coeffs(coeffs, point[0]);
    for &r in &point[1..] {
        let n = cur.len();
        if n == 1 {
            break;
        }
        for j in 0..n / 2 {
            cur[j] = cur[2 * j] + r * cur[2 * j + 1];
        }
        if n % 2 != 0 {
            cur[n / 2] = cur[n - 1];
        }
        cur.truncate(n.div_ceil(2));
    }
    cur[0]
}

/// The low `bits` bits of `i`, reversed.
pub fn bit_reverse(i: usize, bits: usize) -> usize {
    if bits == 0 { 0 } else { i.reverse_bits() >> (usize::BITS as usize - bits) }
}

/// Values an NTT can run on: `Fp`, and `Ext5` with base-field twiddles.
pub trait NttValue: Copy + Default + Send + Sync + Add<Output = Self> + Sub<Output = Self> + Mul<Fp, Output = Self> {}
impl<T: Copy + Default + Send + Sync + Add<Output = T> + Sub<Output = T> + Mul<Fp, Output = T>> NttValue for T {}

/// Parallel Gentleman–Sande NTT on the subgroup of `values.len()` points: natural-order
/// coefficients in, `values[i] = c(w^bit_reverse(i))` out (no permutation pass).
pub fn ntt_dif<T: NttValue>(values: &mut [T]) {
    ntt_dif_with(values, true);
}

fn ntt_dif_with<T: NttValue>(values: &mut [T], parallel: bool) {
    // The shared field cache ends at stage 28. Above it a single table
    // would cost another 2 GiB or more. Generate those powers per slice.
    dif_with_cache_limit(values, parallel, 28);
}

fn dif_with_cache_limit<T: NttValue>(values: &mut [T], parallel: bool, cache_limit: usize) {
    let n = values.len();
    assert!(n.is_power_of_two());
    let mut len = n;
    let mut log_len = n.trailing_zeros() as usize;
    while log_len > cache_limit {
        let step = Fp::two_adic_generator(log_len);
        let stage = |off: usize, lo: &mut [T], hi: &mut [T]| {
            let mut w = step.pow(off as u64);
            for (a, b) in lo.iter_mut().zip(hi) {
                let (x, y) = (*a, *b);
                *a = x + y;
                *b = (x - y) * w;
                w *= step;
            }
        };
        if parallel {
            par::for_each_block_pair_mut(values, len, 1 << 13, stage);
        } else {
            for chunk in values.chunks_exact_mut(len) {
                let (lo, hi) = chunk.split_at_mut(len / 2);
                stage(0, lo, hi);
            }
        }
        len /= 2;
        log_len -= 1;
    }
    while len >= 2 {
        let twiddles = dsig_field::fp::ntt_twiddles(log_len);
        if !parallel || n < (1 << 14) {
            dif_blocks(values, len, twiddles);
        } else if n / len >= par::threads() {
            for_each_block_mut(values, len, 1 << 13, |_, part| {
                dif_blocks(part, len, twiddles);
            });
        } else {
            // Jointly parallelize across `(block, butterfly)` on the shared persistent thread pool
            // with cached twiddles (zero per-stage allocation or thread spawn).
            par::for_each_block_pair_mut(values, len, 1 << 13, |off, lo, hi| {
                let tw = &twiddles[off..off + lo.len()];
                for ((a, b), &w) in lo.iter_mut().zip(hi.iter_mut()).zip(tw) {
                    let (x, y) = (*a, *b);
                    *a = x + y;
                    *b = (x - y) * w;
                }
            });
        }
        len /= 2;
        log_len -= 1;
    }
}

#[inline]
fn dif_blocks<T: NttValue>(values: &mut [T], len: usize, twiddles: &[Fp]) {
    let half = len / 2;
    for chunk in values.chunks_exact_mut(len) {
        let (lo, hi) = chunk.split_at_mut(half);
        for ((a, b), &w) in lo.iter_mut().zip(hi.iter_mut()).zip(twiddles) {
            let (x, y) = (*a, *b);
            *a = x + y;
            *b = (x - y) * w;
        }
    }
}

/// The codeword of `coeffs` on the subgroup of `2^log_domain` points, in bit-reversed order:
/// `code[bit_reverse(i, log_domain)] = c(w^i)`.
///
/// When `coeffs` fits in `2^(log_domain - s)` entries, the first `s` DIF levels only spread
/// it: block `b` of size `2^(log_domain - s)` becomes `(c_j w^(j bit_reverse(b, s)))_j`, and each
/// block is finished by its own NTT (in parallel across blocks when there are enough).
pub fn encode<T: NttValue>(coeffs: &[T], log_domain: usize) -> Vec<T> {
    let n = 1usize << log_domain;
    let (block, s) = encode_blocks(coeffs.len(), log_domain);
    let mut v = vec![T::default(); n];
    if 1 << s >= par::threads() {
        for_each_block_mut(&mut v, block, block, |off, part| {
            for (k, blk) in part.chunks_mut(block).enumerate() {
                fill_block(coeffs, log_domain, s, off / block + k, blk, false);
            }
        });
    } else {
        for (b, blk) in v.chunks_mut(block).enumerate() {
            fill_block(coeffs, log_domain, s, b, blk, true);
        }
    }
    v
}

/// `(block, s)`: [`encode`] computes its output as `2^s` independent blocks of `block` cells,
/// block `b` being cells `[b block, (b + 1) block)`.
pub fn encode_blocks(len: usize, log_domain: usize) -> (usize, usize) {
    let fit = len.max(1).next_power_of_two().trailing_zeros() as usize;
    let s = log_domain - fit.min(log_domain);
    ((1usize << log_domain) >> s, s)
}

/// Block `b` of [`encode`]`(coeffs, log_domain)`, computed alone; `parallel` splits its NTT across
/// threads.
pub fn encode_block<T: NttValue>(coeffs: &[T], log_domain: usize, b: usize, parallel: bool) -> Vec<T> {
    let (block, s) = encode_blocks(coeffs.len(), log_domain);
    assert!(b < 1 << s);
    let mut blk = vec![T::default(); block];
    fill_block(coeffs, log_domain, s, b, &mut blk, parallel);
    blk
}

fn fill_block<T: NttValue>(coeffs: &[T], log_domain: usize, s: usize, b: usize, blk: &mut [T], parallel: bool) {
    let shift = Fp::two_adic_generator(log_domain).pow(bit_reverse(b, s) as u64);
    let mut g = Fp::ONE;
    for (o, c) in blk.iter_mut().zip(coeffs) {
        *o = *c * g;
        g *= shift;
    }
    ntt_dif_with(blk, parallel);
}

/// Leaves of a bit-reversed codeword: leaf `j` lists `c(w^j zeta^s)` for `s < 2^k`. In
/// bit-reversed order, leaf `j` is the block at `bit_reverse(j) 2^k`, permuted within.
pub fn to_fibers<T: Copy + Default + Send + Sync>(code_br: &[T], k: usize) -> Vec<T> {
    let log_domain = code_br.len().trailing_zeros() as usize;
    let width = 1 << k;
    let mut out = vec![T::default(); code_br.len()];
    for_each_block_mut(&mut out, width, width * 256, |off, chunk| {
        for (local, leaf) in chunk.chunks_exact_mut(width).enumerate() {
            let block = bit_reverse(off / width + local, log_domain - k) << k;
            for (s, o) in leaf.iter_mut().enumerate() {
                *o = code_br[block | bit_reverse(s, k)];
            }
        }
    });
    out
}

/// Put each bit-reversed chunk in fiber order without permuting chunks.
pub(crate) fn order_fiber_values<T>(chunk: &mut [T], k: usize) {
    let width = 1 << k;
    debug_assert_eq!(chunk.len() % width, 0);
    for leaf in chunk.chunks_exact_mut(width) {
        for s in 0..width {
            let r = bit_reverse(s, k);
            if s < r {
                leaf.swap(s, r);
            }
        }
    }
}

/// [`to_fibers`] in place: `out[j 2^k + s] = code_br[bitrev(j) 2^k + bitrev(s)]` is a bit
/// reversal inside every block of `2^k` and a bit reversal of the block index, two involutions,
/// so the codeword is permuted by swaps and no second codeword is allocated.
pub fn into_fibers<T: Copy + Send + Sync>(mut code_br: Vec<T>, k: usize) -> Vec<T> {
    let log_domain = code_br.len().trailing_zeros() as usize;
    assert!(code_br.len().is_power_of_two() && k <= log_domain, "a codeword of 2^log_domain cells in fibers of 2^k, k <= log_domain");
    let width = 1 << k;
    for_each_block_mut(&mut code_br, width, width * 256, |_, chunk| {
        order_fiber_values(chunk, k);
    });
    for j in 0..code_br.len() / width {
        let r = bit_reverse(j, log_domain - k);
        if j < r {
            let (lo, hi) = code_br.split_at_mut(r * width);
            lo[j * width..(j + 1) * width].swap_with_slice(&mut hi[..width]);
        }
    }
    code_br
}

/// The fiber generator data of leaf `j`: `(x_0 = w^j, zeta)` on `2^log_domain` points.
pub fn fiber_base(log_domain: usize, k: usize, j: usize) -> (Fp, Fp) {
    let w = Fp::two_adic_generator(log_domain);
    (w.pow(j as u64), w.pow(1 << (log_domain - k)))
}

/// `y_j = w^(j 2^k)`, the point leaf `j` folds to.
pub fn fiber_point(log_domain: usize, k: usize, j: usize) -> Fp {
    Fp::two_adic_generator(log_domain - k).pow(j as u64)
}

/// Fold the values of one fiber (`values[s] = f(x_0 zeta^s)`) by `r` (variable 0 first):
/// `f'(x^2) = (f(x) + f(-x)) / 2 + r (f(x) - f(-x)) / (2x)`. Returns `Fold(f, r)(x_0^(2^k))`.
/// Uses an in-place stack buffer for standard fold widths (`<= 128`) with zero heap allocation.
pub fn fold_fiber(values: &[Ext5], x0: Fp, zeta: Fp, r: &[Ext5]) -> Ext5 {
    let n = values.len();
    assert_eq!(n, 1 << r.len());
    const INV_TWO: Fp = Fp::TWO.inverse();
    let (mut x0_inv, mut zeta_inv) = (x0.inverse(), zeta.inverse());
    let mut fold_buf = |buf: &mut [Ext5]| {
        let mut len = n;
        for ri in r {
            let half = len / 2;
            let mut scale = x0_inv * INV_TWO;
            for s in 0..half {
                let (a, b) = (buf[s], buf[s + half]);
                buf[s] = (a + b) * INV_TWO + *ri * ((a - b) * scale);
                scale *= zeta_inv;
            }
            len = half;
            x0_inv = x0_inv * x0_inv;
            zeta_inv = zeta_inv * zeta_inv;
        }
        buf[0]
    };
    if n <= 128 {
        let mut stack = [Ext5::ZERO; 128];
        stack[..n].copy_from_slice(values);
        fold_buf(&mut stack[..n])
    } else {
        let mut heap = values.to_vec();
        fold_buf(&mut heap)
    }
}

/// Compute the linear weights `out[0..2^k]` such that
/// `fold_fiber(values, x0, zeta, r) == sum_s out[s] * values[s]`.
///
/// By induction over the halving steps, `sum_s out[s] == Ext5::ONE` identically for all `(x0, zeta, r)`,
/// so at least one weight is always nonzero.
pub fn fold_fiber_weights_into(x0: Fp, zeta: Fp, r: &[Ext5], out: &mut [Ext5]) {
    let k = r.len();
    let n = 1usize << k;
    assert_eq!(out.len(), n);
    const INV_TWO: Fp = Fp::TWO.inverse();
    let mut x0_inv = [Fp::ZERO; 16];
    let mut zeta_inv = [Fp::ZERO; 16];
    assert!(k <= 16);
    if k > 0 {
        x0_inv[0] = x0.inverse();
        zeta_inv[0] = zeta.inverse();
        for i in 1..k {
            x0_inv[i] = x0_inv[i - 1] * x0_inv[i - 1];
            zeta_inv[i] = zeta_inv[i - 1] * zeta_inv[i - 1];
        }
    }
    out[0] = Ext5::ONE;
    for i in (0..k).rev() {
        let half = 1usize << (k - 1 - i);
        let mut scale = x0_inv[i] * INV_TWO;
        let ri = r[i];
        let zi = zeta_inv[i];
        let inv_two = Ext5::from_base(INV_TWO);
        for s in 0..half {
            let t = ri * scale;
            let w_lo = inv_two + t;
            let w_hi = inv_two - t;
            let cur = out[s];
            out[s] = cur * w_lo;
            out[s + half] = cur * w_hi;
            scale *= zi;
        }
    }
}

/// Canonical nonzero pivot index of a fiber's folding weights (the largest `p` with `weights[p] != 0`).
#[inline]
pub fn fold_fiber_pivot(weights: &[Ext5]) -> usize {
    weights
        .iter()
        .rposition(|&w| w != Ext5::ZERO)
        .expect("fold_fiber weights sum to 1 so at least one weight is nonzero")
}

/// Strip the canonical pivot entry `values[p]` from a leaf whose folded value `y` is known to the
/// verifier (leaf syndrome compression: saves 1 `Ext5` = 40 B per opened leaf).
pub fn compress_folded_leaf(values: &[Ext5], x0: Fp, zeta: Fp, r: &[Ext5], out: &mut Vec<Ext5>) {
    let n = values.len();
    debug_assert_eq!(n, 1 << r.len());
    let mut w_stack = [Ext5::ZERO; 256];
    let mut w_heap;
    let weights: &mut [Ext5] = if n <= 256 {
        &mut w_stack[..n]
    } else {
        w_heap = vec![Ext5::ZERO; n];
        &mut w_heap[..]
    };
    fold_fiber_weights_into(x0, zeta, r, weights);
    let pivot = fold_fiber_pivot(weights);
    out.extend_from_slice(&values[..pivot]);
    out.extend_from_slice(&values[pivot + 1..]);
}

/// Recover the full `2^k`-element leaf from the `2^k - 1` transmitted entries and the expected
/// folded value `expected_y = Fold(leaf, r)`, so the verifier can hash the full leaf into the
/// Merkle tree.
pub fn recover_folded_leaf(reduced: &[Ext5], expected_y: Ext5, x0: Fp, zeta: Fp, r: &[Ext5]) -> Vec<Ext5> {
    let n = 1usize << r.len();
    debug_assert_eq!(reduced.len() + 1, n);
    let mut w_stack = [Ext5::ZERO; 256];
    let mut w_heap;
    let weights: &mut [Ext5] = if n <= 256 {
        &mut w_stack[..n]
    } else {
        w_heap = vec![Ext5::ZERO; n];
        &mut w_heap[..]
    };
    fold_fiber_weights_into(x0, zeta, r, weights);
    let pivot = fold_fiber_pivot(weights);
    let mut partial = Ext5::ZERO;
    for s in 0..pivot {
        partial += weights[s] * reduced[s];
    }
    for s in (pivot + 1)..n {
        partial += weights[s] * reduced[s - 1];
    }
    let missing = (expected_y - partial) * weights[pivot].inverse();
    let mut full = Vec::with_capacity(n);
    full.extend_from_slice(&reduced[..pivot]);
    full.push(missing);
    full.extend_from_slice(&reduced[pivot..]);
    full
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_field::poly::{eq_table, horner, mle_eval_base};
    use dsig_field::rng::SplitMix64;

    #[test]
    fn uncached_stages_match_cached_ntt() {
        let mut rng = SplitMix64::new(17);
        let input: Vec<_> = (0..1 << 16).map(|_| rng.fp()).collect();
        let mut expected = input.clone();
        ntt_dif(&mut expected);
        for parallel in [true, false] {
            let mut got = input.clone();
            dif_with_cache_limit(&mut got, parallel, 12);
            assert_eq!(got, expected);
        }
    }

    #[test]
    fn dictionary_and_folding_agree() {
        let mut rng = SplitMix64::new(7);
        let evals: Vec<Fp> = (0..64).map(|_| rng.fp()).collect();
        let mut coeffs = evals.clone();
        mobius(&mut coeffs);
        let lifted: Vec<Ext5> = coeffs.iter().map(|c| Ext5::from_base(*c)).collect();
        let mut back = lifted.clone();
        zeta(&mut back);
        assert_eq!(back, evals.iter().map(|e| Ext5::from_base(*e)).collect::<Vec<_>>());
        let w = rng.ext5();
        assert_eq!(horner(&lifted, w), mle_eval_base(&evals, &pow_point(w, 6)));
        let z: Vec<Ext5> = (0..6).map(|_| rng.ext5()).collect();
        assert_eq!(mle_eval_coeffs(&lifted, &z), mle_eval_base(&evals, &z));
        let m = mono_table(&z, 64);
        let eq = eq_table(&z);
        let via_mono: Ext5 = lifted.iter().zip(&m).map(|(c, t)| *c * *t).sum();
        let via_eq: Ext5 = evals.iter().zip(&eq).map(|(e, t)| *t * *e).sum();
        assert_eq!(via_mono, via_eq);
        // Include empty, constant and odd lengths, including odd intermediate folds.
        for n in 0..=lifted.len() {
            let want: Ext5 = lifted[..n].iter().zip(&m).map(|(c, t)| *c * *t).sum();
            assert_eq!(mle_eval_coeffs(&lifted[..n], &z), want, "n={n}");
        }
        assert_eq!(mle_eval_coeffs(&lifted[..1], &[]), lifted[0]);

        // Encode, fold one fiber by 2^3, compare with the folded coefficients.
        let log_domain = 8;
        let code = encode(&coeffs, log_domain);
        for big_log in [8, 15] {
            let mut naive = vec![Fp::ZERO; 1 << big_log];
            naive[..64].copy_from_slice(&coeffs);
            dsig_field::fp::ntt(&mut naive);
            let dif = encode(&coeffs, big_log);
            assert!((0..1 << big_log).all(|i| dif[bit_reverse(i, big_log)] == naive[i]));
        }
        let fib = to_fibers(&code, 3);
        for k in [1, 3, 5, 8] {
            assert_eq!(into_fibers(code.clone(), k), to_fibers(&code, k), "k = {k}");
        }
        // `encode` is its blocks side by side, for codes that fill one block and several.
        for (len, log) in [(64usize, 8usize), (64, 6), (40, 9), (1, 4)] {
            let c = &coeffs[..len];
            let (block, s) = encode_blocks(len, log);
            let blocks: Vec<Fp> = (0..1 << s).flat_map(|b| encode_block(c, log, b, b % 2 == 0)).collect();
            assert_eq!(blocks, encode(c, log), "len {len}, log_domain {log}");
            assert_eq!(block << s, 1 << log);
        }
        let r: Vec<Ext5> = (0..3).map(|_| rng.ext5()).collect();
        let rm = mono_table(&r, 8);
        let folded: Vec<Ext5> = lifted.chunks(8).map(|c| c.iter().zip(&rm).map(|(a, b)| *a * *b).sum()).collect();
        for j in [0usize, 1, 17, 31] {
            let (x0, zt) = fiber_base(log_domain, 3, j);
            let vals: Vec<Ext5> = fib[8 * j..8 * j + 8].iter().map(|v| Ext5::from_base(*v)).collect();
            let y = fiber_point(log_domain, 3, j);
            assert_eq!(fold_fiber(&vals, x0, zt, &r), horner(&folded, Ext5::from_base(y)));
        }
        let ext_code = encode(&folded, 5);
        let wy = Fp::two_adic_generator(5).pow(3);
        assert_eq!(ext_code[bit_reverse(3, 5)], horner(&folded, Ext5::from_base(wy)));
    }

    /// `mono_entries` is exactly the nonzero part of `mono_table`: dense points, Boolean suffixes
    /// (column and block bits), zero padding, and lengths that are not powers of two.
    #[test]
    fn mono_entries_are_the_nonzero_monomials() {
        let mut rng = SplitMix64::new(3);
        for (dense, suffix, len) in [
            (6, vec![], 64),
            (4, vec![1u8, 0, 1, 1], 256),
            (3, vec![0, 0, 1], 64),
            (5, vec![1, 1, 0, 0, 0], 700),
            (0, vec![1, 0, 1], 8),
            (2, vec![1], 0),
            (2, vec![1], 1),
        ] {
            let mut z: Vec<Ext5> = (0..dense).map(|_| rng.ext5()).collect();
            z.extend(suffix.iter().map(|&b| Ext5::from_u64(b as u64)));
            let table = mono_table(&z, len);
            let want: Vec<(usize, Ext5)> = table.iter().copied().enumerate().filter(|(_, w)| *w != Ext5::ZERO).collect();
            let got = mono_entries(&z, len);
            assert_eq!(got, want, "dense {dense}, suffix {suffix:?}, len {len}");
            let ones = suffix.iter().filter(|&&b| b == 1).count();
            assert!(got.len() <= 1 << (dense + ones));
        }
    }

    #[test]
    fn leaf_syndrome_compression_round_trips_generic_and_degenerate() {
        let mut rng = SplitMix64::new(0x5eed_c0de);
        let log_domain = 10;
        let fold = 4;
        for leaf in [0usize, 1, 7, 31, 63] {
            let (x0, zt) = fiber_base(log_domain, fold, leaf);
            let fiber: Vec<Ext5> = (0..(1 << fold)).map(|_| rng.ext5()).collect();
            let cases: Vec<Vec<Ext5>> = vec![
                (0..fold).map(|_| rng.ext5()).collect(),
                // Degenerate r[0] == +x0 (first half weights zero)
                vec![Ext5::from_base(x0), rng.ext5(), rng.ext5(), rng.ext5()],
                // Degenerate r[0] == -x0 (second half weights zero)
                vec![Ext5::from_base(-x0), rng.ext5(), rng.ext5(), rng.ext5()],
            ];
            for r in cases {
                let y = fold_fiber(&fiber, x0, zt, &r);
                let mut compressed = Vec::new();
                compress_folded_leaf(&fiber, x0, zt, &r, &mut compressed);
                assert_eq!(compressed.len(), fiber.len() - 1);
                let recovered = recover_folded_leaf(&compressed, y, x0, zt, &r);
                assert_eq!(recovered, fiber);
                assert_eq!(fold_fiber(&recovered, x0, zt, &r), y);
            }
        }
    }
}
