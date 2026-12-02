//! The VOLE commitment: `tau` GGM trees, their small-field VOLEs, the corrections that give
//! every repetition the same `u`, and the universal hash of the consistency check.
//!
//! Tree `i` has `N_i = 2^{k_i}` leaves. Leaf `j` gives a seed `sd_{i,j}` and a commitment
//! `com_{i,j}`, both read from the random oracle on the leaf's GGM key; the seed expands by the
//! PRG to `r_{i,j}`, a vector of `lhat` bits. The prover's small VOLE is
//!
//! ```text
//! u_i = sum_j r_{i,j},    V_i[b] = sum_{j : bit b of j = 1} r_{i,j}    (b < k_i)
//! ```
//!
//! and a verifier who knows every leaf but `h = Delta_i` computes
//! `Q_i[b] = sum_{j != h} (j_b + h_b) r_{i,j} = V_i[b] + h_b u_i` (the missing term has
//! coefficient `h_b + h_b = 0`). Sending `c_i = u_0 + u_i` and adding `h_b c_i` makes every
//! `Q_i[b] = V_i[b] + h_b u_0`, so the columns of all trees, stacked, are one VOLE over
//! `E = GF(2^320)`: wire `t` has tag `v_t = sum_col V[col]_t basis(col)`, key `q_t` likewise,
//! and `q_t = v_t + u_t Delta` with `Delta = sum_col Delta_col basis(col)`.
//!
//! Keys and seeds are `lambda` bits (`lambda = 128` or `256`, [`SeedLen`]); the PRG is AES in
//! counter mode with a key of that length, as in FAEST-128 and FAEST-256.

use aes::cipher::{BlockEncrypt, KeyInit, generic_array::GenericArray};
use aes::{Aes128, Aes256};
use dsig_binfield::ext::dot;
use zeroize::Zeroize;

use crate::field::{FIELD_BITS, FIELD_WORDS, Gf, from_words};
use crate::ro::{DIGEST_BYTES, Ro};

/// A GGM key or leaf seed: the first `lambda / 8` bytes are used, the rest are zero.
pub type Seed = [u8; 32];
pub type Com = [u8; DIGEST_BYTES];

/// The key length of the GGM trees and the PRG.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SeedLen {
    /// 16-byte keys, AES-128.
    L128,
    /// 32-byte keys, AES-256.
    L256,
}

impl SeedLen {
    pub const fn bytes(self) -> usize {
        match self {
            SeedLen::L128 => 16,
            SeedLen::L256 => 32,
        }
    }

    pub const fn bits(self) -> usize {
        8 * self.bytes()
    }
}

/// `ceil(bits / 64)`.
pub fn words(bits: usize) -> usize {
    bits.div_ceil(64)
}

fn ctr_into<C: BlockEncrypt<BlockSize = aes::cipher::consts::U16>>(aes: &C, iv: &[u8; 16], tweak: u32, out: &mut [u64]) {
    let mut base = *iv;
    for (b, t) in base[12..16].iter_mut().zip(tweak.to_le_bytes()) {
        *b ^= t;
    }
    const BATCH: usize = 8;
    let mut blocks = [GenericArray::from([0u8; 16]); BATCH];
    let mut ctr = 0u64;
    for chunk in out.chunks_mut(2 * BATCH) {
        let n = chunk.len().div_ceil(2);
        for (k, blk) in blocks[..n].iter_mut().enumerate() {
            let mut b = base;
            for (x, c) in b[0..8].iter_mut().zip((ctr + k as u64).to_le_bytes()) {
                *x ^= c;
            }
            *blk = GenericArray::from(b);
        }
        aes.encrypt_blocks(&mut blocks[..n]);
        for (k, w) in chunk.iter_mut().enumerate() {
            let blk = &blocks[k / 2];
            let off = 8 * (k % 2);
            *w = u64::from_le_bytes(blk[off..off + 8].try_into().unwrap());
        }
        ctr += n as u64;
    }
}

/// The PRG: AES in counter mode under the key `seed` (its first `len.bytes()` bytes), the
/// counter block being `iv` with `tweak` XORed into bytes 12..16 and the block index into bytes
/// 0..8. Writes `out.len()` words; the caller masks the bits past its length.
pub fn prg(seed: &Seed, len: SeedLen, iv: &[u8; 16], tweak: u32, out: &mut [u64]) {
    match len {
        SeedLen::L128 => ctr_into(&Aes128::new(GenericArray::from_slice(&seed[..16])), iv, tweak, out),
        SeedLen::L256 => ctr_into(&Aes256::new(GenericArray::from_slice(seed)), iv, tweak, out),
    }
}

/// The two children of a GGM node with key `s`, at heap index `node` of tree `tree`.
fn children(s: &Seed, len: SeedLen, iv: &[u8; 16], tree: u32, node: u32) -> (Seed, Seed) {
    let n = len.bytes() / 8;
    let mut out = [0u64; 8];
    // The node index is folded into the counter block through the tweak's high bits, so every
    // node of every tree uses a distinct PRG input even under a repeated key.
    prg(s, len, iv, tree ^ (node << 8), &mut out[..2 * n]);
    let mut l = [0u8; 32];
    let mut r = [0u8; 32];
    for k in 0..n {
        l[8 * k..8 * k + 8].copy_from_slice(&out[k].to_le_bytes());
        r[8 * k..8 * k + 8].copy_from_slice(&out[n + k].to_le_bytes());
    }
    out.zeroize();
    (l, r)
}

/// `(sd, com)` of leaf `leaf` of tree `tree`, both from the random oracle on the leaf key.
pub fn leaf_commit(key: &Seed, len: SeedLen, iv: &[u8; 16], tree: u32, leaf: u32) -> (Seed, Com) {
    let b = len.bytes();
    let mut ro = Ro::new(b"panzk-voleith/leaf");
    ro.absorb(iv).absorb(&tree.to_le_bytes()).absorb(&leaf.to_le_bytes()).absorb(&key[..b]);
    let mut out = [0u8; 32 + DIGEST_BYTES];
    ro.squeeze(&mut out[..b + DIGEST_BYTES]);
    let mut sd = [0u8; 32];
    sd[..b].copy_from_slice(&out[..b]);
    let com: Com = out[b..b + DIGEST_BYTES].try_into().unwrap();
    out.zeroize();
    (sd, com)
}

/// The leaf keys of a full tree of depth `k` from its root key.
pub fn expand(root: &Seed, len: SeedLen, iv: &[u8; 16], tree: u32, k: usize) -> Vec<Seed> {
    expand_heap(root, len, iv, tree, k).split_off(1 << k)
}

/// The `k` siblings of the path from the root to leaf `hidden`, deepest first.
pub fn open(leaves_heap: &[Seed], k: usize, hidden: usize) -> Vec<Seed> {
    let mut node = (1usize << k) + hidden;
    let mut out = Vec::with_capacity(k);
    while node > 1 {
        out.push(leaves_heap[node ^ 1]);
        node >>= 1;
    }
    out
}

/// The whole heap (`2^{k+1}` nodes, index 0 unused) of a tree, for [`open`].
pub fn expand_heap(root: &Seed, len: SeedLen, iv: &[u8; 16], tree: u32, k: usize) -> Vec<Seed> {
    let n = 1usize << k;
    let mut heap = vec![[0u8; 32]; 2 * n];
    heap[1] = *root;
    for d in 0..k {
        let start = 1usize << d;
        let (head, tail) = heap.split_at_mut(2 * start);
        let parents = &head[start..2 * start];
        let kids = &mut tail[..2 * start];
        dsig_field::par::for_each_aligned_chunk_mut(kids, 2, 1024, |off, part| {
            let p0 = off / 2;
            for (idx, pair) in part.chunks_exact_mut(2).enumerate() {
                let p = p0 + idx;
                let (l, r) = children(&parents[p], len, iv, tree, (start + p) as u32);
                pair[0] = l;
                pair[1] = r;
            }
        });
    }
    heap
}

/// The leaf keys of every leaf but `hidden` from the siblings [`open`] returns; the hidden
/// leaf's entry is `None`.
pub fn reconstruct(siblings: &[Seed], len: SeedLen, iv: &[u8; 16], tree: u32, k: usize, hidden: usize) -> Vec<Option<Seed>> {
    assert_eq!(siblings.len(), k, "one sibling per level");
    let n = 1usize << k;
    let mut heap: Vec<Option<Seed>> = vec![None; 2 * n];
    let mut node = n + hidden;
    for s in siblings {
        heap[node ^ 1] = Some(*s);
        node >>= 1;
    }
    for d in 0..k {
        let start = 1usize << d;
        let (head, tail) = heap.split_at_mut(2 * start);
        let parents = &head[start..2 * start];
        let kids = &mut tail[..2 * start];
        dsig_field::par::for_each_aligned_chunk_mut(kids, 2, 1024, |off, part| {
            let p0 = off / 2;
            for (idx, pair) in part.chunks_exact_mut(2).enumerate() {
                let p = p0 + idx;
                if let Some(s) = parents[p] {
                    let (l, r) = children(&s, len, iv, tree, (start + p) as u32);
                    pair[0] = Some(l);
                    pair[1] = Some(r);
                }
            }
        });
    }
    heap.split_off(n)
}

/// Zero the bits at and above `bits` in `x`.
pub fn mask_tail(x: &mut [u64], bits: usize) {
    if bits % 64 != 0 {
        x[bits / 64] &= (1u64 << (bits % 64)) - 1;
    }
    for w in x.iter_mut().skip(bits.div_ceil(64)) {
        *w = 0;
    }
}

fn xor_into(acc: &mut [u64], x: &[u64]) {
    for (a, b) in acc.iter_mut().zip(x) {
        *a ^= b;
    }
}

/// `(sum_j r_j, [sum_{j : bit b of j = 1} r_j for b < k])` over the `2^k` leaves `r_j` that
/// `fill(j, buf)` writes, by pairwise sums (FAEST's `ConvertToVOLE`): at level `d` the right
/// child of every pair is added to column `d` and to its left sibling, which moves up. Two
/// vector XORs per leaf in all, and `k + 1` vectors of memory, whatever `k`.
pub fn convert(k: usize, nw: usize, mut fill: impl FnMut(usize, &mut [u64])) -> (Vec<u64>, Vec<Vec<u64>>) {
    let mut cols = vec![vec![0u64; nw]; k];
    let mut stack = vec![vec![0u64; nw]; k];
    let mut cur = vec![0u64; nw];
    for j in 0..1usize << k {
        fill(j, &mut cur);
        let mut d = 0;
        while d < k && (j >> d) & 1 == 1 {
            xor_into(&mut cols[d], &cur);
            xor_into(&mut cur, &stack[d]);
            d += 1;
        }
        if d < k {
            core::mem::swap(&mut stack[d], &mut cur);
        }
    }
    // The last leaf has every bit set, so it carried all the way up: `cur` is the total.
    for s in &mut stack {
        s.zeroize();
    }
    (cur, cols)
}

fn convert_par(k: usize, nw: usize, fill: impl Fn(usize, &mut [u64]) + Sync) -> (Vec<u64>, Vec<Vec<u64>>) {
    if k < 10 || dsig_field::par::threads() <= 1 {
        return convert(k, nw, |j, r| fill(j, r));
    }
    let split = 4usize;
    let k_lo = k - split;
    let mut parts = dsig_field::par::map_range(1 << split, 1, |c| {
        convert(k_lo, nw, |j_lo, r| fill((c << k_lo) | j_lo, r))
    });
    let mut total = vec![0u64; nw];
    let mut cols = vec![vec![0u64; nw]; k];
    for (c, (u_c, cols_c)) in parts.iter_mut().enumerate() {
        xor_into(&mut total, u_c);
        for (b, col_b) in cols_c.iter_mut().enumerate() {
            xor_into(&mut cols[b], col_b);
            col_b.zeroize();
        }
        for d in 0..split {
            if (c >> d) & 1 == 1 {
                xor_into(&mut cols[k_lo + d], u_c);
            }
        }
        u_c.zeroize();
    }
    (total, cols)
}

/// The prover's small VOLE of one tree: `(u_i, V_i[0..k])` from the leaf seeds.
pub fn small_vole_prover(seeds: &[Seed], len: SeedLen, iv: &[u8; 16], tree: u32, lhat: usize, k: usize) -> (Vec<u64>, Vec<Vec<u64>>) {
    convert_par(k, words(lhat), |j, r| {
        prg(&seeds[j], len, iv, tree, r);
        mask_tail(r, lhat);
    })
}

/// The verifier's small VOLE of one tree: `Q_i[b] = sum_{j != h} (j_b + h_b) r_{i,j}`, which
/// is [`convert`]'s column `b` on the leaves re-indexed by `j' = j XOR h` (bit `b` of `j'` is
/// `j_b + h_b`), the hidden leaf (at `j' = 0`) being zero.
#[allow(clippy::too_many_arguments)]
pub fn small_vole_verifier(seeds: &[Option<Seed>], len: SeedLen, iv: &[u8; 16], tree: u32, lhat: usize, k: usize, hidden: usize) -> Vec<Vec<u64>> {
    convert_par(k, words(lhat), |j, r| match &seeds[j ^ hidden] {
        Some(sd) => {
            prg(sd, len, iv, tree, r);
            mask_tail(r, lhat);
        }
        None => r.fill(0),
    })
    .1
}

/// In-register 64×64 bit matrix transpose (`m'[b]` bit `a` = `m[a]` bit `b`).
#[inline]
fn transpose64(m: &mut [u64; 64]) {
    const MASKS: [u64; 6] = [
        0x5555_5555_5555_5555,
        0x3333_3333_3333_3333,
        0x0f0f_0f0f_0f0f_0f0f,
        0x00ff_00ff_00ff_00ff,
        0x0000_ffff_0000_ffff,
        0x0000_0000_ffff_ffff,
    ];
    for (stage, &mask) in MASKS.iter().enumerate() {
        let shift = 1usize << stage;
        let mut base = 0;
        while base < 64 {
            for i in base..base + shift {
                let j = i + shift;
                let t = ((m[i] >> shift) ^ m[j]) & mask;
                m[i] ^= t << shift;
                m[j] ^= t;
            }
            base += 2 * shift;
        }
    }
}

/// Transpose `cols` (column `c` a vector of `lhat` bits) into `lhat` field elements, element
/// `t` having basis coordinate `c` equal to bit `t` of column `c`.
pub fn transpose(cols: &[&[u64]], lhat: usize) -> Vec<Gf> {
    assert!(cols.len() <= FIELD_BITS);
    let mut out = vec![Gf::ZERO; lhat];
    if lhat == 0 || cols.is_empty() {
        return out;
    }
    dsig_field::par::for_each_aligned_chunk_mut(&mut out, 64, 8, |row_off, part| {
        let wi0 = row_off / 64;
        for (bi, row_chunk) in part.chunks_mut(64).enumerate() {
            let wi = wi0 + bi;
            let mut words_blk = [[0u64; FIELD_WORDS]; 64];
            for limb in 0..FIELD_WORDS {
                let c_start = 64 * limb;
                if c_start >= cols.len() {
                    break;
                }
                let c_cnt = (cols.len() - c_start).min(64);
                let mut m = [0u64; 64];
                for bit in 0..c_cnt {
                    m[bit] = cols[c_start + bit].get(wi).copied().unwrap_or(0);
                }
                transpose64(&mut m);
                for (r, &w) in m[..row_chunk.len()].iter().enumerate() {
                    words_blk[r][limb] = w;
                }
            }
            let r_cnt = row_chunk.len();
            for (dst, w) in row_chunk.iter_mut().zip(&words_blk[..r_cnt]) {
                *dst = from_words(w);
            }
        }
    });
    out
}

/// The consistency hash with `r` rows: `H(x) = (sum_i alpha_{j,i} y_i)_{j < r} + x1`, where
/// `x = (x0, x1)`, `x1` the last `320 r` bits read as `r` field elements and `y_i` the
/// 320-bit blocks of `x0`.
///
/// For `x0 != 0` some `y_i` is nonzero, so each row's sum is uniform in `E` over its `alpha_j`,
/// independently: `x0 -> (sum alpha_{j,i} y_i)_j` is `2^{-320 r}`-uniform at every input
/// length, and adding `x1` gives a `2^{-320 r}`-universal family that hides `x0` when `x1` is
/// uniform (FAEST v1 Propositions 4 and 1). The consistency check's round needs `320 r`
/// above `3 n_Delta` plus the target ([`crate::Params::check`]): FAEST v3 Corollary 10.27
/// union-bounds over the triples of the at most `2^{n_Delta}` openings (Lean:
/// `VoleQsRbr.kos_round`).
#[derive(Clone, Debug)]
pub struct VoleHash {
    /// `alpha[j]`: row `j`'s key, one element per block of `x0`.
    alpha: Vec<Vec<Gf>>,
    blocks: usize,
}

impl VoleHash {
    /// The key for inputs of `lhat` bits, `lhat - 320 rows` a multiple of 320, from `chall1`.
    pub fn new(chall1: &[u8], lhat: usize, rows: usize) -> Self {
        let x0_bits = lhat - FIELD_BITS * rows;
        assert!(x0_bits.is_multiple_of(FIELD_BITS), "x0 is whole 320-bit blocks");
        let blocks = x0_bits / FIELD_BITS;
        assert!(blocks >= 1, "x0 holds at least the Quicksilver mask block");
        let mut ro = Ro::new(b"panzk-voleith/volehash");
        ro.absorb(chall1);
        let mut buf = vec![0u8; 40 * blocks * rows];
        ro.squeeze(&mut buf);
        let all = crate::field::from_bytes_many(&buf);
        let alpha = all.chunks_exact(blocks).map(<[Gf]>::to_vec).collect();
        Self { alpha, blocks }
    }

    pub fn rows(&self) -> usize {
        self.alpha.len()
    }

    pub fn blocks(&self) -> usize {
        self.blocks
    }

    /// `alpha[j][i]`: row `j`'s key for block `i` of `x0`.
    pub fn alpha(&self) -> &[Vec<Gf>] {
        &self.alpha
    }

    /// Write the `5 r` words of `H(x)` into `out` using caller-supplied `y_buf` (`self.blocks` elements).
    pub fn hash_into(&self, x: &[u64], y_buf: &mut [Gf], out: &mut [u64]) {
        assert_eq!(y_buf.len(), self.blocks);
        assert_eq!(out.len(), FIELD_WORDS * self.rows());
        for (i, slot) in y_buf.iter_mut().enumerate() {
            *slot = from_words(&x[FIELD_WORDS * i..]);
        }
        let x1 = FIELD_WORDS * self.blocks;
        for (j, a) in self.alpha.iter().enumerate() {
            let h = dot(a, y_buf);
            let dst = &mut out[FIELD_WORDS * j..FIELD_WORDS * (j + 1)];
            for (k, c) in h.0.iter().enumerate() {
                dst[k] = c.0 ^ x[x1 + FIELD_WORDS * j + k];
            }
        }
    }

    /// The `5 r` words of `H(x)`.
    pub fn hash(&self, x: &[u64]) -> Vec<u64> {
        let mut y_buf = vec![Gf::ZERO; self.blocks];
        let mut out = vec![0u64; FIELD_WORDS * self.rows()];
        self.hash_into(x, &mut y_buf, &mut out);
        out
    }
}

/// `x` scaled by a bit: `x` if `b`, else zero.
pub fn and_bit_words(h: &[u64], b: bool) -> Vec<u64> {
    let m = 0u64.wrapping_sub(b as u64);
    h.iter().map(|w| w & m).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reconstruct_agrees_off_the_hidden_leaf() {
        let iv = [9u8; 16];
        let root = [3u8; 32];
        for (len, k) in [(SeedLen::L128, 1usize), (SeedLen::L256, 4), (SeedLen::L128, 7)] {
            let heap = expand_heap(&root, len, &iv, 2, k);
            let leaves = expand(&root, len, &iv, 2, k);
            assert_eq!(&heap[1 << k..], &leaves[..]);
            for hidden in [0, (1 << k) - 1, (1 << k) / 3] {
                let sib = open(&heap, k, hidden);
                let rec = reconstruct(&sib, len, &iv, 2, k, hidden);
                for j in 0..1 << k {
                    if j == hidden {
                        assert_eq!(rec[j], None);
                    } else {
                        assert_eq!(rec[j], Some(leaves[j]));
                    }
                }
            }
        }
    }

    /// `Q[b] = V[b] + h_b u` on every column, for every hidden leaf of a small tree.
    #[test]
    fn small_vole_correlation_holds() {
        let iv = [1u8; 16];
        let k = 4;
        let lhat = 300;
        let len = SeedLen::L256;
        let leaves = expand(&[5u8; 32], len, &iv, 0, k);
        let seeds: Vec<Seed> = leaves.iter().enumerate().map(|(j, key)| leaf_commit(key, len, &iv, 0, j as u32).0).collect();
        let (u, v) = small_vole_prover(&seeds, len, &iv, 0, lhat, k);
        for h in 0..1 << k {
            let known: Vec<Option<Seed>> = seeds.iter().enumerate().map(|(j, s)| (j != h).then_some(*s)).collect();
            let q = small_vole_verifier(&known, len, &iv, 0, lhat, k, h);
            for b in 0..k {
                let want: Vec<u64> = v[b].iter().zip(&u).map(|(x, y)| x ^ if (h >> b) & 1 == 1 { *y } else { 0 }).collect();
                assert_eq!(q[b], want, "column {b}, hidden {h}");
            }
        }
    }

    /// The pairwise conversion against the definition, column by column.
    #[test]
    fn convert_matches_the_column_sums() {
        let (k, lhat) = (5, 200);
        let nw = words(lhat);
        let leaf = |j: usize| -> Vec<u64> { (0..nw as u64).map(|i| (j as u64 * 0x9e37_79b9 + i).wrapping_mul(0xc2b2_ae3d_27d4_eb4f)).collect() };
        let (u, cols) = convert(k, nw, |j, r| r.copy_from_slice(&leaf(j)));
        let mut want_u = vec![0u64; nw];
        let mut want = vec![vec![0u64; nw]; k];
        for j in 0..1 << k {
            xor_into(&mut want_u, &leaf(j));
            for (b, c) in want.iter_mut().enumerate() {
                if (j >> b) & 1 == 1 {
                    xor_into(c, &leaf(j));
                }
            }
        }
        assert_eq!(u, want_u);
        assert_eq!(cols, want);
    }

    #[test]
    fn hash_is_linear_and_masked_by_x1() {
        let rows = 2;
        let lhat = 320 * 3 + 320 * rows;
        let h = VoleHash::new(&[7u8; 50], lhat, rows);
        let nw = words(lhat);
        let mut x: Vec<u64> = (0..nw as u64).map(|i| i.wrapping_mul(0x9e37_79b9_7f4a_7c15)).collect();
        let mut y: Vec<u64> = (0..nw as u64).map(|i| (i + 3).wrapping_mul(0xc2b2_ae3d_27d4_eb4f)).collect();
        mask_tail(&mut x, lhat);
        mask_tail(&mut y, lhat);
        let xy: Vec<u64> = x.iter().zip(&y).map(|(a, b)| a ^ b).collect();
        let (hx, hy, hxy) = (h.hash(&x), h.hash(&y), h.hash(&xy));
        assert_eq!(hx.len(), 5 * rows);
        assert_eq!(hx.iter().zip(&hy).map(|(a, b)| a ^ b).collect::<Vec<_>>(), hxy);
        // A change to x0 alone changes every row of the hash.
        let mut x2 = x.clone();
        x2[0] ^= 1;
        let h2 = h.hash(&x2);
        for j in 0..rows {
            assert_ne!(h2[5 * j..5 * j + 5], hx[5 * j..5 * j + 5], "row {j}");
        }
        // A change to x1 moves the hash by exactly that change.
        let mut x3 = x.clone();
        x3[15] ^= 1 << 9;
        let h3 = h.hash(&x3);
        assert_eq!(h3[0] ^ hx[0], 1 << 9);
    }

    #[test]
    fn block_transpose_matches_bitwise_definition() {
        for ncols in [0usize, 1, 63, 64, 65, 121, 250, 320] {
            for lhat in [0usize, 1, 63, 64, 65, 199, 320] {
                let nw = words(lhat);
                let cols_owned: Vec<Vec<u64>> = (0..ncols)
                    .map(|c| {
                        let mut v: Vec<u64> = (0..nw as u64)
                            .map(|w| (c as u64 * 0x9e37_79b9 + w + 1).wrapping_mul(0xbf58_476d_1ce4_e5b9))
                            .collect();
                        mask_tail(&mut v, lhat);
                        v
                    })
                    .collect();
                let refs: Vec<&[u64]> = cols_owned.iter().map(Vec::as_slice).collect();
                let got = transpose(&refs, lhat);
                assert_eq!(got.len(), lhat);
                for (t, g) in got.iter().enumerate() {
                    let mut want = [0u64; FIELD_WORDS];
                    for (c, col) in cols_owned.iter().enumerate() {
                        if (col[t / 64] >> (t % 64)) & 1 == 1 {
                            want[c / 64] |= 1u64 << (c % 64);
                        }
                    }
                    assert_eq!(*g, from_words(&want), "ncols={ncols} lhat={lhat} row={t}");
                }
            }
        }
    }
}
