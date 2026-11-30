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
//! `GF(2^128)`: wire `t` has tag `v_t = sum_col V[col]_t X^col`, key `q_t` likewise, and
//! `q_t = v_t + u_t Delta` with `Delta = sum_col Delta_col X^col`.

use aes::Aes128;
use aes::cipher::{BlockEncrypt, KeyInit, generic_array::GenericArray};

use crate::gf128::Gf;
use crate::ro::Ro;

pub type Seed = [u8; 16];
pub type Com = [u8; 32];

/// Bits of the consistency hash: `lambda + B` with `B = 16`, as in FAEST v1 section 4.2.3.
pub const HASH_BITS: usize = 144;
/// [`HASH_BITS`] in 64-bit words, the last one holding 16 bits.
pub const HASH_WORDS: usize = 3;

/// `ceil(bits / 64)`.
pub fn words(bits: usize) -> usize {
    bits.div_ceil(64)
}

/// The PRG: AES-128 in counter mode under the key `seed`, the counter block being `iv` with
/// `tweak` XORed into bytes 12..16 and the block index into bytes 0..8. Writes `out.len()`
/// words; the caller masks the bits past its length.
pub fn prg(seed: &Seed, iv: &[u8; 16], tweak: u32, out: &mut [u64]) {
    let aes = Aes128::new(GenericArray::from_slice(seed));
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

/// The two children of a GGM node with key `s`, at heap index `node` of tree `tree`.
fn children(s: &Seed, iv: &[u8; 16], tree: u32, node: u32) -> (Seed, Seed) {
    let mut out = [0u64; 4];
    // The node index is folded into the counter block through the tweak's high bits, so every
    // node of every tree uses a distinct PRG input even under a repeated key.
    prg(s, iv, tree ^ (node << 8), &mut out);
    let mut l = [0u8; 16];
    let mut r = [0u8; 16];
    l[..8].copy_from_slice(&out[0].to_le_bytes());
    l[8..].copy_from_slice(&out[1].to_le_bytes());
    r[..8].copy_from_slice(&out[2].to_le_bytes());
    r[8..].copy_from_slice(&out[3].to_le_bytes());
    (l, r)
}

/// `(sd, com)` of leaf `leaf` of tree `tree`, both from the random oracle on the leaf key.
pub fn leaf_commit(key: &Seed, iv: &[u8; 16], tree: u32, leaf: u32) -> (Seed, Com) {
    let mut ro = Ro::new(b"panzk-voleith/leaf");
    ro.absorb(iv).absorb(&tree.to_le_bytes()).absorb(&leaf.to_le_bytes()).absorb(key);
    let mut out = [0u8; 48];
    ro.squeeze(&mut out);
    (out[..16].try_into().unwrap(), out[16..].try_into().unwrap())
}

/// The leaf keys of a full tree of depth `k` from its root key.
pub fn expand(root: &Seed, iv: &[u8; 16], tree: u32, k: usize) -> Vec<Seed> {
    expand_heap(root, iv, tree, k).split_off(1 << k)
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
pub fn expand_heap(root: &Seed, iv: &[u8; 16], tree: u32, k: usize) -> Vec<Seed> {
    let n = 1usize << k;
    let mut heap = vec![[0u8; 16]; 2 * n];
    heap[1] = *root;
    for node in 1..n {
        let (l, r) = children(&heap[node], iv, tree, node as u32);
        heap[2 * node] = l;
        heap[2 * node + 1] = r;
    }
    heap
}

/// The leaf keys of every leaf but `hidden` from the siblings [`open`] returns; the hidden
/// leaf's entry is `None`.
pub fn reconstruct(siblings: &[Seed], iv: &[u8; 16], tree: u32, k: usize, hidden: usize) -> Vec<Option<Seed>> {
    assert_eq!(siblings.len(), k, "one sibling per level");
    let n = 1usize << k;
    let mut heap: Vec<Option<Seed>> = vec![None; 2 * n];
    let mut node = n + hidden;
    for s in siblings {
        heap[node ^ 1] = Some(*s);
        node >>= 1;
    }
    for node in 1..n {
        if let Some(s) = heap[node] {
            let (l, r) = children(&s, iv, tree, node as u32);
            heap[2 * node] = Some(l);
            heap[2 * node + 1] = Some(r);
        }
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
    (cur, cols)
}

/// The prover's small VOLE of one tree: `(u_i, V_i[0..k])` from the leaf seeds.
pub fn small_vole_prover(seeds: &[Seed], iv: &[u8; 16], tree: u32, lhat: usize, k: usize) -> (Vec<u64>, Vec<Vec<u64>>) {
    convert(k, words(lhat), |j, r| {
        prg(&seeds[j], iv, tree, r);
        mask_tail(r, lhat);
    })
}

/// The verifier's small VOLE of one tree: `Q_i[b] = sum_{j != h} (j_b + h_b) r_{i,j}`, which
/// is [`convert`]'s column `b` on the leaves re-indexed by `j' = j XOR h` (bit `b` of `j'` is
/// `j_b + h_b`), the hidden leaf (at `j' = 0`) being zero.
pub fn small_vole_verifier(seeds: &[Option<Seed>], iv: &[u8; 16], tree: u32, lhat: usize, k: usize, hidden: usize) -> Vec<Vec<u64>> {
    convert(k, words(lhat), |j, r| match &seeds[j ^ hidden] {
        Some(sd) => {
            prg(sd, iv, tree, r);
            mask_tail(r, lhat);
        }
        None => r.fill(0),
    })
    .1
}

/// Transpose `cols` (column `c` a vector of `lhat` bits) into `lhat` field elements, element
/// `t` having bit `c` equal to bit `t` of column `c`.
pub fn transpose(cols: &[&[u64]], lhat: usize) -> Vec<Gf> {
    assert!(cols.len() <= 128);
    let mut out = vec![Gf::ZERO; lhat];
    for (c, col) in cols.iter().enumerate() {
        for (wi, &word) in col.iter().enumerate() {
            let mut x = word;
            while x != 0 {
                let b = x.trailing_zeros() as usize;
                let t = 64 * wi + b;
                if t < lhat {
                    out[t].0 |= 1u128 << c;
                }
                x &= x - 1;
            }
        }
    }
    out
}

/// The consistency hash `H(x) = (sum_i alpha_i y_i, (sum_i beta_i y_i) mod X^16) + x1`, where
/// `x = (x0, x1)`, `x1` the last [`HASH_BITS`] bits and `y_i` the 128-bit blocks of `x0`.
///
/// `x0 -> (sum alpha_i y_i, sum beta_i y_i)` with `alpha, beta` uniform is `2^-256`-uniform
/// on nonzero `x0` (a nonzero `y_i` makes each sum uniform, independently); truncating to 144
/// bits gives `2^-144`-uniformity (FAEST v1 Proposition 4), and adding `x1` gives a
/// `2^-144`-universal family that hides `x0` when `x1` is uniform (FAEST v1 Proposition 1).
/// The bound holds for every input length, unlike the polynomial hash of FAEST v1, whose
/// degree grows with `lhat`.
#[derive(Clone, Debug)]
pub struct VoleHash {
    alpha: Vec<Gf>,
    beta: Vec<Gf>,
    x0_bits: usize,
}

impl VoleHash {
    /// The key for inputs of `lhat` bits, `lhat - HASH_BITS` a multiple of 128, from `chall1`.
    pub fn new(chall1: &[u8; 32], lhat: usize) -> Self {
        let x0_bits = lhat - HASH_BITS;
        assert!(x0_bits.is_multiple_of(128), "x0 is whole 128-bit blocks");
        let n = x0_bits / 128;
        let mut ro = Ro::new(b"panzk-voleith/volehash");
        ro.absorb(chall1);
        let mut buf = vec![0u8; 32 * n];
        ro.squeeze(&mut buf);
        let alpha = buf[..16 * n].chunks_exact(16).map(|c| Gf::from_bytes(c.try_into().unwrap())).collect();
        let beta = buf[16 * n..].chunks_exact(16).map(|c| Gf::from_bytes(c.try_into().unwrap())).collect();
        Self { alpha, beta, x0_bits }
    }

    pub fn hash(&self, x: &[u64]) -> [u64; HASH_WORDS] {
        let (mut h2, mut h3) = (Gf::ZERO, Gf::ZERO);
        for (i, (a, b)) in self.alpha.iter().zip(&self.beta).enumerate() {
            let y = Gf(x[2 * i] as u128 | (x[2 * i + 1] as u128) << 64);
            h2 += *a * y;
            h3 += *b * y;
        }
        let x1 = self.x0_bits / 64;
        [h2.0 as u64 ^ x[x1], (h2.0 >> 64) as u64 ^ x[x1 + 1], (h3.0 as u64 & 0xffff) ^ x[x1 + 2]]
    }
}

/// `x` scaled by a bit: the hash output if `b`, else zero.
pub fn hash_and_bit(h: &[u64; HASH_WORDS], b: bool) -> [u64; HASH_WORDS] {
    let m = 0u64.wrapping_sub(b as u64);
    [h[0] & m, h[1] & m, h[2] & m]
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reconstruct_agrees_off_the_hidden_leaf() {
        let iv = [9u8; 16];
        let root = [3u8; 16];
        for k in [1usize, 4, 7] {
            let heap = expand_heap(&root, &iv, 2, k);
            let leaves = expand(&root, &iv, 2, k);
            assert_eq!(&heap[1 << k..], &leaves[..]);
            for hidden in [0, (1 << k) - 1, (1 << k) / 3] {
                let sib = open(&heap, k, hidden);
                let rec = reconstruct(&sib, &iv, 2, k, hidden);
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
        let leaves = expand(&[5u8; 16], &iv, 0, k);
        let seeds: Vec<Seed> = leaves.iter().enumerate().map(|(j, key)| leaf_commit(key, &iv, 0, j as u32).0).collect();
        let (u, v) = small_vole_prover(&seeds, &iv, 0, lhat, k);
        for h in 0..1 << k {
            let known: Vec<Option<Seed>> = seeds.iter().enumerate().map(|(j, s)| (j != h).then_some(*s)).collect();
            let q = small_vole_verifier(&known, &iv, 0, lhat, k, h);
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
        let lhat = 128 * 3 + HASH_BITS;
        let h = VoleHash::new(&[7u8; 32], lhat);
        let nw = words(lhat);
        let x: Vec<u64> = (0..nw as u64).map(|i| i.wrapping_mul(0x9e37_79b9_7f4a_7c15)).collect();
        let y: Vec<u64> = (0..nw as u64).map(|i| (i + 3).wrapping_mul(0xc2b2_ae3d_27d4_eb4f)).collect();
        let mut x = x;
        let mut y = y;
        mask_tail(&mut x, lhat);
        mask_tail(&mut y, lhat);
        let xy: Vec<u64> = x.iter().zip(&y).map(|(a, b)| a ^ b).collect();
        let (hx, hy, hxy) = (h.hash(&x), h.hash(&y), h.hash(&xy));
        assert_eq!([hx[0] ^ hy[0], hx[1] ^ hy[1], hx[2] ^ hy[2]], hxy);
        // A change to x0 alone changes the hash.
        let mut x2 = x.clone();
        x2[0] ^= 1;
        assert_ne!(h.hash(&x2), hx);
    }
}
