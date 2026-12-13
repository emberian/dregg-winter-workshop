//! Matrix-triple PCG from twisted quasi-abelian syndrome decoding (Bombar, Couteau, Melissaris, Modi,
//! "Pseudorandom Correlation Generators for Matrix Triples", ePrint 2026/2298, Section 4), over `Fp61`,
//! for three parties.
//!
//! ## Algebra
//! `G = Z_2^m x Z_2^m x Z_2^e` (the paper's `A = Z_2^m`, `H = Z_2^e`), so the group law is XOR on the index
//! `g = (h << 2m) | (i << m) | j`. The twisted group algebra `A = Fp61^alpha[G]` has basis `u_g` and product
//! `u_g u_g' = alpha(g, g') u_{g xor g'}` with the Weyl cocycle `alpha(g, g') = (-1)^<j(g), i(g')>`.
//! `Psi : A -> M_n(Fp61)^N` (`n = 2^m`, `N = 2^e`) sends `u_(h,i,j)` to `chi_h(l) P^i Q^j` in slot `l`, with
//! `chi_h(l) = (-1)^<h,l>`, the clock `P^i = diag_r (-1)^<i,r>` and the shift `Q^j[r, s] = [r = s xor j]`.
//! `Q^j P^k = (-1)^<j,k> P^k Q^j`, so `Psi(x y) = Psi(x) Psi(y)` slotwise (`psi_is_multiplicative`). `Psi` is
//! two Walsh-Hadamard transforms (over `h` and over `i`) and a relabelling `(r, j) -> (r, r xor j)`.
//!
//! ## Two-party oriented product (the paper's Lemma 4.1, Figure 3)
//! Public `a_1 .. a_{c-1}` and `a'_1 .. a'_{c-1}`, drawn independently (stored as `Psi(a_b)`, `Psi(a'_b)`;
//! `a_0 = a'_0 = 1`; in the weight layout `a` lives in the left subgroup's algebra and `a'` in the right's). A left
//! party holds sparse `e_L = (e_{L,0}, .., e_{L,c-1})` and `x_L = sum_b a_b e_{L,b}`; a right party holds `e_R`
//! and `x_R = sum_b e_{R,b} a'_b`. Then `x_L x_R = sum_{b,g} a_b (e_{L,b} e_{R,g}) a'_g`, and each ordered sparse
//! product `e_{L,b} e_{R,g}` has at most `t^2` terms, shared by a sum of point functions (SPFSS) through a
//! public cuckoo batch code ([`Layout`]): `3 t^2` buckets for up to `2 t^2` points (both orientations of a pair, see
//! below), each index in three of them, one [`vdpf_gen`] key per
//! bucket. A bucket's domain is padded to a power of two, but only the prefix of the tree that covers its members
//! is expanded ([`vdpf1_eval_prefix`]), so evaluating a product is about `3 L` leaf words.
//! Noise is regular: element `b`'s `t` nonzeros sit one per block of `L / t` consecutive indices.
//!
//! ## Three parties
//! Party `p` holds `x_L^p` (its share `A_p = Psi(x_L^p)`) and `x_R^p` (`B_p = Psi(x_R^p)`). The cross terms
//! `x_L^i x_R^j` (`i != j`) are shared between `i` and `j`, the only parties whose noise they involve; both
//! orientations of one pair are one sum of point functions per `(b, g)`: `e_{L,b}^i e_{R,g}^j + e_{L,b}^j e_{R,g}^i`,
//! at most `2 t^2` points, so a party evaluates two (one per partner) per `(b, g)`.
//! `C_p = A_p B_p + ` its halves, so `sum_p C_p = (sum A_p)(sum B_p)` slotwise. A party sums its two halves per
//! `(b, g)` and then applies `Psi` and the public multiplications once: `c^2 - 1` dense products plus `A_p B_p`.
//!
//! ## Weight layout ([`Params::weights`])
//! For `Z = X W^T` with a weight that is reused for every token, independent triples cost an opening of
//! `W - B` per triple, i.e. `|W|` online elements per batch. Instead the slot bits are split into a batch
//! slot `r`, an inner slice `i` and a column block `j`; the left samples live in the subalgebra of the subgroup
//! `G_L = (Z_2^m)^2 x Z_2^{e_r} x Z_2^{e_i}` (trivial on `j`), the right samples in that of
//! `G_R = (Z_2^m)^2 x Z_2^{e_i} x Z_2^{e_j}` (trivial on `r`). Characters of `H` restrict, so slot `(r, i, j)`
//! holds `A_{r,i} B_{i,j}`. The right samples are fixed per weight ([`sample_right`], [`gen3_with_right`]):
//! `B` is the weight mask, `E = W - B` is opened once, and each Gen supplies fresh left samples and fresh keys.
//! Pseudorandomness of a left (right) sample is the paper's twisted QA-SD assumption over `G_L` (`G_R`): the
//! sample is `a e + f` with `a` uniform and `e`, `f` regular in that subgroup's algebra, and the inclusion into
//! `A` is an algebra homomorphism. Its hardness is therefore that of an instance of size `|G_L|` (`|G_R|`), not
//! `|G|`: the paper's concrete estimates are for `|G| = 2^30` at a 64-bit field and have not been rerun at these
//! subgroups or at `p61`, and [`Params::validate`] does not encode any security estimate.
//! The honest party's `A_h` is pseudorandom as an element of the left subalgebra, i.e. subject to being constant
//! across column blocks (and `B_h` across batch slots). A consumer must therefore open `X_{r,i} - A_{r,i}` once
//! per `(r, i)` and use it for every `j`; opening two column blocks of one `(r, i)` against different activations
//! would reveal their difference.
//!
//! ## Security model
//! `Gen` ([`gen3`]) is a trusted dealer here; the paper's distributed generation (its Section 6.3) is not built.
//! Given honest `Gen`, a coalition of any two parties sees its own sparse vectors and its halves of the point
//! functions of every pair that involves the honest party. By the security of the DPF those halves are
//! pseudorandom and independent of the honest party's noise, and under twisted QA-SD with module rank `c` and
//! weight `t` the honest party's `x_L`, `x_R` are pseudorandom, so its `(A_h, B_h)` is pseudorandom (in the weight
//! layout: within the subalgebras above) and its `C_h` is determined by the correlation (the paper's Theorem 4.5,
//! applied to each pair that contains the honest party). The output is an unauthenticated, semi-honest correlation: a party that expands wrongly shifts its
//! `C_p`; whoever consumes the triples must check the products it computes with them.
//!
//! Parameters: the paper's working points at `q = 2^64 - 2^32 + 1` are `(c, t) = (2, 64)` (estimated 143 bits),
//! `(2, 128)` (272), `(4, 16)` (143) at `n = 128` (paper Table 1). This module runs over `Fp61`, for which no
//! estimator run exists; those figures are the paper's, at a 64-bit field, not a claim about `Fp61`.

use crate::aes_ggm::{vdpf_gen, Aes128, AesGgm, VdpfKey, VDPF_LEAF_BITS, VDPF_LEAF_SLOTS, VDPF_MAX_DOMAIN_BITS};
use crate::field61::{fp61_add, fp61_mul, fp61_neg, fp61_pow, fp61_reduce128, fp61_sub, P61};

/// Shape and assumption parameters of one batch.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Params {
    /// `n = 2^m`.
    pub m: usize,
    /// `N = 2^e` matrices per batch.
    pub e: usize,
    /// Module rank `c` (`x_L = sum_{b < c} a_b e_b`, `a_0 = 1`).
    pub c: usize,
    /// Noise weight per sparse element, a power of two.
    pub t: usize,
    /// `None`: independent triples, both samples free on every slot bit (the paper's correlation).
    /// `Some((e_j, e_i))`: the weight layout. Slot `l = (r << (e_i + e_j)) | (i << e_j) | j` for a batch slot `r`,
    /// an inner slice `i` and a column block `j`; the left sample is free on the `(r, i)` bits and trivial on `j`,
    /// the right sample is free on `(i, j)` and trivial on `r`, so slot `(r, i, j)` holds `A_{r,i} B_{i,j}`: the
    /// Beaver correlation of a whole product `X W^T`, one activation mask per (batch, inner slice) shared by every
    /// column block, one weight mask per block shared by every batch.
    pub split: Option<(usize, usize)>,
}

impl Params {
    /// Production 128-bit security preset (`c = 2`, `t = 128` non-coset Fisher–Yates permuted points).
    pub fn production_128bit(m: usize, e: usize) -> Self {
        Self { m, e, c: 2, t: 128, split: None }
    }
    pub fn independent(m: usize, e: usize, c: usize, t: usize) -> Self {
        Self { m, e, c, t, split: None }
    }
    pub fn weights(m: usize, e_j: usize, e_i: usize, e_r: usize, c: usize, t: usize) -> Self {
        Self { m, e: e_j + e_i + e_r, c, t, split: Some((e_j, e_i)) }
    }
    /// Free slot bits `[lo, lo + len)` of the left sample.
    pub fn left_free(&self) -> (usize, usize) {
        match self.split {
            None => (0, self.e),
            Some((ej, _)) => (ej, self.e - ej),
        }
    }
    /// Parameters of the left sample's own subgroup (its free slot bits as the whole slot group).
    pub fn left_compact(&self) -> Params {
        Params::independent(self.m, self.left_free().1, self.c, self.t)
    }
    /// Full index -> index in the left subgroup (drops the column-block bits, which are zero there).
    pub fn to_left_compact(&self, g: usize) -> usize {
        let (lo, _) = self.left_free();
        ((g >> (2 * self.m + lo)) << (2 * self.m)) | (g & ((1 << (2 * self.m)) - 1))
    }
    fn to_left_compact_dense(&self, v: &[u64]) -> Vec<u64> {
        let (lo, len) = self.left_free();
        let mut out = vec![0u64; 1 << (2 * self.m + len)];
        for (c, o) in out.iter_mut().enumerate() {
            let g = ((c >> (2 * self.m)) << (lo + 2 * self.m)) | (c & ((1 << (2 * self.m)) - 1));
            *o = v[g];
        }
        out
    }
    /// Free slot bits of the right sample.
    pub fn right_free(&self) -> (usize, usize) {
        match self.split {
            None => (0, self.e),
            Some((ej, ei)) => (0, ej + ei),
        }
    }
    pub fn n(&self) -> usize {
        1 << self.m
    }
    pub fn big_n(&self) -> usize {
        1 << self.e
    }
    pub fn bits(&self) -> usize {
        2 * self.m + self.e
    }
    /// `|G| = n^2 N`.
    pub fn len(&self) -> usize {
        1 << self.bits()
    }
    pub fn t_bits(&self) -> usize {
        self.t.trailing_zeros() as usize
    }
    /// Point-function domain bits (one regular block).
    pub fn block_bits(&self) -> usize {
        self.bits() - self.t_bits()
    }
    pub fn validate(&self) -> Result<(), String> {
        if self.m == 0 || self.c < 2 || !self.t.is_power_of_two() {
            return Err(format!("bad params {self:?}: need m >= 1, c >= 2, t a power of two"));
        }
        // Indices and the 3 |G| bucket memberships are u32: |G| <= 2^30.
        if self.m > 15 || self.e > 30 || 2 * self.m + self.e > 30 {
            return Err(format!("|G| = 2^(2m + e) above 2^30 at {self:?}"));
        }
        if self.t > 1 << 15 {
            return Err(format!("t above 2^15 at {self:?}"));
        }
        // Each bucket is evaluated whole: mean sub-domain 3 |G| / (3 t^2) = |G| / t^2 at most 2^19, so a bucket's
        // prefix stays near 2^19 leaf words (4 MiB) whatever |G| is.
        if (1usize << (2 * self.m + self.e)) / (self.t * self.t) > 1 << 19 {
            return Err(format!("t = {} too small for |G| = 2^{}: buckets above 2^19 indices", self.t, 2 * self.m + self.e));
        }
        if self.split.is_some_and(|(ej, ei)| ej.checked_add(ei).is_none_or(|s| s > self.e)) {
            return Err(format!("e_j + e_i exceeds e at {self:?}"));
        }
        if self.t_bits() > 2 * self.m + self.left_free().1.min(self.right_free().1) {
            return Err("t exceeds a sample's subgroup".into());
        }
        Ok(())
    }
}

// ------------------------------------------------------------------------------------------------------
// Sampling
// ------------------------------------------------------------------------------------------------------

/// AES-128 in counter mode, reduced from 128 bits to `Fp61` (bias `< 2^-67`), keyed by a 16-byte seed.
pub struct CtrPrg {
    aes: Aes128,
    ctr: u128,
    buf: Vec<[u8; 16]>,
    pos: usize,
}

impl CtrPrg {
    pub fn new(seed: &[u8; 16]) -> Self {
        Self { aes: Aes128::new(seed), ctr: 0, buf: Vec::new(), pos: 0 }
    }
    fn refill(&mut self) {
        self.buf.clear();
        for _ in 0..256 {
            self.buf.push(self.ctr.to_le_bytes());
            self.ctr += 1;
        }
        self.aes.encrypt_blocks(&mut self.buf);
        self.pos = 0;
    }
    pub fn block(&mut self) -> u128 {
        if self.pos == self.buf.len() {
            self.refill();
        }
        self.pos += 1;
        u128::from_le_bytes(self.buf[self.pos - 1])
    }
    pub fn fp(&mut self) -> u64 {
        fp61_reduce128(self.block())
    }
    pub fn nonzero_fp(&mut self) -> u64 {
        loop {
            let v = self.fp();
            if v != 0 {
                return v;
            }
        }
    }
    pub fn seed(&mut self) -> [u8; 16] {
        self.block().to_le_bytes()
    }
    pub fn fill(&mut self, out: &mut [u64]) {
        for o in out {
            *o = self.fp();
        }
    }
}

/// Build an exact bijective Fisher–Yates permutation `pi : [0, len) -> [0, len)` from `seed`.
pub fn fisher_yates_prp(len: usize, seed: &[u8; 16]) -> Vec<u32> {
    assert!(len <= (1usize << 22), "Fisher-Yates table capped at 2^22 entries");
    let mut prg = CtrPrg::new(seed);
    let mut perm: Vec<u32> = (0..len as u32).collect();
    for i in (1..len).rev() {
        let bound = (i + 1) as u128;
        // Unbiased Lemire/rejection range draw from 128-bit AES-CTR block.
        let thresh = u128::MAX - (u128::MAX % bound);
        let r = loop {
            let w = prg.block();
            if w < thresh {
                break (w % bound) as usize;
            }
        };
        perm.swap(i, r);
    }
    perm
}

/// Domain-preserving 10-round balanced/cycle-walking Feistel PRP for very large domains (`cbits > 21`)
/// so `cbits` up to `30` remain bijective and subgroup-free in `O(1)` memory.
fn feistel_prp_index(cbits: usize, seed: &[u8; 16], x: usize) -> usize {
    debug_assert!(cbits >= 2 && cbits <= 30);
    let dom = 1usize << cbits;
    debug_assert!(x < dom);
    let a_bits = cbits / 2;
    let b_bits = cbits - a_bits;
    let a_mask = (1usize << a_bits) - 1;
    let b_mask = (1usize << b_bits) - 1;
    let aes = Aes128::new(seed);
    let mut cur = x;
    loop {
        let mut l = cur & a_mask;
        let mut r = (cur >> a_bits) & b_mask;
        for round in 0..10u8 {
            let mut blk = [0u8; 16];
            blk[0] = round;
            blk[1] = cbits as u8;
            blk[4..8].copy_from_slice(&(r as u32).to_le_bytes());
            let mut arr = [blk];
            aes.encrypt_blocks(&mut arr);
            let f = (u64::from_le_bytes(arr[0][0..8].try_into().unwrap()) as usize) & a_mask;
            let new_l = l ^ f;
            // Swap with unequal-half modular fold when `a_bits != b_bits` (`b_bits = a_bits + 1`).
            let mut blk2 = [0u8; 16];
            blk2[0] = round | 0x80;
            blk2[1] = cbits as u8;
            blk2[4..8].copy_from_slice(&(new_l as u32).to_le_bytes());
            let mut arr2 = [blk2];
            aes.encrypt_blocks(&mut arr2);
            let f2 = (u64::from_le_bytes(arr2[0][0..8].try_into().unwrap()) as usize) & b_mask;
            l = new_l;
            r ^= f2;
        }
        cur = l | (r << a_bits);
        if cur < dom {
            return cur;
        }
    }
}

fn canonical_prp_seed(cbits: usize, lo: usize) -> [u8; 16] {
    let mut s = *b"matpcg/fy-prp/v1";
    s[14] ^= cbits as u8;
    s[15] ^= lo as u8;
    s
}

/// Check that every `n x n` matrix tile in `mats` (`slots * n * n` entries over `Fp61`) has
/// nonzero determinant (`det Psi(a_hat_l) != 0 mod P61`) via exact Gaussian elimination.
pub fn all_matrix_tiles_invertible_fp61(n: usize, mats: &[u64]) -> bool {
    assert!(n >= 1 && mats.len() % (n * n) == 0);
    let nn = n * n;
    let mut scratch = vec![0u64; nn];
    for tile in mats.chunks_exact(nn) {
        scratch.copy_from_slice(tile);
        for col in 0..n {
            let Some(piv_row) = (col..n).find(|&r| scratch[r * n + col] != 0) else {
                return false;
            };
            if piv_row != col {
                for j in col..n {
                    scratch.swap(col * n + j, piv_row * n + j);
                }
            }
            let piv_inv = fp61_pow(scratch[col * n + col], P61 - 2);
            for r in (col + 1)..n {
                let factor = fp61_mul(scratch[r * n + col], piv_inv);
                if factor == 0 {
                    continue;
                }
                scratch[r * n + col] = 0;
                for j in (col + 1)..n {
                    let sub = fp61_mul(factor, scratch[col * n + j]);
                    scratch[r * n + j] = fp61_sub(scratch[r * n + j], sub);
                }
            }
        }
    }
    true
}

/// A weight-`t` Fisher–Yates-permuted sparse element: `t` distinct coordinates with zero subgroup-coset alignment.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Sparse(pub Vec<(usize, u64)>);

impl Sparse {
    /// Sample `t` distinct non-coset-aligned coordinates in the subgroup of `G` free on slot bits
    /// `free = (lo, len)` by mapping each regular block sample `(u << bb) | offset` through `perm`
    /// (a public Fisher–Yates PRP over `[0, 2^(2m + len))`) before embedding into `G`.
    pub fn permuted_in(p: &Params, free: (usize, usize), perm: Option<&[u32]>, prg: &mut CtrPrg) -> Self {
        let (lo, len) = free;
        let cbits = 2 * p.m + len;
        let bb = cbits - p.t_bits();
        let ij = (1usize << (2 * p.m)) - 1;
        let owned_perm = if perm.is_none() && cbits <= 21 {
            Some(fisher_yates_prp(1usize << cbits, &canonical_prp_seed(cbits, lo)))
        } else {
            None
        };
        let perm_ref = perm.or(owned_perm.as_deref());
        let fallback_seed = canonical_prp_seed(cbits, lo);
        Sparse(
            (0..p.t)
                .map(|u| {
                    let raw_c = (u << bb) | (prg.block() as usize & ((1 << bb) - 1));
                    let c = match perm_ref {
                        Some(pi) => pi[raw_c] as usize,
                        None => {
                            if cbits == 0 {
                                0
                            } else if cbits == 1 {
                                raw_c ^ 1
                            } else {
                                feistel_prp_index(cbits, &fallback_seed, raw_c)
                            }
                        }
                    };
                    (((c >> (2 * p.m)) << (lo + 2 * p.m)) | (c & ij), prg.nonzero_fp())
                })
                .collect(),
        )
    }

    /// Regular-weight-`t` noise permuted across the free subgroup via Fisher–Yates PRP so the
    /// support has zero subgroup-coset annihilator structure (`F1.3a`).
    pub fn regular_in(p: &Params, free: (usize, usize), prg: &mut CtrPrg) -> Self {
        Self::permuted_in(p, free, None, prg)
    }
    pub fn regular(p: &Params, prg: &mut CtrPrg) -> Self {
        Self::regular_in(p, (0, p.e), prg)
    }
}

/// Uniform element of the subgroup algebra free on slot bits `free`, as a dense `|G|` vector.
fn uniform_in(p: &Params, free: (usize, usize), prg: &mut CtrPrg) -> Vec<u64> {
    let (lo, len) = free;
    let mut v = vec![0u64; p.len()];
    for h in 0..1usize << len {
        let base = (h << lo) << (2 * p.m);
        for ij in 0..1usize << (2 * p.m) {
            v[base | ij] = prg.fp();
        }
    }
    v
}

// ------------------------------------------------------------------------------------------------------
// The twisted algebra
// ------------------------------------------------------------------------------------------------------

#[inline]
fn parity(x: usize) -> bool {
    x.count_ones() & 1 == 1
}

/// `alpha(g, g') = (-1)^<j(g), i(g')>`, as a sign bit (`true` = `-1`).
#[inline]
pub fn cocycle_neg(m: usize, g: usize, g2: usize) -> bool {
    let mask = (1 << m) - 1;
    parity((g & mask) & ((g2 >> m) & mask))
}

/// Dense twisted product by the definition (`L^2` work; for tests at small `L`).
pub fn twisted_mul_dense(p: &Params, x: &[u64], y: &[u64]) -> Vec<u64> {
    let l = p.len();
    let mut z = vec![0u64; l];
    for g in 0..l {
        if x[g] == 0 {
            continue;
        }
        for g2 in 0..l {
            let v = fp61_mul(x[g], y[g2]);
            let v = if cocycle_neg(p.m, g, g2) { fp61_neg(v) } else { v };
            z[g ^ g2] = fp61_add(z[g ^ g2], v);
        }
    }
    z
}

/// In-place Walsh-Hadamard transform over the index bits `[lo, lo + bits)` of `x`.
fn wht_axis(x: &mut [u64], lo: usize, bits: usize) {
    for b in lo..lo + bits {
        let h = 1usize << b;
        let mut base = 0;
        while base < x.len() {
            for k in base..base + h {
                let (u, v) = (x[k], x[k + h]);
                x[k] = fp61_add(u, v);
                x[k + h] = fp61_sub(u, v);
            }
            base += 2 * h;
        }
    }
}

/// `Psi(x)`: `N` row-major `n x n` matrices, slot-major.
pub fn psi(p: &Params, x: &[u64]) -> Vec<u64> {
    let (m, n) = (p.m, p.n());
    let mut y = x.to_vec();
    wht_axis(&mut y, 2 * m, p.e); // h -> l
    wht_axis(&mut y, m, m); // i -> r
    let mut out = vec![0u64; p.len()];
    let nn = n * n;
    for l in 0..p.big_n() {
        for r in 0..n {
            for j in 0..n {
                out[l * nn + r * n + (r ^ j)] = y[l * nn + r * n + j];
            }
        }
    }
    out
}

/// `Psi^{-1}`.
pub fn psi_inv(p: &Params, mats: &[u64]) -> Vec<u64> {
    let (m, n) = (p.m, p.n());
    let nn = n * n;
    let mut y = vec![0u64; p.len()];
    for l in 0..p.big_n() {
        for r in 0..n {
            for j in 0..n {
                y[l * nn + r * n + j] = mats[l * nn + r * n + (r ^ j)];
            }
        }
    }
    wht_axis(&mut y, m, m);
    wht_axis(&mut y, 2 * m, p.e);
    let scale = fp61_pow((n * p.big_n()) as u64, P61 - 2);
    for v in y.iter_mut() {
        *v = fp61_mul(*v, scale);
    }
    y
}

/// `Psi(a) Psi(e)` for dense `Psi(a)` and sparse `e`: per term, `a P^i Q^j` has `[r, s] = (-1)^<i, s^j> a[r, s^j]`.
pub fn dense_times_sparse(p: &Params, a: &[u64], e: &Sparse, out: &mut [u64]) {
    let (m, n) = (p.m, p.n());
    let nn = n * n;
    let mask = n - 1;
    let mut cs = vec![0u64; n];
    for &(g, coef) in &e.0 {
        let (h, i, j) = (g >> (2 * m), (g >> m) & mask, g & mask);
        for l in 0..p.big_n() {
            let cl = if parity(h & l) { fp61_neg(coef) } else { coef };
            for (s, c) in cs.iter_mut().enumerate() {
                *c = if parity(i & (s ^ j)) { fp61_neg(cl) } else { cl };
            }
            let (am, om) = (&a[l * nn..(l + 1) * nn], &mut out[l * nn..(l + 1) * nn]);
            for r in 0..n {
                let (src, dst) = (&am[r * n..(r + 1) * n], &mut om[r * n..(r + 1) * n]);
                for s in 0..n {
                    dst[s] = fp61_add(dst[s], fp61_mul(src[s ^ j], cs[s]));
                }
            }
        }
    }
}

/// `Psi(e) Psi(a)`: per term, `P^i Q^j a` has `[r, s] = (-1)^<i, r> a[r^j, s]`.
pub fn sparse_times_dense(p: &Params, e: &Sparse, a: &[u64], out: &mut [u64]) {
    let (m, n) = (p.m, p.n());
    let nn = n * n;
    let mask = n - 1;
    for &(g, coef) in &e.0 {
        let (h, i, j) = (g >> (2 * m), (g >> m) & mask, g & mask);
        for l in 0..p.big_n() {
            let cl = if parity(h & l) { fp61_neg(coef) } else { coef };
            let (am, om) = (&a[l * nn..(l + 1) * nn], &mut out[l * nn..(l + 1) * nn]);
            for r in 0..n {
                let c = if parity(i & r) { fp61_neg(cl) } else { cl };
                let (src, dst) = (&am[(r ^ j) * n..((r ^ j) + 1) * n], &mut om[r * n..(r + 1) * n]);
                for s in 0..n {
                    dst[s] = fp61_add(dst[s], fp61_mul(src[s], c));
                }
            }
        }
    }
}

/// `out[l] += x[l] y[l]` for every slot (lazy reduction: 32 products per `u128` accumulator).
pub fn batch_mm_acc(n: usize, x: &[u64], y: &[u64], out: &mut [u64]) {
    let nn = n * n;
    let slots = x.len() / nn;
    let mut acc = vec![0u128; n];
    for l in 0..slots {
        let (xm, ym, om) = (&x[l * nn..(l + 1) * nn], &y[l * nn..(l + 1) * nn], &mut out[l * nn..(l + 1) * nn]);
        for r in 0..n {
            let orow = &mut om[r * n..(r + 1) * n];
            let mut k0 = 0;
            while k0 < n {
                let k1 = (k0 + 32).min(n);
                acc.iter_mut().for_each(|a| *a = 0);
                for k in k0..k1 {
                    let xv = xm[r * n + k] as u128;
                    let yr = &ym[k * n..(k + 1) * n];
                    for s in 0..n {
                        acc[s] += xv * yr[s] as u128;
                    }
                }
                for s in 0..n {
                    orow[s] = fp61_add(orow[s], fp61_reduce128(acc[s]));
                }
                k0 = k1;
            }
        }
    }
}

// ------------------------------------------------------------------------------------------------------
// Sharing an ordered sparse product
// ------------------------------------------------------------------------------------------------------

/// The terms of `e e'` (at most `t^2`), repeated positions merged: `(position, value)` sorted by position.
pub fn ordered_product_points(p: &Params, e: &Sparse, f: &Sparse) -> Vec<(usize, u64)> {
    let mut pts = Vec::with_capacity(p.t * p.t);
    for &(g, c) in &e.0 {
        for &(g2, c2) in &f.0 {
            let v = fp61_mul(c, c2);
            pts.push((g ^ g2, if cocycle_neg(p.m, g, g2) { fp61_neg(v) } else { v }));
        }
    }
    pts.sort_unstable_by_key(|&(x, _)| x);
    let mut out: Vec<(usize, u64)> = Vec::with_capacity(pts.len());
    for (x, v) in pts {
        match out.last_mut() {
            Some((y, w)) if *y == x => *w = fp61_add(*w, v),
            _ => out.push((x, v)),
        }
    }
    out
}

/// Points of two sparse products on one domain, repeated positions merged, sorted by position.
pub fn merge_points(a: &[(usize, u64)], b: &[(usize, u64)]) -> Vec<(usize, u64)> {
    let mut pts: Vec<(usize, u64)> = a.iter().chain(b).copied().collect();
    pts.sort_unstable_by_key(|&(x, _)| x);
    let mut out: Vec<(usize, u64)> = Vec::with_capacity(pts.len());
    for (x, v) in pts {
        match out.last_mut() {
            Some((y, w)) if *y == x => *w = fp61_add(*w, v),
            _ => out.push((x, v)),
        }
    }
    out
}

fn splitmix(mut z: u64) -> u64 {
    z = z.wrapping_add(0x9e37_79b9_7f4a_7c15);
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

/// Public batch code for a sum of up to `w = 2 t^2` point functions over `G` (cuckoo hashing, as in the paper's
/// multi-point FSS): every index `x` lies in three distinct buckets out of `B = 3w / 2 = 3 t^2`, a bucket's
/// sub-domain is the sorted list of its indices, and the dealer places each point in one of its three buckets,
/// at most one point per bucket. One point function per bucket over its sub-domain (padded to a power of two)
/// gives the whole sum; full evaluation is about `3 |G|` leaf words plus the scatter.
pub struct Layout {
    pub buckets: usize,
    seed: u64,
    starts: Vec<u32>,
    members: Vec<u32>,
    pub bits: Vec<u8>,
}

impl Layout {
    pub fn hashes(&self, x: usize) -> [usize; 3] {
        let mut out = [usize::MAX; 3];
        let (mut k, mut ctr) = (0, 0u64);
        while k < 3 {
            let b = (splitmix(self.seed ^ ((x as u64) << 8) ^ ctr) % self.buckets as u64) as usize;
            ctr += 1;
            if !out[..k].contains(&b) {
                out[k] = b;
                k += 1;
            }
        }
        out
    }

    pub fn new(p: &Params, seed: u64) -> Self {
        let l = p.len();
        let buckets = (3 * p.t * p.t).max(3);
        let mut me = Self { buckets, seed, starts: vec![0; buckets + 1], members: Vec::new(), bits: Vec::new() };
        // Two passes over the hashes (count, then fill) rather than storing |G| hash triples.
        for x in 0..l {
            for b in me.hashes(x) {
                me.starts[b + 1] += 1;
            }
        }
        for b in 0..buckets {
            me.starts[b + 1] += me.starts[b];
        }
        let mut fill: Vec<u32> = me.starts[..buckets].to_vec();
        me.members = vec![0; 3 * l];
        for x in 0..l {
            for b in me.hashes(x) {
                me.members[fill[b] as usize] = x as u32;
                fill[b] += 1;
            }
        }
        me.bits = (0..buckets)
            .map(|b| {
                let size = (me.starts[b + 1] - me.starts[b]) as usize;
                (size.next_power_of_two().trailing_zeros() as usize).max(VDPF_LEAF_BITS) as u8
            })
            .collect();
        assert!(me.bits.iter().all(|&b| b as usize <= VDPF_MAX_DOMAIN_BITS), "bucket sub-domain beyond the point-function range");
        me
    }

    fn bucket(&self, b: usize) -> &[u32] {
        &self.members[self.starts[b] as usize..self.starts[b + 1] as usize]
    }

    /// Adds bucket-major leaf words (bucket `b`'s members, rounded up to whole leaves, after bucket `b - 1`'s) into
    /// `out` with the partitioned pattern of [`spfss_eval_add`], without the point-function evaluation.
    pub fn scatter_add_for_bench(&self, buf: &[u64], out: &mut [u64]) {
        let shift = (out.len().trailing_zeros() as usize).min(PART_BITS);
        let mut parts: Vec<Vec<(u32, u64)>> = vec![Vec::with_capacity(PART_FLUSH); out.len() >> shift];
        let flush = |part: &mut Vec<(u32, u64)>, out: &mut [u64]| {
            for &(x, v) in part.iter() {
                out[x as usize] = fp61_add(out[x as usize], v);
            }
            part.clear();
        };
        let mut off = 0;
        for b in 0..self.buckets {
            for (&x, &v) in self.bucket(b).iter().zip(&buf[off..]) {
                let part = &mut parts[(x as usize) >> shift];
                part.push((x, v));
                if part.len() == PART_FLUSH {
                    flush(part, out);
                }
            }
            off += self.bucket(b).len().div_ceil(VDPF_LEAF_SLOTS) * VDPF_LEAF_SLOTS;
        }
        for part in parts.iter_mut() {
            flush(part, out);
        }
    }

    /// Leaf words one evaluation of a product computes: each bucket's members, rounded up to whole leaves
    /// (`3 |G|` plus at most 7 per bucket).
    pub fn eval_words(&self) -> usize {
        (0..self.buckets).map(|b| self.bucket(b).len().div_ceil(VDPF_LEAF_SLOTS) * VDPF_LEAF_SLOTS).sum()
    }
}

/// One party's half of a sum of point functions: one key per bucket.
#[derive(Clone, Debug)]
pub struct SpfssHalf {
    pub keys: Vec<VdpfKey>,
}

impl SpfssHalf {
    pub fn bytes(&self) -> usize {
        self.keys.iter().map(|k| VdpfKey::key_bytes(k.domain_bits, k.payload_len)).sum()
    }
}

/// Cuckoo placement failed (probability small at load 2/3 with three hashes); `Gen` is rerun with a fresh seed.
#[derive(Debug)]
pub struct PlacementFailed;

fn spfss_gen(g: &AesGgm, lay: &Layout, points: &[(usize, u64)], prg: &mut CtrPrg) -> Result<(SpfssHalf, SpfssHalf), PlacementFailed> {
    let mut table: Vec<Option<usize>> = vec![None; lay.buckets];
    for it in 0..points.len() {
        let mut cur = it;
        let mut placed = false;
        for _ in 0..1000 {
            let h = lay.hashes(points[cur].0);
            if let Some(&b) = h.iter().find(|&&b| table[b].is_none()) {
                table[b] = Some(cur);
                placed = true;
                break;
            }
            let b = h[(prg.block() % 3) as usize];
            cur = table[b].replace(cur).unwrap();
        }
        if !placed {
            return Err(PlacementFailed);
        }
    }
    let (mut h0, mut h1) = (Vec::with_capacity(lay.buckets), Vec::with_capacity(lay.buckets));
    for b in 0..lay.buckets {
        let (alpha, beta) = match table[b] {
            Some(i) => {
                let (x, v) = points[i];
                (lay.bucket(b).binary_search(&(x as u32)).expect("point lies in its bucket"), v)
            }
            None => (0, 0),
        };
        let (k0, k1) = vdpf_gen(g, lay.bits[b] as usize, alpha, &[beta], prg.seed(), prg.seed());
        h0.push(k0);
        h1.push(k1);
    }
    Ok((SpfssHalf { keys: h0 }, SpfssHalf { keys: h1 }))
}

/// Buffers of [`vdpf1_eval_full`].
#[derive(Default)]
pub struct Vdpf1Scratch {
    seeds: Vec<[u8; 16]>,
    next: Vec<[u8; 16]>,
    ts: Vec<bool>,
    nts: Vec<bool>,
    l: Vec<[u8; 16]>,
    r: Vec<[u8; 16]>,
    blk: Vec<[u8; 16]>,
}

#[inline(always)]
fn u(b: &[u8; 16]) -> u128 {
    u128::from_le_bytes(*b)
}

/// Full-domain evaluation of a scalar-payload [`VdpfKey`] (same keys and output as `vdpf_eval_full_into` with
/// `payload_len = 1`): seeds handled as `u128`, one AES call per level and side, no per-level copies beyond the
/// two AES input buffers.
pub fn vdpf1_eval_full(g: &AesGgm, key: &VdpfKey, out: &mut [u64], sc: &mut Vdpf1Scratch) {
    vdpf1_eval_prefix(g, key, out, sc)
}

/// [`vdpf1_eval_full`] on the first `out.len()` points of the domain only: at each tree level only the nodes whose
/// subtree meets `[0, out.len())` are expanded, so a bucket of `s` indices in a domain padded to `2^bits` costs
/// about `s` leaf words, not `2^bits`.
pub fn vdpf1_eval_prefix(g: &AesGgm, key: &VdpfKey, out: &mut [u64], sc: &mut Vdpf1Scratch) {
    debug_assert_eq!(key.payload_len, 1);
    let depth = key.domain_bits - VDPF_LEAF_BITS;
    let len = out.len();
    assert!(len >= 1 && len <= 1usize << key.domain_bits);
    // Leaves needed at the bottom, and nodes needed at level `lvl` (ceil of the leaf count over the subtree size).
    let leaves_needed = len.div_ceil(VDPF_LEAF_SLOTS);
    let need = |lvl: usize| leaves_needed.div_ceil(1usize << (depth - lvl));
    let Vdpf1Scratch { seeds, next, ts, nts, l, r, blk } = sc;
    seeds.clear();
    seeds.push(key.root_seed);
    ts.clear();
    ts.push(key.party == 1);
    for lvl in 0..depth {
        let cwl = ((key.t_cw_packed >> (2 * lvl)) & 1) != 0;
        let cwr = ((key.t_cw_packed >> (2 * lvl + 1)) & 1) != 0;
        let cws = u(&key.s_cw[lvl]);
        l.clear();
        l.extend_from_slice(seeds);
        r.clear();
        r.extend_from_slice(seeds);
        g.left.encrypt_blocks(l);
        g.right.encrypt_blocks(r);
        next.clear();
        nts.clear();
        let keep = need(lvl + 1);
        for i in 0..seeds.len() {
            let s = u(&seeds[i]);
            let (mut cl, mut cr) = (u(&l[i]) ^ s, u(&r[i]) ^ s);
            let (mut tl, mut tr) = (cl & 1 == 1, cr & 1 == 1);
            cl &= !1;
            cr &= !1;
            if ts[i] {
                cl ^= cws;
                cr ^= cws;
                tl ^= cwl;
                tr ^= cwr;
            }
            next.push(cl.to_le_bytes());
            next.push(cr.to_le_bytes());
            nts.push(tl);
            nts.push(tr);
        }
        next.truncate(keep);
        nts.truncate(keep);
        std::mem::swap(seeds, next);
        std::mem::swap(ts, nts);
    }
    blk.clear();
    for sd in seeds.iter() {
        let s = u(sd);
        for i in 0..VDPF_LEAF_SLOTS as u128 {
            blk.push((s ^ (i << 96)).to_le_bytes());
        }
    }
    l.clear();
    l.extend_from_slice(blk);
    g.leaf.encrypt_blocks(blk);
    let neg = key.party == 1;
    for (leaf, &t) in ts.iter().enumerate() {
        for slot in 0..VDPF_LEAF_SLOTS {
            let x = leaf * VDPF_LEAF_SLOTS + slot;
            if x >= len {
                break;
            }
            let mut v = fp61_reduce128(u(&blk[x]) ^ u(&l[x]));
            if t {
                v = fp61_add(v, key.leaf_cw[slot]);
            }
            out[x] = if neg { fp61_neg(v) } else { v };
        }
    }
}

/// Buffers for [`spfss_eval_add`]. Leaf words are not added straight into the `|G|`-long share: every index
/// receives three words from buckets spread over the whole domain, and those read-modify-writes miss the
/// cache once `|G|` outgrows it. Words are first appended to one stream per `2^PART_BITS`-index (1 MiB) partition
/// (sequential writes), and each partition is then added while it sits in cache.
pub struct EvalScratch {
    sc: Vdpf1Scratch,
    tmp: Vec<u64>,
    parts: Vec<Vec<(u32, u64)>>,
    /// Leaf words produced so far (each bucket's prefix, rounded up to whole leaves).
    pub leaf_words: u64,
}

const PART_BITS: usize = 17;
/// A partition stream is added into the share once it holds this many words, so the streams stay bounded
/// (`|G| / 2^PART_BITS` streams of at most `PART_FLUSH` entries) instead of holding all `3 |G|` words.
const PART_FLUSH: usize = 1 << 12;

impl EvalScratch {
    pub fn new() -> Self {
        Self { sc: Vdpf1Scratch::default(), tmp: Vec::new(), parts: Vec::new(), leaf_words: 0 }
    }
}

impl Default for EvalScratch {
    fn default() -> Self {
        Self::new()
    }
}

/// Full evaluation of one party's half, added into a dense algebra share.
pub fn spfss_eval_add(g: &AesGgm, lay: &Layout, half: &SpfssHalf, out: &mut [u64], es: &mut EvalScratch) {
    let shift = (out.len().trailing_zeros() as usize).min(PART_BITS);
    let nparts = out.len() >> shift;
    es.parts.resize_with(nparts, || Vec::with_capacity(PART_FLUSH));
    let flush = |part: &mut Vec<(u32, u64)>, out: &mut [u64]| {
        for &(x, v) in part.iter() {
            out[x as usize] = fp61_add(out[x as usize], v);
        }
        part.clear();
    };
    for (b, k) in half.keys.iter().enumerate() {
        let members = lay.bucket(b);
        if members.is_empty() {
            continue;
        }
        es.tmp.resize(members.len(), 0);
        vdpf1_eval_prefix(g, k, &mut es.tmp, &mut es.sc);
        es.leaf_words += (members.len().div_ceil(VDPF_LEAF_SLOTS) * VDPF_LEAF_SLOTS) as u64;
        for (&x, &v) in members.iter().zip(es.tmp.iter()) {
            let part = &mut es.parts[(x as usize) >> shift];
            part.push((x, v));
            if part.len() == PART_FLUSH {
                flush(part, out);
            }
        }
    }
    for part in es.parts.iter_mut() {
        flush(part, out);
    }
}

// ------------------------------------------------------------------------------------------------------
// Keys, Gen, Expand
// ------------------------------------------------------------------------------------------------------

/// Public parameters: invertible `Psi(a_b)` (left) and `Psi(a'_b)` (right) for `b = 1 .. c - 1`
/// (`det Psi(a_hat_l) != 0 mod P61` verified on every `n x n` matrix tile!), plus public Fisher–Yates
/// coordinate PRPs destroying subgroup-coset alignment (`F1.3a`).
pub struct Public {
    pub p: Params,
    pub a_left: Vec<Vec<u64>>,
    pub a_right: Vec<Vec<u64>>,
    /// `Psi` of the left `a_b` over the left subgroup alone ([`Params::left_compact`]): one matrix per `(r, i)`.
    pub a_left_compact: Vec<Vec<u64>>,
    /// Optional precomputed Fisher–Yates PRP over the left free subgroup (`cbits <= 21`).
    pub perm_left: Option<Vec<u32>>,
    /// Optional precomputed Fisher–Yates PRP over the right free subgroup (`cbits <= 21`).
    pub perm_right: Option<Vec<u32>>,
    pub layout: Layout,
}

impl Public {
    pub fn new(p: Params, seed: [u8; 16]) -> Self {
        p.validate().expect("matpcg params");
        let mut prg = CtrPrg::new(&seed);
        let pc = p.left_compact();
        let pr_compact = Params::independent(p.m, p.right_free().1, p.c, p.t);
        let (mut a_left, mut a_left_compact) = (Vec::new(), Vec::new());
        for _ in 1..p.c {
            let (u, pac) = loop {
                let cand = uniform_in(&p, p.left_free(), &mut prg);
                let pac = psi(&pc, &p.to_left_compact_dense(&cand));
                if all_matrix_tiles_invertible_fp61(p.n(), &pac) {
                    break (cand, pac);
                }
            };
            a_left_compact.push(pac);
            a_left.push(psi(&p, &u));
        }
        let mut a_right = Vec::with_capacity(p.c - 1);
        for _ in 1..p.c {
            let par = loop {
                let cand = uniform_in(&p, p.right_free(), &mut prg);
                let (rlo, rlen) = p.right_free();
                let mut r_dense = vec![0u64; 1usize << (2 * p.m + rlen)];
                for (c_idx, dst) in r_dense.iter_mut().enumerate() {
                    let g = ((c_idx >> (2 * p.m)) << (rlo + 2 * p.m)) | (c_idx & ((1 << (2 * p.m)) - 1));
                    *dst = cand[g];
                }
                let pr_psi = psi(&pr_compact, &r_dense);
                if all_matrix_tiles_invertible_fp61(p.n(), &pr_psi) {
                    break psi(&p, &cand);
                }
            };
            a_right.push(par);
        }
        let l_cbits = 2 * p.m + p.left_free().1;
        let r_cbits = 2 * p.m + p.right_free().1;
        let perm_left = (l_cbits <= 21).then(|| fisher_yates_prp(1usize << l_cbits, &canonical_prp_seed(l_cbits, p.left_free().0)));
        let perm_right = (r_cbits <= 21).then(|| fisher_yates_prp(1usize << r_cbits, &canonical_prp_seed(r_cbits, p.right_free().0)));
        let layout = Layout::new(&p, prg.block() as u64);
        Self { p, a_left, a_right, a_left_compact, perm_left, perm_right, layout }
    }
    fn al(&self, b: usize) -> Option<&[u64]> {
        if b == 0 { None } else { Some(&self.a_left[b - 1]) }
    }
    fn ar(&self, b: usize) -> Option<&[u64]> {
        if b == 0 { None } else { Some(&self.a_right[b - 1]) }
    }
}

/// One party's half of the cross terms of the pair `lo < hi`: `[b][g]` shares
/// `e_{L,b}^lo e_{R,g}^hi + e_{L,b}^hi e_{R,g}^lo` (`lo` holds key half 0, `hi` half 1).
#[derive(Clone, Debug)]
pub struct PairHalf {
    pub lo: usize,
    pub hi: usize,
    pub products: Vec<Vec<SpfssHalf>>,
}

/// Everything party `id` stores.
#[derive(Clone, Debug)]
pub struct PartyKey {
    pub id: usize,
    pub p: Params,
    pub e_left: Vec<Sparse>,
    pub e_right: Vec<Sparse>,
    /// The two pairs this party is in.
    pub pairs: Vec<PairHalf>,
}

impl PartyKey {
    /// Stored bytes: sparse vectors at 4 + 8 bytes per term, each point-function key as [`VdpfKey::key_bytes`].
    pub fn seed_bytes(&self) -> usize {
        let sparse = (self.e_left.len() + self.e_right.len()) * self.p.t * 12;
        sparse + self.pairs.iter().flat_map(|o| o.products.iter().flatten()).map(|h| h.bytes()).sum::<usize>()
    }

    /// What the dealer sends for one Gen: the left samples and, for each of the two pairs, every
    /// bucket key's root seed and correction words. The right samples are not included (they are sent once per
    /// weight, [`sparse_to_bytes`]); the shapes come from the public parameters.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = vec![self.id as u8];
        out.extend(sparse_to_bytes(&self.e_left));
        for o in &self.pairs {
            out.push(o.lo as u8);
            out.push(o.hi as u8);
            for k in o.products.iter().flatten().flat_map(|h| &h.keys) {
                out.extend_from_slice(&k.root_seed);
                out.extend(k.cw_bytes());
            }
        }
        out
    }

    /// Parses [`Self::to_bytes`] against the public layout; `None` on any length or range mismatch.
    pub fn from_bytes(pb: &Public, e_right: Vec<Sparse>, b: &[u8]) -> Option<Self> {
        let p = pb.p;
        let id = *b.first()? as usize;
        if id > 2 || e_right.len() != p.c {
            return None;
        }
        let (e_left, mut off) = sparse_from_bytes(&p, &b[1..])?;
        off += 1;
        let mut pairs = Vec::with_capacity(2);
        for _ in 0..2 {
            let (lo, hi) = (*b.get(off)? as usize, *b.get(off + 1)? as usize);
            off += 2;
            if hi > 2 || lo >= hi || (lo != id && hi != id) {
                return None;
            }
            let party = u8::from(hi == id);
            let mut products = Vec::with_capacity(p.c);
            for _ in 0..p.c {
                let mut row = Vec::with_capacity(p.c);
                for _ in 0..p.c {
                    let mut keys = Vec::with_capacity(pb.layout.buckets);
                    for bk in 0..pb.layout.buckets {
                        let bits = pb.layout.bits[bk] as usize;
                        let cw_len = VdpfKey::key_bytes(bits, 1) - 16;
                        let root: [u8; 16] = b.get(off..off + 16)?.try_into().ok()?;
                        keys.push(VdpfKey::from_cw_bytes(bits, 1, party, root, b.get(off + 16..off + 16 + cw_len)?)?);
                        off += 16 + cw_len;
                    }
                    row.push(SpfssHalf { keys });
                }
                products.push(row);
            }
            pairs.push(PairHalf { lo, hi, products });
        }
        (off == b.len()).then_some(Self { id, p, e_left, e_right, pairs })
    }
}

/// `c` sparse elements as `(u32 index, u64 coefficient)` pairs.
pub fn sparse_to_bytes(es: &[Sparse]) -> Vec<u8> {
    let mut out = Vec::new();
    for e in es {
        for &(x, v) in &e.0 {
            out.extend_from_slice(&(x as u32).to_le_bytes());
            out.extend_from_slice(&v.to_le_bytes());
        }
    }
    out
}

/// Parses `c` weight-`t` sparse elements from the front of `b`; returns them and the bytes read. Refuses an index
/// outside `G` or a coefficient that is zero or not canonical.
pub fn sparse_from_bytes(p: &Params, b: &[u8]) -> Option<(Vec<Sparse>, usize)> {
    let need = p.c * p.t * 12;
    let b = b.get(..need)?;
    let mut es = Vec::with_capacity(p.c);
    for e in b.chunks(p.t * 12) {
        let mut terms = Vec::with_capacity(p.t);
        for term in e.chunks(12) {
            let x = u32::from_le_bytes(term[..4].try_into().ok()?) as usize;
            let v = u64::from_le_bytes(term[4..].try_into().ok()?);
            if x >= p.len() || v == 0 || v >= P61 {
                return None;
            }
            terms.push((x, v));
        }
        es.push(Sparse(terms));
    }
    Some((es, need))
}

/// Right samples (`e_{R,0..c-1}` per party): in the fixed-weight layout these define the weight mask `B` and
/// are reused by every [`gen3_with_right`] call for that weight.
pub fn sample_right(p: &Params, seed: [u8; 16]) -> [Vec<Sparse>; 3] {
    let mut prg = CtrPrg::new(&seed);
    std::array::from_fn(|_| (0..p.c).map(|_| Sparse::regular_in(p, p.right_free(), &mut prg)).collect())
}

/// Trusted dealer for one batch of `N` three-party matrix triples with fresh left and right samples.
pub fn gen3(pb: &Public, dealer_seed: [u8; 16]) -> Result<[PartyKey; 3], PlacementFailed> {
    let mut prg = CtrPrg::new(&dealer_seed);
    let right = sample_right(&pb.p, prg.seed());
    gen3_with_right(pb, &right, prg.seed())
}

/// Trusted dealer: fresh left samples, the given right samples, fresh point-function keys for every ordered
/// sparse product.
pub fn gen3_with_right(pb: &Public, er: &[Vec<Sparse>; 3], dealer_seed: [u8; 16]) -> Result<[PartyKey; 3], PlacementFailed> {
    let p = &pb.p;
    let g = AesGgm::new();
    let mut prg = CtrPrg::new(&dealer_seed);
    let el: Vec<Vec<Sparse>> = (0..3)
        .map(|_| {
            (0..p.c)
                .map(|_| Sparse::permuted_in(p, p.left_free(), pb.perm_left.as_deref(), &mut prg))
                .collect()
        })
        .collect();
    let mut keys: Vec<PartyKey> =
        (0..3).map(|id| PartyKey { id, p: *p, e_left: el[id].clone(), e_right: er[id].clone(), pairs: Vec::new() }).collect();
    for (lo, hi) in [(0, 1), (0, 2), (1, 2)] {
        let (mut hl, mut hh) = (Vec::new(), Vec::new());
        for b in 0..p.c {
            let (mut rl, mut rh) = (Vec::new(), Vec::new());
            for gg in 0..p.c {
                let pts = merge_points(&ordered_product_points(p, &el[lo][b], &er[hi][gg]), &ordered_product_points(p, &el[hi][b], &er[lo][gg]));
                let (k0, k1) = spfss_gen(&g, &pb.layout, &pts, &mut prg)?;
                rl.push(k0);
                rh.push(k1);
            }
            hl.push(rl);
            hh.push(rh);
        }
        keys[lo].pairs.push(PairHalf { lo, hi, products: hl });
        keys[hi].pairs.push(PairHalf { lo, hi, products: hh });
    }
    let [a, b, c]: [PartyKey; 3] = keys.try_into().unwrap();
    Ok([a, b, c])
}

/// One party's `N` matrix triples: `Psi`-domain `A_p`, `B_p`, `C_p`.
pub struct TripleShares {
    pub a: Vec<u64>,
    pub b: Vec<u64>,
    pub c: Vec<u64>,
}

/// Time split of one expansion (seconds).
#[derive(Clone, Copy, Debug, Default)]
pub struct ExpandTimes {
    pub sparse_dense: f64,
    pub spfss: f64,
    pub psi: f64,
    pub matmul: f64,
}

/// `Psi(x_L) = sum_b Psi(a_b) Psi(e_b)`.
pub fn left_value(pb: &Public, e: &[Sparse]) -> Vec<u64> {
    let p = &pb.p;
    let mut out = psi(p, &sparse_dense_vec(p, &e[0]));
    for b in 1..p.c {
        dense_times_sparse(p, pb.al(b).unwrap(), &e[b], &mut out);
    }
    out
}

/// `Psi(x_R) = sum_b Psi(e_b) Psi(a_b)`.
pub fn right_value(pb: &Public, e: &[Sparse]) -> Vec<u64> {
    let p = &pb.p;
    let mut out = psi(p, &sparse_dense_vec(p, &e[0]));
    for b in 1..p.c {
        sparse_times_dense(p, &e[b], pb.ar(b).unwrap(), &mut out);
    }
    out
}

fn sparse_dense_vec(p: &Params, e: &Sparse) -> Vec<u64> {
    let mut v = vec![0u64; p.len()];
    for &(g, c) in &e.0 {
        v[g] = fp61_add(v[g], c);
    }
    v
}

/// Party `key.id`'s triples.
pub fn expand(pb: &Public, key: &PartyKey, times: &mut ExpandTimes) -> TripleShares {
    let p = &pb.p;
    let g = AesGgm::new();
    let now = std::time::Instant::now;
    let t0 = now();
    let a = left_value(pb, &key.e_left);
    let b = right_value(pb, &key.e_right);
    times.sparse_dense += t0.elapsed().as_secs_f64();
    let t0 = now();
    let mut c = vec![0u64; p.len()];
    batch_mm_acc(p.n(), &a, &b, &mut c);
    times.matmul += t0.elapsed().as_secs_f64();
    // The public a_b, a'_g are the same for both pairs, so the two halves are summed per (b, g) before Psi and the
    // public multiplications: c^2 - 1 products per party, not 2 (c^2 - 1).
    let mut es = EvalScratch::new();
    let mut sum = vec![0u64; p.len()];
    let mut inner = vec![0u64; p.len()];
    for bi in 0..p.c {
        inner.iter_mut().for_each(|v| *v = 0);
        for gi in 0..p.c {
            let t0 = now();
            sum.iter_mut().for_each(|v| *v = 0);
            for o in &key.pairs {
                spfss_eval_add(&g, &pb.layout, &o.products[bi][gi], &mut sum, &mut es);
            }
            times.spfss += t0.elapsed().as_secs_f64();
            let t0 = now();
            let ps = psi(p, &sum);
            times.psi += t0.elapsed().as_secs_f64();
            let t0 = now();
            match pb.ar(gi) {
                None => inner.iter_mut().zip(&ps).for_each(|(d, s)| *d = fp61_add(*d, *s)),
                Some(ag) => batch_mm_acc(p.n(), &ps, ag, &mut inner),
            }
            times.matmul += t0.elapsed().as_secs_f64();
        }
        let t0 = now();
        match pb.al(bi) {
            None => c.iter_mut().zip(&inner).for_each(|(d, s)| *d = fp61_add(*d, *s)),
            Some(ab) => batch_mm_acc(p.n(), ab, &inner, &mut c),
        }
        times.matmul += t0.elapsed().as_secs_f64();
    }
    TripleShares { a, b, c }
}

/// `out[l] += x[l] y[l]` for `x[l]` with `rows` rows and `y[l]` square (`n x n`); lazy reduction as in
/// [`batch_mm_acc`]. `x_of(l)` and `y_of(l)` give each slot's operands.
pub fn rows_mm_acc<'a>(rows: usize, n: usize, slots: usize, x_of: impl Fn(usize) -> &'a [u64], y_of: impl Fn(usize) -> &'a [u64], out: &mut [u64]) {
    let mut acc = vec![0u128; n];
    for l in 0..slots {
        let (xm, ym) = (x_of(l), y_of(l));
        let om = &mut out[l * rows * n..(l + 1) * rows * n];
        for r in 0..rows {
            let orow = &mut om[r * n..(r + 1) * n];
            let mut k0 = 0;
            while k0 < n {
                let k1 = (k0 + 32).min(n);
                acc.iter_mut().for_each(|a| *a = 0);
                for k in k0..k1 {
                    let xv = xm[r * n + k] as u128;
                    let yr = &ym[k * n..(k + 1) * n];
                    for s in 0..n {
                        acc[s] += xv * yr[s] as u128;
                    }
                }
                for s in 0..n {
                    orow[s] = fp61_add(orow[s], fp61_reduce128(acc[s]));
                }
                k0 = k1;
            }
        }
    }
}

/// One party's correlation in the weight layout, restricted to the first `rows` rows of every slot (the
/// token rows of a batch): `a[(r, i)]` is `rows x n`, `c[(r, i, j)]` is `rows x n`, slot-major.
pub struct WeightTriples {
    pub rows: usize,
    pub a: Vec<u64>,
    pub c: Vec<u64>,
}

/// The first `rows` rows of `A_p = Psi(x_L^p)` in the weight layout, one `rows x n` block per `(r, i)`, formed in
/// the left sample's own subgroup. The dealer uses it to authenticate `A = sum_p A_p`.
pub fn left_rows(pb: &Public, e_left: &[Sparse], rows: usize) -> Vec<u64> {
    let p = &pb.p;
    let (n, nn) = (p.n(), p.n() * p.n());
    let pc = p.left_compact();
    let to_c = |e: &Sparse| Sparse(e.0.iter().map(|&(x, v)| (p.to_left_compact(x), v)).collect());
    let mut a_c = psi(&pc, &sparse_dense_vec(&pc, &to_c(&e_left[0])));
    for b in 1..p.c {
        dense_times_sparse(&pc, &pb.a_left_compact[b - 1], &to_c(&e_left[b]), &mut a_c);
    }
    (0..pc.big_n()).flat_map(|l| a_c[l * nn..l * nn + rows * n].to_vec()).collect()
}

/// Expansion in the weight layout. `b_p` is this party's `Psi(x_R)` ([`right_value`]), computed once per weight.
/// `A_p` is formed in the left subgroup alone, and every dense product is taken over the `rows` live rows:
/// `R C = sum_g (sum_b (R a_b) Psi(S_bg)) a'_g + (R A_p) B_p`, which is `c^2` products of `rows x n` by `n x n`.
pub fn expand_weights(pb: &Public, key: &PartyKey, b_p: &[u64], rows: usize, times: &mut ExpandTimes) -> WeightTriples {
    let p = &pb.p;
    assert!(p.split.is_some() && rows <= p.n());
    let (n, nn) = (p.n(), p.n() * p.n());
    let pc = p.left_compact();
    let ej = p.split.unwrap().0;
    let lslot = |l: usize| l >> ej; // full slot -> left compact slot
    let g = AesGgm::new();
    let now = std::time::Instant::now;
    let t0 = now();
    let ra = left_rows(pb, &key.e_left, rows);
    // Row-restricted left multipliers R a_b.
    let ral: Vec<Vec<u64>> = pb.a_left_compact.iter().map(|al| (0..pc.big_n()).flat_map(|l| al[l * nn..l * nn + rows * n].to_vec()).collect()).collect();
    times.sparse_dense += t0.elapsed().as_secs_f64();
    let slots = p.big_n();
    let rn = rows * n;
    let mut u: Vec<Vec<u64>> = (0..p.c).map(|_| vec![0u64; slots * rn]).collect();
    let mut es = EvalScratch::new();
    let mut sum = vec![0u64; p.len()];
    for bi in 0..p.c {
        for gi in 0..p.c {
            let t0 = now();
            sum.iter_mut().for_each(|v| *v = 0);
            for o in &key.pairs {
                spfss_eval_add(&g, &pb.layout, &o.products[bi][gi], &mut sum, &mut es);
            }
            times.spfss += t0.elapsed().as_secs_f64();
            let t0 = now();
            let ps = psi(p, &sum);
            times.psi += t0.elapsed().as_secs_f64();
            let t0 = now();
            if bi == 0 {
                for l in 0..slots {
                    let (dst, src) = (&mut u[gi][l * rn..(l + 1) * rn], &ps[l * nn..l * nn + rn]);
                    dst.iter_mut().zip(src).for_each(|(d, s)| *d = fp61_add(*d, *s));
                }
            } else {
                let x = &ral[bi - 1];
                rows_mm_acc(rows, n, slots, |l| &x[lslot(l) * rn..(lslot(l) + 1) * rn], |l| &ps[l * nn..(l + 1) * nn], &mut u[gi]);
            }
            times.matmul += t0.elapsed().as_secs_f64();
        }
    }
    let t0 = now();
    let mut c = std::mem::take(&mut u[0]);
    for gi in 1..p.c {
        let (ug, ar) = (&u[gi], &pb.a_right[gi - 1]);
        rows_mm_acc(rows, n, slots, |l| &ug[l * rn..(l + 1) * rn], |l| &ar[l * nn..(l + 1) * nn], &mut c);
    }
    rows_mm_acc(rows, n, slots, |l| &ra[lslot(l) * rn..(lslot(l) + 1) * rn], |l| &b_p[l * nn..(l + 1) * nn], &mut c);
    times.matmul += t0.elapsed().as_secs_f64();
    WeightTriples { rows, a: ra, c }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn rand_vec(prg: &mut CtrPrg, n: usize) -> Vec<u64> {
        (0..n).map(|_| prg.fp()).collect()
    }

    fn mm(n: usize, x: &[u64], y: &[u64]) -> Vec<u64> {
        let mut out = vec![0u64; x.len()];
        batch_mm_acc(n, x, y, &mut out);
        out
    }

    fn naive_mm(n: usize, x: &[u64], y: &[u64]) -> Vec<u64> {
        let nn = n * n;
        let mut out = vec![0u64; x.len()];
        for l in 0..x.len() / nn {
            for r in 0..n {
                for s in 0..n {
                    let mut acc = 0;
                    for k in 0..n {
                        acc = fp61_add(acc, fp61_mul(x[l * nn + r * n + k], y[l * nn + k * n + s]));
                    }
                    out[l * nn + r * n + s] = acc;
                }
            }
        }
        out
    }

    #[test]
    fn lazy_batch_matmul_matches_reduced_per_term_at_extremes() {
        let n = 64;
        let x = vec![P61 - 1; 2 * n * n];
        let mut prg = CtrPrg::new(&[1; 16]);
        let y: Vec<u64> = (0..2 * n * n).map(|k| if k % 3 == 0 { P61 - 1 } else { prg.fp() }).collect();
        assert_eq!(mm(n, &x, &y), naive_mm(n, &x, &y));
    }

    #[test]
    fn psi_is_multiplicative() {
        let mut prg = CtrPrg::new(&[2; 16]);
        for p in [Params::independent(1, 1, 2, 1), Params::independent(2, 1, 2, 1), Params::independent(2, 2, 2, 1)] {
            let (x, y) = (rand_vec(&mut prg, p.len()), rand_vec(&mut prg, p.len()));
            assert_eq!(psi(&p, &twisted_mul_dense(&p, &x, &y)), naive_mm(p.n(), &psi(&p, &x), &psi(&p, &y)), "{p:?}");
            assert_eq!(psi_inv(&p, &psi(&p, &x)), x);
        }
    }

    #[test]
    fn product_is_noncommutative_and_cocycle_is_needed() {
        // With the sign dropped the map is not a homomorphism: the twist is what makes the algebra M_n^N.
        let p = Params::independent(2, 1, 2, 1);
        let mut prg = CtrPrg::new(&[3; 16]);
        let (x, y) = (rand_vec(&mut prg, p.len()), rand_vec(&mut prg, p.len()));
        assert_ne!(twisted_mul_dense(&p, &x, &y), twisted_mul_dense(&p, &y, &x));
        let l = p.len();
        let mut untwisted = vec![0u64; l];
        for g in 0..l {
            for g2 in 0..l {
                untwisted[g ^ g2] = fp61_add(untwisted[g ^ g2], fp61_mul(x[g], y[g2]));
            }
        }
        assert_ne!(psi(&p, &untwisted), naive_mm(p.n(), &psi(&p, &x), &psi(&p, &y)));
    }

    #[test]
    fn sparse_dense_products_match_psi_of_twisted_product() {
        let p = Params::independent(2, 2, 2, 4);
        let mut prg = CtrPrg::new(&[4; 16]);
        let a = rand_vec(&mut prg, p.len());
        let e = Sparse::regular(&p, &mut prg);
        let ed = sparse_dense_vec(&p, &e);
        let (pa, pe) = (psi(&p, &a), psi(&p, &ed));
        let mut l = vec![0u64; p.len()];
        dense_times_sparse(&p, &pa, &e, &mut l);
        assert_eq!(l, naive_mm(p.n(), &pa, &pe));
        let mut r = vec![0u64; p.len()];
        sparse_times_dense(&p, &e, &pa, &mut r);
        assert_eq!(r, naive_mm(p.n(), &pe, &pa));
    }

    #[test]
    fn scalar_vdpf_evaluation_matches_the_generic_one() {
        let g = AesGgm::new();
        let mut prg = CtrPrg::new(&[12; 16]);
        let mut sc = Vdpf1Scratch::default();
        for (bits, reps) in [(3usize, 6), (4, 6), (7, 6), (10, 6), (21, 1)] {
            // 2^21: 18 tree levels, so control-bit corrections past bit 32 of t_cw_packed.
            for _ in 0..reps {
                let alpha = (prg.block() as usize) & ((1 << bits) - 1);
                let (k0, k1) = vdpf_gen(&g, bits, alpha, &[prg.fp()], prg.seed(), prg.seed());
                for k in [&k0, &k1] {
                    let mut out = vec![0u64; 1 << bits];
                    vdpf1_eval_full(&g, k, &mut out, &mut sc);
                    let full = crate::aes_ggm::vdpf_eval_full(&g, k);
                    assert_eq!(out, full, "bits {bits}");
                    // Prefixes that end inside a leaf, on a leaf boundary, and one short of the domain.
                    for len in [1usize, 5, 8, 9, (1 << bits) / 3 + 1, (1 << bits) - 1] {
                        let len = len.clamp(1, 1 << bits);
                        let mut pre = vec![0u64; len];
                        vdpf1_eval_prefix(&g, k, &mut pre, &mut sc);
                        assert_eq!(pre[..], full[..len], "bits {bits} len {len}");
                    }
                }
            }
        }
    }

    #[test]
    fn spfss_sums_correctly_across_partitions_and_early_flushes() {
        // |G| = 2^21: sixteen 2^17-index partitions, each stream reaching PART_FLUSH many times; the points
        // straddle the halves of the domain.
        let p = Params::independent(4, 13, 2, 16);
        let g = AesGgm::new();
        let mut prg = CtrPrg::new(&[13; 16]);
        let (e, f) = (Sparse::regular(&p, &mut prg), Sparse::regular(&p, &mut prg));
        let pts = ordered_product_points(&p, &e, &f);
        assert!(pts.iter().any(|&(x, _)| x >> 20 == 0) && pts.iter().any(|&(x, _)| x >> 20 == 1));
        let lay = Layout::new(&p, 21);
        let (h0, h1) = spfss_gen(&g, &lay, &pts, &mut prg).unwrap();
        let mut s = vec![0u64; p.len()];
        let mut es = EvalScratch::new();
        spfss_eval_add(&g, &lay, &h0, &mut s, &mut es);
        spfss_eval_add(&g, &lay, &h1, &mut s, &mut es);
        // Only the members' prefixes were evaluated: 3 |G| plus leaf rounding, not the padded 2^bits per bucket.
        let padded: u64 = lay.bits.iter().map(|&b| 1u64 << b).sum();
        assert_eq!(es.leaf_words, 2 * lay.eval_words() as u64);
        assert!(lay.eval_words() as u64 <= 3 * p.len() as u64 + 7 * lay.buckets as u64);
        assert!(es.leaf_words < 2 * padded * 3 / 4, "{} of {}", es.leaf_words, 2 * padded);
        let mut want = vec![0u64; p.len()];
        for &(x, v) in &pts {
            want[x] = v;
        }
        assert_eq!(s, want);
    }

    #[test]
    fn spfss_shares_sum_to_the_ordered_sparse_product() {
        let p = Params::independent(2, 3, 2, 4);
        let g = AesGgm::new();
        let mut prg = CtrPrg::new(&[5; 16]);
        let (e, f) = (Sparse::regular(&p, &mut prg), Sparse::regular(&p, &mut prg));
        let lay = Layout::new(&p, 11);
        let (h0, h1) = spfss_gen(&g, &lay, &ordered_product_points(&p, &e, &f), &mut prg).unwrap();
        let (mut s0, mut s1) = (vec![0u64; p.len()], vec![0u64; p.len()]);
        let mut es = EvalScratch::new();
        spfss_eval_add(&g, &lay, &h0, &mut s0, &mut es);
        spfss_eval_add(&g, &lay, &h1, &mut s1, &mut es);
        let sum: Vec<u64> = s0.iter().zip(&s1).map(|(a, b)| fp61_add(*a, *b)).collect();
        assert_eq!(sum, twisted_mul_dense(&p, &sparse_dense_vec(&p, &e), &sparse_dense_vec(&p, &f)));
    }

    #[test]
    fn three_party_triples_multiply_slotwise() {
        for p in [Params::independent(2, 3, 2, 4), Params::independent(3, 2, 3, 8)] {
            let pb = Public::new(p, [9; 16]);
            let keys = gen3(&pb, [7; 16]).unwrap();
            let mut tm = ExpandTimes::default();
            let sh: Vec<TripleShares> = keys.iter().map(|k| expand(&pb, k, &mut tm)).collect();
            let sum = |f: fn(&TripleShares) -> &Vec<u64>| -> Vec<u64> {
                (0..p.len()).map(|k| sh.iter().fold(0, |acc, s| fp61_add(acc, f(s)[k]))).collect()
            };
            let (a, b, c) = (sum(|s| &s.a), sum(|s| &s.b), sum(|s| &s.c));
            assert_eq!(c, naive_mm(p.n(), &a, &b), "{p:?}");
        }
    }

    #[test]
    fn weight_layout_shares_masks_across_slots_and_seeds() {
        // e_j = 2 column-block bits, e_i = 1 inner-slice bit, e_r = 1 batch bit: slot (r, i, j) must hold
        // A_{r,i} B_{i,j}, and a second Gen with the same right samples must give the same B with a fresh A.
        let p = Params::weights(2, 2, 1, 1, 2, 4);
        let pb = Public::new(p, [9; 16]);
        let right = sample_right(&p, [3; 16]);
        let nn = p.n() * p.n();
        let idx = |r: usize, i: usize, j: usize| (r << 3) | (i << 2) | j;
        let (mut bs, mut as_) = (Vec::new(), Vec::new());
        for seed in [[7u8; 16], [8; 16]] {
            let keys = gen3_with_right(&pb, &right, seed).unwrap();
            let mut tm = ExpandTimes::default();
            let sh: Vec<TripleShares> = keys.iter().map(|k| expand(&pb, k, &mut tm)).collect();
            let sum = |f: fn(&TripleShares) -> &Vec<u64>| -> Vec<u64> {
                (0..p.len()).map(|k| sh.iter().fold(0, |acc, s| fp61_add(acc, f(s)[k]))).collect()
            };
            let (a, b, c) = (sum(|s| &s.a), sum(|s| &s.b), sum(|s| &s.c));
            assert_eq!(c, naive_mm(p.n(), &a, &b));
            let slot = |v: &Vec<u64>, l: usize| v[l * nn..(l + 1) * nn].to_vec();
            for r in 0..2 {
                for i in 0..2 {
                    for j in 0..4 {
                        assert_eq!(slot(&a, idx(r, i, j)), slot(&a, idx(r, i, 0)), "A varies across column blocks");
                        assert_eq!(slot(&b, idx(r, i, j)), slot(&b, idx(0, i, j)), "B varies across batch slots");
                    }
                }
            }
            assert_ne!(slot(&a, idx(1, 0, 0)), slot(&a, idx(0, 0, 0)));
            assert_ne!(slot(&a, idx(0, 1, 0)), slot(&a, idx(0, 0, 0)));
            assert_ne!(slot(&b, idx(0, 1, 0)), slot(&b, idx(0, 0, 0)));
            assert_ne!(slot(&b, idx(0, 0, 1)), slot(&b, idx(0, 0, 0)));
            bs.push(b);
            as_.push(a);
        }
        assert_eq!(bs[0], bs[1], "the weight mask must not change between seeds");
        assert_ne!(as_[0], as_[1]);
    }

    #[test]
    fn keys_survive_serialization_and_reject_truncation() {
        let p = Params::weights(2, 2, 1, 0, 2, 4);
        let pb = Public::new(p, [4; 16]);
        let right = sample_right(&p, [5; 16]);
        let keys = gen3_with_right(&pb, &right, [6; 16]).unwrap();
        let bv = right_value(&pb, &keys[2].e_right);
        let rb = sparse_to_bytes(&right[2]);
        let (er, used) = sparse_from_bytes(&p, &rb).unwrap();
        assert_eq!(used, rb.len());
        let bytes = keys[2].to_bytes();
        let back = PartyKey::from_bytes(&pb, er.clone(), &bytes).unwrap();
        let mut tm = ExpandTimes::default();
        let (w0, w1) = (expand_weights(&pb, &keys[2], &bv, 3, &mut tm), expand_weights(&pb, &back, &bv, 3, &mut tm));
        assert_eq!((w0.a, w0.c), (w1.a, w1.c));
        assert!(PartyKey::from_bytes(&pb, er.clone(), &bytes[..bytes.len() - 1]).is_none());
        let mut extra = bytes.clone();
        extra.push(0);
        assert!(PartyKey::from_bytes(&pb, er, &extra).is_none());
    }

    #[test]
    fn row_restricted_weight_expansion_equals_generic_expansion() {
        for (p, rows) in [(Params::weights(2, 2, 1, 1, 2, 4), 3), (Params::weights(3, 1, 2, 0, 3, 8), 8), (Params::weights(3, 2, 1, 0, 2, 8), 5)] {
            let pb = Public::new(p, [4; 16]);
            let right = sample_right(&p, [5; 16]);
            let keys = gen3_with_right(&pb, &right, [6; 16]).unwrap();
            let (n, nn) = (p.n(), p.n() * p.n());
            let ej = p.split.unwrap().0;
            for k in &keys {
                let mut tm = ExpandTimes::default();
                let full = expand(&pb, k, &mut tm);
                let w = expand_weights(&pb, k, &right_value(&pb, &k.e_right), rows, &mut tm);
                for l in 0..p.big_n() {
                    assert_eq!(&w.c[l * rows * n..(l + 1) * rows * n], &full.c[l * nn..l * nn + rows * n], "C rows, slot {l}, {p:?}");
                    let lc = l >> ej;
                    assert_eq!(&w.a[lc * rows * n..(lc + 1) * rows * n], &full.a[l * nn..l * nn + rows * n], "A rows, slot {l}");
                }
            }
        }
    }

    #[test]
    fn public_matrix_tiles_are_all_invertible_and_singular_rejected() {
        for p in [Params::independent(2, 3, 3, 4), Params::weights(2, 2, 1, 1, 2, 4)] {
            let pb = Public::new(p, [42; 16]);
            for al in &pb.a_left {
                assert!(all_matrix_tiles_invertible_fp61(p.n(), al), "left multiplier tile singular");
            }
            for ar in &pb.a_right {
                assert!(all_matrix_tiles_invertible_fp61(p.n(), ar), "right multiplier tile singular");
            }
        }
        // Negative check: zeroing one row in one tile makes determinant 0 and is rejected.
        let p = Params::independent(2, 1, 2, 2);
        let pb = Public::new(p, [43; 16]);
        let mut bad = pb.a_left[0].clone();
        let n = p.n();
        for c in 0..n {
            bad[n * n + 2 * n + c] = 0;
        }
        assert!(!all_matrix_tiles_invertible_fp61(n, &bad));
    }

    #[test]
    fn fisher_yates_permuted_sparse_shatters_subgroup_coset_annihilator() {
        // Verify that Fisher-Yates PRP is a true bijection and scatters block indices across cosets
        // so the TATTLER2 F1.3a subgroup annihilator K^\perp no longer collapses block bits 1..b-1.
        let p = Params::independent(2, 4, 2, 4); // |G| = 2^8 = 256, t = 4, b = 6
        let perm = fisher_yates_prp(p.len(), &canonical_prp_seed(p.bits(), 0));
        let mut sorted = perm.clone();
        sorted.sort_unstable();
        assert_eq!(sorted, (0..p.len() as u32).collect::<Vec<_>>(), "Fisher-Yates must be a bijection");

        // Compare K^\perp = {(v << 6) | c : v < 4, c < 2} WHT evaluations of two vectors that share
        // the exact same block LSBs (alpha_{u, 0}) and weights, differing ONLY in higher block bit r = 2!
        let b = 6usize;
        let weights = [17u64, 93, 1021, 55555];
        let base_offs = [0b00_0001usize, 0b00_0000, 0b00_0001, 0b00_0000];
        let alt_offs = [0b00_0101usize, 0b00_0100, 0b00_0101, 0b00_0100]; // same bit 0, flipped bit 2!
        let eval_k_perp = |use_prp: bool, offs: &[usize; 4]| -> Vec<u64> {
            let idxs: Vec<usize> = (0..4)
                .map(|u| {
                    let raw = (u << b) | offs[u];
                    if use_prp { perm[raw] as usize } else { raw }
                })
                .collect();
            let mut out = Vec::with_capacity(8);
            for v in 0..4usize {
                for c in 0..2usize {
                    let k = (v << b) | c;
                    let mut sum = 0u64;
                    for u in 0..4 {
                        let sign_neg = ((k & idxs[u]).count_ones() & 1) == 1;
                        sum = if sign_neg { fp61_sub(sum, weights[u]) } else { fp61_add(sum, weights[u]) };
                    }
                    out.push(sum);
                }
            }
            out
        };
        // Unpermuted coset blocks collapse identically on K^\perp (the F1.3a vulnerability):
        assert_eq!(eval_k_perp(false, &base_offs), eval_k_perp(false, &alt_offs));
        // Fisher-Yates permuted coordinates break K^\perp invariance!
        assert_ne!(eval_k_perp(true, &base_offs), eval_k_perp(true, &alt_offs));
    }
}
