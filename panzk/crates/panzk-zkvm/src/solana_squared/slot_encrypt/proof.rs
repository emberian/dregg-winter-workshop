// SPDX-License-Identifier: AGPL-3.0-or-later
//! Proof that registered slot pairs are well formed under the sum-of-3-ternaries
//! mask distribution.
//!
//! Statement, for public pairs (a_0, b_0)..(a_(E-1), b_(E-1)) in R_q^K x R_q^K
//! (a member's slot pairs of an epoch): for every slot s < E there are ternary
//! vectors x_(s,1), x_(s,2), x_(s,3), x'_(s,1), x'_(s,2), x'_(s,3), y_s, y'_s
//! with every coefficient in {-1, 0, 1} such that
//!   a_s = A^T (x_(s,1) + x_(s,2) + x_(s,3)) + (x'_(s,1) + x'_(s,2) + x'_(s,3))
//!   b_s = A^T y_s + y'_s.
//! The bounds are exact (zero norm slack): ||x_s||_inf <= 3, ||x'_s||_inf <= 3,
//! ||y_s||_inf <= 1, ||y'_s||_inf <= 1, so ||z||_inf <= 4 and ||u - A^T z||_inf <= 4.
//!
//! The proof is an interleaved Reed-Solomon proof with Merkle-committed
//! columns (Ligero, eprint 2022/1608), laid out by slot on a subgroup S of
//! order `ell` so that the final error component of each column need not be
//! committed. For slot s, the 6m witness rows hold
//!   (x_(s,1), x_(s,2), x_(s,3), x'_(s,1), x'_(s,2), y_s)
//! as the values at zeta^s in S of polynomials p_r of degree below k = ell + t;
//! the other t coefficients are random. At an opened column eta, the two
//! remaining ternary error vectors are computed linearly from the public pairs
//! and the opened column:
//!   e_a(eta) = A_pub(eta) - A^T (u_0(eta) + u_1(eta) + u_2(eta)) - u_3(eta) - u_4(eta)
//!   e_b(eta) = B_pub(eta) - A^T u_5(eta).
//!
//! The verifier draws alpha and gamma in the degree-6 extension, receives
//!   w = B_0 + sum alpha_r p_r + sum alpha_(6m+i) b_(i+1)     (degree < k)
//!   g = (sum gamma_r (p_r^3 - p_r) + sum gamma_(6m+r) (e_r^3 - e_r)) / Z_S
//!       + b_1 + X^ell b_2 + X^(2 ell) b_3 + X^(3 ell) b_4    (Z_S = X^ell - 1)
//! and checks both at t random columns. B_0 and b_1..b_4 are committed
//! random rows over the extension; because the b_i are rows of the tested
//! code, the mask of g is a polynomial wherever the rows agree with
//! codewords. Sending the quotient g forces all 8m cubic terms per slot to
//! vanish on S, proving every secret and error summand is in {-1, 0, 1}.
//!
//! Soundness, by stage (BCIKS, eprint 2020/654, Theorem 1.6 at the unique
//! decoding radius, for the first):
//! 1. Over alpha and gamma, with n columns and e = floor((n - k - 1) / 2):
//!    a matrix more than e columns from codewords yields a combination
//!    within e of a codeword with probability at most n / q^6; a column
//!    off the decoded rows satisfies the first check against the honest
//!    w with probability 1 / q^6 each; rows that decode to a non-ternary
//!    witness give a sum vanishing on S with probability 1 / q^6.
//! 2. Otherwise at most `Shape::passing` columns satisfy both checks, for
//!    any w and g, so t queries pass with probability (passing / n)^t.
//!
//! `Shape::standard` makes each stage at most 2^-128, since a prover that
//! grinds pays for the stages separately.
use super::{
    Hash, Setup, read,
    ring::{D, Poly},
    xof,
    zq::{Domain, EXT, Ext, Field, ZERO},
};
use sha3::digest::XofReader;

/// Committed witness ring-vectors per slot: x_1, x_2, x_3, x'_1, x'_2, y.
pub(crate) const WIT_BLOCKS: usize = 6;
/// Quotient blinding polynomials over the extension: b_1, b_2, b_3, b_4.
pub(crate) const G_MASKS: usize = 4;
/// Committed base rows that only blind: B_0 and b_1..b_4.
const BLIND: usize = (1 + G_MASKS) * EXT;
const SALT: usize = 16;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Shape {
    /// Slots proved, padded with zero slots to a power of two.
    pub ell: usize,
    /// Order of the subgroup whose cosets carry the code.
    pub h: usize,
    pub cosets: usize,
    /// Queried columns.
    pub t: usize,
}

impl Shape {
    pub fn k(&self) -> usize {
        self.ell + self.t
    }
    pub fn n(&self) -> usize {
        self.h * self.cosets
    }
    pub fn g_len(&self) -> usize {
        (G_MASKS - 1) * self.ell + self.k()
    }
    /// The most columns that can satisfy both checks when the statement is
    /// false and no first-stage event happened: all but e + 1 (rows far
    /// from the code), k - 1 + e (a w other than the honest one), or the
    /// degree of Z_S g (the honest w and another g).
    pub fn passing(&self) -> usize {
        let (n, k) = (self.n(), self.k());
        let e = (n - k - 1) / 2;
        (n - e - 1).max(k - 1 + e).max(self.g_len() + self.ell - 1)
    }
    pub fn query_bits(&self) -> f64 {
        self.t as f64 * (self.n() as f64 / self.passing() as f64).log2()
    }
    pub fn challenge_bits(&self, q: u32) -> f64 {
        EXT as f64 * (q as f64).log2() - (self.n() as f64).log2()
    }
    /// Up to 256 slots, at 2^-128 per stage for all moduli.
    pub fn standard() -> Self {
        let mut shape = Self {
            ell: 256,
            h: 2048,
            cosets: 4,
            t: 128,
        };
        while shape.query_bits() < 128.0 {
            shape.t += 1;
        }
        shape.check();
        shape
    }
    /// What the protocol needs of its sizes, whatever the soundness.
    pub fn check(&self) {
        let (k, h) = (self.k(), self.h);
        assert!(self.ell.is_power_of_two() && h.is_power_of_two() && self.cosets.is_power_of_two());
        // Masking g needs deg(c_gamma / Z_S) = 3k - 3 - ell < g_len.
        assert!((G_MASKS - 2) * self.ell + 2 >= 2 * self.t && self.t >= 1);
        // One coset determines the cubic sum and Z_S g.
        assert!(self.g_len() + self.ell <= h && 3 * k - 2 <= h);
        // The weights of 2^27-sized terms are summed with periodic reduction.
        assert!(self.ell <= 2048 && k < self.n());
    }
}

/// Zero-padded to a whole byte, little-endian.
fn pack(values: impl IntoIterator<Item = u32>, bits: usize) -> Vec<u8> {
    let values = values.into_iter();
    let mut out = Vec::with_capacity(packed_len(values.size_hint().0, bits));
    append_packed(&mut out, values, bits);
    out
}

fn append_packed(out: &mut Vec<u8>, values: impl IntoIterator<Item = u32>, bits: usize) {
    let (mut buf, mut len) = (0u64, 0);
    for v in values {
        buf |= (v as u64) << len;
        len += bits;
        while len >= 8 {
            out.push(buf as u8);
            buf >>= 8;
            len -= 8;
        }
    }
    if len > 0 {
        out.push(buf as u8);
    }
}
fn packed_len(count: usize, bits: usize) -> usize {
    (count * bits).div_ceil(8)
}
/// Refuses a value of at least q and non-zero padding.
fn unpack(raw: &[u8], count: usize, f: &Field) -> Option<Vec<u32>> {
    if raw.len() != packed_len(count, f.bits) {
        return None;
    }
    let mut bytes = raw.iter();
    let (mut buf, mut len) = (0u64, 0);
    let mut out = Vec::with_capacity(count);
    for _ in 0..count {
        while len < f.bits {
            buf |= (*bytes.next()? as u64) << len;
            len += 8;
        }
        let x = (buf & ((1 << f.bits) - 1)) as u32;
        buf >>= f.bits;
        len -= f.bits;
        if x >= f.q {
            return None;
        }
        out.push(x);
    }
    (buf == 0).then_some(out)
}
fn pack_ext(poly: &[Ext], bits: usize) -> Vec<u8> {
    pack(poly.iter().flatten().copied(), bits)
}
fn unpack_ext(raw: &[u8], count: usize, f: &Field) -> Option<Vec<Ext>> {
    let flat = unpack(raw, count * EXT, f)?;
    Some(flat.as_chunks::<EXT>().0.to_vec())
}

fn node(left: &Hash, right: &Hash) -> Hash {
    read(&mut xof(&[b"srpw/1/keyproof/node", left, right]))
}

pub(crate) struct Ctx<'s> {
    s: &'s Setup,
    pub shape: Shape,
    small: Domain,
    big: Domain,
    m: usize,
    m_wit: usize,
}

/// Everything the prover draws.
pub(crate) struct Randomness {
    /// Per witness row, the t random coefficients.
    rho: Vec<Vec<u32>>,
    /// The blinding rows, k coefficients each.
    blind: Vec<Vec<u32>>,
    salts: Vec<[u8; SALT]>,
}

struct Committed {
    coef: Vec<Vec<u32>>,
    /// One coset, row-major. Commit leaves coset zero here for the cubic sum.
    evals: Vec<u32>,
    /// Heap order, leaves at n...
    nodes: Vec<Hash>,
}

impl<'s> Ctx<'s> {
    pub fn new(s: &'s Setup, shape: Shape) -> Self {
        shape.check();
        assert!(shape.cosets < (s.field.q as usize - 1) / shape.h);
        let m = s.k * D;
        Self {
            s,
            shape,
            small: Domain::new(&s.field, shape.ell),
            big: Domain::new(&s.field, shape.h),
            m,
            m_wit: WIT_BLOCKS * m,
        }
    }
    fn f(&self) -> &Field {
        &self.s.field
    }
    fn shift(&self, coset: usize) -> u32 {
        self.f().pow(self.f().generator, coset as u64 + 1)
    }
    /// Column p of the code sits at a point outside the subgroup.
    fn point(&self, p: usize) -> u32 {
        self.f()
            .mul(self.shift(p / self.shape.h), self.big.w[p % self.shape.h])
    }
    /// A^T v, the map of registration.
    fn apply(&self, v: &[u32]) -> Vec<u32> {
        let polys: Vec<Poly> = v
            .as_chunks::<D>()
            .0
            .iter()
            .map(|c| c.map(|x| x as i32))
            .collect();
        let out = self.s.ring.apply(&self.s.matrix, &polys, true);
        out.into_iter().flatten().map(|x| x as u32).collect()
    }
    fn cube(&self, x: u32) -> u32 {
        let f = self.f();
        f.sub(f.mul(f.mul(x, x), x), x)
    }
    fn leaf(salt: &[u8; SALT], packed: &[u8]) -> Hash {
        read(&mut xof(&[b"srpw/1/keyproof/leaf", salt, packed]))
    }

    fn evaluate_coset(&self, coef: &[Vec<u32>], coset: usize, evals: &mut [u32]) {
        let shift = self.shift(coset);
        for (c, row) in coef.iter().zip(evals.chunks_exact_mut(self.shape.h)) {
            self.big.evaluate_into(self.f(), c, shift, row);
        }
    }

    pub fn draw(&self, rng: &mut impl XofReader) -> Randomness {
        let (f, sh) = (self.f(), self.shape);
        let mut row = |len| (0..len).map(|_| f.sample(rng)).collect::<Vec<_>>();
        let rho = (0..self.m_wit).map(|_| row(sh.t)).collect();
        let blind = (0..BLIND).map(|_| row(sh.k())).collect();
        let salts = (0..sh.n()).map(|_| read(rng)).collect();
        Randomness { rho, blind, salts }
    }

    fn commit(&self, xs: &[Vec<u32>], rand: &Randomness) -> Committed {
        let (f, sh) = (self.f(), self.shape);
        let mut coef = Vec::with_capacity(self.m_wit + BLIND);
        for r in 0..self.m_wit {
            let mut row = vec![0; sh.k()];
            for (slot, x) in row[..sh.ell].iter_mut().zip(xs) {
                *slot = x[r];
            }
            self.small.transform(f, &mut row[..sh.ell], true);
            // Add (X^ell - 1) rho.
            for (d, &c) in rand.rho[r].iter().enumerate() {
                row[d] = f.sub(row[d], c);
                row[sh.ell + d] = c;
            }
            coef.push(row);
        }
        coef.extend(rand.blind.iter().cloned());
        let (n, h, rows) = (sh.n(), sh.h, coef.len());
        let mut nodes = vec![[0; 32]; 2 * n];
        let mut evals = vec![0; rows * h];
        let mut packed = Vec::with_capacity(packed_len(rows, f.bits));
        // Read adjacent values of each row together, then pack contiguous columns.
        // Visit coset zero last so respond and the first openings can reuse it.
        let width = h.min(64);
        let mut tile = vec![0; rows * width];
        for coset in (0..sh.cosets).rev() {
            self.evaluate_coset(&coef, coset, &mut evals);
            for start in (0..h).step_by(width) {
                for (r, row) in evals.chunks_exact(h).enumerate() {
                    for (j, &value) in row[start..start + width].iter().enumerate() {
                        tile[j * rows + r] = value;
                    }
                }
                for (j, col) in tile.chunks_exact(rows).enumerate() {
                    let p = coset * h + start + j;
                    packed.clear();
                    append_packed(&mut packed, col.iter().copied(), f.bits);
                    nodes[n + p] = Self::leaf(&rand.salts[p], &packed);
                }
            }
        }
        for i in (1..n).rev() {
            nodes[i] = node(&nodes[2 * i], &nodes[2 * i + 1]);
        }
        Committed { coef, evals, nodes }
    }

    /// w, g, and whether the cubic sum vanished on S (it does exactly when
    /// every committed witness summand and derived error summand is ternary,
    /// up to the choice of gamma).
    fn respond(
        &self,
        cols: &[Vec<u32>],
        c: &Committed,
        alpha: &[Ext],
        gamma: &[Ext],
    ) -> (Vec<Ext>, Vec<Ext>, bool) {
        let (f, sh, m, m_wit) = (self.f(), self.shape, self.m, self.m_wit);
        let (k, h) = (sh.k(), sh.h);
        let blind = |i: usize, d: usize| -> Ext {
            std::array::from_fn(|l| c.coef[m_wit + EXT * i + l][d])
        };
        let w: Vec<Ext> = (0..k)
            .map(|d| {
                let mut acc = [0u64; EXT];
                for (r, (a, row)) in alpha.iter().zip(&c.coef[..m_wit]).enumerate() {
                    for l in 0..EXT {
                        acc[l] += a[l] as u64 * row[d] as u64;
                    }
                    if r % 256 == 255 {
                        acc = acc.map(|x| f.red(x) as u64);
                    }
                }
                let mut v = f.ext_add(&acc.map(|x| f.red(x)), &blind(0, d));
                for i in 1..=G_MASKS {
                    v = f.ext_add(&v, &f.ext_mul(&alpha[m_wit + i - 1], &blind(i, d)));
                }
                v
            })
            .collect();

        // Derived error rows, coefficient by coefficient: A^T is linear over Z_q.
        // err_a = A_pub - A^T(p_0 + p_1 + p_2) - p_3 - p_4, err_b = B_pub - A^T p_5.
        let slots = cols.len() / 2;
        let mut err_a = vec![vec![0; k]; m];
        let mut err_b = vec![vec![0; k]; m];
        for r in 0..m {
            let mut pub_a = vec![0; sh.ell];
            let mut pub_b = vec![0; sh.ell];
            for s in 0..slots {
                pub_a[s] = cols[2 * s][r];
                pub_b[s] = cols[2 * s + 1][r];
            }
            self.small.transform(f, &mut pub_a, true);
            self.small.transform(f, &mut pub_b, true);
            err_a[r][..sh.ell].copy_from_slice(&pub_a);
            err_b[r][..sh.ell].copy_from_slice(&pub_b);
        }
        for d in 0..k {
            let va: Vec<u32> = (0..m)
                .map(|r| {
                    f.add(
                        f.add(c.coef[r][d], c.coef[m + r][d]),
                        c.coef[2 * m + r][d],
                    )
                })
                .collect();
            for (r, x) in self.apply(&va).into_iter().enumerate() {
                let e1 = c.coef[3 * m + r][d];
                let e2 = c.coef[4 * m + r][d];
                err_a[r][d] = f.sub(f.sub(f.sub(err_a[r][d], x), e1), e2);
            }
            let vb: Vec<u32> = (0..m).map(|r| c.coef[5 * m + r][d]).collect();
            for (r, x) in self.apply(&vb).into_iter().enumerate() {
                err_b[r][d] = f.sub(err_b[r][d], x);
            }
        }

        // The cubic sum on the first coset, then its coefficients.
        let mut acc = vec![[0u64; EXT]; h];
        for r in 0..m_wit {
            for j in 0..h {
                let u_cube = self.cube(c.evals[r * h + j]) as u64;
                for l in 0..EXT {
                    acc[j][l] += gamma[r][l] as u64 * u_cube;
                }
            }
            if r % 256 == 255 {
                for x in acc.as_flattened_mut() {
                    *x = f.red(*x) as u64;
                }
            }
        }
        for x in acc.as_flattened_mut() {
            *x = f.red(*x) as u64;
        }
        let (mut ea, mut eb) = (vec![0; h], vec![0; h]);
        let shift = self.shift(0);
        for r in 0..m {
            self.big.evaluate_into(f, &err_a[r], shift, &mut ea);
            self.big.evaluate_into(f, &err_b[r], shift, &mut eb);
            for j in 0..h {
                let (ca, cb) = (self.cube(ea[j]) as u64, self.cube(eb[j]) as u64);
                for l in 0..EXT {
                    acc[j][l] +=
                        gamma[m_wit + r][l] as u64 * ca + gamma[m_wit + m + r][l] as u64 * cb;
                }
            }
            if r % 128 == 127 {
                for x in acc.as_flattened_mut() {
                    *x = f.red(*x) as u64;
                }
            }
        }
        let mut cubic = vec![ZERO; h];
        for l in 0..EXT {
            let lane: Vec<u32> = acc.iter().map(|a| f.red(a[l])).collect();
            for (slot, x) in cubic
                .iter_mut()
                .zip(self.big.interpolate(f, &lane, self.shift(0)))
            {
                slot[l] = x;
            }
        }
        // Divide by X^ell - 1 in place: quotient above, remainder below.
        for d in (sh.ell..h).rev() {
            cubic[d - sh.ell] = f.ext_add(&cubic[d - sh.ell], &cubic[d]);
        }
        let exact = cubic[..sh.ell].iter().all(|x| *x == ZERO);
        let mut g = cubic[sh.ell..sh.ell + sh.g_len()].to_vec();
        for i in 0..G_MASKS {
            for d in 0..k {
                let slot = &mut g[i * sh.ell + d];
                *slot = f.ext_add(slot, &blind(i + 1, d));
            }
        }
        (w, g, exact)
    }

    /// What w(eta) and Z_S(eta) g(eta) must be at column p, from the
    /// opened column alone.
    fn targets(
        &self,
        cols: &[Vec<u32>],
        alpha: &[Ext],
        gamma: &[Ext],
        p: usize,
        column: &[u32],
    ) -> (Ext, Ext) {
        let (f, sh, m, m_wit) = (self.f(), self.shape, self.m, self.m_wit);
        let eta = self.point(p);
        let eta_l = f.pow(eta, sh.ell as u64);
        let vanish = f.sub(eta_l, 1);
        let (u, masks) = column.split_at(m_wit);
        let blind = |i: usize| -> Ext { std::array::from_fn(|l| masks[EXT * i + l]) };

        let mut acc = [0u64; EXT];
        for r in 0..m_wit {
            for l in 0..EXT {
                acc[l] += alpha[r][l] as u64 * u[r] as u64;
            }
            if r % 256 == 255 {
                acc = acc.map(|x| f.red(x) as u64);
            }
        }
        let mut for_w = f.ext_add(&acc.map(|x| f.red(x)), &blind(0));
        for i in 1..=G_MASKS {
            for_w = f.ext_add(&for_w, &f.ext_mul(&alpha[m_wit + i - 1], &blind(i)));
        }

        // The public slot pairs at eta: Lagrange weights on the subgroup are
        // zeta^s (eta^ell - 1) / (ell (eta - zeta^s)).
        let scale = f.mul(vanish, f.inv(sh.ell as u32));
        let slots = cols.len() / 2;
        let mut pub_a = vec![0u64; m];
        let mut pub_b = vec![0u64; m];
        for s in 0..slots {
            let zeta = self.small.w[s];
            let weight = f.mul(f.mul(scale, zeta), f.inv(f.sub(eta, zeta))) as u64;
            for (acc_a, &ca) in pub_a.iter_mut().zip(&cols[2 * s]) {
                *acc_a += weight * ca as u64;
            }
            for (acc_b, &cb) in pub_b.iter_mut().zip(&cols[2 * s + 1]) {
                *acc_b += weight * cb as u64;
            }
            if s % 128 == 127 {
                for x in &mut pub_a {
                    *x = f.red(*x) as u64;
                }
                for x in &mut pub_b {
                    *x = f.red(*x) as u64;
                }
            }
        }
        let ua_sum: Vec<u32> = (0..m)
            .map(|r| f.add(f.add(u[r], u[m + r]), u[2 * m + r]))
            .collect();
        let img_a = self.apply(&ua_sum);
        let img_b = self.apply(&u[5 * m..6 * m]);
        let mut acc = [0u64; EXT];
        for r in 0..m_wit {
            let u_cube = self.cube(u[r]) as u64;
            for l in 0..EXT {
                acc[l] += gamma[r][l] as u64 * u_cube;
            }
            if r % 256 == 255 {
                acc = acc.map(|x| f.red(x) as u64);
            }
        }
        acc = acc.map(|x| f.red(x) as u64);
        for r in 0..m {
            let ea = f.sub(
                f.sub(f.sub(f.red(pub_a[r]), img_a[r]), u[3 * m + r]),
                u[4 * m + r],
            );
            let eb = f.sub(f.red(pub_b[r]), img_b[r]);
            let (ca, cb) = (self.cube(ea) as u64, self.cube(eb) as u64);
            for l in 0..EXT {
                acc[l] +=
                    gamma[m_wit + r][l] as u64 * ca + gamma[m_wit + m + r][l] as u64 * cb;
            }
            if r % 128 == 127 {
                acc = acc.map(|x| f.red(x) as u64);
            }
        }
        let mut mask = ZERO;
        for i in (1..=G_MASKS).rev() {
            mask = f.ext_add(&f.ext_scale(&mask, eta_l), &blind(i));
        }
        let for_g = f.ext_add(&acc.map(|x| f.red(x)), &f.ext_scale(&mask, vanish));
        (for_w, for_g)
    }

    fn passes(&self, w: &[Ext], g: &[Ext], p: usize, targets: &(Ext, Ext)) -> bool {
        let f = self.f();
        let eta = self.point(p);
        let vanish = f.sub(f.pow(eta, self.shape.ell as u64), 1);
        f.eval_ext(w, eta) == targets.0 && f.ext_scale(&f.eval_ext(g, eta), vanish) == targets.1
    }

    /// First challenge: one coefficient per witness row and per b_i, then
    /// one per ternary constraint row (6m committed + 2m derived errors).
    fn first(&self, statement: &Hash, root: &Hash) -> (Hash, Vec<Ext>, Vec<Ext>) {
        let ch: Hash = read(&mut xof(&[b"srpw/1/keyproof/ch1", statement, root]));
        let mut rng = xof(&[b"srpw/1/keyproof/combine", &ch]);
        let mut draw = |len| {
            (0..len)
                .map(|_| self.f().sample_ext(&mut rng))
                .collect::<Vec<_>>()
        };
        let alpha = draw(self.m_wit + G_MASKS);
        let gamma = draw(self.m_wit + 2 * self.m);
        (ch, alpha, gamma)
    }
    /// Second challenge: the queried columns, distinct and ascending.
    fn second(&self, ch: &Hash, w: &[u8], g: &[u8]) -> Vec<usize> {
        let mut rng = xof(&[b"srpw/1/keyproof/ch2", ch, w, g]);
        let mut picks: Vec<usize> = (0..self.shape.t)
            .map(|_| u32::from_le_bytes(read(&mut rng)) as usize & (self.shape.n() - 1))
            .collect();
        picks.sort_unstable();
        picks.dedup();
        picks
    }

    fn assemble(
        &self,
        mut c: Committed,
        rand: &Randomness,
        w: &[u8],
        g: &[u8],
        picks: &[usize],
    ) -> Vec<u8> {
        let (n, h, bits) = (self.shape.n(), self.shape.h, self.f().bits);
        let opening = packed_len(c.coef.len(), bits) + SALT + 32 * n.trailing_zeros() as usize;
        let mut out = Vec::with_capacity(32 + w.len() + g.len() + opening * picks.len());
        out.extend_from_slice(&c.nodes[1]);
        out.extend_from_slice(w);
        out.extend_from_slice(g);
        // The second challenge lists positions in ascending order. Each other
        // queried coset needs at most one more transform per row.
        let mut coset = 0;
        for &p in picks {
            if p / h != coset {
                coset = p / h;
                self.evaluate_coset(&c.coef, coset, &mut c.evals);
            }
            append_packed(&mut out, c.evals.chunks_exact(h).map(|row| row[p % h]), bits);
            out.extend(rand.salts[p]);
            let mut i = n + p;
            while i > 1 {
                out.extend(c.nodes[i ^ 1]);
                i /= 2;
            }
        }
        out
    }

    /// None if the witness is not one: the caller's keys are not what it
    /// thinks they are.
    pub fn prove(
        &self,
        statement: &Hash,
        cols: &[Vec<u32>],
        xs: &[Vec<u32>],
        seed: &Hash,
    ) -> Option<Vec<u8>> {
        let (proof, exact) = self.prove_any(statement, cols, xs, seed, |_, _| ());
        exact.then_some(proof)
    }

    /// The prover's algorithm on any witness. With a false one the
    /// remainder of the division is dropped. `adjust` may change the bytes
    /// of w and g before they are bound by the second challenge.
    pub fn prove_any(
        &self,
        statement: &Hash,
        cols: &[Vec<u32>],
        xs: &[Vec<u32>],
        seed: &Hash,
        adjust: impl FnOnce(&mut Vec<u8>, &mut Vec<u8>),
    ) -> (Vec<u8>, bool) {
        let bits = self.f().bits;
        let rand = self.draw(&mut xof(&[b"srpw/1/keyproof/coins", statement, seed]));
        let c = self.commit(xs, &rand);
        let (ch, alpha, gamma) = self.first(statement, &c.nodes[1]);
        let (w, g, exact) = self.respond(cols, &c, &alpha, &gamma);
        let (mut w, mut g) = (pack_ext(&w, bits), pack_ext(&g, bits));
        adjust(&mut w, &mut g);
        let picks = self.second(&ch, &w, &g);
        (self.assemble(c, &rand, &w, &g, &picks), exact)
    }

    pub fn verify(&self, statement: &Hash, cols: &[Vec<u32>], proof: &[u8]) -> bool {
        self.verified(statement, cols, proof).is_some()
    }

    fn verified(&self, statement: &Hash, cols: &[Vec<u32>], proof: &[u8]) -> Option<()> {
        let (f, sh) = (self.f(), self.shape);
        let mut rest = proof;
        let mut take = |len: usize| rest.split_off(..len);
        let root: Hash = take(32)?.try_into().unwrap();
        let w_raw = take(packed_len(sh.k() * EXT, f.bits))?;
        let g_raw = take(packed_len(sh.g_len() * EXT, f.bits))?;
        let w = unpack_ext(w_raw, sh.k(), f)?;
        let g = unpack_ext(g_raw, sh.g_len(), f)?;
        let (ch, alpha, gamma) = self.first(statement, &root);
        let depth = sh.n().trailing_zeros() as usize;
        for p in self.second(&ch, w_raw, g_raw) {
            let packed = take(packed_len(self.m_wit + BLIND, f.bits))?;
            let column = unpack(packed, self.m_wit + BLIND, f)?;
            let salt: [u8; SALT] = take(SALT)?.try_into().unwrap();
            let mut hash = Self::leaf(&salt, packed);
            for level in 0..depth {
                let sibling: Hash = take(32)?.try_into().unwrap();
                hash = if (p >> level) & 1 == 0 {
                    node(&hash, &sibling)
                } else {
                    node(&sibling, &hash)
                };
            }
            if hash != root {
                return None;
            }
            if !self.passes(&w, &g, p, &self.targets(cols, &alpha, &gamma, p, &column)) {
                return None;
            }
        }
        rest.is_empty().then_some(())
    }
}

#[cfg(test)]
#[path = "proof/tests.rs"]
pub(crate) mod tests;
