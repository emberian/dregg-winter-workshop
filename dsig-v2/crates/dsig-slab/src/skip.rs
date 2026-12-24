//! The zerocheck of packed bit rows with a univariate skip over seven bit variables and pinned row
//! coordinates: the first step of a coprocessor that proves `A & B = C` on rows of 128 bits (two
//! consecutive words: in [`crate::arx`], constraints `2k'` and `2k' + 1` of one group).
//!
//! After Flock (Bünz, Rothblum, Wang, arXiv 2607.27491, sections 4.2 to 4.4) and Binius64
//! (sections 4.3.1 to 4.3.3 of its blueprint), over this crate's challenge field
//! `E = GF(2^64)[Y] / (Y^5 + Y^2 + 1)`.
//!
//! # The domain
//!
//! `GF(2^8)` in its AES form `GF(2)[x] / (x^8 + x^4 + x^3 + x + 1)` sits in `GF(2^64)` through
//! `iota(x) = theta`, `theta` a root of the AES polynomial ([`SkipDomain`]; the constants are
//! Lean's, `Dsig.Compiler.ArxSkip`, read from `descriptors/arx_skip.params`). Bit `j` of a row is
//! the value at the point `s_j = iota(j)` (the byte `j < 128`; bit `j % 64` of the row's word
//! `j / 64`) of a polynomial of degree below 128: a row `p` is `P(Z) = sum_j p_j L_j(Z)`, `L_j`
//! the Lagrange basis of `S = {s_0, .., s_127}`, a `GF(2)`-subspace. The coset
//! `Lambda = {iota(128 + i)}` holds the 128 further points the prover evaluates at.
//!
//! # The reduction
//!
//! For regions `m` of `2^{v_m}` rows `A_m, B_m, C_m` (largest first, `V = v_0`), the claim is that
//! `A_m[x]_j B_m[x]_j = C_m[x]_j` for every row `x` and bit `j`. With `tau` of `V` coordinates,
//! the first `min(8, V)` of them the public constants [`SkipDomain::pin_point`] and the rest
//! drawn, and region scalars `w_m` (powers of a drawn `alpha` times
//! `prod_{q >= v_m} (1 + tau_q)`), let
//!
//! ```text
//! Q(Z) = sum_m w_m sum_x eq(tau[..v_m], x) (A_m[x](Z) B_m[x](Z) + C_m[x](Z))      (degree at most 254)
//! ```
//!
//! The rows satisfy the claim exactly when `Q` vanishes on `S` for every `tau`; the pinned
//! coordinates keep that true because the weights `eq(pin_point[..d], b)` are linearly
//! independent over `GF(2)` (Lean `pinned_independent`), and they make 256 rows fold into one
//! field element with byte operations. This is Flock's zerocheck of `A B - C` with the skip, `C`
//! kept in the rows rather than split off (Flock 4.4): the prover sends `Q` on `Lambda` only (128
//! elements), the receiver takes `Q(lambda)` from them and zeros on `S` (the weights
//! [`SkipDomain::point_weights`]), and a degree-3 sum-check over the `V` row variables of
//! `eq(tau, x) (A_m B_m + C_m)(lambda, x)` ([`rows::prove_rows`], two rounds to a pass) ends in
//! each region's `A_m, B_m, C_m` at `(lambda, r)`, all at one point. The prover never reads a `C`
//! side: on an honest table `C = A & B` bit by bit, and its kernels form those bits.
//!
//! Round by round: `V - min(8, V)` for `tau`, `M - 1` for `alpha`, `255` for `lambda` (the
//! receiver's interpolant has degree at most 255), `3 V` for the row rounds, over `|E| = 2^320`:
//! Lean `Dsig.Compiler.ArxSkipSound`, with the weights `lagW_bits`, `lagW_points` of
//! [`SkipDomain::bit_weights`], [`SkipDomain::point_weights`].
//!
//! # The prover's kernel
//!
//! [`SkipDomain::products`] computes `sum_x eq(tau, x) (A[x] B[x] + C[x])(Lambda_i)` for the 128
//! points. A row's values on `Lambda` are 128 bytes read from a 32 KiB table, one read per byte of
//! the row (the extension map is an XOR convolution, so one table serves every byte position);
//! the product of two rows' values is 128 byte products in `GF(2^8)`, and `C`'s values add to it. The weight of row
//! `b = i + 8 j + 64 k` of a block of 256 rows is `theta^i X^j Y^k` up to one constant, so eight
//! rows add up inside `GF(2^8)`, eight such bytes are one word of `GF(2^64)` through a byte table,
//! and four such words are the coefficients `0..4` of an element of `E`. Only the `2^(v - 8)`
//! blocks' weights `eq(tau[8..], .)` are products in `E`, one per block and point.

use std::sync::OnceLock;

use dsig_binfield::ext::{dot, mul_add_slice};
use dsig_binfield::poly::eq_table;
use dsig_binfield::{BinExt, GF2_64};
use dsig_field::par;

use crate::hidden::Tx;
use rows::{RowsRegion, prove_rows};

const PARAMS: &[u8] = include_bytes!("../descriptors/arx_skip.params");

/// Bits of a row: the points of `S`.
pub const BITS: usize = 128;
/// Words of a row.
pub const WORDS: usize = BITS / 64;
/// Row coordinates that are public constants, at most.
pub const PINNED: usize = 8;

/// The AES field's product, bit by bit.
const fn gf8_mul(a: u8, b: u8) -> u8 {
    let (mut a, mut b, mut r) = (a, b, 0u8);
    while b != 0 {
        if b & 1 == 1 {
            r ^= a;
        }
        let hi = a & 0x80;
        a <<= 1;
        if hi != 0 {
            a ^= 0x1b;
        }
        b >>= 1;
    }
    r
}

fn gf8_inv(a: u8) -> u8 {
    // a^254
    let mut r = 1u8;
    let mut p = a;
    let mut e = 254u32;
    while e != 0 {
        if e & 1 == 1 {
            r = gf8_mul(r, p);
        }
        p = gf8_mul(p, p);
        e >>= 1;
    }
    r
}

/// A table of 128 bytes at a 64-byte boundary.
#[derive(Clone, Copy)]
#[repr(C, align(64))]
struct Line([u8; BITS]);

/// The skip domain's constants and tables.
pub struct SkipDomain {
    /// The first [`PINNED`] coordinates of every zerocheck point (Lean `pinPoint`).
    pub pin_point: [BinExt; PINNED],
    /// `prod_{t < d} (1 + pin_point[t])`: `eq(pin_point[..d], b)` is this times the monomial
    /// `theta^i X^j Y^k` of `b = i + 8 j + 64 k`.
    unit: [BinExt; PINNED + 1],
    /// `iota(v)` for the bytes of the AES field.
    iota: [u64; 256],
    /// `lde[v].0[i]`: the value at `Lambda_i` of the row whose low byte is `v` and whose other
    /// bits are zero. Byte `c` (of 16) of a row contributes `lde[v].0[i ^ 8 c]`.
    lde: Box<[Line; 256]>,
    /// `pack[j][v] = iota(v) X^j`.
    pack: Box<[[u64; 256]; 8]>,
    /// The byte products `mul[a][b]` of the AES field, for the kernel without GFNI.
    mul: Box<[[u8; 256]; 256]>,
    /// The 256 points `iota(0 .. 256)`: `S` then `Lambda`.
    points: [BinExt; 2 * BITS],
    /// `1 / prod_{s in S, s != 0} s` and the same over `S + Lambda`: the derivative of the
    /// vanishing polynomial of a subspace is this constant at each of its points.
    inv_deriv: [BinExt; 2],
}

/// The domain of `descriptors/arx_skip.params`.
pub fn domain() -> &'static SkipDomain {
    static D: OnceLock<SkipDomain> = OnceLock::new();
    D.get_or_init(|| SkipDomain::from_params(PARAMS).expect("the emitted parameters"))
}

impl SkipDomain {
    /// Read `"ARXS" | u32 2 | u32 128 | theta | pin_point` (Lean `Dsig.Compiler.ArxSkip.paramsBytes`)
    /// and build the tables. `None` unless `theta` is a root of the AES polynomial and every pinned
    /// coordinate is `g / (1 + g)` for its generator `g` of `theta, theta^2, theta^4, X, X^2,
    /// X^4, Y, Y^2`.
    pub fn from_params(bytes: &[u8]) -> Option<Self> {
        if bytes.len() != 20 + 40 * PINNED
            || &bytes[..4] != b"ARXS"
            || bytes[4..8] != 2u32.to_le_bytes()
            || bytes[8..12] != (BITS as u32).to_le_bytes()
        {
            return None;
        }
        let word = |at: usize| u64::from_le_bytes(bytes[at..at + 8].try_into().expect("eight bytes"));
        let theta = GF2_64::new(word(12));
        let pin_point: [BinExt; PINNED] =
            core::array::from_fn(|t| BinExt(core::array::from_fn(|l| GF2_64::new(word(20 + 40 * t + 8 * l)))));
        let mut pow = [GF2_64::ONE; 9];
        for t in 1..9 {
            pow[t] = pow[t - 1] * theta;
        }
        if (pow[8] + pow[4] + pow[3] + pow[1] + pow[0]) != GF2_64::ZERO {
            return None;
        }
        let x = GF2_64::X;
        let gens = [
            BinExt::from_gf64(pow[1]),
            BinExt::from_gf64(pow[2]),
            BinExt::from_gf64(pow[4]),
            BinExt::from_gf64(x),
            BinExt::from_gf64(x * x),
            BinExt::from_gf64(x * x * x * x),
            BinExt::Y,
            BinExt::Y * BinExt::Y,
        ];
        if (0..PINNED).any(|t| pin_point[t] * (BinExt::ONE + gens[t]) != gens[t]) {
            return None;
        }
        let mut unit = [BinExt::ONE; PINNED + 1];
        for t in 0..PINNED {
            unit[t + 1] = unit[t] * (BinExt::ONE + pin_point[t]);
        }
        let iota: [u64; 256] = core::array::from_fn(|v| (0..8).filter(|t| (v >> t) & 1 == 1).fold(0u64, |acc, t| acc ^ pow[t].raw()));
        let mut mul = Box::new([[0u8; 256]; 256]);
        for (a, row) in mul.iter_mut().enumerate() {
            for (b, e) in row.iter_mut().enumerate() {
                *e = gf8_mul(a as u8, b as u8);
            }
        }
        // The extension map: m[i][k] = L_k(Lambda_i) with s_k the byte k and Lambda_i the byte 128 + i.
        let mut m = vec![[0u8; BITS]; BITS];
        for k in 0..BITS {
            let mut den = 1u8;
            for j in 0..BITS {
                if j != k {
                    den = mul[den as usize][k ^ j];
                }
            }
            let den_inv = gf8_inv(den);
            for (i, row) in m.iter_mut().enumerate() {
                let z = BITS | i;
                let mut num = 1u8;
                for j in 0..BITS {
                    if j != k {
                        num = mul[num as usize][z ^ j];
                    }
                }
                row[k] = mul[num as usize][den_inv as usize];
            }
        }
        // It depends on `i ^ k` alone.
        for i in 0..BITS {
            for k in 0..BITS {
                if m[i][k] != m[i ^ k][0] {
                    return None;
                }
            }
        }
        let mut lde = Box::new([Line([0u8; BITS]); 256]);
        for (v, line) in lde.iter_mut().enumerate() {
            for i in 0..BITS {
                line.0[i] = (0..8).filter(|k| (v >> k) & 1 == 1).fold(0u8, |acc, k| acc ^ m[i][k]);
            }
        }
        let mut pack = Box::new([[0u64; 256]; 8]);
        for (j, tab) in pack.iter_mut().enumerate() {
            let xj = GF2_64::new(1 << j);
            for (v, e) in tab.iter_mut().enumerate() {
                *e = (GF2_64::new(iota[v]) * xj).raw();
            }
        }
        let points: [BinExt; 2 * BITS] = core::array::from_fn(|v| BinExt::from_gf64(GF2_64::new(iota[v])));
        let deriv = |n: usize| points[1..n].iter().fold(BinExt::ONE, |acc, &p| acc * p).inverse();
        Some(Self { pin_point, unit, iota, lde, pack, mul, points, inv_deriv: [deriv(BITS), deriv(2 * BITS)] })
    }

    /// `iota(v)`: the byte `v` of the AES field as an element of `GF(2^64)`.
    pub fn iota(&self, v: u8) -> GF2_64 {
        GF2_64::new(self.iota[v as usize])
    }

    /// The point `s_j` (`j < 128`) or `Lambda_{j - 128}` (`128 <= j < 256`).
    pub fn point(&self, j: usize) -> BinExt {
        self.points[j]
    }

    /// The zerocheck point of `vars` row variables whose drawn coordinates are `drawn`
    /// (`vars - min(8, vars)` of them): the pinned prefix, then `drawn`.
    pub fn tau(&self, vars: usize, drawn: &[BinExt]) -> Vec<BinExt> {
        let d = vars.min(PINNED);
        assert_eq!(drawn.len(), vars - d, "one drawn coordinate per unpinned row variable");
        self.pin_point[..d].iter().chain(drawn).copied().collect()
    }

    /// The Lagrange weights at `z` of the first `n` points (`n` 128 or 256): `out[j]` is the value
    /// at `z` of the polynomial of degree below `n` that is one at point `j` and zero at the
    /// others.
    fn lagrange_into(&self, n: usize, z: BinExt, out: &mut [BinExt]) {
        debug_assert!((n == BITS || n == 2 * BITS) && out.len() == n);
        if let Some(j) = self.points[..n].iter().position(|&p| p == z) {
            out.fill(BinExt::ZERO);
            out[j] = BinExt::ONE;
            return;
        }
        // 1 / (z + p_j) for every j with one inversion.
        let mut prefix = vec![BinExt::ONE; n + 1];
        for j in 0..n {
            prefix[j + 1] = prefix[j] * (z + self.points[j]);
        }
        let scale = prefix[n] * self.inv_deriv[(n / BITS) - 1];
        let mut inv = prefix[n].inverse();
        for j in (0..n).rev() {
            out[j] = scale * inv * prefix[j];
            inv *= z + self.points[j];
        }
    }

    /// The weights of a row's 128 bits at `z`: `P(z) = sum_j p_j L_j(z)` (Lean `lagW_bits`).
    pub fn bit_weights(&self, z: BinExt) -> [BinExt; BITS] {
        let mut out = [BinExt::ZERO; BITS];
        self.lagrange_into(BITS, z, &mut out);
        out
    }

    /// The weights at `z` of a polynomial of degree below 256 given on `S` then `Lambda` (Lean
    /// `lagW_points`).
    pub fn point_weights(&self, z: BinExt) -> [BinExt; 2 * BITS] {
        let mut out = [BinExt::ZERO; 2 * BITS];
        self.lagrange_into(2 * BITS, z, &mut out);
        out
    }

    /// The values on `Lambda` of the row `p` (two words), as bytes of the AES field.
    #[inline]
    fn extend(&self, p: &[u64]) -> [u8; BITS] {
        let mut out = [0u8; BITS];
        for c in 0..BITS / 8 {
            let line = &self.lde[((p[c / 8] >> (8 * (c % 8))) & 0xff) as usize].0;
            for q in 0..BITS / 8 {
                let src = 8 * (q ^ c);
                for t in 0..8 {
                    out[8 * q + t] ^= line[src + t];
                }
            }
        }
        out
    }

    /// One block of at most 256 rows (`WORDS` words each): `out[i]` gains the coefficients `0..4`
    /// of `sum_b theta^i X^j Y^k (A[b] B[b] + C[b])(Lambda_i)`, `b = i + 8 j + 64 k` the row in the
    /// block and `C[b] = A[b] & B[b]`.
    fn block(&self, a: &[u64], b: &[u64], out: &mut [BinExt; BITS]) {
        debug_assert!(a.len() == b.len() && a.len() <= 256 * WORDS);
        #[cfg(target_arch = "x86_64")]
        if x86::available() {
            // SAFETY: the features `x86::block` is compiled for were detected.
            unsafe { x86::block(self, a, b, out) };
            return;
        }
        self.block_portable(a, b, out);
    }

    fn block_portable(&self, a: &[u64], b: &[u64], out: &mut [BinExt; BITS]) {
        for (k, (a64, b64)) in a.chunks(64 * WORDS).zip(b.chunks(64 * WORDS)).enumerate() {
            let mut limb = [0u64; BITS];
            for (j, (a8, b8)) in a64.chunks(8 * WORDS).zip(b64.chunks(8 * WORDS)).enumerate() {
                let mut y = [0u8; BITS];
                let mut any = false;
                for (t, (ar, br)) in a8.chunks_exact(WORDS).zip(b8.chunks_exact(WORDS)).enumerate() {
                    let cr: [u64; WORDS] = core::array::from_fn(|h| ar[h] & br[h]);
                    let weight = &self.mul[1usize << t];
                    if !ar.iter().all(|&x| x == 0) && !br.iter().all(|&x| x == 0) {
                        any = true;
                        let (ea, eb) = (self.extend(ar), self.extend(br));
                        for i in 0..BITS {
                            y[i] ^= weight[self.mul[ea[i] as usize][eb[i] as usize] as usize];
                        }
                    }
                    if !cr.iter().all(|&x| x == 0) {
                        any = true;
                        let ec = self.extend(&cr);
                        for i in 0..BITS {
                            y[i] ^= weight[ec[i] as usize];
                        }
                    }
                }
                if any {
                    let tab = &self.pack[j];
                    for i in 0..BITS {
                        limb[i] ^= tab[y[i] as usize];
                    }
                }
            }
            for i in 0..BITS {
                out[i].0[k] = GF2_64::new(out[i].0[k].raw() ^ limb[i]);
            }
        }
    }

    /// `sum_x eq(tau, x) (A[x] B[x] + C[x])(Lambda_i)` for the 128 points, over the `2^v` rows of
    /// [`WORDS`] words (`v = tau.len()`, whose first `min(8, v)` coordinates are the pinned ones)
    /// with `C[x] = A[x] & B[x]`.
    pub fn products(&self, tau: &[BinExt], a: &[u64], b: &[u64]) -> [BinExt; BITS] {
        let v = tau.len();
        assert!(a.len() == WORDS << v && b.len() == a.len(), "2^v rows");
        let d = v.min(PINNED);
        debug_assert_eq!(&tau[..d], &self.pin_point[..d], "the pinned prefix");
        let block_rows = 1usize << d;
        let blocks = (1usize << v) / block_rows;
        let eq_hi = eq_table(&tau[d..]);
        dsig_field::traffic::stream(2 * a.len() * 8, 0);
        // Blocks in runs of `RUN`, a task each: a run's 128 sums are dot products with the blocks' weights.
        const RUN: usize = 8;
        let acc = par::fold_range(
            blocks.div_ceil(RUN),
            1,
            || ([BinExt::ZERO; BITS], vec![BinExt::ZERO; BITS * RUN]),
            |(mut acc, mut by_point), run| {
                let first = run * RUN;
                let n = RUN.min(blocks - first);
                let mut live = false;
                for q in 0..n {
                    let at = (first + q) * block_rows * WORDS;
                    let mut m = [BinExt::ZERO; BITS];
                    if eq_hi[first + q] != BinExt::ZERO {
                        let r = at..at + block_rows * WORDS;
                        self.block(&a[r.clone()], &b[r], &mut m);
                    }
                    for i in 0..BITS {
                        by_point[i * RUN + q] = m[i];
                        live |= m[i] != BinExt::ZERO;
                    }
                }
                if live {
                    for i in 0..BITS {
                        acc[i] ^= dot(&eq_hi[first..first + n], &by_point[i * RUN..i * RUN + n]);
                    }
                }
                (acc, by_point)
            },
            |(mut x, s), (y, _)| {
                for (a, b) in x.iter_mut().zip(&y) {
                    *a ^= *b;
                }
                (x, s)
            },
        )
        .0;
        let unit = self.unit[d];
        core::array::from_fn(|i| unit * acc[i])
    }

    /// [`SkipDomain::products`] of a region whose rows are on the GPU (`v >= 8`).
    #[cfg(feature = "vulkan")]
    fn products_gpu(&self, tau: &[BinExt], gpu: &mut crate::gpu::ServiceSkip) -> [BinExt; BITS] {
        assert!(tau.len() >= PINNED, "a GPU region has whole blocks of 2^8 rows");
        debug_assert_eq!(&tau[..PINNED], &self.pin_point[..], "the pinned prefix");
        let (acc, ms) = gpu
            .products(&eq_table(&tau[PINNED..]))
            .unwrap_or_else(|e| panic!("Vulkan skip products failed inside try_with_gpu scope: {e}"));
        crate::gpu::record_skip_kernel_ms(ms);
        let unit = self.unit[PINNED];
        core::array::from_fn(|i| unit * acc[i])
    }

    /// The tables the GPU kernels read: `lde` split by nibbles, and `iota`.
    #[cfg(feature = "vulkan")]
    pub(crate) fn gpu_tables(&self) -> crate::gpu::SkipTables {
        crate::gpu::SkipTables {
            lde_lo: core::array::from_fn(|v| self.lde[v].0),
            lde_hi: core::array::from_fn(|v| self.lde[v << 4].0),
            iota: self.iota,
        }
    }

    /// The same sums by the definition, in `E` throughout, for any `C` side: for tests of the kernel.
    pub fn products_by_definition(&self, tau: &[BinExt], a: &[u64], b: &[u64], c: &[u64]) -> [BinExt; BITS] {
        let eq = eq_table(tau);
        let weights: Vec<[BinExt; BITS]> = (0..BITS).map(|i| self.bit_weights(self.points[BITS + i])).collect();
        let at = |w: &[BinExt; BITS], p: &[u64]| (0..BITS).filter(|j| (p[j / 64] >> (j % 64)) & 1 == 1).fold(BinExt::ZERO, |acc, j| acc ^ w[j]);
        core::array::from_fn(|i| {
            let mut acc = BinExt::ZERO;
            for x in 0..eq.len() {
                let r = WORDS * x..WORDS * x + WORDS;
                acc ^= eq[x] * ((at(&weights[i], &a[r.clone()]) * at(&weights[i], &b[r.clone()])) ^ at(&weights[i], &c[r]));
            }
            acc
        })
    }
}

#[cfg(target_arch = "x86_64")]
mod x86 {
    use super::{BITS, BinExt, GF2_64, SkipDomain, WORDS};
    use core::arch::x86_64::*;

    pub(super) fn available() -> bool {
        static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
        *ON.get_or_init(|| {
            std::arch::is_x86_feature_detected!("avx512f")
                && std::arch::is_x86_feature_detected!("avx512bw")
                && std::arch::is_x86_feature_detected!("gfni")
        })
    }

    /// The values on `Lambda` of a row of two words, as two halves of 64 bytes: sixteen table
    /// lines, line `c` with its sixteen quadwords permuted by `q -> q ^ c` (within each half for
    /// `c < 8`, across the halves for `c >= 8`).
    #[inline]
    #[target_feature(enable = "avx512f,avx512bw,gfni")]
    unsafe fn extend(d: &SkipDomain, perm: &[__m512i; 8], p: &[u64]) -> [__m512i; 2] {
        // SAFETY: every `Line` is 128 readable bytes at a 64-byte boundary.
        unsafe {
            let line = |c: usize| {
                let at = d.lde[((p[c / 8] >> (8 * (c % 8))) & 0xff) as usize].0.as_ptr();
                (_mm512_load_si512(at.cast()), _mm512_load_si512(at.add(64).cast()))
            };
            let (mut lo, mut hi) = line(0);
            for c in 1..16 {
                let (l, h) = line(c);
                let pc = perm[c % 8];
                let (to_lo, to_hi) = if c < 8 { (l, h) } else { (h, l) };
                lo = _mm512_xor_si512(lo, _mm512_permutexvar_epi64(pc, to_lo));
                hi = _mm512_xor_si512(hi, _mm512_permutexvar_epi64(pc, to_hi));
            }
            [lo, hi]
        }
    }

    #[target_feature(enable = "avx512f,avx512bw,gfni")]
    pub(super) unsafe fn block(d: &SkipDomain, a: &[u64], b: &[u64], out: &mut [BinExt; BITS]) {
        // SAFETY: the caller detected the features; loads and stores are of whole local arrays.
        unsafe {
            let perm: [__m512i; 8] = core::array::from_fn(|c| {
                let c = c as i64;
                _mm512_setr_epi64(c, 1 ^ c, 2 ^ c, 3 ^ c, 4 ^ c, 5 ^ c, 6 ^ c, 7 ^ c)
            });
            for (k, (a64, b64)) in a.chunks(64 * WORDS).zip(b.chunks(64 * WORDS)).enumerate() {
                let mut limb = [0u64; BITS];
                for (j, (a8, b8)) in a64.chunks(8 * WORDS).zip(b64.chunks(8 * WORDS)).enumerate() {
                    let mut y = [_mm512_setzero_si512(); 2];
                    let mut any = false;
                    for (t, (ar, br)) in a8.chunks_exact(WORDS).zip(b8.chunks_exact(WORDS)).enumerate() {
                        let cr: [u64; WORDS] = core::array::from_fn(|h| ar[h] & br[h]);
                        let ab = !ar.iter().all(|&x| x == 0) && !br.iter().all(|&x| x == 0);
                        let has_c = !cr.iter().all(|&x| x == 0);
                        if !ab && !has_c {
                            continue;
                        }
                        any = true;
                        let mut row = [_mm512_setzero_si512(); 2];
                        if ab {
                            let (ea, eb) = (extend(d, &perm, ar), extend(d, &perm, br));
                            for h in 0..2 {
                                row[h] = _mm512_gf2p8mul_epi8(ea[h], eb[h]);
                            }
                        }
                        if has_c {
                            let ec = extend(d, &perm, &cr);
                            for h in 0..2 {
                                row[h] = _mm512_xor_si512(row[h], ec[h]);
                            }
                        }
                        for h in 0..2 {
                            let weighted = if t == 0 { row[h] } else { _mm512_gf2p8mul_epi8(row[h], _mm512_set1_epi8(1i8 << t)) };
                            y[h] = _mm512_xor_si512(y[h], weighted);
                        }
                    }
                    if any {
                        let mut bytes = [0u8; BITS];
                        _mm512_storeu_si512(bytes.as_mut_ptr().cast(), y[0]);
                        _mm512_storeu_si512(bytes.as_mut_ptr().add(64).cast(), y[1]);
                        let tab = &d.pack[j];
                        for i in 0..BITS {
                            limb[i] ^= tab[bytes[i] as usize];
                        }
                    }
                }
                for i in 0..BITS {
                    out[i].0[k] = GF2_64::new(out[i].0[k].raw() ^ limb[i]);
                }
            }
        }
    }
}

/// One region of a skip zerocheck, for the prover: `2^vars` rows `A`, `B` of [`WORDS`] words
/// each; its `C` side is `A & B`.
pub struct SkipRegion {
    vars: usize,
    rows: Rows,
}

/// Where a region's rows are.
pub(crate) enum Rows {
    Host { a: dsig_field::arena::Buf<u64>, b: dsig_field::arena::Buf<u64> },
    /// Already on the device of a GPU scope (an ARX program's operand rows, evaluated there).
    #[cfg(feature = "vulkan")]
    Gpu(crate::gpu::ServiceSkip),
}

impl SkipRegion {
    /// The rows `a`, `b` of [`WORDS`] words each, `2^v` of them.
    pub fn new(a: dsig_field::arena::Buf<u64>, b: dsig_field::arena::Buf<u64>) -> Self {
        let rows = a.len() / WORDS;
        assert!(rows.is_power_of_two() && a.len() == WORDS * rows && b.len() == a.len(), "2^v rows of two words a side");
        Self { vars: rows.trailing_zeros() as usize, rows: Rows::Host { a, b } }
    }

    /// Rows already on the device of a GPU scope.
    #[cfg(feature = "vulkan")]
    pub(crate) fn on_gpu(gpu: crate::gpu::ServiceSkip) -> Self {
        Self { vars: gpu.rows().trailing_zeros() as usize, rows: Rows::Gpu(gpu) }
    }
}

/// The messages of a skip zerocheck, as sent.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SkipProof {
    /// `Q` on `Lambda`.
    pub skip: Vec<BinExt>,
    /// The row rounds.
    pub rows: Vec<Vec<BinExt>>,
}

/// What a skip zerocheck leaves, on the prover's side.
pub struct SkipOutcome {
    /// The skip challenge.
    pub lambda: BinExt,
    /// The row point.
    pub point: Vec<BinExt>,
    /// Each region's `(A, B, C)` at `(lambda, point[..v_m])`, to be sent by the caller.
    pub finals: Vec<[BinExt; 3]>,
}

/// The scalar of region `m` of `vars_m` row variables under `tau`: `alpha^m prod_{q >= vars_m} (1 + tau_q)`.
pub fn region_scalars(tau: &[BinExt], alpha: BinExt, vars: &[usize]) -> Vec<BinExt> {
    let mut power = BinExt::ONE;
    vars.iter()
        .map(|&v| {
            let suffix = tau[v..].iter().fold(BinExt::ONE, |acc, &t| acc * (BinExt::ONE + t));
            let out = power * suffix;
            power *= alpha;
            out
        })
        .collect()
}

/// Prove the skip zerocheck of `regions` (largest first) at `tau` (of the largest region's row
/// variables, pinned prefix included) with the region scalars of `alpha`.
pub fn prove(
    tau: &[BinExt],
    alpha: BinExt,
    regions: Vec<SkipRegion>,
    label_skip: &[u8],
    label_rows: &[u8],
    tx: &mut Tx<'_>,
) -> (SkipProof, SkipOutcome) {
    let d = domain();
    let vars: Vec<usize> = regions.iter().map(|r| r.vars).collect();
    assert!(vars.first() == Some(&tau.len()) && vars.windows(2).all(|w| w[0] >= w[1]), "regions largest first");
    let scalars = region_scalars(tau, alpha, &vars);
    let mut phase = crate::slab::PhaseTimer::start();
    // Inside a GPU scope a large region's rows go to the device once (unless they are there
    // already), for its products here and its row rounds.
    #[cfg(feature = "vulkan")]
    let tables = std::cell::OnceCell::new();
    let mut regions: Vec<Rows> = regions
        .into_iter()
        .map(|r| match r.rows {
            #[cfg(feature = "vulkan")]
            Rows::Host { a, b } => match crate::gpu::maybe_start_skip(&a, &b, tables.get_or_init(|| d.gpu_tables())) {
                Some(gpu) => Rows::Gpu(gpu),
                None => Rows::Host { a, b },
            },
            rows => rows,
        })
        .collect();
    // Each region's Q on Lambda.
    let on_coset: Vec<[BinExt; BITS]> = regions
        .iter_mut()
        .zip(&vars)
        .map(|(r, &v)| match r {
            Rows::Host { a, b } => d.products(&tau[..v], a, b),
            #[cfg(feature = "vulkan")]
            Rows::Gpu(gpu) => d.products_gpu(&tau[..v], gpu),
        })
        .collect();
    phase.lap("skip: products on the coset");
    let mut msg = vec![BinExt::ZERO; BITS];
    for (u, &w) in on_coset.iter().zip(&scalars) {
        mul_add_slice(w, u, &mut msg);
    }
    let skip = tx.send(label_skip, &msg);
    let lambda = tx.draw_challenge();
    let bitw = d.bit_weights(lambda);
    let all = d.point_weights(lambda);
    // A region's own claim: its Q at lambda, from zeros on S and its values on Lambda.
    let alpha_powers: Vec<BinExt> = core::iter::successors(Some(BinExt::ONE), |p| Some(*p * alpha)).take(regions.len()).collect();
    let product_regions = regions
        .into_iter()
        .zip(&vars)
        .zip(&on_coset)
        .zip(&alpha_powers)
        .map(|(((rows, &vars), u), &weight)| RowsRegion { weight, claim: dot(&all[BITS..], u), vars, rows })
        .collect();
    let (rows, point, finals) = prove_rows(tau, &bitw, product_regions, label_rows, tx);
    phase.lap("skip: row rounds");
    (SkipProof { skip, rows }, SkipOutcome { lambda, point, finals })
}

mod fold;
pub(crate) mod rows;

#[cfg(test)]
mod tests;
