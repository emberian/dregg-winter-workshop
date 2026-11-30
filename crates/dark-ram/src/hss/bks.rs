//! Two-party RLWE homomorphic secret sharing in the style of Boyle–Kohl–Scholl (BKS19, ePrint 2019/129).
//!
//! - **Secret**: ternary `s` in `R = Z[X]/(X^N + 1)`, held by the garbler.
//! - **Memory value** `y in R`: the garbler holds `t_G = (t_G^0, t_G^1)` and the evaluator `t_E` in `R_p^2`, with
//!   `t_E - t_G = (y, s*y)` over `R` (centered lifts, no wrap mod `p`).
//! - **Input** `x in R`: a public encoding `C in R_q^{2x2}` with `C (1, s)^T = Delta (x, s*x)^T + e` mod `q`. The
//!   garbler knows `s`, so the rows are secret-key RLWE samples `(-a_i s + e_i + Delta m_i, a_i)` with
//!   `m_1 = x`, `m_2 = s*x` (the second row is key-dependent, as in BKS19).
//! - **Mult**(input `x`, memory `y`): each party computes `u_P = C t_P + r` mod `q` (`r` a public offset from
//!   [`PublicPrg`]) and rounds `t'_P = floor(u_P / Delta) mod p`. Since `u_E - u_G = Delta (xy, s xy) + e y`,
//!   the rounded shares satisfy `t'_E - t'_G = (xy, s xy)` mod `p` unless a coefficient of `u_G + r` lies within
//!   `|(e y)_j|` of a multiple of `Delta`.
//! - **Add** and scaling by public constants (mod `p`) act on both shares.
//!
//! ## Error analysis (the parameters here)
//!
//! `p = P61`, `Delta = Q62A ~ 2^62`, `log2 q ~ 123`. Errors are centered binomial with `eta = 21`
//! (`|e| <= 21`, variance `10.5`).
//!
//! 1. *Rounding.* With the public offset `r` modelled as uniform and independent of the parties' shares (AES as a
//!    PRF, shares not chosen after seeing `r`), `u_G + r` is uniform mod `q`, hence mod `Delta`, and coefficient `j`
//!    of component `i` rounds wrongly with probability `|(e_i y)_j| / Delta`. (Without the offset a structured
//!    share such as `t_G = 0` gives `u_G = 0`, and every negative `(e_i y)_j` then fails.) For a memory value with
//!    `|y|_1 <= B_1` (sum of absolute coefficients), `|(e_i y)_j| <= 21 B_1`, and a multiplication fails with
//!    probability at most `2 N * 21 B_1 / Delta`. In the garbling gates `y` is a constant polynomial with
//!    `|y| <= 4`, giving `<= 2N * 84 / 2^62 ~ 2^-41.6` at `N = 2^13`. For a general bit polynomial
//!    (`B_1 <= N`) the bound is `2 N^2 * 21 / 2^62`, `2^-30.6` at `N = 2^13`.
//! 2. *Lifting.* The rounded garbler share is uniform mod `p`, so the centered lifts differ by `(xy, s xy)` over
//!    `Z` unless a coefficient of `t'_G` is within `|(s xy)_j|` of `p/2`: probability at most
//!    `sum_j (|(xy)_j| + |(s xy)_j|) / p`; for constant `|xy| <= 4` this is `<= 2 * 4 N / p ~ 2^-45` at `N = 2^13`.
//!
//! Security: `N = 2^13, log2 q = 123` is inside the HE-standard 128-bit range for ternary secrets
//! (`log2 q <= 218` at `N = 2^13`). That table is for plain RLWE; the key-dependent second row (and the CP-RLWE
//! tuple of the aHMAC) rest on the circular assumptions of Fickes–He–Lin Def. 4.7, which it does not cover. `N = 2^12` (`log2 q <= 109`) is **not**, and appears here only as a
//! cache-resident timing point.
//!
//! The experiment [`tests::reduced_gap_failure_rate_matches_prediction`] runs the same code with
//! `Delta = 65537`, where failures are frequent, and checks the observed count against `sum_j |noise_j| / Delta`.

use super::ring::{sample_cbd, sample_uniform, PublicPrg, Rns, SecretRng};

/// Per-multiplication operation counts (each party), for the roofline.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct OpCount {
    /// Forward plus inverse negacyclic NTTs of length `N` (one per limb).
    pub ntt: u64,
    /// Pointwise modular products, counted in residues.
    pub pmul: u64,
    /// Public-offset residues drawn from the PRG.
    pub prg_words: u64,
    /// Coefficients rounded `R_q -> R_p`, counted per `(component, coefficient)` (the rounding's CRT work
    /// depends on the limb count of the basis it runs in).
    pub round_coeffs: u64,
    /// The limb count of the basis the rounding runs in (2 or 3).
    pub round_limbs: u64,
}

impl std::ops::Add for OpCount {
    type Output = OpCount;
    fn add(self, o: OpCount) -> OpCount {
        assert!(self.round_limbs == 0 || o.round_limbs == 0 || self.round_limbs == o.round_limbs, "mixed bases: count separately");
        OpCount {
            ntt: self.ntt + o.ntt,
            pmul: self.pmul + o.pmul,
            prg_words: self.prg_words + o.prg_words,
            round_coeffs: self.round_coeffs + o.round_coeffs,
            round_limbs: self.round_limbs.max(o.round_limbs),
        }
    }
}

impl OpCount {
    pub fn times(self, k: u64) -> OpCount {
        OpCount { ntt: self.ntt * k, pmul: self.pmul * k, prg_words: self.prg_words * k, round_coeffs: self.round_coeffs * k, round_limbs: self.round_limbs }
    }
}

/// Public parameters of the HSS: the RNS basis and the public offset generator.
pub struct Hss {
    pub rns: Rns,
    pub prg: PublicPrg,
}

/// One party's share of a memory value: `v` shares `y`, `sv` shares `s*y`, both mod `p` in coefficient form.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MemShare {
    pub v: Vec<u64>,
    pub sv: Vec<u64>,
}

/// A public input encoding `C`, entries in Montgomery form in the NTT domain, row-major `[c00, c01, c10, c11]`.
#[derive(Clone)]
pub struct InputCt {
    pub c: [Vec<u64>; 4],
}

impl InputCt {
    /// Bytes of public data in this encoding (`4` ring elements mod `q`, `8` bytes per residue as stored).
    pub fn stored_bytes(&self) -> usize {
        self.c.iter().map(|v| v.len() * 8).sum()
    }
}

/// The garbler's secret: `s` (signed) and its NTT image in the HSS basis.
pub struct HssSecret {
    pub s: Vec<i64>,
    s_hat: Vec<u64>,
}

impl Hss {
    pub fn new(n: usize, moduli: &[u64], prg_seed: [u8; 16]) -> Self {
        Self { rns: Rns::new(n, moduli), prg: PublicPrg::new(prg_seed) }
    }

    pub fn n(&self) -> usize {
        self.rns.n
    }

    /// The count for one [`Hss::mul`] (one party).
    pub fn mul_count(&self) -> OpCount {
        let l = self.rns.limbs() as u64;
        let n = self.n() as u64;
        OpCount { ntt: 4 * l, pmul: 4 * l * n, prg_words: 2 * l * n, round_coeffs: 2 * n, round_limbs: l }
    }

    pub fn secret(&self, s: &[i64]) -> HssSecret {
        let mut s_hat = self.rns.from_signed(s);
        self.rns.forward(&mut s_hat);
        self.rns.to_mont(&mut s_hat);
        HssSecret { s: s.to_vec(), s_hat }
    }

    /// `Delta * m` as an element of `R_q` (non-zero only in limb 0, since `Delta = 0` mod the other limbs).
    fn delta_times(&self, m: &[i64]) -> Vec<u64> {
        let rns = &self.rns;
        let p = rns.p();
        let d = (rns.delta % p as u128) as u64;
        let mut out = rns.zero();
        for (o, &v) in out[..rns.n].iter_mut().zip(m) {
            *o = ((v.rem_euclid(p as i64) as u128 * d as u128) % p as u128) as u64;
        }
        out
    }

    /// Encode input `x` (a polynomial with small signed coefficients).
    pub fn encode_input(&self, sk: &HssSecret, x: &[i64], rng: &mut SecretRng) -> InputCt {
        let rns = &self.rns;
        let sx = super::ring::negacyclic_mul_i64(&sk.s, x);
        let row = |m: &[i64], rng: &mut SecretRng| -> (Vec<u64>, Vec<u64>) {
            let a = sample_uniform(rng, rns); // uniform in the NTT domain
            let mut body = self.delta_times(m);
            let e = rns.from_signed(&sample_cbd(rng, rns.n));
            rns.add_assign(&mut body, &e);
            rns.forward(&mut body);
            rns.mul_sub(&mut body, &a, &sk.s_hat); // -a s
            (body, a)
        };
        let (mut c00, mut c01) = row(x, rng);
        let (mut c10, mut c11) = row(&sx, rng);
        for c in [&mut c00, &mut c01, &mut c10, &mut c11] {
            rns.to_mont(c);
        }
        InputCt { c: [c00, c01, c10, c11] }
    }

    /// Garbler-dealt shares of memory value `y` (for tests and for loading values the garbler knows).
    pub fn deal_memory(&self, sk: &HssSecret, y: &[i64], rng: &mut SecretRng) -> (MemShare, MemShare) {
        let p = self.rns.p();
        let n = self.n();
        let sy = super::ring::negacyclic_mul_i64(&sk.s, y);
        let g = MemShare { v: super::ring::sample_key_mod_p(rng, p, n, 0), sv: super::ring::sample_key_mod_p(rng, p, n, 0) };
        let add = |a: &[u64], b: &[i64]| -> Vec<u64> { a.iter().zip(b).map(|(&x, &y)| ((x as i128 + y as i128).rem_euclid(p as i128)) as u64).collect() };
        let e = MemShare { v: add(&g.v, y), sv: add(&g.sv, &sy) };
        (g, e)
    }

    /// `u = C t + r` mod `q` in the coefficient domain, both components (before rounding).
    pub fn mul_unrounded(&self, ct: &InputCt, t: &MemShare, id: u64) -> [Vec<u64>; 2] {
        let rns = &self.rns;
        let mut v = rns.zero();
        let mut sv = rns.zero();
        rns.lift_from_p(&t.v, &mut v);
        rns.lift_from_p(&t.sv, &mut sv);
        rns.forward(&mut v);
        rns.forward(&mut sv);
        let ln = rns.limbs() * rns.n;
        let mut off = vec![0u64; 2 * ln];
        self.prg.fill(rns, id, 2, &mut off);
        let (r0, r1) = off.split_at_mut(ln);
        rns.mul_acc(r0, &v, &ct.c[0]);
        rns.mul_acc(r0, &sv, &ct.c[1]);
        rns.mul_acc(r1, &v, &ct.c[2]);
        rns.mul_acc(r1, &sv, &ct.c[3]);
        rns.inverse(r0);
        rns.inverse(r1);
        [r0.to_vec(), r1.to_vec()]
    }

    /// Mult(input, memory) for one party; `id` must be unique per multiplication and equal for both parties.
    pub fn mul(&self, ct: &InputCt, t: &MemShare, id: u64) -> MemShare {
        let [u0, u1] = self.mul_unrounded(ct, t, id);
        let n = self.n();
        let mut out = MemShare { v: vec![0; n], sv: vec![0; n] };
        self.rns.round_to_p(&u0, &mut out.v);
        self.rns.round_to_p(&u1, &mut out.sv);
        out
    }

    pub fn add(&self, a: &MemShare, b: &MemShare) -> MemShare {
        let p = self.rns.p();
        let f = |x: &[u64], y: &[u64]| -> Vec<u64> { x.iter().zip(y).map(|(&a, &b)| { let s = a + b; if s >= p { s - p } else { s } }).collect() };
        MemShare { v: f(&a.v, &b.v), sv: f(&a.sv, &b.sv) }
    }

    pub fn sub(&self, a: &MemShare, b: &MemShare) -> MemShare {
        let p = self.rns.p();
        let f = |x: &[u64], y: &[u64]| -> Vec<u64> { x.iter().zip(y).map(|(&a, &b)| if a >= b { a - b } else { a + p - b }).collect() };
        MemShare { v: f(&a.v, &b.v), sv: f(&a.sv, &b.sv) }
    }

    /// Multiply both shares by a public residue `c` mod `p` (an integer, or an inverse such as `2^{-1}`).
    pub fn scale(&self, a: &MemShare, c: u64) -> MemShare {
        let ctx = self.rns.ctx(0);
        let cm = ctx.to_mont(c);
        let f = |x: &[u64]| -> Vec<u64> { x.iter().map(|&a| ctx.mul(a, cm)).collect() };
        MemShare { v: f(&a.v), sv: f(&a.sv) }
    }

    /// `c^{-1} mod p`.
    pub fn inv_mod_p(&self, c: u64) -> u64 {
        let p = self.rns.p();
        super::ring::pow_mod(c % p, p - 2, p)
    }

    /// The reconstructed pair `(t_E - t_G)` as centered integers, for checking against the clear values.
    pub fn open(&self, g: &MemShare, e: &MemShare) -> (Vec<i64>, Vec<i64>) {
        let p = self.rns.p();
        let f = |a: &[u64], b: &[u64]| -> Vec<i64> {
            a.iter().zip(b).map(|(&x, &y)| self.rns.center_p(if x >= y { x - y } else { x + p - y })).collect()
        };
        (f(&e.v, &g.v), f(&e.sv, &g.sv))
    }

    /// Per-share difference of the centered lifts, `lift(t_E) - lift(t_G)` over `Z`, which is what the next
    /// multiplication consumes; equal to `open` unless a lift wrapped.
    pub fn open_lifted(&self, g: &MemShare, e: &MemShare) -> (Vec<i64>, Vec<i64>) {
        let f = |a: &[u64], b: &[u64]| -> Vec<i64> { a.iter().zip(b).map(|(&x, &y)| self.rns.center_p(x) - self.rns.center_p(y)).collect() };
        (f(&e.v, &g.v), f(&e.sv, &g.sv))
    }
}

#[cfg(test)]
pub(crate) mod tests {
    use super::super::ring::{negacyclic_mul_i64, P61, Q17, Q62A};
    use super::*;
    use rand::{RngCore, SeedableRng};

    pub(crate) fn seed16(x: u8) -> [u8; 16] {
        [x; 16]
    }

    struct Outcome {
        coeff_failures: u64,
        predicted: f64,
        coeffs: u64,
        max_noise: i128,
        worst_bound: f64,
        mults: u64,
    }

    /// Run `mults` independent multiplications of a random bit-polynomial input by a random bit-polynomial
    /// memory value and compare with the clear product; record the realized noise `C (y, s y) - Delta (xy, sxy)`.
    fn run(n: usize, moduli: &[u64], mults: u64, seed: u64) -> Outcome {
        let hss = Hss::new(n, moduli, seed16(9));
        let mut rng = SecretRng::seed_from_u64(seed);
        let s = super::super::ring::sample_ternary(&mut rng, n);
        let sk = hss.secret(&s);
        let delta = hss.rns.delta as f64;
        let mut out = Outcome { coeff_failures: 0, predicted: 0.0, coeffs: 0, max_noise: 0, worst_bound: 0.0, mults };
        let p = hss.rns.p();
        for m in 0..mults {
            let x: Vec<i64> = (0..n).map(|_| (rng.next_u32() & 1) as i64).collect();
            let y: Vec<i64> = (0..n).map(|_| (rng.next_u32() & 1) as i64).collect();
            let ct = hss.encode_input(&sk, &x, &mut rng);
            let (tg, te) = hss.deal_memory(&sk, &y, &mut rng);
            let ug = hss.mul_unrounded(&ct, &tg, m);
            let ue = hss.mul_unrounded(&ct, &te, m);
            let xy = negacyclic_mul_i64(&x, &y);
            let sxy = negacyclic_mul_i64(&s, &xy);
            // Realized noise per coefficient: (u_E - u_G) - Delta * m, centered mod q.
            let l1: i64 = y.iter().map(|v| v.abs()).sum();
            out.worst_bound = out.worst_bound.max(21.0 * l1 as f64);
            for (comp, want) in [&xy, &sxy].iter().enumerate() {
                let mut diff = ue[comp].clone();
                hss.rns.sub_assign(&mut diff, &ug[comp]);
                let dm = hss.delta_times(want);
                hss.rns.sub_assign(&mut diff, &dm);
                for j in 0..n {
                    let noise = hss.rns.center_q(&diff, j);
                    out.max_noise = out.max_noise.max(noise.abs());
                    out.predicted += noise.unsigned_abs() as f64 / delta;
                }
            }
            let mut g = MemShare { v: vec![0; n], sv: vec![0; n] };
            let mut e = g.clone();
            hss.rns.round_to_p(&ug[0], &mut g.v);
            hss.rns.round_to_p(&ug[1], &mut g.sv);
            hss.rns.round_to_p(&ue[0], &mut e.v);
            hss.rns.round_to_p(&ue[1], &mut e.sv);
            let (ov, osv) = hss.open(&g, &e);
            for j in 0..n {
                out.coeff_failures += u64::from(ov[j] != xy[j]) + u64::from(osv[j] != sxy[j]);
            }
            out.coeffs += 2 * n as u64;
            let _ = p;
        }
        out
    }

    fn report(tag: &str, n: usize, o: &Outcome, delta: f64) {
        let bound_per_mult = 2.0 * n as f64 * o.worst_bound / delta;
        println!(
            "{tag}: N={n} mults={} failures={} predicted(sum|noise|/Delta)={:.3e} max|noise|={} worst-case |noise| bound={} analytic per-mult failure bound={:.3e}",
            o.mults, o.coeff_failures, o.predicted, o.max_noise, o.worst_bound, bound_per_mult
        );
    }

    #[test]
    fn mult_matches_clear_product_n4096_and_n8192() {
        for (n, mults) in [(1usize << 12, 6u64), (1 << 13, 4)] {
            let o = run(n, &[P61, Q62A], mults, 11 + n as u64);
            report("bks-mult", n, &o, Q62A as f64);
            assert!(o.max_noise as f64 <= o.worst_bound, "realized noise above the analytic bound");
            assert_eq!(o.coeff_failures, 0);
        }
    }

    /// Same code, `Delta = 65537`: the observed failure count must match `sum_j |noise_j| / Delta` (exact
    /// expectation, because the public offset makes the garbler's residue uniform) to within 5 sigma.
    #[test]
    fn reduced_gap_failure_rate_matches_prediction() {
        let n = 1 << 12;
        let o = run(n, &[P61, Q17], 8, 5);
        report("bks-reduced-gap", n, &o, Q17 as f64);
        assert!(o.predicted > 50.0, "experiment must be in the frequent-failure regime");
        let dev = (o.coeff_failures as f64 - o.predicted).abs();
        assert!(dev <= 5.0 * o.predicted.sqrt() + 1.0, "observed {} vs predicted {:.1}", o.coeff_failures, o.predicted);
    }

    /// A depth-3 chain `x1 * (x2 * (x3 * y))` with constant inputs, plus additions and a mod-p scaling.
    #[test]
    fn chained_mults_adds_and_halving_match_clear() {
        let n = 1 << 12;
        let hss = Hss::new(n, &[P61, Q62A], seed16(4));
        let mut rng = SecretRng::seed_from_u64(77);
        let s = super::super::ring::sample_ternary(&mut rng, n);
        let sk = hss.secret(&s);
        let konst = |c: i64| -> Vec<i64> { let mut v = vec![0i64; n]; v[0] = c; v };
        let cts: Vec<InputCt> = [1i64, -1, 1].iter().map(|&c| hss.encode_input(&sk, &konst(c), &mut rng)).collect();
        let (mut g, mut e) = hss.deal_memory(&sk, &konst(2), &mut rng);
        let mut val = 2i64;
        for (i, (ct, c)) in cts.iter().zip([1i64, -1, 1]).enumerate() {
            g = hss.mul(ct, &g, 100 + i as u64);
            e = hss.mul(ct, &e, 100 + i as u64);
            val *= c;
        }
        // (val + val) / 2 = val via the mod-p inverse of 2.
        let h = hss.inv_mod_p(2);
        let g2 = hss.scale(&hss.add(&g, &g), h);
        let e2 = hss.scale(&hss.add(&e, &e), h);
        let (ov, osv) = hss.open_lifted(&g2, &e2);
        let want_v = konst(val);
        assert_eq!(ov, want_v);
        assert_eq!(osv, negacyclic_mul_i64(&s, &want_v));
        let _ = P61;
    }
}
