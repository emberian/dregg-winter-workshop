//! Algebraic homomorphic MAC over RLWE (ILL25a, ePrint 2024/2073; Fickes–He–Lin Def. 4.8), privacy-free form.
//!
//! - **Wire** with bit `x`: the garbler holds a key `k in R_p`, the evaluator holds `x` and the tag
//!   `sigma = k + s x` (centered lifts, exact over `R`).
//! - **Public data** (CP-RLWE, Fickes–He–Lin Def. 4.7): `a`, `b = s a + e_1`, `c = s^2 a + e_2 + Delta s` in
//!   `R_q`.
//! - **Mult** of wires `x, y`: since `k_x k_y = sigma_x sigma_y - s (y sigma_x + x sigma_y) + s^2 x y` over `R`,
//!   - EvalTag: `d_E = a sigma_x sigma_y - b (y sigma_x + x sigma_y) + c x y + r`,
//!   - EvalKey: `d_G = a k_x k_y + r`,
//!
//!   and `d_E - d_G = Delta s x y - e_1 (y sigma_x + x sigma_y) + e_2 x y` mod `q`; rounding
//!   `floor(d / Delta) mod p` gives a tag/key pair for `xy`. `r` is the public offset of [`super::ring::PublicPrg`].
//! - Linear maps act on tags and keys alike; constants use the authenticated wire `1` (tag `k_1 + s`).
//!
//! ## Error analysis
//!
//! `p = P61`, `Delta = Q62A * Q62B ~ 2^124`, `log2 q ~ 185`. The noise is dominated by `e_1 sigma` with
//! `|sigma| <= p/2`: worst case `|noise_j| <= 2 * 21 * N * p/2 + 21 ~ 21 N p`, i.e. `2^78.4` at `N = 2^13`, so one
//! multiplication fails with probability at most `N * 21 N p / Delta`: `2^-32.6` at `N = 2^13`, `2^-30.6` at
//! `N = 2^14` (worst case; the realized noise is a sum of `N` independent terms and sits near `sqrt(N) p`, which
//! [`tests::mult_tag_equation_holds_and_noise_is_within_bound`] measures). Lifting a fresh tag fails with
//! probability at most `N * |s x y|_inf / p <= N / p`.
//!
//! Security: `log2 q ~ 185` needs `N >= 2^13` for 128-bit RLWE with a ternary secret (`<= 218` bits at
//! `N = 2^13`); `N = 2^12` is a timing point only.

use super::bks::OpCount;
use super::ring::{sample_cbd, sample_key_mod_p, sample_uniform, PublicPrg, Rns, SecretRng};

/// Public data of the aHMAC.
pub struct AhmacPd {
    pub rns: Rns,
    pub prg: PublicPrg,
    /// `a * R^2` (so one Montgomery product with a plain operand yields Montgomery form), NTT domain.
    a_mm: Vec<u64>,
    b_m: Vec<u64>,
    /// `c` in plain NTT form (added, never multiplied).
    c_plain: Vec<u64>,
}

/// The garbler's MAC secret (shared with the HSS): `s` and its image mod `p`.
pub struct AhmacSecret {
    pub s: Vec<i64>,
    pub s_mod_p: Vec<u64>,
}

impl AhmacPd {
    /// KeyGen: sample the public data for secret `s`.
    pub fn keygen(n: usize, moduli: &[u64], s: &[i64], prg_seed: [u8; 16], rng: &mut SecretRng) -> (AhmacPd, AhmacSecret) {
        let rns = Rns::new(n, moduli);
        let mut s_hat = rns.from_signed(s);
        rns.forward(&mut s_hat);
        let mut s_hat_m = s_hat.clone();
        rns.to_mont(&mut s_hat_m);
        let a = sample_uniform(rng, &rns); // NTT domain, plain
        let mut a_m = a.clone();
        rns.to_mont(&mut a_m);
        // b = s a + e1
        let mut b = rns.from_signed(&sample_cbd(rng, n));
        rns.forward(&mut b);
        rns.mul_acc(&mut b, &s_hat, &a_m);
        // c = s^2 a + e2 + Delta s
        let mut s2a = rns.zero();
        rns.mul(&mut s2a, &s_hat, &a_m);
        let mut c = rns.zero();
        rns.mul(&mut c, &s2a, &s_hat_m);
        let mut e2 = rns.from_signed(&sample_cbd(rng, n));
        let p = rns.p();
        let d = (rns.delta % p as u128) as u64;
        for (o, &v) in e2[..n].iter_mut().zip(s) {
            let ds = ((v.rem_euclid(p as i64) as u128 * d as u128) % p as u128) as u64;
            let t = *o + ds;
            *o = if t >= p { t - p } else { t };
        }
        rns.forward(&mut e2);
        rns.add_assign(&mut c, &e2);
        let mut a_mm = a_m;
        rns.to_mont(&mut a_mm);
        let mut b_m = b;
        rns.to_mont(&mut b_m);
        let s_mod_p = super::ring::to_mod_p(s, p);
        (AhmacPd { rns, prg: PublicPrg::new(prg_seed), a_mm, b_m, c_plain: c }, AhmacSecret { s: s.to_vec(), s_mod_p })
    }

    pub fn n(&self) -> usize {
        self.rns.n
    }

    /// Bytes of the one-time public data `(a, b, c)` as stored (8 bytes per residue).
    pub fn pd_bytes(&self) -> usize {
        3 * self.rns.limbs() * self.rns.n * 8
    }

    /// Auth: a fresh key for bit `x` and the evaluator's tag. The key is drawn with margin 1 so the tag's
    /// centered lift never wraps.
    pub fn auth(&self, sk: &AhmacSecret, x: u8, rng: &mut SecretRng) -> (Vec<u64>, Vec<u64>) {
        let p = self.rns.p();
        let k = sample_key_mod_p(rng, p, self.n(), 1);
        let tag = if x == 0 { k.clone() } else { k.iter().zip(&sk.s_mod_p).map(|(&a, &b)| { let t = a + b; if t >= p { t - p } else { t } }).collect() };
        (k, tag)
    }

    /// Lift a tag or key into the basis and take its NTT (`limbs` forward NTTs).
    pub fn to_ntt(&self, t: &[u64]) -> Vec<u64> {
        let mut out = self.rns.zero();
        self.rns.lift_from_p(t, &mut out);
        self.rns.forward(&mut out);
        out
    }

    fn finish(&self, mut d: Vec<u64>, id: u64) -> Vec<u64> {
        let ln = self.rns.limbs() * self.n();
        let mut off = vec![0u64; ln];
        self.prg.fill(&self.rns, id, 1, &mut off);
        self.rns.add_assign(&mut d, &off);
        self.rns.inverse(&mut d);
        let mut out = vec![0u64; self.n()];
        self.rns.round_to_p(&d, &mut out);
        out
    }

    /// EvalTag for one product, from the NTT images of the two operand tags and their bits.
    pub fn eval_tag_mul(&self, sx: &[u64], sy: &[u64], x: u8, y: u8, id: u64) -> Vec<u64> {
        self.finish(self.eval_tag_mul_unrounded(sx, sy, x, y), id)
    }

    /// `d_E` in the NTT domain without the offset (for noise measurements).
    pub fn eval_tag_mul_unrounded(&self, sx: &[u64], sy: &[u64], x: u8, y: u8) -> Vec<u64> {
        let rns = &self.rns;
        let mut t = rns.zero();
        rns.mul(&mut t, sx, &self.a_mm); // Montgomery form of a*sx
        let mut d = rns.zero();
        rns.mul(&mut d, &t, sy); // plain a*sx*sy
        if y == 1 {
            rns.mul_sub(&mut d, sx, &self.b_m);
        }
        if x == 1 {
            rns.mul_sub(&mut d, sy, &self.b_m);
        }
        if x == 1 && y == 1 {
            rns.add_assign(&mut d, &self.c_plain);
        }
        d
    }

    /// EvalKey for one product, from the NTT images of the two operand keys.
    pub fn eval_key_mul(&self, kx: &[u64], ky: &[u64], id: u64) -> Vec<u64> {
        self.finish(self.eval_key_mul_unrounded(kx, ky), id)
    }

    pub fn eval_key_mul_unrounded(&self, kx: &[u64], ky: &[u64]) -> Vec<u64> {
        let rns = &self.rns;
        let mut t = rns.zero();
        rns.mul(&mut t, kx, &self.a_mm);
        let mut d = rns.zero();
        rns.mul(&mut d, &t, ky);
        d
    }

    /// The count for one product (one party), excluding the operands' forward NTTs (which are cached per wire
    /// and counted where they are taken): `bits = None` is EvalKey (2 pointwise passes), `Some((x, y))` is
    /// EvalTag (`2 + x + y` passes).
    pub fn mul_count(&self, bits: Option<(u8, u8)>) -> OpCount {
        let l = self.rns.limbs() as u64;
        let n = self.n() as u64;
        let passes = 2 + bits.map_or(0, |(x, y)| (x + y) as u64);
        OpCount { ntt: l, pmul: passes * l * n, prg_words: l * n, round_coeffs: n, round_limbs: l }
    }

    /// The count for one operand's forward transform.
    pub fn to_ntt_count(&self) -> OpCount {
        OpCount { ntt: self.rns.limbs() as u64, ..Default::default() }
    }

    /// `a + b`, `a - b`, `c * a` on tags or keys mod `p`.
    pub fn lin(&self, terms: &[(i64, &[u64])]) -> Vec<u64> {
        let p = self.rns.p();
        let ctx = self.rns.ctx(0);
        let n = self.n();
        let mut out = vec![0u64; n];
        for &(c, v) in terms {
            let cm = c.rem_euclid(p as i64) as u64;
            match cm {
                0 => continue,
                1 => {
                    for (o, &x) in out.iter_mut().zip(v) {
                        let s = *o + x;
                        *o = if s >= p { s - p } else { s };
                    }
                }
                _ if cm == p - 1 => {
                    for (o, &x) in out.iter_mut().zip(v) {
                        *o = if *o >= x { *o - x } else { *o + p - x };
                    }
                }
                _ => {
                    let c_mont = ctx.to_mont(cm);
                    for (o, &x) in out.iter_mut().zip(v) {
                        let s = *o + ctx.mul(x, c_mont);
                        *o = if s >= p { s - p } else { s };
                    }
                }
            }
        }
        out
    }

    /// The tag equation `tag - key = s z` mod `p` (what the designated verifier checks).
    pub fn verify(&self, sk: &AhmacSecret, key: &[u64], tag: &[u64], z: i64) -> bool {
        let p = self.rns.p();
        let zp = z.rem_euclid(p as i64) as u64;
        tag.iter().zip(key).zip(&sk.s_mod_p).all(|((&t, &k), &s)| {
            let d = if t >= k { t - k } else { t + p - k };
            d == ((zp as u128 * s as u128) % p as u128) as u64
        })
    }

    /// The stronger integer form: `lift(tag) - lift(key) = s z` over `Z`, which the next multiplication needs.
    pub fn verify_lifted(&self, sk: &AhmacSecret, key: &[u64], tag: &[u64], z: i64) -> bool {
        tag.iter().zip(key).zip(&sk.s).all(|((&t, &k), &s)| self.rns.center_p(t) - self.rns.center_p(k) == s * z)
    }
}

#[cfg(test)]
mod tests {
    use super::super::bks::tests::seed16;
    use super::super::ring::{sample_ternary, P61, Q30, Q42, Q62A, Q62B};
    use super::*;
    use rand::SeedableRng;

    /// Measure the realized noise `d_E - d_G - Delta s xy` and the failures of `mults` products.
    fn run(n: usize, moduli: &[u64], mults: usize, seed: u64) -> (u64, f64, i128, f64) {
        let mut rng = SecretRng::seed_from_u64(seed);
        let s = sample_ternary(&mut rng, n);
        let (pd, sk) = AhmacPd::keygen(n, moduli, &s, seed16(3), &mut rng);
        let delta = pd.rns.delta as f64;
        let p = pd.rns.p() as f64;
        let mut fails = 0u64;
        let mut predicted = 0.0;
        let mut max_noise = 0i128;
        for i in 0..mults {
            let (x, y) = ((i & 1) as u8, ((i >> 1) & 1) as u8);
            let (x, y) = if i >= 4 { (1, 1) } else { (x, y) };
            let (kx, tx) = pd.auth(&sk, x, &mut rng);
            let (ky, ty) = pd.auth(&sk, y, &mut rng);
            let (hkx, hky, htx, hty) = (pd.to_ntt(&kx), pd.to_ntt(&ky), pd.to_ntt(&tx), pd.to_ntt(&ty));
            // noise
            let mut de = pd.eval_tag_mul_unrounded(&htx, &hty, x, y);
            let dg = pd.eval_key_mul_unrounded(&hkx, &hky);
            pd.rns.sub_assign(&mut de, &dg);
            pd.rns.inverse(&mut de);
            let z = (x & y) as i64;
            for j in 0..n {
                let mut v = pd.rns.center_q(&de, j);
                if z == 1 {
                    // subtract Delta * s_j
                    v -= pd.rns.delta as i128 * s[j] as i128;
                }
                max_noise = max_noise.max(v.abs());
                predicted += v.unsigned_abs() as f64 / delta;
            }
            let kz = pd.eval_key_mul(&hkx, &hky, 1000 + i as u64);
            let tz = pd.eval_tag_mul(&htx, &hty, x, y, 1000 + i as u64);
            let pz = pd.rns.p();
            for j in 0..n {
                let d = if tz[j] >= kz[j] { tz[j] - kz[j] } else { tz[j] + pz - kz[j] };
                fails += u64::from(pd.rns.center_p(d) != s[j] * z);
            }
        }
        let bound = 21.0 * n as f64 * p + 21.0;
        (fails, predicted, max_noise, bound)
    }

    #[test]
    fn mult_tag_equation_holds_and_noise_is_within_bound() {
        for n in [1usize << 12, 1 << 13] {
            let (fails, predicted, max_noise, bound) = run(n, &[P61, Q62A, Q62B], 6, 21 + n as u64);
            println!(
                "ahmac-mult: N={n} failures={fails} predicted={predicted:.3e} max|noise|=2^{:.2} worst bound=2^{:.2} analytic per-mult failure bound={:.3e}",
                (max_noise as f64).log2(),
                bound.log2(),
                n as f64 * bound / ((Q62A as f64) * (Q62B as f64))
            );
            assert!((max_noise as f64) <= bound);
            assert_eq!(fails, 0);
        }
    }

    /// `p ~ 2^30`, `Delta ~ 2^42`: failures are frequent, and their count must match `sum_j |noise_j| / Delta`.
    #[test]
    fn reduced_gap_failure_rate_matches_prediction() {
        let n = 1 << 12;
        let (fails, predicted, _, _) = run(n, &[Q30, Q42], 8, 3);
        println!("ahmac-reduced-gap: N={n} failures={fails} predicted={predicted:.1}");
        assert!(predicted > 50.0);
        assert!((fails as f64 - predicted).abs() <= 5.0 * predicted.sqrt() + 1.0, "observed {fails} vs predicted {predicted:.1}");
    }
}
