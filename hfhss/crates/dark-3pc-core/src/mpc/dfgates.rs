//! Dealer-free random bits and polynomial checks for `--dealer-free`.
//!
//! In dealer mode the truncation masks ([`Party::trunc_x`]) are dealt bit by bit by the call's custodian `d`, and every
//! polynomial check or evaluation ([`Party::poly_core`]) uses a power tuple `(alpha, .., alpha^K)` dealt by one
//! custodian. Under `--dealer-free` neither is dealt:
//!
//! - **Bits.** Each pair `{i, j}` derives a bit `r_ij` from its pair seed; [`Party::auth_known`] authenticates it with
//!   no messages (a holder that uses another value leaves a MAC error in the key part it does not hold). The bit is
//!   `r_da xor r_ab xor r_bd`, two verified PCG products ([`Party::mul_map_at`]) on the arithmetic form
//!   `x + y - 2xy`. Every custodian misses one of the three pair bits, so none knows the result. The result is a bit
//!   by construction, so no bit check (and no power tuple) is needed; a non-bit input shows up as a MAC error at the
//!   first product's opening (deviation `dfbit_pair`).
//! - **Polynomials.** `prod_r (x - r)` is computed as a product tree of verified PCG multiplications and zero-tested
//!   by MACs on the last product's pair; `sum_j c_j x^j` by Horner's rule.

use super::*;

/// Extra masks drawn for `n` kept ones: the least `k` with `P[more than k of n + k masks rejected] < 2^-40`, each
/// mask rejected with probability `2^-7`, by the smaller of two upper bounds on that tail: the union bound
/// `C(n + k, k + 1) 2^(-7 (k + 1))` (tight for small `n`) and the Chernoff bound `exp(-d^2 mu / (2 + d))` with
/// `mu = (n + k) / 128`, `k + 1 = (1 + d) mu` (tight for large `n`).
pub(super) fn mask_slack(n: usize) -> usize {
    let mut k = 0usize;
    loop {
        let (kk, m) = ((k + 1) as f64, (n + k) as f64);
        // log2 C(m, k + 1) <= (k + 1) log2(e m / (k + 1))
        let union = kk * ((std::f64::consts::E * m / kk).log2() - 7.0);
        let mu = m / 128.0;
        let d = kk / mu - 1.0;
        let chernoff = if d > 0.0 { -(d * d * mu / (2.0 + d)) / std::f64::consts::LN_2 } else { 0.0 };
        if union.min(chernoff) < -40.0 {
            return k;
        }
        k += 1;
    }
}

/// `nb` uniform bits from a stream, 128 per block.
fn stream_bits(s: &mut Stream, nb: usize) -> Vec<u64> {
    let mut out = Vec::with_capacity(nb);
    while out.len() < nb {
        let w = s.u128();
        out.extend((0..128.min(nb - out.len())).map(|k| ((w >> k) & 1) as u64));
    }
    out
}

impl Party {
    /// `nb` random authenticated bits, pair-held by `d`'s evaluators (`d` gets zeros), with no dealer.
    pub(super) fn df_bits(&mut self, d: usize, nb: usize) -> Au {
        let (c, d, a, b) = self.begin(Some(d));
        let me = self.id;
        let pairs = [(d, a), (a, b), (b, d)];
        let mut r: Vec<Au> = Vec::with_capacity(3);
        for (k, &(i, j)) in pairs.iter().enumerate() {
            let mut v = if me == i || me == j {
                let mut s = self.ps(if me == i { j } else { i }, "dfb/bit", c);
                Some(stream_bits(&mut s, nb))
            } else {
                None
            };
            // Malicious-custodian test: `a`, the value holder of `r_ab`, authenticates the non-bit 2. Its MAC share is
            // consistent with 2 but `b`'s is not, so the MAC check at the first product's opening rejects it.
            if k == 1 && me == a && self.fire("dfbit_pair") {
                v.as_mut().unwrap()[0] = 2;
            }
            r.push(self.auth_known([i, j], v.as_deref(), nb));
        }
        let ident: Vec<u32> = (0..nb as u32).collect();
        let xor = |p: &mut Party, x: &Au, y: &Au| -> Au {
            let xy = p.mul_map_at(x, y, &ident, Some(d));
            let m2 = fp61_sub(0, 2);
            x.add(y).add(&xy.lin(|w| w.iter().map(|&t| fp61_mul(m2, t)).collect()))
        };
        let x = xor(self, &r[0], &r[1]);
        let bits = xor(self, &x, &r[2]);
        self.to_pair(&bits, d)
    }

    /// Preprocessing: `counts[d]` dealer-free masks for truncations with dealer `d`, before any input exists.
    pub fn prefill_masks(&mut self, counts: [usize; 3]) {
        // The counts set every later call index, PCG cursor and pool branch: all custodians must agree on them.
        let mine: Vec<u64> = counts.iter().map(|&c| c as u64).collect();
        let others: Vec<usize> = (0..3).filter(|&j| j != self.id).collect();
        let got = self.net.exchange(others.iter().map(|&j| (j, enc_u64(&mine))).collect(), &others, Traffic::Offline);
        for (j, g) in others.iter().zip(got) {
            assert_eq!(wire_value(dec_words(&g)), mine, "custodian {}: mask prefill counts differ from custodian {j}'s", self.id);
        }
        // In chunks, so generation never holds more than one chunk's intermediate products; `d` stores nothing (its
        // shares are zeros) and only counts.
        const CHUNK: usize = 1 << 15;
        for d in 0..3 {
            let mut left = counts[d];
            let (mut pool, mut count) = (Au::zeros(0), 0usize);
            while left > 0 {
                let k = left.min(CHUNK);
                let b = self.df_mask_bits(d, k);
                if self.id != d {
                    pool.extend(&b);
                }
                count += k;
                left -= k;
            }
            self.mask_pool[d] = (pool, 0, count);
        }
    }

    /// `n` masks for a truncation with dealer `d`: from the preprocessed pool while it lasts, else generated now. All
    /// custodians hold pools of the same sizes, so they take the same branch.
    pub(super) fn masks_for(&mut self, d: usize, n: usize) -> Au {
        const NB: usize = 61;
        self.masks_used[d] += n as u64;
        let me = self.id;
        let (pool, next, count) = &mut self.mask_pool[d];
        if *count >= *next + n {
            let r = if me == d { Au::zeros(NB * n) } else { pool.range(NB * *next..NB * (*next + n)) };
            *next += n;
            return r;
        }
        self.masks_inline[d] += n as u64;
        self.df_mask_bits(d, n)
    }

    /// `n` dealer-free truncation masks as 61 authenticated bits each (element `e`'s bit `i` at `e * 61 + i`), pair-held
    /// by `d`'s evaluators, each mask uniform on `[0, p - 1)`.
    ///
    /// `df_bits` gives `u` uniform on `[0, 2^61)`, but `p = 2^61 - 2^54 + 1`: reduced mod `p`, the values below `2^54 - 1`
    /// would carry twice the weight, and `z = x + u` would leak `x` at statistical distance about `2^-7` per element.
    /// So `n + mask_slack(n)` masks are drawn and a mask is rejected when its top 7 bits are all 1 (`u >= p - 1`): the
    /// product of those bits is computed with verified products and opened (MAC-checked) to `d`'s evaluators, which
    /// reveals only the rejection. Running out of masks (negligible probability) aborts.
    pub(super) fn df_mask_bits(&mut self, d: usize, n: usize) -> Au {
        let t0 = std::time::Instant::now();
        let r = if self.stubs.iter().any(|s| s == "df_bits") { self.stub_mask_bits(d, n) } else { self.df_mask_bits_inner(d, n) };
        *self.comp_ms.entry("df_mask_bits").or_default() += t0.elapsed().as_secs_f64() * 1e3;
        r
    }

    /// Measurement stub (`measure_stubs` only): mask bits from the seed `a` and `b` share, so both know `u`. No
    /// messages and no products; it exists to time the layer with dealer-free mask generation removed.
    fn stub_mask_bits(&mut self, d: usize, n: usize) -> Au {
        let (c, d, a, b) = self.begin(Some(d));
        let nb = 61 * n;
        let v = if self.id == d {
            None
        } else {
            let mut s = self.ps(if self.id == a { b } else { a }, "stub/bits", c);
            Some(stream_bits(&mut s, nb))
        };
        self.auth_known([a, b], v.as_deref(), nb)
    }

    fn df_mask_bits_inner(&mut self, d: usize, n: usize) -> Au {
        const NB: usize = 61;
        let m = n + mask_slack(n);
        let bits = self.df_bits(d, NB * m);
        #[cfg(test)]
        if self.no_mask_reject {
            return bits.range(0..NB * n);
        }
        // Top bits 54..=60 of every mask, multiplied pairwise down to one value per mask.
        let mut fs: Vec<Au> = (54..NB).map(|i| bits.gather(&(0..m).map(|e| e * NB + i).collect::<Vec<_>>())).collect();
        while fs.len() > 1 {
            let pairs = fs.len() / 2;
            let (mut l, mut r) = (Au::zeros(0), Au::zeros(0));
            for k in 0..pairs {
                l.extend(&fs[2 * k]);
                r.extend(&fs[2 * k + 1]);
            }
            let ident: Vec<u32> = (0..(pairs * m) as u32).collect();
            let prod = self.mul_map_at(&l, &r, &ident, Some(d));
            let rest = if fs.len() % 2 == 1 { fs.pop() } else { None };
            fs = (0..pairs).map(|k| prod.range(k * m..(k + 1) * m)).collect();
            // Every factor is already pair-held by `d`'s evaluators (`df_bits` ends in a hand-over, and each product
            // here has dealer `d`), so no hand-over is needed.
            if let Some(f) = rest {
                fs.push(f);
            }
        }
        let opened = self.open_pair(d, &fs[0], "dfmask_top");
        if self.id == d {
            return Au::zeros(NB * n);
        }
        let keep: Vec<usize> = (0..m).filter(|&e| opened[e] == 0).take(n).collect();
        assert!(opened.iter().all(|&c| c <= 1), "df_mask_bits: top-bit product is not a bit");
        assert_eq!(keep.len(), n, "df_mask_bits: {} of {m} masks rejected; aborting", m - keep.len());
        bits.gather(&keep.iter().flat_map(|&e| e * NB..(e + 1) * NB).collect::<Vec<_>>())
    }

    /// `prod_r (x - r)` by a tree of verified products; returns the value and the dealer whose evaluators hold it.
    pub(super) fn df_poly_roots(&mut self, x: &Au, roots: &[i64]) -> (Au, usize) {
        let t0 = std::time::Instant::now();
        let r = if self.stubs.iter().any(|s| s == "df_poly") {
            // Measurement stub (`measure_stubs` only): no check at all.
            (Au::zeros(x.len()), (self.call % 3) as usize)
        } else {
            self.df_poly_roots_inner(x, roots)
        };
        *self.comp_ms.entry("df_poly_roots").or_default() += t0.elapsed().as_secs_f64() * 1e3;
        r
    }

    fn df_poly_roots_inner(&mut self, x: &Au, roots: &[i64]) -> (Au, usize) {
        assert!(roots.len() >= 2, "df_poly_roots: degree {}", roots.len());
        let n = x.len();
        let mut fs: Vec<Au> = roots.iter().map(|&r| self.add_const(x, fp_from_i128(-(r as i128)))).collect();
        loop {
            let pairs = fs.len() / 2;
            let (mut l, mut r) = (Au::zeros(0), Au::zeros(0));
            for k in 0..pairs {
                l.extend(&fs[2 * k]);
                r.extend(&fs[2 * k + 1]);
            }
            let ident: Vec<u32> = (0..(pairs * n) as u32).collect();
            let d = (self.call % 3) as usize;
            let prod = self.mul_map_at(&l, &r, &ident, Some(d));
            let rest = if fs.len() % 2 == 1 { fs.pop() } else { None };
            fs = (0..pairs).map(|k| prod.range(k * n..(k + 1) * n)).collect();
            if let Some(f) = rest {
                fs.push(f);
            }
            if fs.len() == 1 {
                return (fs.pop().unwrap(), d);
            }
        }
    }

    /// `sum_j coef_j x^j` (field coefficients, degree `>= 2`) by Horner's rule on verified products.
    pub(super) fn df_poly_eval(&mut self, x: &Au, coef: &[u64]) -> Au {
        let t0 = std::time::Instant::now();
        let r = self.df_poly_eval_inner(x, coef);
        *self.comp_ms.entry("df_poly_eval").or_default() += t0.elapsed().as_secs_f64() * 1e3;
        r
    }

    fn df_poly_eval_inner(&mut self, x: &Au, coef: &[u64]) -> Au {
        let kk = coef.len() - 1;
        assert!(kk >= 2);
        let ident: Vec<u32> = (0..x.len() as u32).collect();
        let ck = coef[kk];
        let mut y = self.add_const(&x.lin(|w| w.iter().map(|&t| fp61_mul(ck, t)).collect()), coef[kk - 1]);
        for j in (0..kk - 1).rev() {
            y = self.mul_map_at(&y, x, &ident, None);
            y = self.add_const(&y, coef[j]);
        }
        y
    }
}
