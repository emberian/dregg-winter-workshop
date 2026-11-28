//! `Subring4 = Z[X^16] / (X^64 + 1)` folding challenges, the `E_4` evaluation map, and the opening
//! sumcheck over `Ext5` (`sumcheck.rs`).

use dsig_field::ext5::Ext5;
use dsig_field::fp::Fp;
use dsig_field::par;
use dsig_field::poly::{fold_into, horner, interpolate_coeffs};
use dsig_field::transcript::Transcript;

use crate::ring64::{RING_DIM, Ring64Coeff, fp_from_signed};

/// `SUBRING4_FOLD_MAX_ABS = 2048`: in `Z[X^16]/(X^64 + 1)`, any nonzero difference has
/// `||dc||_inf <= 4096 << 34471` (the exact `min_4d_linf` of `X^4 + 1 = 0 mod p61`!), so `100%`
/// of distinct challenges are units across all 64 NTT slots!
/// Three lanes give a `(4097^4)^3 > 2^144` challenge space; folded vectors stay below `2^56 < p61 / 2`
/// for every [`crate::params::AkitaShape`].
pub const FOLD_LANES: usize = 3;
pub const FOLD_MAX_ABS: i64 = 2_048;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Subring4Chal(pub [i64; 4]);

impl Subring4Chal {
    pub fn sample(tr: &mut Transcript, label: &[u8]) -> Self {
        tr.absorb(b"akita/sub4_fold", label);
        // `challenge_index(13)` is uniform on `[0, 8192)`; rejection keeps `[0, 4097)` uniform.
        let span = (2 * FOLD_MAX_ABS + 1) as u64;
        let mut draw = || loop {
            let v = tr.challenge_index(13) as u64;
            if v < span {
                return (v as i64) - FOLD_MAX_ABS;
            }
        };
        Self([draw(), draw(), draw(), draw()])
    }

    pub fn to_ring_coeff(self) -> Ring64Coeff {
        let mut cf = [Fp::ZERO; RING_DIM];
        for q in 0..4 {
            cf[16 * q] = fp_from_signed(self.0[q]);
        }
        Ring64Coeff(cf)
    }

    /// Apply `c = sum_{m=0..3} c_m X^{16 m}` to `e4 = [u0, u1, u2, u3]` where `u_a = <e_lo, cf(X^{16 a} w)>`:
    /// `X^{16 a} * (X^{16 m} w) = sgn(a + m) X^{16 ((a + m) % 4)} w` since `(X^{16})^4 = -1`!
    pub fn apply_e4(self, e4: [Ext5; 4]) -> [Ext5; 4] {
        let fc = self.0.map(fp_from_signed);
        core::array::from_fn(|a| {
            let mut acc = Ext5::ZERO;
            for m in 0..4 {
                let idx = a + m;
                if idx < 4 {
                    acc += e4[idx].mul_base(fc[m]);
                } else {
                    acc -= e4[idx - 4].mul_base(fc[m]);
                }
            }
            acc
        })
    }
}

/// Compute `E_4(w)_a = <e_lo, cf(X^{16 a} * w)>` for `a = 0..4` (`160` bytes total!).
///
/// `X^{16 a} w` has coefficient `w[k]` at `k + 16 a` for `k < 64 - 16 a` and `-w[k]` at
/// `k + 16 a - 64` above, so each `a` is two branch-free spans.
pub fn eval_e4_ring(e_lo: &[Ext5; RING_DIM], w: &Ring64Coeff) -> [Ext5; 4] {
    core::array::from_fn(|a| {
        let shift = 16 * a;
        let split = RING_DIM - shift;
        let mut acc = Ext5::ZERO;
        for (e, &c) in e_lo[shift..].iter().zip(&w.0[..split]) {
            acc += e.mul_base(c);
        }
        for (e, &c) in e_lo[..shift].iter().zip(&w.0[split..]) {
            acc -= e.mul_base(c);
        }
        acc
    })
}

/// Degree-3 sumcheck round message `(p(0), p(2), p(3))` (`p(1) = claim - p(0)`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Deg3RoundMsg(pub [Ext5; 3]);

/// Range zerocheck attached to the opened column.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ZeroCheck {
    None,
    /// `w (1 - w) = 0` on the hypercube.
    Bool,
    /// `w (w - 1)(w + 1) = 0` on the hypercube (degree 4 with `eq_tau`: rounds also send `p(4)`).
    Trit,
}

impl ZeroCheck {
    #[inline]
    fn eval(self, w: Ext5) -> Ext5 {
        match self {
            Self::None => Ext5::ZERO,
            Self::Bool => w * (Ext5::ONE - w),
            Self::Trit => w * (w - Ext5::ONE) * (w + Ext5::ONE),
        }
    }

    #[inline]
    fn eval_base(self, w: Fp) -> Fp {
        match self {
            Self::None => Fp::ZERO,
            Self::Bool => w * (Fp::ONE - w),
            Self::Trit => w * (w - Fp::ONE) * (w + Fp::ONE),
        }
    }
}

/// Batching coefficients of the opening sumcheck
/// `sum_x [ c_sq w(x)^2 + c_eval eq(point, x) w(x) + c_zero eq(tau, x) Z(w(x)) ]`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OpeningTerms {
    pub c_sq: Ext5,
    pub c_eval: Ext5,
    pub c_zero: Ext5,
    pub zero: ZeroCheck,
}

impl OpeningTerms {
    /// The summand at one point, given `w`, `eq(point, .)` and `eq(tau, .)` there.
    #[inline]
    pub fn summand(&self, w: Ext5, eq_eval: Ext5, eq_tau: Ext5) -> Ext5 {
        let mut t = self.c_sq * w.square() + self.c_eval * eq_eval * w;
        if self.zero != ZeroCheck::None {
            t += self.c_zero * eq_tau * self.zero.eval(w);
        }
        t
    }

    /// [`Self::summand`] at a base-field `w` (the same value, with `Fp x Ext5` products).
    #[inline]
    pub fn summand_base(&self, w: Fp, eq_eval: Ext5, eq_tau: Ext5) -> Ext5 {
        let mut t = self.c_sq.mul_base(w * w) + (self.c_eval * eq_eval).mul_base(w);
        if self.zero != ZeroCheck::None {
            t += (self.c_zero * eq_tau).mul_base(self.zero.eval_base(w));
        }
        t
    }
}

/// Fold `v` at `r` into `scratch`, then swap: `v` becomes the half-length table and `scratch`
/// keeps the old buffer for the next fold (no allocation after the first round).
fn fold_swap(v: &mut Vec<Ext5>, scratch: &mut Vec<Ext5>, r: Ext5) {
    scratch.resize(v.len() / 2, Ext5::ZERO);
    fold_into(v, r, scratch);
    core::mem::swap(v, scratch);
}

/// Run the `num_vars`-round opening sumcheck on the base-field witness `w`. Round 0 reads `w`
/// directly; only the `N / 2` folded values are lifted to `Ext5`. Returns
/// `(round msgs, p(4) per round if Trit, point, w(point))`.
pub fn prove_opening_sumcheck(
    tr: &mut Transcript,
    w_base: &[Fp],
    mut eq_eval: Vec<Ext5>,
    mut eq_tau: Vec<Ext5>,
    terms: &OpeningTerms,
) -> (Vec<Deg3RoundMsg>, Vec<Ext5>, Vec<Ext5>, Ext5) {
    let num_vars = w_base.len().trailing_zeros() as usize;
    assert!(num_vars >= 1 && w_base.len() == 1 << num_vars);
    assert_eq!(eq_eval.len(), w_base.len());
    let has_zero = terms.zero != ZeroCheck::None;
    if has_zero {
        assert_eq!(eq_tau.len(), w_base.len());
    }
    let has_p4 = terms.zero == ZeroCheck::Trit;
    let pts: &[usize] = if has_p4 { &[0, 2, 3, 4] } else { &[0, 2, 3] };
    let mut msgs = Vec::with_capacity(num_vars);
    let mut eval4 = Vec::new();
    let mut point = Vec::with_capacity(num_vars);
    let mut send = |tr: &mut Transcript, evals: [Ext5; 5]| {
        let msg = Deg3RoundMsg([evals[0], evals[2], evals[3]]);
        tr.absorb_ext(b"akita/sc_round", &msg.0);
        if has_p4 {
            tr.absorb_ext(b"akita/sc_p4", &[evals[4]]);
            eval4.push(evals[4]);
        }
        msgs.push(msg);
        let r = tr.challenge_ext();
        point.push(r);
        r
    };
    let combine = |a: [Ext5; 5], b: [Ext5; 5]| core::array::from_fn(|i| a[i] + b[i]);
    let tf: [Fp; 5] = core::array::from_fn(|t| Fp::new(t as u64));

    let evals = par::fold_range(
        w_base.len() / 2,
        2048,
        || [Ext5::ZERO; 5],
        |mut acc, j| {
            let (w0, dw) = (w_base[2 * j], w_base[2 * j + 1] - w_base[2 * j]);
            let (e0, de) = (eq_eval[2 * j], eq_eval[2 * j + 1] - eq_eval[2 * j]);
            let (t0, dt) =
                if has_zero { (eq_tau[2 * j], eq_tau[2 * j + 1] - eq_tau[2 * j]) } else { (Ext5::ZERO, Ext5::ZERO) };
            for &t in pts {
                acc[t] += terms.summand_base(w0 + tf[t] * dw, e0 + de.mul_base(tf[t]), t0 + dt.mul_base(tf[t]));
            }
            acc
        },
        combine,
    );
    let r = send(tr, evals);
    let mut w: Vec<Ext5> = par::map_range(w_base.len() / 2, 4096, |j| {
        r.mul_base(w_base[2 * j + 1] - w_base[2 * j]) + Ext5::from_base(w_base[2 * j])
    });
    let mut scratch = Vec::new();
    fold_swap(&mut eq_eval, &mut scratch, r);
    if has_zero {
        fold_swap(&mut eq_tau, &mut scratch, r);
    }

    for _ in 1..num_vars {
        let evals = par::fold_range(
            w.len() / 2,
            2048,
            || [Ext5::ZERO; 5],
            |mut acc, j| {
                for &t in pts {
                    let tf = Ext5::from_u64(t as u64);
                    let wt = w[2 * j] + tf * (w[2 * j + 1] - w[2 * j]);
                    let et = eq_eval[2 * j] + tf * (eq_eval[2 * j + 1] - eq_eval[2 * j]);
                    let tt = if has_zero { eq_tau[2 * j] + tf * (eq_tau[2 * j + 1] - eq_tau[2 * j]) } else { Ext5::ZERO };
                    acc[t] += terms.summand(wt, et, tt);
                }
                acc
            },
            combine,
        );
        let r = send(tr, evals);
        fold_swap(&mut w, &mut scratch, r);
        fold_swap(&mut eq_eval, &mut scratch, r);
        if has_zero {
            fold_swap(&mut eq_tau, &mut scratch, r);
        }
    }
    (msgs, eval4, point, w[0])
}

/// Replay the opening sumcheck; returns `(final claim, point)`. `eval4` must be empty unless the
/// zerocheck is `Trit`, in which case it carries one `p(4)` per round.
pub fn verify_opening_sumcheck(
    tr: &mut Transcript,
    initial_claim: Ext5,
    msgs: &[Deg3RoundMsg],
    eval4: &[Ext5],
) -> (Ext5, Vec<Ext5>) {
    let mut claim = initial_claim;
    let mut point = Vec::with_capacity(msgs.len());
    let has_p4 = !eval4.is_empty();
    for (rnd, msg) in msgs.iter().enumerate() {
        tr.absorb_ext(b"akita/sc_round", &msg.0);
        let p1 = claim - msg.0[0];
        let coeffs = if has_p4 {
            let e4 = eval4[rnd];
            tr.absorb_ext(b"akita/sc_p4", &[e4]);
            interpolate_coeffs(&[msg.0[0], p1, msg.0[1], msg.0[2], e4])
        } else {
            interpolate_coeffs(&[msg.0[0], p1, msg.0[1], msg.0[2]])
        };
        let r = tr.challenge_ext();
        claim = horner(&coeffs, r);
        point.push(r);
    }
    (claim, point)
}
