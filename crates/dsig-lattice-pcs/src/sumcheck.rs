//! `Subring4 = Z[X^16] / (X^64 + 1)` folding challenges, the `E_4` evaluation map, and the opening
//! sumcheck over `Ext5` (`sumcheck.rs`).

use dsig_field::ext5::Ext5;
use dsig_field::fp::Fp;
use dsig_field::par;
use dsig_field::poly::{fold, horner, interpolate_coeffs};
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
pub fn eval_e4_ring(e_lo: &[Ext5; RING_DIM], w: &Ring64Coeff) -> [Ext5; 4] {
    core::array::from_fn(|a| {
        let shift = 16 * a;
        let mut acc = Ext5::ZERO;
        for k in 0..RING_DIM {
            let dst = k + shift;
            if dst < RING_DIM {
                acc += e_lo[dst].mul_base(w.0[k]);
            } else {
                acc -= e_lo[dst - RING_DIM].mul_base(w.0[k]);
            }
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
}

/// Run the `num_vars`-round opening sumcheck. Returns `(round msgs, p(4) per round if Trit, point, w(point))`.
pub fn prove_opening_sumcheck(
    tr: &mut Transcript,
    mut w: Vec<Ext5>,
    mut eq_eval: Vec<Ext5>,
    mut eq_tau: Vec<Ext5>,
    terms: &OpeningTerms,
) -> (Vec<Deg3RoundMsg>, Vec<Ext5>, Vec<Ext5>, Ext5) {
    let num_vars = w.len().trailing_zeros() as usize;
    assert_eq!(w.len(), 1 << num_vars);
    assert_eq!(eq_eval.len(), w.len());
    let has_zero = terms.zero != ZeroCheck::None;
    if has_zero {
        assert_eq!(eq_tau.len(), w.len());
    }
    let has_p4 = terms.zero == ZeroCheck::Trit;
    let pts: &[usize] = if has_p4 { &[0, 2, 3, 4] } else { &[0, 2, 3] };
    let mut msgs = Vec::with_capacity(num_vars);
    let mut eval4 = Vec::new();
    let mut point = Vec::with_capacity(num_vars);

    for _ in 0..num_vars {
        let half = w.len() / 2;
        let evals = par::fold_range(
            half,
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
            |a, b| core::array::from_fn(|i| a[i] + b[i]),
        );
        let msg = Deg3RoundMsg([evals[0], evals[2], evals[3]]);
        tr.absorb_ext(b"akita/sc_round", &msg.0);
        if has_p4 {
            tr.absorb_ext(b"akita/sc_p4", &[evals[4]]);
            eval4.push(evals[4]);
        }
        let r = tr.challenge_ext();
        msgs.push(msg);
        point.push(r);
        let fold_par = |v: &[Ext5]| -> Vec<Ext5> {
            if v.len() >= 8192 {
                par::map_range(v.len() / 2, 4096, |j| v[2 * j] + r * (v[2 * j + 1] - v[2 * j]))
            } else {
                fold(v, r)
            }
        };
        w = fold_par(&w);
        eq_eval = fold_par(&eq_eval);
        if has_zero {
            eq_tau = fold_par(&eq_tau);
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
