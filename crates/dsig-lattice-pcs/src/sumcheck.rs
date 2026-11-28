//! `Subring2 = Z[X^32] / (X^64 + 1)` evaluation homomorphism (`E_2 : Ring64 -> Ext5^2`) and
//! batched degree-3 sumcheck over `Ext5` (`sumcheck.rs`).

use dsig_field::ext5::Ext5;
use dsig_field::fp::Fp;
use dsig_field::par;
use dsig_field::poly::{fold, horner, interpolate_coeffs};
use dsig_field::transcript::Transcript;

use crate::ring64::{RING_DIM, Ring64Coeff, fp_from_signed};

/// `SUBRING4_FOLD_MAX_ABS = 2048`: in `Z[X^16]/(X^64 + 1)`, any nonzero difference has
/// `||dc||_inf <= 4096 << 34471` (the exact `min_4d_linf` of `X^4 + 1 = 0 mod p61`!), so `100%`
/// of distinct challenges are units across all 64 NTT slots!
/// Three lanes give `(4097^4)^3 > 2^144` soundness, and `16 * 16 * 8192^2 * 32768 = 2^49 << p61/2`!
pub const FOLD_LANES: usize = 3;
pub const FOLD_MAX_ABS: i64 = 2_048;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Subring4Chal(pub [i64; 4]);

pub const MAX_UPPER_DIM: usize = 32;

impl Subring4Chal {
    pub fn sample(tr: &mut Transcript, label: &[u8]) -> Self {
        tr.absorb(b"akita/sub4_fold", label);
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

/// Run a `num_vars`-round sumcheck for:
/// `sum_{x in {0,1}^L} [ sum_l (gamma_sq^l w_l(x)^2 + M_l(x) w_l(x))`
/// `                   + alpha_bool * eq_tau(x) * w_0(x) * (1 - w_0(x))`
/// `                   + alpha_trit * eq_tau(x) * w_0(x) * (w_0(x) - 1) * (w_0(x) + 1) ]`.
///
/// When `alpha_trit == 0`, each round has degree 3 (`Deg3RoundMsg` only, `trit_eval4` empty).
/// When `alpha_trit != 0` (`ColumnKind::Ternary`), `trit_eval4` carries the extra `p(4)` point.
pub fn prove_batched_sumcheck(
    tr: &mut Transcript,
    limbs: Vec<Vec<Ext5>>,
    m_weights: Vec<Vec<Ext5>>,
    eq_tau: Vec<Ext5>,
    gamma_sq_pows: &[Ext5],
    alpha_bool: Ext5,
) -> (Vec<Deg3RoundMsg>, Vec<Ext5>, Vec<Ext5>) {
    let (msgs, _, point, final_limbs) =
        prove_batched_sumcheck_ext(tr, limbs, m_weights, eq_tau, gamma_sq_pows, alpha_bool, Ext5::ZERO);
    (msgs, point, final_limbs)
}

pub fn prove_batched_sumcheck_ext(
    tr: &mut Transcript,
    mut limbs: Vec<Vec<Ext5>>,
    mut m_weights: Vec<Vec<Ext5>>,
    mut eq_tau: Vec<Ext5>,
    gamma_sq_pows: &[Ext5],
    alpha_bool: Ext5,
    alpha_trit: Ext5,
) -> (Vec<Deg3RoundMsg>, Vec<Ext5>, Vec<Ext5>, Vec<Ext5>) {
    let num_vars = eq_tau.len().trailing_zeros() as usize;
    let gw = limbs.len();
    let has_trit = alpha_trit != Ext5::ZERO;
    let mut msgs = Vec::with_capacity(num_vars);
    let mut trit_eval4 = if has_trit { Vec::with_capacity(num_vars) } else { Vec::new() };
    let mut point = Vec::with_capacity(num_vars);

    for _round in 0..num_vars {
        let half = eq_tau.len() / 2;
        let evals = par::fold_range(
            half,
            2048,
            || [Ext5::ZERO; 5],
            |mut acc, j| {
                let (e0, de) = (eq_tau[2 * j], eq_tau[2 * j + 1] - eq_tau[2 * j]);
                let pts: &[usize] = if has_trit { &[0, 2, 3, 4] } else { &[0, 2, 3] };
                for &t in pts {
                    let tf = Ext5::from_u64(t as u64);
                    let mut term = Ext5::ZERO;
                    for l in 0..gw {
                        let wl = limbs[l][2 * j] + tf * (limbs[l][2 * j + 1] - limbs[l][2 * j]);
                        let ml =
                            m_weights[l][2 * j] + tf * (m_weights[l][2 * j + 1] - m_weights[l][2 * j]);
                        term += gamma_sq_pows[l] * wl.square() + ml * wl;
                    }
                    if alpha_bool != Ext5::ZERO {
                        let w0 = limbs[0][2 * j] + tf * (limbs[0][2 * j + 1] - limbs[0][2 * j]);
                        let et = e0 + tf * de;
                        term += alpha_bool * et * w0 * (Ext5::ONE - w0);
                    }
                    if has_trit {
                        let w0 = limbs[0][2 * j] + tf * (limbs[0][2 * j + 1] - limbs[0][2 * j]);
                        let et = e0 + tf * de;
                        term += alpha_trit * et * w0 * (w0 - Ext5::ONE) * (w0 + Ext5::ONE);
                    }
                    acc[t] += term;
                }
                acc
            },
            |a, b| [a[0] + b[0], a[1] + b[1], a[2] + b[2], a[3] + b[3], a[4] + b[4]],
        );
        let msg = Deg3RoundMsg([evals[0], evals[2], evals[3]]);
        tr.absorb_ext(b"akita/sc_round", &msg.0);
        if has_trit {
            tr.absorb_ext(b"akita/sc_trit4", &[evals[4]]);
            trit_eval4.push(evals[4]);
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
        for l in 0..gw {
            limbs[l] = fold_par(&limbs[l]);
            m_weights[l] = fold_par(&m_weights[l]);
        }
        eq_tau = fold_par(&eq_tau);
    }
    let final_limbs = limbs.into_iter().map(|v| v[0]).collect();
    (msgs, trit_eval4, point, final_limbs)
}

pub fn verify_batched_sumcheck(
    tr: &mut Transcript,
    initial_claim: Ext5,
    msgs: &[Deg3RoundMsg],
) -> (Ext5, Vec<Ext5>) {
    verify_batched_sumcheck_ext(tr, initial_claim, msgs, &[])
}

pub fn verify_batched_sumcheck_ext(
    tr: &mut Transcript,
    initial_claim: Ext5,
    msgs: &[Deg3RoundMsg],
    trit_eval4: &[Ext5],
) -> (Ext5, Vec<Ext5>) {
    let mut claim = initial_claim;
    let mut point = Vec::with_capacity(msgs.len());
    let has_trit = !trit_eval4.is_empty();
    for (rnd, msg) in msgs.iter().enumerate() {
        tr.absorb_ext(b"akita/sc_round", &msg.0);
        let p1 = claim - msg.0[0];
        let coeffs = if has_trit {
            let e4 = trit_eval4[rnd];
            tr.absorb_ext(b"akita/sc_trit4", &[e4]);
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
