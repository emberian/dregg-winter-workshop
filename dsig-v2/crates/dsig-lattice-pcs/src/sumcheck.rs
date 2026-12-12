//! Opening sumcheck over `Ext5` (`sumcheck.rs`): batches the linear-form / point evaluation,
//! exact Hamming-weight (`sum w^2`) and range zerocheck (`b(1 - b) = 0` or `w(w - 1)(w + 1) = 0`)
//! into a single evaluation claim `f(z*) = sumcheck_final`.

use alloc::vec;
use alloc::vec::Vec;

use dsig_field::ext5::Ext5;
use dsig_field::fp::Fp;
use dsig_field::par;
use dsig_field::poly::fold_into;
use dsig_field::sumcheck::{multivariate_message, reduce_round};
use dsig_field::transcript::WordChannel;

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
/// `sum_x [ c_sq w(x)^2 + c_eval W(x) w(x) + c_zero eq(tau, x) Z(w(x)) ]`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OpeningTerms {
    pub c_sq: Ext5,
    pub c_eval: Ext5,
    pub c_zero: Ext5,
    pub zero: ZeroCheck,
}

impl OpeningTerms {
    #[inline]
    pub fn summand(&self, w: Ext5, eq_eval: Ext5, eq_tau: Ext5) -> Ext5 {
        let mut t = self.c_sq * w.square() + self.c_eval * eq_eval * w;
        if self.zero != ZeroCheck::None {
            t += self.c_zero * eq_tau * self.zero.eval(w);
        }
        t
    }

    #[inline]
    pub fn summand_base(&self, w: Fp, eq_eval: Ext5, eq_tau: Ext5) -> Ext5 {
        let mut t = self.c_sq.mul_base(w * w) + (self.c_eval * eq_eval).mul_base(w);
        if self.zero != ZeroCheck::None {
            t += (self.c_zero * eq_tau).mul_base(self.zero.eval_base(w));
        }
        t
    }
}

fn fold_swap(v: &mut Vec<Ext5>, scratch: &mut Vec<Ext5>, r: Ext5) {
    scratch.resize(v.len() / 2, Ext5::ZERO);
    fold_into(v, r, scratch);
    core::mem::swap(v, scratch);
}

/// Run the `num_vars`-round opening sumcheck on the base-field witness `w`. Round 0 reads `w`
/// directly; only the `N / 2` folded values are lifted to `Ext5`. Returns
/// `(round msgs, p(4) per round if Trit, point, w(point))`.
pub fn prove_opening_sumcheck<T: WordChannel>(
    tr: &mut T,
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
    let mut send = |tr: &mut T, evals: [Ext5; 5]| {
        let msg = Deg3RoundMsg([evals[0], evals[2], evals[3]]);
        tr.absorb_field(b"akita/sc_round", &msg.0);
        if has_p4 {
            tr.absorb_field(b"akita/sc_p4", &[evals[4]]);
            eval4.push(evals[4]);
        }
        msgs.push(msg);
        let r = tr.challenge::<Ext5>();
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
    let w: Vec<Ext5> = par::map_range(w_base.len() / 2, 4096, |j| {
        r.mul_base(w_base[2 * j + 1] - w_base[2 * j]) + Ext5::from_base(w_base[2 * j])
    });
    let mut scratch = Vec::new();
    fold_swap(&mut eq_eval, &mut scratch, r);
    if has_zero {
        fold_swap(&mut eq_tau, &mut scratch, r);
    }

    let degree = if has_p4 { 4 } else { 3 };
    let mut tables = if has_zero { vec![w, eq_eval, eq_tau] } else { vec![w, eq_eval] };
    let summand = |v: &[Ext5]| terms.summand(v[0], v[1], if has_zero { v[2] } else { Ext5::ZERO });
    for _ in 1..num_vars {
        let m = multivariate_message(&tables, degree, &summand);
        let mut evals = [Ext5::ZERO; 5];
        evals[0] = m[0];
        evals[2..=degree].copy_from_slice(&m[1..]);
        let r = send(tr, evals);
        for tab in &mut tables {
            fold_swap(tab, &mut scratch, r);
        }
    }
    (msgs, eval4, point, tables[0][0])
}

/// Replay the opening sumcheck; returns `(final claim, point)`. `eval4` must be empty unless the
/// zerocheck is `Trit`, in which case it carries one `p(4)` per round.
pub fn verify_opening_sumcheck<T: WordChannel>(
    tr: &mut T,
    initial_claim: Ext5,
    msgs: &[Deg3RoundMsg],
    eval4: &[Ext5],
) -> (Ext5, Vec<Ext5>) {
    let mut claim = initial_claim;
    let mut point = Vec::with_capacity(msgs.len());
    let has_p4 = !eval4.is_empty();
    for (rnd, msg) in msgs.iter().enumerate() {
        tr.absorb_field(b"akita/sc_round", &msg.0);
        let mut sent = msg.0.to_vec();
        if has_p4 {
            let e4 = eval4[rnd];
            tr.absorb_field(b"akita/sc_p4", &[e4]);
            sent.push(e4);
        }
        let r = tr.challenge::<Ext5>();
        claim = reduce_round(claim, &sent, sent.len(), r).expect("a round message has three or four values");
        point.push(r);
    }
    (claim, point)
}
