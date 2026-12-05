//! A builder for Boolean quadratic systems over small integer forms.
//!
//! Forms carry `i128` coefficients while a system is built; every gadget in this crate keeps
//! the integer value of each form far below `q`, so equalities over `F_q` are equalities over
//! the integers (each gadget states its bound). The builder optionally tracks an honest
//! assignment, so the same code that writes a statement also computes its witness.

use crate::bqs::{Bqs, Constraint, Form};
use ark_bn254::Fr;
use ark_ff::Zero;

/// An affine form over the unknowns with integer coefficients; wire 0 is the constant 1.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Lin(pub Vec<(u32, i128)>);

impl Lin {
    pub fn constant(v: i128) -> Lin {
        if v == 0 {
            Lin(vec![])
        } else {
            Lin(vec![(0, v)])
        }
    }
    pub fn var(i: u32) -> Lin {
        Lin(vec![(i, 1)])
    }
    pub fn bit(b: bool) -> Lin {
        Lin::constant(b as i128)
    }
    pub fn is_const(&self) -> bool {
        self.0.iter().all(|(i, _)| *i == 0)
    }
    pub fn cval(&self) -> i128 {
        self.0.iter().find(|(i, _)| *i == 0).map_or(0, |(_, c)| *c)
    }
    pub fn add(&self, o: &Lin) -> Lin {
        let (a, b) = (&self.0, &o.0);
        let mut out = Vec::with_capacity(a.len() + b.len());
        let (mut i, mut j) = (0, 0);
        while i < a.len() || j < b.len() {
            if j == b.len() || (i < a.len() && a[i].0 < b[j].0) {
                out.push(a[i]);
                i += 1;
            } else if i == a.len() || b[j].0 < a[i].0 {
                out.push(b[j]);
                j += 1;
            } else {
                let c = a[i].1.checked_add(b[j].1).expect("coefficient overflow");
                if c != 0 {
                    out.push((a[i].0, c));
                }
                i += 1;
                j += 1;
            }
        }
        Lin(out)
    }
    pub fn scale(&self, k: i128) -> Lin {
        if k == 0 {
            return Lin(vec![]);
        }
        Lin(self.0.iter().map(|(i, c)| (*i, c.checked_mul(k).expect("coefficient overflow"))).collect())
    }
    pub fn sub(&self, o: &Lin) -> Lin {
        self.add(&o.scale(-1))
    }
    pub fn eval(&self, w: &[u8]) -> i128 {
        self.0.iter().map(|(i, c)| c * w[*i as usize] as i128).sum()
    }
    fn to_form(&self) -> Form {
        self.0.iter().map(|(i, c)| (*i, fr_of_i128(*c))).collect()
    }
}

pub fn fr_of_i128(c: i128) -> Fr {
    let m = Fr::from(c.unsigned_abs());
    if c < 0 {
        -m
    } else {
        m
    }
}

pub fn one() -> Lin {
    Lin::constant(1)
}

/// A system under construction, with the honest assignment when `tracking`.
pub struct Builder {
    n: u32,
    cons: Vec<(Vec<(Lin, Lin)>, Lin)>,
    w: Option<Vec<u8>>,
}

impl Builder {
    pub fn new(tracking: bool) -> Self {
        Builder { n: 0, cons: vec![], w: tracking.then(|| vec![1]) }
    }
    pub fn tracking(&self) -> bool {
        self.w.is_some()
    }
    pub fn unknowns(&self) -> usize {
        self.n as usize
    }
    pub fn constraints(&self) -> usize {
        self.cons.len()
    }
    /// A fresh Boolean unknown. When tracking, `value` must be given.
    pub fn fresh(&mut self, value: Option<bool>) -> Lin {
        self.n = self.n.checked_add(1).expect("too many unknowns");
        if let Some(w) = &mut self.w {
            w.push(value.expect("tracking builder needs a value") as u8);
        }
        Lin::var(self.n)
    }
    /// The honest value of a form, when tracking.
    pub fn val(&self, f: &Lin) -> Option<i128> {
        self.w.as_ref().map(|w| f.eval(w))
    }
    /// `val` for a form known to be a bit.
    pub fn bitval(&self, f: &Lin) -> Option<bool> {
        self.val(f).map(|v| {
            debug_assert!(v == 0 || v == 1, "form is not a bit under the honest assignment");
            v == 1
        })
    }
    /// The constraint `lhs = rhs`, written `1 * lhs = rhs`.
    pub fn linear(&mut self, lhs: Lin, rhs: Lin) {
        self.cons.push((vec![(one(), lhs)], rhs));
    }
    /// The constraint `sum_f a_f b_f = c`.
    pub fn quadratic(&mut self, products: Vec<(Lin, Lin)>, c: Lin) {
        assert!(!products.is_empty());
        self.cons.push((products, c));
    }
    /// A fresh unknown `x` with the constraint `a * b = x`, for bit forms `a`, `b`.
    pub fn and(&mut self, a: &Lin, b: &Lin) -> Lin {
        if a.is_const() {
            assert!(a.cval() == 0 || a.cval() == 1, "and of a constant that is not a bit");
            return if a.cval() == 0 { Lin::default() } else { b.clone() };
        }
        if b.is_const() {
            assert!(b.cval() == 0 || b.cval() == 1, "and of a constant that is not a bit");
            return if b.cval() == 0 { Lin::default() } else { a.clone() };
        }
        let v = self.val(a).zip(self.val(b)).map(|(x, y)| x * y == 1);
        let x = self.fresh(v);
        self.quadratic(vec![(a.clone(), b.clone())], x.clone());
        x
    }
    /// Constrain the bit form `f` to the constant `v`. A constant `f` that differs from `v`
    /// makes the statement false: it gets the constraint `1 * 1 = 0`, which nothing satisfies.
    pub fn assert_bit(&mut self, f: &Lin, v: bool) {
        if !f.is_const() {
            self.linear(f.clone(), Lin::bit(v));
        } else if f.cval() != v as i128 {
            self.quadratic(vec![(one(), one())], Lin::default());
        }
    }

    pub fn finish(self) -> (Bqs, Option<Vec<u8>>) {
        let constraints = self
            .cons
            .into_iter()
            .map(|(p, c)| Constraint {
                products: p.into_iter().map(|(a, b)| (a.to_form(), b.to_form())).collect(),
                c: c.to_form(),
            })
            .collect();
        let mut s = Bqs { unknowns: self.n as usize, constraints };
        for c in &mut s.constraints {
            for (a, b) in &mut c.products {
                a.retain(|(_, x)| !x.is_zero());
                b.retain(|(_, x)| !x.is_zero());
            }
        }
        (s, self.w)
    }
}
