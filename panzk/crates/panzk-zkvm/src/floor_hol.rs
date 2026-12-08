//! The bushel upgrade gate of `PanZk.ZkLean.UpgradeFloor`, stated in HOL with no axioms, and its
//! primitive-rule derivation, for the zkHOL circuit ([`crate::zkhol_circuit`]).
//!
//! **What HOL without axioms can state.** Its theorems are equations true under every
//! interpretation of the constants. There is no `∃` (it is defined from `ε`), no `∨`, no
//! induction. So the gate is stated as its case table: for every phase and every operation whose
//! floor result needs no induction, the new step's result is the floor's. The inputs are
//! Scott-encoded (a phase selects between two branches, an operation among three); the results
//! are built from uninterpreted constants (`live`, `expired : num → tab`, `pred : num → num`,
//! `iter`, `sub : num → num → num`), so an equation holds only if both sides compute the same
//! term. The cases are one equation between two tuples:
//!
//! ```text
//! ⊢ (λf. f (step live b spend) (step live b expire) (step expired b spend) (step expired b expire))
//!   = (λf. f (floor live b spend) (floor live b expire) (floor expired b spend) (floor expired b expire))
//! ```
//!
//! `step` dispatches on the operation first and `floor` on the phase first, so their terms
//! differ; the derivation β-normalizes both tuples ([`Normalizer`]) and joins them.
//!
//! **Against `zkLean`.** Three things of the Lean statement have no counterpart here: the new
//! step is part of the public equation (no `∃` to hide it behind); the batch spend needs
//! induction on `k`, so its case is not in the table; and the refusal disjunct cannot be
//! stated, so every case must equal the floor's result. The public shape of a zkHOL circuit
//! also carries the rule of every step.
//!
//! The regression of the Lean model (an expired tab still spends) has different normal forms,
//! and [`upgrade_gate_dag`] refuses to build a derivation for it.

use crate::zkhol::{Builder, Dag, View};
use crate::zkhol_circuit::{ZkHolCircuit, ZkHolError, shape_for};
use std::collections::HashMap;

/// `ZHSH` v1 bytes of the shape of [`upgrade_gate_dag`]`(GateStep::New)`, exporting its last step.
pub const UPGRADE_SHAPE: &[u8] = include_bytes!("../artifacts/zkhol_upgrade.zhsh");
/// `SLBC` v1 bytes Lean emits for [`UPGRADE_SHAPE`] (`panzk/lean/ZkHolSlabEmit.lean`).
pub const UPGRADE_SLBC: &[u8] = include_bytes!("../artifacts/zkhol_upgrade.slbc");
pub const UPGRADE_SHAPE_SHA256: &str = "0b44a6ace00d995bf4a0eaea47330b2818f8b98fa6956d92fcfed2a426081c7f";
pub const UPGRADE_SLBC_SHA256: &str = "a4f497a42f721ebcddbfd64ef4deaa6d52c267a4d68912a84a0813c0c903f044";

/// The zkHOL circuit of the gate, checked against its pins and against the derivation's shape.
pub fn upgrade_gate_circuit() -> Result<ZkHolCircuit, ZkHolError> {
    let (d, target) = upgrade_gate_dag(GateStep::New).map_err(ZkHolError::Check)?;
    let (shape, _) = shape_for(&d, target);
    ZkHolCircuit::pinned(shape, UPGRADE_SHAPE, UPGRADE_SLBC, UPGRADE_SHAPE_SHA256, UPGRADE_SLBC_SHA256)
}

/// `⊢ t = nf(t)` by β-normalization, with the primitive rules only.
pub struct Normalizer<'a> {
    b: &'a mut Builder,
    memo: HashMap<u32, (u32, u32)>,
    fresh: u32,
}

impl<'a> Normalizer<'a> {
    pub fn new(b: &'a mut Builder) -> Self {
        Normalizer { b, memo: HashMap::new(), fresh: 0 }
    }

    /// The step `⊢ t = n` and the β-normal form `n`.
    pub fn norm(&mut self, t: u32) -> (u32, u32) {
        if let Some(&r) = self.memo.get(&t) {
            return r;
        }
        let r = match self.b.view(t) {
            View::App(f, x, _) => {
                let (tf, f2) = self.norm(f);
                let (tx, x2) = self.norm(x);
                let th = self.b.app_thm(tf, tx);
                let fx = self.b.app(f2, x2);
                match self.b.view(f2) {
                    View::Abs(_, body, _) => {
                        let tb = self.b.beta(fx);
                        let (_, res) = self.b.tsub(body, x2, 0);
                        let (tr, n) = self.norm(res);
                        let th = self.b.trans(th, tb);
                        (self.b.trans(th, tr), n)
                    }
                    _ => (th, fx),
                }
            }
            View::Abs(bty, body, _) => {
                let name = self.b.name(&["nf", &self.fresh.to_string()]);
                self.fresh += 1;
                let v = self.b.fvar(name, bty);
                let (_, opened) = self.b.tsub(body, v, 0);
                let (tb, nb) = self.norm(opened);
                let th = self.b.abs_thm(tb, v);
                let (_, closed) = self.b.close(nb, v, 0);
                (th, self.b.abs(bty, closed))
            }
            _ => (self.b.refl(t), t),
        };
        self.memo.insert(t, r);
        r
    }

    /// From `⊢ a = c`, `⊢ c = a`.
    pub fn sym(&mut self, th: u32, a: u32) -> u32 {
        let aa = self.b.eq(a, a);
        let View::App(eq_a, _, _) = self.b.view(aa) else { unreachable!("an equation is an application") };
        let View::App(eq, _, _) = self.b.view(eq_a) else { unreachable!("an equation is an application") };
        let r_eq = self.b.refl(eq);
        let t1 = self.b.app_thm(r_eq, th);
        let r_a = self.b.refl(a);
        let t2 = self.b.app_thm(t1, r_a);
        self.b.eq_mp(t2, r_a)
    }
}

/// Which step function the table is about.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GateStep {
    /// `newStep`: operation first, then phase.
    New,
    /// `badStep`: `newStep` without the expiry guard.
    Regression,
    /// `deadStep`: every call refused (the tab as it is). It refines the floor of the Lean model,
    /// which allows refusals, and is not live; the HOL case table, which has no refusal, has no
    /// derivation for it either.
    Dead,
}

/// The case table of `step` against the floor, and its derivation when the two agree. `Err` when
/// they do not: the normal forms differ, so no derivation exists.
pub fn upgrade_gate_dag(step: GateStep) -> Result<(Dag, u32), String> {
    let mut b = Builder::new();
    let tab = {
        let n = b.name(&["tab"]);
        b.ty_op0(n)
    };
    let num = {
        let n = b.name(&["num"]);
        b.ty_op0(n)
    };
    let num_num = b.arrow(num, num);
    let num_tab = b.arrow(num, tab);
    let num_num_tab = b.arrow(num, num_tab);
    let tt = b.arrow(tab, tab);
    // phase P = tab → tab → tab; operation O = tab → tab → (num → tab) → tab
    let ph = b.arrow(tab, tt);
    let o_last = b.arrow(num_tab, tab);
    let o_mid = b.arrow(tab, o_last);
    let op = b.arrow(tab, o_mid);
    let k = |b: &mut Builder, s: &str, ty: u32| {
        let n = b.name(&[s]);
        b.konst(n, ty)
    };
    let mk_live = k(&mut b, "live", num_tab);
    let mk_expired = k(&mut b, "expired", num_tab);
    let pred = k(&mut b, "pred", num_num);
    let iter = k(&mut b, "iter", num_num_tab);
    let sub = {
        let t = b.arrow(num, num_num);
        k(&mut b, "sub", t)
    };
    let bn = b.name(&["b"]);
    let bv = b.fvar(bn, num);

    // de Bruijn helpers
    let lam = |b: &mut Builder, ty: u32, body: u32| b.abs(ty, body);
    let app2 = |b: &mut Builder, f: u32, x: u32, y: u32| {
        let fx = b.app(f, x);
        b.app(fx, y)
    };
    let app3 = |b: &mut Builder, f: u32, x: u32, y: u32, z: u32| {
        let fxy = app2(b, f, x, y);
        b.app(fxy, z)
    };

    // inputs: live = λx y. x, expired = λx y. y; spend = λa c g. a, expire = λa c g. c
    let (x1, x0) = (b.bvar(1, tab), b.bvar(0, tab));
    let live_sel = {
        let i = lam(&mut b, tab, x1);
        lam(&mut b, tab, i)
    };
    let expired_sel = {
        let i = lam(&mut b, tab, x0);
        lam(&mut b, tab, i)
    };
    let sel3 = |b: &mut Builder, pick: u32| {
        let body = b.bvar(pick, if pick == 0 { num_tab } else { tab });
        let g = b.abs(num_tab, body);
        let c = b.abs(tab, g);
        b.abs(tab, c)
    };
    let spend_sel = sel3(&mut b, 2);
    let expire_sel = sel3(&mut b, 1);

    // results, under the binders `p : P`, `bb : num`, `o : O` (de Bruijn 2, 1, 0 at the body)
    let (pv, bbv, ov) = (b.bvar(2, ph), b.bvar(1, num), b.bvar(0, op));
    let pred_b = b.app(pred, bbv);
    let live_pred = b.app(mk_live, pred_b);
    let expired_b = b.app(mk_expired, bbv);
    let expired_pred = b.app(mk_expired, pred_b);
    // `λk. iter bb k` under one more binder: bb is index 2 there
    let batch_floor = {
        let bud = b.bvar(2, num);
        let k0 = b.bvar(0, num);
        let body = app2(&mut b, iter, bud, k0);
        b.abs(num, body)
    };
    let close3 = |b: &mut Builder, body: u32| {
        let o = b.abs(op, body);
        let bb = b.abs(num, o);
        b.abs(ph, bb)
    };
    // floor = λp bb o. p (o (live (pred bb)) (expired bb) (λk. iter bb k)) (expired bb)
    let floor = {
        let live_branch = app3(&mut b, ov, live_pred, expired_b, batch_floor);
        let body = app2(&mut b, pv, live_branch, expired_b);
        close3(&mut b, body)
    };
    // step = λp bb o. o (p (live (pred bb)) E) (p (expired bb) (expired bb)) (λk. p (live (sub bb k)) (expired bb))
    let step_term = if step == GateStep::Dead {
        let live_b = b.app(mk_live, bbv);
        let same = app2(&mut b, pv, live_b, expired_b);
        let g = {
            let p3 = b.bvar(3, ph);
            let bud = b.bvar(2, num);
            let l = b.app(mk_live, bud);
            let e = b.app(mk_expired, bud);
            let body = app2(&mut b, p3, l, e);
            b.abs(num, body)
        };
        let body = app3(&mut b, ov, same, same, g);
        close3(&mut b, body)
    } else {
        let spend_expired = if step == GateStep::Regression { expired_pred } else { expired_b };
        let a = app2(&mut b, pv, live_pred, spend_expired);
        let c = app2(&mut b, pv, expired_b, expired_b);
        let g = {
            let p3 = b.bvar(3, ph);
            let bud = b.bvar(2, num);
            let k0 = b.bvar(0, num);
            let d = app2(&mut b, sub, bud, k0);
            let l = b.app(mk_live, d);
            let e = b.app(mk_expired, bud);
            let body = app2(&mut b, p3, l, e);
            b.abs(num, body)
        };
        let body = app3(&mut b, ov, a, c, g);
        close3(&mut b, body)
    };

    // the tuples, over `f : tab → tab → tab → tab → tab`
    let cases = [(live_sel, spend_sel), (live_sel, expire_sel), (expired_sel, spend_sel), (expired_sel, expire_sel)];
    let f_ty = {
        let t3 = b.arrow(tab, tt);
        let t2 = b.arrow(tab, t3);
        b.arrow(tab, t2)
    };
    let tuple = |b: &mut Builder, fun: u32| {
        let mut acc = b.bvar(0, f_ty);
        for &(p, o) in &cases {
            let r = app3(b, fun, p, bv, o);
            acc = b.app(acc, r);
        }
        b.abs(f_ty, acc)
    };
    let lhs = tuple(&mut b, step_term);
    let rhs = tuple(&mut b, floor);

    let mut n = Normalizer::new(&mut b);
    let (tl, nl) = n.norm(lhs);
    let (tr, nr) = n.norm(rhs);
    if nl != nr {
        return Err("the step's case table is not the floor's: no derivation".into());
    }
    let back = n.sym(tr, rhs);
    let target = b.trans(tl, back);
    Ok((b.finish(), target))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::zkhol::check_dag;

    /// Writes the `ZHSH` bytes of the gate's shape to `$ZKHOL_SHAPE_OUT`, the input of the Lean
    /// emitter for `zkhol_upgrade.slbc`.
    #[test]
    #[ignore]
    fn floor_hol_write_shape() {
        let (d, target) = upgrade_gate_dag(GateStep::New).unwrap();
        let out = std::env::var("ZKHOL_SHAPE_OUT").expect("ZKHOL_SHAPE_OUT");
        std::fs::write(out, crate::zkhol_circuit::shape_for(&d, target).0.to_bytes()).unwrap();
    }

    #[test]
    fn floor_hol_gate_derives_and_the_regression_does_not() {
        let (d, target) = upgrade_gate_dag(GateStep::New).unwrap();
        check_dag(&d).unwrap();
        let s = d.steps[target as usize];
        assert!(d.exports(s.hyps, s.concl));
        assert!(d.axs.is_empty(), "primitive rules only");
        println!("floor hol: {} steps, {} arena rows, {} memo rows", d.steps.len(), d.w.ar.len(), d.w.memo.len());
        assert!(upgrade_gate_dag(GateStep::Regression).is_err());
        assert!(upgrade_gate_dag(GateStep::Dead).is_err());
    }
}
