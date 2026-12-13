//! The bushel upgrade gate of `PanZk.ZkLean.UpgradeFloor`, stated in HOL with no axioms, and its
//! primitive-rule derivation, proved through the universal rule-hiding `ZkHolSemVm` verifier
//! ([`crate::zolean`], `zkhol_semvm.sembook`) under `ZkPcsMode::Uniform`.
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
//! stated, so every case must equal the floor's result. Unlike legacy per-shape circuit unrolling,
//! the universal `zkhol_semvm.sembook` hides the derivation's rule sequence and step tape in zero
//! knowledge behind the 48-byte `HolTheory` root and 48-byte semantic sequent digest.
//!
//! The regression of the Lean model (an expired tab still spends) has different normal forms,
//! and [`upgrade_gate_dag`] refuses to build a derivation for it.

use crate::zkhol::{Builder, Dag, View};
use crate::zolean::{
    HolTheory, ZoleanCert, ZoleanDomain, ZoleanEntryMode, ZoleanError, ZoleanProof,
    hol_sequent_hash48, zkhol_semvm_program,
};
use dsig_binfield::{BinDigest, BinTarget, BinZkProfile};
use std::collections::HashMap;

/// Universal rule-hiding `zkhol_semvm.sembook` statement for a HOL upgrade gate: the 48-byte
/// `HolTheory` root (name/string tables + axioms) and the 48-byte semantic sequent digest.
#[derive(Clone, Debug)]
pub struct HolGateStatement {
    pub theory: HolTheory,
    pub goal_hash: BinDigest,
}

impl HolGateStatement {
    /// Extract the universal statement `(theory_root, goal_hash)` for exporting step `target` of `d`.
    pub fn from_dag(d: &Dag, target: u32) -> Result<Self, ZoleanError> {
        let step = d
            .steps
            .get(target as usize)
            .ok_or_else(|| ZoleanError::InvalidWitness("HOL target step out of bounds".into()))?;
        let theory = HolTheory::from_dag(d);
        let goal_hash = hol_sequent_hash48(&d.w.ar, step.hyps, step.concl);
        Ok(Self { theory, goal_hash })
    }

    /// Prove that step `target` of `d` derives this statement in rule-hiding zero knowledge on
    /// `zkhol_semvm.sembook` (`ZkPcsMode::Uniform`).
    pub fn prove(
        &self,
        d: &Dag,
        target: u32,
        profile: BinZkProfile,
        seed: [u8; 32],
    ) -> Result<ZoleanCert, ZoleanError> {
        let got = Self::from_dag(d, target)?;
        if got.theory.theory_root != self.theory.theory_root || got.goal_hash != self.goal_hash {
            return Err(ZoleanError::InvalidWitness(
                "HOL DAG does not derive this gate's statement".into(),
            ));
        }
        ZoleanCert::prove_zkhol_zk_padded(d, &self.theory, target as usize, profile, seed)
    }

    /// Verify a hiding zero-knowledge `.zolean` certificate against this gate statement and `profile`.
    pub fn verify(&self, cert: &ZoleanCert, profile: BinZkProfile) -> Result<(), ZoleanError> {
        if cert.domain != ZoleanDomain::ZkHol
            || !matches!(cert.entry_mode, ZoleanEntryMode::Theorem)
            || !matches!(cert.proof, ZoleanProof::Zk(_))
            || cert.smooth_bucket.is_none()
        {
            return Err(ZoleanError::UpgradeRefused("expected padded hiding ZkHol .zolean certificate"));
        }
        if cert.book_digest != *zkhol_semvm_program().book_digest() {
            return Err(ZoleanError::BookDigestMismatch);
        }
        cert.verify_closed(&self.theory.theory_root, &self.goal_hash, profile, BinTarget::Qrom128)
    }
}

/// The universal `zkhol_semvm.sembook` statement of the bushel upgrade gate (`GateStep::New`).
pub fn upgrade_gate_statement() -> Result<HolGateStatement, ZoleanError> {
    let (d, target) = upgrade_gate_dag(GateStep::New).map_err(ZoleanError::InvalidWitness)?;
    HolGateStatement::from_dag(&d, target)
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
    use crate::zkhol::{check_dag, sample_dag};
    use dsig_slab::zk::ZkPcsMode;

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

    #[test]
    fn floor_hol_gate_proves_and_verifies_on_universal_zkhol_semvm() {
        let (d, target) = upgrade_gate_dag(GateStep::New).unwrap();
        let gate = upgrade_gate_statement().expect("universal HOL upgrade gate statement");
        let cert = gate
            .prove(&d, target, BinZkProfile::Standard128, [0x42; 32])
            .expect("prove HOL upgrade gate on zkhol_semvm.sembook");
        let ZoleanProof::Zk(ref pf) = cert.proof else { panic!("expected hiding Zk proof") };
        assert_eq!(pf.opening.mode(), ZkPcsMode::Uniform);
        let wire = cert.to_bytes();
        println!("floor hol universal zkhol_semvm cert (Standard128 Uniform): {} B", wire.len());
        let dec = ZoleanCert::from_bytes(&wire).expect("decode .zolean HOL cert");
        gate.verify(&dec, BinZkProfile::Standard128)
            .expect("verify HOL upgrade gate .zolean cert");
        assert!(
            gate.verify(&dec, BinZkProfile::Everyday80).is_err(),
            "profile mismatch must be rejected"
        );

        // A genuine proof of a different sequent (`sample_dag`) is refused by this gate.
        let (sd, slast) = sample_dag();
        assert!(gate.prove(&sd, slast, BinZkProfile::Standard128, [0x43; 32]).is_err());
        let other = HolGateStatement::from_dag(&sd, slast).unwrap();
        let other_cert = other.prove(&sd, slast, BinZkProfile::Standard128, [0x44; 32]).unwrap();
        assert!(gate.verify(&other_cert, BinZkProfile::Standard128).is_err());
    }
}
