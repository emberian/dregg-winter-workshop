//! Encode several closed judgments in the existing single-target HOL book.
//! For Boolean terms pᵢ, prove (λf. f p₁ … pₖ) = (λf. f t … t), where
//! t is reflexivity of the Boolean identity. Applying the equation to a
//! projection recovers each pᵢ. No new constants, axioms or verifier rules.
use super::*;

impl Builder {
    fn selector_type(&mut self, n: usize) -> u32 {
        let bo = self.bool_ty();
        (0..n).fold(bo, |ty, _| self.arrow(bo, ty))
    }

    fn bool_identity(&mut self) -> u32 {
        let bo = self.bool_ty();
        let x = self.bvar(0, bo);
        self.abs(bo, x)
    }

    /// Construct the expected ordered goal independently of proof steps.
    /// Input handles must refer to Boolean terms without loose bound indices.
    pub fn bundle_goal(&mut self, terms: &[u32]) -> Result<u32, &'static str> {
        if terms.is_empty() {
            return Err("empty HOL bundle");
        }
        let bo = self.bool_ty();
        if terms.iter().any(|&t| {
            self.ar
                .get(t as usize)
                .is_none_or(|n| !n.view().is_tm() || n.rng != 0 || n.view().ty() != bo)
        }) {
            return Err("expected Boolean terms without loose indices");
        }
        let ty = self.selector_type(terms.len());
        let id = self.bool_identity();
        let t = self.eq(id, id);
        let f = self.bvar(0, ty);
        let (mut left, mut right) = (f, f);
        for &x in terms {
            left = self.app(left, x);
            right = self.app(right, t);
        }
        let l = self.abs(ty, left);
        let r = self.abs(ty, right);
        Ok(self.eq(l, r))
    }

    /// Introduce an ordered bundle. Accept only empty hypothesis lists.
    /// An existing name avoids changing the theory. Check for accidental
    /// capture by comparing against the independently built bound term.
    pub fn bundle(&mut self, proofs: &[u32]) -> Result<u32, &'static str> {
        let terms = proofs
            .iter()
            .map(|&i| {
                let s = self.seqs.get(i as usize).ok_or("missing HOL step")?;
                if !s.hyps.is_empty() {
                    return Err("undischarged HOL hypotheses");
                }
                Ok(s.concl)
            })
            .collect::<Result<Vec<_>, _>>()?;
        let goal = self.bundle_goal(&terms)?;
        let ty = self.selector_type(terms.len());
        let f = self.fvar(NAME_EQ, ty);
        let id = self.bool_identity();
        let truth = self.refl(id);
        let mut acc = self.refl(f);
        let mut equalities = HashMap::new();
        for &p in proofs {
            let eq = *equalities.entry(p).or_insert_with(|| self.deduct(p, truth));
            acc = self.app_thm(acc, eq);
        }
        let result = self.abs_thm(acc, f);
        if self.seq(result).concl != goal {
            return Err("HOL selector would capture a free variable");
        }
        Ok(result)
    }
}

impl Builder {
    /// Recover one consequence of a previously checked, ordered bundle.
    /// The source can be a local premise supplied by a certificate linker.
    /// The enclosing checker must still discharge that premise.
    pub fn project_bundle(
        &mut self,
        bundle: u32,
        terms: &[u32],
        i: usize,
    ) -> Result<u32, &'static str> {
        let target = *terms.get(i).ok_or("bundle index out of range")?;
        if terms.len() > u16::MAX as usize {
            return Err("selector exceeds HOL binder range");
        }
        let expected = self.bundle_goal(terms)?;
        let src = self
            .seqs
            .get(bundle as usize)
            .ok_or("missing bundle proof")?;
        if !src.hyps.is_empty() || src.concl != expected {
            return Err("different input bundle");
        }
        let b = self;
        let bo = b.bool_ty();
        let mut projection = b.bvar((terms.len() - 1 - i) as u32, bo);
        for _ in terms {
            projection = b.abs(bo, projection);
        }
        let r = b.refl(projection);
        let applied = b.app_thm(bundle, r);
        let (l, r, _) = b.eq_parts(b.seq(applied).concl).unwrap();
        let right = reduce(b, r, terms.len());
        let left = reduce(b, l, terms.len());
        let eq = b.trans(applied, right);
        // Symmetry by congruence on equality itself.
        let View::App(partial, _, _) = b.view(b.seq(eq).concl) else {
            panic!()
        };
        let View::App(e, _, _) = b.view(partial) else {
            panic!()
        };
        let re = b.refl(e);
        let rl = b.refl(l);
        let step = b.app_thm(re, eq);
        let step = b.app_thm(step, rl);
        let sym = b.eq_mp(step, rl);
        let id = b.bool_identity();
        let truth = b.refl(id);
        let lproof = b.eq_mp(sym, truth);
        let p = b.eq_mp(left, lproof);
        if b.seq(p).concl != target || !b.seq(p).hyps.is_empty() {
            return Err("wrong projection");
        }
        Ok(p)
    }
}

// Given a closed application (λf. f x₁ … xₖ) selector, derive its
// equality with the selected argument using only β, appThm and trans.
fn reduce(b: &mut Builder, redex: u32, n: usize) -> u32 {
    let mut step = b.beta(redex);
    for remaining in (0..n).rev() {
        let (_, mut head, _) = b.eq_parts(b.seq(step).concl).unwrap();
        let mut args = vec![];
        for _ in 0..remaining {
            let View::App(f, x, _) = b.view(head) else {
                panic!()
            };
            head = f;
            args.push(x);
        }
        let mut next = b.beta(head);
        for x in args.into_iter().rev() {
            let refl = b.refl(x);
            next = b.app_thm(next, refl);
        }
        step = b.trans(step, next);
    }
    step
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bundle_projections_need_only_the_bundle() {
        let mut b = Builder::new();
        let bo = b.bool_ty();
        let terms: Vec<_> = ["p", "q", "r"]
            .iter()
            .map(|s| {
                let name = b.name(&[s]);
                b.konst(name, bo)
            })
            .collect();
        let goal = b.bundle_goal(&terms).unwrap();
        let a = b.axiom(&[], goal);
        let bundle = b.use_axiom(a);
        for (i, &target) in terms.iter().enumerate() {
            let p = b.project_bundle(bundle, &terms, i).unwrap();
            assert_eq!(
                b.seq(p),
                &Seq {
                    hyps: vec![],
                    concl: target
                }
            );
        }
        assert!(b.project_bundle(bundle, &terms, terms.len()).is_err());
        let mut changed = terms.clone();
        changed.swap(0, 1);
        assert!(b.project_bundle(bundle, &changed, 0).is_err());
        let d = b.finish();
        assert_eq!(d.axs.len(), 1);
        check_dag(&d).unwrap();
    }

    #[test]
    fn introduction_binds_order_multiplicity_and_scope() {
        let mut b = Builder::new();
        let bo = b.bool_ty();
        let id = b.bool_identity();
        let p = b.refl(id);
        let q = b.refl(b.seq(p).concl);
        let (x, y) = (b.seq(p).concl, b.seq(q).concl);
        let root = b.bundle(&[p, q, p]).unwrap();
        let goal = b.seq(root).concl;
        assert_eq!(goal, b.bundle_goal(&[x, y, x]).unwrap());
        assert_ne!(goal, b.bundle_goal(&[x, x, y]).unwrap());
        assert_ne!(goal, b.bundle_goal(&[x, y]).unwrap());
        assert!(b.bundle(&[]).is_err());
        assert!(b.bundle(&[u32::MAX]).is_err());
        assert!(b.bundle_goal(&[bo]).is_err());
        let h = b.assume(x);
        assert!(b.bundle(&[h]).is_err());
        let d = b.finish();
        assert!(d.axs.is_empty());
        check_dag(&d).unwrap();
    }
}
