//! Experimental host execution of free substitution judgments. There is
//! no SemVM or Lean checker for this representation. Ordinary certificates
//! still use Builder::subst and check_dag.
use super::*;

/// Keep one per builder. Use [Self::subst] for every free substitution and
/// the ordinary builder for all other steps. Consume both in [Self::finish].
#[derive(Default)]
pub struct DirectSubst {
    // Direct-mapped by source. A different environment evicts the old answer.
    cache: Vec<(u32, u32)>,
    images: Vec<u32>,
}

/// The two unused SUBST pointers are marked invalid. Ordinary check_dag
/// must never interpret an omitted obligation as a pointer to memo zero.
const OMITTED: u32 = u32::MAX;

impl DirectSubst {
    fn apply(&mut self, b: &mut Builder, src: u32, env: u32) -> u32 {
        let (e, prev) = self.cache[src as usize];
        if e == env {
            return prev;
        }
        let dst = match b.view(src) {
            View::Fvar(..) => b.fv_envs.rows[env as usize]
                .iter()
                .find(|p| p.0 == src)
                .map_or(src, |p| p.1),
            View::App(f, x, t) => {
                let g = self.apply(b, f, env);
                let y = self.apply(b, x, env);
                if (f, x) == (g, y) {
                    src
                } else {
                    b.node_app_raw(g, y, t)
                }
            }
            View::Abs(a, x, t) => {
                let y = self.apply(b, x, env);
                if x == y { src } else { b.node_abs_raw(a, y, t) }
            }
            _ => src,
        };
        self.cache[src as usize] = (env, dst);
        dst
    }

    /// Produce the usual HOL sequent, without generating FSUB, free MAPSUB
    /// or membership chains for this rule. Record one image per hypothesis,
    /// even when two different hypotheses acquire the same image.
    pub fn subst(&mut self, b: &mut Builder, p0: u32, theta: &[(u32, u32)]) -> u32 {
        let env = b.fv_envs.intern(theta);
        assert_ne!(env, OMITTED);
        self.cache.resize(b.ar.len(), (OMITTED, 0));
        let concl = self.apply(b, b.seq(p0).concl, env);
        let mut hyps = Vec::new();
        for i in 0..b.seq(p0).hyps.len() {
            let h = self.apply(b, b.seq(p0).hyps[i], env);
            self.images.push(h);
            if !hyps.contains(&h) {
                hyps.push(h);
            }
        }
        b.push_step(
            Step {
                rule: R_SUBST,
                p0,
                aux: env,
                o1: OMITTED,
                o2: OMITTED,
                ..Default::default()
            },
            hyps,
            concl,
        )
    }

    pub fn finish(self, b: Builder) -> DirectDag {
        DirectDag {
            dag: b.finish(),
            images: self.images,
        }
    }
}

/// A private witness relative to dag.axs. The underlying DAG alone is
/// incomplete. No user-supplied count controls how many images are read.
#[derive(Clone)]
pub struct DirectDag {
    pub dag: Dag,
    pub images: Vec<u32>,
}

#[derive(Default, Debug)]
pub struct Work {
    pub judgments: usize,
    pub visited: usize,
    pub reused: usize,
    pub membership_reads: usize,
    pub stack_peak: usize,
}

struct Join<'a> {
    w: &'a Witness,
    cache: Vec<(u32, u32)>,
    stack: Vec<(u32, u32)>,
    work: Work,
}

impl Join<'_> {
    // Equate constructors downwards in the admitted arena. Install the pair
    // before descent: child handles strictly decrease, and any failure aborts
    // the entire check. Reuse requires the exact env, source AND destination.
    fn holds(&mut self, src: u32, env: u32, dst: u32) -> bool {
        self.work.judgments += 1;
        self.stack.push((src, dst));
        self.work.stack_peak = self.work.stack_peak.max(1);
        while let Some((x, y)) = self.stack.pop() {
            let entry = &mut self.cache[x as usize];
            if entry.0 == env {
                if entry.1 != y {
                    return false;
                }
                self.work.reused += 1;
                continue;
            }
            *entry = (env, y);
            self.work.visited += 1;
            match (self.w.view_at(x), self.w.view_at(y)) {
                (View::App(f, a, t), View::App(g, b, u)) if t == u => {
                    self.stack.push((a, b));
                    self.stack.push((f, g));
                }
                (View::Abs(a, p, t), View::Abs(b, q, u)) if a == b && t == u => {
                    self.stack.push((p, q))
                }
                (View::Fvar(n, t), _) if self.w.look_fv(env, n, t).map_or(x, |p| p.1) == y => {}
                (View::Const(..) | View::Bvar(..), _) if x == y => {}
                _ => return false,
            }
            self.work.stack_peak = self.work.stack_peak.max(self.stack.len());
        }
        true
    }

    fn contains(&mut self, mut list: u32, term: u32) -> bool {
        while let View::HCons(x, tail) = self.w.view_at(list) {
            self.work.membership_reads += 1;
            if term == x {
                return true;
            }
            list = tail;
        }
        false
    }
}

impl DirectDag {
    /// Check relative to the supplied imports. Pin those imports and the
    /// expected goal independently, just as for check_dag.
    pub fn check(&self) -> Result<Work, String> {
        let d = &self.dag;
        let w = &d.w;
        w.base_ok()?;
        let mut images = self.images.iter();
        let mut join = Join {
            w,
            cache: vec![(OMITTED, 0); w.ar.len()],
            stack: vec![],
            work: Work::default(),
        };
        for (i, s) in d.steps.iter().enumerate() {
            let k = u32::try_from(i).map_err(|_| "step index overflow")?;
            if s.rule != R_SUBST {
                if !d.step_ok(k, s) {
                    return Err(format!("ordinary step {k}"));
                }
                continue;
            }
            if s.p0 >= k
                || !d.sequent_ok(s)
                || s.aux == OMITTED
                || s.aux as usize >= w.fv_envs.len()
                || (s.o1, s.o2) != (OMITTED, OMITTED)
            {
                return Err(format!("substitution header {k}"));
            }
            let p = d.steps[s.p0 as usize];
            if !join.holds(p.concl, s.aux, s.concl) {
                return Err(format!("conclusion {k}"));
            }
            let mut hs = p.hyps;
            while let View::HCons(h, tail) = w.view_at(hs) {
                let &y = images.next().ok_or("missing hypothesis image")?;
                if !join.holds(h, s.aux, y) || !join.contains(s.hyps, y) {
                    return Err(format!("hypothesis {k}"));
                }
                hs = tail;
            }
        }
        if images.next().is_some() {
            return Err("extra hypothesis image".into());
        }
        Ok(join.work)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn variables(b: &mut Builder) -> [u32; 3] {
        let ty = b.bool_ty();
        ["x", "y", "z"].map(|s| {
            let n = b.name(&[s]);
            b.fvar(n, ty)
        })
    }

    #[test]
    fn collisions_require_exact_images_and_membership() {
        let mut b = Builder::new();
        let mut plan = DirectSubst::default();
        let [x, y, z] = variables(&mut b);
        let ax = b.axiom(&[x, y], x);
        let p = b.use_axiom(ax);
        let k = plan.subst(&mut b, p, &[(x, z), (x, y), (y, z)]);
        assert_eq!(
            b.seq(k),
            &Seq {
                hyps: vec![z],
                concl: z
            }
        );
        let weaker = b.hlist(&[y, z]);
        let mut proof = plan.finish(b);
        assert_eq!(proof.images, [z, z]);
        assert_eq!(proof.check().unwrap().reused, 1);
        assert!(check_dag(&proof.dag).is_err());
        let idx = k as usize;
        let old = proof.dag.steps[idx];
        // Weaken to a different list containing y. The first image
        // disagrees with a cached lookup, despite both images being members.
        proof.dag.steps[idx].hyps = weaker;
        proof.images[0] = y;
        assert!(proof.check().is_err());
        proof.images[0] = z;
        proof.check().unwrap();
        proof.dag.steps[idx].hyps = proof.dag.steps[p as usize].hyps;
        assert!(proof.check().is_err());
        proof.dag.steps[idx] = old;
        proof.check().unwrap();
        proof.images.pop();
        assert!(proof.check().is_err());
        proof.images.extend([z, z]);
        assert!(proof.check().is_err());
    }

    #[test]
    fn changing_environments_and_simultaneous_substitution_under_binders() {
        let mut b = Builder::new();
        let mut plan = DirectSubst::default();
        let [x, y, z] = variables(&mut b);
        let bo = b.bool_ty();
        let a = b.abs(bo, x);
        let p = b.refl(a);
        let a = plan.subst(&mut b, p, &[(x, y), (y, z)]);
        let c = plan.subst(&mut b, p, &[(x, z)]);
        let d = plan.subst(&mut b, p, &[(x, y), (y, z)]);
        assert_eq!(b.seq(a), b.seq(d));
        assert_ne!(b.seq(a), b.seq(c));
        let mut proof = plan.finish(b);
        proof.check().unwrap();
        let last = d as usize;
        let old = proof.dag.steps[last];
        proof.dag.steps[last].aux = proof.dag.steps[c as usize].aux;
        assert!(proof.check().is_err());
        proof.dag.steps[last].aux = u32::MAX;
        assert!(proof.check().is_err());
        proof.dag.steps[last] = old;
        proof.dag.steps[last].p0 = d;
        assert!(proof.check().is_err());
        proof.dag.steps[last] = old;
        proof.dag.steps[last].concl = proof.dag.steps[c as usize].concl;
        assert!(proof.check().is_err());
    }
}
