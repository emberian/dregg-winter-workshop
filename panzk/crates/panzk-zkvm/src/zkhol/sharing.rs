//! Share whole free substitution environments without changing the kernel.
//! Every FSUB edge still uses the exact environment of its parent.
use super::*;

impl Builder {
    /// Like [Self::finish], preserving arena, imports and step indices, but
    /// repacking free substitutions. Memo and free environment indices from
    /// the builder (including [Self::peek]) do not survive this operation.
    /// Run after slicing because a merged environment may mention terms
    /// from multiple proofs. The result needs the usual [check_dag] check.
    pub fn finish_shared(self) -> Dag {
        let mut d = self.finish();
        if d.w.fv_envs.len() > 1
            && d.w.envs_ok()
            && let Some((groups, ids)) = group_substitutions(&d.w)
        {
            d.w.fv_envs = groups;
            remap(&mut d, &ids);
        }
        d
    }
}

#[derive(Default)]
struct Support {
    // Include identity lookups. A later merge must not change a miss to a hit.
    bindings: Vec<(u32, u32)>,
    // Sketch of source terms used only to rank compatible groups.
    sources: u128,
}

impl Support {
    fn compatible(&self, other: &Self) -> bool {
        // Bound the linear scans on merged groups. A larger input is
        // retained on its own, with no limit on the original proof.
        self.bindings.len() + other.bindings.len() <= 32
            && self
                .bindings
                .iter()
                .all(|&(k, v)| other.bindings.iter().all(|&(x, y)| x != k || y == v))
    }

    fn extend(&mut self, other: Self) {
        self.sources |= other.sources;
        for p in other.bindings {
            if !self.bindings.contains(&p) {
                self.bindings.push(p);
            }
        }
    }
}

type FreeEnvs = Vec<Vec<(u32, u32)>>;

fn group_substitutions(w: &Witness) -> Option<(FreeEnvs, Vec<u32>)> {
    let mut required: Vec<_> = w.fv_envs.iter().map(|_| Support::default()).collect();
    for m in &w.memo {
        // Leave low-level builders with an implicit empty environment alone.
        if m.kind == K_MAPSUB && m.cut == 0 {
            required.get(m.env as usize)?;
        }
        if m.kind != K_FSUB {
            continue;
        }
        let r = required.get_mut(m.env as usize)?;
        r.sources |= 1u128 << (m.src % 128);
        // Builder::fsub visits every free leaf once per environment,
        // including leaves reached only through hypotheses or abstractions.
        // Read the actual first binding, independently of the claimed result.
        if let View::Fvar(name, ty) = w.view_at(m.src) {
            let p = w.look_fv(m.env, name, ty).unwrap_or((m.src, m.src));
            r.bindings.push(p);
        }
    }
    let mut groups: Vec<Support> = Vec::new();
    let mut ids = Vec::with_capacity(required.len());
    for r in required {
        // Limit the search even on a library of pairwise conflicting substitutions.
        let best = groups
            .iter()
            .enumerate()
            .skip(groups.len().saturating_sub(32))
            .filter(|(_, g)| r.compatible(g))
            .max_by_key(|(_, g)| (r.sources & g.sources).count_ones());
        let id = if let Some((i, _)) = best {
            groups[i].extend(r);
            i
        } else {
            groups.push(r);
            groups.len() - 1
        };
        ids.push(id as u32);
    }
    if groups.len() == w.fv_envs.len() {
        return None;
    }
    let envs = groups
        .into_iter()
        .map(|mut g| {
            g.bindings.retain(|(k, v)| k != v);
            g.bindings
        })
        .collect();
    Some((envs, ids))
}

fn remap(d: &mut Dag, ids: &[u32]) {
    // Children precede parents. All unused pointer fields are zero and the
    // first row stays at zero, so those fields can be remapped uniformly.
    let memo = &mut d.w.memo;
    let mut old_to_new = vec![0; memo.len()];
    let mut next = 0;
    let free_rows = memo
        .iter()
        .filter(|m| m.kind == K_FSUB || (m.kind == K_MAPSUB && m.cut == 0))
        .count();
    let mut seen = HashMap::with_capacity(free_rows);
    for i in 0..memo.len() {
        let mut m = memo[i];
        for p in [&mut m.m1, &mut m.m2, &mut m.m3] {
            *p = old_to_new[*p as usize];
        }
        if m.kind == K_FSUB || (m.kind == K_MAPSUB && m.cut == 0) {
            m.env = ids[m.env as usize];
            // Only identical rows after renumbering. In particular MAPSUB
            // includes both the destination list and its membership proof.
            let row = *seen.entry(m).or_insert(next as u32);
            if row != next as u32 {
                old_to_new[i] = row;
                continue;
            }
        }
        old_to_new[i] = next as u32;
        memo[next] = m;
        next += 1;
    }
    memo.truncate(next);
    for s in &mut d.steps {
        if s.rule == R_SUBST {
            s.aux = ids[s.aux as usize];
        }
        for p in [&mut s.o1, &mut s.o2, &mut s.o3, &mut s.o4] {
            *p = old_to_new[*p as usize];
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn variable(b: &mut Builder, name: &str, ty: u32) -> u32 {
        let id = b.name(&[name]);
        b.fvar(id, ty)
    }

    fn compare(b: Builder) -> Dag {
        let old = Dag {
            w: b.peek(),
            axs: b.axs.clone(),
            steps: b.steps.clone(),
        };
        let new = b.finish_shared();
        check_dag(&old).unwrap();
        check_dag(&new).unwrap();
        assert_eq!(old.axs, new.axs);
        assert_eq!(old.w.ar, new.w.ar);
        assert_eq!(old.w.tb, new.w.tb);
        assert_eq!(old.w.ty_envs, new.w.ty_envs);
        assert_eq!(old.steps.len(), new.steps.len());
        for (a, b) in old.steps.iter().zip(&new.steps) {
            assert_eq!(
                (a.rule, a.p0, a.p1, a.hyps, a.concl),
                (b.rule, b.p0, b.p1, b.hyps, b.concl)
            );
            if a.rule != R_SUBST {
                assert_eq!(a.aux, b.aux);
            }
        }
        assert!(new.w.memo.len() < old.w.memo.len());
        new
    }

    #[test]
    fn simultaneous_under_binders_and_typed_keys() {
        let mut b = Builder::new();
        let a = b.ty_var("a");
        let bo = b.bool_ty();
        let x = variable(&mut b, "x", a);
        let y = variable(&mut b, "y", a);
        let z = variable(&mut b, "z", a);
        let xb = variable(&mut b, "x", bo);
        let yb = variable(&mut b, "y", bo);
        let ax = b.abs(a, x);
        let ay = b.abs(a, y);
        let sx = b.refl(ax);
        let sy = b.refl(ay);
        let tx = b.subst(sx, &[(x, y)]);
        b.subst(sy, &[(y, z)]);
        assert_eq!(b.seq(tx), b.seq(sy));
        let sb = b.assume(xb);
        b.subst(sb, &[(xb, yb)]);
        // Exercise type MAPSUB and later uses of rewritten memo numbers.
        let t = b.inst_type(tx, &[("a", bo)]);
        b.abs_thm(t, yb);
        let d = compare(b);
        assert_eq!(d.w.fv_envs, vec![vec![(x, y), (y, z), (xb, yb)]]);
    }

    #[test]
    fn hypothesis_misses_and_shadowing_constrain_merges() {
        let mut b = Builder::new();
        let bo = b.bool_ty();
        let x = variable(&mut b, "x", bo);
        let y = variable(&mut b, "y", bo);
        let z = variable(&mut b, "z", bo);
        let ax = b.axiom(&[x], y);
        let p = b.use_axiom(ax);
        let miss = b.subst(p, &[(y, z)]);
        let identity = b.subst(p, &[(x, x), (x, z), (y, z)]);
        let replace = b.subst(p, &[(x, z), (x, x), (y, z)]);
        let mut d = compare(b);
        let m = d.steps[miss as usize];
        let i = d.steps[identity as usize];
        let r = d.steps[replace as usize];
        assert_eq!(m, i);
        assert_ne!(m.aux, r.aux);
        assert_ne!(m.hyps, r.hyps);
        assert_eq!(m.concl, r.concl);
        // The original kernel checks leaf lookups and whole environment
        // identities, including when the claimed conclusion matches.
        d.steps[replace as usize].o1 = m.o1;
        assert!(check_dag(&d).is_err());
        d.steps[replace as usize] = r;
        d.w.fv_envs[m.aux as usize].push((x, z));
        assert!(check_dag(&d).is_err());
    }

    #[test]
    fn invalid_shadowed_bindings_stay_invalid() {
        let mut b = Builder::new();
        let bo = b.bool_ty();
        let x = variable(&mut b, "x", bo);
        let y = variable(&mut b, "y", bo);
        let open = b.bvar(0, bo);
        let s = b.assume(x);
        b.subst(s, &[(x, y)]);
        b.subst(s, &[(x, y), (x, open)]);
        let old = b.peek();
        let d = b.finish_shared();
        assert_eq!(d.w, old);
        assert!(check_dag(&d).is_err());
    }
}
