//! Compact proof evidence under the existing kernel. Every substitution
//! edge still uses the exact environment of its parent.
use super::*;

impl Builder {
    /// Like [Self::finish], preserving arena, imports and step indices, but
    /// repacking free substitutions. Memo and free environment indices from
    /// the builder (including [Self::peek]) do not survive this operation.
    /// Run after slicing because a merged environment may mention terms
    /// from multiple proofs. The result needs the usual [check_dag] check.
    pub fn finish_shared(self) -> Dag {
        self.pack(false)
    }

    /// In addition to free substitutions, share type instantiations and
    /// discard CLOSE evidence used only to construct terms. Keeps all
    /// step, sequent, arena and import identities. Both environment tables
    /// and the memo indices may change. Apply after the final slice.
    pub fn finish_compact(self) -> Dag {
        self.pack(true)
    }

    fn pack(self, compact: bool) -> Dag {
        let mut d = self.finish();
        if !d.w.envs_ok() {
            return d;
        }
        let free = group_substitutions(&d.w, Mode::Free);
        let ty = if compact {
            group_substitutions(&d.w, Mode::Type)
        } else {
            None
        };
        let live = compact.then(|| live_closures(&d));
        let mut groups = [None, None];
        if let Some((envs, ids)) = free {
            d.w.fv_envs = envs;
            groups[Mode::Free as usize] = Some(ids);
        }
        if let Some((envs, ids)) = ty {
            d.w.ty_envs = envs;
            groups[Mode::Type as usize] = Some(ids);
        }
        if compact || groups.iter().any(Option::is_some) {
            remap(&mut d, &groups, live.as_deref());
        }
        d
    }
}

/// OpenTheory absTerm uses the result of close, whereas absThm requires
/// proof of both closures. Retain the union of the latter dependencies,
/// including any child first computed while parsing an unrelated term.
fn live_closures(d: &Dag) -> Vec<bool> {
    let mut live = vec![false; d.w.memo.len()];
    for s in &d.steps {
        if s.rule == R_ABS {
            live[s.o1 as usize] = true;
            live[s.o2 as usize] = true;
        }
    }
    for (i, m) in d.w.memo.iter().enumerate().rev() {
        if m.kind == K_CLOSE && live[i] {
            match d.w.view_at(m.src) {
                View::App(..) => {
                    live[m.m1 as usize] = true;
                    live[m.m2 as usize] = true;
                }
                View::Abs(..) => live[m.m1 as usize] = true,
                _ => {}
            }
        }
    }
    live
}

#[derive(Clone, Copy, PartialEq)]
enum Mode {
    Free,
    Type,
}

impl Mode {
    fn of(m: &MRow) -> Option<Self> {
        match m.kind {
            K_FSUB => Some(Self::Free),
            K_TYINST | K_TMINST => Some(Self::Type),
            K_MAPSUB if m.cut == 0 => Some(Self::Free),
            K_MAPSUB => Some(Self::Type),
            _ => None,
        }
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

type Envs = Vec<Vec<(u32, u32)>>;

fn group_substitutions(w: &Witness, mode: Mode) -> Option<(Envs, Vec<u32>)> {
    let source = match mode {
        Mode::Free => &w.fv_envs,
        Mode::Type => &w.ty_envs,
    };
    if source.len() < 2 {
        return None;
    }
    let mut required: Vec<_> = source.iter().map(|_| Support::default()).collect();
    for m in &w.memo {
        if Mode::of(m) != Some(mode) {
            continue;
        }
        // Leave low-level builders with an implicit empty environment alone.
        let r = required.get_mut(m.env as usize)?;
        if m.kind == K_MAPSUB {
            continue;
        }
        r.sources |= 1u128 << (m.src % 128);
        // Interned arena handles let both variants record identity misses
        // as (src, src). Type environment keys become string IDs only at
        // the end. Always resolve first-match from the original witness.
        let lookup = match (m.kind, w.view_at(m.src)) {
            (K_FSUB, View::Fvar(name, ty)) => w.look_fv(m.env, name, ty),
            (K_TYINST, View::TyVar(name)) => w.look_ty(m.env, name),
            _ => continue,
        };
        r.bindings.push((m.src, lookup.map_or(m.src, |p| p.1)));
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
    if groups.len() == source.len() {
        return None;
    }
    let envs = groups
        .into_iter()
        .map(|mut g| {
            g.bindings.retain(|(k, v)| k != v);
            if mode == Mode::Type {
                for (key, _) in &mut g.bindings {
                    let View::TyVar(s) = w.view_at(*key) else {
                        unreachable!()
                    };
                    *key = s;
                }
            }
            g.bindings
        })
        .collect();
    Some((envs, ids))
}

fn remap(d: &mut Dag, groups: &[Option<Vec<u32>>; 2], live: Option<&[bool]>) {
    // Child indices precede parents. Unused pointer fields are zero, and
    // old_to_new[0] stays zero even when row zero is discarded, or when
    // a proof by reflexivity alone has no memo rows at all.
    let memo = &mut d.w.memo;
    let mut old_to_new = vec![0; memo.len().max(1)];
    let mut next = 0;
    let rewrite = |m: &MRow| groups[Mode::of(m)? as usize].as_deref();
    let rows = memo.iter().filter(|m| rewrite(m).is_some()).count();
    let mut seen = HashMap::with_capacity(rows);
    for i in 0..memo.len() {
        let mut m = memo[i];
        if m.kind == K_CLOSE && live.is_some_and(|keep| !keep[i]) {
            continue;
        }
        for p in [&mut m.m1, &mut m.m2, &mut m.m3] {
            *p = old_to_new[*p as usize];
        }
        if let Some(ids) = rewrite(&m) {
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
        let mode = match s.rule {
            R_SUBST => Some(Mode::Free),
            R_INST => Some(Mode::Type),
            _ => None,
        };
        if let Some(ids) = mode.and_then(|mode| groups[mode as usize].as_deref()) {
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

    #[test]
    fn close_marks_both_sides_including_an_earlier_nested_child() {
        let mut b = Builder::new();
        let bo = b.bool_ty();
        let x = variable(&mut b, "x", bo);
        let y = variable(&mut b, "y", bo);
        let fun = b.arrow(bo, bo);
        let f = variable(&mut b, "f", fun);
        let fx = b.app(f, x);
        // Row zero is a parser-only close. The next stand-alone call will
        // later become a real dependency, below an abstraction.
        assert_eq!(b.close(x, y, 0).0, 0);
        b.close(fx, x, 1);
        let l = b.abs(bo, fx);
        let r = b.abs(bo, y);
        let eq = b.eq(l, r);
        let ax = b.axiom(&[], eq);
        let p = b.use_axiom(ax);
        let q = b.abs_thm(p, x);
        let expected = b.seq(q).concl;
        let before = b.peek();
        let mut d = b.finish_compact();
        assert_eq!(d.w.memo.len() + 1, before.memo.len());
        assert_eq!(d.w.ar, before.ar);
        assert_eq!(d.steps[q as usize].concl, expected);
        check_dag(&d).unwrap();
        let step = d.steps[q as usize];
        assert_ne!(step.o1, step.o2);
        d.steps[q as usize].o2 = step.o1;
        assert!(check_dag(&d).is_err());
        d.steps[q as usize] = step;
        d.w.memo[step.o1 as usize].m1 = step.o1;
        assert!(check_dag(&d).is_err());
    }

    #[test]
    fn type_sharing_respects_shadowing_and_hypothesis_only_misses() {
        let mut b = Builder::new();
        let bo = b.bool_ty();
        let a = b.ty_var("A");
        let ty = b.ty_var("B");
        let x = variable(&mut b, "x", a);
        let y = variable(&mut b, "y", ty);
        let px = b.refl(x);
        let py = b.refl(y);
        let a_b = b.inst_type(px, &[("A", ty), ("A", bo)]);
        let b_bool = b.inst_type(py, &[("B", bo)]);
        let hyp = b.seq(py).concl;
        let goal = b.seq(px).concl;
        let ax = b.axiom(&[hyp], goal);
        let p = b.use_axiom(ax);
        let missed = b.inst_type(p, &[("A", ty)]);
        let changed = b.inst_type(p, &[("A", ty), ("B", bo)]);
        let before = b.peek();
        let mut d = b.finish_compact();
        check_dag(&d).unwrap();
        assert!(d.w.ty_envs.len() < before.ty_envs.len());
        assert!(d.w.memo.len() < before.memo.len());
        let step = |idx: u32| d.steps[idx as usize];
        assert_eq!(step(a_b).aux, step(b_bool).aux);
        assert_eq!(step(a_b).concl, step(missed).concl);
        assert_eq!(step(missed).concl, step(changed).concl);
        assert_ne!(step(missed).aux, step(changed).aux);
        assert_ne!(step(missed).hyps, step(changed).hyps);
        let wrong = step(changed).o2;
        d.steps[missed as usize].o2 = wrong;
        assert!(check_dag(&d).is_err());
    }

    #[test]
    fn bad_shadowed_type_binding_is_not_repaired() {
        let mut b = Builder::new();
        let a = b.ty_var("a");
        let bo = b.bool_ty();
        let x = variable(&mut b, "x", a);
        let p = b.refl(x);
        b.inst_type(p, &[("a", bo)]);
        b.inst_type(p, &[("a", bo), ("a", x)]);
        let old = b.peek();
        let d = b.finish_compact();
        assert_eq!(d.w, old);
        assert!(check_dag(&d).is_err());
    }
}
