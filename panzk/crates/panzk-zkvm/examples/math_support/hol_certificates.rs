//! Certificate search for individual exports of hol_library's article reader.
//! Search never adds an axiom, crosses the slice boundary or changes kernel rules.
use super::*;

type Context = (u32, usize); // hypothesis list, interned set of source import slots
type Goal = (Context, u32);

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Strategy {
    First,
    Short,
}

fn parents(s: &Step) -> usize {
    match s.rule {
        R_TRANS | R_APP | R_EQMP | R_DEDUCT => 2,
        R_ABS | R_INST | R_SUBST => 1,
        R_REFL | R_BETA | R_AXIOM | R_ASSUME => 0,
        _ => unreachable!(),
    }
}

// The search index uses exact support, including duplicate declarations in
// distinct slots. This intentionally rules out strengthening the theory.
fn contexts(d: &Dag) -> Vec<Context> {
    let mut ids = HashMap::from([(Vec::new(), 0)]);
    let mut sets: Vec<Vec<u32>> = vec![];
    let mut out = vec![];
    for s in &d.steps {
        let mut slots = vec![];
        if s.rule == R_AXIOM {
            slots.push(s.aux);
        }
        for p in [s.p0, s.p1].into_iter().take(parents(s)) {
            slots.extend_from_slice(&sets[p as usize]);
        }
        slots.sort_unstable();
        slots.dedup();
        let n = ids.len();
        out.push((s.hyps, *ids.entry(slots.clone()).or_insert(n)));
        sets.push(slots);
    }
    out
}

// Expanded tree cost guides search only. Selection measures actual rebuilt DAGs.
type Cost = [u64; 2];
fn cost(s: &Step, costs: &[Cost]) -> Cost {
    let mut v = [1u64, u64::from(matches!(s.rule, R_SUBST | R_INST))];
    for p in [s.p0, s.p1].into_iter().take(parents(s)) {
        for (x, y) in v.iter_mut().zip(costs[p as usize]) {
            *x = x.saturating_add(y);
        }
    }
    v
}

fn plan(d: &Dag, ctx: &[Context], strategy: Strategy) -> (Dag, u32, usize) {
    let mut output = d.clone();
    let mut best = HashMap::<Goal, u32>::new();
    // Index possible last steps backwards from the requested right side.
    let mut incoming = HashMap::<Goal, Vec<(u32, u32)>>::new();
    let mut edges = HashMap::<(Context, u32, u32), u32>::new();
    let mut costs = vec![];
    let mut roots = vec![];
    let mut changed = 0;
    for (i, s) in output.steps.iter_mut().enumerate() {
        let id = i as u32;
        if parents(s) > 0 {
            s.p0 = roots[s.p0 as usize];
        }
        if parents(s) > 1 {
            s.p1 = roots[s.p1 as usize];
        }
        let eq = Dag::eq_parts(&d.w, s.concl);
        if strategy != Strategy::First
            && s.rule != R_REFL
            && eq.is_some_and(|(l, r, _)| l == r)
            && ctx[i].1 == 0
            && d.w.view_at(s.hyps) == View::HNil
        {
            *s = Step {
                rule: R_REFL,
                hyps: s.hyps,
                concl: s.concl,
                ..Step::default()
            };
        }
        let mut score = cost(s, &costs);
        if strategy != Strategy::First && matches!(s.rule, R_TRANS | R_EQMP) {
            let c0 = ctx[s.p0 as usize];
            let c1 = ctx[s.p1 as usize];
            // TRANS: l=m, m=r. EQMP: m=t, m. Preserve each premise's
            // hypothesis list and support, hence also the two subset witnesses.
            let (context, end) = if s.rule == R_TRANS {
                (c1, eq.unwrap().1)
            } else {
                (c0, s.concl)
            };
            let original = *s;
            for &(mid, last) in incoming.get(&(context, end)).into_iter().flatten() {
                let (p0, p1) = if s.rule == R_TRANS {
                    let Some(&first) = edges.get(&(c0, eq.unwrap().0, mid)) else {
                        continue;
                    };
                    (first, last)
                } else {
                    let Some(&fact) = best.get(&(c1, mid)) else {
                        continue;
                    };
                    (last, fact)
                };
                let alternative = Step { p0, p1, ..original };
                let rank = cost(&alternative, &costs);
                if rank < score {
                    *s = alternative;
                    score = rank;
                }
            }
            changed += usize::from(*s != original);
        }
        costs.push(score);
        let key = (ctx[i], s.concl);
        let at = best.entry(key).or_insert(id);
        if strategy != Strategy::First && score < costs[*at as usize] {
            *at = id;
        }
        roots.push(*at);
        if let Some((l, r, _)) = eq {
            edges.insert((ctx[i], l, r), *at);
            if *at == id {
                incoming.entry((ctx[i], r)).or_default().push((l, id));
            }
        }
    }
    (output, *roots.last().unwrap(), changed)
}

// Compose successive instantiations of the same kind on the live slice.
// The outer substitution has already visited every image used by the inner
// one. Read the composed images from those checked memos. Preserve the
// first binding of each variable, including when it shadows the outer map.
type Images = HashMap<(u8, u32, u32), u32>;

fn fused_step(
    sl: &mut Slice<'_>,
    k: u32,
    images: &Images,
    fusions: &mut usize,
) -> Result<u32, &'static str> {
    if let Some(&i) = sl.steps.get(&k) {
        return Ok(i);
    }
    let d = sl.d;
    let s = d.steps[k as usize];
    if matches!(s.rule, R_INST | R_SUBST) && d.steps[s.p0 as usize].rule == s.rule {
        let inner = d.steps[s.p0 as usize];
        let p = fused_step(sl, inner.p0, images, fusions)?;
        let w = &d.w;
        let (kind, envs) = if s.rule == R_INST {
            (K_TYINST, &w.ty_envs)
        } else {
            (K_FSUB, &w.fv_envs)
        };
        let env = envs[inner.aux as usize]
            .iter()
            .filter_map(|&(key, val)| images.get(&(kind, val, s.aux)).map(|&new| (key, new)))
            .chain(envs[s.aux as usize].iter().copied());
        let result = if s.rule == R_INST {
            let sigma = env
                .map(|(key, val)| (w.tb.strs[key as usize].as_str(), sl.term(val)))
                .collect::<Vec<_>>();
            sl.b.inst_type(p, &sigma)
        } else {
            let theta = env
                .map(|(key, val)| (sl.term(key), sl.term(val)))
                .collect::<Vec<_>>();
            sl.b.subst(p, &theta)
        };
        let expected = Seq {
            concl: sl.term(s.concl),
            hyps: sl.hyps(s.hyps),
        };
        if sl.b.seq(result) != &expected {
            return Err("fusion changed the sequent");
        }
        *fusions += 1;
        sl.steps.insert(k, result);
        return Ok(result);
    }
    for p in [s.p0, s.p1].into_iter().take(parents(&s)) {
        fused_step(sl, p, images, fusions)?;
    }
    Ok(sl.step(k))
}

// `source` is the ordinary isolated slice, with one use per axiom
// declaration. Check the proposal in its original namespace and the
// materialized certificate again after compaction and import renumbering.
fn realize(source: &Dag, proposal: &Dag, k: u32, fuse: bool) -> Result<(Dag, usize), &'static str> {
    if proposal.w != source.w || proposal.axs != source.axs {
        return Err("different theory or arena");
    }
    let Some(root) = proposal.steps.get(k as usize) else {
        return Err("no root");
    };
    let goal = source.steps.last().unwrap();
    if root.concl != goal.concl {
        return Err("different conclusion");
    }
    if root.hyps != goal.hyps {
        return Err("different hypotheses");
    }
    check_dag(proposal).map_err(|_| "bad proposal")?;
    let mut sl = Slice::new(proposal);
    let mut fusions = 0;
    let target = if fuse {
        let images = proposal
            .w
            .memo
            .iter()
            .filter(|m| matches!(m.kind, K_TYINST | K_FSUB))
            .map(|m| ((m.kind, m.src, m.env), m.dst))
            .collect();
        fused_step(&mut sl, k, &images, &mut fusions)?
    } else {
        sl.step(k)
    };
    let expected = Seq {
        concl: sl.term(goal.concl),
        hyps: sl.hyps(goal.hyps),
    };
    if sl.b.seq(target) != &expected {
        return Err("different rebuilt sequent");
    }
    let mut mapping = vec![];
    for (i, j) in std::mem::take(&mut sl.steps) {
        let old = proposal.steps[i as usize];
        if old.rule == R_AXIOM {
            let (h, t) = source.axs[old.aux as usize];
            let hs = sl.hyps(h);
            let seq = (sl.b.hlist(&hs), sl.term(t));
            mapping.push((old.aux, j, seq));
        }
    }
    mapping.sort_unstable();
    if !mapping.iter().map(|m| m.0).eq(0..source.axs.len() as u32) {
        return Err("different used import slots");
    }
    let mut result = sl.b.finish_compact();
    if result.w.tb != source.w.tb
        || result.steps.len() != target as usize + 1
        || result.axs.len() != source.axs.len()
    {
        return Err("different reconstructed boundary");
    }
    // A different proof may discover imports in a different order. Restore
    // the original slot order, even for two identical sequents.
    let used = result.axs.clone();
    for (old, j, seq) in mapping {
        let step = &mut result.steps[j as usize];
        if step.rule != R_AXIOM || used[step.aux as usize] != seq {
            return Err("different rebuilt import");
        }
        result.axs[old as usize] = seq;
        step.aux = old;
    }
    check_dag(&result).map_err(|_| "bad rebuilt certificate")?;
    Ok((result, fusions))
}

pub(super) struct Decision {
    pub winner: Dag,
    pub index: usize,
    pub results: [[usize; 3]; 4],
    pub bridges: usize,
    pub fusions: usize,
}

fn better(a: [usize; 3], b: [usize; 3]) -> bool {
    a.iter().zip(b).all(|(&x, y)| x <= y) && a != b
}

// Input is a Builder::finish slice ending in the chosen goal. Each
// replacement must improve a count and worsen none of the three counts.
pub(super) fn choose(source: &Dag) -> Decision {
    let last = source.steps.len() as u32 - 1;
    let mut winner = realize(source, source, last, false).unwrap().0;
    let ctx = contexts(source);
    let mut results = [[0; 3]; 4];
    results[0] = counts(&winner);
    let mut index = 0;
    let mut consider = |i: usize, alt: Dag| {
        results[i] = counts(&alt);
        if better(results[i], results[index]) {
            index = i;
            winner = alt;
        }
    };
    let (d, k, _) = plan(source, &ctx, Strategy::First);
    consider(1, realize(source, &d, k, false).unwrap().0);
    let (d, k, bridges) = plan(source, &ctx, Strategy::Short);
    consider(2, realize(source, &d, k, false).unwrap().0);
    let (fused, fusions) = realize(source, &d, k, true).unwrap();
    consider(3, fused);
    Decision {
        winner,
        index,
        results,
        bridges,
        fusions,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn other_checked_sequents_and_imports_are_refused() {
        let mut b = Builder::new();
        let bo = b.bool_ty();
        let [x, y] = ["x", "y"].map(|s| {
            let n = b.name(&[s]);
            b.fvar(n, bo)
        });
        let xx = b.eq(x, x);
        let hyp = b.assume(xx);
        let wrong = b.refl(y);
        let no_imports = b.refl(x);
        let xy = b.eq(x, y);
        let yx = b.eq(y, x);
        let a = b.axiom(&[], xy);
        let c = b.axiom(&[], yx);
        let p = b.use_axiom(a);
        let q = b.use_axiom(c);
        let goal = b.trans(p, q);
        let d = b.finish();
        check_dag(&d).unwrap();
        assert_eq!(
            realize(&d, &d, hyp, false).unwrap_err(),
            "different hypotheses"
        );
        assert_eq!(
            realize(&d, &d, wrong, false).unwrap_err(),
            "different conclusion"
        );
        assert_eq!(
            realize(&d, &d, no_imports, false).unwrap_err(),
            "different used import slots"
        );
        let mut alt = d.clone();
        alt.axs.swap(0, 1);
        alt.steps[p as usize].aux = c;
        alt.steps[q as usize].aux = a;
        check_dag(&alt).unwrap();
        assert_eq!(
            realize(&d, &alt, goal, false).unwrap_err(),
            "different theory or arena"
        );
        assert_eq!(choose(&d).winner.axs.len(), 2);
        assert!(!better([2, 2, 4], [3, 2, 3]));
    }

    #[test]
    fn first_binding_and_hypotheses_survive_composition() {
        let mut b = Builder::new();
        let bo = b.bool_ty();
        let [x, y, z] = ["x", "y", "z"].map(|s| {
            let n = b.name(&[s]);
            b.fvar(n, bo)
        });
        let a = b.axiom(&[x, y], x);
        let p = b.use_axiom(a);
        let q = b.subst(p, &[(x, y), (x, z)]);
        let k = b.subst(q, &[(y, z), (x, x)]);
        assert_eq!(
            b.seq(k),
            &Seq {
                hyps: vec![z],
                concl: z
            }
        );
        let d = b.finish();
        let (fused, n) = realize(&d, &d, k, true).unwrap();
        assert_eq!((n, fused.steps.len()), (1, 2));
    }
}
