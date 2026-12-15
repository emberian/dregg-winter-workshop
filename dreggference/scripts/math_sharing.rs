//! Generated into a temporary standalone probe by math_sharing.py.
//! Use only on the local well-formed OpenTheory example articles.
#![allow(dead_code)]
#[path = "@CHECKER@"]
mod zkhol;
use std::collections::{HashMap, HashSet};
use std::hint::black_box;
use std::time::Instant;
use zkhol::*;
// @ARTICLE@

fn reference(w: &Witness) -> Vec<Option<usize>> {
    w.ar.iter()
        .map(|n| match n.view() {
            View::Abs(ty, body, _) => w
                .memo
                .iter()
                .position(|q| q.kind == K_BVOK && q.src == body && q.env == ty && q.cut == 0),
            _ => Some(0),
        })
        .collect()
}

fn baseline(d: &Dag) -> bool {
    let w = &d.w;
    (0..w.ar.len()).all(|i| w.row_ok(i as u32))
        && w.tables_ok()
        && w.envs_ok()
        && w.memo
            .iter()
            .enumerate()
            .all(|(i, m)| w.memo_ok(i as u32, m))
        && w.ar.iter().all(|n| match n.view() {
            View::Abs(ty, body, _) => w
                .memo
                .iter()
                .any(|q| q.kind == K_BVOK && q.src == body && q.env == ty && q.cut == 0),
            _ => true,
        })
        && d.steps
            .iter()
            .enumerate()
            .all(|(i, s)| d.step_ok(i as u32, s))
}

fn median(mut f: impl FnMut() -> bool, n: usize) -> f64 {
    let mut times = Vec::new();
    for _ in 0..n {
        let start = Instant::now();
        assert!(black_box(f()));
        times.push(start.elapsed().as_secs_f64() * 1000.);
    }
    times.sort_by(f64::total_cmp);
    times[n / 2]
}

fn union<'a>(d: &'a Dag) -> Slice<'a> {
    let mut b = Builder::new();
    for n in &d.w.tb.names {
        b.name(&n.iter().map(String::as_str).collect::<Vec<_>>());
    }
    for s in &d.w.tb.strs {
        b.str_handle(s);
    }
    Slice {
        cut: None,
        d,
        b,
        terms: HashMap::new(),
        steps: HashMap::new(),
    }
}

fn rebuild(d: &Dag, goals: &[u32]) -> Dag {
    let mut sl = union(d);
    for &k in goals {
        let i = sl.step(k);
        let step = d.steps[k as usize];
        let seq = Seq {
            concl: sl.term(step.concl),
            hyps: sl.hyps(step.hyps),
        };
        assert_eq!(*sl.b.seq(i), seq);
    }
    // Slice never invents axioms when cut=None. It copies imports from d.
    let d1 = sl.b.finish();
    assert_eq!(d1.w.tb, d.w.tb);
    check_dag(&d1).unwrap();
    d1
}

fn counts(d: &Dag) -> [usize; 3] {
    [d.steps.len(), d.w.ar.len(), d.w.memo.len()]
}

fn compare(w: &Witness) {
    let positions = reference(w);
    assert_eq!(w.binder_witnesses().collect::<Vec<_>>(), positions);
    let mut comparisons = 0;
    let mut count = 0;
    for (i, n) in w.ar.iter().enumerate() {
        if matches!(n.view(), View::Abs(..)) {
            comparisons += positions[i].unwrap() + 1;
            count += 1;
        }
    }
    let keys = w
        .memo
        .iter()
        .filter(|m| m.kind == K_BVOK && m.cut == 0)
        .map(|m| (m.src, m.env))
        .collect::<HashSet<_>>()
        .len();
    println!(
        "binders={count} memo_tests={comparisons} indexed_scan={} unique_keys={keys}",
        w.memo.len()
    );
}

fn main() {
    let mut b = Builder::new();
    let mut seen = HashMap::new();
    let mut hits = 0;
    let mut exports = vec![];
    let files = std::env::args().skip(1);
    // @REPLAY@
    let d = b.finish();
    check_dag(&d).unwrap();
    println!(
        "exports={} hits={hits} rows={:?} imports={}",
        exports.len(),
        counts(&d),
        d.axs.len()
    );
    assert_eq!(exports.len(), 221);
    compare(&d.w);
    queries(&d, &exports);
    unordered(&d, &exports);
    support(&d.w);
    println!(
        "all checks median ms scan={:.3} indexed={:.3}",
        median(|| baseline(black_box(&d)), 3),
        median(|| check_dag(black_box(&d)).is_ok(), 5)
    );
    let mut separate = [0; 3];
    let mut check_ms = 0.;
    for &k in &exports {
        let u = rebuild(&d, &[k]);
        for (sum, n) in separate.iter_mut().zip(counts(&u)) {
            *sum += n;
        }
        check_ms += median(|| check_dag(black_box(&u)).is_ok(), 3);
    }
    println!("separate rows={separate:?} sum_of_medians_ms={check_ms:.3}");
    let u = rebuild(&d, &exports);
    println!(
        "union rows={:?} median_ms={:.3}",
        counts(&u),
        median(|| check_dag(black_box(&u)).is_ok(), 5)
    );
    let mut smaller = d.clone();
    let mut ids = HashMap::new();
    let mut map = vec![];
    for (i, s) in smaller.steps.iter_mut().enumerate() {
        match s.rule {
            R_TRANS | R_APP | R_EQMP | R_DEDUCT => {
                s.p0 = map[s.p0 as usize];
                s.p1 = map[s.p1 as usize];
            }
            R_ABS | R_SUBST | R_INST => {
                s.p0 = map[s.p0 as usize];
            }
            R_REFL | R_BETA | R_AXIOM | R_ASSUME => {}
            _ => unreachable!(),
        }
        map.push(*ids.entry((s.hyps, s.concl)).or_insert(i as u32));
    }
    check_dag(&smaller).unwrap();
    let goals: Vec<_> = exports.iter().map(|&i| map[i as usize]).collect();
    for (&p, &q) in exports.iter().zip(&goals) {
        let (a, b) = (d.steps[p as usize], smaller.steps[q as usize]);
        assert_eq!((a.hyps, a.concl), (b.hyps, b.concl));
    }
    let u = rebuild(&smaller, &goals);
    println!(
        "exact sequent union rows={:?} median_ms={:.3}",
        counts(&u),
        median(|| check_dag(black_box(&u)).is_ok(), 5)
    );
}

// A verifier over one immutable base witness with locally pinned imports.
// No previously unchecked step is visible to a new query. The prefix grows
// monotonically, since step_ok enforces p < k for every used premise.
// This demonstration does not handle arena extensions or proof receipts.
struct Session<'a> {
    dag: &'a Dag,
    checked: usize,
}
impl<'a> Session<'a> {
    fn open(dag: &'a Dag, imports: &[(u32, u32)], tables: &Tables) -> Option<Self> {
        if dag.axs != imports || &dag.w.tb != tables {
            return None;
        }
        dag.w.base_ok().ok()?;
        Some(Self { dag, checked: 0 })
    }
    fn advance(&mut self, i: u32, expected: (u32, u32)) -> bool {
        let Some(s) = self.dag.steps.get(i as usize) else {
            return false;
        };
        if (s.hyps, s.concl) != expected {
            return false;
        }
        while self.checked <= i as usize {
            let j = self.checked;
            if !self.dag.step_ok(j as u32, &self.dag.steps[j]) {
                return false;
            }
            self.checked += 1;
        }
        true
    }
}

fn queries(d: &Dag, goals: &[u32]) {
    let pinned = d.axs.clone();
    let tb = d.w.tb.clone();
    let expected: Vec<_> = goals
        .iter()
        .map(|&k| {
            let s = d.steps[k as usize];
            (k, (s.hyps, s.concl))
        })
        .collect();
    let mut s = Session::open(d, &pinned, &tb).unwrap();
    let mut increments = vec![];
    for &(k, seq) in &expected {
        let was = s.checked;
        assert!(s.advance(k, seq));
        increments.push(s.checked - was);
    }
    let end = s.checked;
    for &(k, seq) in &expected {
        assert!(s.advance(k, seq));
    }
    assert_eq!(s.checked, end);
    #[cfg(checked_dag)]
    {
        let mut checked = CheckedDag::new(d.w.clone(), pinned.clone()).unwrap();
        for &(k, (h, t)) in &expected {
            let i = checked.dag().steps.len();
            if k as usize >= i {
                checked.append(&d.steps[i..=k as usize]).unwrap();
            }
            let s = checked.dag().steps[k as usize];
            assert_eq!((s.hyps, s.concl), (h, t));
        }
        let mut invalid = d.steps[0];
        invalid.rule = u8::MAX;
        assert!(checked.append(&[invalid]).is_err());
        assert_eq!(&checked.into_dag(), d);
        println!("CheckedDag article prefixes and atomic refusal match");
    }
    increments.sort();
    println!(
        "incremental step rows={} p50={} p95={} max={} pointer_bytes={}",
        end,
        increments[goals.len() / 2],
        increments[goals.len() * 95 / 100],
        increments.last().unwrap(),
        size_of::<usize>()
    );
    let all = median(
        || {
            let mut s = Session::open(d, &pinned, &tb).unwrap();
            expected.iter().all(|&(k, v)| s.advance(k, v))
        },
        7,
    );
    let mut s = Session::open(d, &pinned, &tb).unwrap();
    let pass = median(
        || {
            s.checked = 0;
            expected.iter().all(|&(k, v)| s.advance(k, v))
        },
        7,
    );
    let repeat = median(
        || {
            for _ in 0..1000 {
                if !black_box(&expected).iter().all(|&(k, v)| s.advance(k, v)) {
                    return false;
                }
            }
            true
        },
        7,
    );
    println!(
        "session cold_ms={all:.3} first_pass_after_base_ms={pass:.3} 1000_repeats_ms={repeat:.3}"
    );
    let (k, (h, c)) = *expected.last().unwrap();
    assert!(!s.advance(k, (h, c ^ 1)));
    assert!(!s.advance(k, (h ^ 1, c)));
    assert!(Session::open(d, &pinned[1..], &tb).is_none());
    let mut bad = d.clone();
    bad.steps[k as usize].rule = u8::MAX;
    let mut s = Session::open(&bad, &pinned, &tb).unwrap();
    assert!(!s.advance(k, (h, c)));
    assert!(!s.advance(k, (h, c)));
}

// For a *possible future relation*, compare source-specific environments,
// retaining the first binding of every relevant key in canonical order.
// Print the price of checking dependencies too. Old kernel still checks all.
fn support(w: &Witness) {
    let mut tys: Vec<Vec<u32>> = Vec::new();
    let mut vars: Vec<Vec<u32>> = Vec::new();
    for (j, n) in w.ar.iter().enumerate() {
        let mut t = vec![];
        let mut f = vec![];
        let mut kids = vec![];
        match n.view() {
            View::TyVar(x) => t.push(x),
            View::TyOp1(_, x) | View::Bvar(_, x) | View::Const(_, x) => kids.push(x),
            View::Fvar(_, x) => {
                kids.push(x);
                f.push(j as u32);
            }
            View::TyOp2(_, a, b) => kids.extend([a, b]),
            View::App(x, y, z) | View::Abs(x, y, z) => kids.extend([x, y, z]),
            _ => {}
        }
        for i in kids {
            t.extend(&tys[i as usize]);
            f.extend(&vars[i as usize]);
        }
        t.sort_unstable();
        t.dedup();
        f.sort_unstable();
        f.dedup();
        tys.push(t);
        vars.push(f);
    }
    println!(
        "type,free support incidences {},{}",
        tys.iter().map(Vec::len).sum::<usize>(),
        vars.iter().map(Vec::len).sum::<usize>()
    );
    for kind in [K_TYINST, K_TMINST, K_FSUB] {
        let mut keys = HashMap::new();
        let (mut total, mut reads, mut active, mut touched) = (0, 0, 0, 0);
        for m in w.memo.iter().filter(|q| q.kind == kind) {
            let fv = kind == K_FSUB;
            let names = if fv { &vars } else { &tys };
            let env = if fv { &w.fv_envs } else { &w.ty_envs };
            let scope = &names[m.src as usize];
            reads += scope.len();
            let mut proj = vec![];
            for &i in scope {
                if let Some(&(_, dst)) = env[m.env as usize].iter().find(|&&(k, _)| k == i) {
                    if if fv {
                        dst != i
                    } else {
                        w.view_at(dst) != View::TyVar(i)
                    } {
                        proj.push((i, dst));
                    }
                }
            }
            total += 1;
            if proj.is_empty() {
                assert_eq!(m.src, m.dst);
                continue;
            }
            touched += proj.len();
            active += 1;
            if let Some(previous) = keys.insert((m.src, proj), m.dst) {
                assert_eq!(previous, m.dst);
            }
        }
        println!(
            "kind={kind} raw={total} support_checks={reads} active={active} active_entries={touched} exact_projected={}",
            keys.len()
        );
    }
}

// Verify only the ancestor closure of requested steps, in any order.
// Premises are chosen by the checker from the rule, never by a supplied
// list of dependencies. The witness is fixed for the entire session.
fn demand(d: &Dag, known: &mut [bool], k: u32, expect: (u32, u32)) -> bool {
    let Some(s) = d.steps.get(k as usize) else {
        return false;
    };
    if (s.hyps, s.concl) != expect {
        return false;
    }
    let mut stack = vec![(k, false)];
    while let Some((i, ready)) = stack.pop() {
        if known[i as usize] {
            continue;
        }
        let s = &d.steps[i as usize];
        if ready {
            if !d.step_ok(i, s) {
                return false;
            }
            known[i as usize] = true;
            continue;
        }
        stack.push((i, true));
        let premises: &[u32] = match s.rule {
            R_TRANS | R_APP | R_EQMP | R_DEDUCT => &[s.p0, s.p1],
            R_ABS | R_SUBST | R_INST => &[s.p0],
            R_REFL | R_BETA | R_AXIOM | R_ASSUME => &[],
            _ => return false,
        };
        for &j in premises {
            if j >= i {
                return false;
            }
            stack.push((j, false));
        }
    }
    true
}

fn unordered(d: &Dag, goals: &[u32]) {
    assert!(d.w.base_ok().is_ok());
    let mut known = vec![false; d.steps.len()];
    let mut prefix = 0;
    // All exports in reverse article order. Keep arithmetic work separate
    // from import pinning and the all-rows base check.
    for (j, &k) in goals.iter().rev().enumerate() {
        let s = d.steps[k as usize];
        if j == 0 {
            println!("reverse first rule={}", s.rule);
        }
        assert!(demand(d, &mut known, k, (s.hyps, s.concl)));
        prefix = prefix.max(k + 1);
        if [1, 5, 25, 100, goals.len()].contains(&(j + 1)) {
            println!(
                "reverse requests={} prefix={} closure={}",
                j + 1,
                prefix,
                known.iter().filter(|b| **b).count()
            );
        }
    }
    let k = *goals.last().unwrap();
    let s = d.steps[k as usize];
    assert!(!demand(d, &mut known, k, (s.hyps, s.concl ^ 1)));
    let mut bad = d.clone();
    let step = &mut bad.steps[k as usize];
    step.rule = R_TRANS;
    step.p0 = k;
    step.p1 = k;
    assert!(!demand(
        &bad,
        &mut vec![false; bad.steps.len()],
        k,
        (s.hyps, s.concl)
    ));
}
