// SPDX-License-Identifier: AGPL-3.0-or-later
//! What the rules of a `.zolean` proof are spent on, and how much a better test of `x ∉ FV(e)` could save.
//!
//! `R_10 sub=7` keeps `abstractAt x e = e` when the greatest free variable of `e` is below `x`. Lean `ClosureNbeAndPropErasure.fvarBloom` is a finer test, one word of 64 bits. For every witness this
//! counts the facts, then those that are left when each `abstractAt` whose source passes the finer test is kept, and those that an exact test would leave. As a control, `all` keeps every `abstractAt`.
//!
//! `M2` leaves out every substitution fact (class 4), which is the most that an evaluator with closures could save of them. `places` counts the facts that differ in more than their context.
//! The rest of the table is the share of each rule.
//!
//! `cargo run -p panzk-zkvm --example zolean_multiplier_census -- <artifacts dir> <stem>...`, for the stems of `zklean_<stem>_proofs.export`. Every theorem of the file is compiled by itself.

use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::path::Path;
use std::time::{Duration, Instant};

use panzk_zkvm::floor_checker::ZkLeanFace;
use panzk_zkvm::zolean::{ZoleanExprKind as E, ZoleanFactRule as R, ZoleanWitness};
use panzk_zkvm::zolean_export::{ExportDecl, HolographicExportEnv, LeanExportFile, ZoleanDerivationCompiler, fvar_bit_mask};

fn premises(r: &R) -> Vec<usize> {
    match r {
        R::CiteEnv { poly_prem, .. } => poly_prem.iter().copied().collect(),
        R::CiteEnvCanon { .. } | R::BusImportHyp { .. } | R::CtxNil => vec![],
        R::CtxDecl { parent_fact } => vec![*parent_fact],
        R::MemHere { ctx_fact } => vec![*ctx_fact],
        R::MemThere { ctx_fact, prev_mem } => vec![*ctx_fact, *prev_mem],
        R::EqStruct { p1, p2, .. } => [p1, p2].into_iter().flatten().copied().collect(),
        R::CongSubstApp { p1, p2, p3, .. } => [p1, p2, p3].into_iter().flatten().copied().collect(),
        R::BindIota { prems, .. } => prems.iter().flatten().copied().collect(),
        R::NatArith { lhs_ty, .. } => lhs_ty.iter().copied().collect(),
    }
}

fn name(r: &R, op: u8) -> String {
    let op = ["inst", "lift", "abs", "levels"].get(op as usize).copied().unwrap_or("?");
    match r {
        R::CongSubstApp { sub: 7, .. } => format!("{op} keep"),
        R::CongSubstApp { sub: 8, .. } => format!("{op} leaf"),
        R::CongSubstApp { sub: 9, .. } => format!("{op} cong"),
        R::CiteEnv { .. } | R::CiteEnvCanon { .. } | R::BusImportHyp { .. } => "cite".into(),
        R::CtxNil | R::CtxDecl { .. } | R::MemHere { .. } | R::MemThere { .. } => "context".into(),
        R::EqStruct { sub, .. } => format!("R9.{sub}"),
        R::CongSubstApp { sub, .. } => format!("R10.{sub}"),
        R::BindIota { sub, .. } => format!("R11.{sub}"),
        R::NatArith { .. } => "R14".into(),
    }
}

/// The facts that the goal needs when `kept` facts need none.
fn live(w: &ZoleanWitness, kept: impl Fn(usize) -> bool) -> usize {
    let mut seen = vec![false; w.facts.len()];
    let mut stack = vec![w.goal_fact_idx];
    let mut n = 0;
    while let Some(i) = stack.pop() {
        if !std::mem::replace(&mut seen[i], true) {
            n += 1;
            if !kept(i) {
                stack.extend(premises(&w.facts[i].rule));
            }
        }
    }
    n
}

/// The free variables of every expression. `None` where a subterm is opaque.
fn free(w: &ZoleanWitness) -> Vec<Option<BTreeSet<u64>>> {
    let mut all: Vec<Option<BTreeSet<u64>>> = Vec::with_capacity(w.exprs.len());
    for e in &w.exprs {
        let kids: Vec<u32> = match e {
            E::App(a, b) | E::Lam(a, b) | E::ForallE(a, b) => vec![*a, *b],
            E::LetE(a, b, c) => vec![*a, *b, *c],
            E::Proj { expr, .. } => vec![*expr],
            _ => vec![],
        };
        let mut set = match e {
            E::Fvar(x) => Some(BTreeSet::from([*x])),
            E::OpaqueSubterm { has_fvar: true, .. } => None,
            _ => Some(BTreeSet::new()),
        };
        for k in kids {
            set = set.zip(all[k as usize].as_ref()).map(|(mut s, t)| {
                s.extend(t);
                s
            });
        }
        all.push(set);
    }
    all
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let (dir, stems) = args.split_first().expect("<artifacts dir> <stem>...");
    let read = |f: String| std::fs::read_to_string(Path::new(dir).join(&f)).unwrap_or_else(|e| panic!("{f}: {e}"));
    let end = Instant::now() + Duration::from_secs(std::env::var("CENSUS_SECS").map_or(60, |s| s.parse().expect("seconds")));
    let (mut rules, mut theorems, mut left_out) = (BTreeMap::<String, usize>::new(), 0, 0);
    let mut totals = [0; 7];
    println!("facts\tbloom\texact\tall\tM2\tplaces\tno-M1\ttheorem");
    for stem in stems {
        let file = LeanExportFile::parse(&read(format!("zklean_{stem}_proofs.export"))).expect("an export");
        let face = ZkLeanFace::parse(&read(format!("zklean_{stem}.zlface"))).expect("an interface").genesis_env(stem, &BTreeSet::new()).expect("an environment");
        let env = HolographicExportEnv::from_zlface_and_export(&face, &read(format!("zklean_{stem}.zlnames")), &file).expect("the environment of the export");
        for d in &file.decls {
            let ExportDecl::Thm { name: id, lparams, .. } = d else { continue };
            let thm = file.name_str(*id).expect("a name");
            // The rest is the interface.
            if !lparams.is_empty() || ![".Proofs.", ".Export."].iter().any(|n| thm.contains(n)) {
                continue;
            }
            if Instant::now() > end {
                left_out += 1;
                continue;
            }
            let Ok(c) = ZoleanDerivationCompiler::compile_sharded_theorem(&env, &file, thm, &[], None, true) else {
                left_out += 1;
                continue;
            };
            let w = &c.witness;
            let fv = free(w);
            let abstracts = |i: usize, test: &dyn Fn(&BTreeSet<u64>, u64) -> bool| {
                let f = &w.facts[i];
                f.cls == 4 && f.op_tag == 2 && fv[f.a_expr as usize].as_ref().is_some_and(|s| test(s, f.f3_lo as u64))
            };
            let without = ZoleanDerivationCompiler::compile_sharded_theorem(&env, &file, thm, &[], None, false).map_or(0, |c| c.witness.facts.len());
            let places: HashSet<_> = w.facts.iter().map(|f| (f.cls, f.n3_or_cut, f.op_tag, f.c_field, f.a_expr, f.b_expr, f.f3_lo, f.f3_hi, name(&f.rule, f.op_tag))).collect();
            let counts = [
                live(w, |_| false),
                live(w, |i| abstracts(i, &|s, x| s.iter().fold(0, |m, y| m | fvar_bit_mask(*y)) & fvar_bit_mask(x) == 0)),
                live(w, |i| abstracts(i, &|s, x| !s.contains(&x))),
                live(w, |i| abstracts(i, &|_, _| true)),
                w.facts.iter().filter(|f| f.cls != 4).count(),
                places.len(),
                without,
            ];
            println!("{}\t{thm}", counts.map(|n| n.to_string()).join("\t"));
            totals.iter_mut().zip(counts).for_each(|(t, n)| *t += n);
            theorems += 1;
            for f in &w.facts {
                *rules.entry(name(&f.rule, f.op_tag)).or_default() += 1;
            }
        }
    }
    println!("TOTAL {theorems} theorems, {left_out} left out: {}", totals.map(|n| n.to_string()).join(" "));
    let mut rules: Vec<_> = rules.into_iter().collect();
    rules.sort_by_key(|r| std::cmp::Reverse(r.1));
    let all: usize = rules.iter().map(|r| r.1).sum();
    for (r, n) in rules {
        println!("{:5.1}%\t{n}\t{r}", 100.0 * n as f64 / all as f64);
    }
}
