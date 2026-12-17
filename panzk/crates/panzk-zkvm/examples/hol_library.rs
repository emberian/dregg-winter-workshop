//! OpenTheory v6 replay probe for the public HOL Light theorem articles.
//! This is an untrusted translator for the selected subset. It checks
//! derivations relative to their imports. It assumes local, well-formed files.
//! Repeat --prime-at-least N to produce one ordered, shared HOL bundle.
//! For an already admitted library, --verify with no article uses the pinned
//! root and the symbol projection below. --derivation trans or eq_mp
//! searches the permitted sizes for just that derivation. --compare prices separate receipts. Only use diagnostic counters
//! and search timings on public fixtures.
//! For public environment observations use --plan-env EXPORT INDICES,
//! --pack-env EXPORT INDICES OUT or --check-env EXPORT INDICES FILE,
//! followed by the article. INDICES is a comma list or "all".
//! --certificate-search EXPORT compares four checked derivations for the
//! zero-based --slices index, preserving the original theory and goal.
//! --certificate-search-all runs that same checked selection on every export.
#[path = "math_support/hol_certificates.rs"]
mod certificates;
mod math_support;
#[path = "math_support/observations.rs"]
mod observations;
#[path = "math_support/prime.rs"]
mod prime;
use dsig_binfield::BinZkProfile;
use panzk_zkvm::zkhol::*;
use panzk_zkvm::zolean::search::Search;
use panzk_zkvm::zolean::{HolTheory, ZoleanCert, expr_hash_to_digest48, hol_sequent_hash48};
use prime::*;
use std::collections::HashMap;

#[derive(Clone, Debug)]
enum O {
    N(String),
    I(u32),
    L(Vec<O>),
}
impl O {
    fn i(&self) -> u32 {
        let O::I(i) = self else { panic!("{self:?}") };
        *i
    }
    fn n(&self) -> &str {
        let O::N(x) = self else { panic!("{self:?}") };
        x
    }
    fn l(self) -> Vec<O> {
        let O::L(v) = self else { panic!("{self:?}") };
        v
    }
}
fn name(b: &mut Builder, x: O) -> u32 {
    let mut cs = vec![String::new()];
    let mut chars = x.n().chars();
    while let Some(c) = chars.next() {
        match c {
            '.' => cs.push(String::new()),
            '\\' => cs.last_mut().unwrap().push(match chars.next().unwrap() {
                'n' => '\n',
                't' => '\t',
                c => c,
            }),
            _ => cs.last_mut().unwrap().push(c),
        }
    }
    b.name(&cs.iter().map(String::as_str).collect::<Vec<_>>())
}
fn main() {
    let mut b = Builder::new();
    let mut seen = HashMap::new();
    let mut hits = 0;
    let mut exports = vec![];
    let mut args = std::env::args().skip(1);
    let mut files = Vec::new();
    let mut ends = Vec::new();
    let mut search = false;
    let mut guest = None;
    let mut environment = None;
    let mut certificate_search = None;
    let mut certificate_search_all = false;
    let mut derivation = None;
    let mut save = None;
    let mut verify = None;
    let mut queries = Vec::new();
    let (mut compare, mut prove, mut slices, mut axioms) = (false, false, false, false);
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--prime-at-least" => queries.push(
                args.next()
                    .expect("supply a natural bound")
                    .parse::<u32>()
                    .unwrap(),
            ),
            "--prove" => prove = true,
            "--prove-env" | "--verify-env" | "--plan-env" | "--pack-env" | "--check-env" => {
                assert!(environment.is_none(), "supply one observation request");
                environment = Some(observations::Request::parse(&arg, &mut args));
            }
            "--guest" => guest = Some(args.next().expect("supply fresh guest certificate path")),
            "--compare" => {
                compare = true;
                prove = true;
            }
            "--verify" => {
                verify = Some(std::path::PathBuf::from(
                    args.next().expect("supply receipt path"),
                ));
                prove = true;
            }
            "--derivation" => {
                derivation = Some(args.next().expect("supply a derivation name"));
                search = true;
                prove = true;
            }
            "--search" => {
                search = true;
                prove = true;
            }
            "--save" => {
                save = Some(std::path::PathBuf::from(
                    args.next().expect("supply output path"),
                ));
                prove = true;
            }
            "--certificate-search" => {
                assert!(certificate_search.is_none(), "supply one export");
                let index = args.next().expect("supply a zero-based export index");
                certificate_search = Some(index.parse::<usize>().expect("invalid export"));
            }
            "--certificate-search-all" => certificate_search_all = true,
            "--slices" => slices = true,
            "--axioms" => axioms = true,
            _ => files.push(arg),
        }
    }
    assert!(
        derivation.is_none() || (verify.is_none() && !compare),
        "derivation selection is for proof production"
    );
    if certificate_search.is_some() || certificate_search_all {
        assert!(
            !certificate_search_all || certificate_search.is_none(),
            "choose one certificate search mode"
        );
        assert!(
            !prove
                && queries.is_empty()
                && guest.is_none()
                && environment.is_none()
                && !slices
                && !axioms,
            "certificate search takes only an index and article paths"
        );
    }
    if environment.is_some() {
        assert!(!files.is_empty() && queries.is_empty() && !prove && guest.is_none());
    }
    if guest.is_some() {
        assert!(
            !prove && files.len() == 1 && !queries.is_empty(),
            "--guest takes a pinned article and prime bounds, separately from search"
        );
    }
    if files.is_empty() && !queries.is_empty() {
        let path = verify.expect("supply either the article or --verify with an approved receipt");
        assert!(!compare && !search && save.is_none());
        let goal = requested_goal(&queries);
        let classes = budgets(queries.len(), true);
        math_support::verify(&prime_claim(goal, &classes), path);
        return;
    }
    assert!(!files.is_empty(), "supply OpenTheory article paths");
    assert!(
        !prove || !queries.is_empty(),
        "--prove requires --prime-at-least N"
    );
    assert!(
        !compare || (verify.is_none() && queries.len() > 1),
        "comparison needs multiple queries and no --verify"
    );
    if !queries.is_empty() {
        assert_eq!(files.len(), 1, "use the pinned prime article alone");
    }
    for file in files {
        let mut d = HashMap::new();
        let mut s = Vec::<O>::new();
        macro_rules! pop {
            () => {
                s.pop().unwrap()
            };
        }
        macro_rules! i {
            () => {
                pop!().i()
            };
        }
        let article = std::fs::read_to_string(&file).unwrap();
        if !queries.is_empty() {
            let digest: String = dsig_realcrypto::sha256::sha256(article.as_bytes())
                .iter()
                .map(|b| format!("{b:02x}"))
                .collect();
            assert_eq!(
                digest, "d56e4359a1b39e4b3a8f1e3a29008e1f782574e513ceb59158fc16839742d8c0",
                "unexpected prime article"
            );
        }
        for line in article.lines() {
            let c = line.trim();
            let y = match c {
                "" => continue,
                "version" => {
                    assert_eq!(i!(), 6);
                    continue;
                }
                "def" => {
                    let k = i!();
                    d.insert(k, s.last().unwrap().clone());
                    continue;
                }
                "ref" => {
                    let k = i!();
                    s.push(d[&k].clone());
                    continue;
                }
                "remove" => {
                    let k = i!();
                    s.push(d.remove(&k).unwrap());
                    continue;
                }
                "nil" => {
                    s.push(O::L(vec![]));
                    continue;
                }
                "cons" => {
                    let mut l = pop!().l();
                    l.insert(0, pop!());
                    s.push(O::L(l));
                    continue;
                }
                "const" | "typeOp" => name(&mut b, pop!()),
                "opType" => {
                    let l = pop!().l();
                    let n = i!();
                    match l.as_slice() {
                        [] => b.ty_op0(n),
                        [a] => b.ty_op1(n, a.i()),
                        [a, z] => b.ty_op2(n, a.i(), z.i()),
                        _ => panic!(),
                    }
                }
                "varType" => b.ty_var(pop!().n()),
                "var" => {
                    let t = i!();
                    let n = name(&mut b, pop!());
                    b.fvar(n, t)
                }
                "varTerm" => continue,
                "constTerm" => {
                    let t = i!();
                    b.konst(i!(), t)
                }
                "absTerm" => {
                    let t = i!();
                    let v = i!();
                    let (_, a) = b.close(t, v, 0);
                    b.abs(b.ty_of(v), a)
                }
                "appTerm" => {
                    let t = i!();
                    b.app(i!(), t)
                }
                "axiom" | "thm" => {
                    let t = i!();
                    let mut hs = pop!().l().iter().map(O::i).collect::<Vec<_>>();
                    hs.sort_unstable();
                    if c == "thm" {
                        let p = i!();
                        let mut actual = b.seq(p).hyps.clone();
                        actual.sort_unstable();
                        assert_eq!((actual, b.seq(p).concl), (hs.clone(), t));
                        seen.insert((hs, t), p);
                        exports.push(p);
                        continue;
                    }
                    if let Some(&p) = seen.get(&(hs.clone(), t)) {
                        hits += 1;
                        p
                    } else {
                        let a = b.axiom(&hs, t);
                        b.use_axiom(a)
                    }
                }
                "assume" => b.assume(i!()),
                "refl" => b.refl(i!()),
                "betaConv" => b.beta(i!()),
                "absThm" => {
                    let p = i!();
                    b.abs_thm(p, i!())
                }
                "appThm" | "trans" | "deductAntisym" | "eqMp" | "proveHyp" => {
                    let q = i!();
                    let p = i!();
                    match c {
                        "appThm" => b.app_thm(p, q),
                        "trans" => b.trans(p, q),
                        "deductAntisym" => b.deduct(p, q),
                        "eqMp" => b.eq_mp(p, q),
                        _ => {
                            let r = b.deduct(p, q);
                            b.eq_mp(r, p)
                        }
                    }
                }
                "sym" => {
                    let p = i!();
                    let View::App(f, _, _) = b.view(b.seq(p).concl) else {
                        panic!()
                    };
                    let View::App(e, x, _) = b.view(f) else {
                        panic!()
                    };
                    let re = b.refl(e);
                    let rx = b.refl(x);
                    let r = b.app_thm(re, p);
                    let rr = b.app_thm(r, rx);
                    b.eq_mp(rr, rx)
                }
                "subst" => {
                    let mut p = i!();
                    let mut ls = pop!().l();
                    let ts = ls.pop().unwrap().l();
                    let tys = ls
                        .pop()
                        .unwrap()
                        .l()
                        .into_iter()
                        .map(O::l)
                        .collect::<Vec<_>>();
                    if !tys.is_empty() {
                        p = b.inst_type(
                            p,
                            &tys.iter().map(|v| (v[0].n(), v[1].i())).collect::<Vec<_>>(),
                        )
                    }
                    if !ts.is_empty() {
                        p = b.subst(
                            p,
                            &ts.into_iter()
                                .map(O::l)
                                .map(|v| (v[0].i(), v[1].i()))
                                .collect::<Vec<_>>(),
                        )
                    }
                    p
                }
                "pop" | "pragma" => {
                    pop!();
                    continue;
                }
                _ if c.starts_with('"') => {
                    s.push(O::N(c[1..c.len() - 1].to_string()));
                    continue;
                }
                _ if c.starts_with('#') => continue,
                _ => c.parse().unwrap_or_else(|_| panic!("unknown {c}")),
            };
            s.push(O::I(y))
        }
        assert!(s.is_empty());
        ends.push(b.sequents().len());
    }
    if !queries.is_empty() {
        let k = *exports.last().unwrap();
        let start = b.sequents().len();
        let (p, parts) = specialize(&mut b, k, &queries, false, true);
        let count = b.sequents().len() - start;
        let mut alternatives = vec![];
        if search {
            alternatives.push(("eq_mp", specialize(&mut b, k, &queries, true, true).0));
            if queries.len() > 1 {
                alternatives.push((
                    "unshared-prefix",
                    specialize(&mut b, k, &queries, false, false).0,
                ));
            }
        }
        ends.push(b.sequents().len());
        let full = check_sections(b.finish(), &ends);
        let inline = slice(&full, p);
        assert!(matches!(
            full.w.view_at(full.steps[k as usize].hyps),
            View::HNil
        ));
        // The checked earlier export becomes a local assumption only for the warm query.
        let warm = rebuild(&full, p, Some(k));
        println!("{} requests, {count} new inference steps", queries.len());
        println!(
            "inline imports={} steps/nodes/memos={:?}",
            inline.axs.len(),
            counts(&inline)
        );
        rows("shared", &warm);
        assert_eq!(warm.axs.len(), 3);
        let goal = verify_reuse(&full, &inline, &warm, k as usize, &queries);
        let theory = HolTheory::from_dag(&warm);
        assert_eq!(
            theory.theory_root, PRIME_ROOT,
            "unexpected checked library root"
        );
        if let Some(out) = guest {
            // Match the recursive verifier's registered schedule. This public
            // fixture deliberately exposes its unpadded trace class.
            use panzk_zkvm::dag_pcd::DagPcdSecurityBudget;
            use std::io::Write;
            let profile = DagPcdSecurityBudget::ZERO_LOSS_128_1M
                .node_zk_profile()
                .unwrap();
            let cert =
                ZoleanCert::prove_zkhol_zk(&warm, &theory, warm.steps.len() - 1, profile, [51; 32])
                    .unwrap();
            assert_eq!(cert.goal_expr_hash, goal);
            let bytes = cert.to_bytes();
            let panzk_zkvm::zolean::ZoleanProof::Zk(pf) = cert.proof else {
                unreachable!()
            };
            let dsig_slab::zk::ZkSlabOpening::Uniform(op) = pf.opening;
            println!(
                "guest bits={} bytes={} goal={goal:?}",
                op.batch.rounds.len(),
                bytes.len()
            );
            std::fs::File::create_new(out)
                .unwrap()
                .write_all(&bytes)
                .unwrap();
            return;
        }
        if queries.len() > 1 {
            let mut total = [0; 3];
            for (&part, &n) in parts.iter().zip(&queries) {
                let dag = rebuild(&full, part, Some(k));
                assert_eq!(HolTheory::from_dag(&dag).theory_root, theory.theory_root);
                let t = dag.steps.last().unwrap();
                let claim = requested_goal(&[n]);
                assert_eq!(claim, hol_sequent_hash48(&dag.w.ar, t.hyps, t.concl));
                for (sum, value) in total.iter_mut().zip(counts(&dag)) {
                    *sum += value;
                }
                if compare {
                    compete(&[("independent", &dag)], claim, 1, false, None, None);
                }
            }
            println!("independent sum steps/nodes/memos {total:?}");
        }
        let others: Vec<_> = alternatives
            .into_iter()
            .map(|(name, t)| {
                let dag = rebuild(&full, t, Some(k));
                assert_eq!(HolTheory::from_dag(&dag).theory_root, theory.theory_root);
                let s = dag.steps.last().unwrap();
                assert_eq!(goal, hol_sequent_hash48(&dag.w.ar, s.hyps, s.concl));
                rows(name, &dag);
                (name, dag)
            })
            .collect();
        if prove {
            let mut candidates = vec![("trans", &warm)];
            candidates.extend(others.iter().map(|(name, d)| (*name, d)));
            if let Some(name) = derivation {
                candidates.retain(|(label, _)| *label == name);
                assert_eq!(candidates.len(), 1, "unknown derivation {name}");
            }
            compete(&candidates, goal, queries.len(), search, save, verify);
        }
        let mut bad = warm.clone();
        let last = bad.steps.last_mut().unwrap();
        assert_ne!(last.concl, bad.axs[0].1);
        last.concl = bad.axs[0].1;
        assert!(check_dag(&bad).is_err());
        return;
    }
    if certificate_search.is_some() || certificate_search_all {
        let d = check_sections(b.finish(), &ends);
        let statement = |proof: &Dag| {
            let s = proof.steps.last().unwrap();
            (
                HolTheory::from_dag(proof).theory_root,
                hol_sequent_hash48(&proof.w.ar, s.hyps, s.concl),
            )
        };
        let mut sums = [[0usize; 3]; 2];
        let mut winners = [0usize; 4];
        let mut step_tiers = 0usize;
        let indices: Box<dyn Iterator<Item = usize>> = if certificate_search_all {
            Box::new(0..exports.len())
        } else {
            Box::new(core::iter::once(certificate_search.unwrap()))
        };
        for index in indices {
            let k = *exports.get(index).expect("unknown export");
            let source = rebuild_with(&d, k, None, Builder::finish);
            let selected = certificates::choose(&source);
            assert_eq!(statement(&source), statement(&selected.winner));
            winners[selected.index] += 1;
            for j in 0..3 {
                sums[0][j] += selected.results[0][j];
                sums[1][j] += selected.results[selected.index][j];
            }
            step_tiers += usize::from(
                selected.results[0][0].next_power_of_two()
                    > selected.results[selected.index][0].next_power_of_two(),
            );
            if !certificate_search_all {
                println!(
                    "export={index} imports={} {}",
                    source.axs.len(),
                    pp(&d.w, d.steps[k as usize].concl)
                );
                println!(
                    "ordinary First Short Fused steps/nodes/memos={:?} selected={} bridges={} fusions={}",
                    selected.results, selected.index, selected.bridges, selected.fusions
                );
            }
        }
        if certificate_search_all {
            println!(
                "certificate-search-all exports={} ordinary={:?} selected={:?} winners={:?} step_tier_drops={step_tiers}",
                exports.len(),
                sums[0],
                sums[1],
                winners
            );
        }
        return;
    }
    if let Some(request) = environment {
        // These requests identify positions in a frozen public image.
        // Keep its original free-only placement for that explicit contract.
        let dag = rebuild_with(
            &b.finish(),
            exports[request.export],
            None,
            Builder::finish_shared,
        );
        if let Err(e) = request.run(&dag) {
            eprintln!("environment request refused: {e:?}");
            std::process::exit(1);
        }
        return;
    }
    // A merged environment can mention terms outside an individual slice.
    // Keep the source of any rebuild unmerged and pack each final DAG once.
    let full = if slices {
        b.finish()
    } else {
        b.finish_compact()
    };
    let mut d = check_sections(full, &ends);
    let mut hist = [0; 11];
    for m in &d.w.memo {
        hist[m.kind as usize] += 1
    }
    if axioms {
        for (i, &(h, t)) in d.axs.iter().enumerate() {
            println!("{i} {h} {}", pp(&d.w, t))
        }
    }
    println!(
        "exports {} reused {} axs {} steps {} nodes {} env {} memo {} hist {:?}",
        exports.len(),
        hits,
        d.axs.len(),
        d.steps.len(),
        d.w.ar.len(),
        d.w.fv_envs.len() + d.w.ty_envs.len(),
        d.w.memo.len(),
        hist
    );
    if slices {
        for (i, &k) in exports.iter().enumerate() {
            let a = slice(&d, k);
            println!(
                "{i} ax={} steps={} nodes={} memo={} {}",
                a.axs.len(),
                a.steps.len(),
                a.w.ar.len(),
                a.w.memo.len(),
                pp(&d.w, d.steps[k as usize].concl)
            );
        }
    }
    let k = *exports.last().unwrap() as usize;
    d.steps[k].concl = u32::MAX;
    assert!(check_dag(&d).is_err());
}
// The pass over the shared tables is charged once. Section boundaries
// describe steps only, after the complete immutable tables are available.
fn check_sections(d: Dag, ends: &[usize]) -> Dag {
    let start = std::time::Instant::now();
    let Dag { w, axs, steps } = d;
    let mut checked = CheckedDag::new(w, axs).unwrap();
    let base = start.elapsed();
    let start = std::time::Instant::now();
    for &end in ends {
        let delta = &steps[checked.dag().steps.len()..end];
        #[cfg(not(target_arch = "wasm32"))]
        if delta.len() >= 4096 {
            checked.append_pair(delta).unwrap();
            continue;
        }
        checked.append(delta).unwrap();
    }
    let elapsed = start.elapsed();
    assert_eq!(checked.dag().steps, steps);
    println!(
        "{} sections, {} steps, frozen tables {:?}, incremental checks {:?}",
        ends.len(),
        steps.len(),
        base,
        elapsed
    );
    checked.into_dag()
}

// Rebuild a single target from just the transitive closure of its premises.
struct Slice<'a> {
    cut: Option<u32>,
    d: &'a Dag,
    b: Builder,
    terms: HashMap<u32, u32>,
    steps: HashMap<u32, u32>,
}
impl Slice<'_> {
    fn term(&mut self, t: u32) -> u32 {
        if let Some(&z) = self.terms.get(&t) {
            return z;
        }
        let z = match self.d.w.view_at(t) {
            View::TyVar(i) => self.b.ty_var(&self.d.w.tb.strs[i as usize]),
            View::TyOp0(n) => self.b.ty_op0(n),
            View::TyOp1(n, a) => {
                let x = self.term(a);
                self.b.ty_op1(n, x)
            }
            View::TyOp2(n, a, b) => {
                let x = self.term(a);
                let y = self.term(b);
                self.b.ty_op2(n, x, y)
            }
            View::Const(n, a) => {
                let x = self.term(a);
                self.b.konst(n, x)
            }
            View::Fvar(n, a) => {
                let x = self.term(a);
                self.b.fvar(n, x)
            }
            View::Bvar(i, a) => {
                let x = self.term(a);
                self.b.bvar(i, x)
            }
            View::App(f, x, _) => {
                let a = self.term(f);
                let b = self.term(x);
                self.b.app(a, b)
            }
            View::Abs(t, x, _) => {
                let a = self.term(t);
                let b = self.term(x);
                self.b.abs(a, b)
            }
            _ => panic!(),
        };
        self.terms.insert(t, z);
        z
    }
    fn hyps(&mut self, mut h: u32) -> Vec<u32> {
        let mut hs = vec![];
        while let View::HCons(t, l) = self.d.w.view_at(h) {
            hs.push(self.term(t));
            h = l
        }
        assert_eq!(self.d.w.view_at(h), View::HNil);
        hs
    }
    fn step(&mut self, k: u32) -> u32 {
        if let Some(&z) = self.steps.get(&k) {
            return z;
        }
        let s = self.d.steps[k as usize];
        let d = self.d;
        let z = if self.cut == Some(k) {
            let t = self.term(s.concl);
            let i = self.b.axiom(&[], t);
            self.b.use_axiom(i)
        } else {
            match s.rule {
                R_REFL | R_BETA => {
                    let (l, _, _) = Dag::eq_parts(&d.w, s.concl).unwrap();
                    let x = self.term(l);
                    if s.rule == R_REFL {
                        self.b.refl(x)
                    } else {
                        self.b.beta(x)
                    }
                }
                R_ASSUME => {
                    let t = self.term(s.concl);
                    self.b.assume(t)
                }
                R_AXIOM => {
                    let (h, t) = d.axs[s.aux as usize];
                    let hs = self.hyps(h);
                    let t = self.term(t);
                    let i = self.b.axiom(&hs, t);
                    self.b.use_axiom(i)
                }
                R_ABS => {
                    let p = self.step(s.p0);
                    let v = self.term(s.aux);
                    self.b.abs_thm(p, v)
                }
                R_SUBST => {
                    let p = self.step(s.p0);
                    let env = d.w.fv_envs[s.aux as usize]
                        .iter()
                        .map(|&(v, x)| (self.term(v), self.term(x)))
                        .collect::<Vec<_>>();
                    self.b.subst(p, &env)
                }
                R_INST => {
                    let p = self.step(s.p0);
                    let env = d.w.ty_envs[s.aux as usize]
                        .iter()
                        .map(|&(n, x)| (d.w.tb.strs[n as usize].as_str(), self.term(x)))
                        .collect::<Vec<_>>();
                    self.b.inst_type(p, &env)
                }
                _ => {
                    let p = self.step(s.p0);
                    let q = self.step(s.p1);
                    match s.rule {
                        R_TRANS => self.b.trans(p, q),
                        R_APP => self.b.app_thm(p, q),
                        R_DEDUCT => self.b.deduct(p, q),
                        R_EQMP => self.b.eq_mp(p, q),
                        _ => panic!(),
                    }
                }
            }
        };
        self.steps.insert(k, z);
        z
    }
}
fn slice(d: &Dag, k: u32) -> Dag {
    rebuild(d, k, None)
}
fn rebuild(d: &Dag, k: u32, cut: Option<u32>) -> Dag {
    rebuild_with(d, k, cut, Builder::finish_compact)
}
fn union(d: &Dag) -> Slice<'_> {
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
fn rebuild_with(d: &Dag, k: u32, cut: Option<u32>, finish: fn(Builder) -> Dag) -> Dag {
    let mut sl = union(d);
    sl.cut = cut;
    let p = sl.step(k);
    let s = d.steps[k as usize];
    let t = sl.term(s.concl);
    let hs = sl.hyps(s.hyps);
    assert_eq!(sl.b.seq(p), &Seq { concl: t, hyps: hs });
    let small = finish(sl.b);
    check_dag(&small).unwrap();
    small
}
fn pp(w: &Witness, t: u32) -> String {
    match w.view_at(t) {
        View::App(f, x, _) => format!("({} {})", pp(w, f), pp(w, x)),
        View::Abs(_, x, _) => format!("λ.{}", pp(w, x)),
        View::Const(n, _) | View::Fvar(n, _) => w.tb.names[n as usize].last().unwrap().to_owned(),
        View::Bvar(i, _) => format!("#{i}"),
        _ => panic!(),
    }
}
fn counts(d: &Dag) -> [usize; 3] {
    [d.steps.len(), d.w.ar.len(), d.w.memo.len()]
}
fn rows(label: &str, d: &Dag) {
    let (trace, _) =
        panzk_zkvm::zolean::execute_hol_semvm(d, &HolTheory::from_dag(d), d.steps.len() - 1)
            .unwrap();
    assert_eq!(trace.statement.outcome, panzk_zkvm::sem_vm::SemOutcome::Ok);
    println!(
        "{label}: imports={} steps/nodes/memos={:?} activations={:?} hashes={} arena={}",
        d.axs.len(),
        counts(d),
        trace.activation_counts,
        trace.hash_ops.len(),
        trace.arena_words.len()
    );
}

// Specialize the same checked predicate repeatedly. All cached handles
// belong to this builder, source sequent, and immutable environment.
fn specialize(
    b: &mut Builder,
    src: u32,
    bounds: &[u32],
    chain_mp: bool,
    share: bool,
) -> (u32, Vec<u32>) {
    let mut prefix = None;
    let mut cache = HashMap::new();
    let mut parts = Vec::with_capacity(bounds.len());
    for &bound in bounds {
        let (n, ext, tt) = *prefix.get_or_insert_with(|| universal(b, src, chain_mp));
        let proof = *cache
            .entry(bound)
            .or_insert_with(|| instance(b, n, ext, tt, bound));
        parts.push(proof);
        if !share {
            prefix = None;
            cache.clear();
        }
    }
    let root = if parts.len() == 1 {
        parts[0]
    } else {
        b.bundle(&parts).unwrap()
    };
    (root, parts)
}

fn universal(b: &mut Builder, src: u32, chain_mp: bool) -> (u32, u32, u32) {
    let View::App(all, p, _) = b.view(b.seq(src).concl) else {
        panic!()
    };
    let View::Abs(n, _, _) = b.view(p) else {
        panic!()
    };
    let lookup = |b: &Builder, t: u32| {
        b.sequents()
            .iter()
            .position(|s| s.concl == t && s.hyps.is_empty())
            .unwrap() as u32
    };
    let tn = b.name(&["Data", "Bool", "T"]);
    let bo = b.bool_ty();
    let truth = b.konst(tn, bo);
    let tt = lookup(b, truth);
    let a = b.ty_var("A");
    let pred = b.arrow(a, bo);
    let aty = b.arrow(pred, bo);
    let an = b.name(&["Data", "Bool", "!"]);
    let generic = b.konst(an, aty);
    let id = b.bvar(0, pred);
    let tru = b.abs(a, truth);
    let eq = b.eq(id, tru);
    let rhs = b.abs(pred, eq);
    let def = b.eq(generic, rhs);
    let da = lookup(b, def);
    let dn = b.inst_type(da, &[("A", n)]);
    assert_eq!(b.eq_parts(b.seq(dn).concl).unwrap().0, all);
    let r = b.refl(p);
    let app = b.app_thm(dn, r);
    let beta = b.beta(b.eq_parts(b.seq(app).concl).unwrap().1);
    // Two different derivations of the same equality. Compose equalities
    // before transport, or transport twice under the same hypotheses.
    let ext = if chain_mp {
        let intermediate = b.eq_mp(app, src);
        b.eq_mp(beta, intermediate)
    } else {
        let defp = b.trans(app, beta);
        b.eq_mp(defp, src)
    };
    (n, ext, tt)
}

fn instance(b: &mut Builder, n: u32, ext: u32, tt: u32, bound: u32) -> u32 {
    let arg = numeral(b, n, bound);
    let r = b.refl(arg);
    let app = b.app_thm(ext, r);
    let (l, u, _) = b.eq_parts(b.seq(app).concl).unwrap();
    let left = b.beta(l);
    let right = b.beta(u);
    let to_truth = b.trans(app, right);
    let View::App(f, _, _) = b.view(b.seq(to_truth).concl) else {
        panic!()
    };
    let View::App(e, x, _) = b.view(f) else {
        panic!()
    };
    let re = b.refl(e);
    let rx = b.refl(x);
    let r = b.app_thm(re, to_truth);
    let rr = b.app_thm(r, rx);
    let sym = b.eq_mp(rr, rx);
    let px = b.eq_mp(sym, tt);
    b.eq_mp(left, px)
}

fn numeral(b: &mut Builder, n: u32, bound: u32) -> u32 {
    let zero = b.name(&["Number", "Natural", "zero"]);
    let mut arg = b.konst(zero, n);
    let nn = b.arrow(n, n);
    if bound == 0 {
        return arg;
    }
    for bit in format!("{bound:b}").chars() {
        let op = b.name(&[
            "Number",
            "Natural",
            if bit == '1' { "bit1" } else { "bit0" },
        ]);
        let f = b.konst(op, nn);
        arg = b.app(f, arg)
    }
    arg
}

// A host checking the article once can admit the universal sequent
// into a new theory. Every other import must already be an assumption
// of the checked article. Include the hypotheses and the symbol tables.
fn verify_reuse(
    full: &Dag,
    inline: &Dag,
    warm: &Dag,
    cut: usize,
    bounds: &[u32],
) -> dsig_binfield::BinDigest {
    let lit = |d: &Dag, h, c| hol_sequent_hash48(&d.w.ar, h, c);
    check_signature(&full.w.tb);
    assert_eq!(full.w.tb, warm.w.tb);
    assert_eq!(full.w.tb, inline.w.tb);
    let s = full.steps[cut];
    let proved = lit(full, s.hyps, s.concl);
    let imports: std::collections::HashSet<_> = HolTheory::from_dag(full)
        .axiom_seq_hashes
        .into_iter()
        .map(expr_hash_to_digest48)
        .collect();
    assert!(!imports.contains(&proved));
    let mut used = 0;
    for &(h, c) in &warm.axs {
        let dep = lit(warm, h, c);
        if dep == proved {
            used += 1
        } else {
            assert!(imports.contains(&dep))
        }
    }
    assert_eq!(used, 1);
    let t = inline.steps.last().unwrap();
    let goal = requested_goal(bounds);
    assert_eq!(goal, lit(inline, t.hyps, t.concl));
    let mut wrong = bounds.to_vec();
    wrong[0] ^= 1;
    assert_ne!(goal, requested_goal(&wrong));
    if bounds.len() > 1 {
        assert_ne!(goal, requested_goal(&bounds[1..]));
    }
    let q = warm.steps.last().unwrap();
    assert_eq!(goal, lit(warm, q.hyps, q.concl));
    goal
}

fn compete(
    candidates: &[(&str, &Dag)],
    goal: dsig_binfield::BinDigest,
    arity: usize,
    search: bool,
    save: Option<std::path::PathBuf>,
    verify: Option<std::path::PathBuf>,
) {
    let theory = HolTheory::from_dag(candidates[0].1);
    let profile = BinZkProfile::Everyday80;
    assert_eq!(theory.theory_root, PRIME_ROOT);
    let classes = budgets(arity, search || verify.is_some());
    let mut s = Search::new(prime_claim(goal, &classes));
    if let Some(path) = verify {
        math_support::verify(s.claim(), path);
        return;
    }
    for (name, d) in candidates {
        for (size, b) in &classes {
            math_support::trial(&mut s, &format!("{name}/{size}"), || {
                ZoleanCert::prove_zkhol_zk_oblivious(
                    d,
                    &theory,
                    d.steps.len() - 1,
                    b.clone(),
                    profile,
                    [27; 32],
                )
            });
        }
    }
    math_support::finish(s, save);
}
