//! The Horn layer (`lean/Dsig/Horn`) end to end through [`dsig_certs::horn`]: a context-free
//! parse, CTL properties and e-graph equalities, each compiled by Lean to the generic `datalog`
//! descriptor (`lean/scripts/HornFixtures.lean`), proved and verified here.
//!
//! Negative cases come in three kinds:
//! * **transfer**: an honest proof is checked against another statement and rejected;
//! * **forged**: the honest witness with its public goal replaced by a false one is proved and
//!   the verifier rejects it (the prover does not check satisfaction, so this reaches the
//!   circuit's constraints);
//! * **underivable**: the builder refuses a false claim, and [`least_model`] (an independent
//!   naive evaluator) confirms the goal is outside the least model, so the refusal is semantic and
//!   not the row budget.
//!
//! The Lean theorems: `Dsig.Horn.Cfg.cfgDescriptor_sound`, `Dsig.Horn.Ctl.ctlDescriptor_sound`,
//! `Dsig.Horn.Congruence.egraphDescriptor_sound`, and for invariants through the rank-free
//! descriptor `Dsig.Horn.CtlNu.nuCtlDescriptor_sound`. These tests prove; run them on a build box
//! (`--release`, `-C target-cpu=native`).

use dsig_certs::datalog::{DatalogCircuit, DatalogVerifyError, Fact, PROTOCOL, Program, Term};
use dsig_certs::datalog::{Atom, Rule};
use dsig_certs::horn::{Dpa, Game, Nba, ParityCertificate, dpa_product, nba_product, CfgCertificate, CtlCertificate, ENode, EgraphCertificate, Kripke, NuCtlCertificate, build_gfp_witness, greatest_model, load};
use dsig_field::rng::XofRng;
use dsig_field::{Fp, Transcript};
use dsig_piop::zk::prove_zk;
use std::collections::HashSet;
use std::time::Instant;

fn rng() -> XofRng {
    XofRng::from_seed([7; 32])
}

/// The least model of `p` over `edb`, by naive evaluation (independent of the witness builder).
fn least_model(p: &Program, edb: &[Fact]) -> HashSet<Fact> {
    let mut known: HashSet<Fact> = edb.iter().cloned().collect();
    loop {
        let mut new = Vec::new();
        for r in &p.rules {
            let mut envs: Vec<Vec<Option<u64>>> = vec![vec![None; p.vars]];
            for a in &r.body {
                let mut next = Vec::new();
                for env in &envs {
                    'facts: for f in known.iter().filter(|f| f.rel == a.rel) {
                        let mut e = env.clone();
                        for j in 0..p.width {
                            let t = a.args.get(j).copied().unwrap_or(Term::Const(0));
                            match t {
                                Term::Const(c) if f.args[j] != c => continue 'facts,
                                Term::Const(_) => {}
                                Term::Var(v) => match e[v] {
                                    Some(x) if x != f.args[j] => continue 'facts,
                                    Some(_) => {}
                                    None => e[v] = Some(f.args[j]),
                                },
                            }
                        }
                        next.push(e);
                    }
                }
                envs = next;
            }
            for env in envs {
                let args = (0..p.width)
                    .map(|j| match r.head.args.get(j).copied().unwrap_or(Term::Const(0)) {
                        Term::Const(c) => c,
                        Term::Var(v) => env[v].expect("range-restricted rule"),
                    })
                    .collect();
                let f = Fact { rel: r.head.rel, args };
                if !known.contains(&f) {
                    new.push(f);
                }
            }
        }
        if new.is_empty() {
            return known;
        }
        known.extend(new);
    }
}

fn report(label: &str, edb: usize, prove: std::time::Duration, verify: std::time::Duration, bytes: usize) {
    eprintln!("{label}: edb_facts={edb} prove={prove:?} verify={verify:?} proof_bytes={bytes}");
}

/// The honest witness for `(edb, goal)` with its public goal replaced by `forged`, proved.
fn forge(c: &DatalogCircuit, edb: &[Fact], goal: &Fact, forged: &Fact) -> dsig_piop::ZkPiopProof {
    let mut w = c.witness(edb, goal).expect("honest witness");
    w.set("goal", "grel", vec![Fp::new(forged.rel), Fp::new(0)]).unwrap();
    for (j, &a) in forged.args.iter().enumerate() {
        w.set("goal", &format!("ga{j}"), vec![Fp::new(a), Fp::new(0)]).unwrap();
    }
    prove_zk(&w, &mut rng(), &mut Transcript::new(PROTOCOL)).expect("well-shaped witness").0
}

fn assert_proof_rejected(r: Result<(), DatalogVerifyError>, what: &str) {
    match r {
        Err(DatalogVerifyError::Proof(_)) => {}
        Err(DatalogVerifyError::Instance(e)) => panic!("{what}: rejected as an instance ({e}), not by the proof"),
        Ok(()) => panic!("{what}: accepted"),
    }
}

/// The builder refuses `goal` and the least model does not contain it.
fn assert_underivable(c: &DatalogCircuit, edb: &[Fact], goal: &Fact, what: &str) {
    assert!(!least_model(c.program(), edb).contains(goal), "{what}: the goal is in the least model");
    let e = c.prove(edb, goal, &mut rng()).err().unwrap_or_else(|| panic!("{what}: builder proved it"));
    assert_eq!(e, "goal not derivable within the row budget", "{what}");
}

// ---- context-free parse: S -> eps | ( S ) S ----

#[test]
fn horn_cfg_parse() {
    let cert = CfgCertificate::brackets();
    let c = cert.circuit();
    let good = [1, 1, 2, 1, 2, 2]; // (()())
    let bad = [1, 1, 2, 1, 2, 1]; // (()()(
    let t = Instant::now();
    let proof = cert.prove(&good, &mut rng()).expect("balanced");
    let tp = t.elapsed();
    let t = Instant::now();
    cert.verify(&good, &proof).expect("verifies");
    report("horn_cfg_brackets", 2 * good.len() + 1, tp, t.elapsed(), proof.to_bytes().len());

    assert_proof_rejected(cert.verify(&bad, &proof), "transfer to an unbalanced word");
    assert_proof_rejected(cert.verify(&good[..4], &proof), "transfer to a prefix");
    let (edb, goal) = cert.statement(&good).unwrap();
    let prefix_goal = c.program().fact("n0", &[0, 5]).unwrap();
    assert_proof_rejected(c.verify(&edb, &prefix_goal, &forge(c, &edb, &goal, &prefix_goal)), "forged prefix goal");
    let (bad_edb, bad_goal) = cert.statement(&bad).unwrap();
    assert_underivable(c, &bad_edb, &bad_goal, "unbalanced word");
    assert!(cert.statement(&[1, dsig_field::fp::P, 2]).is_err(), "a letter at p61 is refused");
}

// ---- CTL ----

/// Subformula indices of `ctlFixture`, pinned in `Dsig.Horn.CtlDescriptor`.
const EU_PQ: usize = 2;
const AX_NQ: usize = 4;
const EX_TT: usize = 6;
const AU_PQ: usize = 11;
const ROOT: usize = 12;

fn diamond() -> Kripke {
    // 0 -> 1, 2; 1 -> 3; 2 -> 3; 3 -> 3. p = 0 at worlds 0, 1, 2; q = 1 at world 3.
    Kripke {
        succs: vec![vec![1, 2], vec![3], vec![3], vec![3]],
        label: vec![vec![true, false], vec![true, false], vec![true, false], vec![false, true]],
    }
}

#[test]
fn horn_ctl_each_operator() {
    let cert = CtlCertificate::ctl_fixture();
    let c = cert.circuit();
    let m = diamond();
    for (sub, name) in [(EU_PQ, "EU"), (AX_NQ, "AX"), (EX_TT, "EX"), (AU_PQ, "AU"), (ROOT, "root")] {
        let t = Instant::now();
        let proof = cert.prove(&m, sub, 0, &mut rng()).unwrap_or_else(|e| panic!("{name}: {e}"));
        let tp = t.elapsed();
        let t = Instant::now();
        cert.verify(&m, sub, 0, &proof).unwrap_or_else(|e| panic!("{name}: {e:?}"));
        report(&format!("horn_ctl {name}"), cert.statement(&m, sub, 0).unwrap().0.len(), tp, t.elapsed(), proof.to_bytes().len());
    }
    // AX !q fails at world 1, whose only successor has q: the root proof does not transfer, a
    // forged goal is rejected, and the builder cannot derive it.
    let (edb, goal) = cert.statement(&m, ROOT, 0).unwrap();
    let ax1 = c.program().fact(&format!("s{AX_NQ}"), &[1]).unwrap();
    assert_proof_rejected(c.verify(&edb, &ax1, &forge(c, &edb, &goal, &ax1)), "forged AX at world 1");
    assert_underivable(c, &edb, &ax1, "AX !q at world 1");
}

#[test]
fn horn_ctl_ax_sees_every_successor() {
    let cert = CtlCertificate::ctl_fixture();
    // 0 -> 1, 3: AX !q fails at 0 because of its second successor only.
    let m = Kripke {
        succs: vec![vec![1, 3], vec![1], vec![2], vec![3]],
        label: vec![vec![true, false], vec![true, false], vec![true, false], vec![false, true]],
    };
    let (edb, goal) = cert.statement(&m, AX_NQ, 0).unwrap();
    assert_underivable(cert.circuit(), &edb, &goal, "AX !q with a q-successor at index 1");
}

#[test]
fn horn_ctl_au_needs_a_successor() {
    let cert = CtlCertificate::ctl_fixture();
    // world 0 is deadlocked with p and without q: A[p U q] fails there.
    let m = Kripke { succs: vec![vec![]], label: vec![vec![true, false]] };
    let (edb, goal) = cert.statement(&m, AU_PQ, 0).unwrap();
    assert_underivable(cert.circuit(), &edb, &goal, "AU at a deadlock");
    // q missing everywhere in the diamond: the root proof does not transfer.
    let mut no_q = diamond();
    no_q.label[3][1] = false;
    let proof = cert.prove(&diamond(), ROOT, 0, &mut rng()).unwrap();
    assert_proof_rejected(cert.verify(&no_q, ROOT, 0, &proof), "transfer to a structure without q");
}

// ---- e-graph: x+0=x, x*1=x, x+y=y+x, x*(y+z)=x*y+x*z ----

const PLUS: u64 = 1;
const TIMES: u64 = 2;

fn node(op: u64, a: u64, b: u64) -> ENode {
    ENode::Node { op, a, b }
}

#[test]
fn horn_egraph_plus_zero_under_congruence() {
    let cert = EgraphCertificate::ring();
    let c = cert.circuit();
    // 0 = a, 1 = b, 2 = 0, 3 = b + 0, 4 = a * (b + 0), 5 = a * b (`fixtureDag`)
    let dag = [ENode::Leaf(10), ENode::Leaf(11), ENode::Leaf(0), node(PLUS, 1, 2), node(TIMES, 0, 3), node(TIMES, 0, 1)];
    let t = Instant::now();
    let proof = cert.prove(&dag, 4, 5, &mut rng()).expect("equal");
    let tp = t.elapsed();
    let t = Instant::now();
    cert.verify(&dag, 4, 5, &proof).expect("verifies");
    report("horn_egraph a(b+0)=ab", dag.len(), tp, t.elapsed(), proof.to_bytes().len());

    assert_proof_rejected(cert.verify(&dag, 4, 1, &proof), "transfer to a(b+0) = b");
    let (edb, goal) = cert.statement(&dag, 4, 5).unwrap();
    let wrong = c.program().fact("eq", &[4, 1]).unwrap();
    assert_proof_rejected(c.verify(&edb, &wrong, &forge(c, &edb, &goal, &wrong)), "forged a(b+0) = b");
    assert_underivable(c, &edb, &wrong, "a(b+0) = b");

    assert!(cert.statement(&dag, 4, 6).is_err(), "an id outside the DAG is refused");
    let cyclic = [ENode::Leaf(10), node(PLUS, 0, 1)];
    assert!(cert.statement(&cyclic, 0, 1).is_err(), "a child that does not precede its parent is refused");
}

#[test]
fn horn_egraph_distributivity_and_commutativity() {
    let cert = EgraphCertificate::ring();
    // 0 = a, 1 = b, 2 = c, 3 = b + c, 4 = a(b + c), 5 = ab, 6 = ac, 7 = ab + ac, 8 = ac + ab
    let dag = [
        ENode::Leaf(10),
        ENode::Leaf(11),
        ENode::Leaf(12),
        node(PLUS, 1, 2),
        node(TIMES, 0, 3),
        node(TIMES, 0, 1),
        node(TIMES, 0, 2),
        node(PLUS, 5, 6),
        node(PLUS, 6, 5),
    ];
    let t = Instant::now();
    let proof = cert.prove(&dag, 4, 8, &mut rng()).expect("equal");
    let tp = t.elapsed();
    let t = Instant::now();
    cert.verify(&dag, 4, 8, &proof).expect("verifies");
    report("horn_egraph a(b+c)=ac+ab", dag.len(), tp, t.elapsed(), proof.to_bytes().len());
    // e-node 3 rewritten to c + b: equal terms, but the public DAG differs and the proof is bound to it
    let mut moved = dag;
    moved[3] = node(PLUS, 2, 1);
    assert_proof_rejected(cert.verify(&moved, 4, 8, &proof), "transfer to another DAG");
    let (edb, _) = cert.statement(&dag, 4, 5).unwrap();
    let ab = cert.circuit().program().fact("eq", &[4, 5]).unwrap();
    assert_underivable(cert.circuit(), &edb, &ab, "a(b+c) = ab");
}

// ---- invariants through the greatest-fixpoint descriptor: AG (p | q) & EG p & AX true ----

/// Subformula indices of `nuFixture`, pinned in `Dsig.Horn.CtlNuFixture`.
const AG_PQ: usize = 3;
const EG_P: usize = 5;
const AX_TT: usize = 7;
const NU_ROOT: usize = 9;

/// `EG p` by graph search, independent of the witness builder: repeatedly drop `p`-worlds with no
/// successor left; what remains has an infinite `p`-path.
fn eg_holds(m: &Kripke, w: usize) -> bool {
    let mut alive: Vec<bool> = m.label.iter().map(|l| l[0]).collect();
    loop {
        let next: Vec<bool> = (0..alive.len()).map(|x| alive[x] && m.succs[x].iter().any(|&u| alive[u as usize])).collect();
        if next == alive {
            return alive[w];
        }
        alive = next;
    }
}

fn nu_world() -> Kripke {
    // 0 -> 1, 2; 1 -> 3; 2 -> 3; 3 -> 3. p everywhere; q at 3 only.
    Kripke {
        succs: vec![vec![1, 2], vec![3], vec![3], vec![3]],
        label: vec![vec![true, false], vec![true, false], vec![true, false], vec![true, true]],
    }
}

#[test]
fn horn_ctl_nu_invariants() {
    let cert = NuCtlCertificate::nu_fixture();
    let c = cert.circuit();
    let m = nu_world();
    assert!(eg_holds(&m, 0));
    for (sub, name) in [(AG_PQ, "AG"), (EG_P, "EG"), (AX_TT, "AX"), (NU_ROOT, "root")] {
        let t = Instant::now();
        let proof = cert.prove(&m, sub, 0, &mut rng()).unwrap_or_else(|e| panic!("{name}: {e}"));
        let tp = t.elapsed();
        let t = Instant::now();
        cert.verify(&m, sub, 0, &proof).unwrap_or_else(|e| panic!("{name}: {e:?}"));
        report(&format!("horn_ctl_nu {name}"), cert.statement(&m, sub, 0).unwrap().0.len(), tp, t.elapsed(), proof.to_bytes().len());
    }
    // the least model of the EG rules is empty: the rank-bounded builder cannot certify the invariant
    let (edb, goal) = cert.statement(&m, EG_P, 0).unwrap();
    assert!(!least_model(c.program(), &edb).contains(&goal), "EG p is not a least-model fact");

    // world 3 loses p: every path from 0 ends in it, so EG p fails at 0, and so does the root
    let mut no_p = nu_world();
    no_p.label[3][0] = false;
    assert!(!eg_holds(&no_p, 0));
    let (edb, goal) = cert.statement(&no_p, EG_P, 0).unwrap();
    let e = build_gfp_witness(c.program(), &edb, &goal).err().expect("EG p refused");
    assert_eq!(e, "goal not in the greatest model");
    let proof = cert.prove(&m, NU_ROOT, 0, &mut rng()).unwrap();
    assert_proof_rejected(cert.verify(&no_p, NU_ROOT, 0, &proof), "transfer to a structure where EG p fails");
    // AG (p | q) fails once a reachable world has neither
    let mut bad = nu_world();
    bad.succs[3] = vec![4];
    bad.succs.push(vec![4]);
    bad.label.push(vec![false, false]);
    let (edb, goal) = cert.statement(&bad, AG_PQ, 0).unwrap();
    assert!(build_gfp_witness(c.program(), &edb, &goal).is_err(), "AG (p | q) refused");
    // forged: the honest root witness with its goal moved to `EG p` at world 4 (not a world of m)
    let (edb, _) = cert.statement(&m, NU_ROOT, 0).unwrap();
    let forged = c.program().fact(&format!("s{EG_P}"), &[4]).unwrap();
    let mut w = cert.witness(&m, NU_ROOT, 0).unwrap();
    w.set("goal", "grel", vec![Fp::new(forged.rel), Fp::new(0)]).unwrap();
    for (j, &a) in forged.args.iter().enumerate() {
        w.set("goal", &format!("ga{j}"), vec![Fp::new(a), Fp::new(0)]).unwrap();
    }
    let proof = prove_zk(&w, &mut rng(), &mut Transcript::new(PROTOCOL)).unwrap().0;
    assert_proof_rejected(c.verify(&edb, &forged, &proof), "forged EG at an absent world");
}

/// The circuit-level counterpart of `gfp_reading_of_eu_rules_accepts_unfounded_eu`: the least-fixpoint CTL program
/// under the rank-free descriptor accepts a self-justifying `E[p U q]` at a `p`-loop where `q`
/// never holds; the same witness against the real (rank-bounded) `horn_ctl` descriptor is rejected.
#[test]
fn rank_free_descriptor_accepts_unfounded_eu_rank_bounded_rejects() {
    const PIN: &str = "72d972fb4b1ec0966f07639ca84b7faea4fa091981b6eeeafe133eaa834ce978";
    let pins = include_str!("kat/horn_ctl_lfp_rules_rank_free.pins");
    assert!(pins.starts_with(PIN));
    let weak = load(
        include_bytes!("kat/horn_ctl_lfp_rules_rank_free.dsig.cbor"),
        include_str!("kat/horn_ctl_lfp_rules_rank_free.dlprog"),
        pins,
    )
    .expect("pinned horn_ctl_lfp_rules_rank_free");
    let real = CtlCertificate::ctl_fixture();
    let m = Kripke { succs: vec![vec![0]], label: vec![vec![true, false]] };
    let (edb, goal) = real.statement(&m, EU_PQ, 0).unwrap();
    assert!(!least_model(real.circuit().program(), &edb).contains(&goal), "E[p U q] is false at the loop");
    let (public, wit) = build_gfp_witness(weak.program(), &edb, &goal).expect("in the greatest model");
    let prove_on = |c: &DatalogCircuit| {
        let mut w = dsig_piop::Witness::new(c.descriptor());
        for (t, col, v) in public.iter().chain(&wit) {
            w.set(t, col, v.iter().map(|&x| Fp::new(x)).collect()).unwrap();
        }
        prove_zk(&w, &mut rng(), &mut Transcript::new(PROTOCOL)).unwrap().0
    };
    weak.verify(&edb, &goal, &prove_on(&weak)).expect("the rank-free descriptor accepts the false claim");
    assert_proof_rejected(real.circuit().verify(&edb, &goal, &prove_on(real.circuit())), "the rank-bounded descriptor");
}

/// Reference point in the same harness: `datalog_rbac`, a hand-written program through the same
/// descriptor (not a Horn translation).
#[test]
fn horn_reference_datalog_rbac() {
    let c = DatalogCircuit::rbac();
    let p = c.program();
    let edb = vec![
        p.fact("role", &[7, 1]).unwrap(),
        p.fact("inherits", &[1, 2]).unwrap(),
        p.fact("inherits", &[2, 3]).unwrap(),
        p.fact("grants", &[3, 42]).unwrap(),
        p.fact("grants", &[1, 5]).unwrap(),
    ];
    let goal = p.fact("allow", &[7, 42]).unwrap();
    let t = Instant::now();
    let proof = c.prove(&edb, &goal, &mut rng()).unwrap();
    let tp = t.elapsed();
    let t = Instant::now();
    c.verify(&edb, &goal, &proof).unwrap();
    report("reference datalog_rbac", edb.len(), tp, t.elapsed(), proof.to_bytes().len());
}

/// The gfp builder validates caller-built programs and bounds its enumeration.
#[test]
fn horn_gfp_builder_refuses_bad_programs() {
    let cert = NuCtlCertificate::nu_fixture();
    let mut p = cert.circuit().program().clone();
    let (edb, goal) = cert.statement(&nu_world(), NU_ROOT, 0).unwrap();
    p.log_rows = 64;
    assert!(build_gfp_witness(&p, &edb, &goal).is_err(), "log_rows 64");
    let mut p = cert.circuit().program().clone();
    p.rules[0].head.rel = 999;
    assert!(build_gfp_witness(&p, &edb, &goal).is_err(), "undeclared head relation");
    // an EDB larger than the circuit is refused before the model is computed
    let wide = Kripke { succs: (0..2048u64).map(|w| vec![w]).collect(), label: (0..2048).map(|_| vec![true, false]).collect() };
    let (edb, goal) = cert.statement(&wide, EG_P, 0).unwrap();
    let p = cert.circuit().program();
    let e = build_gfp_witness(p, &edb, &goal).err().expect("refused");
    assert!(e.contains("EDB facts"), "{e}");
}

/// `greatest_model` refuses to enumerate more than `2^20` candidate facts: `p(a, b, c, d)` over 40
/// values is 2.56M candidates. It also finds the goal's own values (`extra`), so a self-supporting
/// `q(7) :- q(7)` is in the model when 7 is the goal's value.
#[test]
fn horn_greatest_model_budget_and_goal_values() {
    let v = |i: usize| Term::Var(i);
    let wide = Program {
        width: 4,
        vars: 4,
        slots: 4,
        log_rows: 6,
        log_range: 5,
        relations: vec![("e".into(), 1), ("p".into(), 4)],
        rules: vec![Rule {
            head: Atom { rel: 2, args: vec![v(0), v(1), v(2), v(3)] },
            body: (0..4).map(|i| Atom { rel: 1, args: vec![v(i)] }).collect(),
        }],
    };
    let edb: Vec<Fact> = (1..=40).map(|x| Fact { rel: 1, args: vec![x, 0, 0, 0] }).collect();
    assert!(greatest_model(&wide, &edb, &[]).is_err(), "candidate budget");
    let selfloop = Program {
        width: 1,
        vars: 1,
        slots: 1,
        log_rows: 2,
        log_range: 2,
        relations: vec![("q".into(), 1)],
        rules: vec![Rule { head: Atom { rel: 1, args: vec![v(0)] }, body: vec![Atom { rel: 1, args: vec![v(0)] }] }],
    };
    let m = greatest_model(&selfloop, &[], &[7]).unwrap();
    assert!(m.contains_key(&Fact { rel: 1, args: vec![7] }));
    assert!(build_gfp_witness(&selfloop, &[], &Fact { rel: 1, args: vec![7] }).is_ok());
}

// ---- parity games ----

/// Zielonka's algorithm: the positions Eve wins (max-parity, Eve wins at Adam dead ends and loses
/// at her own). An independent solver to check the builder's refusals against.
fn zielonka(g: &Game, alive: &[bool]) -> Vec<bool> {
    let n = g.eve.len();
    if !alive.iter().any(|&a| a) {
        return vec![false; n];
    }
    let pmax = (0..n).filter(|&v| alive[v]).map(|v| g.prio[v]).max().unwrap();
    let player_eve = pmax % 2 == 0;
    // attractor of `target` for `eve` within `alive`
    let attr = |target: &[bool], eve: bool| -> Vec<bool> {
        let mut a = target.to_vec();
        loop {
            let mut changed = false;
            for v in 0..n {
                if !alive[v] || a[v] {
                    continue;
                }
                let succ: Vec<usize> = g.succs[v].iter().map(|&u| u as usize).filter(|&u| alive[u]).collect();
                let owner_is = g.eve[v] == eve;
                let pull = if owner_is { succ.iter().any(|&u| a[u]) } else { succ.iter().all(|&u| a[u]) };
                // a dead end (within `alive`) is lost by its owner
                let pull = pull || (succ.is_empty() && !owner_is);
                if pull {
                    a[v] = true;
                    changed = true;
                }
            }
            if !changed {
                return a;
            }
        }
    };
    // dead ends first: the owner of a position with no live successor loses it
    let dead = |eve: bool| -> Vec<bool> {
        (0..n).map(|v| alive[v] && g.eve[v] == eve && !g.succs[v].iter().any(|&u| alive[u as usize])).collect()
    };
    let adam_dead = dead(false);
    if adam_dead.iter().any(|&x| x) {
        let a = attr(&adam_dead, true);
        let rest: Vec<bool> = (0..n).map(|v| alive[v] && !a[v]).collect();
        let w = zielonka(g, &rest);
        return (0..n).map(|v| a[v] || w[v]).collect();
    }
    let eve_dead = dead(true);
    if eve_dead.iter().any(|&x| x) {
        let b = attr(&eve_dead, false);
        let rest: Vec<bool> = (0..n).map(|v| alive[v] && !b[v]).collect();
        return zielonka(g, &rest);
    }
    let top: Vec<bool> = (0..n).map(|v| alive[v] && g.prio[v] == pmax).collect();
    let a = attr(&top, player_eve);
    let rest: Vec<bool> = (0..n).map(|v| alive[v] && !a[v]).collect();
    let w_rest = zielonka(g, &rest);
    // the opponent's region in the rest
    let opp: Vec<bool> = (0..n).map(|v| rest[v] && (w_rest[v] != player_eve)).collect();
    if !opp.iter().any(|&x| x) {
        return (0..n).map(|v| alive[v] && player_eve).collect();
    }
    let b = attr(&opp, !player_eve);
    let rest2: Vec<bool> = (0..n).map(|v| alive[v] && !b[v]).collect();
    let w2 = zielonka(g, &rest2);
    (0..n).map(|v| if b[v] { !player_eve } else { rest2[v] && w2[v] }).collect()
}

fn eve_region(g: &Game) -> Vec<bool> {
    zielonka(g, &vec![true; g.eve.len()])
}

#[test]
fn parity_buchi_fair_loop() {
    let cert = ParityCertificate::d1();
    // Eve: 0 -> 1; 1 -> 0 or 2; 2 -> 2. Priority 2 at 1, 1 elsewhere: the 0-1 loop is fair, 2 is not.
    let g = Game { eve: vec![true; 3], prio: vec![1, 2, 1], succs: vec![vec![1], vec![0, 2], vec![2]] };
    assert_eq!(eve_region(&g), vec![true, true, false]);
    let t = Instant::now();
    let proof = cert.prove(&g, 3, 0, &mut rng()).expect("Eve wins from 0");
    let tp = t.elapsed();
    let t = Instant::now();
    cert.verify(&g, 3, 0, &proof).expect("verifies");
    report("parity d1 buchi", cert.statement(&g, 3, 0).unwrap().0.len(), tp, t.elapsed(), proof.to_bytes().len());
    // position 2 only loops at priority 1: refused by the builder, lost by Zielonka
    let (edb, goal) = cert.statement(&g, 3, 2).unwrap();
    assert_eq!(build_gfp_witness(cert.circuit().program(), &edb, &goal).err().as_deref(), Some("goal not in the greatest model"));
    assert_proof_rejected(cert.verify(&g, 3, 2, &proof), "transfer to the losing position");
    // making 1 unfair loses position 0 too
    let unfair = Game { prio: vec![1, 1, 1], ..Game { eve: g.eve.clone(), prio: vec![], succs: g.succs.clone() } };
    assert_eq!(eve_region(&unfair), vec![false, false, false]);
    assert_proof_rejected(cert.verify(&unfair, 3, 0, &proof), "transfer to a game without fair positions");
    // forged: the honest witness with its goal moved to position 2
    let (edb0, _) = cert.statement(&g, 3, 0).unwrap();
    let forged = cert.circuit().program().fact("eve_wins", &[2]).unwrap();
    let mut w = cert.witness(&g, 3, 0).unwrap();
    w.set("goal", "grel", vec![Fp::new(forged.rel), Fp::new(0)]).unwrap();
    for (j, &a) in forged.args.iter().enumerate() {
        w.set("goal", &format!("ga{j}"), vec![Fp::new(a), Fp::new(0)]).unwrap();
    }
    let p2 = prove_zk(&w, &mut rng(), &mut Transcript::new(PROTOCOL)).unwrap().0;
    assert_proof_rejected(cert.circuit().verify(&edb0, &forged, &p2), "forged eve_wins at a losing position");
}

#[test]
fn parity_d2_with_adam() {
    let cert = ParityCertificate::d2();
    // 0 (Eve, priority 3) -> 1 or 2; 1 (Adam, priority 4) -> 0; 2 (Eve, priority 1) -> 2;
    // 3 (Adam, priority 1) -> 0 or 2.
    // From 0 Eve goes to 1: plays 0 1 0 1 … see 3 and 4, and 4 wins. From 2 and 3 she loses.
    let g = Game {
        eve: vec![true, false, true, false],
        prio: vec![3, 4, 1, 1],
        succs: vec![vec![1, 2], vec![0], vec![2], vec![0, 2]],
    };
    assert_eq!(eve_region(&g), vec![true, true, false, false]);
    for v0 in [0u64, 1] {
        let t = Instant::now();
        let proof = cert.prove(&g, 2, v0, &mut rng()).unwrap_or_else(|e| panic!("Eve wins from {v0}: {e}"));
        let tp = t.elapsed();
        let t = Instant::now();
        cert.verify(&g, 2, v0, &proof).expect("verifies");
        report(&format!("parity d2 from {v0}"), cert.statement(&g, 2, v0).unwrap().0.len(), tp, t.elapsed(), proof.to_bytes().len());
    }
    for v0 in [2u64, 3] {
        let (edb, goal) = cert.statement(&g, 2, v0).unwrap();
        assert!(build_gfp_witness(cert.circuit().program(), &edb, &goal).is_err(), "Eve loses from {v0}");
    }
    // a rank table of size 1 cannot express the strict drop at priority 3: refused although Eve wins
    let (edb, goal) = cert.statement(&g, 1, 0).unwrap();
    assert!(build_gfp_witness(cert.circuit().program(), &edb, &goal).is_err(), "N = 1 is too small");
    assert!(cert.statement(&Game { prio: vec![5, 4, 1, 1], ..g }, 2, 0).is_err(), "priority 5 has no rules at d = 2");
}

#[test]
fn zielonka_agrees_on_small_games() {
    // sanity of the oracle itself on games with known winners
    let lose_loop = Game { eve: vec![true], prio: vec![1], succs: vec![vec![0]] };
    assert_eq!(eve_region(&lose_loop), vec![false]);
    let win_loop = Game { eve: vec![false], prio: vec![2], succs: vec![vec![0]] };
    assert_eq!(eve_region(&win_loop), vec![true]);
    let adam_dead_end = Game { eve: vec![false], prio: vec![1], succs: vec![vec![]] };
    assert_eq!(eve_region(&adam_dead_end), vec![true]);
    let eve_dead_end = Game { eve: vec![true], prio: vec![2], succs: vec![vec![]] };
    assert_eq!(eve_region(&eve_dead_end), vec![false]);
}

/// Statements refuse ids outside the game or structure, and a comparison table the circuit cannot
/// hold. The theorems' encodings (`gameEdb`, `kripkeEdb`) only name positions and worlds the Rust
/// values describe.
#[test]
fn statements_refuse_ids_outside_the_game() {
    let cert = ParityCertificate::d1();
    let g = Game { eve: vec![true; 2], prio: vec![1, 2], succs: vec![vec![1], vec![0]] };
    assert!(cert.statement(&g, 2, 0).is_ok());
    assert!(cert.statement(&g, 2, 2).is_err(), "goal position 2 of a 2-position game");
    let dangling = Game { succs: vec![vec![1], vec![5]], ..Game { eve: g.eve.clone(), prio: g.prio.clone(), succs: vec![] } };
    assert!(cert.statement(&dangling, 2, 0).is_err(), "successor 5 of a 2-position game");
    assert!(cert.statement(&g, 64, 0).is_err(), "a comparison table of 2080 rows in a 128-row circuit");
    let nu = NuCtlCertificate::nu_fixture();
    assert!(nu.statement(&nu_world(), NU_ROOT, 4).is_err(), "world 4 of a 4-world structure");
    let mut m = nu_world();
    m.succs[3] = vec![7];
    assert!(nu.statement(&m, NU_ROOT, 0).is_err(), "successor 7 of a 4-world structure");
}

/// "Letter 0 recurs" (`Dsig.Horn.Omega.gf0`): the state is the last letter read.
fn gf0() -> Dpa {
    Dpa { init: 0, step: vec![vec![0, 1], vec![0, 1]], prio: vec![2, 1] }
}

#[test]
fn ltl_all_paths_through_a_parity_automaton() {
    let cert = ParityCertificate::d1();
    let letters = [0u64, 1];
    // 0 <-> 1: every path alternates, so letter 0 recurs on all of them
    let alt = dpa_product(&[vec![1], vec![0]], &letters, &gf0()).unwrap();
    assert!(eve_region(&alt)[0]);
    let t = Instant::now();
    let proof = cert.prove(&alt, 3, 0, &mut rng()).expect("A GF 0 holds");
    let tp = t.elapsed();
    let t = Instant::now();
    cert.verify(&alt, 3, 0, &proof).expect("verifies");
    report("ltl A GF0 (alternating)", cert.statement(&alt, 3, 0).unwrap().0.len(), tp, t.elapsed(), proof.to_bytes().len());
    // forkLoop: 0 -> 0, 1 and 1 -> 1; the path 0 1 1 1 … never sees 0 again
    let fork = dpa_product(&[vec![0, 1], vec![1]], &letters, &gf0()).unwrap();
    assert!(!eve_region(&fork)[0], "Zielonka: Adam escapes to 1");
    let (edb, goal) = cert.statement(&fork, 3, 0).unwrap();
    assert!(build_gfp_witness(cert.circuit().program(), &edb, &goal).is_err(), "A GF 0 fails on forkLoop");
    assert_proof_rejected(cert.verify(&fork, 3, 0, &proof), "transfer to forkLoop");
}

#[test]
fn ltl_some_path_through_a_buchi_automaton() {
    let cert = ParityCertificate::d1();
    // Büchi automaton for "letter 1 recurs": state 1 (accepting) after reading 1
    let gf1 = Nba { init: 0, step: vec![vec![vec![0], vec![1]], vec![vec![0], vec![1]]], accepting: vec![false, true] };
    let letters = [0u64, 1];
    // forkLoop: the path 0 1 1 1 … satisfies "letter 1 recurs"
    let fork = nba_product(&[vec![0, 1], vec![1]], &letters, &gf1).unwrap();
    assert!(eve_region(&fork)[0]);
    let proof = cert.prove(&fork, 3, 0, &mut rng()).expect("E GF 1 holds");
    cert.verify(&fork, 3, 0, &proof).expect("verifies");
    // a self-loop at 0 only: no path sees 1
    let stay = nba_product(&[vec![0], vec![1]], &letters, &gf1).unwrap();
    assert!(!eve_region(&stay)[0]);
    let (edb, goal) = cert.statement(&stay, 3, 0).unwrap();
    assert!(build_gfp_witness(cert.circuit().program(), &edb, &goal).is_err(), "E GF 1 fails at a 0-loop");
    // an automaton whose transition leaves its states is refused
    let bad = Nba { init: 0, step: vec![vec![vec![2], vec![1]], vec![vec![0], vec![1]]], accepting: vec![false, true] };
    assert!(nba_product(&[vec![0, 1], vec![1]], &letters, &bad).is_err());
}

/// The products are the Lean ones position for position, and refuse successors outside the
/// structure (a huge id would otherwise wrap onto a real position).
#[test]
fn products_match_the_lean_construction() {
    // forkLoop with gf0: position w * 2 + q; from (w, q) to (u, step q (letter w))
    let g = dpa_product(&[vec![0, 1], vec![1]], &[0, 1], &gf0()).unwrap();
    assert_eq!(g.prio, vec![2, 1, 2, 1]);
    assert_eq!(g.succs, vec![vec![0, 2], vec![0, 2], vec![3], vec![3]]);
    assert!(g.eve.iter().all(|&e| !e));
    let wrap = Nba { init: 0, step: vec![vec![vec![0]], vec![vec![0]]], accepting: vec![true, true] };
    assert!(nba_product(&[vec![1u64 << 63]], &[0], &wrap).is_err(), "a successor that would wrap");
    assert!(dpa_product(&[vec![5]], &[0], &gf0()).is_err(), "successor 5 of a 1-world structure");
}

/// FG 1 needs a guess: the Büchi automaton stays in 0 on any letter and may move to the accepting
/// state 1 on a 1, which then only reads 1s.
#[test]
fn ltl_nondeterministic_guess_fg1() {
    let cert = ParityCertificate::d1();
    let fg1 = Nba {
        init: 0,
        step: vec![vec![vec![0], vec![0, 1]], vec![vec![], vec![1]]],
        accepting: vec![false, true],
    };
    // forkLoop: 0 1 1 1 … satisfies FG 1
    let fork = nba_product(&[vec![0, 1], vec![1]], &[0, 1], &fg1).unwrap();
    assert!(eve_region(&fork)[0]);
    let proof = cert.prove(&fork, 3, 0, &mut rng()).expect("E FG 1 on forkLoop");
    cert.verify(&fork, 3, 0, &proof).expect("verifies");
    // alternating 0 <-> 1: every path sees 0 again, FG 1 fails
    let alt = nba_product(&[vec![1], vec![0]], &[0, 1], &fg1).unwrap();
    assert!(!eve_region(&alt)[0]);
    let (edb, goal) = cert.statement(&alt, 3, 0).unwrap();
    assert!(build_gfp_witness(cert.circuit().program(), &edb, &goal).is_err(), "E FG 1 fails when alternating");
}

/// "The first letter is 0" separates reading the letter of the world left from the world entered:
/// from world 1 (letter 1) of 1 -> 0 -> 0 …, the first letter read is 1.
#[test]
fn ltl_first_letter_is_the_world_left() {
    let cert = ParityCertificate::d1();
    // state 0 = start, 1 = accept sink (priority 2), 2 = reject sink (priority 1)
    let first0 = Dpa { init: 0, step: vec![vec![1, 2], vec![1, 1], vec![2, 2]], prio: vec![1, 2, 1] };
    let succs = [vec![0], vec![0]];
    let letters = [0u64, 1];
    let g = dpa_product(&succs, &letters, &first0).unwrap();
    let win = eve_region(&g);
    assert!(win[0], "from world 0 the first letter is 0");
    assert!(!win[3], "from world 1 the first letter is 1 (reading the destination would say 0)");
    cert.verify(&g, 3, 0, &cert.prove(&g, 3, 0, &mut rng()).unwrap()).expect("A first-letter-0 from world 0");
    let (edb, goal) = cert.statement(&g, 3, 3).unwrap();
    assert!(build_gfp_witness(cert.circuit().program(), &edb, &goal).is_err(), "refused from world 1");
}
