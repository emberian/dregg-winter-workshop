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
use dsig_certs::horn::{CfgCertificate, CtlCertificate, ENode, EgraphCertificate, Kripke, NuCtlCertificate, build_gfp_witness, load};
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

/// Subformula indices of `nuFixture`, pinned in `Dsig.Horn.CtlNuTeeth`.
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

/// The circuit-level tooth of `tooth_gfp_admits_unfounded_eu`: the least-fixpoint CTL program
/// under the rank-free descriptor accepts a self-justifying `E[p U q]` at a `p`-loop where `q`
/// never holds; the same witness against the real (rank-bounded) `horn_ctl` descriptor is rejected.
#[test]
fn horn_tooth_rank_free_descriptor_accepts_unfounded_eu() {
    let weak = load(
        include_bytes!("kat/horn_ctl_gfp_tooth.dsig.cbor"),
        include_str!("kat/horn_ctl_gfp_tooth.dlprog"),
        include_str!("kat/horn_ctl_gfp_tooth.pins"),
    )
    .expect("pinned tooth");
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
