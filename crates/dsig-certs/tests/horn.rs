//! The Horn layer (`lean/Dsig/Horn`) end to end: a context-free parse, a CTL property and an
//! e-graph equality, each compiled by Lean to the generic `datalog` descriptor
//! (`lean/scripts/HornFixtures.lean`), proved and verified here, and refused or rejected on a
//! tampered instance.
//!
//! The Lean theorems these instances rest on: `Dsig.Horn.Cfg.cfgDescriptor_sound`,
//! `Dsig.Horn.Ctl.ctlDescriptor_sound`, `Dsig.Horn.Congruence.egraphDescriptor_sound`. Each
//! takes the public EDB rows to be (a subset of) the honest encoding the functions below build.
//!
//! These tests prove; run them on a build box (`--release`, `-C target-cpu=native`).

use dsig_certs::datalog::{DatalogCircuit, Fact};
use dsig_certs::pinned::load_user;
use dsig_field::rng::XofRng;
use std::time::Instant;

fn hex32(s: &str) -> [u8; 32] {
    let mut out = [0u8; 32];
    assert_eq!(s.len(), 64, "pin length");
    for (i, b) in out.iter_mut().enumerate() {
        *b = u8::from_str_radix(&s[2 * i..2 * i + 2], 16).expect("hex");
    }
    out
}

fn load(cbor: &[u8], manifest: &str, pins: &str) -> DatalogCircuit {
    let mut it = pins.split_whitespace();
    let dpin = hex32(it.next().expect("descriptor pin"));
    let mpin = hex32(it.next().expect("manifest pin"));
    DatalogCircuit::load(load_user(cbor, &dpin).expect("descriptor under its pin"), manifest, &mpin)
        .expect("manifest under its pin")
}

fn rng() -> XofRng {
    XofRng::from_seed([7; 32])
}

/// Prove, verify and report the cost.
fn prove_verify(label: &str, c: &DatalogCircuit, edb: &[Fact], goal: &Fact) -> dsig_piop::ZkPiopProof {
    let t = Instant::now();
    let proof = c.prove(edb, goal, &mut rng()).expect("derivable");
    let tp = t.elapsed();
    let t = Instant::now();
    c.verify(edb, goal, &proof).expect("verifies");
    let tv = t.elapsed();
    eprintln!(
        "{label}: edb_facts={} prove={tp:?} verify={tv:?} proof_bytes={}",
        edb.len(),
        proof.to_bytes().len()
    );
    proof
}

// ---- context-free parse: S -> eps | ( S ) S ----

fn cfg() -> DatalogCircuit {
    load(
        include_bytes!("kat/horn_cfg_brackets.dsig.cbor"),
        include_str!("kat/horn_cfg_brackets.dlprog"),
        include_str!("kat/horn_cfg_brackets.pins"),
    )
}

/// `wordEdb`: `tok(i, w[i], i + 1)` then `pos(i)` for `i <= |w|`.
fn word_edb(c: &DatalogCircuit, w: &[u64]) -> Vec<Fact> {
    let p = c.program();
    let n = w.len() as u64;
    let mut edb: Vec<Fact> = (0..n).map(|i| p.fact("tok", &[i, w[i as usize], i + 1]).unwrap()).collect();
    edb.extend((0..=n).map(|i| p.fact("pos", &[i]).unwrap()));
    edb
}

#[test]
fn horn_cfg_parse_proves_and_tampered_word_fails() {
    let c = cfg();
    let good = [1, 1, 2, 1, 2, 2]; // (()())
    let bad = [1, 1, 2, 1, 2, 1]; // (()()(
    let goal = c.program().fact("n0", &[0, 6]).unwrap();
    let proof = prove_verify("horn_cfg_brackets", &c, &word_edb(&c, &good), &goal);
    assert!(c.verify(&word_edb(&c, &bad), &goal, &proof).is_err(), "proof transferred to another word");
    assert!(c.prove(&word_edb(&c, &bad), &goal, &mut rng()).is_err(), "builder parsed an unbalanced word");
    let short = c.program().fact("n0", &[0, 5]).unwrap();
    assert!(c.verify(&word_edb(&c, &good), &short, &proof).is_err(), "proof transferred to a prefix");
}

// ---- CTL: (E[p U q] & AX !q & EX true) | A[p U q] at world 0 ----

fn ctl() -> DatalogCircuit {
    load(
        include_bytes!("kat/horn_ctl.dsig.cbor"),
        include_str!("kat/horn_ctl.dlprog"),
        include_str!("kat/horn_ctl.pins"),
    )
}

/// `kripkeEdb`: per world, `lab`/`nlab` for each proposition, `edge(w, k, k + 1, u)`, `deg(w, d)`.
fn kripke_edb(c: &DatalogCircuit, succs: &[Vec<u64>], label: &dyn Fn(u64, u64) -> bool, props: u64) -> Vec<Fact> {
    let p = c.program();
    let mut edb = Vec::new();
    for (w, ss) in succs.iter().enumerate() {
        let w = w as u64;
        for q in 0..props {
            edb.push(p.fact(if label(w, q) { "lab" } else { "nlab" }, &[w, q]).unwrap());
        }
        for (k, &u) in ss.iter().enumerate() {
            edb.push(p.fact("edge", &[w, k as u64, k as u64 + 1, u]).unwrap());
        }
        edb.push(p.fact("deg", &[w, ss.len() as u64]).unwrap());
    }
    edb
}

#[test]
fn horn_ctl_property_proves_and_tampered_structure_fails() {
    let c = ctl();
    // 0 -> 1, 2; 1 -> 3; 2 -> 3; 3 -> 3. p = 0 at worlds 0, 1, 2; q = 1 at world 3.
    let succs = vec![vec![1, 2], vec![3], vec![3], vec![3]];
    let honest = |w: u64, q: u64| if q == 0 { w < 3 } else { w == 3 };
    let no_q = |w: u64, q: u64| q == 0 && w < 3;
    // The formula is subformula 12 of 13 (`subs ctlFixture`, postorder).
    let goal = c.program().fact("s12", &[0]).unwrap();
    let edb = kripke_edb(&c, &succs, &honest, 2);
    let proof = prove_verify("horn_ctl", &c, &edb, &goal);
    let tampered = kripke_edb(&c, &succs, &no_q, 2);
    assert!(c.verify(&tampered, &goal, &proof).is_err(), "proof transferred to another structure");
    assert!(c.prove(&tampered, &goal, &mut rng()).is_err(), "builder proved a false property");
}

// ---- e-graph: equalities modulo x+0=x, x*1=x, x+y=y+x, x*(y+z)=x*y+x*z ----

fn egraph() -> DatalogCircuit {
    load(
        include_bytes!("kat/horn_egraph_ring.dsig.cbor"),
        include_str!("kat/horn_egraph_ring.dlprog"),
        include_str!("kat/horn_egraph_ring.pins"),
    )
}

enum N {
    Leaf(u64),
    Node(u64, u64, u64),
}

/// `dagEdb`: e-node `i` is `nodes[i]`.
fn dag_edb(c: &DatalogCircuit, nodes: &[N]) -> Vec<Fact> {
    let p = c.program();
    nodes
        .iter()
        .enumerate()
        .map(|(i, n)| match *n {
            N::Leaf(v) => p.fact("leaf", &[i as u64, v]).unwrap(),
            N::Node(op, a, b) => p.fact("node", &[i as u64, op, a, b]).unwrap(),
        })
        .collect()
}

const PLUS: u64 = 1;
const TIMES: u64 = 2;

#[test]
fn horn_egraph_fixture_proves_and_wrong_goal_fails() {
    let c = egraph();
    // 0 = a, 1 = b, 2 = 0, 3 = b + 0, 4 = a * (b + 0), 5 = a * b (`fixtureDag`)
    let dag = [N::Leaf(10), N::Leaf(11), N::Leaf(0), N::Node(PLUS, 1, 2), N::Node(TIMES, 0, 3), N::Node(TIMES, 0, 1)];
    let edb = dag_edb(&c, &dag);
    let p = c.program();
    let goal = p.fact("eq", &[4, 5]).unwrap();
    let proof = prove_verify("horn_egraph_ring a(b+0)=ab", &c, &edb, &goal);
    let wrong = p.fact("eq", &[4, 1]).unwrap(); // a * (b + 0) = b
    assert!(c.verify(&edb, &wrong, &proof).is_err(), "proof transferred to another equation");
    assert!(c.prove(&edb, &wrong, &mut rng()).is_err(), "builder proved a false equation");
}

#[test]
fn horn_egraph_distributivity_and_commutativity() {
    let c = egraph();
    // 0 = a, 1 = b, 2 = c, 3 = b + c, 4 = a(b + c), 5 = ab, 6 = ac, 7 = ab + ac, 8 = ac + ab
    let dag = [
        N::Leaf(10),
        N::Leaf(11),
        N::Leaf(12),
        N::Node(PLUS, 1, 2),
        N::Node(TIMES, 0, 3),
        N::Node(TIMES, 0, 1),
        N::Node(TIMES, 0, 2),
        N::Node(PLUS, 5, 6),
        N::Node(PLUS, 6, 5),
    ];
    let edb = dag_edb(&c, &dag);
    let p = c.program();
    let goal = p.fact("eq", &[4, 8]).unwrap();
    let proof = prove_verify("horn_egraph_ring a(b+c)=ac+ab", &c, &edb, &goal);
    // Swapping the leaves `b` and `c` in node 3 still makes `a(c+b)`, equal by commutativity: the
    // proof must not transfer to that DAG anyway (the e-nodes are public).
    let mut moved = dag_edb(&c, &dag);
    moved[3] = p.fact("node", &[3, PLUS, 2, 1]).unwrap();
    assert!(c.verify(&moved, &goal, &proof).is_err(), "proof transferred to another DAG");
    // a(b + c) = ab is false in the ring
    let wrong = p.fact("eq", &[4, 5]).unwrap();
    assert!(c.prove(&edb, &wrong, &mut rng()).is_err(), "builder proved a false equation");
}
