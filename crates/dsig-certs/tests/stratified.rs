//! The Rust stratified witness builder against the Lean emitter, and the proof round trip.
//!
//! `kat_*` (no proving) compare every public and committed column of [`build_witness`] with
//! `Dsig.Emit.Strat.buildStratWitness` as written to `tests/kat/strat_guard.kat.txt`.
//! `prove_*` run the HVZK prover and verifier.

use dsig_certs::datalog::Fact;
use dsig_certs::stratified::{Program, StratCircuit, build_witness, manifest_pin};
use dsig_field::rng::XofRng;
use std::collections::BTreeMap;

type Cols = BTreeMap<(String, String, String), Vec<u64>>;

fn parse_kat(text: &str) -> (Vec<Fact>, Fact, Cols) {
    let mut edb = Vec::new();
    let mut goal = None;
    let mut cols = BTreeMap::new();
    for line in text.lines() {
        let ws: Vec<&str> = line.split_whitespace().collect();
        let nums = |xs: &[&str]| xs.iter().map(|x| x.parse::<u64>().expect("number")).collect::<Vec<_>>();
        match ws[0] {
            "edb" | "goal" => {
                let v = nums(&ws[1..]);
                let f = Fact { rel: v[0], args: v[1..].to_vec() };
                if ws[0] == "edb" { edb.push(f) } else { goal = Some(f) }
            }
            "pub" | "wit" => {
                cols.insert((ws[0].to_string(), ws[1].to_string(), ws[2].to_string()), nums(&ws[3..]));
            }
            other => panic!("unexpected KAT line kind {other}"),
        }
    }
    (edb, goal.expect("goal line"), cols)
}

fn check_kat(manifest: &str, kat: &str) {
    let p = Program::from_manifest(manifest).expect("manifest");
    let (edb, goal, lean) = parse_kat(kat);
    let (public, wit) = build_witness(&p, &edb, &goal).expect("allowed");
    let mut ours: Cols = BTreeMap::new();
    for (k, cols) in [("pub", public), ("wit", wit)] {
        for (t, c, v) in cols {
            ours.insert((k.to_string(), t, c), v);
        }
    }
    assert_eq!(ours.keys().collect::<Vec<_>>(), lean.keys().collect::<Vec<_>>(), "same columns");
    for (key, v) in &lean {
        assert_eq!(&ours[key], v, "column {key:?}");
    }
}

#[test]
fn kat_guard_matches_lean() {
    check_kat(include_str!("kat/strat_guard.slprog"), include_str!("kat/strat_guard.kat.txt"));
}

#[test]
fn kat_policy_tool_matches_lean() {
    check_kat(include_str!("kat/policy_tool.slprog"), include_str!("kat/policy_tool.kat.txt"));
}

/// The tool policy's request facts, built by relation and constant names.
fn tool_instance(c: &StratCircuit) -> (Vec<Fact>, Fact) {
    let p = c.program();
    let k = |n: &str| p.constant(n).expect("named constant");
    let (assistant, read_file, payroll, ops) = (k("assistant"), k("read_file"), k("payroll"), k("ops"));
    let edb = vec![
        p.fact("call", &[assistant, read_file, payroll]).unwrap(),
        p.fact("member", &[assistant, ops]).unwrap(),
        p.fact("team_grant", &[ops, read_file]).unwrap(),
        p.fact("sensitive", &[payroll]).unwrap(),
        p.fact("approved", &[assistant, payroll]).unwrap(),
    ];
    (edb, p.fact("permitted", &[assistant, read_file, payroll]).unwrap())
}

/// The approval lifts the sensitive-resource deny; quarantine denies regardless; no grant, no allow.
#[test]
fn kat_policy_tool_decisions() {
    let c = StratCircuit::policy_tool();
    let p = c.program();
    let (edb, goal) = tool_instance(&c);
    assert!(build_witness(p, &edb, &goal).is_ok());
    assert!(build_witness(p, &edb[..4], &goal).is_err(), "unapproved access to a sensitive resource");
    let mut q = edb.clone();
    q.push(p.fact("quarantined", &[p.constant("assistant").unwrap()]).unwrap());
    assert!(build_witness(p, &q, &goal).is_err(), "quarantined agent");
    let no_team: Vec<Fact> = edb.iter().filter(|f| f.rel != 4).cloned().collect();
    assert!(build_witness(p, &no_team, &goal).is_err(), "no grant");
}

/// Prove the call, verify it, and check the verifier rejects the same proof without the approval,
/// with the agent quarantined, and for a different tool.
#[test]
fn prove_policy_tool_round_trip_and_tamper() {
    let c = StratCircuit::policy_tool();
    let p = c.program();
    let (edb, goal) = tool_instance(&c);
    let proof = c.prove(&edb, &goal, &mut XofRng::from_seed([9; 32])).expect("prove");
    c.verify(&edb, &goal, &proof).expect("honest proof verifies");
    assert!(c.verify(&edb[..4], &goal, &proof).is_err(), "approval removed");
    let mut q = edb.clone();
    q.push(p.fact("quarantined", &[p.constant("assistant").unwrap()]).unwrap());
    assert!(c.verify(&q, &goal, &proof).is_err(), "quarantined");
    let k = |n: &str| p.constant(n).unwrap();
    let other = p.fact("permitted", &[k("assistant"), k("send_email"), k("payroll")]).unwrap();
    assert!(c.verify(&edb, &other, &proof).is_err(), "other tool");
}

fn guard_instance(c: &StratCircuit) -> (Vec<Fact>, Fact) {
    let p = c.program();
    let edb = vec![p.fact("role", &[1, 2]).unwrap(), p.fact("grants", &[2, 3]).unwrap(), p.fact("request", &[1, 3]).unwrap()];
    (edb, p.fact("allow", &[1, 3]).unwrap())
}

/// The deny rule fires for a blocked user, so `allow(1, 3)` leaves the perfect model; a request
/// for an action the role does not grant is never allowed.
#[test]
fn kat_builder_refuses_denied_requests() {
    let c = StratCircuit::guard();
    let p = c.program();
    let (mut edb, goal) = guard_instance(&c);
    assert!(build_witness(p, &edb, &goal).is_ok());
    assert!(build_witness(p, &edb, &p.fact("allow", &[1, 2]).unwrap()).is_err(), "action not granted");
    edb.push(p.fact("blocked", &[1]).unwrap());
    assert!(build_witness(p, &edb, &goal).is_err(), "blocked user");
    assert!(build_witness(p, &edb, &p.fact("deny", &[1, 3]).unwrap()).is_ok(), "the deny is in the model");
    assert!(p.fact("role", &[1, 4]).is_err(), "outside the domain [0, 4)");
    let mut forged = edb.clone();
    forged.push(p.fact("deny", &[1, 3]).unwrap());
    assert!(build_witness(p, &forged, &p.fact("deny", &[1, 3]).unwrap()).is_err(), "a defined relation as EDB");
}

#[test]
fn kat_manifest_is_pinned() {
    let text = include_str!("kat/strat_guard.slprog");
    let lines: Vec<&str> = text.lines().collect();
    let clauses: Vec<&str> = lines.iter().copied().filter(|l| l.starts_with("clause ")).collect();
    let swapped: String = lines
        .iter()
        .map(|l| if *l == clauses[0] { clauses[1] } else if *l == clauses[1] { clauses[0] } else { l })
        .map(|l| format!("{l}\n"))
        .collect();
    assert!(Program::from_manifest(&swapped).is_ok(), "the reordered manifest is well formed");
    let desc = || dsig_certs::pinned::Pinned::StratGuard.load();
    assert!(StratCircuit::load(desc(), text, &manifest_pin(text)).is_ok());
    assert!(StratCircuit::load(desc(), &swapped, &manifest_pin(text)).is_err(), "reordered clauses");
}

/// Prove `allow(1, 3)`, verify it, and check the verifier rejects the same proof once `blocked(1)`
/// is in the EDB, without `role(1, 2)`, and for another goal.
#[test]
fn prove_guard_round_trip_and_tamper() {
    let c = StratCircuit::guard();
    let p = c.program();
    let (edb, goal) = guard_instance(&c);
    let proof = c.prove(&edb, &goal, &mut XofRng::from_seed([5; 32])).expect("prove");
    c.verify(&edb, &goal, &proof).expect("honest proof verifies");
    let mut blocked = edb.clone();
    blocked.push(p.fact("blocked", &[1]).unwrap());
    assert!(c.verify(&blocked, &goal, &proof).is_err(), "blocked(1) added");
    assert!(c.verify(&edb[1..], &goal, &proof).is_err(), "role(1, 2) removed");
    assert!(c.verify(&edb, &p.fact("allow", &[1, 2]).unwrap(), &proof).is_err(), "other goal");
}
