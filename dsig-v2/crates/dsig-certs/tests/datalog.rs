//! The Rust datalog witness builder against the Lean emitter, and the proof round trip.
//!
//! `kat_*` (no proving) compare every public and committed column of [`build_witness`] with the
//! canonical witness `Dsig.Emit.Datalog.buildDatalogWitness` wrote to `tests/kat/<name>.kat.txt`.
//! `prove_*` run the HVZK prover and verifier.

use dsig_certs::datalog::{DatalogCircuit, Fact, Program, build_witness, manifest_pin};
use dsig_field::rng::XofRng;
use std::collections::BTreeMap;

struct Kat {
    edb: Vec<Fact>,
    goal: Fact,
    columns: BTreeMap<(String, String, String), Vec<u64>>,
}

fn parse_kat(text: &str) -> Kat {
    let mut edb = Vec::new();
    let mut goal = None;
    let mut columns = BTreeMap::new();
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
                columns.insert((ws[0].to_string(), ws[1].to_string(), ws[2].to_string()), nums(&ws[3..]));
            }
            other => panic!("unexpected KAT line kind {other}"),
        }
    }
    Kat { edb, goal: goal.expect("goal line"), columns }
}

fn rust_columns(p: &Program, edb: &[Fact], goal: &Fact) -> BTreeMap<(String, String, String), Vec<u64>> {
    let (public, wit) = build_witness(p, edb, goal).expect("derivable");
    let tag = |k: &str, cols: Vec<(String, String, Vec<u64>)>| {
        cols.into_iter().map(move |(t, c, v)| ((k.to_string(), t, c), v)).collect::<Vec<_>>()
    };
    tag("pub", public).into_iter().chain(tag("wit", wit)).collect()
}

fn check_kat(manifest: &str, kat: &str) {
    let p = Program::from_manifest(manifest).expect("manifest");
    let k = parse_kat(kat);
    let ours = rust_columns(&p, &k.edb, &k.goal);
    assert_eq!(ours.keys().collect::<Vec<_>>(), k.columns.keys().collect::<Vec<_>>(), "same columns");
    for (key, lean) in &k.columns {
        assert_eq!(&ours[key], lean, "column {key:?}");
    }
}

#[test]
fn kat_path_matches_lean() {
    check_kat(include_str!("kat/datalog_path.dlprog"), include_str!("kat/datalog_path.kat.txt"));
}

#[test]
fn kat_rbac_matches_lean() {
    check_kat(include_str!("kat/datalog_rbac.dlprog"), include_str!("kat/datalog_rbac.kat.txt"));
}

fn rbac_instance(c: &DatalogCircuit) -> (Vec<Fact>, Fact) {
    let p = c.program();
    let edb = vec![
        p.fact("role", &[7, 1]).unwrap(),
        p.fact("inherits", &[1, 2]).unwrap(),
        p.fact("inherits", &[2, 3]).unwrap(),
        p.fact("grants", &[3, 42]).unwrap(),
        p.fact("grants", &[1, 5]).unwrap(),
    ];
    (edb, p.fact("allow", &[7, 42]).unwrap())
}

#[test]
fn kat_builder_rejects_underivable_goals() {
    let c = DatalogCircuit::rbac();
    let (edb, _) = rbac_instance(&c);
    let p = c.program();
    // user 7 never holds a role granting 43, and user 8 holds no role
    assert!(build_witness(p, &edb, &p.fact("allow", &[7, 43]).unwrap()).is_err());
    assert!(build_witness(p, &edb, &p.fact("allow", &[8, 42]).unwrap()).is_err());
    // dropping the second inheritance step loses the goal
    let cut: Vec<Fact> = edb.iter().filter(|f| **f != p.fact("inherits", &[2, 3]).unwrap()).cloned().collect();
    assert!(build_witness(p, &cut, &p.fact("allow", &[7, 42]).unwrap()).is_err());
}

#[test]
fn kat_pinned_circuits_load() {
    assert_eq!(DatalogCircuit::path().program().rules.len(), 2);
    assert_eq!(DatalogCircuit::rbac().program().relations.len(), 5);
}

/// The manifest pin binds the program: Rust's TurboSHAKE256 agrees with the pin Lean printed (the
/// pinned constructors would panic otherwise), and a manifest with its rules reordered, which has
/// the same shape, is refused.
#[test]
fn kat_manifest_is_pinned() {
    let text = include_str!("kat/datalog_path.dlprog");
    let lines: Vec<&str> = text.lines().collect();
    let rules: Vec<&str> = lines.iter().copied().filter(|l| l.starts_with("rule ")).collect();
    assert_eq!(rules.len(), 2);
    let swapped: String = lines
        .iter()
        .map(|l| if *l == rules[0] { rules[1] } else if *l == rules[1] { rules[0] } else { l })
        .map(|l| format!("{l}\n"))
        .collect();
    assert!(Program::from_manifest(&swapped).is_ok(), "the reordered manifest is well formed");
    let c = DatalogCircuit::path();
    let pin = manifest_pin(text);
    let desc = || dsig_certs::pinned::Pinned::DatalogPath.load();
    assert!(DatalogCircuit::load(desc(), text, &pin).is_ok());
    assert!(DatalogCircuit::load(desc(), &swapped, &pin).is_err(), "reordered rules");
    assert_eq!(c.program(), &Program::from_manifest(text).unwrap());
}

/// Values the field would reduce, padding past an atom's arity and relation `0` are refused before
/// any witness is built.
#[test]
fn kat_instance_outside_the_circuit_rejected() {
    let c = DatalogCircuit::path();
    let p = c.program();
    let big = dsig_field::fp::P + 2;
    assert!(p.fact("edge", &[1, big]).is_err());
    let edb = vec![p.fact("edge", &[1, 2]).unwrap()];
    let wrapped = Fact { rel: 2, args: vec![1, big] };
    assert!(build_witness(p, &edb, &wrapped).is_err(), "goal argument at or above p61");
    let zero_rel = Fact { rel: 0, args: vec![0, 0] };
    assert!(build_witness(p, &edb, &zero_rel).is_err(), "relation 0");
    let bad_edb = vec![Fact { rel: 1, args: vec![1, big] }];
    assert!(build_witness(p, &bad_edb, &p.fact("path", &[1, 2]).unwrap()).is_err(), "EDB argument at or above p61");
}

/// Prove `allow(7, 42)`, verify it, and check that the verifier rejects the same proof against a
/// different goal, an EDB missing the inheritance step it used, and an EDB with one fact changed.
#[test]
fn prove_rbac_round_trip_and_tamper() {
    let c = DatalogCircuit::rbac();
    let (edb, goal) = rbac_instance(&c);
    let p = c.program();
    let proof = c.prove(&edb, &goal, &mut XofRng::from_seed([7; 32])).expect("prove");
    c.verify(&edb, &goal, &proof).expect("honest proof verifies");
    assert!(c.verify(&edb, &p.fact("allow", &[7, 5]).unwrap(), &proof).is_err(), "other goal");
    let mut changed = edb.clone();
    changed[2] = p.fact("inherits", &[2, 4]).unwrap();
    assert!(c.verify(&changed, &goal, &proof).is_err(), "changed EDB fact");
    let cut: Vec<Fact> = edb[..2].iter().chain(&edb[3..]).cloned().collect();
    assert!(c.verify(&cut, &goal, &proof).is_err(), "EDB without inherits(2, 3)");
}

#[test]
fn prove_path_round_trip() {
    let c = DatalogCircuit::path();
    let p = c.program();
    let edb: Vec<Fact> = [[1, 2], [2, 3], [3, 4], [7, 7]].iter().map(|a| p.fact("edge", a).unwrap()).collect();
    let goal = p.fact("path", &[1, 4]).unwrap();
    let proof = c.prove(&edb, &goal, &mut XofRng::from_seed([1; 32])).expect("prove");
    c.verify(&edb, &goal, &proof).expect("honest proof verifies");
    assert!(c.verify(&edb, &p.fact("path", &[4, 1]).unwrap(), &proof).is_err(), "reversed goal");
}
