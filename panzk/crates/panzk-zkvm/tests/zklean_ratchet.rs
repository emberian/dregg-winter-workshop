// SPDX-License-Identifier: AGPL-3.0-or-later
//! A treasury circuit replaced by a cheaper one on a `.zolean` proof that the two do the same ([`panzk_zkvm::ratchet_floor`]).
//!
//! The artifacts are written by `scripts/emit-all panzk/zklean-vaultfloor`.

use std::collections::BTreeSet;

use dsig_binfield::BinTarget;
use dsig_field::rng::XofRng;
use panzk_zkvm::floor_checker::{ZkLeanFace, floor_statement_goal_hash};
use panzk_zkvm::ratchet_floor::{Measure, RatchetError, RatchetGate, RatchetInterface};
use panzk_zkvm::vk_refine::{CircuitDesc, Gate, Wire, compile_circuit};
use panzk_zkvm::vk_registry::VkAdmitError;
use panzk_zkvm::zklean::{ZkLeanTables, parse_zlpub};
use panzk_zkvm::zolean::{HolographicEnv, ZoleanCert, ZoleanWitness};

dsig_field::huge_pages_allocator!();

fn text(name: &str) -> String {
    let dir = std::env::var("VKREFINE_ARTIFACTS").unwrap_or_else(|_| concat!(env!("CARGO_MANIFEST_DIR"), "/artifacts").into());
    std::fs::read_to_string(format!("{dir}/{name}")).unwrap_or_else(|e| panic!("{dir}/{name}: {e} (scripts/emit-all panzk/zklean-vaultfloor)"))
}

fn interface() -> RatchetInterface {
    RatchetInterface::new(&text("zklean_ratchet.zlface"), &text("zklean_ratchet.zlnames")).expect("the interface")
}

fn statement(stem: &str) -> Vec<u64> {
    parse_zlpub(&text(&format!("{stem}.zlpub"))).unwrap()
}

fn prove(gate: &RatchetGate, env: &HolographicEnv, stem: &str) -> Vec<u8> {
    let tables = ZkLeanTables::parse(&text(&format!("{stem}.zlwit"))).unwrap();
    assert_eq!(tables.pub_io, statement(stem));
    let wit = ZoleanWitness::from_zlwit_in_env(&tables, env, &BTreeSet::new()).expect("a witness over the interface");
    ZoleanCert::prove_zklean_zk(env, &wit, gate.profile(), [0x5a; 32]).expect("the proof").to_bytes()
}

#[test]
fn a_cheaper_circuit_that_does_the_same_is_put_in_force_and_no_other() {
    let (slow, fast) = interface().step_of_statement(&statement("zklean_ratchet_steps")).unwrap();
    let mut gate = RatchetGate::reduced_for_testing(interface(), slow.clone());
    let cert = prove(&gate, gate.interface().env(), "zklean_ratchet_steps");
    let (was, is) = (Measure::of(&slow), Measure::of(&fast));
    assert_eq!(was, Measure { cost: 12, steps: 8, reads: 8 });
    assert_eq!(is, Measure { cost: 3, steps: 2, reads: 2 });
    println!("{} constraints and {} words to {} and {}", slow.cost().constraints(), slow.cost().words, fast.cost().constraints(), fast.cost().words);

    // A circuit nothing satisfies is cheaper still. The statement about it is false, and the proof is of another.
    let dead = CircuitDesc { rows: 1, gates: vec![Gate::Add(Wire::Lit(1), Wire::Lit(0), Wire::Lit(0))] };
    assert!(Measure::of(&dead).ratchets(&was));
    assert!(matches!(gate.admit(dead, &cert), Err(RatchetError::Admit(VkAdmitError::Proof(_)))));
    // So is one that pays another amount.
    let mut other = fast.clone();
    other.gates[0] = Gate::Mul(Wire::Lit(1_000), Wire::Lit(21), Wire::Wit(0));
    assert!(matches!(gate.admit(other, &cert), Err(RatchetError::Admit(VkAdmitError::Proof(_)))));
    assert_eq!((gate.current(), gate.upgrades()), (&slow, 0));

    gate.admit_statement(&statement("zklean_ratchet_steps"), &cert).expect("the cheaper circuit");
    assert_eq!((gate.current(), gate.upgrades()), (&fast, 1));
    // The proof is about the circuit that was in force.
    assert!(matches!(gate.admit_statement(&statement("zklean_ratchet_steps"), &cert), Err(RatchetError::AnotherBase)));

    // Both pay 20 units of 1,000 lamports and nothing else; a proof under the circuit in force.
    for c in [&slow, &fast] {
        assert!(c.solve(7, 20_007).is_ok());
        assert!(c.solve(7, 20_008).is_err());
    }
    let key = compile_circuit(&[0; 50], gate.current()).unwrap();
    let w = fast.solve(7, 20_007).unwrap();
    let proof = key.prove(7, 20_007, &w, gate.profile(), &mut XofRng::from_seed([1; 32])).unwrap();
    key.verify(7, 20_007, gate.profile(), &proof).unwrap();
}

#[test]
fn the_way_back_to_more_rows_is_not_taken() {
    // A genuine proof that the four rows do what the one does, of the statement without the costs.
    let weak = ZkLeanFace::parse(&text("zklean_ratchet_weak.zlface")).unwrap();
    let weak_env = weak.holographic_env(&BTreeSet::new()).unwrap();
    let words = statement("zklean_ratchet_regress_weak");
    let (slow, fast) = interface().step_of_statement(&statement("zklean_ratchet_steps")).unwrap();
    let mut gate = RatchetGate::reduced_for_testing(interface(), fast.clone());
    let cert = prove(&gate, &weak_env, "zklean_ratchet_regress_weak");
    let goal = floor_statement_goal_hash(weak.head, &weak.statement_code_pub(&words).unwrap(), &BTreeSet::new()).unwrap();
    ZoleanCert::from_bytes(&cert).unwrap().verify_closed(&weak_env.env_root, &goal, gate.profile(), BinTarget::Qrom128).expect("it is a proof");

    assert!(gate.admit_statement(&words, &cert).is_err(), "a statement over another interface");
    assert!(matches!(gate.admit(slow.clone(), &cert), Err(RatchetError::Regresses { .. })));
    // Nor is it a proof of the statement with the costs, whoever does the counting.
    let goal = gate.interface().goal(&fast, &slow).unwrap();
    let c = ZoleanCert::from_bytes(&cert).unwrap();
    assert!(c.verify_closed(&gate.interface().env().env_root, &goal, gate.profile(), BinTarget::Qrom128).is_err());
    assert!(RatchetInterface::new(&text("zklean_ratchet_weak.zlface"), &text("zklean_ratchet_weak.zlnames")).is_err());
    assert_eq!((gate.current(), gate.upgrades()), (&fast, 0));
}
