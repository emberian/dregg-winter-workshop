// SPDX-License-Identifier: AGPL-3.0-or-later
//! `solana_squared` against L1 (`solana_squared_sbf.so` in LiteSVM): a treasury replaces its own verifier key by a `.zolean` proof,
//! and an instance's life. The runs are the program's own (`solana_squared::self_upgrade`, `solana_squared::lifecycle`); what
//! they left on L1 and in the ledger is checked here.
//!
//! Needs `scripts/emit-all panzk/zklean-vaultfloor panzk/solana-squared-l1` and the L1 program (`SOLANA_SQUARED_SBF_SO`).
//! `SSQ_ADMISSIONS` caches four committee certificates and the two transparent admission proofs checked by L1.

use std::path::PathBuf;
use std::sync::OnceLock;

use panzk_zkvm::solana_squared::self_upgrade::{Candidates, FUNDED, receiver, run_kept};
use panzk_zkvm::solana_squared::{lifecycle, vault};

dsig_field::huge_pages_allocator!();

fn root() -> PathBuf {
    std::env::var_os("WORKSHOP_ROOT").map_or_else(|| concat!(env!("CARGO_MANIFEST_DIR"), "/../../..").into(), Into::into)
}

fn artifacts() -> PathBuf {
    root().join("panzk/crates/panzk-zkvm/artifacts")
}

fn program() -> Vec<u8> {
    let so = std::env::var_os("SOLANA_SQUARED_SBF_SO")
        .map_or_else(|| root().join("dsig-v2/crates/solana-squared-sbf/target/deploy/solana_squared_sbf.so"), PathBuf::from);
    std::fs::read(&so).unwrap_or_else(|e| panic!("{}: {e}", so.display()))
}

fn cache() -> Option<PathBuf> {
    std::env::var_os("SSQ_ADMISSIONS").map(PathBuf::from)
}

fn candidates() -> &'static Candidates {
    // Both tests verify the same certificates independently. Prove them only once, even on a cold cache.
    static CANDIDATES: OnceLock<Candidates> = OnceLock::new();
    CANDIDATES.get_or_init(|| Candidates::load(&artifacts(), cache().as_deref()).unwrap())
}

#[test]
fn a_treasury_replaces_its_own_key() {
    let r = run_kept(&program(), &artifacts(), candidates(), cache().as_deref(), &mut |s| println!("{s}")).unwrap();
    let [made, upgraded, paid] = &r.steps[..] else { panic!("three batches: {:?}", r.steps) };
    assert_eq!((r.floor.unit, r.floor.count), (1_000, 20));
    assert_eq!(r.l1_state, r.l2_state);
    // The key changed, once, in the second batch; the floor never did.
    assert_ne!(r.keys[0], r.keys[1]);
    assert_eq!([made, upgraded, paid].map(|s| s.treasury.vk), [r.keys[0], r.keys[1], r.keys[1]]);
    for s in &r.steps {
        assert!(s.check_units > 0 && s.settle_units > 0);
        let floor = s.treasury.floor.expect("a floor");
        assert_eq!(floor[..32], r.floor_digest[..32]);
        // Lamports held and lamports released are what was put in (Lean `treasury_conserves`).
        assert_eq!(s.treasury.port.iter().map(|p| p.1).sum::<i128>() + s.released as i128, FUNDED as i128);
        assert_eq!(s.treasury.commitment[..32], vault::commitment(s.released)[..32]);
    }
    // The change of key, at the account's nonce 1, went to the first nonce of the next generation of one-time keys.
    let next = dsig_solana_wire::ledger_run::next_first(1).unwrap();
    assert_eq!([made, upgraded, paid].map(|s| (s.released, s.treasury.nonce)), [(3_000, 1), (3_000, next), (16_055, next + 1)]);
    assert_eq!([made, upgraded, paid].map(|s| s.claims), [2, 2, 1]);
    // L1 paid one amount under v1 and four under v2.
    assert_eq!(made.paid, [([0xA1; 32], 3_000)]);
    assert!(upgraded.paid.is_empty());
    assert_eq!(paid.paid, [([0xA2; 32], 5_000), ([0xA3; 32], 1_234), ([0xA4; 32], 4_321), ([0xA5; 32], 2_500)]);
    // Each refusal for its own reason.
    let why: Vec<&str> = r.refusals.iter().map(|f| f.why.as_str()).collect();
    let expected = [
        "the key's circuit has no such update",
        "the key's circuit has no such update",
        "claim 1: a proof of another floor or key",
        "claim 1: the circuit is not admitted for the floor",
        "claim 1: Statement(",
        "claim 1: Checked(\"Proof(",
        "claim 1: the circuit is not admitted for the floor",
        "claim 0: a key's consent",
        "claim 0: a proof under another key",
        "Header(\"account\")",
    ];
    assert_eq!(why.len(), expected.len(), "{why:#?}");
    for (w, e) in why.iter().zip(expected) {
        assert!(w.contains(e), "{w}\nnot {e}");
    }
}

/// The registry itself, with nothing around it: each certificate for the pair it is about and for no other.
#[test]
fn a_floor_admits_a_circuit_on_a_proof_about_both() {
    let c = candidates();
    let w = receiver(&artifacts()).unwrap();
    let mut r = w.floors.unwrap().into_inner();
    let not_proved = |r: &mut vault::FloorRegistry, floor: &vault::FloorSpec, vk, cert: &[u8]| r.admit(floor, vk, cert).is_err_and(|e| e.is_no_proof());
    let floor = c.v1.floor;
    assert_eq!(c.v2.floor, floor);
    assert_eq!((c.over.floor.unit, c.over.floor.count), (floor.unit, floor.count + 1));
    for cert in [&c.v1.cert, &c.v2.cert, &c.over.cert, &c.dead.cert] {
        assert!(not_proved(&mut r, &floor, &c.over.circuit, cert));
        assert!(not_proved(&mut r, &floor, &c.dead.circuit, cert));
    }
    assert!(not_proved(&mut r, &floor, &c.v2.circuit, &c.v1.cert));
    assert!(not_proved(&mut r, &c.over.floor, &c.v2.circuit, &c.v2.cert));
    // The dead circuit accepts no update, and the one that goes over does go over.
    assert!(c.dead.circuit.solve(0, 1).is_err());
    let cap = floor.cap() as u64;
    c.over.circuit.solve(7, 7 + cap + 1).unwrap();
    assert!(c.over.circuit.solve(7, 7 + cap + 2).is_err());
    let digest = |r: &vault::FloorRegistry, f| r.interface().floor_digest(f);
    let (f, lax) = (digest(&r, &floor), digest(&r, &c.over.floor));
    for x in [&c.v1, &c.v2, &c.over] {
        r.admit_statement(&x.statement, &x.cert).unwrap();
    }
    assert!(r.key(&f, &c.v1.circuit.digest()).is_some() && r.key(&f, &c.v2.circuit.digest()).is_some());
    assert!(r.key(&f, &c.over.circuit.digest()).is_none() && r.key(&lax, &c.over.circuit.digest()).is_some());
}

#[test]
fn an_instance_lives_on_l1() {
    let r = lifecycle::run(&program(), &root(), &mut |s| println!("{s}")).unwrap();
    assert_eq!(r.paid, [([0xAB; 32], 1_000_000_000), ([0xAC; 32], 1_000_000)]);
    assert_eq!(r.states.len(), 2);
    assert_eq!(r.proof_checks.len(), 3);
    // Three single-signer kernel messages, then two. The standalone Step batch has no fee.
    assert_eq!(r.fees, [15_000, 10_000, 0]);
    assert!(r.proof_checks.iter().all(|s| s.calls > 1 && s.units > 0));
    assert_ne!(r.states[0].0, r.states[1].0);
    assert!(r.light.0 > 0 && r.light.1 > 0);
    assert!(r.states.iter().all(|(l1, l2)| l1 == l2));
}
