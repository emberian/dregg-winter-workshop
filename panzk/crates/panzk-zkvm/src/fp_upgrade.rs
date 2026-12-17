//! Three-process recursive guest demo for the reflected UpgradeFloor proof.
//! The receiver uses the approved statement and registered books only.
use super::*;
use crate::zklean::ZkLeanTables;
use crate::zolean::{
    UPGRADE_FLOOR_HEAD_ID, UpgradeCode, ZoleanCert, ZoleanDomain, ZoleanEntryMode, ZoleanProof,
    ZoleanWitness, attach_upgrade_reflection, fold_bus_port_commits, upgrade_ctor_set,
    zklean_semvm_program, zolean_frontier,
};
use std::{fs, io::Write, path::PathBuf, time::Instant};

const BUDGET: DagPcdSecurityBudget = DagPcdSecurityBudget::ZERO_LOSS_128_1M;
const CMD: u64 = UpgradeCode::FLOOR_CODE.pack_cmd(true);
// Pin the approved upgrade fixture independently of every incoming receipt.
const ENV: BinDigest = [
    54, 121, 115, 40, 157, 3, 203, 132, 141, 217, 226, 107, 48, 47, 97, 40, 240, 99, 106, 91, 213,
    249, 86, 189, 202, 115, 114, 74, 168, 30, 155, 166, 98, 171, 173, 75, 154, 145, 121, 152, 7,
    169, 147, 123, 116, 18, 204, 14,
];
const GOAL: BinDigest = [
    59, 164, 126, 56, 113, 213, 12, 125, 73, 163, 169, 167, 172, 25, 62, 63, 253, 57, 235, 239,
    119, 191, 89, 99, 169, 81, 225, 75, 149, 63, 240, 11, 29, 1, 142, 63, 144, 70, 179, 21, 238,
    37, 190, 92, 157, 156, 205, 94,
];

fn location(name: &str) -> PathBuf {
    PathBuf::from(std::env::var_os("DWW_UPGRADE_DIR").unwrap()).join(name)
}
fn save(name: &str, bytes: &[u8]) {
    fs::File::create_new(location(name))
        .unwrap()
        .write_all(bytes)
        .unwrap();
}
fn frontier() -> ([u64; 4], [u64; 4]) {
    zolean_frontier(&ENV, fold_bus_port_commits(&[]), &GOAL, 1)
}
fn registry() -> FixedPointVerifier<'static> {
    assert_eq!(
        fixed_point_semvm_verifier_program().unwrap().name(),
        "fixed_point_with_upgrade_opening"
    );
    FixedPointVerifier::new(zklean_semvm_program()).unwrap()
}

#[test]
#[ignore = "produces the registered reflected zkLean child"]
fn produce() {
    let tables = ZkLeanTables::parse(include_str!("../artifacts/zklean_upgrade.zlwit")).unwrap();
    let (env, mut w) = ZoleanWitness::from_zlwit(&tables, &upgrade_ctor_set()).unwrap();
    attach_upgrade_reflection(&mut w, CMD, UPGRADE_FLOOR_HEAD_ID).unwrap();
    assert_eq!(
        UpgradeCode::from_cmd_effective(CMD),
        Some(UpgradeCode::NEW_CODE)
    );
    assert_eq!(env.env_root, ENV);
    assert_eq!(w.compute_goal_hash().unwrap(), GOAL);
    assert!(w.bus_ports.is_empty());
    let start = Instant::now();
    let cert =
        ZoleanCert::prove_zklean_zk(&env, &w, BUDGET.node_zk_profile().unwrap(), [17; 32]).unwrap();
    let bytes = cert.to_bytes();
    eprintln!(
        "reflected UpgradeFloor facts={} child={} B prove={:?}",
        w.facts.len(),
        bytes.len(),
        start.elapsed()
    );
    save("upgrade.zolean", &bytes);
    // The leaf grammar of `panzk-fp-pcs-emit --upgrade DIR grammar.txt`, from the recorder.
    let (exec, _) = w.execute(&env).unwrap();
    let ZoleanProof::Zk(proof) = &cert.proof else {
        panic!("expected a hiding certificate")
    };
    let grammar = zklean_semvm_program()
        .registered_grammar(&exec.statement, proof, BUDGET.node_zk_profile().unwrap())
        .unwrap();
    save("grammar.txt", grammar.as_bytes());
}

#[test]
#[ignore = "requires the child certificate and registered opening plans"]
fn wrap() {
    let verifier = registry();
    let bytes = fs::read(location("upgrade.zolean")).unwrap();
    let c = ZoleanCert::from_bytes(&bytes).unwrap();
    assert_eq!(c.to_bytes(), bytes);
    let leaf = zklean_semvm_program();
    assert_eq!(c.book_digest, *leaf.book_digest());
    assert_eq!(c.domain, ZoleanDomain::ZkLean);
    assert_eq!(
        c.entry_mode,
        ZoleanEntryMode::ReflectedUpgrade { cmd_word: CMD }
    );
    assert_eq!(
        (c.env_root, c.goal_expr_hash, c.entry_arg0),
        (ENV, GOAL, 10)
    );
    assert!(c.bus_port_commits.is_empty() && c.smooth_bucket.is_none());
    let ZoleanProof::Zk(proof) = c.proof else {
        panic!("expected a hiding certificate")
    };
    let (a, b) = frontier();
    let stmt = SemVmStatement {
        entry_region: 15,
        arg0: 10,
        arg1: CMD,
        pre_root: a,
        fuel_limit: c.fuel_limit,
        ret0: c.ret0,
        fuel_out: c.fuel_remaining,
        outcome: SemOutcome::Ok,
        settled_root: ts12([a[0], a[1], a[2], a[3], b[0], b[1], b[2], b[3]]),
        args: Vec::new(),
        outs: Vec::new(),
    };
    let child = FixedPointChildInput::Leaf {
        program: leaf,
        statement: &stmt,
        zk_proof: &proof,
        pre_state: a,
        post_state: b,
        vp_settled_root: None,
        twist_turn: None,
    };
    let (parent, _) =
        ClosedFixedPointRecursiveProver::prove_step_zk(leaf, BUDGET, true, &[child], &[], [33; 32])
            .unwrap();
    let receipt = verifier.encode_receipt(&parent).unwrap();
    eprintln!(
        "UpgradeFloor parent={} B groups={}",
        receipt.len(),
        parent.root_matrix_claims.len()
    );
    save("upgrade.fp", &receipt);
}

#[test]
#[ignore = "requires only the parent receipt and registered book"]
fn reopen() {
    let bytes = fs::read(location("upgrade.fp")).unwrap();
    let (a, b) = frontier();
    let start = Instant::now();
    let verifier = registry();
    let parent = verifier
        .verify_chain_receipt(&bytes, BUDGET, 1, a, b)
        .unwrap();
    eprintln!(
        "UpgradeFloor verified={} B cold={:?}",
        bytes.len(),
        start.elapsed()
    );
    assert_eq!(verifier.encode_receipt(&parent).unwrap(), bytes);
    let mut wrong = GOAL;
    wrong[47] ^= 1;
    for (pre, post) in [
        zolean_frontier(&ENV, fold_bus_port_commits(&[]), &wrong, 1),
        zolean_frontier(&ENV, fold_bus_port_commits(&[]), &GOAL, 0),
    ] {
        assert!(
            verifier
                .verify_chain_receipt(&bytes, BUDGET, 1, pre, post)
                .is_err()
        );
    }
}
