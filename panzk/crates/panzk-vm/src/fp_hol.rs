//! One registered parent for two independently issued proofs under a
//! shared HOL theory. The public result is an ordered pair of sequents.
use super::*;
use crate::zolean::{
    ZoleanCert, ZoleanDomain, ZoleanEntryMode, ZoleanProof, fold_bus_port_commits,
    zkhol_semvm_program, zolean_frontier,
};
use std::{fs, io::Write, path::PathBuf, time::Instant};
const BUDGET: DagPcdSecurityBudget = DagPcdSecurityBudget::ZERO_LOSS_128_1M;
// From the pinned OpenTheory article and independent typed target
// construction in examples/math_support/prime.rs. Never read these from a proof.
const THEORY: BinDigest = [
    8, 227, 127, 159, 211, 206, 60, 64, 227, 7, 50, 229, 118, 180, 141, 198, 79, 30, 1, 104, 9,
    140, 130, 238, 45, 174, 28, 36, 55, 59, 183, 164, 197, 24, 167, 227, 91, 21, 3, 69, 2, 109, 89,
    203, 22, 121, 243, 110,
];
const GOALS: [BinDigest; 2] = [
    [
        129, 144, 228, 32, 56, 144, 103, 28, 27, 186, 222, 101, 160, 240, 63, 129, 197, 97, 52,
        138, 123, 87, 43, 51, 214, 59, 13, 199, 233, 148, 220, 6, 45, 81, 133, 145, 170, 194, 64,
        64, 191, 84, 117, 54, 255, 13, 65, 225,
    ],
    [
        49, 110, 123, 217, 48, 154, 27, 132, 30, 28, 33, 55, 239, 168, 51, 55, 196, 28, 39, 100,
        26, 82, 184, 214, 226, 99, 112, 239, 135, 69, 57, 114, 231, 6, 85, 187, 106, 151, 100, 116,
        201, 188, 71, 155, 129, 197, 221, 243,
    ],
];
const BOUNDS: [u32; 2] = [2026, 2033];

fn location(name: &str) -> PathBuf {
    PathBuf::from(std::env::var_os("DWW_HOL_DIR").unwrap()).join(name)
}
fn registry() -> FixedPointVerifier<'static> {
    assert_eq!(
        fixed_point_semvm_verifier_program().unwrap().name(),
        "fixed_point_with_hol_pair"
    );
    FixedPointVerifier::new(zkhol_semvm_program()).unwrap()
}
fn join(a: [u64; 4], b: [u64; 4]) -> [u64; 4] {
    ts12([a[0], a[1], a[2], a[3], b[0], b[1], b[2], b[3]])
}
fn frontier(goal: &BinDigest) -> ([u64; 4], [u64; 4]) {
    zolean_frontier(&THEORY, fold_bus_port_commits(&[]), goal, 0)
}

/// The registered HOL proof for bound `n`: its statement, proof, post state, goal and size.
fn input(n: u32) -> (SemVmStatement, SemVmZkProof, [u64; 4], BinDigest, usize) {
    let leaf = zkhol_semvm_program();
    let bytes = fs::read(location(&format!("{n}.zolean"))).unwrap();
    let c = ZoleanCert::from_bytes(&bytes).unwrap();
    assert_eq!(c.to_bytes(), bytes);
    assert_eq!(c.book_digest, *leaf.book_digest());
    assert_eq!(c.domain, ZoleanDomain::ZkHol);
    assert_eq!(c.entry_mode, ZoleanEntryMode::Theorem);
    assert_eq!(c.env_root, THEORY);
    assert_eq!(c.entry_arg0, 2);
    assert!(c.bus_port_commits.is_empty() && c.smooth_bucket.is_none());
    let ZoleanProof::Zk(pf) = c.proof else {
        panic!("expected a hiding proof")
    };
    let (a, b) = frontier(&c.goal_expr_hash);
    let st = SemVmStatement {
        entry_region: 0,
        arg0: 2,
        arg1: 0,
        pre_root: a,
        fuel_limit: c.fuel_limit,
        ret0: c.ret0,
        fuel_out: c.fuel_remaining,
        outcome: SemOutcome::Ok,
        settled_root: join(a, b),
        args: Vec::new(),
        outs: Vec::new(),
    };
    (st, pf, b, c.goal_expr_hash, bytes.len())
}

/// Writes the run grammar both registered HOL proofs share as `grammar.txt`, the leaf grammar of
/// `panzk-fp-pcs-emit --hol-pair DIR grammar.txt`.
#[test]
#[ignore = "requires two registered HOL proofs"]
fn grammar() {
    let leaf = zkhol_semvm_program();
    let profile = BUDGET.node_zk_profile().unwrap();
    let [a, b] = BOUNDS.map(|n| {
        let (st, pf, ..) = input(n);
        leaf.registered_grammar(&st, &pf, profile).unwrap()
    });
    assert_eq!(a, b, "the pair book registers one grammar for both positions");
    fs::File::create_new(location("grammar.txt"))
        .unwrap()
        .write_all(a.as_bytes())
        .unwrap();
}

#[test]
#[ignore = "requires two registered HOL proofs"]
fn wrap() {
    let verifier = registry();
    let leaf = zkhol_semvm_program();
    let inputs = BOUNDS.map(input);
    let children = inputs
        .each_ref()
        .map(|(st, pf, b, _, _)| FixedPointChildInput::Leaf {
            program: leaf,
            statement: st,
            zk_proof: pf,
            pre_state: st.pre_root,
            post_state: *b,
            vp_settled_root: None,
            twist_turn: None,
        });
    assert_eq!(inputs.each_ref().map(|x| x.3), GOALS);
    let (parent, _) = ClosedFixedPointRecursiveProver::prove_step_zk(
        leaf,
        BUDGET,
        true,
        &children,
        &[],
        [64; 32],
    )
    .unwrap();
    let receipt = verifier.encode_receipt(&parent).unwrap();
    let sources: usize = parent
        .root_matrix_claims
        .iter()
        .map(|g| g.num_source_claims)
        .sum();
    eprintln!(
        "HOL pair inputs={} B parent={} B sources={sources} groups={}",
        inputs[0].4 + inputs[1].4,
        receipt.len(),
        parent.root_matrix_claims.len()
    );
    fs::File::create_new(location("pair.fp"))
        .unwrap()
        .write_all(&receipt)
        .unwrap();
}

#[test]
#[ignore = "requires only the parent and registered HOL pair book"]
fn reopen() {
    let bytes = fs::read(location("pair.fp")).unwrap();
    let start = Instant::now();
    let verifier = registry();
    let (theory, left) = frontier(&GOALS[0]);
    let (_, right) = frontier(&GOALS[1]);
    let verify = |a, b| verifier.verify_chain_receipt(&bytes, BUDGET, 2, a, b);
    let parent = verify(theory, join(left, right)).unwrap();
    eprintln!(
        "HOL pair verified={} B cold={:?}",
        bytes.len(),
        start.elapsed()
    );
    assert_eq!(verifier.encode_receipt(&parent).unwrap(), bytes);
    assert!(verify(theory, join(right, left)).is_err());
    assert!(verify(theory, join(left, left)).is_err());
    let mut other = theory;
    other[3] ^= 1;
    assert!(verify(other, join(left, right)).is_err());
}
