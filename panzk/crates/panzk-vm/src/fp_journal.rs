//! Registration, append and cold check for ordinary successful SemVM
//! statements. The program and expected sequence come from the receiver.
//! This experimental journal binds claims. It grants no effects.
use super::*;
use crate::sem_vm::HashSpongeKind;
use std::{fs, io::Write, path::PathBuf};
const BUDGET: DagPcdSecurityBudget = DagPcdSecurityBudget::ZERO_LOSS_128_1M;
fn path(key: &str) -> PathBuf {
    std::env::var_os(key).expect(key).into()
}
fn item(ext: &str) -> Vec<u8> {
    fs::read(path("DWW_ITEM").with_extension(ext)).unwrap()
}
fn output(name: &str, data: &[u8]) {
    fs::File::create_new(path("DWW_OUT").join(name))
        .unwrap()
        .write_all(data)
        .unwrap()
}
fn program() -> SemVmProgram {
    let kind = match item("kind").as_slice() {
        b"Keccak256" => HashSpongeKind::Keccak256,
        b"TurboShake12" => HashSpongeKind::TurboShake12,
        _ => panic!("unsupported hash mode"),
    };
    SemVmProgram::from_lean_book_bytes(&item("sembook"))
        .unwrap()
        .with_hash_kind(kind)
}
fn input() -> (SemVmStatement, SemVmZkProof) {
    let a = item("stmt");
    assert_eq!(a.len(), 120);
    let w = |i: usize| u64::from_le_bytes(a[i * 8..i * 8 + 8].try_into().unwrap());
    assert_eq!(w(10), SemOutcome::Ok as u64);
    let stmt = SemVmStatement {
        entry_region: w(0),
        arg0: w(1),
        arg1: w(2),
        fuel_limit: w(3),
        pre_root: core::array::from_fn(|i| w(4 + i)),
        ret0: w(8),
        fuel_out: w(9),
        outcome: SemOutcome::Ok,
        settled_root: core::array::from_fn(|i| w(11 + i)),
        args: Vec::new(),
        outs: Vec::new(),
    };
    let bytes = item("svz");
    let proof = SemVmZkProof::from_bytes(&bytes).expect("canonical SemVM proof");
    assert_eq!(proof.to_bytes(), bytes);
    (stmt, proof)
}

#[test]
#[ignore = "requires a receiver-selected reference execution"]
fn register() {
    let p = program();
    let (stmt, proof) = input();
    let profile = BUDGET.node_zk_profile().unwrap();
    let plan = p.zk_successor(&stmt, &proof.trace_shape, profile).unwrap();
    let op = &plan.opening().params;
    let runs = plan.runs();
    let grammar = p.registered_grammar(&stmt, &proof, profile).unwrap();
    let digest = p.statement_commitment(&stmt, &proof.trace_shape).unwrap();
    let mut other = stmt.clone();
    other.arg0 ^= 1;
    assert_ne!(
        p.statement_commitment(&other, &proof.trace_shape).unwrap(),
        digest
    );
    let previous = std::env::var_os("DWW_PRIOR_HEAD")
        .map(|path| StatementHead::from_bytes(&fs::read(path).unwrap()).unwrap());
    let head = StatementHead::extend(previous, &p, &stmt, &proof.trace_shape).unwrap();
    assert_eq!(StatementHead::from_bytes(&head.to_bytes()), Some(head));
    assert!(StatementHead::from_bytes(&head.to_bytes()[..35]).is_none());
    assert!(StatementHead::from_bytes(&[0; 36]).is_none());
    output("grammar", grammar.as_bytes());
    output("head", &head.to_bytes());
    eprintln!(
        "registered {} q{} queries={} masks={} ordinal={} data={} slack={}",
        p.name(),
        op.bit_vars,
        op.queries,
        plan.masks(),
        runs.last().unwrap().queries.end,
        plan.data_words(),
        plan.slack_words()
    );
}

fn head() -> StatementHead {
    StatementHead::from_bytes(&fs::read(path("DWW_HEAD")).unwrap()).unwrap()
}

#[test]
#[ignore = "requires a compiled statement journal"]
fn append() {
    assert_eq!(
        fixed_point_semvm_verifier_program().unwrap().name(),
        "fixed_point_statement_journal"
    );
    let leaf = program();
    let (stmt, proof) = input();
    let expected = head();
    let previous = (expected.count() > 1).then(|| fs::read(path("DWW_PREVIOUS")).unwrap());
    let bytes = wrap(&leaf, &stmt, &proof, expected, previous.as_deref());
    output("receipt", &bytes);
}

pub(crate) fn wrap(
    leaf: &SemVmProgram,
    stmt: &SemVmStatement,
    proof: &SemVmZkProof,
    expected: StatementHead,
    previous: Option<&[u8]>,
) -> Vec<u8> {
    let verifier = FixedPointVerifier::new(leaf).unwrap();
    let claim = leaf.statement_commitment(stmt, &proof.trace_shape).unwrap();
    let previous = previous.map(|bytes| {
        let prev = verifier.decode_receipt(bytes).unwrap();
        assert_eq!(prev.steps + 1, u64::from(expected.count()));
        assert_eq!(prev.pre_state, [0; 4]);
        prev
    });
    let prior = previous.as_ref().map(|prev| StatementHead {
        count: u32::try_from(prev.steps).unwrap(),
        digest: prev.post_state,
    });
    assert_eq!(
        StatementHead::extend(prior, leaf, stmt, &proof.trace_shape).unwrap(),
        expected
    );
    let mut children = Vec::new();
    if let Some(ref prev) = previous {
        children.push(FixedPointChildInput::Recursive {
            child_fixed_point: prev,
            vp_settled_root: None,
        });
    }
    children.push(FixedPointChildInput::Leaf {
        program: leaf,
        statement: stmt,
        zk_proof: proof,
        pre_state: [0; 4],
        post_state: claim,
        vp_settled_root: None,
        twist_turn: None,
    });
    let (parent, _) = ClosedFixedPointRecursiveProver::prove_step_zk(
        leaf,
        BUDGET,
        true,
        &children,
        &[],
        [41; 32],
    )
    .unwrap();
    assert_eq!(parent.post_state, expected.digest());
    let bytes = verifier.encode_receipt(&parent).unwrap();
    eprintln!(
        "journal count={} groups={} bytes={}",
        expected.count(),
        parent.root_matrix_claims.len(),
        bytes.len()
    );
    bytes
}

#[test]
#[ignore = "requires only registered books, trusted ordered claims and the parent"]
fn reopen() {
    assert_eq!(
        fixed_point_semvm_verifier_program().unwrap().name(),
        "fixed_point_statement_journal"
    );
    let p = program();
    let v = FixedPointVerifier::new(&p).unwrap();
    let bytes = fs::read(path("DWW_PREVIOUS")).unwrap();
    let wanted = head();
    let check = |n, expected| v.verify_chain_receipt(&bytes, BUDGET, n, [0; 4], expected);
    let n = u64::from(wanted.count());
    let h = wanted.digest();
    let result = check(n, h).unwrap();
    assert_eq!(v.encode_receipt(&result).unwrap(), bytes);
    assert!(check(n + 1, h).is_err());
    let mut wrong = h;
    wrong[0] ^= 1;
    assert!(check(n, wrong).is_err());
    let profile = BUDGET.node_zk_profile().unwrap();
    let parent = fixed_point_semvm_verifier_program().unwrap();
    let plan = parent
        .zk_successor(&result.statement, &result.zk_proof.trace_shape, profile)
        .unwrap();
    plan.check_opening_shape(&result.zk_proof).unwrap();
    eprintln!(
        "successor {}/{} masks={}",
        plan.opening().params.bit_vars,
        plan.opening().params.queries,
        plan.masks()
    );
    eprintln!(
        "cold journal verified {n} statements, {} bytes",
        bytes.len()
    );
}
