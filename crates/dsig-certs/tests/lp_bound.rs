//! The `lp_bound` descriptor: an honest dual certificate for a two-bus dispatch verifies at the
//! optimum, and forged certificates fail with the specific verifier error.
//!
//! The proving tests are heavy; the KAT and the integer checker tests are not (`kat_` and
//! `check_` prefixes).

use dsig_certs::lp_bound_circuit::{LpBoundCircuit, LpBoundStatement, LpBoundWitness, check_lp_bound};
use dsig_field::rng::XofRng;
use dsig_piop::ZkVerifyError;

/// `Dsig.Emit.Certs.lpBoundKatA` etc.: generators `g0` (cost 1) and `g1` (cost 3), a line `f`
/// limited to 4, a load of 10 behind the line. Optimum `(4, 6, 4)`, cost 22.
fn dispatch() -> (LpBoundStatement, LpBoundWitness) {
    let a = vec![
        vec![-1, 0, 1],
        vec![0, -1, -1],
        vec![1, 0, 0],
        vec![-1, 0, 0],
        vec![0, 1, 0],
        vec![0, -1, 0],
        vec![0, 0, 1],
        vec![0, 0, -1],
    ];
    let s = LpBoundStatement { a, b: vec![0, -10, 8, 0, 8, 0, 4, 4], c: vec![1, 3, 0], claim: 22 };
    let w = LpBoundWitness { y: vec![1, 3, 0, 0, 0, 0, 2, 0], y0: 1 };
    (s, w)
}

fn prove_verify(c: &LpBoundCircuit, s: &LpBoundStatement, w: &LpBoundWitness, seed: u8) -> Result<(), ZkVerifyError> {
    let mut zk = XofRng::from_seed([seed; 32]);
    c.verify(s, &c.prove(s, w, &mut zk))
}

#[test]
fn check_dispatch_certificate() {
    let (s, w) = dispatch();
    assert!(check_lp_bound(&s, &w));
    assert!(!check_lp_bound(&LpBoundStatement { claim: 23, ..s.clone() }, &w));
    assert!(!check_lp_bound(&s, &LpBoundWitness { y0: 0, y: vec![0; 8], ..w.clone() }));
    let mut flipped = w.clone();
    flipped.y[6] = -2;
    assert!(!check_lp_bound(&s, &flipped));
}

#[test]
fn lp_bound_honest_dispatch_verifies() {
    let c = LpBoundCircuit::r16_v3();
    assert_eq!((c.row_capacity(), c.var_capacity(), c.half()), (16, 3, 512));
    let (s, w) = dispatch();
    assert!(c.statement_fits(&s) && c.witness_fits(&s, &w));
    let proof = c.prove(&s, &w, &mut XofRng::from_seed([40; 32]));
    c.verify(&s, &proof).expect("honest proof verifies at the optimum");
    let mut other = s.clone();
    other.b[1] -= 1;
    assert!(c.verify(&other, &proof).is_err());
    let oversized = LpBoundStatement { claim: i128::MAX, ..s.clone() };
    assert_eq!(c.verify(&oversized, &proof), Err(ZkVerifyError::Shape));
    let low = LpBoundStatement { claim: 21, ..s.clone() };
    prove_verify(&c, &low, &w, 41).expect("a lower claim verifies");
}

/// The congestion rent with its sign flipped: `y = (1, 3, …, -2, …)` no longer cancels `f`.
#[test]
fn lp_bound_flipped_dual_sign_rejected() {
    let c = LpBoundCircuit::r16_v3();
    let (s, mut w) = dispatch();
    w.y[6] = -2;
    assert!(!check_lp_bound(&s, &w));
    assert!(matches!(prove_verify(&c, &s, &w, 42), Err(ZkVerifyError::ChannelBalance)));
}

/// A claim one above the optimum: `yᵀb + 23 = 1 > 0`.
#[test]
fn lp_bound_claim_above_optimum_rejected() {
    let c = LpBoundCircuit::r16_v3();
    let (s, w) = dispatch();
    let high = LpBoundStatement { claim: 23, ..s };
    assert!(!check_lp_bound(&high, &w));
    assert!(matches!(prove_verify(&c, &high, &w, 43), Err(ZkVerifyError::ChannelBalance)));
}

/// At a public load of 8 the same multipliers certify 16. Asking for 22 gives `yᵀb + 22 = 6 > 0`.
#[test]
fn lp_bound_different_public_b_rejected() {
    let c = LpBoundCircuit::r16_v3();
    let (mut s, w) = dispatch();
    s.b[1] = -8;
    assert!(!check_lp_bound(&s, &w));
    assert!(check_lp_bound(&LpBoundStatement { claim: 16, ..s.clone() }, &w));
    assert!(matches!(prove_verify(&c, &s, &w, 44), Err(ZkVerifyError::ChannelBalance)));
}

/// `y = 0`, `y0 = 0` passes every check but `y0_range`, for any claim
/// (`lpBound_rejects_zero_objective_multiplier`).
#[test]
fn lp_bound_zero_objective_multiplier_rejected() {
    let c = LpBoundCircuit::r16_v3();
    let (s, mut w) = dispatch();
    w.y = vec![0; 8];
    w.y0 = 0;
    let s = LpBoundStatement { claim: 100, c: vec![0, 0, 0], ..s };
    assert!(!check_lp_bound(&s, &w));
    assert!(matches!(prove_verify(&c, &s, &w, 45), Err(ZkVerifyError::ChannelBalance)));
}

/// The Rust witness equals `Dsig.Emit.Certs.lpBoundAssign` on `lp_bound_r16_v3.kat.txt`, column
/// for column (no proving).
#[test]
fn kat_lp_bound_witness_matches_lean() {
    let kat = include_str!("kat/lp_bound_r16_v3.kat.txt");
    let (mut a, mut b, mut c, mut claim, mut y, mut y0) = (Vec::new(), Vec::new(), Vec::new(), 0, Vec::new(), 0);
    let mut columns = Vec::new();
    for line in kat.lines() {
        let ws: Vec<&str> = line.split_whitespace().collect();
        let ints = || ws[1..].iter().map(|x| x.parse::<i128>().unwrap()).collect::<Vec<_>>();
        match ws[0] {
            "row" => {
                let v = ints();
                let (bound, coeff) = v.split_last().unwrap();
                a.push(coeff.to_vec());
                b.push(*bound);
            }
            "objective" => c = ints(),
            "claim" => claim = ints()[0],
            "y" => y = ints(),
            "y0" => y0 = ints()[0],
            "pub" | "wit" => {
                let vals: Vec<u64> = ws[3..].iter().map(|x| x.parse().unwrap()).collect();
                columns.push((ws[0], ws[1], ws[2], vals));
            }
            other => panic!("unexpected KAT line kind {other}"),
        }
    }
    let s = LpBoundStatement { a, b, c, claim };
    let w = LpBoundWitness { y, y0 };
    assert_eq!((s.clone(), w.clone()), dispatch(), "the KAT is the dispatch example");
    let circuit = LpBoundCircuit::r16_v3();
    let wit = circuit.witness(&s, &w);
    assert!(!columns.is_empty());
    for &(role, t, col, ref lean) in &columns {
        let (_, table) = circuit.descriptor().table(t).unwrap();
        let (_, column) = table.column(col).unwrap();
        assert_eq!(column.kind() == dsig_piop::ir::ColumnKind::Public, role == "pub", "visibility of {t}.{col}");
        let ours: Vec<u64> =
            wit.get(t, col).unwrap_or_else(|| panic!("column {t}.{col}")).iter().map(|v| v.value()).collect();
        assert_eq!(&ours, lean, "column {t}.{col}");
    }
}

#[test]
fn rejects_i128_wrapping_lp_bound() {
    let mut s = LpBoundStatement { a: vec![], b: vec![], c: vec![], claim: i128::MAX };
    let mut w = LpBoundWitness { y: vec![], y0: 2 };
    assert!(!check_lp_bound(&s, &w));
    w.y0 = 1;
    w.y.push(1);
    s.b.push(1);
    assert!(!check_lp_bound(&s, &w));
    s.claim = 0;
    s.c = vec![i128::MIN];
    w.y0 = 2;
    assert!(!check_lp_bound(&s, &w));
}

#[test]
fn rejects_positive_fb_witness() {
    let c = LpBoundCircuit::r16_v3();
    let (mut s, w) = dispatch();
    s.claim += 1;
    assert!(!c.witness_fits(&s, &w));
}
