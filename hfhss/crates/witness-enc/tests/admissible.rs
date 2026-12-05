//! The admissibility conditions (P1), (P2), (P5) at Table 4.
use num_bigint::BigInt;
use num_rational::BigRational;
use witness_enc::admissible::{bound_e, report, theta};
use witness_enc::bqs::Shape;
use witness_enc::params::{Layout, Params, TABLE4_CERTIFIED_UNKNOWNS};

fn shape(unknowns: usize, constraints: usize, fmax: usize) -> Shape {
    Shape { unknowns, constraints, fmax }
}

/// The paper's own statement (Table 4: N = 391,693, n_c = 1,694, F_max = 2,047) is admissible,
/// and it reproduces the table's D and Delta.
#[test]
fn the_papers_statement_is_admissible() {
    let l = Layout::new(&shape(391_693, 1_694, 2_047), &Params::table4()).unwrap();
    assert_eq!((l.points, l.delta, l.delta_rem), (3_861_007, 351_001, 315_392));
    assert!(report(&l, &Params::table4()).all());
}

#[test]
fn one_unknown_past_the_certificate_is_refused() {
    let p = Params::table4();
    assert!(Layout::new(&shape(TABLE4_CERTIFIED_UNKNOWNS, 1_694, 2_047), &p).is_ok());
    assert!(Layout::new(&shape(TABLE4_CERTIFIED_UNKNOWNS + 1, 1_694, 2_047), &p).is_err());
}

/// (P1) needs n <= D: a statement with fewer evaluation points than the 4,608 forms is refused.
#[test]
fn a_statement_smaller_than_the_forms_is_refused() {
    let p = Params::table4();
    assert!(Layout::new(&shape(10, 11, 1), &p).is_err());
    assert!(Layout::new(&shape(4_600, 11, 1), &p).is_ok());
}

/// (P5) holds at Table 4's theta and fails at 2^-200, as Lemma B.2 says it must for
/// theta >= 2^-(2 lambda + 1).
#[test]
fn the_second_p5_condition_needs_theta_below_two_to_the_minus_201() {
    let p = Params::table4();
    let l = Layout::new(&shape(26_525, 11_165, 1), &p).unwrap();
    let (g1, g2) = witness_enc::admissible::element_counts(&l, &p);
    let (l1, l2) = (BigInt::from(g1 + 1), BigInt::from(g2 + 1));
    let one = BigRational::from_integer(BigInt::from(1));
    let lam = BigRational::new(BigInt::from(1), BigInt::from(1) << 100);
    let two = BigInt::from(2);
    let top = BigInt::from(1) << 101;
    let gap = |th: &BigRational| bound_e(&top, &l1, &l2, l.points, &p, th) - bound_e(&two, &l1, &l2, l.points, &p, th);
    assert!(gap(&theta()) <= &one - &lam);
    let loose = BigRational::new(BigInt::from(1), BigInt::from(1) << 200);
    assert!(gap(&loose) > &one - &lam);
}
