//! Variant A of the P-256 ECDSA descriptor (`p256_ecdsa_a`, `Dsig.Emit.P256.p256EcdsaDescriptorA`):
//! byte limbs aligned with `p`, `ec` range-checked by LogUp pulls into a 256-row table, product
//! slots folded by the Solinas matrix. The negative tests here keep every gate satisfied and
//! leave a value outside `[0, 256)`, so only the range pulls can reject them.

use std::time::Instant;

use dsig_field::Fp;
use dsig_field::rng::XofRng;
use dsig_piop::ZkVerifyError;
use dsig_realcrypto::p256_ecdsa::{PublicKey, U256, verify_prehash};
use dsig_realcrypto::p256_ecdsa_circuit::*;
use dsig_realcrypto::sha256::sha256;

fn u(h: &str) -> U256 {
    U256::from_be_hex(h)
}

/// RFC 6979 A.2.5, P-256 with SHA-256, message "sample".
fn rfc6979() -> (U256, U256, U256, U256, U256) {
    let qx = u("60fed4ba255a9d31c961eb74c6356d68c049b8923b61fa6ce669622e60f29fb6");
    let qy = u("7903fe1008b8bc99a41ae9e95628bc64f2f1b20c2d7e9f5177a3c294d4462299");
    let e = U256::from_be_bytes(&sha256(b"sample"));
    let r = u("efd48b2aacb6a8fd1140dd9cd45e81d69d2c877b56aaf991c34d0ea84eaf3716");
    let s = u("f7cb1c942d657c41d436c7a1b6e29f65f3e900dbb9aff4064dc4ab2f843acda8");
    (qx, qy, e, r, s)
}

fn honest() -> (&'static EcdsaCircuit, U256, U256, U256, Assignment) {
    let c = EcdsaCircuit::get_a();
    let (qx, qy, e, r, s) = rfc6979();
    assert!(verify_prehash(&PublicKey::from_affine(qx, qy).expect("key"), &e.to_be_bytes(), &r.to_be_bytes(), &s.to_be_bytes()));
    let q = Pt::affine(qx, qy);
    let a = c.assign(&q, &e, &Choices::honest(&q, &e, &r, &s));
    (c, qx, qy, e, a)
}

fn prove_then_verify(c: &EcdsaCircuit, qx: &U256, qy: &U256, e: &U256, a: &Assignment, seed: u8) -> Result<(), ZkVerifyError> {
    let mut rng = XofRng::from_seed([seed; 32]);
    c.verify(qx, qy, e, &c.prove_assignment(a, &mut rng))
}

/// The first chord row (`fe = 1`) of the ladder.
fn chord_row(a: &Assignment) -> usize {
    (1..a.ec.rows()).find(|&r| a.ec.get("fe", r) == Fp::ONE).expect("a chord row")
}

/// Move `256` from digit `j + 1` of a base-256 number into digit `j`: the value is unchanged
/// and digit `j` leaves `[0, 256)`. Needs digit `j + 1` nonzero.
fn borrow_byte(a: &mut Assignment, nm: &str, j: usize, row: usize) {
    let (lo, hi) = (format!("{nm}{j}"), format!("{nm}{}", j + 1));
    assert_ne!(a.ec.get(&hi, row), Fp::ZERO, "{hi} is zero on row {row}");
    a.ec.set(&lo, row, a.ec.get(&lo, row) + Fp::new(256));
    a.ec.set(&hi, row, a.ec.get(&hi, row) - Fp::ONE);
}

#[test]
fn a_range_table_counts_existing_ec_columns() {
    // The pinned descriptor's range table has a row per byte and one multiplicity column per
    // range-checked column of `ec`: the 142 number limbs and 128 carry digits of a row.
    let c = EcdsaCircuit::get_a();
    let (_, rng) = c.descriptor().table("rng").expect("rng table");
    let (_, ec) = c.descriptor().table("ec").expect("ec table");
    assert_eq!(rng.rows(), 256);
    let counted: Vec<&str> = rng.columns().iter().filter_map(|col| col.name().strip_prefix("m_")).collect();
    assert_eq!(counted.len(), 270);
    for k in &counted {
        assert!(ec.column(k).is_some(), "m_{k} counts no column of ec");
    }
}

#[test]
fn a_extracted_signature_is_rfc6979() {
    let (c, _, _, _, a) = honest();
    assert!(a.closes && c.violations(&a).is_empty(), "{:?}", c.violations(&a));
    let (_, _, _, r, s) = rfc6979();
    assert_eq!(c.signature(&a), (r, s));
}

#[test]
fn a_honest_rfc6979_proves() {
    let c = EcdsaCircuit::get_a();
    let (qx, qy, e, r, s) = rfc6979();
    let q = Pt::affine(qx, qy);
    let t0 = Instant::now();
    let a = c.assign(&q, &e, &Choices::honest(&q, &e, &r, &s));
    let t_assign = t0.elapsed();
    assert!(a.closes && c.violations(&a).is_empty(), "honest assignment satisfies the gates");
    let mut rng = XofRng::from_seed([4; 32]);
    let t0 = Instant::now();
    let proof = c.prove_assignment(&a, &mut rng);
    let t_prove = t0.elapsed();
    let t1 = Instant::now();
    c.verify(&qx, &qy, &e, &proof).expect("honest proof verifies");
    let t_verify = t1.elapsed();
    println!(
        "p256_ecdsa_a: proof {} bytes, witness {:?}, prove {:?}, verify {:?}, rows {}, committed cells {}",
        proof.to_bytes().len(),
        t_assign,
        t_prove,
        t_verify,
        a.ec.rows(),
        c.committed_cells()
    );
}

#[test]
fn a_rejects_slope_limb_above_byte() {
    // On a row whose first input is `O` (`fa = 1`) the slope `lam` is multiplied by `fd + fe = 0`
    // in every slot, so no gate constrains it: `lam_l0 = 300` satisfies every gate, and only the
    // range pull of `lam_l0`, which runs on every row, rejects it. (Moving 256 between two limbs
    // on a chord row is not such a case: it keeps `lam` but moves its folded value by a multiple
    // of `p`, so the slot's quotient no longer closes.)
    let (c, qx, qy, e, mut a) = honest();
    let row = (1..a.ec.rows()).find(|&r| a.ec.get("fa", r) == Fp::ONE).expect("a row with P1 = O");
    a.ec.set("lam_l0", row, Fp::new(300));
    assert!(c.resolve_carries(&mut a));
    assert!(c.violations(&a).is_empty(), "{:?}", c.violations(&a));
    assert!(!c.recount_range(&mut a), "lam_l0 is outside the range table");
    assert_eq!(prove_then_verify(c, &qx, &qy, &e, &a, 8), Err(ZkVerifyError::ChannelBalance));
}

#[test]
fn a_rejects_carry_digit_above_byte() {
    // A carry of `s1` with its low digit raised by 256 and the next lowered by 1 is the same
    // carry: every gate holds, and only the range pull of the digit rejects.
    let (c, qx, qy, e, mut a) = honest();
    let row = chord_row(&a);
    let k = (0..8).find(|&k| a.ec.get(&format!("s1_c{k}_1"), row) != Fp::ZERO).expect("a carry with a nonzero middle digit");
    borrow_byte(&mut a, &format!("s1_c{k}_"), 0, row);
    assert!(c.violations(&a).is_empty(), "{:?}", c.violations(&a));
    assert!(!c.recount_range(&mut a));
    assert_eq!(prove_then_verify(c, &qx, &qy, &e, &a, 9), Err(ZkVerifyError::ChannelBalance));
}

#[test]
fn a_rejects_folded_quotient_off_by_one() {
    // The folded slot `s1` with its quotient raised by one no longer closes for any carries.
    let (c, qx, qy, e, mut a) = honest();
    let row = chord_row(&a);
    a.ec.set("q1_l0", row, a.ec.get("q1_l0", row) + Fp::ONE);
    c.resolve_carries(&mut a);
    c.recount_range(&mut a);
    assert!(c.violations(&a).iter().any(|(t, g)| *t == "ec" && g.starts_with("s1_g")), "{:?}", c.violations(&a));
    assert_eq!(prove_then_verify(c, &qx, &qy, &e, &a, 10), Err(ZkVerifyError::Zerocheck { table: "ec".into() }));
}

#[test]
fn a_rejects_ec_key_differing_from_key_table() {
    // `ec` holds `Q` in committed limbs that the pull `ec_key` ties to row 0 of `key`. On a
    // doubling row no gate reads them, so changing `qx_l0` there keeps every gate satisfied, and
    // only the pull rejects it.
    let (c, qx, qy, e, mut a) = honest();
    let row = 2;
    assert_eq!(a.ec.get("kd", row), Fp::ONE, "row 2 doubles");
    a.ec.set("qx_l0", row, a.ec.get("qx_l0", row) + Fp::ONE);
    assert!(c.violations(&a).is_empty(), "{:?}", c.violations(&a));
    assert_eq!(prove_then_verify(c, &qx, &qy, &e, &a, 11), Err(ZkVerifyError::ChannelBalance));
}
