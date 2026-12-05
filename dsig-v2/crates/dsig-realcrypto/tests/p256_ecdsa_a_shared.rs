//! `p256_ecdsa_a_shared` (`Dsig.Emit.P256.p256EcdsaDescriptorAShared`, `p256EcdsaAShared_sound`):
//! variant A whose 270 range-checked columns of `ec` are the source terms of ONE pull `rng`
//! against one multiplicity column. The negative tests keep every gate satisfied and leave one
//! value outside `[0, 256)` in one source term, which only the shared pull can reject.

use dsig_field::Fp;
use dsig_field::rng::XofRng;
use dsig_piop::ZkVerifyError;
use dsig_piop::ir::ColumnKind;
use dsig_realcrypto::p256_ecdsa::U256;
use dsig_realcrypto::p256_ecdsa_circuit::*;
use dsig_realcrypto::sha256::sha256;

fn u(h: &str) -> U256 {
    U256::from_be_hex(h)
}

fn honest() -> (&'static EcdsaCircuit, U256, U256, U256, Assignment) {
    let c = EcdsaCircuit::get_a_shared();
    let qx = u("60fed4ba255a9d31c961eb74c6356d68c049b8923b61fa6ce669622e60f29fb6");
    let qy = u("7903fe1008b8bc99a41ae9e95628bc64f2f1b20c2d7e9f5177a3c294d4462299");
    let e = U256::from_be_bytes(&sha256(b"sample"));
    let r = u("efd48b2aacb6a8fd1140dd9cd45e81d69d2c877b56aaf991c34d0ea84eaf3716");
    let s = u("f7cb1c942d657c41d436c7a1b6e29f65f3e900dbb9aff4064dc4ab2f843acda8");
    let q = Pt::affine(qx, qy);
    let a = c.assign(&q, &e, &Choices::honest(&q, &e, &r, &s));
    (c, qx, qy, e, a)
}

fn prove_then_verify(c: &EcdsaCircuit, qx: &U256, qy: &U256, e: &U256, a: &Assignment, seed: u8) -> Result<(), ZkVerifyError> {
    let mut rng = XofRng::from_seed([seed; 32]);
    c.verify(qx, qy, e, &c.prove_assignment(a, &mut rng))
}

#[test]
fn shared_range_table_has_one_multiplicity_for_270_sources() {
    let c = EcdsaCircuit::get_a_shared();
    let desc = c.descriptor();
    let (_, rng) = desc.table("rng").expect("rng table");
    assert_eq!(rng.rows(), 256);
    let committed: Vec<&str> = rng.columns().iter().filter(|col| col.kind() == ColumnKind::Committed).map(|col| col.name()).collect();
    assert_eq!(committed, ["m"]);
    let (ec, _) = desc.table("ec").expect("ec table");
    let bus = desc.buses().iter().find(|b| b.name() == "rng").expect("the shared pull");
    assert_eq!(bus.terms().iter().filter(|t| t.table() == ec).count(), 270);
    assert_eq!(bus.terms().len(), 271);
}

#[test]
fn shared_extracted_signature_is_rfc6979() {
    let (c, _, _, _, a) = honest();
    assert!(a.closes && c.violations(&a).is_empty(), "{:?}", c.violations(&a));
    let r = u("efd48b2aacb6a8fd1140dd9cd45e81d69d2c877b56aaf991c34d0ea84eaf3716");
    let s = u("f7cb1c942d657c41d436c7a1b6e29f65f3e900dbb9aff4064dc4ab2f843acda8");
    assert_eq!(c.signature(&a), (r, s));
}

#[test]
fn shared_honest_rfc6979_proves() {
    let (c, qx, qy, e, a) = honest();
    assert!(a.closes && c.violations(&a).is_empty());
    let mut rng = XofRng::from_seed([4; 32]);
    let t0 = std::time::Instant::now();
    let proof = c.prove_assignment(&a, &mut rng);
    let t_prove = t0.elapsed();
    c.verify(&qx, &qy, &e, &proof).expect("honest proof verifies");
    println!("p256_ecdsa_a_shared: proof {} bytes, prove {:?}, committed cells {}", proof.to_bytes().len(), t_prove, c.committed_cells());
}

#[test]
fn shared_rejects_slope_limb_above_byte() {
    // As in p256_ecdsa_a: on a row with P1 = O no gate reads lam, so lam_l0 = 300 satisfies every
    // gate; here only lam_l0's source term of the one shared pull refuses it.
    let (c, qx, qy, e, mut a) = honest();
    let row = (1..a.ec.rows()).find(|&r| a.ec.get("fa", r) == Fp::ONE).expect("a row with P1 = O");
    a.ec.set("lam_l0", row, Fp::new(300));
    assert!(c.resolve_carries(&mut a));
    assert!(c.violations(&a).is_empty(), "{:?}", c.violations(&a));
    assert!(!c.recount_range(&mut a), "lam_l0 is outside the range table");
    assert_eq!(prove_then_verify(c, &qx, &qy, &e, &a, 8), Err(ZkVerifyError::ChannelBalance));
}

#[test]
fn shared_rejects_carry_digit_above_byte() {
    // A carry of s1 with its low digit raised by 256 and the next lowered by 1 is the same carry.
    let (c, qx, qy, e, mut a) = honest();
    let row = (1..a.ec.rows()).find(|&r| a.ec.get("fe", r) == Fp::ONE).expect("a chord row");
    let k = (0..8).find(|&k| a.ec.get(&format!("s1_c{k}_1"), row) != Fp::ZERO).expect("a nonzero middle digit");
    let (lo, hi) = (format!("s1_c{k}_0"), format!("s1_c{k}_1"));
    a.ec.set(&lo, row, a.ec.get(&lo, row) + Fp::new(256));
    a.ec.set(&hi, row, a.ec.get(&hi, row) - Fp::ONE);
    assert!(c.violations(&a).is_empty(), "{:?}", c.violations(&a));
    assert!(!c.recount_range(&mut a));
    assert_eq!(prove_then_verify(c, &qx, &qy, &e, &a, 9), Err(ZkVerifyError::ChannelBalance));
}
