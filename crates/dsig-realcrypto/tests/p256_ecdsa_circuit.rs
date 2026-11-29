//! `p256_ecdsa_circuit`: HVZK proofs of ECDSA P-256 verification and of single modular
//! multiplications, against the Lean-emitted descriptors.

use std::time::Instant;

use dsig_field::Fp;
use dsig_field::rng::XofRng;
use dsig_piop::ZkVerifyError;
use dsig_realcrypto::hex;
use dsig_realcrypto::p256_ecdsa::{GX, GY, Modulus, N, P, ProjectivePoint, PublicKey, U256, inv_mod, parse_der_signature, verify_prehash};
use dsig_realcrypto::p256_ecdsa_circuit::*;
use dsig_realcrypto::sha256::sha256;

fn u(h: &str) -> U256 {
    U256::from_be_bytes(&hex(h).try_into().expect("32 bytes"))
}

fn b(h: &str) -> Big {
    Big::from_u256(&u(h))
}

/// RFC 6979 A.2.5, SHA-256, message "sample": `(qx, qy, e, r, s)`.
fn rfc6979() -> (U256, U256, U256, U256, U256) {
    (
        u("60fed4ba255a9d31c961eb74c6356d68c049b8923b61fa6ce669622e60f29fb6"),
        u("7903fe1008b8bc99a41ae9e95628bc64f2f1b20c2d7e9f5177a3c294d4462299"),
        U256::from_be_bytes(&sha256(b"sample")),
        u("efd48b2aacb6a8fd1140dd9cd45e81d69d2c877b56aaf991c34d0ea84eaf3716"),
        u("f7cb1c942d657c41d436c7a1b6e29f65f3e900dbb9aff4064dc4ab2f843acda8"),
    )
}

fn modmul_rows() -> [(Big, Big, Big); 2] {
    let a = b("c6a1d5937d4afc3dcab563c6d6259510d2034d0ef90f6221c0de60f107b16a7d");
    let x = b("e82209a3fae3e20010abda8039b28e78adc62bbeb7829a750b01ab1b90566eed");
    let r0 = a.mul(&x).divrem(&Big::from_u256(&P)).1;
    let r1 = a.mul(&x).divrem(&Big::from_u256(&N)).1;
    [(a.clone(), x.clone(), r0), (a, x, r1)]
}

#[test]
fn modmul_honest_proves() {
    let c = ModmulCircuit::get();
    let mut rng = XofRng::from_seed([1; 32]);
    let rows = modmul_rows();
    let a = c.assign(&rows);
    assert!(a.closes);
    let t0 = Instant::now();
    let proof = c.prove_assignment(&a, &mut rng);
    let t_prove = t0.elapsed();
    let t1 = Instant::now();
    c.verify(&rows, &proof).expect("honest modmul proof verifies");
    println!("p256_modmul: proof {} bytes, prove {:?}, verify {:?}", proof.to_bytes().len(), t_prove, t1.elapsed());
}

#[test]
fn modmul_tooth_remainder_plus_modulus_rejected() {
    // `r + n` with quotient `q - 1` satisfies `a b = q n + r`; only `r + z + 1 = n` fails.
    let c = ModmulCircuit::get();
    let mut rng = XofRng::from_seed([2; 32]);
    let mut rows = modmul_rows();
    rows[1].2 = rows[1].2.add(&Big::from_u256(&N));
    let a = c.assign(&rows);
    assert!(!a.closes);
    assert_eq!(c.verify(&rows, &c.prove_assignment(&a, &mut rng)), Err(ZkVerifyError::Zerocheck { table: "mm".into() }));
}

#[test]
fn modmul_tooth_wrong_public_result_and_flipped_carry_rejected() {
    let c = ModmulCircuit::get();
    let mut rng = XofRng::from_seed([3; 32]);
    let rows = modmul_rows();
    let proof = c.prove_assignment(&c.assign(&rows), &mut rng);
    let mut wrong = rows.clone();
    wrong[0].2 = wrong[0].2.add(&Big::from_u64(1));
    assert_eq!(c.verify(&wrong, &proof), Err(ZkVerifyError::Zerocheck { table: "mm".into() }));

    let mut a = c.assign(&rows);
    let bit = a.mm.get("mul_c4_7", 0);
    a.mm.set("mul_c4_7", 0, Fp::ONE - bit);
    assert_eq!(c.verify(&rows, &c.prove_assignment(&a, &mut rng)), Err(ZkVerifyError::Zerocheck { table: "mm".into() }));
}

#[test]
fn ecdsa_honest_rfc6979_proves() {
    let c = EcdsaCircuit::get();
    let mut rng = XofRng::from_seed([4; 32]);
    let (qx, qy, e, r, s) = rfc6979();
    assert!(verify_prehash(&PublicKey::from_affine(qx, qy).expect("key"), &e.to_be_bytes(), &r.to_be_bytes(), &s.to_be_bytes()));
    let q = Pt::affine(qx, qy);
    let t0 = Instant::now();
    let a = c.assign(&q, &e, &Choices::honest(&q, &e, &r, &s));
    let t_assign = t0.elapsed();
    assert!(a.closes, "honest assignment satisfies the gates");
    let t0 = Instant::now();
    let proof = c.prove_assignment(&a, &mut rng);
    let t_prove = t0.elapsed();
    let t1 = Instant::now();
    verify(&qx, &qy, &e, &proof).expect("honest proof verifies");
    let t_verify = t1.elapsed();
    println!(
        "p256_ecdsa: proof {} bytes, witness {:?}, prove {:?}, verify {:?}, rows {}, committed cells {}",
        proof.to_bytes().len(),
        t_assign,
        t_prove,
        t_verify,
        a.ec.rows(),
        c.committed_cells()
    );
}

fn zerocheck(table: &str) -> Result<(), ZkVerifyError> {
    Err(ZkVerifyError::Zerocheck { table: table.into() })
}

fn mod_n(x: &Big) -> U256 {
    x.divrem(&Big::from_u256(&N)).1.to_u256()
}

fn mul_n(a: &U256, b: &U256) -> U256 {
    mod_n(&Big::from_u256(a).mul(&Big::from_u256(b)))
}

/// A key and a valid signature `(qx, qy, e, r, s)` whose `u1 = e / s mod n` is the given value:
/// with nonce `k` and secret `d`, `e = u1 r d / (k - u1)` and `s = (e + r d) / k`.
fn signature_with_u1(u1: &U256) -> (U256, U256, U256, U256, U256) {
    let d = u("2b7e151628aed2a6abf7158809cf4f3c762e7160f38b4da56a784d9045190cfe");
    let k = u("51a5f3c1e2d4b6a798877665544332211ffeeddccbbaa9988776655443322110");
    let (qx, qy) = ProjectivePoint::GENERATOR.mul_scalar(&d).to_affine().expect("d G finite");
    let (kx, _) = ProjectivePoint::GENERATOR.mul_scalar(&k).to_affine().expect("k G finite");
    let r = mod_n(&Big::from_u256(&kx));
    let rd = mul_n(&r, &d);
    let k_minus_u1 = mod_n(&Big::from_u256(&k).add(&Big::from_u256(&N)).checked_sub(&Big::from_u256(u1)).expect("u1 < n"));
    let e = mul_n(&mul_n(u1, &rd), &inv_mod(k_minus_u1, Modulus::N));
    let s = mul_n(&inv_mod(k, Modulus::N), &mod_n(&Big::from_u256(&e).add(&Big::from_u256(&rd))));
    assert!(verify_prehash(&PublicKey::from_affine(qx, qy).expect("key"), &e.to_be_bytes(), &r.to_be_bytes(), &s.to_be_bytes()));
    (qx, qy, e, r, s)
}

fn prove_then_verify(qx: &U256, qy: &U256, e: &U256, a: &Assignment, rng: &mut XofRng) -> Result<(), ZkVerifyError> {
    verify(qx, qy, e, &EcdsaCircuit::get().prove_assignment(a, rng))
}

#[test]
fn ecdsa_tooth_wrong_digest_rejected() {
    // An honest proof for `e` does not verify for another digest, and the honest assignment for
    // a digest the signature does not sign has no quotient for `xc w = u2 + qc n`. This is an
    // end-to-end check; the tooth for the digest equation `e w = u1` alone is
    // `ecdsa_tooth_digest_isolated`.
    let c = EcdsaCircuit::get();
    let mut rng = XofRng::from_seed([5; 32]);
    let (qx, qy, e, r, s) = rfc6979();
    let q = Pt::affine(qx, qy);
    let a = c.assign(&q, &e, &Choices::honest(&q, &e, &r, &s));
    let e2 = U256([e.0[0] ^ 1, e.0[1], e.0[2], e.0[3]]);
    // The public columns are bound into the transcript, so every challenge moves and the first
    // table checked, `ec`, already fails.
    assert_eq!(prove_then_verify(&qx, &qy, &e2, &a, &mut rng), zerocheck("ec"));

    let forged = c.assign(&q, &e2, &Choices::honest(&q, &e2, &r, &s));
    assert!(!forged.closes);
    assert_eq!(c.first_violation(&forged).map(|(t, g, _)| (t, g)), Some(("fin", "n3_g0".to_string())));
    assert_eq!(prove_then_verify(&qx, &qy, &e2, &forged, &mut rng), zerocheck("fin"));
}

#[test]
fn ecdsa_tooth_scalar_plus_n_rejected() {
    // `u1 + n` drives the ladder to the same point (`n G = O`) and satisfies `e w = u1 + qb n`
    // with `qb - 1`. Only the range check `u1 < n` stands in the way.
    let c = EcdsaCircuit::get();
    let mut rng = XofRng::from_seed([6; 32]);
    let (qx, qy, e, r, s) = signature_with_u1(&U256([0x1234_5678_9abc_def1, 0x0fed_cba9, 0, 0]));
    let q = Pt::affine(qx, qy);
    let honest = Choices::honest(&q, &e, &r, &s);
    let good = c.assign(&q, &e, &honest);
    assert!(good.closes && c.first_violation(&good).is_none());
    let (u1n, overflow) = honest.u1.adc(&N);
    assert!(!overflow);
    let forged = c.assign(&q, &e, &Choices { u1: u1n, ..honest });
    assert_eq!(forged.result, good.result);
    assert!(only(&c.violations(&forged), "fin", "ru1"), "{:?}", c.violations(&forged));
    assert_eq!(prove_then_verify(&qx, &qy, &e, &forged, &mut rng), zerocheck("fin"));
}

#[test]
fn ecdsa_tooth_flipped_carry_rejected() {
    let c = EcdsaCircuit::get();
    let mut rng = XofRng::from_seed([7; 32]);
    let (qx, qy, e, r, s) = rfc6979();
    let q = Pt::affine(qx, qy);
    let honest = Choices::honest(&q, &e, &r, &s);
    let mut a = c.assign(&q, &e, &honest);
    let bit = a.ec.get("s2_c5_3", 300);
    a.ec.set("s2_c5_3", 300, Fp::ONE - bit);
    assert_eq!(c.first_violation(&a).map(|(t, _, row)| (t, row)), Some(("ec", 300)));
    assert_eq!(prove_then_verify(&qx, &qy, &e, &a, &mut rng), zerocheck("ec"));

    assert_eq!(c.violations(&a), vec![("ec", "s2_g5".to_string()), ("ec", "s2_g6".to_string())]);
}

/// Scalars the ladder accepts for any `w`, from the secret key `d` and a nonce `k`: with
/// `R = k G`, `r = x_R mod n` (or `(x_R + p) mod n` with `lift`), `u2 = r w` and
/// `u1 = k - u2 d`, so that `u1 G + u2 Q = R` for `Q = d G`; the digest is `e = u1 / w`.
/// Returns the key, `e`, `r` and the choices with `s = 1 / w`.
fn keyed(w: &U256, lift: bool) -> (Pt, U256, U256, Choices) {
    let d = u("2b7e151628aed2a6abf7158809cf4f3c762e7160f38b4da56a784d9045190cfe");
    let k = u("3243f6a8885a308d313198a2e03707344a4093822299f31d0082efa98ec4e6c8");
    let (qx, qy) = ProjectivePoint::GENERATOR.mul_scalar(&d).to_affine().expect("d G finite");
    let (kx, _) = ProjectivePoint::GENERATOR.mul_scalar(&k).to_affine().expect("k G finite");
    let lifted = if lift { Big::from_u256(&kx).add(&Big::from_u256(&P)) } else { Big::from_u256(&kx) };
    let r = mod_n(&lifted);
    let u2 = mul_n(&r, w);
    let u1 = mod_n(&Big::from_u256(&k).add(&Big::from_u256(&N)).checked_sub(&Big::from_u256(&mul_n(&u2, &d))).expect("< 2n"));
    let e = mul_n(&u1, &inv_mod(*w, Modulus::N));
    let q = Pt::affine(qx, qy);
    let gq = point_add(&Pt::affine(GX, GY), &q).out;
    (q, e, r, Choices { s: inv_mod(*w, Modulus::N), w: *w, u1, u2, gq, lift })
}

fn only(v: &[(&'static str, String)], table: &str, slot: &str) -> bool {
    !v.is_empty() && v.iter().all(|(t, g)| *t == table && g.starts_with(&format!("{slot}_g")))
}

#[test]
fn ecdsa_tooth_inverse_isolated() {
    // A consistent ladder and scalar equations for `w = 7`, with `s = 1`: only `s w = 1 + qa n`
    // fails. With `s = 1 / 7` the same assignment is honest and the signature verifies.
    let c = EcdsaCircuit::get();
    let mut rng = XofRng::from_seed([7; 32]);
    let (q, e, r, ch) = keyed(&U256([7, 0, 0, 0]), false);
    let good = c.assign(&q, &e, &ch);
    assert!(good.closes && c.violations(&good).is_empty());
    assert!(verify_prehash(&PublicKey::from_affine(q.x, q.y).expect("key"), &e.to_be_bytes(), &r.to_be_bytes(), &ch.s.to_be_bytes()));
    let forged = c.assign(&q, &e, &Choices { s: U256::ONE, ..ch });
    assert!(only(&c.violations(&forged), "fin", "n1"), "{:?}", c.violations(&forged));
    assert_eq!(prove_then_verify(&q.x, &q.y, &e, &forged, &mut rng), zerocheck("fin"));
}

#[test]
fn ecdsa_tooth_digest_isolated() {
    // The ladder, the inverse and `xc w = u2` are consistent; the public digest is `e + 1`, which
    // the signature does not sign. Only `e w = u1 + qb n` fails.
    let c = EcdsaCircuit::get();
    let mut rng = XofRng::from_seed([10; 32]);
    let (q, e, r, ch) = keyed(&U256([0x1234_5678_9abc_def1, 3, 0, 0]), false);
    let (e2, _) = e.adc(&U256::ONE);
    assert!(!verify_prehash(&PublicKey::from_affine(q.x, q.y).expect("key"), &e2.to_be_bytes(), &r.to_be_bytes(), &ch.s.to_be_bytes()));
    let forged = c.assign(&q, &e2, &ch);
    assert!(only(&c.violations(&forged), "fin", "n2"), "{:?}", c.violations(&forged));
    assert_eq!(prove_then_verify(&q.x, &q.y, &e2, &forged, &mut rng), zerocheck("fin"));
}

#[test]
fn ecdsa_tooth_noncanonical_abscissa_isolated() {
    // The last row writes `x_R + p` (coordinates are only known modulo `p`), `fin` and `key` carry
    // `xc = x_R + p`, and the scalars are built for `r = (x_R + p) mod n`: every ladder and scalar
    // equation holds, FIPS verification rejects `(r, s)`, and only `xc + z + 1 = p` fails.
    let c = EcdsaCircuit::get();
    let mut rng = XofRng::from_seed([9; 32]);
    let (q, e, r, ch) = keyed(&U256([5, 0, 0, 0]), true);
    assert!(!verify_prehash(&PublicKey::from_affine(q.x, q.y).expect("key"), &e.to_be_bytes(), &r.to_be_bytes(), &ch.s.to_be_bytes()));
    let forged = c.assign(&q, &e, &ch);
    assert!(only(&c.violations(&forged), "key", "rxc"), "{:?}", c.violations(&forged));
    assert_eq!(prove_then_verify(&q.x, &q.y, &e, &forged, &mut rng), zerocheck("key"));
}

#[test]
fn ecdsa_tooth_table_entry_and_broken_chain_rejected() {
    let c = EcdsaCircuit::get();
    let mut rng = XofRng::from_seed([8; 32]);
    let (qx, qy, e, r, s) = rfc6979();
    let q = Pt::affine(qx, qy);
    let good = c.assign(&q, &e, &Choices::honest(&q, &e, &r, &s));

    // An addition row that does not select `G + Q` holds a wrong copy of it: no gate reads it,
    // only the pull `ec_gq` from row 0 does.
    let row = (1..good.ec.rows()).step_by(2).find(|&r| good.ec.get("sgq", r) == Fp::ZERO).expect("a row without G + Q");
    let mut a = good.clone();
    let v = a.ec.get("gqx_l0", row);
    a.ec.set("gqx_l0", row, v + Fp::ONE);
    assert!(c.violations(&a).is_empty());
    assert_eq!(prove_then_verify(&qx, &qy, &e, &a, &mut rng), Err(ZkVerifyError::ChannelBalance));

    // One row pops and pushes a scalar accumulator that its neighbours never pushed or pop.
    let mut a = good.clone();
    for name in ["ua0", "uan0"] {
        let v = a.ec.get(name, 200);
        a.ec.set(name, 200, v + Fp::new(1 << 10));
    }
    assert!(c.violations(&a).is_empty());
    assert_eq!(prove_then_verify(&qx, &qy, &e, &a, &mut rng), Err(ZkVerifyError::ChannelBalance));
}

struct Wyche {
    tc: u32,
    valid: bool,
    pk: Vec<u8>,
    msg: Vec<u8>,
    sig: Vec<u8>,
    flags: String,
}

fn wycheproof() -> Vec<Wyche> {
    let v: Vec<Wyche> = include_str!("kat/p256_wycheproof.kat.txt")
        .lines()
        .filter(|l| !l.trim().is_empty() && !l.starts_with('#'))
        .map(|l| {
            let f: Vec<&str> = l.split_whitespace().collect();
            assert_eq!(f.len(), 6, "bad vector line {l}");
            let bytes = |s: &str| if s == "-" { vec![] } else { hex(s) };
            Wyche { tc: f[0].parse().unwrap(), valid: f[1] == "valid", pk: hex(f[2]), msg: bytes(f[3]), sig: bytes(f[4]), flags: f[5].to_string() }
        })
        .collect();
    assert_eq!(v.len(), 484);
    v
}

/// The statement and signature of a vector whose DER parses strictly.
fn wyche_instance(w: &Wyche) -> Option<(Pt, U256, U256, U256)> {
    let pk = PublicKey::from_sec1(&w.pk).expect("vector keys are valid points");
    let (r, s) = parse_der_signature(&w.sig)?;
    let e = U256::from_be_bytes(&sha256(&w.msg));
    Some((Pt::affine(pk.x(), pk.y()), e, U256::from_be_bytes(&r), U256::from_be_bytes(&s)))
}

fn in_range(v: &U256) -> bool {
    !v.is_zero() && *v < N
}

#[test]
fn wycheproof_valid_have_satisfying_assignments() {
    let c = EcdsaCircuit::get();
    let mut n = 0;
    for w in wycheproof().iter().filter(|w| w.valid) {
        let (q, e, r, s) = wyche_instance(w).unwrap_or_else(|| panic!("tc {} parses", w.tc));
        let a = c.assign(&q, &e, &Choices::honest(&q, &e, &r, &s));
        assert!(a.closes, "tc {} ({})", w.tc, w.flags);
        assert_eq!(c.first_violation(&a), None, "tc {} ({})", w.tc, w.flags);
        n += 1;
    }
    assert_eq!(n, 174);
    println!("wycheproof: {n} valid vectors have an assignment satisfying every gate");
}

#[test]
fn wycheproof_invalid_have_no_honest_assignment() {
    // An invalid vector is inside the statement when its DER is strict and `r, s` are in
    // `[1, n - 1]`: then verification fails arithmetically and the assignment built from it does
    // not close. The others are malformed encodings or out-of-range integers, which the circuit
    // never sees: its statement is about `(Q, e)` and hides the signature.
    let c = EcdsaCircuit::get();
    let (mut covered, mut outside) = (0, 0);
    for w in wycheproof().iter().filter(|w| !w.valid) {
        let inst = wyche_instance(w).filter(|(_, _, r, s)| in_range(r) && in_range(s));
        let Some((q, e, r, s)) = inst else {
            outside += 1;
            continue;
        };
        let pk = PublicKey::from_affine(q.x, q.y).expect("key");
        assert!(!verify_prehash(&pk, &e.to_be_bytes(), &r.to_be_bytes(), &s.to_be_bytes()), "tc {}", w.tc);
        let a = c.assign(&q, &e, &Choices::honest(&q, &e, &r, &s));
        assert!(!a.closes, "tc {} ({})", w.tc, w.flags);
        assert!(a.result.inf || c.first_violation(&a).is_some(), "tc {} ({})", w.tc, w.flags);
        covered += 1;
    }
    assert_eq!((covered, outside), (23, 287), "classification of the invalid vectors changed");
    println!("wycheproof: {covered} invalid vectors inside the statement have no closing assignment; {outside} are malformed or out of range");
}

/// Prove and verify the vectors with the given flag.
fn prove_flagged(flag: &str, seed: u8) -> usize {
    let mut rng = XofRng::from_seed([seed; 32]);
    let mut n = 0;
    for w in wycheproof().iter().filter(|w| w.valid && w.flags.split(',').any(|f| f == flag)) {
        let (q, e, r, s) = wyche_instance(w).expect("parses");
        let proof = prove(&q.x, &q.y, &e, &r, &s, &mut rng).unwrap_or_else(|| panic!("tc {} closes", w.tc));
        verify(&q.x, &q.y, &e, &proof).unwrap_or_else(|err| panic!("tc {}: {err:?}", w.tc));
        n += 1;
    }
    n
}

#[test]
fn wycheproof_point_duplication_and_shamir_edge_cases_prove() {
    let n = prove_flagged("PointDuplication", 10) + prove_flagged("EdgeCaseShamirMultiplication", 11);
    assert!(n >= 2, "{n} edge-case vectors proved");
    println!("wycheproof: {n} point-duplication and Shamir edge-case vectors prove and verify");
}

#[test]
#[ignore = "proves all 174 valid Wycheproof vectors, about 15 s each"]
fn wycheproof_all_valid_prove() {
    let c = EcdsaCircuit::get();
    let mut rng = XofRng::from_seed([12; 32]);
    for w in wycheproof().iter().filter(|w| w.valid) {
        let (q, e, r, s) = wyche_instance(w).expect("parses");
        let a = c.assign(&q, &e, &Choices::honest(&q, &e, &r, &s));
        verify(&q.x, &q.y, &e, &c.prove_assignment(&a, &mut rng)).unwrap_or_else(|err| panic!("tc {}: {err:?}", w.tc));
    }
}
