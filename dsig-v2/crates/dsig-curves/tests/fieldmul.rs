//! The Lean-emitted multiplication modulo `2^255 - 19` (`Dsig.Curves.Circuits.fieldMulCircuit`)
//! run on the slab prover, checked against big-integer arithmetic, and the hint that fills its
//! words checked against the two sum rows Lean `Fp25519.fieldMul` writes.

use dsig_binfield::BinZkProfile;
use dsig_curves::{Artifact, FIELDMUL, FIELDMUL_CHAIN_32, Recipe, curve_hints, field_mul_words};
use dsig_field::rng::XofRng;
use dsig_slab::intmul::{LinShape, ProdShape, SumShape, WEIGHT_ONE, Weight};
use dsig_slab::slab_circuit::{
    LoadedSlabCircuit, SlabCircuitError, prove_slab_circuit, verify_slab_circuit,
};
use num_bigint::BigUint;

fn p() -> BigUint {
    (BigUint::from(1u8) << 255u32) - 19u8
}

fn big(ws: &[u64]) -> BigUint {
    ws.iter().rev().fold(BigUint::from(0u8), |acc, &w| (acc << 64u32) + w)
}

fn load(name: &str) -> (LoadedSlabCircuit, Recipe) {
    let a = Artifact::load(name).unwrap();
    (LoadedSlabCircuit::from_slbc_bytes(&a.slbc).unwrap(), Recipe::from_bytes(&a.wrec).unwrap())
}

fn pub_io(c: &LoadedSlabCircuit, w: &[u64]) -> Vec<u64> {
    c.pub_io_words().iter().map(|&i| w[i]).collect()
}

fn operand_pairs() -> Vec<[u64; 8]> {
    let p_minus_1 = [0xFFFF_FFFF_FFFF_FFEC, u64::MAX, u64::MAX, 0x7FFF_FFFF_FFFF_FFFF];
    let mut out = vec![
        [0; 8],
        [u64::MAX; 8],
        [p_minus_1[0], p_minus_1[1], p_minus_1[2], p_minus_1[3], p_minus_1[0], p_minus_1[1], p_minus_1[2], p_minus_1[3]],
        [1, 0, 0, 0, u64::MAX, u64::MAX, u64::MAX, u64::MAX],
        // 2^255 - 19 + 38 (= 2^255 + 19) times 2^256 - 1
        [19, 0, 0, 1 << 63, u64::MAX, u64::MAX, u64::MAX, u64::MAX],
    ];
    let mut rng = XofRng::from_seed([25; 32]);
    for _ in 0..64 {
        out.push(std::array::from_fn(|_| rng.next_u64()));
    }
    out
}

#[test]
fn fieldmul_output_is_the_product_mod_p() {
    let (c, r) = load(FIELDMUL);
    for ab in operand_pairs() {
        let w = r.run(&ab, &curve_hints).unwrap();
        let io = pub_io(&c, &w);
        c.check_witness(&io, &w).unwrap();
        let (a, b, out) = (big(&io[0..4]), big(&io[4..8]), big(&io[8..12]));
        assert_eq!(out % p(), (a * b) % p());
    }
}

/// A statement naming any other product is not satisfiable by the trace that proves the true one,
/// and its proof does not verify against the true statement.
#[test]
fn fieldmul_proof_binds_the_product() {
    let (c, r) = load(FIELDMUL);
    let ab = operand_pairs()[7];
    let w = r.run(&ab, &curve_hints).unwrap();
    let io = pub_io(&c, &w);
    let mut rng = XofRng::from_seed([3; 32]);
    let proof =
        prove_slab_circuit(&c, &io, &w, b"curves", BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain, &mut rng)
            .unwrap();
    verify_slab_circuit(&c, &io, b"curves", BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain, &proof).unwrap();
    let mut other = io.clone();
    other[8] ^= 1;
    assert!(
        verify_slab_circuit(&c, &other, b"curves", BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain, &proof)
            .is_err()
    );
    // A changed word of the quotient `q` (word 12) makes the first sum row false.
    assert_eq!(w.len(), 19, "the operands, then the 11 words of one field multiplication");
    let mut w2 = w.clone();
    w2[12] ^= 1;
    assert_eq!(c.check_witness(&pub_io(&c, &w2), &w2), Err(SlabCircuitError::Unsatisfied { at: Some(dsig_slab::slab_circuit::Location::MulRow(0)) }));
}

#[test]
fn fieldmul_chain_computes_a_times_b_to_the_n() {
    let (c, r) = load(FIELDMUL_CHAIN_32);
    let ab = operand_pairs()[9];
    let w = r.run(&ab, &curve_hints).unwrap();
    let io = pub_io(&c, &w);
    c.check_witness(&io, &w).unwrap();
    let (a, b, out) = (big(&io[0..4]), big(&io[4..8]), big(&io[8..12]));
    assert_eq!(out % p(), (a * b.modpow(&BigUint::from(32u8), &p())) % p());
}

/// The two sum rows of Lean `Fp25519.fieldMul`, as written there: row M is
/// `a b = p q + r` over 256-bit `a`, `b`, `r` and 258-bit `q`; row N is the same modulo `2^200`
/// carried by `t`: `S = r_200 + 2^200 t + (2^320 - 1 - 19) q_200`, `S` the low part of `a b`.
fn fieldmul_rows() -> (SumShape, SumShape) {
    let p: Weight = [0xFFFF_FFFF_FFFF_FFED, u64::MAX, u64::MAX, 0x7FFF_FFFF_FFFF_FFFF, 0];
    let two_128: Weight = [0, 0, 1, 0, 0];
    let two_200: Weight = [0, 0, 0, 1 << 8, 0];
    let minus_19: Weight = [!19, u64::MAX, u64::MAX, u64::MAX, u64::MAX];
    let m = SumShape {
        prods: vec![ProdShape { weight: WEIGHT_ONE, a_bits: 256, b_bits: 256 }],
        lins: vec![LinShape { weight: p, bits: 258 }, LinShape { weight: WEIGHT_ONE, bits: 256 }],
    };
    let n = SumShape {
        prods: vec![
            ProdShape { weight: WEIGHT_ONE, a_bits: 128, b_bits: 128 },
            ProdShape { weight: two_128, a_bits: 72, b_bits: 72 },
            ProdShape { weight: two_128, a_bits: 72, b_bits: 72 },
        ],
        lins: vec![
            LinShape { weight: WEIGHT_ONE, bits: 200 },
            LinShape { weight: two_200, bits: 74 },
            LinShape { weight: minus_19, bits: 200 },
        ],
    };
    (m, n)
}

/// The values of the words rows M and N name, in the order of their runs, for operands `a`, `b`
/// and the hint's words `h` (`r = h[0..4]`, `q = h[4..9]`, `t = h[9..11]`).
fn fieldmul_row_values(a: &[u64], b: &[u64], h: &[u64; 11]) -> (Vec<u64>, Vec<u64>) {
    let (r, q, t) = (&h[0..4], &h[4..9], &h[9..11]);
    let m = [a, b, q, r].concat();
    let n = [&a[0..2], &b[0..2], &a[0..2], &b[2..4], &a[2..4], &b[0..2], r, t, &q[0..4]].concat();
    (m, n)
}

#[test]
fn fieldmul_hint_words_satisfy_both_sum_rows() {
    let (m, n) = fieldmul_rows();
    assert!(m.valid() && n.valid());
    let p = [0xFFFF_FFFF_FFFF_FFEDu64, u64::MAX, u64::MAX, 0x7FFF_FFFF_FFFF_FFFF];
    let p_minus_1 = [p[0] - 1, p[1], p[2], p[3]];
    let edges = [[0u64; 4], [1, 0, 0, 0], p_minus_1, p, [u64::MAX; 4]];
    let mut pairs: Vec<([u64; 4], [u64; 4])> = Vec::new();
    for &x in &edges {
        for &y in &edges {
            pairs.push((x, y));
        }
    }
    let mut rng = XofRng::from_seed([6; 32]);
    for _ in 0..256 {
        pairs.push((std::array::from_fn(|_| rng.next_u64()), std::array::from_fn(|_| rng.next_u64())));
    }
    for (a, b) in pairs {
        let h = field_mul_words(a, b);
        let args = [a, b].concat();
        assert!((0..11).all(|k| curve_hints(6, k, &args) == Some(h[k as usize])), "hint kind 6 is field_mul_words");
        assert_eq!(big(&h[0..4]), (big(&a) * big(&b)) % self::p(), "r is the product mod p");
        assert!(h[8] < 4 && h[10] < 1 << 10, "q has 258 bits and t 74");
        let (vm, vn) = fieldmul_row_values(&a, &b, &h);
        assert!(m.holds(&vm), "row M for {a:x?} * {b:x?}");
        assert!(n.holds(&vn), "row N for {a:x?} * {b:x?}");
        // A changed word of r, q or t makes a row false.
        for k in [0usize, 3, 4, 8, 9] {
            let mut bad = h;
            bad[k] ^= 1;
            let (bm, bn) = fieldmul_row_values(&a, &b, &bad);
            assert!(!(m.holds(&bm) && n.holds(&bn)), "word {k} changed for {a:x?} * {b:x?}");
        }
    }
}

/// The compiled Lean check (`dsig_slab::witness_proof::lean_check`, Lean `check_iff_sat4`: the
/// sum rows' congruences modulo `2^320 - 1` in scalar code) accepts every operand pair's trace and
/// the chained multiplication's, and on every trace with one word changed it refuses exactly where
/// Lean's locator names a failing constraint.
#[test]
fn fieldmul_lean_check_and_locate() {
    use dsig_slab::witness_proof::{lean_check, lean_checkable, lean_locate};
    let a = Artifact::load(FIELDMUL).unwrap();
    let (c, r) = load(FIELDMUL);
    assert!(lean_checkable(&a.slbc));
    let mut refused = 0;
    for ab in operand_pairs().into_iter().take(12) {
        let w = r.run(&ab, &curve_hints).unwrap();
        let io = pub_io(&c, &w);
        assert!(lean_check(&a.slbc, &io, &w));
        for i in 0..w.len() {
            for flip in [1u64, 1 << 63, !0] {
                let mut v = w.clone();
                v[i] ^= flip;
                let io = pub_io(&c, &v);
                let none = lean_locate(&a.slbc, false, &io, &v) == 0;
                assert_eq!(lean_check(&a.slbc, &io, &v), none, "word {i} flip {flip:#x}");
                refused += usize::from(!none);
            }
        }
    }
    assert!(refused > 0);
    let a = Artifact::load(FIELDMUL_CHAIN_32).unwrap();
    let (c, r) = load(FIELDMUL_CHAIN_32);
    let w = r.run(&operand_pairs()[9], &curve_hints).unwrap();
    let io = pub_io(&c, &w);
    assert!(lean_check(&a.slbc, &io, &w) && c.check_witness(&io, &w).is_ok());
    let mut v = w.clone();
    v[w.len() - 1] ^= 1;
    let io = pub_io(&c, &v);
    assert_eq!(lean_check(&a.slbc, &io, &v), c.check_witness(&io, &v).is_ok());
}
