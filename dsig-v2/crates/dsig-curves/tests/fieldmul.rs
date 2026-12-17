//! The Lean-emitted multiplication modulo `2^255 - 19` (`Dsig.Curves.Circuits.fieldMulCircuit`)
//! run on the slab prover, checked against big-integer arithmetic.

use dsig_binfield::BinZkProfile;
use dsig_curves::{Artifact, FIELDMUL, FIELDMUL_CHAIN_32, Recipe, no_hints};
use dsig_field::rng::XofRng;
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
        let w = r.run(&ab, &no_hints).unwrap();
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
    let w = r.run(&ab, &no_hints).unwrap();
    let io = pub_io(&c, &w);
    let mut rng = XofRng::from_seed([3; 32]);
    let proof =
        prove_slab_circuit(&c, &io, &w, b"curves", BinZkProfile::Everyday80, &mut rng)
            .unwrap();
    verify_slab_circuit(&c, &io, b"curves", BinZkProfile::Everyday80, &proof).unwrap();
    let mut other = io.clone();
    other[8] ^= 1;
    assert!(
        verify_slab_circuit(&c, &other, b"curves", BinZkProfile::Everyday80, &proof)
            .is_err()
    );
    let mut w2 = w.clone();
    w2[109] ^= 1;
    assert!(matches!(c.check_witness(&pub_io(&c, &w2), &w2), Err(SlabCircuitError::AndRowUnsatisfied(_))));
}

#[test]
fn fieldmul_chain_computes_a_times_b_to_the_n() {
    let (c, r) = load(FIELDMUL_CHAIN_32);
    let ab = operand_pairs()[9];
    let w = r.run(&ab, &no_hints).unwrap();
    let io = pub_io(&c, &w);
    c.check_witness(&io, &w).unwrap();
    let (a, b, out) = (big(&io[0..4]), big(&io[4..8]), big(&io[8..12]));
    assert_eq!(out % p(), (a * b.modpow(&BigUint::from(32u8), &p())) % p());
}
