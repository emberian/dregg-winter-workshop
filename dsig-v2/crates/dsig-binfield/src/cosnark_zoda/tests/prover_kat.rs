//! Captured from main at f9c6ca3ed before changing any prover in this series.
//! Public test coins only. Pin the CPU provers' full output, including seat openings,
//! all five mask limbs and the next transcript draw (also checked against the verifier).
//! These aggregates have no wire encoder. For this test SHA3-256 covers commitment,
//! proof and draw in that order. Use wire::Writer little-endian primitives, full
//! digests, counted vectors, inline arrays, word presence flags and the existing
//! ZODA commitment and ZK sumcheck encodings. Destructure exhaustively so adding
//! a proof field requires deciding how to include it here.

use super::*;
use crate::pcs::TreeOpening;
use crate::pcs::prefix::{PrefixZkBlind, open_prefix_hiding, verify_prefix};
use crate::poly::mle_eval_bits;
use crate::wire::Writer;

trait Kat {
    fn put(&self, w: &mut Writer);
}

impl Kat for u64 {
    fn put(&self, w: &mut Writer) { w.word(*self); }
}
impl Kat for GF2_64 {
    fn put(&self, w: &mut Writer) { w.gf64(*self); }
}
impl Kat for BinExt {
    fn put(&self, w: &mut Writer) { w.ext(*self); }
}
impl Kat for BinDigest {
    fn put(&self, w: &mut Writer) { w.digest(self); }
}
impl Kat for ZodaCommitment {
    fn put(&self, w: &mut Writer) { w.part(&self.to_bytes()); }
}
impl Kat for ZkSumcheckProof {
    fn put(&self, w: &mut Writer) { w.part(&self.to_bytes()); }
}
impl<T: Kat, const N: usize> Kat for [T; N] {
    fn put(&self, w: &mut Writer) {
        for x in self { x.put(w); }
    }
}
impl<T: Kat> Kat for Vec<T> {
    fn put(&self, w: &mut Writer) {
        w.count(self.len());
        for x in self { x.put(w); }
    }
}
impl<T: Kat> Kat for Option<T> {
    fn put(&self, w: &mut Writer) {
        w.flag(self.is_some() as u8);
        if let Some(x) = self { x.put(w); }
    }
}
impl<T: Kat> Kat for Box<T> {
    fn put(&self, w: &mut Writer) { self.as_ref().put(w); }
}

macro_rules! fields {
    ($ty:ident, $($field:ident),+) => {
        impl Kat for $ty {
            fn put(&self, w: &mut Writer) {
                let Self { $($field),+ } = self;
                $($field.put(w);)+
            }
        }
    };
}

fields!(TreeOpening, base_fibers, ext_fibers, siblings);
fields!(PrefixZkBlind, blind_root, u_trace, a_trace, c_data_masked, sc_mask_sum,
    unif_sumcheck, m_stage1_eval, blind_opening);
fields!(PrefixBinPcsProof, lane_evals, stage0_sumcheck, col_sumcheck, fold_terms,
    inner_roots, final_coeffs, openings, pow_nonce, zk_blind);
fields!(CoPrefixCommitment, seat_roots);
fields!(CoPrefixSeatStage0, base_fibers, siblings);
fields!(CoQuadSumcheckProof, sumcheck, a_eval, b_eval, c_eval);
fields!(CoPrefixProof, anchor_value, quad_sumcheck, inner, seat_stage0);
fields!(CoZodaCommitment, seat_commitments, hiding_mask_commitments);
fields!(CoZodaMaskLimbOpening, y_r, w_r_prime, seat_x_rows, seat_y_cols,
    seat_siblings_x, seat_siblings_y, seat_siblings_z);
fields!(CoZodaProof, relation_sumcheck_rounds, hiding_mask_sum, y_r, w_r_prime,
    seat_x_rows, seat_y_cols, seat_siblings_x, seat_siblings_y, seat_siblings_z,
    hiding_mask_openings, pow_nonce);

fn pin(com: &impl Kat, proof: &impl Kat, mut tp: BinTranscript, mut tv: BinTranscript, expected: &str) {
    let next = tp.challenge_ext();
    assert_eq!(next, tv.challenge_ext());
    let mut w = Writer::new();
    com.put(&mut w);
    proof.put(&mut w);
    w.ext(next);
    let bytes = w.finish();
    let digest = dsig_field::keccak::sha3_256(&bytes);
    let actual: String = digest.iter().map(|b| format!("{b:02x}")).collect();
    assert_eq!(actual, expected, "{} bytes including the next draw", bytes.len());
}

fn rng(seed: u8) -> SeatRng {
    SeatRng::from_fixed_seed_for_testing([seed; 32])
}

#[test]
fn co_zoda_hiding() {
    // Three shares of a zero-padded row-major matrix. Draw the data rectangle,
    // row point, column point and XOR shares consecutively from seed 0x73.
    let plan = TensorZodaPlan::new(8, 8, 2, 2, ZodaSecurityTarget::Das80).unwrap();
    let shape = CoZodaHidingShape {
        data_rows: plan.rows() - (plan.sample_rows + 5),
        data_cols: plan.cols() - (plan.sample_cols + 5),
        hiding_rows: plan.sample_rows + 5,
        hiding_cols: plan.sample_cols + 5,
    };
    let mut input = rng(0x73);
    let mut words = vec![0; plan.rows() * plan.cols()];
    for row in words.chunks_exact_mut(plan.cols()).take(shape.data_rows) {
        for x in &mut row[..shape.data_cols] { *x = input.next_u64(); }
    }
    let r_row: Vec<_> = (0..plan.row_vars).map(|_| input.next_ext()).collect();
    let r_col: Vec<_> = (0..plan.col_vars).map(|_| input.next_ext()).collect();
    let table: Vec<_> = words.iter().copied().map(GF2_64).collect();
    let expected_eval = mle_eval_gf64(&table, &[&r_col[..], &r_row[..]].concat());
    let shares = split_additive_binary_shares_with_rng(&words, 3, &mut input);
    let linear_constraints = vec![LinearWordConstraint {
        terms: vec![(0, BinExt::ONE)], target: BinExt::from_gf64(table[0]),
    }];
    let stmt = CoZodaStatement {
        plan, n_parties: 3, r_row, r_col, expected_eval, linear_constraints, hiding_shape: Some(shape),
    };
    let mut tp = BinTranscript::new(b"kat/co-zoda");
    let mut tv = tp.clone();
    let (com, proof, value) = prove_co_zoda_inner(
        CoProverConfig::dishonest_majority(3).unwrap(), &stmt.plan, &shares,
        &stmt.r_row, &stmt.r_col, expected_eval, &stmt.linear_constraints, stmt.hiding_shape,
        &mut [0x31, 0x32, 0x33].map(rng), vec![0, 1, 2], TamperSpec::None, None, &mut tp,
    ).unwrap();
    assert_eq!(value, expected_eval);
    assert_eq!(verify_co_zoda(&stmt, &com, &proof, &mut tv).unwrap(), value);
    pin(&com, &proof, tp, tv,
        "dc072f445f6324beb446bfd1ccf9fd110d1f6bd94d0a50caf790e979aa0190bb");
}

#[test]
fn co_prefix() {
    // Two linear claims and a quadratic block, including the shared blind proof
    // and three independent stage-zero openings. Separate witness, split and seat seeds.
    let (stmt, words) = make_valid_prefix_instance(&qrom128_hiding_plan(), 3, 0x13);
    let shares = split_additive_binary_shares_with_rng(&words, 3, &mut rng(0x14));
    let mut tp = BinTranscript::new(b"kat/co-prefix");
    let mut tv = tp.clone();
    let (com, proof) = prove_co_prefix_binpcs_inner(
        CoProverConfig::dishonest_majority(3).unwrap(), &stmt, &shares,
        &mut [0x41, 0x42, 0x43].map(rng), vec![0, 1, 2], TamperSpec::None, None, &mut tp,
    ).unwrap();
    verify_co_prefix_binpcs(&stmt, &com, &proof, &mut tv).unwrap();
    pin(&com, &proof, tp, tv,
        "d56b289e89bd0cc5074f8b4f4183c6afc2ffdac5c725c79cfe8116a9f9531bb5");
}

#[test]
fn hiding_prefix() {
    // Draw live words then two evaluation points. Replay the pad stream in table
    // order to compute both claims independently. The opener derives its own tape.
    let params = BinPcsParams::for_target(20, BinTarget::Classical128).unwrap();
    let plan = PrefixBinPcs::new_hiding(params, 10, 16).unwrap();
    let mut input = rng(0x51);
    let words: Vec<_> = (0..plan.live_data_words()).map(|_| input.next_u64()).collect();
    let mut pads = rng(0x52);
    let (com, state) = commit_prefix_hiding(&plan, &words, || pads.next_u64()).unwrap();
    let mut full = vec![0; 1 << plan.params().word_vars];
    for (&row, data) in plan.data_rows().iter().zip(words.chunks_exact(plan.row_words())) {
        let off = row * plan.row_words();
        full[off..off + data.len()].copy_from_slice(data);
    }
    let mut pads = rng(0x52);
    for (i, x) in full.iter_mut().enumerate() {
        if plan.is_uniform_word(i) { *x = pads.next_u64(); }
    }
    let claims = [(); 2].map(|_| {
        let z: Vec<_> = (0..20).map(|_| input.next_ext()).collect();
        let value = mle_eval_bits(&full, &z);
        (z, value)
    });
    let mut tp = BinTranscript::new(b"kat/hiding-prefix");
    let mut tv = tp.clone();
    let (proof, _) = open_prefix_hiding(&state, &claims, None, &mut tp).unwrap();
    verify_prefix(&plan, &com, &claims, &proof, &mut tv).unwrap();
    pin(&com.root, &proof, tp, tv,
        "e26fbeecc131b0e3df1ada04a771d8b15906c865f4c4fa7ed4e1a5afbdf5406e");
}
