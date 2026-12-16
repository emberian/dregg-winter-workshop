// SPDX-License-Identifier: Apache-2.0 OR MIT
//! A negative eligibility check for using the existing projection transcript
//! as a closed-weight service. This is an honest proof, with WHIR commitments
//! for both model and activations. The distinguisher reads one field triple.
use bonsai_model::four_russians_sumcheck::{
    whir::{
        prove_batched_prefill_four_russians_whir, verify_batched_prefill_four_russians_whir,
        ActivationBinding, BatchedPrefillProof, PrefillProjection, TableLayout, WeightAuth,
        WhirModelCheckpoint, MAX_WHIR_TABLE_VARS,
    },
    B61Ext5 as E, FourRussiansTranscript, Fp, PackedFourRussiansTernary,
};

const N: usize = 4;
const K: usize = 128;

fn checkpoint(sign: i8) -> WhirModelCheckpoint {
    let mut trits = vec![0; N * K];
    for row in trits.chunks_exact_mut(K) {
        row[0] = 1;
        row[1] = sign;
    }
    // An exact f16 scale of 2^-24 maps to the dyadic integer 1.
    let weight =
        PackedFourRussiansTernary::from_trits_with_group128_scales(N, K, &trits, vec![1; N])
            .unwrap();
    let mut x = vec![0; K];
    x[0] = 1;
    assert_eq!(weight.cleartext_gemm_i128(&x, 1), vec![1; N]);
    let mut model = WhirModelCheckpoint::new(vec![weight]).unwrap();
    model.commit().unwrap();
    model
}

fn recover(first: (E, E, E)) -> i8 {
    let (q0, q1, q2) = first;
    assert_eq!((q0, q1), (E::ONE, E::ZERO));
    if q2 == E::ZERO - E::ONE {
        1
    } else {
        assert_eq!(q2, E::from_u64(3));
        -1
    }
}

fn transcript() -> FourRussiansTranscript {
    FourRussiansTranscript::new(b"epoch27/closed-weight-boundary/v1")
}

fn verify(cp: &WhirModelCheckpoint, proof: &BatchedPrefillProof) -> bool {
    verify_batched_prefill_four_russians_whir(&mut transcript(), proof, cp.public().unwrap())
        .is_ok()
}

// The current WHIR layout rounds both dimensions independently. Check
// the whole 27B schedule without allocating the padded matrices.
fn check_layout() {
    let mut trunk = Vec::new();
    for i in 0..64 {
        let mixer = if i % 4 == 3 { 14336 } else { 16384 };
        trunk.extend([(mixer, 5120), (5120, 6144), (34816, 5120), (5120, 17408)]);
    }
    assert_eq!(trunk.len(), 256);
    assert!(TableLayout::plan(&trunk).is_err());
    assert!(trunk
        .iter()
        .all(|&shape| TableLayout::plan(&[shape]).is_ok()));
    let head = (248320, 5120);
    assert!(TableLayout::plan(&[head]).is_err());
    assert!(TableLayout::plan(&[(head.0 / 2, head.1)]).is_ok());
    let padded: usize = trunk
        .iter()
        .chain([head].iter())
        .map(|&(n, k)| n.next_power_of_two() * k.next_power_of_two())
        .sum();
    let tables = padded.div_ceil(1usize << MAX_WHIR_TABLE_VARS);
    assert_eq!(tables, 62);
    println!("27B projection-only padded_cells={padded} minimum_full_tables={tables} single_head_refused=true");
}

fn main() {
    check_layout();
    let mut x = [Fp::ZERO; K];
    x[0] = Fp::ONE;
    let y = [Fp::ONE; N];
    let block = [PrefillProjection {
        matrix_idx: 0,
        t_tok: 1,
        x: &x,
        y: &y,
    }];
    let models = [checkpoint(-1), checkpoint(1)];
    for (i, model) in models.iter().enumerate() {
        let expected = [-1, 1][i];
        let mut proof = prove_batched_prefill_four_russians_whir(
            &mut transcript(),
            model,
            &block,
            WeightAuth::WhirCheckpoint,
            ActivationBinding::WhirCommitted,
        )
        .unwrap();
        assert!(verify(model, &proof));
        assert!(!verify(&models[1 - i], &proof));
        let first = proof.projections[0].round_polys[0];
        assert_eq!(recover(first), expected);
        proof.projections[0].round_polys[0].2 = first.2 + E::ONE;
        assert!(!verify(model, &proof));
        println!(
            "sign={expected:+} q2={} verified=true other_checkpoint=false altered_q2=false",
            if expected == 1 { -1 } else { 3 }
        );
    }
    println!("Observed both model signs from round one for identical x and y");
}
