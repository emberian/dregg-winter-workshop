use dsig_binfield::poly::mle_eval_bits;
use dsig_binfield::{BinExt192, BinTarget, Destination};

use super::*;
use crate::hidden::harness;
use crate::intmul::MulField;
use crate::slab::{SlabProver, SlabVerifier};

const LANES: usize = 5;
/// Fields of 4, 8, 64 and 128 bits in lanes of eight words.
const FIELDS: [OneHotField; 4] =
    [OneHotField { at: 68, vars: 2 }, OneHotField { at: 72, vars: 3 }, OneHotField { at: 192, vars: 6 }, OneHotField { at: 256, vars: 7 }];

fn fixture(seed: u8) -> (Layout, FrobeniusOneHotCo, Vec<u64>) {
    let layout = Layout::new(&[("other", 9), ("host", 6 + 3 + LANES)]).unwrap();
    let host = LaneHost { seg: layout.id("host").unwrap(), word_vars: 3, lane_vars: LANES };
    let co = FrobeniusOneHotCo::new(&layout, host, FIELDS.to_vec()).unwrap();
    let mut rng = XofRng::from_seed([seed; 32]);
    let mut words = vec![0u64; layout.words()];
    words[layout.word_range(host.seg)].fill_with(|| rng.next_u64());
    let start = layout.word_range(host.seg).start;
    for j in 0..1 << LANES {
        for f in FIELDS {
            let pick = (rng.next_u64() % (1 + (1 << f.vars))) as usize;
            set_field(&mut words[start + 8 * j..start + 8 * (j + 1)], f, &[pick][..usize::from(pick < 1 << f.vars)]);
        }
    }
    (layout, co, words)
}

fn set_field(lane: &mut [u64], f: OneHotField, set: &[usize]) {
    for v in 0..1 << f.vars {
        let at = f.at + v;
        lane[at / 64] = lane[at / 64] & !(1 << (at % 64)) | u64::from(set.contains(&v)) << (at % 64);
    }
}

fn run<E: MulField>(layout: &Layout, words: &[u64], co: &FrobeniusOneHotCo<E>) -> Result<(), String> {
    let (target, dest) = (BinTarget::Everyday80, Destination::Offchain);
    let mut t = BinTranscript::new(b"one-hot");
    let mut sp = SlabProver::commit(layout.clone(), words.to_vec(), target, dest, b"", &mut t).unwrap().over::<E>();
    let proof = sp.run(co, &mut XofRng::from_seed([1; 32]), &mut t).map_err(|e| format!("prove: {e:?}"))?;
    let opening = sp.open(&mut t).unwrap();
    assert_eq!(FrobeniusOneHotProof::<E>::decode(&proof.to_bytes()).as_ref(), Some(&proof));
    assert_eq!(proof.evals.len(), FIELDS.len(), "two evaluations a field");
    let mut t = BinTranscript::new(b"one-hot");
    let mut sv = SlabVerifier::new(layout.clone(), &opening.commitment, target, dest, b"", &mut t).unwrap().over::<E>();
    sv.run(co, &proof, &mut t).map_err(|e| format!("run: {e:?}"))?;
    sv.finish(&opening, &mut t).map_err(|e| format!("finish: {e:?}"))
}

/// Honest fields (one bit or none) are accepted and leave two true claims each. A second bit is
/// refused, and a third one too, whose parity is that of an honest field.
fn accepts_one_hot_and_refuses_more<E: MulField>() {
    let (layout, co, words) = fixture(3);
    let co = co.over::<E>();
    run(&layout, &words, &co).unwrap();
    let (_, claims) = co.prove(&Bits { layout: &layout, words: &words }, &mut XofRng::from_seed([1; 32]), &mut BinTranscript::new(b"c")).unwrap();
    assert_eq!(claims.len(), 2 * FIELDS.len());
    for (z, v) in &claims {
        assert_eq!(mle_eval_bits(&words, z), *v);
    }
    let start = layout.word_range(co.host.seg).start;
    for f in FIELDS {
        for set in [&[0usize, 3][..], &[0, 1, 3], &[1, 2, 3]] {
            let mut bad = words.clone();
            let j = 11;
            set_field(&mut bad[start + 8 * j..start + 8 * (j + 1)], f, set);
            assert_eq!(run(&layout, &bad, &co).unwrap_err(), "run: Coprocessor(Final)", "{f:?} {set:?}");
        }
    }
}

#[test]
fn frobenius_one_hot_at_192() {
    accepts_one_hot_and_refuses_more::<BinExt192>();
}

#[test]
fn frobenius_one_hot_at_320() {
    accepts_one_hot_and_refuses_more::<BinExt>();
}

/// `eq(r, u)^3 = C(r) eq(r', u)` at every Boolean `u`, and a root of `1 + x + x^2` has no such point.
fn cube_identity<E: ChallengeField>() {
    let mut t = BinTranscript::new(b"cube");
    let r: Vec<E> = t.challenge_fields(5);
    let (c, twisted) = frobenius_point(&r).unwrap();
    for (e, d) in eq_table(&r).into_iter().zip(eq_table(&twisted)) {
        assert_eq!(e.square() * e, c * d);
    }
    // `g^((2^BITS - 1) / 3)` is a primitive cube root of one: an exponent of alternating bits.
    let mut omega = E::ONE;
    for i in (0..E::BITS).rev() {
        omega = omega.square();
        if i % 2 == 0 {
            omega *= E::GENERATOR;
        }
    }
    assert_eq!(E::ONE + omega + omega.square(), E::ZERO);
    assert_eq!(frobenius_point(&[r[0], omega]), None);
}

#[test]
fn the_cube_of_the_equality_weight_is_a_scaled_equality_weight() {
    cube_identity::<BinExt192>();
    cube_identity::<BinExt>();
}

#[test]
fn frobenius_one_hot_hiding() {
    let (layout, co, a) = fixture(3);
    let (_, _, b) = fixture(4);
    let sent = |p: &FrobeniusOneHotProof| [p.rounds.concat(), p.evals.concat()].concat();
    let proof = harness::run(&layout, &a, &co, harness::Variant::default()).unwrap();
    assert_eq!(sent(proof.inner()).len(), co.hidden_shape(&layout).sends);
    assert_eq!(proof.products().len(), co.hidden_shape(&layout).products);
    harness::one_view_two_witnesses(&layout, &co, &a, &b, &sent);
    let mut bad = a;
    let start = layout.word_range(co.host.seg).start;
    set_field(&mut bad[start..start + 8], FIELDS[1], &[0, 1, 2]);
    harness::false_table_outcomes(&layout, &bad, &co, 0);
}

#[test]
fn fields_outside_the_lane_are_refused() {
    let (layout, co, _) = fixture(3);
    for f in [OneHotField { at: 2, vars: 2 }, OneHotField { at: 512, vars: 2 }, OneHotField { at: 0, vars: 10 }, OneHotField { at: 0, vars: 0 }] {
        assert_eq!(FrobeniusOneHotCo::new(&layout, co.host, vec![f]).unwrap_err(), OneHotError::Shape);
    }
    let host = LaneHost { lane_vars: LANES + 1, ..co.host };
    assert_eq!(FrobeniusOneHotCo::new(&layout, host, FIELDS.to_vec()).unwrap_err(), OneHotError::Shape);
}
