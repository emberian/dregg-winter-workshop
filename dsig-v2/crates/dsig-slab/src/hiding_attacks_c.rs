//! Attacks on the hiding `IntMulZkCo`: every prover message of its proof must be bound by the
//! coprocessor's own checks or by the spine's mask-bank opening, in both batch modes.

use dsig_binfield::BinExt;
use dsig_binfield::BinTranscript;
use dsig_field::rng::XofRng;

use crate::intmul::{IntMulInstance, IntMulMode, IntMulZkCo, IntMulZkProof};
use crate::layout::Layout;
use crate::zk::{ZkCoProver, ZkOpening, ZkSlabProver, ZkSlabVerifier};

const STATEMENT: &[u8] = b"hiding-attacks-c/intmul";

struct Proved {
    layout: Layout,
    co: IntMulZkCo,
    shapes: Vec<Vec<Vec<usize>>>,
    proof: IntMulZkProof,
    opening: ZkOpening,
}

fn prove(mode: IntMulMode, insts: &[IntMulInstance], seed: u8) -> Proved {
    let layout = Layout::new(&[("m", mode.segment_vars())]).unwrap();
    let co = IntMulZkCo::new(&layout, "m", mode).unwrap();
    let mut rng = XofRng::from_seed([seed; 32]);
    let mut data = vec![0u64; layout.words()];
    co.fill(&layout, insts, &mut data, &mut rng);
    let shapes = vec![ZkCoProver::mask_degrees(&co, &layout)];
    let mut t = BinTranscript::new(STATEMENT);
    let mut sp = ZkSlabProver::commit(layout.clone(), &data, &shapes, STATEMENT, &mut rng, &mut t).unwrap();
    let proof = sp.run(&co, &mut rng, &mut t).unwrap();
    let opening = sp.open(&mut t).unwrap();
    Proved { layout, co, shapes, proof, opening }
}

/// The whole verification: the coprocessor, then the batch and the opening.
fn accepts(p: &Proved, proof: &IntMulZkProof) -> bool {
    let mut t = BinTranscript::new(STATEMENT);
    let Ok(mut sv) = ZkSlabVerifier::new(p.layout.clone(), &p.shapes, &p.opening, STATEMENT, &mut t) else {
        return false;
    };
    sv.run(&p.co, proof, &mut t).is_ok() && sv.finish(&p.opening, &mut t).is_ok()
}

type Tamper = (String, Box<dyn Fn(&mut IntMulZkProof)>);

/// One tamper per prover-chosen value: the finals the verifier reads, every one-time-pad split of
/// an LDE mask opening, the blinded bilinear claim, and the GKR layers' children, previous-layer
/// LDE values and mask messages.
fn tampers(proof: &IntMulZkProof) -> Vec<Tamper> {
    let d = BinExt::basis(7);
    let mut out: Vec<Tamper> = vec![
        ("seg_val".into(), Box::new(move |p| p.seg_val += d)),
        ("last_ldes[0]".into(), Box::new(move |p| p.last_ldes[0] += d)),
        ("last_ldes[1]".into(), Box::new(move |p| p.last_ldes[1] += d)),
        ("q_hat".into(), Box::new(move |p| p.q_hat += d)),
        ("bilin_finals[0]".into(), Box::new(move |p| p.bilin_finals[0] += d)),
        ("bilin_finals[1]".into(), Box::new(move |p| p.bilin_finals[1] += d)),
        ("bilin.mask_sum".into(), Box::new(move |p| p.bilin.mask_sum += d)),
        ("bilin.mask_evals[0]".into(), Box::new(move |p| p.bilin.mask_evals[0] += d)),
        ("linear.mask_sum".into(), Box::new(move |p| p.linear.mask_sum += d)),
        ("linear.mask_evals[last]".into(), Box::new(move |p| *p.linear.mask_evals.last_mut().unwrap() += d)),
    ];
    for k in 0..proof.base_lde_splits.len() {
        out.push((format!("base_lde_splits[{k}]"), Box::new(move |p| p.base_lde_splits[k] += d)));
    }
    for k in 0..proof.mul_lde_splits.len() {
        out.push((format!("mul_lde_splits[{k}]"), Box::new(move |p| p.mul_lde_splits[k] += d)));
    }
    for m in 0..proof.base_gkr.layers.len() {
        out.push((format!("base_gkr[{m}].children[0]"), Box::new(move |p| p.base_gkr.layers[m].children[0] += d)));
        out.push((format!("base_gkr[{m}].children[1]"), Box::new(move |p| p.base_gkr.layers[m].children[1] += d)));
        out.push((format!("base_gkr[{m}].mask_evals[0]"), Box::new(move |p| p.base_gkr.layers[m].sumcheck.mask_evals[0] += d)));
        if proof.base_gkr.layers[m].prev_lde.is_some() {
            out.push((format!("base_gkr[{m}].prev_lde"), Box::new(move |p| *p.base_gkr.layers[m].prev_lde.as_mut().unwrap() += d)));
        }
    }
    for m in 0..proof.mul_gkr.layers.len() {
        out.push((format!("mul_gkr[{m}].children[0]"), Box::new(move |p| p.mul_gkr.layers[m].children[0] += d)));
        out.push((format!("mul_gkr[{m}].children[1]"), Box::new(move |p| p.mul_gkr.layers[m].children[1] += d)));
        out.push((format!("mul_gkr[{m}].mask_evals[0]"), Box::new(move |p| p.mul_gkr.layers[m].sumcheck.mask_evals[0] += d)));
        if proof.mul_gkr.layers[m].prev_lde.is_some() {
            out.push((format!("mul_gkr[{m}].prev_lde"), Box::new(move |p| *p.mul_gkr.layers[m].prev_lde.as_mut().unwrap() += d)));
        }
    }
    out
}

fn general_instances() -> Vec<IntMulInstance> {
    vec![
        IntMulInstance::from_ab([u64::MAX, u64::MAX, 3], [u64::MAX, u64::MAX, 3]),
        IntMulInstance::from_ab([0x1234_5678_9ABC_DEF0, 0x0FED_CBA9_8765_4321, 2], [7, 11, 1]),
        IntMulInstance::from_ab([0, 1, 3], [0xDEAD_BEEF_CAFE_BABE, 0, 2]),
        IntMulInstance::from_ab([1, 0, 0], [u64::MAX, 0, 3]),
    ]
}

fn fixed_base_instances() -> Vec<IntMulInstance> {
    let a = [0x0FFF_FFFC_0FFF_FFFC, 0x0FFF_FFFC_0FFF_FFFF, 0];
    [[5, 0, 0], [u64::MAX, 1, 2], [0, 0, 0], [0x1111, 0x2222, 3]].into_iter().map(|b| IntMulInstance::from_ab(a, b)).collect()
}

/// Each prover message, moved by one basis element with the rest of the proof honest, is refused
/// by the coprocessor or by the spine's opening. No other test in the crate tampers with an
/// `IntMulZkProof` on the verifier's side.
#[test]
fn intmul_zk_verifier_binds_every_prover_message() {
    for (mode, insts) in [
        (IntMulMode::General { log_n: 2 }, general_instances()),
        (IntMulMode::FixedBase { log_n: 2 }, fixed_base_instances()),
    ] {
        let p = prove(mode, &insts, 0xC1);
        assert!(accepts(&p, &p.proof), "{mode:?}: the honest proof verifies");
        let list = tampers(&p.proof);
        assert!(list.len() > 40, "{mode:?}: every layer and split is covered");
        for (name, tamper) in &list {
            let mut bad = p.proof.clone();
            tamper(&mut bad);
            assert!(!accepts(&p, &bad), "{mode:?}: a tampered {name} verified");
        }
    }
}

/// `FixedBase` reads the base `a` and its exponent `S_0` from the first instance only: the `a`
/// field of every other instance is free witness, bound by no row. A caller that pins a later
/// instance's `a` bits by wiring proves nothing about them (zkTLS pins instance 0 only).
#[test]
fn fixed_base_ignores_the_a_field_of_every_instance_but_the_first() {
    let mode = IntMulMode::FixedBase { log_n: 2 };
    let layout = Layout::new(&[("m", mode.segment_vars())]).unwrap();
    let co = IntMulZkCo::new(&layout, "m", mode).unwrap();
    let mut rng = XofRng::from_seed([0xC2; 32]);
    let mut data = vec![0u64; layout.words()];
    co.fill(&layout, &fixed_base_instances(), &mut data, &mut rng);
    // Instance 1's `a` bits: any value, here all ones on the 130 bits.
    for j in 0..130 {
        let pos = co.bit_position(&layout, 1, 0, j);
        data[pos / 64] |= 1 << (pos % 64);
    }
    let shapes = vec![ZkCoProver::mask_degrees(&co, &layout)];
    let mut t = BinTranscript::new(STATEMENT);
    let mut sp = ZkSlabProver::commit(layout.clone(), &data, &shapes, STATEMENT, &mut rng, &mut t).unwrap();
    let proof = sp.run(&co, &mut rng, &mut t).unwrap();
    let opening = sp.open(&mut t).unwrap();
    let p = Proved { layout, co, shapes, proof: proof.clone(), opening };
    assert!(accepts(&p, &proof));
}
