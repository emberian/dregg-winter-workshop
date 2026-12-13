//! Attacks on the hiding `IntMulCo` (`run_hidden` + `ZkPcsMode::Uniform`): every prover message
//! of its `HiddenProof<IntMulProof>` must be bound by the coprocessor's linear queries or by the
//! spine's mask-bank opening, in both batch modes.

use dsig_binfield::{BinExt, BinTranscript, BinZkProfile};
use dsig_field::rng::XofRng;

use crate::hidden::{Coprocessor, HiddenProof};
use crate::intmul::{IntMulCo, IntMulInstance, IntMulMode, IntMulProof};
use crate::layout::Layout;
use crate::zk::{ZkSlabError, ZkSlabProver, ZkSlabVerifier, ZkUniformOpening};

const STATEMENT: &[u8] = b"hiding-attacks-c/intmul";

struct Proved {
    layout: Layout,
    co: IntMulCo,
    shapes: Vec<Vec<Vec<usize>>>,
    proof: HiddenProof<IntMulProof>,
    opening: ZkUniformOpening,
}

fn prove(mode: IntMulMode, insts: &[IntMulInstance], seed: u8) -> Proved {
    let layout = Layout::new(&[("m", IntMulCo::segment_vars(mode))]).unwrap();
    let co = IntMulCo::new(&layout, "m", mode).unwrap();
    let mut rng = XofRng::from_seed([seed; 32]);
    let mut data = vec![0u64; layout.words()];
    co.fill(&layout, insts, &mut data);
    let shapes = vec![co.hidden_shape(&layout).mask_shape()];
    for _ in 0..16 {
        let mut t = BinTranscript::new(STATEMENT);
        let mut sp = ZkSlabProver::commit_uniform(
            layout.clone(),
            &data,
            &shapes,
            STATEMENT,
            BinZkProfile::Everyday80,
            &mut rng,
            &mut t,
        )
        .unwrap();
        let proof = sp.run_hidden(&co, &mut rng, &mut t).unwrap();
        match sp.open_uniform(&mut t) {
            Ok(opening) => return Proved { layout, co, shapes, proof, opening },
            Err(ZkSlabError::GeneralPosition) => continue,
            Err(e) => panic!("unexpected error: {e:?}"),
        }
    }
    panic!("GeneralPosition retries exhausted");
}

/// The whole verification: the coprocessor, then the batch and the opening.
fn accepts(p: &Proved, proof: &HiddenProof<IntMulProof>) -> bool {
    let mut t = BinTranscript::new(STATEMENT);
    let Ok(mut sv) = ZkSlabVerifier::new_uniform(
        p.layout.clone(),
        &p.shapes,
        &p.opening,
        STATEMENT,
        BinZkProfile::Everyday80,
        &mut t,
    ) else {
        return false;
    };
    sv.run_hidden(&p.co, proof, &mut t).is_ok() && sv.finish_uniform(&p.opening, &mut t).is_ok()
}

type Tamper = (String, Box<dyn Fn(&mut HiddenProof<IntMulProof>)>);

fn tampers(proof: &HiddenProof<IntMulProof>) -> Vec<Tamper> {
    let d = BinExt::basis(7);
    let mut out: Vec<Tamper> = vec![
        ("seg_val".into(), Box::new(move |p| p.tamper_for_test(|i, _, _, _| i.seg_val ^= d))),
        ("q_val".into(), Box::new(move |p| p.tamper_for_test(|i, _, _, _| i.q_val ^= d))),
        ("bilin_finals[0]".into(), Box::new(move |p| p.tamper_for_test(|i, _, _, _| i.bilin_finals[0] ^= d))),
        ("bilin_finals[1]".into(), Box::new(move |p| p.tamper_for_test(|i, _, _, _| i.bilin_finals[1] ^= d))),
        ("bilin[0][0]".into(), Box::new(move |p| p.tamper_for_test(|i, _, _, _| i.bilin[0][0] ^= d))),
        ("linear[last][0]".into(), Box::new(move |p| p.tamper_for_test(|i, _, _, _| i.linear.last_mut().unwrap()[0] ^= d))),
    ];
    for m in 0..proof.inner().base_gkr.layers.len() {
        out.push((
            format!("base_gkr[{m}].children[0]"),
            Box::new(move |p| p.tamper_for_test(|i, _, _, _| i.base_gkr.layers[m].children[0] ^= d)),
        ));
        out.push((
            format!("base_gkr[{m}].children[1]"),
            Box::new(move |p| p.tamper_for_test(|i, _, _, _| i.base_gkr.layers[m].children[1] ^= d)),
        ));
        if !proof.inner().base_gkr.layers[m].rounds.is_empty() {
            out.push((
                format!("base_gkr[{m}].rounds[0][0]"),
                Box::new(move |p| p.tamper_for_test(|i, _, _, _| i.base_gkr.layers[m].rounds[0][0] ^= d)),
            ));
        }
    }
    for m in 0..proof.inner().mul_gkr.layers.len() {
        out.push((
            format!("mul_gkr[{m}].children[0]"),
            Box::new(move |p| p.tamper_for_test(|i, _, _, _| i.mul_gkr.layers[m].children[0] ^= d)),
        ));
        out.push((
            format!("mul_gkr[{m}].children[1]"),
            Box::new(move |p| p.tamper_for_test(|i, _, _, _| i.mul_gkr.layers[m].children[1] ^= d)),
        ));
        if !proof.inner().mul_gkr.layers[m].rounds.is_empty() {
            out.push((
                format!("mul_gkr[{m}].rounds[0][0]"),
                Box::new(move |p| p.tamper_for_test(|i, _, _, _| i.mul_gkr.layers[m].rounds[0][0] ^= d)),
            ));
        }
    }
    for j in 0..proof.products().len() {
        out.push((format!("products[{j}]"), Box::new(move |p| p.tamper_for_test(|_, pr, _, _| pr[j] ^= d))));
        out.push((format!("cross[{j}]"), Box::new(move |p| p.tamper_for_test(|_, _, cr, _| cr[j] ^= d))));
        out.push((format!("opened[{j}]"), Box::new(move |p| p.tamper_for_test(|_, _, _, op| op[j] ^= d))));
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
    [[5, 0, 0], [u64::MAX, 1, 2], [0, 0, 0], [0x1111, 0x2222, 3]]
        .into_iter()
        .map(|b| IntMulInstance::from_ab(a, b))
        .collect()
}

#[test]
fn intmul_hidden_verifier_binds_every_prover_message() {
    for (mode, insts) in [
        (IntMulMode::General { log_n: 2 }, general_instances()),
        (IntMulMode::FixedBase { log_n: 2 }, fixed_base_instances()),
    ] {
        let p = prove(mode, &insts, 0xC1);
        assert!(accepts(&p, &p.proof), "{mode:?}: the honest proof verifies");
        let list = tampers(&p.proof);
        assert!(list.len() > 80, "{mode:?}: every layer and product wire is covered");
        for (name, tamper) in &list {
            let mut bad = p.proof.clone();
            tamper(&mut bad);
            assert!(!accepts(&p, &bad), "{mode:?}: a tampered {name} verified");
        }
    }
}

#[test]
fn fixed_base_ignores_the_a_field_of_every_instance_but_the_first() {
    let mode = IntMulMode::FixedBase { log_n: 2 };
    let layout = Layout::new(&[("m", IntMulCo::segment_vars(mode))]).unwrap();
    let co = IntMulCo::new(&layout, "m", mode).unwrap();
    let mut data = vec![0u64; layout.words()];
    co.fill(&layout, &fixed_base_instances(), &mut data);
    for j in 0..130 {
        let pos = co.bit_position(&layout, 1, 0, j);
        data[pos / 64] |= 1 << (pos % 64);
    }
    let shapes = vec![co.hidden_shape(&layout).mask_shape()];
    let mut rng = XofRng::from_seed([0xC2; 32]);
    let mut t = BinTranscript::new(STATEMENT);
    let mut sp = ZkSlabProver::commit_uniform(
        layout.clone(),
        &data,
        &shapes,
        STATEMENT,
        BinZkProfile::Everyday80,
        &mut rng,
        &mut t,
    )
    .unwrap();
    let proof = sp.run_hidden(&co, &mut rng, &mut t).unwrap();
    let opening = sp.open_uniform(&mut t).unwrap();
    let p = Proved { layout, co, shapes, proof: proof.clone(), opening };
    assert!(accepts(&p, &proof));
}
