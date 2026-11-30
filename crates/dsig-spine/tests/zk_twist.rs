//! Twist in zero knowledge on the zero-knowledge spine: a consistent trace of 1024 cycles
//! verifies, and a wrong read value and a forged initial memory are rejected. Proving test: run
//! on a build box.

use dsig_binfield::BinTranscript;
use dsig_field::rng::XofRng;
use dsig_spine::Layout;
use dsig_spine::twist::{TwistZkCo, params, zk_segments};
use dsig_spine::zk::{ZkCoProver, ZkSpineProver, ZkSpineVerifier};
use dsig_twist::{ColumnId, Init, Op, TwistWitness};

const LOG_K: usize = 4;
const LOG_T: usize = 10;

fn system(init: Init) -> (Layout, TwistZkCo) {
    let p = params(LOG_K, LOG_T).unwrap();
    let names: Vec<(String, usize)> = zk_segments(&p).iter().map(|(s, v)| (format!("ram/{s}"), *v)).collect();
    let specs: Vec<(&str, usize)> = names.iter().map(|(n, v)| (n.as_str(), *v)).collect();
    let layout = Layout::new(&specs).unwrap();
    let co = TwistZkCo::new(&layout, "ram", p, init).unwrap();
    (layout, co)
}

/// Writes to all 16 cells, reads them back, overwrites, reads again; the rest reads cell 0.
fn ops() -> Vec<Op> {
    let mut ops = Vec::new();
    for k in 0..16u32 {
        ops.push(Op::Write(k, 0x0101_0101_0101_0101 * (k as u64 + 1)));
    }
    for k in 0..16u32 {
        ops.push(Op::Read(k));
    }
    for k in 0..16u32 {
        ops.push(Op::Write(k, !(k as u64)));
    }
    while ops.len() < 1 << LOG_T {
        ops.push(Op::Read((ops.len() % 16) as u32));
    }
    ops
}

fn run(layout: &Layout, prover: &TwistZkCo, verifier: &TwistZkCo, words: &[u64]) -> Result<(), String> {
    let shapes = vec![prover.mask_degrees(layout)];
    let mut rng = XofRng::from_seed([1; 32]);
    let mut t = BinTranscript::new(b"twist-zk-spine");
    let mut p = ZkSpineProver::commit(layout.clone(), words, &shapes, b"ram", &mut rng, &mut t).map_err(|e| format!("{e:?}"))?;
    let proof = p.run(prover, &mut rng, &mut t).map_err(|e| format!("prover: {e:?}"))?;
    let opening = p.open(&mut t).map_err(|e| format!("open: {e:?}"))?;
    let mut t = BinTranscript::new(b"twist-zk-spine");
    let mut v = ZkSpineVerifier::new(layout.clone(), &shapes, &opening, b"ram", &mut t).map_err(|e| format!("{e:?}"))?;
    v.run(verifier, &proof, &mut t).map_err(|e| format!("twist: {e:?}"))?;
    v.finish(&opening, &mut t).map_err(|e| format!("finish: {e:?}"))
}

fn table(layout: &Layout, co: &TwistZkCo, w: &TwistWitness) -> Vec<u64> {
    let mut words = vec![0u64; layout.words()];
    co.fill(layout, w, &mut words, &mut XofRng::from_seed([2; 32])).unwrap();
    words
}

#[test]
fn a_consistent_trace_verifies_in_zero_knowledge_and_forgeries_do_not() {
    let (layout, co) = system(Init::Zero);
    let (w, _) = TwistWitness::execute_ops(&co.params, &co.init, &ops()).unwrap();
    let words = table(&layout, &co, &w);
    run(&layout, &co, &co, &words).unwrap();

    // Cycle 20 reads cell 4, written with 0x0505...; one bit of the read value flipped.
    let mut bad = words.clone();
    let p = co.position(&layout, ColumnId::Rv, 20, 3, false);
    bad[p / 64] ^= 1 << (p % 64);
    let e = run(&layout, &co, &co, &bad).unwrap_err();
    assert!(e.starts_with("twist") || e.starts_with("finish"), "the verifier rejects: {e}");

    // The verifier's statement says memory starts at a different image than the prover's.
    let (_, forged) = system(Init::Image((0..16).map(|k| k as u64 + 1).collect()));
    let e = run(&layout, &co, &forged, &words).unwrap_err();
    assert!(e.starts_with("twist") || e.starts_with("finish"), "{e}");
}
