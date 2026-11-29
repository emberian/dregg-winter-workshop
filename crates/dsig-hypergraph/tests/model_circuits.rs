//! The Lean-emitted model circuits (`lean/Dsig/Hypergraph/Bonsai.lean`, `ModelEmit.lean`) against
//! the Rust evaluator and the Rust fast transforms.

use dsig_field::keccak::turboshake256;
use dsig_field::rng::SplitMix64;
use dsig_field::{Ext5, Fp};
use dsig_hypergraph::open_hypergraph::loader::{
    MODEL_CIRCUITS_CBOR, MODEL_CIRCUITS_PIN, MODEL_OPTICS_CBOR, MODEL_OPTICS_PIN, TRAINING_STEPS_CBOR, TRAINING_STEPS_PIN,
};
use dsig_hypergraph::reverse_ad_grad::LoraBonsaiBlock;
use dsig_hypergraph::{LoadError, apply_rotated_hadamard, load_pinned_bundle, model_circuit, model_circuits, optic_of};

const KAT: &str = include_str!("kat/model_kat.txt");

fn csv(s: &str) -> Vec<Fp> {
    s.split(',').filter(|x| !x.is_empty()).map(|x| Fp::from_canonical(x.parse().unwrap()).unwrap()).collect()
}

fn pin_hex(bytes: &[u8]) -> String {
    let mut out = [0u8; 32];
    turboshake256(bytes, 0x21, &mut out);
    out.iter().map(|b| format!("{b:02x}")).collect()
}

#[test]
fn pins_are_the_hashes_of_the_embedded_bundles() {
    assert_eq!(pin_hex(MODEL_CIRCUITS_CBOR), MODEL_CIRCUITS_PIN);
    assert_eq!(pin_hex(MODEL_OPTICS_CBOR), MODEL_OPTICS_PIN);
    assert_eq!(pin_hex(TRAINING_STEPS_CBOR), TRAINING_STEPS_PIN);
}

fn kat_agrees(bundle: &[(String, dsig_hypergraph::OpenHypergraph)]) -> usize {
    let mut n = 0;
    for l in KAT.lines().filter_map(|l| l.strip_prefix("eval ")) {
        let f: Vec<&str> = l.split(' ').collect();
        assert_eq!(f.len(), 3, "eval line {l}");
        assert_ne!(f[2], "none", "Lean evaluator failed on {}", f[0]);
        let g = &bundle.iter().find(|(n, _)| n == f[0]).expect("fixture in bundle").1;
        if g.eval(&csv(f[1])).as_ref() != Ok(&csv(f[2])) {
            return 0;
        }
        n += 1;
    }
    n
}

/// Every LoRA block and the `agentic_pipeline` LoRA: the Rust evaluator on the pinned circuit
/// equals the Lean evaluator.
#[test]
fn rust_evaluator_agrees_with_the_lean_evaluator() {
    assert_eq!(kat_agrees(model_circuits()), model_circuits().len() - 2, "all but the Hadamard and the bench block");
}

/// A changed base-matrix entry under a fresh pin loads, and the known answers catch it.
#[test]
fn a_changed_matrix_entry_is_caught_by_the_known_answers() {
    let mut bundle = load_pinned_bundle(MODEL_CIRCUITS_CBOR, MODEL_CIRCUITS_PIN).unwrap();
    let g = &mut bundle.iter_mut().find(|(n, _)| n == "lora_8x128_s77_r2_b64").unwrap().1;
    let k = g.params.iter().position(|v| *v != Fp::ZERO).unwrap();
    g.params[k] += Fp::ONE;
    assert_eq!(kat_agrees(&bundle), 0);
    let mut bytes = MODEL_CIRCUITS_CBOR.to_vec();
    bytes[1000] ^= 1;
    assert_eq!(load_pinned_bundle(&bytes, MODEL_CIRCUITS_PIN).unwrap_err(), LoadError::Pin);
}

/// The base of each pinned LoRA block (`A = 0`) is `TernaryGroupMatrix::forward_eval` of the
/// Rust-sampled layer: the Lean sampler, dense matrix and rotation agree with the Rust fast path.
#[test]
fn lora_bases_are_the_bonsai_forward() {
    for (block, seed) in [
        (LoraBonsaiBlock { rows: 8, cols: 128, seed: 77, rank: 2, block: 64, square: false }, 1),
        (LoraBonsaiBlock { rows: 8, cols: 128, seed: 77, rank: 1, block: 64, square: true }, 2),
        (LoraBonsaiBlock { rows: 64, cols: 256, seed: 3, rank: 4, block: 256, square: true }, 3),
    ] {
        let f = block.hypergraph().unwrap();
        let mut rng = SplitMix64::new(seed);
        let x: Vec<Fp> = (0..block.d_in()).map(|_| Fp::new(rng.next_u64() % 1000)).collect();
        let b: Vec<Fp> = (0..block.d_out() * block.rank).map(|_| Fp::new(rng.next_u64() % 1000)).collect();
        let y = f.eval(&[vec![Fp::ZERO; block.rank * block.d_in()], b, x.clone()].concat()).unwrap();
        let z = block.base().forward_eval(&x, block.block).0;
        let want: Vec<Fp> = if block.square { z.iter().map(|v| *v * *v).collect() } else { z };
        assert_eq!(y, want, "{}", block.name());
    }
}

/// The pinned Hadamard-1024 is the fast rotated transform on its signs, and its optic is the
/// fast cotangent pull.
#[test]
fn hadamard_is_the_fast_rotated_transform() {
    let mut rng = SplitMix64::new(2026);
    let signs: Vec<i8> = (0..1024).map(|_| if rng.next_u64() & 1 == 0 { 1 } else { -1 }).collect();
    let hg = model_circuit("hadamard_1024_s2026").unwrap();
    let x: Vec<Fp> = (0..1024).map(|_| rng.fp()).collect();
    assert_eq!(hg.eval(&x).unwrap(), apply_rotated_hadamard(&x, &signs, 1024).0);
    let mut flipped = signs.clone();
    flipped[17] = -flipped[17];
    assert_ne!(hg.eval(&x).unwrap(), apply_rotated_hadamard(&x, &flipped, 1024).0);
    let q: Vec<Ext5> = (0..1024).map(|_| rng.ext5()).collect();
    let xe: Vec<Ext5> = x.iter().map(|v| Ext5::from_base(*v)).collect();
    let (_, dx) = optic_of(&hg).unwrap().vjp(&xe, &q).unwrap();
    assert_eq!(dx, dsig_hypergraph::pull_rotated_hadamard_cotangent(&q, &signs, 1024).0);
}
