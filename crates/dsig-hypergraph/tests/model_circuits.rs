//! The Lean-emitted model circuits (`lean/Dsig/Hypergraph/Bonsai.lean`, `ModelEmit.lean`) against
//! the Rust evaluator and the Rust fast transforms.

use dsig_field::keccak::turboshake256;
use dsig_field::rng::SplitMix64;
use dsig_field::{Ext5, Fp};
use dsig_hypergraph::open_hypergraph::loader::{
    MODEL_CIRCUITS_CBOR, MODEL_CIRCUITS_PIN, MODEL_OPTICS_CBOR, MODEL_OPTICS_PIN, TRAINING_STEPS_CBOR, TRAINING_STEPS_PIN,
};
use dsig_hypergraph::reverse_ad_grad::LoraBonsaiBlock;
use dsig_hypergraph::open_hypergraph::loader::{BENCH_CIRCUITS_CBOR, BENCH_CIRCUITS_PIN, BENCH_OPTICS_CBOR, BENCH_OPTICS_PIN, bench_circuit};
use dsig_hypergraph::{LoadError, apply_rotated_hadamard, load_pinned_bundle, model_circuit, model_circuits, optic_of};

mod common;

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
    assert_eq!(pin_hex(BENCH_CIRCUITS_CBOR), BENCH_CIRCUITS_PIN);
    assert_eq!(pin_hex(BENCH_OPTICS_CBOR), BENCH_OPTICS_PIN);
}

/// The pinned bench recurrence is `S_t = 3 S_(t-1) + u_t k_t^T` from `S_(-1) = 0`, computed here
/// directly (`recurrence_step` proves it in Lean), and its optic saves `2 d T` residuals.
#[test]
fn bench_recurrence_is_the_rank_one_recurrence() {
    let (t_steps, d) = (256usize, 32usize);
    let g = bench_circuit("bench_recurrence_t256_d32").unwrap();
    let mut rng = SplitMix64::new(4);
    let x: Vec<Fp> = (0..g.inputs().len()).map(|_| rng.fp()).collect();
    assert_eq!(x.len(), 2 * d * t_steps);
    let mut s = vec![Fp::ZERO; d * d];
    for t in 0..t_steps {
        let (u, k) = (&x[2 * d * t..2 * d * t + d], &x[2 * d * t + d..2 * d * (t + 1)]);
        for i in 0..d {
            for j in 0..d {
                s[i * d + j] = Fp::new(3) * s[i * d + j] + u[i] * k[j];
            }
        }
    }
    let y = g.eval(&x).unwrap();
    assert_eq!(y, s);
    let mut x2 = x.clone();
    x2[5] += Fp::ONE;
    assert_ne!(g.eval(&x2).unwrap(), s);
    assert_eq!(optic_of(&g).unwrap().residual_wires.len(), 2 * d * t_steps);
}

/// The names of the KAT lines on which the Rust evaluator disagrees with Lean, and the count of
/// lines checked.
fn kat_mismatches(bundle: &[(String, dsig_hypergraph::OpenHypergraph)]) -> (Vec<String>, usize) {
    let (mut bad, mut n) = (Vec::new(), 0);
    for l in KAT.lines().filter_map(|l| l.strip_prefix("eval ")) {
        let f: Vec<&str> = l.split(' ').collect();
        assert_eq!(f.len(), 3, "eval line {l}");
        assert_ne!(f[2], "none", "Lean evaluator failed on {}", f[0]);
        let g = &bundle.iter().find(|(n, _)| n == f[0]).expect("fixture in bundle").1;
        if g.eval(&csv(f[1])).as_ref() != Ok(&csv(f[2])) {
            bad.push(f[0].to_string());
        }
        n += 1;
    }
    (bad, n)
}

/// Every LoRA block and the `agentic_pipeline` LoRA: the Rust evaluator on the pinned circuit
/// equals the Lean evaluator.
#[test]
fn rust_evaluator_agrees_with_the_lean_evaluator() {
    let (bad, n) = kat_mismatches(model_circuits());
    assert!(bad.is_empty(), "{bad:?}");
    assert_eq!(n, model_circuits().len() - 3, "all but the Hadamard and the two bench blocks");
}

/// A changed base-matrix entry under a fresh pin loads, and the known answers catch it.
#[test]
fn a_changed_matrix_entry_is_caught_by_the_known_answers() {
    let mut bundle = load_pinned_bundle(MODEL_CIRCUITS_CBOR, MODEL_CIRCUITS_PIN).unwrap();
    let i = bundle.iter().position(|(n, _)| n == "lora_8x128_s77_r2_b64").unwrap();
    let k = bundle[i].1.params().iter().position(|v| *v != Fp::ZERO).unwrap();
    bundle[i].1 = common::patched(MODEL_CIRCUITS_CBOR, "lora_8x128_s77_r2_b64", "params", common::bump(k));
    assert_eq!(kat_mismatches(&bundle).0, ["lora_8x128_s77_r2_b64"]);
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
        (LoraBonsaiBlock { rows: 256, cols: 1024, seed: 3, rank: 16, block: 1024, square: true }, 4),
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
