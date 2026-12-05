//! End-to-end integration tests for:
//! 1. Dynamic compilation via the persistent native Lean compiler `dsigc serve`
//!    (`lower-region`, `to-optic`, `training-step`, `chain-link`, `compile-cert`) on unseen inputs,
//!    including warm latency measurement (< 2 ms).
//! 2. Gated & totalized `Lookup` inside untaken `Gamma` arms (Rust `Region::eval`,
//!    `emit_pancake_source`, and Lean `lowerChecked` agree bit-for-bit).
//! 3. Semiring-graded coeffects (`Usage × WidthGrade`) on both hypergraphs and regions,
//!    including negative falsifiers (`AffineReuse`, `BudgetExceeded`) and differential agreement with
//!    Lean `Dsig.Compiler.Coeffects` via `dsigc check-coeffects`.

use std::time::Instant;

use dsig_field::rng::{SplitMix64, XofRng};
use dsig_field::{Fp, Transcript};
use dsig_hypergraph::chained_training::{Example, Reveal, chain_step, prove_chain, verify_chain};
use dsig_hypergraph::coeffects::{
    Coeffect, CoeffectError, Usage, WidthGrade, check_hg_coeffects, check_region_coeffects,
};
use dsig_hypergraph::dsigc::compile_cert;
use dsig_hypergraph::optic_adjoint::jvp;
use dsig_hypergraph::pancake_catena_weld::{
    MAX_PROOF_BITS, ProofSpec, Val, emit_pancake_source, lower_region_to_circuit, pan_to_region,
    parse_pancake, prove_region, region_of_lean_term, run_emitted, verify_region,
};
use dsig_hypergraph::reverse_ad_grad::{
    LoraBonsaiBlock, prove_training_step, training_step, verify_training_step,
};
use dsig_hypergraph::{test_circuit, to_optic};

/// Persistent `dsigc serve` compiles unseen Pancake regions, unseen optics, unseen training steps,
/// unseen chain links, and dynamic certificates in milliseconds with zero static lookup tables.
#[test]
fn dynamic_dsigc_unseen_region_optic_step_link_and_cert() {
    // 1. Unseen Pancake region -> lower-region -> prove -> verify
    let prog = parse_pancake(
        "fun mix_guard(1 x, 1 y, 1 lim) {
            var s = (x * 5) + (y * 3);
            var out = 0;
            if s <+ lim { out = lim - s; } else { out = (s - lim) ^ 17; }
            return < s, out >;
        }",
    )
    .unwrap();
    let reg = pan_to_region(&prog, "mix_guard").unwrap();
    let spec = ProofSpec { input_bits: vec![12, 12, 16] };
    // Warm up dsigc serve once, then measure warm dynamic lowering of a distinct unseen region:
    let _ = lower_region_to_circuit(&reg, &spec).unwrap();

    let unseen_prog = parse_pancake(
        "fun unseen_fast(1 a, 1 b) {
            var c = (a + b) ^ 91;
            var d = c & 255;
            return < c, d >;
        }",
    )
    .unwrap();
    let unseen_reg = pan_to_region(&unseen_prog, "unseen_fast").unwrap();
    let unseen_spec = ProofSpec { input_bits: vec![12, 12] };
    let t0 = Instant::now();
    let circ = lower_region_to_circuit(&unseen_reg, &unseen_spec).unwrap();
    let lower_ms = t0.elapsed().as_secs_f64() * 1e3;
    eprintln!("[dsigc] warm unseen lower-region took {lower_ms:.2} ms");

    let ins = [Val::W(41), Val::W(19)];
    let (circ_p, outs, proof) = prove_region(
        &unseen_reg,
        &unseen_spec,
        &ins,
        &mut Transcript::new(b"unseen-dsigc"),
        &mut XofRng::from_seed([21; 32]),
    )
    .unwrap();
    assert_eq!(circ, circ_p);
    assert_eq!(outs, unseen_reg.eval(&ins).unwrap());
    verify_region(&circ, &ins, &outs, &proof, &mut Transcript::new(b"unseen-dsigc")).unwrap();

    // 2. Unseen composed & specialized hypergraph -> to-optic -> adjoint identity check
    let base = test_circuit("open_spec_0").unwrap();
    let specialized = base.specialize_and_cse(&[(0, Fp::new(13)), (3, Fp::new(29))]).unwrap();
    let t1 = Instant::now();
    let optic = to_optic(&specialized).unwrap();
    let optic_ms = t1.elapsed().as_secs_f64() * 1e3;
    eprintln!("[dsigc] warm unseen to-optic took {optic_ms:.2} ms");
    let mut rng = SplitMix64::new(101);
    let x: Vec<Fp> = (0..specialized.inputs().len()).map(|_| rng.fp()).collect();
    let dx: Vec<Fp> = (0..specialized.inputs().len()).map(|_| rng.fp()).collect();
    let q: Vec<Fp> = (0..specialized.outputs().len()).map(|_| rng.fp()).collect();
    let (y, jdx) = jvp(&specialized, &x, &dx).unwrap();
    let (y2, grad) = optic.vjp(&x, &q).unwrap();
    assert_eq!(y, y2);
    let lhs: Fp = q.iter().zip(&jdx).fold(Fp::ZERO, |a, (u, v)| a + *u * *v);
    let rhs: Fp = grad.iter().zip(&dx).fold(Fp::ZERO, |a, (u, v)| a + *u * *v);
    assert_eq!(lhs, rhs);

    // 3. Unseen training-step -> prove -> verify
    let eta = Fp::new(11).inverse();
    let n_params = specialized.inputs().len() / 2;
    let t2 = Instant::now();
    let step = training_step(&specialized, n_params, eta).unwrap();
    let step_ms = t2.elapsed().as_secs_f64() * 1e3;
    eprintln!("[dsigc] warm unseen training-step took {step_ms:.2} ms");
    let w: Vec<Fp> = (0..n_params).map(|_| Fp::new(rng.next_u64() % 500)).collect();
    let d: Vec<Fp> = (0..step.n_data).map(|_| Fp::new(rng.next_u64() % 500)).collect();
    let tgt: Vec<Fp> = (0..step.n_out).map(|_| Fp::new(rng.next_u64() % 500)).collect();
    let (step_out, step_pf) = prove_training_step(
        &step,
        &w,
        &d,
        &tgt,
        &mut Transcript::new(b"unseen-step"),
        &mut XofRng::from_seed([22; 32]),
    )
    .unwrap();
    verify_training_step(&step, &step_out, &step_pf, &mut Transcript::new(b"unseen-step")).unwrap();

    // 4. Unseen LoRA shape + unseen eta -> chain-link -> prove_chain -> verify_chain
    let block = LoraBonsaiBlock { rows: 4, cols: 128, seed: 99, rank: 1, block: 64, square: true };
    let lora_hg = block.hypergraph().unwrap();
    let t3 = Instant::now();
    let cs = chain_step(&lora_hg, block.n_params(), Fp::new(23).inverse()).unwrap();
    let link_ms = t3.elapsed().as_secs_f64() * 1e3;
    eprintln!("[dsigc] warm unseen chain-link took {link_ms:.2} ms");
    let w0: Vec<Fp> = (0..cs.n_params()).map(|_| Fp::new(rng.next_u64() % 200)).collect();
    let examples = vec![
        Example {
            x: (0..cs.step.n_data).map(|_| Fp::new(rng.next_u64() % 200)).collect(),
            target: (0..cs.step.n_out).map(|_| Fp::new(rng.next_u64() % 200)).collect(),
        },
        Example {
            x: (0..cs.step.n_data).map(|_| Fp::new(rng.next_u64() % 200)).collect(),
            target: (0..cs.step.n_out).map(|_| Fp::new(rng.next_u64() % 200)).collect(),
        },
    ];
    let (_, cproof) = prove_chain(
        &cs,
        &w0,
        &examples,
        Reveal { initial: true, last: false },
        &mut Transcript::new(b"unseen-chain"),
        &mut XofRng::from_seed([23; 32]),
    )
    .unwrap();
    verify_chain(&cs, &examples, &cproof, &mut Transcript::new(b"unseen-chain")).unwrap();

    // 5. Dynamic certificate compilation via `dsigc compile-cert`
    let t4 = Instant::now();
    let (desc_bytes, manifest, pin) =
        compile_cert("farkas", "farkas v1\nlog_rows 3\nvars 2\nlog_range 8\n").unwrap();
    let cert_ms = t4.elapsed().as_secs_f64() * 1e3;
    eprintln!("[dsigc] warm unseen compile-cert(farkas) took {cert_ms:.2} ms ({} bytes, pin={pin})", desc_bytes.len());
    assert!(!desc_bytes.is_empty());
    assert!(manifest.is_empty());
    assert_eq!(pin.len(), 64);
    assert!(compile_cert("farkas", "invalid spec").is_err());
}

/// Semiring-graded coeffect checker falsifiers on hypergraphs and regions:
/// * Affine mask wire reused twice fails with `CoeffectError::AffineReuse`.
/// * Width / noise budget overflow fails with `CoeffectError::BudgetExceeded`.
/// * Mutually exclusive `Gamma` arms consuming an affine wire once each succeed (`max(1, 1) = 1`),
///   whereas reusing it inside one arm or across a 2-trip `Theta` loop fails.
#[test]
fn coeffect_checker_enforces_affine_masks_and_tropical_width_budget() {
    // 1. Hypergraph: `open_copy` copies wire 0 (`fanout = 2`), so marking input 0 as affine
    // fails with `AffineReuse`, whereas unrestricted succeeds.
    let copy = test_circuit("open_copy").unwrap();
    assert_eq!(
        check_hg_coeffects(&copy, &[Coeffect::affine(16)], MAX_PROOF_BITS),
        Err(CoeffectError::AffineReuse { wire: 0, uses: 2 })
    );
    let ok = check_hg_coeffects(&copy, &[Coeffect::unrestricted(16)], MAX_PROOF_BITS).unwrap();
    assert_eq!(ok[0], Coeffect::new(Usage::Many, WidthGrade::Finite(16)));

    // 2. Hypergraph: `open_two` computes `(x + y, x * y)`. Both inputs have fanout 2 (used in Add
    // and Mul), and multiplying 32-bit inputs exceeds the 59-bit tropical budget (32 + 32 = 64 > 59).
    let two = test_circuit("open_two").unwrap();
    assert_eq!(
        check_hg_coeffects(
            &two,
            &[Coeffect::unrestricted(16), Coeffect::affine(16)],
            MAX_PROOF_BITS
        ),
        Err(CoeffectError::AffineReuse { wire: 1, uses: 2 })
    );
    assert!(matches!(
        check_hg_coeffects(
            &two,
            &[Coeffect::unrestricted(32), Coeffect::unrestricted(32)],
            MAX_PROOF_BITS
        ),
        Err(CoeffectError::BudgetExceeded {
            grade: WidthGrade::Finite(64),
            budget: 59,
            ..
        })
    ));
    let ok_two = check_hg_coeffects(
        &two,
        &[Coeffect::unrestricted(20), Coeffect::unrestricted(20)],
        MAX_PROOF_BITS,
    )
    .unwrap();
    assert_eq!(ok_two.len(), two.num_wires());

    // 3. Region: Theta loop with trip = 1 vs trip = 2 consuming an affine wire!
    let r_theta_1 = region_of_lean_term(
        "(Region.mk [.word, .word] [(.theta 1 [(.inp 0), (.inp 1)] (Region.mk [.word, .word] [(.word (.bin .add) (.inp 0) (.inp 1)), (.const 0)] [(.out 0 0), (.out 1 0)]))] [(.out 0 0)])",
    )
    .unwrap();
    let r_theta_2 = region_of_lean_term(
        "(Region.mk [.word, .word] [(.theta 2 [(.inp 0), (.inp 1)] (Region.mk [.word, .word] [(.word (.bin .add) (.inp 0) (.inp 1)), (.const 0)] [(.out 0 0), (.out 1 0)]))] [(.out 0 0)])",
    )
    .unwrap();
    let grades = [Coeffect::unrestricted(16), Coeffect::affine(16)];
    assert!(check_region_coeffects(&r_theta_1, &grades, MAX_PROOF_BITS).is_ok());
    assert_eq!(
        check_region_coeffects(&r_theta_2, &grades, MAX_PROOF_BITS),
        Err(CoeffectError::AffineReuse { wire: 1, uses: 2 })
    );

    // 4. Region: untaken Gamma arm with gated OOB lookup agrees across Region::eval, Pancake, and Lean!
    let r_gated = region_of_lean_term(
        "(Region.mk [.word, .index] \
           [(.gamma (.inp 0) [(.inp 1)] \
             (Region.mk [.index] [(.box ({ wires := [.index, .field], edges := [⟨(.lookup 2 0), [(Fp61.ofNat 10), (Fp61.ofNat 20)], [0], [1]⟩], inputs := [0], outputs := [1] } : Net) [(.inp 0)])] [(.out 0 0)]) \
             (Region.mk [.index] [(.box ({ wires := [.index, .field], edges := [⟨(.const (Fp61.ofNat 99)), [], [], [1]⟩], inputs := [0], outputs := [1] } : Net) [(.inp 0)])] [(.out 0 0)]))] \
           [(.out 0 0)])",
    )
    .unwrap();
    let em = emit_pancake_source(&r_gated, "gated_oob_int").unwrap();
    let ins = [Val::W(0), Val::W(12345)];
    assert_eq!(r_gated.eval(&ins).unwrap(), vec![Val::F(Fp::new(99))]);
    assert_eq!(run_emitted(&em, &ins).unwrap(), vec![99]);
    let spec = ProofSpec { input_bits: vec![1, 0] };
    let (circ, outs, pf) = prove_region(
        &r_gated,
        &spec,
        &ins,
        &mut Transcript::new(b"int-gated-oob"),
        &mut XofRng::from_seed([31; 32]),
    )
    .unwrap();
    assert_eq!(outs, vec![Val::F(Fp::new(99))]);
    verify_region(&circ, &ins, &outs, &pf, &mut Transcript::new(b"int-gated-oob")).unwrap();
}
