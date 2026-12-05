//! `stdlib.qwen35.tile.*` from catena-models' `qwen35_tile_hip.hex`, compiled by upstream
//! catena-lang, lowered to a region and proved.

use dsig_catena::{CatenaError, CatenaProgram, catena_to_region, eval_u64, sources};
use dsig_field::rng::XofRng;
use dsig_field::{Fp, Transcript};
use dsig_hypergraph::open_hypergraph::Sort;
use dsig_hypergraph::optic_shout::prove_optic_with_shout_from_wires;
use dsig_hypergraph::pancake_catena_weld::{
    ProofSpec, Region, Val, WeldError, lower_region_to_circuit, prove_region, region_witness,
    verify_region,
};
use dsig_hypergraph::{prove_optic_with_shout, verify_optic_with_shout};

use catena_lang::codegen::GpuDialect;

const ROW: &str = "stdlib.qwen35.tile.row";
const U64_KERNELS: &[&str] = &[
    "stdlib.qwen35.tile.row",
    "stdlib.qwen35.tile.col",
    "stdlib.qwen35.tile.a-row",
    "stdlib.qwen35.tile.a-k",
    "stdlib.qwen35.tile.b-row",
    "stdlib.qwen35.tile.b-k",
    "stdlib.qwen35.tile.block-layout",
];

fn tile() -> CatenaProgram {
    CatenaProgram::compile(sources::qwen35_tile_hip(), U64_KERNELS, GpuDialect::Hip).unwrap()
}

fn prove(
    region: &Region,
    spec: &ProofSpec,
    ins: &[Val],
) -> (Vec<Val>, dsig_hypergraph::pancake_catena_weld::RegionProof) {
    let (_, outs, proof) = prove_region(
        region,
        spec,
        ins,
        &mut Transcript::new(b"catena tile"),
        &mut XofRng::from_seed([7; 32]),
    )
    .unwrap();
    (outs, proof)
}

/// The region of every `u64` tile kernel agrees with the upstream-semantics evaluator, and
/// `tile.row` is `tid / 16 + 2 j` (the layout comment in the source).
#[test]
fn tile_kernels_lower_and_agree_with_upstream_semantics() {
    let prog = tile();
    for &k in U64_KERNELS {
        let region = catena_to_region(&prog, k).unwrap();
        let n = region.inputs.len();
        for tid in [0u64, 1, 15, 16, 17, 31, 255, 1 << 20, u64::MAX] {
            for other in [0u64, 1, 2, 7, 1 << 33, u64::MAX] {
                let ins: Vec<u64> = [tid, other, other ^ 5].into_iter().take(n).collect();
                let want = eval_u64(&prog, k, &ins).unwrap();
                let got: Vec<u64> = region
                    .eval(&ins.iter().map(|&v| Val::W(v)).collect::<Vec<_>>())
                    .unwrap()
                    .iter()
                    .map(|v| v.as_word())
                    .collect();
                assert_eq!(got, want, "{k} at {ins:?}");
            }
        }
    }
    for tid in 0..64u64 {
        for j in 0..8u64 {
            assert_eq!(
                eval_u64(&prog, ROW, &[tid, j]).unwrap(),
                vec![tid / 16 + 2 * j]
            );
            assert_eq!(
                eval_u64(&prog, "stdlib.qwen35.tile.col", &[tid, j]).unwrap(),
                vec![tid % 16]
            );
            assert_eq!(
                eval_u64(&prog, "stdlib.qwen35.tile.a-k", &[tid, 3, j]).unwrap(),
                vec![3 + j]
            );
        }
    }
    assert_eq!(
        eval_u64(&prog, "stdlib.qwen35.tile.block-layout", &[]).unwrap(),
        vec![1]
    );
}

/// The kernels outside the `u64` fragment are refused, not approximated.
#[test]
fn bf16_tile_dot_is_refused() {
    let prog = CatenaProgram::compile(
        sources::qwen35_tile_hip(),
        &["stdlib.qwen35.tile.dot"],
        GpuDialect::Hip,
    )
    .unwrap();
    // Upstream code generation does not lower it from an entry point, and its types are
    // outside the `u64`/`bool` fragment: either is a refusal, not an approximation.
    match catena_to_region(&prog, "stdlib.qwen35.tile.dot") {
        Err(CatenaError::Unsupported { .. } | CatenaError::Definition(_)) => {}
        other => panic!("bf16 WMMA tile must be refused, got {other:?}"),
    }
}

/// `stdlib.*` definitions are lowered by upstream code generation only at call sites, so each
/// root gets a `dsig.entry.` wrapper; upstream lowered it, so the root's graph went through
/// upstream operation dispatch and type binding.
#[test]
fn roots_are_lowered_by_upstream_codegen() {
    let prog = tile();
    for &k in U64_KERNELS {
        assert!(prog.lowered_by_codegen(k), "{k}");
        assert!(
            prog.definition_names()
                .contains(&format!("{}{k}", dsig_catena::ENTRY_PREFIX)),
            "{k}"
        );
    }
}

#[test]
fn tile_row_proves_and_verifies() {
    let prog = tile();
    let region = catena_to_region(&prog, ROW).unwrap();
    let spec = ProofSpec {
        input_bits: vec![32, 32],
    };
    let ins = [Val::W(37), Val::W(5)];
    let (outs, proof) = prove(&region, &spec, &ins);
    assert_eq!(outs, vec![Val::W(37 / 16 + 10)]);
    assert_eq!(eval_u64(&prog, ROW, &[37, 5]).unwrap(), vec![12]);
    let vc = lower_region_to_circuit(&region, &spec).unwrap();
    verify_region(
        &vc,
        &ins,
        &outs,
        &proof,
        &mut Transcript::new(b"catena tile"),
    )
    .unwrap();

    // Falsifier: a wrong output, a wrong public input.
    assert!(
        verify_region(
            &vc,
            &ins,
            &[Val::W(13)],
            &proof,
            &mut Transcript::new(b"catena tile")
        )
        .is_err()
    );
    assert!(
        verify_region(
            &vc,
            &[Val::W(38), Val::W(5)],
            &outs,
            &proof,
            &mut Transcript::new(b"catena tile")
        )
        .is_err()
    );
}

/// Division by zero traps upstream (`assert(y != 0)`); the region has no proof for it either.
#[test]
fn division_by_zero_has_no_proof() {
    let src = r#"
(def program test.div : {(u64 val) (u64 val)} -> (u64 val) =
 ([a b.]
  ({[.a] [.b]} stdlib.models.memory.u64.div [q.])
  [.q]
 ))
"#;
    let prog = CatenaProgram::compile(
        sources::with_core_stdlib(&[sources::MEMORY_HEX, sources::NUMERIC_HEX, src]),
        &["test.div"],
        GpuDialect::Hip,
    )
    .unwrap();
    assert!(matches!(
        eval_u64(&prog, "test.div", &[9, 0]),
        Err(CatenaError::Trap(_))
    ));
    assert_eq!(eval_u64(&prog, "test.div", &[9, 2]).unwrap(), vec![4]);
    let region = catena_to_region(&prog, "test.div").unwrap();
    let spec = ProofSpec {
        input_bits: vec![16, 16],
    };
    let r = prove_region(
        &region,
        &spec,
        &[Val::W(9), Val::W(0)],
        &mut Transcript::new(b"div0"),
        &mut XofRng::from_seed([1; 32]),
    );
    assert!(
        matches!(&r, Err(WeldError::Witness(m)) if m == "division by zero"),
        "a proof of 9 / 0 must not exist, and for that reason: {:?}",
        r.err()
    );
}

/// Falsifier (tampered kernel): the source with the tile width changed from 16 to 8 still passes
/// upstream checking and proves under its own circuit; the verifier built from the genuine
/// kernel rejects that proof. A verifier that took the circuit from the prover would accept it.
#[test]
fn tampered_kernel_is_rejected() {
    let genuine = tile();
    let needle = "({[.tid] (const.u64.0x0000000000000010)} stdlib.models.memory.u64.div [lane.])";
    assert_eq!(sources::QWEN35_TILE_HIP_HEX.matches(needle).count(), 1);
    let tampered_src = sources::QWEN35_TILE_HIP_HEX.replace(
        needle,
        "({[.tid] (const.u64.0x0000000000000008)} stdlib.models.memory.u64.div [lane.])",
    );
    let tampered = CatenaProgram::compile(
        sources::with_core_stdlib(&[
            sources::MEMORY_HEX,
            sources::NUMERIC_HEX,
            sources::QWEN35_TILE_HEX,
            &tampered_src,
        ]),
        &[ROW],
        GpuDialect::Hip,
    )
    .unwrap();
    let spec = ProofSpec {
        input_bits: vec![32, 32],
    };
    let ins = [Val::W(37), Val::W(5)];
    let bad_region = catena_to_region(&tampered, ROW).unwrap();
    let (outs, proof) = prove(&bad_region, &spec, &ins);
    assert_eq!(outs, vec![Val::W(37 / 8 + 10)]);

    let bad_vc = lower_region_to_circuit(&bad_region, &spec).unwrap();
    verify_region(
        &bad_vc,
        &ins,
        &outs,
        &proof,
        &mut Transcript::new(b"catena tile"),
    )
    .expect("the prover's own circuit accepts (the weakened checker)");
    let vc = lower_region_to_circuit(&catena_to_region(&genuine, ROW).unwrap(), &spec).unwrap();
    assert_ne!(vc, bad_vc);
    assert!(
        verify_region(
            &vc,
            &ins,
            &outs,
            &proof,
            &mut Transcript::new(b"catena tile")
        )
        .is_err(),
        "the genuine kernel's circuit must reject the tampered kernel's proof"
    );
}

/// Falsifier (forged witness): bump one range-limb witness so the claimed `tid / 16` changes. The
/// forged trace is a genuine evaluation of the circuit, so the evaluation proof itself goes
/// through; what rejects it is the Euclidean-division constraint (`tid = q * 16 + r`) pinned to
/// zero. A verifier that does not pin the constraint outputs accepts the forged output.
#[test]
fn forged_division_witness_is_rejected() {
    let prog = tile();
    let region = catena_to_region(&prog, ROW).unwrap();
    let spec = ProofSpec {
        input_bits: vec![32, 32],
    };
    let ins = [Val::W(37), Val::W(5)];
    let circ = lower_region_to_circuit(&region, &spec).unwrap();
    let honest = region_witness(&region, &spec, &ins).unwrap();
    let honest_out = circ.hg.eval(&honest).unwrap();
    assert_eq!(honest_out[0], Fp::new(12));
    assert!(circ.zero_outputs.iter().all(|&z| honest_out[z] == Fp::ZERO));

    let sorts = circ.hg.input_sorts();
    let (forged, forged_out) = (circ.n_public..honest.len())
        .filter(|&i| sorts[i] == Sort::Index && honest[i].value() + 1 < 256)
        .find_map(|i| {
            let mut f = honest.clone();
            f[i] += Fp::ONE;
            let out = circ.hg.eval(&f).ok()?;
            (out[0] != honest_out[0]).then_some((f, out))
        })
        .expect("some limb of the quotient moves the output");
    assert!(
        circ.zero_outputs.iter().any(|&z| forged_out[z] != Fp::ZERO),
        "the forged trace violates a gadget constraint"
    );

    let (full, proof) = prove_optic_with_shout(
        &circ.hg,
        &forged,
        circ.n_public,
        &mut Transcript::new(b"forge"),
        &mut XofRng::from_seed([9; 32]),
    )
    .unwrap();
    assert_eq!(full, forged_out);
    let public: Vec<Fp> = forged[..circ.n_public].to_vec();
    // Weakened checker: no zero pins.
    verify_optic_with_shout(
        &circ.hg,
        &public,
        &full,
        &[],
        &proof,
        &mut Transcript::new(b"forge"),
    )
    .expect("without the constraint pins the forged output verifies");
    // The real checker.
    let claimed = [Val::W(full[0].value())];
    assert_ne!(claimed[0], Val::W(12));
    let mut padded = full.clone();
    for &z in &circ.zero_outputs {
        padded[z] = Fp::ZERO;
    }
    assert!(
        verify_optic_with_shout(
            &circ.hg,
            &public,
            &full,
            &circ.zero_outputs,
            &proof,
            &mut Transcript::new(b"forge")
        )
        .is_err()
    );
    assert!(
        verify_optic_with_shout(
            &circ.hg,
            &public,
            &padded,
            &circ.zero_outputs,
            &proof,
            &mut Transcript::new(b"forge")
        )
        .is_err()
    );
    let proof = dsig_hypergraph::pancake_catena_weld::RegionProof { inner: proof };
    assert!(
        verify_region(
            &circ,
            &ins,
            &claimed,
            &proof,
            &mut Transcript::new(b"forge")
        )
        .is_err()
    );

    // The prover also lies in the proof itself: it is made from the forged wire trace with the
    // claimed outputs set to the forged value and every constraint pin claimed zero.
    let wires = circ.hg.eval_wires(&forged).unwrap();
    let lied = prove_optic_with_shout_from_wires(
        &circ.hg,
        &forged,
        &wires,
        circ.n_public,
        &padded,
        &mut Transcript::new(b"forge-lie"),
        &mut XofRng::from_seed([10; 32]),
    )
    .unwrap();
    assert!(
        verify_optic_with_shout(
            &circ.hg,
            &public,
            &padded,
            &circ.zero_outputs,
            &lied,
            &mut Transcript::new(b"forge-lie")
        )
        .is_err(),
        "claimed-zero constraint pins over a nonzero trace must be rejected"
    );
    let lied = dsig_hypergraph::pancake_catena_weld::RegionProof { inner: lied };
    assert!(
        verify_region(
            &circ,
            &ins,
            &claimed,
            &lied,
            &mut Transcript::new(b"forge-lie")
        )
        .is_err()
    );
}

/// Every `u64` tile kernel proves on sample inputs, its proved outputs are the upstream
/// semantics, and a wrong output is rejected.
#[test]
fn every_tile_kernel_proves_and_rejects_a_wrong_output() {
    let prog = tile();
    for &k in U64_KERNELS {
        let region = catena_to_region(&prog, k).unwrap();
        let n = region.inputs.len();
        let args: Vec<u64> = [37u64, 5, 2].into_iter().take(n).collect();
        let ins: Vec<Val> = args.iter().map(|&v| Val::W(v)).collect();
        let spec = ProofSpec {
            input_bits: vec![32; n],
        };
        let (outs, proof) = prove(&region, &spec, &ins);
        let want = eval_u64(&prog, k, &args).unwrap();
        assert_eq!(
            outs.iter().map(|v| v.as_word()).collect::<Vec<_>>(),
            want,
            "{k}"
        );
        let vc = lower_region_to_circuit(&region, &spec).unwrap();
        verify_region(
            &vc,
            &ins,
            &outs,
            &proof,
            &mut Transcript::new(b"catena tile"),
        )
        .unwrap();
        for j in 0..outs.len() {
            let mut bad = outs.clone();
            bad[j] = Val::W(outs[j].as_word() + 1);
            assert!(
                verify_region(
                    &vc,
                    &ins,
                    &bad,
                    &proof,
                    &mut Transcript::new(b"catena tile")
                )
                .is_err(),
                "{k}: output {j} + 1 must be rejected"
            );
        }
    }
}

/// The statement holds only for inputs inside the declared widths, and the verifier enforces
/// them: a 33-bit input to a 32-bit port is refused before any proof is read.
#[test]
fn inputs_wider_than_declared_are_refused() {
    let prog = tile();
    let region = catena_to_region(&prog, ROW).unwrap();
    let spec = ProofSpec {
        input_bits: vec![32, 32],
    };
    let ins = [Val::W(37), Val::W(5)];
    let (outs, proof) = prove(&region, &spec, &ins);
    let vc = lower_region_to_circuit(&region, &spec).unwrap();
    let wide = [Val::W((1 << 32) + 37), Val::W(5)];
    match verify_region(
        &vc,
        &wide,
        &outs,
        &proof,
        &mut Transcript::new(b"catena tile"),
    ) {
        Err(WeldError::Port(m)) => assert_eq!(m, "public input 0 has the wrong type or width"),
        other => panic!("a 33-bit input must be refused by the width check, got {other:?}"),
    }
}

/// Forge the Euclidean witness of `kernel(x, ..)` (whose only output is a quotient) from
/// `(q, r)` to `(q2, r2)` with `q2 d + r2 = x` still true, so only the `r < d` gap pin fails.
/// The forged limbs stay inside their declared widths. Checks: the forged trace violates
/// exactly one constraint pin; a checker
/// without that pin accepts the forged output; the real checker rejects it.
fn forge_remainder(
    region: &Region,
    spec: &ProofSpec,
    ins: &[Val],
    (q, r): (u64, u64),
    (q2, r2): (u64, u64),
) {
    let circ = lower_region_to_circuit(region, spec).unwrap();
    let honest = region_witness(region, spec, ins).unwrap();
    let honest_out = circ.hg.eval(&honest).unwrap();
    assert_eq!(honest_out[0], Fp::new(q));
    let sorts = circ.hg.input_sorts();
    let limbs: Vec<usize> = (circ.n_public..honest.len())
        .filter(|&i| sorts[i] == Sort::Index)
        .collect();
    let honest_ref = &honest;
    let limbs_ref = &limbs;
    let pairs: Vec<(usize, usize)> = limbs
        .iter()
        .filter(|&&i| honest_ref[i] == Fp::new(q))
        .flat_map(|&i| {
            limbs_ref
                .iter()
                .filter(move |&&j| j != i && honest_ref[j] == Fp::new(r))
                .map(move |&j| (i, j))
        })
        .collect();
    // Of the candidate (quotient limb, remainder limb) pairs, keep the forgery that violates the
    // fewest constraint pins (as a cheater would).
    let (forged, violated) = pairs
        .into_iter()
        .filter_map(|(i, j)| {
            let mut f = honest.clone();
            f[i] = Fp::new(q2);
            f[j] = Fp::new(r2);
            // A partial-width limb `r < 2^k` has a shifted lookup `r + 256 - 2^k` pinned to it;
            // a cheater whose `r2` still fits `k` bits moves it along.
            for k in 1..8 {
                let off = 256 - (1u64 << k);
                if r2 < 1 << k {
                    for &l in limbs_ref {
                        if l != i && l != j && honest[l] == Fp::new(r + off) {
                            f[l] = Fp::new(r2 + off);
                        }
                    }
                }
            }
            let out = circ.hg.eval(&f).ok()?;
            let violated: Vec<usize> = circ
                .zero_outputs
                .iter()
                .copied()
                .filter(|&z| out[z] != Fp::ZERO)
                .collect();
            (out[0] == Fp::new(q2)).then_some((f, violated))
        })
        .min_by_key(|(_, v)| v.len())
        .expect("the low limbs of q and r are witness inputs");
    assert_eq!(violated.len(), 1, "only the gap pin fails: {violated:?}");
    let public: Vec<Fp> = forged[..circ.n_public].to_vec();
    let (full, proof) = prove_optic_with_shout(
        &circ.hg,
        &forged,
        circ.n_public,
        &mut Transcript::new(b"gap"),
        &mut XofRng::from_seed([11; 32]),
    )
    .unwrap();
    let weakened: Vec<usize> = circ
        .zero_outputs
        .iter()
        .copied()
        .filter(|z| *z != violated[0])
        .collect();
    verify_optic_with_shout(
        &circ.hg,
        &public,
        &full,
        &weakened,
        &proof,
        &mut Transcript::new(b"gap"),
    )
    .expect("a checker without the gap pin accepts the forged quotient");
    assert!(
        verify_optic_with_shout(
            &circ.hg,
            &public,
            &full,
            &circ.zero_outputs,
            &proof,
            &mut Transcript::new(b"gap")
        )
        .is_err()
    );
    let proof = dsig_hypergraph::pancake_catena_weld::RegionProof { inner: proof };
    assert!(
        verify_region(
            &circ,
            ins,
            &[Val::W(q2)],
            &proof,
            &mut Transcript::new(b"gap")
        )
        .is_err(),
        "r = {r2} >= d must be rejected"
    );
}

fn div_kernel(body: &str) -> CatenaProgram {
    let src = format!(
        "(def program test.div : {{(u64 val) (u64 val)}} -> (u64 val) =\n ([a b.]\n  {body}\n  [.q]\n ))\n"
    );
    CatenaProgram::compile(
        sources::with_core_stdlib(&[sources::MEMORY_HEX, sources::NUMERIC_HEX, &src]),
        &["test.div"],
        GpuDialect::Hip,
    )
    .unwrap()
}

/// Falsifier (`r < d`): `9 / 2` with the witness `q = 0, r = 9`. `9 = 0 * 2 + 9` holds, so the
/// Euclidean equation is satisfied and only the gap pin `r + g = d - 1` rejects the claim
/// `9 / 2 = 0`. The divisor is a variable, so `r` is ranged to its 16 bits, not to `d - 1`.
#[test]
fn remainder_at_least_divisor_is_rejected_for_a_variable_divisor() {
    let prog = div_kernel("({[.a] [.b]} stdlib.models.memory.u64.div [q.])");
    let region = catena_to_region(&prog, "test.div").unwrap();
    let spec = ProofSpec {
        input_bits: vec![16, 16],
    };
    forge_remainder(&region, &spec, &[Val::W(9), Val::W(2)], (4, 1), (0, 9));
}

/// Falsifier (`r < d`, constant divisor that is not a power of two): `40 / 17` with `q = 1,
/// r = 23`. `r` is ranged to `bitlen(16) = 5` bits, so `23` is a legal limb and only the gap
/// pin rejects it. (For `16`, `32`, `256` the limb width alone forces `r < d`.)
#[test]
fn remainder_at_least_divisor_is_rejected_for_a_non_power_of_two_constant() {
    let prog =
        div_kernel("({[.a] (const.u64.0x0000000000000011)} stdlib.models.memory.u64.div [q.])");
    let region = catena_to_region(&prog, "test.div").unwrap();
    let spec = ProofSpec {
        input_bits: vec![16, 16],
    };
    forge_remainder(&region, &spec, &[Val::W(40), Val::W(0)], (2, 6), (1, 23));
}
