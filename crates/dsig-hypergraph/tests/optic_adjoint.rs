//! The optic functor is exact reverse-mode differentiation, and the reverse-adjoint sumcheck is
//! complete and sound.

use dsig_field::poly::interpolate_coeffs;
use dsig_field::rng::{SplitMix64, XofRng};
use dsig_field::{Ext5, Fp, Transcript};
use dsig_hypergraph::test_circuit;
use dsig_hypergraph::optic_adjoint::{input_vars, jvp, prove_from_trace};
use dsig_hypergraph::{AdjointError, Builder, HgError, OpenHypergraph, Scalar, Sort, prove_optic_adjoint, to_optic, verify_optic_adjoint};


fn dot<F: Scalar>(a: &[F], b: &[F]) -> F {
    a.iter().zip(b).fold(F::ZERO, |acc, (x, y)| acc + *x * *y)
}

fn check_adjoint<F: Scalar>(g: &OpenHypergraph, mut sample: impl FnMut() -> F) {
    let optic = to_optic(g).unwrap();
    optic.fwd.validate().unwrap();
    optic.rev.validate().unwrap();
    let x: Vec<F> = (0..g.inputs.len()).map(|_| sample()).collect();
    let dx: Vec<F> = (0..g.inputs.len()).map(|_| sample()).collect();
    let q: Vec<F> = (0..g.outputs.len()).map(|_| sample()).collect();
    let (y, jdx) = jvp(g, &x, &dx).unwrap();
    let (y2, grad) = optic.vjp(&x, &q).unwrap();
    assert_eq!(y, y2);
    assert_eq!(y, g.eval(&x).unwrap());
    assert_eq!(dot(&q, &jdx), dot(&grad, &dx), "<q, J dx> = <J^T q, dx>");
}

#[test]
fn reverse_mode_is_the_adjoint_of_forward_mode() {
    let mut rng = SplitMix64::new(21);
    for i in 0..25 {
        let g = test_circuit(&format!("optic_adjoint_{i}")).unwrap();
        let mut r1 = rng.clone();
        check_adjoint::<Fp>(&g, || r1.fp());
        let mut r2 = rng.clone();
        check_adjoint::<Ext5>(&g, || r2.ext5());
        rng.next_u64();
    }
    check_adjoint::<Ext5>(&test_circuit("recurrence_t6_d3_a7_readout").unwrap(), || rng.ext5());
    check_adjoint::<Fp>(&test_circuit("optic_adjoint_layered_0").unwrap(), || rng.fp());
}

/// The forward-mode oracle is itself checked against the definition of the derivative:
/// `t -> <q, f(x + t dx)>` is a polynomial of degree at most `D`, its linear coefficient is
/// `<q, J dx>`. Only plain evaluation is used.
#[test]
fn reverse_mode_matches_the_derivative_of_the_polynomial() {
    let mut rng = SplitMix64::new(22);
    let mut checked = 0;
    for i in 0..60 {
        let g = test_circuit(&format!("optic_deriv_{i}")).unwrap();
        let deg = g.degree_bound().unwrap().unwrap();
        if deg > 24 {
            continue;
        }
        let x: Vec<Ext5> = (0..5).map(|_| rng.ext5()).collect();
        let dx: Vec<Ext5> = (0..5).map(|_| rng.ext5()).collect();
        let q: Vec<Ext5> = (0..3).map(|_| rng.ext5()).collect();
        let evals: Vec<Ext5> = (0..=deg)
            .map(|t| {
                let tt = Ext5::from_u64(t);
                let pt: Vec<Ext5> = x.iter().zip(&dx).map(|(a, b)| *a + tt * *b).collect();
                dot(&q, &g.eval(&pt).unwrap())
            })
            .collect();
        let derivative = interpolate_coeffs(&evals).get(1).copied().unwrap_or(Ext5::ZERO);
        let (_, grad) = to_optic(&g).unwrap().vjp(&x, &q).unwrap();
        assert_eq!(dot(&grad, &dx), derivative);
        checked += 1;
    }
    assert!(checked >= 30, "only {checked} graphs had small degree");
}

#[test]
fn residuals_are_minimal() {
    // Linear maps save nothing.
    let mut b = Builder::new();
    let x: Vec<_> = (0..4).map(|_| b.input(Sort::Field)).collect();
    let m: Vec<Fp> = (1..=8).map(Fp::new).collect();
    let y = b.mat_vec(2, 4, &m, &x);
    let z = b.add(y[0], y[1]);
    let w = b.scale(Fp::new(3), z);
    b.output(w);
    let lin = b.finish();
    let optic = to_optic(&lin).unwrap();
    assert!(optic.residual_wires.is_empty());
    // The recurrence saves exactly u_t and k_t: 2 d T values, never a d x d state.
    let (t, d) = (8, 5);
    let g = test_circuit("recurrence_t8_d5_a3").unwrap();
    let optic = to_optic(&g).unwrap();
    assert_eq!(optic.residual_wires.len(), 2 * d * t);
    let mut inputs = g.inputs.clone();
    let mut res = optic.residual_wires.clone();
    inputs.sort_unstable();
    res.sort_unstable();
    assert_eq!(res, inputs);
}

#[test]
fn index_wires_carry_no_cotangent() {
    let table: Vec<Fp> = (0..8).map(|i| Fp::new(3 * i + 1)).collect();
    let mut b = Builder::new();
    let i = b.input(Sort::Index);
    let x = b.input(Sort::Field);
    let t = b.table_read(&table, i);
    let y = b.mul(t, x);
    b.output(y);
    let g = b.finish();
    let optic = to_optic(&g).unwrap();
    let (_, grad) = optic.vjp(&[Fp::new(5), Fp::new(9)], &[Fp::ONE]).unwrap();
    assert_eq!(grad, vec![Fp::ZERO, table[5]]);
}

fn transcript() -> Transcript {
    Transcript::new(b"dsig-hypergraph/test")
}

fn prove(g: &OpenHypergraph, x: &[Fp], seed: u8) -> (Vec<Fp>, dsig_hypergraph::AdjointProof) {
    prove_optic_adjoint(g, x, &mut transcript(), &mut XofRng::from_seed([seed; 32])).unwrap()
}

#[test]
fn adjoint_proof_is_complete_for_circuits_and_recurrences() {
    let mut rng = SplitMix64::new(23);
    let cases = [
        test_circuit("optic_complete_0").unwrap(),
        test_circuit("optic_complete_1").unwrap(),
        test_circuit("recurrence_t16_d4_a5_readout").unwrap(),
        test_circuit("recurrence_t16_d4_a1").unwrap(),
    ];
    for (n, g) in cases.iter().enumerate() {
        let x: Vec<Fp> = (0..g.inputs.len()).map(|_| rng.fp()).collect();
        let (y, proof) = prove(g, &x, n as u8);
        assert_eq!(y, g.eval(&x).unwrap());
        assert_eq!(verify_optic_adjoint(g, &y, &proof, &mut transcript()), Ok(()), "case {n}");
    }
}

#[test]
fn adjoint_proof_commits_only_the_inputs() {
    let (t, d) = (32, 8);
    let g = test_circuit("recurrence_t32_d8_a2_readout").unwrap();
    assert_eq!(g.inputs.len(), 3 * d * t);
    // One commitment of 2^input_vars cells, against T d^2 state cells.
    assert_eq!(input_vars(&g), 10);
    let states: usize = g.ops.iter().filter(|o| matches!(o, dsig_hypergraph::Op::RankOneUpdate { .. })).count() * d * d;
    assert_eq!(states, t * d * d);
    assert!((1 << input_vars(&g)) * 2 <= states);
}

#[test]
fn adjoint_proof_rejects_wrong_outputs() {
    let mut rng = SplitMix64::new(24);
    let g = test_circuit("recurrence_t8_d3_a4_readout").unwrap();
    let x: Vec<Fp> = (0..g.inputs.len()).map(|_| rng.fp()).collect();
    let (y, proof) = prove(&g, &x, 1);
    for k in [0, y.len() / 2, y.len() - 1] {
        let mut bad = y.clone();
        bad[k] += Fp::ONE;
        assert!(verify_optic_adjoint(&g, &bad, &proof, &mut transcript()).is_err());
    }
}

/// A prover that changes one intermediate wire and recomputes everything above it consistently.
#[test]
fn adjoint_proof_catches_a_lying_trace() {
    let mut rng = SplitMix64::new(25);
    for (n, g) in [test_circuit("optic_lying_0").unwrap(), test_circuit("recurrence_t8_d3_a4_readout").unwrap()].iter().enumerate() {
        let layers = g.stratify_parallel_layers().unwrap();
        let x: Vec<Fp> = (0..g.inputs.len()).map(|_| rng.fp()).collect();
        let mut wires = g.eval_wires(&x).unwrap();
        let mid = layers.depth() / 2;
        let victim = g.targets(layers.layer(mid)[0] as usize)[0];
        wires[victim as usize] += Fp::ONE;
        for l in mid + 1..layers.depth() {
            for &e in layers.layer(l) {
                let e = e as usize;
                let ins: Vec<Fp> = g.sources(e).iter().map(|w| wires[*w as usize]).collect();
                let mut outs = vec![Fp::ZERO; g.targets(e).len()];
                g.ops[e].eval(g.payload(e), &ins, &mut outs, e).unwrap();
                for (w, v) in g.targets(e).iter().zip(outs) {
                    wires[*w as usize] = v;
                }
            }
        }
        let lying: Vec<Fp> = g.outputs.iter().map(|w| wires[*w as usize]).collect();
        assert_ne!(lying, g.eval(&x).unwrap(), "case {n}: the lie must reach the outputs");
        let proof = prove_from_trace(g, &wires, &mut transcript(), &mut XofRng::from_seed([9; 32])).unwrap();
        let err = verify_optic_adjoint(g, &lying, &proof, &mut transcript()).unwrap_err();
        assert!(matches!(err, AdjointError::Level { .. } | AdjointError::Inputs | AdjointError::Whir(_)), "case {n}: {err:?}");
        // The untouched trace verifies.
        let honest = g.eval_wires(&x).unwrap();
        let y: Vec<Fp> = g.outputs.iter().map(|w| honest[*w as usize]).collect();
        let proof = prove_from_trace(g, &honest, &mut transcript(), &mut XofRng::from_seed([9; 32])).unwrap();
        assert_eq!(verify_optic_adjoint(g, &y, &proof, &mut transcript()), Ok(()));
    }
}

#[test]
fn adjoint_proof_rejects_tampering() {
    let mut rng = SplitMix64::new(26);
    let g = test_circuit("optic_tamper_0").unwrap();
    let x: Vec<Fp> = (0..g.inputs.len()).map(|_| rng.fp()).collect();
    let (y, proof) = prove(&g, &x, 2);
    let check = |p: &dsig_hypergraph::AdjointProof| verify_optic_adjoint(&g, &y, p, &mut transcript());
    assert_eq!(check(&proof), Ok(()));
    let bump = |e: &mut Ext5| *e += Ext5::ONE;
    let mut tampered: Vec<dsig_hypergraph::AdjointProof> = Vec::new();
    for li in [0, proof.levels.len() - 1] {
        let mut p = proof.clone();
        bump(&mut p.levels[li].h);
        tampered.push(p);
        let mut p = proof.clone();
        bump(&mut p.levels[li].a);
        tampered.push(p);
        let mut p = proof.clone();
        bump(&mut p.levels[li].b);
        tampered.push(p);
        let mut p = proof.clone();
        bump(&mut p.levels[li].rounds[0][1]);
        tampered.push(p);
    }
    let mut p = proof.clone();
    bump(&mut p.input_value);
    tampered.push(p);
    let mut p = proof.clone();
    bump(&mut p.input_rounds[2][0]);
    tampered.push(p);
    let mut p = proof.clone();
    p.levels.pop();
    tampered.push(p);
    let mut p = proof.clone();
    p.levels[0].rounds.pop();
    tampered.push(p);
    let mut p = proof.clone();
    p.commitment.root[0] ^= 1;
    tampered.push(p);
    let mut p = proof.clone();
    p.whir.final_poly[0] += Ext5::ONE;
    tampered.push(p);
    for (i, p) in tampered.iter().enumerate() {
        assert!(check(p).is_err(), "tamper {i} accepted");
    }
    // A different graph with the same shape does not accept the proof.
    let other = test_circuit("optic_tamper_other_0").unwrap();
    assert!(verify_optic_adjoint(&other, &y, &proof, &mut transcript()).is_err());
    // A different transcript context does not either.
    assert!(verify_optic_adjoint(&g, &y, &proof, &mut Transcript::new(b"other")).is_err());
}

#[test]
fn adjoint_proof_refuses_lookups() {
    let mut b = Builder::new();
    let i = b.input(Sort::Index);
    let t = b.table_read(&[Fp::ONE, Fp::TWO], i);
    b.output(t);
    let g = b.finish();
    let err = prove_optic_adjoint(&g, &[Fp::ONE], &mut transcript(), &mut XofRng::from_seed([0; 32])).unwrap_err();
    assert_eq!(err, AdjointError::Graph(HgError::Unsupported { edge: 0 }));
}
