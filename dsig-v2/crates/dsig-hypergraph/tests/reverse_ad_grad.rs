//! The training-step hypergraph computes exact reverse-mode gradients (checked against the
//! independent forward-mode oracle) and its proof rejects any tampered gradient or update.

use dsig_field::rng::{SplitMix64, XofRng};
use dsig_field::{Fp, Transcript};
use dsig_hypergraph::{model_circuit, test_circuit};
use dsig_hypergraph::optic_adjoint::jvp;
use dsig_hypergraph::reverse_ad_grad::{LoraBonsaiBlock, StepOutputs, TrainingStep, prove_training_step, training_step, verify_training_step};
use dsig_hypergraph::{AdjointError, HgError, OpenHypergraph};


/// `dL/dw_j = <y - t, J e_j>` and `W' = W - eta g` from forward-mode derivatives only.
fn oracle(f: &OpenHypergraph, n_params: usize, eta: Fp, w: &[Fp], x: &[Fp], t: &[Fp]) -> StepOutputs {
    let ins = [w, x].concat();
    let y = f.eval(&ins).unwrap();
    let dy: Vec<Fp> = y.iter().zip(t).map(|(a, b)| *a - *b).collect();
    let half = Fp::new(2).inverse();
    let loss = dy.iter().fold(Fp::ZERO, |acc, d| acc + half * *d * *d);
    let grad: Vec<Fp> = (0..ins.len())
        .map(|j| {
            let mut e = vec![Fp::ZERO; ins.len()];
            e[j] = Fp::ONE;
            let (_, jdx) = jvp(f, &ins, &e).unwrap();
            dy.iter().zip(&jdx).fold(Fp::ZERO, |acc, (a, b)| acc + *a * *b)
        })
        .collect();
    let params_next = w.iter().zip(&grad).map(|(p, g)| *p - eta * *g).collect();
    StepOutputs { y, loss, grad_params: grad[..n_params].to_vec(), grad_data: grad[n_params..].to_vec(), params_next }
}

fn lora(square: bool) -> LoraBonsaiBlock {
    LoraBonsaiBlock { rows: 8, cols: 128, seed: 77, rank: 2, block: 64, square }
}

fn sample(rng: &mut SplitMix64, n: usize) -> Vec<Fp> {
    (0..n).map(|_| Fp::new(rng.next_u64() % 1000)).collect()
}

#[test]
fn step_gradients_match_the_forward_mode_oracle() {
    let mut rng = SplitMix64::new(5);
    let eta = Fp::new(3).inverse();
    for i in 0..8 {
        let f = test_circuit(&format!("grad_{i}")).unwrap();
        let step = training_step(&f, 4, eta).unwrap();
        step.hg.validate().unwrap();
        let (w, x, t) = (sample(&mut rng, 4), sample(&mut rng, 2), sample(&mut rng, 3));
        assert_eq!(step.eval(&w, &x, &t).unwrap(), oracle(&f, 4, eta, &w, &x, &t), "circuit {i}");
    }
    for square in [false, true] {
        let block = lora(square);
        let f = block.hypergraph().unwrap();
        let p = block.n_params();
        let step = training_step(&f, p, eta).unwrap();
        let (w, x, t) = (sample(&mut rng, p), sample(&mut rng, block.d_in()), sample(&mut rng, block.d_out()));
        let got = step.eval(&w, &x, &t).unwrap();
        assert_eq!(got, oracle(&f, p, eta, &w, &x, &t), "lora square={square}");
        assert!(got.grad_params.iter().any(|g| *g != Fp::ZERO));
    }
}

/// The bench steps (too large for the full oracle, which runs one forward-mode pass per input):
/// `y`, `L` and `W'` directly, and the gradient against forward mode in random directions and on
/// sampled coordinates.
#[test]
fn bench_steps_match_forward_mode_on_samples() {
    let mut rng = SplitMix64::new(9);
    let eta = Fp::new(1 << 10).inverse();
    for block in [
        LoraBonsaiBlock { rows: 64, cols: 256, seed: 3, rank: 4, block: 256, square: true },
        LoraBonsaiBlock { rows: 256, cols: 1024, seed: 3, rank: 16, block: 1024, square: true },
    ] {
        let f = block.hypergraph().unwrap();
        let p = block.n_params();
        let step = training_step(&f, p, eta).unwrap();
        let (w, x, t) = (sample(&mut rng, p), sample(&mut rng, block.d_in()), sample(&mut rng, block.d_out()));
        let got = step.eval(&w, &x, &t).unwrap();
        let ins = [w.clone(), x.clone()].concat();
        let y = f.eval(&ins).unwrap();
        let dy: Vec<Fp> = y.iter().zip(&t).map(|(a, b)| *a - *b).collect();
        let half = Fp::new(2).inverse();
        assert_eq!(got.y, y);
        assert_eq!(got.loss, dy.iter().fold(Fp::ZERO, |acc, d| acc + half * *d * *d));
        let grad = [got.grad_params.clone(), got.grad_data.clone()].concat();
        assert!(got.grad_params.iter().any(|g| *g != Fp::ZERO));
        let params_next: Vec<Fp> = w.iter().zip(&got.grad_params).map(|(a, g)| *a - eta * *g).collect();
        assert_eq!(got.params_next, params_next);
        let along = |dx: &[Fp]| -> Fp {
            let (_, jdx) = jvp(&f, &ins, dx).unwrap();
            dy.iter().zip(&jdx).fold(Fp::ZERO, |acc, (a, b)| acc + *a * *b)
        };
        for _ in 0..3 {
            let dx: Vec<Fp> = (0..ins.len()).map(|_| rng.fp()).collect();
            assert_eq!(grad.iter().zip(&dx).fold(Fp::ZERO, |acc, (g, d)| acc + *g * *d), along(&dx), "{}", block.name());
        }
        for _ in 0..8 {
            let j = (rng.next_u64() % ins.len() as u64) as usize;
            let mut e = vec![Fp::ZERO; ins.len()];
            e[j] = Fp::ONE;
            assert_eq!(grad[j], along(&e), "{} coordinate {j}", block.name());
        }
    }
}

#[test]
fn lora_block_base_is_the_bonsai_forward() {
    let block = lora(false);
    let f = block.hypergraph().unwrap();
    let mut rng = SplitMix64::new(8);
    let x = sample(&mut rng, block.d_in());
    let zero_a = vec![Fp::ZERO; block.rank * block.d_in()];
    let b = sample(&mut rng, block.d_out() * block.rank);
    let y = f.eval(&[zero_a, b, x.clone()].concat()).unwrap();
    assert_eq!(y, block.base().forward_eval(&x, block.block).0);
}

fn proved(step: &TrainingStep, w: &[Fp], x: &[Fp], t: &[Fp]) -> (StepOutputs, dsig_hypergraph::AdjointProof) {
    prove_training_step(step, w, x, t, &mut Transcript::new(b"grad"), &mut XofRng::from_seed([1; 32])).unwrap()
}

#[test]
fn proved_step_rejects_tampered_gradients_and_updates() {
    let block = lora(true);
    let f = block.hypergraph().unwrap();
    let p = block.n_params();
    let eta = Fp::new(1 << 4).inverse();
    let step = training_step(&f, p, eta).unwrap();
    let mut rng = SplitMix64::new(13);
    let (w, x, t) = (sample(&mut rng, p), sample(&mut rng, block.d_in()), sample(&mut rng, block.d_out()));
    let (out, proof) = proved(&step, &w, &x, &t);
    assert_eq!(out, step.eval(&w, &x, &t).unwrap());
    let check = |o: &StepOutputs| verify_training_step(&step, o, &proof, &mut Transcript::new(b"grad"));
    check(&out).unwrap();

    let one = Fp::ONE;
    type Tamper = Box<dyn Fn(&mut StepOutputs)>;
    let tampers: Vec<(&str, Tamper)> = vec![
        ("grad_A +1", Box::new(move |o| o.grad_params[3] += one)),
        ("grad_B -1", Box::new(move |o| o.grad_params[p - 1] -= one)),
        ("grad_x +1", Box::new(move |o| o.grad_data[0] += one)),
        ("W' +1", Box::new(move |o| o.params_next[7] += one)),
        ("loss +1", Box::new(move |o| o.loss += one)),
        ("y -1", Box::new(move |o| o.y[2] -= one)),
        // A forged gradient entry with the update made consistent with it.
        ("grad +1 and W' consistent", Box::new(move |o| {
            o.grad_params[5] += one;
            o.params_next[5] -= eta;
        })),
    ];
    for (name, tamper) in &tampers {
        let mut bad = out.clone();
        tamper(&mut bad);
        assert!(check(&bad).is_err(), "{name} accepted");
    }
    assert_eq!(check(&StepOutputs { grad_data: vec![], ..out.clone() }), Err(AdjointError::Shape));

    // The proof is bound to its committed inputs: a step on a different target does not verify
    // under this proof.
    let mut t2 = t.clone();
    t2[0] += one;
    let other = step.eval(&w, &x, &t2).unwrap();
    assert!(check(&other).is_err());
}

/// `tests/kat/step_kat.txt`: Lean evaluations of `Dsig.Hypergraph.trainingStep`.
/// Dynamically compiled steps via `dsigc training-step` agree on every output.
#[test]
fn pinned_steps_agree_with_the_lean_evaluator() {
    const KAT: &str = include_str!("kat/step_kat.txt");
    let csv = |s: &str| -> Vec<Fp> {
        s.split(',').filter(|x| !x.is_empty()).map(|x| Fp::from_canonical(x.parse().unwrap()).unwrap()).collect()
    };
    let mut n = 0;
    for line in KAT.lines().filter_map(|l| l.strip_prefix("step ")) {
        let f: Vec<&str> = line.split(' ').collect();
        assert_eq!(f.len(), 5, "step line {line}");
        assert_ne!(f[4], "none", "Lean evaluator failed on {}", f[0]);
        let n_params = f[1].parse::<usize>().unwrap();
        let eta = Fp::from_canonical(f[2].parse().unwrap()).unwrap();
        let raw_src = f[0].strip_prefix("step_").unwrap();
        let source = raw_src.strip_suffix("_eta16").unwrap_or(raw_src);
        let src = test_circuit(source).or_else(|_| model_circuit(source)).unwrap();
        let step = training_step(&src, n_params, eta).unwrap();
        assert_eq!(step.hg.eval(&csv(f[3])).unwrap(), csv(f[4]), "{}", f[0]);
        n += 1;
    }
    assert!(n >= 12, "checked {n} step KAT lines");
}

/// Unseen parameter counts, unseen learning rates, and unseen LoRA blocks compile dynamically
/// via `dsigc training-step` and match the forward-mode oracle; invalid boundaries are refused.
#[test]
fn dynamic_steps_compile_unseen_configs_and_refuse_bad_boundaries() {
    let mut rng = SplitMix64::new(37);
    let f = test_circuit("grad_0").unwrap();
    let eta = Fp::new(3).inverse();
    for (n_params, lr) in [(4, eta), (3, eta), (4, eta + Fp::ONE)] {
        let step = training_step(&f, n_params, lr).unwrap();
        let (w, x, t) = (sample(&mut rng, n_params), sample(&mut rng, f.inputs().len() - n_params), sample(&mut rng, f.outputs().len()));
        assert_eq!(step.eval(&w, &x, &t).unwrap(), oracle(&f, n_params, lr, &w, &x, &t));
    }
    assert_eq!(training_step(&f, 9, eta).unwrap_err(), HgError::Boundary);
    let unseen_block = LoraBonsaiBlock { rows: 4, cols: 128, seed: 19, rank: 1, block: 64, square: false };
    let g = unseen_block.hypergraph().unwrap();
    let lr = Fp::new(7).inverse();
    let step = training_step(&g, unseen_block.n_params(), lr).unwrap();
    let (w, x, t) = (sample(&mut rng, unseen_block.n_params()), sample(&mut rng, unseen_block.d_in()), sample(&mut rng, unseen_block.d_out()));
    assert_eq!(step.eval(&w, &x, &t).unwrap(), oracle(&g, unseen_block.n_params(), lr, &w, &x, &t));
}

