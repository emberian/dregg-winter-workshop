//! The training-step hypergraph computes exact reverse-mode gradients (checked against the
//! independent forward-mode oracle) and its proof rejects any tampered gradient or update.

mod common;

use common::random_circuit;
use dsig_field::rng::{SplitMix64, XofRng};
use dsig_field::{Fp, Transcript};
use dsig_hypergraph::optic_adjoint::jvp;
use dsig_hypergraph::reverse_ad_grad::{LoraBonsaiBlock, StepOutputs, TrainingStep, prove_training_step, training_step, verify_training_step};
use dsig_hypergraph::{AdjointError, OpenHypergraph, TernaryGroupMatrix};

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
    LoraBonsaiBlock { base: TernaryGroupMatrix::sample_bonsai_layer(8, 128, 77), rank: 2, block: 64, square }
}

fn sample(rng: &mut SplitMix64, n: usize) -> Vec<Fp> {
    (0..n).map(|_| Fp::new(rng.next_u64() % 1000)).collect()
}

#[test]
fn step_gradients_match_the_forward_mode_oracle() {
    let mut rng = SplitMix64::new(5);
    let eta = Fp::new(3).inverse();
    for i in 0..8 {
        let f = random_circuit(&mut rng, 6, 25 + 4 * i, 3);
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

#[test]
fn lora_block_base_is_the_bonsai_forward() {
    let block = lora(false);
    let f = block.hypergraph().unwrap();
    let mut rng = SplitMix64::new(8);
    let x = sample(&mut rng, block.d_in());
    let zero_a = vec![Fp::ZERO; block.rank * block.d_in()];
    let b = sample(&mut rng, block.d_out() * block.rank);
    let y = f.eval(&[zero_a, b, x.clone()].concat()).unwrap();
    assert_eq!(y, block.base.forward_eval(&x, block.block).0);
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
