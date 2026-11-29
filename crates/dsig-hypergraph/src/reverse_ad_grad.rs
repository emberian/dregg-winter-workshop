//! Reverse-mode gradients and one SGD step as a single proved hypergraph.
//!
//! [`crate::optic_adjoint`] proves `y = f(x)`; the cotangent its reverse pass carries is the
//! verifier's random functional, so it proves no gradient. This module builds the *training
//! step* of `f` as one open hypergraph and proves that:
//!
//! ```text
//!   (W, x, t) -> fwd_f -> (y, M) -> dL/dy = y - t -> rev_f(M, dL/dy) -> (g_W, g_x)
//!   outputs: y, L = 1/2 |y - t|^2, g_W, g_x, W' = W - eta g_W
//! ```
//!
//! `fwd_f` and `rev_f` are the two legs of the optic [`to_optic`]`(f)` (reverse-mode AD by the
//! optic functor, catgrad-style: the derivative is a hypergraph over the same operations, with
//! residuals `M` passed from the forward leg). The loss head and the update are linear or
//! bilinear operations spliced between and after them. [`prove_training_step`] proves the
//! composite with the reverse-adjoint sumcheck of [`prove_optic_adjoint`]: forward and backward
//! passes are layers of ONE proof, and only the inputs `(W, x, t)` are committed; no activation,
//! residual, cotangent or gradient wire is. [`verify_training_step`] accepts claimed public
//! outputs `(y, L, g_W, g_x, W')` only if they are exactly the step on the committed inputs.
//!
//! Arithmetic is exact in `F_p`: `eta` is a field element and nothing is rounded, so this is the
//! step of a fixed-point model with no truncation between operations. Only polynomial losses are
//! expressible (MSE here); softmax cross-entropy is not. The proof is not zero-knowledge (the
//! sumcheck messages are not masked).
//!
//! [`LoraBonsaiBlock`] names the model used in the tests and benchmark: a frozen `Ternary Bonsai`
//! `g128` ternary base `W_0` after the rotated Hadamard `R` (public, `MatVec`), plus a trainable
//! rank-`r` adapter: `z = W_0 R x + B (A R x)`, optionally `y = z (*) z`. The trainable
//! parameters are `(A, B)`. Its hypergraph is the Lean `Dsig.Hypergraph.loraNet` (`loraNet_eval`),
//! emitted for the pinned shapes and looked up by name.

use dsig_field::rng::XofRng;
use dsig_field::{Fp, Transcript};

use crate::open_hypergraph::loader::{LoadError, model_circuit};
use crate::open_hypergraph::{Builder, HgError, OpenHypergraph, Sort, WireId};
use crate::optic_adjoint::{AdjointError, AdjointProof, prove_optic_adjoint, to_optic, verify_optic_adjoint};
use crate::ternary_bonsai::TernaryGroupMatrix;

/// Copy `g` into `b` with its input leg identified with `ins`; returns the images of its outputs.
pub fn splice(b: &mut Builder, g: &OpenHypergraph, ins: &[WireId]) -> Result<Vec<WireId>, HgError> {
    if ins.len() != g.inputs.len() {
        return Err(HgError::InputLen);
    }
    let layers = g.stratify_parallel_layers()?;
    let mut map: Vec<Option<WireId>> = vec![None; g.num_wires()];
    for (w, i) in g.inputs.iter().zip(ins) {
        map[*w as usize] = Some(*i);
    }
    for l in 0..layers.depth() {
        for &e in layers.layer(l) {
            let e = e as usize;
            let srcs: Vec<WireId> =
                g.sources(e).iter().map(|w| map[*w as usize].ok_or(HgError::NotFunctional { wire: *w as usize })).collect::<Result<_, _>>()?;
            let outs = b.edge(g.ops[e], g.payload(e), &srcs);
            for (w, o) in g.targets(e).iter().zip(outs) {
                map[*w as usize] = Some(o);
            }
        }
    }
    g.outputs.iter().map(|w| map[*w as usize].ok_or(HgError::NotFunctional { wire: *w as usize })).collect()
}

/// Balanced sum (depth `ceil(log2 n)`), or a zero constant for `n = 0`.
fn sum_tree(b: &mut Builder, mut v: Vec<WireId>) -> WireId {
    if v.is_empty() {
        return b.constant(Fp::ZERO);
    }
    while v.len() > 1 {
        v = v.chunks(2).map(|c| if c.len() == 2 { b.add(c[0], c[1]) } else { c[0] }).collect();
    }
    v[0]
}

/// The training-step hypergraph of `f` (see the module docs).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TrainingStep {
    /// Inputs `W (n_params) ++ x (n_data) ++ t (n_out)`; outputs
    /// `y (n_out) ++ [L] ++ g_W (n_params) ++ g_x (n_data) ++ W' (n_params)`.
    pub hg: OpenHypergraph,
    pub n_params: usize,
    pub n_data: usize,
    pub n_out: usize,
    pub eta: Fp,
}

/// The public outputs of a step.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StepOutputs {
    pub y: Vec<Fp>,
    pub loss: Fp,
    pub grad_params: Vec<Fp>,
    pub grad_data: Vec<Fp>,
    pub params_next: Vec<Fp>,
}

impl StepOutputs {
    pub fn to_flat(&self) -> Vec<Fp> {
        [&self.y[..], &[self.loss], &self.grad_params, &self.grad_data, &self.params_next].concat()
    }
}

/// Build the step for `f: W (n_params) ++ x -> y`, MSE loss and learning rate `eta`.
pub fn training_step(f: &OpenHypergraph, n_params: usize, eta: Fp) -> Result<TrainingStep, HgError> {
    if n_params > f.inputs.len() || f.input_sorts().iter().chain(&f.output_sorts()).any(|s| *s != Sort::Field) {
        return Err(HgError::Boundary);
    }
    let n_data = f.inputs.len() - n_params;
    let n_out = f.outputs.len();
    let optic = to_optic(f)?;
    let neg = |c: Fp| Fp::ZERO - c;

    let mut b = Builder::new();
    let ins: Vec<WireId> = (0..f.inputs.len()).map(|_| b.input(Sort::Field)).collect();
    let target: Vec<WireId> = (0..n_out).map(|_| b.input(Sort::Field)).collect();
    let fwd = splice(&mut b, &optic.fwd, &ins)?;
    let (y, residuals) = fwd.split_at(n_out);
    // dL/dy = y - t; L = 1/2 sum (y - t)^2.
    let dy: Vec<WireId> = y
        .iter()
        .zip(&target)
        .map(|(&yi, &ti)| {
            let nt = b.scale(neg(Fp::ONE), ti);
            b.add(yi, nt)
        })
        .collect();
    let half = Fp::new(2).inverse();
    let sq: Vec<WireId> = dy
        .iter()
        .map(|&d| {
            let s = b.mul(d, d);
            b.scale(half, s)
        })
        .collect();
    let loss = sum_tree(&mut b, sq);
    let grads = splice(&mut b, &optic.rev, &[residuals, &dy].concat())?;
    let (gp, gx) = grads.split_at(n_params);
    let next: Vec<WireId> = ins[..n_params]
        .iter()
        .zip(gp)
        .map(|(&w, &g)| {
            let step = b.scale(neg(eta), g);
            b.add(w, step)
        })
        .collect();
    for w in y.iter().chain([&loss]).chain(gp).chain(gx).chain(&next) {
        b.output(*w);
    }
    Ok(TrainingStep { hg: b.finish(), n_params, n_data, n_out, eta })
}

impl TrainingStep {
    /// Split a flat output vector into its parts.
    pub fn split(&self, flat: &[Fp]) -> Option<StepOutputs> {
        let (p, d, o) = (self.n_params, self.n_data, self.n_out);
        if flat.len() != o + 1 + 2 * p + d {
            return None;
        }
        Some(StepOutputs {
            y: flat[..o].to_vec(),
            loss: flat[o],
            grad_params: flat[o + 1..o + 1 + p].to_vec(),
            grad_data: flat[o + 1 + p..o + 1 + p + d].to_vec(),
            params_next: flat[o + 1 + p + d..].to_vec(),
        })
    }

    fn inputs(&self, params: &[Fp], data: &[Fp], target: &[Fp]) -> Result<Vec<Fp>, AdjointError> {
        if params.len() != self.n_params || data.len() != self.n_data || target.len() != self.n_out {
            return Err(AdjointError::Shape);
        }
        Ok([params, data, target].concat())
    }

    /// Evaluate the step natively (no proof).
    pub fn eval(&self, params: &[Fp], data: &[Fp], target: &[Fp]) -> Result<StepOutputs, AdjointError> {
        let out = self.hg.eval(&self.inputs(params, data, target)?)?;
        self.split(&out).ok_or(AdjointError::Shape)
    }

    /// Committed input cells against every wire of the step.
    pub fn committed_cells(&self) -> (usize, usize) {
        (self.hg.inputs.len(), self.hg.num_wires())
    }
}

/// Prove the step on committed `(params, data, target)`.
pub fn prove_training_step(
    step: &TrainingStep,
    params: &[Fp],
    data: &[Fp],
    target: &[Fp],
    t: &mut Transcript,
    rng: &mut XofRng,
) -> Result<(StepOutputs, AdjointProof), AdjointError> {
    let (out, proof) = prove_optic_adjoint(&step.hg, &step.inputs(params, data, target)?, t, rng)?;
    Ok((step.split(&out).ok_or(AdjointError::Shape)?, proof))
}

/// Accept iff `outputs` is exactly the step on the inputs committed in `proof`.
pub fn verify_training_step(step: &TrainingStep, outputs: &StepOutputs, proof: &AdjointProof, t: &mut Transcript) -> Result<(), AdjointError> {
    if outputs.y.len() != step.n_out
        || outputs.grad_params.len() != step.n_params
        || outputs.grad_data.len() != step.n_data
        || outputs.params_next.len() != step.n_params
    {
        return Err(AdjointError::Shape);
    }
    verify_optic_adjoint(&step.hg, &outputs.to_flat(), proof, t)
}

/// A rank-`rank` adapter on the frozen layer `TernaryGroupMatrix::sample_bonsai_layer(rows, cols,
/// seed)`, with Hadamard block `block` (a power of four dividing `cols`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LoraBonsaiBlock {
    pub rows: usize,
    pub cols: usize,
    pub seed: u64,
    pub rank: usize,
    pub block: usize,
    /// `y = z (*) z` after the linear part.
    pub square: bool,
}

impl LoraBonsaiBlock {
    /// The frozen base layer (data: the hypergraph carries it densely as its `MatVec` payload).
    pub fn base(&self) -> TernaryGroupMatrix {
        TernaryGroupMatrix::sample_bonsai_layer(self.rows, self.cols, self.seed)
    }

    pub fn d_in(&self) -> usize {
        self.cols
    }

    pub fn d_out(&self) -> usize {
        self.rows
    }

    /// Trainable parameters: `A (rank x d_in)` then `B (d_out x rank)`, row-major.
    pub fn n_params(&self) -> usize {
        self.rank * (self.d_in() + self.d_out())
    }

    /// The name of its circuit in the model bundle.
    pub fn name(&self) -> String {
        let (r, c, s, k, b) = (self.rows, self.cols, self.seed, self.rank, self.block);
        format!("lora_{r}x{c}_s{s}_r{k}_b{b}{}", if self.square { "_sq" } else { "" })
    }

    /// `f: A ++ B ++ x -> y`, the pinned Lean `loraNet` of this shape.
    pub fn hypergraph(&self) -> Result<OpenHypergraph, LoadError> {
        model_circuit(&self.name())
    }
}
