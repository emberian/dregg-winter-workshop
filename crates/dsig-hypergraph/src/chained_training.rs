//! `K` SGD steps proved as a chain of hiding commitments `C(W_0) -> C(W_1) -> ... -> C(W_K)`.
//!
//! **Statement.** For public examples `(x_t, target_t)`, public losses `L_t` and a public
//! learning rate `eta`, the committed parameters satisfy `W_{t+1} = W_t - eta dL/dW(W_t; x_t,
//! target_t)` and `L_t = 1/2 |f(W_t, x_t) - target_t|^2` for every `t < K`. Each `W_t` is
//! committed exactly once ([`hiding_table`] in zero-knowledge WHIR); `W_0` and `W_K` are revealed
//! only if the caller asks ([`Reveal`]).
//!
//! **Link mechanism.** Step `t` proves the hypergraph
//! `link(W_t, W_{t+1}, x_t, target_t) = (L, W_t - eta g_t - W_{t+1})`, built from
//! [`training_step`], with public outputs `(L_t, 0, ..., 0)`, by the masked reverse-adjoint
//! sumcheck [`prove_zk_from_trace`]; `W_t` and `W_{t+1}` are hidden inputs read from the
//! commitments `C_t` and `C_{t+1}`. The update is thus checked inside the circuit, and the zero
//! outputs are the shared-random-point check: the proof starts from
//! `<eq(r, .), W_t - eta g_t - W_{t+1}> = 0` at a Fiat–Shamir point `r` drawn after every
//! commitment is absorbed, with `g_t(r)` computed in-circuit rather than committed. If some
//! coordinate of the difference is non-zero, that sum is a non-zero multilinear polynomial in `r`
//! and vanishes with probability `<= log2(n_params + 1) / |E|` (Schwartz–Zippel, `|E| = p^5`);
//! every sumcheck after it adds `<= degree / |E|` per round. The step-`t + 1` proof takes
//! `C_{t+1}` itself as its first hidden table: there is one commitment per `W_t`, and all
//! claims on it from both adjacent steps are checked by ONE WHIR opening, so both steps read the
//! same vector (WHIR binding). The linearly homomorphic alternative was rejected: WHIR roots
//! are Merkle digests, not homomorphic, and the `Row-SIS` image `A M^T` is linear in `M` but
//! deterministic (not hiding) and its openings are norm-bounded on the digit decomposition of
//! `M`, which `W - eta g` with arbitrary `F_p` entries does not respect.
//!
//! **What is hidden.** Public: the examples, the losses, `eta`, `K`, all shapes, and the
//! hypergraph. Hidden (honest-verifier, statistical): `W_1, ..., W_{K-1}` (and `W_0`, `W_K`
//! unless revealed), every gradient, activation and residual. The argument per step:
//! * every sumcheck is Libra-masked ([`dsig_field::libra::prove_product_masked`]): with masks
//!   of degree `>= ` the message degree, each round message is uniform given its claim, and
//!   the revealed `g_i(r_i)` are uniform; the transcript depends on the witness only through the
//!   claim and the final product value (`tests/chained_training.rs` checks this exactly: two
//!   witnesses with the same sum get identical transcripts under the mask bijection);
//! * those final values are hidden by dummies: each bilinear layer appends `(xi^k, s_k, 1)` and
//!   `(0, a_k, b_k)`, `k < 5`, with `s, a, b` uniform committed cells. `H' = H + sum xi^k s_k`
//!   is uniform (`xi^k` is an `F_p`-basis of `E`), and `A'(rho)`, `B'(rho)` are uniform whenever
//!   the five `eq(rho, j)` on the dummy indices span `E` over `F_p` (probability `1 - O(1/p)`
//!   over `rho`), block-triangularly in `(s, a, b)`;
//! * every hidden table is `T || 0 || R` with `R` uniform, and its stacked sumcheck ends at a
//!   point with uniform top coordinate `rz`, so each opened value `(1 - rz) T(rho) + rz R(rho)`
//!   is uniform as long as the opened points of `R` are `F_p`-independent (two claims per `W_t`);
//! * each commitment is opened once, by the WHIR HVZK opening of [`dsig_whir::zk`].
//!
//! **What is not covered.** The HVZK is for an honest verifier; the WHIR mask analysis assumes
//! one opening per commitment (honoured here), and the composition above is argued, not
//! machine-checked. The losses are revealed by design, so each `L_t` leaks what it determines
//! about `W_t`. Fiat–Shamir makes the challenges hash outputs; the simulation is in the random
//! oracle model.

use dsig_field::poly::mle_eval_base;
use dsig_field::rng::XofRng;
use dsig_field::{Ext5, Fp, Transcript};
use dsig_whir::{Commitment, ProverState, WhirError, WhirParams, WhirProof, commit, open, verify};

use crate::open_hypergraph::{Builder, HgError, OpenHypergraph, Sort, WireId};
use crate::optic_adjoint::{
    AdjointError, ZkAdjointProof, ZkClaims, ZkLayout, ZkShape, hiding_params, hiding_table, hiding_vars, prove_zk_from_trace,
    verify_optic_adjoint_zk, zk_aux_table, zk_shape,
};
use crate::reverse_ad_grad::{TrainingStep, splice, training_step};

/// The step relation of a chain: [`TrainingStep`] plus the link hypergraph
/// `W ++ W_next ++ x ++ target -> [L] ++ (W - eta g - W_next)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ChainStep {
    pub step: TrainingStep,
    pub link: OpenHypergraph,
    pub layout: ZkLayout,
    pub shape: ZkShape,
}

impl ChainStep {
    pub fn n_params(&self) -> usize {
        self.step.n_params
    }

    fn whir_params(&self) -> WhirParams {
        hiding_params(self.step.n_params)
    }

    fn aux_params(&self) -> WhirParams {
        hiding_params(self.shape.aux_len())
    }
}

/// The chain step for `f: W (n_params) ++ x -> y`, MSE loss, learning rate `eta`.
pub fn chain_step(f: &OpenHypergraph, n_params: usize, eta: Fp) -> Result<ChainStep, AdjointError> {
    let step = training_step(f, n_params, eta)?;
    let (p, d, o) = (step.n_params, step.n_data, step.n_out);
    let mut b = Builder::new();
    let w: Vec<WireId> = (0..p).map(|_| b.input(Sort::Field)).collect();
    let w_next: Vec<WireId> = (0..p).map(|_| b.input(Sort::Field)).collect();
    let xt: Vec<WireId> = (0..d + o).map(|_| b.input(Sort::Field)).collect();
    let outs = splice(&mut b, &step.hg, &[&w[..], &xt].concat())?;
    let loss = outs[o];
    let updated = &outs[o + 1 + p + d..];
    if updated.len() != p {
        return Err(HgError::Boundary.into());
    }
    b.output(loss);
    for (u, n) in updated.iter().zip(&w_next) {
        let neg = b.scale(Fp::ZERO - Fp::ONE, *n);
        let diff = b.add(*u, neg);
        b.output(diff);
    }
    let link = b.finish();
    let layout = ZkLayout { segments: vec![(p, true), (p, true), (d + o, false)] };
    let shape = zk_shape(&link, &layout)?;
    Ok(ChainStep { step, link, layout, shape })
}

/// Which endpoints of the chain are revealed in the clear.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Reveal {
    pub initial: bool,
    pub last: bool,
}

/// One public example.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Example {
    pub x: Vec<Fp>,
    pub target: Vec<Fp>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ChainProof {
    /// `C(W_0), ..., C(W_K)`.
    pub commitments: Vec<Commitment>,
    /// One masks-and-dummies table per step.
    pub aux_commitments: Vec<Commitment>,
    pub losses: Vec<Fp>,
    pub steps: Vec<ZkAdjointProof>,
    pub initial: Option<Vec<Fp>>,
    pub last: Option<Vec<Fp>>,
    /// One opening per `C(W_t)`, with every claim on it.
    pub openings: Vec<WhirProof>,
    pub aux_openings: Vec<WhirProof>,
}

impl ChainProof {
    pub fn size_bytes(&self) -> usize {
        let roots: usize = self.commitments.iter().chain(&self.aux_commitments).map(|c| c.to_bytes().len()).sum();
        let whir: usize = self.openings.iter().chain(&self.aux_openings).map(|w| w.to_bytes().len()).sum();
        let revealed = 8 * (self.initial.as_ref().map_or(0, Vec::len) + self.last.as_ref().map_or(0, Vec::len));
        roots + whir + revealed + 8 * self.losses.len() + self.steps.iter().map(ZkAdjointProof::size_bytes).sum::<usize>()
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ChainError {
    Shape,
    Step { step: usize, err: AdjointError },
    Opening { table: usize, err: WhirError },
    AuxOpening { step: usize, err: WhirError },
}

fn bind_chain(cs: &ChainStep, data: &[Example], commitments: &[Commitment], aux: &[Commitment], t: &mut Transcript) {
    t.absorb(b"chain/link", &cs.link.canonical_bytes());
    t.absorb(b"chain/steps", &(data.len() as u64).to_le_bytes());
    for c in commitments {
        t.absorb(b"chain/commitment", &c.to_bytes());
    }
    for c in aux {
        t.absorb(b"chain/aux", &c.to_bytes());
    }
}

/// The claim that the low half of a hiding table is `w` (zero-padded), at a fresh point.
fn reveal_claim(label: &'static [u8], w: &[Fp], n: usize, t: &mut Transcript) -> (Vec<Ext5>, Ext5) {
    t.absorb_fp(label, w);
    let q = t.challenge_exts(n - 1);
    let mut padded = w.to_vec();
    padded.resize(1 << (n - 1), Fp::ZERO);
    let v = mle_eval_base(&padded, &q);
    let mut point = q;
    point.push(Ext5::ZERO);
    (point, v)
}

/// All claims on `C(W_t)`: from step `t - 1` (its second table), from step `t` (its first).
fn param_claims(claims: &[ZkClaims], t: usize) -> Vec<(Vec<Ext5>, Ext5)> {
    let mut out = Vec::new();
    if t > 0 {
        out.extend(claims[t - 1].tables[1].iter().cloned());
    }
    if t < claims.len() {
        out.extend(claims[t].tables[0].iter().cloned());
    }
    out
}

/// Prove the chain from `W_0` on `data`. Returns `W_0, ..., W_K` (the prover's) and the proof.
pub fn prove_chain(
    cs: &ChainStep,
    w0: &[Fp],
    data: &[Example],
    reveal: Reveal,
    t: &mut Transcript,
    rng: &mut XofRng,
) -> Result<(Vec<Vec<Fp>>, ChainProof), ChainError> {
    let mut params = vec![w0.to_vec()];
    for (i, ex) in data.iter().enumerate() {
        let out = cs.step.eval(&params[i], &ex.x, &ex.target).map_err(|err| ChainError::Step { step: i, err })?;
        params.push(out.params_next);
    }
    let proof = prove_claimed_chain(cs, &params, data, reveal, t, rng)?;
    Ok((params, proof))
}

/// Prove that an arbitrary claimed sequence `params = W_0, ..., W_K` is a chain: each step proof
/// claims the public outputs `(L_t, 0, ..., 0)` from the trace of `link(W_t, W_{t+1}, ...)`.
/// For a sequence that is not an SGD chain the result does not verify; [`prove_chain`] is this
/// on the honest sequence.
pub fn prove_claimed_chain(
    cs: &ChainStep,
    params: &[Vec<Fp>],
    data: &[Example],
    reveal: Reveal,
    t: &mut Transcript,
    rng: &mut XofRng,
) -> Result<ChainProof, ChainError> {
    let p = cs.n_params();
    if params.len() != data.len() + 1 || data.is_empty() || params.iter().any(|w| w.len() != p) {
        return Err(ChainError::Shape);
    }
    let (wp, ap) = (cs.whir_params(), cs.aux_params());
    let tables: Vec<Vec<Fp>> = params.iter().map(|w| hiding_table(w, rng)).collect();
    let (commitments, mut states): (Vec<Commitment>, Vec<Option<ProverState>>) =
        tables.iter().map(|tab| commit(&wp, tab, rng)).map(|(c, s)| (c, Some(s))).unzip();
    let aux_tables: Vec<Vec<Fp>> = data.iter().map(|_| zk_aux_table(&cs.shape, rng)).collect();
    let (aux_commitments, aux_states): (Vec<Commitment>, Vec<ProverState>) = aux_tables.iter().map(|tab| commit(&ap, tab, rng)).unzip();
    bind_chain(cs, data, &commitments, &aux_commitments, t);

    let layers = cs.link.stratify_parallel_layers().map_err(|e| ChainError::Step { step: 0, err: e.into() })?;
    let mut losses = Vec::with_capacity(data.len());
    let mut steps = Vec::with_capacity(data.len());
    let mut claims = Vec::with_capacity(data.len());
    for (i, ex) in data.iter().enumerate() {
        let err = |err| ChainError::Step { step: i, err };
        let inputs = [&params[i][..], &params[i + 1], &ex.x, &ex.target].concat();
        let wires = cs.link.eval_wires_with(&layers, &inputs).map_err(|e| err(e.into()))?;
        let loss = wires[cs.link.outputs[0] as usize];
        let mut outputs = vec![Fp::ZERO; cs.link.outputs.len()];
        outputs[0] = loss;
        let tabs = [&tables[i][..], &tables[i + 1], &aux_tables[i]];
        let comms = [commitments[i], commitments[i + 1], aux_commitments[i]];
        let (proof, c) = prove_zk_from_trace(&cs.link, &cs.layout, &cs.shape, &wires, &outputs, &tabs, &comms, t).map_err(err)?;
        losses.push(loss);
        steps.push(proof);
        claims.push(c);
    }

    let n = hiding_vars(p);
    let initial = reveal.initial.then(|| params[0].clone());
    let last = reveal.last.then(|| params[data.len()].clone());
    let mut extra: Vec<Vec<(Vec<Ext5>, Ext5)>> = vec![Vec::new(); params.len()];
    if let Some(w) = &initial {
        extra[0].push(reveal_claim(b"chain/initial", w, n, t));
    }
    if let Some(w) = &last {
        extra[data.len()].push(reveal_claim(b"chain/last", w, n, t));
    }
    let mut openings = Vec::with_capacity(params.len());
    for (j, ex) in extra.into_iter().enumerate() {
        let mut cl = param_claims(&claims, j);
        cl.extend(ex);
        let state = states[j].take().ok_or(ChainError::Shape)?;
        openings.push(open(&wp, state, &cl, t).map_err(|err| ChainError::Opening { table: j, err })?);
    }
    let mut aux_openings = Vec::with_capacity(data.len());
    for (i, state) in aux_states.into_iter().enumerate() {
        aux_openings.push(open(&ap, state, &claims[i].tables[2], t).map_err(|err| ChainError::AuxOpening { step: i, err })?);
    }
    Ok(ChainProof { commitments, aux_commitments, losses, steps, initial, last, openings, aux_openings })
}

/// Accept iff `proof` is a chain of `data.len()` SGD steps on `data` with its public losses.
/// With [`Reveal`] endpoints present, also iff the first / last commitment holds them.
pub fn verify_chain(cs: &ChainStep, data: &[Example], proof: &ChainProof, t: &mut Transcript) -> Result<(), ChainError> {
    let (k, p) = (data.len(), cs.n_params());
    if k == 0
        || proof.commitments.len() != k + 1
        || proof.aux_commitments.len() != k
        || proof.losses.len() != k
        || proof.steps.len() != k
        || proof.openings.len() != k + 1
        || proof.aux_openings.len() != k
        || proof.initial.as_ref().is_some_and(|w| w.len() != p)
        || proof.last.as_ref().is_some_and(|w| w.len() != p)
        || data.iter().any(|ex| ex.x.len() != cs.step.n_data || ex.target.len() != cs.step.n_out)
    {
        return Err(ChainError::Shape);
    }
    let (wp, ap) = (cs.whir_params(), cs.aux_params());
    bind_chain(cs, data, &proof.commitments, &proof.aux_commitments, t);
    let mut claims = Vec::with_capacity(k);
    for (i, ex) in data.iter().enumerate() {
        let mut outputs = vec![Fp::ZERO; cs.link.outputs.len()];
        outputs[0] = proof.losses[i];
        let public = [&ex.x[..], &ex.target].concat();
        let comms = [proof.commitments[i], proof.commitments[i + 1], proof.aux_commitments[i]];
        let c = verify_optic_adjoint_zk(&cs.link, &cs.layout, &cs.shape, &public, &outputs, &comms, &proof.steps[i], t)
            .map_err(|err| ChainError::Step { step: i, err })?;
        claims.push(c);
    }
    let n = hiding_vars(p);
    let mut extra: Vec<Vec<(Vec<Ext5>, Ext5)>> = vec![Vec::new(); k + 1];
    if let Some(w) = &proof.initial {
        extra[0].push(reveal_claim(b"chain/initial", w, n, t));
    }
    if let Some(w) = &proof.last {
        extra[k].push(reveal_claim(b"chain/last", w, n, t));
    }
    for (j, ex) in extra.into_iter().enumerate() {
        let mut cl = param_claims(&claims, j);
        cl.extend(ex);
        verify(&wp, &proof.commitments[j], &cl, &proof.openings[j], t).map_err(|err| ChainError::Opening { table: j, err })?;
    }
    for (i, c) in claims.iter().enumerate() {
        verify(&ap, &proof.aux_commitments[i], &c.tables[2], &proof.aux_openings[i], t).map_err(|err| ChainError::AuxOpening { step: i, err })?;
    }
    Ok(())
}
