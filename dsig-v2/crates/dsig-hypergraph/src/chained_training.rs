//! `K` SGD steps proved as a chain of hiding commitments `C(W_0) -> C(W_1) -> ... -> C(W_K)`.
//!
//! **Statement.** For public examples `(x_t, target_t)`, public losses `L_t` and a public
//! learning rate `eta`, the committed parameters satisfy `W_{t+1} = W_t - eta dL/dW(W_t; x_t,
//! target_t)` and `L_t = 1/2 |f(W_t, x_t) - target_t|^2` for every `t < K`. Each `W_t` is
//! committed exactly once ([`hiding_table`] in zero-knowledge WHIR); `W_0` and `W_K` are revealed
//! only if the caller asks ([`Reveal`]).
//!
//! **Link mechanism.** Step `t` proves the hypergraph
//! `link(W_t, W_{t+1}, x_t, target_t) = (L, W_t - eta g_t - W_{t+1})`, the Lean `chainLink` of the
//! pinned [`training_step`] (`chainLink_trainingStep` proves its outputs), looked up by pin, with public outputs `(L_t, 0, ..., 0)`, by the masked reverse-adjoint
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

use crate::open_hypergraph::loader::link_of;
use crate::open_hypergraph::{HgError, OpenHypergraph};
use crate::optic_adjoint::{
    AdjointError, ZkAdjointProof, ZkClaims, ZkLayout, ZkShape, hiding_params, hiding_table, hiding_vars, prove_zk_from_trace,
    verify_optic_adjoint_zk, zk_aux_table, zk_shape,
};
use crate::reverse_ad_grad::{TrainingStep, training_step};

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

/// Dynamically compile the chain step (`trainingStep` + `chainLink`) for ANY hypergraph
/// `f: W (n_params) ++ x -> y`, MSE loss, and learning rate `eta` via `dsigc`.
pub fn chain_step(f: &OpenHypergraph, n_params: usize, eta: Fp) -> Result<ChainStep, AdjointError> {
    let step = training_step(f, n_params, eta)?;
    let link = link_of(f, n_params, eta).map_err(|_| HgError::Boundary)?;
    let (p, d, o) = (step.n_params, step.n_data, step.n_out);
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
    /// A [`SegmentCarry`] whose lineage is not well formed (see [`SegmentCarry::check_lineage`]).
    Lineage,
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
        let loss = wires[cs.link.outputs()[0] as usize];
        let mut outputs = vec![Fp::ZERO; cs.link.outputs().len()];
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
        let mut outputs = vec![Fp::ZERO; cs.link.outputs().len()];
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

// ---------------------------------------------------------------------------------------------
// Segments: a chain continued across proofs with its boundary weights hidden
// ---------------------------------------------------------------------------------------------
//
// A [`ChainProof`] opens `C(W_0)` and `C(W_K)` itself, so a later proof can start from `W_K` only
// if it was revealed. A *segment* instead ends with a second commitment `C'` of the same hiding
// table as `C(W_K)`, proved equal to it at one Fiat–Shamir point `z` drawn after both are
// absorbed: `C(W_K)` is opened inside the segment at its step claims and at `(z, v)`, and `C'` is
// handed on unopened with the one pending claim `(z, v)`. The next segment takes `C'` as its
// `C(W_0)` and opens it once, at the pending claim and at its own step claims.
//
// Soundness. Each segment is verified in full: every step claim is opened against a commitment
// of that segment, so its losses and its `C(W_K)` do not depend on anything deferred. The
// pending claim is checked by whoever opens `C'` (the next segment or [`verify_carried_reveal`]):
// the tables of `C(W_K)` and `C'` are both fixed before `z`, so if they differ they agree at `z`
// with probability at most `n / |E|` (`n` variables, multilinear). A carried commitment whose
// pending claim is false can never be opened; nothing that was accepted is affected.
//
// Hiding. Both commitments hold one table `T || 0 || R`. It is opened at the two step-claim
// groups of the existing chain argument plus the one point `z`, whose top coordinate is uniform,
// so `v = (1 - z_top) T(z') + z_top R(z')` is masked by `R` like every other opened value, and
// each of the two WHIR commitments is still opened exactly once (each has its own WHIR mask).
// The status of this argument is that of the module's: argued, honest-verifier, not mechanized.

/// The evaluation claims a commitment still has to be opened at.
pub type PendingClaims = Vec<(Vec<Ext5>, Ext5)>;

/// The public half of weights carried between segments: their commitment and the claims its one
/// opening must include.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CarriedCommitment {
    pub commitment: Commitment,
    pub pending: PendingClaims,
}

impl CarriedCommitment {
    /// Canonical bytes: the commitment, then every pending point and value.
    pub fn canonical_bytes(&self) -> Vec<u8> {
        let mut out = self.commitment.to_bytes();
        out.extend_from_slice(&(self.pending.len() as u64).to_le_bytes());
        for (point, value) in &self.pending {
            out.extend_from_slice(&(point.len() as u64).to_le_bytes());
            for e in point.iter().chain(core::iter::once(value)) {
                for c in &e.0 {
                    out.extend_from_slice(&c.to_bytes());
                }
            }
        }
        out
    }
}

/// Settled training: the number of segments whose carried end weights have been opened, so that
/// every claim about them (the pending link claim included) has been checked.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
pub struct DischargedEpisodeCount(pub u64);

/// The one segment whose steps are verified but whose carried end commitment has not been
/// opened yet: until the next segment or a reveal opens it, the carry may commit to weights the
/// chain never reached.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PendingCarry {
    pub segment_index: u64,
}

/// The parent digest of a genesis carry.
pub const GENESIS_PARENT: [u8; 32] = [0; 32];

/// A carried commitment with its place in the chain: how many segments produced it and the
/// digest of the carry it was continued from. Both are absorbed into every segment that starts
/// from it, so a segment proof is bound to one parent at one index.
///
/// The lineage is self-certifying in the sense of `GLM T2-4`: a carry that drops its pending
/// claim to pass as a genesis commitment must also claim segment `0`, so it carries no
/// discharged episodes. Two carries with the same `(segment_index, parent_digest)` are a fork
/// of one state (`T2-5`), which whoever tracks the chain can see and refuse.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SegmentCarry {
    pub carried: CarriedCommitment,
    /// Segments proved since genesis; `0` is the genesis commitment.
    pub segment_index: u64,
    /// [`SegmentCarry::digest`] of the carry this one was continued from; [`GENESIS_PARENT`]
    /// for genesis.
    pub parent_digest: [u8; 32],
}

impl SegmentCarry {
    fn genesis(commitment: Commitment) -> Self {
        Self { carried: CarriedCommitment { commitment, pending: Vec::new() }, segment_index: 0, parent_digest: GENESIS_PARENT }
    }

    /// Well formed iff a genesis carry (index `0`) has no pending claim and the genesis parent,
    /// and every later carry has exactly its one link claim and a real parent.
    pub fn check_lineage(&self) -> Result<(), ChainError> {
        let ok = if self.segment_index == 0 {
            self.carried.pending.is_empty() && self.parent_digest == GENESIS_PARENT
        } else {
            self.carried.pending.len() == 1 && self.parent_digest != GENESIS_PARENT
        };
        if ok { Ok(()) } else { Err(ChainError::Lineage) }
    }

    /// Canonical bytes: the carried commitment, the segment index and the parent digest.
    pub fn canonical_bytes(&self) -> Vec<u8> {
        let mut out = self.carried.canonical_bytes();
        out.extend_from_slice(&self.segment_index.to_le_bytes());
        out.extend_from_slice(&self.parent_digest);
        out
    }

    pub fn digest(&self) -> [u8; 32] {
        let mut t = Transcript::new(b"chain/segment-carry/v1");
        t.absorb(b"carry", &self.canonical_bytes());
        t.challenge_bytes32()
    }

    /// The segments whose carries have been opened: all but the last one.
    pub fn discharged_episodes(&self) -> DischargedEpisodeCount {
        DischargedEpisodeCount(self.segment_index.saturating_sub(1))
    }

    /// The last segment, while its carry is unopened; `None` for genesis.
    pub fn pending_carry(&self) -> Option<PendingCarry> {
        (self.segment_index > 0).then_some(PendingCarry { segment_index: self.segment_index })
    }

    /// The carry a segment from `self` hands on: one segment further, with `self` as parent.
    fn successor(&self, carry: Commitment, link: (Vec<Ext5>, Ext5)) -> Result<Self, ChainError> {
        Ok(Self {
            carried: CarriedCommitment { commitment: carry, pending: vec![link] },
            segment_index: self.segment_index.checked_add(1).ok_or(ChainError::Lineage)?,
            parent_digest: self.digest(),
        })
    }

    fn absorb(&self, t: &mut Transcript) {
        t.absorb(b"chain/segment-carry", &self.canonical_bytes());
    }
}

/// The prover's half of carried weights. Opening consumes it: the commitment is opened once.
pub struct CarriedWeights {
    pub weights: Vec<Fp>,
    table: Vec<Fp>,
    state: ProverState,
    public: SegmentCarry,
}

impl CarriedWeights {
    /// Commit `w0` as the weights a first segment starts from. Nothing is pending on it.
    pub fn genesis(cs: &ChainStep, w0: &[Fp], rng: &mut XofRng) -> Result<Self, ChainError> {
        if w0.len() != cs.n_params() {
            return Err(ChainError::Shape);
        }
        let table = hiding_table(w0, rng);
        let (commitment, state) = commit(&cs.whir_params(), &table, rng);
        Ok(Self { weights: w0.to_vec(), table, state, public: SegmentCarry::genesis(commitment) })
    }

    pub fn public(&self) -> &SegmentCarry {
        &self.public
    }
}

/// `K` SGD steps from carried weights to carried weights. `chain.initial` and `chain.last` are
/// absent; `chain.openings` has one opening per `C(W_t)`, `t <= K`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SegmentProof {
    pub chain: ChainProof,
    /// `C'`: the second commitment of the table of `C(W_K)`, handed to the next segment.
    pub carry: Commitment,
    /// The common value of `C(W_K)` and `C'` at the link point.
    pub link_value: Ext5,
}

/// Binds the start carry with its lineage, the index of the segment being proved and the digest
/// of its parent (the start), so a segment proof cannot be relabelled onto another position.
fn bind_segment(cs: &ChainStep, data: &[Example], start: &SegmentCarry, proof_commitments: &[Commitment], aux: &[Commitment], carry: &Commitment, t: &mut Transcript) {
    bind_chain(cs, data, proof_commitments, aux, t);
    start.absorb(t);
    t.absorb(b"chain/segment-index", &start.segment_index.wrapping_add(1).to_le_bytes());
    t.absorb(b"chain/parent", &start.digest());
    t.absorb(b"chain/carry", &carry.to_bytes());
}

/// The link point: every coordinate, the top one included, is a challenge.
fn link_point(cs: &ChainStep, t: &mut Transcript) -> Vec<Ext5> {
    t.absorb(b"chain/link-point", b"");
    t.challenge_exts(hiding_vars(cs.n_params()))
}

/// Run `data.len()` SGD steps from the carried weights `start` and prove them. Returns
/// `W_0, ..., W_K`, the proof and the carried `W_K`.
pub fn prove_chain_segment(
    cs: &ChainStep,
    start: CarriedWeights,
    data: &[Example],
    t: &mut Transcript,
    rng: &mut XofRng,
) -> Result<(Vec<Vec<Fp>>, SegmentProof, CarriedWeights), ChainError> {
    prove_chain_segment_carrying(cs, start, data, None, t, rng)
}

/// [`prove_chain_segment`], carrying a commitment of `carry_weights` instead of the chain's end
/// when given (a cheating prover, for tests: the link value is still the chain end's).
fn prove_chain_segment_carrying(
    cs: &ChainStep,
    start: CarriedWeights,
    data: &[Example],
    carry_weights: Option<&[Fp]>,
    t: &mut Transcript,
    rng: &mut XofRng,
) -> Result<(Vec<Vec<Fp>>, SegmentProof, CarriedWeights), ChainError> {
    let p = cs.n_params();
    if data.is_empty() || start.weights.len() != p {
        return Err(ChainError::Shape);
    }
    start.public.check_lineage()?;
    let k = data.len();
    let mut params = vec![start.weights.clone()];
    for (i, ex) in data.iter().enumerate() {
        let out = cs.step.eval(&params[i], &ex.x, &ex.target).map_err(|err| ChainError::Step { step: i, err })?;
        params.push(out.params_next);
    }
    let (wp, ap) = (cs.whir_params(), cs.aux_params());
    let CarriedWeights { table: table0, state: state0, public: start_public, .. } = start;
    let mut tables = vec![table0];
    let mut commitments = vec![start_public.carried.commitment];
    let mut states = vec![Some(state0)];
    for w in &params[1..] {
        let tab = hiding_table(w, rng);
        let (c, s) = commit(&wp, &tab, rng);
        tables.push(tab);
        commitments.push(c);
        states.push(Some(s));
    }
    let carry_table = carry_weights.map(|w| hiding_table(w, rng));
    let (carry, carry_state) = commit(&wp, carry_table.as_ref().unwrap_or(&tables[k]), rng);
    let aux_tables: Vec<Vec<Fp>> = data.iter().map(|_| zk_aux_table(&cs.shape, rng)).collect();
    let (aux_commitments, aux_states): (Vec<Commitment>, Vec<ProverState>) = aux_tables.iter().map(|tab| commit(&ap, tab, rng)).unzip();
    bind_segment(cs, data, &start_public, &commitments, &aux_commitments, &carry, t);

    let layers = cs.link.stratify_parallel_layers().map_err(|e| ChainError::Step { step: 0, err: e.into() })?;
    let mut losses = Vec::with_capacity(k);
    let mut steps = Vec::with_capacity(k);
    let mut claims = Vec::with_capacity(k);
    for (i, ex) in data.iter().enumerate() {
        let err = |err| ChainError::Step { step: i, err };
        let inputs = [&params[i][..], &params[i + 1], &ex.x, &ex.target].concat();
        let wires = cs.link.eval_wires_with(&layers, &inputs).map_err(|e| err(e.into()))?;
        let loss = wires[cs.link.outputs()[0] as usize];
        let mut outputs = vec![Fp::ZERO; cs.link.outputs().len()];
        outputs[0] = loss;
        let tabs = [&tables[i][..], &tables[i + 1], &aux_tables[i]];
        let comms = [commitments[i], commitments[i + 1], aux_commitments[i]];
        let (proof, c) = prove_zk_from_trace(&cs.link, &cs.layout, &cs.shape, &wires, &outputs, &tabs, &comms, t).map_err(err)?;
        losses.push(loss);
        steps.push(proof);
        claims.push(c);
    }

    let z = link_point(cs, t);
    let link_value = mle_eval_base(&tables[k], &z);
    t.absorb_ext(b"chain/link-value", &[link_value]);
    let link = (z, link_value);

    let mut openings = Vec::with_capacity(k + 1);
    for j in 0..=k {
        let mut cl = if j == 0 { start_public.carried.pending.clone() } else { Vec::new() };
        cl.extend(param_claims(&claims, j));
        if j == k {
            cl.push(link.clone());
        }
        let state = states[j].take().ok_or(ChainError::Shape)?;
        openings.push(open(&wp, state, &cl, t).map_err(|err| ChainError::Opening { table: j, err })?);
    }
    let mut aux_openings = Vec::with_capacity(k);
    for (i, state) in aux_states.into_iter().enumerate() {
        aux_openings.push(open(&ap, state, &claims[i].tables[2], t).map_err(|err| ChainError::AuxOpening { step: i, err })?);
    }
    let chain = ChainProof { commitments, aux_commitments, losses, steps, initial: None, last: None, openings, aux_openings };
    let end_table = tables.pop().ok_or(ChainError::Shape)?;
    let carried = CarriedWeights {
        weights: carry_weights.map_or_else(|| params[k].clone(), <[Fp]>::to_vec),
        table: carry_table.unwrap_or(end_table),
        state: carry_state,
        public: start_public.successor(carry, link)?,
    };
    Ok((params, SegmentProof { chain, carry, link_value }, carried))
}

/// Accept iff `proof` is `data.len()` SGD steps on `data`, with its public losses, from the
/// weights `start` commits, and `start`'s pending claims hold. Returns the carried end weights:
/// a commitment of the table of `C(W_K)` given its pending claim, which its opener checks.
///
/// Acceptance discharges `start` (its commitment is opened here), not the returned carry: the
/// returned [`SegmentCarry::discharged_episodes`] counts every segment before this one, and this
/// segment stays a [`PendingCarry`] until the next segment or [`verify_carried_reveal`] opens it.
/// A payout or attestation over trained episodes must use the discharged count (`GLM T2-2`).
pub fn verify_chain_segment(
    cs: &ChainStep,
    data: &[Example],
    start: &SegmentCarry,
    proof: &SegmentProof,
    t: &mut Transcript,
) -> Result<SegmentCarry, ChainError> {
    let (k, p) = (data.len(), cs.n_params());
    let c = &proof.chain;
    start.check_lineage()?;
    if k == 0
        || c.commitments.len() != k + 1
        || c.commitments[0] != start.carried.commitment
        || c.aux_commitments.len() != k
        || c.losses.len() != k
        || c.steps.len() != k
        || c.openings.len() != k + 1
        || c.aux_openings.len() != k
        || c.initial.is_some()
        || c.last.is_some()
        || start.carried.pending.iter().any(|(point, _)| point.len() != hiding_vars(p))
        || data.iter().any(|ex| ex.x.len() != cs.step.n_data || ex.target.len() != cs.step.n_out)
    {
        return Err(ChainError::Shape);
    }
    let (wp, ap) = (cs.whir_params(), cs.aux_params());
    bind_segment(cs, data, start, &c.commitments, &c.aux_commitments, &proof.carry, t);
    let mut claims = Vec::with_capacity(k);
    for (i, ex) in data.iter().enumerate() {
        let mut outputs = vec![Fp::ZERO; cs.link.outputs().len()];
        outputs[0] = c.losses[i];
        let public = [&ex.x[..], &ex.target].concat();
        let comms = [c.commitments[i], c.commitments[i + 1], c.aux_commitments[i]];
        let cl = verify_optic_adjoint_zk(&cs.link, &cs.layout, &cs.shape, &public, &outputs, &comms, &c.steps[i], t)
            .map_err(|err| ChainError::Step { step: i, err })?;
        claims.push(cl);
    }
    let z = link_point(cs, t);
    t.absorb_ext(b"chain/link-value", &[proof.link_value]);
    let link = (z, proof.link_value);
    for j in 0..=k {
        let mut cl = if j == 0 { start.carried.pending.clone() } else { Vec::new() };
        cl.extend(param_claims(&claims, j));
        if j == k {
            cl.push(link.clone());
        }
        verify(&wp, &c.commitments[j], &cl, &c.openings[j], t).map_err(|err| ChainError::Opening { table: j, err })?;
    }
    for (i, cl) in claims.iter().enumerate() {
        verify(&ap, &c.aux_commitments[i], &cl.tables[2], &c.aux_openings[i], t).map_err(|err| ChainError::AuxOpening { step: i, err })?;
    }
    start.successor(proof.carry, link)
}

/// Carried weights published: the weights and the one opening of their commitment, at the
/// pending claims and at a fresh point of the revealed weights.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CarriedReveal {
    pub weights: Vec<Fp>,
    pub opening: WhirProof,
}

/// End the hiding of `carried`: publish its weights and open its commitment.
pub fn prove_carried_reveal(cs: &ChainStep, carried: CarriedWeights, t: &mut Transcript) -> Result<CarriedReveal, ChainError> {
    let CarriedWeights { weights, state, public, .. } = carried;
    public.check_lineage()?;
    public.absorb(t);
    let mut cl = public.carried.pending.clone();
    cl.push(reveal_claim(b"chain/carried-reveal", &weights, hiding_vars(cs.n_params()), t));
    let opening = open(&cs.whir_params(), state, &cl, t).map_err(|err| ChainError::Opening { table: 0, err })?;
    Ok(CarriedReveal { weights, opening })
}

/// Accept iff `carried` commits `reveal.weights` and its pending claims hold. Returns the
/// discharged episodes, which now include the last segment.
pub fn verify_carried_reveal(cs: &ChainStep, carried: &SegmentCarry, reveal: &CarriedReveal, t: &mut Transcript) -> Result<DischargedEpisodeCount, ChainError> {
    let n = hiding_vars(cs.n_params());
    carried.check_lineage()?;
    if reveal.weights.len() != cs.n_params() || carried.carried.pending.iter().any(|(point, _)| point.len() != n) {
        return Err(ChainError::Shape);
    }
    carried.absorb(t);
    let mut cl = carried.carried.pending.clone();
    cl.push(reveal_claim(b"chain/carried-reveal", &reveal.weights, n, t));
    verify(&cs.whir_params(), &carried.carried.commitment, &cl, &reveal.opening, t).map_err(|err| ChainError::Opening { table: 0, err })?;
    Ok(DischargedEpisodeCount(carried.segment_index))
}

#[cfg(test)]
mod segment_tests {
    use super::*;
    use crate::kernel_receipt::pinned;

    fn examples(cs: &ChainStep, k: u64) -> Vec<Example> {
        (0..2u64)
            .map(|j| Example {
                x: (0..cs.step.n_data as u64).map(|i| Fp::new(2 + i + j + k)).collect(),
                target: (0..cs.step.n_out as u64).map(|i| Fp::new(40 + 3 * i + j + 5 * k)).collect(),
            })
            .collect()
    }

    fn transcript(seg: u8) -> Transcript {
        let mut t = Transcript::new(b"chain-segment-test");
        t.absorb(b"segment", &[seg]);
        t
    }

    /// A prover that hands on a commitment of other weights than its chain ended with gets its
    /// segment accepted (the carried commitment is not opened there) and can never open what it
    /// handed on: the pending link claim is false for it.
    #[test]
    fn carried_weights_are_the_chain_end_or_cannot_be_opened() {
        let cs = pinned::lora_memory().unwrap().step;
        let mut rng = XofRng::from_seed([11; 32]);
        let w0: Vec<Fp> = (0..cs.n_params() as u64).map(|i| Fp::new(1 + i % 5)).collect();

        // Honest: two segments and a reveal; the revealed weights are the prover's W_2K.
        let genesis = CarriedWeights::genesis(&cs, &w0, &mut rng).unwrap();
        let start = genesis.public().clone();
        let (params, seg0, carried) = prove_chain_segment(&cs, genesis, &examples(&cs, 0), &mut transcript(0), &mut rng).unwrap();
        let mid = verify_chain_segment(&cs, &examples(&cs, 0), &start, &seg0, &mut transcript(0)).unwrap();
        assert_eq!(&mid, carried.public());
        assert_eq!(carried.weights, params[2]);
        let (params1, seg1, carried1) = prove_chain_segment(&cs, carried, &examples(&cs, 1), &mut transcript(1), &mut rng).unwrap();
        let end = verify_chain_segment(&cs, &examples(&cs, 1), &mid, &seg1, &mut transcript(1)).unwrap();
        assert_eq!(params1[0], params[2]);
        // T2-2: acceptance discharges the start, not the carry handed on.
        assert_eq!((mid.segment_index, mid.discharged_episodes()), (1, DischargedEpisodeCount(0)));
        assert_eq!(mid.pending_carry(), Some(PendingCarry { segment_index: 1 }));
        assert_eq!((end.discharged_episodes(), end.parent_digest), (DischargedEpisodeCount(1), mid.digest()));
        let reveal = prove_carried_reveal(&cs, carried1, &mut transcript(2)).unwrap();
        assert_eq!(verify_carried_reveal(&cs, &end, &reveal, &mut transcript(2)), Ok(DischargedEpisodeCount(2)));
        assert_eq!(reveal.weights, params1[2]);
        // T2-4: the carry relabelled as a genesis commitment (pending claim dropped) is refused
        // as it stands, and as a well-formed genesis it carries no discharged episodes and is
        // not the start segment 1 was proved from.
        let mut stripped = mid.clone();
        stripped.carried.pending.clear();
        assert_eq!(verify_chain_segment(&cs, &examples(&cs, 1), &stripped, &seg1, &mut transcript(1)), Err(ChainError::Lineage));
        let relabelled = SegmentCarry { segment_index: 0, parent_digest: GENESIS_PARENT, ..stripped };
        assert_eq!(relabelled.discharged_episodes(), DischargedEpisodeCount(0));
        assert!(verify_chain_segment(&cs, &examples(&cs, 1), &relabelled, &seg1, &mut transcript(1)).is_err());
        // T2-5: the segment index and parent are bound, so segment 1 does not verify from its
        // start at another position.
        let mut moved = mid.clone();
        moved.segment_index = 2;
        assert!(verify_chain_segment(&cs, &examples(&cs, 1), &moved, &seg1, &mut transcript(1)).is_err());
        let mut reparented = mid.clone();
        reparented.parent_digest[0] ^= 1;
        assert!(verify_chain_segment(&cs, &examples(&cs, 1), &reparented, &seg1, &mut transcript(1)).is_err());
        // Segment 1 does not verify from the genesis commitment, nor under segment 0's transcript.
        assert!(verify_chain_segment(&cs, &examples(&cs, 1), &start, &seg1, &mut transcript(1)).is_err());
        assert!(verify_chain_segment(&cs, &examples(&cs, 1), &mid, &seg1, &mut transcript(0)).is_err());
        // A pending claim with another value is not discharged.
        let mut bent = mid.clone();
        bent.carried.pending[0].1 = bent.carried.pending[0].1 + Fp::new(1);
        assert!(verify_chain_segment(&cs, &examples(&cs, 1), &bent, &seg1, &mut transcript(1)).is_err());

        // Cheating: the carried table holds W_0 again (a rollback) while the chain ended at W_K.
        let genesis = CarriedWeights::genesis(&cs, &w0, &mut rng).unwrap();
        let start = genesis.public().clone();
        let (_, forged_seg, forged) =
            prove_chain_segment_carrying(&cs, genesis, &examples(&cs, 0), Some(&w0), &mut transcript(0), &mut rng).unwrap();
        let handed = verify_chain_segment(&cs, &examples(&cs, 0), &start, &forged_seg, &mut transcript(0)).unwrap();
        assert_eq!(forged.weights, w0);
        // Neither a next segment nor a reveal from it verifies.
        match prove_chain_segment(&cs, forged, &examples(&cs, 1), &mut transcript(1), &mut rng) {
            Err(_) => {}
            Ok((_, seg, _)) => assert!(verify_chain_segment(&cs, &examples(&cs, 1), &handed, &seg, &mut transcript(1)).is_err()),
        }
        let genesis = CarriedWeights::genesis(&cs, &w0, &mut rng).unwrap();
        let (_, _, forged) = prove_chain_segment_carrying(&cs, genesis, &examples(&cs, 0), Some(&w0), &mut transcript(0), &mut rng).unwrap();
        let handed = forged.public().clone();
        match prove_carried_reveal(&cs, forged, &mut transcript(2)) {
            Err(_) => {}
            Ok(reveal) => assert!(verify_carried_reveal(&cs, &handed, &reveal, &mut transcript(2)).is_err()),
        }
    }
}
