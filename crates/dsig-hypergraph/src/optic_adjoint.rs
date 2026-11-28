//! The optic functor and the reverse-adjoint sumcheck.
//!
//! **Optics.** [`to_optic`] sends a functional hypergraph `f: A -> B` to a pair
//! `fwd: A -> B (x) M` and `rev: M (x) B' -> A'` of hypergraphs over the same operations. It is
//! defined per operation and extended along composition and tensor, so it is a strict monoidal
//! functor into the category of optics; the residual object `M` is chosen per operation:
//!
//! | operation | residuals | `rev` |
//! |---|---|---|
//! | `Const`, `Add`, `Scale`, `MatVec` | none | fan-out, `Scale`, `MatVec` with `M^T` |
//! | `Mul` `[x, y]` | `x, y` | `Mul(y, dz)`, `Mul(x, dz)` |
//! | `VarMatVec` `[M, v]` | `M, v` | `Outer(dy, v)`, `VarMatVec(M^T, dy)` |
//! | `Outer` `[a, b]` | `a, b` | `VarMatVec(G, b)`, `VarMatVec(G^T, a)` |
//! | `RankOneUpdate` `[S, u, k]` | `u, k` (`2d`, never `S`) | `Scale(alpha)`, `G k`, `G^T u` |
//! | `Lookup` | none | none (`Index` wires carry no tangent) |
//!
//! Fan-out of a wire becomes a sum of cotangents (`Add` edges), wires with no consumers get a
//! zero cotangent. So `rev(m, q) = J_f(x)^T q` exactly, over `F_p` or `E`.
//!
//! **Proof.** Every operation but `Lookup` is a polynomial of degree at most two in its sources
//! ([`Op::for_each_term`]). [`prove_optic_adjoint`] proves `outputs = f(inputs)` for committed
//! inputs and public outputs by running the reverse pass on a *random cotangent* instead of a
//! gradient. The claim is always a linear functional of the wire values,
//! `sigma = <c, v>`, starting from `c = eq(r, .)` on the outputs. Walking the layers top down:
//!
//! * linear monomials move `c` from targets to sources (the `rev` of the linear operations,
//!   computed by the verifier itself), constants move into `sigma`;
//! * the bilinear monomials of a layer, `H = sum_j gamma_j v[a_j] v[b_j]`, are claimed by the
//!   prover and checked by one degree-3 sumcheck, which ends in two claims
//!   `A(rho) = <eq(rho, .), v[a_.]>` and `B(rho)` that are again linear functionals; they are
//!   scattered back into `c` with fresh random weights. This is the step where the residuals of
//!   `fwd` would be used: the sumcheck replaces "send the residuals" by "send two evaluations".
//!
//! When only inputs remain, one degree-2 sumcheck reduces `<c, inputs>` to an evaluation of the
//! committed input table, opened with WHIR. Only the inputs are committed, whatever the depth: a
//! GKR for layered circuits and, for `S_t = alpha S_{t-1} + u_t k_t^T`, a proof that commits the
//! `O(T d)` vectors `u_t, k_t` and never the `O(T d^2)` states.
//!
//! The sumcheck messages are not masked, so the proof is not zero-knowledge.

use dsig_field::poly::{eq_table, mle_eval};
use dsig_field::rng::XofRng;
use dsig_field::{Ext5, Fp, Transcript};
use dsig_whir::{Commitment, WhirError, WhirParams, WhirProof, commit, open, verify};

use crate::open_hypergraph::{Builder, HgError, Layers, Op, OpenHypergraph, QTerm, Sort, WireId};
use crate::scalar::Scalar;
use crate::sumcheck::{prove_product, verify_product};

const NONE: u32 = u32::MAX;

/// The image of a hypergraph under the optic functor.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OpticHypergraph {
    /// `A -> B (x) M`: the source hypergraph with the residual wires appended to its outputs.
    pub fwd: OpenHypergraph,
    /// `M (x) B' -> A'`: inputs are the residuals then one cotangent per output; outputs are one
    /// cotangent per input (zero for `Index` inputs).
    pub rev: OpenHypergraph,
    /// Wires of the source hypergraph saved for `rev`, in residual-port order.
    pub residual_wires: Vec<WireId>,
}

/// The optic functor on a functional hypergraph.
pub fn to_optic(hg: &OpenHypergraph) -> Result<OpticHypergraph, HgError> {
    let layers = hg.stratify_parallel_layers()?;
    let mut rb = Builder::new();
    let mut res_of = vec![NONE; hg.num_wires()];
    let mut residual_wires = Vec::new();
    let mut residual_ports = Vec::new();
    let mut res = |rb: &mut Builder, w: WireId| -> WireId {
        if res_of[w as usize] == NONE {
            res_of[w as usize] = rb.wire(Sort::Field);
            residual_wires.push(w);
            residual_ports.push(res_of[w as usize]);
        }
        res_of[w as usize]
    };
    let mut contrib: Vec<Vec<WireId>> = vec![Vec::new(); hg.num_wires()];
    let dys: Vec<WireId> = hg.outputs.iter().map(|_| rb.wire(Sort::Field)).collect();
    for (w, dy) in hg.outputs.iter().zip(&dys) {
        contrib[*w as usize].push(*dy);
    }
    let mut zero: Option<WireId> = None;
    let mut zero_wire = |rb: &mut Builder| *zero.get_or_insert_with(|| rb.constant(Fp::ZERO));
    let total = |rb: &mut Builder, parts: &[WireId]| -> Option<WireId> {
        let mut it = parts.iter().copied();
        let first = it.next()?;
        Some(it.fold(first, |acc, p| rb.add(acc, p)))
    };
    for l in (1..layers.depth()).rev() {
        for &e in layers.layer(l) {
            let e = e as usize;
            let op = hg.ops[e];
            let cts: Vec<Option<WireId>> = hg.targets(e).iter().map(|w| total(&mut rb, &contrib[*w as usize])).collect();
            if cts.iter().all(Option::is_none) || !matches!(hg.wires[hg.targets(e)[0] as usize], Sort::Field) {
                continue;
            }
            let g: Vec<WireId> = cts.iter().map(|c| c.unwrap_or_else(|| zero_wire(&mut rb))).collect();
            let s = hg.sources(e).to_vec();
            let mut push = |w: WireId, ct: WireId| contrib[w as usize].push(ct);
            match op {
                Op::Const(_) | Op::Lookup { .. } => {}
                Op::Add => {
                    push(s[0], g[0]);
                    push(s[1], g[0]);
                }
                Op::Scale(c) => {
                    if c != Fp::ZERO {
                        let d = rb.scale(c, g[0]);
                        push(s[0], d);
                    }
                }
                Op::Mul => {
                    let (x, y) = (res(&mut rb, s[0]), res(&mut rb, s[1]));
                    let dx = rb.mul(y, g[0]);
                    let dy = rb.mul(x, g[0]);
                    push(s[0], dx);
                    push(s[1], dy);
                }
                Op::MatVec { rows, cols, .. } => {
                    let (r, c) = (rows as usize, cols as usize);
                    let m = hg.payload(e);
                    let mt: Vec<Fp> = (0..c).flat_map(|j| (0..r).map(move |i| m[i * c + j])).collect();
                    for (w, d) in s.iter().zip(rb.mat_vec(c, r, &mt, &g)) {
                        push(*w, d);
                    }
                }
                Op::VarMatVec { rows, cols, transpose } => {
                    let (r, c) = (rows as usize, cols as usize);
                    let m: Vec<WireId> = s[..r * c].iter().map(|w| res(&mut rb, *w)).collect();
                    let v: Vec<WireId> = s[r * c..].iter().map(|w| res(&mut rb, *w)).collect();
                    let (dm, dv) = if transpose {
                        (rb.outer(&v, &g), rb.var_mat_vec(r, c, false, &m, &g))
                    } else {
                        (rb.outer(&g, &v), rb.var_mat_vec(r, c, true, &m, &g))
                    };
                    for (w, d) in s.iter().zip(dm.into_iter().chain(dv)) {
                        push(*w, d);
                    }
                }
                Op::Outer { rows, cols } => {
                    let (r, c) = (rows as usize, cols as usize);
                    let a: Vec<WireId> = s[..r].iter().map(|w| res(&mut rb, *w)).collect();
                    let b: Vec<WireId> = s[r..].iter().map(|w| res(&mut rb, *w)).collect();
                    let da = rb.var_mat_vec(r, c, false, &g, &b);
                    let db = rb.var_mat_vec(r, c, true, &g, &a);
                    for (w, d) in s.iter().zip(da.into_iter().chain(db)) {
                        push(*w, d);
                    }
                }
                Op::RankOneUpdate { d, alpha } => {
                    let d = d as usize;
                    let u: Vec<WireId> = s[d * d..d * d + d].iter().map(|w| res(&mut rb, *w)).collect();
                    let k: Vec<WireId> = s[d * d + d..].iter().map(|w| res(&mut rb, *w)).collect();
                    if alpha != Fp::ZERO {
                        for (w, gi) in s[..d * d].iter().zip(&g) {
                            let ds = if alpha == Fp::ONE { *gi } else { rb.scale(alpha, *gi) };
                            push(*w, ds);
                        }
                    }
                    let du = rb.var_mat_vec(d, d, false, &g, &k);
                    let dk = rb.var_mat_vec(d, d, true, &g, &u);
                    for (w, x) in s[d * d..].iter().zip(du.into_iter().chain(dk)) {
                        push(*w, x);
                    }
                }
            }
        }
    }
    for w in &hg.inputs {
        let ct = if hg.wires[*w as usize] == Sort::Field { total(&mut rb, &contrib[*w as usize]) } else { None };
        let ct = ct.unwrap_or_else(|| zero_wire(&mut rb));
        rb.output(ct);
    }
    rb.set_inputs([residual_ports.as_slice(), &dys].concat());
    let mut fwd = hg.clone();
    fwd.outputs.extend_from_slice(&residual_wires);
    Ok(OpticHypergraph { fwd, rev: rb.finish(), residual_wires })
}

impl OpticHypergraph {
    /// `rev(fwd(x), q) = J_f(x)^T q`: the reverse-mode derivative, through the two hypergraphs.
    pub fn vjp<F: Scalar>(&self, x: &[F], q: &[F]) -> Result<(Vec<F>, Vec<F>), HgError> {
        let out = self.fwd.eval(x)?;
        let n_out = self.fwd.outputs.len() - self.residual_wires.len();
        let (y, m) = out.split_at(n_out);
        if q.len() != n_out {
            return Err(HgError::InputLen);
        }
        let dx = self.rev.eval(&[m, q].concat())?;
        Ok((y.to_vec(), dx))
    }
}

/// Forward-mode derivative `(f(x), J_f(x) dx)`, computed from the monomials of each operation:
/// an oracle independent of [`to_optic`]. `Lookup` targets and `Index` wires have zero tangent.
pub fn jvp<F: Scalar>(hg: &OpenHypergraph, x: &[F], dx: &[F]) -> Result<(Vec<F>, Vec<F>), HgError> {
    let layers = hg.stratify_parallel_layers()?;
    let vals = hg.eval_wires_with(&layers, x)?;
    if dx.len() != x.len() {
        return Err(HgError::InputLen);
    }
    let mut tan = vec![F::ZERO; hg.num_wires()];
    for (w, d) in hg.inputs.iter().zip(dx) {
        if hg.wires[*w as usize] == Sort::Field {
            tan[*w as usize] = *d;
        }
    }
    for l in 1..layers.depth() {
        for &e in layers.layer(l) {
            let e = e as usize;
            let op = hg.ops[e];
            if !op.is_quadratic() {
                continue;
            }
            let (s, t) = (hg.sources(e), hg.targets(e));
            let mut out = vec![F::ZERO; t.len()];
            op.for_each_term(hg.payload(e), |port, term| match term {
                QTerm::Const(_) => {}
                QTerm::Lin(c, a) => out[port] = out[port] + F::from_fp(c) * tan[s[a] as usize],
                QTerm::Bil(c, a, b) => {
                    let (a, b) = (s[a] as usize, s[b] as usize);
                    out[port] = out[port] + F::from_fp(c) * (tan[a] * vals[b] + vals[a] * tan[b]);
                }
            });
            for (w, v) in t.iter().zip(out) {
                tan[*w as usize] = v;
            }
        }
    }
    Ok((hg.outputs.iter().map(|w| vals[*w as usize]).collect(), hg.outputs.iter().map(|w| tan[*w as usize]).collect()))
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AdjointError {
    Graph(HgError),
    /// Wrong number of outputs, levels or sumcheck rounds.
    Shape,
    /// The bilinear sumcheck of `level` does not end in `G(rho) a b`.
    Level { level: u32 },
    /// The input sumcheck does not end in `C(rho) v`.
    Inputs,
    Whir(WhirError),
}

impl From<HgError> for AdjointError {
    fn from(e: HgError) -> Self {
        AdjointError::Graph(e)
    }
}

/// The bilinear sumcheck of one layer.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LevelProof {
    pub level: u32,
    /// `H = sum_j gamma_j v[a_j] v[b_j]`.
    pub h: Ext5,
    pub rounds: Vec<Vec<Ext5>>,
    /// `A(rho)` and `B(rho)`.
    pub a: Ext5,
    pub b: Ext5,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AdjointProof {
    /// WHIR commitment to the input table.
    pub commitment: Commitment,
    /// Layers with at least one bilinear monomial of non-zero weight, top down.
    pub levels: Vec<LevelProof>,
    pub input_rounds: Vec<Vec<Ext5>>,
    /// The committed input table at the final point.
    pub input_value: Ext5,
    pub whir: WhirProof,
}

impl AdjointProof {
    /// Encoded size: 40 bytes per `E` element, the WHIR commitment and proof as encoded.
    pub fn size_bytes(&self) -> usize {
        let exts: usize = self.levels.iter().map(|l| 3 + l.rounds.iter().map(Vec::len).sum::<usize>()).sum::<usize>()
            + 1
            + self.input_rounds.iter().map(Vec::len).sum::<usize>();
        exts * 40 + self.commitment.to_bytes().len() + self.whir.to_bytes().len()
    }
}

/// Variables of the committed input table (at least what WHIR accepts).
pub fn input_vars(hg: &OpenHypergraph) -> usize {
    (hg.inputs.len().max(1).next_power_of_two().trailing_zeros() as usize).max(7)
}

pub fn whir_params(hg: &OpenHypergraph) -> WhirParams {
    WhirParams::new(input_vars(hg), false).expect("WHIR schedule for the input table")
}

fn layers_for_proof(hg: &OpenHypergraph) -> Result<Layers, HgError> {
    if let Some(e) = hg.ops.iter().position(|op| !op.is_quadratic()) {
        return Err(HgError::Unsupported { edge: e });
    }
    hg.stratify_parallel_layers()
}

/// The bilinear monomials of one layer.
struct LevelTerms {
    constant: Ext5,
    bil: Vec<(Ext5, u32, u32)>,
}

/// Pull the cotangent `c` back through the linear monomials of `edges`; return the constant
/// part and the weighted bilinear monomials. Shared by prover and verifier.
fn pull_level(hg: &OpenHypergraph, edges: &[u32], c: &mut [Ext5]) -> LevelTerms {
    let mut out = LevelTerms { constant: Ext5::ZERO, bil: Vec::new() };
    for &e in edges {
        let e = e as usize;
        let (s, t) = (hg.sources(e), hg.targets(e));
        if t.iter().all(|w| c[*w as usize] == Ext5::ZERO) {
            continue;
        }
        hg.ops[e].for_each_term(hg.payload(e), |port, term| {
            let g = c[t[port] as usize];
            if g == Ext5::ZERO {
                return;
            }
            match term {
                QTerm::Const(k) => out.constant += g.mul_base(k),
                QTerm::Lin(k, a) => c[s[a] as usize] += g.mul_base(k),
                QTerm::Bil(k, a, b) => out.bil.push((g.mul_base(k), s[a], s[b])),
            }
        });
    }
    out
}

fn bind_statement(hg: &OpenHypergraph, commitment: &Commitment, outputs: &[Fp], t: &mut Transcript) {
    t.absorb(b"adjoint/graph", &hg.canonical_bytes());
    t.absorb(b"adjoint/commitment", &commitment.to_bytes());
    t.absorb_fp(b"adjoint/outputs", outputs);
}

/// The initial cotangent `eq(r, .)` on the outputs and `sigma = <eq(r, .), outputs>`.
fn output_cotangent(hg: &OpenHypergraph, outputs: &[Fp], t: &mut Transcript) -> (Vec<Ext5>, Ext5) {
    let vars = outputs.len().max(1).next_power_of_two().trailing_zeros() as usize;
    let eq = eq_table(&t.challenge_exts(vars));
    let mut c = vec![Ext5::ZERO; hg.num_wires()];
    let mut sigma = Ext5::ZERO;
    for (k, (w, y)) in hg.outputs.iter().zip(outputs).enumerate() {
        c[*w as usize] += eq[k];
        sigma += eq[k].mul_base(*y);
    }
    (c, sigma)
}

fn pad_pow2(mut v: Vec<Ext5>) -> Vec<Ext5> {
    v.resize(v.len().max(1).next_power_of_two(), Ext5::ZERO);
    v
}

/// Evaluate `hg` on `inputs` and prove the outputs. Returns the outputs and the proof.
pub fn prove_optic_adjoint(
    hg: &OpenHypergraph,
    inputs: &[Fp],
    transcript: &mut Transcript,
    rng: &mut XofRng,
) -> Result<(Vec<Fp>, AdjointProof), AdjointError> {
    let layers = layers_for_proof(hg)?;
    let wires = hg.eval_wires_with(&layers, inputs)?;
    let proof = prove_from_trace(hg, &wires, transcript, rng)?;
    Ok((hg.outputs.iter().map(|w| wires[*w as usize]).collect(), proof))
}

/// Prove the outputs read off an arbitrary claimed assignment of every wire. Verification fails
/// (except with negligible probability) unless `wires` is the evaluation of `hg` on its inputs.
pub fn prove_from_trace(hg: &OpenHypergraph, wires: &[Fp], transcript: &mut Transcript, rng: &mut XofRng) -> Result<AdjointProof, AdjointError> {
    let layers = layers_for_proof(hg)?;
    if wires.len() != hg.num_wires() {
        return Err(AdjointError::Shape);
    }
    let t = transcript;
    let params = whir_params(hg);
    let mut table = vec![Fp::ZERO; 1 << input_vars(hg)];
    for (cell, w) in table.iter_mut().zip(&hg.inputs) {
        *cell = wires[*w as usize];
    }
    let (commitment, state) = commit(&params, &table, rng);
    let outputs: Vec<Fp> = hg.outputs.iter().map(|w| wires[*w as usize]).collect();
    bind_statement(hg, &commitment, &outputs, t);
    let (mut c, _) = output_cotangent(hg, &outputs, t);
    let val = |w: u32| Ext5::from_base(wires[w as usize]);
    let mut levels = Vec::new();
    for l in (1..layers.depth()).rev() {
        let terms = pull_level(hg, layers.layer(l), &mut c);
        if terms.bil.is_empty() {
            continue;
        }
        let g = pad_pow2(terms.bil.iter().map(|x| x.0).collect());
        let a = pad_pow2(terms.bil.iter().map(|x| val(x.1)).collect());
        let b = pad_pow2(terms.bil.iter().map(|x| val(x.2)).collect());
        let h: Ext5 = g.iter().zip(&a).zip(&b).map(|((g, a), b)| *g * *a * *b).sum();
        t.absorb_ext(b"adjoint/h", &[h]);
        let (rounds, rho, finals) = prove_product(t, vec![g, a, b]);
        let (av, bv) = (finals[1], finals[2]);
        t.absorb_ext(b"adjoint/ab", &[av, bv]);
        let (l1, l2) = (t.challenge_ext(), t.challenge_ext());
        scatter(&mut c, &terms.bil, &rho, l1, l2);
        levels.push(LevelProof { level: l as u32, h, rounds, a: av, b: bv });
    }
    let mut ct = vec![Ext5::ZERO; table.len()];
    for (i, w) in hg.inputs.iter().enumerate() {
        ct[i] = c[*w as usize];
    }
    let v: Vec<Ext5> = table.iter().map(|x| Ext5::from_base(*x)).collect();
    let (input_rounds, rho, finals) = prove_product(t, vec![ct, v]);
    let input_value = finals[1];
    t.absorb_ext(b"adjoint/input", &[input_value]);
    let whir = open(&params, state, &[(rho, input_value)], t).map_err(AdjointError::Whir)?;
    Ok(AdjointProof { commitment, levels, input_rounds, input_value, whir })
}

/// `c[a_j] += l1 eq(rho, j)`, `c[b_j] += l2 eq(rho, j)`.
fn scatter(c: &mut [Ext5], bil: &[(Ext5, u32, u32)], rho: &[Ext5], l1: Ext5, l2: Ext5) {
    let eq = eq_table(rho);
    for (j, (_, a, b)) in bil.iter().enumerate() {
        c[*a as usize] += l1 * eq[j];
        c[*b as usize] += l2 * eq[j];
    }
}

/// Verify that the committed inputs evaluate to `outputs` under `hg`.
pub fn verify_optic_adjoint(hg: &OpenHypergraph, outputs: &[Fp], proof: &AdjointProof, transcript: &mut Transcript) -> Result<(), AdjointError> {
    let layers = layers_for_proof(hg)?;
    if outputs.len() != hg.outputs.len() {
        return Err(AdjointError::Shape);
    }
    let t = transcript;
    let params = whir_params(hg);
    bind_statement(hg, &proof.commitment, outputs, t);
    let (mut c, mut sigma) = output_cotangent(hg, outputs, t);
    let mut next = proof.levels.iter();
    for l in (1..layers.depth()).rev() {
        let terms = pull_level(hg, layers.layer(l), &mut c);
        sigma -= terms.constant;
        if terms.bil.is_empty() {
            continue;
        }
        let lp = next.next().ok_or(AdjointError::Shape)?;
        if lp.level != l as u32 {
            return Err(AdjointError::Shape);
        }
        let vars = terms.bil.len().next_power_of_two().trailing_zeros() as usize;
        t.absorb_ext(b"adjoint/h", &[lp.h]);
        let (rho, fin) = verify_product(t, lp.h, &lp.rounds, vars, 3).ok_or(AdjointError::Shape)?;
        let eq = eq_table(&rho);
        let g_rho: Ext5 = terms.bil.iter().zip(&eq).map(|((g, _, _), e)| *g * *e).sum();
        if fin != g_rho * lp.a * lp.b {
            return Err(AdjointError::Level { level: l as u32 });
        }
        t.absorb_ext(b"adjoint/ab", &[lp.a, lp.b]);
        let (l1, l2) = (t.challenge_ext(), t.challenge_ext());
        scatter(&mut c, &terms.bil, &rho, l1, l2);
        sigma = sigma - lp.h + l1 * lp.a + l2 * lp.b;
    }
    if next.next().is_some() {
        return Err(AdjointError::Shape);
    }
    let n = input_vars(hg);
    let mut ct = vec![Ext5::ZERO; 1 << n];
    for (i, w) in hg.inputs.iter().enumerate() {
        ct[i] = c[*w as usize];
    }
    let (rho, fin) = verify_product(t, sigma, &proof.input_rounds, n, 2).ok_or(AdjointError::Shape)?;
    if fin != mle_eval(&ct, &rho) * proof.input_value {
        return Err(AdjointError::Inputs);
    }
    t.absorb_ext(b"adjoint/input", &[proof.input_value]);
    verify(&params, &proof.commitment, &[(rho, proof.input_value)], &proof.whir, t).map_err(AdjointError::Whir)
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_field::rng::SplitMix64;

    /// An adaptive cheater: it claims `outputs + e_0`, and at the top bilinear layer announces
    /// `H' = H + delta` so that the running claim becomes the honest one again, then runs the
    /// honest sumcheck (for `H`, not `H'`) and honest evaluations. Every later step is honest,
    /// so only the per-layer final check `G(rho) a b` can catch it.
    fn cheat(hg: &OpenHypergraph, inputs: &[Fp]) -> (Vec<Fp>, AdjointProof) {
        let layers = layers_for_proof(hg).unwrap();
        let wires = hg.eval_wires_with(&layers, inputs).unwrap();
        let t = &mut Transcript::new(b"cheat");
        let mut rng = XofRng::from_seed([1; 32]);
        let params = whir_params(hg);
        let mut table = vec![Fp::ZERO; 1 << input_vars(hg)];
        for (cell, w) in table.iter_mut().zip(&hg.inputs) {
            *cell = wires[*w as usize];
        }
        let (commitment, state) = commit(&params, &table, &mut rng);
        let honest: Vec<Fp> = hg.outputs.iter().map(|w| wires[*w as usize]).collect();
        let mut outputs = honest.clone();
        outputs[0] += Fp::ONE;
        bind_statement(hg, &commitment, &outputs, t);
        let (mut c, sigma_claimed) = output_cotangent(hg, &outputs, t);
        let sigma_true: Ext5 = honest.iter().zip(&hg.outputs).map(|(y, w)| c[*w as usize].mul_base(*y)).sum();
        let mut delta = sigma_claimed - sigma_true;
        let val = |w: u32| Ext5::from_base(wires[w as usize]);
        let mut levels = Vec::new();
        for l in (1..layers.depth()).rev() {
            let terms = pull_level(hg, layers.layer(l), &mut c);
            if terms.bil.is_empty() {
                continue;
            }
            let g = pad_pow2(terms.bil.iter().map(|x| x.0).collect());
            let a = pad_pow2(terms.bil.iter().map(|x| val(x.1)).collect());
            let b = pad_pow2(terms.bil.iter().map(|x| val(x.2)).collect());
            let h: Ext5 = g.iter().zip(&a).zip(&b).map(|((g, a), b)| *g * *a * *b).sum::<Ext5>() + delta;
            delta = Ext5::ZERO;
            t.absorb_ext(b"adjoint/h", &[h]);
            let (rounds, rho, finals) = prove_product(t, vec![g, a, b]);
            let (av, bv) = (finals[1], finals[2]);
            t.absorb_ext(b"adjoint/ab", &[av, bv]);
            let (l1, l2) = (t.challenge_ext(), t.challenge_ext());
            scatter(&mut c, &terms.bil, &rho, l1, l2);
            levels.push(LevelProof { level: l as u32, h, rounds, a: av, b: bv });
        }
        let mut ct = vec![Ext5::ZERO; table.len()];
        for (i, w) in hg.inputs.iter().enumerate() {
            ct[i] = c[*w as usize];
        }
        let v: Vec<Ext5> = table.iter().map(|x| Ext5::from_base(*x)).collect();
        let (input_rounds, rho, finals) = prove_product(t, vec![ct, v]);
        let input_value = finals[1];
        t.absorb_ext(b"adjoint/input", &[input_value]);
        let whir = open(&params, state, &[(rho, input_value)], t).unwrap();
        (outputs, AdjointProof { commitment, levels, input_rounds, input_value, whir })
    }

    #[test]
    fn the_layer_check_stops_a_shifted_layer_claim() {
        let mut b = Builder::new();
        let x: Vec<WireId> = (0..4).map(|_| b.input(Sort::Field)).collect();
        let p = b.mul(x[0], x[1]);
        let q = b.mul(x[2], x[3]);
        let r = b.mul(p, q);
        let s = b.add(r, x[0]);
        b.output(s);
        b.output(p);
        let hg = b.finish();
        let mut rng = SplitMix64::new(4);
        let inputs: Vec<Fp> = (0..4).map(|_| rng.fp()).collect();
        let (outputs, proof) = cheat(&hg, &inputs);
        assert_ne!(outputs, hg.eval(&inputs).unwrap());
        let err = verify_optic_adjoint(&hg, &outputs, &proof, &mut Transcript::new(b"cheat"));
        assert_eq!(err, Err(AdjointError::Level { level: proof.levels[0].level }));
    }
}
