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
//! The sumcheck messages of [`prove_optic_adjoint`] are not masked, so that proof is not
//! zero-knowledge. [`prove_optic_adjoint_zk`] is the masked variant: chosen input segments are
//! hidden tables behind caller-held zero-knowledge WHIR commitments ([`hiding_table`]), every
//! sumcheck is Libra-masked from a per-proof auxiliary table ([`zk_aux_table`]), each bilinear
//! layer appends dummy monomials on uniform committed cells so that `H`, `A(rho)` and `B(rho)` are
//! uniform, and the input reduction is one sumcheck over all hidden tables stacked. It returns
//! the evaluation claims ([`ZkClaims`]) that the caller opens, once per commitment; see
//! [`crate::chained_training`] for the argument and its limits.

use dsig_field::poly::{eq_table, mle_eval};
use dsig_field::rng::XofRng;
use dsig_field::{Ext5, Fp, Transcript};
use dsig_whir::{Commitment, WhirError, WhirParams, WhirProof, commit, open, verify};

use crate::open_hypergraph::{Builder, HgError, Layers, Op, OpenHypergraph, QTerm, Sort, WireId};
use crate::scalar::Scalar;
use dsig_field::libra::{MaskedSumcheck, RoundMask, prove_product_masked, verify_product_masked};
use dsig_field::sumcheck::{DEFAULT_ROUND_LABEL, prove_product, verify_rounds};
use dsig_field::ext5::limb_kronecker_point;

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
        let (rounds, rho, finals) = prove_product(t, DEFAULT_ROUND_LABEL, vec![g, a, b], None);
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
    let (input_rounds, rho, finals) = prove_product(t, DEFAULT_ROUND_LABEL, vec![ct, v], None);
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
        let (rho, fin) = verify_rounds(t, DEFAULT_ROUND_LABEL, lp.h, &lp.rounds, vars, 3).ok_or(AdjointError::Shape)?;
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
    let (rho, fin) = verify_rounds(t, DEFAULT_ROUND_LABEL, sigma, &proof.input_rounds, n, 2).ok_or(AdjointError::Shape)?;
    if fin != mle_eval(&ct, &rho) * proof.input_value {
        return Err(AdjointError::Inputs);
    }
    t.absorb_ext(b"adjoint/input", &[proof.input_value]);
    verify(&params, &proof.commitment, &[(rho, proof.input_value)], &proof.whir, t).map_err(AdjointError::Whir)
}

// ---------------------------------------------------------------------------------------------
// Masked variant: hidden committed inputs, Libra-masked rounds, dummy-masked layer claims.
// ---------------------------------------------------------------------------------------------

/// Cells of one Libra round mask in the auxiliary table: `4` eq-basis coefficients times `8`
/// base-field limbs (`E` coefficient `sum_l xi^l cell[l]`).
pub const MASK_SLOT_CELLS: usize = 32;
/// Dummy cells per bilinear layer: `5` that mask `H`, `5 + 5` that mask `A(rho)` and `B(rho)`.
pub const LEVEL_DUMMIES: usize = 15;
/// Dummy monomials per bilinear layer: `(xi^k, s_k, 1)` and `(0, a_k, b_k)`, `k < 5`.
const LEVEL_DUMMY_TERMS: usize = 10;

/// The inputs of a hypergraph as consecutive segments `(len, hidden)`. Each hidden segment is
/// its own committed table; public segments are sent to the verifier.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZkLayout {
    pub segments: Vec<(usize, bool)>,
}

impl ZkLayout {
    fn hidden(&self) -> impl Iterator<Item = (usize, usize)> + '_ {
        let mut off = 0;
        self.segments.iter().filter_map(move |&(len, hidden)| {
            let o = off;
            off += len;
            hidden.then_some((o, len))
        })
    }

    fn public(&self) -> impl Iterator<Item = (usize, usize)> + '_ {
        let mut off = 0;
        self.segments.iter().filter_map(move |&(len, hidden)| {
            let o = off;
            off += len;
            (!hidden).then_some((o, len))
        })
    }

    fn bytes(&self) -> Vec<u8> {
        self.segments.iter().flat_map(|&(len, h)| [(len as u64).to_le_bytes(), (h as u64).to_le_bytes()]).flatten().collect()
    }
}

/// Variables of the hiding table of `len` cells: the cells, zero padding, and an equally large
/// uniformly random upper half (so every opened value carries a uniform `rz R(rho)` term).
pub fn hiding_vars(len: usize) -> usize {
    (len.max(1).next_power_of_two().trailing_zeros() as usize + 1).max(7)
}

/// `values || 0 || R`, `R` uniform, `2^hiding_vars(len)` cells.
pub fn hiding_table(values: &[Fp], rng: &mut XofRng) -> Vec<Fp> {
    let n = hiding_vars(values.len());
    let mut cells = vec![Fp::ZERO; 1 << n];
    cells[..values.len()].copy_from_slice(values);
    for c in &mut cells[1 << (n - 1)..] {
        *c = rng.fp();
    }
    cells
}

/// WHIR parameters (zero-knowledge mode) for the hiding table of `len` cells.
pub fn hiding_params(len: usize) -> WhirParams {
    WhirParams::new(hiding_vars(len), true).expect("WHIR schedule for a hiding table")
}

/// The public shape of a masked proof: which layers carry a bilinear sumcheck (and how many
/// monomials), and where the masks and dummies sit in the auxiliary table. It depends only on
/// the hypergraph and the layout, and both sides compute it with [`zk_shape`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZkShape {
    /// `(level, bilinear monomials)`, top down.
    pub levels: Vec<(u32, usize)>,
    /// Data lengths of the hidden tables: the hidden segments in order, then the auxiliary table.
    pub table_lens: Vec<usize>,
    /// Mask slots (a power of two); slot `s` occupies aux cells `32 s .. 32 (s + 1)`.
    pub mask_slots: usize,
    /// Variables of the stacked input table per table, and selector bits.
    pub stack_vars: usize,
    pub sel_bits: usize,
}

impl ZkShape {
    fn level_vars(n_bil: usize) -> usize {
        (n_bil + LEVEL_DUMMY_TERMS).next_power_of_two().trailing_zeros() as usize
    }

    /// Data length of the auxiliary table.
    pub fn aux_len(&self) -> usize {
        MASK_SLOT_CELLS * self.mask_slots + LEVEL_DUMMIES * self.levels.len()
    }

    /// First aux cell of the dummies of bilinear layer `li` (index into [`Self::levels`]).
    pub fn dummy_base(&self, li: usize) -> usize {
        MASK_SLOT_CELLS * self.mask_slots + LEVEL_DUMMIES * li
    }

    pub fn table_vars(&self) -> Vec<usize> {
        self.table_lens.iter().map(|l| hiding_vars(*l)).collect()
    }
}

/// The [`ZkShape`] of `hg` under `layout`. Which monomials survive the pull-back depends on the
/// cotangent only through exact cancellations, so the shape is computed on an independent
/// random cotangent; a proof whose real cotangent disagrees (probability `<= 2^-250`) is
/// rejected as `Shape`.
pub fn zk_shape(hg: &OpenHypergraph, layout: &ZkLayout) -> Result<ZkShape, AdjointError> {
    let layers = layers_for_proof(hg)?;
    if layout.segments.iter().map(|s| s.0).sum::<usize>() != hg.inputs.len() {
        return Err(AdjointError::Shape);
    }
    let t = &mut Transcript::new(b"adjoint-zk/shape");
    t.absorb(b"graph", &hg.canonical_bytes());
    let zeros = vec![Fp::ZERO; hg.outputs.len()];
    let (mut c, _) = output_cotangent(hg, &zeros, t);
    let mut levels = Vec::new();
    for l in (1..layers.depth()).rev() {
        let terms = pull_level(hg, layers.layer(l), &mut c);
        if terms.bil.is_empty() {
            continue;
        }
        let rho = t.challenge_exts(ZkShape::level_vars(terms.bil.len()));
        let (l1, l2) = (t.challenge_ext(), t.challenge_ext());
        scatter(&mut c, &terms.bil, &rho, l1, l2);
        levels.push((l as u32, terms.bil.len()));
    }
    let hidden: Vec<usize> = layout.hidden().map(|(_, len)| len).collect();
    let sel_bits = (hidden.len() + 1).next_power_of_two().trailing_zeros() as usize;
    let level_rounds: usize = levels.iter().map(|(_, n)| ZkShape::level_vars(*n)).sum();
    let hidden_max = hidden.iter().map(|l| hiding_vars(*l)).max().unwrap_or(0);
    let mut mask_slots = 1;
    loop {
        let aux_len = MASK_SLOT_CELLS * mask_slots + LEVEL_DUMMIES * levels.len();
        let stack_vars = hidden_max.max(hiding_vars(aux_len));
        let need = (level_rounds + stack_vars + sel_bits).next_power_of_two();
        if need <= mask_slots {
            let table_lens = hidden.iter().copied().chain([aux_len]).collect();
            return Ok(ZkShape { levels, table_lens, mask_slots, stack_vars, sel_bits });
        }
        mask_slots = need;
    }
}

/// Fresh auxiliary table for `shape`: uniform masks and dummies, as a hiding table.
pub fn zk_aux_table(shape: &ZkShape, rng: &mut XofRng) -> Vec<Fp> {
    let data: Vec<Fp> = (0..shape.aux_len()).map(|_| rng.fp()).collect();
    hiding_table(&data, rng)
}

fn xi_pows() -> [Ext5; 8] {
    let xi = Ext5([Fp::ZERO, Fp::ONE, Fp::ZERO, Fp::ZERO, Fp::ZERO]);
    core::array::from_fn(|l| xi.pow(l as u64))
}

/// The mask of slot `s` read off the auxiliary cells.
fn slot_mask(aux: &[Fp], s: usize) -> RoundMask {
    let xi = xi_pows();
    let base = MASK_SLOT_CELLS * s;
    RoundMask(core::array::from_fn(|p| (0..8).map(|l| xi[l].mul_base(aux[base + 4 * l + p])).sum()))
}

/// The multilinear claim on the auxiliary table that opens `g_s(r)`: point
/// `(r, r^2, z_kron, bits(s), 0, ...)`, value `s_inv g_s(r)` (see `limb_kronecker_point`).
fn mask_claim(shape: &ZkShape, s: usize, r: Ext5, g_r: Ext5) -> (Vec<Ext5>, Ext5) {
    let (z, s_inv) = limb_kronecker_point();
    let n_aux = hiding_vars(shape.aux_len());
    let slot_bits = shape.mask_slots.trailing_zeros() as usize;
    let mut point = vec![r, r.square()];
    point.extend_from_slice(z);
    point.extend((0..slot_bits).map(|b| Ext5::from_u64(((s >> b) & 1) as u64)));
    point.resize(n_aux, Ext5::ZERO);
    (point, *s_inv * g_r)
}

/// One bilinear layer of a masked proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZkLevelProof {
    pub level: u32,
    /// `H' = H + sum_k xi^k s_k` (masked by the `5` dummies `s_k`).
    pub h: Ext5,
    pub sumcheck: MaskedSumcheck,
    /// `A'(rho)`, `B'(rho)`, including the dummy entries.
    pub a: Ext5,
    pub b: Ext5,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZkAdjointProof {
    pub levels: Vec<ZkLevelProof>,
    /// The stacked sumcheck over every hidden table.
    pub inputs: MaskedSumcheck,
    /// Each hidden table (aux last) at the end point of `inputs`.
    pub table_values: Vec<Ext5>,
}

impl ZkAdjointProof {
    /// Encoded size of the field elements: 40 bytes each.
    pub fn size_bytes(&self) -> usize {
        let levels: usize = self.levels.iter().map(|l| 3 + l.sumcheck.ext_count()).sum();
        40 * (levels + self.inputs.ext_count() + self.table_values.len())
    }
}

/// The evaluation claims a masked proof reduces to, one list per hidden table (aux last). The
/// proof is accepted only once each list is opened against its table's commitment.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZkClaims {
    pub tables: Vec<Vec<(Vec<Ext5>, Ext5)>>,
}

fn bind_zk(hg: &OpenHypergraph, layout: &ZkLayout, commitments: &[Commitment], outputs: &[Fp], public: &[Fp], t: &mut Transcript) {
    t.absorb(b"adjoint-zk/graph", &hg.canonical_bytes());
    t.absorb(b"adjoint-zk/layout", &layout.bytes());
    for c in commitments {
        t.absorb(b"adjoint-zk/commitment", &c.to_bytes());
    }
    t.absorb_fp(b"adjoint-zk/outputs", outputs);
    t.absorb_fp(b"adjoint-zk/public", public);
}

/// Index of the constant-one pseudo-wire, after the wires and the aux cells.
fn one_index(hg: &OpenHypergraph, shape: &ZkShape) -> usize {
    hg.num_wires() + shape.aux_len()
}

/// The layer's monomials followed by its dummies: `(xi^k, s_k, 1)` then `(0, a_k, b_k)`.
fn with_dummies(hg: &OpenHypergraph, shape: &ZkShape, li: usize, mut bil: Vec<(Ext5, u32, u32)>) -> Vec<(Ext5, u32, u32)> {
    let base = (hg.num_wires() + shape.dummy_base(li)) as u32;
    let one = one_index(hg, shape) as u32;
    let xi = xi_pows();
    bil.extend((0..5).map(|k| (xi[k], base + k as u32, one)));
    bil.extend((0..5).map(|k| (Ext5::ZERO, base + 5 + k as u32, base + 10 + k as u32)));
    bil
}

/// `c[s_k] -= xi^k`: the dummies added to `H` leave the running claim through the cotangent.
fn unmask_h(c: &mut [Ext5], hg: &OpenHypergraph, shape: &ZkShape, li: usize) {
    let base = hg.num_wires() + shape.dummy_base(li);
    for (k, x) in xi_pows().iter().take(5).enumerate() {
        c[base + k] -= *x;
    }
}

/// Stacked-table index of cell `x` of hidden table `j`.
fn stack_index(shape: &ZkShape, j: usize, x: usize) -> usize {
    (j << shape.stack_vars) + x
}

/// `(table j, cell x, cotangent index)` for every cell of every hidden table that can carry a
/// cotangent.
fn hidden_cells<'a>(hg: &'a OpenHypergraph, layout: &'a ZkLayout, shape: &'a ZkShape) -> impl Iterator<Item = (usize, usize, usize)> + 'a {
    let segs = layout.hidden().enumerate().flat_map(move |(j, (off, len))| (0..len).map(move |x| (j, x, hg.inputs[off + x] as usize)));
    let j_aux = shape.table_lens.len() - 1;
    segs.chain((0..shape.aux_len()).map(move |x| (j_aux, x, hg.num_wires() + x)))
}

/// Prove `outputs = hg(inputs)` with the hidden segments and the auxiliary table committed
/// (`tables[j]` the full hiding table behind `commitments[j]`, aux last, built with
/// [`hiding_table`] / [`zk_aux_table`]). Returns the outputs, the proof and the claims the
/// caller must open on each table.
pub fn prove_optic_adjoint_zk(
    hg: &OpenHypergraph,
    layout: &ZkLayout,
    shape: &ZkShape,
    inputs: &[Fp],
    tables: &[&[Fp]],
    commitments: &[Commitment],
    t: &mut Transcript,
) -> Result<(Vec<Fp>, ZkAdjointProof, ZkClaims), AdjointError> {
    let layers = layers_for_proof(hg)?;
    let wires = hg.eval_wires_with(&layers, inputs)?;
    let outputs: Vec<Fp> = hg.outputs.iter().map(|w| wires[*w as usize]).collect();
    let (proof, claims) = prove_zk_from_trace(hg, layout, shape, &wires, &outputs, tables, commitments, t)?;
    Ok((outputs, proof, claims))
}

/// [`prove_optic_adjoint_zk`] for an arbitrary claimed wire assignment and claimed outputs.
/// Verification fails (except with negligible probability) unless `wires` is the evaluation of
/// `hg` on its inputs and `outputs` are its output wires.
#[allow(clippy::too_many_arguments)]
pub fn prove_zk_from_trace(
    hg: &OpenHypergraph,
    layout: &ZkLayout,
    shape: &ZkShape,
    wires: &[Fp],
    outputs: &[Fp],
    tables: &[&[Fp]],
    commitments: &[Commitment],
    t: &mut Transcript,
) -> Result<(ZkAdjointProof, ZkClaims), AdjointError> {
    let layers = layers_for_proof(hg)?;
    let tvars = shape.table_vars();
    if wires.len() != hg.num_wires()
        || outputs.len() != hg.outputs.len()
        || tables.len() != tvars.len()
        || commitments.len() != tvars.len()
        || tables.iter().zip(&tvars).any(|(tab, n)| tab.len() != 1 << n)
    {
        return Err(AdjointError::Shape);
    }
    let aux = *tables.last().ok_or(AdjointError::Shape)?;
    for (j, (off, len)) in layout.hidden().enumerate() {
        if (0..len).any(|x| tables[j][x] != wires[hg.inputs[off + x] as usize]) {
            return Err(AdjointError::Shape);
        }
    }
    let public: Vec<Fp> = layout.public().flat_map(|(off, len)| (off..off + len).map(|i| wires[hg.inputs[i] as usize])).collect();
    bind_zk(hg, layout, commitments, outputs, &public, t);
    let (c0, _) = output_cotangent(hg, outputs, t);
    let one = one_index(hg, shape);
    let mut c = c0;
    c.resize(one + 1, Ext5::ZERO);
    let vals: Vec<Ext5> =
        wires.iter().chain(&aux[..shape.aux_len()]).map(|x| Ext5::from_base(*x)).chain([Ext5::ONE]).collect();
    let mut slot = 0;
    let mut levels = Vec::new();
    let mut aux_claims = Vec::new();
    let mut li = 0;
    for l in (1..layers.depth()).rev() {
        let terms = pull_level(hg, layers.layer(l), &mut c);
        if terms.bil.is_empty() {
            continue;
        }
        if shape.levels.get(li) != Some(&(l as u32, terms.bil.len())) {
            return Err(AdjointError::Shape);
        }
        let bil = with_dummies(hg, shape, li, terms.bil);
        let g = pad_pow2(bil.iter().map(|x| x.0).collect());
        let a = pad_pow2(bil.iter().map(|x| vals[x.1 as usize]).collect());
        let b = pad_pow2(bil.iter().map(|x| vals[x.2 as usize]).collect());
        let vars = g.len().trailing_zeros() as usize;
        let h: Ext5 = g.iter().zip(&a).zip(&b).map(|((g, a), b)| *g * *a * *b).sum();
        t.absorb_ext(b"adjoint-zk/h", &[h]);
        let masks: Vec<RoundMask> = (slot..slot + vars).map(|s| slot_mask(aux, s)).collect();
        let (sumcheck, rho, finals) = prove_product_masked(t, vec![g, a, b], &masks);
        for (i, (r, e)) in rho.iter().zip(&sumcheck.mask_evals).enumerate() {
            aux_claims.push(mask_claim(shape, slot + i, *r, *e));
        }
        slot += vars;
        let (av, bv) = (finals[1], finals[2]);
        t.absorb_ext(b"adjoint-zk/ab", &[av, bv]);
        let (l1, l2) = (t.challenge_ext(), t.challenge_ext());
        scatter(&mut c, &bil, &rho, l1, l2);
        unmask_h(&mut c, hg, shape, li);
        levels.push(ZkLevelProof { level: l as u32, h, sumcheck, a: av, b: bv });
        li += 1;
    }
    if li != shape.levels.len() {
        return Err(AdjointError::Shape);
    }
    let size = 1usize << (shape.stack_vars + shape.sel_bits);
    let mut ct = vec![Ext5::ZERO; size];
    for (j, x, w) in hidden_cells(hg, layout, shape) {
        ct[stack_index(shape, j, x)] = c[w];
    }
    let mut v = vec![Ext5::ZERO; size];
    for (j, tab) in tables.iter().enumerate() {
        for (x, cell) in tab.iter().enumerate() {
            v[stack_index(shape, j, x)] = Ext5::from_base(*cell);
        }
    }
    let vars = shape.stack_vars + shape.sel_bits;
    let masks: Vec<RoundMask> = (slot..slot + vars).map(|s| slot_mask(aux, s)).collect();
    let (inputs, rho, _) = prove_product_masked(t, vec![ct, v], &masks);
    for (i, (r, e)) in rho.iter().zip(&inputs.mask_evals).enumerate() {
        aux_claims.push(mask_claim(shape, slot + i, *r, *e));
    }
    let table_values: Vec<Ext5> = tables.iter().zip(&tvars).map(|(tab, n)| dsig_field::poly::mle_eval_base(tab, &rho[..*n])).collect();
    t.absorb_ext(b"adjoint-zk/tables", &table_values);
    let claims = table_claims(&rho, &tvars, &table_values, aux_claims);
    Ok((ZkAdjointProof { levels, inputs, table_values }, claims))
}

fn table_claims(rho: &[Ext5], tvars: &[usize], values: &[Ext5], aux_claims: Vec<(Vec<Ext5>, Ext5)>) -> ZkClaims {
    let mut tables: Vec<Vec<(Vec<Ext5>, Ext5)>> = tvars.iter().zip(values).map(|(n, v)| vec![(rho[..*n].to_vec(), *v)]).collect();
    tables.last_mut().expect("aux table").extend(aux_claims);
    ZkClaims { tables }
}

/// Verify a masked proof against the public inputs (the public segments, concatenated) and
/// outputs. On success returns the claims that must still be opened against `commitments`.
#[allow(clippy::too_many_arguments)]
pub fn verify_optic_adjoint_zk(
    hg: &OpenHypergraph,
    layout: &ZkLayout,
    shape: &ZkShape,
    public: &[Fp],
    outputs: &[Fp],
    commitments: &[Commitment],
    proof: &ZkAdjointProof,
    t: &mut Transcript,
) -> Result<ZkClaims, AdjointError> {
    let layers = layers_for_proof(hg)?;
    let tvars = shape.table_vars();
    if outputs.len() != hg.outputs.len()
        || commitments.len() != tvars.len()
        || proof.table_values.len() != tvars.len()
        || public.len() != layout.public().map(|s| s.1).sum::<usize>()
    {
        return Err(AdjointError::Shape);
    }
    bind_zk(hg, layout, commitments, outputs, public, t);
    let (c0, mut sigma) = output_cotangent(hg, outputs, t);
    let one = one_index(hg, shape);
    let mut c = c0;
    c.resize(one + 1, Ext5::ZERO);
    let mut slot = 0;
    let mut aux_claims = Vec::new();
    let mut next = proof.levels.iter();
    let mut li = 0;
    for l in (1..layers.depth()).rev() {
        let terms = pull_level(hg, layers.layer(l), &mut c);
        sigma -= terms.constant;
        if terms.bil.is_empty() {
            continue;
        }
        if shape.levels.get(li) != Some(&(l as u32, terms.bil.len())) {
            return Err(AdjointError::Shape);
        }
        let lp = next.next().ok_or(AdjointError::Shape)?;
        if lp.level != l as u32 {
            return Err(AdjointError::Shape);
        }
        let bil = with_dummies(hg, shape, li, terms.bil);
        let vars = bil.len().next_power_of_two().trailing_zeros() as usize;
        t.absorb_ext(b"adjoint-zk/h", &[lp.h]);
        let (rho, fin) = verify_product_masked(t, lp.h, &lp.sumcheck, vars, 3).ok_or(AdjointError::Shape)?;
        let eq = eq_table(&rho);
        let g_rho: Ext5 = bil.iter().zip(&eq).map(|((g, _, _), e)| *g * *e).sum();
        if fin != g_rho * lp.a * lp.b {
            return Err(AdjointError::Level { level: l as u32 });
        }
        for (i, (r, e)) in rho.iter().zip(&lp.sumcheck.mask_evals).enumerate() {
            aux_claims.push(mask_claim(shape, slot + i, *r, *e));
        }
        slot += vars;
        t.absorb_ext(b"adjoint-zk/ab", &[lp.a, lp.b]);
        let (l1, l2) = (t.challenge_ext(), t.challenge_ext());
        scatter(&mut c, &bil, &rho, l1, l2);
        unmask_h(&mut c, hg, shape, li);
        sigma = sigma - lp.h + l1 * lp.a + l2 * lp.b;
        li += 1;
    }
    if next.next().is_some() || li != shape.levels.len() {
        return Err(AdjointError::Shape);
    }
    let mut pub_vals = public.iter();
    for (off, len) in layout.public() {
        for i in off..off + len {
            sigma -= c[hg.inputs[i] as usize].mul_base(*pub_vals.next().ok_or(AdjointError::Shape)?);
        }
    }
    sigma -= c[one];
    let vars = shape.stack_vars + shape.sel_bits;
    let (rho, fin) = verify_product_masked(t, sigma, &proof.inputs, vars, 2).ok_or(AdjointError::Shape)?;
    let ct_rho: Ext5 = hidden_cells(hg, layout, shape)
        .map(|(j, x, w)| c[w] * dsig_field::poly::eq_at_index(&rho, stack_index(shape, j, x)))
        .sum();
    let (xs, sel) = rho.split_at(shape.stack_vars);
    let v_rho: Ext5 = proof
        .table_values
        .iter()
        .zip(&tvars)
        .enumerate()
        .map(|(j, (u, n))| dsig_field::poly::eq_at_index(sel, j) * *u * xs[*n..].iter().map(|r| Ext5::ONE - *r).product::<Ext5>())
        .sum();
    if fin != ct_rho * v_rho {
        return Err(AdjointError::Inputs);
    }
    for (i, (r, e)) in rho.iter().zip(&proof.inputs.mask_evals).enumerate() {
        aux_claims.push(mask_claim(shape, slot + i, *r, *e));
    }
    t.absorb_ext(b"adjoint-zk/tables", &proof.table_values);
    Ok(table_claims(&rho, &tvars, &proof.table_values, aux_claims))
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
            let (rounds, rho, finals) = prove_product(t, DEFAULT_ROUND_LABEL, vec![g, a, b], None);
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
        let (input_rounds, rho, finals) = prove_product(t, DEFAULT_ROUND_LABEL, vec![ct, v], None);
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
