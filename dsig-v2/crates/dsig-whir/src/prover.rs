//! Commitment and opening.

mod selector;

use std::sync::Arc;

use dsig_field::ext5::dot_base;
use dsig_field::poly::{fold, horner};
use dsig_field::sumcheck::quadratic_message;
use dsig_field::rng::XofRng;
use dsig_field::{Ext5, Fp, WordChannel, par};

use crate::domain::{
    bit_reverse, compress_folded_leaf, encode, encode_block, encode_blocks, fiber_base, fiber_point,
    into_fibers, mobius, mono_entries, mono_table, pow_point, zeta,
};
use crate::merkle::{TurboShake400, WhirHash, tree_from_leaves_with};
use crate::params::WhirParams;
use crate::proof::{Commitment, Opening, RoundProof, WhirError, WhirProof};
use crate::sumcheck::{
    add_base_pow_terms, add_ext_term, fold_coeffs, inner, powers_from_one, sumcheck_step,
};
use crate::verifier::{bind_statement, check_grinding, claim_point, draw_exts, find_grinding_nonce, sample_queries};
use crate::zk::Blinding;

/// Everything the prover keeps between [`commit`] and [`open`]. With zero knowledge, open a
/// given state at most once: the blinding covers one opening.
pub struct ProverState<H: WhirHash = TurboShake400> {
    pub(crate) params: WhirParams,
    pub(crate) commitment: Commitment<H>,
    /// Monomial coefficients `c_f || B` of the committed polynomial.
    coeffs: Vec<Fp>,
    initial: Initial,
    blinding: Option<Blinding>,
    pub(crate) tree: H::Tree,
}

#[derive(Clone)]
enum Initial {
    Stored { leaves: Vec<Fp>, masks: Vec<Ext5> },
    Streamed(FirstBlocks),
}

/// The low k bits of a bit-reversed code index select the value within
/// its fiber. Dropping them gives the bit-reversed index of the mask at
/// the same fiber. Thus one base block and one mask block can be consumed
/// together when their block counts agree.
#[derive(Clone, Copy)]
struct FirstBlocks {
    log: usize,
    k: usize,
    count: usize,
    per_block: usize,
}

impl FirstBlocks {
    fn plan(dim: usize, mask_dim: usize, log: usize, k: usize) -> Option<Self> {
        let (block, s) = encode_blocks(dim, log);
        let (per_block, mask_s) = encode_blocks(mask_dim, log - k);
        (s == mask_s && block == per_block << k).then_some(Self { log, k, count: 1 << s, per_block })
    }

    fn encode(self, b: usize, coeffs: &[Fp], blind: &Blinding) -> (Vec<Fp>, Vec<Ext5>) {
        let mut base = encode_block(coeffs, self.log, b, false);
        let mask = encode_block(&blind.mask, self.log - self.k, b, false);
        // Only the within-fiber permutation is needed. The caller scatters
        // the digest instead of permuting a full vector of field values.
        crate::domain::order_fiber_values(&mut base, self.k);
        (base, mask)
    }

    fn commit<H: WhirHash>(self, coeffs: &[Fp], blind: &Blinding) -> H::Tree {
        let bits = self.log - self.k;
        let leaves = 1 << bits;
        let mut nodes = vec![H::zero(); 2 * leaves];
        let wave = par::threads().min(self.count);
        for start in (0..self.count).step_by(wave) {
            let chunks = par::map_range(wave.min(self.count - start), 1, |i| {
                let b = start + i;
                let (base, mask) = self.encode(b, coeffs, blind);
                base.chunks_exact(1 << self.k).zip(mask).enumerate().map(|(t, (fiber, m))| {
                    let j = bit_reverse(b * self.per_block + t, bits);
                    H::leaf0(Some(&blind.tree_nonce), Some(&blind.salts[j]), fiber, Some(m))
                }).collect::<Vec<_>>()
            });
            for (i, chunk) in chunks.into_iter().enumerate() {
                for (t, digest) in chunk.into_iter().enumerate() {
                    let j = bit_reverse((start + i) * self.per_block + t, bits);
                    nodes[leaves + j] = digest;
                }
            }
        }
        H::tree_from_heap_nodes(nodes)
    }

    fn open<H: WhirHash>(self, coeffs: &[Fp], blind: &Blinding, queries: &[usize], out: &mut Opening<H>) {
        let width = 1 << self.k;
        let mut positions: Vec<_> = queries.iter().enumerate()
            .map(|(i, &q)| (bit_reverse(q, self.log - self.k), i)).collect();
        positions.sort_unstable();
        out.base.resize(queries.len() * width, Fp::ZERO);
        out.ext.resize(queries.len(), Ext5::ZERO);
        out.salts.extend(queries.iter().map(|&q| blind.salts[q]));
        for group in positions.chunk_by(|a, b| a.0 / self.per_block == b.0 / self.per_block) {
            let (base, mask) = self.encode(group[0].0 / self.per_block, coeffs, blind);
            for &(position, i) in group {
                let t = position % self.per_block;
                out.base[i * width..(i + 1) * width].copy_from_slice(&base[t * width..(t + 1) * width]);
                out.ext[i] = mask[t];
            }
        }
    }
}

impl<H: WhirHash> ProverState<H> {
    pub fn commitment(&self) -> &Commitment<H> {
        &self.commitment
    }

    /// Reopen a public checkpoint by reference. Keep the coefficients for
    /// future batches without cloning the tree or the encoded leaves.
    /// A hiding commitment must instead go through consuming [`open`].
    pub fn open_transparent<T: WordChannel>(
        &self, claims: &[(Vec<Ext5>, Ext5)], t: &mut T,
    ) -> Result<WhirProof<H>, WhirError> {
        if self.blinding.is_some() || self.params.zk() {
            return Err(WhirError::Shape);
        }
        bind_statement(&self.params, &self.commitment, claims, t)?;
        let start = round0_with_coeffs(&self.params, &self.coeffs, None, claims, t);
        finish_open(self, start, t)
    }

    /// A second handle on a transparent (non-zero-knowledge) commitment, so a commitment made
    /// once (a published weight checkpoint) can be opened again at new points without
    /// re-encoding. `None` with zero knowledge: a blinded state covers exactly one opening.
    pub fn try_clone_transparent(&self) -> Option<ProverState<H>> {
        if self.blinding.is_some() {
            return None;
        }
        Some(ProverState {
            params: self.params.clone(),
            commitment: self.commitment,
            coeffs: self.coeffs.clone(),
            initial: self.initial.clone(),
            blinding: None,
            tree: self.tree.clone(),
        })
    }
}

/// Commit using fresh OS entropy (`XofRng::from_os()`) for zero-knowledge blinding.
pub fn commit_os(params: &WhirParams, evals: &[Fp]) -> Result<(Commitment, ProverState), std::io::Error> {
    let mut rng = XofRng::from_os()?;
    Ok(commit(params, evals, &mut rng))
}

/// Commit to the multilinear polynomial with hypercube evaluations `evals` (length
/// `2^num_vars`, little-endian variables). `rng` supplies the blinding in zero-knowledge mode.
pub fn commit(params: &WhirParams, evals: &[Fp], rng: &mut XofRng) -> (Commitment, ProverState) {
    commit_with::<TurboShake400>(params, evals, rng)
}

/// [`commit`] in hash mode `H`.
pub fn commit_with<H: WhirHash>(params: &WhirParams, evals: &[Fp], rng: &mut XofRng) -> (Commitment<H>, ProverState<H>) {
    commit_inner(params, evals.to_vec(), rng, true)
}

/// Like [`commit`], reusing the table allocation for monomial coefficients.
pub fn commit_owned(params: &WhirParams, evals: Vec<Fp>, rng: &mut XofRng) -> (Commitment, ProverState) {
    commit_inner(params, evals, rng, true)
}

fn commit_inner<H: WhirHash>(
    params: &WhirParams, mut coeffs: Vec<Fp>, rng: &mut XofRng, stream: bool,
) -> (Commitment<H>, ProverState<H>) {
    let s = &params.schedule;
    assert_eq!(coeffs.len(), 1 << params.num_vars(), "evaluation table length");
    let r0 = s.rounds[0];
    mobius(&mut coeffs);
    let fibers = r0.fibers();
    let blinding = params.zk().then(|| Blinding::sample(rng, s.blind_cells, s.mask_dim, fibers));
    if let Some(b) = &blinding {
        coeffs.extend_from_slice(&b.blinders);
    }
    debug_assert_eq!(coeffs.len(), r0.dim);
    // A one-shot hiding commitment with many more blocks than queries
    // can regenerate the touched blocks cheaply. Keep dense and reusable
    // transparent tables materialized.
    let blocks = blinding.as_ref().and_then(|b| {
        FirstBlocks::plan(coeffs.len(), b.mask.len(), r0.log_domain, r0.fold_vars)
            .filter(|plan| stream && plan.count >= r0.queries.saturating_mul(4))
            .map(|plan| (plan, b))
    });
    let (initial, tree) = if let Some((plan, blind)) = blocks {
        (Initial::Streamed(plan), plan.commit::<H>(&coeffs, blind))
    } else {
        let leaves = into_fibers(encode(&coeffs, r0.log_domain), r0.fold_vars);
        let mask_values = match &blinding {
            Some(b) => {
                let log = r0.log_domain - r0.fold_vars;
                let code = encode(&b.mask, log);
                par::map_range(fibers, 1 << 12, |j| code[bit_reverse(j, log)])
            }
            None => Vec::new(),
        };
        let width = 1 << r0.fold_vars;
        let tree = tree_from_leaves_with::<H>(fibers, |j| {
            let values = &leaves[j * width..(j + 1) * width];
            match &blinding {
                Some(b) => H::leaf0(Some(&b.tree_nonce), Some(&b.salts[j]), values, Some(mask_values[j])),
                None => H::leaf0(None, None, values, None),
            }
        });
        (Initial::Stored { leaves, masks: mask_values }, tree)
    };
    let commitment = Commitment { root: H::root(&tree), tree_nonce: blinding.as_ref().map(|b| b.tree_nonce) };
    let state = ProverState { params: params.clone(), commitment, coeffs, initial, blinding, tree };
    (commitment, state)
}

/// `out[t] = sum_h mono[h] c[t + 2^k h]`: the `k`-variate residue, monomial coefficients, over
/// the nonzero monomials `(h, mono[h])` of [`mono_entries`].
pub(crate) fn residue(coeffs: &[Fp], k: usize, mono: &[(usize, Ext5)]) -> Vec<Ext5> {
    let width = 1usize << k;
    let block = 4096usize;
    let parts = par::map_range(mono.len().div_ceil(block), 1, |ci| {
        let mut out = vec![Ext5::ZERO; width];
        let end = ((ci + 1) * block).min(mono.len());
        // One accumulator per block. Reduce every 64 products of two values
        // below 2^61 per limb so the sum still fits in a u128.
        let mut acc = vec![[0u128; 5]; width];
        for (i, batch) in mono[ci * block..end].chunks(64).enumerate() {
            if i != 0 {
                acc.fill([0; 5]);
            }
            for &(h, w) in batch {
                let m = w.0.map(|x| x.value() as u128);
                for (t, a) in acc.iter_mut().enumerate() {
                    if let Some(c) = coeffs.get(t + width * h) {
                        let cv = c.value() as u128;
                        for (al, ml) in a.iter_mut().zip(&m) {
                            *al += ml * cv;
                        }
                    }
                }
            }
            for (o, a) in out.iter_mut().zip(&acc) {
                *o += Ext5(a.map(Fp::from_u128));
            }
        }
        out
    });
    parts.into_iter().fold(vec![Ext5::ZERO; width], |mut s, p| {
        s.iter_mut().zip(&p).for_each(|(a, b)| *a += *b);
        s
    })
}

/// `sum_i c_i x^i` at every point: shared parallel chunks, recombined with `x^(chunk start)`.
pub(crate) fn eval_base_polys(coeffs: &[Fp], xs: &[Ext5]) -> Vec<Ext5> {
    let chunk = 1usize << 14;
    let parts = par::map_range(coeffs.len().div_ceil(chunk), 1, |k| {
        let end = ((k + 1) * chunk).min(coeffs.len());
        xs.iter()
            .map(|&x| coeffs[k * chunk..end].iter().rev().fold(Ext5::ZERO, |acc, c| acc * x + *c))
            .collect::<Vec<_>>()
    });
    let steps: Vec<Ext5> = xs.iter().map(|x| x.pow(chunk as u64)).collect();
    parts.iter().rev().fold(vec![Ext5::ZERO; xs.len()], |mut acc, part| {
        for ((a, step), p) in acc.iter_mut().zip(&steps).zip(part) {
            *a = *a * *step + *p;
        }
        acc
    })
}

pub(crate) fn padded_zeta(coeffs: &[Ext5], vars: usize) -> Vec<Ext5> {
    let mut v = vec![Ext5::ZERO; 1 << vars];
    v[..coeffs.len()].copy_from_slice(coeffs);
    zeta(&mut v);
    v
}

/// A later round's oracle, kept as its coefficients and its Merkle tree. The codeword is
/// recomputed block by block ([`encode_block`]) to hash it and to read the cells a query needs,
/// so at most a wave of blocks is held at once ([`Streamed::wave`]); a round whose codeword is a
/// single block holds that block, the whole (small) codeword.
pub(crate) struct Streamed<H: WhirHash = TurboShake400> {
    // The prover reads this same allocation until its first fold. Later
    // queries regenerate the original fibers from this handle.
    coef: Arc<Vec<Ext5>>,
    log_domain: usize,
    fold_vars: usize,
    pub(crate) tree: H::Tree,
}

impl<H: WhirHash> Streamed<H> {
    /// Blocks of the codeword computed together. With many small blocks (at least 8 per thread)
    /// a wave of one block per thread runs in parallel, each NTT on one thread, holding at most an
    /// eighth of the codeword; otherwise blocks go one at a time with their NTT split across
    /// threads.
    fn wave(blocks: usize) -> usize {
        let t = par::threads();
        if blocks >= 8 * t { t } else { 1 }
    }

    /// `f(b, block b of the codeword)` for every `b` in `which`, in order, a wave at a time.
    fn for_blocks<R: Send>(&self, which: &[usize], f: impl Fn(usize, &[Ext5]) -> R + Sync) -> Vec<R> {
        let (_, s) = encode_blocks(self.coef.len(), self.log_domain);
        let wave = Self::wave(1 << s);
        let mut out = Vec::with_capacity(which.len());
        for part in which.chunks(wave) {
            if wave == 1 {
                out.push(f(part[0], &encode_block(&self.coef, self.log_domain, part[0], true)));
            } else {
                out.extend(par::map_range(part.len(), 1, |i| f(part[i], &encode_block(&self.coef, self.log_domain, part[i], false))));
            }
        }
        out
    }

    /// Hash every fiber, `fiber j = code[bitrev(j) 2^k + bitrev(x)]` for `x < 2^k` (the
    /// [`crate::domain::to_fibers`] order), a few blocks of the codeword at a time, writing leaf
    /// digests directly into the heap tree buffer with zero per-leaf allocations.
    pub(crate) fn new(coef: Arc<Vec<Ext5>>, log_domain: usize, fold_vars: usize) -> Self {
        let (block, s) = encode_blocks(coef.len(), log_domain);
        let width = 1usize << fold_vars;
        assert!(block % width == 0, "a block holds whole fibers");
        let bits = log_domain - fold_vars;
        let num_leaves = 1usize << bits;
        let fibers_per_block = block / width;
        let bitrev_x: Vec<usize> = (0..width).map(|x| bit_reverse(x, fold_vars)).collect();
        let wave = Self::wave(1 << s);
        let mut nodes: Vec<H::Digest> = vec![H::zero(); 2 * num_leaves];
        let leaf_base_ptr = nodes[num_leaves..].as_mut_ptr() as usize;
        let blocks_total = 1usize << s;
        for b_start in (0..blocks_total).step_by(wave) {
            let b_end = (b_start + wave).min(blocks_total);
            if wave == 1 {
                let blk = encode_block(&coef, log_domain, b_start, true);
                let out_leaf_digests = par::map_range(fibers_per_block, 256, |t| {
                    let idx = bit_reverse((b_start * block + t * width) >> fold_vars, bits);
                    (idx, H::leaf_ext_iter(width, |x| blk[t * width + bitrev_x[x]]))
                });
                for (idx, d) in out_leaf_digests {
                    nodes[num_leaves + idx] = d;
                }
            } else {
                par::for_each_worker(b_end - b_start, |off| {
                    let b = b_start + off;
                    let blk = encode_block(&coef, log_domain, b, false);
                    for t in 0..fibers_per_block {
                        let idx = bit_reverse((b * block + t * width) >> fold_vars, bits);
                        let d = H::leaf_ext_iter(width, |x| blk[t * width + bitrev_x[x]]);
                        // SAFETY: `(b, t)` maps bijectively to `idx in 0..num_leaves` across
                        // all blocks in the wave, so each worker writes strictly disjoint slots.
                        unsafe { *(leaf_base_ptr as *mut H::Digest).add(idx) = d };
                    }
                });
            }
        }
        let tree = H::tree_from_heap_nodes(nodes);
        Self { coef, log_domain, fold_vars, tree }
    }

    /// The codeword's cells (bit-reversed order) at `positions`, computing each block that holds
    /// one of them once.
    pub(crate) fn cells(&self, positions: &[usize]) -> Vec<Ext5> {
        let (block, _) = encode_blocks(self.coef.len(), self.log_domain);
        let mut order: Vec<usize> = (0..positions.len()).collect();
        order.sort_unstable_by_key(|&i| positions[i]);
        let mut needed: Vec<usize> = order.iter().map(|&i| positions[i] / block).collect();
        needed.dedup();
        let found = self.for_blocks(&needed, |b, blk| {
            // The requests in block `b` are a run of `order`, found by binary search.
            let lo = order.partition_point(|&i| positions[i] / block < b);
            let hi = order.partition_point(|&i| positions[i] / block <= b);
            order[lo..hi].iter().map(|&i| (i, blk[positions[i] % block])).collect::<Vec<_>>()
        });
        let mut out = vec![Ext5::ZERO; positions.len()];
        for (i, v) in found.into_iter().flatten() {
            out[i] = v;
        }
        out
    }

    pub(crate) fn open_slice(&self, queries: &[usize]) -> Opening<H> {
        let (k, bits) = (self.fold_vars, self.log_domain - self.fold_vars);
        let positions: Vec<usize> =
            queries.iter().flat_map(|&q| (0..1usize << k).map(move |x| (bit_reverse(q, bits) << k) | bit_reverse(x, k))).collect();
        Opening { siblings: H::open(&self.tree, queries), ext: self.cells(&positions), ..Opening::default() }
    }

    fn open(&self, queries: &[usize]) -> Opening<H> {
        self.open_slice(queries)
    }

    /// Open `queries` with leaf syndrome compression (`Fold(leaf, r) = y` known from `final_poly`):
    /// omits the canonical nonzero pivot `Ext5` from each queried leaf (`2^k - 1` elements per leaf).
    pub(crate) fn open_compressed(&self, queries: &[usize], r: &[Ext5]) -> Opening<H> {
        let (k, bits) = (self.fold_vars, self.log_domain - self.fold_vars);
        let width = 1usize << k;
        let positions: Vec<usize> =
            queries.iter().flat_map(|&q| (0..width).map(move |x| (bit_reverse(q, bits) << k) | bit_reverse(x, k))).collect();
        let full = self.cells(&positions);
        let mut ext = Vec::with_capacity(queries.len() * (width - 1));
        for (idx, &q) in queries.iter().enumerate() {
            let (x0, zeta) = fiber_base(self.log_domain, k, q);
            compress_folded_leaf(&full[idx * width..(idx + 1) * width], x0, zeta, r, &mut ext);
        }
        Opening { siblings: H::open(&self.tree, queries), ext, ..Opening::default() }
    }
}

impl<H: WhirHash> ProverState<H> {
    /// Open the committed oracle at the fibers `queries`.
    pub(crate) fn open_fibers(&self, queries: &[usize]) -> Opening<H> {
        let width = 1 << self.params.schedule.rounds[0].fold_vars;
        let mut o = Opening { siblings: H::open(&self.tree, queries), ..Opening::default() };
        match &self.initial {
            Initial::Streamed(plan) => plan.open(&self.coeffs, self.blinding.as_ref().unwrap(), queries, &mut o),
            Initial::Stored { leaves, masks } => {
                for &q in queries {
                    o.base.extend_from_slice(&leaves[q * width..(q + 1) * width]);
                    if let Some(b) = &self.blinding {
                        o.ext.push(masks[q]);
                        o.salts.push(b.salts[q]);
                    }
                }
            }
        }
        o
    }
}

/// The opening's round 0 after the statement is bound: out-of-domain answers, the `k0`
/// sumcheck rounds, and in zero-knowledge mode the mask claim and line. Leaves the folded
/// polynomial `g` (monomial coefficients and hypercube values), its weights and the running
/// claim. Shared by [`open`] and [`crate::pair::open_pair`].
pub(crate) struct Round0<H: WhirHash = TurboShake400> {
    pub ood: Vec<Ext5>,
    pub first: RoundProof<H>,
    pub coef: Vec<Ext5>,
    pub hyp: Vec<Ext5>,
    pub w: Vec<Ext5>,
    pub sigma: Ext5,
    /// The `k0` sumcheck challenges and, with zero knowledge, the mask-line challenge.
    pub r: Vec<Ext5>,
    pub beta: Option<Ext5>,
    /// The Round-0 weight terms (`claims` then `ood`, weighted by powers of `gamma`).
    pub terms: Vec<crate::sumcheck::Term>,
}

pub(crate) fn round0<T: WordChannel, H: WhirHash>(params: &WhirParams, state: &mut ProverState<H>, claims: &[(Vec<Ext5>, Ext5)], t: &mut T) -> Round0<H> {
    let mask = state.blinding.as_ref().map(|b| b.mask.as_slice());
    let result = round0_with_coeffs(params, &state.coeffs, mask, claims, t);
    if matches!(state.initial, Initial::Stored { .. }) {
        state.coeffs = Vec::new();
    }
    result
}

pub(crate) fn round0_with_coeffs<T: WordChannel, H: WhirHash>(
    params: &WhirParams,
    coeffs: &[Fp],
    mask: Option<&[Ext5]>,
    claims: &[(Vec<Ext5>, Ext5)],
    t: &mut T,
) -> Round0<H> {
    let s = &params.schedule;
    let m = s.vars;
    let r0 = s.rounds[0];
    let k0 = r0.fold_vars;
    let omegas = draw_exts(t, s.ood0);
    let ood = eval_base_polys(coeffs, &omegas);
    t.absorb_field(b"whir/ood", &ood);
    let gamma = t.challenge::<Ext5>();

    // Initial weight terms: claims, then out-of-domain points.
    let mut points: Vec<Vec<Ext5>> = claims.iter().map(|(z, _)| claim_point(z, m)).collect();
    points.extend(omegas.iter().map(|w| pow_point(*w, m)));
    let values: Vec<Ext5> = claims.iter().map(|c| c.1).chain(ood.iter().copied()).collect();
    let coefs: Vec<Ext5> = core::iter::successors(Some(Ext5::ONE), |g| Some(*g * gamma)).take(points.len()).collect();
    let mut sigma: Ext5 = coefs.iter().zip(&values).map(|(c, v)| *c * *v).sum();

    // Round 0 sumcheck, term by term on the k0-variate residues.
    let mono_len = r0.dim.div_ceil(1 << k0);
    let selectors = selector::Selectors::prepare(coeffs, k0, claims);
    let mut tables: Vec<(Vec<Ext5>, Vec<Ext5>)> = par::map_range(points.len(), 4, |j| {
        let p = &points[j];
        let mut res = match &selectors {
            Some(slots) if j < claims.len() => slots.residue(p, k0),
            _ => residue(coeffs, k0, &mono_entries(&p[k0..], mono_len)),
        };
        zeta(&mut res);
        (res, dsig_field::poly::eq_table(&p[..k0]))
    });
    drop(selectors);
    let mut first = RoundProof { sumcheck: Vec::new(), mask_claim: None, next_root: None, next_ood: Vec::new(), opening: Opening::default() };
    let mut r_round = Vec::with_capacity(k0);
    for _ in 0..k0 {
        let messages = par::map_range(tables.len(), 16, |j| {
            let [a, b] = quadratic_message(&tables[j].0, &tables[j].1);
            [coefs[j] * a, coefs[j] * b]
        });
        let mut msg = [Ext5::ZERO; 2];
        for m in messages {
            msg[0] += m[0];
            msg[1] += m[1];
        }
        let (r, next) = sumcheck_step(t, sigma, msg);
        first.sumcheck.push(msg);
        sigma = next;
        r_round.push(r);
        par::for_each_chunk_mut(&mut tables, 16, |_, part| {
            for (tz, te) in part {
                *tz = fold(tz, r);
                *te = fold(te, r);
            }
        });
    }
    let mono_r = mono_table(&r_round, 1 << k0);
    let rem0 = m - k0;
    let mut coef: Vec<Ext5> = par::map_range(mono_len, 1 << 10, |h| {
        let lo = h << k0;
        let hi = (lo + (1 << k0)).min(coeffs.len());
        dot_base(&mono_r[..hi - lo], &coeffs[lo..hi])
    });
    let mut w = vec![Ext5::ZERO; 1 << rem0];
    for ((p, c), (_, te)) in points.iter().zip(&coefs).zip(&tables) {
        add_ext_term(&mut w, *c * te[0], &p[k0..]);
    }
    let mut beta_used = None;
    if let Some(mask_slice) = mask {
        let mu = inner(&padded_zeta(mask_slice, rem0), &w);
        t.absorb_field(b"whir/mask", &[mu]);
        let beta = t.challenge::<Ext5>();
        first.mask_claim = Some(mu);
        coef.iter_mut().zip(mask_slice).for_each(|(c, r)| *c += beta * *r);
        sigma += beta * mu;
        beta_used = Some(beta);
    }
    let hyp = padded_zeta(&coef, rem0);
    let terms = points
        .into_iter()
        .zip(coefs)
        .map(|(point, coef)| crate::sumcheck::Term { coef, offset: 0, point })
        .collect();
    Round0 { ood, first, coef, hyp, w, sigma, r: r_round, beta: beta_used, terms }
}

/// Prove `f(point_i) = value_i` for every claim on the committed polynomial. Consumes `state`
/// by value (`ProverState` is deliberately `!Clone`) so a zero-knowledge mask `R` can NEVER be
/// opened twice under distinct challenges `(beta - beta') R`.
pub fn open<T: WordChannel, H: WhirHash>(
    params: &WhirParams,
    mut state: ProverState<H>,
    claims: &[(Vec<Ext5>, Ext5)],
    transcript: &mut T,
) -> Result<WhirProof<H>, WhirError> {
    if *params != state.params {
        return Err(WhirError::Shape);
    }
    let t = transcript;
    bind_statement(params, &state.commitment, claims, t)?;
    let start = round0(params, &mut state, claims, t);
    finish_open(&state, start, t)
}

fn finish_open<T: WordChannel, H: WhirHash>(
    state: &ProverState<H>, start: Round0<H>, t: &mut T,
) -> Result<WhirProof<H>, WhirError> {
    let beta = start.beta;
    finish_rounds(
        &state.params.schedule,
        start,
        &|queries| state.open_fibers(queries),
        &|spec, opening, queries, r| crate::verifier::fold_opened(spec, opening, queries, r, beta),
        t,
    )
}

/// Every round of an opening after its statement has become one weighted claim `start`.
///
/// `open0` opens the committed oracle at fibers and `fold0` folds the opened fibers by round 0's
/// challenges, as the verifier will. When `start.r` is empty, round 0's sumcheck has not run and
/// runs here on `start.hyp` and `start.w` like every later round's (a lifted opening,
/// [`crate::lift`]); otherwise `start` is the state after it.
pub(crate) fn finish_rounds<T: WordChannel, H: WhirHash>(
    s: &crate::schedule::Schedule,
    start: Round0<H>,
    open0: &dyn Fn(&[usize]) -> Opening<H>,
    fold0: &dyn Fn(crate::schedule::RoundSpec, &Opening<H>, &[usize], &[Ext5]) -> Vec<Ext5>,
    t: &mut T,
) -> Result<WhirProof<H>, WhirError> {
    let rounds = &s.rounds;
    let Round0 { ood, first, coef, mut hyp, mut w, mut sigma, r: r0_chal, .. } = start;
    let mut coef = Arc::new(coef);
    let mut proofs = Vec::with_capacity(rounds.len());
    let mut pow_nonces = Vec::new();
    let mut later: Option<Streamed<H>> = None;
    let mut pending = Some(first);
    for (i, spec) in rounds.iter().enumerate() {
        let mut rp = pending.take().unwrap_or(RoundProof {
            sumcheck: Vec::new(),
            mask_claim: None,
            next_root: None,
            next_ood: Vec::new(),
            opening: Opening::default(),
        });
        let mut r_round = if i == 0 { r0_chal.clone() } else { Vec::with_capacity(spec.fold_vars) };
        if r_round.is_empty() {
            for _ in 0..spec.fold_vars {
                let msg = quadratic_message(&hyp, &w);
                let (r, next) = sumcheck_step(t, sigma, msg);
                rp.sumcheck.push(msg);
                sigma = next;
                r_round.push(r);
                hyp = fold(&hyp, r);
                w = fold(&w, r);
                coef = Arc::new(fold_coeffs(&coef, r));
            }
        }
        if i + 1 < rounds.len() {
            let next = rounds[i + 1];
            let streamed = Streamed::<H>::new(Arc::clone(&coef), next.log_domain, next.fold_vars);
            let root: H::Digest = H::root(&streamed.tree);
            t.absorb_bytes(b"whir/root", root.as_ref());
            rp.next_root = Some(root);
            let omegas = draw_exts(t, spec.ood_next);
            rp.next_ood = omegas.iter().map(|x| horner(&coef, *x)).collect();
            t.absorb_field(b"whir/ood", &rp.next_ood);
            let nonce = find_grinding_nonce(t, spec);
            check_grinding(t, spec, nonce, i).expect("the nonce was found from this state");
            pow_nonces.extend(nonce);
            let queries = sample_queries(t, spec);
            rp.opening = match &later {
                None => open0(&queries),
                Some(streamed) => streamed.open(&queries),
            };
            let ys: Vec<Fp> = queries.iter().map(|&q| fiber_point(spec.log_domain, spec.fold_vars, q)).collect();
            let shift = match &later {
                None => fold0(*spec, &rp.opening, &queries, &r_round),
                Some(_) => crate::verifier::fold_opened(*spec, &rp.opening, &queries, &r_round, None),
            };
            let gamma = t.challenge::<Ext5>();
            let cs = powers_from_one(gamma, omegas.len() + ys.len());
            sigma += cs.iter().zip(rp.next_ood.iter().chain(&shift)).map(|(c, v)| *c * *v).sum::<Ext5>();
            let rem = w.len().trailing_zeros() as usize;
            for (c, x) in cs.iter().zip(&omegas) {
                add_ext_term(&mut w, *c, &pow_point(*x, rem));
            }
            add_base_pow_terms(&mut w, &cs[omegas.len()..], &ys);
            later = Some(streamed);
        } else {
            t.absorb_field(b"whir/final", &coef);
            let nonce = find_grinding_nonce(t, spec);
            check_grinding(t, spec, nonce, i).expect("the nonce was found from this state");
            pow_nonces.extend(nonce);
            let queries = sample_queries(t, spec);
            rp.opening = match &later {
                Some(streamed) if H::COMPRESSED_FINAL_LEAVES => streamed.open_compressed(&queries, &r_round),
                Some(streamed) => streamed.open(&queries),
                None => open0(&queries),
            };
        }
        proofs.push(rp);
    }
    debug_assert_eq!(coef.len(), s.final_dim);
    Ok(WhirProof { ood, rounds: proofs, final_poly: Arc::unwrap_or_clone(coef), pow_nonces })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::merkle::{MerkleTree, hash_leaf0, hash_leaves};
    use crate::verify;
    use dsig_field::Transcript;

    #[test]
    fn residue_matches_direct_sum_across_reductions_and_blocks() {
        let mut rng = XofRng::from_seed([37; 32]);
        let k = 3;
        let width = 1 << k;
        // Partial last coefficient row, full and partial reductions, sparse indices.
        let coeffs: Vec<_> = (0..width * 4101 - 3).map(|_| rng.fp()).collect();
        let mono: Vec<_> = (0..4101).map(|i| (i, rng.ext5())).collect();
        for stride in [1, 3, 64] {
            let terms: Vec<_> = mono.iter().step_by(stride).copied().collect();
            let mut want = vec![Ext5::ZERO; width];
            for &(h, w) in &terms {
                for (x, &c) in want.iter_mut().zip(&coeffs[h * width..]) {
                    *x += w.mul_base(c);
                }
            }
            assert_eq!(residue(&coeffs, k, &terms), want);
        }
    }

    #[test]
    fn transparent_reopening_matches_consuming_and_refuses_hiding() {
        let mut rng = XofRng::from_seed([87; 32]);
        let evals: Vec<_> = (0..1 << 12).map(|_| rng.fp()).collect();
        let params = WhirParams::new(12, false).unwrap();
        let (root, st) = commit_owned(&params, evals.clone(), &mut rng);
        let (_, hiding) = commit(&WhirParams::new(12, true).unwrap(), &evals, &mut rng);
        for _ in 0..2 {
            let z: Vec<_> = (0..12).map(|_| rng.ext5()).collect();
            let v = dsig_field::poly::mle_eval_base(&evals, &z);
            let claims = [(z, v)];
            let tr = || Transcript::new(b"reopen");
            assert_eq!(hiding.open_transparent(&claims, &mut tr()), Err(WhirError::Shape));
            let proof = st.open_transparent(&claims, &mut tr()).unwrap();
            let (_, other) = commit(&params, &evals, &mut rng);
            assert_eq!(open(&params, other, &claims, &mut tr()).unwrap(), proof);
            verify(&params, &root, &claims, &proof, &mut tr()).unwrap();
        }
    }

    #[test]
    fn hiding_commitment_streams_the_same_fibers() {
        use crate::evm::{EvmProfile, EvmTier};
        let profile = EvmProfile { tier: EvmTier::Johnson128, num_vars: 10, zk: true };
        let p = WhirParams::with_plan_domains_grinding(
            profile.config(), vec![19, 18], vec![5, 2], profile.tier.grind_bits(),
        ).unwrap();
        let mut rng = XofRng::from_seed([21; 32]);
        let evals: Vec<_> = (0..1 << 10).map(|_| rng.fp()).collect();
        let generate = |stream| commit_inner::<crate::merkle::Keccak256>(
            &p, evals.clone(), &mut XofRng::from_seed([42; 32]), stream,
        );
        let (root, stored) = generate(false);
        let (other, streamed) = generate(true);
        assert!(matches!(streamed.initial, Initial::Streamed(_)));
        assert_eq!(root, other);
        let end = p.schedule.rounds[0].fibers() - 1;
        // Include both ends, adjacent leaves and queries in the same NTT block.
        let queries = [0, 1, 2, end / 2 + 1, end - 1, end];
        assert_eq!(stored.open_fibers(&queries), streamed.open_fibers(&queries));
    }

    /// A committed word far from the code: half the initial fibers replaced by noise, the tree
    /// rebuilt over them, everything else honest. The shift queries land on corrupted fibers.
    #[test]
    fn far_from_code_word_is_rejected() {
        for zk in [false, true] {
            let params = WhirParams::new(10, zk).unwrap();
            let mut rng = XofRng::from_seed([4; 32]);
            let evals: Vec<Fp> = (0..1 << 10).map(|_| rng.fp()).collect();
            let (_, mut st) = commit_inner::<TurboShake400>(&params, evals.clone(), &mut rng, false);
            let Initial::Stored { leaves, masks } = &mut st.initial else { unreachable!() };
            let r0 = params.schedule.rounds[0];
            let width = 1 << r0.fold_vars;
            for j in (0..r0.fibers()).step_by(2) {
                for v in &mut leaves[j * width..(j + 1) * width] {
                    *v = rng.fp();
                }
            }
            let digests = hash_leaves(r0.fibers(), |j| {
                let values = &leaves[j * width..(j + 1) * width];
                match &st.blinding {
                    Some(b) => hash_leaf0(Some(&b.tree_nonce), Some(&b.salts[j]), values, Some(masks[j])),
                    None => hash_leaf0(None, None, values, None),
                }
            });
            st.tree = MerkleTree::new(digests);
            st.commitment.root = st.tree.root();
            let z: Vec<Ext5> = (0..10).map(|_| rng.ext5()).collect();
            let v = dsig_field::poly::mle_eval_base(&evals, &z);
            let claims = vec![(z, v)];
            let commitment = st.commitment;
            let proof = open(&params, st, &claims, &mut Transcript::new(b"far")).unwrap();
            let got = verify(&params, &commitment, &claims, &proof, &mut Transcript::new(b"far"));
            assert!(got.is_err(), "zk={zk}: {got:?}");
        }
    }
}
