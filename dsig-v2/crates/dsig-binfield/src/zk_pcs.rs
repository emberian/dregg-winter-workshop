//! Hiding commitment to a `BinExt`-valued multilinear with zero-knowledge linear-query openings:
//! the zero-knowledge BaseFold of Diamond \[Dia25, Cons. 4.1\], batched as in \[Binius64, §7.2\].
//!
//! # Construction
//!
//! The message is `M : {0, 1}^l -> K` (`K = BinExt`). Following `crate::pcs`, a multilinear is
//! encoded by evaluating its monomial coefficients, read as Lin–Chung–Han novel-basis
//! coefficients, with the additive NTT, and BaseFold folds hypercube values and codewords in
//! lockstep. The commitment works on `v = l + 1` variables:
//!
//! * `P'` has the monomial coefficients of `M` in positions `< 2^l` and `kappa` uniform **pads**
//!   in positions `2^l, ..., 2^l + kappa - 1` (monomials containing the top variable), so
//!   `P'(x, 0) = M(x)`. In the novel basis `X_(2^l + j) = W_l X_j`, and the evaluation domain is
//!   the affine subspace `X^(d0) + span(1, X, ..., X^(d0 - 1))` of `GF(2^64)`, disjoint from the
//!   zero set `span(1, ..., X^(l-1))` of `W_l`; hence for every set of at most `kappa` distinct
//!   domain points the pads map bijectively onto the codeword's values there \[Dia25, Lemma 4.4\].
//!   `kappa = queries * 2^fold_0`, every symbol the query phase can open at the first stage.
//! * `P''` (the **mask**) has `2^l + kappa` uniform monomial coefficients in the same positions.
//! * One Merkle tree commits, per fiber of `2^fold_0` positions, the fibers of `Enc(P')` and
//!   `Enc(P'')` and a uniform salt.
//!
//! An opening of linear queries `<M, T_j> = s_j` (`T_j : {0, 1}^l -> K`) draws `beta` and batches
//! them into `<M, T> = s`; the prover sends `s' = <P''(., 0), T>`; the verifier draws `alpha`; both
//! run BaseFold on `G = alpha P' + P''` with the weight `T'(x, x_l) = T(x) (1 + x_l)` and the claim
//! `alpha s + s'`. Stage-0 fibers of `G` are recomputed from the opened fibers of `P'` and `P''`;
//! later stages commit folded codewords of `G` as in `crate::pcs`.
//!
//! Soundness is that of `crate::pcs`'s BaseFold on `v` word variables (the query count is taken
//! from [`BinPcsParams`] for `v`, and the queries are distinct fibers), plus `J / |K|` for the
//! batching and about `2^d0 / |K|` for the correlated agreement of the `alpha`-line with the mask
//! \[Dia25, Thm. 4.2\]. The verifier accepts only the canonical [`ZkPcsParams::qrom_128`]
//! parameters, and binds every query's weight and value before `beta`: a table by its nonzero
//! entries, a structured weight ([`Weight`]) by its description.
//!
//! # Structured weights
//!
//! The verifier needs the batched weight only folded at the BaseFold challenges, on the last
//! `FINAL_VARS` variables. [`verify`] folds the tables; [`verify_structured`] takes
//! [`Weight::Sparse`] (cost per nonzero entry) and [`Weight::Ring`], the ring-switch weight
//! `phi_alpha(eq(z_hi, y))` of a region, evaluated through the rank-one tensor of
//! `crate::pcs::ring_tensor` in `O(k)` steps of 320 products, as `crate::pcs::verify` does for its
//! ring switch. A sparse weight binds the same bytes as its table, so [`open`]/[`verify`] proofs
//! are unchanged.
//!
//! # Zero knowledge
//!
//! For every `alpha`, `P'' -> G` is a bijection, so `G` is uniform on the `2^l + kappa`-coefficient
//! space subject to `<T', G> = alpha s + s'`, and `s'` is uniform; everything after `alpha` except
//! the opened fibers of `P'`, `P''` is a function of `G` and the coins. The opened fibers of `P'`
//! are uniform by the pads, and those of `P''` are `G - alpha P'` there. Every leaf carries a
//! uniform salt. Simulator: \[Dia25, Thm. 4.3\] (paper; not mechanised here). An opening consumes
//! the prover state: a second opening of the same `P''` would not be zero knowledge (the verifier
//! cannot detect one; a caller must not accept two openings under one root). Pads, masks and salts
//! come from the caller's `sample`, which must be a cryptographic RNG.
//!
//! \[Dia25\] Diamond. Zero-knowledge polynomial commitment in binary fields. ePrint 2025/1015.
//! \[Binius64\] Irreducible. Binius64 blueprint, §7.2.

use crate::merkle::{BIN_DIGEST_BYTES, BinDigest};
use dsig_field::par;

use crate::ext::BinExt;
use crate::gf64::GF2_64;
use crate::merkle::{BinMerkleTree, bin_hash_leaves, bin_root_from_opening, hash_leaf_ext, hash_leaves_ext_batch};
use crate::pcs::{BinPcsError, BinPcsParams, FINAL_VARS, PhiLut, RingFrobCoeffs, for_each_inner_symbol, powers_alpha, ring_tensor};
use crate::poly::{StreamingEq, eq_at_index, eq_eval, eq_table, fold, xor_transform_ext};
use crate::transcript::BinTranscript;

#[derive(Clone, Debug, PartialEq)]
pub struct ZkPcsParams {
    /// `l`: variables of the message.
    pub vars: usize,
    pub log_inv_rate: usize,
    /// Folds over the `v = l + 1` committed variables down to `FINAL_VARS`.
    pub fold_schedule: Vec<usize>,
    pub queries: usize,
    /// `kappa`.
    pub pads: usize,
}

impl ZkPcsParams {
    /// The 128-bit QROM shape for `l + 1` word variables: rate `1/4`, folds of `3` down to
    /// `FINAL_VARS`, no grinding, and the unique-decoding query count for it
    /// ([`crate::accounting::unique_decoding_qrom_queries`]): this opening folds with the scalar
    /// combiner, so it keeps the unique-decoding radius the transparent opening ([`BinPcsParams`],
    /// the affine fold) has left.
    pub fn qrom_128(vars: usize) -> Result<Self, BinPcsError> {
        const LOG_INV_RATE: usize = 2;
        const FOLD: usize = 3;
        let word_vars = vars + 1;
        if !(FINAL_VARS + 1..=60 - LOG_INV_RATE).contains(&word_vars) {
            return Err(BinPcsError::Size);
        }
        let total_folds = word_vars - FINAL_VARS;
        let num_trees = total_folds.div_ceil(FOLD);
        let mut fold_schedule = vec![FOLD; num_trees];
        fold_schedule[num_trees - 1] = total_folds - FOLD * (num_trees - 1);
        let rounds = BinPcsParams::challenge_rounds_of(word_vars, num_trees, 0);
        let queries = crate::accounting::unique_decoding_qrom_queries(word_vars, LOG_INV_RATE, rounds).ok_or(BinPcsError::Size)?;
        let pads = queries << fold_schedule[0];
        if pads > 1 << vars {
            return Err(BinPcsError::Size);
        }
        Ok(Self { vars, log_inv_rate: LOG_INV_RATE, fold_schedule, queries, pads })
    }

    fn v(&self) -> usize {
        self.vars + 1
    }

    fn d0(&self) -> usize {
        self.v() + self.log_inv_rate
    }

    pub fn descriptor(&self) -> Vec<u8> {
        let mut out = b"dsig-zkpcs/v1".to_vec();
        for x in [self.vars, self.log_inv_rate, self.queries, self.pads] {
            out.extend_from_slice(&(x as u64).to_le_bytes());
        }
        self.fold_schedule.iter().for_each(|&f| out.push(f as u8));
        out
    }
}

// ------------------------------------------------------------------------------------------------
// Affine additive NTT
// ------------------------------------------------------------------------------------------------

/// Normalized twiddle bases `tw^(s)_i` and normalized shifts `sh^(s)` of the affine domains
/// `S^(s)`, `S^(0) = X^d + span(1, ..., X^(d-1))`, `S^(s+1) = q(S^(s) / b^(s)_0)`, `q(x) = x^2 + x`.
struct AffineDomain {
    tw: Vec<Vec<GF2_64>>,
    sh: Vec<GF2_64>,
}

impl AffineDomain {
    fn new(d: usize, steps: usize) -> Self {
        assert!(d < 64);
        let mut basis: Vec<GF2_64> = (0..d).map(|i| GF2_64(1u64 << i)).collect();
        let mut shift = GF2_64(1u64 << d);
        let (mut tw, mut sh) = (Vec::with_capacity(steps), Vec::with_capacity(steps));
        for _ in 0..steps {
            let g0_inv = basis[0].inverse();
            let t: Vec<GF2_64> = basis[1..].iter().map(|&b| b * g0_inv).collect();
            let s = shift * g0_inv;
            basis = t.iter().map(|&w| w.square() ^ w).collect();
            shift = s.square() ^ s;
            tw.push(t);
            sh.push(s);
        }
        Self { tw, sh }
    }

    /// Normalized point of the even element of pair `j` at step `s`.
    fn twiddle(&self, s: usize, mut j: usize) -> GF2_64 {
        let mut acc = self.sh[s];
        while j != 0 {
            acc ^= self.tw[s][j.trailing_zeros() as usize];
            j &= j - 1;
        }
        acc
    }

    /// Four 256-entry byte lookup tables for `twiddle(s, j)` (`j < 2^32`), with `sh[s]` folded
    /// into `lut[0]` so `twiddle(s, j) = lut[0][b0] ^ lut[1][b1] ^ lut[2][b2] ^ lut[3][b3]`.
    fn byte_luts(&self, s: usize) -> [[GF2_64; 256]; 4] {
        let tw = &self.tw[s];
        let mut lut = [[GF2_64::ZERO; 256]; 4];
        for b in 0..4 {
            for m in 1usize..256 {
                let bit = m.trailing_zeros() as usize;
                let idx = 8 * b + bit;
                lut[b][m] = lut[b][m & (m - 1)] ^ if idx < tw.len() { tw[idx] } else { GF2_64::ZERO };
            }
        }
        let sh = self.sh[s];
        for slot in &mut lut[0] {
            *slot ^= sh;
        }
        lut
    }
}

fn bit_reverse(x: usize, bits: usize) -> usize {
    if bits == 0 { 0 } else { x.reverse_bits() >> (usize::BITS as usize - bits) }
}

/// Evaluate `2^m` novel-basis coefficients on `S^(first)` of dimension `d` (the step-`first`
/// domain of `dom`), parallelized across worker threads with byte-LUT twiddles.
fn affine_ntt(coeffs: &[BinExt], d: usize, dom: &AffineDomain, first: usize) -> Vec<BinExt> {
    let m = coeffs.len().trailing_zeros() as usize;
    assert!(d >= m);
    let n = 1usize << d;
    let mut cur = vec![BinExt::ZERO; n];
    par::for_each_chunk_mut(&mut cur, 1 << 12, |off, chunk| {
        for (k, slot) in chunk.iter_mut().enumerate() {
            *slot = coeffs[bit_reverse((off + k) >> (d - m), m)];
        }
    });
    if m == 0 {
        return cur;
    }
    let mut next = vec![BinExt::ZERO; n];
    for s in (0..m).rev() {
        let half_bits = d - s - 1;
        let half = 1usize << half_bits;
        let half_mask = half - 1;
        let lut = dom.byte_luts(first + s);
        let src = &cur[..];
        let next_pairs: &mut [[BinExt; 2]] = next.as_chunks_mut::<2>().0;
        par::for_each_chunk_mut(next_pairs, 1 << 11, |p_start, pair_chunk| {
            for (k, out) in pair_chunk.iter_mut().enumerate() {
                let p = p_start + k;
                let b = p >> half_bits;
                let j = p & half_mask;
                let base = (b << (half_bits + 1)) + j;
                let o = src[base + half];
                let jb = (j as u32).to_le_bytes();
                let tw = lut[0][jb[0] as usize] ^ lut[1][jb[1] as usize] ^ lut[2][jb[2] as usize] ^ lut[3][jb[3] as usize];
                let lo = src[base] ^ o.mul_gf64(tw);
                out[0] = lo;
                out[1] = lo ^ o;
            }
        });
        core::mem::swap(&mut cur, &mut next);
    }
    cur
}

fn fold_code(len: usize, at: impl Fn(usize) -> BinExt + Sync, step: usize, r: BinExt, dom: &AffineDomain) -> Vec<BinExt> {
    let lut = dom.byte_luts(step);
    par::map_range(len / 2, 1 << 11, |j| {
        let (lo, hi) = (at(2 * j), at(2 * j + 1));
        let jb = (j as u32).to_le_bytes();
        let tw = lut[0][jb[0] as usize] ^ lut[1][jb[1] as usize] ^ lut[2][jb[2] as usize] ^ lut[3][jb[3] as usize];
        lo ^ ((BinExt::from_gf64(tw) ^ r) * (lo ^ hi))
    })
}

/// Hypercube values <-> monomial coefficients (the transform is an involution over `GF(2)`).
fn xor_transform(v: &mut [BinExt]) {
    xor_transform_ext(v);
}

// ------------------------------------------------------------------------------------------------
// Commit / open / verify
// ------------------------------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZkCommitment {
    pub root: BinDigest,
}

/// Prover state of one commitment; [`open`] consumes it.
pub struct ZkProverState {
    params: ZkPcsParams,
    commitment: ZkCommitment,
    /// Monomial coefficients of `P'` and `P''` (`2^v` each).
    p1: Vec<BinExt>,
    p2: Vec<BinExt>,
    f1: Vec<BinExt>,
    f2: Vec<BinExt>,
    salts: Vec<BinExt>,
    tree: BinMerkleTree,
}

fn leaf_digest(index: u64, f1: &[BinExt], f2: &[BinExt], salt: BinExt) -> BinDigest {
    let mut leaf = Vec::with_capacity(2 * f1.len() + 1);
    leaf.extend_from_slice(f1);
    leaf.extend_from_slice(f2);
    leaf.push(salt);
    hash_leaf_ext(0, index, &leaf)
}

/// Commit `message` (`2^vars` values) with pads, mask and salts from `sample`.
pub fn commit(params: &ZkPcsParams, message: &[BinExt], mut sample: impl FnMut() -> BinExt) -> (ZkCommitment, ZkProverState) {
    let (l, v) = (params.vars, params.v());
    assert_eq!(message.len(), 1 << l, "message length");
    let mut p1 = vec![BinExt::ZERO; 1 << v];
    p1[..1 << l].copy_from_slice(message);
    xor_transform(&mut p1[..1 << l]);
    for slot in &mut p1[1 << l..(1 << l) + params.pads] {
        *slot = sample();
    }
    let mut p2 = vec![BinExt::ZERO; 1 << v];
    for slot in &mut p2[..(1 << l) + params.pads] {
        *slot = sample();
    }
    let dom = AffineDomain::new(params.d0(), v);
    let (f1, f2) = (affine_ntt(&p1, params.d0(), &dom, 0), affine_ntt(&p2, params.d0(), &dom, 0));
    let w = 1usize << params.fold_schedule[0];
    let salts: Vec<BinExt> = (0..f1.len() / w).map(|_| sample()).collect();
    let tree = BinMerkleTree::new(
        0,
        bin_hash_leaves(0, salts.len(), |_, j| {
            leaf_digest(j as u64, &f1[j * w..(j + 1) * w], &f2[j * w..(j + 1) * w], salts[j])
        }),
    );
    let commitment = ZkCommitment { root: tree.root() };
    (commitment.clone(), ZkProverState { params: params.clone(), commitment, p1, p2, f1, f2, salts, tree })
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZkStage0Opening {
    pub fibers1: Vec<BinExt>,
    pub fibers2: Vec<BinExt>,
    pub salts: Vec<BinExt>,
    pub siblings: Vec<BinDigest>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZkInnerOpening {
    /// The opened fibers without the symbols that the folds of the stage before are
    /// ([`for_each_inner_symbol`]): the verifier has those, and the fibers' paths check them.
    pub fibers: Vec<BinExt>,
    pub siblings: Vec<BinDigest>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZkPcsProof {
    /// `s' = <P''(., 0), T>`.
    pub mask_claim: BinExt,
    pub fold_sumcheck: Vec<[BinExt; 2]>,
    pub inner_roots: Vec<BinDigest>,
    pub final_coeffs: Vec<BinExt>,
    pub stage0: ZkStage0Opening,
    pub inner: Vec<ZkInnerOpening>,
}

impl ZkPcsProof {
    pub fn byte_len(&self) -> usize {
        let e = crate::BIN_EXT_BYTES;
        4 + 8 * (8 + 2 * self.inner.len()) + e * (1 + 2 * self.fold_sumcheck.len() + self.final_coeffs.len())
            + BIN_DIGEST_BYTES * self.inner_roots.len()
            + e * (self.stage0.fibers1.len() + self.stage0.fibers2.len() + self.stage0.salts.len())
            + BIN_DIGEST_BYTES * self.stage0.siblings.len()
            + self.inner.iter().map(|o| e * o.fibers.len() + BIN_DIGEST_BYTES * o.siblings.len()).sum::<usize>()
    }
}

/// A linear query `<M, weights> = value`.
pub type LinearQuery = (Vec<BinExt>, BinExt);

/// A query weight `T : {0, 1}^l -> K`, given by every entry or by its structure. The verifier
/// needs only `T~` at the folding point (with the last few variables on the hypercube); the
/// structured forms give that without the table.
#[derive(Clone, Debug, PartialEq)]
pub enum Weight<'a> {
    /// Every entry, `2^l` of them.
    Dense(std::borrow::Cow<'a, [BinExt]>),
    /// The nonzero entries `(index, value)`, indices increasing ([`Weight::sparse`]).
    Sparse(Vec<(usize, BinExt)>),
    /// The ring-switch weight of the `2^k`-symbol region at `at` (`k = z_hi.len()`, `at` a
    /// multiple of `2^k`): `T(at + y) = phi_alpha(eq(z_hi, y))` for `y < 2^k`, where
    /// `phi_alpha(sum_k c_k gamma_k) = sum_k c_k alpha^k`; `0` outside the region.
    Ring { at: usize, z_hi: Vec<BinExt>, alpha: BinExt },
    /// Multilinear equality weight on the `2^k`-symbol aligned region at `at` (`k = z.len()`,
    /// `at` a multiple of `2^k`): `T(at + y) = eq(z, y)` for `y < 2^k`; `0` outside the region.
    /// Streamed on the fly by the prover (`<= 80 KiB` auxiliary RAM) and folded in `O(k)` by the
    /// verifier without allocating a `2^k` `eq_table`.
    Eq { at: usize, z: Vec<BinExt> },
}

/// A linear query `<M, T> = value` with a structured weight.
pub type Query<'a> = (Weight<'a>, BinExt);

impl Weight<'_> {
    /// The sparse weight with these terms: equal indices add, zero entries are dropped.
    pub fn sparse(terms: impl IntoIterator<Item = (usize, BinExt)>) -> Weight<'static> {
        let mut map = std::collections::BTreeMap::new();
        for (i, c) in terms {
            *map.entry(i).or_insert(BinExt::ZERO) += c;
        }
        Weight::Sparse(map.into_iter().filter(|&(_, c)| c != BinExt::ZERO).collect())
    }

    fn valid(&self, l: usize) -> bool {
        match self {
            Weight::Dense(w) => w.len() == 1 << l,
            Weight::Sparse(t) => t.windows(2).all(|p| p[0].0 < p[1].0) && t.iter().all(|&(i, c)| i < 1 << l && c != BinExt::ZERO),
            Weight::Ring { at, z_hi, .. } => {
                let k = z_hi.len();
                k <= l && at % (1 << k) == 0 && at.checked_add(1 << k).is_some_and(|end| end <= 1 << l)
            }
            Weight::Eq { at, z } => {
                let k = z.len();
                k <= l && at % (1 << k) == 0 && at.checked_add(1 << k).is_some_and(|end| end <= 1 << l)
            }
        }
    }

    /// Every entry.
    pub fn to_dense(&self, l: usize) -> Vec<BinExt> {
        match self {
            Weight::Dense(w) => w.to_vec(),
            Weight::Sparse(t) => {
                let mut w = vec![BinExt::ZERO; 1 << l];
                t.iter().for_each(|&(i, c)| w[i] = c);
                w
            }
            Weight::Ring { at, z_hi, alpha } => {
                let mut w = vec![BinExt::ZERO; 1 << l];
                accumulate_ring_weight(&mut w[*at..*at + (1 << z_hi.len())], z_hi, *alpha, BinExt::ONE);
                w
            }
            Weight::Eq { at, z } => {
                let mut w = vec![BinExt::ZERO; 1 << l];
                StreamingEq::new(z).accumulate_scaled(&mut w[*at..*at + (1 << z.len())], BinExt::ONE);
                w
            }
        }
    }

    /// Dense and sparse weights are bound by their nonzero entries `(index, value)` (the same bytes
    /// for the same table); ring and eq weights by their compact descriptions, which determine them.
    fn bind(&self, t: &mut BinTranscript) {
        let mut words: Vec<u64> = Vec::new();
        let ext_words = |x: &BinExt| x.0.map(|c| c.0);
        let mut entry = |i: usize, x: BinExt| {
            words.push(i as u64);
            words.extend(ext_words(&x));
        };
        match self {
            Weight::Dense(w) => w.iter().enumerate().filter(|(_, x)| **x != BinExt::ZERO).for_each(|(i, &x)| entry(i, x)),
            Weight::Sparse(terms) => terms.iter().for_each(|&(i, x)| entry(i, x)),
            Weight::Ring { at, z_hi, alpha } => {
                words.push(*at as u64);
                words.push(z_hi.len() as u64);
                z_hi.iter().chain([alpha]).for_each(|x| words.extend(ext_words(x)));
                t.absorb_words(b"zkpcs/weight-ring", &words);
                return;
            }
            Weight::Eq { at, z } => {
                words.push(*at as u64);
                words.push(z.len() as u64);
                z.iter().for_each(|x| words.extend(ext_words(x)));
                t.absorb_words(b"zkpcs/weight-eq", &words);
                return;
            }
        }
        t.absorb_words(b"zkpcs/weight", &words);
    }

    /// `T~(r, x)` for every `x` in `{0, 1}^(l - r.len())`, little-endian: the table folded at `r`.
    fn folded(&self, r: &[BinExt], l: usize) -> Vec<BinExt> {
        let m = r.len();
        assert!(m <= l);
        match self {
            Weight::Dense(w) => r.iter().fold(w.to_vec(), |cur, &ri| fold(&cur, ri)),
            Weight::Sparse(terms) => {
                let mut out = vec![BinExt::ZERO; 1 << (l - m)];
                for &(i, c) in terms {
                    out[i >> m] += c * eq_at_index(r, i & ((1 << m) - 1));
                }
                out
            }
            Weight::Ring { at, z_hi, alpha } => {
                let (k, sel) = (z_hi.len(), at >> z_hi.len());
                let pows = powers_alpha(*alpha);
                let mut out = vec![BinExt::ZERO; 1 << (l - m)];
                if k <= m {
                    // The region's variables are all folded; its selector bits are folded up to `m`.
                    let frob = RingFrobCoeffs::new(&pows);
                    let ring = frob.eval(&r[..k], z_hi, BinExt::ONE);
                    let low = m - k;
                    out[sel >> low] = ring * eq_at_index(&r[k..], sel & ((1 << low) - 1));
                } else {
                    // Variables `m..k` of the region are on the hypercube: a coordinate `b` there
                    // multiplies the right factor by `1 + z` (`b = 0`) or `z` (`b = 1`), so the
                    // value is `sum_j tensor[j] phi_alpha(gamma_j c)` with `c` the product.
                    let tensor = ring_tensor(r, &z_hi[..m], BinExt::ONE);
                    let phi = PhiLut::new(&pows);
                    let free = k - m;
                    for b in 0..1usize << free {
                        let c = (0..free).fold(BinExt::ONE, |c, i| {
                            let zi = z_hi[m + i];
                            c * if (b >> i) & 1 == 1 { zi } else { BinExt::ONE ^ zi }
                        });
                        out[b | (sel << free)] =
                            tensor.iter().enumerate().fold(BinExt::ZERO, |s, (j, &a)| s ^ (a * phi.apply(BinExt::basis(j) * c)));
                    }
                }
                out
            }
            Weight::Eq { at, z } => {
                let (k, sel) = (z.len(), at >> z.len());
                let mut out = vec![BinExt::ZERO; 1 << (l - m)];
                if k <= m {
                    let eq_val = eq_eval(&r[..k], z);
                    let low = m - k;
                    out[sel >> low] = eq_val * eq_at_index(&r[k..], sel & ((1 << low) - 1));
                } else {
                    let prefix = eq_eval(r, &z[..m]);
                    let free = k - m;
                    let tail = eq_table(&z[m..]);
                    for (b, &e) in tail.iter().enumerate() {
                        out[b | (sel << free)] = prefix * e;
                    }
                }
                out
            }
        }
    }
}

/// Stream `dst[y] ^= scale * phi_alpha(eq(z_hi, y))` in parallel using `<= 80 KiB` of factored
/// `eq` storage (never allocating a full `2^z_hi.len()` `eq_table`).
fn accumulate_ring_weight(dst: &mut [BinExt], z_hi: &[BinExt], alpha: BinExt, scale: BinExt) {
    if scale == BinExt::ZERO {
        return;
    }
    let phi = PhiLut::new(&powers_alpha(alpha));
    let stream = StreamingEq::new(z_hi);
    let lo_len = stream.lo_len();
    let lo_vars = stream.lo_vars();
    let lo_tab = stream.lo_table();
    par::for_each_aligned_chunk_mut(dst, lo_len, 4, |start, chunk| {
        for (sub_idx, sub) in chunk.chunks_exact_mut(lo_len).enumerate() {
            let blk_scale = stream.block_scale((start >> lo_vars) + sub_idx);
            if blk_scale == BinExt::ZERO {
                continue;
            }
            for (a, &e_lo) in sub.iter_mut().zip(lo_tab) {
                *a ^= scale * phi.apply(blk_scale * e_lo);
            }
        }
    });
}

fn bind_statement(params: &ZkPcsParams, commitment: &ZkCommitment, queries: &[Query], t: &mut BinTranscript) -> Result<(), BinPcsError> {
    if queries.is_empty() || queries.iter().any(|(w, _)| !w.valid(params.vars)) {
        return Err(BinPcsError::Claims);
    }
    t.absorb_header(b"zkpcs/params", &params.descriptor());
    t.absorb_digest(b"zkpcs/root", &commitment.root);
    t.absorb_count(b"zkpcs/num-queries", queries.len());
    // Each weight is bound by its description ([`Weight::bind`]), then its value.
    for (w, s) in queries {
        w.bind(t);
        t.absorb_ext(b"zkpcs/value", &[*s]);
    }
    Ok(())
}

/// `T = sum_j beta^j T_j` (every entry), `s = sum_j beta^j s_j`, streaming structured weights in
/// parallel into a single `2^l` buffer with `<= 80 KiB` auxiliary storage per claim.
fn batch(queries: &[Query], beta: BinExt, l: usize) -> (Vec<BinExt>, BinExt) {
    let mut weight = vec![BinExt::ZERO; 1 << l];
    let (mut s, mut pow) = (BinExt::ZERO, BinExt::ONE);
    for (w, v) in queries {
        match w {
            Weight::Dense(w) => par::for_each_chunk_mut(&mut weight, 4096, |start, chunk| {
                chunk.iter_mut().zip(&w[start..]).for_each(|(a, &b)| *a ^= pow * b);
            }),
            Weight::Sparse(terms) => terms.iter().for_each(|&(i, c)| weight[i] ^= pow * c),
            Weight::Ring { at, z_hi, alpha } => {
                accumulate_ring_weight(&mut weight[*at..*at + (1 << z_hi.len())], z_hi, *alpha, pow);
            }
            Weight::Eq { at, z } => {
                StreamingEq::new(z).accumulate_scaled(&mut weight[*at..*at + (1 << z.len())], pow);
            }
        }
        s ^= pow * *v;
        pow *= beta;
    }
    (weight, s)
}

fn dense_queries(queries: &[LinearQuery]) -> Vec<Query<'_>> {
    queries.iter().map(|(w, s)| (Weight::Dense(std::borrow::Cow::Borrowed(&w[..])), *s)).collect()
}

/// `queries` distinct stage-0 fibers (sampling without replacement), so the query count is the
/// number of distinct proximity checks the soundness calculation assumes.
fn sample_queries(params: &ZkPcsParams, t: &mut BinTranscript) -> Vec<usize> {
    let bits = params.d0() - params.fold_schedule[0];
    assert!(params.queries <= 1 << bits, "more queries than fibers");
    let mut seen = std::collections::BTreeSet::new();
    while seen.len() < params.queries {
        seen.insert(t.challenge_index(bits));
    }
    seen.into_iter().collect()
}

/// Open the linear queries `<M, T_j> = s_j`. Every query's weight and value is bound to `t`
/// before `beta` ([`bind_statement`]).
pub fn open(state: ZkProverState, queries: &[LinearQuery], t: &mut BinTranscript) -> Result<ZkPcsProof, BinPcsError> {
    open_structured(state, &dense_queries(queries), t)
}

/// [`open`] for structured weights.
pub fn open_structured(state: ZkProverState, queries: &[Query], t: &mut BinTranscript) -> Result<ZkPcsProof, BinPcsError> {
    let ZkProverState { params, commitment, p1, mut p2, f1, f2, salts, tree } = state;
    let (l, v) = (params.vars, params.v());
    bind_statement(&params, &commitment, queries, t)?;
    let beta = t.challenge_ext();
    let (mut w_hyp, _) = batch(queries, beta, l);
    let mut p2_low = p2[..1 << l].to_vec();
    xor_transform(&mut p2_low);
    let mask_claim = par::fold_range(
        w_hyp.len(),
        1 << 12,
        || BinExt::ZERO,
        |acc, i| acc ^ (w_hyp[i] * p2_low[i]),
        |a, b| a ^ b,
    );
    drop(p2_low);
    t.absorb_ext(b"zkpcs/mask-claim", &[mask_claim]);
    let alpha = t.challenge_ext();

    // Reuse `p2` in place for `g_hyp = xor_transform(alpha * p1 + p2)` and release `p1` immediately.
    par::for_each_chunk_mut(&mut p2, 1 << 12, |start, chunk| {
        for (slot, &a) in chunk.iter_mut().zip(&p1[start..]) {
            *slot ^= alpha * a;
        }
    });
    drop(p1);
    let mut g_hyp = p2;
    xor_transform(&mut g_hyp);
    // `T'(x, x_l) = T(x) (1 + x_l)` is identically zero on the top half (`x_l = 1`) for every
    // folding round `step < l` (and `total = v - FINAL_VARS = l + 1 - 6 < l`), so `w_hyp` stays
    // at half length `1 << (l - step)` throughout BaseFold.
    let combined = |i: usize| (alpha * f1[i]) ^ f2[i];
    let dom = AffineDomain::new(params.d0(), v);

    let mut fold_sumcheck = Vec::with_capacity(v - FINAL_VARS);
    let mut inner_roots = Vec::new();
    let mut inner_codes: Vec<(Vec<BinExt>, BinMerkleTree, usize)> = Vec::new();
    let mut step = 0usize;
    for (stage, &k_fold) in params.fold_schedule.iter().enumerate() {
        // Read the combined symbols directly on the first fold. Later stages borrow
        // the previous tree's codeword until their first fold produces a new buffer.
        let mut code = inner_codes.last().map(|(v, _, _)| std::borrow::Cow::Borrowed(v.as_slice()));
        let next_fold = params.fold_schedule.get(stage + 1);
        for _ in 0..k_fold {
            let msg = if w_hyp.len() < g_hyp.len() {
                // Top half of `T'` is zero: only the first `w_hyp.len()` entries contribute.
                dsig_field::sumcheck::quadratic_message(&g_hyp[..w_hyp.len()], &w_hyp)
            } else {
                dsig_field::sumcheck::quadratic_message(&g_hyp, &w_hyp)
            };
            t.absorb_ext(b"zkpcs/fold-sc", &msg);
            let r = t.challenge_ext();
            fold_sumcheck.push(msg);
            g_hyp = fold(&g_hyp, r);
            if w_hyp.len() > 1 {
                w_hyp = fold(&w_hyp, r);
            } else {
                // `step == l` boundary (only reachable if `FINAL_VARS == 0`): `w_hyp = [w0, 0]`.
                w_hyp[0] *= BinExt::ONE ^ r;
            }
            // Only a subsequent tree consumes the folded code. The final coefficients
            // below come from g_hyp, including all the last stage's sumcheck rounds.
            if next_fold.is_some() {
                code = Some(std::borrow::Cow::Owned(match code.as_deref() {
                    None => fold_code(f1.len(), combined, step, r, &dom),
                    Some(src) => fold_code(src.len(), |i| src[i], step, r, &dom),
                }));
            }
            step += 1;
        }
        if let Some(&k) = next_fold {
            let code = match code {
                Some(v) => v.into_owned(),
                None => par::map_range(f1.len(), 1 << 12, combined), // zero folds before this tree
            };
            let w = 1usize << k;
            let tree_id = (stage + 1) as u64;
            let tree_inner = BinMerkleTree::new(tree_id, hash_leaves_ext_batch(tree_id, &code, w));
            t.absorb_digest(b"zkpcs/inner-root", &tree_inner.root());
            inner_roots.push(tree_inner.root());
            inner_codes.push((code, tree_inner, k));
        }
    }
    drop(w_hyp);
    let mut final_coeffs = g_hyp;
    xor_transform(&mut final_coeffs);
    t.absorb_ext(b"zkpcs/final", &final_coeffs);

    let queries_idx = sample_queries(&params, t);
    let w0 = 1usize << params.fold_schedule[0];
    let mut stage0 = ZkStage0Opening { fibers1: Vec::new(), fibers2: Vec::new(), salts: Vec::new(), siblings: tree.open(&queries_idx) };
    for &q in &queries_idx {
        stage0.fibers1.extend_from_slice(&f1[q * w0..(q + 1) * w0]);
        stage0.fibers2.extend_from_slice(&f2[q * w0..(q + 1) * w0]);
        stage0.salts.push(salts[q]);
    }
    let mut inner = Vec::with_capacity(inner_codes.len());
    let mut cur_q = queries_idx;
    for (codew, tree_inner, k) in &inner_codes {
        let mut next: Vec<usize> = cur_q.iter().map(|&q| q >> k).collect();
        next.dedup();
        let mut fibers = Vec::with_capacity((next.len() << k) - cur_q.len());
        for_each_inner_symbol(&next, *k, &cur_q, |i, off, known| {
            if known.is_none() {
                fibers.push(codew[(next[i] << k) | off]);
            }
        });
        inner.push(ZkInnerOpening { fibers, siblings: tree_inner.open(&next) });
        cur_q = next;
    }
    Ok(ZkPcsProof { mask_claim, fold_sumcheck, inner_roots, final_coeffs, stage0, inner })
}

/// Fold one opened fiber at stage offset `step0` for query `q` (fiber index).
fn fold_fiber(mut cur: Vec<BinExt>, q: usize, step0: usize, challenges: &[BinExt], dom: &AffineDomain) -> BinExt {
    let k = cur.len().trailing_zeros() as usize;
    for local in 0..k {
        let base_j = q << (k - 1 - local);
        let r = challenges[step0 + local];
        cur = (0..cur.len() / 2)
            .map(|u| {
                let (lo, hi) = (cur[2 * u], cur[2 * u + 1]);
                lo ^ ((BinExt::from_gf64(dom.twiddle(step0 + local, base_j + u)) ^ r) * (lo ^ hi))
            })
            .collect();
    }
    cur[0]
}

/// Verify [`open`].
pub fn verify(params: &ZkPcsParams, commitment: &ZkCommitment, queries: &[LinearQuery], proof: &ZkPcsProof, t: &mut BinTranscript) -> Result<(), BinPcsError> {
    verify_structured(params, commitment, &dense_queries(queries), proof, t)
}

/// Verify [`open_structured`]. The batched weight is evaluated at the folding point from each
/// query's structure ([`Weight`]), never as a table unless a query is [`Weight::Dense`].
pub fn verify_structured(params: &ZkPcsParams, commitment: &ZkCommitment, queries: &[Query], proof: &ZkPcsProof, t: &mut BinTranscript) -> Result<(), BinPcsError> {
    let v = params.v();
    let total = v - FINAL_VARS;
    if proof.fold_sumcheck.len() != total
        || proof.inner_roots.len() + 1 != params.fold_schedule.len()
        || proof.inner.len() + 1 != params.fold_schedule.len()
        || proof.final_coeffs.len() != 1 << FINAL_VARS
    {
        return Err(BinPcsError::Shape);
    }
    if *params != ZkPcsParams::qrom_128(params.vars)? {
        return Err(BinPcsError::Shape);
    }
    bind_statement(params, commitment, queries, t)?;
    let beta = t.challenge_ext();
    let s = queries.iter().rev().fold(BinExt::ZERO, |acc, (_, v)| (acc * beta) ^ *v);
    t.absorb_ext(b"zkpcs/mask-claim", &[proof.mask_claim]);
    let alpha = t.challenge_ext();
    let mut claim = (alpha * s) ^ proof.mask_claim;
    let mut challenges = Vec::with_capacity(total);
    let mut idx = 0usize;
    for (stage, &k_fold) in params.fold_schedule.iter().enumerate() {
        for _ in 0..k_fold {
            let msg = proof.fold_sumcheck[idx];
            t.absorb_ext(b"zkpcs/fold-sc", &msg);
            let r = t.challenge_ext();
            claim = dsig_field::sumcheck::quadratic_step(claim, msg, r);
            challenges.push(r);
            idx += 1;
        }
        if stage + 1 < params.fold_schedule.len() {
            t.absorb_digest(b"zkpcs/inner-root", &proof.inner_roots[stage]);
        }
    }
    let mut final_hyp = proof.final_coeffs.clone();
    xor_transform(&mut final_hyp);
    // `T'(x, x_l) = T(x) (1 + x_l)` folded at the challenges: `T~(r, x)` on the half `x_l = 0`
    // of the last `FINAL_VARS` variables, `0` on the other.
    let mut w_final = vec![BinExt::ZERO; 1 << (params.vars - total)];
    let mut pow = BinExt::ONE;
    for (w, _) in queries {
        w_final.iter_mut().zip(w.folded(&challenges, params.vars)).for_each(|(a, b)| *a ^= pow * b);
        pow *= beta;
    }
    let final_sum = w_final.iter().zip(&final_hyp).fold(BinExt::ZERO, |a, (&x, &y)| a ^ (x * y));
    if final_sum != claim {
        return Err(BinPcsError::BaseFoldSumcheck);
    }
    t.absorb_ext(b"zkpcs/final", &proof.final_coeffs);

    let dom = AffineDomain::new(params.d0(), v);
    let d_final = FINAL_VARS + params.log_inv_rate;
    let final_code = affine_ntt(&proof.final_coeffs, d_final, &dom, total);

    let queries_idx = sample_queries(params, t);
    let w0 = 1usize << params.fold_schedule[0];
    let op = &proof.stage0;
    if op.fibers1.len() != queries_idx.len() * w0 || op.fibers2.len() != op.fibers1.len() || op.salts.len() != queries_idx.len() {
        return Err(BinPcsError::Shape);
    }
    let mut leaves = Vec::with_capacity(queries_idx.len());
    let mut targets = Vec::with_capacity(queries_idx.len());
    for (i, &q) in queries_idx.iter().enumerate() {
        let (a, b) = (&op.fibers1[i * w0..(i + 1) * w0], &op.fibers2[i * w0..(i + 1) * w0]);
        leaves.push((q, leaf_digest(q as u64, a, b, op.salts[i])));
        let g: Vec<BinExt> = a.iter().zip(b).map(|(&x, &y)| (alpha * x) ^ y).collect();
        targets.push((q, fold_fiber(g, q, 0, &challenges, &dom)));
    }
    let height = params.d0() - params.fold_schedule[0];
    if bin_root_from_opening(0, height, &leaves, &op.siblings) != Some(commitment.root) {
        return Err(BinPcsError::Merkle { tree: 0 });
    }
    let mut step0 = params.fold_schedule[0];
    let mut d_cur = params.d0() - params.fold_schedule[0];
    for (stage, inner) in proof.inner.iter().enumerate() {
        let k = params.fold_schedule[stage + 1];
        let w = 1usize << k;
        let mut next: Vec<usize> = targets.iter().map(|&(q, _)| q >> k).collect();
        next.dedup();
        if inner.fibers.len() + targets.len() != next.len() * w {
            return Err(BinPcsError::Shape);
        }
        // The folds of the stage before are symbols of these fibers and take their places (Lean
        // `Sidecar.DerivedSymbols.fibers_iff`); a fold that is not what was committed fails the paths.
        let known: Vec<usize> = targets.iter().map(|&(q, _)| q).collect();
        let mut sent = inner.fibers.iter();
        let mut fibers = Vec::with_capacity(next.len() * w);
        for_each_inner_symbol(&next, k, &known, |_, _, at| {
            fibers.push(at.map_or_else(|| *sent.next().expect("as many symbols as places"), |at| targets[at].1));
        });
        let mut leaves = Vec::with_capacity(next.len());
        let mut new_targets = Vec::with_capacity(next.len());
        for (i, &q) in next.iter().enumerate() {
            let fiber = &fibers[i * w..(i + 1) * w];
            leaves.push((q, hash_leaf_ext((stage + 1) as u64, q as u64, fiber)));
            new_targets.push((q, fold_fiber(fiber.to_vec(), q, step0, &challenges, &dom)));
        }
        if bin_root_from_opening((stage + 1) as u64, d_cur - k, &leaves, &inner.siblings) != Some(proof.inner_roots[stage]) {
            return Err(BinPcsError::Merkle { tree: stage + 1 });
        }
        targets = new_targets;
        step0 += k;
        d_cur -= k;
    }
    for &(q, val) in &targets {
        if final_code[q] != val {
            return Err(BinPcsError::FinalPoly);
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::poly::{eq_table, mle_eval};
    use dsig_field::rng::XofRng;

    fn sampler(seed: u8) -> impl FnMut() -> BinExt {
        sampler_wide(seed as u64)
    }

    fn sampler_wide(seed: u64) -> impl FnMut() -> BinExt {
        let mut bytes = [0x5au8; 32];
        bytes[..8].copy_from_slice(&seed.to_le_bytes());
        let mut rng = XofRng::from_seed(bytes);
        move || BinExt(core::array::from_fn(|_| GF2_64(rng.next_u64())))
    }

    fn dot(a: &[BinExt], b: &[BinExt]) -> BinExt {
        a.iter().zip(b).fold(BinExt::ZERO, |s, (&x, &y)| s ^ (x * y))
    }

    const L: usize = 12;

    fn setup(seed: u8) -> (ZkPcsParams, Vec<BinExt>, Vec<LinearQuery>) {
        let params = ZkPcsParams::qrom_128(L).unwrap();
        let mut s = sampler(seed);
        let msg: Vec<BinExt> = (0..1 << L).map(|_| s()).collect();
        let point: Vec<BinExt> = (0..L).map(|_| s()).collect();
        let w1: Vec<BinExt> = (0..1 << L).map(|_| s()).collect();
        let mut w2 = vec![BinExt::ZERO; 1 << L];
        w2[7] = BinExt::ONE;
        w2[100] = s();
        let qs = vec![(eq_table(&point), mle_eval(&msg, &point)), (w1.clone(), dot(&w1, &msg)), (w2.clone(), dot(&w2, &msg))];
        (params, msg, qs)
    }

    fn prove(params: &ZkPcsParams, msg: &[BinExt], qs: &[LinearQuery], seed: u64) -> (ZkCommitment, ZkPcsProof) {
        let (c, st) = commit(params, msg, sampler_wide(seed));
        let mut t = BinTranscript::new(b"zkpcs-test");
        t.absorb_digest(b"root", &c.root);
        (c, open(st, qs, &mut t).unwrap())
    }

    fn check(params: &ZkPcsParams, c: &ZkCommitment, qs: &[LinearQuery], p: &ZkPcsProof) -> Result<(), BinPcsError> {
        let mut t = BinTranscript::new(b"zkpcs-test");
        t.absorb_digest(b"root", &c.root);
        verify(params, c, qs, p, &mut t)
    }

    #[test]
    fn zk_pcs_roundtrip_and_parameters() {
        let (params, msg, qs) = setup(1);
        assert!(params.pads >= params.queries << params.fold_schedule[0]);
        println!("zk_pcs l = {L}: queries {} schedule {:?} pads {}", params.queries, params.fold_schedule, params.pads);
        let (c, p) = prove(&params, &msg, &qs, 2);
        check(&params, &c, &qs, &p).unwrap();
        assert!(p.byte_len() > 0);
    }

    #[test]
    fn zk_pcs_rejects_false_values_and_tampering() {
        let (params, msg, qs) = setup(3);
        let (c, p) = prove(&params, &msg, &qs, 4);
        for j in 0..qs.len() {
            let mut bad = qs.clone();
            bad[j].1 ^= BinExt::ONE;
            assert!(check(&params, &c, &bad, &p).is_err(), "false value {j}");
        }
        // A prover that opens false values with the honest algorithm is rejected too.
        let mut lie = qs.clone();
        lie[1].1 ^= BinExt::ONE;
        let (c2, p2) = prove(&params, &msg, &lie, 4);
        assert_eq!(check(&params, &c2, &lie, &p2), Err(BinPcsError::BaseFoldSumcheck));
        let mut b = p.clone();
        b.mask_claim ^= BinExt::ONE;
        assert!(check(&params, &c, &qs, &b).is_err(), "mask claim");
        let mut b = p.clone();
        b.stage0.fibers1[3] ^= BinExt::ONE;
        assert_eq!(check(&params, &c, &qs, &b), Err(BinPcsError::Merkle { tree: 0 }));
        let mut b = p.clone();
        b.stage0.salts[0] ^= BinExt::ONE;
        assert_eq!(check(&params, &c, &qs, &b), Err(BinPcsError::Merkle { tree: 0 }));
        let mut b = p.clone();
        b.inner[0].fibers[1] ^= BinExt::ONE;
        assert_eq!(check(&params, &c, &qs, &b), Err(BinPcsError::Merkle { tree: 1 }), "inner fiber");
        let mut b = p.clone();
        b.inner[0].fibers.push(BinExt::ZERO);
        assert_eq!(check(&params, &c, &qs, &b), Err(BinPcsError::Shape), "a symbol the folds give is sent too");
        let mut b = p.clone();
        b.final_coeffs[5] ^= BinExt::ONE;
        assert!(check(&params, &c, &qs, &b).is_err(), "final coefficients");
        let mut b = p;
        b.fold_sumcheck[2][1] ^= BinExt::ONE;
        assert!(check(&params, &c, &qs, &b).is_err(), "fold sumcheck");
    }

    /// Two messages with the same values on every query (they differ by a vector orthogonal to all
    /// three weights).
    fn twin(msg: &[BinExt], qs: &[LinearQuery]) -> Vec<BinExt> {
        // Find delta supported on four free positions with <delta, w_j> = 0 for the three
        // queries: solve the 3x4 system by elimination over K.
        let pos = [1usize, 2, 7, 100];
        let mut m: Vec<Vec<BinExt>> = qs.iter().map(|(w, _)| pos.iter().map(|&p| w[p]).collect()).collect();
        // Gaussian elimination to reduced row echelon form, free variable = last column.
        for col in 0..3 {
            let piv = (col..3).find(|&r| m[r][col] != BinExt::ZERO).unwrap();
            m.swap(col, piv);
            let inv = m[col][col].inverse();
            m[col].iter_mut().for_each(|x| *x *= inv);
            for r in 0..3 {
                if r != col && m[r][col] != BinExt::ZERO {
                    let f = m[r][col];
                    let row = m[col].clone();
                    m[r].iter_mut().zip(row).for_each(|(x, y)| *x ^= f * y);
                }
            }
        }
        let mut delta = [BinExt::ZERO; 4];
        delta[3] = BinExt::ONE;
        for r in 0..3 {
            delta[r] = m[r][3];
        }
        let mut out = msg.to_vec();
        pos.iter().zip(delta).for_each(|(&p, d)| out[p] ^= d);
        for (w, v) in qs {
            assert_eq!(dot(w, &out), *v);
        }
        assert_ne!(out, msg);
        out
    }

    /// regression: without pads the opened stage-0 fibers of `P'` are those of the deterministic
    /// encoding of the message, so "the opened fibers equal those of candidate `M1`" separates two
    /// messages with the same query values; with the pads the same test accepts neither.
    #[test]
    fn regression_unpadded_fibers_identify_the_message() {
        let (params, m1, qs) = setup(5);
        let m2 = twin(&m1, &qs);
        let mut bare = params.clone();
        bare.pads = 0;
        let fibers_of = |p: &ZkPcsParams, m: &[BinExt], q: &[usize]| -> Vec<BinExt> {
            let (_, st) = commit(p, m, sampler(99));
            let w = 1 << p.fold_schedule[0];
            q.iter().flat_map(|&i| st.f1[i * w..(i + 1) * w].to_vec()).collect()
        };
        for (p, padded) in [(&bare, false), (&params, true)] {
            for (real, is_m1) in [(&m1, true), (&m2, false)] {
                let (c, proof) = prove(p, real, &qs, 6);
                // The verifier accepts only canonical (padded) parameters.
                assert_eq!(check(p, &c, &qs, &proof).is_ok(), padded);
                // Recover the query positions by replaying the verifier's transcript.
                let positions: Vec<usize> = {
                    let w = 1usize << p.fold_schedule[0];
                    let (c2, st) = commit(p, real, sampler_wide(6));
                    assert_eq!(c2, c);
                    (0..st.f1.len() / w).filter(|&i| proof.stage0.fibers1.chunks(w).any(|f| f == &st.f1[i * w..(i + 1) * w])).collect()
                };
                let test = fibers_of(p, &m1, &positions) == proof.stage0.fibers1;
                if padded {
                    assert!(!test, "padded commitment");
                } else {
                    assert_eq!(test, is_m1, "unpadded commitment");
                }
            }
        }
    }

    /// Sanity check, not a falsifier: low-bit bucket statistics of revealed values agree for twin
    /// messages (the plain encoding would pass this too; the separating test is
    /// `regression_unpadded_fibers_identify_the_message`).
    #[test]
    fn zk_pcs_twin_messages_agree_in_distribution() {
        let (params, m1, qs) = setup(7);
        let m2 = twin(&m1, &qs);
        let trials = 600;
        let mut hist = [[[0u32; 16]; 4]; 2];
        for trial in 0..2 * trials {
            let w = trial % 2;
            let (c, p) = prove(&params, if w == 0 { &m1 } else { &m2 }, &qs, 1000 + trial as u64);
            let _ = c;
            let nib = |x: BinExt| (x.0[1].0 & 0xF) as usize;
            hist[w][0][nib(p.stage0.fibers1[0])] += 1;
            hist[w][1][nib(p.mask_claim)] += 1;
            hist[w][2][nib(p.final_coeffs[0])] += 1;
            hist[w][3][nib(p.fold_sumcheck[0][1])] += 1;
        }
        let chi = |a: &[u32; 16], b: &[u32; 16]| -> f64 {
            a.iter().zip(b).map(|(&x, &y)| {
                let (x, y) = (x as f64, y as f64);
                if x + y == 0.0 { 0.0 } else { (x - y).powi(2) / (x + y) }
            }).sum()
        };
        for k in 0..4 {
            assert!(chi(&hist[0][k], &hist[1][k]) < 37.7, "statistic {k}");
        }
    }

    /// The encoding of the unit coefficient vector at position `k` on the domain `dom`.
    fn unit_encoding(params: &ZkPcsParams, dom: &AffineDomain, k: usize) -> Vec<BinExt> {
        let mut p = vec![BinExt::ZERO; 1 << params.v()];
        p[k] = BinExt::ONE;
        affine_ntt(&p, params.d0(), dom, 0)
    }

    /// Domain point `i` of the shipped affine domain: `X^d0 + i` (its bits are the coordinates in
    /// the basis `1, X, ..., X^(d0-1)`). Pinned by `low_basis_has_degree_j`.
    fn domain_point(params: &ZkPcsParams, i: usize) -> BinExt {
        BinExt::from_gf64(GF2_64((1u64 << params.d0()) | i as u64))
    }

    /// Lemma 4.4 needs `W_l = X_(2^l)` (the first pad's basis polynomial, a factor of every pad's)
    /// to be nonzero at every point the query phase can open. On the shipped affine domain
    /// `X^d0 + span(1, ..., X^(d0-1))` it has no zero. On the linear subspace of the same
    /// dimension, the same twiddle bases with every shift `0`, its zeros are exactly the `2^l`
    /// points of `span(1, ..., X^(l-1))` (indices below `2^l`), where an opened symbol would carry
    /// no pad.
    #[test]
    fn pads_factor_has_no_zero_on_the_domain() {
        let params = ZkPcsParams::qrom_128(L).unwrap();
        let dom = AffineDomain::new(params.d0(), params.v());
        assert!(unit_encoding(&params, &dom, 1 << L).iter().all(|&x| x != BinExt::ZERO));
        let mut linear = AffineDomain::new(params.d0(), params.v());
        linear.sh.iter_mut().for_each(|s| *s = GF2_64(0));
        let zeros: Vec<usize> =
            unit_encoding(&params, &linear, 1 << L).iter().enumerate().filter(|(_, x)| **x == BinExt::ZERO).map(|(i, _)| i).collect();
        assert_eq!(zeros, (0..1usize << L).collect::<Vec<_>>());
    }

    /// The novel basis's high polynomials factor as `X_(2^l + j) = W_l X_j` for every pad
    /// `j < kappa < 2^l`, pointwise on the shipped domain: the hypothesis `hH` of
    /// `Dsig.Crypto.PadsInterpolation.pads_right_inverse`. Also `q = kappa`: the stage-0 symbols the
    /// query phase opens, `queries * 2^fold_0`, are exactly as many as the pads.
    #[test]
    fn high_basis_is_the_factor_times_the_low_basis() {
        let params = ZkPcsParams::qrom_128(L).unwrap();
        assert!(params.pads < 1 << L, "every pad index j stays below 2^l");
        assert_eq!(params.pads, params.queries << params.fold_schedule[0], "q = kappa");
        let dom = AffineDomain::new(params.d0(), params.v());
        let w = unit_encoding(&params, &dom, 1 << L);
        for j in 0..params.pads {
            let (hi, lo) = (unit_encoding(&params, &dom, (1 << L) + j), unit_encoding(&params, &dom, j));
            assert!(hi.iter().zip(&lo).zip(&w).all(|((&h, &x), &f)| h == f * x), "pad {j}");
        }
    }

    /// The leading divided difference `f[x_0, ..., x_n]` of the points `xs` and values `ys`.
    fn leading_divided_difference(xs: &[BinExt], ys: &[BinExt]) -> BinExt {
        let mut d = ys.to_vec();
        for k in 1..xs.len() {
            for i in (k..xs.len()).rev() {
                d[i] = (d[i] + d[i - 1]) * (xs[i] + xs[i - k]).inverse();
            }
        }
        d[xs.len() - 1]
    }

    /// `X_j` has degree exactly `j` (the hypothesis `hlead` of `pads_right_inverse`, with
    /// `C_(j,j)` its leading coefficient): on the first `j + 1` domain points its leading divided
    /// difference is nonzero, and on the first `j + 2` it is zero. The domain's point order is
    /// pinned first: `X_1 = X` evaluates to the point itself.
    #[test]
    fn low_basis_has_degree_j() {
        let params = ZkPcsParams::qrom_128(L).unwrap();
        let dom = AffineDomain::new(params.d0(), params.v());
        let x1 = unit_encoding(&params, &dom, 1);
        assert!((0..x1.len()).all(|i| x1[i] == domain_point(&params, i)), "point i is X^d0 + i");
        for j in (0..=40).chain([63, 64, 65, 100, 255, 256, 257, params.pads - 1]) {
            let e = unit_encoding(&params, &dom, j);
            let xs: Vec<BinExt> = (0..j + 2).map(|i| domain_point(&params, i)).collect();
            assert_ne!(leading_divided_difference(&xs[..j + 1], &e[..j + 1]), BinExt::ZERO, "degree of X_{j} is at least j");
            assert_eq!(leading_divided_difference(&xs, &e[..j + 2]), BinExt::ZERO, "degree of X_{j} is at most j");
        }
    }

    /// Structured test weights on `L` variables: a sparse one, ring weights (completely folded
    /// and partially free), and streaming `Weight::Eq` weights (small and full-width).
    fn structured(s: &mut impl FnMut() -> BinExt) -> Vec<Weight<'static>> {
        let small: Vec<BinExt> = (0..3).map(|_| s()).collect();
        let big: Vec<BinExt> = (0..L - 1).map(|_| s()).collect();
        let eq_small: Vec<BinExt> = (0..4).map(|_| s()).collect();
        let eq_full: Vec<BinExt> = (0..L).map(|_| s()).collect();
        vec![
            Weight::sparse([(5, s()), (900, s()), (5, s()), (4095, s())]),
            Weight::Ring { at: 37 << 3, z_hi: small, alpha: s() },
            Weight::Ring { at: 1 << (L - 1), z_hi: big, alpha: s() },
            Weight::Eq { at: 11 << 4, z: eq_small },
            Weight::Eq { at: 0, z: eq_full },
        ]
    }

    /// Every structured weight folds to the same values as its table, at every number of folded
    /// variables.
    #[test]
    fn structured_weights_fold_like_their_tables() {
        let mut s = sampler(9);
        for w in structured(&mut s) {
            let dense = Weight::Dense(std::borrow::Cow::Owned(w.to_dense(L)));
            for m in 0..=L {
                let r: Vec<BinExt> = (0..m).map(|_| s()).collect();
                assert_eq!(w.folded(&r, L), dense.folded(&r, L), "{w:?} folded at {m} variables");
            }
        }
    }

    /// The structured verifier accepts honest openings of structured queries, rejects a false
    /// value, and rejects a ring weight other than the one the proof was made for; a sparse weight
    /// gives the same proof as its table.
    #[test]
    fn structured_queries_open_verify_and_bind() {
        let (params, msg, _) = setup(3);
        let mut s = sampler(4);
        let qs: Vec<Query> = structured(&mut s).into_iter().map(|w| {
            let v = dot(&w.to_dense(L), &msg);
            (w, v)
        }).collect();
        let run = |qs: &[Query]| {
            let (c, st) = commit(&params, &msg, sampler_wide(5));
            let mut t = BinTranscript::new(b"zkpcs-test");
            (c, open_structured(st, qs, &mut t).unwrap())
        };
        let check = |c: &ZkCommitment, qs: &[Query], p: &ZkPcsProof| {
            verify_structured(&params, c, qs, p, &mut BinTranscript::new(b"zkpcs-test"))
        };
        let (c, p) = run(&qs);
        check(&c, &qs, &p).unwrap();

        let mut bad = qs.clone();
        bad[2].1 ^= BinExt::ONE;
        assert!(check(&c, &bad, &p).is_err(), "false ring value");
        let mut other = qs.clone();
        if let Weight::Ring { alpha, .. } = &mut other[1].0 {
            *alpha ^= BinExt::ONE;
        }
        other[1].1 = dot(&other[1].0.to_dense(L), &msg);
        assert!(check(&c, &other, &p).is_err(), "another ring weight with its true value");

        let as_table: Vec<Query> = qs.iter().map(|(w, v)| match w {
            Weight::Sparse(_) => (Weight::Dense(std::borrow::Cow::Owned(w.to_dense(L))), *v),
            _ => (w.clone(), *v),
        }).collect();
        assert_eq!(run(&as_table).1, p, "a sparse weight binds like its table");
        check(&c, &as_table, &p).unwrap();
    }
}
