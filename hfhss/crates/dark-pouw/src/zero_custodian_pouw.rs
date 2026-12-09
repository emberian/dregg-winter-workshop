// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Zero-custodian `Dark-PoUW`: one client, one untrusted miner, no committee and no client-side hint.
//!
//! The three-custodian path (`bonsai_ternary_pouw`) keeps a long-lived key and secret hints `S_p * W` with the
//! custodians. Here the roles of key and public matrix are swapped (the SimplePIR orientation): the matrix
//! `A` is public and fixed per registered weight, the hint `H = A * W mod Q5` is public, and the client's
//! secret `S` is ephemeral. The client never downloads `H`; it sends encryptions of the entries of `S` and the
//! miner returns an encryption of `S * H` (the hint-compression idea of SandwichPIR, ePrint 2026/1816, §2.2).
//!
//! Unlike the trace-based ring packing used there, each scalar `S[m, d]` is encrypted as a **constant**
//! polynomial of `R_q = Z_q[X] / (X^n + 1)`. A constant times `h(X)` is `h` scaled coefficient by coefficient,
//! with no negacyclic wrap, so `sum_d S[m, d] * h_{d, j}(X)` has the `n` wanted inner products as its
//! coefficients. The miner therefore needs no automorphisms and no key-switching keys: in the NTT domain the
//! whole evaluation is one slotwise matrix product. The price is rate: one ring element per gadget digit of
//! one scalar ([`ZcParams::upload_bytes_per_row`]).
//!
//! ## Protocol
//!
//! * **Setup, once per registered weight, no secrets** ([`ZcServerLayer::setup`], [`verify_setup`]).
//!   `A = expand(seed, layer) in Z_{Q5}^{D x K}`, `H = A * W mod Q5` (settled by the `Q5`-lift check of
//!   `bonsai_ternary_pouw::settle_q5_lift`), columns of `H` in blocks of `n`, each centered entry split into
//!   five signed base-`2^8` digits, every digit polynomial transformed once ([`ZcHintNtt`]).
//! * **Session, once per secret `S`** ([`ZcSession`]). `S in {-1, 0, 1}^{M x D}`, an independent RLWE key
//!   `sk` (ternary, no relation to `S`), and for every `(m, d, k)` the `b` component of an encryption of the
//!   constant `DELTA_RLWE * 2^(8k) * S[m, d]`. The `a` components come from the public seed, so the `a` part of
//!   every output ciphertext is a public, session-independent value ([`ZcServerLayer::public_mask_row`]).
//! * **Query** ([`ZcSession::encrypt`]). `B = -S * A + E + Delta * X mod Q5`. One `S` may meet each layer's
//!   `A` at most once. Everything except `Delta * X` is independent of the activation, so
//!   [`ZcSession::precompute_pad`] can run ahead of time and [`ZcSession::encrypt_with_pad`] is one vector add;
//!   the mask relation does not involve `X` either and can be evaluated and settled before the query exists.
//! * **Miner** ([`ZcServerLayer::respond`]). `Y = B * W mod Q5` with its lift quotient `Z`, and
//!   `b* = sum_{d, k} b^_{m, d, k} (.) H^_{d, j}^{(k)}`.
//! * **Client** ([`ZcSession::verify_and_decrypt`]). Both relations are settled by public-coin Freivalds
//!   checks over the raw public operands (`W` for the product, `H^` for the mask) before the RLWE key is read:
//!   [`ZcSession::decrypt`] takes the two settlement tokens and nothing else from the miner. Then
//!   `S * H ~ round((b* - a' * sk) / DELTA_RLWE)`, and `round((Y + S * H) / Delta) = X * W` exactly.
//!
//! ## Verification never depends on a secret
//!
//! ePrint 2026/3039 ("When Verification Leaks") turns the accept/reject bit of a verifier that runs after, or
//! interleaved with, decryption into a decryption oracle. Here both checks are functions of values the miner
//! already holds (`B`, the uploaded `b^`, `W`, `H^` and its own answer), so the miner can compute the verdict
//! itself, and an answer that passes is, except with the Freivalds soundness error, the unique honest one.
//!
//! ## Parameters
//!
//! `Q_RLWE = 1 + 8192 * 333 * Q5` is a 61-bit prime, so `R_q` splits completely for every power-of-two
//! `n <= 4096` and `DELTA_RLWE * Q5 = -1 mod Q_RLWE`: a multiple of `Q5` in the plaintext costs one unit of
//! phase instead of a wrap. RLWE errors are uniform on `[-2^13, 2^13]`; at this modulus `n = 2048` is an
//! 80-bit-class ring and `n = 4096` a 128-bit-class one ([`ZcParams`]).
//!
//! Weights and hints are public by construction: this is the open-weight setting. What is hidden is `X` and
//! the product `X * W`.

use crate::barrett::Barrett;
use crate::bonsai_ternary_pouw::{settle_q5_lift, IntWeight, Mlwe5Ct, H5, Q5};
use crate::par::{par_chunks_mut, par_map};
use crate::proof_freivalds::{exact_int_gemm, res_i128_p61, signed_operand_digest, Settled, SettledRelation, SettledStatement};
use hfhss_benches::{reduce_p61_u128, P61};
use crate::xof::{ds, Digest, FieldStream, SeedSource, Ts};
use std::collections::HashSet;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex, OnceLock};

// ---------------------------------------------------------------------------------------------------------
// The RLWE field
// ---------------------------------------------------------------------------------------------------------

pub use hfhss_wire::zc::{
    add_q, center_q5, ct_leaf_digest, ct_row_digest, dot_slots, expand_rlwe_a,
    lwe_noise_tail_log2, mont_mul, mul_q, pow_q, redc, res_q, signed_digits, sub_q, ZcError,
    ZcParams, ZcReject, ZcResponse, DELTA_RLWE, QINV_NEG, Q_RLWE, R2, RLWE_COFACTOR,
    ZC_DIGIT_ABS_MAX, ZC_FAIL_LOG2_MAX, ZC_GADGET_T, ZC_RING_N_MAX, ZC_RLWE_ERR_BITS,
    ZC_SESSION_COLUMN_CAP,
};

const BQ5: Barrett = Barrett::new(Q5);

/// Negacyclic number-theoretic transform of `Z_q[X] / (X^n + 1)` backed by `hfhss-wire::zc::NegacyclicNtt`.
pub struct NegacyclicNtt {
    inner: hfhss_wire::zc::NegacyclicNtt,
}

impl NegacyclicNtt {
    fn new(n: usize) -> Self {
        Self { inner: hfhss_wire::zc::NegacyclicNtt::new(n) }
    }

    /// Shared table for ring degree `n`.
    pub fn for_degree(n: usize) -> Arc<Self> {
        static TABLES: OnceLock<Mutex<Vec<Arc<NegacyclicNtt>>>> = OnceLock::new();
        let mut tables = TABLES.get_or_init(|| Mutex::new(Vec::new())).lock().expect("NTT table lock");
        if let Some(t) = tables.iter().find(|t| t.degree() == n) {
            return t.clone();
        }
        let t = Arc::new(Self::new(n));
        tables.push(t.clone());
        t
    }

    pub fn degree(&self) -> usize {
        self.inner.degree()
    }

    pub fn forward(&self, a: &mut [u64]) {
        self.inner.forward(a);
    }

    pub fn inverse(&self, a: &mut [u64]) {
        self.inner.inverse(a);
    }
}

/// Public `A in Z_{Q5}^{D x K}` of one layer, row-major. Every layer has its own `A`, so one secret `S` meets
/// independent public matrices across layers.
pub fn expand_lwe_a(seed: &Digest, layer: u64, d: usize, k: usize) -> Vec<u64> {
    let mut a = vec![0u64; d * k];
    par_chunks_mut(&mut a, k.max(1), |row, out| {
        let mut h = Ts::new(ds::KEYGEN);
        h.absorb(seed).absorb(b"dark-pouw/zc/lwe-a/v1").absorb_u64(layer).absorb_u64(d as u64).absorb_u64(k as u64).absorb_u64(row as u64);
        let mut st = h.reader();
        for v in out {
            *v = st.next_below(Q5);
        }
    });
    a
}

/// Exact `left * W` over `Z` for centered `|left| <= H5`, split as `Y + Q5 * Z` with `Y` centered.
fn q5_product(left_c: &[i64], rows: usize, w: &IntWeight) -> (Vec<i64>, Vec<i32>) {
    let prod = exact_int_gemm(left_c, &w.w, rows, w.k, w.n);
    let y: Vec<i64> = par_map(prod.len(), |i| center_q5(BQ5.reduce_i128(prod[i])));
    let z = par_map(prod.len(), |i| ((prod[i] - y[i] as i128) / Q5 as i128) as i32);
    (y, z)
}

fn setup_context(seed: &Digest, layer: u64, params: &ZcParams, k: usize, n_cols: usize) -> Digest {
    let mut h = Ts::new(ds::FREIVALDS);
    h.absorb(b"dark-pouw/zc/setup/v1").absorb(seed).absorb_u64(layer);
    params.absorb(&mut h);
    h.absorb_u64(k as u64).absorb_u64(n_cols as u64);
    h.digest()
}

// ---------------------------------------------------------------------------------------------------------
// The public hint
// ---------------------------------------------------------------------------------------------------------

/// The settled hint `H = A * W mod Q5` as digit polynomials in the NTT domain, in Montgomery form, laid out
/// `[block j][r = d * 5 + k][slot i]`.
///
/// The only constructor is [`ZcHintNtt::from_settled`], so a value of this type is always the transform of a
/// hint that passed public settlement against the seed-derived `A` and a weight with digest [`Self::w_digest`].
pub struct ZcHintNtt {
    params: ZcParams,
    seed: Digest,
    layer: u64,
    k: usize,
    n_cols: usize,
    data: Vec<u64>,
    digest: Digest,
    w_digest: Digest,
}

impl ZcHintNtt {
    /// Transform a hint that `settle_q5_lift` accepted as `A_c * W = H + Q5 * Z` under [`setup_context`]. Refuses a
    /// token for another relation, shape, context or left operand than this layer's public `A`.
    pub fn from_settled(params: &ZcParams, seed: &Digest, layer: u64, settled: &Settled<Vec<i64>>) -> Option<Self> {
        let st = settled.statement();
        let (d, n, k, n_cols) = (params.d, params.ring_n, st.k, st.n);
        if st.relation != SettledRelation::Q5Lift || st.m != d || st.a_abs_max != H5 || st.context != setup_context(seed, layer, params, k, n_cols) {
            return None;
        }
        let a_c: Vec<i64> = expand_lwe_a(seed, layer, d, k).into_iter().map(center_q5).collect();
        if signed_operand_digest(&a_c, d, k, H5) != st.a_digest {
            return None;
        }
        let h_c = settled.value();
        let (ntt, blocks, row_len) = (NegacyclicNtt::for_degree(n), params.blocks(n_cols), params.ct_per_row() * n);
        let mut data = vec![0u64; blocks * row_len];
        // One chunk per `(block, d)`: the five digit polynomials of `H[d, j * n ..]`.
        par_chunks_mut(&mut data, ZC_GADGET_T * n, |idx, out| {
            let (j, dd) = (idx / d, idx % d);
            let cols = (n_cols - j * n).min(n);
            for (u, &v) in h_c[dd * n_cols + j * n..dd * n_cols + j * n + cols].iter().enumerate() {
                for (kk, &dig) in signed_digits(v).iter().enumerate() {
                    out[kk * n + u] = res_q(dig as i64);
                }
            }
            for poly in out.chunks_exact_mut(n) {
                ntt.forward(poly);
                for x in poly {
                    *x = mont_mul(*x, R2);
                }
            }
        });
        let mut h = Ts::new(ds::FREIVALDS);
        h.absorb(b"dark-pouw/zc/hint/v1").absorb(seed).absorb_u64(layer);
        params.absorb(&mut h);
        h.absorb_u64(k as u64).absorb_u64(n_cols as u64).absorb(&st.w_digest).absorb(&signed_operand_digest(h_c, d, n_cols, H5));
        Some(Self { params: *params, seed: *seed, layer, k, n_cols, data, digest: h.digest(), w_digest: st.w_digest })
    }

    /// Binds the seed, layer, dimensions, weight digest and every entry of `H`.
    pub fn digest(&self) -> Digest {
        self.digest
    }

    pub fn w_digest(&self) -> Digest {
        self.w_digest
    }

    pub fn bytes(&self) -> usize {
        8 * self.data.len()
    }

    fn block(&self, j: usize) -> &[u64] {
        let row_len = self.params.ct_per_row() * self.params.ring_n;
        &self.data[j * row_len..(j + 1) * row_len]
    }

    /// `out[j][i] = sum_r ct[r][i] * H^[j][r][i]` for one row of ciphertext components (`D * 5` polynomials in
    /// the NTT domain): the miner's whole mask evaluation.
    pub fn eval_row(&self, ct_row: &[u64]) -> Vec<u64> {
        let n = self.params.ring_n;
        assert_eq!(ct_row.len(), self.params.ct_per_row() * n);
        let blocks = self.params.blocks(self.n_cols);
        // Work items are `(block, chunk of r)`, so few blocks still use every core.
        let chunks = self.params.ct_per_row().div_ceil(EVAL_R_CHUNK);
        let parts = par_map(blocks * chunks, |idx| {
            let (j, c) = (idx / chunks, idx % chunks);
            let (lo, hi) = (c * EVAL_R_CHUNK * n, ((c + 1) * EVAL_R_CHUNK * n).min(ct_row.len()));
            let mut acc = vec![0u64; n];
            dot_slots(&mut acc, &ct_row[lo..hi], &self.block(j)[lo..hi], n);
            acc
        });
        let mut out = vec![0u64; blocks * n];
        for (idx, part) in parts.iter().enumerate() {
            for (a, &x) in out[idx / chunks * n..(idx / chunks + 1) * n].iter_mut().zip(part) {
                *a = add_q(*a, x);
            }
        }
        out
    }
}

/// Ciphertext polynomials per work item of [`ZcHintNtt::eval_row`].
const EVAL_R_CHUNK: usize = 256;

/// Public per-layer record a client needs: no weights, no hint.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ZcLayerParams {
    pub params: ZcParams,
    pub seed: Digest,
    pub layer: u64,
    pub k: usize,
    pub n_cols: usize,
    /// `Delta = 2^delta_bits` of the activation encoding.
    pub delta_bits: u32,
    /// Largest `|X * W|` entry the encoding window holds.
    pub msg_abs_max: i64,
    /// `max_n sum_k |W[k, n]|` and `max_n sum_k W[k, n]^2` of the settled weight.
    pub col_l1_max: u64,
    pub col_l2sq_max: u64,
    /// Rows of one call the failure budget was computed for.
    pub max_rows: usize,
    pub w_digest: Digest,
    pub hint_digest: Digest,
}

impl ZcLayerParams {
    /// Derive the record from a settled hint and the weight it was settled against. Chooses the smallest
    /// `Delta` whose quarter holds both noise terms: `|E * W| <= Delta / 4 - 1` (Bernstein, per call of
    /// `max_rows` rows) and the mask error [`ZcParams::mask_error_bound`] `<= Delta / 4`.
    pub fn derive(hint: &ZcHintNtt, w: &IntWeight, max_rows: usize) -> Option<Self> {
        if crate::proof_freivalds::weight_digest_i8(&w.w, w.k, w.n) != hint.w_digest || w.k != hint.k || w.n != hint.n_cols || max_rows == 0 {
            return None;
        }
        let (mut l1, mut l2) = (vec![0u64; w.n], vec![0u64; w.n]);
        let mut wmax = 0u32;
        for row in w.w.chunks_exact(w.n) {
            for ((a1, a2), &v) in l1.iter_mut().zip(&mut l2).zip(row) {
                let a = v.unsigned_abs() as u64;
                *a1 += a;
                *a2 += a * a;
                wmax = wmax.max(a as u32);
            }
        }
        let (col_l1_max, col_l2sq_max) = (l1.into_iter().max()?, l2.into_iter().max()?);
        let entries = max_rows.checked_mul(w.n)?;
        let eps = hint.params.mask_error_bound(entries);
        for delta_bits in 4..=36u32 {
            let delta = 1u64 << delta_bits;
            let tail = lwe_noise_tail_log2(col_l2sq_max, wmax, (delta / 4 - 1) as f64) + (entries as f64).log2();
            if tail <= ZC_FAIL_LOG2_MAX && eps <= delta / 4 {
                let msg_abs_max = ((H5 - delta / 2) / delta) as i64 - 1;
                return (msg_abs_max >= 1).then_some(Self {
                    params: hint.params, seed: hint.seed, layer: hint.layer, k: w.k, n_cols: w.n, delta_bits, msg_abs_max,
                    col_l1_max, col_l2sq_max, max_rows, w_digest: hint.w_digest, hint_digest: hint.digest,
                });
            }
        }
        None
    }

    pub fn delta(&self) -> u64 {
        1 << self.delta_bits
    }

    /// Largest `|x|` for which every `|x . W_n| <= msg_abs_max` whatever the signs (`0` if none).
    pub fn x_abs_max(&self) -> i64 {
        if self.col_l1_max == 0 { i8::MAX as i64 } else { (self.msg_abs_max / self.col_l1_max as i64).min(i8::MAX as i64) }
    }

    pub fn digest(&self) -> Digest {
        let mut h = Ts::new(ds::FREIVALDS);
        h.absorb(b"dark-pouw/zc/layer/v1").absorb(&self.seed).absorb_u64(self.layer);
        self.params.absorb(&mut h);
        h.absorb_u64(self.k as u64).absorb_u64(self.n_cols as u64).absorb_u32(self.delta_bits).absorb_u64(self.msg_abs_max as u64);
        h.absorb_u64(self.col_l1_max).absorb_u64(self.col_l2sq_max).absorb_u64(self.max_rows as u64);
        h.absorb(&self.w_digest).absorb(&self.hint_digest);
        h.digest()
    }

    /// Per row of `x` (`rows x K`): either the sup-norm bound or the Cauchy-Schwarz bound keeps every
    /// `|x . W_n|` inside the encoding window.
    pub fn check_window(&self, x: &[i8]) -> Result<(), ZcError> {
        let window = self.msg_abs_max as u128;
        for row in x.chunks_exact(self.k) {
            let sup = row.iter().map(|&v| v.unsigned_abs() as u128).max().unwrap_or(0);
            let l2sq: u128 = row.iter().map(|&v| (v as i64 * v as i64) as u128).sum();
            if sup * self.col_l1_max as u128 > window && l2sq * self.col_l2sq_max as u128 > window * window {
                return Err(ZcError::MessageRange);
            }
        }
        Ok(())
    }

    /// Context both settlements of one query of `rows` rows are bound to.
    pub fn query_context(&self, rows: usize) -> Digest {
        let mut h = Ts::new(ds::FREIVALDS);
        h.absorb(b"dark-pouw/zc/query/v1").absorb(&self.digest()).absorb_u64(rows as u64);
        h.digest()
    }
}

// ---------------------------------------------------------------------------------------------------------
// Server
// ---------------------------------------------------------------------------------------------------------

/// The miner's claim that `H = A * W mod Q5`: the centered hint and the lift quotient `A_c * W = H + Q5 * Z`.
pub struct ZcSetupClaim {
    pub h_c: Vec<i64>,
    pub z: Vec<i32>,
}

/// White-box setup check for anyone holding `W`: settle the claim against the seed-derived `A`, then transform.
pub fn verify_setup(params: &ZcParams, seed: &Digest, layer: u64, w: &IntWeight, claim: &ZcSetupClaim) -> Option<ZcHintNtt> {
    let a_c: Vec<i64> = expand_lwe_a(seed, layer, params.d, w.k).into_iter().map(center_q5).collect();
    let settled = settle_q5_lift(&a_c, w, &claim.h_c, &claim.z, params.d, &setup_context(seed, layer, params, w.k, w.n))?;
    ZcHintNtt::from_settled(params, seed, layer, &settled)
}

/// One query: `B = -S * A + E + Delta * X mod Q5`, `rows x K` residues.
#[derive(Clone)]
pub struct ZcQuery {
    pub layer: u64,
    pub rows: usize,
    pub k: usize,
    pub b: Vec<u64>,
}

impl ZcQuery {
    /// `5` bytes per entry (`Q5 < 2^40`).
    pub fn wire_bytes(&self) -> usize {
        8 + 5 * self.b.len()
    }

    pub fn centered(&self) -> Vec<i64> {
        self.b.iter().map(|&v| center_q5(v)).collect()
    }

    /// The same ciphertext body in the form the tile-mining pipeline (`mine_and_settle5`) consumes.
    pub fn as_mlwe5(&self, seed: &Digest) -> Mlwe5Ct {
        Mlwe5Ct { t_tok: self.rows, k: self.k, seed_a: *seed, batch: self.layer, b_body: self.b.clone() }
    }
}

/// Miner state for one registered weight: the public record and the transformed hint. Holds no secret.
pub struct ZcServerLayer {
    pub public: ZcLayerParams,
    pub hint: ZcHintNtt,
}

impl ZcServerLayer {
    /// Compute `H = A * W mod Q5`, settle it, and transform it. Returns the claim for third-party
    /// [`verify_setup`].
    pub fn setup(params: &ZcParams, seed: &Digest, layer: u64, w: &IntWeight, max_rows: usize) -> Option<(Self, ZcSetupClaim)> {
        let a_c: Vec<i64> = expand_lwe_a(seed, layer, params.d, w.k).into_iter().map(center_q5).collect();
        let (h_c, z) = q5_product(&a_c, params.d, w);
        drop(a_c);
        let claim = ZcSetupClaim { h_c, z };
        let hint = verify_setup(params, seed, layer, w, &claim)?;
        let public = ZcLayerParams::derive(&hint, w, max_rows)?;
        Some((Self { public, hint }, claim))
    }

    /// The `a` component of output row `m`: public, the same for every client and session (cacheable).
    pub fn public_mask_row(&self, m: usize) -> Vec<u64> {
        let p = &self.public.params;
        let mut a_row = vec![0u64; p.ct_per_row() * p.ring_n];
        par_chunks_mut(&mut a_row, p.ring_n, |r, out| expand_rlwe_a(&self.public.seed, p, m, r, out));
        self.hint.eval_row(&a_row)
    }

    /// `b*` for one uploaded row.
    pub fn eval_mask_row(&self, b_hat_row: &[u64]) -> Vec<u64> {
        self.hint.eval_row(b_hat_row)
    }

    /// `Y = B * W mod Q5` with its lift, through one exact integer GEMM.
    pub fn product(&self, w: &IntWeight, query: &ZcQuery) -> Option<(Vec<i64>, Vec<i32>)> {
        if query.layer != self.public.layer || query.k != w.k || query.b.len() != query.rows * query.k || query.b.iter().any(|&v| v >= Q5) {
            return None;
        }
        Some(q5_product(&query.centered(), query.rows, w))
    }

    /// The full answer to `query` given the session upload (`rows x D * 5 x n`, row-major).
    pub fn respond(&self, w: &IntWeight, query: &ZcQuery, upload: &[u64]) -> Option<ZcResponse> {
        let row_len = self.public.params.ct_per_row() * self.public.params.ring_n;
        if upload.len() != query.rows * row_len || upload.iter().any(|&v| v >= Q_RLWE) {
            return None;
        }
        let (y5, z) = self.product(w, query)?;
        let b_star = upload.chunks_exact(row_len).flat_map(|row| self.eval_mask_row(row)).collect();
        Some(ZcResponse { y5, z, b_star })
    }
}

// ---------------------------------------------------------------------------------------------------------
// Mask settlement
// ---------------------------------------------------------------------------------------------------------

/// What one mask settlement established: for every listed row `m`, both components of the output ciphertext
/// are the slotwise products of the public `a^` (from `seed`) and of the `b^` rows with these digests against
/// the hint with `hint_digest`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MaskStatement {
    pub params: ZcParams,
    pub seed: Digest,
    pub hint_digest: Digest,
    pub rows: usize,
    pub b_hat_digests: Vec<Digest>,
    pub context: Digest,
}

/// Evidence that `(a', b*)` passed [`settle_mask`] for `statement`. Fields are private and the only
/// constructor is that function, after every check passed.
pub struct MaskSettled {
    a_prime: Vec<u64>,
    b_star: Vec<u64>,
    statement: MaskStatement,
}

impl MaskSettled {
    pub fn statement(&self) -> &MaskStatement {
        &self.statement
    }
}

/// Digest of one uploaded row (`D * 5` polynomials), as [`settle_mask`] recomputes it.
pub fn upload_row_digest(params: &ZcParams, m: usize, row: &[u64]) -> Digest {
    assert_eq!(row.len(), params.ct_per_row() * params.ring_n);
    let leaves = par_map(params.ct_per_row(), |r| ct_leaf_digest(m, r, &row[r * params.ring_n..(r + 1) * params.ring_n]));
    ct_row_digest(m, &leaves)
}

/// Number of independent `Z_q` probes of the mask settlement (soundness error `q^-3 < 2^-182` per slot).
const MASK_PROBES: usize = 3;
/// Ciphertext polynomials processed per pass of the streaming check.
const MASK_R_CHUNK: usize = 64;

/// Public settlement of the mask relation, for rows `0..rows`:
/// `a'[m][j] = sum_r a^[m][r] (.) H^[j][r]` and `b*[m][j] = sum_r b^[m][r] (.) H^[j][r]` slot by slot over `Z_q`.
///
/// `a^` is expanded here from the public seed. `b^` is read through `b_hat(m, r, out)` (one polynomial at a
/// time, so a verifier that can regenerate its upload never holds it whole); the rows read must hash to
/// `b_hat_digests`. Three probes `v in Z_q^blocks` are hashed from the statement and all of `(a', b*)`; for
/// every row, component and slot the check is `sum_r ct[r][i] * (sum_j H^[j][r][i] v_j) = sum_j out[j][i] v_j`.
/// A wrong slot of a wrong row survives one probe with probability `1 / q`.
pub fn settle_mask(
    hint: &ZcHintNtt,
    rows: usize,
    b_hat_digests: &[Digest],
    b_hat: &(dyn Fn(usize, usize, &mut [u64]) + Sync),
    a_prime: &[u64],
    b_star: &[u64],
    context: &Digest,
) -> Option<MaskSettled> {
    let p = hint.params;
    let (n, blocks, ct_per_row) = (p.ring_n, p.blocks(hint.n_cols), p.ct_per_row());
    if rows == 0 || b_hat_digests.len() != rows || a_prime.len() != rows * blocks * n || b_star.len() != rows * blocks * n {
        return None;
    }
    if a_prime.iter().chain(b_star).any(|&v| v >= Q_RLWE) {
        return None;
    }
    let statement = MaskStatement { params: p, seed: hint.seed, hint_digest: hint.digest, rows, b_hat_digests: b_hat_digests.to_vec(), context: *context };

    let mut h = Ts::new(ds::FREIVALDS);
    h.absorb(b"dark-pouw/zc/mask-settlement/v1").absorb(context).absorb(&hint.seed).absorb(&hint.digest);
    p.absorb(&mut h);
    h.absorb_u64(rows as u64).absorb_u64(blocks as u64);
    for d in b_hat_digests {
        h.absorb(d);
    }
    let mut buf = [0u8; 4096];
    for part in [a_prime, b_star] {
        for chunk in part.chunks(512) {
            for (i, &v) in chunk.iter().enumerate() {
                buf[8 * i..8 * i + 8].copy_from_slice(&v.to_le_bytes());
            }
            h.absorb(&buf[..8 * chunk.len()]);
        }
    }
    let mut rd = h.reader();
    // Probes in Montgomery form, `[probe][block]`.
    let v: Vec<u64> = (0..MASK_PROBES * blocks).map(|_| mont_mul(rd.next_below(Q_RLWE), R2)).collect();

    // Right-hand sides `sum_j out[m][j][i] * v[l][j]`, laid out `[row][component][probe][slot]`.
    let rhs = |out: &[u64], m: usize, l: usize| -> Vec<u64> {
        let mut acc = vec![0u64; n];
        for j in 0..blocks {
            let vj = v[l * blocks + j];
            for (a, &x) in acc.iter_mut().zip(&out[(m * blocks + j) * n..(m * blocks + j + 1) * n]) {
                *a = add_q(*a, mont_mul(x, vj));
            }
        }
        acc
    };

    // Left-hand sides accumulate over chunks of `r`; each chunk needs `H^ v` for its polynomials only.
    let chunks = ct_per_row.div_ceil(MASK_R_CHUNK);
    let lhs_total = Mutex::new(vec![0u64; rows * 2 * MASK_PROBES * n]);
    let per_chunk = par_map(chunks, |c| {
        let (r0, r1) = (c * MASK_R_CHUNK, ((c + 1) * MASK_R_CHUNK).min(ct_per_row));
        let len = r1 - r0;
        // `hv[l][r][i] = sum_j H^[j][r][i] * v[l][j]`, in Montgomery form (both factors are).
        let mut hv = vec![0u64; MASK_PROBES * len * n];
        for j in 0..blocks {
            let hb = &hint.block(j)[r0 * n..r1 * n];
            for l in 0..MASK_PROBES {
                let vj = v[l * blocks + j];
                for (dst, &x) in hv[l * len * n..(l + 1) * len * n].iter_mut().zip(hb) {
                    *dst = add_q(*dst, mont_mul(x, vj));
                }
            }
        }
        let mut lhs = vec![0u64; rows * 2 * MASK_PROBES * n];
        let mut leaves = Vec::with_capacity(rows * len);
        let mut ct = vec![0u64; len * n];
        let mut in_range = true;
        for m in 0..rows {
            for comp in 0..2 {
                for (i, poly) in ct.chunks_exact_mut(n).enumerate() {
                    if comp == 0 {
                        expand_rlwe_a(&hint.seed, &p, m, r0 + i, poly);
                    } else {
                        b_hat(m, r0 + i, poly);
                        in_range &= poly.iter().all(|&x| x < Q_RLWE);
                        leaves.push(ct_leaf_digest(m, r0 + i, poly));
                    }
                }
                for l in 0..MASK_PROBES {
                    let base = ((m * 2 + comp) * MASK_PROBES + l) * n;
                    dot_slots(&mut lhs[base..base + n], &ct, &hv[l * len * n..(l + 1) * len * n], n);
                }
            }
        }
        for (a, &x) in lhs_total.lock().expect("mask accumulator lock").iter_mut().zip(&lhs) {
            *a = add_q(*a, x);
        }
        (leaves, in_range)
    });
    if per_chunk.iter().any(|(_, ok)| !ok) {
        return None;
    }
    for m in 0..rows {
        let leaves: Vec<Digest> = per_chunk
            .iter()
            .enumerate()
            .flat_map(|(c, (lv, _))| {
                let len = ((c + 1) * MASK_R_CHUNK).min(ct_per_row) - c * MASK_R_CHUNK;
                lv[m * len..(m + 1) * len].iter().copied()
            })
            .collect();
        if ct_row_digest(m, &leaves) != b_hat_digests[m] {
            return None;
        }
    }
    let lhs_total = lhs_total.into_inner().expect("mask accumulator lock");
    let checks = par_map(rows * 2 * MASK_PROBES, |idx| {
        let (m, comp, l) = (idx / (2 * MASK_PROBES), idx / MASK_PROBES % 2, idx % MASK_PROBES);
        lhs_total[idx * n..(idx + 1) * n] == rhs(if comp == 0 { a_prime } else { b_star }, m, l)[..]
    });
    checks.into_iter().all(|ok| ok).then(|| MaskSettled { a_prime: a_prime.to_vec(), b_star: b_star.to_vec(), statement })
}

// ---------------------------------------------------------------------------------------------------------
// Client
// ---------------------------------------------------------------------------------------------------------

/// The activation-independent part of one query, `-S * A + E mod Q5` (`rows x K`), for one layer.
///
/// A pad is consumed by [`ZcSession::encrypt_with_pad`]: two activations under one pad would differ by
/// exactly `Delta * (X1 - X2)`. It is not `Clone`, and dropping it erases it.
pub struct ZcPad {
    layer_digest: Digest,
    layer: u64,
    rows: usize,
    k: usize,
    b_mask: Vec<u64>,
}

impl Drop for ZcPad {
    fn drop(&mut self) {
        for v in self.b_mask.iter_mut() {
            unsafe { std::ptr::write_volatile(v, 0) };
        }
        std::sync::atomic::compiler_fence(Ordering::SeqCst);
    }
}

/// Client-side record of one sent query: the centered `B` needed to settle the product.
pub struct ZcPending {
    layer_digest: Digest,
    rows: usize,
    b_c: Vec<i64>,
}

impl ZcPending {
    /// The centered query body (`rows x K`), the left operand of the product settlement.
    pub fn centered(&self) -> &[i64] {
        &self.b_c
    }
}

/// One client session: a secret `S` (`rows x D`, ternary), an independent RLWE key, and the row digests of
/// its upload. Dropping it erases the secrets.
pub struct ZcSession {
    params: ZcParams,
    seed: Digest,
    rows: usize,
    key: Digest,
    s: Vec<i8>,
    /// NTT of the RLWE key, Montgomery form.
    sk_hat: Vec<u64>,
    ntt: Arc<NegacyclicNtt>,
    used_layers: HashSet<u64>,
    columns_used: u64,
    /// Digest of each row as it was produced by [`ZcSession::upload_row`]; `None` until then.
    upload_digests: Vec<Option<Digest>>,
    sk_decryptions: AtomicU64,
}

impl Drop for ZcSession {
    fn drop(&mut self) {
        // Volatile writes so the erasure survives optimisation.
        for b in self.key.iter_mut() {
            unsafe { std::ptr::write_volatile(b, 0) };
        }
        for b in self.s.iter_mut() {
            unsafe { std::ptr::write_volatile(b, 0) };
        }
        for b in self.sk_hat.iter_mut() {
            unsafe { std::ptr::write_volatile(b, 0) };
        }
        std::sync::atomic::compiler_fence(Ordering::SeqCst);
    }
}

/// Uniform on `{-1, 0, 1}`.
#[inline]
fn sample_ternary(st: &mut FieldStream) -> i8 {
    st.next_mod(3) as i8 - 1
}

impl ZcSession {
    /// A fresh session of `rows` secret rows under the public `seed`.
    pub fn new(params: &ZcParams, seed: &Digest, rows: usize, entropy: &SeedSource) -> Self {
        assert!(rows >= 1);
        let key = entropy.draw(b"dark-pouw/zc/session");
        let ntt = NegacyclicNtt::for_degree(params.ring_n);
        let stream = |label: &[u8]| {
            let mut h = Ts::new(ds::KEYGEN);
            h.absorb(&key).absorb(label);
            h.reader()
        };
        let mut st = stream(b"dark-pouw/zc/s/v1");
        let s: Vec<i8> = (0..rows * params.d).map(|_| sample_ternary(&mut st)).collect();
        let mut st = stream(b"dark-pouw/zc/rlwe-sk/v1");
        let mut sk_hat: Vec<u64> = (0..params.ring_n).map(|_| res_q(sample_ternary(&mut st) as i64)).collect();
        ntt.forward(&mut sk_hat);
        for x in &mut sk_hat {
            *x = mont_mul(*x, R2);
        }
        Self {
            params: *params, seed: *seed, rows, key, s, sk_hat, ntt, used_layers: HashSet::new(), columns_used: 0,
            upload_digests: vec![None; rows], sk_decryptions: AtomicU64::new(0),
        }
    }

    pub fn rows(&self) -> usize {
        self.rows
    }

    /// Long-lived client state in bytes: the session key, `S`, the RLWE key and the upload digests.
    pub fn state_bytes(&self) -> usize {
        32 + self.s.len() + 8 * self.sk_hat.len() + 33 * self.upload_digests.len()
    }

    /// How many times decryption has read the RLWE key.
    pub fn sk_decryptions(&self) -> u64 {
        self.sk_decryptions.load(Ordering::SeqCst)
    }

    /// The `b` component of ciphertext `(m, r)`, `r = d * 5 + k`, in the NTT domain:
    /// `b^ = a^ (.) sk^ + NTT(e) + DELTA_RLWE * 2^(8k) * S[m, d]` (a constant polynomial is constant in every slot).
    pub fn upload_poly(&self, m: usize, r: usize, out: &mut [u64]) {
        let (n, d, k) = (self.params.ring_n, r / ZC_GADGET_T, r % ZC_GADGET_T);
        assert!(m < self.rows && d < self.params.d && out.len() == n);
        let mut h = Ts::new(ds::NOISE);
        h.absorb(&self.key).absorb(b"dark-pouw/zc/rlwe-e/v1").absorb_u64(m as u64).absorb_u64(r as u64);
        let mut st = h.reader();
        let half = 1i64 << ZC_RLWE_ERR_BITS;
        let mut e = vec![0u64; n];
        for x in &mut e {
            // 14 uniform bits shifted to `[-2^13, 2^13)`, plus one fair bit: symmetric on `[-2^13, 2^13]`.
            let bits = u16::from_le_bytes([st.next_byte(), st.next_byte()]);
            *x = res_q((bits & 0x3FFF) as i64 - half + (bits >> 15) as i64);
        }
        self.ntt.forward(&mut e);
        expand_rlwe_a(&self.seed, &self.params, m, r, out);
        let msg = mul_q(mul_q(DELTA_RLWE, 1u64 << (8 * k)), res_q(self.s[m * self.params.d + d] as i64));
        for ((b, &err), &sk) in out.iter_mut().zip(&e).zip(&self.sk_hat) {
            *b = add_q(add_q(mont_mul(*b, sk), err), msg);
        }
    }

    /// One uploaded row: `D * 5` polynomials. Records the row digest that later settlements are bound to.
    pub fn upload_row(&mut self, m: usize) -> Vec<u64> {
        let n = self.params.ring_n;
        let mut row = vec![0u64; self.params.ct_per_row() * n];
        par_chunks_mut(&mut row, n, |r, out| self.upload_poly(m, r, out));
        self.upload_digests[m] = Some(upload_row_digest(&self.params, m, &row));
        row
    }

    /// Digests of the uploaded rows, or `None` while any row has not been produced.
    pub fn upload_digests(&self) -> Option<Vec<Digest>> {
        self.upload_digests.iter().copied().collect()
    }

    /// The activation-independent part of a query to `lp`: `-S * A + E mod Q5`. Reserves the layer for this
    /// session (one `S` meets each layer's `A` once) and counts its columns against the sample cap.
    pub fn precompute_pad(&mut self, lp: &ZcLayerParams) -> Result<ZcPad, ZcError> {
        if lp.params != self.params || lp.seed != self.seed {
            return Err(ZcError::Params);
        }
        let (d, k) = (self.params.d, lp.k);
        if self.rows > lp.max_rows {
            return Err(ZcError::Shape);
        }
        if self.used_layers.contains(&lp.layer) {
            return Err(ZcError::LayerReused);
        }
        let columns = self.columns_used.checked_add(k as u64).filter(|&c| c <= ZC_SESSION_COLUMN_CAP).ok_or(ZcError::SampleCap)?;
        self.used_layers.insert(lp.layer);
        self.columns_used = columns;

        let a = expand_lwe_a(&self.seed, lp.layer, d, k);
        let mut b_mask = vec![0u64; self.rows * k];
        par_chunks_mut(&mut b_mask, k, |m, out| {
            // `|S A| <= D * Q5 < 2^52`.
            let mut acc = vec![0i64; k];
            for (dd, &sv) in self.s[m * d..(m + 1) * d].iter().enumerate() {
                let a_row = &a[dd * k..(dd + 1) * k];
                match sv {
                    1 => acc.iter_mut().zip(a_row).for_each(|(c, &v)| *c -= v as i64),
                    -1 => acc.iter_mut().zip(a_row).for_each(|(c, &v)| *c += v as i64),
                    _ => {}
                }
            }
            let mut h = Ts::new(ds::NOISE);
            h.absorb(&self.key).absorb(b"dark-pouw/zc/lwe-e/v1").absorb_u64(lp.layer).absorb_u64(m as u64);
            let mut st = h.reader();
            for (dst, &c) in out.iter_mut().zip(&acc) {
                // `+-1` with probability `1/4` each.
                let e = match st.next_mod(4) { 0 => 1i64, 1 => -1, _ => 0 };
                *dst = BQ5.reduce_i64(c + e);
            }
        });
        Ok(ZcPad { layer_digest: lp.digest(), layer: lp.layer, rows: self.rows, k, b_mask })
    }

    /// The online step: `B = pad + Delta * X mod Q5` for `x` (`rows x K`, row-major). Consumes the pad. A refused
    /// call (wrong shape, activation outside the window) also consumes it; the layer stays reserved.
    pub fn encrypt_with_pad(&self, lp: &ZcLayerParams, pad: ZcPad, x: &[i8]) -> Result<(ZcQuery, ZcPending), ZcError> {
        if pad.layer_digest != lp.digest() || pad.layer != lp.layer || lp.params != self.params || lp.seed != self.seed {
            return Err(ZcError::Params);
        }
        let k = lp.k;
        if pad.rows != self.rows || pad.k != k || x.len() != self.rows * k {
            return Err(ZcError::Shape);
        }
        lp.check_window(x)?;
        // `Delta * |x| < 2^36 * 2^7`, far inside the Barrett range.
        let delta = lp.delta() as i64;
        let b: Vec<u64> = pad.b_mask.iter().zip(x).map(|(&mask, &xv)| BQ5.reduce_i64(mask as i64 + delta * xv as i64)).collect();
        let query = ZcQuery { layer: lp.layer, rows: self.rows, k, b };
        let pending = ZcPending { layer_digest: lp.digest(), rows: self.rows, b_c: query.centered() };
        Ok((query, pending))
    }

    /// One-shot [`Self::precompute_pad`] and [`Self::encrypt_with_pad`]. The window check runs first, so an
    /// out-of-range activation does not spend the layer.
    pub fn encrypt(&mut self, lp: &ZcLayerParams, x: &[i8]) -> Result<(ZcQuery, ZcPending), ZcError> {
        if lp.params != self.params || lp.seed != self.seed {
            return Err(ZcError::Params);
        }
        if x.len() != self.rows * lp.k || self.rows > lp.max_rows {
            return Err(ZcError::Shape);
        }
        lp.check_window(x)?;
        let pad = self.precompute_pad(lp)?;
        self.encrypt_with_pad(lp, pad, x)
    }

    /// White-box verification followed by decryption. `w` and `hint` are the public operands (read, not kept);
    /// `a_prime` is the public mask (`rows x blocks x n`). Order: the product settlement, the mask settlement,
    /// and only then [`Self::decrypt`].
    pub fn verify_and_decrypt(
        &self, pending: &ZcPending, lp: &ZcLayerParams, w: &IntWeight, hint: &ZcHintNtt, a_prime: &[u64], resp: &ZcResponse,
    ) -> Result<Vec<i64>, ZcReject> {
        if hint.digest != lp.hint_digest || hint.w_digest != lp.w_digest || pending.layer_digest != lp.digest() || pending.rows != self.rows {
            return Err(ZcReject::Params);
        }
        let digests = self.upload_digests().ok_or(ZcReject::Binding)?;
        let ctx = lp.query_context(self.rows);
        let y = settle_q5_lift(&pending.b_c, w, &resp.y5, &resp.z, self.rows, &ctx).ok_or(ZcReject::Product)?;
        let mask = settle_mask(hint, self.rows, &digests, &|m, r, out| self.upload_poly(m, r, out), a_prime, &resp.b_star, &ctx)
            .ok_or(ZcReject::Mask)?;
        self.decrypt(pending, lp, &y, &mask)
    }

    /// Decrypt a settled answer: `X * W` (`rows x n_cols`) exactly. Accepts only the two settlement tokens;
    /// every binding is compared before the RLWE key is read.
    pub fn decrypt(&self, pending: &ZcPending, lp: &ZcLayerParams, y: &Settled<Vec<i64>>, mask: &MaskSettled) -> Result<Vec<i64>, ZcReject> {
        let (n, n_cols, rows) = (self.params.ring_n, lp.n_cols, self.rows);
        let blocks = self.params.blocks(n_cols);
        let ctx = lp.query_context(rows);
        let (ys, ms) = (y.statement(), &mask.statement);
        let product_bound = ys.relation == SettledRelation::Q5Lift
            && (ys.m, ys.k, ys.n, ys.a_abs_max) == (rows, lp.k, n_cols, H5)
            && ys.w_digest == lp.w_digest
            && ys.context == ctx
            && pending.layer_digest == lp.digest()
            && ys.a_digest == signed_operand_digest(&pending.b_c, rows, lp.k, H5);
        let mask_bound = ms.params == self.params
            && ms.seed == self.seed
            && ms.hint_digest == lp.hint_digest
            && ms.rows == rows
            && self.upload_digests().is_some_and(|d| d == ms.b_hat_digests)
            && ms.context == ctx;
        if !product_bound || !mask_bound || lp.params != self.params || lp.seed != self.seed {
            return Err(ZcReject::Binding);
        }

        self.sk_decryptions.fetch_add(1, Ordering::SeqCst);
        let (y5, delta, half_q) = (y.value(), lp.delta() as i64, Q_RLWE / 2);
        let mut out = vec![0i64; rows * n_cols];
        // One chunk per `(row, block)`.
        let phases = par_map(rows * blocks, |idx| {
            let (a, b) = (&mask.a_prime[idx * n..(idx + 1) * n], &mask.b_star[idx * n..(idx + 1) * n]);
            let mut phase: Vec<u64> = a.iter().zip(b).zip(&self.sk_hat).map(|((&av, &bv), &sk)| sub_q(bv, mont_mul(av, sk))).collect();
            self.ntt.inverse(&mut phase);
            phase
        });
        for (idx, phase) in phases.iter().enumerate() {
            let (m, j) = (idx / blocks, idx % blocks);
            let cols = (n_cols - j * n).min(n);
            for (u, &p) in phase[..cols].iter().enumerate() {
                // Nearest multiple of `DELTA_RLWE` to the centered phase, as a residue modulo `Q5`.
                let (mag, neg) = if p > half_q { (Q_RLWE - p, true) } else { (p, false) };
                let v = ((mag + DELTA_RLWE / 2) / DELTA_RLWE) % Q5;
                let sh = if neg && v != 0 { Q5 - v } else { v };
                let col = j * n + u;
                let noisy = center_q5(BQ5.reduce_i128(y5[m * n_cols + col] as i128 + sh as i128));
                out[m * n_cols + col] = (noisy + delta / 2).div_euclid(delta);
            }
        }
        Ok(out)
    }
}

// ---------------------------------------------------------------------------------------------------------
// Client sketch of the product settlement
// ---------------------------------------------------------------------------------------------------------

/// Secret probe columns of one [`ClientSettledSketch`] for the product relation (`p61^-4 < 2^-243`).
pub const SKETCH_TAU: usize = 4;
/// Columns of the setup hint projection `V_H = H_c * R[:, 0..3]` (`2560 * 3 * 8 = 61,440 B ~ 60 KiB` at `Standard128`).
pub const MASK_SETUP_TAU: usize = 3;
/// Independent `(v_blk, alpha)` Horner-slot-block probes over `Z_{Q_RLWE}` for the NTT-slot mask sketch:
/// soundness per probe `<= n / Q_RLWE <= 4096 / 2^60.87 < 2^-48.87`, across 4 probes `< 2^-195.4 << 2^-180`.
pub const MASK_SLOT_PROBES: usize = 4;

/// Compact NTT-slot linear sketch for the mask relation (`a'` and ahead-of-time session-bound `b*`)
/// plus `V_H` (`D x 3` = `61,440 B` at `D = 2560`) setup projection over `H_c`.
///
/// ## Information-Theoretic Boundary (Why `b*` Is Session-Bound Ahead of Time)
/// Because each fresh session draws independent per-`(r, i)` RLWE noise `e[m][r]` spanning all of
/// `F_{Q_RLWE}^{5D x n}`, any layer-only sketch built *before* `b^` exists that detects single-slot
/// NTT forgeries of `b*` with error `< 1/2` must store at least `H(H^[0,:,:]) >= D * n * log2(Q5)`
/// (`51.8 MiB` at `Standard128`). Here:
/// - `V_H` (`60 KiB`) and the `a'` Horner-slot-block sketch (`~1-4 KiB`) are session-independent
///   (built once per layer while `H` is at hand);
/// - `b*` does not depend on the activation `X`, so `bind_session_mask` binds the session's `b^`
///   into `b_star_sketch` (`32 B/row`) ahead of time before `H` is discarded, making the online
///   dual white-box settlement read **neither `W` nor `H`** in `< 0.3 ms` with `< 2^-195` soundness.
struct MaskSlotSketch {
    hint_digest: Digest,
    seed: Digest,
    params: ZcParams,
    blocks: usize,
    max_rows: usize,
    /// `V_H = H_c * R[:, 0..MASK_SETUP_TAU] mod p61` (`D x 3`, `61,440 B` at `D = 2560`).
    v_h_setup: Vec<u64>,
    /// Secret block weights in Montgomery form `[probe][block]`.
    v_blk: Vec<u64>,
    /// Secret Horner slot evaluation points `alpha[probe]` in Montgomery form.
    alpha: [u64; MASK_SLOT_PROBES],
    /// Expected `a'` sketches `[row][probe]` (`max_rows * 4` words).
    a_prime_sketch: Vec<u64>,
    /// Session-bound upload row digests + expected `b*` sketches `[row][probe]`.
    session_b_digests: Option<Vec<Digest>>,
    b_star_sketch: Vec<u64>,
}

impl MaskSlotSketch {
    /// Evaluate the `MASK_SLOT_PROBES` Horner-slot-block linear projections on one row (`blocks * n` words).
    fn eval_row_probes(&self, row: &[u64]) -> [u64; MASK_SLOT_PROBES] {
        let (n, blocks) = (self.params.ring_n, self.blocks);
        debug_assert_eq!(row.len(), blocks * n);
        let mut out = [0u64; MASK_SLOT_PROBES];
        for l in 0..MASK_SLOT_PROBES {
            let a = self.alpha[l];
            let mut acc = 0u64;
            for i in (0..n).rev() {
                let mut col = 0u64;
                for j in 0..blocks {
                    col = add_q(col, mont_mul(row[j * n + i], self.v_blk[l * blocks + j]));
                }
                acc = add_q(mont_mul(acc, a), col);
            }
            out[l] = acc;
        }
        out
    }

    fn state_bytes(&self) -> usize {
        8 * (self.v_h_setup.len()
            + self.v_blk.len()
            + MASK_SLOT_PROBES
            + self.a_prime_sketch.len()
            + self.b_star_sketch.len())
            + 32 * self.session_b_digests.as_ref().map_or(0, Vec::len)
    }

    fn erase(&mut self) {
        for v in self
            .v_h_setup
            .iter_mut()
            .chain(self.v_blk.iter_mut())
            .chain(self.alpha.iter_mut())
            .chain(self.a_prime_sketch.iter_mut())
            .chain(self.b_star_sketch.iter_mut())
        {
            unsafe { std::ptr::write_volatile(v, 0) };
        }
        self.session_b_digests = None;
    }
}

/// A client-held sketch that settles `B * W = Y + Q5 * Z` without reading `W` — and, when built with
/// [`Self::build_with_hint`] + [`Self::bind_session_mask`], also settles `(a', b*)` without reading `H`.
///
/// The client draws `SKETCH_TAU` secret probe columns `R in Z_{p61}^{N x tau}` from a 32-byte key and keeps
/// `V_W = W * R mod p61` (`K x tau`, built once while `W` is at hand) and `R` itself. A query is then checked as
/// `B V_W = (Y + Q5 Z) R mod p61` per row: `O(K tau + N tau)` work and no access to `W`. Both operands
/// are range-checked first, and `|B W - (Y + Q5 Z)| < p61` holds for every honest-range entry
/// ([`ClientSettledSketch::build`] refuses a layer where it could fail), so equality modulo `p61` is equality over `Z`.
///
/// Soundness is against a miner that does not know `R` (or the mask probes): a wrong product passes with
/// probability at most `p61^-4 < 2^-243` per row, and a wrong mask (`a'` or `b*`) passes with probability
/// at most `(n / Q_RLWE)^4 < 2^-195` per row. Any mismatch immediately retires and volatile-zeroizes the
/// entire sketch (`R`, `V_W`, and all mask probes), preserving the `ePrint 2026/3039` 1-bit leakage bound.
pub struct ClientSettledSketch {
    layer_digest: Digest,
    k: usize,
    n_cols: usize,
    w_digest: Digest,
    key: Digest,
    /// `V_W` as residues modulo `p61`, `[k][probe]`.
    v_w: Vec<u64>,
    /// The probe columns `R`, `[j][probe]`, held so a check does not regenerate them.
    r: Vec<u64>,
    /// Optional `~62 KiB` NTT-slot linear mask sketch (`V_H` setup + `a'` + session-bound `b*`).
    mask: Option<MaskSlotSketch>,
    retired: bool,
}

impl Drop for ClientSettledSketch {
    fn drop(&mut self) {
        self.erase();
    }
}

impl ClientSettledSketch {
    fn probe_stream(key: &Digest, layer_digest: &Digest) -> FieldStream {
        let mut h = Ts::new(ds::FREIVALDS);
        h.absorb(b"dark-pouw/zc/client-sketch/v1").absorb(key).absorb(layer_digest);
        h.reader()
    }

    /// `R` row-major `[j][probe]`.
    fn probes(&self) -> Vec<u64> {
        let mut st = Self::probe_stream(&self.key, &self.layer_digest);
        (0..self.n_cols * SKETCH_TAU).map(|_| st.next_below(P61)).collect()
    }

    /// Build the sketch for `lp` from the weight (read once, not kept). `None` if `w` is not the layer's
    /// weight or if the integer bound `|B W - (Y + Q5 Z)| < p61` cannot be guaranteed for this layer.
    pub fn build(lp: &ZcLayerParams, w: &IntWeight, entropy: &SeedSource) -> Option<Self> {
        if w.k != lp.k || w.n != lp.n_cols || crate::proof_freivalds::weight_digest_i8(&w.w, w.k, w.n) != lp.w_digest {
            return None;
        }
        let (zmax, total) = Self::bounds(lp);
        if total >= P61 as u128 || zmax > i32::MAX as u128 {
            return None;
        }
        let mut sk = Self {
            layer_digest: lp.digest(), k: lp.k, n_cols: lp.n_cols, w_digest: lp.w_digest,
            key: entropy.draw(b"dark-pouw/zc/client-sketch"), v_w: Vec::new(), r: Vec::new(), mask: None, retired: false,
        };
        sk.r = sk.probes();
        let r = &sk.r;
        // `|w| <= 127`, `R < 2^61`, `N < 2^20` terms per sum: positive and negative parts fit `u128`.
        sk.v_w = par_map(w.k * SKETCH_TAU, |idx| {
            let (kk, l) = (idx / SKETCH_TAU, idx % SKETCH_TAU);
            let (mut pos, mut neg) = (0u128, 0u128);
            for (j, &wv) in w.w[kk * w.n..(kk + 1) * w.n].iter().enumerate() {
                let t = wv.unsigned_abs() as u128 * r[j * SKETCH_TAU + l] as u128;
                if wv >= 0 { pos += t } else { neg += t }
            }
            let (pr, nr) = (reduce_p61_u128(pos), reduce_p61_u128(neg));
            if pr >= nr { pr - nr } else { pr + P61 - nr }
        });
        Some(sk)
    }

    /// `(z_max, total)`: the quotient bound and `H5 * l1 + H5 + Q5 * z_max`, as `settle_q5_lift` computes them.
    fn bounds(lp: &ZcLayerParams) -> (u128, u128) {
        let zmax = (H5 as u128) * (lp.col_l1_max as u128 + 1) / (Q5 as u128) + 1;
        (zmax, (H5 as u128) * (lp.col_l1_max as u128) + (H5 as u128) + (Q5 as u128) * zmax)
    }

    /// Build the full dual sketch (`V_W` + `~62 KiB` `V_H` setup + NTT-slot `a'` mask sketch) while `W` and
    /// `hint` are at hand once; neither `W` nor `H` needs to be retained afterwards.
    pub fn build_with_hint(
        lp: &ZcLayerParams,
        w: &IntWeight,
        hint: &ZcHintNtt,
        h_c: &[i64],
        entropy: &SeedSource,
    ) -> Option<Self> {
        if hint.digest != lp.hint_digest
            || hint.w_digest != lp.w_digest
            || hint.params != lp.params
            || hint.seed != lp.seed
            || h_c.len() != lp.params.d * lp.n_cols
        {
            return None;
        }
        let mut sk = Self::build(lp, w, entropy)?;
        let p = lp.params;
        let blocks = p.blocks(lp.n_cols);
        // `V_H_setup = H_c * R[:, 0..MASK_SETUP_TAU] mod p61` (`D x 3` u64s = 61,440 B at D = 2560).
        let r = &sk.r;
        let v_h_setup = par_map(p.d * MASK_SETUP_TAU, |idx| {
            let (dd, l) = (idx / MASK_SETUP_TAU, idx % MASK_SETUP_TAU);
            let mut acc = 0u64;
            for jc in (0..lp.n_cols).step_by(64) {
                let mut part = 0i128;
                for j in jc..(jc + 64).min(lp.n_cols) {
                    part += h_c[dd * lp.n_cols + j] as i128 * r[j * SKETCH_TAU + l] as i128;
                }
                acc = hfhss_benches::add_p61(acc, res_i128_p61(part));
            }
            acc
        });
        let mut h = Ts::new(ds::FREIVALDS);
        h.absorb(b"dark-pouw/zc/mask-slot-sketch/v1")
            .absorb(&sk.key)
            .absorb(&sk.layer_digest)
            .absorb(&hint.digest);
        let mut rd = h.reader();
        let v_blk: Vec<u64> = (0..MASK_SLOT_PROBES * blocks)
            .map(|_| mont_mul(rd.next_below(Q_RLWE), R2))
            .collect();
        let alpha: [u64; MASK_SLOT_PROBES] =
            std::array::from_fn(|_| mont_mul(rd.next_below(Q_RLWE), R2));

        let mut ms = MaskSlotSketch {
            hint_digest: hint.digest,
            seed: hint.seed,
            params: p,
            blocks,
            max_rows: lp.max_rows,
            v_h_setup,
            v_blk,
            alpha,
            a_prime_sketch: Vec::with_capacity(lp.max_rows * MASK_SLOT_PROBES),
            session_b_digests: None,
            b_star_sketch: Vec::new(),
        };
        let a_sketches: Vec<[u64; MASK_SLOT_PROBES]> = par_map(lp.max_rows, |m| {
            let mut a_row = vec![0u64; p.ct_per_row() * p.ring_n];
            for rr in 0..p.ct_per_row() {
                expand_rlwe_a(&hint.seed, &p, m, rr, &mut a_row[rr * p.ring_n..(rr + 1) * p.ring_n]);
            }
            let ap = hint.eval_row(&a_row);
            ms.eval_row_probes(&ap)
        });
        for row_sk in a_sketches {
            ms.a_prime_sketch.extend_from_slice(&row_sk);
        }
        sk.mask = Some(ms);
        Some(sk)
    }

    /// Ahead-of-time session mask binding (activation-independent, before `X` exists): binds `session`'s
    /// uploaded `b^` rows into `~32 B/row` Horner-slot-block projections so online settlement never reads `H`.
    pub fn bind_session_mask(&mut self, hint: &ZcHintNtt, session: &ZcSession) -> Result<(), ZcReject> {
        if self.retired {
            return Err(ZcReject::SketchRetired);
        }
        let ms = self.mask.as_mut().ok_or(ZcReject::Params)?;
        if hint.digest != ms.hint_digest
            || hint.seed != ms.seed
            || hint.params != ms.params
            || session.params != ms.params
            || session.seed != ms.seed
            || session.rows > ms.max_rows
        {
            return Err(ZcReject::Params);
        }
        let digests = session.upload_digests().ok_or(ZcReject::Binding)?;
        let p = ms.params;
        let b_sketches: Vec<[u64; MASK_SLOT_PROBES]> = (0..session.rows)
            .map(|m| {
                let mut b_row = vec![0u64; p.ct_per_row() * p.ring_n];
                par_chunks_mut(&mut b_row, p.ring_n, |rr, out| session.upload_poly(m, rr, out));
                let b_star = hint.eval_row(&b_row);
                ms.eval_row_probes(&b_star)
            })
            .collect();
        ms.b_star_sketch.clear();
        ms.b_star_sketch.reserve(session.rows * MASK_SLOT_PROBES);
        for row_sk in b_sketches {
            ms.b_star_sketch.extend_from_slice(&row_sk);
        }
        ms.session_b_digests = Some(digests);
        Ok(())
    }

    /// Bytes kept for the optional `V_H` + NTT-slot mask sketch (`~62 KiB` at `Standard128`).
    pub fn mask_sketch_bytes(&self) -> usize {
        self.mask.as_ref().map_or(0, MaskSlotSketch::state_bytes)
    }

    /// Bytes the client keeps: `V_W` (`K x tau`), `R` (`N x tau`), probe key, plus any mask sketch.
    pub fn state_bytes(&self) -> usize {
        8 * (self.v_w.len() + self.r.len()) + 32 + self.mask_sketch_bytes()
    }

    pub fn is_retired(&self) -> bool {
        self.retired
    }

    fn erase(&mut self) {
        for b in self.key.iter_mut() {
            unsafe { std::ptr::write_volatile(b, 0) };
        }
        for v in self.v_w.iter_mut().chain(self.r.iter_mut()) {
            unsafe { std::ptr::write_volatile(v, 0) };
        }
        if let Some(ms) = self.mask.as_mut() {
            ms.erase();
        }
        std::sync::atomic::compiler_fence(Ordering::SeqCst);
        self.retired = true;
    }

    /// Settle the miner's `(a', b*)` without reading `H`, using the bound NTT-slot linear sketch.
    /// Any mismatch retires and volatile-zeroizes the entire sketch before returning `Err(ZcReject::Mask)`.
    pub fn settle_mask_sketched(
        &mut self,
        lp: &ZcLayerParams,
        rows: usize,
        b_hat_digests: &[Digest],
        a_prime: &[u64],
        b_star: &[u64],
    ) -> Result<MaskSettled, ZcReject> {
        if self.retired {
            return Err(ZcReject::SketchRetired);
        }
        if self.layer_digest != lp.digest() {
            return Err(ZcReject::Params);
        }
        let (ok, statement) = {
            let ms = self.mask.as_ref().ok_or(ZcReject::Params)?;
            if ms.hint_digest != lp.hint_digest || ms.seed != lp.seed || ms.params != lp.params {
                return Err(ZcReject::Params);
            }
            let bound_digests = ms.session_b_digests.as_ref().ok_or(ZcReject::Binding)?;
            if rows == 0
                || rows > ms.max_rows
                || b_hat_digests != bound_digests.as_slice()
                || ms.b_star_sketch.len() != rows * MASK_SLOT_PROBES
            {
                return Err(ZcReject::Binding);
            }
            let row_words = ms.blocks * ms.params.ring_n;
            let in_bounds = a_prime.len() == rows * row_words
                && b_star.len() == rows * row_words
                && a_prime.iter().chain(b_star).all(|&v| v < Q_RLWE);
            let matched = in_bounds
                && (0..rows).all(|m| {
                    let a_got = ms.eval_row_probes(&a_prime[m * row_words..(m + 1) * row_words]);
                    let b_got = ms.eval_row_probes(&b_star[m * row_words..(m + 1) * row_words]);
                    a_got[..] == ms.a_prime_sketch[m * MASK_SLOT_PROBES..(m + 1) * MASK_SLOT_PROBES]
                        && b_got[..]
                            == ms.b_star_sketch[m * MASK_SLOT_PROBES..(m + 1) * MASK_SLOT_PROBES]
                });
            let st = MaskStatement {
                params: ms.params,
                seed: ms.seed,
                hint_digest: ms.hint_digest,
                rows,
                b_hat_digests: b_hat_digests.to_vec(),
                context: lp.query_context(rows),
            };
            (matched, st)
        };
        if !ok {
            self.erase();
            return Err(ZcReject::Mask);
        }
        Ok(MaskSettled {
            a_prime: a_prime.to_vec(),
            b_star: b_star.to_vec(),
            statement,
        })
    }

    /// Settle the miner's `(Y, Z)` for `pending` without reading `W`. Any failure retires the sketch.
    pub fn settle(&mut self, pending: &ZcPending, lp: &ZcLayerParams, y5: &[i64], z: &[i32]) -> Result<Settled<Vec<i64>>, ZcReject> {
        if self.retired {
            return Err(ZcReject::SketchRetired);
        }
        if self.layer_digest != lp.digest() || pending.layer_digest != self.layer_digest {
            return Err(ZcReject::Params);
        }
        let (rows, k, n) = (pending.rows, self.k, self.n_cols);
        let (zmax, _) = Self::bounds(lp);
        let ok = pending.b_c.len() == rows * k
            && y5.len() == rows * n
            && z.len() == rows * n
            && y5.iter().all(|&v| v.unsigned_abs() <= H5)
            && z.iter().all(|&v| v.unsigned_abs() as u128 <= zmax)
            && self.check_rows(&pending.b_c, y5, z, rows);
        if !ok {
            self.erase();
            return Err(ZcReject::Product);
        }
        let ctx = lp.query_context(rows);
        let Some(output_digest) = crate::bonsai_ternary_pouw::q5_lift_output_digest(&pending.b_c, y5, rows, k, n) else {
            self.erase();
            return Err(ZcReject::Product);
        };
        let statement = SettledStatement {
            relation: SettledRelation::Q5Lift, m: rows, k, n, a_abs_max: H5,
            a_digest: signed_operand_digest(&pending.b_c, rows, k, H5), w_digest: self.w_digest, output_digest,
            context: ctx,
        };
        Ok(Settled::issue(y5.to_vec(), statement))
    }

    fn check_rows(&self, b_c: &[i64], y5: &[i64], z: &[i32], rows: usize) -> bool {
        let (k, n) = (self.k, self.n_cols);
        let r = &self.r;
        par_map(rows, |m| {
            // `|b| < 2^39`, `V_W < 2^61`: `K < 2^13` terms stay below `2^113`.
            let mut lhs = [0i128; SKETCH_TAU];
            for (kk, &b) in b_c[m * k..(m + 1) * k].iter().enumerate() {
                for l in 0..SKETCH_TAU {
                    lhs[l] += b as i128 * self.v_w[kk * SKETCH_TAU + l] as i128;
                }
            }
            // `|y + Q5 z| < 2^59`, `R < 2^61`: chunks of 64 terms stay below `2^126`.
            let mut rhs = [0u64; SKETCH_TAU];
            for l in 0..SKETCH_TAU {
                let mut acc = 0u64;
                for jc in (0..n).step_by(64) {
                    let mut part = 0i128;
                    for j in jc..(jc + 64).min(n) {
                        let x = y5[m * n + j] as i128 + Q5 as i128 * z[m * n + j] as i128;
                        part += x * r[j * SKETCH_TAU + l] as i128;
                    }
                    acc = hfhss_benches::add_p61(acc, res_i128_p61(part));
                }
                rhs[l] = acc;
            }
            (0..SKETCH_TAU).all(|l| res_i128_p61(lhs[l]) == rhs[l])
        })
        .into_iter()
        .all(|ok| ok)
    }
}

impl ZcSession {
    /// [`Self::verify_and_decrypt`] with the product settled by the client sketch (no read of `W`). The mask
    /// relation is still settled publicly against `hint`. Both settlements precede the first use of the RLWE key.
    pub fn verify_and_decrypt_sketched(
        &self, sketch: &mut ClientSettledSketch, pending: &ZcPending, lp: &ZcLayerParams, hint: &ZcHintNtt, a_prime: &[u64],
        resp: &ZcResponse,
    ) -> Result<Vec<i64>, ZcReject> {
        if hint.digest != lp.hint_digest || hint.w_digest != lp.w_digest || pending.layer_digest != lp.digest() || pending.rows != self.rows {
            return Err(ZcReject::Params);
        }
        let digests = self.upload_digests().ok_or(ZcReject::Binding)?;
        let y = sketch.settle(pending, lp, &resp.y5, &resp.z)?;
        let ctx = lp.query_context(self.rows);
        let mask = settle_mask(hint, self.rows, &digests, &|m, r, out| self.upload_poly(m, r, out), a_prime, &resp.b_star, &ctx)
            .ok_or(ZcReject::Mask)?;
        self.decrypt(pending, lp, &y, &mask)
    }
    /// Dual white-box sketched settlement + decryption: **NEITHER `W` NOR `H` is read online!**
    /// Both the product sketch (`V_W`) and the `~62 KiB` NTT-slot mask sketch (`V_H` + Horner-slot
    /// probes) execute strictly before [`Self::decrypt`] touches `sk_hat`.
    pub fn verify_and_decrypt_dual_sketched(
        &self,
        sketch: &mut ClientSettledSketch,
        pending: &ZcPending,
        lp: &ZcLayerParams,
        a_prime: &[u64],
        resp: &ZcResponse,
    ) -> Result<Vec<i64>, ZcReject> {
        if pending.layer_digest != lp.digest() || pending.rows != self.rows {
            return Err(ZcReject::Params);
        }
        let digests = self.upload_digests().ok_or(ZcReject::Binding)?;
        let y = sketch.settle(pending, lp, &resp.y5, &resp.z)?;
        let mask = sketch.settle_mask_sketched(lp, self.rows, &digests, a_prime, &resp.b_star)?;
        self.decrypt(pending, lp, &y, &mask)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use hfhss_benches::SplitMix64;

    const SEED: Digest = [7u8; 32];

    fn small_weight(k: usize, n: usize, amp: i64, rng: &mut SplitMix64) -> IntWeight {
        let w: Vec<i8> = (0..k * n).map(|_| (rng.next_u64() % (2 * amp as u64 + 1)) as i64 - amp).map(|v| v as i8).collect();
        IntWeight::from_integers(k, n, w).expect("weight shape")
    }

    fn activations(lp: &ZcLayerParams, rows: usize, rng: &mut SplitMix64) -> Vec<i8> {
        let amp = lp.x_abs_max().max(1);
        (0..rows * lp.k).map(|_| ((rng.next_u64() % (2 * amp as u64 + 1)) as i64 - amp) as i8).collect()
    }

    fn clear_product(x: &[i8], w: &IntWeight, rows: usize) -> Vec<i64> {
        let xi: Vec<i64> = x.iter().map(|&v| v as i64).collect();
        exact_int_gemm(&xi, &w.w, rows, w.k, w.n).into_iter().map(|v| v as i64).collect()
    }

    /// A small deployment: the layer, a session with its whole upload, and the public mask.
    struct Toy {
        w: IntWeight,
        server: ZcServerLayer,
        session: ZcSession,
        upload: Vec<u64>,
        a_prime: Vec<u64>,
    }

    fn toy(d: usize, ring_n: usize, k: usize, n_cols: usize, rows: usize, tag: u64) -> Toy {
        let mut rng = SplitMix64::new(0x5EED_0000 + tag);
        let params = ZcParams::insecure_test(d, ring_n);
        let w = small_weight(k, n_cols, 6, &mut rng);
        let (server, _claim) = ZcServerLayer::setup(&params, &SEED, tag, &w, rows).expect("setup settles");
        let base = tag.to_le_bytes();
        let mut session = ZcSession::new(&params, &SEED, rows, &SeedSource::FixedForBenchmark(&base));
        let upload: Vec<u64> = (0..rows).flat_map(|m| session.upload_row(m)).collect();
        let a_prime: Vec<u64> = (0..rows).flat_map(|m| server.public_mask_row(m)).collect();
        Toy { w, server, session, upload, a_prime }
    }

    fn is_prime_u64(n: u64) -> bool {
        let pow = |mut b: u128, mut e: u64| {
            let mut r = 1u128;
            while e > 0 {
                if e & 1 == 1 { r = r * b % n as u128; }
                b = b * b % n as u128;
                e >>= 1;
            }
            r as u64
        };
        let (mut dd, mut s) = (n - 1, 0);
        while dd % 2 == 0 { dd /= 2; s += 1; }
        // These bases decide primality for every `n < 2^64`.
        [2u64, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37].iter().all(|&a| {
            let mut x = pow(a as u128, dd);
            if x == 1 || x == n - 1 { return true; }
            for _ in 1..s {
                x = (x as u128 * x as u128 % n as u128) as u64;
                if x == n - 1 { return true; }
            }
            false
        })
    }

    #[test]
    fn rlwe_modulus_is_an_ntt_prime_congruent_to_one_mod_q5() {
        assert!(is_prime_u64(Q_RLWE));
        assert!(Q_RLWE < 1 << 61);
        assert_eq!(Q_RLWE % (2 * ZC_RING_N_MAX as u64), 1);
        assert_eq!(Q_RLWE % Q5, 1);
        assert_eq!(DELTA_RLWE as u128 * Q5 as u128, Q_RLWE as u128 - 1);
        assert_eq!(Q_RLWE.wrapping_mul(QINV_NEG), u64::MAX);
        assert_eq!(mont_mul(mont_mul(123_456_789, R2), mont_mul(987_654_321, R2)), mont_mul(mul_q(123_456_789, 987_654_321), R2));
    }

    #[test]
    fn ntt_matches_schoolbook_negacyclic_product_and_inverts() {
        let mut rng = SplitMix64::new(11);
        for n in [2usize, 8, 64, 2048, 4096] {
            let ntt = NegacyclicNtt::for_degree(n);
            let a: Vec<u64> = (0..n).map(|_| rng.next_u64() % Q_RLWE).collect();
            let b: Vec<u64> = (0..n).map(|_| rng.next_u64() % Q_RLWE).collect();
            let (mut fa, mut fb) = (a.clone(), b.clone());
            ntt.forward(&mut fa);
            ntt.forward(&mut fb);
            let mut back = fa.clone();
            ntt.inverse(&mut back);
            assert_eq!(back, a);
            if n <= 64 {
                let mut want = vec![0u64; n];
                for i in 0..n {
                    for j in 0..n {
                        let t = mul_q(a[i], b[j]);
                        let idx = (i + j) % n;
                        want[idx] = if i + j < n { add_q(want[idx], t) } else { sub_q(want[idx], t) };
                    }
                }
                let mut got: Vec<u64> = fa.iter().zip(&fb).map(|(&x, &y)| mul_q(x, y)).collect();
                ntt.inverse(&mut got);
                assert_eq!(got, want);
            }
        }
    }

    #[test]
    fn constant_polynomial_is_constant_in_every_slot_and_scales_without_wrap() {
        let mut rng = SplitMix64::new(12);
        let n = 64;
        let ntt = NegacyclicNtt::for_degree(n);
        let c = 0x1234_5678_9ABCu64 % Q_RLWE;
        let mut konst = vec![0u64; n];
        konst[0] = c;
        ntt.forward(&mut konst);
        assert!(konst.iter().all(|&x| x == c));
        let h: Vec<u64> = (0..n).map(|_| rng.next_u64() % Q_RLWE).collect();
        let mut fh = h.clone();
        ntt.forward(&mut fh);
        let mut prod: Vec<u64> = fh.iter().map(|&x| mul_q(x, c)).collect();
        ntt.inverse(&mut prod);
        let want: Vec<u64> = h.iter().map(|&x| mul_q(x, c)).collect();
        assert_eq!(prod, want);
    }

    #[test]
    fn signed_digits_reconstruct_every_centered_residue_class() {
        let mut rng = SplitMix64::new(13);
        let edge = [0i64, 1, -1, 127, 128, -128, -129, 32767, 32768, H5 as i64, -(H5 as i64)];
        for v in edge.into_iter().chain((0..20_000).map(|_| (rng.next_u64() % Q5) as i64 - H5 as i64)) {
            let d = signed_digits(v);
            assert_eq!(d.iter().enumerate().map(|(k, &x)| (x as i64) << (8 * k)).sum::<i64>(), v);
        }
    }

    #[test]
    fn end_to_end_recovers_the_exact_product_with_a_partial_last_block() {
        // `n_cols = 150` over ring degree 64: two full blocks and one of 22 columns.
        let mut t = toy(40, 64, 96, 150, 3, 1);
        let mut rng = SplitMix64::new(21);
        let lp = t.server.public;
        let x = activations(&lp, 3, &mut rng);
        let (query, pending) = t.session.encrypt(&lp, &x).expect("in range");
        let resp = t.server.respond(&t.w, &query, &t.upload).expect("well-formed query");
        assert_eq!(t.session.sk_decryptions(), 0);
        let got = t.session.verify_and_decrypt(&pending, &lp, &t.w, &t.server.hint, &t.a_prime, &resp).expect("honest answer");
        assert_eq!(got, clear_product(&x, &t.w, 3));
        assert_eq!(t.session.sk_decryptions(), 1);
    }

    #[test]
    fn extreme_activations_at_the_window_edge_decrypt_exactly() {
        let mut t = toy(24, 32, 64, 40, 2, 2);
        let lp = t.server.public;
        let amp = lp.x_abs_max() as i8;
        assert!(amp >= 1);
        let x: Vec<i8> = (0..2 * lp.k).map(|i| if i % 3 == 0 { -amp } else { amp }).collect();
        let (query, pending) = t.session.encrypt(&lp, &x).expect("at the edge");
        let resp = t.server.respond(&t.w, &query, &t.upload).unwrap();
        let got = t.session.verify_and_decrypt(&pending, &lp, &t.w, &t.server.hint, &t.a_prime, &resp).unwrap();
        assert_eq!(got, clear_product(&x, &t.w, 2));
    }

    #[test]
    fn mask_error_stays_inside_the_certified_bound() {
        let t = toy(32, 64, 64, 64, 2, 3);
        let p = t.server.public.params;
        let ntt = NegacyclicNtt::for_degree(p.ring_n);
        let claim = {
            let a_c: Vec<i64> = expand_lwe_a(&SEED, 3, p.d, t.w.k).into_iter().map(center_q5).collect();
            q5_product(&a_c, p.d, &t.w).0
        };
        let bound = p.mask_error_bound(2 * t.w.n) as i64;
        for m in 0..2 {
            let b_star = t.server.eval_mask_row(&t.upload[m * p.ct_per_row() * p.ring_n..(m + 1) * p.ct_per_row() * p.ring_n]);
            let mut phase: Vec<u64> = t.a_prime[m * p.ring_n..(m + 1) * p.ring_n]
                .iter().zip(&b_star).zip(&t.session.sk_hat).map(|((&a, &b), &sk)| sub_q(b, mont_mul(a, sk))).collect();
            ntt.inverse(&mut phase);
            for (u, &ph) in phase.iter().enumerate() {
                let want: i128 = (0..p.d).map(|d| t.session.s[m * p.d + d] as i128 * claim[d * t.w.n + u] as i128).sum();
                let centered = if ph > Q_RLWE / 2 { ph as i128 - Q_RLWE as i128 } else { ph as i128 };
                let got = (centered + DELTA_RLWE as i128 / 2).div_euclid(DELTA_RLWE as i128);
                let err = (got - want).rem_euclid(Q5 as i128);
                let err = if err > H5 as i128 { err - Q5 as i128 } else { err };
                assert!(err.abs() <= bound as i128, "mask error {err} above bound {bound}");
            }
        }
    }

    #[test]
    fn one_session_serves_several_layers_but_never_one_layer_twice() {
        let mut rng = SplitMix64::new(31);
        let params = ZcParams::insecure_test(24, 32);
        let mut session = ZcSession::new(&params, &SEED, 2, &SeedSource::FixedForBenchmark(b"multi"));
        let upload: Vec<u64> = (0..2).flat_map(|m| session.upload_row(m)).collect();
        for layer in 0..3u64 {
            let w = small_weight(64, 48 + 8 * layer as usize, 5, &mut rng);
            let (server, _) = ZcServerLayer::setup(&params, &SEED, layer, &w, 2).unwrap();
            let lp = server.public;
            let x = activations(&lp, 2, &mut rng);
            let (query, pending) = session.encrypt(&lp, &x).unwrap();
            let resp = server.respond(&w, &query, &upload).unwrap();
            let a_prime: Vec<u64> = (0..2).flat_map(|m| server.public_mask_row(m)).collect();
            assert_eq!(session.verify_and_decrypt(&pending, &lp, &w, &server.hint, &a_prime, &resp).unwrap(), clear_product(&x, &w, 2));
            assert_eq!(session.encrypt(&lp, &x).err(), Some(ZcError::LayerReused));
        }
    }

    #[test]
    fn rejects_out_of_window_activations_and_foreign_layer_records() {
        let mut rng = SplitMix64::new(41);
        let params = ZcParams::insecure_test(24, 32);
        // Heavy columns shrink the window below the `int8` range.
        let w = IntWeight::from_integers(4096, 8, vec![127i8; 4096 * 8]).unwrap();
        let (server, _) = ZcServerLayer::setup(&params, &SEED, 9, &w, 1).unwrap();
        let lp = server.public;
        let mut session = ZcSession::new(&params, &SEED, 1, &SeedSource::FixedForBenchmark(b"range"));
        assert!(lp.x_abs_max() < 127);
        assert_eq!(session.encrypt(&lp, &vec![127i8; 4096]).err(), Some(ZcError::MessageRange));
        let ok = activations(&lp, 1, &mut rng);
        let mut other = lp;
        other.seed = [8u8; 32];
        assert_eq!(session.encrypt(&other, &ok).err(), Some(ZcError::Params));
        assert_eq!(session.encrypt(&lp, &ok[1..]).err(), Some(ZcError::Shape));
        assert!(session.encrypt(&lp, &ok).is_ok());
    }

    /// Every server-side perturbation below is refused, and refused before decryption reads the RLWE key.
    /// The set covers the answers a selective-failure adversary (ePrint 2026/3039) would probe with: shifts that
    /// would move one decrypted entry by exactly one unit if accepted, a tampered public mask (whose effect on
    /// the phase is a multiple of the key), single-slot faults, and row substitution.
    #[test]
    fn rejects_selective_failure_perturbations_before_the_rlwe_key_is_read() {
        let mut t = toy(40, 64, 96, 100, 2, 5);
        let mut rng = SplitMix64::new(51);
        let lp = t.server.public;
        let p = lp.params;
        let ntt = NegacyclicNtt::for_degree(p.ring_n);
        let (n, blocks) = (p.ring_n, p.blocks(lp.n_cols));
        let x = activations(&lp, 2, &mut rng);
        let (query, pending) = t.session.encrypt(&lp, &x).unwrap();
        let honest = t.server.respond(&t.w, &query, &t.upload).unwrap();

        // A coefficient-domain shift `c * X^u` of one output polynomial, applied in the NTT domain.
        let shifted = |polys: &[u64], row_block: usize, u: usize, c: u64| -> Vec<u64> {
            let mut delta = vec![0u64; n];
            delta[u] = c;
            ntt.forward(&mut delta);
            let mut out = polys.to_vec();
            for (dst, &dv) in out[row_block * n..(row_block + 1) * n].iter_mut().zip(&delta) {
                *dst = add_q(*dst, dv);
            }
            out
        };

        let mut attacks: Vec<(&str, ZcResponse, Vec<u64>, ZcReject)> = Vec::new();
        // Product side.
        let mut r = honest.clone();
        r.y5[7] += if r.y5[7] < 0 { 1 } else { -1 };
        attacks.push(("y5 off by one", r, t.a_prime.clone(), ZcReject::Product));
        let mut r = honest.clone();
        let d = lp.delta() as i64;
        r.y5[3] += if r.y5[3] + d > H5 as i64 { -d } else { d };
        attacks.push(("y5 shifted by Delta (one message unit)", r, t.a_prime.clone(), ZcReject::Product));
        let mut r = honest.clone();
        r.z[11] += 1;
        attacks.push(("lift quotient off by one", r, t.a_prime.clone(), ZcReject::Product));
        let mut r = honest.clone();
        let cols = lp.n_cols;
        let (lo, hi) = r.y5.split_at_mut(cols);
        lo.swap_with_slice(&mut hi[..cols]);
        attacks.push(("rows of Y swapped", r, t.a_prime.clone(), ZcReject::Product));
        // Mask side: a shift that decrypts as exactly one unit of the message.
        let mut r = honest.clone();
        r.b_star = shifted(&honest.b_star, 1, 5, mul_q(DELTA_RLWE, lp.delta()));
        attacks.push(("b* shifted by DELTA_RLWE * Delta at one coefficient", r, t.a_prime.clone(), ZcReject::Mask));
        let mut r = honest.clone();
        r.b_star = shifted(&honest.b_star, blocks, 0, 1);
        attacks.push(("b* shifted by one unit of phase", r, t.a_prime.clone(), ZcReject::Mask));
        let mut r = honest.clone();
        r.b_star[2 * n + 17] = add_q(r.b_star[2 * n + 17], 1);
        attacks.push(("one NTT slot of b* off by one", r, t.a_prime.clone(), ZcReject::Mask));
        let mut r = honest.clone();
        let (lo, hi) = r.b_star.split_at_mut(blocks * n);
        lo.swap_with_slice(hi);
        attacks.push(("rows of b* swapped", r, t.a_prime.clone(), ZcReject::Mask));
        // A tampered public mask moves the phase by `-delta * sk`: the key-dependent probe.
        attacks.push(("a' shifted by one at one coefficient", honest.clone(), shifted(&t.a_prime, 0, 9, 1), ZcReject::Mask));
        let mut a_bad = t.a_prime.clone();
        a_bad[(blocks + 1) * n + 3] = sub_q(a_bad[(blocks + 1) * n + 3], 1);
        attacks.push(("one NTT slot of a' off by one", honest.clone(), a_bad, ZcReject::Mask));
        // Consistent shift of both components by the same ciphertext of zero built from the public `a`.
        let mut r = honest.clone();
        let mut a_bad = t.a_prime.clone();
        for i in 0..n {
            r.b_star[i] = add_q(r.b_star[i], t.upload[i]);
            let mut a0 = vec![0u64; n];
            expand_rlwe_a(&SEED, &p, 0, 0, &mut a0);
            a_bad[i] = add_q(a_bad[i], a0[i]);
        }
        attacks.push(("a' and b* both shifted by an uploaded ciphertext", r, a_bad, ZcReject::Mask));

        for (name, resp, a_prime, want) in &attacks {
            let got = t.session.verify_and_decrypt(&pending, &lp, &t.w, &t.server.hint, a_prime, resp);
            assert_eq!(got.err(), Some(*want), "{name}");
            assert_eq!(t.session.sk_decryptions(), 0, "{name}: the RLWE key was read");
        }
        // Out-of-range residues are refused as malformed, also before the key.
        let mut r = honest.clone();
        r.b_star[0] = Q_RLWE;
        assert_eq!(t.session.verify_and_decrypt(&pending, &lp, &t.w, &t.server.hint, &t.a_prime, &r).err(), Some(ZcReject::Mask));
        assert_eq!(t.session.sk_decryptions(), 0);

        let got = t.session.verify_and_decrypt(&pending, &lp, &t.w, &t.server.hint, &t.a_prime, &honest).unwrap();
        assert_eq!(got, clear_product(&x, &t.w, 2));
        assert_eq!(t.session.sk_decryptions(), 1);
    }

    /// The verdict is a function of public values: a second session with different secrets, given the same
    /// public transcript shape, reaches the same accept/reject decision for the same class of answer, and the
    /// miner can recompute the mask verdict itself without any client secret.
    #[test]
    fn mask_verdict_is_recomputable_by_the_miner_from_public_values() {
        let mut t = toy(24, 32, 64, 48, 1, 6);
        let mut rng = SplitMix64::new(61);
        let lp = t.server.public;
        let p = lp.params;
        let n = p.ring_n;
        let x = activations(&lp, 1, &mut rng);
        let (query, _pending) = t.session.encrypt(&lp, &x).unwrap();
        let honest = t.server.respond(&t.w, &query, &t.upload).unwrap();
        let ctx = lp.query_context(1);
        // The miner holds the upload, so it reads `b^` from its own copy.
        let from_upload = |m: usize, r: usize, out: &mut [u64]| out.copy_from_slice(&t.upload[(m * p.ct_per_row() + r) * n..(m * p.ct_per_row() + r + 1) * n]);
        let digests = vec![upload_row_digest(&p, 0, &t.upload)];
        assert_eq!(Some(digests.clone()), t.session.upload_digests());
        assert!(settle_mask(&t.server.hint, 1, &digests, &from_upload, &t.a_prime, &honest.b_star, &ctx).is_some());
        let mut bad = honest.b_star.clone();
        bad[5] = add_q(bad[5], 1);
        assert!(settle_mask(&t.server.hint, 1, &digests, &from_upload, &t.a_prime, &bad, &ctx).is_none());
        // A row that does not hash to the stated digest is refused.
        let tampered = |m: usize, r: usize, out: &mut [u64]| {
            from_upload(m, r, out);
            if r == 3 { out[0] = add_q(out[0], 1); }
        };
        assert!(settle_mask(&t.server.hint, 1, &digests, &tampered, &t.a_prime, &honest.b_star, &ctx).is_none());
    }

    #[test]
    fn decrypt_refuses_tokens_bound_to_another_query_or_session() {
        let mut t = toy(24, 32, 64, 48, 1, 7);
        let mut rng = SplitMix64::new(71);
        let lp = t.server.public;
        let x = activations(&lp, 1, &mut rng);
        let (query, pending) = t.session.encrypt(&lp, &x).unwrap();
        let resp = t.server.respond(&t.w, &query, &t.upload).unwrap();
        let ctx = lp.query_context(1);
        let y = settle_q5_lift(&pending.b_c, &t.w, &resp.y5, &resp.z, 1, &ctx).unwrap();
        let digests = t.session.upload_digests().unwrap();
        let mask = settle_mask(&t.server.hint, 1, &digests, &|m, r, out| t.session.upload_poly(m, r, out), &t.a_prime, &resp.b_star, &ctx).unwrap();

        // Another session under the same public seed: its upload digests differ.
        let mut other = ZcSession::new(&lp.params, &SEED, 1, &SeedSource::FixedForBenchmark(b"other"));
        // Before its upload exists a session accepts nothing; afterwards its digests differ.
        let early = ZcPending { layer_digest: lp.digest(), rows: 1, b_c: pending.b_c.clone() };
        assert_eq!(other.decrypt(&early, &lp, &y, &mask).err(), Some(ZcReject::Binding));
        other.upload_row(0);
        let other_pending = ZcPending { layer_digest: lp.digest(), rows: 1, b_c: pending.b_c.clone() };
        assert_eq!(other.decrypt(&other_pending, &lp, &y, &mask).err(), Some(ZcReject::Binding));
        assert_eq!(other.sk_decryptions(), 0);

        // The right session with a product token for a different ciphertext body.
        let mut b2 = pending.b_c.clone();
        b2[0] += if b2[0] < 0 { 1 } else { -1 };
        let (y2v, z2) = q5_product(&b2, 1, &t.w);
        let y2 = settle_q5_lift(&b2, &t.w, &y2v, &z2, 1, &ctx).unwrap();
        assert_eq!(t.session.decrypt(&pending, &lp, &y2, &mask).err(), Some(ZcReject::Binding));
        // A product token settled under another context.
        let y3 = settle_q5_lift(&pending.b_c, &t.w, &resp.y5, &resp.z, 1, &[1u8; 32]).unwrap();
        assert_eq!(t.session.decrypt(&pending, &lp, &y3, &mask).err(), Some(ZcReject::Binding));
        assert_eq!(t.session.sk_decryptions(), 0);

        assert_eq!(t.session.decrypt(&pending, &lp, &y, &mask).unwrap(), clear_product(&x, &t.w, 1));
    }

    /// The query body is an ordinary `Q5` ciphertext body: the shipped tile-mining pipeline mines and settles
    /// it unchanged, and the client accepts the `(Y, Z)` it produced.
    #[test]
    fn tile_mining_pipeline_serves_a_zero_custodian_query() {
        use crate::bonsai_ternary_pouw::{mine_and_settle5, primes5};
        let mut t = toy(24, 64, 256, 256, 2, 8);
        let mut rng = SplitMix64::new(91);
        let lp = t.server.public;
        let x = activations(&lp, 2, &mut rng);
        let (query, pending) = t.session.encrypt(&lp, &x).unwrap();
        let planes = t.w.residue_planes(&primes5());
        let mined = mine_and_settle5(&query.as_mlwe5(&SEED), &t.w, &planes, 1);
        assert!(mined.stats.settle_ok && mined.stats.winners > 0);
        let p = lp.params;
        let b_star = t.upload.chunks_exact(p.ct_per_row() * p.ring_n).flat_map(|row| t.server.eval_mask_row(row)).collect();
        let resp = ZcResponse { y5: mined.settled.value().clone(), z: mined.z.clone(), b_star };
        let got = t.session.verify_and_decrypt(&pending, &lp, &t.w, &t.server.hint, &t.a_prime, &resp).unwrap();
        assert_eq!(got, clear_product(&x, &t.w, 2));
    }

    /// The pad is independent of the activation, and so is the mask relation: the miner evaluates and the client
    /// settles the mask before the query exists; the online step is the vector add.
    #[test]
    fn precomputed_pad_matches_one_shot_and_the_mask_settles_before_the_query() {
        let mut t = toy(24, 32, 64, 48, 2, 10);
        let mut rng = SplitMix64::new(101);
        let lp = t.server.public;
        let p = lp.params;
        let ctx = lp.query_context(2);

        // Ahead of time: pad, mask evaluation, mask settlement.
        let pad = t.session.precompute_pad(&lp).unwrap();
        assert_eq!(t.session.precompute_pad(&lp).err(), Some(ZcError::LayerReused));
        let b_star: Vec<u64> = t.upload.chunks_exact(p.ct_per_row() * p.ring_n).flat_map(|row| t.server.eval_mask_row(row)).collect();
        let digests = t.session.upload_digests().unwrap();
        let mask = settle_mask(&t.server.hint, 2, &digests, &|m, r, out| t.session.upload_poly(m, r, out), &t.a_prime, &b_star, &ctx).unwrap();

        // Online: one add, one product, one product settlement.
        let x = activations(&lp, 2, &mut rng);
        let (query, pending) = t.session.encrypt_with_pad(&lp, pad, &x).unwrap();
        let (y5, z) = t.server.product(&t.w, &query).unwrap();
        let y = settle_q5_lift(pending.centered(), &t.w, &y5, &z, 2, &ctx).unwrap();
        assert_eq!(t.session.decrypt(&pending, &lp, &y, &mask).unwrap(), clear_product(&x, &t.w, 2));

        // A session with the same key produces the same body through the one-shot path.
        let base = 10u64.to_le_bytes();
        let mut twin = ZcSession::new(&p, &SEED, 2, &SeedSource::FixedForBenchmark(&base));
        let (one_shot, _) = twin.encrypt(&lp, &x).unwrap();
        assert_eq!(one_shot.b, query.b);

        // A pad for another layer record, or out-of-window activations, are refused.
        let mut other = lp;
        other.layer += 1;
        let mut fresh = ZcSession::new(&p, &SEED, 2, &SeedSource::FixedForBenchmark(b"pad"));
        let pad2 = fresh.precompute_pad(&lp).unwrap();
        assert_eq!(fresh.encrypt_with_pad(&other, pad2, &x).err(), Some(ZcError::Params));
    }


    #[test]
    fn client_sketch_settles_without_w_and_retires_on_any_mismatch() {
        let mut t = toy(40, 64, 96, 100, 2, 11);
        let mut rng = SplitMix64::new(111);
        let lp = t.server.public;
        let x = activations(&lp, 2, &mut rng);
        let (query, pending) = t.session.encrypt(&lp, &x).unwrap();
        let resp = t.server.respond(&t.w, &query, &t.upload).unwrap();
        let mut sketch = ClientSettledSketch::build(&lp, &t.w, &SeedSource::FixedForBenchmark(b"sk")).expect("builds");
        assert!(!sketch.is_retired());
        assert_eq!(sketch.state_bytes(), 8 * (96 + 100) * SKETCH_TAU + 32);

        // Honest answer: decrypts exactly through the sketch, no W handed over after build.
        let got = t.session.verify_and_decrypt_sketched(&mut sketch, &pending, &lp, &t.server.hint, &t.a_prime, &resp).unwrap();
        assert_eq!(got, clear_product(&x, &t.w, 2));
        assert!(!sketch.is_retired());

        // Every product-side perturbation is refused, before the key is read, and retires the sketch.
        let before = t.session.sk_decryptions();
        let perturbations: Vec<(&str, ZcResponse)> = vec![
            ("y off by one", { let mut r = resp.clone(); r.y5[7] += if r.y5[7] < 0 { 1 } else { -1 }; r }),
            ("y shifted by Delta", { let mut r = resp.clone(); r.y5[3] += lp.delta() as i64; r }),
            ("z off by one", { let mut r = resp.clone(); r.z[11] += 1; r }),
            ("rows swapped", { let mut r = resp.clone(); let n = lp.n_cols; let (lo, hi) = r.y5.split_at_mut(n); lo.swap_with_slice(&mut hi[..n]); r }),
            ("y out of range", { let mut r = resp.clone(); r.y5[0] = H5 as i64 + 1; r }),
        ];
        for (name, bad) in &perturbations {
            let mut sk = ClientSettledSketch::build(&lp, &t.w, &SeedSource::FixedForBenchmark(b"sk2")).unwrap();
            assert_eq!(t.session.verify_and_decrypt_sketched(&mut sk, &pending, &lp, &t.server.hint, &t.a_prime, bad).err(), Some(ZcReject::Product), "{name}");
            assert!(sk.is_retired(), "{name}");
            // A retired sketch refuses even the honest answer until rebuilt.
            assert_eq!(t.session.verify_and_decrypt_sketched(&mut sk, &pending, &lp, &t.server.hint, &t.a_prime, &resp).err(), Some(ZcReject::SketchRetired));
        }
        assert_eq!(t.session.sk_decryptions(), before, "the RLWE key was read after a rejected answer");

        // The sketch refuses a weight that is not the layer's and a layer it was not built for.
        let mut rng2 = SplitMix64::new(112);
        let other = small_weight(96, 100, 6, &mut rng2);
        assert!(ClientSettledSketch::build(&lp, &other, &SeedSource::OsEntropy).is_none());
        let mut lp2 = lp;
        lp2.layer += 1;
        let mut sk = ClientSettledSketch::build(&lp, &t.w, &SeedSource::OsEntropy).unwrap();
        assert_eq!(sk.settle(&pending, &lp2, &resp.y5, &resp.z).err(), Some(ZcReject::Params));
    }

    #[test]
    fn client_sketch_state_fits_one_mebibyte_at_bonsai_shapes() {
        // `V_W` is `K x tau` words, `R` is `N x tau` words, plus the 32-byte key.
        for (k, n) in [(5120usize, 17408usize), (5120, 5120), (17408, 5120)] {
            let state = 8 * (k + n) * SKETCH_TAU + 32;
            assert!(state < 1 << 20, "K={k} N={n}: {state} B");
        }
        assert!(ZcParams::standard128().is_production());
    }

    #[test]
    fn setup_refuses_a_wrong_hint_and_a_hint_for_another_layer() {
        let mut rng = SplitMix64::new(81);
        let params = ZcParams::insecure_test(24, 32);
        let w = small_weight(64, 40, 5, &mut rng);
        let (_, claim) = ZcServerLayer::setup(&params, &SEED, 4, &w, 1).unwrap();
        assert!(verify_setup(&params, &SEED, 4, &w, &claim).is_some());
        assert!(verify_setup(&params, &SEED, 5, &w, &claim).is_none());
        let mut bad = ZcSetupClaim { h_c: claim.h_c.clone(), z: claim.z.clone() };
        bad.h_c[17] += if bad.h_c[17] < 0 { 1 } else { -1 };
        assert!(verify_setup(&params, &SEED, 4, &w, &bad).is_none());
        // A token settled under some other context cannot be turned into a hint.
        let a_c: Vec<i64> = expand_lwe_a(&SEED, 4, params.d, w.k).into_iter().map(center_q5).collect();
        let stray = settle_q5_lift(&a_c, &w, &claim.h_c, &claim.z, params.d, &[0u8; 32]).unwrap();
        assert!(ZcHintNtt::from_settled(&params, &SEED, 4, &stray).is_none());
    }

    #[test]
    fn production_profiles_fit_their_noise_budgets_at_bonsai_shapes() {
        // Worst case over 128 rows of the widest Bonsai projection (`gate|up`, 17408 columns).
        let entries = 128 * 17408;
        assert!(ZcParams::standard128().mask_error_bound(entries) <= (1 << 17) / 4);
        assert!(ZcParams::everyday80().mask_error_bound(entries) <= (1 << 17) / 4);
        assert!(ZcParams::standard128().is_production() && ZcParams::everyday80().is_production());
        assert!(!ZcParams::insecure_test(8, 8).is_production());
        assert_eq!(ZcParams::standard128().upload_bytes_per_row(), 2560 * 5 * 4096 * 61 / 8);
        assert_eq!(ZcParams::everyday80().upload_bytes_per_row(), 1536 * 5 * 2048 * 61 / 8);
    }

    #[test]
    fn dual_sketched_settlement_reads_neither_w_nor_h_and_rejects_all_tampers() {
        let mut t = toy(40, 64, 96, 100, 2, 19);
        let mut rng = SplitMix64::new(191);
        let lp = t.server.public;
        let p = lp.params;
        let (n, blocks) = (p.ring_n, p.blocks(lp.n_cols));
        let a_c: Vec<i64> = expand_lwe_a(&SEED, 19, p.d, t.w.k).into_iter().map(center_q5).collect();
        let (h_c, _) = q5_product(&a_c, p.d, &t.w);

        let x = activations(&lp, 2, &mut rng);
        let (query, pending) = t.session.encrypt(&lp, &x).unwrap();
        let honest = t.server.respond(&t.w, &query, &t.upload).unwrap();

        let mk_dual = |tag: &[u8]| {
            let mut sk = ClientSettledSketch::build_with_hint(
                &lp,
                &t.w,
                &t.server.hint,
                &h_c,
                &SeedSource::FixedForBenchmark(tag),
            )
            .expect("dual sketch builds");
            sk.bind_session_mask(&t.server.hint, &t.session)
                .expect("session mask binds");
            sk
        };

        let mut sk = mk_dual(b"dual-honest");
        // Verify online dual settlement reads NEITHER `W` NOR `H`!
        let got = t
            .session
            .verify_and_decrypt_dual_sketched(&mut sk, &pending, &lp, &t.a_prime, &honest)
            .expect("honest dual sketched settles");
        assert_eq!(got, clear_product(&x, &t.w, 2));
        assert!(!sk.is_retired());
        let dec_after_honest = t.session.sk_decryptions();

        // Check Standard128 mask sketch overhead is ~61-62 KiB (`V_H` 61,440 B + Horner-slot probes).
        let std128_mask_bytes = 8 * (2560 * MASK_SETUP_TAU + 5 * MASK_SLOT_PROBES + MASK_SLOT_PROBES + 2 * 4 * MASK_SLOT_PROBES) + 32 * 4;
        assert!((61_000..=64_000).contains(&std128_mask_bytes), "std128 mask sketch bytes = {std128_mask_bytes}");

        // Every product AND mask tamper (including 1-slot NTT flips on b* and a', row swaps, out-of-range)
        // is rejected BEFORE `sk_hat` is read AND retires the sketch immediately.
        let mut bad_y = honest.clone();
        bad_y.y5[3] += if bad_y.y5[3] < 0 { 1 } else { -1 };
        let mut bad_b_slot = honest.clone();
        bad_b_slot.b_star[blocks * n + 17] = add_q(bad_b_slot.b_star[blocks * n + 17], 1);
        let mut bad_b_swap = honest.clone();
        {
            let (lo, hi) = bad_b_swap.b_star.split_at_mut(blocks * n);
            lo.swap_with_slice(hi);
        }
        let mut bad_a_slot = t.a_prime.clone();
        bad_a_slot[n + 5] = sub_q(bad_a_slot[n + 5], 1);
        let mut bad_range = honest.clone();
        bad_range.b_star[0] = Q_RLWE;

        for (name, resp, ap, want) in [
            ("y5 off by 1", bad_y, t.a_prime.clone(), ZcReject::Product),
            ("b* single NTT slot off by 1", bad_b_slot, t.a_prime.clone(), ZcReject::Mask),
            ("b* rows swapped", bad_b_swap, t.a_prime.clone(), ZcReject::Mask),
            ("a' single NTT slot off by 1", honest.clone(), bad_a_slot, ZcReject::Mask),
            ("b* out of range Q_RLWE", bad_range, t.a_prime.clone(), ZcReject::Mask),
        ] {
            let mut s = mk_dual(name.as_bytes());
            let err = t.session.verify_and_decrypt_dual_sketched(&mut s, &pending, &lp, &ap, &resp).unwrap_err();
            assert_eq!(err, want, "{name}");
            assert!(s.is_retired(), "{name}: sketch must retire on mismatch");
            assert_eq!(
                t.session.verify_and_decrypt_dual_sketched(&mut s, &pending, &lp, &t.a_prime, &honest).unwrap_err(),
                ZcReject::SketchRetired,
                "{name}: retired sketch must refuse honest replay"
            );
        }
        assert_eq!(t.session.sk_decryptions(), dec_after_honest, "RLWE key was read during rejected dual-sketched calls");
    }

    #[test]
    fn session_state_is_small_and_independent_of_the_weight() {
        let s = ZcSession::new(&ZcParams::insecure_test(64, 64), &SEED, 4, &SeedSource::FixedForBenchmark(b"state"));
        assert_eq!(s.state_bytes(), 32 + 4 * 64 + 8 * 64 + 33 * 4);
        // Production shape, 128 rows: `S`, the key and the digests.
        let p = ZcParams::standard128();
        assert!(32 + 128 * p.d + 8 * p.ring_n + 33 * 128 < 1 << 20);
    }
}
