// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Maverick RAA-Code Public Verifier (`vMVMD` + Recursive Sparse
//! Batch Delegation) and Upfront Per-Request Ceremony (`RequestCeremony`) over `M31` (`2^31 - 1`)
//! and `Q_STREAM` (`288_230_373_735_792_641`).
//!
//! ## Comparison with `DirectStreamSketch` for thin clients (`Tier P`)
//! - [`crate::stream_reinspire::DirectStreamSketch`] holds a **client-private** `rho_seed` (which
//!   must retire permanently after the first failed verification and requires per-client private
//!   sketch preprocessing).
//! - Following **Maverick** (`arXiv:2609.10264`, §5 & Appendix B), this module implements a public verifier
//!   with no secret verifier state:
//!   1. **Linear-time Repeat-Accumulate-Accumulate (`RAA`) encoder `G : F^N -> F^{4N}`** (`r = 4`
//!      repetition + two public Fisher-Yates permutations `pi_1, pi_2` with prefix-sum accumulators:
//!      `O(N)` field additions, **`0` multiplications**).
//!   2. **Transparent once-per-model `Q_b = W_b * G`** (computed with `0` multiplications by encoding
//!      each row of `W_b`, reusable by every client on earth with `0` secret state).
//!   3. **Post-response `t`-sparse Fiat-Shamir challenge & Recursive Sparse Delegation (Protocol 2):**
//!      After the server commits to `Y_b`, the verifier draws public `t`-sparse challenges `e_1`
//!      (conditional interactive targets of 80 or 128 bits) and checks
//!      either directly (`B_b * (W_b * G^T e_1) == E_G(Y_b) · e_1`) or via **zero-weight recursive
//!      sparse delegation** (`u_b = Q_b * e_1` delegated to the server and verified via
//!      `e_2^T Q_aux e_1 == e_2^T E_{G_2}(u)`, touching only `t_1 * t_2` committed entries of
//!      `Q_aux = G_2 * stack(Q_b)`).
//!   4. **Upfront Per-Request Ceremony ([`RequestCeremony`]):** Scopes ephemeral `StreamSession` keys
//!      strictly to one inference request (`Zeroize` on `Drop` + move-consuming `finish_request(self)`),
//!      runs wavefront `StreamReinsPIRe` `prestage_mask` (`54 KiB` `Everyday80` / `108 KiB`
//!      `Standard128` per row) before any prompt activation exists, and enforces zero-secret-state
//!      RAA verification before any secret key read (`sk_reads == 0` on tamper).
//!
//! The Lean bounds in `lean/Hfhss/RaaMvmdSound.lean` assume the code distance.
//! They do not certify the instantiated permutations or Fiat–Shamir security.

use crate::bonsai_ternary_pouw::IntWeight;
use crate::c127_ctct_lora::zeroize_slice;
use crate::lpn_mask::{red31, red31_i64, P31};
use crate::par::par_map;
use crate::proof_freivalds::weight_digest_i8;
use crate::stream_reinspire::{
    public_packing_adjoint, KskUpload, PrestagedMask, ScanRecord, StreamError, StreamLayerParams,
    StreamMaskPublic, StreamParams, StreamPending, StreamQuery, StreamReinsPireProfile,
    StreamReject, StreamResponse, StreamServerLayer, StreamSession, Q_STREAM,
};
use crate::xof::{ds, merkle_verify, Digest, FieldStream, Merkle, SeedSource, Ts};

/// Default RAA repetition factor (`r = 4`, rate `1/4`, `0` multiplications).
pub const RAA_REP_FACTOR: usize = 4;
/// Assumed relative minimum distance numerator (`delta = 1/4`); see the module caveat.
pub const RAA_DIST_NUM: usize = 1;
/// Assumed relative minimum distance denominator (`delta = 1/4`).
pub const RAA_DIST_DEN: usize = 4;
/// Entries per column-Merkle leaf in `Q_aux` commitments.
pub const QAUX_LEAF_CHUNK: usize = 64;

// ============================================================================
// Prime Field Abstraction (`M31` and `Q_STREAM`)
// ============================================================================

/// Supported prime fields for transparent RAA `vMVMD` verification.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RaaField {
    /// Mersenne prime `M31 = 2^31 - 1 = 2_147_483_647` (used by `LPN-PoUW`).
    M31,
    /// 58-bit Delta-aligned Proth prime `Q_STREAM = 288_230_373_735_792_641` (used by `StreamReinsPIRe-PTQ1`).
    QStream,
}

impl RaaField {
    pub const fn name(self) -> &'static str {
        match self {
            Self::M31 => "M31",
            Self::QStream => "Q_STREAM",
        }
    }

    #[inline(always)]
    pub const fn modulus(self) -> u64 {
        match self {
            Self::M31 => P31,
            Self::QStream => Q_STREAM,
        }
    }

    #[inline(always)]
    pub const fn bits_per_elem(self) -> usize {
        match self {
            Self::M31 => 31,
            Self::QStream => crate::stream_reinspire::STREAM_Q_BITS as usize,
        }
    }

    #[inline(always)]
    pub const fn tag(self) -> u8 {
        match self {
            Self::M31 => 1,
            Self::QStream => 2,
        }
    }

    #[inline(always)]
    pub fn add(self, a: u64, b: u64) -> u64 {
        let p = self.modulus();
        let s = a + b;
        if s >= p { s - p } else { s }
    }

    #[inline(always)]
    pub fn sub(self, a: u64, b: u64) -> u64 {
        let p = self.modulus();
        if a >= b { a - b } else { a + p - b }
    }

    #[inline(always)]
    pub fn mul(self, a: u64, b: u64) -> u64 {
        match self {
            Self::M31 => red31(a * b),
            Self::QStream => ((a as u128 * b as u128) % Q_STREAM as u128) as u64,
        }
    }

    #[inline(always)]
    pub fn from_i64(self, v: i64) -> u64 {
        match self {
            Self::M31 => red31_i64(v),
            Self::QStream => (v as i128).rem_euclid(Q_STREAM as i128) as u64,
        }
    }

    #[inline(always)]
    pub fn from_i128(self, v: i128) -> u64 {
        v.rem_euclid(self.modulus() as i128) as u64
    }

    /// Exact inner product of canonical residues with chunked reduction.
    pub fn dot(self, a: &[u64], b: &[u64]) -> u64 {
        assert_eq!(a.len(), b.len());
        match self {
            Self::M31 => {
                let mut acc = 0u64;
                for (ca, cb) in a.chunks(1 << 20).zip(b.chunks(1 << 20)) {
                    let s: u128 = ca.iter().zip(cb).map(|(&x, &y)| x as u128 * y as u128).sum();
                    acc = self.add(acc, (s % P31 as u128) as u64);
                }
                acc
            }
            Self::QStream => {
                let mut acc = 0u64;
                // Each term is below 2^116. Even one more than 4,096
                // worst-case terms exceeds u128 for the 58-bit modulus.
                const CHUNK: usize = 1 << 12;
                const _: () = assert!(Q_STREAM < 1 << 58);
                for (ca, cb) in a.chunks(CHUNK).zip(b.chunks(CHUNK)) {
                    let s: u128 = ca.iter().zip(cb).map(|(&x, &y)| x as u128 * y as u128).sum();
                    acc = self.add(acc, (s % Q_STREAM as u128) as u64);
                }
                acc
            }
        }
    }

    /// Exact inner product of canonical residues with arbitrary signed `i64` entries.
    pub fn dot_signed(self, a: &[u64], b: &[i64]) -> u64 {
        assert_eq!(a.len(), b.len());
        let p = self.modulus() as i128;
        let mut acc = 0u64;
        // |i64::MIN| = 2^63. At Q_STREAM, 64 terms have absolute sum
        // strictly below 2^127. The M31 bound is below 2^109.
        let chunk = match self {
            Self::M31 => 1 << 15,
            Self::QStream => 1 << 6,
        };
        for (ca, cb) in a.chunks(chunk).zip(b.chunks(chunk)) {
            let s: i128 = ca.iter().zip(cb).map(|(&x, &y)| x as i128 * y as i128).sum();
            acc = self.add(acc, s.rem_euclid(p) as u64);
        }
        acc
    }

    /// Exact matrix-vector product `Y = B * W mod p` for `B in F^{rows x k}` and `W in int8^{k x n}`.
    pub fn matmul_i8(self, b: &[u64], rows: usize, w: &IntWeight) -> Vec<u64> {
        assert_eq!(b.len(), rows * w.k);
        let p = self.modulus() as i128;
        let mut out = vec![0u64; rows * w.n];
        for r in 0..rows {
            let brow = &b[r * w.k..(r + 1) * w.k];
            let orow = par_map(w.n, |j| {
                let mut acc = 0i128;
                for kk in 0..w.k {
                    acc += brow[kk] as i128 * w.w[kk * w.n + j] as i128;
                    if (kk & 0x3fff) == 0x3fff {
                        acc %= p;
                    }
                }
                acc.rem_euclid(p) as u64
            });
            out[r * w.n..(r + 1) * w.n].copy_from_slice(&orow);
        }
        out
    }

    /// Exact matrix-vector product `u = W * r mod p` for `W in int8^{k x n}` and `r in F^n`.
    pub fn weight_mul_vec(self, w: &IntWeight, r: &[u64]) -> Vec<u64> {
        assert_eq!(r.len(), w.n);
        let p = self.modulus() as i128;
        par_map(w.k, |kk| {
            let wrow = &w.w[kk * w.n..(kk + 1) * w.n];
            let mut acc = 0i128;
            for (j, (&wv, &rv)) in wrow.iter().zip(r).enumerate() {
                acc += wv as i128 * rv as i128;
                if (j & 0x3fff) == 0x3fff {
                    acc %= p;
                }
            }
            acc.rem_euclid(p) as u64
        })
    }
}

// ============================================================================
// Security Profiles (`Everyday80` & `Standard128` — Pinned in Lean 4)
// ============================================================================

/// Shipping information-theoretic soundness tiers.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub enum RaaTier {
    /// `>= 80`-bit information-theoretic post-quantum soundness (default).
    #[default]
    Everyday80,
    /// `>= 128`-bit information-theoretic post-quantum soundness.
    Standard128,
}

impl RaaTier {
    pub const fn name(self) -> &'static str {
        match self {
            Self::Everyday80 => "Everyday80",
            Self::Standard128 => "Standard128",
        }
    }

    pub const fn kappa(self) -> u32 {
        match self {
            Self::Everyday80 => 80,
            Self::Standard128 => 128,
        }
    }

    pub fn from_stream_profile(p: StreamReinsPireProfile) -> Self {
        match p {
            StreamReinsPireProfile::Everyday80 => Self::Everyday80,
            StreamReinsPireProfile::Standard128 | StreamReinsPireProfile::Std128L127 => Self::Standard128,
        }
    }
}

/// Parameters for RAA `vMVMD` and recursive batch delegation.
///
/// Conditional on code distance, `lean/Hfhss/RaaMvmdSound.lean` checks the arithmetic:
/// `2 * (((dist_den - dist_num)^t * (p - 1) + dist_den^t) / (dist_den^t * (p - 1)))^ell <= 2^-kappa`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RaaProfile {
    pub field: RaaField,
    pub tier: RaaTier,
    pub rep_factor: usize,
    pub dist_num: usize,
    pub dist_den: usize,
    pub t: usize,
    pub ell: usize,
    pub kappa: u32,
}

impl RaaProfile {
    /// `Everyday80` over `M31` (`2^31 - 1`): `r = 4`, `delta = 1/4`, `t = 75`, `ell = 3`
    /// (`<= 2^-88.8` 2-stage recursive batch IT soundness, `< 2^-80`).
    pub const fn everyday80_m31() -> Self {
        Self {
            field: RaaField::M31,
            tier: RaaTier::Everyday80,
            rep_factor: RAA_REP_FACTOR,
            dist_num: RAA_DIST_NUM,
            dist_den: RAA_DIST_DEN,
            t: 75,
            ell: 3,
            kappa: 80,
        }
    }

    /// `Standard128` over `M31` (`2^31 - 1`): `r = 4`, `delta = 1/4`, `t = 75`, `ell = 5`
    /// (`<= 2^-148.7` 2-stage recursive batch IT soundness, `< 2^-128`).
    pub const fn standard128_m31() -> Self {
        Self {
            field: RaaField::M31,
            tier: RaaTier::Standard128,
            rep_factor: RAA_REP_FACTOR,
            dist_num: RAA_DIST_NUM,
            dist_den: RAA_DIST_DEN,
            t: 75,
            ell: 5,
            kappa: 128,
        }
    }

    /// `Everyday80` over `Q_STREAM` (`~2^58`): `r = 4`, `delta = 1/4`, `t = 100`, `ell = 2`
    /// (`<= 2^-82.0` 2-stage recursive batch IT soundness, `< 2^-80`).
    pub const fn everyday80_qstream() -> Self {
        Self {
            field: RaaField::QStream,
            tier: RaaTier::Everyday80,
            rep_factor: RAA_REP_FACTOR,
            dist_num: RAA_DIST_NUM,
            dist_den: RAA_DIST_DEN,
            t: 100,
            ell: 2,
            kappa: 80,
        }
    }

    /// `Standard128` over `Q_STREAM` (`~2^58`): `r = 4`, `delta = 1/4`, `t = 108`, `ell = 3`
    /// (`<= 2^-133.4` 2-stage recursive batch IT soundness, `< 2^-128`).
    pub const fn standard128_qstream() -> Self {
        Self {
            field: RaaField::QStream,
            tier: RaaTier::Standard128,
            rep_factor: RAA_REP_FACTOR,
            dist_num: RAA_DIST_NUM,
            dist_den: RAA_DIST_DEN,
            t: 108,
            ell: 3,
            kappa: 128,
        }
    }

    pub const fn for_field_and_tier(field: RaaField, tier: RaaTier) -> Self {
        match (field, tier) {
            (RaaField::M31, RaaTier::Everyday80) => Self::everyday80_m31(),
            (RaaField::M31, RaaTier::Standard128) => Self::standard128_m31(),
            (RaaField::QStream, RaaTier::Everyday80) => Self::everyday80_qstream(),
            (RaaField::QStream, RaaTier::Standard128) => Self::standard128_qstream(),
        }
    }

    pub const ALL: [Self; 4] = [
        Self::everyday80_m31(),
        Self::standard128_m31(),
        Self::everyday80_qstream(),
        Self::standard128_qstream(),
    ];

    /// Single-repetition soundness upper bound `eps = (1 - delta)^t + 1 / (p - 1)`.
    pub fn single_round_eps(&self) -> f64 {
        let one_minus_delta = (self.dist_den - self.dist_num) as f64 / self.dist_den as f64;
        one_minus_delta.powi(self.t as i32) + 1.0 / ((self.field.modulus() - 1) as f64)
    }

    /// `-log2` of single-stage (`vMVMD`) false-accept probability (`-ell * log2(eps)`).
    pub fn soundness_bits_single(&self) -> f64 {
        -(self.ell as f64) * self.single_round_eps().log2()
    }

    /// `-log2` of 2-stage recursive batch (`Batch-vMVMD`, Protocol 2) false-accept probability
    /// (`-log2(2 * eps^ell) = -ell * log2(eps) - 1`).
    pub fn soundness_bits_batch(&self) -> f64 {
        self.soundness_bits_single() - 1.0
    }

    fn absorb(&self, h: &mut Ts) {
        h.absorb(&[self.field.tag()]);
        h.absorb_u64(self.rep_factor as u64)
            .absorb_u64(self.dist_num as u64)
            .absorb_u64(self.dist_den as u64)
            .absorb_u64(self.t as u64)
            .absorb_u64(self.ell as u64)
            .absorb_u32(self.kappa);
    }
}

// ============================================================================
// Linear-Time RAA Encoder (`O(N)` Additions, `0` Multiplications) & Adjoint
// ============================================================================

fn sample_permutation(seed: &Digest, label: &[u8], len: usize) -> Vec<u32> {
    let mut h = Ts::new(ds::KEYGEN);
    h.absorb(b"hfhss/maverick-raa/perm/v1")
        .absorb(seed)
        .absorb(label)
        .absorb_u64(len as u64);
    let mut st = h.reader();
    let mut perm: Vec<u32> = (0..len as u32).collect();
    for i in (1..len).rev() {
        let j = st.next_below((i + 1) as u64) as usize;
        perm.swap(i, j);
    }
    perm
}

/// Public Repeat-Accumulate-Accumulate (`RAA`) linear-time encoder `E_G : F^N -> F^{r * N}`:
/// `Rep_r -> Perm(pi_1) -> PrefixSum -> Perm(pi_2) -> PrefixSum` (`2 * (r*N - 1)` additions, **`0` muls**).
#[derive(Clone)]
pub struct RaaEncoder {
    pub field: RaaField,
    pub input_len: usize,
    pub rep_factor: usize,
    pub code_len: usize,
    pub seed: Digest,
    pi1: Vec<u32>,
    pi2: Vec<u32>,
}

impl RaaEncoder {
    pub fn new(field: RaaField, input_len: usize, rep_factor: usize, seed: Digest) -> Self {
        assert!(input_len >= 1 && rep_factor >= 2);
        let code_len = input_len.checked_mul(rep_factor).expect("RAA code_len overflow");
        let pi1 = sample_permutation(&seed, b"pi1", code_len);
        let pi2 = sample_permutation(&seed, b"pi2", code_len);
        Self { field, input_len, rep_factor, code_len, seed, pi1, pi2 }
    }

    /// Encodes `v in F^{input_len}` -> `z in F^{code_len}` in `O(code_len)` additions and `0` multiplications.
    pub fn encode(&self, v: &[u64]) -> Vec<u64> {
        assert_eq!(v.len(), self.input_len);
        let n_code = self.code_len;
        let r = self.rep_factor;
        let p = self.field.modulus();
        // Step 1 + 2: fused `Rep_r` + `Perm(pi_1)` + `PrefixSum` (`u2`).
        let mut u2 = vec![0u64; n_code];
        let mut acc = 0u64;
        for (dst, &idx) in u2.iter_mut().zip(&self.pi1) {
            let s = acc + v[(idx as usize) / r];
            acc = if s >= p { s - p } else { s };
            *dst = acc;
        }
        // Step 3 + 4: fused `Perm(pi_2)` + `PrefixSum` (`z`).
        let mut z = vec![0u64; n_code];
        acc = 0;
        for (dst, &idx) in z.iter_mut().zip(&self.pi2) {
            let s = acc + u2[idx as usize];
            acc = if s >= p { s - p } else { s };
            *dst = acc;
        }
        z
    }

    /// Encodes a signed `int8` weight row directly into `F^{code_len}` (`0` multiplications).
    pub fn encode_i8_row(&self, row: &[i8]) -> Vec<u64> {
        assert_eq!(row.len(), self.input_len);
        let v: Vec<u64> = row.iter().map(|&x| self.field.from_i64(x as i64)).collect();
        self.encode(&v)
    }

    /// Exact transpose/adjoint `E_G^T : F^{code_len} -> F^{input_len}` satisfying
    /// `<E_G(v), e> == <v, E_G^T(e)>` over `F` for every `v, e` (`O(code_len)` additions, `0` muls).
    pub fn encode_transpose(&self, e: &[u64]) -> Vec<u64> {
        assert_eq!(e.len(), self.code_len);
        let n_code = self.code_len;
        let r = self.rep_factor;
        let p = self.field.modulus();
        // 1. Suffix sum (`Acc^T`) + scatter by `pi_2` (`Perm(pi_2)^T`).
        let mut s1 = vec![0u64; n_code];
        let mut acc = 0u64;
        for j in (0..n_code).rev() {
            let s = acc + e[j];
            acc = if s >= p { s - p } else { s };
            s1[self.pi2[j] as usize] = acc;
        }
        // 2. Suffix sum (`Acc^T`) + scatter by `pi_1` (`Perm(pi_1)^T`) directly summed into `Rep_r^T` blocks!
        let mut out = vec![0u64; self.input_len];
        acc = 0;
        for j in (0..n_code).rev() {
            let s = acc + s1[j];
            acc = if s >= p { s - p } else { s };
            let blk = (self.pi1[j] as usize) / r;
            let o = out[blk] + acc;
            out[blk] = if o >= p { o - p } else { o };
        }
        out
    }

    /// Exact adjoint `E_G^T(e)` for a `t`-sparse vector `e`.
    pub fn encode_transpose_sparse(&self, e: &SparseChallenge) -> Vec<u64> {
        assert_eq!(e.code_len, self.code_len);
        let mut dense = vec![0u64; self.code_len];
        for &(pos, val) in &e.entries {
            dense[pos as usize] = val;
        }
        self.encode_transpose(&dense)
    }

    /// Number of field additions performed by [`Self::encode`] (exact: `2 * (code_len - 1)`).
    pub fn encode_additions(&self) -> usize {
        2 * self.code_len.saturating_sub(1)
    }
}

// ============================================================================
// Public Fiat-Shamir `t`-Sparse Challenge (`0` Secret State)
// ============================================================================

/// A `t`-sparse vector `e in E^t_{code_len}`: `t` distinct indices in `0..code_len` with nonzero values
/// in `1..p`, derived publicly via Fiat-Shamir `TurboSHAKE256` from committed server outputs.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SparseChallenge {
    pub field: RaaField,
    pub code_len: usize,
    pub entries: Vec<(u32, u64)>,
}

impl SparseChallenge {
    /// Samples `t` distinct indices uniformly without replacement and uniform nonzero values in `1..p`.
    pub fn from_stream(field: RaaField, code_len: usize, t: usize, st: &mut FieldStream) -> Self {
        assert!(t >= 1 && t <= code_len, "t = {t} must be in 1..={code_len}");
        let p_minus_1 = field.modulus() - 1;
        let mut chosen = std::collections::HashSet::with_capacity(t * 2);
        let mut entries = Vec::with_capacity(t);
        while entries.len() < t {
            let pos = st.next_below(code_len as u64) as u32;
            if chosen.insert(pos) {
                let val = 1 + st.next_below(p_minus_1);
                entries.push((pos, val));
            }
        }
        entries.sort_unstable_by_key(|&(pos, _)| pos);
        Self { field, code_len, entries }
    }

    /// Public Fiat-Shamir derivation of `ell` independent `t`-sparse challenges from `transcript_digest`.
    pub fn derive_fiat_shamir(
        profile: &RaaProfile,
        stage_label: &[u8],
        transcript_digest: &Digest,
        code_len: usize,
    ) -> Vec<Self> {
        let t = profile.t.min(code_len);
        (0..profile.ell)
            .map(|q| {
                let mut h = Ts::new(ds::FREIVALDS);
                h.absorb(b"hfhss/maverick-raa/fs-challenge/v1")
                    .absorb(stage_label)
                    .absorb(transcript_digest)
                    .absorb_u64(code_len as u64)
                    .absorb_u64(q as u64);
                profile.absorb(&mut h);
                let mut st = h.reader();
                Self::from_stream(profile.field, code_len, t, &mut st)
            })
            .collect()
    }

    /// `<e, z> mod p` touching only `t` entries of `z`.
    pub fn dot_dense(&self, z: &[u64]) -> u64 {
        assert_eq!(z.len(), self.code_len);
        let mut acc = 0u64;
        for &(pos, val) in &self.entries {
            acc = self.field.add(acc, self.field.mul(val, z[pos as usize]));
        }
        acc
    }

    /// Checks canonical well-formedness: distinct indices `< code_len`, nonzero values `< p`.
    pub fn is_valid(&self, expected_t: usize) -> bool {
        let p = self.field.modulus();
        if self.entries.len() != expected_t {
            return false;
        }
        for w in self.entries.windows(2) {
            if w[0].0 >= w[1].0 {
                return false;
            }
        }
        self.entries.iter().all(|&(pos, val)| (pos as usize) < self.code_len && val >= 1 && val < p)
    }
}

// ============================================================================
// Transparent Once-Per-Model Public Preprocessing: `Q_b = W_b * G_1`
// ============================================================================

/// Transparent public preprocessing of one matrix `W_b in F^{k x n}`: `Q_b = W_b * G_1 in F^{k x n_code}`.
/// Contains **zero secret state** and is reusable by every client on earth.
#[derive(Clone)]
pub struct RaaPublicLayer {
    pub field: RaaField,
    pub k: usize,
    pub n: usize,
    pub n_code: usize,
    pub w_digest: Digest,
    pub g1_seed: Digest,
    /// Row-major `k x n_code` matrix where row `kk` is `G_1.encode(W_b[kk, :])`.
    pub q_mat: Vec<u64>,
    pub q_digest: Digest,
}

impl RaaPublicLayer {
    /// Computes `Q_b = W_b * G_1` transparently from `W_b` and `g1` (`0` field multiplications!).
    pub fn precompute(w: &IntWeight, g1: &RaaEncoder) -> Self {
        assert_eq!(w.n, g1.input_len);
        let rows: Vec<Vec<u64>> = par_map(w.k, |kk| g1.encode_i8_row(&w.w[kk * w.n..(kk + 1) * w.n]));
        let w_digest = weight_digest_i8(&w.w, w.k, w.n);
        Self::from_encoded_rows(g1.field, w.k, w.n, g1.code_len, w_digest, g1.seed, rows)
    }

    /// Computes `Q_b = M * G_1` transparently for an arbitrary field matrix `M in F^{k x n}` (row-major).
    /// Used both for general matrices and for augmenting `W` with the `StreamReinsPIRe` packing matrix `H'_W^T`.
    pub fn precompute_field_matrix(
        mat: &[u64],
        k: usize,
        n: usize,
        mat_digest: Digest,
        g1: &RaaEncoder,
    ) -> Self {
        assert_eq!(mat.len(), k * n);
        assert_eq!(n, g1.input_len);
        let rows: Vec<Vec<u64>> = par_map(k, |kk| g1.encode(&mat[kk * n..(kk + 1) * n]));
        Self::from_encoded_rows(g1.field, k, n, g1.code_len, mat_digest, g1.seed, rows)
    }

    fn from_encoded_rows(
        field: RaaField,
        k: usize,
        n: usize,
        n_code: usize,
        w_digest: Digest,
        g1_seed: Digest,
        rows: Vec<Vec<u64>>,
    ) -> Self {
        let mut q_mat = Vec::with_capacity(k * n_code);
        let mut h = Ts::new(ds::FREIVALDS);
        h.absorb(b"hfhss/maverick-raa/q-layer/v1")
            .absorb(&[field.tag()])
            .absorb(&w_digest)
            .absorb(&g1_seed)
            .absorb_u64(k as u64)
            .absorb_u64(n as u64)
            .absorb_u64(n_code as u64);
        for row in rows {
            for &v in &row {
                h.absorb_u64(v);
            }
            q_mat.extend_from_slice(&row);
        }
        Self { field, k, n, n_code, w_digest, g1_seed, q_mat, q_digest: h.digest() }
    }

    /// Computes `u_b = Q_b * e in F^k` touching only the `t` nonzero columns of `Q_b`.
    pub fn project_sparse(&self, e: &SparseChallenge) -> Vec<u64> {
        assert_eq!(e.code_len, self.n_code);
        assert_eq!(e.field, self.field);
        par_map(self.k, |kk| {
            let row = &self.q_mat[kk * self.n_code..(kk + 1) * self.n_code];
            let mut acc = 0u64;
            for &(col, val) in &e.entries {
                acc = self.field.add(acc, self.field.mul(row[col as usize], val));
            }
            acc
        })
    }

    /// Reads column `col` of `Q_b` (length `k`).
    pub fn column(&self, col: usize) -> Vec<u64> {
        assert!(col < self.n_code);
        (0..self.k).map(|kk| self.q_mat[kk * self.n_code + col]).collect()
    }
}

/// Direct single-layer `vMVMD` verification using public `Q_b` (no secret verifier state).
/// Verifies `Y = B * W (mod p)` across `rows` rows (`B`: `rows x k`, `Y`: `rows x n`).
pub fn verify_mvm_direct_q(
    profile: &RaaProfile,
    g1: &RaaEncoder,
    q_layer: &RaaPublicLayer,
    b_rows: &[u64],
    y_rows: &[u64],
    rows: usize,
    context: &[u8],
) -> bool {
    let p = profile.field.modulus();
    if rows == 0
        || q_layer.field != profile.field
        || g1.field != profile.field
        || q_layer.n_code != g1.code_len
        || b_rows.len() != rows * q_layer.k
        || y_rows.len() != rows * q_layer.n
        || b_rows.iter().any(|&v| v >= p)
        || y_rows.iter().any(|&v| v >= p)
    {
        return false;
    }
    let transcript = commit_single_claim(profile.field, &q_layer.q_digest, b_rows, y_rows, rows, context);
    let challenges = SparseChallenge::derive_fiat_shamir(profile, b"direct-q", &transcript, g1.code_len);
    let z_rows: Vec<Vec<u64>> = (0..rows)
        .map(|r| g1.encode(&y_rows[r * q_layer.n..(r + 1) * q_layer.n]))
        .collect();
    for e in &challenges {
        let u = q_layer.project_sparse(e);
        for r in 0..rows {
            let lhs = profile.field.dot(&b_rows[r * q_layer.k..(r + 1) * q_layer.k], &u);
            let rhs = e.dot_dense(&z_rows[r]);
            if lhs != rhs {
                return false;
            }
        }
    }
    true
}

/// Direct single-layer `vMVMD` verification holding raw weight `W_b` (no `Q_b` stored):
/// evaluates `r = G_1^T e`, `u = W_b * r`, and checks `B · u == E_{G_1}(Y) · e`.
pub fn verify_mvm_direct_weight(
    profile: &RaaProfile,
    g1: &RaaEncoder,
    w: &IntWeight,
    b_rows: &[u64],
    y_rows: &[u64],
    rows: usize,
    context: &[u8],
) -> bool {
    let p = profile.field.modulus();
    if rows == 0
        || g1.field != profile.field
        || g1.input_len != w.n
        || b_rows.len() != rows * w.k
        || y_rows.len() != rows * w.n
        || b_rows.iter().any(|&v| v >= p)
        || y_rows.iter().any(|&v| v >= p)
    {
        return false;
    }
    let w_digest = weight_digest_i8(&w.w, w.k, w.n);
    let transcript = commit_single_claim(profile.field, &w_digest, b_rows, y_rows, rows, context);
    let challenges = SparseChallenge::derive_fiat_shamir(profile, b"direct-w", &transcript, g1.code_len);
    let z_rows: Vec<Vec<u64>> = (0..rows)
        .map(|r| g1.encode(&y_rows[r * w.n..(r + 1) * w.n]))
        .collect();
    for e in &challenges {
        let r_vec = g1.encode_transpose_sparse(e);
        let u = profile.field.weight_mul_vec(w, &r_vec);
        for r in 0..rows {
            let lhs = profile.field.dot(&b_rows[r * w.k..(r + 1) * w.k], &u);
            let rhs = e.dot_dense(&z_rows[r]);
            if lhs != rhs {
                return false;
            }
        }
    }
    true
}

fn commit_single_claim(
    field: RaaField,
    mat_digest: &Digest,
    b_rows: &[u64],
    y_rows: &[u64],
    rows: usize,
    context: &[u8],
) -> Digest {
    let mut h = Ts::new(ds::FREIVALDS);
    h.absorb(b"hfhss/maverick-raa/claim/v1")
        .absorb(&[field.tag()])
        .absorb(mat_digest)
        .absorb(context)
        .absorb_u64(rows as u64)
        .absorb_u64(b_rows.len() as u64)
        .absorb_u64(y_rows.len() as u64);
    for &v in b_rows {
        h.absorb_u64(v);
    }
    for &v in y_rows {
        h.absorb_u64(v);
    }
    h.digest()
}

// ============================================================================
// Zero-Weight Recursive Sparse Batch Delegation (Maverick Protocol 2)
// ============================================================================

/// One MVM claim `Y_b = B_b * W_b (mod p)` in a batch (`rows x k` input, `rows x n` claimed output).
#[derive(Clone)]
pub struct RaaBatchClaim<'a> {
    pub b_rows: &'a [u64],
    pub y_rows: &'a [u64],
    pub rows: usize,
}

/// Tiny public verifier key stored on a zero-weight phone (`Tier P`):
/// **`0 B` weights, `0 B` secret state, ~160 bytes total**!
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RaaPhoneVerifierKey {
    pub profile: RaaProfile,
    pub batch_size: usize,
    pub k: usize,
    pub n: usize,
    pub n1: usize,
    pub n2: usize,
    pub g1_seed: Digest,
    pub g2_seed: Digest,
    /// Single 32-byte Merkle root committing to all `N_2 x N_1` entries of `Q_aux = G_2 * stack(Q_b)`.
    pub q_aux_root: Digest,
    pub layers_digest: Digest,
}

impl RaaPhoneVerifierKey {
    /// Serialized size of the phone verifier key in bytes (`0 B` weights, `0 B` secret state).
    pub const fn wire_bytes(&self) -> usize {
        1 + 8 * 5 + 32 * 4
    }
}

fn qaux_chunk_leaf(col: usize, chunk_idx: usize, chunk: &[u64]) -> Digest {
    let mut h = Ts::new(ds::LEAF);
    h.absorb(b"hfhss/maverick-raa/qaux-chunk/v1")
        .absorb_u64(col as u64)
        .absorb_u64(chunk_idx as u64)
        .absorb_u64(chunk.len() as u64);
    for &v in chunk {
        h.absorb_u64(v);
    }
    h.digest()
}

fn qaux_col_leaf(col: usize, col_root: &Digest) -> Digest {
    let mut h = Ts::new(ds::LEAF);
    h.absorb(b"hfhss/maverick-raa/qaux-col/v1")
        .absorb_u64(col as u64)
        .absorb(col_root);
    h.digest()
}

/// Merkle opening of one 64-entry chunk inside column `col` of `Q_aux`.
#[derive(Clone, Debug)]
pub struct QAuxChunkOpening {
    pub chunk_idx: usize,
    pub values: Vec<u64>,
    pub path: Vec<Digest>,
}

/// Merkle opening of all challenged chunks of one column `col` of `Q_aux` against `q_aux_root`.
#[derive(Clone, Debug)]
pub struct QAuxColumnOpening {
    pub col: usize,
    pub col_root: Digest,
    pub col_path: Vec<Digest>,
    pub chunks: Vec<QAuxChunkOpening>,
}

/// Server's delegated batch verification proof for Maverick Protocol 2:
/// - `u_reps[q] = Q_tilde * e_1^{(q)} in F^{B * K}` (`q in 0..ell_1`),
/// - `q_aux_entries[col_idx][row_idx] = Q_aux[row, col]` for the `(ell_2 * t_2) x (ell_1 * t_1)`
///   challenged submatrix (optionally accompanied by 2-level Merkle proofs against `q_aux_root`).
#[derive(Clone, Debug)]
pub struct RaaRecursiveBatchProof {
    pub primary_u: Vec<Vec<u64>>,
    /// Sorted unique challenged primary column indices (`<= ell_1 * t_1`).
    pub unique_cols: Vec<u32>,
    /// Sorted unique challenged secondary row indices (`<= ell_2 * t_2`).
    pub unique_rows: Vec<u32>,
    /// Challenged submatrix `[c_idx * unique_rows.len() + r_idx] = Q_aux[unique_rows[r_idx], unique_cols[c_idx]]`.
    pub q_aux_submatrix: Vec<u64>,
    /// Optional cryptographic 2-level Merkle proofs binding every entry in `q_aux_submatrix` to `q_aux_root`.
    pub merkle_openings: Option<Vec<QAuxColumnOpening>>,
}

impl RaaRecursiveBatchProof {
    /// Compact wire bytes of `(primary_u, q_aux_submatrix)` (excluding optional Merkle paths).
    pub fn algebraic_wire_bytes(&self, field: RaaField) -> usize {
        let bits = field.bits_per_elem();
        let u_elems: usize = self.primary_u.iter().map(Vec::len).sum();
        let sub_elems = self.q_aux_submatrix.len();
        ((u_elems + sub_elems) * bits).div_ceil(8)
    }

    /// Total wire bytes including Merkle opening paths when attached.
    pub fn total_wire_bytes(&self, field: RaaField) -> usize {
        let base = self.algebraic_wire_bytes(field);
        let Some(openings) = &self.merkle_openings else {
            return base;
        };
        let bits = field.bits_per_elem();
        let merkle_bytes: usize = openings
            .iter()
            .map(|co| {
                32 + co.col_path.len() * 32
                    + co.chunks
                        .iter()
                        .map(|ch| (ch.values.len() * bits).div_ceil(8) + ch.path.len() * 32)
                        .sum::<usize>()
            })
            .sum();
        base + merkle_bytes
    }
}

/// Server-side transparent public state for a batch of `B` layers of shape `K x N`.
/// Holds `Q_b = W_b * G_1`, `G_1`, `G_2`, and optionally materialized `Q_aux = G_2 * stack(Q_b)`
/// with its 2-level Merkle commitment tree.
pub struct RaaBatchPublic {
    pub profile: RaaProfile,
    pub g1: RaaEncoder,
    pub g2: RaaEncoder,
    pub layers: Vec<RaaPublicLayer>,
    /// Materialized column-major `Q_aux`: `q_aux_cols[col]` has length `N_2` (`None` in streaming mode).
    q_aux_cols: Option<Vec<Vec<u64>>>,
    /// Top Merkle tree over `N_1` column roots (`None` when streaming without full commitment).
    top_tree: Option<Merkle>,
    col_roots: Option<Vec<Digest>>,
    pub phone_key: RaaPhoneVerifierKey,
}

impl RaaBatchPublic {
    /// Full transparent preprocessing: precomputes `Q_b = W_b * G_1`, full `Q_aux = G_2 * stack(Q_b)`,
    /// and the 2-level Merkle commitment root `q_aux_root` (`0` secret state).
    pub fn precompute(
        profile: RaaProfile,
        layers: Vec<RaaPublicLayer>,
        g1: RaaEncoder,
        g2_seed: Digest,
    ) -> Self {
        assert!(!layers.is_empty());
        let (k, n, n1) = (layers[0].k, layers[0].n, g1.code_len);
        assert!(layers
            .iter()
            .all(|l| l.field == profile.field && l.k == k && l.n == n && l.n_code == n1 && l.g1_seed == g1.seed));
        let batch_size = layers.len();
        let g2 = RaaEncoder::new(profile.field, batch_size * k, profile.rep_factor, g2_seed);
        let n2 = g2.code_len;

        // Encode every column `col in 0..n1` of stacked `Q_tilde` via `G_2` (`0` multiplications!).
        let cols_and_roots: Vec<(Vec<u64>, Digest)> = par_map(n1, |col| {
            let mut stacked_col = Vec::with_capacity(batch_size * k);
            for l in &layers {
                for kk in 0..k {
                    stacked_col.push(l.q_mat[kk * n1 + col]);
                }
            }
            let encoded = g2.encode(&stacked_col);
            let leaves: Vec<Digest> = encoded
                .chunks(QAUX_LEAF_CHUNK)
                .enumerate()
                .map(|(ci, ch)| qaux_chunk_leaf(col, ci, ch))
                .collect();
            let col_root = Merkle::build(leaves).root();
            (encoded, col_root)
        });
        let (q_aux_cols, col_roots): (Vec<Vec<u64>>, Vec<Digest>) = cols_and_roots.into_iter().unzip();
        let top_leaves: Vec<Digest> = col_roots
            .iter()
            .enumerate()
            .map(|(col, r)| qaux_col_leaf(col, r))
            .collect();
        let top_tree = Merkle::build(top_leaves);
        let q_aux_root = top_tree.root();
        let layers_digest = hash_layer_digests(&layers);
        let phone_key = RaaPhoneVerifierKey {
            profile,
            batch_size,
            k,
            n,
            n1,
            n2,
            g1_seed: g1.seed,
            g2_seed,
            q_aux_root,
            layers_digest,
        };
        Self {
            profile,
            g1,
            g2,
            layers,
            q_aux_cols: Some(q_aux_cols),
            top_tree: Some(top_tree),
            col_roots: Some(col_roots),
            phone_key,
        }
    }

    /// Streaming setup for very large (27B-scale) dimensions where materializing the full `N_2 x N_1`
    /// `Q_aux` matrix in memory is avoided: `Q_aux` columns are computed on demand for only the
    /// `<= ell_1 * t_1` challenged columns during proving (exact same values as [`Self::precompute`]).
    pub fn setup_streaming(
        profile: RaaProfile,
        layers: Vec<RaaPublicLayer>,
        g1: RaaEncoder,
        g2_seed: Digest,
    ) -> Self {
        assert!(!layers.is_empty());
        let (k, n, n1) = (layers[0].k, layers[0].n, g1.code_len);
        assert!(layers
            .iter()
            .all(|l| l.field == profile.field && l.k == k && l.n == n && l.n_code == n1 && l.g1_seed == g1.seed));
        let batch_size = layers.len();
        let g2 = RaaEncoder::new(profile.field, batch_size * k, profile.rep_factor, g2_seed);
        let n2 = g2.code_len;
        let layers_digest = hash_layer_digests(&layers);
        let mut h = Ts::new(ds::FREIVALDS);
        h.absorb(b"hfhss/maverick-raa/streaming-qaux-id/v1")
            .absorb(&layers_digest)
            .absorb(&g2_seed)
            .absorb_u64(n1 as u64)
            .absorb_u64(n2 as u64);
        let phone_key = RaaPhoneVerifierKey {
            profile,
            batch_size,
            k,
            n,
            n1,
            n2,
            g1_seed: g1.seed,
            g2_seed,
            q_aux_root: h.digest(),
            layers_digest,
        };
        Self {
            profile,
            g1,
            g2,
            layers,
            q_aux_cols: None,
            top_tree: None,
            col_roots: None,
            phone_key,
        }
    }

    /// Computes column `col` of `Q_aux = G_2 * stack(Q_b)` (either from materialized cache or on-the-fly).
    pub fn q_aux_column(&self, col: usize) -> Vec<u64> {
        if let Some(cols) = &self.q_aux_cols {
            return cols[col].clone();
        }
        let k = self.phone_key.k;
        let n1 = self.phone_key.n1;
        let mut stacked = Vec::with_capacity(self.layers.len() * k);
        for l in &self.layers {
            for kk in 0..k {
                stacked.push(l.q_mat[kk * n1 + col]);
            }
        }
        self.g2.encode(&stacked)
    }

    /// Server prover for Maverick Protocol 2 (Recursive Sparse Delegation):
    /// 1. Derives primary `t_1`-sparse Fiat-Shamir challenges `e_1^{(q)}` from committed `(B_b, Y_b)`.
    /// 2. Computes delegated projections `u^{(q)} = Q_tilde * e_1^{(q)} in F^{B * K}`.
    /// 3. Commits to `{u^{(q)}}`, derives secondary `t_2`-sparse Fiat-Shamir challenges `e_2^{(j)}`.
    /// 4. Opens ONLY the challenged `(unique_rows x unique_cols)` entries of `Q_aux` (with 2-level
    ///    Merkle proofs if `with_merkle && self.top_tree.is_some()`).
    pub fn prove_recursive_batch(
        &self,
        claims: &[RaaBatchClaim<'_>],
        context: &[u8],
        with_merkle: bool,
    ) -> RaaRecursiveBatchProof {
        assert_eq!(claims.len(), self.layers.len());
        let primary_digest = commit_batch_claims(&self.phone_key, claims, context);
        let e1 = SparseChallenge::derive_fiat_shamir(&self.profile, b"batch-primary", &primary_digest, self.g1.code_len);

        // Compute `u^{(q)} = [Q_0 e_1^{(q)}; ...; Q_{B-1} e_1^{(q)}]`.
        let primary_u: Vec<Vec<u64>> = e1
            .iter()
            .map(|e| {
                let mut u = Vec::with_capacity(self.layers.len() * self.phone_key.k);
                for l in &self.layers {
                    u.extend_from_slice(&l.project_sparse(e));
                }
                u
            })
            .collect();

        let secondary_digest = commit_delegated_u(&primary_digest, &primary_u);
        let e2 = SparseChallenge::derive_fiat_shamir(&self.profile, b"batch-secondary", &secondary_digest, self.g2.code_len);

        let unique_cols = collect_unique_indices(&e1);
        let unique_rows = collect_unique_indices(&e2);
        let col_vecs: Vec<Vec<u64>> = par_map(unique_cols.len(), |ci| self.q_aux_column(unique_cols[ci] as usize));

        let mut q_aux_submatrix = Vec::with_capacity(unique_cols.len() * unique_rows.len());
        for col_v in &col_vecs {
            for &r in &unique_rows {
                q_aux_submatrix.push(col_v[r as usize]);
            }
        }

        let merkle_openings = if with_merkle {
            if let (Some(top_tree), Some(col_roots)) = (&self.top_tree, &self.col_roots) {
                let mut unique_chunks: Vec<usize> = unique_rows.iter().map(|&r| (r as usize) / QAUX_LEAF_CHUNK).collect();
                unique_chunks.sort_unstable();
                unique_chunks.dedup();
                let openings: Vec<QAuxColumnOpening> = par_map(unique_cols.len(), |ci| {
                    let col = unique_cols[ci] as usize;
                    let col_v = &col_vecs[ci];
                    let leaves: Vec<Digest> = col_v
                        .chunks(QAUX_LEAF_CHUNK)
                        .enumerate()
                        .map(|(chunk_idx, ch)| qaux_chunk_leaf(col, chunk_idx, ch))
                        .collect();
                    let col_tree = Merkle::build(leaves);
                    debug_assert_eq!(col_tree.root(), col_roots[col]);
                    let chunks: Vec<QAuxChunkOpening> = unique_chunks
                        .iter()
                        .map(|&chunk_idx| {
                            let lo = chunk_idx * QAUX_LEAF_CHUNK;
                            let hi = (lo + QAUX_LEAF_CHUNK).min(col_v.len());
                            QAuxChunkOpening {
                                chunk_idx,
                                values: col_v[lo..hi].to_vec(),
                                path: col_tree.path(chunk_idx),
                            }
                        })
                        .collect();
                    QAuxColumnOpening {
                        col,
                        col_root: col_roots[col],
                        col_path: top_tree.path(col),
                        chunks,
                    }
                });
                Some(openings)
            } else {
                None
            }
        } else {
            None
        };

        RaaRecursiveBatchProof { primary_u, unique_cols, unique_rows, q_aux_submatrix, merkle_openings }
    }
}

/// Stateless, zero-weight, zero-secret-state phone verifier for Maverick Protocol 2 (`Tier P`).
pub struct RaaPhoneVerifier {
    pub key: RaaPhoneVerifierKey,
    pub g1: RaaEncoder,
    pub g2: RaaEncoder,
}

impl RaaPhoneVerifier {
    pub fn new(key: RaaPhoneVerifierKey) -> Self {
        let g1 = RaaEncoder::new(key.profile.field, key.n, key.profile.rep_factor, key.g1_seed);
        let g2 = RaaEncoder::new(key.profile.field, key.batch_size * key.k, key.profile.rep_factor, key.g2_seed);
        assert_eq!(g1.code_len, key.n1);
        assert_eq!(g2.code_len, key.n2);
        Self { key, g1, g2 }
    }

    /// Verifies a recursive batch proof with **full cryptographic Merkle binding** against the pinned
    /// 32-byte `key.q_aux_root` (`require_merkle = true`), or algebraic-only against a pre-verified
    /// `q_aux_submatrix` (`require_merkle = false`, for streaming 27B phone benchmarks where the
    /// public `Q_aux` table is fetched from a pinned store).
    ///
    /// Reads **zero weights** and **zero secret state**; never retires on failure.
    pub fn verify_recursive_batch(
        &self,
        claims: &[RaaBatchClaim<'_>],
        proof: &RaaRecursiveBatchProof,
        context: &[u8],
        require_merkle: bool,
    ) -> bool {
        let profile = &self.key.profile;
        let field = profile.field;
        let p = field.modulus();
        let (bs, k, n) = (self.key.batch_size, self.key.k, self.key.n);
        if claims.len() != bs || proof.primary_u.len() != profile.ell {
            return false;
        }
        for c in claims {
            if c.rows == 0
                || c.b_rows.len() != c.rows * k
                || c.y_rows.len() != c.rows * n
                || c.b_rows.iter().any(|&v| v >= p)
                || c.y_rows.iter().any(|&v| v >= p)
            {
                return false;
            }
        }
        if proof
            .primary_u
            .iter()
            .any(|u| u.len() != bs * k || u.iter().any(|&v| v >= p))
        {
            return false;
        }
        if proof.q_aux_submatrix.iter().any(|&v| v >= p) {
            return false;
        }

        // 1. Recompute public Fiat-Shamir primary & secondary sparse challenges from committed transcript.
        let primary_digest = commit_batch_claims(&self.key, claims, context);
        let e1 = SparseChallenge::derive_fiat_shamir(profile, b"batch-primary", &primary_digest, self.g1.code_len);
        let secondary_digest = commit_delegated_u(&primary_digest, &proof.primary_u);
        let e2 = SparseChallenge::derive_fiat_shamir(profile, b"batch-secondary", &secondary_digest, self.g2.code_len);

        let want_cols = collect_unique_indices(&e1);
        let want_rows = collect_unique_indices(&e2);
        if proof.unique_cols != want_cols
            || proof.unique_rows != want_rows
            || proof.q_aux_submatrix.len() != want_cols.len() * want_rows.len()
        {
            return false;
        }

        // 2. If `require_merkle`, verify EVERY entry of `q_aux_submatrix` against the 32-byte `q_aux_root`!
        if require_merkle {
            let Some(openings) = &proof.merkle_openings else {
                return false;
            };
            if openings.len() != want_cols.len() {
                return false;
            }
            let n2 = self.g2.code_len;
            let total_chunks = n2.div_ceil(QAUX_LEAF_CHUNK);
            for (ci, co) in openings.iter().enumerate() {
                let col = want_cols[ci] as usize;
                if co.col != col {
                    return false;
                }
                if !merkle_verify(
                    &self.key.q_aux_root,
                    qaux_col_leaf(col, &co.col_root),
                    col,
                    &co.col_path,
                    self.g1.code_len,
                ) {
                    return false;
                }
                // Verify each opened chunk against `co.col_root`, then check every entry in `q_aux_submatrix`.
                let mut chunk_map = std::collections::HashMap::with_capacity(co.chunks.len());
                for ch in &co.chunks {
                    let want_len = QAUX_LEAF_CHUNK.min(n2.saturating_sub(ch.chunk_idx * QAUX_LEAF_CHUNK));
                    if ch.values.len() != want_len || ch.values.iter().any(|&v| v >= p) {
                        return false;
                    }
                    if !merkle_verify(
                        &co.col_root,
                        qaux_chunk_leaf(col, ch.chunk_idx, &ch.values),
                        ch.chunk_idx,
                        &ch.path,
                        total_chunks,
                    ) {
                        return false;
                    }
                    chunk_map.insert(ch.chunk_idx, ch.values.as_slice());
                }
                for (ri, &row) in want_rows.iter().enumerate() {
                    let cidx = (row as usize) / QAUX_LEAF_CHUNK;
                    let off = (row as usize) % QAUX_LEAF_CHUNK;
                    let Some(vals) = chunk_map.get(&cidx) else {
                        return false;
                    };
                    if vals[off] != proof.q_aux_submatrix[ci * want_rows.len() + ri] {
                        return false;
                    }
                }
            }
        }

        // 3. Secondary check (verifies delegated `u^{(q)} == Q_tilde * e_1^{(q)}`!):
        //    For every `(q, j)`: `e_2^{(j)T} Q_aux e_1^{(q)} == <e_2^{(j)}, G_2(u^{(q)})>`.
        let encoded_u: Vec<Vec<u64>> = proof.primary_u.iter().map(|u| self.g2.encode(u)).collect();
        for (q, e1q) in e1.iter().enumerate() {
            // Map primary sparse entries into `unique_cols` positions.
            let c_pos: Vec<(usize, u64)> = e1q
                .entries
                .iter()
                .map(|&(col, val)| (want_cols.binary_search(&col).unwrap(), val))
                .collect();
            for e2j in &e2 {
                let mut lhs = 0u64;
                for &(row, rval) in &e2j.entries {
                    let ri = want_rows.binary_search(&row).unwrap();
                    let mut inner = 0u64;
                    for &(ci, cval) in &c_pos {
                        let entry = proof.q_aux_submatrix[ci * want_rows.len() + ri];
                        inner = field.add(inner, field.mul(entry, cval));
                    }
                    lhs = field.add(lhs, field.mul(rval, inner));
                }
                let rhs = e2j.dot_dense(&encoded_u[q]);
                if lhs != rhs {
                    return false;
                }
            }
        }

        // 4. Primary check (verifies `Y_b == B_b * W_b` for every layer `b` and row `r`!):
        //    `<u_b^{(q)}, B_b[r]> == <e_1^{(q)}, G_1(Y_b[r])>`.
        for (b, claim) in claims.iter().enumerate() {
            let u_lo = b * k;
            let u_hi = (b + 1) * k;
            for r in 0..claim.rows {
                let z = self.g1.encode(&claim.y_rows[r * n..(r + 1) * n]);
                let brow = &claim.b_rows[r * k..(r + 1) * k];
                for (q, e1q) in e1.iter().enumerate() {
                    let lhs = field.dot(&proof.primary_u[q][u_lo..u_hi], brow);
                    let rhs = e1q.dot_dense(&z);
                    if lhs != rhs {
                        return false;
                    }
                }
            }
        }
        true
    }
}

fn hash_layer_digests(layers: &[RaaPublicLayer]) -> Digest {
    let mut h = Ts::new(ds::FREIVALDS);
    h.absorb(b"hfhss/maverick-raa/batch-layers/v1")
        .absorb_u64(layers.len() as u64);
    for l in layers {
        h.absorb(&l.q_digest);
    }
    h.digest()
}

fn commit_batch_claims(key: &RaaPhoneVerifierKey, claims: &[RaaBatchClaim<'_>], context: &[u8]) -> Digest {
    let mut h = Ts::new(ds::FREIVALDS);
    h.absorb(b"hfhss/maverick-raa/batch-claims/v1")
        .absorb(&key.q_aux_root)
        .absorb(&key.layers_digest)
        .absorb(context)
        .absorb_u64(claims.len() as u64);
    for c in claims {
        h.absorb_u64(c.rows as u64);
        for &v in c.b_rows {
            h.absorb_u64(v);
        }
        for &v in c.y_rows {
            h.absorb_u64(v);
        }
    }
    h.digest()
}

fn commit_delegated_u(primary_digest: &Digest, primary_u: &[Vec<u64>]) -> Digest {
    let mut h = Ts::new(ds::FREIVALDS);
    h.absorb(b"hfhss/maverick-raa/delegated-u/v1")
        .absorb(primary_digest)
        .absorb_u64(primary_u.len() as u64);
    for u in primary_u {
        h.absorb_u64(u.len() as u64);
        for &v in u {
            h.absorb_u64(v);
        }
    }
    h.digest()
}

fn collect_unique_indices(challenges: &[SparseChallenge]) -> Vec<u32> {
    let mut idxs: Vec<u32> = challenges
        .iter()
        .flat_map(|e| e.entries.iter().map(|&(pos, _)| pos))
        .collect();
    idxs.sort_unstable();
    idxs.dedup();
    idxs
}

// ============================================================================
// Upfront Per-Request Ceremony (`RequestCeremony` + Wavefront `StreamReinsPIRe`)
// ============================================================================

/// Sealed crate-private proof token certifying that a `StreamResponse` passed zero-secret-state
/// Maverick RAA verification before any secret key read (`sk_reads == 0` on tamper).
pub(crate) struct RaaVerifiedVerdict {
    layer: u64,
    rows: usize,
    n_cols: usize,
    digest: Digest,
}

impl RaaVerifiedVerdict {
    fn compute_digest(lp: &StreamLayerParams, pending: &StreamPending, resp: &StreamResponse) -> Digest {
        let mut h = Ts::new(ds::FREIVALDS);
        h.absorb(b"hfhss/maverick-raa/stream-verdict/v1")
            .absorb(&lp.digest())
            .absorb(pending.context())
            .absorb(&resp.y_root)
            .absorb_u64(resp.rows as u64)
            .absorb_u64(resp.n_cols as u64);
        for &v in pending.centered() {
            h.absorb_u64(v as u64);
        }
        for &v in &resp.b_star {
            h.absorb_u64(v);
        }
        h.digest()
    }

    pub(crate) fn matches(&self, lp: &StreamLayerParams, pending: &StreamPending, resp: &StreamResponse) -> bool {
        self.layer == lp.layer
            && self.rows == resp.rows
            && self.n_cols == resp.n_cols
            && self.digest == Self::compute_digest(lp, pending, resp)
    }
}

/// Transparent once-per-model public RAA representation of one `StreamReinsPIRe-PTQ1` layer:
/// combines the weight scan `W` (`k x n_cols`) and the public ring-packing operator `H'_W^T`
/// (`ell * n x n_cols`) into a single augmented matrix `W_full = [W ; H'_W^T]` (`(k + ell * n) x n_cols`)
/// so that `b* = [B_in || vec(ksk_b)] * W_full (mod Q_STREAM)` is verified with **zero secret state**,
/// **zero weight download on the phone**, and **zero retirement on failure**!
pub struct RaaStreamPublicLayer {
    pub layer: StreamLayerParams,
    pub batch: RaaBatchPublic,
    pub k_aug: usize,
}

impl RaaStreamPublicLayer {
    /// Transparent once-per-model preprocessing of a `StreamReinsPIRe` layer into `Q_full = [W ; H'_W^T] * G_1`
    /// and its recursive `Q_aux` commitment (`0` secret state).
    pub fn precompute(
        lp: &StreamLayerParams,
        w: &IntWeight,
        tier: RaaTier,
        g1_seed: Digest,
        g2_seed: Digest,
    ) -> Result<Self, StreamError> {
        let p = &lp.params;
        let n_cols = lp.n_cols;
        let k_ksk = p.ell * p.n;
        let k_aug = lp.k + k_ksk;
        let profile = RaaProfile::for_field_and_tier(RaaField::QStream, tier);
        let g1 = RaaEncoder::new(RaaField::QStream, n_cols, profile.rep_factor, g1_seed);

        // Extract exact public `H'_W^T` (`k_ksk x n_cols`) by running `public_packing_adjoint` on the
        // `n_cols` standard basis vectors (transparent once-per-model preprocessing!).
        let basis: Vec<Vec<u64>> = (0..n_cols)
            .map(|j| {
                let mut e = vec![0u64; n_cols];
                e[j] = 1;
                e
            })
            .collect();
        let adj = public_packing_adjoint(lp, w, &basis)?;
        let mut full_mat = vec![0u64; k_aug * n_cols];
        for kk in 0..lp.k {
            for j in 0..n_cols {
                full_mat[kk * n_cols + j] = RaaField::QStream.from_i64(w.w[kk * n_cols + j] as i64);
            }
        }
        for j in 0..n_cols {
            for l in 0..p.ell {
                for c in 0..p.n {
                    let row = lp.k + l * p.n + c;
                    full_mat[row * n_cols + j] = adj[j][l][c];
                }
            }
        }
        let q_layer = RaaPublicLayer::precompute_field_matrix(&full_mat, k_aug, n_cols, lp.digest(), &g1);
        let batch = RaaBatchPublic::precompute(profile, vec![q_layer], g1, g2_seed);
        Ok(Self { layer: *lp, batch, k_aug })
    }

    pub fn phone_key(&self) -> RaaPhoneVerifierKey {
        self.batch.phone_key.clone()
    }

    /// Server generates the zero-secret-state recursive sparse proof certifying `resp.b_star`
    /// against `(query, upload)`.
    pub fn prove_response(
        &self,
        query: &StreamQuery,
        upload: &[KskUpload],
        resp: &StreamResponse,
        request_id: &Digest,
        with_merkle: bool,
    ) -> RaaRecursiveBatchProof {
        let aug_in = pack_stream_augmented_input(query.rows, self.layer.k, &self.layer.params, &query.b, upload);
        let claim = RaaBatchClaim { b_rows: &aug_in, y_rows: &resp.b_star, rows: query.rows };
        self.batch.prove_recursive_batch(&[claim], request_id, with_merkle)
    }
}

/// Packs `[B_in (mod Q_STREAM) || vec(ksk_b)]` per row for the augmented linear check
/// `b* = B_in * W + vec(ksk_b) * H'_W^T (mod Q_STREAM)`.
pub fn pack_stream_augmented_input(
    rows: usize,
    k: usize,
    params: &StreamParams,
    b_centered: &[i64],
    upload: &[KskUpload],
) -> Vec<u64> {
    let k_ksk = params.ell * params.n;
    let k_aug = k + k_ksk;
    assert_eq!(b_centered.len(), rows * k);
    assert_eq!(upload.len(), rows);
    let mut out = Vec::with_capacity(rows * k_aug);
    for t in 0..rows {
        for &v in &b_centered[t * k..(t + 1) * k] {
            out.push(RaaField::QStream.from_i64(v));
        }
        for poly in &upload[t].b {
            out.extend_from_slice(poly);
        }
    }
    out
}

/// Upfront per-request upload sent by the client during [`RequestCeremony::begin`]:
/// `54.0 KiB` per row (`Everyday80`) / `108.0 KiB` per row (`Standard128`).
#[derive(Clone)]
pub struct CeremonyUpload {
    pub request_id: Digest,
    pub params: StreamParams,
    pub ksks: Vec<KskUpload>,
}

impl CeremonyUpload {
    pub fn wire_bytes(&self) -> usize {
        self.ksks.len() * self.params.upload_bytes_per_row()
    }
}

/// Public receipt emitted when [`RequestCeremony::finish_request`] consumes and zeroizes the request.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RequestReceipt {
    pub request_id: Digest,
    pub tier: RaaTier,
    pub rows: usize,
    pub upload_bytes: usize,
    pub layers_verified: usize,
    pub sk_reads: u64,
    pub rejected_attempts: u64,
}

/// Strictly single-request ephemeral inference ceremony bundling:
/// 1. Ephemeral `StreamSession` keys (`Zeroize` on `Drop`, move-consumed by [`Self::finish_request`]
///    so reuse across requests is a compile-time Rust type error),
/// 2. Upfront wavefront `StreamReinsPIRe` `prestage_mask` (`54 KiB` `Everyday80` / `108 KiB` `Standard128`),
/// 3. Zero-secret-state Maverick RAA post-batch verification before any `sk` decryption (`sk_reads == 0`
///    on tampered replies, zero retirement on failed verification).
pub struct RequestCeremony {
    request_id: Digest,
    session: StreamSession,
    tier: RaaTier,
    layers_verified: usize,
    rejected_attempts: u64,
}

impl Drop for RequestCeremony {
    fn drop(&mut self) {
        zeroize_slice(&mut self.request_id, 0u8);
        // `self.session` volatile-zeroizes `secrets` and `noise_seed` in `StreamSession::drop`.
    }
}

impl RequestCeremony {
    /// Mints a fresh single-request ephemeral ceremony for a production [`StreamReinsPireProfile`].
    pub fn begin_profile(
        profile: StreamReinsPireProfile,
        crs: &Digest,
        rows: usize,
        entropy: &SeedSource,
    ) -> Result<(Self, CeremonyUpload), StreamError> {
        Self::begin_with_params(&profile.params(), RaaTier::from_stream_profile(profile), crs, rows, entropy)
    }

    /// Mints a fresh single-request ephemeral ceremony with explicit [`StreamParams`] and [`RaaTier`].
    pub fn begin_with_params(
        params: &StreamParams,
        tier: RaaTier,
        crs: &Digest,
        rows: usize,
        entropy: &SeedSource,
    ) -> Result<(Self, CeremonyUpload), StreamError> {
        let session = StreamSession::new(params, crs, rows, entropy)?;
        let request_id = entropy.draw(b"hfhss/request-ceremony/id/v1");
        let upload = CeremonyUpload { request_id, params: *params, ksks: session.upload().to_vec() };
        Ok((Self { request_id, session, tier, layers_verified: 0, rejected_attempts: 0 }, upload))
    }

    /// Server-side wavefront pre-staging during the upfront request ceremony (runs before any prompt
    /// activation exists): computes `M_sess = H'_W * vec(ksk_b)` across all layers in `layers`.
    pub fn prestage_wavefront(
        layers: &[(&StreamServerLayer, &IntWeight)],
        upload: &CeremonyUpload,
    ) -> Result<Vec<PrestagedMask>, StreamError> {
        layers
            .iter()
            .map(|(srv, w)| srv.prestage_mask(w, &upload.ksks))
            .collect()
    }

    /// Server-side online scan using a prestaged wavefront mask (`0` NTTs on the critical path).
    pub fn online_scan(
        srv: &StreamServerLayer,
        w: &IntWeight,
        query: &StreamQuery,
        pre: &PrestagedMask,
    ) -> Option<(StreamResponse, ScanRecord)> {
        srv.apply_prestaged_scan(w, query, pre)
    }

    pub fn request_id(&self) -> &Digest {
        &self.request_id
    }

    pub fn tier(&self) -> RaaTier {
        self.tier
    }

    pub fn raa_profile(&self) -> RaaProfile {
        RaaProfile::for_field_and_tier(RaaField::QStream, self.tier)
    }

    pub fn upload_bytes(&self) -> usize {
        self.session.upload_bytes()
    }

    pub fn sk_reads(&self) -> u64 {
        self.session.sk_reads()
    }

    pub fn rejected_attempts(&self) -> u64 {
        self.rejected_attempts
    }

    pub fn encrypt_layer(&self, lp: &StreamLayerParams, x: &[i8]) -> Result<(StreamQuery, StreamPending), StreamError> {
        self.session.encrypt(lp, x)
    }

    /// Zero-secret-state Maverick RAA verification gate followed by decryption:
    /// 1. Checks `phone_verifier.verify_recursive_batch` on the augmented relation
    ///    `b* = [B_in || vec(ksk_b)] * [W ; H'_W^T] (mod Q_STREAM)` with `0` secret state.
    /// 2. On ANY verification failure, returns `Err(StreamReject::Direct)` with **`sk_reads` unchanged**
    ///    and **without retiring** the public verifier key!
    /// 3. Only after verification succeeds, consumes `pending` and decrypts `b*`.
    pub fn verify_raa_and_decrypt(
        &mut self,
        pending: StreamPending,
        lp: &StreamLayerParams,
        resp: &StreamResponse,
        mask: &StreamMaskPublic,
        phone_verifier: &RaaPhoneVerifier,
        proof: &RaaRecursiveBatchProof,
        require_merkle: bool,
    ) -> Result<Vec<i64>, StreamReject> {
        let rows = self.session.rows();
        if resp.rows != rows
            || resp.n_cols != lp.n_cols
            || resp.b_star.len() != rows * lp.n_cols
            || pending.centered().len() != rows * lp.k
            || resp.b_star.iter().any(|&v| v >= Q_STREAM)
        {
            return Err(StreamReject::Shape);
        }
        let aug_in = pack_stream_augmented_input(rows, lp.k, &lp.params, pending.centered(), self.session.upload());
        let claim = RaaBatchClaim { b_rows: &aug_in, y_rows: &resp.b_star, rows };
        if !phone_verifier.verify_recursive_batch(&[claim], proof, &self.request_id, require_merkle) {
            self.rejected_attempts += 1;
            return Err(StreamReject::Direct);
        }
        let verdict = RaaVerifiedVerdict {
            layer: lp.layer,
            rows: resp.rows,
            n_cols: resp.n_cols,
            digest: RaaVerifiedVerdict::compute_digest(lp, &pending, resp),
        };
        let out = self.session.decrypt_with_raa_verdict(pending, lp, resp, mask, verdict)?;
        self.layers_verified += 1;
        Ok(out)
    }

    /// Consumes this request ceremony by value at `EOF`, volatile-zeroizing every ephemeral secret on
    /// drop and returning a public receipt. Attempting to reuse the ceremony after `finish_request`
    /// is rejected at compile time by Rust's ownership rules.
    pub fn finish_request(self) -> RequestReceipt {
        let receipt = RequestReceipt {
            request_id: self.request_id,
            tier: self.tier,
            rows: self.session.rows(),
            upload_bytes: self.session.upload_bytes(),
            layers_verified: self.layers_verified,
            sk_reads: self.session.sk_reads(),
            rejected_attempts: self.rejected_attempts,
        };
        drop(self);
        receipt
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use hfhss_benches::SplitMix64;

    fn rand_weight(k: usize, n: usize, amp: i64, rng: &mut SplitMix64) -> IntWeight {
        let w: Vec<i8> = (0..k * n)
            .map(|_| ((rng.next_u64() % (2 * amp as u64 + 1)) as i64 - amp) as i8)
            .collect();
        IntWeight::from_integers(k, n, w).expect("valid IntWeight")
    }

    #[test]
    fn raa_dot_wide_residues_and_signed_extremes() {
        for field in [RaaField::M31, RaaField::QStream] {
            let p = field.modulus();
            for len in [0, 63, 64, 65, 4095, 4096, 4097, 5120, 6144, 17408, 32769, 34816, 248320] {
                let minus_one = vec![p - 1; len];
                // This formula is independent of both chunking and reduction.
                assert_eq!(field.dot(&minus_one, &minus_one), len as u64);
                for value in [i64::MIN, i64::MAX, (p / 2) as i64, -(p as i64 / 2)] {
                    let expected = (-(value as i128) * len as i128).rem_euclid(p as i128);
                    assert_eq!(field.dot_signed(&minus_one, &vec![value; len]), expected as u64);
                }
            }
        }
    }

    #[test]
    fn raa_profiles_meet_certified_it_soundness_bounds() {
        for prof in RaaProfile::ALL {
            assert!(
                prof.soundness_bits_single() > prof.kappa as f64 + 1.0,
                "{prof:?}: single = {:.2}b",
                prof.soundness_bits_single()
            );
            assert!(
                prof.soundness_bits_batch() > prof.kappa as f64,
                "{prof:?}: batch = {:.2}b <= {}",
                prof.soundness_bits_batch(),
                prof.kappa
            );
        }
    }

    #[test]
    fn raa_encoder_and_transpose_satisfy_exact_adjoint_identity_for_m31_and_qstream() {
        let mut rng = SplitMix64::new(0xAA01);
        for field in [RaaField::M31, RaaField::QStream] {
            let enc = RaaEncoder::new(field, 64, RAA_REP_FACTOR, [0x11; 32]);
            let v: Vec<u64> = (0..64).map(|_| rng.next_u64() % field.modulus()).collect();
            let e: Vec<u64> = (0..enc.code_len).map(|_| rng.next_u64() % field.modulus()).collect();
            let gv = enc.encode(&v);
            let gte = enc.encode_transpose(&e);
            assert_eq!(field.dot(&gv, &e), field.dot(&v, &gte), "adjoint mismatch on {field:?}");

            // Also verify sparse adjoint and linearity `E_G(a + b) = E_G(a) + E_G(b)`.
            let v2: Vec<u64> = (0..64).map(|_| rng.next_u64() % field.modulus()).collect();
            let sum_v: Vec<u64> = v.iter().zip(&v2).map(|(&a, &b)| field.add(a, b)).collect();
            let gv2 = enc.encode(&v2);
            let gsum = enc.encode(&sum_v);
            for j in 0..enc.code_len {
                assert_eq!(gsum[j], field.add(gv[j], gv2[j]));
            }
            let prof = RaaProfile::for_field_and_tier(field, RaaTier::Everyday80);
            let ch = SparseChallenge::derive_fiat_shamir(&prof, b"adj-test", &[0x55; 32], enc.code_len);
            for sp in &ch {
                assert!(sp.is_valid(prof.t.min(enc.code_len)));
                let r = enc.encode_transpose_sparse(sp);
                assert_eq!(sp.dot_dense(&gv), field.dot(&v, &r));
            }
        }
    }

    #[test]
    fn direct_and_recursive_raa_verify_honest_and_reject_tamper_across_m31_and_qstream() {
        let mut rng = SplitMix64::new(0xBEEF_42);
        let (k, n, rows, batch_size) = (48usize, 40usize, 3usize, 3usize);
        for profile in RaaProfile::ALL {
            let field = profile.field;
            let g1 = RaaEncoder::new(field, n, profile.rep_factor, [0x22; 32]);
            let weights: Vec<IntWeight> = (0..batch_size).map(|_| rand_weight(k, n, 12, &mut rng)).collect();
            let q_layers: Vec<RaaPublicLayer> = weights.iter().map(|w| RaaPublicLayer::precompute(w, &g1)).collect();
            let batch_pub = RaaBatchPublic::precompute(profile, q_layers.clone(), g1.clone(), [0x33; 32]);
            let stream_pub = RaaBatchPublic::setup_streaming(profile, q_layers.clone(), g1.clone(), [0x33; 32]);

            let b_vecs: Vec<Vec<u64>> = (0..batch_size)
                .map(|_| (0..rows * k).map(|_| rng.next_u64() % field.modulus()).collect())
                .collect();
            let y_vecs: Vec<Vec<u64>> = (0..batch_size)
                .map(|b| field.matmul_i8(&b_vecs[b], rows, &weights[b]))
                .collect();

            // 1. Direct checks (both `Q_b` and raw `W_b`) accept honest and reject 1-entry tamper.
            assert!(verify_mvm_direct_q(&profile, &g1, &q_layers[0], &b_vecs[0], &y_vecs[0], rows, b"ctx"));
            assert!(verify_mvm_direct_weight(&profile, &g1, &weights[0], &b_vecs[0], &y_vecs[0], rows, b"ctx"));
            let mut y_bad = y_vecs[0].clone();
            y_bad[rows * n - 1] = field.add(y_bad[rows * n - 1], 1);
            assert!(!verify_mvm_direct_q(&profile, &g1, &q_layers[0], &b_vecs[0], &y_bad, rows, b"ctx"));
            assert!(!verify_mvm_direct_weight(&profile, &g1, &weights[0], &b_vecs[0], &y_bad, rows, b"ctx"));

            // 2. Recursive sparse batch delegation (with cryptographic 2-level Merkle proofs!).
            let claims: Vec<RaaBatchClaim<'_>> = (0..batch_size)
                .map(|b| RaaBatchClaim { b_rows: &b_vecs[b], y_rows: &y_vecs[b], rows })
                .collect();
            let proof = batch_pub.prove_recursive_batch(&claims, b"batch-ctx", true);
            let stream_proof = stream_pub.prove_recursive_batch(&claims, b"batch-ctx", false);
            // Streaming `q_aux_column` MUST be bit-for-bit identical to materialized `Q_aux` on every column!
            for col in 0..g1.code_len {
                assert_eq!(batch_pub.q_aux_column(col), stream_pub.q_aux_column(col));
            }
            let stream_phone = RaaPhoneVerifier::new(stream_pub.phone_key.clone());
            assert!(stream_phone.verify_recursive_batch(&claims, &stream_proof, b"batch-ctx", false));

            let phone = RaaPhoneVerifier::new(batch_pub.phone_key.clone());
            assert!(phone.verify_recursive_batch(&claims, &proof, b"batch-ctx", true));
            assert!(phone.key.wire_bytes() < 256, "phone key must be tiny (0 B weights, 0 secret state)");

            // Tamper 1: single output entry in middle layer `Y_1`.
            let mut y1_bad = y_vecs[1].clone();
            y1_bad[7] = field.add(y1_bad[7], 1);
            let mut claims_bad = claims.clone();
            claims_bad[1] = RaaBatchClaim { b_rows: &b_vecs[1], y_rows: &y1_bad, rows };
            let proof_for_bad = batch_pub.prove_recursive_batch(&claims_bad, b"batch-ctx", true);
            assert!(!phone.verify_recursive_batch(&claims_bad, &proof_for_bad, b"batch-ctx", true));

            // Tamper 2: server cheats on delegated `u^{(0)}` while leaving `Y` honest.
            let mut proof_bad_u = proof.clone();
            proof_bad_u.primary_u[0][3] = field.add(proof_bad_u.primary_u[0][3], 1);
            assert!(!phone.verify_recursive_batch(&claims, &proof_bad_u, b"batch-ctx", true));

            // Tamper 3: server lies about an opened `Q_aux` entry (caught by Merkle verification!).
            let mut proof_bad_qaux = proof.clone();
            proof_bad_qaux.q_aux_submatrix[0] = field.add(proof_bad_qaux.q_aux_submatrix[0], 1);
            assert!(!phone.verify_recursive_batch(&claims, &proof_bad_qaux, b"batch-ctx", true));
        }
    }

    #[test]
    fn request_ceremony_enforces_pre_decrypt_raa_zero_secret_state_and_non_retirement() {
        let mut rng = SplitMix64::new(0xCE4E_2026);
        let p = StreamParams::insecure_test(16);
        let crs = [0x77; 32];
        let rows = 2usize;
        let w = rand_weight(32, 24, 3, &mut rng);
        let (server, mask) = StreamServerLayer::setup(&p, &crs, 5, &w, rows).expect("setup");
        let lp = &server.public;

        // Public once-per-model RAA preprocessing (`0` secret state, reusable by all clients!).
        let raa_layer =
            RaaStreamPublicLayer::precompute(lp, &w, RaaTier::Everyday80, [0xA1; 32], [0xB2; 32]).expect("raa layer");
        let phone = RaaPhoneVerifier::new(raa_layer.phone_key());

        // Client begins a single-request ephemeral ceremony and sends wavefront `KskUpload`.
        let entropy = SeedSource::FixedForBenchmark(b"req-ceremony-test");
        let (mut ceremony, upload) =
            RequestCeremony::begin_with_params(&p, RaaTier::Everyday80, &crs, rows, &entropy).expect("ceremony");
        assert_eq!(upload.wire_bytes(), rows * p.upload_bytes_per_row());

        // Upfront wavefront prestage runs BEFORE any activation `x` exists!
        let prestaged = RequestCeremony::prestage_wavefront(&[(&server, &w)], &upload).expect("wavefront prestage");

        // Now prompt arrives -> client encrypts -> server runs 0-NTT online scan -> produces RAA proof.
        let amp = lp.x_abs_max().clamp(1, 16);
        let x: Vec<i8> = (0..rows * lp.k)
            .map(|_| ((rng.next_u64() % (2 * amp as u64 + 1)) as i64 - amp) as i8)
            .collect();
        let (query, pending) = ceremony.encrypt_layer(lp, &x).expect("encrypt");
        let (resp, _rec) = RequestCeremony::online_scan(&server, &w, &query, &prestaged[0]).expect("scan");
        let proof = raa_layer.prove_response(&query, &upload.ksks, &resp, ceremony.request_id(), true);

        // 1. Tampered `b*` MUST be rejected BEFORE any secret key read (`sk_reads == 0`),
        //    and does NOT retire the zero-secret-state verifier!
        let mut bad_resp = resp.clone();
        bad_resp.b_star[5] = RaaField::QStream.add(bad_resp.b_star[5], 1);
        let bad_proof = raa_layer.prove_response(&query, &upload.ksks, &bad_resp, ceremony.request_id(), true);
        // Re-encrypt a fresh layer 6 to test non-retirement cleanly on two sequential calls,
        // or test directly with a second ceremony sharing the EXACT SAME public `phone` verifier!
        let (mut ceremony_bad, upload_bad) =
            RequestCeremony::begin_with_params(&p, RaaTier::Everyday80, &crs, rows, &SeedSource::FixedForBenchmark(b"req-bad"))
                .expect("ceremony2");
        let pre_bad = RequestCeremony::prestage_wavefront(&[(&server, &w)], &upload_bad).unwrap();
        let (q_bad, pend_bad) = ceremony_bad.encrypt_layer(lp, &x).unwrap();
        let (mut r_bad, _) = RequestCeremony::online_scan(&server, &w, &q_bad, &pre_bad[0]).unwrap();
        r_bad.b_star[3] = RaaField::QStream.add(r_bad.b_star[3], 1);
        let p_bad = raa_layer.prove_response(&q_bad, &upload_bad.ksks, &r_bad, ceremony_bad.request_id(), true);
        assert_eq!(
            ceremony_bad.verify_raa_and_decrypt(pend_bad, lp, &r_bad, &mask, &phone, &p_bad, true).err(),
            Some(StreamReject::Direct)
        );
        assert_eq!(ceremony_bad.sk_reads(), 0, "tampered response MUST NOT read secret key");
        assert_eq!(ceremony_bad.rejected_attempts(), 1);
        let _ = bad_proof;
        let _ = ceremony_bad.finish_request();

        // 2. The EXACT SAME public `phone` verifier STILL accepts an honest response on `ceremony`
        //    (no retirement because verifier holds 0 secret state!) and recovers `X * W` bit-for-bit!
        let got = ceremony
            .verify_raa_and_decrypt(pending, lp, &resp, &mask, &phone, &proof, true)
            .expect("honest response verified and decrypted");
        let xi: Vec<i64> = x.iter().map(|&v| v as i64).collect();
        let want: Vec<i64> = crate::proof_freivalds::exact_int_gemm(&xi, &w.w, rows, w.k, w.n)
            .into_iter()
            .map(|v| v as i64)
            .collect();
        assert_eq!(got, want);
        assert_eq!(ceremony.sk_reads(), rows as u64);

        // 3. `finish_request(self)` consumes and zeroizes the ceremony at `EOF`.
        let receipt = ceremony.finish_request();
        assert_eq!(receipt.layers_verified, 1);
        assert_eq!(receipt.sk_reads, rows as u64);
    }

    #[test]
    fn production_upload_sizes_match_116kib_everyday80_and_232kib_standard128() {
        let ev80 = StreamReinsPireProfile::Everyday80.params().upload_bytes_per_row();
        let std128 = StreamReinsPireProfile::Standard128.params().upload_bytes_per_row();
        assert_eq!(ev80, 118_784, "Everyday80 upload is 116.0 KiB per row");
        assert_eq!(std128, 237_568, "Standard128 upload is 232.0 KiB per row");
    }
}
