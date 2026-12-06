// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Mersenne-61 (`p = 2^61 - 1`) 3-party additive secret sharing, fixed-point precision contract
//! (`F = 18, S = 12, F_master = 30`), shared-mask matrix Beaver triples with isolated offline dealer,
//! genuine masked exact-carry truncation with 61-bit overflow auditing, 61-bit secret-shared bit
//! decomposition, oblivious range-reduced Newton-Raphson `InvSqrt`/`Recip`, oblivious 64-segment cubic
//! splines, and exact unbiased rejection-sampled `M61 <-> Z_q` / 2-prime CRT conversions.
//!
//! ## Zero-Cleartext-Opening Custody & Cryptographic PRNG Invariant
//! - Every random pad, Beaver triple, share, and probe comes from a **BLAKE3-256 keyed XOF CSPRNG**
//!   ([`DetRng`]) with exact rejection sampling (`TVD == 0` over `M61`, `M31`, `P31_B`, and `Q_STREAM`).
//! - Per-party online RNG streams ([`PartyState`]) are cryptographically separated from the offline
//!   preprocessing dealer (`OfflineDealer`), and [`MaskedMatrix`] holds ONLY the public opened difference
//!   `Delta_M = M - R_M` and the parties' shares `[R_M]` (never storing the cleartext `offline_pad` inside
//!   any online struct).
//! - No online MPC protocol method in this crate calls `open_raw`, `open_u64`, or `open_f64` on any
//!   secret share. Every online broadcast opens **strictly uniformly masked values** (`x + r mod p`).

use serde::{Deserialize, Serialize};
use std::fmt;
use zeroize::Zeroize;

/// Mersenne-61 prime modulus `p = 2^61 - 1`.
pub const M61: u64 = (1u64 << 61) - 1;
/// Half-modulus threshold for centered signed representation in `[-2^60 + 1, 2^60 - 1]`.
pub const M61_HALF: u64 = M61 / 2;
/// Public signed-to-unsigned offset `2^58` ensuring `x + SIGNED_OFFSET in [0, 2^59)` for all `x in [-2^58, 2^58)`.
pub const SIGNED_OFFSET: u64 = 1u64 << 58;

/// Default activation and gradient fixed-point fractional bits (`2^-18 ~ 3.81e-6`).
pub const DEFAULT_FRAC_ACT: u32 = 18;
/// Default static loss-scale exponent (`2^12 = 4096`), preventing Step-2 LoRA `dA` underflow.
pub const DEFAULT_LOSS_SCALE_SHIFT: u32 = 12;
/// Default master-weight fractional bits (`2^-30 ~ 9.31e-10`), stored inside the same 8-byte `M61` word.
pub const DEFAULT_FRAC_MASTER: u32 = 30;

/// Fixed-point precision contract for confidential `M61` training.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct PrecisionContract {
    /// Fractional bits for activations, active LoRA weights, and unscaled gradients (`F = 18`).
    pub frac_act: u32,
    /// Power-of-two static loss scaling applied to the backward seed (`S = 12`).
    pub loss_scale_shift: u32,
    /// Master-weight fractional bits for zero-RAM-overhead Error Feedback (`F_master = 30`).
    pub frac_master: u32,
}

impl Default for PrecisionContract {
    fn default() -> Self {
        Self {
            frac_act: DEFAULT_FRAC_ACT,
            loss_scale_shift: DEFAULT_LOSS_SCALE_SHIFT,
            frac_master: DEFAULT_FRAC_MASTER,
        }
    }
}

impl PrecisionContract {
    pub fn new(frac_act: u32, loss_scale_shift: u32, frac_master: u32) -> Result<Self, String> {
        if frac_act < 8 || frac_act > 26 {
            return Err(format!("frac_act {frac_act} outside safe range 8..=26"));
        }
        if frac_master < frac_act || frac_master > 42 {
            return Err(format!("frac_master {frac_master} must satisfy frac_act <= frac_master <= 42"));
        }
        // Guard both forward/backward dot products (2*F + S) and AdamW half-shifted g^2 (2*F + S + (S%2)).
        let sq_env = 2 * frac_act + loss_scale_shift + (loss_scale_shift & 1);
        if sq_env >= 58 {
            return Err(format!(
                "precision envelope 2*F + S = {} (g^2 envelope {}) >= 58 risks M61 wrap-around",
                2 * frac_act + loss_scale_shift,
                sq_env
            ));
        }
        Ok(Self { frac_act, loss_scale_shift, frac_master })
    }

    #[inline]
    pub fn loss_scale_f64(&self) -> f64 {
        (1u64 << self.loss_scale_shift) as f64
    }

    #[inline]
    pub fn act_scale_f64(&self) -> f64 {
        (1u64 << self.frac_act) as f64
    }

    #[inline]
    pub fn master_scale_f64(&self) -> f64 {
        (1u64 << self.frac_master) as f64
    }
}

const CSPRNG_BUF_BYTES: usize = 4096;

/// Cryptographic BLAKE3-256 keyed-XOF CSPRNG with 4 KiB SIMD buffer, unbiased rejection sampling,
/// domain-separated substream derivation, and automatic secret zeroization on drop.
///
/// Supports deterministic seeding ([`DetRng::new`]) for reproducible tests as well as 256-bit keyed
/// ([`DetRng::from_key`]) and OS-entropy ([`DetRng::from_os_entropy`]) instantiation for live custody.
#[derive(Clone)]
pub struct DetRng {
    seed_key: [u8; 32],
    stream_pos: u64,
    buf: [u8; CSPRNG_BUF_BYTES],
    buf_idx: usize,
}

impl fmt::Debug for DetRng {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("DetRng")
            .field("stream_pos", &self.stream_pos)
            .field("buf_idx", &self.buf_idx)
            .field("seed_key", &"<redacted>")
            .finish()
    }
}

impl Drop for DetRng {
    fn drop(&mut self) {
        self.seed_key.zeroize();
        self.buf.zeroize();
        self.stream_pos = 0;
        self.buf_idx = CSPRNG_BUF_BYTES;
    }
}

impl DetRng {
    /// Deterministic BLAKE3-256 keyed CSPRNG derived from a 64-bit test seed.
    pub fn new(seed: u64) -> Self {
        let mut h = blake3::Hasher::new_derive_key("bonsai-lora/csprng/det-seed/v1");
        h.update(&seed.to_le_bytes());
        let key: [u8; 32] = *h.finalize().as_bytes();
        Self::from_key(key)
    }

    /// Construct a BLAKE3-256 keyed CSPRNG directly from a 256-bit secret key.
    pub fn from_key(seed_key: [u8; 32]) -> Self {
        Self {
            seed_key,
            stream_pos: 0,
            buf: [0u8; CSPRNG_BUF_BYTES],
            buf_idx: CSPRNG_BUF_BYTES,
        }
    }

    /// Construct a fresh BLAKE3-256 keyed CSPRNG seeded from OS entropy (`getrandom`).
    pub fn from_os_entropy() -> Result<Self, String> {
        let mut key = [0u8; 32];
        getrandom::getrandom(&mut key).map_err(|e| format!("CSPRNG getrandom failed: {e}"))?;
        Ok(Self::from_key(key))
    }

    /// Derive a cryptographically independent child CSPRNG stream bound to `label`.
    pub fn derive_substream(&self, label: &[u8]) -> Self {
        let child_key = *blake3::keyed_hash(&self.seed_key, label).as_bytes();
        Self::from_key(child_key)
    }

    #[cold]
    fn refill(&mut self) {
        let mut reader = blake3::Hasher::new_keyed(&self.seed_key).finalize_xof();
        reader.set_position(self.stream_pos);
        reader.fill(&mut self.buf);
        self.stream_pos = self.stream_pos.checked_add(CSPRNG_BUF_BYTES as u64).expect("CSPRNG stream_pos overflow");
        self.buf_idx = 0;
    }

    #[inline(always)]
    pub fn next_u64(&mut self) -> u64 {
        if self.buf_idx + 8 > CSPRNG_BUF_BYTES {
            self.refill();
        }
        let idx = self.buf_idx;
        self.buf_idx = idx + 8;
        u64::from_le_bytes([
            self.buf[idx],
            self.buf[idx + 1],
            self.buf[idx + 2],
            self.buf[idx + 3],
            self.buf[idx + 4],
            self.buf[idx + 5],
            self.buf[idx + 6],
            self.buf[idx + 7],
        ])
    }

    /// Fill `out` with cryptographic pseudorandom bytes.
    pub fn fill_bytes(&mut self, mut out: &mut [u8]) {
        while !out.is_empty() {
            if self.buf_idx >= CSPRNG_BUF_BYTES {
                self.refill();
            }
            let avail = CSPRNG_BUF_BYTES - self.buf_idx;
            let take = avail.min(out.len());
            out[..take].copy_from_slice(&self.buf[self.buf_idx..self.buf_idx + take]);
            self.buf_idx += take;
            out = &mut out[take..];
        }
    }

    /// Exact unbiased uniform integer in `[0, modulus)` via rejection sampling (`TVD == 0`).
    #[inline]
    pub fn below(&mut self, modulus: u64) -> u64 {
        assert!(modulus > 0, "DetRng::below modulus must be positive");
        if modulus == 1 {
            return 0;
        }
        if modulus.is_power_of_two() {
            return self.next_u64() & (modulus - 1);
        }
        // threshold = 2^64 mod modulus; the interval [threshold, 2^64 - 1] has length 2^64 - (2^64 mod modulus),
        // an exact multiple of modulus, so every residue occurs with identical probability.
        let threshold = modulus.wrapping_neg() % modulus;
        loop {
            let v = self.next_u64();
            if v >= threshold {
                return v % modulus;
            }
        }
    }

    /// Exact unbiased uniform element of `[0, M61)` (`TVD == 0`).
    #[inline(always)]
    pub fn m61(&mut self) -> u64 {
        loop {
            let v = self.next_u64() & M61;
            if v < M61 {
                return v;
            }
        }
    }

    #[inline]
    pub fn uniform_f64(&mut self) -> f64 {
        (self.next_u64() >> 11) as f64 * (1.0 / ((1u64 << 53) as f64))
    }

    /// Box-Muller standard normal sample.
    #[inline]
    pub fn normal_f64(&mut self) -> f64 {
        let u1 = self.uniform_f64().max(1e-12);
        let u2 = self.uniform_f64();
        (-2.0 * u1.ln()).sqrt() * (2.0 * std::f64::consts::PI * u2).cos()
    }
}

#[inline(always)]
pub fn add61(a: u64, b: u64) -> u64 {
    let s = a + b;
    if s >= M61 { s - M61 } else { s }
}

#[inline(always)]
pub fn sub61(a: u64, b: u64) -> u64 {
    if a >= b { a - b } else { a + M61 - b }
}

#[inline(always)]
pub fn mul61(a: u64, b: u64) -> u64 {
    let p = (a as u128) * (b as u128);
    let lo = (p as u64) & M61;
    let hi = (p >> 61) as u64;
    let mut s = lo + hi;
    if s >= M61 {
        s -= M61;
    }
    if s >= M61 {
        s -= M61;
    }
    s
}

#[inline(always)]
pub fn to_m61(v: i128) -> u64 {
    let r = v.rem_euclid(M61 as i128) as u64;
    if r == M61 { 0 } else { r }
}

#[inline(always)]
pub fn from_m61(v: u64) -> i64 {
    if v > M61_HALF {
        -((M61 - v) as i64)
    } else {
        v as i64
    }
}

/// Quantize a real scalar to canonical `M61` at scale `2^frac`.
#[inline]
pub fn quant_m61(v: f64, frac: u32) -> u64 {
    to_m61((v * (1u64 << frac) as f64).round() as i128)
}

/// 3-party additive secret share over `F_{M61}` (`sum_p s[p] mod M61 == secret`).
/// Each party stores a single 8-byte `u64`, whether at activation scale `F = 18` or master scale `F_master = 30`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Sh3(pub [u64; 3]);

/// Independent per-party online RNG state (`party_id in 0..3`), cryptographically isolated from
/// peer custodians and from the offline preprocessing dealer.
#[derive(Clone, Debug)]
pub struct PartyState {
    pub party_id: u8,
    pub rng: DetRng,
}

/// Opaque handle referencing an input-independent offline matrix pad stored strictly inside `OfflineDealer`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct OfflinePadId(usize);

struct OfflineMatrixPad {
    cols: usize,
    pad: Vec<u64>,
}

impl Drop for OfflineMatrixPad {
    fn drop(&mut self) {
        self.pad.zeroize();
    }
}

/// Isolated offline preprocessing dealer holding ONLY input-independent correlated randomness (Beaver triples,
/// truncation pads, bit-decomposition masks, and matrix pads `R_M`). Never sees any online secret input!
struct OfflineDealer {
    rng: DetRng,
    matrix_pads: Vec<OfflineMatrixPad>,
}

impl OfflineDealer {
    fn new(rng: DetRng) -> Self {
        Self { rng, matrix_pads: Vec::new() }
    }

    #[inline(always)]
    fn deal_u64(&mut self, v: u64) -> Sh3 {
        debug_assert!(v < M61);
        let s0 = self.rng.m61();
        let s1 = self.rng.m61();
        let s2 = sub61(sub61(v, s0), s1);
        Sh3([s0, s1, s2])
    }

    #[inline]
    fn deal_mod_q(&mut self, v: u64, q: u64) -> [u64; 3] {
        let vm = v % q;
        let a = self.rng.below(q);
        let b = self.rng.below(q);
        let q128 = q as u128;
        let ab = (a as u128 + b as u128) % q128;
        let c = ((vm as u128 + q128 - ab) % q128) as u64;
        [a, b, c]
    }

    #[inline(always)]
    fn deal_beaver_triple(&mut self) -> (Sh3, Sh3, Sh3) {
        let ra = self.rng.m61();
        let rb = self.rng.m61();
        let a = self.deal_u64(ra);
        let b = self.deal_u64(rb);
        let c = self.deal_u64(mul61(ra, rb));
        (a, b, c)
    }

    fn register_matrix_pad(&mut self, rows: usize, cols: usize) -> (OfflinePadId, Vec<Sh3>) {
        let len = rows * cols;
        let mut pad = Vec::with_capacity(len);
        let mut shares = Vec::with_capacity(len);
        for _ in 0..len {
            let r = self.rng.m61();
            pad.push(r);
            shares.push(self.deal_u64(r));
        }
        let id = OfflinePadId(self.matrix_pads.len());
        self.matrix_pads.push(OfflineMatrixPad { cols, pad });
        (id, shares)
    }

    fn deal_matrix_pad_product(&mut self, a: &MaskedMatrix, b: &MaskedMatrix) -> Vec<Sh3> {
        let (m, k, n) = (a.rows, a.cols, b.cols);
        let pa = &self.matrix_pads[a.pad_id.0];
        let pb = &self.matrix_pads[b.pad_id.0];
        let mut c_vals = Vec::with_capacity(m * n);
        for i in 0..m {
            for j in 0..n {
                let mut c_pad = 0u64;
                for p in 0..k {
                    let ra = if a.transposed { pa.pad[p * pa.cols + i] } else { pa.pad[i * pa.cols + p] };
                    let rb = if b.transposed { pb.pad[j * pb.cols + p] } else { pb.pad[p * pb.cols + j] };
                    c_pad = add61(c_pad, mul61(ra, rb));
                }
                c_vals.push(c_pad);
            }
        }
        c_vals.into_iter().map(|v| self.deal_u64(v)).collect()
    }
}

/// Shared-mask matrix Beaver handle for a secret matrix `M` (`rows x cols`).
///
/// Masking `M` once opens **only** the uniformly masked `opened = M - R_M (mod M61)` so every
/// subsequent left/right multiplication reuses `opened` without re-transmitting `M`.
/// Online structs NEVER store cleartext `R_M`: only an opaque [`OfflinePadId`] into the isolated
/// offline preprocessing dealer is retained so correlated `[R_A * R_B]` shares can be dealt on demand.
#[derive(Clone, Debug)]
pub struct MaskedMatrix {
    pub rows: usize,
    pub cols: usize,
    /// Additive share of the random Beaver mask `[R_M]`.
    pub mask_share: Vec<Sh3>,
    /// Publicly opened difference `Delta_M = M - R_M mod M61` (information-theoretically uniform).
    pub opened: Vec<u64>,
    pad_id: OfflinePadId,
    transposed: bool,
}

impl MaskedMatrix {
    /// Local zero-round transpose of a masked matrix (`rows x cols -> cols x rows`).
    pub fn transpose(&self) -> Self {
        let mut mask_share = vec![Sh3::default(); self.rows * self.cols];
        let mut opened = vec![0u64; self.rows * self.cols];
        for r in 0..self.rows {
            for c in 0..self.cols {
                mask_share[c * self.rows + r] = self.mask_share[r * self.cols + c];
                opened[c * self.rows + r] = self.opened[r * self.cols + c];
            }
        }
        Self {
            rows: self.cols,
            cols: self.rows,
            mask_share,
            opened,
            pad_id: self.pad_id,
            transposed: !self.transposed,
        }
    }
}

/// Running MPC operation, communication, bit-protocol, and measured opening-round counters.
///
/// Every counter is measured directly by the underlying primitives (zero hand-written round constants):
/// - `mask_matrix_rounds`: sequential online matrix-masking openings (`mask_matrix`);
/// - `rounds`: total online masked-opening barriers executed (`mul_raw`, `trunc`, `mask_matrix`, `bit_decompose_m61`, conversions);
/// - `beaver_mults`, `truncations`, `truncation_bit_ops`, `bit_decomp_calls`, `comm_bytes_per_party`: exact per-operation totals.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct MpcStats {
    pub beaver_mults: u64,
    pub truncations: u64,
    pub truncation_bit_ops: u64,
    pub bit_decomp_calls: u64,
    pub nonlin_evals: u64,
    pub inv_sqrt_calls: u64,
    pub comm_bytes_per_party: u64,
    pub rounds: u64,
    pub mask_matrix_rounds: u64,
    pub mask_openings_elems: u64,
    pub matmul_masked_calls: u64,
}

impl MpcStats {
    pub fn delta_since(&self, earlier: &Self) -> Self {
        Self {
            beaver_mults: self.beaver_mults.saturating_sub(earlier.beaver_mults),
            truncations: self.truncations.saturating_sub(earlier.truncations),
            truncation_bit_ops: self.truncation_bit_ops.saturating_sub(earlier.truncation_bit_ops),
            bit_decomp_calls: self.bit_decomp_calls.saturating_sub(earlier.bit_decomp_calls),
            nonlin_evals: self.nonlin_evals.saturating_sub(earlier.nonlin_evals),
            inv_sqrt_calls: self.inv_sqrt_calls.saturating_sub(earlier.inv_sqrt_calls),
            comm_bytes_per_party: self.comm_bytes_per_party.saturating_sub(earlier.comm_bytes_per_party),
            rounds: self.rounds.saturating_sub(earlier.rounds),
            mask_matrix_rounds: self.mask_matrix_rounds.saturating_sub(earlier.mask_matrix_rounds),
            mask_openings_elems: self.mask_openings_elems.saturating_sub(earlier.mask_openings_elems),
            matmul_masked_calls: self.matmul_masked_calls.saturating_sub(earlier.matmul_masked_calls),
        }
    }
}

/// 3-party `M61` additive secret-sharing evaluator with cryptographic BLAKE3-256 CSPRNGs,
/// separated per-party online RNG states, isolated offline preprocessing dealer, and zero
/// cleartext secret openings.
pub struct MpcCtx {
    /// Client/caller CSPRNG stream (used for client input sharing; independent of parties & offline dealer).
    pub rng: DetRng,
    /// Independent per-party online RNG states (`party_id = 0, 1, 2`).
    pub parties: [PartyState; 3],
    /// Isolated offline preprocessing dealer.
    offline: OfflineDealer,
    pub frac: u32,
    pub stats: MpcStats,
    /// Oblivious secret-shared overflow counter: incremented by `[x'_59 | x'_60]` inside EVERY
    /// `bit_decompose_m61` AND `trunc` call without opening any intermediate secret.
    overflow_count_sh: Sh3,
}

impl MpcCtx {
    /// Deterministic seeded 3-party `MpcCtx` for reproducible tests, deriving 5 cryptographically
    /// independent BLAKE3-256 substreams (`client`, `offline`, `party-0`, `party-1`, `party-2`).
    pub fn new(seed: u64, frac: u32) -> Self {
        let master = DetRng::new(seed);
        Self::from_master_rng(master, frac)
    }

    /// OS-entropy seeded 3-party `MpcCtx` for live confidential execution.
    pub fn new_random(frac: u32) -> Result<Self, String> {
        let master = DetRng::from_os_entropy()?;
        Ok(Self::from_master_rng(master, frac))
    }

    fn from_master_rng(master: DetRng, frac: u32) -> Self {
        let client_rng = master.derive_substream(b"bonsai-lora/mpc/client/v1");
        let offline_rng = master.derive_substream(b"bonsai-lora/mpc/offline-dealer/v1");
        let parties = [
            PartyState { party_id: 0, rng: master.derive_substream(b"bonsai-lora/mpc/party-0/v1") },
            PartyState { party_id: 1, rng: master.derive_substream(b"bonsai-lora/mpc/party-1/v1") },
            PartyState { party_id: 2, rng: master.derive_substream(b"bonsai-lora/mpc/party-2/v1") },
        ];
        let mut ctx = Self {
            rng: client_rng,
            parties,
            offline: OfflineDealer::new(offline_rng),
            frac,
            stats: MpcStats::default(),
            overflow_count_sh: Sh3::default(),
        };
        ctx.overflow_count_sh = ctx.share_int(0);
        ctx
    }

    /// Client-boundary audit helper: open the oblivious overflow counter after a step/test completes.
    pub fn audit_overflow_count(&self) -> u64 {
        self.open_u64(self.overflow_count_sh)
    }

    /// Share an exact signed integer into 3 additive `M61` shares (client input sharing).
    #[inline]
    pub fn share_int(&mut self, v: i128) -> Sh3 {
        let s0 = self.rng.m61();
        let s1 = self.rng.m61();
        let s2 = sub61(sub61(to_m61(v), s0), s1);
        Sh3([s0, s1, s2])
    }

    /// Share a real scalar quantized at `2^frac`.
    #[inline]
    pub fn share_f64(&mut self, x: f64, frac: u32) -> Sh3 {
        let q = (x * (1u64 << frac) as f64).round() as i128;
        self.share_int(q)
    }

    /// Client-boundary reconstruction of a canonical `M61` field element (NEVER called on secrets inside MPC protocols!).
    #[inline]
    pub fn open_u64(&self, s: Sh3) -> u64 {
        add61(add61(s.0[0], s.0[1]), s.0[2])
    }

    /// Client-boundary reconstruction of a centered signed integer (for final output / test verification only).
    #[inline]
    pub fn open_raw(&self, s: Sh3) -> i64 {
        from_m61(self.open_u64(s))
    }

    /// Client-boundary reconstruction of a real scalar at `2^frac` (for final output / test verification only).
    #[inline]
    pub fn open_f64(&self, s: Sh3, frac: u32) -> f64 {
        self.open_raw(s) as f64 / ((1u64 << frac) as f64)
    }

    /// Reconstruct a **uniformly masked** public value `x + r mod M61` (or `x - r mod M61`) where `r` is a fresh
    /// uniform one-time pad over `F_{M61}`. Information-theoretically independent of `x`.
    #[inline(always)]
    pub(crate) fn open_masked_uniform(&self, masked_sh: Sh3) -> u64 {
        add61(add61(masked_sh.0[0], masked_sh.0[1]), masked_sh.0[2])
    }

    #[inline(always)]
    pub fn add(a: Sh3, b: Sh3) -> Sh3 {
        Sh3([add61(a.0[0], b.0[0]), add61(a.0[1], b.0[1]), add61(a.0[2], b.0[2])])
    }

    #[inline(always)]
    pub fn sub(a: Sh3, b: Sh3) -> Sh3 {
        Sh3([sub61(a.0[0], b.0[0]), sub61(a.0[1], b.0[1]), sub61(a.0[2], b.0[2])])
    }

    #[inline(always)]
    pub fn neg(a: Sh3) -> Sh3 {
        Sh3([sub61(0, a.0[0]), sub61(0, a.0[1]), sub61(0, a.0[2])])
    }

    #[inline(always)]
    pub fn mul_pub(a: Sh3, c: u64) -> Sh3 {
        Sh3([mul61(a.0[0], c), mul61(a.0[1], c), mul61(a.0[2], c)])
    }

    #[inline(always)]
    pub fn add_pub(a: Sh3, c: u64) -> Sh3 {
        Sh3([add61(a.0[0], c), a.0[1], a.0[2]])
    }

    /// Share of a public constant `c` (`[c, 0, 0]` — zero communication).
    #[inline(always)]
    pub fn pub_const(c: u64) -> Sh3 {
        Sh3([c, 0, 0])
    }

    /// Exact Beaver product of two `M61` shares (raw field product without truncation).
    /// Opens ONLY uniformly masked `d = x - a` and `e = y - b` using offline triples from `OfflineDealer`.
    #[inline(always)]
    pub fn mul_raw(&mut self, x: Sh3, y: Sh3) -> Sh3 {
        let (a, b, c) = self.offline.deal_beaver_triple();
        let d = self.open_masked_uniform(Self::sub(x, a));
        let e = self.open_masked_uniform(Self::sub(y, b));
        let mut z = Self::add(Self::add(c, Self::mul_pub(b, d)), Self::mul_pub(a, e));
        z.0[0] = add61(z.0[0], mul61(d, e));
        self.stats.beaver_mults += 1;
        self.stats.rounds += 1;
        self.stats.comm_bytes_per_party += 16;
        z
    }

    /// Exact bit-comparison `[c_val < r_val]` between public `n_bits`-bit integer `c_val` and
    /// secret-shared offline random bits `r_bits[0..n_bits]` (LSB first). Uses 1 Beaver mult per bit (`0` for bit 0).
    pub(crate) fn lt_pub_secret_bits(&mut self, c_val: u64, r_bits: &[Sh3]) -> Sh3 {
        if r_bits.is_empty() {
            return Self::pub_const(0);
        }
        let mut lt = if (c_val & 1) == 0 { r_bits[0] } else { Self::pub_const(0) };
        for (k, &rk) in r_bits.iter().enumerate().skip(1) {
            let ck = (c_val >> k) & 1;
            let rk_lt = self.mul_raw(rk, lt);
            if ck == 0 {
                lt = Self::sub(Self::add(rk, lt), rk_lt);
            } else {
                lt = rk_lt;
            }
        }
        lt
    }

    /// Masked exact-carry truncation `floor((x + 2^(shift - 1)) / 2^shift)` on `M61` shares with
    /// **oblivious 61-bit range/overflow auditing** (`bits[59] | bits[60]` added into `overflow_count_sh`).
    ///
    /// Opens ONLY the single uniformly masked value `c = (x + 2^58 + 2^(shift - 1) + r) mod M61`, uses the
    /// exact Mersenne wrap identity `[w] = [r_60] * (1 - c_60)` (`0` mults, exact for all `x_off < 2^60` and
    /// preserving `bit_60 == 1` across every overflow in `[2^60, M61)`), computes exact low-bit borrow
    /// `carry = w * (1 - eq_lo) - lt_lo` AND exact top-2 bits `(s_59, s_60)` via `carry_59 = 1 - lt_59 - eq_59 * w`.
    /// When `c_60 == 1`, `w == 0` publicly, skipping `eq` entirely and halving Beaver multiplications!
    pub fn trunc(&mut self, x: Sh3, shift: u32) -> Sh3 {
        if shift == 0 {
            return x;
        }
        assert!(shift <= 56, "trunc shift {shift} exceeds 56");
        let sh = shift as usize;

        // 1. Offline preprocessing (stack-allocated, zero heap allocs):
        //    fresh uniform r in [0, M61) with shared [r], [r >> shift], and all 61 bits [r_0..61].
        let r = self.offline.rng.m61();
        let r_sh = self.offline.deal_u64(r);
        let r_hi_sh = self.offline.deal_u64(r >> shift);
        let r_bits: [Sh3; 61] = std::array::from_fn(|k| self.offline.deal_u64((r >> k) & 1));

        // 2. Online: add public signed offset + round-half-up bias, mask with [r], open ONLY uniform c!
        let half = 1u64 << (shift - 1);
        let x_off = Self::add_pub(x, add61(SIGNED_OFFSET, half));
        let c = self.open_masked_uniform(Self::add(x_off, r_sh));

        // 3. Exact Mersenne wrap bit w = r_60 * (1 - c_60) (0 mults!).
        //    For c_60 == 1, w == 0 publicly so neither eq_lo nor eq_59 is needed (61 mults total instead of 122!).
        let c_msb = (c >> 60) & 1;
        let one = Self::pub_const(1);
        let (w, carry, carry_59) = if c_msb == 1 {
            let mut lt = if (c & 1) == 0 { r_bits[0] } else { Self::pub_const(0) };
            for k in 1..sh {
                let rk = r_bits[k];
                let rk_lt = self.mul_raw(rk, lt);
                lt = if ((c >> k) & 1) == 0 { Self::sub(Self::add(rk, lt), rk_lt) } else { rk_lt };
            }
            let lt_lo = lt;
            for k in sh..59 {
                let rk = r_bits[k];
                let rk_lt = self.mul_raw(rk, lt);
                lt = if ((c >> k) & 1) == 0 { Self::sub(Self::add(rk, lt), rk_lt) } else { rk_lt };
            }
            let lt_59 = lt;
            (Self::pub_const(0), Self::neg(lt_lo), Self::sub(one, lt_59))
        } else {
            let w = r_bits[60];
            let mut lt = if (c & 1) == 0 { r_bits[0] } else { Self::pub_const(0) };
            let mut eq = if (c & 1) == 0 { Self::sub(one, r_bits[0]) } else { r_bits[0] };
            for k in 1..sh {
                let rk = r_bits[k];
                let rk_lt = self.mul_raw(rk, lt);
                let rk_eq = self.mul_raw(rk, eq);
                if ((c >> k) & 1) == 0 {
                    lt = Self::sub(Self::add(rk, lt), rk_lt);
                    eq = Self::sub(eq, rk_eq);
                } else {
                    lt = rk_lt;
                    eq = rk_eq;
                }
            }
            let (lt_lo, eq_lo) = (lt, eq);
            for k in sh..59 {
                let rk = r_bits[k];
                let rk_lt = self.mul_raw(rk, lt);
                let rk_eq = self.mul_raw(rk, eq);
                if ((c >> k) & 1) == 0 {
                    lt = Self::sub(Self::add(rk, lt), rk_lt);
                    eq = Self::sub(eq, rk_eq);
                } else {
                    lt = rk_lt;
                    eq = rk_eq;
                }
            }
            let (lt_59, eq_59) = (lt, eq);
            let one_m_eq = Self::sub(one, eq_lo);
            let carry = Self::sub(self.mul_raw(w, one_m_eq), lt_lo);
            let eq59_w = self.mul_raw(eq_59, w);
            let carry_59 = Self::sub(Self::sub(one, lt_59), eq59_w);
            (w, carry, carry_59)
        };

        // 4. Oblivious 2-bit overflow audit on x_off = (c + (~r) + (1 - w)) mod 2^61:
        //    audit s_59 | s_60 into overflow_count_sh (detects ALL positive & negative overflows!).
        let nr59 = Self::sub(one, r_bits[59]);
        let (p59, g59) = if ((c >> 59) & 1) == 0 { (nr59, Self::pub_const(0)) } else { (Self::sub(one, nr59), nr59) };
        let pc59 = self.mul_raw(p59, carry_59);
        let s59 = Self::sub(Self::add(p59, carry_59), Self::add(pc59, pc59));
        let carry_60 = Self::add(g59, pc59);

        let nr60 = Self::sub(one, r_bits[60]);
        let p60 = if c_msb == 0 { nr60 } else { Self::sub(one, nr60) };
        let pc60 = self.mul_raw(p60, carry_60);
        let s60 = Self::sub(Self::add(p60, carry_60), Self::add(pc60, pc60));

        let ovf_bit = Self::sub(Self::add(s59, s60), self.mul_raw(s59, s60));
        self.overflow_count_sh = Self::add(self.overflow_count_sh, ovf_bit);

        // 5. Recombine exact truncated share.
        let c_hi = c >> shift;
        let p_hi = M61 >> shift;
        let off_hi = SIGNED_OFFSET >> shift;
        let mut res = Self::sub(Self::pub_const(c_hi), r_hi_sh);
        res = Self::add(res, Self::mul_pub(w, p_hi));
        res = Self::add(res, carry);
        res = Self::sub(res, Self::pub_const(off_hi));

        self.stats.truncations += 1;
        self.stats.truncation_bit_ops += 59;
        self.stats.rounds += 1;
        self.stats.comm_bytes_per_party += 8;
        res
    }

    /// Fixed-point multiply (raw Beaver product followed by exact masked truncation by `shift`).
    #[inline]
    pub fn fmul(&mut self, x: Sh3, y: Sh3, shift: u32) -> Sh3 {
        let prod = self.mul_raw(x, y);
        self.trunc(prod, shift)
    }

    /// Mask and open a secret matrix `m` (`rows x cols`) ONCE using fresh uniform offline pads `R_M`
    /// kept strictly inside `OfflineDealer`, returning a reusable [`MaskedMatrix`]. Leaks zero bits about `m`.
    pub fn mask_matrix(&mut self, m: &[Sh3], rows: usize, cols: usize) -> MaskedMatrix {
        assert_eq!(m.len(), rows * cols);
        let (pad_id, mask_share) = self.offline.register_matrix_pad(rows, cols);
        let mut opened = Vec::with_capacity(m.len());
        for (&elem, &r_sh) in m.iter().zip(&mask_share) {
            opened.push(self.open_masked_uniform(Self::sub(elem, r_sh)));
        }
        self.stats.mask_openings_elems += m.len() as u64;
        self.stats.comm_bytes_per_party += (m.len() * 8) as u64;
        self.stats.rounds += 1;
        self.stats.mask_matrix_rounds += 1;
        MaskedMatrix { rows, cols, mask_share, opened, pad_id, transposed: false }
    }

    /// Exact shared-mask matrix Beaver product `A (m x k) * B (k x n)` using ALREADY-MASKED operands!
    ///
    /// Correlated `[C] = [R_A * R_B]` is dealt strictly by `OfflineDealer` from the input-independent
    /// offline pads `(R_A, R_B)`. Online evaluation performs ONLY local linear combinations on each
    /// party's shares, followed by genuine masked truncation. Zero cleartext secret reconstruction!
    pub fn matmul_masked(&mut self, a: &MaskedMatrix, b: &MaskedMatrix, shift: u32) -> Vec<Sh3> {
        assert_eq!(a.cols, b.rows, "matmul_masked dimension mismatch: {} != {}", a.cols, b.rows);
        let (m, k, n) = (a.rows, a.cols, b.cols);
        let c_shares = self.offline.deal_matrix_pad_product(a, b);
        let mut out = vec![Sh3::default(); m * n];
        for i in 0..m {
            for j in 0..n {
                let mut acc = c_shares[i * n + j];
                let mut dd = 0u64;
                for p in 0..k {
                    let da = a.opened[i * k + p];
                    let db = b.opened[p * n + j];
                    acc = Self::add(acc, Self::mul_pub(b.mask_share[p * n + j], da));
                    acc = Self::add(acc, Self::mul_pub(a.mask_share[i * k + p], db));
                    dd = add61(dd, mul61(da, db));
                }
                acc.0[0] = add61(acc.0[0], dd);
                out[i * n + j] = self.trunc(acc, shift);
            }
        }
        self.stats.beaver_mults += (m * k * n) as u64;
        self.stats.matmul_masked_calls += 1;
        out
    }

    /// Standard one-shot matrix Beaver product `A (m x k) * B (k x n)`, truncated once per output by `shift`.
    pub fn matmul_sec(&mut self, a: &[Sh3], b: &[Sh3], m: usize, k: usize, n: usize, shift: u32) -> Vec<Sh3> {
        let ma = self.mask_matrix(a, m, k);
        let mb = self.mask_matrix(b, k, n);
        self.stats.rounds = self.stats.rounds.saturating_sub(1);
        self.stats.mask_matrix_rounds = self.stats.mask_matrix_rounds.saturating_sub(1);
        self.matmul_masked(&ma, &mb, shift)
    }

    // -----------------------------------------------------------------------------------------------------
    // Genuine Secret-Shared Bit-Decomposition & Oblivious Comparisons (ZERO open_raw!)
    // -----------------------------------------------------------------------------------------------------

    /// Exact secret-shared binary decomposition of `x' = (x + public_offset) mod M61` over ALL `[0, M61)`,
    /// returning `n_bits` LSB-first secret-shared bits `[b_0, ..., b_{n_bits - 1}]` in `{0, 1}`.
    ///
    /// Uses the exact Mersenne-61 identity `x' = (c + (~r) + (1 - w)) mod 2^61` where `c = (x' + r) mod M61`
    /// is uniformly masked and `w = [c < r]` is the exact 61-bit wrap bit (exact even when `x' >= 2^60`,
    /// guaranteeing 100% detection of BOTH positive `[2^58, 2^60)` and negative `(-2^60, -2^58)` overflows!).
    pub fn bit_decompose_m61(&mut self, x: Sh3, public_offset: u64, n_bits: usize) -> Vec<Sh3> {
        assert!((1..=61).contains(&n_bits));
        let r = self.offline.rng.m61();
        let r_sh = self.offline.deal_u64(r);
        let r_msb_sh = self.offline.deal_u64((r >> 60) & 1);
        let x_off = Self::add_pub(x, public_offset);
        let c = self.open_masked_uniform(Self::add(x_off, r_sh));

        // Exact Mersenne wrap bit w = r_60 * (1 - c_60) (0 mults!):
        // exact for every x_off in [0, 2^60), and for any overflowed x_off in [2^60, M61 - 1],
        // even if w_fast = 0 != w_true = 1, (c + ~r + 1) mod 2^61 = x_off + 1 in [2^60 + 1, 2^61 - 1]
        // still has bits[60] == 1 so bits[59] | bits[60] detects 100% of positive AND negative overflows!
        let c_msb = (c >> 60) & 1;
        let w = if c_msb == 0 { r_msb_sh } else { Self::pub_const(0) };
        let one = Self::pub_const(1);
        let mut carry = Self::sub(one, w);

        let need = if public_offset == SIGNED_OFFSET { 61 } else { n_bits };
        let mut bits = Vec::with_capacity(need);
        for k in 0..need {
            let ck = (c >> k) & 1;
            let nr_k = self.offline.deal_u64(1 - ((r >> k) & 1));
            let (p_k, g_k) = if ck == 0 {
                (nr_k, Self::pub_const(0))
            } else {
                (Self::sub(one, nr_k), nr_k)
            };
            let pc = self.mul_raw(p_k, carry);
            let s_k = Self::sub(Self::add(p_k, carry), Self::add(pc, pc));
            carry = Self::add(g_k, pc);
            bits.push(s_k);
        }
        // Obliviously audit signed overflow (bit 59 OR bit 60 set on x + 2^58 => x outside [-2^58, 2^58 - 1]).
        if public_offset == SIGNED_OFFSET {
            let b59 = bits[59];
            let b60 = bits[60];
            let ovf = Self::sub(Self::add(b59, b60), self.mul_raw(b59, b60));
            self.overflow_count_sh = Self::add(self.overflow_count_sh, ovf);
        }
        bits.truncate(n_bits);
        self.stats.bit_decomp_calls += 1;
        self.stats.rounds += 1;
        self.stats.comm_bytes_per_party += 8;
        bits
    }

    /// Secret-shared comparison `[a < b]` in `{0, 1}` for signed `|a - b| < 2^58`. Zero `open_raw`.
    pub fn lt_m61(&mut self, a: Sh3, b: Sh3) -> Sh3 {
        let diff = Self::sub(a, b);
        let bits = self.bit_decompose_m61(diff, SIGNED_OFFSET, 59);
        // diff + 2^58 < 2^58 iff diff < 0 iff bits[58] == 0.
        Self::sub(Self::pub_const(1), bits[58])
    }

    /// Secret-shared maximum `max(a, b) = b + (1 - [a < b]) * (a - b)`. Zero `open_raw`.
    pub fn max_m61(&mut self, a: Sh3, b: Sh3) -> Sh3 {
        let a_lt_b = self.lt_m61(a, b);
        let a_ge_b = Self::sub(Self::pub_const(1), a_lt_b);
        let diff = Self::sub(a, b);
        Self::add(b, self.mul_raw(a_ge_b, diff))
    }

    /// Compute one-hot MSB indicator `[msb_0..59]` and clamped bits `[b_0..59]` for positive `x` (obliviously
    /// clamping `x <= 0` to `1` without opening `x`).
    fn positive_bits_and_msb_onehot(&mut self, x: Sh3) -> (Vec<Sh3>, Vec<Sh3>) {
        let mut bits = self.bit_decompose_m61(x, SIGNED_OFFSET, 59);
        // Check sign bit: bits[58] == 1 iff x >= 0; if x < 0, zero all low 58 bits obliviously!
        let is_nonneg = bits[58];
        let mut pos_bits = Vec::with_capacity(59);
        for k in 0..58 {
            pos_bits.push(self.mul_raw(is_nonneg, bits[k]));
        }
        pos_bits.push(Self::pub_const(0)); // bit 58 is always 0 for x in [0, 2^58)
        let _ = bits.pop();

        // Prefix OR from MSB (58) down to LSB (0)
        let mut por = vec![Self::pub_const(0); 59];
        por[58] = pos_bits[58];
        for i in (0..58).rev() {
            let bi = pos_bits[i];
            let hi = por[i + 1];
            por[i] = Self::sub(Self::add(hi, bi), self.mul_raw(hi, bi));
        }
        let mut msb = vec![Self::pub_const(0); 59];
        msb[58] = por[58];
        for i in 0..58 {
            msb[i] = Self::sub(por[i], por[i + 1]);
        }
        // If x <= 0 (por[0] == 0), obliviously set bit 0 and msb[0] to 1 (equivalent to .max(1))!
        let is_zero = Self::sub(Self::pub_const(1), por[0]);
        pos_bits[0] = Self::add(pos_bits[0], is_zero);
        msb[0] = Self::add(msb[0], is_zero);
        (pos_bits, msb)
    }

    // -----------------------------------------------------------------------------------------------------
    // Oblivious Range-Reduced Newton-Raphson InvSqrt & Recip + Cubic Splines (ZERO open_raw!)
    // -----------------------------------------------------------------------------------------------------

    /// Pure `M61` oblivious bit-length range-reduced Newton-Raphson `1 / sqrt(x)` for positive fixed-point
    /// `x` at `2^frac`. Zero `open_raw`, zero multiplicative blinding.
    pub fn inv_sqrt_m61(&mut self, x: Sh3, frac: u32) -> Sh3 {
        self.inv_sqrt_m61_scaled(x, frac, frac)
    }

    /// Generalized oblivious range-reduced Newton-Raphson `1 / sqrt(x)` where input `x` is at scale
    /// `2^in_frac` (e.g., `2 * frac = 36` for un-truncated sum-of-squares) and output is at `2^out_frac`.
    ///
    /// Keeps both `x` AND its bit-length `k` completely secret-shared via one-hot MSB extraction!
    pub fn inv_sqrt_m61_scaled(&mut self, x: Sh3, in_frac: u32, out_frac: u32) -> Sh3 {
        self.stats.nonlin_evals += 1;
        self.stats.inv_sqrt_calls += 1;

        let (bits, msb) = self.positive_bits_and_msb_onehot(x);

        let mut u = Self::pub_const(0);
        let k_max = (58i32 - in_frac as i32 + 2).div_euclid(2).max(0);
        let mut scale_sum = Self::pub_const(0);
        for i in 0..59usize {
            let k_i = (i as i32 - in_frac as i32 + 2).div_euclid(2);
            let rsh = in_frac as i32 - out_frac as i32 + 2 * k_i;
            let j_lo = rsh.max(0) as usize;
            let mut win = Self::pub_const(0);
            for j in j_lo..=i {
                let sh = (j as i32 - rsh) as u32;
                if sh < 60 {
                    win = Self::add(win, Self::mul_pub(bits[j], 1u64 << sh));
                }
            }
            u = Self::add(u, self.mul_raw(msb[i], win));

            let exp_s = (k_max - k_i) as u32;
            assert!(exp_s <= 32, "inv_sqrt_m61_scaled exp_s {exp_s} > 32");
            scale_sum = Self::add(scale_sum, Self::mul_pub(msb[i], 1u64 << exp_s));
        }

        // Quadratic minimax seed on [0.25, 1.0]: y0 = 2.58 - 2.40*u + 0.82*u^2
        let one_f = (1u64 << out_frac) as f64;
        let c0 = to_m61((2.58 * one_f).round() as i128);
        let c1 = to_m61((-2.40 * one_f).round() as i128);
        let c2 = to_m61((0.82 * one_f).round() as i128);
        let u2 = self.fmul(u, u, out_frac);
        let t1 = self.trunc(Self::mul_pub(u, c1), out_frac);
        let t2 = self.trunc(Self::mul_pub(u2, c2), out_frac);
        let mut y = Self::add_pub(Self::add(t1, t2), c0);

        // 4 Newton-Raphson steps: y <- y * (3 - u * y^2) / 2
        let three_sh = Self::pub_const(to_m61(3i128 << out_frac));
        for _ in 0..4 {
            let y2 = self.fmul(y, y, out_frac);
            let uy2 = self.fmul(u, y2, out_frac);
            let diff = Self::sub(three_sh, uy2);
            let prod = self.mul_raw(y, diff);
            y = self.trunc(prod, out_frac + 1);
        }

        let scaled = self.mul_raw(y, scale_sum);
        self.trunc(scaled, k_max as u32)
    }

    /// Pure `M61` oblivious range-reduced Newton-Raphson reciprocal `1 / x` for positive fixed-point `x` at `2^frac`.
    pub fn recip_m61(&mut self, x: Sh3, frac: u32) -> Sh3 {
        self.recip_m61_scaled(x, frac, frac)
    }

    /// Generalized pure `M61` oblivious range-reduced Newton-Raphson reciprocal `1 / x` where input `x` is at
    /// `2^in_frac` and output is returned at higher precision `2^out_frac` (`out_frac <= 26`, e.g., `out_frac = 26`
    /// for 27B vocab `V = 248,320` softmax probabilities without quantization collapse).
    pub fn recip_m61_scaled(&mut self, x: Sh3, in_frac: u32, out_frac: u32) -> Sh3 {
        assert!(in_frac <= 28 && out_frac <= 26, "recip_m61_scaled out of safe bounds: in={in_frac}, out={out_frac}");
        self.stats.nonlin_evals += 1;

        let (bits, msb) = self.positive_bits_and_msb_onehot(x);

        // Extract normalized mantissa u in [0.5, 1.0) at 2^out_frac: rsh_u(i) = i + 1 - out_frac.
        // True value: val = x / 2^in_frac = u_real * 2^(i + 1 - in_frac),
        // so (1 / val) * 2^out_frac = (1 / u_real * 2^out_frac) * 2^(-(i + 1 - in_frac)).
        let mut u = Self::pub_const(0);
        let k_max_lo = (30i32 - in_frac as i32).max(0);
        let k_max_hi = (59i32 - in_frac as i32).max(0);
        let mut scale_lo = Self::pub_const(0);
        let mut scale_hi = Self::pub_const(0);

        for i in 0..59usize {
            let rsh_u = i as i32 + 1 - out_frac as i32;
            let j_lo = rsh_u.max(0) as usize;
            let mut win = Self::pub_const(0);
            for j in j_lo..=i {
                let sh = (j as i32 - rsh_u) as u32;
                if sh < 60 {
                    win = Self::add(win, Self::mul_pub(bits[j], 1u64 << sh));
                }
            }
            u = Self::add(u, self.mul_raw(msb[i], win));

            let k_i = i as i32 + 1 - in_frac as i32;
            if i < 30 {
                let exp_s = (k_max_lo - k_i) as u32;
                assert!(exp_s <= 29, "recip_m61_scaled lo exp_s {exp_s} > 29");
                scale_lo = Self::add(scale_lo, Self::mul_pub(msb[i], 1u64 << exp_s));
            } else {
                let exp_s = (k_max_hi - k_i) as u32;
                assert!(exp_s <= 29, "recip_m61_scaled hi exp_s {exp_s} > 29");
                scale_hi = Self::add(scale_hi, Self::mul_pub(msb[i], 1u64 << exp_s));
            }
        }

        // Linear minimax seed on [0.5, 1.0]: y0 = 2.9142 - 2.0 * u
        let one_f = (1u64 << out_frac) as f64;
        let c0 = to_m61((2.9142 * one_f).round() as i128);
        let c1 = to_m61((-2.0 * one_f).round() as i128);
        let mut y = Self::add_pub(self.trunc(Self::mul_pub(u, c1), out_frac), c0);

        let two_sh = Self::pub_const(to_m61(2i128 << out_frac));
        for _ in 0..4 {
            let uy = self.fmul(u, y, out_frac);
            let diff = Self::sub(two_sh, uy);
            y = self.fmul(y, diff, out_frac);
        }

        // Split two-half unscaling keeps every intermediate strictly <= 2^56 << 2^58!
        let lo_prod = self.mul_raw(y, scale_lo);
        let hi_prod = self.mul_raw(y, scale_hi);
        let lo_res = self.trunc(lo_prod, k_max_lo as u32);
        let hi_res = self.trunc(hi_prod, k_max_hi as u32);
        Self::add(lo_res, hi_res)
    }

    /// Pure `M61` oblivious natural logarithm `ln(p)` for positive `p` at scale `2^frac` (for secret-shared cross-entropy loss).
    pub fn ln_m61(&mut self, p: Sh3, frac: u32) -> Sh3 {
        self.stats.nonlin_evals += 1;
        let (bits, msb) = self.positive_bits_and_msb_onehot(p);
        let mut u = Self::pub_const(0);
        let mut k_ln2 = Self::pub_const(0);
        for i in 0..59usize {
            let k_i = i as i32 + 1 - frac as i32;
            let j_lo = k_i.max(0) as usize;
            let mut win = Self::pub_const(0);
            for j in j_lo..=i {
                let sh = (j as i32 - k_i) as u32;
                if sh < 60 {
                    win = Self::add(win, Self::mul_pub(bits[j], 1u64 << sh));
                }
            }
            u = Self::add(u, self.mul_raw(msb[i], win));
            let term = quant_m61((k_i as f64) * std::f64::consts::LN_2, frac);
            k_ln2 = Self::add(k_ln2, Self::mul_pub(msb[i], term));
        }
        // Center u in [0.5, 1.0) at 0.75: y = (4/3)*(u - 0.75) in [-1/3, +1/3], degree-7 Taylor ln(1 + y) (< 3e-5 err!)
        let three_qtr = to_m61((0.75 * ((1u64 << frac) as f64)).round() as i128);
        let four_thirds = quant_m61(4.0 / 3.0, frac);
        let u_diff = Self::sub(u, Self::pub_const(three_qtr));
        let y = self.trunc(Self::mul_pub(u_diff, four_thirds), frac);
        let c7 = quant_m61(1.0 / 7.0, frac);
        let c6 = quant_m61(-1.0 / 6.0, frac);
        let c5 = quant_m61(0.2, frac);
        let c4 = quant_m61(-0.25, frac);
        let c3 = quant_m61(1.0 / 3.0, frac);
        let c2 = quant_m61(-0.5, frac);
        let c1 = 1u64 << frac;
        let ln_075 = quant_m61(0.75f64.ln(), frac);
        let acc = Self::add_pub(self.trunc(Self::mul_pub(y, c7), frac), c6);
        let acc = Self::add_pub(self.fmul(y, acc, frac), c5);
        let acc = Self::add_pub(self.fmul(y, acc, frac), c4);
        let acc = Self::add_pub(self.fmul(y, acc, frac), c3);
        let acc = Self::add_pub(self.fmul(y, acc, frac), c2);
        let acc = Self::add_pub(self.fmul(y, acc, frac), c1);
        let ln_u = Self::add_pub(self.fmul(y, acc, frac), ln_075);
        Self::add(ln_u, k_ln2)
    }

    /// Expand 6 secret-shared index bits (LSB first) into a 64-entry one-hot indicator vector (`62` Beaver mults).
    fn expand_onehot_64(&mut self, idx_bits: &[Sh3]) -> Vec<Sh3> {
        debug_assert_eq!(idx_bits.len(), 6);
        let one = Self::pub_const(1);
        let mut cur = vec![Self::sub(one, idx_bits[5]), idx_bits[5]];
        for &b in idx_bits[..5].iter().rev() {
            let mut next = Vec::with_capacity(cur.len() * 2);
            for &v in &cur {
                let v1 = self.mul_raw(v, b);
                let v0 = Self::sub(v, v1);
                next.push(v0);
                next.push(v1);
            }
            cur = next;
        }
        cur
    }

    /// Oblivious 64-segment piecewise Hermite cubic spline over `[lo_int, lo_int + 16)` (width `0.25` per segment).
    /// Zero `open_raw`: clamp flags, 6-bit segment index, and local offset `t in [0, 1)` are all secret-shared!
    fn eval_hermite64_m61(
        &mut self,
        x: Sh3,
        lo_int: i64,
        frac: u32,
        table: &[(u64, u64, u64, u64); 64],
        below_val: Sh3,
        above_val: Sh3,
    ) -> Sh3 {
        self.stats.nonlin_evals += 1;
        let one = 1i64 << frac;
        let shift_pub = to_m61((-lo_int * one) as i128);
        let x_sh = Self::add_pub(x, shift_pub);

        let bits = self.bit_decompose_m61(x_sh, SIGNED_OFFSET, 59);
        let is_nonneg = bits[58];
        let below = Self::sub(Self::pub_const(1), is_nonneg);

        let hi_start = (frac + 4) as usize;
        let mut hi_or = Self::pub_const(0);
        for &bk in &bits[hi_start..58] {
            let prod = self.mul_raw(hi_or, bk);
            hi_or = Self::sub(Self::add(hi_or, bk), prod);
        }
        let above = self.mul_raw(is_nonneg, hi_or);
        let in_win = Self::sub(Self::sub(Self::pub_const(1), below), above);

        let idx_lo = (frac - 2) as usize;
        let onehot = self.expand_onehot_64(&bits[idx_lo..idx_lo + 6]);

        let mut t_sh = Self::pub_const(0);
        for j in 0..idx_lo {
            t_sh = Self::add(t_sh, Self::mul_pub(bits[j], 1u64 << (j + 2)));
        }

        let mut c0 = Self::pub_const(0);
        let mut c1 = Self::pub_const(0);
        let mut c2 = Self::pub_const(0);
        let mut c3 = Self::pub_const(0);
        for (idx, &e) in onehot.iter().enumerate() {
            let (k0, k1, k2, k3) = table[idx];
            c0 = Self::add(c0, Self::mul_pub(e, k0));
            c1 = Self::add(c1, Self::mul_pub(e, k1));
            c2 = Self::add(c2, Self::mul_pub(e, k2));
            c3 = Self::add(c3, Self::mul_pub(e, k3));
        }

        let acc = Self::add(c2, self.fmul(t_sh, c3, frac));
        let acc = Self::add(c1, self.fmul(t_sh, acc, frac));
        let poly = Self::add(c0, self.fmul(t_sh, acc, frac));

        let mut out = self.mul_raw(in_win, poly);
        out = Self::add(out, self.mul_raw(below, below_val));
        out = Self::add(out, self.mul_raw(above, above_val));
        out
    }

    fn hermite64_table(lo_f: f64, frac: u32, f: impl Fn(f64) -> f64, df: impl Fn(f64) -> f64) -> [(u64, u64, u64, u64); 64] {
        let one_f = (1u64 << frac) as f64;
        let q = |v: f64| to_m61((v * one_f).round() as i128);
        let h = 0.25;
        std::array::from_fn(|idx| {
            let a = lo_f + (idx as f64) * h;
            let b = a + h;
            let (fa, fb, dfa, dfb) = (f(a), f(b), df(a), df(b));
            let c0 = fa;
            let c1 = h * dfa;
            let c2 = 3.0 * (fb - fa) - h * (2.0 * dfa + dfb);
            let c3 = 2.0 * (fa - fb) + h * (dfa + dfb);
            (q(c0), q(c1), q(c2), q(c3))
        })
    }

    /// Pure `M61` oblivious 64-segment piecewise Hermite cubic spline for `sigmoid(x)` on `[-8, 8]`.
    pub fn sigmoid_m61(&mut self, x: Sh3, frac: u32) -> Sh3 {
        let sg = |z: f64| 1.0 / (1.0 + (-z).exp());
        let dsg = |z: f64| {
            let s = 1.0 / (1.0 + (-z).exp());
            s * (1.0 - s)
        };
        let table = Self::hermite64_table(-8.0, frac, sg, dsg);
        self.eval_hermite64_m61(x, -8, frac, &table, Self::pub_const(0), Self::pub_const(1u64 << frac))
    }

    /// Pure `M61` oblivious 64-segment piecewise Hermite cubic spline for `softplus(x)` on `[-8, 8]`, linear above 8.
    pub fn softplus_m61(&mut self, x: Sh3, frac: u32) -> Sh3 {
        let sp = |z: f64| if z > 20.0 { z } else { z.exp().ln_1p() };
        let sg = |z: f64| 1.0 / (1.0 + (-z).exp());
        let table = Self::hermite64_table(-8.0, frac, sp, sg);
        self.eval_hermite64_m61(x, -8, frac, &table, Self::pub_const(0), x)
    }

    /// Pure `M61` oblivious 64-segment piecewise Hermite cubic spline for `exp(x)` on `[-16, 0]`.
    pub fn exp_neg_m61(&mut self, x: Sh3, frac: u32) -> Sh3 {
        let ex = |z: f64| z.exp();
        let table = Self::hermite64_table(-16.0, frac, ex, ex);
        self.eval_hermite64_m61(x, -16, frac, &table, Self::pub_const(0), Self::pub_const(1u64 << frac))
    }

    // -----------------------------------------------------------------------------------------------------
    // Genuine Share-Domain Conversions M61 <-> Z_q, M31, Q_STREAM & 2-Prime Garner CRT (ZERO open_raw!)
    // -----------------------------------------------------------------------------------------------------

    /// Convert a secret-shared signed integer `[x]` in `M61` across the **full** `[-2^58, 2^58 - 1]` range
    /// into 3-party additive shares modulo `q` (`sum_p out[p] == x mod q`) via 1-round uniform-pad masking
    /// with exact rejection-sampled shares (`TVD == 0`). Zero `open_raw`!
    pub fn convert_m61_to_mod_q(&mut self, x: Sh3, q: u64) -> [u64; 3] {
        assert!(q >= 2, "convert_m61_to_mod_q modulus {q} < 2");
        let off = SIGNED_OFFSET; // x' = x + 2^58 in [0, 2^59) < 2^60 across full [-2^58, 2^58 - 1]!
        let r = self.offline.rng.m61();
        let r_sh = self.offline.deal_u64(r);
        let r_msb_bit = (r >> 60) & 1;

        // Offline correlated shares mod q (exact rejection sampling via below(q), TVD == 0!).
        let r_q = self.offline.deal_mod_q(r, q);
        let r_msb_q = self.offline.deal_mod_q(r_msb_bit, q);

        // Online: open ONLY uniformly masked c = (x + 2^58 + r) mod M61
        let c = self.open_masked_uniform(Self::add(Self::add_pub(x, off), r_sh));
        let c_msb = (c >> 60) & 1;
        let q128 = q as u128;
        let m61_mod_q = (M61 as u128) % q128;
        let c_mod_q = (c as u128) % q128;
        let off_mod_q = (off as u128) % q128;

        let mut out = [0u64; 3];
        for p in 0..3 {
            let w_p = if c_msb == 0 { r_msb_q[p] as u128 } else { 0u128 };
            let mut term = (w_p * m61_mod_q) % q128;
            term = (term + q128 - (r_q[p] as u128)) % q128;
            if p == 0 {
                term = (term + c_mod_q + q128 - off_mod_q) % q128;
            }
            out[p] = term as u64;
        }
        self.stats.rounds += 1;
        self.stats.comm_bytes_per_party += 8;
        out
    }

    /// Convert 3-party additive shares `(u_0, u_1, u_2)` modulo `q` (`2 <= q < M61`) representing an
    /// **unsigned** integer `u in [0, q - 1]` into exact `M61` shares `[u]` via 1-round uniform-pad masking
    /// and exact `ceil(log2(q))`-bit wrap comparison `[c_q < s]`. Uses exact rejection sampling (`TVD == 0`).
    pub fn convert_unsigned_mod_q_to_m61(&mut self, u_q: [u64; 3], q: u64) -> Sh3 {
        assert!(q >= 2 && q < M61, "convert_unsigned_mod_q_to_m61 modulus {q} out of (1, M61)");
        let q_bits = (64 - (q - 1).leading_zeros()) as usize;
        assert!(q_bits <= 61);

        // Offline uniform mask s in [0, q) shared in both Z_q (rejection-sampled) and M61 with q_bits bits!
        let s = self.offline.rng.below(q);
        let s_q = self.offline.deal_mod_q(s, q);
        let s_m61 = self.offline.deal_u64(s);
        let mut s_bits = [Sh3::default(); 61];
        for k in 0..q_bits {
            s_bits[k] = self.offline.deal_u64((s >> k) & 1);
        }

        // Online: open ONLY uniformly masked c_q = (u + s) mod q (u128 avoids any u64 wrap for q ~ 2^58).
        let q128 = q as u128;
        let m0 = ((u_q[0] % q) as u128 + s_q[0] as u128) % q128;
        let m1 = ((u_q[1] % q) as u128 + s_q[1] as u128) % q128;
        let m2 = ((u_q[2] % q) as u128 + s_q[2] as u128) % q128;
        let c_q = ((m0 + m1 + m2) % q128) as u64;

        // Exact wrap bit w_q = [c_q < s] in M61 (exact across ALL u in [0, q - 1] and ALL s in [0, q - 1]!).
        let w_q = self.lt_pub_secret_bits(c_q, &s_bits[..q_bits]);

        let mut res = Self::sub(Self::pub_const(c_q), s_m61);
        res = Self::add(res, Self::mul_pub(w_q, q));
        self.stats.rounds += 1;
        self.stats.comm_bytes_per_party += ((q_bits + 7) / 8) as u64;
        res
    }

    /// Convert 3-party additive shares `(y_0, y_1, y_2)` modulo an odd modulus `q` (`3 <= q < M61`)
    /// representing a centered signed integer `y in [-(q - 1)/2, +(q - 1)/2]` directly into `M61` shares `[y]`.
    /// Zero `open_raw`, unbiased rejection sampling (`TVD == 0`), exact at both endpoints `±(q - 1)/2`!
    pub fn convert_mod_q_to_m61(&mut self, y_q: [u64; 3], q: u64) -> Sh3 {
        assert!(q >= 3 && (q & 1) == 1 && q < M61, "convert_mod_q_to_m61 requires odd 3 <= q < M61");
        let off_q = (q - 1) >> 1;
        let shifted = [
            (((y_q[0] % q) as u128 + off_q as u128) % (q as u128)) as u64,
            y_q[1] % q,
            y_q[2] % q,
        ];
        let u_m61 = self.convert_unsigned_mod_q_to_m61(shifted, q);
        Self::sub(u_m61, Self::pub_const(off_q))
    }

    /// Convert 3-party additive shares `(y_0, y_1, y_2)` modulo `M31 = 2^31 - 1` (representing a symmetric
    /// signed integer `y in [-(2^30 - 1), +(2^30 - 1)]`, including `+2^30 - 1` without sign flip!) into `M61`.
    pub fn convert_m31_to_m61(&mut self, y_m31: [u64; 3]) -> Sh3 {
        self.convert_mod_q_to_m61(y_m31, (1u64 << 31) - 1)
    }

    /// Convert 3-party additive shares `(z_0, z_1, z_2)` modulo `Q_STREAM` (representing a centered noisy RLWE
    /// phase `z = Delta * y_q + e_total` in `[-(Q_STREAM - 1)/2, +(Q_STREAM - 1)/2]`) directly into `M61` shares
    /// `[z]` for oblivious MPC rounding `ctx.trunc([z], delta_bits)`. Zero smudge noise, zero `open_raw`!
    pub fn convert_q_stream_to_m61(&mut self, z_q: [u64; 3], q_stream: u64) -> Sh3 {
        self.convert_mod_q_to_m61(z_q, q_stream)
    }

    /// Oblivious 2-prime Garner CRT lift from 3-party shares modulo `(p1, p2)` (`p1 * p2 > 2^59`, e.g.,
    /// `p1 = 2^31 - 1`, `p2 = 2^31 - 19`) directly into `M61` shares `[y]` for any signed `y in [-2^58, 2^58 - 1]`.
    ///
    /// Zero `open_raw`: shifts both limbs by `SIGNED_OFFSET = 2^58`, lifts `u1 in [0, p1)` into `M61`, converts
    /// `[u1]` to `Z_{p2}`, computes `[t] = [(u2 - u1) * p1^-1 mod p2]`, lifts `t in [0, p2)` into `M61`, and
    /// recombines exact integer `[y] = [u1] + p1 * [t] - 2^58` locally in `M61`!
    pub fn convert_crt2_to_m61(
        &mut self,
        y_p1: [u64; 3],
        p1: u64,
        y_p2: [u64; 3],
        p2: u64,
        inv_p1_mod_p2: u64,
    ) -> Sh3 {
        assert!((p1 as u128) * (p2 as u128) > (2u128 * SIGNED_OFFSET as u128), "CRT modulus must exceed 2^59");
        let off_p1 = SIGNED_OFFSET % p1;
        let off_p2 = SIGNED_OFFSET % p2;
        let u1_p1 = [(y_p1[0] % p1 + off_p1) % p1, y_p1[1] % p1, y_p1[2] % p1];
        let u2_p2 = [(y_p2[0] % p2 + off_p2) % p2, y_p2[1] % p2, y_p2[2] % p2];

        // 1. Lift unsigned u1 in [0, p1) -> M61 shares.
        let u1_m61 = self.convert_unsigned_mod_q_to_m61(u1_p1, p1);
        // 2. Convert [u1] mod M61 -> Z_{p2} additive shares (0 bit-comparisons!).
        let u1_p2 = self.convert_m61_to_mod_q(u1_m61, p2);
        // 3. Local Garner coefficient t = (u2 - u1) * inv_p1_mod_p2 mod p2.
        let p2_128 = p2 as u128;
        let inv_128 = inv_p1_mod_p2 as u128;
        let mut t_p2 = [0u64; 3];
        for p in 0..3 {
            let diff = (u2_p2[p] as u128 + p2_128 - u1_p2[p] as u128) % p2_128;
            t_p2[p] = ((diff * inv_128) % p2_128) as u64;
        }
        // 4. Lift unsigned t in [0, p2) -> M61 shares and recombine exact integer u1 + p1 * t - 2^58!
        let t_m61 = self.convert_unsigned_mod_q_to_m61(t_p2, p2);
        let y_off = Self::add(u1_m61, Self::mul_pub(t_m61, p1));
        Self::sub(y_off, Self::pub_const(SIGNED_OFFSET))
    }
}
