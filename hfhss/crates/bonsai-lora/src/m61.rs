// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Mersenne-61 (`p = 2^61 - 1`) 3-party additive secret sharing, fixed-point precision contract
//! (`F = 18, S = 12, F_master = 30`), shared-mask matrix Beaver triples with isolated offline dealer,
//! genuine masked exact-carry truncation with 61-bit overflow auditing, 61-bit secret-shared bit
//! decomposition, oblivious range-reduced Newton-Raphson `InvSqrt`/`Recip`, oblivious 64-segment cubic
//! splines, and exact unbiased rejection-sampled `M61 <-> Z_q` / 2-prime CRT conversions.
//!
//! ## Packed Binary Carry Layer
//! Every carry/comparison circuit runs on XOR-shared packed words ([`BitVecSh3`]: all 61 bits of an element in
//! one `u64` per party) with binary Beaver triples (64 bit-ANDs per word) and a parallel-prefix Kogge-Stone
//! network: `ceil(log2(62)) = 6` AND rounds for the full 61-bit sum, followed by one daBit B2A round. Every
//! protocol has a `*_slice` form whose round cost is paid ONCE per batch, so a whole tensor (`D = 5120`,
//! `V = 248,320`) truncates in `9` rounds instead of one sequential ripple-carry chain per element.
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
pub use share_fountain::{
    m61_add, m61_add as add61, m61_dot, m61_from_i128, m61_from_i128 as to_m61, m61_from_i64, m61_inv, m61_mul,
    m61_mul as mul61, m61_neg, m61_reduce128, m61_sub, m61_sub as sub61, m61_to_signed, m61_to_signed as from_m61, M61,
};
use std::fmt;
use std::ops::{Shl, Shr};
use zeroize::Zeroize;

/// Half-modulus threshold for centered signed representation in `[-2^60 + 1, 2^60 - 1]`.
pub const M61_HALF: u64 = M61 / 2;
/// Public signed-to-unsigned offset `2^58` ensuring `x + SIGNED_OFFSET in [0, 2^59)` for all `x in [-2^58, 2^58)`.
pub const SIGNED_OFFSET: u64 = 1u64 << 58;
/// Low 61-lane mask of a packed word.
const MASK61: u64 = (1u64 << 61) - 1;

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

/// First refill size; each later refill doubles up to [`CSPRNG_BUF_MAX`] so short-lived streams stay cheap while
/// the offline dealers long streams feed BLAKE3s multi-block SIMD XOF (~2x faster than 4 KiB refills).
const CSPRNG_BUF_MIN: usize = 4096;
const CSPRNG_BUF_MAX: usize = 1 << 16;

/// Cryptographic BLAKE3-256 keyed-XOF CSPRNG with a geometrically growing (4 KiB -> 64 KiB) SIMD buffer, unbiased
/// rejection sampling, domain-separated substream derivation, and automatic secret zeroization on drop. The output
/// is the contiguous XOF stream, independent of the buffer schedule.
///
/// Supports deterministic seeding ([`DetRng::new`]) for reproducible tests as well as 256-bit keyed
/// ([`DetRng::from_key`]) and OS-entropy ([`DetRng::from_os_entropy`]) instantiation for live custody.
#[derive(Clone)]
pub struct DetRng {
    seed_key: [u8; 32],
    stream_pos: u64,
    buf: Vec<u8>,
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
        self.buf_idx = 0;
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
            buf: Vec::new(),
            buf_idx: 0,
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
        let len = (self.buf.len() * 2).clamp(CSPRNG_BUF_MIN, CSPRNG_BUF_MAX);
        self.buf.resize(len, 0);
        let mut reader = blake3::Hasher::new_keyed(&self.seed_key).finalize_xof();
        reader.set_position(self.stream_pos);
        reader.fill(&mut self.buf);
        self.stream_pos = self.stream_pos.checked_add(len as u64).expect("CSPRNG stream_pos overflow");
        self.buf_idx = 0;
    }

    #[inline(always)]
    pub fn next_u64(&mut self) -> u64 {
        if self.buf_idx + 8 > self.buf.len() {
            self.refill();
        }
        let idx = self.buf_idx;
        self.buf_idx = idx + 8;
        let word: [u8; 8] = self.buf[idx..idx + 8].try_into().expect("8-byte CSPRNG word");
        u64::from_le_bytes(word)
    }

    /// Fill `out` with cryptographic pseudorandom bytes.
    pub fn fill_bytes(&mut self, mut out: &mut [u8]) {
        while !out.is_empty() {
            if self.buf_idx >= self.buf.len() {
                self.refill();
            }
            let avail = self.buf.len() - self.buf_idx;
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

/// Quantize a real scalar to canonical `M61` at scale `2^frac`.
#[inline]
pub fn quant_m61(v: f64, frac: u32) -> u64 {
    to_m61((v * (1u64 << frac) as f64).round() as i128)
}

/// 3-party additive secret share over `F_{M61}` (`sum_p s[p] mod M61 == secret`).
/// Each party stores a single 8-byte `u64`, whether at activation scale `F = 18` or master scale `F_master = 30`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Sh3(pub [u64; 3]);

/// 3-party XOR share of a packed 64-lane bit vector (`s[0] ^ s[1] ^ s[2] == word`). One `u64` per party carries
/// up to 64 secret bits, so XOR, shifts, and public masks act on every lane in a single instruction and one
/// binary Beaver triple ANDs 64 lanes at once.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct BitVecSh3(pub [u64; 3]);

impl BitVecSh3 {
    /// Share of a public word (`[w, 0, 0]`).
    #[inline(always)]
    pub fn pub_word(w: u64) -> Self {
        Self([w, 0, 0])
    }

    #[inline(always)]
    pub fn xor(self, o: Self) -> Self {
        Self([self.0[0] ^ o.0[0], self.0[1] ^ o.0[1], self.0[2] ^ o.0[2]])
    }

    /// XOR with a public word (applied by party 0 only).
    #[inline(always)]
    pub fn xor_pub(self, w: u64) -> Self {
        Self([self.0[0] ^ w, self.0[1], self.0[2]])
    }

    /// AND with a public mask (applied by every party).
    #[inline(always)]
    pub fn and_pub(self, m: u64) -> Self {
        Self([self.0[0] & m, self.0[1] & m, self.0[2] & m])
    }

    /// Copy lane `k` into every lane of `mask` (GF(2)-linear, local).
    #[inline(always)]
    pub fn broadcast(self, k: u32, mask: u64) -> Self {
        Self(self.0.map(|s| ((s >> k) & 1).wrapping_neg() & mask))
    }
}

/// Lane shift toward higher lanes (local, per share).
impl Shl<u32> for BitVecSh3 {
    type Output = Self;
    #[inline(always)]
    fn shl(self, k: u32) -> Self {
        Self(self.0.map(|s| s << k))
    }
}

/// Lane shift toward lower lanes (local, per share).
impl Shr<u32> for BitVecSh3 {
    type Output = Self;
    #[inline(always)]
    fn shr(self, k: u32) -> Self {
        Self(self.0.map(|s| s >> k))
    }
}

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

    /// XOR-share a packed word `v` (`s0, s1` uniform, `s2 = v ^ s0 ^ s1`).
    #[inline(always)]
    fn deal_bits(&mut self, v: u64) -> BitVecSh3 {
        let s0 = self.rng.next_u64();
        let s1 = self.rng.next_u64();
        BitVecSh3([s0, s1, v ^ s0 ^ s1])
    }

    /// Packed binary Beaver triple `(a, b, a & b)` over 64 lanes.
    #[inline(always)]
    fn deal_and_triple(&mut self) -> (BitVecSh3, BitVecSh3, BitVecSh3) {
        let a = self.rng.next_u64();
        let b = self.rng.next_u64();
        (self.deal_bits(a), self.deal_bits(b), self.deal_bits(a & b))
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
/// - `rounds`: sequential online communication rounds; a batched `*_slice` call over a whole tensor costs the
///   same rounds as one element (one per Beaver batch, masked opening, packed Kogge-Stone level, or B2A);
/// - `bin_and_words`: packed 64-lane binary Beaver ANDs; `b2a_bits`: daBit binary-to-arithmetic lane conversions;
/// - `beaver_mults`, `truncations`, `bit_decomp_calls`, `comm_bytes_per_party`: exact per-operation totals.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct MpcStats {
    pub beaver_mults: u64,
    pub truncations: u64,
    pub bit_decomp_calls: u64,
    pub nonlin_evals: u64,
    pub inv_sqrt_calls: u64,
    pub comm_bytes_per_party: u64,
    pub rounds: u64,
    pub mask_matrix_rounds: u64,
    pub mask_openings_elems: u64,
    pub matmul_masked_calls: u64,
    #[serde(default)]
    pub bin_and_words: u64,
    #[serde(default)]
    pub b2a_bits: u64,
}

impl MpcStats {
    pub fn delta_since(&self, earlier: &Self) -> Self {
        Self {
            beaver_mults: self.beaver_mults.saturating_sub(earlier.beaver_mults),
            truncations: self.truncations.saturating_sub(earlier.truncations),
            bit_decomp_calls: self.bit_decomp_calls.saturating_sub(earlier.bit_decomp_calls),
            nonlin_evals: self.nonlin_evals.saturating_sub(earlier.nonlin_evals),
            inv_sqrt_calls: self.inv_sqrt_calls.saturating_sub(earlier.inv_sqrt_calls),
            comm_bytes_per_party: self.comm_bytes_per_party.saturating_sub(earlier.comm_bytes_per_party),
            rounds: self.rounds.saturating_sub(earlier.rounds),
            mask_matrix_rounds: self.mask_matrix_rounds.saturating_sub(earlier.mask_matrix_rounds),
            mask_openings_elems: self.mask_openings_elems.saturating_sub(earlier.mask_openings_elems),
            matmul_masked_calls: self.matmul_masked_calls.saturating_sub(earlier.matmul_masked_calls),
            bin_and_words: self.bin_and_words.saturating_sub(earlier.bin_and_words),
            b2a_bits: self.b2a_bits.saturating_sub(earlier.b2a_bits),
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

    // -----------------------------------------------------------------------------------------------------
    // Arithmetic Beaver products (scalar and batched)
    // -----------------------------------------------------------------------------------------------------

    /// One Beaver product; round/byte accounting is done once per batch by the caller.
    #[inline(always)]
    fn beaver(&mut self, x: Sh3, y: Sh3) -> Sh3 {
        let (a, b, c) = self.offline.deal_beaver_triple();
        let d = self.open_masked_uniform(Self::sub(x, a));
        let e = self.open_masked_uniform(Self::sub(y, b));
        let mut z = Self::add(Self::add(c, Self::mul_pub(b, d)), Self::mul_pub(a, e));
        z.0[0] = add61(z.0[0], mul61(d, e));
        z
    }

    /// Exact Beaver product of two `M61` shares (raw field product without truncation).
    /// Opens ONLY uniformly masked `d = x - a` and `e = y - b` using offline triples from `OfflineDealer`.
    #[inline]
    pub fn mul_raw(&mut self, x: Sh3, y: Sh3) -> Sh3 {
        let z = self.beaver(x, y);
        self.stats.beaver_mults += 1;
        self.stats.rounds += 1;
        self.stats.comm_bytes_per_party += 16;
        z
    }

    /// Batched elementwise Beaver product `z[i] = x[i] * y[i]`: ONE round for the whole batch, `16 B` per element.
    pub fn mul_raw_slice(&mut self, x: &[Sh3], y: &[Sh3]) -> Vec<Sh3> {
        assert_eq!(x.len(), y.len(), "mul_raw_slice length mismatch");
        if x.is_empty() {
            return Vec::new();
        }
        let out: Vec<Sh3> = x.iter().zip(y).map(|(&a, &b)| self.beaver(a, b)).collect();
        let n = x.len() as u64;
        self.stats.beaver_mults += n;
        self.stats.rounds += 1;
        self.stats.comm_bytes_per_party += 16 * n;
        out
    }

    // -----------------------------------------------------------------------------------------------------
    // Packed binary layer: XOR-shared 64-lane words, batched binary Beaver AND, Kogge-Stone, daBit B2A
    // -----------------------------------------------------------------------------------------------------

    /// Reconstruct a word whose every lane is masked by a fresh uniform offline word.
    #[inline(always)]
    fn open_masked_bits(w: BitVecSh3) -> u64 {
        w.0[0] ^ w.0[1] ^ w.0[2]
    }

    /// Binary Beaver AND of packed words (64 bit-ANDs per word) without round accounting, so that independent
    /// AND batches can share one round. Opens two uniformly masked words (`16 B`) per pair.
    fn and_words_inner(&mut self, x: &[BitVecSh3], y: &[BitVecSh3]) -> Vec<BitVecSh3> {
        debug_assert_eq!(x.len(), y.len());
        let mut out = Vec::with_capacity(x.len());
        for (&xv, &yv) in x.iter().zip(y) {
            let (a, b, c) = self.offline.deal_and_triple();
            let d = Self::open_masked_bits(xv.xor(a));
            let e = Self::open_masked_bits(yv.xor(b));
            let mut z = c.xor(b.and_pub(d)).xor(a.and_pub(e));
            z.0[0] ^= d & e;
            out.push(z);
        }
        let n = x.len() as u64;
        self.stats.bin_and_words += n;
        self.stats.comm_bytes_per_party += 16 * n;
        out
    }

    /// Batched packed binary AND `z[i] = x[i] & y[i]`: ONE round for the whole batch.
    pub fn and_words(&mut self, x: &[BitVecSh3], y: &[BitVecSh3]) -> Vec<BitVecSh3> {
        assert_eq!(x.len(), y.len(), "and_words length mismatch");
        if x.is_empty() {
            return Vec::new();
        }
        let z = self.and_words_inner(x, y);
        self.stats.rounds += 1;
        z
    }

    /// Parallel-prefix Kogge-Stone carry network over packed generate/propagate words of `width` lanes.
    /// On return `g[i]` lane `k` is the group generate of lanes `0..=k`. Costs `ceil(log2(width))` batched
    /// AND rounds for the WHOLE batch (2 words per element per level, 1 on the last level).
    fn kogge_stone(&mut self, g: &mut [BitVecSh3], p: &mut [BitVecSh3], width: u32) {
        let n = g.len();
        if n == 0 {
            return;
        }
        let mut d = 1u32;
        while d < width {
            let last = 2 * d >= width;
            let cap = if last { n } else { 2 * n };
            let mut xs = Vec::with_capacity(cap);
            let mut ys = Vec::with_capacity(cap);
            xs.extend_from_slice(p);
            ys.extend(g.iter().map(|v| v.shl(d)));
            if !last {
                xs.extend_from_slice(p);
                ys.extend(p.iter().map(|v| v.shl(d)));
            }
            let z = self.and_words(&xs, &ys);
            // G and P & (G << d) are lane-disjoint (a span cannot both propagate and generate), so OR == XOR.
            for i in 0..n {
                g[i] = g[i].xor(z[i]);
                if !last {
                    p[i] = z[n + i];
                }
            }
            d <<= 1;
        }
    }

    /// daBit B2A of the lanes selected by `lane_mask` (no round accounting). Each party broadcasts only its
    /// masked selected lanes (`ceil(popcount / 8)` bytes per word). Appends `[word][lane ascending]` to `out`.
    fn b2a_inner(&mut self, words: &[BitVecSh3], lane_mask: u64, out: &mut Vec<Sh3>) {
        let one = Self::pub_const(1);
        for &w in words {
            let rho = self.offline.rng.next_u64() & lane_mask;
            let rho_bin = self.offline.deal_bits(rho);
            let v = Self::open_masked_bits(w.xor(rho_bin).and_pub(lane_mask));
            let mut m = lane_mask;
            while m != 0 {
                let k = m.trailing_zeros();
                m &= m - 1;
                let rk = self.offline.deal_u64((rho >> k) & 1);
                out.push(if (v >> k) & 1 == 0 { rk } else { Self::sub(one, rk) });
            }
        }
        let lanes = lane_mask.count_ones() as u64;
        self.stats.b2a_bits += lanes * words.len() as u64;
        self.stats.comm_bytes_per_party += lanes.div_ceil(8) * words.len() as u64;
    }

    /// ONE round converting several groups of packed words (each with its own lane mask) to `M61` shares.
    fn b2a_round(&mut self, groups: &[(&[BitVecSh3], u64)]) -> Vec<Vec<Sh3>> {
        let mut outs = Vec::with_capacity(groups.len());
        for &(words, mask) in groups {
            let mut o = Vec::with_capacity(words.len() * mask.count_ones() as usize);
            self.b2a_inner(words, mask, &mut o);
            outs.push(o);
        }
        if groups.iter().any(|(w, m)| !w.is_empty() && *m != 0) {
            self.stats.rounds += 1;
        }
        outs
    }

    /// Fold oblivious overflow indicator shares into the secret-shared audit counter.
    fn absorb_overflow(&mut self, ovf: &[Sh3]) {
        for &o in ovf {
            self.overflow_count_sh = Self::add(self.overflow_count_sh, o);
        }
    }

    /// Inputs of the overflow-audit AND `s_59 & s_60` (lane 59), to be merged into the caller's next AND round.
    fn audit_and_inputs(s: &[BitVecSh3], xs: &mut Vec<BitVecSh3>, ys: &mut Vec<BitVecSh3>) {
        xs.extend_from_slice(s);
        ys.extend(s.iter().map(|v| v.shr(1)));
    }

    /// Lane-0 overflow words `s_59 | s_60 = s_59 ^ s_60 ^ (s_59 & s_60)`.
    fn audit_or_words(s: &[BitVecSh3], s59_and_s60: &[BitVecSh3]) -> Vec<BitVecSh3> {
        s.iter()
            .zip(s59_and_s60)
            .map(|(&w, &a)| w.shr(59).xor(w.shr(60)).xor(a.shr(59)).and_pub(1))
            .collect()
    }

    /// Batched masked 61-bit addition core shared by truncation, bit decomposition, and comparisons.
    ///
    /// For each `(x, public_offset, hi_shift)` opens ONLY the uniformly masked `c = (x + public_offset + r) mod M61`
    /// (1 round, `8 B` per element), then evaluates the packed Kogge-Stone carry network of
    /// `x_off = (c + ~r + (1 - w)) mod 2^61` with the exact Mersenne wrap bit `w = r_60 * (1 - c_60)` folded in as
    /// the carry-in (`6` batched AND rounds for the whole batch). Exact for every `x_off < 2^60`; for overflowed
    /// `x_off` the result still has `s_59 | s_60 == 1`, so the overflow audit stays complete.
    fn packed_masked_sum(&mut self, items: &[(Sh3, u64, u32)]) -> Vec<PackedSum> {
        let n = items.len();
        if n == 0 {
            return Vec::new();
        }
        let mut cs = Vec::with_capacity(n);
        let mut r_his = Vec::with_capacity(n);
        let mut g = Vec::with_capacity(n);
        let mut p = Vec::with_capacity(n);
        let mut props = Vec::with_capacity(n);
        for &(x, public_offset, hi_shift) in items {
            let r = self.offline.rng.m61();
            let r_sh = self.offline.deal_u64(r);
            let r_bin = self.offline.deal_bits(r);
            r_his.push(if hi_shift > 0 { self.offline.deal_u64(r >> hi_shift) } else { Sh3::default() });
            let c = self.open_masked_uniform(Self::add(Self::add_pub(x, public_offset), r_sh));
            let nr = r_bin.xor_pub(MASK61);
            let cin = if (c >> 60) & 1 == 1 { BitVecSh3::pub_word(1) } else { nr.shr(60).and_pub(1) };
            let prop = nr.xor_pub(c);
            g.push(nr.and_pub(c).shl(1).xor(cin));
            p.push(prop.shl(1));
            props.push(prop);
            cs.push(c);
        }
        self.stats.rounds += 1;
        self.stats.comm_bytes_per_party += 8 * n as u64;

        self.kogge_stone(&mut g, &mut p, 62);
        (0..n)
            .map(|i| PackedSum { c: cs[i], s: props[i].xor(g[i].and_pub(MASK61)), carry: g[i], r_hi: r_his[i] })
            .collect()
    }

    /// Batched signed decomposition: packed words holding bits `0..=60` of `x + 2^58` (lane 58 is `[x >= 0]`).
    fn signed_bits_packed(&mut self, xs: &[Sh3]) -> Vec<BitVecSh3> {
        let items: Vec<(Sh3, u64, u32)> = xs.iter().map(|&x| (x, SIGNED_OFFSET, 0)).collect();
        self.stats.bit_decomp_calls += xs.len() as u64;
        self.packed_masked_sum(&items).into_iter().map(|s| s.s).collect()
    }

    // -----------------------------------------------------------------------------------------------------
    // Exact masked truncation (batched packed Kogge-Stone) and 1-round probabilistic truncation
    // -----------------------------------------------------------------------------------------------------

    /// Masked exact-carry truncation `floor((x + 2^(shift - 1)) / 2^shift)` on `M61` shares with
    /// **oblivious 61-bit range/overflow auditing** (`bits[59] | bits[60]` added into `overflow_count_sh`).
    pub fn trunc(&mut self, x: Sh3, shift: u32) -> Sh3 {
        self.trunc_slice(&[x], shift)[0]
    }

    /// Batched exact truncation of a whole tensor by one public `shift` (see [`Self::trunc_mixed_slice`]).
    pub fn trunc_slice(&mut self, xs: &[Sh3], shift: u32) -> Vec<Sh3> {
        let shifts = vec![shift; xs.len()];
        self.trunc_mixed_slice(xs, &shifts)
    }

    /// Batched exact round-half-up truncation `floor((x_i + 2^(s_i - 1)) / 2^(s_i))` with per-element public
    /// shifts `s_i` (`s_i == 0` passes through). The whole batch costs `9` rounds: 1 masked opening, `6` packed
    /// Kogge-Stone AND rounds, 1 audit AND round (`s_59 & s_60`), and 1 daBit B2A round converting the two carries
    /// `C_s` (into bit `s`) and `C_61` (carry-out) plus the overflow bit; `200 B` + `2 B` per element per party.
    ///
    /// With `x_off = x + 2^58 + 2^(s - 1) = c + ~r + (1 - w) - 2^61 * C_61`:
    /// `floor(x_off / 2^s) = (c >> s) + 2^(61 - s) - 1 - (r >> s) + C_s - 2^(61 - s) * C_61`.
    pub fn trunc_mixed_slice(&mut self, xs: &[Sh3], shifts: &[u32]) -> Vec<Sh3> {
        assert_eq!(xs.len(), shifts.len(), "trunc_mixed_slice length mismatch");
        let mut items = Vec::new();
        let mut idx = Vec::new();
        for (i, (&x, &sh)) in xs.iter().zip(shifts).enumerate() {
            if sh == 0 {
                continue;
            }
            assert!(sh <= 56, "trunc shift {sh} exceeds 56");
            items.push((x, add61(SIGNED_OFFSET, 1u64 << (sh - 1)), sh));
            idx.push(i);
        }
        let mut out = xs.to_vec();
        if items.is_empty() {
            return out;
        }
        let sums = self.packed_masked_sum(&items);
        let s_words: Vec<BitVecSh3> = sums.iter().map(|v| v.s).collect();
        let (mut ax, mut ay) = (Vec::with_capacity(sums.len()), Vec::with_capacity(sums.len()));
        Self::audit_and_inputs(&s_words, &mut ax, &mut ay);
        let and = self.and_words(&ax, &ay);
        let ovf_words = Self::audit_or_words(&s_words, &and);
        let carry_words: Vec<BitVecSh3> = sums
            .iter()
            .zip(&items)
            .map(|(v, &(_, _, sh))| v.carry.shr(sh).and_pub(1).xor(v.carry.shr(61).and_pub(1).shl(1)))
            .collect();
        let outs = self.b2a_round(&[(&carry_words, 0b11), (&ovf_words, 1)]);
        self.absorb_overflow(&outs[1]);

        for (j, (v, &(_, _, sh))) in sums.iter().zip(&items).enumerate() {
            let span = 1u64 << (61 - sh);
            let base = sub61(add61(v.c >> sh, span - 1), SIGNED_OFFSET >> sh);
            let mut res = Self::sub(Self::pub_const(base), v.r_hi);
            res = Self::add(res, outs[0][2 * j]);
            res = Self::sub(res, Self::mul_pub(outs[0][2 * j + 1], span));
            out[idx[j]] = res;
        }
        self.stats.truncations += items.len() as u64;
        out
    }

    /// 1-round probabilistic unsigned-shift truncation (`C_sh` identity of `share-fountain::trunc_m61`):
    /// `[x_hat] = (c >> s) - [r >> s] + 2^(61 - s) * (1 - c_60) * [r_60] - 2^(59 - s)`, with
    /// `c = (x + 2^59 + r) mod M61` the ONLY opening (`8 B` per element, ONE round for the whole batch, zero
    /// multiplications). `x_hat - floor(x / 2^s)` lies in `{0, +1}` and is an unbiased stochastic rounding of
    /// `x / 2^s` (`|bias| <= 2^-(s+1)` ULP). Requires `x in [-2^59, 2^59)`; carries no overflow audit and its
    /// output depends on the offline randomness, so recomputed (checkpointed) paths must keep [`Self::trunc_slice`].
    pub fn trunc_1round_slice(&mut self, xs: &[Sh3], shift: u32) -> Vec<Sh3> {
        if shift == 0 || xs.is_empty() {
            return xs.to_vec();
        }
        assert!(shift <= 58, "trunc_1round shift {shift} exceeds 58");
        const OFF: u64 = 1u64 << 59;
        let span = 1u64 << (61 - shift);
        let off_hi = OFF >> shift;
        let mut out = Vec::with_capacity(xs.len());
        for &x in xs {
            let r = self.offline.rng.m61();
            let r_sh = self.offline.deal_u64(r);
            let r_hi = self.offline.deal_u64(r >> shift);
            let r_msb = self.offline.deal_u64(r >> 60);
            let c = self.open_masked_uniform(Self::add(Self::add_pub(x, OFF), r_sh));
            let mut res = Self::sub(Self::pub_const(sub61(c >> shift, off_hi)), r_hi);
            if (c >> 60) & 1 == 0 {
                res = Self::add(res, Self::mul_pub(r_msb, span));
            }
            out.push(res);
        }
        let n = xs.len() as u64;
        self.stats.truncations += n;
        self.stats.rounds += 1;
        self.stats.comm_bytes_per_party += 8 * n;
        out
    }

    /// Fixed-point multiply (raw Beaver product followed by exact masked truncation by `shift`).
    #[inline]
    pub fn fmul(&mut self, x: Sh3, y: Sh3, shift: u32) -> Sh3 {
        self.fmul_slice(&[x], &[y], shift)[0]
    }

    /// Several independent fixed-point products sharing ONE Beaver round and ONE truncation pass.
    pub fn fmul_many(&mut self, pairs: &[(&[Sh3], &[Sh3])], shift: u32) -> Vec<Vec<Sh3>> {
        let (mut xs, mut ys) = (Vec::new(), Vec::new());
        for &(a, b) in pairs {
            assert_eq!(a.len(), b.len(), "fmul_many length mismatch");
            xs.extend_from_slice(a);
            ys.extend_from_slice(b);
        }
        let mut all = self.fmul_slice(&xs, &ys, shift);
        let mut outs = Vec::with_capacity(pairs.len());
        for &(a, _) in pairs.iter().rev() {
            outs.push(all.split_off(all.len() - a.len()));
        }
        outs.reverse();
        outs
    }

    /// Batched fixed-point multiply: 1 Beaver round + 9 truncation rounds for the whole batch.
    pub fn fmul_slice(&mut self, x: &[Sh3], y: &[Sh3], shift: u32) -> Vec<Sh3> {
        let prod = self.mul_raw_slice(x, y);
        self.trunc_slice(&prod, shift)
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
    /// party's shares, followed by ONE batched masked truncation of all `m * n` outputs.
    pub fn matmul_masked(&mut self, a: &MaskedMatrix, b: &MaskedMatrix, shift: u32) -> Vec<Sh3> {
        assert_eq!(a.cols, b.rows, "matmul_masked dimension mismatch: {} != {}", a.cols, b.rows);
        let (m, k, n) = (a.rows, a.cols, b.cols);
        let c_shares = self.offline.deal_matrix_pad_product(a, b);
        let mut acc_all = Vec::with_capacity(m * n);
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
                acc_all.push(acc);
            }
        }
        let out = self.trunc_slice(&acc_all, shift);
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
    // Secret-Shared Bit-Decomposition & Oblivious Comparisons (packed, batched, ZERO open_raw)
    // -----------------------------------------------------------------------------------------------------

    /// Exact secret-shared binary decomposition of `x' = (x + public_offset) mod M61`, returning `n_bits`
    /// LSB-first secret-shared bits `[b_0, ..., b_{n_bits - 1}]` in `{0, 1}`.
    pub fn bit_decompose_m61(&mut self, x: Sh3, public_offset: u64, n_bits: usize) -> Vec<Sh3> {
        self.bit_decompose_slice(&[x], public_offset, n_bits)
    }

    /// Batched exact decomposition (row-major `[element][bit]`): 1 masked opening, `6` packed Kogge-Stone AND
    /// rounds, (signed offset only) 1 audit AND round, and 1 daBit B2A round for the whole batch.
    pub fn bit_decompose_slice(&mut self, xs: &[Sh3], public_offset: u64, n_bits: usize) -> Vec<Sh3> {
        assert!((1..=61).contains(&n_bits));
        if xs.is_empty() {
            return Vec::new();
        }
        let items: Vec<(Sh3, u64, u32)> = xs.iter().map(|&x| (x, public_offset, 0)).collect();
        let s: Vec<BitVecSh3> = self.packed_masked_sum(&items).into_iter().map(|v| v.s).collect();
        self.stats.bit_decomp_calls += xs.len() as u64;
        let lane_mask = low_mask(n_bits as u32);
        if public_offset == SIGNED_OFFSET {
            let (mut ax, mut ay) = (Vec::with_capacity(s.len()), Vec::with_capacity(s.len()));
            Self::audit_and_inputs(&s, &mut ax, &mut ay);
            let and = self.and_words(&ax, &ay);
            let ovf = Self::audit_or_words(&s, &and);
            let mut outs = self.b2a_round(&[(&s, lane_mask), (&ovf, 1)]);
            self.absorb_overflow(&outs[1]);
            outs.swap_remove(0)
        } else {
            self.b2a_round(&[(&s, lane_mask)]).swap_remove(0)
        }
    }

    /// Secret-shared comparison `[a < b]` in `{0, 1}` for signed `|a - b| < 2^58`. Zero `open_raw`.
    pub fn lt_m61(&mut self, a: Sh3, b: Sh3) -> Sh3 {
        self.lt_m61_slice(&[a], &[b])[0]
    }

    /// Batched comparison `[a_i < b_i]`: `9` rounds for the whole batch.
    pub fn lt_m61_slice(&mut self, a: &[Sh3], b: &[Sh3]) -> Vec<Sh3> {
        assert_eq!(a.len(), b.len(), "lt_m61_slice length mismatch");
        if a.is_empty() {
            return Vec::new();
        }
        let diffs: Vec<Sh3> = a.iter().zip(b).map(|(&x, &y)| Self::sub(x, y)).collect();
        let s = self.signed_bits_packed(&diffs);
        let (mut ax, mut ay) = (Vec::with_capacity(s.len()), Vec::with_capacity(s.len()));
        Self::audit_and_inputs(&s, &mut ax, &mut ay);
        let and = self.and_words(&ax, &ay);
        let ovf = Self::audit_or_words(&s, &and);
        // diff + 2^58 < 2^58 iff diff < 0 iff bit 58 == 0.
        let lt: Vec<BitVecSh3> = s.iter().map(|w| w.shr(58).and_pub(1).xor_pub(1)).collect();
        let mut outs = self.b2a_round(&[(&lt, 1), (&ovf, 1)]);
        self.absorb_overflow(&outs[1]);
        outs.swap_remove(0)
    }

    /// Secret-shared maximum `max(a, b) = b + (1 - [a < b]) * (a - b)`. Zero `open_raw`.
    pub fn max_m61(&mut self, a: Sh3, b: Sh3) -> Sh3 {
        self.max_m61_slice(&[a], &[b])[0]
    }

    /// Batched maximum: `10` rounds for the whole batch.
    pub fn max_m61_slice(&mut self, a: &[Sh3], b: &[Sh3]) -> Vec<Sh3> {
        let lt = self.lt_m61_slice(a, b);
        let ge: Vec<Sh3> = lt.iter().map(|&v| Self::sub(Self::pub_const(1), v)).collect();
        let diff: Vec<Sh3> = a.iter().zip(b).map(|(&x, &y)| Self::sub(x, y)).collect();
        let prod = self.mul_raw_slice(&ge, &diff);
        b.iter().zip(&prod).map(|(&y, &p)| Self::add(y, p)).collect()
    }

    /// Oblivious row-wise maxima of a ragged row-major tensor (`row_lens[i] >= 1`) via balanced tournaments run
    /// across ALL rows at once: `ceil(log2(max_len))` batched max levels (10 rounds each) for the whole tensor.
    pub fn max_rows_m61(&mut self, vals: &[Sh3], row_lens: &[usize]) -> Vec<Sh3> {
        assert_eq!(vals.len(), row_lens.iter().sum::<usize>(), "max_rows_m61 ragged length mismatch");
        assert!(row_lens.iter().all(|&l| l >= 1), "max_rows_m61 empty row");
        let mut rows: Vec<Vec<Sh3>> = Vec::with_capacity(row_lens.len());
        let mut off = 0;
        for &len in row_lens {
            rows.push(vals[off..off + len].to_vec());
            off += len;
        }
        while rows.iter().any(|r| r.len() > 1) {
            let (mut a, mut b) = (Vec::new(), Vec::new());
            for r in &rows {
                for i in 0..r.len() / 2 {
                    a.push(r[2 * i]);
                    b.push(r[2 * i + 1]);
                }
            }
            let m = self.max_m61_slice(&a, &b);
            let mut it = m.into_iter();
            for r in &mut rows {
                let mut next: Vec<Sh3> = it.by_ref().take(r.len() / 2).collect();
                if r.len() % 2 == 1 {
                    next.push(r[r.len() - 1]);
                }
                *r = next;
            }
        }
        rows.into_iter().map(|r| r[0]).collect()
    }

    /// Batched one-hot MSB indicator and clamped bits for positive `x` (obliviously clamping `x <= 0` to `1`).
    ///
    /// Returns row-major `[element][lane]` vectors of [`POS_LANES`] = 58 lanes each (lane 58 of `x + 2^58`'s
    /// positive part is identically zero). Binary pipeline: signed decomposition (7 rounds), one merged AND
    /// round (audit `s_59 & s_60` plus `bits & [x >= 0]`), a 6-level packed suffix-OR, and 1 B2A round.
    fn positive_bits_and_msb_onehot_slice(&mut self, xs: &[Sh3]) -> (Vec<Sh3>, Vec<Sh3>) {
        let n = xs.len();
        let s = self.signed_bits_packed(xs);
        let mask = low_mask(POS_LANES as u32);
        let (mut ax, mut ay) = (Vec::with_capacity(2 * n), Vec::with_capacity(2 * n));
        Self::audit_and_inputs(&s, &mut ax, &mut ay);
        ax.extend_from_slice(&s);
        ay.extend(s.iter().map(|w| w.broadcast(58, mask)));
        let z = self.and_words(&ax, &ay);
        let ovf = Self::audit_or_words(&s, &z[..n]);
        let pos: Vec<BitVecSh3> = z[n..].iter().map(|w| w.and_pub(mask)).collect();

        // Suffix OR: por lane k = OR of pos lanes k..57.
        let mut por = pos.clone();
        let mut d = 1u32;
        while d < POS_LANES as u32 {
            let shifted: Vec<BitVecSh3> = por.iter().map(|w| w.shr(d)).collect();
            let and = self.and_words(&por, &shifted);
            for i in 0..n {
                por[i] = por[i].xor(shifted[i]).xor(and[i]);
            }
            d <<= 1;
        }
        let mut bits_w = Vec::with_capacity(n);
        let mut msb_w = Vec::with_capacity(n);
        for i in 0..n {
            let is_zero = por[i].and_pub(1).xor_pub(1);
            bits_w.push(pos[i].xor(is_zero));
            msb_w.push(por[i].xor(por[i].shr(1)).and_pub(mask).xor(is_zero));
        }
        let mut outs = self.b2a_round(&[(&bits_w, mask), (&msb_w, mask), (&ovf, 1)]);
        self.absorb_overflow(&outs[2]);
        let msb = outs.swap_remove(1);
        let bits = outs.swap_remove(0);
        (bits, msb)
    }

    /// Exact window `sum_{j = j_lo}^{min(i, 59 + rsh)} bits[j] * 2^(j - rsh)` from a prefix of `bits[j] * 2^j`,
    /// multiplied by `2^-rsh` in `F_{M61}` (exact: the integer window is a multiple of `2^rsh` when `rsh > 0`).
    #[inline]
    fn window_from_prefix(prefix: &[Sh3], i: usize, rsh: i32) -> Sh3 {
        let j_lo = rsh.max(0) as usize;
        let j_hi = (i as i32).min(59 + rsh);
        if j_hi < j_lo as i32 {
            return Self::pub_const(0);
        }
        let hi = prefix[j_hi as usize + 1];
        let lo = prefix[j_lo];
        Self::mul_pub(Self::sub(hi, lo), pow2_m61(-rsh))
    }

    /// Prefix sums `P[t] = sum_{j < t} bits[j] * 2^j` (`P.len() == bits.len() + 1`).
    fn weighted_prefix(bits: &[Sh3]) -> Vec<Sh3> {
        let mut prefix = Vec::with_capacity(bits.len() + 1);
        let mut acc = Self::pub_const(0);
        prefix.push(acc);
        for (j, &b) in bits.iter().enumerate() {
            acc = Self::add(acc, Self::mul_pub(b, 1u64 << j));
            prefix.push(acc);
        }
        prefix
    }

    // -----------------------------------------------------------------------------------------------------
    // Oblivious Range-Reduced Newton-Raphson InvSqrt & Recip, ln, Cubic Splines (batched, ZERO open_raw!)
    // -----------------------------------------------------------------------------------------------------

    /// Pure `M61` oblivious bit-length range-reduced Newton-Raphson `1 / sqrt(x)` for positive fixed-point
    /// `x` at `2^frac`. Zero `open_raw`, zero multiplicative blinding.
    pub fn inv_sqrt_m61(&mut self, x: Sh3, frac: u32) -> Sh3 {
        self.inv_sqrt_m61_scaled(x, frac, frac)
    }

    /// Scalar form of [`Self::inv_sqrt_m61_scaled_slice`].
    pub fn inv_sqrt_m61_scaled(&mut self, x: Sh3, in_frac: u32, out_frac: u32) -> Sh3 {
        self.inv_sqrt_m61_scaled_slice(&[x], in_frac, out_frac)[0]
    }

    /// Batched generalized oblivious range-reduced Newton-Raphson `1 / sqrt(x)` where input `x` is at scale
    /// `2^in_frac` (e.g., `2 * frac = 36` for un-truncated sum-of-squares) and output is at `2^out_frac`.
    /// Keeps both `x` AND its bit-length `k` secret-shared via one-hot MSB extraction.
    pub fn inv_sqrt_m61_scaled_slice(&mut self, xs: &[Sh3], in_frac: u32, out_frac: u32) -> Vec<Sh3> {
        let n = xs.len();
        if n == 0 {
            return Vec::new();
        }
        self.stats.nonlin_evals += n as u64;
        self.stats.inv_sqrt_calls += n as u64;

        let (bits, msb) = self.positive_bits_and_msb_onehot_slice(xs);
        let k_max = (58i32 - in_frac as i32 + 2).div_euclid(2).max(0);
        let mut sel_x = Vec::with_capacity(n * POS_LANES);
        let mut sel_y = Vec::with_capacity(n * POS_LANES);
        let mut scale_sum = Vec::with_capacity(n);
        for e in 0..n {
            let row_bits = &bits[e * POS_LANES..(e + 1) * POS_LANES];
            let row_msb = &msb[e * POS_LANES..(e + 1) * POS_LANES];
            let prefix = Self::weighted_prefix(row_bits);
            let mut ss = Self::pub_const(0);
            for i in 0..POS_LANES {
                let k_i = (i as i32 - in_frac as i32 + 2).div_euclid(2);
                let rsh = in_frac as i32 - out_frac as i32 + 2 * k_i;
                sel_x.push(row_msb[i]);
                sel_y.push(Self::window_from_prefix(&prefix, i, rsh));
                let exp_s = (k_max - k_i) as u32;
                assert!(exp_s <= 32, "inv_sqrt_m61_scaled exp_s {exp_s} > 32");
                ss = Self::add(ss, Self::mul_pub(row_msb[i], 1u64 << exp_s));
            }
            scale_sum.push(ss);
        }
        let sel = self.mul_raw_slice(&sel_x, &sel_y);
        let u: Vec<Sh3> = sel.chunks(POS_LANES).map(|c| c.iter().fold(Self::pub_const(0), |a, &v| Self::add(a, v))).collect();

        // Quadratic minimax seed on [0.25, 1.0]: y0 = 2.58 - 2.40*u + 0.82*u^2
        let one_f = (1u64 << out_frac) as f64;
        let c0 = to_m61((2.58 * one_f).round() as i128);
        let c1 = to_m61((-2.40 * one_f).round() as i128);
        let c2 = to_m61((0.82 * one_f).round() as i128);
        let uu = self.mul_raw_slice(&u, &u);
        let mut pre = uu;
        pre.extend(u.iter().map(|&v| Self::mul_pub(v, c1)));
        let tr = self.trunc_slice(&pre, out_frac);
        let (u2, t1) = tr.split_at(n);
        let u2c2: Vec<Sh3> = u2.iter().map(|&v| Self::mul_pub(v, c2)).collect();
        let t2 = self.trunc_slice(&u2c2, out_frac);
        let mut y: Vec<Sh3> = (0..n).map(|i| Self::add_pub(Self::add(t1[i], t2[i]), c0)).collect();

        // 4 Newton-Raphson steps: y <- y * (3 - u * y^2) / 2
        let three = to_m61(3i128 << out_frac);
        for _ in 0..4 {
            let y2 = self.fmul_slice(&y, &y, out_frac);
            let uy2 = self.fmul_slice(&u, &y2, out_frac);
            let diff: Vec<Sh3> = uy2.iter().map(|&v| Self::sub(Self::pub_const(three), v)).collect();
            let prod = self.mul_raw_slice(&y, &diff);
            y = self.trunc_slice(&prod, out_frac + 1);
        }

        let scaled = self.mul_raw_slice(&y, &scale_sum);
        self.trunc_slice(&scaled, k_max as u32)
    }

    /// Pure `M61` oblivious range-reduced Newton-Raphson reciprocal `1 / x` for positive fixed-point `x` at `2^frac`.
    pub fn recip_m61(&mut self, x: Sh3, frac: u32) -> Sh3 {
        self.recip_m61_scaled(x, frac, frac)
    }

    /// Scalar form of [`Self::recip_m61_scaled_slice`].
    pub fn recip_m61_scaled(&mut self, x: Sh3, in_frac: u32, out_frac: u32) -> Sh3 {
        self.recip_m61_scaled_slice(&[x], in_frac, out_frac)[0]
    }

    /// Batched generalized pure `M61` oblivious range-reduced Newton-Raphson reciprocal `1 / x` where input `x`
    /// is at `2^in_frac` and output is returned at higher precision `2^out_frac` (`out_frac <= 26`, e.g.,
    /// `out_frac = 26` for 27B vocab `V = 248,320` softmax probabilities without quantization collapse).
    pub fn recip_m61_scaled_slice(&mut self, xs: &[Sh3], in_frac: u32, out_frac: u32) -> Vec<Sh3> {
        assert!(in_frac <= 28 && out_frac <= 26, "recip_m61_scaled out of safe bounds: in={in_frac}, out={out_frac}");
        let n = xs.len();
        if n == 0 {
            return Vec::new();
        }
        self.stats.nonlin_evals += n as u64;

        let (bits, msb) = self.positive_bits_and_msb_onehot_slice(xs);
        // Normalized mantissa u in [0.5, 1.0) at 2^out_frac: rsh_u(i) = i + 1 - out_frac.
        let k_max_lo = (30i32 - in_frac as i32).max(0);
        let k_max_hi = (59i32 - in_frac as i32).max(0);
        let mut sel_x = Vec::with_capacity(n * POS_LANES);
        let mut sel_y = Vec::with_capacity(n * POS_LANES);
        let mut scale_lo = Vec::with_capacity(n);
        let mut scale_hi = Vec::with_capacity(n);
        for e in 0..n {
            let row_bits = &bits[e * POS_LANES..(e + 1) * POS_LANES];
            let row_msb = &msb[e * POS_LANES..(e + 1) * POS_LANES];
            let prefix = Self::weighted_prefix(row_bits);
            let (mut lo, mut hi) = (Self::pub_const(0), Self::pub_const(0));
            for i in 0..POS_LANES {
                let rsh_u = i as i32 + 1 - out_frac as i32;
                sel_x.push(row_msb[i]);
                sel_y.push(Self::window_from_prefix(&prefix, i, rsh_u));
                let k_i = i as i32 + 1 - in_frac as i32;
                if i < 30 {
                    let exp_s = (k_max_lo - k_i) as u32;
                    assert!(exp_s <= 29, "recip_m61_scaled lo exp_s {exp_s} > 29");
                    lo = Self::add(lo, Self::mul_pub(row_msb[i], 1u64 << exp_s));
                } else {
                    let exp_s = (k_max_hi - k_i) as u32;
                    assert!(exp_s <= 29, "recip_m61_scaled hi exp_s {exp_s} > 29");
                    hi = Self::add(hi, Self::mul_pub(row_msb[i], 1u64 << exp_s));
                }
            }
            scale_lo.push(lo);
            scale_hi.push(hi);
        }
        let sel = self.mul_raw_slice(&sel_x, &sel_y);
        let u: Vec<Sh3> = sel.chunks(POS_LANES).map(|c| c.iter().fold(Self::pub_const(0), |a, &v| Self::add(a, v))).collect();

        // Linear minimax seed on [0.5, 1.0]: y0 = 2.9142 - 2.0 * u
        let one_f = (1u64 << out_frac) as f64;
        let c0 = to_m61((2.9142 * one_f).round() as i128);
        let c1 = to_m61((-2.0 * one_f).round() as i128);
        let uc1: Vec<Sh3> = u.iter().map(|&v| Self::mul_pub(v, c1)).collect();
        let mut y: Vec<Sh3> = self.trunc_slice(&uc1, out_frac).into_iter().map(|v| Self::add_pub(v, c0)).collect();

        let two = to_m61(2i128 << out_frac);
        for _ in 0..4 {
            let uy = self.fmul_slice(&u, &y, out_frac);
            let diff: Vec<Sh3> = uy.iter().map(|&v| Self::sub(Self::pub_const(two), v)).collect();
            y = self.fmul_slice(&y, &diff, out_frac);
        }

        // Split two-half unscaling keeps every intermediate strictly <= 2^56 << 2^58.
        let mut ys = y.clone();
        ys.extend_from_slice(&y);
        let mut scales = scale_lo;
        scales.extend_from_slice(&scale_hi);
        let prods = self.mul_raw_slice(&ys, &scales);
        let mut shifts = vec![k_max_lo as u32; n];
        shifts.extend(std::iter::repeat_n(k_max_hi as u32, n));
        let res = self.trunc_mixed_slice(&prods, &shifts);
        (0..n).map(|i| Self::add(res[i], res[n + i])).collect()
    }

    /// Pure `M61` oblivious natural logarithm `ln(p)` for positive `p` at scale `2^frac` (secret-shared cross-entropy).
    pub fn ln_m61(&mut self, p: Sh3, frac: u32) -> Sh3 {
        self.ln_m61_slice(&[p], frac)[0]
    }

    /// Batched oblivious natural logarithm.
    pub fn ln_m61_slice(&mut self, ps: &[Sh3], frac: u32) -> Vec<Sh3> {
        let n = ps.len();
        if n == 0 {
            return Vec::new();
        }
        self.stats.nonlin_evals += n as u64;
        let (bits, msb) = self.positive_bits_and_msb_onehot_slice(ps);
        let mut sel_x = Vec::with_capacity(n * POS_LANES);
        let mut sel_y = Vec::with_capacity(n * POS_LANES);
        let mut k_ln2 = Vec::with_capacity(n);
        for e in 0..n {
            let row_bits = &bits[e * POS_LANES..(e + 1) * POS_LANES];
            let row_msb = &msb[e * POS_LANES..(e + 1) * POS_LANES];
            let prefix = Self::weighted_prefix(row_bits);
            let mut kl = Self::pub_const(0);
            for i in 0..POS_LANES {
                let k_i = i as i32 + 1 - frac as i32;
                sel_x.push(row_msb[i]);
                sel_y.push(Self::window_from_prefix(&prefix, i, k_i));
                let term = quant_m61((k_i as f64) * std::f64::consts::LN_2, frac);
                kl = Self::add(kl, Self::mul_pub(row_msb[i], term));
            }
            k_ln2.push(kl);
        }
        let sel = self.mul_raw_slice(&sel_x, &sel_y);
        let u: Vec<Sh3> = sel.chunks(POS_LANES).map(|c| c.iter().fold(Self::pub_const(0), |a, &v| Self::add(a, v))).collect();

        // Center u in [0.5, 1.0) at 0.75: y = (4/3)*(u - 0.75) in [-1/3, +1/3], degree-7 Taylor ln(1 + y).
        let three_qtr = to_m61((0.75 * ((1u64 << frac) as f64)).round() as i128);
        let four_thirds = quant_m61(4.0 / 3.0, frac);
        let ud: Vec<Sh3> =
            u.iter().map(|&v| Self::mul_pub(Self::sub(v, Self::pub_const(three_qtr)), four_thirds)).collect();
        let y = self.trunc_slice(&ud, frac);
        let coeffs = [
            quant_m61(-1.0 / 6.0, frac),
            quant_m61(0.2, frac),
            quant_m61(-0.25, frac),
            quant_m61(1.0 / 3.0, frac),
            quant_m61(-0.5, frac),
            1u64 << frac,
            quant_m61(0.75f64.ln(), frac),
        ];
        let c7 = quant_m61(1.0 / 7.0, frac);
        let yc7: Vec<Sh3> = y.iter().map(|&v| Self::mul_pub(v, c7)).collect();
        let mut acc: Vec<Sh3> = self.trunc_slice(&yc7, frac).into_iter().map(|v| Self::add_pub(v, coeffs[0])).collect();
        for &ck in &coeffs[1..] {
            acc = self.fmul_slice(&y, &acc, frac).into_iter().map(|v| Self::add_pub(v, ck)).collect();
        }
        acc.iter().zip(&k_ln2).map(|(&a, &k)| Self::add(a, k)).collect()
    }

    /// Packed binary 64-entry one-hot `1 << idx` of the 6 index lanes `lo..lo + 6` of each word, in 3 AND rounds
    /// (`3 + 1 + 1` words per element). `pre` (round 1) and `post` (round 2) carry the caller's merged AND pairs;
    /// their results are returned alongside.
    fn onehot64_packed(
        &mut self,
        words: &[BitVecSh3],
        lo: u32,
        pre: (Vec<BitVecSh3>, Vec<BitVecSh3>),
    ) -> (Vec<BitVecSh3>, Vec<BitVecSh3>) {
        let n = words.len();
        let pair = |w: BitVecSh3, k: u32| -> (BitVecSh3, BitVecSh3) {
            // lanes 0..4: (!b0, b0, !b0, b0) & (!b1, !b1, b1, b1) = 2-bit one-hot.
            let x = w.broadcast(lo + k, 0b1010).xor(w.broadcast(lo + k, 0b0101).xor_pub(0b0101));
            let y = w.broadcast(lo + k + 1, 0b1100).xor(w.broadcast(lo + k + 1, 0b0011).xor_pub(0b0011));
            (x, y)
        };
        let (mut ax, mut ay) = pre;
        let pre_len = ax.len();
        for &w in words {
            for k in [0u32, 2, 4] {
                let (x, y) = pair(w, k);
                ax.push(x);
                ay.push(y);
            }
        }
        let z = self.and_words(&ax, &ay);
        let pre_out = z[..pre_len].to_vec();
        let oh = &z[pre_len..];

        // Round 2: 16-lane one-hot of bits 0..4 = replicate(oh0, x4) & expand(oh1, 4 lanes each).
        let (mut bx, mut by) = (Vec::with_capacity(n), Vec::with_capacity(n));
        for e in 0..n {
            let (o0, o1) = (oh[3 * e], oh[3 * e + 1]);
            bx.push(o0.xor(o0.shl(4)).xor(o0.shl(8)).xor(o0.shl(12)));
            let mut ex = BitVecSh3::default();
            for k in 0..4u32 {
                ex = ex.xor(o1.broadcast(k, 0xF << (4 * k)));
            }
            by.push(ex);
        }
        let o16 = self.and_words(&bx, &by);

        // Round 3: 64-lane one-hot = replicate(o16, x4) & expand(oh2, 16 lanes each).
        let (mut cx, mut cy) = (Vec::with_capacity(n), Vec::with_capacity(n));
        for e in 0..n {
            let o = o16[e];
            cx.push(o.xor(o.shl(16)).xor(o.shl(32)).xor(o.shl(48)));
            let o2 = oh[3 * e + 2];
            let mut ex = BitVecSh3::default();
            for k in 0..4u32 {
                ex = ex.xor(o2.broadcast(k, 0xFFFF << (16 * k)));
            }
            cy.push(ex);
        }
        (self.and_words(&cx, &cy), pre_out)
    }

    /// Batched oblivious 64-segment piecewise Hermite cubic spline over `[lo_int, lo_int + 16)` (width `0.25`
    /// per segment). Below the window the output is `0`; above it, `above[i]`. Clamp flags, the 6-bit segment
    /// index, and the local offset `t in [0, 1)` stay secret-shared. Binary stage: signed decomposition
    /// (7 rounds), packed suffix-OR of the high lanes (6 rounds) overlapped with the audit AND and the 3-round
    /// one-hot, 1 clamp AND round, and 1 B2A round; then 3 Horner `fmul`s and 1 selection round.
    fn eval_hermite64_slice(
        &mut self,
        xs: &[Sh3],
        lo_int: i64,
        frac: u32,
        table: &[(u64, u64, u64, u64); 64],
        above: Above<'_>,
    ) -> Vec<Sh3> {
        let n = xs.len();
        if n == 0 {
            return Vec::new();
        }
        self.stats.nonlin_evals += n as u64;
        let one = 1i64 << frac;
        let shift_pub = to_m61((-lo_int * one) as i128);
        let x_sh: Vec<Sh3> = xs.iter().map(|&x| Self::add_pub(x, shift_pub)).collect();
        let s = self.signed_bits_packed(&x_sh);

        let hi_start = frac + 4;
        let idx_lo = frac - 2;
        let hi_mask = low_mask(58) & !low_mask(hi_start);
        // Round 1 (merged): audit AND + suffix-OR level 1 + one-hot round 1.
        let mut h: Vec<BitVecSh3> = s.iter().map(|w| w.and_pub(hi_mask)).collect();
        let (mut ax, mut ay) = (Vec::with_capacity(2 * n), Vec::with_capacity(2 * n));
        Self::audit_and_inputs(&s, &mut ax, &mut ay);
        ax.extend_from_slice(&h);
        ay.extend(h.iter().map(|w| w.shr(1)));
        let (onehot, pre) = self.onehot64_packed(&s, idx_lo, (ax, ay));
        let ovf = Self::audit_or_words(&s, &pre[..n]);
        for i in 0..n {
            h[i] = h[i].xor(h[i].shr(1)).xor(pre[n + i]);
        }
        // Rounds 2..: remaining suffix-OR levels (the one-hot rounds 2, 3 ran concurrently in the same depth).
        let span = 58 - hi_start;
        let mut d = 2u32;
        while d < span {
            let shifted: Vec<BitVecSh3> = h.iter().map(|w| w.shr(d)).collect();
            // Levels 2 and 4 depend only on levels 1 and 2, so they ride in one-hot rounds 2 and 3 (already counted).
            let and = if d <= 4 { self.and_words_inner(&h, &shifted) } else { self.and_words(&h, &shifted) };
            for i in 0..n {
                h[i] = h[i].xor(shifted[i]).xor(and[i]);
            }
            d <<= 1;
        }
        // Clamp round: above = [x >= 0] & hi_or; in_win = [x >= 0] & !hi_or = [x >= 0] ^ above.
        let nonneg: Vec<BitVecSh3> = s.iter().map(|w| w.shr(58).and_pub(1)).collect();
        let hi_or: Vec<BitVecSh3> = h.iter().map(|w| w.shr(hi_start).and_pub(1)).collect();
        let above_bit = self.and_words(&nonneg, &hi_or);
        // Lane 0: in_win, lane 1: above, lanes 2..2 + idx_lo: t bits.
        let flags: Vec<BitVecSh3> = (0..n)
            .map(|i| {
                let in_win = nonneg[i].xor(above_bit[i]);
                in_win.xor(above_bit[i].shl(1)).xor(s[i].and_pub(low_mask(idx_lo)).shl(2))
            })
            .collect();
        let flag_mask = low_mask(idx_lo + 2);
        let outs = self.b2a_round(&[(&flags, flag_mask), (&onehot, u64::MAX), (&ovf, 1)]);
        self.absorb_overflow(&outs[2]);
        let fw = (idx_lo + 2) as usize;

        let mut t_sh = Vec::with_capacity(n);
        let mut cs = [Vec::with_capacity(n), Vec::with_capacity(n), Vec::with_capacity(n), Vec::with_capacity(n)];
        for e in 0..n {
            let f = &outs[0][e * fw..(e + 1) * fw];
            let mut t = Self::pub_const(0);
            for j in 0..idx_lo as usize {
                t = Self::add(t, Self::mul_pub(f[2 + j], 1u64 << (j + 2)));
            }
            t_sh.push(t);
            let oh = &outs[1][e * 64..(e + 1) * 64];
            let mut acc = [Self::pub_const(0); 4];
            for (idx, &bit) in oh.iter().enumerate() {
                let (k0, k1, k2, k3) = table[idx];
                acc[0] = Self::add(acc[0], Self::mul_pub(bit, k0));
                acc[1] = Self::add(acc[1], Self::mul_pub(bit, k1));
                acc[2] = Self::add(acc[2], Self::mul_pub(bit, k2));
                acc[3] = Self::add(acc[3], Self::mul_pub(bit, k3));
            }
            for k in 0..4 {
                cs[k].push(acc[k]);
            }
        }

        let tc3 = self.fmul_slice(&t_sh, &cs[3], frac);
        let acc: Vec<Sh3> = cs[2].iter().zip(&tc3).map(|(&a, &b)| Self::add(a, b)).collect();
        let tacc = self.fmul_slice(&t_sh, &acc, frac);
        let acc: Vec<Sh3> = cs[1].iter().zip(&tacc).map(|(&a, &b)| Self::add(a, b)).collect();
        let tacc = self.fmul_slice(&t_sh, &acc, frac);
        let poly: Vec<Sh3> = cs[0].iter().zip(&tacc).map(|(&a, &b)| Self::add(a, b)).collect();

        let in_win: Vec<Sh3> = (0..n).map(|e| outs[0][e * fw]).collect();
        let above_sh: Vec<Sh3> = (0..n).map(|e| outs[0][e * fw + 1]).collect();
        match above {
            Above::Public(v) => {
                let sel = self.mul_raw_slice(&in_win, &poly);
                sel.iter().zip(&above_sh).map(|(&p, &a)| Self::add(p, Self::mul_pub(a, v))).collect()
            }
            Above::Secret(vals) => {
                let mut lx = in_win;
                lx.extend_from_slice(&above_sh);
                let mut ly = poly;
                ly.extend_from_slice(vals);
                let sel = self.mul_raw_slice(&lx, &ly);
                (0..n).map(|i| Self::add(sel[i], sel[n + i])).collect()
            }
        }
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
        self.sigmoid_m61_slice(&[x], frac)[0]
    }

    /// Batched `sigmoid` spline.
    pub fn sigmoid_m61_slice(&mut self, xs: &[Sh3], frac: u32) -> Vec<Sh3> {
        let sg = |z: f64| 1.0 / (1.0 + (-z).exp());
        let dsg = |z: f64| {
            let s = 1.0 / (1.0 + (-z).exp());
            s * (1.0 - s)
        };
        let table = Self::hermite64_table(-8.0, frac, sg, dsg);
        self.eval_hermite64_slice(xs, -8, frac, &table, Above::Public(1u64 << frac))
    }

    /// Pure `M61` oblivious 64-segment piecewise Hermite cubic spline for `softplus(x)` on `[-8, 8]`, linear above 8.
    pub fn softplus_m61(&mut self, x: Sh3, frac: u32) -> Sh3 {
        self.softplus_m61_slice(&[x], frac)[0]
    }

    /// Batched `softplus` spline.
    pub fn softplus_m61_slice(&mut self, xs: &[Sh3], frac: u32) -> Vec<Sh3> {
        let sp = |z: f64| if z > 20.0 { z } else { z.exp().ln_1p() };
        let sg = |z: f64| 1.0 / (1.0 + (-z).exp());
        let table = Self::hermite64_table(-8.0, frac, sp, sg);
        self.eval_hermite64_slice(xs, -8, frac, &table, Above::Secret(xs))
    }

    /// Pure `M61` oblivious 64-segment piecewise Hermite cubic spline for `exp(x)` on `[-16, 0]`.
    pub fn exp_neg_m61(&mut self, x: Sh3, frac: u32) -> Sh3 {
        self.exp_neg_m61_slice(&[x], frac)[0]
    }

    /// Batched `exp` spline on `[-16, 0]`.
    pub fn exp_neg_m61_slice(&mut self, xs: &[Sh3], frac: u32) -> Vec<Sh3> {
        let ex = |z: f64| z.exp();
        let table = Self::hermite64_table(-16.0, frac, ex, ex);
        self.eval_hermite64_slice(xs, -16, frac, &table, Above::Public(1u64 << frac))
    }

    // -----------------------------------------------------------------------------------------------------
    // Genuine Share-Domain Conversions M61 <-> Z_q, M31, Q_STREAM & 2-Prime Garner CRT (batched, ZERO open_raw!)
    // -----------------------------------------------------------------------------------------------------

    /// Convert a secret-shared signed integer `[x]` in `M61` across the **full** `[-2^58, 2^58 - 1]` range
    /// into 3-party additive shares modulo `q` (`sum_p out[p] == x mod q`) via 1-round uniform-pad masking
    /// with exact rejection-sampled shares (`TVD == 0`). Zero `open_raw`!
    pub fn convert_m61_to_mod_q(&mut self, x: Sh3, q: u64) -> [u64; 3] {
        self.convert_m61_to_mod_q_slice(&[x], q)[0]
    }

    /// Batched [`Self::convert_m61_to_mod_q`]: ONE round, `8 B` per element.
    pub fn convert_m61_to_mod_q_slice(&mut self, xs: &[Sh3], q: u64) -> Vec<[u64; 3]> {
        self.convert_m61_to_mod_qs_slice(xs, &[q]).swap_remove(0)
    }

    /// Batched conversion into several moduli at once (e.g. both 2-prime CRT limbs): the SAME uniformly masked
    /// opening `c = (x + 2^58 + r) mod M61` serves every modulus because the dealer supplies `[r]_q` and
    /// `[r_60]_q` for each `q`. ONE round and `8 B` per element regardless of `qs.len()`. Returns `[q][element]`.
    pub fn convert_m61_to_mod_qs_slice(&mut self, xs: &[Sh3], qs: &[u64]) -> Vec<Vec<[u64; 3]>> {
        assert!(qs.iter().all(|&q| q >= 2), "convert_m61_to_mod_q modulus < 2");
        let mut outs: Vec<Vec<[u64; 3]>> = qs.iter().map(|_| Vec::with_capacity(xs.len())).collect();
        if xs.is_empty() {
            return outs;
        }
        let off = SIGNED_OFFSET; // x' = x + 2^58 in [0, 2^59) < 2^60 across full [-2^58, 2^58 - 1]!
        for &x in xs {
            let r = self.offline.rng.m61();
            let r_sh = self.offline.deal_u64(r);
            let corr: Vec<([u64; 3], [u64; 3])> =
                qs.iter().map(|&q| (self.offline.deal_mod_q(r, q), self.offline.deal_mod_q((r >> 60) & 1, q))).collect();

            let c = self.open_masked_uniform(Self::add(Self::add_pub(x, off), r_sh));
            let c_msb = (c >> 60) & 1;
            for ((&q, (r_q, r_msb_q)), out_q) in qs.iter().zip(&corr).zip(outs.iter_mut()) {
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
                out_q.push(out);
            }
        }
        self.stats.rounds += 1;
        self.stats.comm_bytes_per_party += 8 * xs.len() as u64;
        outs
    }

    /// Convert 3-party additive shares modulo `q` (`2 <= q < M61`) of an **unsigned** `u in [0, q - 1]` into
    /// exact `M61` shares `[u]` via uniform-pad masking and an exact `ceil(log2(q))`-bit packed Kogge-Stone wrap
    /// comparison `[c_q < s]`.
    pub fn convert_unsigned_mod_q_to_m61(&mut self, u_q: [u64; 3], q: u64) -> Sh3 {
        self.convert_unsigned_mod_q_to_m61_slice(&[u_q], q)[0]
    }

    /// Batched unsigned `Z_q -> M61` lift: 1 opening round, `ceil(log2(q_bits + 1))` packed AND rounds, and
    /// 1 B2A round for the whole batch (`q_bits = 31`: 7 rounds; `Q_STREAM`: 8 rounds).
    pub fn convert_unsigned_mod_q_to_m61_slice(&mut self, us: &[[u64; 3]], q: u64) -> Vec<Sh3> {
        assert!(q >= 2 && q < M61, "convert_unsigned_mod_q_to_m61 modulus {q} out of (1, M61)");
        if us.is_empty() {
            return Vec::new();
        }
        let q_bits = 64 - (q - 1).leading_zeros();
        let n = us.len();
        let q128 = q as u128;
        let mut cqs = Vec::with_capacity(n);
        let mut s_m61 = Vec::with_capacity(n);
        let mut g = Vec::with_capacity(n);
        let mut p = Vec::with_capacity(n);
        for u_q in us {
            // Offline uniform mask s in [0, q) shared in Z_q (rejection-sampled), in M61, and as packed bits.
            let s = self.offline.rng.below(q);
            let s_q = self.offline.deal_mod_q(s, q);
            s_m61.push(self.offline.deal_u64(s));
            let s_bin = self.offline.deal_bits(s);

            let m0 = ((u_q[0] % q) as u128 + s_q[0] as u128) % q128;
            let m1 = ((u_q[1] % q) as u128 + s_q[1] as u128) % q128;
            let m2 = ((u_q[2] % q) as u128 + s_q[2] as u128) % q128;
            let c_q = ((m0 + m1 + m2) % q128) as u64;
            cqs.push(c_q);

            // [c_q >= s] = carry-out of c_q + ~s + 1 over q_bits lanes (carry-in folded as lane 0).
            let ns = s_bin.xor_pub(low_mask(q_bits));
            g.push(ns.and_pub(c_q).shl(1).xor(BitVecSh3::pub_word(1)));
            p.push(ns.xor_pub(c_q).shl(1));
        }
        self.stats.rounds += 1;
        self.stats.comm_bytes_per_party += (q_bits as u64).div_ceil(8) * n as u64;
        self.kogge_stone(&mut g, &mut p, q_bits + 1);
        let lt: Vec<BitVecSh3> = g.iter().map(|w| w.shr(q_bits).and_pub(1).xor_pub(1)).collect();
        let w = self.b2a_round(&[(&lt, 1)]).swap_remove(0);
        (0..n)
            .map(|i| Self::add(Self::sub(Self::pub_const(cqs[i]), s_m61[i]), Self::mul_pub(w[i], q)))
            .collect()
    }

    /// Convert 3-party additive shares modulo an odd `q` (`3 <= q < M61`) of a centered signed
    /// `y in [-(q - 1)/2, +(q - 1)/2]` into `M61` shares `[y]` (exact at both endpoints).
    pub fn convert_mod_q_to_m61(&mut self, y_q: [u64; 3], q: u64) -> Sh3 {
        self.convert_mod_q_to_m61_slice(&[y_q], q)[0]
    }

    /// Batched centered `Z_q -> M61` lift.
    pub fn convert_mod_q_to_m61_slice(&mut self, ys: &[[u64; 3]], q: u64) -> Vec<Sh3> {
        assert!(q >= 3 && (q & 1) == 1 && q < M61, "convert_mod_q_to_m61 requires odd 3 <= q < M61");
        let off_q = (q - 1) >> 1;
        let shifted: Vec<[u64; 3]> = ys
            .iter()
            .map(|y_q| [(((y_q[0] % q) as u128 + off_q as u128) % (q as u128)) as u64, y_q[1] % q, y_q[2] % q])
            .collect();
        self.convert_unsigned_mod_q_to_m61_slice(&shifted, q)
            .into_iter()
            .map(|u| Self::sub(u, Self::pub_const(off_q)))
            .collect()
    }

    /// Convert 3-party additive shares modulo `M31 = 2^31 - 1` (symmetric signed `y in [-(2^30 - 1), +(2^30 - 1)]`,
    /// including `+2^30 - 1` without sign flip) into `M61`.
    pub fn convert_m31_to_m61(&mut self, y_m31: [u64; 3]) -> Sh3 {
        self.convert_mod_q_to_m61(y_m31, (1u64 << 31) - 1)
    }

    /// Convert 3-party additive shares modulo `Q_STREAM` (a centered noisy RLWE phase `z = Delta * y_q + e_total`)
    /// directly into `M61` shares `[z]` for oblivious MPC rounding `ctx.trunc([z], delta_bits)`.
    pub fn convert_q_stream_to_m61(&mut self, z_q: [u64; 3], q_stream: u64) -> Sh3 {
        self.convert_mod_q_to_m61(z_q, q_stream)
    }

    /// Oblivious 2-prime Garner CRT lift from 3-party shares modulo `(p1, p2)` (`p1 * p2 > 2^59`) into `M61`.
    pub fn convert_crt2_to_m61(&mut self, y_p1: [u64; 3], p1: u64, y_p2: [u64; 3], p2: u64, inv_p1_mod_p2: u64) -> Sh3 {
        self.convert_crt2_to_m61_slice(&[y_p1], p1, &[y_p2], p2, inv_p1_mod_p2)[0]
    }

    /// Batched oblivious 2-prime Garner CRT lift into `M61` shares for any signed `y in [-2^58, 2^58 - 1]`.
    ///
    /// Shifts both limbs by `SIGNED_OFFSET = 2^58`, lifts `u1 in [0, p1)` into `M61`, converts `[u1]` to `Z_{p2}`,
    /// computes `[t] = [(u2 - u1) * p1^-1 mod p2]` locally, lifts `t in [0, p2)` into `M61`, and recombines the
    /// exact integer `[y] = [u1] + p1 * [t] - 2^58` locally. Three batched conversions for the whole tensor.
    pub fn convert_crt2_to_m61_slice(
        &mut self,
        y_p1: &[[u64; 3]],
        p1: u64,
        y_p2: &[[u64; 3]],
        p2: u64,
        inv_p1_mod_p2: u64,
    ) -> Vec<Sh3> {
        assert!((p1 as u128) * (p2 as u128) > (2u128 * SIGNED_OFFSET as u128), "CRT modulus must exceed 2^59");
        assert_eq!(y_p1.len(), y_p2.len(), "convert_crt2_to_m61_slice length mismatch");
        let off_p1 = SIGNED_OFFSET % p1;
        let off_p2 = SIGNED_OFFSET % p2;
        let u1_p1: Vec<[u64; 3]> = y_p1.iter().map(|y| [(y[0] % p1 + off_p1) % p1, y[1] % p1, y[2] % p1]).collect();

        let u1_m61 = self.convert_unsigned_mod_q_to_m61_slice(&u1_p1, p1);
        let u1_p2 = self.convert_m61_to_mod_q_slice(&u1_m61, p2);
        let p2_128 = p2 as u128;
        let inv_128 = inv_p1_mod_p2 as u128;
        let t_p2: Vec<[u64; 3]> = y_p2
            .iter()
            .zip(&u1_p2)
            .map(|(y, u1)| {
                let u2 = [(y[0] % p2 + off_p2) % p2, y[1] % p2, y[2] % p2];
                let mut t = [0u64; 3];
                for p in 0..3 {
                    let diff = (u2[p] as u128 + p2_128 - u1[p] as u128) % p2_128;
                    t[p] = ((diff * inv_128) % p2_128) as u64;
                }
                t
            })
            .collect();
        let t_m61 = self.convert_unsigned_mod_q_to_m61_slice(&t_p2, p2);
        u1_m61
            .iter()
            .zip(&t_m61)
            .map(|(&u1, &t)| Self::sub(Self::add(u1, Self::mul_pub(t, p1)), Self::pub_const(SIGNED_OFFSET)))
            .collect()
    }
}

/// Above-window value of a spline evaluation: a public constant or a per-element secret (identity tail).
enum Above<'a> {
    Public(u64),
    Secret(&'a [Sh3]),
}

/// Online state of one packed masked addition `x_off = (c + ~r + cin) mod 2^61`.
struct PackedSum {
    /// Publicly opened uniformly masked `c = (x_off + r) mod M61`.
    c: u64,
    /// Sum bits `s_0..s_60` of `x_off` (lanes 0..=60).
    s: BitVecSh3,
    /// Lane `k` = carry INTO bit `k` of `c + ~r + cin`; lane 61 = carry-out `C_61`.
    carry: BitVecSh3,
    /// `[r >> hi_shift]` when requested (zero share otherwise).
    r_hi: Sh3,
}

/// Lanes kept by the positive-part bit/MSB extraction (`x + 2^58` restricted to `x in [0, 2^58)`).
const POS_LANES: usize = 58;

/// Low `n`-lane mask (`n <= 64`).
#[inline(always)]
const fn low_mask(n: u32) -> u64 {
    if n >= 64 { u64::MAX } else { (1u64 << n) - 1 }
}

/// `2^e mod M61` for any signed exponent (`2^61 == 1 mod M61`).
#[inline(always)]
fn pow2_m61(e: i32) -> u64 {
    1u64 << e.rem_euclid(61)
}
