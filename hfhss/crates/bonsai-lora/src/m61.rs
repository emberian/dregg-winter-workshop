// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Mersenne-61 (`p = 2^61 - 1`) `(t, N, e)` Shamir secret sharing, fixed-point precision contract
//! (`F = 18, S = 12, F_master = 30`), shared-mask matrix Beaver triples with isolated offline dealer,
//! genuine masked exact-carry truncation with 61-bit overflow auditing, 61-bit secret-shared bit
//! decomposition, oblivious range-reduced Newton-Raphson `InvSqrt`/`Recip`, oblivious 64-segment cubic
//! splines, and exact unbiased rejection-sampled `M61 <-> Z_q` / 2-prime CRT conversions.
//!
//! ## `(t, N, e)` Committee
//! Every secret is a degree-`t` Shamir sharing over `N` holders at public points `alpha_h = h + 1` ([`Sh`]).
//! Linear operations are local; every product is a Beaver product whose two openings are degree-`t`, so an
//! opening decodes from any `t + 1 + 2 e` responders while correcting `e` liars. `(t, N, e) = (1, 3, 0)` is the
//! smallest configuration ([`Committee::three_party`]); `(3, 13, 2)`, `(4, 15, 2)` and `(8, 31, 4)` run the exact
//! same training code.
//!
//! ## Grief-Repellent Openings
//! Every opening (Beaver, matrix mask, masked sum, binary AND, B2A, `Z_q`, backend conversion) goes through ONE
//! engine that, per batch:
//! 1. advances on the fastest `t + 1 + 2 e_live` live holders (`e_live = e - evicted`), never waiting on dead
//!    or straggling holders;
//! 2. checks the responses against the degree-`t` code (`SCRAPE` dual-codeword test over `F_{M61}` / `F_q`, full
//!    syndromes over `GF(2^k)`), and on failure decodes in-band with Berlekamp-Welch: zero aborts, zero retries;
//! 3. blames exactly the holders whose responses disagree with the decoded polynomial, records a
//!    [`SlashReceipt`], treats the rest of that holder's batch as erasures and (optionally) evicts it.
//!
//! ## Packed Binary Carry Layer
//! Carry/comparison circuits run on packed 64-lane words ([`BitWords`]) Shamir-shared over `GF(2^k)`
//! (`2^k > N`) in bit-sliced form: each holder keeps `k` `u64` planes, lane `j` of the word being the
//! `GF(2^k)` element whose bits sit at position `j` of the planes. A bit secret lives in plane 0, so XOR, lane
//! shifts, public masks and lane broadcasts stay local and single-instruction per plane, and one Beaver AND with
//! public bits `d, e` covers 64 lanes. The Kogge-Stone network costs `ceil(log2(62)) = 6` AND rounds for the
//! full 61-bit sum, followed by one daBit B2A round, for any `(t, N)`. Every protocol has a `*_slice` form whose
//! round cost is paid ONCE per batch.
//!
//! ## Zero-Cleartext-Opening Custody & Cryptographic PRNG Invariant
//! - Every random pad, Beaver triple, share, and probe comes from a **BLAKE3-256 keyed XOF CSPRNG**
//!   ([`DetRng`]) with exact rejection sampling (`TVD == 0` over `M61`, `M31`, `P31_B`, and `Q_STREAM`).
//! - The client stream, the offline preprocessing dealer (`OfflineDealer`), the fault simulator and the
//!   `SCRAPE` verifier draw from separate substreams, and [`MaskedMatrix`] holds ONLY the public opened
//!   difference `Delta_M = M - R_M` and the holders' shares `[R_M]`.
//! - No online MPC protocol method in this crate calls `open_raw`, `open_u64`, or `open_f64` on any
//!   secret share. Every online broadcast opens **strictly uniformly masked values** (`x + r`).

use dregg_id::ed448::{Ed448Signature, Ed448SigningKey, SECRET_KEY_LEN, SIGNATURE_LEN};
use dregg_id::node::{EpochDirectory, ROLE_FOUNTAIN_HOLDER};
use dregg_id::slash::{FraudKind, FraudProofEnvelope, FraudStatement};
use serde::{Deserialize, Serialize};
use share_fountain::packed_pss::{
    barycentric_weights_mod, berlekamp_welch_decode_mod, mod_add, mod_batch_inv, mod_dot,
    mod_mul, mod_sub, FountainRng, PssContext,
};
use share_fountain::roster::{HolderRoster, SimulatedCommittee};
use share_fountain::Degree2dZeroMask;
pub use share_fountain::{
    m61_add, m61_add as add61, m61_dot, m61_from_i128, m61_from_i128 as to_m61, m61_from_i64, m61_inv, m61_mul,
    m61_mul as mul61, m61_neg, m61_reduce128, m61_sub, m61_sub as sub61, m61_to_signed, m61_to_signed as from_m61, M61,
};
use std::cell::RefCell;
use std::collections::HashMap;
use std::fmt;
use std::rc::Rc;
use zeroize::Zeroize;

// Wrapping M61 arithmetic helpers: inputs are canonical residues in [0, M61), so intermediate sums/products are
// proven bounded and use wrapping ops so release overflow-checks never insert panic branches into hot SIMD loops.
#[inline(always)]
pub(crate) fn fast_m61_add(a: u64, b: u64) -> u64 {
    let s = a.wrapping_add(b);
    let r = (s & M61).wrapping_add(s >> 61);
    if r >= M61 { r.wrapping_sub(M61) } else { r }
}

#[inline(always)]
pub(crate) fn fast_m61_sub(a: u64, b: u64) -> u64 {
    if a >= b { a.wrapping_sub(b) } else { a.wrapping_add(M61.wrapping_sub(b)) }
}

#[inline(always)]
pub(crate) fn fast_m61_reduce128(x: u128) -> u64 {
    let lo = (x as u64) & M61;
    let mid = ((x >> 61) as u64) & M61;
    let hi = (x >> 122) as u64;
    let s = lo.wrapping_add(mid).wrapping_add(hi);
    let r = (s & M61).wrapping_add(s >> 61);
    if r >= M61 { r.wrapping_sub(M61) } else { r }
}

#[inline(always)]
pub(crate) fn fast_m61_mul(a: u64, b: u64) -> u64 {
    let prod = (a as u128).wrapping_mul(b as u128);
    let lo = (prod as u64) & M61;
    let hi = (prod >> 61) as u64;
    let s = lo.wrapping_add(hi);
    let r = (s & M61).wrapping_add(s >> 61);
    if r >= M61 { r.wrapping_sub(M61) } else { r }
}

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
    buf: Vec<[u8; 8]>,
    buf_idx: usize,
    /// Sub-word byte offset in `0..8` (always `0` unless `fill_bytes` consumed a non-multiple of 8 bytes).
    byte_off: usize,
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
        self.buf.as_flattened_mut().zeroize();
        self.stream_pos = 0;
        self.buf_idx = 0;
        self.byte_off = 0;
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
            byte_off: 0,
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
        let words = self.buf.len().wrapping_mul(2).clamp(CSPRNG_BUF_MIN / 8, CSPRNG_BUF_MAX / 8);
        self.buf.resize(words, [0u8; 8]);
        let mut reader = blake3::Hasher::new_keyed(&self.seed_key).finalize_xof();
        reader.set_position(self.stream_pos);
        reader.fill(self.buf.as_flattened_mut());
        self.stream_pos = self.stream_pos.checked_add((words * 8) as u64).expect("CSPRNG stream_pos overflow");
        self.buf_idx = 0;
        self.byte_off = 0;
    }

    #[cold]
    fn next_u64_unaligned(&mut self) -> u64 {
        let mut b = [0u8; 8];
        self.fill_bytes(&mut b);
        u64::from_le_bytes(b)
    }

    #[inline(always)]
    pub fn next_u64(&mut self) -> u64 {
        if self.byte_off != 0 {
            return self.next_u64_unaligned();
        }
        if self.buf_idx >= self.buf.len() {
            self.refill();
        }
        let idx = self.buf_idx;
        self.buf_idx = idx.wrapping_add(1);
        u64::from_le_bytes(self.buf[idx])
    }

    /// Fill `out` with cryptographic pseudorandom `u64` words in bulk.
    #[inline]
    pub fn fill_u64s(&mut self, mut out: &mut [u64]) {
        if self.byte_off != 0 {
            for slot in out.iter_mut() {
                *slot = self.next_u64_unaligned();
            }
            return;
        }
        while !out.is_empty() {
            if self.buf_idx >= self.buf.len() {
                self.refill();
            }
            let avail = self.buf.len().wrapping_sub(self.buf_idx);
            let take = avail.min(out.len());
            let src = &self.buf[self.buf_idx..self.buf_idx.wrapping_add(take)];
            for (d, s) in out[..take].iter_mut().zip(src) {
                *d = u64::from_le_bytes(*s);
            }
            self.buf_idx = self.buf_idx.wrapping_add(take);
            out = &mut out[take..];
        }
    }

    /// Fill `out` with cryptographic pseudorandom bytes.
    pub fn fill_bytes(&mut self, mut out: &mut [u8]) {
        while !out.is_empty() {
            let total_bytes = self.buf.len().wrapping_mul(8);
            let cur_byte = self.buf_idx.wrapping_mul(8).wrapping_add(self.byte_off);
            if cur_byte >= total_bytes {
                self.refill();
            }
            let cur_byte = self.buf_idx.wrapping_mul(8).wrapping_add(self.byte_off);
            let avail = self.buf.len().wrapping_mul(8).wrapping_sub(cur_byte);
            let take = avail.min(out.len());
            let flat = self.buf.as_flattened();
            out[..take].copy_from_slice(&flat[cur_byte..cur_byte.wrapping_add(take)]);
            let next_byte = cur_byte.wrapping_add(take);
            self.buf_idx = next_byte >> 3;
            self.byte_off = next_byte & 7;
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

// =========================================================================================================
// Committee geometry, shares, and the bit-sliced GF(2^k) binary layer
// =========================================================================================================

/// Largest supported committee. Shares carry their holder lanes inline so [`Sh`] stays `Copy`.
pub const MAX_HOLDERS: usize = 32;

/// Number of [`OpenKind`] variants.
pub const OPEN_KINDS: usize = 7;

/// Which protocol step an opening belongs to (fault targeting and per-kind correction counters).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[repr(u8)]
pub enum OpenKind {
    /// Beaver `d = x - a`, `e = y - b` openings of arithmetic products.
    Beaver = 0,
    /// One-time matrix-mask openings `Delta_M = M - R_M`.
    MatrixMask = 1,
    /// Masked-sum openings `c = x + off + r` (truncation, bit decomposition, comparisons, `M61 -> Z_q`).
    MaskedSum = 2,
    /// Packed binary Beaver AND openings (Kogge-Stone, suffix-OR, one-hot, clamps).
    BinaryAnd = 3,
    /// daBit B2A openings.
    B2a = 4,
    /// Masked `Z_q` openings (`Z_q -> M61` lifts, split-key RLWE ciphertexts).
    ModQ = 5,
    /// Share-conversion openings issued by public-GEMM backends (`M61 -> packed Shamir`).
    Conversion = 6,
}

impl OpenKind {
    /// Bitmask selecting every kind.
    pub const ALL: u32 = (1 << OPEN_KINDS) - 1;

    #[inline(always)]
    pub fn bit(self) -> u32 {
        1 << self as u32
    }
}

/// `(t, N, e)` Shamir committee with operator/silicon diversity.
///
/// - privacy: any `t` holders (and any single vendor, which runs at most `max_per_vendor <= t` holders) learn
///   nothing;
/// - integrity: each opening corrects `e` lying holders in-band;
/// - liveness: each opening needs only `t + 1 + 2 e` responders, so `N - (t + 1 + 2 e)` holders may be dead or
///   straggling at any time.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Committee {
    /// Holders `N` (`<= MAX_HOLDERS`).
    pub n: usize,
    /// Privacy threshold `t` (degree of every sharing).
    pub t: usize,
    /// Byzantine holders corrected per opening.
    pub e: usize,
    /// Vendor/operator tag of each holder (`len == n`).
    pub vendors: Vec<u32>,
    /// Most holders a single vendor may run (`1 <= max_per_vendor <= t`).
    pub max_per_vendor: usize,
}

impl Committee {
    /// `(t, N, e) = (1, 3, 0)`: three holders from three vendors, semi-honest.
    pub fn three_party() -> Self {
        Self::new(1, 3, 0).expect("(1, 3, 0) committee is valid")
    }

    /// `(t, N, e)` committee with one vendor per holder.
    pub fn new(t: usize, n: usize, e: usize) -> Result<Self, String> {
        let c = Self { n, t, e, vendors: (0..n as u32).collect(), max_per_vendor: 1 };
        c.validate()?;
        Ok(c)
    }

    /// Replace the vendor assignment and per-vendor cap (validated).
    pub fn with_vendors(mut self, vendors: Vec<u32>, max_per_vendor: usize) -> Result<Self, String> {
        self.vendors = vendors;
        self.max_per_vendor = max_per_vendor;
        self.validate()?;
        Ok(self)
    }

    /// Responders needed to decode while `e_live` unidentified liars may remain: `t + 1 + 2 e_live`.
    #[inline]
    pub fn quorum(&self, e_live: usize) -> usize {
        self.t + 1 + 2 * e_live
    }

    /// Holders that may be dead or straggling while every opening still corrects `e` liars.
    pub fn max_stragglers(&self) -> usize {
        self.n - self.quorum(self.e)
    }

    /// Largest number of holders run by one vendor.
    pub fn max_vendor_load(&self) -> usize {
        let mut counts: HashMap<u32, usize> = HashMap::new();
        for &v in &self.vendors {
            *counts.entry(v).or_default() += 1;
        }
        counts.values().copied().max().unwrap_or(0)
    }

    /// Whether a whole vendor turning Byzantine is still corrected in-band (`max_vendor_load <= e`).
    pub fn vendor_compromise_corrected(&self) -> bool {
        self.max_vendor_load() <= self.e
    }

    pub fn validate(&self) -> Result<(), String> {
        if self.t == 0 {
            return Err("Committee: privacy threshold t must be >= 1".into());
        }
        if self.n > MAX_HOLDERS {
            return Err(format!("Committee: N={} exceeds MAX_HOLDERS={MAX_HOLDERS}", self.n));
        }
        if self.quorum(self.e) > self.n {
            return Err(format!(
                "Committee: N={} < t + 1 + 2e = {} (cannot decode e={} liars)",
                self.n,
                self.quorum(self.e),
                self.e
            ));
        }
        if self.vendors.len() != self.n {
            return Err(format!("Committee: {} vendor tags for N={} holders", self.vendors.len(), self.n));
        }
        if self.max_per_vendor == 0 || self.max_per_vendor > self.t {
            return Err(format!(
                "Committee: max_per_vendor={} must lie in 1..=t={} (one vendor must never reach t + 1 shares)",
                self.max_per_vendor, self.t
            ));
        }
        let load = self.max_vendor_load();
        if load > self.max_per_vendor {
            return Err(format!("Committee: a vendor runs {load} holders > max_per_vendor={}", self.max_per_vendor));
        }
        Ok(())
    }
}

/// Simulated holder faults: dead holders, stragglers, and active liars that corrupt their broadcasts.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct FaultPlan {
    /// Holders that never answer.
    pub dead: Vec<usize>,
    /// Holders answering ~10x slower than the rest.
    pub slow: Vec<usize>,
    /// Holders that add a nonzero error to the values they broadcast.
    pub liars: Vec<usize>,
    /// Per-value corruption probability of a liar, per mille (`1000` = every value it sends).
    pub lie_per_mille: u32,
    /// [`OpenKind`] bitmask the liars corrupt.
    pub lie_kinds: u32,
    /// Exclude blamed holders from every later quorum.
    pub evict_blamed: bool,
    /// Seed of the fault simulator stream.
    pub seed: u64,
}

impl FaultPlan {
    fn is_active(&self) -> bool {
        !self.dead.is_empty() || !self.slow.is_empty() || !self.liars.is_empty()
    }

    pub fn validate(&self, c: &Committee) -> Result<(), String> {
        for (name, set) in [("dead", &self.dead), ("slow", &self.slow), ("liars", &self.liars)] {
            let mut seen = 0u64;
            for &h in set {
                if h >= c.n {
                    return Err(format!("FaultPlan: {name} holder {h} >= N={}", c.n));
                }
                let bit = 1u64 << h;
                if seen & bit != 0 {
                    return Err(format!("FaultPlan: duplicate {name} holder {h}"));
                }
                seen |= bit;
            }
        }
        if self.liars.len() > c.e {
            return Err(format!("FaultPlan: {} liars exceed the committee's e={}", self.liars.len(), c.e));
        }
        let live = c.n - self.dead.len();
        if live < c.quorum(c.e) {
            return Err(format!("FaultPlan: {live} live holders < quorum t + 1 + 2e = {}", c.quorum(c.e)));
        }
        if self.lie_per_mille > 1000 {
            return Err("FaultPlan: lie_per_mille > 1000".into());
        }
        Ok(())
    }
}

/// One step on a canonical BLAKE3 Merkle inclusion path.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct MerkleStep {
    pub sibling: [u8; 32],
    /// `true` iff `sibling` is the right child (`H(cur || sibling)`), `false` iff left (`H(sibling || cur)`).
    pub sibling_is_right: bool,
}

/// Signed commitment of one holder to its broadcast leaf at `value_index` within an opening batch.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct SignedShareAttestation {
    pub holder: usize,
    /// Raw broadcast leaf payload: `[val]` (`len == 1`) for prime fields, or `k` bit-sliced plane words for `GF(2^k)`.
    pub leaf_words: Vec<u64>,
    /// BLAKE3 Merkle root over all `batch_len` broadcast leaves of `holder` in this opening.
    pub batch_root: [u8; 32],
    /// Canonical `O(log2(batch_len))` Merkle inclusion path from `leaf_words` at `value_index` to `batch_root`.
    pub merkle_proof: Vec<MerkleStep>,
    /// 114-byte Ed448 signature by `holder` over its `FraudKind::OffCodewordShare` statement for the opening
    /// (`round_or_step = opening_seq`, `payload_digest` = the domain-separated batch attestation digest).
    pub signature: Vec<u8>,
}

fn merkle_leaf_key() -> &'static [u8; 32] {
    static KEY: std::sync::OnceLock<[u8; 32]> = std::sync::OnceLock::new();
    KEY.get_or_init(|| blake3::derive_key("bonsai-lora/mpc/merkle-leaf/v1", b"leaf"))
}

fn merkle_node_key() -> &'static [u8; 32] {
    static KEY: std::sync::OnceLock<[u8; 32]> = std::sync::OnceLock::new();
    KEY.get_or_init(|| blake3::derive_key("bonsai-lora/mpc/merkle-node/v1", b"node"))
}

#[inline]
fn merkle_leaf_hash(index: u64, words: &[u64]) -> [u8; 32] {
    if words.len() == 1 {
        let mut buf = [0u8; 16];
        buf[..8].copy_from_slice(&index.to_le_bytes());
        buf[8..16].copy_from_slice(&words[0].to_le_bytes());
        return *blake3::keyed_hash(merkle_leaf_key(), &buf).as_bytes();
    }
    let mut buf = [0u8; 72]; // 8B index + up to 8 planes * 8B = 72B
    if words.len() <= 8 {
        buf[..8].copy_from_slice(&index.to_le_bytes());
        for (i, &w) in words.iter().enumerate() {
            let off = 8 + i * 8;
            buf[off..off + 8].copy_from_slice(&w.to_le_bytes());
        }
        return *blake3::keyed_hash(merkle_leaf_key(), &buf[..8 + words.len() * 8]).as_bytes();
    }
    let mut h = blake3::Hasher::new_keyed(merkle_leaf_key());
    h.update(&index.to_le_bytes());
    for &w in words {
        h.update(&w.to_le_bytes());
    }
    *h.finalize().as_bytes()
}

#[inline]
fn merkle_node_hash(left: &[u8; 32], right: &[u8; 32]) -> [u8; 32] {
    let mut buf = [0u8; 64];
    buf[..32].copy_from_slice(left);
    buf[32..64].copy_from_slice(right);
    *blake3::keyed_hash(merkle_node_key(), &buf).as_bytes()
}

fn build_merkle_proof(mut level: Vec<[u8; 32]>, mut idx: usize) -> ([u8; 32], Vec<MerkleStep>) {
    assert!(!level.is_empty() && idx < level.len(), "build_merkle_proof: index out of range");
    let mut proof = Vec::new();
    while level.len() > 1 {
        let len = level.len();
        if (idx ^ 1) < len {
            proof.push(MerkleStep { sibling: level[idx ^ 1], sibling_is_right: (idx & 1) == 0 });
        }
        let mut next = Vec::with_capacity(len.div_ceil(2));
        let mut i = 0usize;
        while i + 1 < len {
            next.push(merkle_node_hash(&level[i], &level[i + 1]));
            i += 2;
        }
        if i < len {
            next.push(level[i]);
        }
        level = next;
        idx >>= 1;
    }
    (level[0], proof)
}

fn verify_merkle_proof(
    leaf_hash: [u8; 32],
    target_idx: u64,
    batch_len: u64,
    proof: &[MerkleStep],
    expected_root: &[u8; 32],
) -> Result<(), String> {
    if batch_len == 0 || target_idx >= batch_len {
        return Err("Merkle proof: target_idx out of range for batch_len".into());
    }
    let mut cur = leaf_hash;
    let mut idx = target_idx;
    let mut len = batch_len;
    let mut step_i = 0usize;
    while len > 1 {
        if (idx ^ 1) < len {
            let step = proof.get(step_i).ok_or_else(|| "Merkle proof: truncated sibling path".to_string())?;
            let expect_right = (idx & 1) == 0;
            if step.sibling_is_right != expect_right {
                return Err("Merkle proof: direction mismatch for canonical tree position".into());
            }
            cur = if step.sibling_is_right {
                merkle_node_hash(&cur, &step.sibling)
            } else {
                merkle_node_hash(&step.sibling, &cur)
            };
            step_i += 1;
        }
        len = len.div_ceil(2);
        idx >>= 1;
    }
    if step_i != proof.len() {
        return Err("Merkle proof: unexpected trailing steps".into());
    }
    if &cur != expected_root {
        return Err("Merkle proof: reconstructed root does not match batch_root".into());
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn batch_attestation_message(
    session_id: &[u8; 32],
    opening_seq: u64,
    kind: OpenKind,
    field_modulus: u64,
    gf2_k: u8,
    batch_len: u64,
    holder: usize,
    batch_root: &[u8; 32],
) -> [u8; 32] {
    let mut h = blake3::Hasher::new_derive_key("bonsai-lora/mpc/batch-attestation/v1");
    h.update(session_id);
    h.update(&opening_seq.to_le_bytes());
    h.update(&[kind as u8]);
    h.update(&field_modulus.to_le_bytes());
    h.update(&[gf2_k]);
    h.update(&batch_len.to_le_bytes());
    h.update(&(holder as u64).to_le_bytes());
    h.update(batch_root);
    *h.finalize().as_bytes()
}

/// Evaluate the unique degree-`<= xs.len() - 1` polynomial through `(xs, ys)` at `x_eval` over prime `F_q`.
fn barycentric_eval_mod(xs: &[u64], ys: &[u64], bary: &[u64], x_eval: u64, q: u64) -> u64 {
    for (i, &xi) in xs.iter().enumerate() {
        if xi == x_eval {
            return ys[i];
        }
    }
    let diffs: Vec<u64> = xs.iter().map(|&xi| mod_sub(x_eval, xi, q)).collect();
    let inv_diffs = mod_batch_inv(&diffs, q);
    let mut num = 0u64;
    let mut den = 0u64;
    for j in 0..xs.len() {
        let term = mod_mul(bary[j], inv_diffs[j], q);
        den = mod_add(den, term, q);
        num = mod_add(num, mod_mul(term, ys[j], q), q);
    }
    let den_inv = mod_batch_inv(&[den], q)[0];
    mod_mul(num, den_inv, q)
}

/// Third-party verifiable cryptographic fraud proof that a holder broadcast a share off the degree-`t` code.
///
/// Any stateless verifier holding ONLY `(committee, holder_roster, session_id, evicted_prior)` can call
/// [`Self::verify`] without access to any secret share or RNG:
/// 1. `liar_attestation` carries `holder`'s Ed448 signature over its BLAKE3 Merkle batch root plus the Merkle
///    inclusion proof proving `holder` actually broadcast `sent` at `value_index`;
/// 2. `corroborators` carries `>= t + 1 + e_live` distinct non-evicted holders' Ed448-signed Merkle attestations
///    for the same `(session_id, opening_seq, kind, value_index)` that ALL lie on one unique degree-`<= t`
///    polynomial `P`. Requiring `>= max(2 * t + 1, t + 1 + e_live)` agreeing corroborators guarantees
///    that even a coalition of `t` corrupt holders (the privacy threshold) dragging at most `t` honest
///    holders onto a forged degree-`t` polynomial `Q != P*` (`<= 2 * t` agreeing shares) can NEVER
///    frame an honest holder;
/// 3. `P(alpha_holder) == expected != sent`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct SlashReceipt {
    pub holder: usize,
    pub kind: OpenKind,
    /// Session identifier binding this receipt against cross-session replay.
    pub session_id: [u8; 32],
    /// Engine opening sequence number.
    pub opening_seq: u64,
    /// Index of the value inside the batch.
    pub value_index: u64,
    /// Prime field modulus `q` for prime-field openings (`0` for `GF(2^k)` binary openings).
    pub field_modulus: u64,
    /// `GF(2^k)` extension degree `k` for binary openings (`0` for prime-field openings).
    pub gf2_k: u8,
    /// Bit lane `0..64` within the 64-lane packed word for binary openings (`0` for prime-field openings).
    pub bit_lane: u8,
    /// Number of elements in the attested opening batch.
    pub batch_len: u64,
    /// What the holder sent and what the decoded polynomial says it should have sent.
    pub sent: u64,
    pub expected: u64,
    /// Signed Merkle attestation proving `holder` sent `sent`.
    pub liar_attestation: SignedShareAttestation,
    /// `>= max(2 * t + 1, t + 1 + e_live)` corroborating signed Merkle attestations fixing the unique degree-`<= t` polynomial `P`.
    pub corroborators: Vec<SignedShareAttestation>,
    /// BLAKE3 digest committing to every canonical field of this receipt.
    pub digest: [u8; 32],
}

impl SlashReceipt {
    /// Minimum distinct non-evicted agreeing corroborators required for an unforgeable third-party
    /// [`SlashReceipt`]: `max(2 * t + 1, t + 1 + e_live)`.
    ///
    /// A coalition of `<= t` corrupt holders can agree with at most `t` honest holders on any bogus
    /// degree-`t` polynomial `Q != P*` (`<= 2 * t` corroborators total). Requiring `>= 2 * t + 1`
    /// corroborators guarantees `>= t + 1` honest holders agree on `P`. Committees where
    /// `N - 1 < 2 * t + 1` (such as semi-honest `(1, 3, 0)`) cannot produce third-party convictions.
    #[inline]
    pub fn min_corroborators(committee: &Committee, evicted_prior_len: usize) -> usize {
        let e_live = committee.e.saturating_sub(evicted_prior_len);
        (2 * committee.t + 1).max(committee.t + 1 + e_live)
    }
    fn compute_digest(&self) -> [u8; 32] {
        let mut h = blake3::Hasher::new_derive_key("bonsai-lora/mpc/slash-receipt/v2");
        h.update(&self.session_id);
        h.update(&(self.holder as u64).to_le_bytes());
        h.update(&[self.kind as u8]);
        h.update(&self.opening_seq.to_le_bytes());
        h.update(&self.value_index.to_le_bytes());
        h.update(&self.field_modulus.to_le_bytes());
        h.update(&[self.gf2_k, self.bit_lane]);
        h.update(&self.batch_len.to_le_bytes());
        h.update(&self.sent.to_le_bytes());
        h.update(&self.expected.to_le_bytes());
        h.update(&self.liar_attestation.batch_root);
        h.update(&(self.corroborators.len() as u64).to_le_bytes());
        for c in &self.corroborators {
            h.update(&(c.holder as u64).to_le_bytes());
            h.update(&c.batch_root);
        }
        *h.finalize().as_bytes()
    }

    /// The canonical statement `att.signature` signs (`None` if `att.holder` is not in `roster`).
    pub fn attestation_statement(&self, roster: &HolderRoster, att: &SignedShareAttestation) -> Option<FraudStatement> {
        let digest = batch_attestation_message(
            &self.session_id,
            self.opening_seq,
            self.kind,
            self.field_modulus,
            self.gf2_k,
            self.batch_len,
            att.holder,
            &att.batch_root,
        );
        roster.statement(att.holder, FraudKind::OffCodewordShare, &self.session_id, self.opening_seq, digest)
    }

    /// Export as a `dregg_id` [`FraudProofEnvelope`]: `stmt_a` / `sig_a` is the liar's own signed attestation and
    /// `aux_evidence` is this receipt's JSON (corroborators and Merkle paths).
    ///
    /// `FraudProofEnvelope::verify` proves attribution only (the holder's directory key signed that batch root;
    /// honest holders sign the same kind of statement). The conviction is [`Self::from_fraud_envelope`] followed
    /// by [`Self::verify`] against the committee, the roster and the session.
    pub fn to_fraud_envelope(&self, roster: &HolderRoster) -> Result<FraudProofEnvelope, String> {
        let stmt = self
            .attestation_statement(roster, &self.liar_attestation)
            .ok_or_else(|| format!("SlashReceipt: holder {} not in roster", self.liar_attestation.holder))?;
        let sig = Ed448Signature::from_slice(&self.liar_attestation.signature)
            .map_err(|e| format!("SlashReceipt: liar signature: {e}"))?;
        let aux = serde_json::to_vec(self).map_err(|e| format!("SlashReceipt: encode: {e}"))?;
        roster
            .envelope(self.liar_attestation.holder, stmt, sig, None, aux)
            .ok_or_else(|| format!("SlashReceipt: holder {} not in roster", self.liar_attestation.holder))
    }

    /// Recover the receipt from `env.aux_evidence`, requiring `env` to be exactly the envelope
    /// [`Self::to_fraud_envelope`] produces for it. The caller still runs [`Self::verify`] to convict.
    pub fn from_fraud_envelope(env: &FraudProofEnvelope, roster: &HolderRoster) -> Result<Self, String> {
        let receipt: Self =
            serde_json::from_slice(&env.aux_evidence).map_err(|e| format!("SlashReceipt: aux_evidence: {e}"))?;
        if receipt.to_fraud_envelope(roster)? != *env {
            return Err("SlashReceipt: envelope statement does not match its aux_evidence".into());
        }
        Ok(receipt)
    }

    /// Stateless third-party verification of this fraud proof using ONLY public committee parameters, the
    /// holder roster, expected `session_id`, and previously-slashed/evicted holder indices.
    pub fn verify(
        &self,
        committee: &Committee,
        roster: &HolderRoster,
        expected_session_id: &[u8; 32],
        evicted_prior: &[usize],
    ) -> Result<(), String> {
        committee.validate()?;
        if roster.len() != committee.n {
            return Err(format!("SlashReceipt: roster of {} holders for N={}", roster.len(), committee.n));
        }
        if &self.session_id != expected_session_id {
            return Err("SlashReceipt: session_id mismatch".into());
        }
        if self.holder >= committee.n {
            return Err(format!("SlashReceipt: holder {} >= N={}", self.holder, committee.n));
        }
        let mut evicted_mask = 0u64;
        for &eh in evicted_prior {
            if eh >= committee.n {
                return Err(format!("SlashReceipt: evicted_prior holder {eh} >= N={}", committee.n));
            }
            let bit = 1u64 << eh;
            if evicted_mask & bit != 0 {
                return Err(format!("SlashReceipt: duplicate evicted_prior holder {eh}"));
            }
            evicted_mask |= bit;
        }
        if evicted_prior.len() > committee.e {
            return Err(format!("SlashReceipt: {} evicted_prior > e={}", evicted_prior.len(), committee.e));
        }
        if evicted_mask & (1u64 << self.holder) != 0 {
            return Err(format!("SlashReceipt: holder {} was already evicted prior to this opening", self.holder));
        }
        if self.batch_len == 0 || self.value_index >= self.batch_len {
            return Err("SlashReceipt: value_index out of batch_len bounds".into());
        }
        if self.sent == self.expected {
            return Err("SlashReceipt: sent == expected (not a fraud proof)".into());
        }
        if self.digest != self.compute_digest() {
            return Err("SlashReceipt: receipt digest mismatch".into());
        }
        let need_corroborators = Self::min_corroborators(committee, evicted_prior.len());
        if self.corroborators.len() < need_corroborators {
            return Err(format!(
                "SlashReceipt: {} corroborators < required max(2t + 1, t + 1 + e_live) = {need_corroborators}",
                self.corroborators.len()
            ));
        }

        let is_prime = match (self.field_modulus != 0, self.gf2_k != 0) {
            (true, false) => {
                if self.field_modulus <= MAX_HOLDERS as u64 {
                    return Err("SlashReceipt: prime field_modulus too small".into());
                }
                if self.bit_lane != 0 {
                    return Err("SlashReceipt: nonzero bit_lane on prime receipt".into());
                }
                true
            }
            (false, true) => {
                let gf = Gf2k::for_holders(committee.n);
                if self.gf2_k as u32 != gf.k {
                    return Err(format!("SlashReceipt: gf2_k={} != expected {}", self.gf2_k, gf.k));
                }
                if self.bit_lane >= 64 {
                    return Err(format!("SlashReceipt: bit_lane {} >= 64", self.bit_lane));
                }
                false
            }
            _ => return Err("SlashReceipt: ambiguous field specification".into()),
        };

        let verify_att = |att: &SignedShareAttestation| -> Result<u64, String> {
            if att.holder >= committee.n {
                return Err(format!("SlashReceipt: attestation holder {} >= N={}", att.holder, committee.n));
            }
            if att.signature.len() != SIGNATURE_LEN {
                return Err(format!("SlashReceipt: Ed448 signature must be {SIGNATURE_LEN} bytes"));
            }
            let expected_words = if is_prime { 1 } else { self.gf2_k as usize };
            if att.leaf_words.len() != expected_words {
                return Err(format!(
                    "SlashReceipt: attestation leaf_words len {} != {expected_words}",
                    att.leaf_words.len()
                ));
            }
            let signed = Ed448Signature::from_slice(&att.signature).ok().is_some_and(|sig| {
                self.attestation_statement(roster, att)
                    .is_some_and(|st| roster.verify_member(att.holder, ROLE_FOUNTAIN_HOLDER, &st, &sig))
            });
            if !signed {
                return Err(format!("SlashReceipt: invalid Ed448 signature for holder {}", att.holder));
            }
            let leaf_hash = merkle_leaf_hash(self.value_index, &att.leaf_words);
            verify_merkle_proof(leaf_hash, self.value_index, self.batch_len, &att.merkle_proof, &att.batch_root)?;
            if is_prime {
                let val = att.leaf_words[0];
                if val >= self.field_modulus {
                    return Err(format!("SlashReceipt: prime share {val} >= modulus {}", self.field_modulus));
                }
                Ok(val)
            } else {
                let k = self.gf2_k as usize;
                let lane = self.bit_lane as u32;
                let val = (0..k).fold(0u8, |a, b| a | ((((att.leaf_words[b] >> lane) & 1) as u8) << b));
                Ok(val as u64)
            }
        };

        // 1. Verify liar's own signed broadcast attestation.
        if self.liar_attestation.holder != self.holder {
            return Err("SlashReceipt: liar_attestation holder mismatch".into());
        }
        let liar_val = verify_att(&self.liar_attestation)?;
        if liar_val != self.sent {
            return Err(format!("SlashReceipt: liar_attestation value {liar_val} != sent {}", self.sent));
        }

        // 2. Verify every corroborator is distinct, non-evicted, != liar, and has a valid signature + Merkle proof.
        let mut seen_mask = 1u64 << self.holder;
        let mut corr_xs_u64 = Vec::with_capacity(self.corroborators.len());
        let mut corr_ys_u64 = Vec::with_capacity(self.corroborators.len());
        for att in &self.corroborators {
            let bit = 1u64 << att.holder;
            if seen_mask & bit != 0 {
                return Err(format!("SlashReceipt: duplicate or self corroborator holder {}", att.holder));
            }
            if evicted_mask & bit != 0 {
                return Err(format!("SlashReceipt: evicted holder {} cannot corroborate", att.holder));
            }
            seen_mask |= bit;
            let y = verify_att(att)?;
            corr_xs_u64.push((att.holder + 1) as u64);
            corr_ys_u64.push(y);
        }

        // 3. Interpolate unique degree-<=t polynomial P from the first t+1 corroborators, verify ALL remaining
        //    corroborators lie on P, and verify P(alpha_holder) == expected != sent.
        let t1 = committee.t + 1;
        if is_prime {
            let q = self.field_modulus;
            let base_xs = &corr_xs_u64[..t1];
            let base_ys = &corr_ys_u64[..t1];
            let bary = barycentric_weights_mod(base_xs, q);
            for j in t1..corr_xs_u64.len() {
                let pred = barycentric_eval_mod(base_xs, base_ys, &bary, corr_xs_u64[j], q);
                if pred != corr_ys_u64[j] {
                    return Err(format!(
                        "SlashReceipt: corroborator holder {} off interpolated degree-{} polynomial",
                        self.corroborators[j].holder, committee.t
                    ));
                }
            }
            let expected = barycentric_eval_mod(base_xs, base_ys, &bary, (self.holder + 1) as u64, q);
            if expected != self.expected {
                return Err(format!("SlashReceipt: P(alpha_holder)={expected} != expected {}", self.expected));
            }
        } else {
            let gf = Gf2k::for_holders(committee.n);
            let base_xs: Vec<u8> = corr_xs_u64[..t1].iter().map(|&x| x as u8).collect();
            let base_ys: Vec<u8> = corr_ys_u64[..t1].iter().map(|&y| y as u8).collect();
            let bary: Vec<u8> = (0..t1)
                .map(|j| gf.inv((0..t1).filter(|&i| i != j).fold(1u8, |acc, i| gf.mul(acc, base_xs[j] ^ base_xs[i]))))
                .collect();
            let eval_gf = |x: u8| -> u8 {
                let mut num = 0u8;
                let mut den = 0u8;
                for j in 0..t1 {
                    let term = gf.mul(bary[j], gf.inv(x ^ base_xs[j]));
                    den ^= term;
                    num ^= gf.mul(term, base_ys[j]);
                }
                gf.mul(num, gf.inv(den))
            };
            for j in t1..corr_xs_u64.len() {
                let pred = eval_gf(corr_xs_u64[j] as u8) as u64;
                if pred != corr_ys_u64[j] {
                    return Err(format!(
                        "SlashReceipt: binary corroborator holder {} off interpolated degree-{} polynomial",
                        self.corroborators[j].holder, committee.t
                    ));
                }
            }
            let expected = eval_gf((self.holder + 1) as u8) as u64;
            if expected != self.expected {
                return Err(format!("SlashReceipt: binary P(alpha_holder)={expected} != expected {}", self.expected));
            }
        }
        Ok(())
    }
}

/// Byzantine / straggler accounting of the opening engine.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct ByzantineAudit {
    /// Batched robust openings.
    pub openings: u64,
    /// Values (field elements or 64-lane words) opened.
    pub values_opened: u64,
    /// Openings that ran a code-consistency check (`m >= t + 2` responders).
    pub checked_openings: u64,
    /// Values decoded by Berlekamp-Welch after a failed consistency check.
    pub values_corrected: u64,
    /// `values_corrected` split by [`OpenKind`].
    pub corrected_by_kind: [u64; OPEN_KINDS],
    /// Values the fault simulator corrupted (ground truth).
    pub lies_injected: u64,
    /// `lies_injected` split by [`OpenKind`].
    pub lies_by_kind: [u64; OPEN_KINDS],
    /// Responses from erasure-excluded holders (proven liars in the same batch) that were ignored.
    pub erased_responses: u64,
    /// Live holders the engine did not wait for.
    pub stragglers_skipped: u64,
    /// Dead holders skipped (an all-`N` protocol would block on each of them).
    pub dead_skipped: u64,
    /// Sum over openings of the quorum-th arrival time (simulated microseconds).
    pub hedged_latency_us: u64,
    /// Sum over openings of the slowest live arrival time (what waiting for every live holder would cost).
    pub wait_all_latency_us: u64,
    /// Holders blamed at least once (sorted).
    pub blamed_holders: Vec<usize>,
    /// Holders excluded from later quorums (sorted).
    pub evicted: Vec<usize>,
    /// First receipt per `(holder, kind)`.
    pub slash_receipts: Vec<SlashReceipt>,
}

/// `N`-holder Shamir share over `F_{M61}`: lane `h` is holder `h`'s evaluation `f(h + 1)` of a degree-`t`
/// polynomial with `f(0) = secret`.
///
/// Public constants are the constant polynomial (every lane equal) and are marked by holding all
/// `MAX_HOLDERS` lanes, so constant folding never needs the committee; binary operations keep the shorter lane
/// count.
#[derive(Clone, Copy)]
pub struct Sh {
    n: u8,
    s: [u64; MAX_HOLDERS],
}

impl Sh {
    /// Share of a public constant (every lane canonical `c < M61`).
    #[inline(always)]
    pub const fn public(c: u64) -> Self {
        assert!(c < M61, "Sh::public: constant must be canonical (< M61)");
        Self { n: MAX_HOLDERS as u8, s: [c; MAX_HOLDERS] }
    }

    /// Build a share from explicit canonical holder lanes, rejecting any lane `>= M61` or length `> MAX_HOLDERS`.
    pub fn try_from_lanes(lanes: &[u64]) -> Result<Self, String> {
        if lanes.len() > MAX_HOLDERS {
            return Err(format!("Sh::try_from_lanes: {} lanes > MAX_HOLDERS", lanes.len()));
        }
        for (i, &v) in lanes.iter().enumerate() {
            if v >= M61 {
                return Err(format!("Sh::try_from_lanes: non-canonical lane {i} value {v} >= M61"));
            }
        }
        let mut s = [0u64; MAX_HOLDERS];
        s[..lanes.len()].copy_from_slice(lanes);
        Ok(Self { n: lanes.len() as u8, s })
    }

    /// Build a share from explicit canonical holder lanes (`< M61`).
    pub fn from_lanes(lanes: &[u64]) -> Self {
        Self::try_from_lanes(lanes).unwrap_or_else(|e| panic!("{e}"))
    }

    /// Holder lanes (`MAX_HOLDERS` lanes for a public constant).
    #[inline(always)]
    pub fn lanes(&self) -> &[u64] {
        &self.s[..self.n as usize]
    }

    /// Holder `h`'s lane.
    #[inline(always)]
    pub fn lane(&self, h: usize) -> u64 {
        self.s[h]
    }

    #[inline(always)]
    fn zip(mut a: Self, b: Self, f: impl Fn(u64, u64) -> u64) -> Self {
        a.n = a.n.min(b.n);
        for (x, &y) in a.s.iter_mut().zip(&b.s).take(a.n as usize) {
            *x = f(*x, y);
        }
        a
    }

    #[inline(always)]
    fn map(mut a: Self, f: impl Fn(u64) -> u64) -> Self {
        for x in a.s.iter_mut().take(a.n as usize) {
            *x = f(*x);
        }
        a
    }

    #[inline(always)]
    pub(crate) fn add_assign(&mut self, b: &Self) {
        let n = self.n.min(b.n);
        self.n = n;
        for (x, &y) in self.s[..n as usize].iter_mut().zip(&b.s[..n as usize]) {
            *x = fast_m61_add(*x, y);
        }
    }

    #[inline(always)]
    pub(crate) fn sub_assign(&mut self, b: &Self) {
        let n = self.n.min(b.n);
        self.n = n;
        for (x, &y) in self.s[..n as usize].iter_mut().zip(&b.s[..n as usize]) {
            *x = fast_m61_sub(*x, y);
        }
    }

    #[inline(always)]
    pub(crate) fn add_scaled_assign(&mut self, b: &Self, c: u64) {
        let n = self.n.min(b.n);
        self.n = n;
        for (x, &y) in self.s[..n as usize].iter_mut().zip(&b.s[..n as usize]) {
            *x = fast_m61_add(*x, fast_m61_mul(y, c));
        }
    }

    #[inline(always)]
    pub(crate) fn active_len(&self) -> usize {
        self.n as usize
    }

    #[inline(always)]
    pub(crate) fn raw_lanes(&self) -> &[u64; MAX_HOLDERS] {
        &self.s
    }

    #[inline(always)]
    pub(crate) fn from_raw(n: usize, s: [u64; MAX_HOLDERS]) -> Self {
        debug_assert!(n <= MAX_HOLDERS);
        Self { n: n as u8, s }
    }
}

impl Default for Sh {
    fn default() -> Self {
        Self::public(0)
    }
}

impl PartialEq for Sh {
    fn eq(&self, o: &Self) -> bool {
        let n = self.n.min(o.n) as usize;
        self.s[..n] == o.s[..n]
    }
}

impl Eq for Sh {}

impl fmt::Debug for Sh {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.n as usize == MAX_HOLDERS && self.s.iter().all(|&v| v == self.s[0]) {
            write!(f, "Sh::public({})", self.s[0])
        } else {
            write!(f, "Sh{:?}", self.lanes())
        }
    }
}

/// `N`-holder Shamir share over a prime `F_q` (`q < 2^62`), produced by `M61 -> Z_q` conversions and consumed by
/// holder-local public linear maps (sprayed / RLWE public GEMMs).
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct ShQ {
    n: u8,
    s: [u64; MAX_HOLDERS],
}

impl ShQ {
    pub fn from_lanes(lanes: &[u64]) -> Self {
        assert!(lanes.len() <= MAX_HOLDERS, "ShQ::from_lanes: {} lanes > MAX_HOLDERS", lanes.len());
        let mut s = [0u64; MAX_HOLDERS];
        s[..lanes.len()].copy_from_slice(lanes);
        Self { n: lanes.len() as u8, s }
    }

    #[inline(always)]
    pub fn lanes(&self) -> &[u64] {
        &self.s[..self.n as usize]
    }

    #[inline(always)]
    pub fn lane(&self, h: usize) -> u64 {
        self.s[h]
    }

    /// Add a public constant mod `q` (the constant polynomial: every lane).
    pub fn add_pub(&self, c: u64, q: u64) -> Self {
        let mut o = *self;
        for v in &mut o.s[..o.n as usize] {
            *v = mod_add(*v % q, c % q, q);
        }
        o
    }
}

impl fmt::Debug for ShQ {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "ShQ{:?}", self.lanes())
    }
}

/// `GF(2^k)` (`2 <= k <= 8`) with precomputed `exp`/`log` tables; elements are `u8`.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Gf2k {
    k: u32,
    poly: u32,
    order_m1: usize,
    exp: [u8; 512],
    log: [u8; 256],
}

impl Gf2k {
    #[inline]
    fn raw_mul(k: u32, poly: u32, a: u8, b: u8) -> u8 {
        let (mut a, mut b, mut r) = (a as u32, b as u32, 0u32);
        while b != 0 {
            if b & 1 != 0 {
                r ^= a;
            }
            b >>= 1;
            a <<= 1;
            if a & (1 << k) != 0 {
                a ^= poly;
            }
        }
        r as u8
    }

    /// Smallest field with at least `n` nonzero evaluation points.
    fn for_holders(n: usize) -> Self {
        const POLYS: [u32; 9] = [0, 0, 0b111, 0b1011, 0x13, 0x25, 0x43, 0x83, 0x11B];
        let k = (2..=8u32).find(|&k| (1usize << k) > n).expect("N <= 255");
        let poly = POLYS[k as usize];
        let order_m1 = (1usize << k) - 1;
        let mut exp = [0u8; 512];
        let mut log = [0u8; 256];
        let mut found = false;
        for g in 2..=(order_m1 as u8) {
            log.fill(0);
            let mut cur = 1u8;
            let mut unique = true;
            for i in 0..order_m1 {
                if i > 0 && cur == 1 {
                    unique = false;
                    break;
                }
                exp[i] = cur;
                exp[i + order_m1] = cur;
                log[cur as usize] = i as u8;
                cur = Self::raw_mul(k, poly, cur, g);
            }
            if unique && cur == 1 {
                found = true;
                break;
            }
        }
        assert!(found, "GF(2^{k}) primitive generator not found");
        Self { k, poly, order_m1, exp, log }
    }

    #[inline(always)]
    fn mul(&self, a: u8, b: u8) -> u8 {
        if a == 0 || b == 0 {
            0
        } else {
            self.exp[(self.log[a as usize] as usize).wrapping_add(self.log[b as usize] as usize)]
        }
    }

    fn pow(&self, a: u8, e: u32) -> u8 {
        if e == 0 {
            return 1;
        }
        if a == 0 {
            return 0;
        }
        let idx = ((self.log[a as usize] as u64).wrapping_mul(e as u64) % self.order_m1 as u64) as usize;
        self.exp[idx]
    }

    #[inline(always)]
    fn inv(&self, a: u8) -> u8 {
        assert_ne!(a, 0, "GF(2^k) inverse of 0");
        self.exp[self.order_m1.wrapping_sub(self.log[a as usize] as usize)]
    }

    /// Bit-sliced constant multiplier: column `j` is `c * x^j`.
    fn cols(&self, c: u8) -> [u8; 8] {
        let mut cols = [0u8; 8];
        for (j, col) in cols.iter_mut().enumerate().take(self.k as usize) {
            *col = self.mul(c, 1 << j);
        }
        cols
    }

    #[inline]
    fn poly_eval(&self, p: &[u8], x: u8) -> u8 {
        p.iter().rev().fold(0u8, |acc, &c| self.mul(acc, x) ^ c)
    }
}

/// Stack-allocated Berlekamp-Welch over `GF(2^k)` (`m <= MAX_HOLDERS`): decode a degree-`<= deg` polynomial
/// from `(xs, ys)` correcting up to `(m - deg - 1) / 2` errors with ZERO heap allocations.
/// Returns `([poly; deg + 1], poly_len, [liar_positions], liar_count)`.
fn gf_berlekamp_welch_stack(
    gf: &Gf2k,
    xs: &[u8],
    ys: &[u8],
    deg: usize,
) -> Option<([u8; MAX_HOLDERS], usize, [usize; MAX_HOLDERS], usize)> {
    let m = xs.len();
    if m < deg + 1 || m > MAX_HOLDERS {
        return None;
    }
    let max_e = (m - deg - 1) / 2;
    let n_q = deg + max_e + 1;
    let n_e = max_e + 1;
    let ncols = n_q + n_e;
    debug_assert!(ncols <= MAX_HOLDERS + 1);
    let mut mat = [[0u8; MAX_HOLDERS + 2]; MAX_HOLDERS];
    for i in 0..m {
        let mut xp = 1u8;
        let lim = n_q.max(n_e);
        for j in 0..lim {
            if j < n_q {
                mat[i][j] = xp;
            }
            if j < n_e {
                mat[i][n_q + j] = gf.mul(ys[i], xp);
            }
            xp = gf.mul(xp, xs[i]);
        }
    }
    let mut pivots = [0usize; MAX_HOLDERS + 2];
    let mut npiv = 0usize;
    let mut row = 0usize;
    for col in 0..ncols {
        if row >= m {
            break;
        }
        let Some(piv) = (row..m).find(|&r| mat[r][col] != 0) else {
            continue;
        };
        if piv != row {
            mat.swap(row, piv);
        }
        let inv = gf.inv(mat[row][col]);
        for c in col..ncols {
            mat[row][c] = gf.mul(mat[row][c], inv);
        }
        for r in 0..m {
            if r != row && mat[r][col] != 0 {
                let f = mat[r][col];
                for c in col..ncols {
                    let sub = gf.mul(f, mat[row][c]);
                    mat[r][c] ^= sub;
                }
            }
        }
        pivots[npiv] = col;
        npiv += 1;
        row += 1;
    }
    let mut is_pivot = [false; MAX_HOLDERS + 2];
    for &p in &pivots[..npiv] {
        is_pivot[p] = true;
    }
    let free = (0..ncols).rev().find(|&c| !is_pivot[c])?;
    let mut sol = [0u8; MAX_HOLDERS + 2];
    sol[free] = 1;
    for (r, &pc) in pivots[..npiv].iter().enumerate() {
        sol[pc] = mat[r][free];
    }
    let mut e_len = n_e;
    while e_len > 0 && sol[n_q + e_len - 1] == 0 {
        e_len -= 1;
    }
    if e_len == 0 {
        return None;
    }
    let de = e_len - 1;
    let rem_len = n_q.max(de + 1);
    let mut rem = [0u8; MAX_HOLDERS + 2];
    rem[..n_q].copy_from_slice(&sol[..n_q]);
    let lead_inv = gf.inv(sol[n_q + de]);
    let quot_len = rem_len - de;
    let mut quot = [0u8; MAX_HOLDERS];
    for i in (0..quot_len).rev() {
        let coef = gf.mul(rem[i + de], lead_inv);
        if i < MAX_HOLDERS {
            quot[i] = coef;
        } else if coef != 0 {
            return None;
        }
        if coef != 0 {
            for j in 0..e_len {
                rem[i + j] ^= gf.mul(coef, sol[n_q + j]);
            }
        }
    }
    if rem[..rem_len].iter().any(|&c| c != 0) || quot[deg + 1..quot_len.min(MAX_HOLDERS)].iter().any(|&c| c != 0) {
        return None;
    }
    let mut liars = [0usize; MAX_HOLDERS];
    let mut nliars = 0usize;
    for i in 0..m {
        if gf.poly_eval(&quot[..=deg], xs[i]) != ys[i] {
            liars[nliars] = i;
            nliars += 1;
        }
    }
    if nliars > max_e {
        return None;
    }
    Some((quot, deg + 1, liars, nliars))
}

/// A batch of packed 64-lane bit words, each `N`-holder Shamir-shared over `GF(2^k)` in bit-sliced SoA form.
///
/// Layout `[holder][plane][word]`: `p[((h * k) + plane) * words + w]` is plane `plane` of holder `h`'s share of
/// word `w`. Every plane across the batch is contiguous in memory, enabling unit-stride SIMD vectorization for
/// XOR, shifts, masks, sparse L1-tiled dealing, and systematic parity-check syndrome verification.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BitWords {
    n: usize,
    k: usize,
    words: usize,
    p: Vec<u64>,
}

impl BitWords {
    fn empty() -> Self {
        Self { n: 0, k: 0, words: 0, p: Vec::new() }
    }

    fn zeros(n: usize, k: usize, words: usize) -> Self {
        Self { n, k, words, p: vec![0u64; n * k * words] }
    }

    /// Resize buffer in-place reusing existing heap allocation (avoids repeated mmap/page-fault churn).
    #[inline]
    fn reset_shape(&mut self, n: usize, k: usize, words: usize) {
        self.n = n;
        self.k = k;
        self.words = words;
        let need = n * k * words;
        self.p.resize(need, 0);
    }

    /// Set `self = a ^ b` reusing `self`'s buffer.
    #[inline]
    fn set_xor(&mut self, a: &Self, b: &Self) {
        assert_eq!((a.n, a.k, a.words), (b.n, b.k, b.words));
        self.reset_shape(a.n, a.k, a.words);
        for ((d, &x), &y) in self.p.iter_mut().zip(&a.p).zip(&b.p) {
            *d = x ^ y;
        }
    }

    /// Set `self = (a << shift) ^ b` reusing `self`'s buffer (zero intermediate `shl` allocation).
    #[inline]
    fn set_shl_xor(&mut self, a: &Self, shift: u32, b: &Self) {
        assert_eq!((a.n, a.k, a.words), (b.n, b.k, b.words));
        self.reset_shape(a.n, a.k, a.words);
        for ((d, &x), &y) in self.p.iter_mut().zip(&a.p).zip(&b.p) {
            *d = (x << shift) ^ y;
        }
    }

    /// Number of words in the batch.
    #[inline(always)]
    pub fn len(&self) -> usize {
        self.words
    }

    #[inline(always)]
    pub fn is_empty(&self) -> bool {
        self.words == 0
    }

    #[inline(always)]
    fn plane(&self, h: usize, j: usize) -> &[u64] {
        let base = (h.wrapping_mul(self.k).wrapping_add(j)).wrapping_mul(self.words);
        &self.p[base..base.wrapping_add(self.words)]
    }

    #[inline(always)]
    fn plane_mut(&mut self, h: usize, j: usize) -> &mut [u64] {
        let base = (h.wrapping_mul(self.k).wrapping_add(j)).wrapping_mul(self.words);
        &mut self.p[base..base.wrapping_add(self.words)]
    }

    #[inline(always)]
    fn map(&self, f: impl Fn(u64) -> u64) -> Self {
        Self { n: self.n, k: self.k, words: self.words, p: self.p.iter().map(|&v| f(v)).collect() }
    }

    pub fn xor(&self, o: &Self) -> Self {
        assert_eq!((self.n, self.k, self.words), (o.n, o.k, o.words), "BitWords::xor length mismatch");
        Self {
            n: self.n,
            k: self.k,
            words: self.words,
            p: self.p.iter().zip(&o.p).map(|(&a, &b)| a ^ b).collect(),
        }
    }

    #[inline]
    pub(crate) fn xor_assign(&mut self, o: &Self) {
        assert_eq!((self.n, self.k, self.words), (o.n, o.k, o.words), "BitWords::xor_assign length mismatch");
        for (a, &b) in self.p.iter_mut().zip(&o.p) {
            *a ^= b;
        }
    }

    /// XOR every word with the public word `w` (plane 0 of every holder).
    pub fn xor_pub(&self, w: u64) -> Self {
        let mut r = self.clone();
        r.xor_pub_assign(w);
        r
    }

    #[inline]
    pub(crate) fn xor_pub_assign(&mut self, w: u64) {
        for h in 0..self.n {
            for v in self.plane_mut(h, 0) {
                *v ^= w;
            }
        }
    }

    /// XOR word `i` with the public word `ws[i]` (plane 0 of every holder).
    pub fn xor_pub_each(&self, ws: &[u64]) -> Self {
        let mut r = self.clone();
        r.xor_pub_each_assign(ws);
        r
    }

    #[inline]
    pub(crate) fn xor_pub_each_assign(&mut self, ws: &[u64]) {
        assert_eq!(ws.len(), self.words, "BitWords::xor_pub_each length mismatch");
        for h in 0..self.n {
            for (v, &w) in self.plane_mut(h, 0).iter_mut().zip(ws) {
                *v ^= w;
            }
        }
    }

    /// AND every lane with a public lane mask.
    pub fn and_pub(&self, m: u64) -> Self {
        self.map(|v| v & m)
    }

    #[inline]
    pub(crate) fn and_pub_assign(&mut self, m: u64) {
        for v in &mut self.p {
            *v &= m;
        }
    }

    /// AND word `i` with the public lane mask `ms[i]`.
    pub fn and_pub_each(&self, ms: &[u64]) -> Self {
        let mut r = self.clone();
        r.and_pub_each_assign(ms);
        r
    }

    #[inline]
    pub(crate) fn and_pub_each_assign(&mut self, ms: &[u64]) {
        assert_eq!(ms.len(), self.words, "BitWords::and_pub_each length mismatch");
        if self.words == 0 {
            return;
        }
        for plane in self.p.chunks_exact_mut(self.words) {
            for (v, &m) in plane.iter_mut().zip(ms) {
                *v &= m;
            }
        }
    }

    /// Copy lane `j` into every lane of `mask`.
    pub fn broadcast(&self, j: u32, mask: u64) -> Self {
        self.map(|v| ((v >> j) & 1).wrapping_neg() & mask)
    }

    /// Lane shift toward higher lanes.
    pub fn shl(&self, d: u32) -> Self {
        self.map(|v| v << d)
    }

    /// Lane shift toward lower lanes.
    pub fn shr(&self, d: u32) -> Self {
        self.map(|v| v >> d)
    }

    /// Shift word `i` toward lower lanes by `ds[i]`.
    pub fn shr_each(&self, ds: &[u32]) -> Self {
        assert_eq!(ds.len(), self.words, "BitWords::shr_each length mismatch");
        let mut r = self.clone();
        if r.words == 0 {
            return r;
        }
        for plane in r.p.chunks_exact_mut(r.words) {
            for (v, &d) in plane.iter_mut().zip(ds) {
                *v >>= d;
            }
        }
        r
    }

    /// Words `range` of the batch.
    pub fn slice(&self, range: std::ops::Range<usize>) -> Self {
        let new_words = range.len();
        let mut out = Self::zeros(self.n, self.k, new_words);
        if new_words == 0 {
            return out;
        }
        for hp in 0..self.n * self.k {
            let src = &self.p[hp * self.words + range.start..hp * self.words + range.end];
            let dst = &mut out.p[hp * new_words..(hp + 1) * new_words];
            dst.copy_from_slice(src);
        }
        out
    }

    /// Concatenate batches.
    pub fn concat(parts: &[&Self]) -> Self {
        let first = parts[0];
        let total_words: usize = parts.iter().map(|b| b.words).sum();
        let mut out = Self::zeros(first.n, first.k, total_words);
        if total_words == 0 {
            return out;
        }
        let nplanes = first.n * first.k;
        for b in parts {
            assert_eq!((b.n, b.k), (first.n, first.k), "BitWords::concat committee mismatch");
        }
        for hp in 0..nplanes {
            let dst_base = hp * total_words;
            let mut off = 0usize;
            for b in parts {
                if b.words > 0 {
                    let src = &b.p[hp * b.words..(hp + 1) * b.words];
                    out.p[dst_base + off..dst_base + off + b.words].copy_from_slice(src);
                    off += b.words;
                }
            }
        }
        out
    }
}

// =========================================================================================================
// Opening engine: hedged quorum -> multi-probe SCRAPE / systematic syndromes -> BW -> signed SlashReceipt
// =========================================================================================================

/// Tile width (in 64-lane words) for L1-resident bit-sliced dealing and syndrome verification.
const BIN_TILE: usize = 128;

fn lagrange_at_zero(xs: &[u64], q: u64) -> Vec<u64> {
    let mut num = Vec::with_capacity(xs.len());
    let mut den = Vec::with_capacity(xs.len());
    for (j, &xj) in xs.iter().enumerate() {
        let (mut nu, mut de) = (1u64, 1u64);
        for (i, &xi) in xs.iter().enumerate() {
            if i != j {
                nu = mod_mul(nu, xi, q);
                de = mod_mul(de, mod_sub(xi, xj, q), q);
            }
        }
        num.push(nu);
        den.push(de);
    }
    let inv = mod_batch_inv(&den, q);
    num.iter().zip(&inv).map(|(&a, &b)| mod_mul(a, b, q)).collect()
}

/// Cached field-independent-of-randomness reconstruction basis for one `(q, responder_set)`.
struct PrimeBasis {
    holders: Vec<usize>,
    xs: Vec<u64>,
    /// Lagrange weights at `0` over the first `t + 1` responders.
    lambda: Vec<u64>,
    /// Barycentric weights over all `m` responders (empty when `m == t + 1`).
    bary: Vec<u64>,
    /// When `1 <= m - t - 1 <= target_probes`, exact deterministic dual-codeword basis (`0` soundness error).
    det_probes: Vec<[u64; MAX_HOLDERS]>,
}

impl PrimeBasis {
    fn target_probes(q: u64) -> usize {
        if q >= (1u64 << 50) { 2 } else { 3 }
    }

    fn new(q: u64, t: usize, holders: Vec<usize>) -> Self {
        let xs: Vec<u64> = holders.iter().map(|&h| (h + 1) as u64).collect();
        let lambda = lagrange_at_zero(&xs[..=t], q);
        let m = xs.len();
        let d = m.saturating_sub(t + 1);
        let bary = if d > 0 { barycentric_weights_mod(&xs, q) } else { Vec::new() };
        let mut det_probes = Vec::new();
        if d > 0 && d <= Self::target_probes(q) {
            det_probes.reserve(d);
            for r in 0..d {
                let mut w = [0u64; MAX_HOLDERS];
                for j in 0..m {
                    let mut xp = 1u64;
                    for _ in 0..r {
                        xp = if q == M61 { fast_m61_mul(xp, xs[j]) } else { mod_mul(xp, xs[j], q) };
                    }
                    w[j] = if q == M61 { fast_m61_mul(bary[j], xp) } else { mod_mul(bary[j], xp, q) };
                }
                det_probes.push(w);
            }
        }
        Self { holders, xs, lambda, bary, det_probes }
    }
}

/// Per-opening prime-field decoder: `0` probes when `m == t + 1`, exact deterministic basis when
/// `1 <= D <= target_probes`, or `target_probes` independent uniform dual polynomials `g_r(x)` (error `<= 1/q^2`
/// for `M61`/`Q_STREAM` = `<= 2^-116`, `<= 1/q^3` for 31-bit primes = `<= 2^-93`, ZERO field inversions).
struct PrimeQuorum {
    q: u64,
    t: usize,
    basis: Rc<PrimeBasis>,
    nprobes: usize,
    probes: [[u64; MAX_HOLDERS]; 3],
}

impl PrimeQuorum {
    fn from_basis(q: u64, t: usize, basis: Rc<PrimeBasis>, rng: &mut DetRng) -> Self {
        let m = basis.xs.len();
        let d = m.saturating_sub(t + 1);
        let mut probes = [[0u64; MAX_HOLDERS]; 3];
        let nprobes = if d == 0 {
            0
        } else if !basis.det_probes.is_empty() {
            for (r, p) in basis.det_probes.iter().enumerate() {
                probes[r] = *p;
            }
            basis.det_probes.len()
        } else {
            let np = PrimeBasis::target_probes(q);
            let mut coeffs = [0u64; MAX_HOLDERS];
            for r in 0..np {
                loop {
                    let mut any_nz = false;
                    for c in coeffs[..d].iter_mut() {
                        *c = if q == M61 { rng.m61() } else { rng.below(q) };
                        any_nz |= *c != 0;
                    }
                    if any_nz {
                        break;
                    }
                }
                for j in 0..m {
                    let x = basis.xs[j];
                    let mut g = 0u64;
                    if q == M61 {
                        for k in (0..d).rev() {
                            g = fast_m61_add(fast_m61_mul(g, x), coeffs[k]);
                        }
                        probes[r][j] = fast_m61_mul(basis.bary[j], g);
                    } else {
                        for k in (0..d).rev() {
                            g = mod_add(mod_mul(g, x, q), coeffs[k], q);
                        }
                        probes[r][j] = mod_mul(basis.bary[j], g, q);
                    }
                }
            }
            np
        };
        Self { q, t, basis, nprobes, probes }
    }

    #[inline(always)]
    fn decode_m61(&self, ys: &[u64; MAX_HOLDERS]) -> (u64, Option<(Vec<u64>, Vec<usize>)>) {
        let m = self.basis.xs.len();
        for r in 0..self.nprobes {
            let w = &self.probes[r];
            let mut acc = 0u128;
            for j in 0..m {
                acc = acc.wrapping_add((w[j] as u128).wrapping_mul(ys[j] as u128));
            }
            if fast_m61_reduce128(acc) != 0 {
                let res = berlekamp_welch_decode_mod(&self.basis.xs, &ys[..m], self.t, M61).unwrap_or_else(|e| {
                    panic!("opening exceeded the committee's correction radius (configuration invariant broken): {e}")
                });
                return (res.poly[0], Some((res.poly, res.liar_positions)));
            }
        }
        let mut acc = 0u128;
        for j in 0..=self.t {
            acc = acc.wrapping_add((self.basis.lambda[j] as u128).wrapping_mul(ys[j] as u128));
        }
        (fast_m61_reduce128(acc), None)
    }

    #[inline]
    fn decode_gen(&self, ys: &[u64]) -> (u64, Option<(Vec<u64>, Vec<usize>)>) {
        let m = self.basis.xs.len();
        for r in 0..self.nprobes {
            if mod_dot(&self.probes[r][..m], ys, self.q) != 0 {
                let res = berlekamp_welch_decode_mod(&self.basis.xs, ys, self.t, self.q).unwrap_or_else(|e| {
                    panic!("opening exceeded the committee's correction radius (configuration invariant broken): {e}")
                });
                return (res.poly[0], Some((res.poly, res.liar_positions)));
            }
        }
        (mod_dot(&self.basis.lambda, &ys[..=self.t], self.q), None)
    }
}

/// Reconstruction and systematic parity-check schedules for one responder set over `GF(2^k)`.
struct BinQuorum {
    t: usize,
    k: usize,
    holders: Vec<usize>,
    xs: Vec<u8>,
    /// Sparse `(responder_pos <= t, src_plane)` pairs contributing to plane 0 of `P(0)`.
    lambda_p0: Vec<(u8, u8)>,
    /// Number of systematic check rows `d = m - t - 1`.
    num_checks: usize,
    /// For check row `r in 0..d` and plane `b in 0..k`, sparse `(responder_pos <= t, src_plane)` pairs whose XOR
    /// with `y[t + 1 + r][b]` equals bit-plane `b` of systematic syndrome `r`.
    syn_sched: Vec<Vec<(u8, u8)>>,
}

impl BinQuorum {
    fn new(gf: &Gf2k, t: usize, holders: Vec<usize>) -> Self {
        let xs: Vec<u8> = holders.iter().map(|&h| (h + 1) as u8).collect();
        let m = xs.len();
        let k = gf.k as usize;
        let t1 = t + 1;
        // Precompute Lagrange basis denominators for xs[0..=t].
        let base_inv_den: Vec<u8> = (0..t1)
            .map(|j| {
                let de = (0..t1).filter(|&i| i != j).fold(1u8, |acc, i| gf.mul(acc, xs[j] ^ xs[i]));
                gf.inv(de)
            })
            .collect();

        // Plane-0-only schedule for P(0).
        let mut lambda_p0 = Vec::new();
        for j in 0..t1 {
            let nu = (0..t1).filter(|&i| i != j).fold(1u8, |acc, i| gf.mul(acc, xs[i]));
            let lam = gf.mul(nu, base_inv_den[j]);
            let cols = gf.cols(lam);
            for p in 0..k {
                if (cols[p] & 1) != 0 {
                    lambda_p0.push((j as u8, p as u8));
                }
            }
        }

        // Systematic parity-check schedules: for check r (at x_chk = xs[t + 1 + r]),
        // L_r[j] = prod_{i != j, 0..=t} (x_chk ^ xs[i]) / (xs[j] ^ xs[i]).
        let num_checks = m.saturating_sub(t1);
        let mut syn_sched = Vec::with_capacity(num_checks * k);
        for r in 0..num_checks {
            let x_chk = xs[t1 + r];
            let mut row_cols = Vec::with_capacity(t1);
            for j in 0..t1 {
                let nu = (0..t1).filter(|&i| i != j).fold(1u8, |acc, i| gf.mul(acc, x_chk ^ xs[i]));
                row_cols.push(gf.cols(gf.mul(nu, base_inv_den[j])));
            }
            for b in 0..k {
                let mut pairs = Vec::new();
                for j in 0..t1 {
                    for p in 0..k {
                        if ((row_cols[j][p] >> b) & 1) != 0 {
                            pairs.push((j as u8, p as u8));
                        }
                    }
                }
                syn_sched.push(pairs);
            }
        }
        Self { t, k, holders, xs, lambda_p0, num_checks, syn_sched }
    }

    /// Check all systematic parity rows on a single packed 64-lane word `ys_word[pos * k + plane]`.
    #[inline]
    fn check_word_bad(&self, ys_word: &[u64]) -> u64 {
        let k = self.k;
        let t1 = self.t + 1;
        let mut bad = 0u64;
        for r in 0..self.num_checks {
            let chk_base = (t1 + r).wrapping_mul(k);
            let sched_base = r.wrapping_mul(k);
            for b in 0..k {
                let mut acc = ys_word[chk_base.wrapping_add(b)];
                for &(j, p) in &self.syn_sched[sched_base.wrapping_add(b)] {
                    acc ^= ys_word[(j as usize).wrapping_mul(k).wrapping_add(p as usize)];
                }
                bad |= acc;
            }
        }
        bad
    }

    /// Reconstruct plane 0 of `P(0)` on a single packed 64-lane word `ys_word[pos * k + plane]`.
    #[inline]
    fn reconstruct_word_p0(&self, ys_word: &[u64]) -> u64 {
        let k = self.k;
        let mut acc = 0u64;
        for &(j, p) in &self.lambda_p0 {
            acc ^= ys_word[(j as usize).wrapping_mul(k).wrapping_add(p as usize)];
        }
        acc
    }

    /// L1-tiled unit-stride systematic syndrome check across `words[w0..w1]`. Returns OR of all bad masks.
    #[inline]
    fn check_tile(&self, words: &BitWords, w0: usize, tile_len: usize, bad_tile: &mut [u64; BIN_TILE]) -> u64 {
        let w1 = w0.wrapping_add(tile_len);
        bad_tile[..tile_len].fill(0);
        if self.num_checks == 0 {
            return 0;
        }
        let k = self.k;
        let t1 = self.t + 1;
        let mut acc = [0u64; BIN_TILE];
        for r in 0..self.num_checks {
            let chk_h = self.holders[t1 + r];
            let sched_base = r.wrapping_mul(k);
            for b in 0..k {
                acc[..tile_len].copy_from_slice(&words.plane(chk_h, b)[w0..w1]);
                for &(j, p) in &self.syn_sched[sched_base.wrapping_add(b)] {
                    let src = &words.plane(self.holders[j as usize], p as usize)[w0..w1];
                    for w in 0..tile_len {
                        acc[w] ^= src[w];
                    }
                }
                for w in 0..tile_len {
                    bad_tile[w] |= acc[w];
                }
            }
        }
        let mut any_bad = 0u64;
        for w in 0..tile_len {
            any_bad |= bad_tile[w];
        }
        any_bad
    }

    /// L1-tiled unit-stride plane-0 reconstruction of `P(0)` across `words[w0..w1]`.
    #[inline]
    fn reconstruct_tile_p0(&self, words: &BitWords, w0: usize, tile_len: usize, out: &mut [u64]) {
        let w1 = w0.wrapping_add(tile_len);
        let mut acc = [0u64; BIN_TILE];
        for &(j, p) in &self.lambda_p0 {
            let src = &words.plane(self.holders[j as usize], p as usize)[w0..w1];
            for w in 0..tile_len {
                acc[w] ^= src[w];
            }
        }
        out[..tile_len].copy_from_slice(&acc[..tile_len]);
    }
}

/// Per-ctx opening engine state.
struct OpenEngine {
    committee: Committee,
    faults: FaultPlan,
    gf: Gf2k,
    session_id: [u8; 32],
    holder_keys: Vec<Ed448SigningKey>,
    holder_directory: EpochDirectory,
    holder_roster: HolderRoster,
    dead: Vec<bool>,
    slow: Vec<bool>,
    liar: Vec<bool>,
    evicted: Vec<bool>,
    fault_rng: DetRng,
    verifier_rng: DetRng,
    prime_cache: HashMap<(u64, u64), Rc<PrimeBasis>>,
    bin_cache: HashMap<u64, Rc<BinQuorum>>,
    /// Client-boundary reconstruction set (`t + 1` non-dead when `e == 0`, `t + 1 + 2 e` when `e > 0`).
    client_holders: Vec<usize>,
    client_xs: Vec<u64>,
    client_lambda: Vec<u64>,
    /// Systematic M61 parity-check rows `L_r[0..=t]` for `client_xs[t + 1 + r]` (non-empty when `e > 0`).
    client_check_rows: Vec<Vec<u64>>,
    seq: u64,
    audit: ByzantineAudit,
}

#[inline(always)]
fn holder_mask(hs: &[usize]) -> u64 {
    hs.iter().fold(0u64, |m, &h| m | (1u64 << h))
}

impl OpenEngine {
    fn new(
        committee: Committee,
        faults: FaultPlan,
        fault_rng: DetRng,
        verifier_rng: DetRng,
        mut keys_rng: DetRng,
    ) -> Result<Self, String> {
        let n = committee.n;
        let flags = |set: &[usize]| {
            let mut v = vec![false; n];
            for &h in set {
                v[h] = true;
            }
            v
        };
        let mut session_id = [0u8; 32];
        keys_rng.fill_bytes(&mut session_id);
        let seeds = (0..n)
            .map(|_| {
                let mut seed = [0u8; SECRET_KEY_LEN];
                keys_rng.fill_bytes(&mut seed);
                seed
            })
            .collect();
        let holders = SimulatedCommittee::derive(0, seeds, |h| committee.vendors[h], ROLE_FOUNTAIN_HOLDER)
            .map_err(|e| format!("holder directory: {e}"))?;

        let dead = flags(&faults.dead);
        let client_need = committee.quorum(committee.e);
        let client_holders: Vec<usize> = (0..n).filter(|&h| !dead[h]).take(client_need).collect();
        let client_xs: Vec<u64> = client_holders.iter().map(|&h| (h + 1) as u64).collect();
        let t1 = committee.t + 1;
        let client_lambda = lagrange_at_zero(&client_xs[..t1], M61);
        let mut client_check_rows = Vec::new();
        if client_xs.len() > t1 {
            let base_xs = &client_xs[..t1];
            let base_bary = barycentric_weights_mod(base_xs, M61);
            for &x_chk in &client_xs[t1..] {
                let diffs: Vec<u64> = base_xs.iter().map(|&xi| fast_m61_sub(x_chk, xi)).collect();
                let inv_diffs = mod_batch_inv(&diffs, M61);
                let mut prod = 1u64;
                for &d in &diffs {
                    prod = fast_m61_mul(prod, d);
                }
                let mut row = Vec::with_capacity(t1);
                let mut den = 0u64;
                let mut terms = Vec::with_capacity(t1);
                for j in 0..t1 {
                    let term = fast_m61_mul(base_bary[j], inv_diffs[j]);
                    den = fast_m61_add(den, term);
                    terms.push(term);
                }
                let den_inv = m61_inv(den);
                for term in terms {
                    row.push(fast_m61_mul(term, den_inv));
                }
                let _ = prod;
                client_check_rows.push(row);
            }
        }
        Ok(Self {
            gf: Gf2k::for_holders(n),
            session_id,
            holder_keys: holders.keys,
            holder_directory: holders.directory,
            holder_roster: holders.roster,
            slow: flags(&faults.slow),
            liar: flags(&faults.liars),
            evicted: vec![false; n],
            dead,
            committee,
            faults,
            fault_rng,
            verifier_rng,
            prime_cache: HashMap::new(),
            bin_cache: HashMap::new(),
            client_holders,
            client_xs,
            client_lambda,
            client_check_rows,
            seq: 0,
            audit: ByzantineAudit::default(),
        })
    }

    /// Fastest `t + 1 + 2 e_live` live, non-evicted holders in sorted order.
    fn select_quorum(&mut self) -> Vec<usize> {
        let n = self.committee.n;
        let evicted = self.evicted.iter().filter(|&&v| v).count();
        let need = self.committee.quorum(self.committee.e.saturating_sub(evicted));
        let mut live = [0usize; MAX_HOLDERS];
        let mut nlive = 0usize;
        for h in 0..n {
            if !self.dead[h] && !self.evicted[h] {
                live[nlive] = h;
                nlive += 1;
            }
        }
        assert!(nlive >= need, "live holders {nlive} < quorum {need}");
        if !self.faults.is_active() {
            return live[..need].to_vec();
        }
        let mut arr = [(0u64, 0usize); MAX_HOLDERS];
        for i in 0..nlive {
            let h = live[i];
            let base = 1000u64.wrapping_add(self.fault_rng.below(500));
            arr[i] = (if self.slow[h] { base.wrapping_mul(10) } else { base }, h);
        }
        let slice = &mut arr[..nlive];
        slice.sort_unstable();
        self.audit.hedged_latency_us += slice[need - 1].0;
        self.audit.wait_all_latency_us += slice[nlive - 1].0;
        self.audit.stragglers_skipped += (nlive - need) as u64;
        self.audit.dead_skipped += self.faults.dead.len() as u64;
        let mut quorum: Vec<usize> = slice[..need].iter().map(|&(_, h)| h).collect();
        quorum.sort_unstable();
        quorum
    }

    /// Whether holder `h` corrupts this value.
    #[inline(always)]
    fn lies(&mut self, h: usize, kind: OpenKind) -> bool {
        self.liar[h]
            && (self.faults.lie_kinds & kind.bit()) != 0
            && self.fault_rng.below(1000) < self.faults.lie_per_mille as u64
    }

    fn sign_attestation(
        &self,
        holder: usize,
        kind: OpenKind,
        field_modulus: u64,
        gf2_k: u8,
        batch_len: usize,
        value_index: usize,
        leaf_words: Vec<u64>,
        leaves: Vec<[u8; 32]>,
    ) -> SignedShareAttestation {
        let (batch_root, merkle_proof) = build_merkle_proof(leaves, value_index);
        let digest = batch_attestation_message(
            &self.session_id,
            self.seq,
            kind,
            field_modulus,
            gf2_k,
            batch_len as u64,
            holder,
            &batch_root,
        );
        let stmt = self
            .holder_roster
            .statement(holder, FraudKind::OffCodewordShare, &self.session_id, self.seq, digest)
            .expect("holder in roster");
        SignedShareAttestation {
            holder,
            leaf_words,
            batch_root,
            merkle_proof,
            signature: stmt.sign(&self.holder_keys[holder]).0.to_vec(),
        }
    }

    fn needs_receipt(&self, h: usize, kind: OpenKind) -> bool {
        !self.audit.slash_receipts.iter().any(|r| r.holder == h && r.kind == kind)
    }

    fn record_blame(&mut self, h: usize, receipt: Option<SlashReceipt>) {
        if let Err(pos) = self.audit.blamed_holders.binary_search(&h) {
            self.audit.blamed_holders.insert(pos, h);
        }
        if let Some(r) = receipt {
            self.audit.slash_receipts.push(r);
        }
        if self.faults.evict_blamed && !self.evicted[h] {
            self.evicted[h] = true;
            if let Err(pos) = self.audit.evicted.binary_search(&h) {
                self.audit.evicted.insert(pos, h);
            }
        }
    }

    fn begin(&mut self, values: usize) -> Vec<usize> {
        self.seq += 1;
        self.audit.openings += 1;
        self.audit.values_opened += values as u64;
        self.select_quorum()
    }

    fn prime_quorum(&mut self, q: u64, holders: Vec<usize>) -> PrimeQuorum {
        let key = (q, holder_mask(&holders));
        let t = self.committee.t;
        let basis = if let Some(b) = self.prime_cache.get(&key) {
            b.clone()
        } else {
            let b = Rc::new(PrimeBasis::new(q, t, holders));
            self.prime_cache.insert(key, b.clone());
            b
        };
        PrimeQuorum::from_basis(q, t, basis, &mut self.verifier_rng)
    }

    /// Robustly open values whose holder lanes are read through `lane(value, holder)`.
    fn open_prime(&mut self, kind: OpenKind, q: u64, count: usize, lane: impl Fn(usize, usize) -> u64) -> Vec<u64> {
        if count == 0 {
            return Vec::new();
        }
        let holders = self.begin(count);
        let mut pq = self.prime_quorum(q, holders);
        if pq.nprobes > 0 {
            self.audit.checked_openings += 1;
        }
        let mut any_liar = pq.basis.holders.iter().any(|&h| self.liar[h]);

        // Ultra-fast clean M61 path (zero heap scratch, stack ys, wrapping u128 dot + single fold).
        if q == M61 && !any_liar {
            let t1 = pq.t + 1;
            let m = pq.basis.holders.len();
            if pq.nprobes == 0 {
                let hs = &pq.basis.holders;
                let lam = &pq.basis.lambda;
                let mut out = Vec::with_capacity(count);
                for vi in 0..count {
                    let mut acc = 0u128;
                    for j in 0..t1 {
                        acc = acc.wrapping_add((lam[j] as u128).wrapping_mul(lane(vi, hs[j]) as u128));
                    }
                    out.push(fast_m61_reduce128(acc));
                }
                return out;
            }
            let mut out = Vec::with_capacity(count);
            let mut ys = [0u64; MAX_HOLDERS];
            let mut erased: Vec<usize> = Vec::new();
            for vi in 0..count {
                let m_cur = pq.basis.holders.len();
                for j in 0..m_cur {
                    ys[j] = lane(vi, pq.basis.holders[j]);
                }
                self.audit.erased_responses += erased.len() as u64;
                let (v, fix) = pq.decode_m61(&ys);
                if let Some((poly, liars)) = fix {
                    self.handle_prime_liars(kind, M61, count, vi, &lane, &pq, &ys[..m_cur], &poly, &liars, &mut erased);
                    let rest: Vec<usize> = pq.basis.holders.iter().copied().filter(|h| !erased.contains(h)).collect();
                    pq = self.prime_quorum(M61, rest);
                }
                out.push(v);
            }
            let _ = m;
            return out;
        }

        if pq.nprobes == 0 && !any_liar {
            let hs = &pq.basis.holders;
            let lam = &pq.basis.lambda;
            return (0..count)
                .map(|vi| {
                    hs.iter().zip(lam).fold(0u64, |acc, (&h, &l)| {
                        mod_add(acc, mod_mul(l, lane(vi, h) % q, q), q)
                    })
                })
                .collect();
        }

        let mut erased: Vec<usize> = Vec::new();
        let mut out = Vec::with_capacity(count);
        let mut ys = [0u64; MAX_HOLDERS];
        for vi in 0..count {
            let m = pq.basis.holders.len();
            for j in 0..m {
                let h = pq.basis.holders[j];
                let raw = lane(vi, h);
                let mut y = if q == M61 { raw } else { raw % q };
                if any_liar && self.lies(h, kind) {
                    let delta = 1u64.wrapping_add(self.fault_rng.below(q - 1));
                    y = if q == M61 { fast_m61_add(y, delta) } else { mod_add(y, delta, q) };
                    self.audit.lies_injected += 1;
                    self.audit.lies_by_kind[kind as usize] += 1;
                }
                ys[j] = y;
            }
            self.audit.erased_responses += erased.len() as u64;
            let (v, fix) = if q == M61 { pq.decode_m61(&ys) } else { pq.decode_gen(&ys[..m]) };
            if let Some((poly, liars)) = fix {
                self.handle_prime_liars(kind, q, count, vi, &lane, &pq, &ys[..m], &poly, &liars, &mut erased);
                let rest: Vec<usize> = pq.basis.holders.iter().copied().filter(|h| !erased.contains(h)).collect();
                any_liar = rest.iter().any(|&h| self.liar[h]);
                pq = self.prime_quorum(q, rest);
            }
            out.push(v);
        }
        out
    }

    #[cold]
    #[allow(clippy::too_many_arguments)]
    fn handle_prime_liars(
        &mut self,
        kind: OpenKind,
        q: u64,
        count: usize,
        vi: usize,
        lane: &impl Fn(usize, usize) -> u64,
        pq: &PrimeQuorum,
        ys: &[u64],
        poly: &[u64],
        liars: &[usize],
        erased: &mut Vec<usize>,
    ) {
        self.audit.values_corrected += 1;
        self.audit.corrected_by_kind[kind as usize] += 1;
        let any_receipt = liars.iter().any(|&pos| self.needs_receipt(pq.basis.holders[pos], kind));
        let corroborators = if any_receipt {
            let evicted_cnt = self.evicted.iter().filter(|&&v| v).count();
            let need_corrs = SlashReceipt::min_corroborators(&self.committee, evicted_cnt);
            let mut corrs = Vec::with_capacity(need_corrs);
            let mut seen_mask = 0u64;
            for &pos in liars {
                seen_mask |= 1u64 << pq.basis.holders[pos];
            }
            for (pos, &h) in pq.basis.holders.iter().enumerate() {
                if liars.contains(&pos) {
                    continue;
                }
                if corrs.len() >= need_corrs {
                    break;
                }
                seen_mask |= 1u64 << h;
                let leaves: Vec<[u8; 32]> = (0..count)
                    .map(|j| {
                        let v = if j == vi {
                            ys[pos]
                        } else {
                            let r = lane(j, h);
                            if q == M61 { r } else { r % q }
                        };
                        merkle_leaf_hash(j as u64, &[v])
                    })
                    .collect();
                corrs.push(self.sign_attestation(h, kind, q, 0, count, vi, vec![ys[pos]], leaves));
            }
            // On the cold fraud-proof path, if the fast hedged quorum had fewer than `2*t + 1`
            // agreeing responders (e.g. `2` liars inside an 8-holder quorum for `(3, 13, 2)`),
            // pull additional live non-evicted committee holders whose shares lie on `poly`.
            if corrs.len() < need_corrs {
                for h in 0..self.committee.n {
                    if corrs.len() >= need_corrs {
                        break;
                    }
                    if (seen_mask & (1u64 << h)) != 0 || self.dead[h] || self.evicted[h] || self.liar[h] {
                        continue;
                    }
                    let y_h = {
                        let r = lane(vi, h);
                        if q == M61 { r } else { r % q }
                    };
                    let want_h = share_fountain::packed_pss::poly_eval_mod(poly, (h + 1) as u64, q);
                    if y_h != want_h {
                        continue;
                    }
                    seen_mask |= 1u64 << h;
                    let leaves: Vec<[u8; 32]> = (0..count)
                        .map(|j| {
                            let r = lane(j, h);
                            let v = if q == M61 { r } else { r % q };
                            merkle_leaf_hash(j as u64, &[v])
                        })
                        .collect();
                    corrs.push(self.sign_attestation(h, kind, q, 0, count, vi, vec![y_h], leaves));
                }
            }
            (corrs.len() >= need_corrs).then_some(corrs)
        } else {
            None
        };

        for &pos in liars {
            let h = pq.basis.holders[pos];
            let receipt = if self.needs_receipt(h, kind) {
                corroborators.as_ref().map(|corrs| {
                    let expected = share_fountain::packed_pss::poly_eval_mod(poly, pq.basis.xs[pos], q);
                    let leaves: Vec<[u8; 32]> = (0..count)
                        .map(|j| {
                            let v = if j == vi {
                                ys[pos]
                            } else {
                                let r = lane(j, h);
                                if q == M61 { r } else { r % q }
                            };
                            merkle_leaf_hash(j as u64, &[v])
                        })
                        .collect();
                    let liar_att = self.sign_attestation(h, kind, q, 0, count, vi, vec![ys[pos]], leaves);
                    let mut r = SlashReceipt {
                        holder: h,
                        kind,
                        session_id: self.session_id,
                        opening_seq: self.seq,
                        value_index: vi as u64,
                        field_modulus: q,
                        gf2_k: 0,
                        bit_lane: 0,
                        batch_len: count as u64,
                        sent: ys[pos],
                        expected,
                        liar_attestation: liar_att,
                        corroborators: corrs.clone(),
                        digest: [0u8; 32],
                    };
                    r.digest = r.compute_digest();
                    r
                })
            } else {
                None
            };
            self.record_blame(h, receipt);
            erased.push(h);
        }
    }

    fn bin_quorum(&mut self, holders: Vec<usize>) -> Rc<BinQuorum> {
        let key = holder_mask(&holders) ^ ((holders.len() as u64) << 56) ^ ((holders[0] as u64) << 48);
        if let Some(bq) = self.bin_cache.get(&key) {
            if bq.holders == holders {
                return bq.clone();
            }
        }
        let bq = Rc::new(BinQuorum::new(&self.gf, self.committee.t, holders));
        self.bin_cache.insert(key, bq.clone());
        bq
    }

    /// Recover a single corrupted 64-lane packed word using at most `e` stack-allocated `GF(2^k)` BW solves
    /// instead of 64, emit signed Merkle `SlashReceipt`s on first catch per `(holder, kind)`, and return
    /// `(decoded_plane0_word, shrunk_bq)`.
    #[cold]
    #[allow(clippy::too_many_arguments)]
    fn recover_bin_word(
        &mut self,
        kind: OpenKind,
        parts: &[&BitWords],
        total_len: usize,
        global_vi: usize,
        bq: &BinQuorum,
        ys_word: &[u64],
        initial_bad: u64,
        erased: &mut Vec<usize>,
    ) -> (u64, Rc<BinQuorum>) {
        self.audit.values_corrected += 1;
        self.audit.corrected_by_kind[kind as usize] += 1;
        let k = self.gf.k as usize;
        let t = self.committee.t;
        let m = bq.holders.len();
        let mut found_liars: Vec<(usize, u8, u64, u64)> = Vec::new();
        let mut cur_bad = initial_bad;
        let mut rest_ys = [0u64; MAX_HOLDERS * 8];
        let mut lane_ys = [0u8; MAX_HOLDERS];

        let build_leaves_for_holder = |h: usize, pos: usize| -> Vec<[u8; 32]> {
            let mut leaves = Vec::with_capacity(total_len);
            let mut pw = [0u64; 8];
            let mut g_idx = 0usize;
            for part in parts {
                let plen = part.len();
                for wj in 0..plen {
                    if g_idx == global_vi {
                        pw[..k].copy_from_slice(&ys_word[pos * k..(pos + 1) * k]);
                    } else {
                        for b in 0..k {
                            pw[b] = part.plane(h, b)[wj];
                        }
                    }
                    leaves.push(merkle_leaf_hash(g_idx as u64, &pw[..k]));
                    g_idx += 1;
                }
            }
            leaves
        };

        loop {
            let lane = cur_bad.trailing_zeros();
            for j in 0..m {
                let mut elem = 0u8;
                let base = j * k;
                for b in 0..k {
                    elem |= (((ys_word[base + b] >> lane) & 1) as u8) << b;
                }
                lane_ys[j] = elem;
            }
            let (poly, poly_len, liars, nliars) = gf_berlekamp_welch_stack(&self.gf, &bq.xs, &lane_ys[..m], t)
                .expect("bit opening exceeded the committee's correction radius (configuration invariant broken)");
            for &pos in &liars[..nliars] {
                if !found_liars.iter().any(|l| l.0 == pos) {
                    let expected = self.gf.poly_eval(&poly[..poly_len], bq.xs[pos]) as u64;
                    found_liars.push((pos, lane as u8, lane_ys[pos] as u64, expected));
                }
            }
            let rest_holders: Vec<usize> = bq
                .holders
                .iter()
                .enumerate()
                .filter_map(|(pos, &h)| (!found_liars.iter().any(|l| l.0 == pos)).then_some(h))
                .collect();
            let cand_bq = self.bin_quorum(rest_holders);
            let mut rpos = 0usize;
            for pos in 0..m {
                if found_liars.iter().any(|l| l.0 == pos) {
                    continue;
                }
                rest_ys[rpos * k..(rpos + 1) * k].copy_from_slice(&ys_word[pos * k..(pos + 1) * k]);
                rpos += 1;
            }
            let next_bad = cand_bq.check_word_bad(&rest_ys[..rpos * k]);
            if next_bad == 0 {
                let value = cand_bq.reconstruct_word_p0(&rest_ys[..rpos * k]);
                let any_receipt = found_liars.iter().any(|&(pos, _, _, _)| self.needs_receipt(bq.holders[pos], kind));
                let corroborators = if any_receipt {
                    let evicted_cnt = self.evicted.iter().filter(|&&v| v).count();
                    let need_corrs = SlashReceipt::min_corroborators(&self.committee, evicted_cnt);
                    let mut corrs = Vec::with_capacity(need_corrs);
                    let mut seen_mask = 0u64;
                    for &(pos, _, _, _) in &found_liars {
                        seen_mask |= 1u64 << bq.holders[pos];
                    }
                    let mut honest_base: Vec<(usize, Vec<u64>)> = Vec::with_capacity(t + 1);
                    for (pos, &h) in bq.holders.iter().enumerate() {
                        if found_liars.iter().any(|l| l.0 == pos) {
                            continue;
                        }
                        let lw = ys_word[pos * k..(pos + 1) * k].to_vec();
                        if honest_base.len() < t + 1 {
                            honest_base.push((h, lw.clone()));
                        }
                        if corrs.len() >= need_corrs {
                            continue;
                        }
                        seen_mask |= 1u64 << h;
                        let leaves = build_leaves_for_holder(h, pos);
                        corrs.push(self.sign_attestation(
                            h,
                            kind,
                            0,
                            k as u8,
                            total_len,
                            global_vi,
                            lw,
                            leaves,
                        ));
                    }
                    // On the cold fraud-proof path, pull extra live non-evicted committee holders
                    // whose shares agree with the interpolated degree-t polynomials across all
                    // caught bit lanes until we reach `max(2*t + 1, t + 1 + e_live)` corroborators.
                    if corrs.len() < need_corrs && honest_base.len() == t + 1 {
                        let base_xs: Vec<u8> = honest_base.iter().map(|&(bh, _)| (bh + 1) as u8).collect();
                        let bary: Vec<u8> = (0..=t)
                            .map(|j| {
                                self.gf.inv(
                                    (0..=t)
                                        .filter(|&i| i != j)
                                        .fold(1u8, |acc, i| self.gf.mul(acc, base_xs[j] ^ base_xs[i])),
                                )
                            })
                            .collect();
                        let eval_lane = |lane_idx: u8, x: u8| -> u8 {
                            let mut num = 0u8;
                            let mut den = 0u8;
                            for j in 0..=t {
                                let yj = (0..k).fold(0u8, |a, b| {
                                    a | ((((honest_base[j].1[b] >> lane_idx as u32) & 1) as u8) << b)
                                });
                                let term = self.gf.mul(bary[j], self.gf.inv(x ^ base_xs[j]));
                                den ^= term;
                                num ^= self.gf.mul(term, yj);
                            }
                            self.gf.mul(num, self.gf.inv(den))
                        };
                        for h in 0..self.committee.n {
                            if corrs.len() >= need_corrs {
                                break;
                            }
                            if (seen_mask & (1u64 << h)) != 0 || self.dead[h] || self.evicted[h] || self.liar[h] {
                                continue;
                            }
                            let mut leaves = Vec::with_capacity(total_len);
                            let mut pw = [0u64; 8];
                            let mut leaf_at_vi = vec![0u64; k];
                            let mut g_idx = 0usize;
                            for part in parts {
                                let plen = part.len();
                                for wj in 0..plen {
                                    for b in 0..k {
                                        pw[b] = part.plane(h, b)[wj];
                                    }
                                    if g_idx == global_vi {
                                        leaf_at_vi.copy_from_slice(&pw[..k]);
                                    }
                                    leaves.push(merkle_leaf_hash(g_idx as u64, &pw[..k]));
                                    g_idx += 1;
                                }
                            }
                            let x_h = (h + 1) as u8;
                            let all_match = found_liars.iter().all(|&(_, bit_lane, _, _)| {
                                let got = (0..k).fold(0u8, |a, b| {
                                    a | ((((leaf_at_vi[b] >> bit_lane as u32) & 1) as u8) << b)
                                });
                                got == eval_lane(bit_lane, x_h)
                            });
                            if !all_match {
                                continue;
                            }
                            seen_mask |= 1u64 << h;
                            corrs.push(self.sign_attestation(
                                h,
                                kind,
                                0,
                                k as u8,
                                total_len,
                                global_vi,
                                leaf_at_vi,
                                leaves,
                            ));
                        }
                    }
                    (corrs.len() >= need_corrs).then_some(corrs)
                } else {
                    None
                };

                for &(pos, bit_lane, sent, expected) in &found_liars {
                    let h = bq.holders[pos];
                    let receipt = if self.needs_receipt(h, kind) {
                        corroborators.as_ref().map(|corrs| {
                            let leaves = build_leaves_for_holder(h, pos);
                            let liar_att = self.sign_attestation(
                                h,
                                kind,
                                0,
                                k as u8,
                                total_len,
                                global_vi,
                                ys_word[pos * k..(pos + 1) * k].to_vec(),
                                leaves,
                            );
                            let mut r = SlashReceipt {
                                holder: h,
                                kind,
                                session_id: self.session_id,
                                opening_seq: self.seq,
                                value_index: global_vi as u64,
                                field_modulus: 0,
                                gf2_k: k as u8,
                                bit_lane,
                                batch_len: total_len as u64,
                                sent,
                                expected,
                                liar_attestation: liar_att,
                                corroborators: corrs.clone(),
                                digest: [0u8; 32],
                            };
                            r.digest = r.compute_digest();
                            r
                        })
                    } else {
                        None
                    };
                    self.record_blame(h, receipt);
                    erased.push(h);
                }
                return (value, cand_bq);
            }
            cur_bad = next_bad;
        }
    }

    /// Robustly open a multi-part sequence of packed bit words as ONE logical batch without `BitWords::concat`.
    fn open_bits_parts(&mut self, kind: OpenKind, parts: &[&BitWords]) -> Vec<u64> {
        let total: usize = parts.iter().map(|p| p.len()).sum();
        if total == 0 {
            return Vec::new();
        }
        let k = self.gf.k as usize;
        let mut bq = {
            let holders = self.begin(total);
            self.bin_quorum(holders)
        };
        if bq.num_checks > 0 {
            self.audit.checked_openings += 1;
        }
        let mut any_liar = bq.holders.iter().any(|&h| self.liar[h]);
        let mut out = vec![0u64; total];
        let mut bad_tile = [0u64; BIN_TILE];

        if bq.num_checks == 0 && !any_liar {
            let mut g_off = 0usize;
            for words in parts {
                let plen = words.len();
                let mut w0 = 0usize;
                while w0 < plen {
                    let tile_len = (plen - w0).min(BIN_TILE);
                    bq.reconstruct_tile_p0(words, w0, tile_len, &mut out[g_off + w0..g_off + w0 + tile_len]);
                    w0 += tile_len;
                }
                g_off += plen;
            }
            return out;
        }

        let mut erased: Vec<usize> = Vec::new();
        let mut ys_word = [0u64; MAX_HOLDERS * 8];
        let mut g_off = 0usize;
        for words in parts {
            let plen = words.len();
            let mut w0 = 0usize;
            while w0 < plen {
                let tile_end = (w0 + BIN_TILE).min(plen);
                let mut hit_word: Option<(usize, u32)> = None;
                if any_liar {
                    for w in w0..tile_end {
                        let mut hit_mask = 0u32;
                        for (pos, &h) in bq.holders.iter().enumerate() {
                            if self.lies(h, kind) {
                                hit_mask |= 1u32 << pos;
                            }
                        }
                        if hit_mask != 0 {
                            hit_word = Some((w, hit_mask));
                            break;
                        }
                    }
                }
                let clean_end = hit_word.map_or(tile_end, |(w, _)| w);
                if clean_end > w0 {
                    let span = clean_end - w0;
                    let prev_erased = erased.len();
                    let any_bad = bq.check_tile(words, w0, span, &mut bad_tile);
                    if any_bad == 0 {
                        self.audit.erased_responses += (prev_erased * span) as u64;
                        bq.reconstruct_tile_p0(words, w0, span, &mut out[g_off + w0..g_off + clean_end]);
                        w0 = clean_end;
                    } else {
                        let rel = (0..span).find(|&i| bad_tile[i] != 0).unwrap();
                        self.audit.erased_responses += (prev_erased * (rel + 1)) as u64;
                        if rel > 0 {
                            bq.reconstruct_tile_p0(words, w0, rel, &mut out[g_off + w0..g_off + w0 + rel]);
                        }
                        let vi = w0 + rel;
                        let m = bq.holders.len();
                        for (pos, &h) in bq.holders.iter().enumerate() {
                            for b in 0..k {
                                ys_word[pos * k + b] = words.plane(h, b)[vi];
                            }
                        }
                        let cur_bq = bq.clone();
                        let (val, next_bq) = self.recover_bin_word(
                            kind,
                            parts,
                            total,
                            g_off + vi,
                            &cur_bq,
                            &ys_word[..m * k],
                            bad_tile[rel],
                            &mut erased,
                        );
                        out[g_off + vi] = val;
                        bq = next_bq;
                        any_liar = bq.holders.iter().any(|&h| self.liar[h]);
                        w0 = vi + 1;
                        continue;
                    }
                }

                if let Some((vi, hit_mask)) = hit_word {
                    let m = bq.holders.len();
                    for (pos, &h) in bq.holders.iter().enumerate() {
                        let base = pos * k;
                        for b in 0..k {
                            ys_word[base + b] = words.plane(h, b)[vi];
                        }
                        if (hit_mask & (1u32 << pos)) != 0 {
                            for b in 0..k {
                                ys_word[base + b] ^= self.fault_rng.next_u64();
                            }
                            self.audit.lies_injected += 1;
                            self.audit.lies_by_kind[kind as usize] += 1;
                        }
                    }
                    self.audit.erased_responses += erased.len() as u64;
                    let bad = bq.check_word_bad(&ys_word[..m * k]);
                    if bad != 0 {
                        let cur_bq = bq.clone();
                        let (val, next_bq) = self.recover_bin_word(
                            kind,
                            parts,
                            total,
                            g_off + vi,
                            &cur_bq,
                            &ys_word[..m * k],
                            bad,
                            &mut erased,
                        );
                        out[g_off + vi] = val;
                        bq = next_bq;
                        any_liar = bq.holders.iter().any(|&h| self.liar[h]);
                    } else {
                        out[g_off + vi] = bq.reconstruct_word_p0(&ys_word[..m * k]);
                    }
                    w0 = vi + 1;
                }
            }
            g_off += plen;
        }
        out
    }

    /// Client-boundary reconstruction of a stored `M61` share. When `e > 0`, verifies consistency across
    /// `t + 1 + 2 e` non-dead holders and recovers via Berlekamp-Welch if up to `e` stored lanes are corrupted.
    fn reconstruct_client(&self, s: &Sh) -> u64 {
        let t1 = self.committee.t + 1;
        let m = self.client_holders.len();
        let mut ys = [0u64; MAX_HOLDERS];
        for j in 0..m {
            ys[j] = s.s[self.client_holders[j]];
        }
        if !self.client_check_rows.is_empty() {
            for (r, row) in self.client_check_rows.iter().enumerate() {
                let mut acc = 0u128;
                for j in 0..t1 {
                    acc = acc.wrapping_add((row[j] as u128).wrapping_mul(ys[j] as u128));
                }
                if fast_m61_reduce128(acc) != ys[t1 + r] {
                    let res = berlekamp_welch_decode_mod(&self.client_xs, &ys[..m], self.committee.t, M61)
                        .expect("client M61 reconstruction exceeded correction radius");
                    return res.poly[0];
                }
            }
        }
        let mut acc = 0u128;
        for j in 0..t1 {
            acc = acc.wrapping_add((self.client_lambda[j] as u128).wrapping_mul(ys[j] as u128));
        }
        fast_m61_reduce128(acc)
    }

    /// Client-boundary reconstruction of a stored `F_q` share, Byzantine-robust up to `e` corrupted lanes.
    fn reconstruct_client_mod_q(&self, s: &ShQ, q: u64) -> u64 {
        let t1 = self.committee.t + 1;
        let m = self.client_holders.len();
        let ys: Vec<u64> = self.client_holders.iter().map(|&h| s.lane(h) % q).collect();
        let xs = &self.client_xs;
        if m > t1 {
            let base_xs = &xs[..t1];
            let base_ys = &ys[..t1];
            let bary = barycentric_weights_mod(base_xs, q);
            for j in t1..m {
                if barycentric_eval_mod(base_xs, base_ys, &bary, xs[j], q) != ys[j] {
                    let res = berlekamp_welch_decode_mod(xs, &ys, self.committee.t, q)
                        .expect("client F_q reconstruction exceeded correction radius");
                    return res.poly[0];
                }
            }
        }
        mod_dot(&lagrange_at_zero(&xs[..t1], q), &ys[..t1], q)
    }
}

// =========================================================================================================
// Offline dealer (input-independent correlated randomness, Shamir-dealt to all N holders)
// =========================================================================================================

/// RAII lease releasing an offline matrix pad slot when the last [`MaskedMatrix`] referencing it drops.
struct PadLease {
    id: usize,
    freed: Rc<RefCell<Vec<usize>>>,
}

impl fmt::Debug for PadLease {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "PadLease({})", self.id)
    }
}

impl Drop for PadLease {
    fn drop(&mut self) {
        self.freed.borrow_mut().push(self.id);
    }
}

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
/// truncation pads, bit-decomposition masks, daBits, and matrix pads `R_M`). Never sees any online secret input.
struct OfflineDealer {
    rng: DetRng,
    n: usize,
    t: usize,
    gf: Gf2k,
    /// Flat `alpha_h^(j + 1)` over `M61`, indexed `h * t + j`.
    alpha_pows: Vec<u64>,
    /// Sparse dealing schedule over `GF(2^k)`: `deal_sched[h * k + b]` lists all `c_idx = j * k + p` (`j < t`,
    /// `p < k`) where bit `b` of `alpha_h^(j + 1) * x^p` is `1`.
    deal_sched: Vec<Vec<u16>>,
    /// Reusable tile coefficient buffer (`t * k * BIN_TILE` words) zeroized on drop.
    deal_coeffs: Vec<u64>,
    matrix_pads: Vec<Option<OfflineMatrixPad>>,
    free_pad_ids: Vec<usize>,
    freed_queue: Rc<RefCell<Vec<usize>>>,
}

impl Drop for OfflineDealer {
    fn drop(&mut self) {
        self.deal_coeffs.zeroize();
    }
}

impl OfflineDealer {
    fn new(rng: DetRng, c: &Committee) -> Self {
        let gf = Gf2k::for_holders(c.n);
        let k = gf.k as usize;
        let mut alpha_pows = Vec::with_capacity(c.n * c.t);
        for h in 0..c.n {
            let a = (h + 1) as u64;
            let mut p = a;
            for _ in 0..c.t {
                alpha_pows.push(p);
                p = fast_m61_mul(p, a);
            }
        }
        let mut deal_sched = Vec::with_capacity(c.n * k);
        for h in 0..c.n {
            let pow_cols: Vec<[u8; 8]> =
                (1..=c.t).map(|j| gf.cols(gf.pow((h + 1) as u8, j as u32))).collect();
            for b in 0..k {
                let mut srcs = Vec::new();
                for j in 0..c.t {
                    for p in 0..k {
                        if ((pow_cols[j][p] >> b) & 1) != 0 {
                            srcs.push((j * k + p) as u16);
                        }
                    }
                }
                deal_sched.push(srcs);
            }
        }
        Self {
            rng,
            n: c.n,
            t: c.t,
            gf,
            alpha_pows,
            deal_sched,
            deal_coeffs: vec![0u64; c.t * k * BIN_TILE],
            matrix_pads: Vec::new(),
            free_pad_ids: Vec::new(),
            freed_queue: Rc::new(RefCell::new(Vec::new())),
        }
    }

    fn reclaim_dropped_pads(&mut self) {
        let mut q = self.freed_queue.borrow_mut();
        for id in q.drain(..) {
            if self.matrix_pads[id].take().is_some() {
                self.free_pad_ids.push(id);
            }
        }
    }

    fn live_matrix_pad_count(&mut self) -> usize {
        self.reclaim_dropped_pads();
        self.matrix_pads.iter().filter(|slot| slot.is_some()).count()
    }

    /// Degree-`t` Shamir sharing of `v` over `M61` with coefficients from `rng`, written to `lanes[..n]`.
    #[inline(always)]
    fn share_into(rng: &mut DetRng, alpha_pows: &[u64], n: usize, t: usize, v: u64, lanes: &mut [u64]) {
        debug_assert!(v < M61);
        if t == 1 {
            let mut c = rng.m61();
            let mut acc = v;
            for lane in lanes.iter_mut().take(n) {
                acc = fast_m61_add(acc, c);
                *lane = acc;
            }
            c.zeroize();
            return;
        }
        let mut coeffs = [0u64; MAX_HOLDERS];
        for c in coeffs[..t].iter_mut() {
            *c = rng.m61();
        }
        for h in 0..n {
            let pows = &alpha_pows[h.wrapping_mul(t)..h.wrapping_mul(t).wrapping_add(t)];
            let mut acc = v as u128;
            for j in 0..t {
                acc = acc.wrapping_add((coeffs[j] as u128).wrapping_mul(pows[j] as u128));
            }
            lanes[h] = fast_m61_reduce128(acc);
        }
        coeffs[..t].zeroize();
    }

    #[inline(always)]
    fn share_with(rng: &mut DetRng, alpha_pows: &[u64], n: usize, t: usize, v: u64) -> Sh {
        let mut s = Sh { n: n as u8, s: [0u64; MAX_HOLDERS] };
        Self::share_into(rng, alpha_pows, n, t, v, &mut s.s);
        s
    }

    #[inline(always)]
    fn deal_u64(&mut self, v: u64) -> Sh {
        Self::share_with(&mut self.rng, &self.alpha_pows, self.n, self.t, v)
    }

    #[inline(always)]
    fn deal_into(&mut self, v: u64, lanes: &mut [u64]) {
        Self::share_into(&mut self.rng, &self.alpha_pows, self.n, self.t, v, lanes)
    }

    /// Degree-`t` Shamir sharing of `v mod q` over `F_q` (coefficients rejection-sampled uniform in `[0, q)`).
    fn deal_mod_q(&mut self, v: u64, q: u64) -> ShQ {
        let mut coeffs = [0u64; MAX_HOLDERS];
        for c in coeffs[..self.t].iter_mut() {
            *c = self.rng.below(q);
        }
        let v = v % q;
        let mut lanes = [0u64; MAX_HOLDERS];
        for h in 0..self.n {
            let x = (h + 1) as u64 % q;
            let mut hi = 0u64;
            for j in (0..self.t).rev() {
                hi = mod_mul(mod_add(hi, coeffs[j], q), x, q);
            }
            lanes[h] = mod_add(hi, v, q);
        }
        coeffs[..self.t].zeroize();
        ShQ::from_lanes(&lanes[..self.n])
    }

    /// Degree-`t` `GF(2^k)` sharings of packed words `vs` written into `out`, reusing `out`'s allocation.
    fn deal_bits_into(&mut self, vs: &[u64], out: &mut BitWords) {
        let words = vs.len();
        let k = self.gf.k as usize;
        let n = self.n;
        out.reset_shape(n, k, words);
        if words == 0 {
            return;
        }
        let tk = self.t * k;
        let mut acc = [0u64; BIN_TILE];
        let mut w0 = 0usize;
        let max_tile = words.min(BIN_TILE);
        while w0 < words {
            let tile_len = (words - w0).min(BIN_TILE);
            let w1 = w0 + tile_len;
            let cbuf = &mut self.deal_coeffs[..tk * tile_len];
            self.rng.fill_u64s(cbuf);
            for h in 0..n {
                for b in 0..k {
                    if b == 0 {
                        acc[..tile_len].copy_from_slice(&vs[w0..w1]);
                    } else {
                        acc[..tile_len].fill(0);
                    }
                    for &c_idx in &self.deal_sched[h * k + b] {
                        let base = (c_idx as usize).wrapping_mul(tile_len);
                        let src = &cbuf[base..base.wrapping_add(tile_len)];
                        for w in 0..tile_len {
                            acc[w] ^= src[w];
                        }
                    }
                    out.plane_mut(h, b)[w0..w1].copy_from_slice(&acc[..tile_len]);
                }
            }
            w0 = w1;
        }
        self.deal_coeffs[..tk * max_tile].zeroize();
    }

    /// Degree-`t` `GF(2^k)` sharings of packed words `vs` (plane 0) in bit-sliced SoA form.
    fn deal_bits(&mut self, vs: &[u64]) -> BitWords {
        let mut out = BitWords::empty();
        self.deal_bits_into(vs, &mut out);
        out
    }

    /// Deal `count` packed binary Beaver triples `(a, b, a & b)` into reusable `BitWords` scratch buffers.
    fn deal_and_triples_into(&mut self, count: usize, out_a: &mut BitWords, out_b: &mut BitWords, out_c: &mut BitWords) {
        let mut a = vec![0u64; count];
        let mut b = vec![0u64; count];
        self.rng.fill_u64s(&mut a);
        self.rng.fill_u64s(&mut b);
        let c: Vec<u64> = a.iter().zip(&b).map(|(&x, &y)| x & y).collect();
        self.deal_bits_into(&a, out_a);
        self.deal_bits_into(&b, out_b);
        self.deal_bits_into(&c, out_c);
        a.zeroize();
        b.zeroize();
    }

    fn register_matrix_pad(&mut self, rows: usize, cols: usize) -> (Rc<PadLease>, Vec<Sh>) {
        self.reclaim_dropped_pads();
        let len = rows * cols;
        let mut pad = Vec::with_capacity(len);
        let mut shares = Vec::with_capacity(len);
        for _ in 0..len {
            let r = self.rng.m61();
            pad.push(r);
            shares.push(self.deal_u64(r));
        }
        let id = if let Some(free_id) = self.free_pad_ids.pop() {
            self.matrix_pads[free_id] = Some(OfflineMatrixPad { cols, pad });
            free_id
        } else {
            let id = self.matrix_pads.len();
            self.matrix_pads.push(Some(OfflineMatrixPad { cols, pad }));
            id
        };
        let lease = Rc::new(PadLease { id, freed: self.freed_queue.clone() });
        (lease, shares)
    }

    fn deal_matrix_pad_product(&mut self, a: &MaskedMatrix, b: &MaskedMatrix) -> Vec<Sh> {
        assert!(
            Rc::ptr_eq(&a.pad_lease.freed, &self.freed_queue),
            "MaskedMatrix operand A belongs to a foreign MpcCtx offline dealer"
        );
        assert!(
            Rc::ptr_eq(&b.pad_lease.freed, &self.freed_queue),
            "MaskedMatrix operand B belongs to a foreign MpcCtx offline dealer"
        );
        let (m, k, n) = (a.rows, a.cols, b.cols);
        let pa = self.matrix_pads[a.pad_lease.id].as_ref().expect("live pad A");
        let pb = self.matrix_pads[b.pad_lease.id].as_ref().expect("live pad B");
        let mut c_vals = vec![0u64; m * n];
        if !b.transposed {
            // Cache-friendly i-p-j streaming over contiguous rows of pb.
            let mut row_acc = vec![0u128; n];
            for i in 0..m {
                row_acc.fill(0);
                for p in 0..k {
                    let ra = if a.transposed { pa.pad[p * pa.cols + i] } else { pa.pad[i * pa.cols + p] } as u128;
                    let pb_row = &pb.pad[p * pb.cols..p * pb.cols + n];
                    for j in 0..n {
                        row_acc[j] = row_acc[j].wrapping_add(ra.wrapping_mul(pb_row[j] as u128));
                    }
                    if (p & 31) == 31 {
                        for acc in &mut row_acc {
                            *acc = fast_m61_reduce128(*acc) as u128;
                        }
                    }
                }
                let dst = &mut c_vals[i * n..(i + 1) * n];
                for j in 0..n {
                    dst[j] = fast_m61_reduce128(row_acc[j]);
                }
            }
        } else {
            // b is transposed: pb row j is contiguous in p!
            for i in 0..m {
                for j in 0..n {
                    let pb_row = &pb.pad[j * pb.cols..j * pb.cols + k];
                    let mut acc = 0u128;
                    if !a.transposed {
                        let pa_row = &pa.pad[i * pa.cols..i * pa.cols + k];
                        for p in 0..k {
                            acc = acc.wrapping_add((pa_row[p] as u128).wrapping_mul(pb_row[p] as u128));
                            if (p & 31) == 31 {
                                acc = fast_m61_reduce128(acc) as u128;
                            }
                        }
                    } else {
                        for p in 0..k {
                            let ra = pa.pad[p * pa.cols + i] as u128;
                            acc = acc.wrapping_add(ra.wrapping_mul(pb_row[p] as u128));
                            if (p & 31) == 31 {
                                acc = fast_m61_reduce128(acc) as u128;
                            }
                        }
                    }
                    c_vals[i * n + j] = fast_m61_reduce128(acc);
                }
            }
        }
        let out: Vec<Sh> = c_vals.iter().map(|&v| self.deal_u64(v)).collect();
        c_vals.zeroize();
        out
    }

    /// A `FountainRng` keyed from this dealer's stream (for packed-Shamir dealing helpers in `share-fountain`).
    fn fountain_rng(&mut self) -> FountainRng {
        let mut seed = [0u8; 32];
        self.rng.fill_bytes(&mut seed);
        let r = FountainRng::from_seed_32(seed);
        seed.zeroize();
        r
    }
}

/// Shared-mask matrix Beaver handle for a secret matrix `M` (`rows x cols`).
///
/// Masking `M` once opens **only** the uniformly masked `opened = M - R_M (mod M61)` so every
/// subsequent left/right multiplication reuses `opened` without re-transmitting `M`.
/// Online structs NEVER store cleartext `R_M`: only an opaque RAII [`PadLease`] into the isolated
/// offline preprocessing dealer is retained so correlated `[R_A * R_B]` shares can be dealt on demand
/// and the cleartext pad is automatically reclaimed and zeroized when the last handle drops.
#[derive(Clone, Debug)]
pub struct MaskedMatrix {
    pub rows: usize,
    pub cols: usize,
    /// Shamir share of the random Beaver mask `[R_M]`.
    pub mask_share: Vec<Sh>,
    /// Publicly opened difference `Delta_M = M - R_M mod M61` (information-theoretically uniform).
    pub opened: Vec<u64>,
    pad_lease: Rc<PadLease>,
    transposed: bool,
}

impl MaskedMatrix {
    /// Local zero-round transpose of a masked matrix (`rows x cols -> cols x rows`).
    pub fn transpose(&self) -> Self {
        let mut mask_share = vec![Sh::default(); self.rows * self.cols];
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
            pad_lease: self.pad_lease.clone(),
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
/// - `beaver_mults`, `truncations`, `bit_decomp_calls`, `comm_bytes_per_party`: exact per-operation totals
///   (`comm_bytes_per_party` counts one `F_{M61}` element / one packed word plane-0 per holder broadcast).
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

/// `(t, N, e)` Shamir `M61` evaluator with cryptographic BLAKE3-256 CSPRNGs, an isolated offline preprocessing
/// dealer, a grief-repellent opening engine, and zero cleartext secret openings.
/// Reusable scratch `BitWords` buffers kept inside `MpcCtx` to avoid repeated kernel `mmap`/page-fault
/// churn across Kogge-Stone levels and large-batch binary ANDs.
struct BitScratch {
    a0: BitWords,
    b0: BitWords,
    c0: BitWords,
    a1: BitWords,
    b1: BitWords,
    c1: BitWords,
    mx0: BitWords,
    my0: BitWords,
    mx1: BitWords,
    my1: BitWords,
}

impl BitScratch {
    fn new() -> Self {
        Self {
            a0: BitWords::empty(),
            b0: BitWords::empty(),
            c0: BitWords::empty(),
            a1: BitWords::empty(),
            b1: BitWords::empty(),
            c1: BitWords::empty(),
            mx0: BitWords::empty(),
            my0: BitWords::empty(),
            mx1: BitWords::empty(),
            my1: BitWords::empty(),
        }
    }
}

pub struct MpcCtx {
    /// Client/caller CSPRNG stream (client input sharing; independent of the dealer and the engine).
    pub rng: DetRng,
    /// Isolated offline preprocessing dealer.
    offline: OfflineDealer,
    engine: OpenEngine,
    scratch: BitScratch,
    pub frac: u32,
    pub stats: MpcStats,
    /// Oblivious secret-shared overflow counter: incremented by `[x'_59 | x'_60]` inside EVERY
    /// `bit_decompose_m61` AND `trunc` call without opening any intermediate secret.
    overflow_count_sh: Sh,
}

impl MpcCtx {
    /// Deterministic seeded `(1, 3, 0)` `MpcCtx` for reproducible tests.
    pub fn new(seed: u64, frac: u32) -> Self {
        Self::from_master_rng(DetRng::new(seed), frac, Committee::three_party(), FaultPlan::default())
            .expect("three-party committee without faults is valid")
    }

    /// OS-entropy seeded `(1, 3, 0)` `MpcCtx` for live confidential execution.
    pub fn new_random(frac: u32) -> Result<Self, String> {
        Self::from_master_rng(DetRng::from_os_entropy()?, frac, Committee::three_party(), FaultPlan::default())
    }

    /// Deterministic seeded `MpcCtx` over an arbitrary `(t, N, e)` committee and fault plan.
    pub fn with_committee(seed: u64, frac: u32, committee: Committee, faults: FaultPlan) -> Result<Self, String> {
        Self::from_master_rng(DetRng::new(seed), frac, committee, faults)
    }

    /// OS-entropy seeded `MpcCtx` over an arbitrary `(t, N, e)` committee and fault plan.
    pub fn with_committee_random(frac: u32, committee: Committee, faults: FaultPlan) -> Result<Self, String> {
        Self::from_master_rng(DetRng::from_os_entropy()?, frac, committee, faults)
    }

    fn from_master_rng(master: DetRng, frac: u32, committee: Committee, faults: FaultPlan) -> Result<Self, String> {
        committee.validate()?;
        faults.validate(&committee)?;
        let client_rng = master.derive_substream(b"bonsai-lora/mpc/client/v2");
        let offline_rng = master.derive_substream(b"bonsai-lora/mpc/offline-dealer/v2");
        let verifier_rng = master.derive_substream(b"bonsai-lora/mpc/scrape-verifier/v2");
        let keys_rng = master.derive_substream(b"bonsai-lora/mpc/holder-keys/v1");
        let mut fault_rng = DetRng::new(faults.seed);
        fault_rng = fault_rng.derive_substream(b"bonsai-lora/mpc/fault-sim/v2");
        let offline = OfflineDealer::new(offline_rng, &committee);
        let engine = OpenEngine::new(committee, faults, fault_rng, verifier_rng, keys_rng)?;
        let mut ctx = Self { rng: client_rng, offline, engine, scratch: BitScratch::new(), frac, stats: MpcStats::default(), overflow_count_sh: Sh::default() };
        ctx.overflow_count_sh = ctx.share_int(0);
        Ok(ctx)
    }

    /// The `(t, N, e)` committee.
    pub fn committee(&self) -> &Committee {
        &self.engine.committee
    }

    /// Number of holders `N`.
    pub fn holders(&self) -> usize {
        self.engine.committee.n
    }

    /// Session identifier bound into every signed [`SlashReceipt`].
    pub fn session_id(&self) -> &[u8; 32] {
        &self.engine.session_id
    }

    /// Ed448 roster of all `N` committee holders for third-party [`SlashReceipt::verify`].
    pub fn holder_roster(&self) -> &HolderRoster {
        &self.engine.holder_roster
    }

    /// Epoch directory the holder roster is drawn from (every descriptor carries `ROLE_FOUNTAIN_HOLDER`).
    pub fn holder_directory(&self) -> &EpochDirectory {
        &self.engine.holder_directory
    }

    /// Number of currently live offline matrix pads retained inside `OfflineDealer` (reclaims dropped leases first).
    pub fn live_matrix_pad_count(&mut self) -> usize {
        self.offline.live_matrix_pad_count()
    }

    /// Byzantine / straggler accounting of every opening so far.
    pub fn byzantine_audit(&self) -> &ByzantineAudit {
        &self.engine.audit
    }

    /// Client-boundary audit helper: open the oblivious overflow counter after a step/test completes.
    pub fn audit_overflow_count(&self) -> u64 {
        self.open_u64(self.overflow_count_sh)
    }

    /// Shamir-share an exact signed integer (client input sharing).
    #[inline]
    pub fn share_int(&mut self, v: i128) -> Sh {
        OfflineDealer::share_with(&mut self.rng, &self.offline.alpha_pows, self.offline.n, self.offline.t, to_m61(v))
    }

    /// Share a real scalar quantized at `2^frac`.
    #[inline]
    pub fn share_f64(&mut self, x: f64, frac: u32) -> Sh {
        let q = (x * (1u64 << frac) as f64).round() as i128;
        self.share_int(q)
    }

    /// Client-side Shamir sharing of `v mod q` over `F_q` (prime `q`).
    pub fn share_mod_q(&mut self, v: u64, q: u64) -> ShQ {
        let mut coeffs = [0u64; MAX_HOLDERS];
        for c in coeffs[..self.offline.t].iter_mut() {
            *c = self.rng.below(q);
        }
        let v = v % q;
        let mut lanes = [0u64; MAX_HOLDERS];
        for h in 0..self.holders() {
            let x = (h + 1) as u64 % q;
            let mut hi = 0u64;
            for j in (0..self.offline.t).rev() {
                hi = mod_mul(mod_add(hi, coeffs[j], q), x, q);
            }
            lanes[h] = mod_add(hi, v, q);
        }
        coeffs[..self.offline.t].zeroize();
        ShQ::from_lanes(&lanes[..self.holders()])
    }

    /// Client-boundary reconstruction of an `F_q` share (Byzantine-robust up to `e` corrupted lanes when `e > 0`).
    pub fn open_mod_q_client(&self, s: &ShQ, q: u64) -> u64 {
        self.engine.reconstruct_client_mod_q(s, q)
    }

    /// Client-boundary reconstruction of a canonical `M61` field element (NEVER called on secrets inside MPC protocols!).
    #[inline]
    pub fn open_u64(&self, s: Sh) -> u64 {
        self.engine.reconstruct_client(&s)
    }

    /// Client-boundary reconstruction of a centered signed integer (for final output / test verification only).
    #[inline]
    pub fn open_raw(&self, s: Sh) -> i64 {
        from_m61(self.open_u64(s))
    }

    /// Client-boundary reconstruction of a real scalar at `2^frac` (for final output / test verification only).
    #[inline]
    pub fn open_f64(&self, s: Sh, frac: u32) -> f64 {
        self.open_raw(s) as f64 / ((1u64 << frac) as f64)
    }

    /// Robustly open a batch of **uniformly masked** values `x + r mod M61` (`r` a fresh one-time pad), each
    /// information-theoretically independent of `x`. One round for the whole batch.
    pub fn open_masked_batch(&mut self, kind: OpenKind, masked: &[Sh]) -> Vec<u64> {
        self.engine.open_prime(kind, M61, masked.len(), |i, h| masked[i].s[h])
    }

    /// Robustly open a batch of uniformly masked (or public-by-design, e.g. RLWE ciphertext) `F_q` values.
    pub fn open_mod_q_batch(&mut self, kind: OpenKind, q: u64, masked: &[ShQ]) -> Vec<u64> {
        assert!(q > MAX_HOLDERS as u64, "open_mod_q_batch: modulus {q} too small for {MAX_HOLDERS} evaluation points");
        self.engine.open_prime(kind, q, masked.len(), |i, h| masked[i].s[h])
    }

    #[inline(always)]
    pub fn add(a: Sh, b: Sh) -> Sh {
        Sh::zip(a, b, fast_m61_add)
    }

    #[inline(always)]
    pub fn sub(a: Sh, b: Sh) -> Sh {
        Sh::zip(a, b, fast_m61_sub)
    }

    #[inline(always)]
    pub fn neg(a: Sh) -> Sh {
        Sh::map(a, |v| fast_m61_sub(0, v))
    }

    #[inline(always)]
    pub fn mul_pub(a: Sh, c: u64) -> Sh {
        Sh::map(a, |v| fast_m61_mul(v, c))
    }

    /// Add a public constant (the constant polynomial: every holder lane).
    #[inline(always)]
    pub fn add_pub(a: Sh, c: u64) -> Sh {
        Sh::map(a, |v| fast_m61_add(v, c))
    }

    /// Share of a public constant `c` (zero communication).
    #[inline(always)]
    pub fn pub_const(c: u64) -> Sh {
        Sh::public(c)
    }

    /// Fast active-lane sum of a slice of shares (avoids repeated 264-byte copies).
    #[inline]
    pub(crate) fn sum_slice(xs: &[Sh], nh: usize) -> Sh {
        if xs.is_empty() {
            return Sh::public(0);
        }
        let mut acc = [0u128; MAX_HOLDERS];
        for (i, x) in xs.iter().enumerate() {
            for h in 0..nh {
                acc[h] = acc[h].wrapping_add(x.s[h] as u128);
            }
            if (i & 65535) == 65535 {
                for h in 0..nh {
                    acc[h] = fast_m61_reduce128(acc[h]) as u128;
                }
            }
        }
        let mut s = [0u64; MAX_HOLDERS];
        for h in 0..nh {
            s[h] = fast_m61_reduce128(acc[h]);
        }
        Sh { n: nh as u8, s }
    }

    // -----------------------------------------------------------------------------------------------------
    // Arithmetic Beaver products (scalar and batched)
    // -----------------------------------------------------------------------------------------------------

    /// Exact Beaver product of two `M61` shares (raw field product without truncation).
    #[inline]
    pub fn mul_raw(&mut self, x: Sh, y: Sh) -> Sh {
        self.mul_raw_slice(&[x], &[y])[0]
    }

    /// Batched elementwise Beaver product `z[i] = x[i] * y[i]`: ONE round for the whole batch, `16 B` per element.
    /// Opens ONLY the uniformly masked `d = x - a` and `e = y - b` (degree `t`, robustly decoded).
    pub fn mul_raw_slice(&mut self, x: &[Sh], y: &[Sh]) -> Vec<Sh> {
        assert_eq!(x.len(), y.len(), "mul_raw_slice length mismatch");
        if x.is_empty() {
            return Vec::new();
        }
        let (n, nh) = (x.len(), self.holders());
        let mut abc = vec![0u64; 3 * n * nh];
        let mut masked = vec![0u64; 2 * n * nh];
        for i in 0..n {
            let ra = self.offline.rng.m61();
            let rb = self.offline.rng.m61();
            let t = &mut abc[3 * i * nh..3 * (i + 1) * nh];
            self.offline.deal_into(ra, &mut t[..nh]);
            self.offline.deal_into(rb, &mut t[nh..2 * nh]);
            self.offline.deal_into(fast_m61_mul(ra, rb), &mut t[2 * nh..]);
            let m = &mut masked[2 * i * nh..2 * (i + 1) * nh];
            let xi = &x[i].s;
            let yi = &y[i].s;
            for h in 0..nh {
                m[h] = fast_m61_sub(xi[h], t[h]);
                m[nh + h] = fast_m61_sub(yi[h], t[nh + h]);
            }
        }
        let opened = self.engine.open_prime(OpenKind::Beaver, M61, 2 * n, |v, h| masked[v * nh + h]);
        let mut out = Vec::with_capacity(n);
        for i in 0..n {
            let (d, e) = (opened[2 * i], opened[2 * i + 1]);
            let de = fast_m61_mul(d, e);
            let t = &abc[3 * i * nh..3 * (i + 1) * nh];
            let mut z = Sh { n: nh as u8, s: [0u64; MAX_HOLDERS] };
            for h in 0..nh {
                let acc = (t[2 * nh + h] as u128)
                    .wrapping_add((t[nh + h] as u128).wrapping_mul(d as u128))
                    .wrapping_add((t[h] as u128).wrapping_mul(e as u128));
                z.s[h] = fast_m61_add(fast_m61_reduce128(acc), de);
            }
            out.push(z);
        }
        self.stats.beaver_mults += n as u64;
        self.stats.rounds += 1;
        self.stats.comm_bytes_per_party += 16 * n as u64;
        out
    }

    /// Batched Beaver inner products `out[g] = sum_{k=0..group_size} x[g*group_size + k] * y[g*group_size + k]`
    /// in ONE round without materializing `n_groups * group_size` intermediate [`Sh`] outputs.
    fn mul_raw_dot_groups(&mut self, x: &[Sh], y: &[Sh], group_size: usize) -> Vec<Sh> {
        assert_eq!(x.len(), y.len());
        assert!(group_size > 0 && x.len() % group_size == 0);
        let n = x.len();
        if n == 0 {
            return Vec::new();
        }
        let ng = n / group_size;
        let nh = self.holders();
        let mut abc = vec![0u64; 3 * n * nh];
        let mut masked = vec![0u64; 2 * n * nh];
        for i in 0..n {
            let ra = self.offline.rng.m61();
            let rb = self.offline.rng.m61();
            let t = &mut abc[3 * i * nh..3 * (i + 1) * nh];
            self.offline.deal_into(ra, &mut t[..nh]);
            self.offline.deal_into(rb, &mut t[nh..2 * nh]);
            self.offline.deal_into(fast_m61_mul(ra, rb), &mut t[2 * nh..]);
            let m = &mut masked[2 * i * nh..2 * (i + 1) * nh];
            let xi = &x[i].s;
            let yi = &y[i].s;
            for h in 0..nh {
                m[h] = fast_m61_sub(xi[h], t[h]);
                m[nh + h] = fast_m61_sub(yi[h], t[nh + h]);
            }
        }
        let opened = self.engine.open_prime(OpenKind::Beaver, M61, 2 * n, |v, h| masked[v * nh + h]);
        drop(masked);
        let mut out = Vec::with_capacity(ng);
        let mut acc_lanes = [0u128; MAX_HOLDERS];
        for g in 0..ng {
            acc_lanes[..nh].fill(0);
            let mut de_sum = 0u64;
            let base = g * group_size;
            for k in 0..group_size {
                let i = base + k;
                let (d, e) = (opened[2 * i], opened[2 * i + 1]);
                de_sum = fast_m61_add(de_sum, fast_m61_mul(d, e));
                let t = &abc[3 * i * nh..3 * (i + 1) * nh];
                for h in 0..nh {
                    acc_lanes[h] = acc_lanes[h]
                        .wrapping_add(t[2 * nh + h] as u128)
                        .wrapping_add((t[nh + h] as u128).wrapping_mul(d as u128))
                        .wrapping_add((t[h] as u128).wrapping_mul(e as u128));
                }
                if (k & 15) == 15 {
                    for h in 0..nh {
                        acc_lanes[h] = fast_m61_reduce128(acc_lanes[h]) as u128;
                    }
                }
            }
            let mut z = Sh { n: nh as u8, s: [0u64; MAX_HOLDERS] };
            for h in 0..nh {
                z.s[h] = fast_m61_add(fast_m61_reduce128(acc_lanes[h]), de_sum);
            }
            out.push(z);
        }
        self.stats.beaver_mults += n as u64;
        self.stats.rounds += 1;
        self.stats.comm_bytes_per_party += 16 * n as u64;
        out
    }

    // -----------------------------------------------------------------------------------------------------
    // Packed binary layer: GF(2^k) Shamir 64-lane words, batched binary Beaver AND, Kogge-Stone, daBit B2A
    // -----------------------------------------------------------------------------------------------------

    /// Fused single-pass Beaver binary reconstruction:
    /// `dst = (if xor_into { dst ^ } else { 0 }) (c ^ (b & d) ^ (a & e) ^ plane0(d & e))`.
    #[inline]
    fn beaver_bin_finish(dst: &mut BitWords, a: &BitWords, b: &BitWords, c: &BitWords, d: &[u64], e: &[u64], xor_into: bool) {
        let (nh, k, words) = (c.n, c.k, c.words);
        if !xor_into {
            dst.reset_shape(nh, k, words);
        }
        for h in 0..nh {
            for plane in 0..k {
                let base = (h * k + plane) * words;
                let dst_s = &mut dst.p[base..base + words];
                let a_s = &a.p[base..base + words];
                let b_s = &b.p[base..base + words];
                let c_s = &c.p[base..base + words];
                if plane == 0 {
                    if xor_into {
                        for w in 0..words {
                            let dw = d[w];
                            let ew = e[w];
                            dst_s[w] ^= c_s[w] ^ (b_s[w] & dw) ^ (a_s[w] & ew) ^ (dw & ew);
                        }
                    } else {
                        for w in 0..words {
                            let dw = d[w];
                            let ew = e[w];
                            dst_s[w] = c_s[w] ^ (b_s[w] & dw) ^ (a_s[w] & ew) ^ (dw & ew);
                        }
                    }
                } else if xor_into {
                    for w in 0..words {
                        dst_s[w] ^= c_s[w] ^ (b_s[w] & d[w]) ^ (a_s[w] & e[w]);
                    }
                } else {
                    for w in 0..words {
                        dst_s[w] = c_s[w] ^ (b_s[w] & d[w]) ^ (a_s[w] & e[w]);
                    }
                }
            }
        }
    }

    /// Binary Beaver AND of packed words (64 bit-ANDs per word) without round accounting, using persistent
    /// scratch buffers and zero-copy multi-part `open_bits_parts` (ZERO `BitWords::concat` allocation).
    fn and_words_inner(&mut self, x: &BitWords, y: &BitWords) -> BitWords {
        let n = x.len();
        assert_eq!(n, y.len(), "and_words length mismatch");
        self.offline.deal_and_triples_into(n, &mut self.scratch.a0, &mut self.scratch.b0, &mut self.scratch.c0);
        self.scratch.mx0.set_xor(x, &self.scratch.a0);
        self.scratch.my0.set_xor(y, &self.scratch.b0);
        let opened = self.engine.open_bits_parts(OpenKind::BinaryAnd, &[&self.scratch.mx0, &self.scratch.my0]);
        let (d, e) = opened.split_at(n);
        let mut out = BitWords::empty();
        Self::beaver_bin_finish(&mut out, &self.scratch.a0, &self.scratch.b0, &self.scratch.c0, d, e, false);
        self.stats.bin_and_words += n as u64;
        self.stats.comm_bytes_per_party += 16 * n as u64;
        out
    }

    /// Batched packed binary AND `z[i] = x[i] & y[i]`: ONE round for the whole batch.
    pub fn and_words(&mut self, x: &BitWords, y: &BitWords) -> BitWords {
        let z = self.and_words_inner(x, y);
        if !x.is_empty() {
            self.stats.rounds += 1;
        }
        z
    }

    /// Zero-allocation in-place parallel-prefix Kogge-Stone carry network over packed generate/propagate words
    /// of `width` lanes: reuses `self.scratch` across all levels with ZERO `concat`/`slice`/`shl` heap allocs!
    fn kogge_stone(&mut self, g: &mut BitWords, p: &mut BitWords, width: u32) {
        let n = g.len();
        if n == 0 {
            return;
        }
        let mut d = 1u32;
        while d < width {
            let last = 2 * d >= width;
            if last {
                self.offline.deal_and_triples_into(n, &mut self.scratch.a0, &mut self.scratch.b0, &mut self.scratch.c0);
                self.scratch.mx0.set_xor(p, &self.scratch.a0);
                self.scratch.my0.set_shl_xor(g, d, &self.scratch.b0);
                let opened = self.engine.open_bits_parts(OpenKind::BinaryAnd, &[&self.scratch.mx0, &self.scratch.my0]);
                let (d0, e0) = opened.split_at(n);
                Self::beaver_bin_finish(g, &self.scratch.a0, &self.scratch.b0, &self.scratch.c0, d0, e0, true);
                self.stats.bin_and_words += n as u64;
                self.stats.comm_bytes_per_party += 16 * n as u64;
                self.stats.rounds += 1;
            } else {
                self.offline.deal_and_triples_into(n, &mut self.scratch.a0, &mut self.scratch.b0, &mut self.scratch.c0);
                self.offline.deal_and_triples_into(n, &mut self.scratch.a1, &mut self.scratch.b1, &mut self.scratch.c1);
                self.scratch.mx0.set_xor(p, &self.scratch.a0);
                self.scratch.mx1.set_xor(p, &self.scratch.a1);
                self.scratch.my0.set_shl_xor(g, d, &self.scratch.b0);
                self.scratch.my1.set_shl_xor(p, d, &self.scratch.b1);
                let opened = self.engine.open_bits_parts(
                    OpenKind::BinaryAnd,
                    &[&self.scratch.mx0, &self.scratch.mx1, &self.scratch.my0, &self.scratch.my1],
                );
                let d0 = &opened[0..n];
                let d1 = &opened[n..2 * n];
                let e0 = &opened[2 * n..3 * n];
                let e1 = &opened[3 * n..4 * n];
                Self::beaver_bin_finish(g, &self.scratch.a0, &self.scratch.b0, &self.scratch.c0, d0, e0, true);
                Self::beaver_bin_finish(p, &self.scratch.a1, &self.scratch.b1, &self.scratch.c1, d1, e1, false);
                self.stats.bin_and_words += 2 * n as u64;
                self.stats.comm_bytes_per_party += 32 * n as u64;
                self.stats.rounds += 1;
            }
            d <<= 1;
        }
    }

    /// Open masked daBit words for all `groups` in ONE binary opening round and update B2A statistics,
    /// returning `(opened_words, offline_rho_words)` so callers can fuse linear contraction without
    /// materializing `64 * n` intermediate [`Sh`] values.
    fn b2a_open_raw(&mut self, groups: &[(&BitWords, u64)]) -> (Vec<u64>, Vec<u64>) {
        let total_words: usize = groups.iter().map(|(w, _)| w.len()).sum();
        let mut rhos = Vec::with_capacity(total_words);
        let mut masked_parts = Vec::with_capacity(groups.len());
        for &(words, mask) in groups {
            let mut rho = vec![0u64; words.len()];
            self.offline.rng.fill_u64s(&mut rho);
            for r in &mut rho {
                *r &= mask;
            }
            let mut rho_bin = self.offline.deal_bits(&rho);
            rho_bin.xor_assign(words);
            rho_bin.and_pub_assign(mask);
            masked_parts.push(rho_bin);
            rhos.extend_from_slice(&rho);
            rho.zeroize();
        }
        let opened = if rhos.is_empty() {
            Vec::new()
        } else {
            let refs: Vec<&BitWords> = masked_parts.iter().collect();
            self.engine.open_bits_parts(OpenKind::B2a, &refs)
        };
        for &(words, mask) in groups {
            let lanes = mask.count_ones() as u64;
            self.stats.b2a_bits += lanes * words.len() as u64;
            self.stats.comm_bytes_per_party += lanes.div_ceil(8) * words.len() as u64;
        }
        if groups.iter().any(|(w, m)| !w.is_empty() && *m != 0) {
            self.stats.rounds += 1;
        }
        (opened, rhos)
    }

    /// ONE round converting several groups of packed words (each with its own lane mask) to `M61` shares via
    /// daBits: each holder broadcasts only its masked selected lanes. Output per group: `[word][lane ascending]`.
    fn b2a_round(&mut self, groups: &[(&BitWords, u64)]) -> Vec<Vec<Sh>> {
        let (opened, mut rhos) = self.b2a_open_raw(groups);
        let nh = self.holders();
        let mut outs = Vec::with_capacity(groups.len());
        let mut wi = 0usize;
        for &(words, mask) in groups {
            let mut o = Vec::with_capacity(words.len() * mask.count_ones() as usize);
            for _ in 0..words.len() {
                let (v, rho) = (opened[wi], rhos[wi]);
                wi += 1;
                let mut m = mask;
                while m != 0 {
                    let k = m.trailing_zeros();
                    m &= m - 1;
                    let mut rk = self.offline.deal_u64((rho >> k) & 1);
                    if (v >> k) & 1 != 0 {
                        for h in 0..nh {
                            rk.s[h] = fast_m61_sub(1, rk.s[h]);
                        }
                    }
                    o.push(rk);
                }
            }
            outs.push(o);
        }
        rhos.zeroize();
        outs
    }

    /// Fold oblivious overflow indicator shares into the secret-shared audit counter.
    fn absorb_overflow(&mut self, ovf: &[Sh]) {
        for o in ovf {
            self.overflow_count_sh.add_assign(o);
        }
    }

    /// Fold raw daBit-opened single-bit overflow words directly into `overflow_count_sh` without allocating `Vec<Sh>`.
    fn absorb_overflow_da_bits(&mut self, opened: &[u64], rhos: &[u64]) {
        let nh = self.holders();
        let mut acc = [0u128; MAX_HOLDERS];
        for h in 0..nh {
            acc[h] = self.overflow_count_sh.s[h] as u128;
        }
        let mut tmp = [0u64; MAX_HOLDERS];
        for (i, (&v, &rho)) in opened.iter().zip(rhos).enumerate() {
            self.offline.deal_into(rho & 1, &mut tmp[..nh]);
            if (v & 1) != 0 {
                for h in 0..nh {
                    acc[h] = acc[h].wrapping_add(fast_m61_sub(1, tmp[h]) as u128);
                }
            } else {
                for h in 0..nh {
                    acc[h] = acc[h].wrapping_add(tmp[h] as u128);
                }
            }
            if (i & 65535) == 65535 {
                for h in 0..nh {
                    acc[h] = fast_m61_reduce128(acc[h]) as u128;
                }
            }
        }
        self.overflow_count_sh.n = nh as u8;
        for h in 0..nh {
            self.overflow_count_sh.s[h] = fast_m61_reduce128(acc[h]);
        }
    }

    /// Inputs of the overflow-audit AND `s_59 & s_60` (lane 59), to be merged into the caller's next AND round.
    fn audit_and_inputs(s: &BitWords) -> (BitWords, BitWords) {
        (s.clone(), s.shr(1))
    }

    /// Lane-0 overflow words `s_59 | s_60 = s_59 ^ s_60 ^ (s_59 & s_60)`.
    fn audit_or_words(s: &BitWords, s59_and_s60: &BitWords) -> BitWords {
        let mut r = s.shr(59);
        r.xor_assign(&s.shr(60));
        r.xor_assign(&s59_and_s60.shr(59));
        r.and_pub_assign(1);
        r
    }

    /// Batched masked 61-bit addition core shared by truncation, bit decomposition, and comparisons.
    fn packed_masked_sum(&mut self, items: &[(Sh, u64, u32)]) -> PackedSums {
        let (n, nh) = (items.len(), self.holders());
        let mut masked = vec![0u64; n * nh];
        let mut r_his = Vec::with_capacity(n);
        let mut rs = Vec::with_capacity(n);
        for (i, &(x, public_offset, hi_shift)) in items.iter().enumerate() {
            let r = self.offline.rng.m61();
            let m = &mut masked[i * nh..(i + 1) * nh];
            self.offline.deal_into(r, m);
            for (h, mh) in m.iter_mut().enumerate() {
                *mh = fast_m61_add(fast_m61_add(x.s[h], public_offset), *mh);
            }
            r_his.push(if hi_shift > 0 { self.offline.deal_u64(r >> hi_shift) } else { Sh::default() });
            rs.push(r);
        }
        let mut nr = self.offline.deal_bits(&rs);
        rs.zeroize();
        let c = self.engine.open_prime(OpenKind::MaskedSum, M61, n, |v, h| masked[v * nh + h]);
        if n > 0 {
            self.stats.rounds += 1;
            self.stats.comm_bytes_per_party += 8 * n as u64;
        }

        nr.xor_pub_assign(MASK61);
        let c60: Vec<u64> = c.iter().map(|&v| (v >> 60) & 1).collect();
        let keep: Vec<u64> = c60.iter().map(|&b| b ^ 1).collect();
        let mut cin = nr.shr(60);
        cin.and_pub_assign(1);
        cin.and_pub_each_assign(&keep);
        cin.xor_pub_each_assign(&c60);
        let mut prop = nr.clone();
        prop.xor_pub_each_assign(&c);
        nr.and_pub_each_assign(&c);
        let mut g = nr.shl(1);
        g.xor_assign(&cin);
        let mut p = prop.shl(1);
        self.kogge_stone(&mut g, &mut p, 62);
        prop.xor_assign(&g.and_pub(MASK61));
        PackedSums { s: prop, carry: g, c, r_hi: r_his }
    }

    /// Batched signed decomposition: packed words holding bits `0..=60` of `x + 2^58` (lane 58 is `[x >= 0]`).
    fn signed_bits_packed(&mut self, xs: &[Sh]) -> BitWords {
        let items: Vec<(Sh, u64, u32)> = xs.iter().map(|&x| (x, SIGNED_OFFSET, 0)).collect();
        self.stats.bit_decomp_calls += xs.len() as u64;
        self.packed_masked_sum(&items).s
    }

    // -----------------------------------------------------------------------------------------------------
    // Exact masked truncation (batched packed Kogge-Stone) and 1-round probabilistic truncation
    // -----------------------------------------------------------------------------------------------------

    /// Masked exact-carry truncation `floor((x + 2^(shift - 1)) / 2^shift)` on `M61` shares with
    /// **oblivious 61-bit range/overflow auditing** (`bits[59] | bits[60]` added into `overflow_count_sh`).
    pub fn trunc(&mut self, x: Sh, shift: u32) -> Sh {
        self.trunc_slice(&[x], shift)[0]
    }

    /// Batched exact truncation of a whole tensor by one public `shift` (see [`Self::trunc_mixed_slice`]).
    pub fn trunc_slice(&mut self, xs: &[Sh], shift: u32) -> Vec<Sh> {
        let shifts = vec![shift; xs.len()];
        self.trunc_mixed_slice(xs, &shifts)
    }

    /// Batched exact round-half-up truncation `floor((x_i + 2^(s_i - 1)) / 2^(s_i))` with per-element public
    /// shifts `s_i` (`s_i == 0` passes through). The whole batch costs `9` rounds: 1 masked opening, `6` packed
    /// Kogge-Stone AND rounds, 1 audit AND round (`s_59 & s_60`), and 1 daBit B2A round converting the two carries
    /// `C_s` (into bit `s`) and `C_61` (carry-out) plus the overflow bit; `200 B` + `2 B` per element per party.
    pub fn trunc_mixed_slice(&mut self, xs: &[Sh], shifts: &[u32]) -> Vec<Sh> {
        assert_eq!(xs.len(), shifts.len(), "trunc_mixed_slice length mismatch");
        let mut items = Vec::new();
        let mut idx = Vec::new();
        for (i, (&x, &sh)) in xs.iter().zip(shifts).enumerate() {
            if sh == 0 {
                continue;
            }
            assert!(sh <= 56, "trunc shift {sh} exceeds 56");
            items.push((x, fast_m61_add(SIGNED_OFFSET, 1u64 << (sh - 1)), sh));
            idx.push(i);
        }
        let mut out = xs.to_vec();
        if items.is_empty() {
            return out;
        }
        let n = items.len();
        let nh = self.holders();
        let sums = self.packed_masked_sum(&items);
        let (ax, ay) = Self::audit_and_inputs(&sums.s);
        let and = self.and_words(&ax, &ay);
        let ovf_words = Self::audit_or_words(&sums.s, &and);
        let shs: Vec<u32> = items.iter().map(|&(_, _, sh)| sh).collect();
        let mut carry_words = sums.carry.shr_each(&shs);
        carry_words.and_pub_assign(1);
        carry_words.xor_assign(&sums.carry.shr(61).and_pub(1).shl(1));
        let (opened, mut rhos) = self.b2a_open_raw(&[(&carry_words, 0b11), (&ovf_words, 1)]);
        self.absorb_overflow_da_bits(&opened[n..2 * n], &rhos[n..2 * n]);

        let mut c0 = [0u64; MAX_HOLDERS];
        let mut c1 = [0u64; MAX_HOLDERS];
        for (j, &sh) in shs.iter().enumerate() {
            let (v, rho) = (opened[j], rhos[j]);
            self.offline.deal_into(rho & 1, &mut c0[..nh]);
            if (v & 1) != 0 {
                for h in 0..nh {
                    c0[h] = fast_m61_sub(1, c0[h]);
                }
            }
            self.offline.deal_into((rho >> 1) & 1, &mut c1[..nh]);
            if ((v >> 1) & 1) != 0 {
                for h in 0..nh {
                    c1[h] = fast_m61_sub(1, c1[h]);
                }
            }
            let span = 1u64 << (61 - sh);
            let base = fast_m61_sub(fast_m61_add(sums.c[j] >> sh, span - 1), SIGNED_OFFSET >> sh);
            let rhi = &sums.r_hi[j].s;
            let mut res = Sh { n: nh as u8, s: [0u64; MAX_HOLDERS] };
            for h in 0..nh {
                let t0 = fast_m61_sub(base, rhi[h]);
                let t1 = fast_m61_add(t0, c0[h]);
                res.s[h] = fast_m61_sub(t1, fast_m61_mul(c1[h], span));
            }
            out[idx[j]] = res;
        }
        rhos.zeroize();
        self.stats.truncations += n as u64;
        out
    }

    /// 1-round probabilistic unsigned-shift truncation (`C_sh` identity of `share-fountain::trunc_m61`).
    pub fn trunc_1round_slice(&mut self, xs: &[Sh], shift: u32) -> Vec<Sh> {
        if shift == 0 || xs.is_empty() {
            return xs.to_vec();
        }
        assert!(shift <= 58, "trunc_1round shift {shift} exceeds 58");
        const OFF: u64 = 1u64 << 59;
        let span = 1u64 << (61 - shift);
        let off_hi = OFF >> shift;
        let mut pads = Vec::with_capacity(xs.len());
        let mut masked = Vec::with_capacity(xs.len());
        for &x in xs {
            let r = self.offline.rng.m61();
            let r_sh = self.offline.deal_u64(r);
            let r_hi = self.offline.deal_u64(r >> shift);
            let r_msb = self.offline.deal_u64(r >> 60);
            masked.push(Self::add(Self::add_pub(x, OFF), r_sh));
            pads.push((r_hi, r_msb));
        }
        let cs = self.open_masked_batch(OpenKind::MaskedSum, &masked);
        let out = cs
            .iter()
            .zip(&pads)
            .map(|(&c, &(r_hi, r_msb))| {
                let res = Self::sub(Self::pub_const(fast_m61_sub(c >> shift, off_hi)), r_hi);
                if (c >> 60) & 1 == 0 {
                    Self::add(res, Self::mul_pub(r_msb, span))
                } else {
                    res
                }
            })
            .collect();
        let n = xs.len() as u64;
        self.stats.truncations += n;
        self.stats.rounds += 1;
        self.stats.comm_bytes_per_party += 8 * n;
        out
    }

    /// Fixed-point multiply (raw Beaver product followed by exact masked truncation by `shift`).
    #[inline]
    pub fn fmul(&mut self, x: Sh, y: Sh, shift: u32) -> Sh {
        self.fmul_slice(&[x], &[y], shift)[0]
    }

    /// Several independent fixed-point products sharing ONE Beaver round and ONE truncation pass.
    pub fn fmul_many(&mut self, pairs: &[(&[Sh], &[Sh])], shift: u32) -> Vec<Vec<Sh>> {
        let total: usize = pairs.iter().map(|(a, _)| a.len()).sum();
        let (mut xs, mut ys) = (Vec::with_capacity(total), Vec::with_capacity(total));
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
    pub fn fmul_slice(&mut self, x: &[Sh], y: &[Sh], shift: u32) -> Vec<Sh> {
        let prod = self.mul_raw_slice(x, y);
        self.trunc_slice(&prod, shift)
    }

    /// Mask and open multiple independent secret matrices in ONE single batched `OpenKind::MatrixMask` opening round.
    pub fn mask_matrices_batch(&mut self, specs: &[(&[Sh], usize, usize)]) -> Vec<MaskedMatrix> {
        if specs.is_empty() {
            return Vec::new();
        }
        let nh = self.holders();
        let total: usize = specs.iter().map(|&(m, r, c)| {
            assert_eq!(m.len(), r * c, "mask_matrices_batch dimension mismatch");
            m.len()
        }).sum();
        let mut leases = Vec::with_capacity(specs.len());
        let mut mask_shares = Vec::with_capacity(specs.len());
        let mut diffs = vec![0u64; total * nh];
        let mut off = 0usize;
        for &(m, rows, cols) in specs {
            let (lease, m_sh) = self.offline.register_matrix_pad(rows, cols);
            for (i, (x, r)) in m.iter().zip(&m_sh).enumerate() {
                let dst = &mut diffs[(off + i) * nh..(off + i + 1) * nh];
                for h in 0..nh {
                    dst[h] = fast_m61_sub(x.s[h], r.s[h]);
                }
            }
            off += m.len();
            leases.push(lease);
            mask_shares.push(m_sh);
        }
        let all_opened = self.engine.open_prime(OpenKind::MatrixMask, M61, total, |v, h| diffs[v * nh + h]);
        if total > 0 {
            self.stats.mask_openings_elems += total as u64;
            self.stats.comm_bytes_per_party += (total * 8) as u64;
            self.stats.rounds += 1;
            self.stats.mask_matrix_rounds += 1;
        }
        let mut out = Vec::with_capacity(specs.len());
        let mut pos = 0usize;
        for (((_, rows, cols), pad_lease), mask_share) in
            specs.iter().zip(leases).zip(mask_shares)
        {
            let len = rows * cols;
            let opened = all_opened[pos..pos + len].to_vec();
            pos += len;
            out.push(MaskedMatrix { rows: *rows, cols: *cols, mask_share, opened, pad_lease, transposed: false });
        }
        out
    }

    /// Mask and open a secret matrix `m` (`rows x cols`) ONCE using fresh uniform offline pads `R_M`
    /// kept strictly inside `OfflineDealer`, returning a reusable [`MaskedMatrix`]. Leaks zero bits about `m`.
    pub fn mask_matrix(&mut self, m: &[Sh], rows: usize, cols: usize) -> MaskedMatrix {
        assert_eq!(m.len(), rows * cols);
        let (pad_lease, mask_share) = self.offline.register_matrix_pad(rows, cols);
        let opened =
            self.engine.open_prime(OpenKind::MatrixMask, M61, m.len(), |v, h| fast_m61_sub(m[v].s[h], mask_share[v].s[h]));
        self.stats.mask_openings_elems += m.len() as u64;
        self.stats.comm_bytes_per_party += (m.len() * 8) as u64;
        self.stats.rounds += 1;
        self.stats.mask_matrix_rounds += 1;
        MaskedMatrix { rows, cols, mask_share, opened, pad_lease, transposed: false }
    }

    /// Returns `true` iff `m` was masked by THIS `MpcCtx`'s offline preprocessing dealer.
    #[inline]
    pub fn owns_masked_matrix(&self, m: &MaskedMatrix) -> bool {
        Rc::ptr_eq(&m.pad_lease.freed, &self.offline.freed_queue)
    }

    /// Raw (un-truncated) shared-mask matrix Beaver product `A (m x k) * B (k x n)` using ALREADY-MASKED operands.
    /// Allows callers to fuse multiple independent matrix products into ONE single batched truncation pass.
    pub fn matmul_masked_raw(&mut self, a: &MaskedMatrix, b: &MaskedMatrix) -> Vec<Sh> {
        assert!(
            self.owns_masked_matrix(a),
            "MaskedMatrix operand A belongs to a foreign MpcCtx offline dealer"
        );
        assert!(
            self.owns_masked_matrix(b),
            "MaskedMatrix operand B belongs to a foreign MpcCtx offline dealer"
        );
        assert_eq!(a.cols, b.rows, "matmul_masked dimension mismatch: {} != {}", a.cols, b.rows);
        assert_eq!(a.opened.len(), a.rows * a.cols, "MaskedMatrix A opened buffer length mismatch");
        assert_eq!(a.mask_share.len(), a.rows * a.cols, "MaskedMatrix A mask_share length mismatch");
        assert_eq!(b.opened.len(), b.rows * b.cols, "MaskedMatrix B opened buffer length mismatch");
        assert_eq!(b.mask_share.len(), b.rows * b.cols, "MaskedMatrix B mask_share length mismatch");
        let (m, k, n) = (a.rows, a.cols, b.cols);
        let c_shares = self.offline.deal_matrix_pad_product(a, b);
        let nh = self.holders();
        let mut acc_all = vec![Sh::default(); m * n];
        const JB: usize = 64;
        let jb_cap = n.min(JB);
        let mut lanes_tile = vec![0u128; jb_cap * nh];
        let mut dd_tile = vec![0u128; jb_cap];
        for i in 0..m {
            let a_row_open = &a.opened[i * k..(i + 1) * k];
            let a_row_mask = &a.mask_share[i * k..(i + 1) * k];
            let c_row = &c_shares[i * n..(i + 1) * n];
            let out_row = &mut acc_all[i * n..(i + 1) * n];
            let mut j0 = 0usize;
            while j0 < n {
                let jlen = (n - j0).min(JB);
                lanes_tile[..jlen * nh].fill(0);
                dd_tile[..jlen].fill(0);
                for p in 0..k {
                    let da = a_row_open[p] as u128;
                    let am = &a_row_mask[p].s;
                    let b_open_slice = &b.opened[p * n + j0..p * n + j0 + jlen];
                    let b_mask_slice = &b.mask_share[p * n + j0..p * n + j0 + jlen];
                    for jj in 0..jlen {
                        let db = b_open_slice[jj] as u128;
                        let bm = &b_mask_slice[jj].s;
                        let dst = &mut lanes_tile[jj * nh..(jj + 1) * nh];
                        for h in 0..nh {
                            dst[h] = dst[h]
                                .wrapping_add((bm[h] as u128).wrapping_mul(da))
                                .wrapping_add((am[h] as u128).wrapping_mul(db));
                        }
                        dd_tile[jj] = dd_tile[jj].wrapping_add(da.wrapping_mul(db));
                    }
                    if (p & 15) == 15 {
                        for l in &mut lanes_tile[..jlen * nh] {
                            *l = fast_m61_reduce128(*l) as u128;
                        }
                        for d in &mut dd_tile[..jlen] {
                            *d = fast_m61_reduce128(*d) as u128;
                        }
                    }
                }
                for jj in 0..jlen {
                    let c = &c_row[j0 + jj].s;
                    let dd = fast_m61_reduce128(dd_tile[jj]);
                    let src = &lanes_tile[jj * nh..(jj + 1) * nh];
                    let mut acc = Sh { n: nh as u8, s: [0u64; MAX_HOLDERS] };
                    for h in 0..nh {
                        acc.s[h] = fast_m61_add(fast_m61_add(c[h], fast_m61_reduce128(src[h])), dd);
                    }
                    out_row[j0 + jj] = acc;
                }
                j0 += jlen;
            }
        }
        self.stats.beaver_mults += (m * k * n) as u64;
        self.stats.matmul_masked_calls += 1;
        acc_all
    }

    /// Exact shared-mask matrix Beaver product `A (m x k) * B (k x n)` using ALREADY-MASKED operands!
    pub fn matmul_masked(&mut self, a: &MaskedMatrix, b: &MaskedMatrix, shift: u32) -> Vec<Sh> {
        let acc_all = self.matmul_masked_raw(a, b);
        self.trunc_slice(&acc_all, shift)
    }

    /// Standard one-shot matrix Beaver product `A (m x k) * B (k x n)`, truncated once per output by `shift`.
    pub fn matmul_sec(&mut self, a: &[Sh], b: &[Sh], m: usize, k: usize, n: usize, shift: u32) -> Vec<Sh> {
        let mut masked = self.mask_matrices_batch(&[(a, m, k), (b, k, n)]);
        let mb = masked.pop().unwrap();
        let ma = masked.pop().unwrap();
        self.matmul_masked(&ma, &mb, shift)
    }

    // -----------------------------------------------------------------------------------------------------
    // Correlated masks for packed-Shamir public-GEMM backends
    // -----------------------------------------------------------------------------------------------------

    /// Offline masks for `[x] (this committee) -> [[x]]_d (packed Shamir committee `pss`)` conversions:
    /// `blocks` blocks of `pss.l` uniform slots `m`, returned as this committee's shares `[m_s]` (row-major
    /// `[block][slot]`) together with the packed double sharings `([[m]]_d, [[m]]_{2d})` of every block (the
    /// latter lets the backend verify the dealer's degrees with `MuQuotientScrape`).
    #[allow(clippy::type_complexity)]
    pub fn deal_pss_input_masks(&mut self, pss: &PssContext, blocks: usize) -> (Vec<Sh>, Vec<Vec<u64>>, Vec<Vec<u64>>) {
        let mut frng = self.offline.fountain_rng();
        let mut sh = Vec::with_capacity(blocks * pss.l);
        let mut d = Vec::with_capacity(blocks);
        let mut d2 = Vec::with_capacity(blocks);
        for _ in 0..blocks {
            let slots: Vec<u64> = (0..pss.l).map(|_| self.offline.rng.m61()).collect();
            for &v in &slots {
                sh.push(self.offline.deal_u64(v));
            }
            let (sd, s2d) = pss.share_double(&slots, &mut frng);
            d.push(sd);
            d2.push(s2d);
        }
        (sh, d, d2)
    }

    /// Offline masks for `[[y]]_{deg_high} (packed committee) -> [y] (this committee)` conversions: per block
    /// a `Degree2dZeroMask` of degree `deg_high` carrying uniform slots `u`, plus this committee's shares `[u_s]`.
    pub fn deal_pss_output_masks(
        &mut self,
        pss: &PssContext,
        blocks: usize,
        deg_high: usize,
    ) -> Result<(Vec<Sh>, Vec<Degree2dZeroMask>), String> {
        let mut frng = self.offline.fountain_rng();
        let mut sh = Vec::with_capacity(blocks * pss.l);
        let mut masks = Vec::with_capacity(blocks);
        for _ in 0..blocks {
            let slots: Vec<u64> = (0..pss.l).map(|_| self.offline.rng.m61()).collect();
            for &v in &slots {
                sh.push(self.offline.deal_u64(v));
            }
            masks.push(
                Degree2dZeroMask::generate_with_slots(pss, &slots, deg_high, &mut frng)
                    .map_err(|e| format!("Degree2dZeroMask failed: {e}"))?,
            );
        }
        Ok((sh, masks))
    }

    /// Offline Shamir sharing over `F_q` of a public-distribution value drawn by the caller (e.g. small RLWE
    /// noise), dealt to every holder.
    pub fn deal_mod_q(&mut self, v: u64, q: u64) -> ShQ {
        self.offline.deal_mod_q(v, q)
    }

    // -----------------------------------------------------------------------------------------------------
    // Secret-Shared Bit-Decomposition & Oblivious Comparisons (packed, batched, ZERO open_raw)
    // -----------------------------------------------------------------------------------------------------

    /// Exact secret-shared binary decomposition of `x' = (x + public_offset) mod M61`, returning `n_bits`
    /// LSB-first secret-shared bits `[b_0, ..., b_{n_bits - 1}]` in `{0, 1}`.
    pub fn bit_decompose_m61(&mut self, x: Sh, public_offset: u64, n_bits: usize) -> Vec<Sh> {
        self.bit_decompose_slice(&[x], public_offset, n_bits)
    }

    /// Batched exact decomposition (row-major `[element][bit]`): 1 masked opening, `6` packed Kogge-Stone AND
    /// rounds, (signed offset only) 1 audit AND round, and 1 daBit B2A round for the whole batch.
    pub fn bit_decompose_slice(&mut self, xs: &[Sh], public_offset: u64, n_bits: usize) -> Vec<Sh> {
        assert!((1..=61).contains(&n_bits));
        if xs.is_empty() {
            return Vec::new();
        }
        let items: Vec<(Sh, u64, u32)> = xs.iter().map(|&x| (x, public_offset, 0)).collect();
        let s = self.packed_masked_sum(&items).s;
        self.stats.bit_decomp_calls += xs.len() as u64;
        let lane_mask = low_mask(n_bits as u32);
        if public_offset == SIGNED_OFFSET {
            let (ax, ay) = Self::audit_and_inputs(&s);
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
    pub fn lt_m61(&mut self, a: Sh, b: Sh) -> Sh {
        self.lt_m61_slice(&[a], &[b])[0]
    }

    /// Batched comparison `[a_i < b_i]`: `9` rounds for the whole batch.
    pub fn lt_m61_slice(&mut self, a: &[Sh], b: &[Sh]) -> Vec<Sh> {
        assert_eq!(a.len(), b.len(), "lt_m61_slice length mismatch");
        if a.is_empty() {
            return Vec::new();
        }
        let diffs: Vec<Sh> = a.iter().zip(b).map(|(&x, &y)| Self::sub(x, y)).collect();
        let s = self.signed_bits_packed(&diffs);
        let (ax, ay) = Self::audit_and_inputs(&s);
        let and = self.and_words(&ax, &ay);
        let ovf = Self::audit_or_words(&s, &and);
        // diff + 2^58 < 2^58 iff diff < 0 iff bit 58 == 0.
        let lt = s.shr(58).and_pub(1).xor_pub(1);
        let mut outs = self.b2a_round(&[(&lt, 1), (&ovf, 1)]);
        self.absorb_overflow(&outs[1]);
        outs.swap_remove(0)
    }

    /// Secret-shared maximum `max(a, b) = b + (1 - [a < b]) * (a - b)`. Zero `open_raw`.
    pub fn max_m61(&mut self, a: Sh, b: Sh) -> Sh {
        self.max_m61_slice(&[a], &[b])[0]
    }

    /// Batched maximum: `10` rounds for the whole batch.
    pub fn max_m61_slice(&mut self, a: &[Sh], b: &[Sh]) -> Vec<Sh> {
        let lt = self.lt_m61_slice(a, b);
        let ge: Vec<Sh> = lt.iter().map(|&v| Self::sub(Self::pub_const(1), v)).collect();
        let diff: Vec<Sh> = a.iter().zip(b).map(|(&x, &y)| Self::sub(x, y)).collect();
        let prod = self.mul_raw_slice(&ge, &diff);
        b.iter().zip(&prod).map(|(&y, &p)| Self::add(y, p)).collect()
    }

    /// Oblivious row-wise maxima of a ragged row-major tensor (`row_lens[i] >= 1`) via balanced tournaments run
    /// across ALL rows at once: `ceil(log2(max_len))` batched max levels (10 rounds each) for the whole tensor.
    pub fn max_rows_m61(&mut self, vals: &[Sh], row_lens: &[usize]) -> Vec<Sh> {
        assert_eq!(vals.len(), row_lens.iter().sum::<usize>(), "max_rows_m61 ragged length mismatch");
        assert!(row_lens.iter().all(|&l| l >= 1), "max_rows_m61 empty row");
        let mut rows: Vec<Vec<Sh>> = Vec::with_capacity(row_lens.len());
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
                let mut next: Vec<Sh> = it.by_ref().take(r.len() / 2).collect();
                if r.len() % 2 == 1 {
                    next.push(r[r.len() - 1]);
                }
                *r = next;
            }
        }
        rows.into_iter().map(|r| r[0]).collect()
    }

    /// Packed binary pipeline for positive-part bits and one-hot MSB indicator (before the final B2A round),
    /// enabling fused daBit contraction without materializing `2 * 58 * n` intermediate [`Sh`] values.
    fn positive_bits_and_msb_packed(&mut self, xs: &[Sh]) -> (BitWords, BitWords, BitWords) {
        let n = xs.len();
        let s = self.signed_bits_packed(xs);
        let mask = low_mask(POS_LANES as u32);
        let (a0, a1) = Self::audit_and_inputs(&s);
        let z = self.and_words(&BitWords::concat(&[&a0, &s]), &BitWords::concat(&[&a1, &s.broadcast(58, mask)]));
        let ovf = Self::audit_or_words(&s, &z.slice(0..n));
        let mut pos = z.slice(n..2 * n);
        pos.and_pub_assign(mask);

        // Suffix OR: por lane k = OR of pos lanes k..57.
        let mut por = pos.clone();
        let mut d = 1u32;
        while d < POS_LANES as u32 {
            let shifted = por.shr(d);
            let and = self.and_words(&por, &shifted);
            por.xor_assign(&shifted);
            por.xor_assign(&and);
            d <<= 1;
        }
        let mut is_zero = por.and_pub(1);
        is_zero.xor_pub_assign(1);
        let mut bits_w = pos;
        bits_w.xor_assign(&is_zero);
        let mut msb_w = por.shr(1);
        msb_w.xor_assign(&por);
        msb_w.and_pub_assign(mask);
        msb_w.xor_assign(&is_zero);
        (bits_w, msb_w, ovf)
    }

    /// Deal one element's `POS_LANES` bits and one-hot MSB from raw daBit openings directly into stack arrays
    /// `prefix[0..=POS_LANES]` (`P[t] = sum_{j < t} bits[j] * 2^j`) and `msb[0..POS_LANES]`.
    #[inline]
    fn deal_prefix_and_msb_element(
        &mut self,
        v_bits: u64,
        rho_bits: u64,
        v_msb: u64,
        rho_msb: u64,
        prefix: &mut [Sh; POS_LANES + 1],
        msb: &mut [Sh; POS_LANES],
    ) {
        let nh = self.holders();
        let mut running = [0u64; MAX_HOLDERS];
        prefix[0] = Sh { n: nh as u8, s: running };
        let mut lane_buf = [0u64; MAX_HOLDERS];
        for j in 0..POS_LANES {
            self.offline.deal_into((rho_bits >> j) & 1, &mut lane_buf[..nh]);
            let flip = ((v_bits >> j) & 1) != 0;
            let pow2 = 1u64 << j;
            for h in 0..nh {
                let b = if flip { fast_m61_sub(1, lane_buf[h]) } else { lane_buf[h] };
                running[h] = fast_m61_add(running[h], fast_m61_mul(b, pow2));
            }
            prefix[j + 1] = Sh { n: nh as u8, s: running };
        }
        for j in 0..POS_LANES {
            self.offline.deal_into((rho_msb >> j) & 1, &mut lane_buf[..nh]);
            let flip = ((v_msb >> j) & 1) != 0;
            let mut s = Sh { n: nh as u8, s: [0u64; MAX_HOLDERS] };
            for h in 0..nh {
                s.s[h] = if flip { fast_m61_sub(1, lane_buf[h]) } else { lane_buf[h] };
            }
            msb[j] = s;
        }
    }

    /// Exact window `sum_{j = j_lo}^{min(i, 59 + rsh)} bits[j] * 2^(j - rsh)` from a prefix of `bits[j] * 2^j`,
    /// multiplied by `2^-rsh` in `F_{M61}` (exact: the integer window is a multiple of `2^rsh` when `rsh > 0`).
    #[inline]
    fn window_from_prefix(prefix: &[Sh], i: usize, rsh: i32) -> Sh {
        let j_lo = rsh.max(0) as usize;
        let j_hi = (i as i32).min(59 + rsh);
        if j_hi < j_lo as i32 {
            return Self::pub_const(0);
        }
        let hi = prefix[j_hi as usize + 1];
        let lo = prefix[j_lo];
        Self::mul_pub(Self::sub(hi, lo), pow2_m61(-rsh))
    }

    // -----------------------------------------------------------------------------------------------------
    // Oblivious Range-Reduced Newton-Raphson InvSqrt & Recip, ln, Cubic Splines (batched, ZERO open_raw!)
    // -----------------------------------------------------------------------------------------------------

    /// Pure `M61` oblivious bit-length range-reduced Newton-Raphson `1 / sqrt(x)` for positive fixed-point
    /// `x` at `2^frac`. Zero `open_raw`, zero multiplicative blinding.
    pub fn inv_sqrt_m61(&mut self, x: Sh, frac: u32) -> Sh {
        self.inv_sqrt_m61_scaled(x, frac, frac)
    }

    /// Scalar form of [`Self::inv_sqrt_m61_scaled_slice`].
    pub fn inv_sqrt_m61_scaled(&mut self, x: Sh, in_frac: u32, out_frac: u32) -> Sh {
        self.inv_sqrt_m61_scaled_slice(&[x], in_frac, out_frac)[0]
    }

    /// Batched generalized oblivious range-reduced Newton-Raphson `1 / sqrt(x)` where input `x` is at scale
    /// `2^in_frac` (e.g., `2 * frac = 36` for un-truncated sum-of-squares) and output is at `2^out_frac`.
    /// Keeps both `x` AND its bit-length `k` secret-shared via one-hot MSB extraction, collapsing `rsh <= 0`
    /// and same-`k_i` even/odd MSB pairs (`58 -> ~21` Beaver products per element) and using a Remez minimax
    /// quadratic seed for 1-ULP convergence in 3 NR iterations (`out_frac <= 26`).
    pub fn inv_sqrt_m61_scaled_slice(&mut self, xs: &[Sh], in_frac: u32, out_frac: u32) -> Vec<Sh> {
        let n = xs.len();
        if n == 0 {
            return Vec::new();
        }
        self.stats.nonlin_evals += n as u64;
        self.stats.inv_sqrt_calls += n as u64;

        let mask = low_mask(POS_LANES as u32);
        let (bits_w, msb_w, ovf) = self.positive_bits_and_msb_packed(xs);
        let (opened, mut rhos) = self.b2a_open_raw(&[(&bits_w, mask), (&msb_w, mask), (&ovf, 1)]);
        self.absorb_overflow_da_bits(&opened[2 * n..3 * n], &rhos[2 * n..3 * n]);

        let k_max = (58i32 - in_frac as i32 + 2).div_euclid(2).max(0);
        // Precompute public lane grouping: all rsh <= 0 collapse into 1 triple (msb_weight * x_clamped);
        // rsh > 0 lanes sharing the same k_i (and hence same rsh) share 1 triple because bits above true MSB are 0.
        let mut lo_lanes: Vec<(usize, u64)> = Vec::new();
        let mut hi_groups: Vec<(usize, Option<usize>, i32)> = Vec::new(); // (i0, optional i1, rsh)
        let mut exp_s_table = [0u32; POS_LANES];
        for i in 0..POS_LANES {
            let k_i = (i as i32 - in_frac as i32 + 2).div_euclid(2);
            let rsh = in_frac as i32 - out_frac as i32 + 2 * k_i;
            let exp_s = (k_max - k_i) as u32;
            assert!(exp_s <= 32, "inv_sqrt_m61_scaled exp_s {exp_s} > 32");
            exp_s_table[i] = exp_s;
            if rsh <= 0 && (i as i32) <= 59 + rsh {
                lo_lanes.push((i, pow2_m61(-rsh)));
            } else if let Some(last) = hi_groups.last_mut() {
                if last.2 == rsh && last.1.is_none() {
                    last.1 = Some(i);
                } else {
                    hi_groups.push((i, None, rsh));
                }
            } else {
                hi_groups.push((i, None, rsh));
            }
        }
        let has_lo = !lo_lanes.is_empty();
        let terms_per_elem = usize::from(has_lo) + hi_groups.len();
        let nh = self.holders();
        let mut sel_x = Vec::with_capacity(n * terms_per_elem);
        let mut sel_y = Vec::with_capacity(n * terms_per_elem);
        let mut scale_sum = Vec::with_capacity(n);
        let mut prefix = [Sh::default(); POS_LANES + 1];
        let mut row_msb = [Sh::default(); POS_LANES];
        for e in 0..n {
            self.deal_prefix_and_msb_element(
                opened[e],
                rhos[e],
                opened[n + e],
                rhos[n + e],
                &mut prefix,
                &mut row_msb,
            );
            let mut ss = Sh { n: nh as u8, s: [0u64; MAX_HOLDERS] };
            for i in 0..POS_LANES {
                ss.add_scaled_assign(&row_msb[i], 1u64 << exp_s_table[i]);
            }
            scale_sum.push(ss);
            if has_lo {
                let mut lo_w = Sh { n: nh as u8, s: [0u64; MAX_HOLDERS] };
                for &(i, w) in &lo_lanes {
                    lo_w.add_scaled_assign(&row_msb[i], w);
                }
                sel_x.push(lo_w);
                sel_y.push(prefix[POS_LANES]);
            }
            for &(i0, i1, rsh) in &hi_groups {
                let (m_sum, top_i) = if let Some(i1) = i1 {
                    (Self::add(row_msb[i0], row_msb[i1]), i1)
                } else {
                    (row_msb[i0], i0)
                };
                sel_x.push(m_sum);
                sel_y.push(Self::window_from_prefix(&prefix, top_i, rsh));
            }
        }
        rhos.zeroize();

        let u = self.mul_raw_dot_groups(&sel_x, &sel_y, terms_per_elem);
        drop(sel_x);
        drop(sel_y);

        // Remez minimax quadratic seed on [0.25, 1.0]: max relative error 2.40%, reaching <= 1 ULP in 3 NR steps.
        let one_f = (1u64 << out_frac) as f64;
        let c0 = to_m61((2.67083539 * one_f).round() as i128);
        let c1 = to_m61((-3.28535662 * one_f).round() as i128);
        let c2 = to_m61((1.63856787 * one_f).round() as i128);
        let u2 = self.fmul_slice(&u, &u, out_frac);
        let lin: Vec<Sh> = u
            .iter()
            .zip(&u2)
            .map(|(&v, &v2)| Self::add(Self::mul_pub(v, c1), Self::mul_pub(v2, c2)))
            .collect();
        let mut y: Vec<Sh> = self.trunc_slice(&lin, out_frac).into_iter().map(|v| Self::add_pub(v, c0)).collect();

        // Newton-Raphson: y <- y * (3 - u * y^2) / 2 (3 steps <= 1 ULP for out_frac <= 26; 4 for higher precision).
        let nr_steps = if out_frac <= 26 { 3 } else { 4 };
        let three = to_m61(3i128 << out_frac);
        for _ in 0..nr_steps {
            let y2 = self.fmul_slice(&y, &y, out_frac);
            let uy2 = self.fmul_slice(&u, &y2, out_frac);
            let diff: Vec<Sh> = uy2.iter().map(|&v| Self::sub(Self::pub_const(three), v)).collect();
            let prod = self.mul_raw_slice(&y, &diff);
            y = self.trunc_slice(&prod, out_frac + 1);
        }

        let scaled = self.mul_raw_slice(&y, &scale_sum);
        self.trunc_slice(&scaled, k_max as u32)
    }

    /// Pure `M61` oblivious range-reduced Newton-Raphson reciprocal `1 / x` for positive fixed-point `x` at `2^frac`.
    pub fn recip_m61(&mut self, x: Sh, frac: u32) -> Sh {
        self.recip_m61_scaled(x, frac, frac)
    }

    /// Scalar form of [`Self::recip_m61_scaled_slice`].
    pub fn recip_m61_scaled(&mut self, x: Sh, in_frac: u32, out_frac: u32) -> Sh {
        self.recip_m61_scaled_slice(&[x], in_frac, out_frac)[0]
    }

    /// Batched generalized pure `M61` oblivious range-reduced Newton-Raphson reciprocal `1 / x` where input `x`
    /// is at `2^in_frac` and output is returned at higher precision `2^out_frac` (`out_frac <= 26`, e.g.,
    /// `out_frac = 26` for 27B vocab `V = 248,320` softmax probabilities without quantization collapse).
    pub fn recip_m61_scaled_slice(&mut self, xs: &[Sh], in_frac: u32, out_frac: u32) -> Vec<Sh> {
        assert!(in_frac <= 28 && out_frac <= 26, "recip_m61_scaled out of safe bounds: in={in_frac}, out={out_frac}");
        let n = xs.len();
        if n == 0 {
            return Vec::new();
        }
        self.stats.nonlin_evals += n as u64;

        let mask = low_mask(POS_LANES as u32);
        let (bits_w, msb_w, ovf) = self.positive_bits_and_msb_packed(xs);
        let (opened, mut rhos) = self.b2a_open_raw(&[(&bits_w, mask), (&msb_w, mask), (&ovf, 1)]);
        self.absorb_overflow_da_bits(&opened[2 * n..3 * n], &rhos[2 * n..3 * n]);

        let k_max_lo = (30i32 - in_frac as i32).max(0);
        let k_max_hi = (59i32 - in_frac as i32).max(0);
        // Lanes i < out_frac have rsh_u = i + 1 - out_frac <= 0 and collapse into ONE Beaver multiply with x_clamped.
        let lo_end = (out_frac as usize).min(POS_LANES);
        let has_lo = lo_end > 0;
        let terms_per_elem = usize::from(has_lo) + (POS_LANES - lo_end);
        let nh = self.holders();
        let mut sel_x = Vec::with_capacity(n * terms_per_elem);
        let mut sel_y = Vec::with_capacity(n * terms_per_elem);
        let mut scale_lo = Vec::with_capacity(n);
        let mut scale_hi = Vec::with_capacity(n);
        let mut prefix = [Sh::default(); POS_LANES + 1];
        let mut row_msb = [Sh::default(); POS_LANES];
        for e in 0..n {
            self.deal_prefix_and_msb_element(
                opened[e],
                rhos[e],
                opened[n + e],
                rhos[n + e],
                &mut prefix,
                &mut row_msb,
            );
            let mut lo = Sh { n: nh as u8, s: [0u64; MAX_HOLDERS] };
            let mut hi = Sh { n: nh as u8, s: [0u64; MAX_HOLDERS] };
            for i in 0..POS_LANES {
                let k_i = i as i32 + 1 - in_frac as i32;
                if i < 30 {
                    let exp_s = (k_max_lo - k_i) as u32;
                    assert!(exp_s <= 29, "recip_m61_scaled lo exp_s {exp_s} > 29");
                    lo.add_scaled_assign(&row_msb[i], 1u64 << exp_s);
                } else {
                    let exp_s = (k_max_hi - k_i) as u32;
                    assert!(exp_s <= 29, "recip_m61_scaled hi exp_s {exp_s} > 29");
                    hi.add_scaled_assign(&row_msb[i], 1u64 << exp_s);
                }
            }
            scale_lo.push(lo);
            scale_hi.push(hi);
            if has_lo {
                let mut lo_w = Sh { n: nh as u8, s: [0u64; MAX_HOLDERS] };
                for i in 0..lo_end {
                    let rsh_u = i as i32 + 1 - out_frac as i32;
                    lo_w.add_scaled_assign(&row_msb[i], pow2_m61(-rsh_u));
                }
                sel_x.push(lo_w);
                sel_y.push(prefix[POS_LANES]);
            }
            for i in lo_end..POS_LANES {
                let rsh_u = i as i32 + 1 - out_frac as i32;
                sel_x.push(row_msb[i]);
                sel_y.push(Self::window_from_prefix(&prefix, i, rsh_u));
            }
        }
        rhos.zeroize();

        let u = self.mul_raw_dot_groups(&sel_x, &sel_y, terms_per_elem);
        drop(sel_x);
        drop(sel_y);

        // Optimal -2*u minimax linear seed on [0.5, 1.0]: y0 = 4*(sqrt(3) - 1) - 2*u (ZERO truncation rounds,
        // max relative error 7.18%, reaching ~1 ULP in 3 NR steps across out_frac <= 26!).
        let one_f = (1u64 << out_frac) as f64;
        let c0 = to_m61((2.92820323 * one_f).round() as i128);
        let mut y: Vec<Sh> = u.iter().map(|&v| Self::sub(Self::pub_const(c0), Self::add(v, v))).collect();

        let two = to_m61(2i128 << out_frac);
        for _ in 0..3 {
            let uy = self.fmul_slice(&u, &y, out_frac);
            let diff: Vec<Sh> = uy.iter().map(|&v| Self::sub(Self::pub_const(two), v)).collect();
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
    pub fn ln_m61(&mut self, p: Sh, frac: u32) -> Sh {
        self.ln_m61_slice(&[p], frac)[0]
    }

    /// Batched oblivious natural logarithm.
    pub fn ln_m61_slice(&mut self, ps: &[Sh], frac: u32) -> Vec<Sh> {
        let n = ps.len();
        if n == 0 {
            return Vec::new();
        }
        self.stats.nonlin_evals += n as u64;
        let mask = low_mask(POS_LANES as u32);
        let (bits_w, msb_w, ovf) = self.positive_bits_and_msb_packed(ps);
        let (opened, mut rhos) = self.b2a_open_raw(&[(&bits_w, mask), (&msb_w, mask), (&ovf, 1)]);
        self.absorb_overflow_da_bits(&opened[2 * n..3 * n], &rhos[2 * n..3 * n]);

        let lo_end = (frac as usize).min(POS_LANES);
        let has_lo = lo_end > 0;
        let terms_per_elem = usize::from(has_lo) + (POS_LANES - lo_end);
        let nh = self.holders();
        let ln2_terms: [u64; POS_LANES] =
            std::array::from_fn(|i| quant_m61(((i as i32 + 1 - frac as i32) as f64) * std::f64::consts::LN_2, frac));
        let mut sel_x = Vec::with_capacity(n * terms_per_elem);
        let mut sel_y = Vec::with_capacity(n * terms_per_elem);
        let mut k_ln2 = Vec::with_capacity(n);
        let mut prefix = [Sh::default(); POS_LANES + 1];
        let mut row_msb = [Sh::default(); POS_LANES];
        for e in 0..n {
            self.deal_prefix_and_msb_element(
                opened[e],
                rhos[e],
                opened[n + e],
                rhos[n + e],
                &mut prefix,
                &mut row_msb,
            );
            let mut kl = Sh { n: nh as u8, s: [0u64; MAX_HOLDERS] };
            for i in 0..POS_LANES {
                kl.add_scaled_assign(&row_msb[i], ln2_terms[i]);
            }
            k_ln2.push(kl);
            if has_lo {
                let mut lo_w = Sh { n: nh as u8, s: [0u64; MAX_HOLDERS] };
                for i in 0..lo_end {
                    let k_i = i as i32 + 1 - frac as i32;
                    lo_w.add_scaled_assign(&row_msb[i], pow2_m61(-k_i));
                }
                sel_x.push(lo_w);
                sel_y.push(prefix[POS_LANES]);
            }
            for i in lo_end..POS_LANES {
                let k_i = i as i32 + 1 - frac as i32;
                sel_x.push(row_msb[i]);
                sel_y.push(Self::window_from_prefix(&prefix, i, k_i));
            }
        }
        rhos.zeroize();

        let u = self.mul_raw_dot_groups(&sel_x, &sel_y, terms_per_elem);
        drop(sel_x);
        drop(sel_y);

        // Center u in [0.5, 1.0) at 0.75: y = (4/3)*(u - 0.75) in [-1/3, +1/3], degree-7 Taylor ln(1 + y).
        let three_qtr = to_m61((0.75 * ((1u64 << frac) as f64)).round() as i128);
        let four_thirds = quant_m61(4.0 / 3.0, frac);
        let ud: Vec<Sh> =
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
        let yc7: Vec<Sh> = y.iter().map(|&v| Self::mul_pub(v, c7)).collect();
        let mut acc: Vec<Sh> = self.trunc_slice(&yc7, frac).into_iter().map(|v| Self::add_pub(v, coeffs[0])).collect();
        for &ck in &coeffs[1..] {
            acc = self.fmul_slice(&y, &acc, frac).into_iter().map(|v| Self::add_pub(v, ck)).collect();
        }
        acc.iter().zip(&k_ln2).map(|(&a, &k)| Self::add(a, k)).collect()
    }

    /// Packed binary 64-entry one-hot `1 << idx` of the 6 index lanes `lo..lo + 6` of each word, in 3 AND rounds.
    fn onehot64_packed(&mut self, words: &BitWords, lo: u32, pre: (BitWords, BitWords)) -> (BitWords, BitWords) {
        let n = words.len();
        let pair = |k: u32| -> (BitWords, BitWords) {
            let mut x = words.broadcast(lo + k, 0b0101);
            x.xor_pub_assign(0b0101);
            x.xor_assign(&words.broadcast(lo + k, 0b1010));
            let mut y = words.broadcast(lo + k + 1, 0b0011);
            y.xor_pub_assign(0b0011);
            y.xor_assign(&words.broadcast(lo + k + 1, 0b1100));
            (x, y)
        };
        let ((x0, y0), (x2, y2), (x4, y4)) = (pair(0), pair(2), pair(4));
        let pre_len = pre.0.len();
        let z = self.and_words(&BitWords::concat(&[&pre.0, &x0, &x2, &x4]), &BitWords::concat(&[&pre.1, &y0, &y2, &y4]));
        let pre_out = z.slice(0..pre_len);
        let oh0 = z.slice(pre_len..pre_len + n);
        let oh1 = z.slice(pre_len + n..pre_len + 2 * n);
        let oh2 = z.slice(pre_len + 2 * n..pre_len + 3 * n);

        let mut bx = oh0.clone();
        bx.xor_assign(&oh0.shl(4));
        bx.xor_assign(&oh0.shl(8));
        bx.xor_assign(&oh0.shl(12));
        let mut by = oh1.broadcast(0, 0xF);
        for k in 1..4u32 {
            by.xor_assign(&oh1.broadcast(k, 0xF << (4 * k)));
        }
        let o16 = self.and_words(&bx, &by);

        let mut cx = o16.clone();
        cx.xor_assign(&o16.shl(16));
        cx.xor_assign(&o16.shl(32));
        cx.xor_assign(&o16.shl(48));
        let mut cy = oh2.broadcast(0, 0xFFFF);
        for k in 1..4u32 {
            cy.xor_assign(&oh2.broadcast(k, 0xFFFF << (16 * k)));
        }
        (self.and_words(&cx, &cy), pre_out)
    }

    /// Batched oblivious 64-segment piecewise Hermite cubic spline over `[lo_int, lo_int + 16)` (width `0.25`
    /// per segment) with fused zero-allocation daBit B2A contraction (avoids materializing `82 * n` `Sh` values).
    fn eval_hermite64_slice(
        &mut self,
        xs: &[Sh],
        lo_int: i64,
        frac: u32,
        table: &[(u64, u64, u64, u64); 64],
        above: Above<'_>,
    ) -> Vec<Sh> {
        let n = xs.len();
        if n == 0 {
            return Vec::new();
        }
        self.stats.nonlin_evals += n as u64;
        let one = 1i64 << frac;
        let shift_pub = to_m61((-lo_int * one) as i128);
        let x_sh: Vec<Sh> = xs.iter().map(|&x| Self::add_pub(x, shift_pub)).collect();
        let s = self.signed_bits_packed(&x_sh);

        let hi_start = frac + 4;
        let idx_lo = frac - 2;
        let hi_mask = low_mask(58) & !low_mask(hi_start);
        let mut h = s.and_pub(hi_mask);
        let (a0, a1) = Self::audit_and_inputs(&s);
        let pre_in = (BitWords::concat(&[&a0, &h]), BitWords::concat(&[&a1, &h.shr(1)]));
        let (onehot, pre) = self.onehot64_packed(&s, idx_lo, pre_in);
        let ovf = Self::audit_or_words(&s, &pre.slice(0..n));
        h.xor_assign(&h.shr(1));
        h.xor_assign(&pre.slice(n..2 * n));
        let span = 58 - hi_start;
        let mut d = 2u32;
        while d < span {
            let shifted = h.shr(d);
            let and = if d <= 4 { self.and_words_inner(&h, &shifted) } else { self.and_words(&h, &shifted) };
            h.xor_assign(&shifted);
            h.xor_assign(&and);
            d <<= 1;
        }
        let nonneg = s.shr(58).and_pub(1);
        let hi_or = h.shr(hi_start).and_pub(1);
        let above_bit = self.and_words(&nonneg, &hi_or);
        let mut flags = nonneg;
        flags.xor_assign(&above_bit);
        flags.xor_assign(&above_bit.shl(1));
        flags.xor_assign(&s.and_pub(low_mask(idx_lo)).shl(2));
        let flag_mask = low_mask(idx_lo + 2);
        let (opened, mut rhos) = self.b2a_open_raw(&[(&flags, flag_mask), (&onehot, u64::MAX), (&ovf, 1)]);
        drop(flags);
        drop(onehot);
        drop(ovf);
        drop(h);
        drop(s);
        drop(x_sh);
        self.absorb_overflow_da_bits(&opened[2 * n..3 * n], &rhos[2 * n..3 * n]);

        // Fuse daBit arithmetic sharing directly into (in_win, above_sh, t_sh, cs[0..4]) using stack accumulators!
        let nh = self.holders();
        let mut in_win = Vec::with_capacity(n);
        let mut above_sh = Vec::with_capacity(n);
        let mut t_sh = Vec::with_capacity(n);
        let mut cs = [Vec::with_capacity(n), Vec::with_capacity(n), Vec::with_capacity(n), Vec::with_capacity(n)];
        let mut rk = [0u64; MAX_HOLDERS];
        let mut t_acc = [0u128; MAX_HOLDERS];
        let mut c_acc = [[0u128; MAX_HOLDERS]; 4];
        for e in 0..n {
            let (vf, rf) = (opened[e], rhos[e]);
            // Lane 0: in_win
            self.offline.deal_into(rf & 1, &mut rk[..nh]);
            let mut iw = Sh { n: nh as u8, s: [0u64; MAX_HOLDERS] };
            for lane in 0..nh {
                iw.s[lane] = if (vf & 1) != 0 { fast_m61_sub(1, rk[lane]) } else { rk[lane] };
            }
            in_win.push(iw);
            // Lane 1: above
            self.offline.deal_into((rf >> 1) & 1, &mut rk[..nh]);
            let mut ab = Sh { n: nh as u8, s: [0u64; MAX_HOLDERS] };
            for lane in 0..nh {
                ab.s[lane] = if ((vf >> 1) & 1) != 0 { fast_m61_sub(1, rk[lane]) } else { rk[lane] };
            }
            above_sh.push(ab);
            // Lanes 2..2 + idx_lo: t_sh
            t_acc[..nh].fill(0);
            for j in 0..idx_lo as usize {
                let bit_pos = 2 + j;
                self.offline.deal_into((rf >> bit_pos) & 1, &mut rk[..nh]);
                let flip = ((vf >> bit_pos) & 1) != 0;
                let w = (1u64 << bit_pos) as u128;
                for lane in 0..nh {
                    let b = if flip { fast_m61_sub(1, rk[lane]) } else { rk[lane] };
                    t_acc[lane] = t_acc[lane].wrapping_add((b as u128).wrapping_mul(w));
                }
            }
            let mut t_elem = Sh { n: nh as u8, s: [0u64; MAX_HOLDERS] };
            for lane in 0..nh {
                t_elem.s[lane] = fast_m61_reduce128(t_acc[lane]);
            }
            t_sh.push(t_elem);

            // 64 one-hot lanes contracted directly against table[0..64] into 4 spline coefficient shares.
            let (vo, ro) = (opened[n + e], rhos[n + e]);
            for k in 0..4 {
                c_acc[k][..nh].fill(0);
            }
            for idx in 0..64usize {
                self.offline.deal_into((ro >> idx) & 1, &mut rk[..nh]);
                let flip = ((vo >> idx) & 1) != 0;
                if flip {
                    for lane in 0..nh {
                        rk[lane] = fast_m61_sub(1, rk[lane]);
                    }
                }
                let (k0, k1, k2, k3) = table[idx];
                let ks = [k0 as u128, k1 as u128, k2 as u128, k3 as u128];
                for k in 0..4 {
                    let kc = ks[k];
                    for lane in 0..nh {
                        c_acc[k][lane] = c_acc[k][lane].wrapping_add((rk[lane] as u128).wrapping_mul(kc));
                    }
                }
                if idx == 31 {
                    for k in 0..4 {
                        for lane in 0..nh {
                            c_acc[k][lane] = fast_m61_reduce128(c_acc[k][lane]) as u128;
                        }
                    }
                }
            }
            for k in 0..4 {
                let mut ce = Sh { n: nh as u8, s: [0u64; MAX_HOLDERS] };
                for lane in 0..nh {
                    ce.s[lane] = fast_m61_reduce128(c_acc[k][lane]);
                }
                cs[k].push(ce);
            }
        }
        rhos.zeroize();
        drop(rhos);
        drop(opened);

        let [mut c0, mut c1, mut c2, c3] = cs;
        let tc3 = self.fmul_slice(&t_sh, &c3, frac);
        drop(c3);
        for (a, b) in c2.iter_mut().zip(&tc3) {
            a.add_assign(b);
        }
        drop(tc3);
        let tacc = self.fmul_slice(&t_sh, &c2, frac);
        drop(c2);
        for (a, b) in c1.iter_mut().zip(&tacc) {
            a.add_assign(b);
        }
        drop(tacc);
        let tacc = self.fmul_slice(&t_sh, &c1, frac);
        drop(c1);
        drop(t_sh);
        for (a, b) in c0.iter_mut().zip(&tacc) {
            a.add_assign(b);
        }
        drop(tacc);
        let poly = c0;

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
    pub fn sigmoid_m61(&mut self, x: Sh, frac: u32) -> Sh {
        self.sigmoid_m61_slice(&[x], frac)[0]
    }

    /// Batched `sigmoid` spline.
    pub fn sigmoid_m61_slice(&mut self, xs: &[Sh], frac: u32) -> Vec<Sh> {
        let sg = |z: f64| 1.0 / (1.0 + (-z).exp());
        let dsg = |z: f64| {
            let s = 1.0 / (1.0 + (-z).exp());
            s * (1.0 - s)
        };
        let table = Self::hermite64_table(-8.0, frac, sg, dsg);
        self.eval_hermite64_slice(xs, -8, frac, &table, Above::Public(1u64 << frac))
    }

    /// Pure `M61` oblivious 64-segment piecewise Hermite cubic spline for `softplus(x)` on `[-8, 8]`, linear above 8.
    pub fn softplus_m61(&mut self, x: Sh, frac: u32) -> Sh {
        self.softplus_m61_slice(&[x], frac)[0]
    }

    /// Batched `softplus` spline.
    pub fn softplus_m61_slice(&mut self, xs: &[Sh], frac: u32) -> Vec<Sh> {
        let sp = |z: f64| if z > 20.0 { z } else { z.exp().ln_1p() };
        let sg = |z: f64| 1.0 / (1.0 + (-z).exp());
        let table = Self::hermite64_table(-8.0, frac, sp, sg);
        self.eval_hermite64_slice(xs, -8, frac, &table, Above::Secret(xs))
    }

    /// Pure `M61` oblivious 64-segment piecewise Hermite cubic spline for `exp(x)` on `[-16, 0]`.
    pub fn exp_neg_m61(&mut self, x: Sh, frac: u32) -> Sh {
        self.exp_neg_m61_slice(&[x], frac)[0]
    }

    /// Batched `exp` spline on `[-16, 0]`.
    pub fn exp_neg_m61_slice(&mut self, xs: &[Sh], frac: u32) -> Vec<Sh> {
        let ex = |z: f64| z.exp();
        let table = Self::hermite64_table(-16.0, frac, ex, ex);
        self.eval_hermite64_slice(xs, -16, frac, &table, Above::Public(1u64 << frac))
    }

    // -----------------------------------------------------------------------------------------------------
    // Genuine Share-Domain Conversions M61 <-> Z_q, M31, Q_STREAM & 2-Prime Garner CRT (batched, ZERO open_raw!)
    // -----------------------------------------------------------------------------------------------------

    /// Convert a secret-shared signed integer `[x]` in `M61` across the **full** `[-2^58, 2^58 - 1]` range
    /// into Shamir shares over prime `F_q` via 1-round uniform-pad masking with exact rejection-sampled pads
    /// (`TVD == 0`). Zero `open_raw`!
    pub fn convert_m61_to_mod_q(&mut self, x: Sh, q: u64) -> ShQ {
        self.convert_m61_to_mod_q_slice(&[x], q)[0]
    }

    /// Batched [`Self::convert_m61_to_mod_q`]: ONE round, `8 B` per element.
    pub fn convert_m61_to_mod_q_slice(&mut self, xs: &[Sh], q: u64) -> Vec<ShQ> {
        self.convert_m61_to_mod_qs_slice(xs, &[q]).swap_remove(0)
    }

    /// Batched conversion into several prime moduli at once (e.g. both 2-prime CRT limbs): the SAME uniformly
    /// masked opening `c = (x + 2^58 + r) mod M61` serves every modulus because the dealer supplies `[r]_q` and
    /// `[r_60]_q` for each `q`. ONE round and `8 B` per element regardless of `qs.len()`. Returns `[q][element]`.
    ///
    /// Holder `h` computes `(c - 2^58) + w * (M61 mod q) - [r]_q` with `w = (1 - c_60) [r_60]_q`, all public
    /// terms added on every lane (constant polynomial).
    pub fn convert_m61_to_mod_qs_slice(&mut self, xs: &[Sh], qs: &[u64]) -> Vec<Vec<ShQ>> {
        assert!(qs.iter().all(|&q| q > MAX_HOLDERS as u64), "convert_m61_to_mod_q modulus too small");
        let mut outs: Vec<Vec<ShQ>> = qs.iter().map(|_| Vec::with_capacity(xs.len())).collect();
        if xs.is_empty() {
            return outs;
        }
        let off = SIGNED_OFFSET; // x' = x + 2^58 in [0, 2^59) < 2^60 across full [-2^58, 2^58 - 1]!
        let mut masked = Vec::with_capacity(xs.len());
        let mut corr: Vec<Vec<(ShQ, ShQ)>> = Vec::with_capacity(xs.len());
        for &x in xs {
            let r = self.offline.rng.m61();
            let r_sh = self.offline.deal_u64(r);
            corr.push(
                qs.iter().map(|&q| (self.offline.deal_mod_q(r, q), self.offline.deal_mod_q((r >> 60) & 1, q))).collect(),
            );
            masked.push(Self::add(Self::add_pub(x, off), r_sh));
        }
        let cs = self.open_masked_batch(OpenKind::MaskedSum, &masked);
        let nh = self.holders();
        for (&c, corr_x) in cs.iter().zip(&corr) {
            let c_msb = (c >> 60) & 1;
            for ((&q, (r_q, r_msb_q)), out_q) in qs.iter().zip(corr_x).zip(outs.iter_mut()) {
                let m61_mod_q = M61 % q;
                let pub_term = mod_sub(c % q, off % q, q);
                let mut lanes = [0u64; MAX_HOLDERS];
                for (h, lane) in lanes.iter_mut().enumerate().take(nh) {
                    let w_h = if c_msb == 0 { r_msb_q.lane(h) } else { 0 };
                    *lane = mod_add(mod_sub(mod_mul(w_h, m61_mod_q, q), r_q.lane(h), q), pub_term, q);
                }
                out_q.push(ShQ::from_lanes(&lanes[..nh]));
            }
        }
        self.stats.rounds += 1;
        self.stats.comm_bytes_per_party += 8 * xs.len() as u64;
        outs
    }

    /// Convert Shamir shares over prime `F_q` (`MAX_HOLDERS < q < M61`) of an **unsigned** `u in [0, q - 1]` into
    /// exact `M61` shares `[u]` via uniform-pad masking and an exact `ceil(log2(q))`-bit packed Kogge-Stone wrap
    /// comparison `[c_q < s]`.
    pub fn convert_unsigned_mod_q_to_m61(&mut self, u_q: ShQ, q: u64) -> Sh {
        self.convert_unsigned_mod_q_to_m61_slice(&[u_q], q)[0]
    }

    /// Batched unsigned `Z_q -> M61` lift: 1 opening round, `ceil(log2(q_bits + 1))` packed AND rounds, and
    /// 1 B2A round for the whole batch (`q_bits = 31`: 7 rounds; `Q_STREAM`: 8 rounds).
    pub fn convert_unsigned_mod_q_to_m61_slice(&mut self, us: &[ShQ], q: u64) -> Vec<Sh> {
        assert!(q > MAX_HOLDERS as u64 && q < M61, "convert_unsigned_mod_q_to_m61 modulus {q} out of range");
        if us.is_empty() {
            return Vec::new();
        }
        let q_bits = 64 - (q - 1).leading_zeros();
        let n = us.len();
        let nh = self.holders();
        let mut s_m61 = Vec::with_capacity(n);
        let mut s_vals = Vec::with_capacity(n);
        let mut masked = Vec::with_capacity(n);
        for u_q in us {
            // Offline uniform mask s in [0, q) shared over F_q (rejection-sampled), over M61, and as packed bits.
            let s = self.offline.rng.below(q);
            let s_q = self.offline.deal_mod_q(s, q);
            s_m61.push(self.offline.deal_u64(s));
            s_vals.push(s);
            let lanes: Vec<u64> = (0..nh).map(|h| mod_add(u_q.lane(h) % q, s_q.lane(h), q)).collect();
            masked.push(ShQ::from_lanes(&lanes));
        }
        let s_bin = self.offline.deal_bits(&s_vals);
        s_vals.zeroize();
        let cqs = self.open_mod_q_batch(OpenKind::ModQ, q, &masked);
        self.stats.rounds += 1;
        self.stats.comm_bytes_per_party += (q_bits as u64).div_ceil(8) * n as u64;

        // [c_q >= s] = carry-out of c_q + ~s + 1 over q_bits lanes (carry-in folded as lane 0).
        let ns = s_bin.xor_pub(low_mask(q_bits));
        let mut g = ns.and_pub_each(&cqs).shl(1).xor_pub(1);
        let mut p = ns.xor_pub_each(&cqs).shl(1);
        self.kogge_stone(&mut g, &mut p, q_bits + 1);
        let lt = g.shr(q_bits).and_pub(1).xor_pub(1);
        let w = self.b2a_round(&[(&lt, 1)]).swap_remove(0);
        (0..n)
            .map(|i| Self::add(Self::sub(Self::pub_const(cqs[i]), s_m61[i]), Self::mul_pub(w[i], q)))
            .collect()
    }

    /// Convert Shamir shares over an odd prime `q` (`MAX_HOLDERS < q < M61`) of a centered signed
    /// `y in [-(q - 1)/2, +(q - 1)/2]` into `M61` shares `[y]` (exact at both endpoints).
    pub fn convert_mod_q_to_m61(&mut self, y_q: ShQ, q: u64) -> Sh {
        self.convert_mod_q_to_m61_slice(&[y_q], q)[0]
    }

    /// Batched centered `Z_q -> M61` lift.
    pub fn convert_mod_q_to_m61_slice(&mut self, ys: &[ShQ], q: u64) -> Vec<Sh> {
        assert!((q & 1) == 1 && q > MAX_HOLDERS as u64 && q < M61, "convert_mod_q_to_m61 requires odd prime q < M61");
        let off_q = (q - 1) >> 1;
        let shifted: Vec<ShQ> = ys.iter().map(|y| y.add_pub(off_q, q)).collect();
        self.convert_unsigned_mod_q_to_m61_slice(&shifted, q)
            .into_iter()
            .map(|u| Self::sub(u, Self::pub_const(off_q)))
            .collect()
    }

    /// Convert Shamir shares modulo `M31 = 2^31 - 1` (symmetric signed `y in [-(2^30 - 1), +(2^30 - 1)]`,
    /// including `+2^30 - 1` without sign flip) into `M61`.
    pub fn convert_m31_to_m61(&mut self, y_m31: ShQ) -> Sh {
        self.convert_mod_q_to_m61(y_m31, (1u64 << 31) - 1)
    }

    /// Convert Shamir shares modulo `Q_STREAM` (a centered noisy RLWE phase `z = Delta * y_q + e_total`)
    /// directly into `M61` shares `[z]` for oblivious MPC rounding `ctx.trunc([z], delta_bits)`.
    pub fn convert_q_stream_to_m61(&mut self, z_q: ShQ, q_stream: u64) -> Sh {
        self.convert_mod_q_to_m61(z_q, q_stream)
    }

    /// Oblivious 2-prime Garner CRT lift from Shamir shares modulo `(p1, p2)` (`p1 * p2 > 2^59`) into `M61`.
    pub fn convert_crt2_to_m61(&mut self, y_p1: ShQ, p1: u64, y_p2: ShQ, p2: u64, inv_p1_mod_p2: u64) -> Sh {
        self.convert_crt2_to_m61_slice(&[y_p1], p1, &[y_p2], p2, inv_p1_mod_p2)[0]
    }

    /// Batched oblivious 2-prime Garner CRT lift into `M61` shares for any signed `y in [-2^58, 2^58 - 1]`.
    ///
    /// Shifts both limbs by `SIGNED_OFFSET = 2^58`, lifts `u1 in [0, p1)` into `M61`, converts `[u1]` to `Z_{p2}`,
    /// computes `[t] = [(u2 - u1) * p1^-1 mod p2]` locally, lifts `t in [0, p2)` into `M61`, and recombines the
    /// exact integer `[y] = [u1] + p1 * [t] - 2^58` locally. Three batched conversions for the whole tensor.
    pub fn convert_crt2_to_m61_slice(
        &mut self,
        y_p1: &[ShQ],
        p1: u64,
        y_p2: &[ShQ],
        p2: u64,
        inv_p1_mod_p2: u64,
    ) -> Vec<Sh> {
        assert!((p1 as u128) * (p2 as u128) > (2u128 * SIGNED_OFFSET as u128), "CRT modulus must exceed 2^59");
        assert_eq!(y_p1.len(), y_p2.len(), "convert_crt2_to_m61_slice length mismatch");
        let off_p1 = SIGNED_OFFSET % p1;
        let off_p2 = SIGNED_OFFSET % p2;
        let u1_p1: Vec<ShQ> = y_p1.iter().map(|y| y.add_pub(off_p1, p1)).collect();

        let u1_m61 = self.convert_unsigned_mod_q_to_m61_slice(&u1_p1, p1);
        let u1_p2 = self.convert_m61_to_mod_q_slice(&u1_m61, p2);
        let nh = self.holders();
        let t_p2: Vec<ShQ> = y_p2
            .iter()
            .zip(&u1_p2)
            .map(|(y, u1)| {
                let u2 = y.add_pub(off_p2, p2);
                let lanes: Vec<u64> = (0..nh)
                    .map(|h| mod_mul(mod_sub(u2.lane(h), u1.lane(h), p2), inv_p1_mod_p2 % p2, p2))
                    .collect();
                ShQ::from_lanes(&lanes)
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

/// Verification audit for multi-dealer offline sharing and Beaver triple sacrificing.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct DealerAudit {
    pub dealers_checked: usize,
    pub valid_dealers: Vec<usize>,
    pub blamed_dealers: Vec<usize>,
    pub triples_checked: usize,
    pub triples_accepted: usize,
    pub corrupt_triple_indices: Vec<usize>,
}

impl MpcCtx {
    /// Verifiable multi-dealer sharing over `M61`: `K` independent dealers each contribute a batch of degree-`t`
    /// shares (`dealer_batches[d].len() == L`). Each dealer's batch is folded with 2 independent uniform
    /// challenges (`2^-122` soundness) and checked against the committee's degree-`<= t` dual code over all
    /// non-dead holders (`>= t + 2` required). Corrupt dealers dealing any degree-`> t` share are blamed and
    /// excluded without abort; valid dealers' shares are summed so no coalition of `< valid_dealers.len()`
    /// dealers learns the combined secret.
    pub fn combine_multi_dealer_shares(&mut self, dealer_batches: &[Vec<Sh>]) -> Result<(Vec<Sh>, DealerAudit), String> {
        if dealer_batches.is_empty() {
            return Err("combine_multi_dealer_shares: no dealer batches supplied".into());
        }
        let batch_len = dealer_batches[0].len();
        if dealer_batches.iter().any(|b| b.len() != batch_len) {
            return Err("combine_multi_dealer_shares: mismatched dealer batch lengths".into());
        }
        let live: Vec<usize> = (0..self.holders()).filter(|&h| !self.engine.dead[h]).collect();
        let t = self.committee().t;
        if live.len() < t + 2 {
            return Err(format!("combine_multi_dealer_shares: need >= t + 2 = {} live holders, got {}", t + 2, live.len()));
        }
        let pq = self.engine.prime_quorum(M61, live);
        let nh = self.holders();
        let mut audit = DealerAudit { dealers_checked: dealer_batches.len(), ..DealerAudit::default() };
        let mut combined = vec![Sh { n: nh as u8, s: [0u64; MAX_HOLDERS] }; batch_len];
        let mut gammas = vec![0u64; 2 * batch_len];
        for g in &mut gammas {
            *g = self.engine.verifier_rng.m61();
        }
        let m = pq.basis.holders.len();
        for (d, batch) in dealer_batches.iter().enumerate() {
            // Strictly enforce canonical `< M61` residues on EVERY holder lane (and full lane count)
            // before folding or summing, preventing non-canonical lanes such as `u64::MAX` (`== 7 mod M61`)
            // from passing modular checks and shifting `fast_m61_add` by 8 to frame an honest holder.
            let mut valid = batch
                .iter()
                .all(|sh| sh.active_len() >= nh && sh.s[..nh].iter().all(|&v| v < M61));
            if valid {
                for rep in 0..2 {
                    let mut acc = [0u128; MAX_HOLDERS];
                    let g_slice = &gammas[rep * batch_len..(rep + 1) * batch_len];
                    for (i, sh) in batch.iter().enumerate() {
                        let g = g_slice[i] as u128;
                        for j in 0..m {
                            let h = pq.basis.holders[j];
                            acc[j] = acc[j].wrapping_add((sh.s[h] as u128).wrapping_mul(g));
                        }
                        // Reduce every 16 terms: `16 * (M61 - 1)^2 + (M61 - 1) < 2^126 << 2^128`.
                        if (i & 15) == 15 {
                            for j in 0..m {
                                acc[j] = fast_m61_reduce128(acc[j]) as u128;
                            }
                        }
                    }
                    let mut ys = [0u64; MAX_HOLDERS];
                    for j in 0..m {
                        ys[j] = fast_m61_reduce128(acc[j]);
                    }
                    for r in 0..pq.nprobes {
                        let mut syn = 0u128;
                        for j in 0..m {
                            syn = syn.wrapping_add((pq.probes[r][j] as u128).wrapping_mul(ys[j] as u128));
                            if (j & 15) == 15 {
                                syn = fast_m61_reduce128(syn) as u128;
                            }
                        }
                        if fast_m61_reduce128(syn) != 0 {
                            valid = false;
                            break;
                        }
                    }
                    if !valid {
                        break;
                    }
                }
            }
            if valid {
                audit.valid_dealers.push(d);
                for (dst, src) in combined.iter_mut().zip(batch) {
                    dst.add_assign(src);
                }
            } else {
                audit.blamed_dealers.push(d);
            }
        }
        if audit.valid_dealers.is_empty() {
            return Err("combine_multi_dealer_shares: all dealers failed degree-t verification".into());
        }
        Ok((combined, audit))
    }

    /// Beaver triple sacrifice verification (SPDZ / Damgard-Nielsen): given pairs of candidate triples
    /// `((a_i, b_i, c_i), (a'_i, b'_i, c'_i))` from an untrusted or multi-dealer source, sacrifices the second
    /// triple of each pair to verify `c_i == a_i * b_i` over `M61` (`<= 2^-61` soundness error per sacrifice;
    /// chain two independent sacrifices for `<= 2^-122`) without opening or leaking any accepted `(a_i, b_i, c_i)`.
    /// Corrupt triples are filtered out and indexed in [`DealerAudit::corrupt_triple_indices`] with zero abort.
    pub fn verify_beaver_triples_sacrifice(
        &mut self,
        pairs: &[((Sh, Sh, Sh), (Sh, Sh, Sh))],
    ) -> (Vec<(Sh, Sh, Sh)>, DealerAudit) {
        let m = pairs.len();
        let mut audit = DealerAudit { triples_checked: m, ..DealerAudit::default() };
        if m == 0 {
            return (Vec::new(), audit);
        }
        let mut rhos = Vec::with_capacity(m);
        let mut uv_shares = Vec::with_capacity(2 * m);
        for &((a, b, _), (ap, bp, _)) in pairs {
            let rho = loop {
                let r = self.engine.verifier_rng.m61();
                if r != 0 {
                    break r;
                }
            };
            rhos.push(rho);
            uv_shares.push(Self::sub(Self::mul_pub(a, rho), ap));
            uv_shares.push(Self::sub(b, bp));
        }
        let uv_open = self.open_masked_batch(OpenKind::Beaver, &uv_shares);
        let mut sigmas = Vec::with_capacity(m);
        for (i, &((_, _, c), (ap, bp, cp))) in pairs.iter().enumerate() {
            let rho = rhos[i];
            let u = uv_open[2 * i];
            let v = uv_open[2 * i + 1];
            let uv = fast_m61_mul(u, v);
            // sigma = rho * c - c' - u * b' - v * a' - u * v == 0 iff rho*(c - a*b) == (c' - a'*b').
            let mut s = Self::sub(Self::mul_pub(c, rho), cp);
            s = Self::sub(s, Self::mul_pub(bp, u));
            s = Self::sub(s, Self::mul_pub(ap, v));
            s = Self::sub(s, Self::pub_const(uv));
            sigmas.push(s);
        }
        let opened_sigmas = self.open_masked_batch(OpenKind::Beaver, &sigmas);
        let mut accepted = Vec::with_capacity(m);
        for (i, (&sig, &(triple, _))) in opened_sigmas.iter().zip(pairs).enumerate() {
            if sig == 0 {
                accepted.push(triple);
            } else {
                audit.corrupt_triple_indices.push(i);
            }
        }
        audit.triples_accepted = accepted.len();
        (accepted, audit)
    }
}

/// Above-window value of a spline evaluation: a public constant or a per-element secret (identity tail).
enum Above<'a> {
    Public(u64),
    Secret(&'a [Sh]),
}

/// Online state of a batch of packed masked additions `x_off = (c + ~r + cin) mod 2^61`.
struct PackedSums {
    /// Publicly opened uniformly masked `c = (x_off + r) mod M61`.
    c: Vec<u64>,
    /// Sum bits `s_0..s_60` of `x_off` (lanes 0..=60).
    s: BitWords,
    /// Lane `k` = carry INTO bit `k` of `c + ~r + cin`; lane 61 = carry-out `C_61`.
    carry: BitWords,
    /// `[r >> hi_shift]` when requested (zero share otherwise).
    r_hi: Vec<Sh>,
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

#[cfg(test)]
mod foreign_context_tests {
    use super::*;

    #[test]
    fn owns_masked_matrix_distinguishes_local_and_foreign_contexts() {
        let mut ctx_a = MpcCtx::new(0x101, 16);
        let mut ctx_b = MpcCtx::new(0x202, 16);
        let sh_a: Vec<Sh> = (0..6).map(|i| ctx_a.share_f64(i as f64 * 0.25, 16)).collect();
        let sh_b: Vec<Sh> = (0..6).map(|i| ctx_b.share_f64(i as f64 * 0.5, 16)).collect();

        let ma = ctx_a.mask_matrix(&sh_a, 2, 3);
        let ma_t = ma.transpose();
        let mb_foreign = ctx_b.mask_matrix(&sh_b, 3, 2);

        assert!(ctx_a.owns_masked_matrix(&ma));
        assert!(ctx_a.owns_masked_matrix(&ma_t));
        assert!(!ctx_a.owns_masked_matrix(&mb_foreign));
        assert!(ctx_b.owns_masked_matrix(&mb_foreign));

        // Same-context multiplication succeeds and matches transposed dimensions (2x3) * (3x2) -> 2x2.
        let prod = ctx_a.matmul_masked(&ma, &ma_t, 16);
        assert_eq!(prod.len(), 4);
    }

    #[test]
    #[should_panic(expected = "foreign MpcCtx offline dealer")]
    fn matmul_masked_rejects_foreign_left_operand() {
        let mut ctx_a = MpcCtx::new(0x303, 16);
        let mut ctx_b = MpcCtx::new(0x404, 16);
        let sh_foreign: Vec<Sh> = (0..6).map(|i| ctx_a.share_f64((i + 1) as f64, 16)).collect();
        let sh_local: Vec<Sh> = (0..6).map(|i| ctx_b.share_f64((i + 2) as f64, 16)).collect();

        // Populate matching pad slot index 0 in BOTH contexts so without the `Rc::ptr_eq` guard
        // `ctx_b` would silently index its own `matrix_pads[0]` instead of panicking!
        let foreign_a = ctx_a.mask_matrix(&sh_foreign, 2, 3);
        let local_b = ctx_b.mask_matrix(&sh_local, 3, 2);
        let _ = ctx_b.matmul_masked(&foreign_a, &local_b, 16);
    }

    #[test]
    #[should_panic(expected = "foreign MpcCtx offline dealer")]
    fn matmul_masked_raw_rejects_foreign_transposed_right_operand() {
        let mut ctx_a = MpcCtx::new(0x505, 16);
        let mut ctx_b = MpcCtx::new(0x606, 16);
        let sh_local: Vec<Sh> = (0..6).map(|i| ctx_a.share_f64((i + 1) as f64, 16)).collect();
        let sh_foreign: Vec<Sh> = (0..6).map(|i| ctx_b.share_f64((i + 2) as f64, 16)).collect();

        let local_a = ctx_a.mask_matrix(&sh_local, 2, 3);
        let foreign_b_t = ctx_b.mask_matrix(&sh_foreign, 2, 3).transpose();
        let _ = ctx_a.matmul_masked_raw(&local_a, &foreign_b_t);
    }

    /// Regression test: a coalition of `c = t` corrupt holders MUST NOT be able to forge a valid
    /// third-party `SlashReceipt` framing an honest holder on either `(1, 3, 0)` or `(3, 13, 2)`.
    #[test]
    fn slash_receipt_rejects_framing_by_t_colluding_holders_on_1_3_0_and_3_13_2() {
        for (t, n, e) in [(1usize, 3usize, 0usize), (3usize, 13usize, 2usize)] {
            let committee = Committee::new(t, n, e).unwrap();
            let ctx = MpcCtx::with_committee(0xB100 + n as u64, 18, committee.clone(), FaultPlan::default()).unwrap();
            let roster = ctx.holder_roster().clone();
            let sid = *ctx.session_id();
            let seq = 7u64;
            let kind = OpenKind::Beaver;

            // Honest secret polynomial P*(x) = 42 + 17*x (degree <= t), evaluated at alpha_h = h + 1.
            let p_star = |x: u64| m61_add(42, m61_mul(17, x));
            let victim = 0usize;
            // Coalition chooses `t` honest holders {1..=t} plus `t` colluding holders {t+1..=2*t}
            // (for (1, 3, 0): honest={1}, corrupt={2}; for (3, 13, 2): honest={1,2,3}, corrupt={4,5,6}).
            // Forged degree-t polynomial Q(x) = P*(x) + prod_{h in honest}(x - alpha_h) matches P* on
            // all `t` honest holders, differs at victim, and is signed by all `t` corrupt holders!
            let honest_set: Vec<usize> = (1..=t).collect();
            let corrupt_set: Vec<usize> = (t + 1..=2 * t).collect();
            let q_forged = |x: u64| -> u64 {
                let mut vanish = 1u64;
                for &hh in &honest_set {
                    vanish = m61_mul(vanish, m61_sub(x, (hh + 1) as u64));
                }
                m61_add(p_star(x), vanish)
            };

            let victim_honest_val = p_star((victim + 1) as u64);
            let forged_expected = q_forged((victim + 1) as u64);
            assert_ne!(victim_honest_val, forged_expected);

            let sign_single = |h: usize, val: u64| -> SignedShareAttestation {
                let leaves = vec![merkle_leaf_hash(0, &[val])];
                let (batch_root, merkle_proof) = build_merkle_proof(leaves, 0);
                let digest = batch_attestation_message(&sid, seq, kind, M61, 0, 1, h, &batch_root);
                let stmt = roster
                    .statement(h, FraudKind::OffCodewordShare, &sid, seq, digest)
                    .unwrap();
                SignedShareAttestation {
                    holder: h,
                    leaf_words: vec![val],
                    batch_root,
                    merkle_proof,
                    signature: stmt.sign(&ctx.engine.holder_keys[h]).0.to_vec(),
                }
            };

            let liar_att = sign_single(victim, victim_honest_val);
            let mut corrs = Vec::with_capacity(2 * t);
            for &hh in &honest_set {
                corrs.push(sign_single(hh, p_star((hh + 1) as u64)));
            }
            for &ch in &corrupt_set {
                corrs.push(sign_single(ch, q_forged((ch + 1) as u64)));
            }
            assert_eq!(corrs.len(), 2 * t);

            let mut forged = SlashReceipt {
                holder: victim,
                kind,
                session_id: sid,
                opening_seq: seq,
                value_index: 0,
                field_modulus: M61,
                gf2_k: 0,
                bit_lane: 0,
                batch_len: 1,
                sent: victim_honest_val,
                expected: forged_expected,
                liar_attestation: liar_att,
                corroborators: corrs,
                digest: [0u8; 32],
            };
            forged.digest = forged.compute_digest();

            let err = forged
                .verify(&committee, &roster, &sid, &[])
                .expect_err("coalition of t colluding holders MUST NOT forge a valid SlashReceipt");
            assert!(
                err.contains("corroborators"),
                "expected insufficient corroborators error for ({t},{n},{e}), got: {err}"
            );
        }
    }

    /// Regression test: `combine_multi_dealer_shares` and `Sh::try_from_lanes` MUST reject
    /// non-canonical lanes `>= M61` (such as `u64::MAX`, which satisfies `2^64 - 1 == 7 mod M61`
    /// under modular reduction but shifts `fast_m61_add` by 8).
    #[test]
    fn combine_multi_dealer_shares_rejects_non_canonical_u64_max_lane() {
        assert!(Sh::try_from_lanes(&[M61, 1, 2]).is_err());
        assert!(Sh::try_from_lanes(&[u64::MAX, 1, 2]).is_err());

        let committee = Committee::new(3, 13, 2).unwrap();
        let mut ctx = MpcCtx::with_committee(0x4200, 18, committee, FaultPlan::default()).unwrap();
        let nh = ctx.holders();

        // Build 64 shares per dealer so the `u128` folding loop also exercises multiple reductions.
        let batch_len = 64usize;
        let honest_batch: Vec<Sh> = (0..batch_len)
            .map(|i| ctx.share_int(((M61 - 5) - (i as u64 % 3)) as i128))
            .collect();

        // Corrupt dealer deals a valid degree-3 polynomial whose lane at victim h=0 is 7,
        // then replaces canonical 7 with non-canonical `u64::MAX` (`2^64 - 1 == 7 mod M61`)!
        let mut poison_batch: Vec<Sh> = (0..batch_len)
            .map(|i| ctx.share_int((100 + i as u64) as i128))
            .collect();
        // Construct a share whose degree-3 polynomial evaluates to 7 at holder 0 (alpha_0 = 1):
        // constant polynomial f(x) = 7 has every lane == 7.
        let mut raw_poison = [7u64; MAX_HOLDERS];
        raw_poison[0] = u64::MAX; // 2^64 - 1 == 7 mod M61, but >= M61!
        poison_batch[0] = Sh::from_raw(nh, raw_poison);

        let (combined, audit) = ctx
            .combine_multi_dealer_shares(&[honest_batch.clone(), poison_batch])
            .unwrap();
        assert_eq!(audit.valid_dealers, vec![0]);
        assert_eq!(audit.blamed_dealers, vec![1], "dealer with u64::MAX lane MUST be blamed and excluded");
        for i in 0..batch_len {
            assert_eq!(combined[i], honest_batch[i]);
            assert_eq!(ctx.open_u64(combined[i]), (M61 - 5) - (i as u64 % 3));
        }

        // All-corrupt dealer batches MUST fail outright.
        let mut only_poison = honest_batch;
        let mut bad_raw = *only_poison[10].raw_lanes();
        bad_raw[2] = M61; // boundary non-canonical value == M61
        only_poison[10] = Sh::from_raw(nh, bad_raw);
        assert!(ctx.combine_multi_dealer_shares(&[only_poison]).is_err());
    }
}
