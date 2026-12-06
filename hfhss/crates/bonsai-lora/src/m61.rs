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

use serde::{Deserialize, Serialize};
use share_fountain::packed_pss::{
    barycentric_weights_mod, berlekamp_welch_decode_mod, mod_add, mod_batch_inv, mod_dot,
    mod_mul, mod_pow, mod_sub, FountainRng, PssContext,
};
use share_fountain::Degree2dZeroMask;
pub use share_fountain::{
    m61_add, m61_add as add61, m61_dot, m61_from_i128, m61_from_i128 as to_m61, m61_from_i64, m61_inv, m61_mul,
    m61_mul as mul61, m61_neg, m61_reduce128, m61_sub, m61_sub as sub61, m61_to_signed, m61_to_signed as from_m61, M61,
};
use std::collections::HashMap;
use std::fmt;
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
            if let Some(&h) = set.iter().find(|&&h| h >= c.n) {
                return Err(format!("FaultPlan: {name} holder {h} >= N={}", c.n));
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

/// Evidence that a holder broadcast a value off the degree-`t` code.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct SlashReceipt {
    pub holder: usize,
    pub kind: OpenKind,
    /// Engine opening sequence number.
    pub opening_seq: u64,
    /// Index of the value inside the batch.
    pub value_index: u64,
    /// What the holder sent and what the decoded polynomial says it should have sent (plane 0 for bit words).
    pub sent: u64,
    pub expected: u64,
    /// BLAKE3 commitment to `(holder, kind, opening_seq, value_index, sent, expected)`.
    pub digest: [u8; 32],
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
    /// Share of a public constant (every lane `c`).
    #[inline(always)]
    pub const fn public(c: u64) -> Self {
        Self { n: MAX_HOLDERS as u8, s: [c; MAX_HOLDERS] }
    }

    /// Build a share from explicit holder lanes.
    pub fn from_lanes(lanes: &[u64]) -> Self {
        assert!(lanes.len() <= MAX_HOLDERS, "Sh::from_lanes: {} lanes > MAX_HOLDERS", lanes.len());
        let mut s = [0u64; MAX_HOLDERS];
        s[..lanes.len()].copy_from_slice(lanes);
        Self { n: lanes.len() as u8, s }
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

/// `GF(2^k)` (`2 <= k <= 8`) with a fixed irreducible polynomial; elements are `u8`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Gf2k {
    k: u32,
    poly: u32,
}

impl Gf2k {
    /// Smallest field with at least `n` nonzero evaluation points.
    fn for_holders(n: usize) -> Self {
        const POLYS: [u32; 9] = [0, 0, 0b111, 0b1011, 0x13, 0x25, 0x43, 0x83, 0x11B];
        let k = (2..=8u32).find(|&k| (1usize << k) > n).expect("N <= 255");
        Self { k, poly: POLYS[k as usize] }
    }

    #[inline]
    fn mul(&self, a: u8, b: u8) -> u8 {
        let (mut a, mut b, mut r) = (a as u32, b as u32, 0u32);
        while b != 0 {
            if b & 1 != 0 {
                r ^= a;
            }
            b >>= 1;
            a <<= 1;
            if a & (1 << self.k) != 0 {
                a ^= self.poly;
            }
        }
        r as u8
    }

    fn pow(&self, a: u8, mut e: u32) -> u8 {
        let (mut base, mut r) = (a, 1u8);
        while e > 0 {
            if e & 1 == 1 {
                r = self.mul(r, base);
            }
            base = self.mul(base, base);
            e >>= 1;
        }
        r
    }

    fn inv(&self, a: u8) -> u8 {
        assert_ne!(a, 0, "GF(2^k) inverse of 0");
        self.pow(a, (1 << self.k) - 2)
    }

    /// Bit-sliced constant multiplier: column `j` is `c * x^j`.
    fn cols(&self, c: u8) -> [u8; 8] {
        let mut cols = [0u8; 8];
        for (j, col) in cols.iter_mut().enumerate().take(self.k as usize) {
            *col = self.mul(c, 1 << j);
        }
        cols
    }

    fn poly_eval(&self, p: &[u8], x: u8) -> u8 {
        p.iter().rev().fold(0u8, |acc, &c| self.mul(acc, x) ^ c)
    }
}

/// `out ^= c * inp` on bit-sliced planes, `cols = Gf2k::cols(c)`.
#[inline(always)]
fn cmul_xor(cols: &[u8; 8], k: usize, inp: &[u64], out: &mut [u64]) {
    for j in 0..k {
        let pj = inp[j];
        if pj == 0 {
            continue;
        }
        let col = cols[j];
        for (b, o) in out.iter_mut().enumerate().take(k) {
            if (col >> b) & 1 == 1 {
                *o ^= pj;
            }
        }
    }
}

/// Berlekamp-Welch over `GF(2^k)`: decode a degree-`<= deg` polynomial from `(xs, ys)` correcting up to
/// `(m - deg - 1) / 2` errors. Returns `(P, liar positions)`.
fn gf_berlekamp_welch(gf: &Gf2k, xs: &[u8], ys: &[u8], deg: usize) -> Option<(Vec<u8>, Vec<usize>)> {
    let m = xs.len();
    if m < deg + 1 {
        return None;
    }
    let max_e = (m - deg - 1) / 2;
    let n_q = deg + max_e + 1;
    let n_e = max_e + 1;
    let ncols = n_q + n_e;
    let mut mat = vec![vec![0u8; ncols]; m];
    for i in 0..m {
        let mut xp = 1u8;
        for j in 0..n_q.max(n_e) {
            if j < n_q {
                mat[i][j] = xp;
            }
            if j < n_e {
                // Q(x) + y E(x) = 0 in characteristic 2.
                mat[i][n_q + j] = gf.mul(ys[i], xp);
            }
            xp = gf.mul(xp, xs[i]);
        }
    }
    let mut pivots = Vec::with_capacity(ncols);
    let mut row = 0usize;
    for col in 0..ncols {
        if row >= m {
            break;
        }
        let Some(piv) = (row..m).find(|&r| mat[r][col] != 0) else {
            continue;
        };
        mat.swap(row, piv);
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
        pivots.push(col);
        row += 1;
    }
    let mut is_pivot = vec![false; ncols];
    for &p in &pivots {
        is_pivot[p] = true;
    }
    let free = (0..ncols).rev().find(|&c| !is_pivot[c])?;
    let mut sol = vec![0u8; ncols];
    sol[free] = 1;
    for (r, &pc) in pivots.iter().enumerate() {
        sol[pc] = mat[r][free];
    }
    let q_poly = &sol[..n_q];
    let mut e_poly = sol[n_q..].to_vec();
    while e_poly.last() == Some(&0) {
        e_poly.pop();
    }
    if e_poly.is_empty() {
        return None;
    }
    // Long division Q / E.
    let mut rem = q_poly.to_vec();
    let de = e_poly.len() - 1;
    if rem.len() <= de {
        rem.resize(de + 1, 0);
    }
    let lead_inv = gf.inv(e_poly[de]);
    let mut quot = vec![0u8; rem.len() - de];
    for i in (0..quot.len()).rev() {
        let coef = gf.mul(rem[i + de], lead_inv);
        quot[i] = coef;
        if coef != 0 {
            for (j, &ec) in e_poly.iter().enumerate() {
                rem[i + j] ^= gf.mul(coef, ec);
            }
        }
    }
    if rem.iter().any(|&c| c != 0) || quot.iter().skip(deg + 1).any(|&c| c != 0) {
        return None;
    }
    quot.resize(deg + 1, 0);
    let liars: Vec<usize> = (0..m).filter(|&i| gf.poly_eval(&quot, xs[i]) != ys[i]).collect();
    if liars.len() > max_e {
        return None;
    }
    Some((quot, liars))
}

/// A batch of packed 64-lane bit words, each `N`-holder Shamir-shared over `GF(2^k)` in bit-sliced form.
///
/// Layout `[word][holder][plane]`: `p[(w * n + h) * k + j]` is plane `j` of holder `h`'s share of word `w`, and
/// lane `i` of a word is the `GF(2^k)` element whose bit `j` is bit `i` of plane `j`. A public word sits in plane
/// 0 of every holder (the constant polynomial). Every operation is GF(2)-linear per lane, so it runs on whole
/// planes and on the whole batch at once.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BitWords {
    k: usize,
    /// `n * k` (`u64` planes per word).
    stride: usize,
    p: Vec<u64>,
}

impl BitWords {
    fn zeros(stride: usize, k: usize, words: usize) -> Self {
        Self { k, stride, p: vec![0u64; stride * words] }
    }

    /// Number of words in the batch.
    #[inline(always)]
    pub fn len(&self) -> usize {
        self.p.len() / self.stride
    }

    #[inline(always)]
    pub fn is_empty(&self) -> bool {
        self.p.is_empty()
    }

    #[inline(always)]
    fn word(&self, w: usize) -> &[u64] {
        &self.p[w * self.stride..(w + 1) * self.stride]
    }

    #[inline(always)]
    fn map(&self, f: impl Fn(u64) -> u64) -> Self {
        Self { k: self.k, stride: self.stride, p: self.p.iter().map(|&v| f(v)).collect() }
    }

    /// Apply `f(word_index, plane)` (per-word public parameters).
    #[inline(always)]
    fn map_each(&self, f: impl Fn(usize, u64) -> u64) -> Self {
        let st = self.stride;
        Self { k: self.k, stride: st, p: self.p.iter().enumerate().map(|(i, &v)| f(i / st, v)).collect() }
    }

    pub fn xor(&self, o: &Self) -> Self {
        assert_eq!(self.p.len(), o.p.len(), "BitWords::xor length mismatch");
        Self { k: self.k, stride: self.stride, p: self.p.iter().zip(&o.p).map(|(&a, &b)| a ^ b).collect() }
    }

    /// XOR every word with the public word `w`.
    pub fn xor_pub(&self, w: u64) -> Self {
        let mut r = self.clone();
        for c in r.p.chunks_exact_mut(self.k) {
            c[0] ^= w;
        }
        r
    }

    /// XOR word `i` with the public word `ws[i]`.
    pub fn xor_pub_each(&self, ws: &[u64]) -> Self {
        assert_eq!(ws.len(), self.len(), "BitWords::xor_pub_each length mismatch");
        let mut r = self.clone();
        for (word, &w) in r.p.chunks_exact_mut(self.stride).zip(ws) {
            for c in word.chunks_exact_mut(self.k) {
                c[0] ^= w;
            }
        }
        r
    }

    /// AND every lane with a public lane mask.
    pub fn and_pub(&self, m: u64) -> Self {
        self.map(|v| v & m)
    }

    /// AND word `i` with the public lane mask `ms[i]`.
    pub fn and_pub_each(&self, ms: &[u64]) -> Self {
        assert_eq!(ms.len(), self.len(), "BitWords::and_pub_each length mismatch");
        self.map_each(|w, v| v & ms[w])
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
        assert_eq!(ds.len(), self.len(), "BitWords::shr_each length mismatch");
        self.map_each(|w, v| v >> ds[w])
    }

    /// Words `range` of the batch.
    pub fn slice(&self, range: std::ops::Range<usize>) -> Self {
        Self { k: self.k, stride: self.stride, p: self.p[range.start * self.stride..range.end * self.stride].to_vec() }
    }

    /// Concatenate batches.
    pub fn concat(parts: &[&Self]) -> Self {
        let first = parts[0];
        let mut p = Vec::with_capacity(parts.iter().map(|b| b.p.len()).sum());
        for b in parts {
            assert_eq!(b.stride, first.stride, "BitWords::concat committee mismatch");
            p.extend_from_slice(&b.p);
        }
        Self { k: first.k, stride: first.stride, p }
    }
}

// =========================================================================================================
// Opening engine: hedged quorum -> code check -> Berlekamp-Welch -> blame / erase / evict
// =========================================================================================================

/// Reconstruction tables of one responder set over a prime field.
struct PrimeQuorum {
    q: u64,
    t: usize,
    holders: Vec<usize>,
    xs: Vec<u64>,
    /// Lagrange weights at `0` over the first `t + 1` responders.
    lambda: Vec<u64>,
    /// `SCRAPE` dual-codeword weights (`None` when `m == t + 1`: nothing to check).
    scrape: Option<Vec<u64>>,
}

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

impl PrimeQuorum {
    fn new(q: u64, t: usize, holders: Vec<usize>, rho: u64) -> Self {
        let xs: Vec<u64> = holders.iter().map(|&h| (h + 1) as u64).collect();
        let lambda = lagrange_at_zero(&xs[..=t], q);
        let m = xs.len();
        let scrape = (m >= t + 2).then(|| {
            // S(rho) = sum_k rho^k s_k = sum_j w_j y_j ((rho x_j)^D - 1) / (rho x_j - 1), D = m - t - 1.
            let bary = barycentric_weights_mod(&xs, q);
            let dual = (m - t - 1) as u64;
            let mut num = Vec::with_capacity(m);
            let mut den = Vec::with_capacity(m);
            for &x in &xs {
                let rx = mod_mul(rho, x, q);
                if rx == 1 {
                    num.push(dual % q);
                    den.push(1);
                } else {
                    num.push(mod_sub(mod_pow(rx, dual, q), 1, q));
                    den.push(mod_sub(rx, 1, q));
                }
            }
            let den_inv = mod_batch_inv(&den, q);
            (0..m).map(|j| mod_mul(mod_mul(bary[j], num[j], q), den_inv[j], q)).collect()
        });
        Self { q, t, holders, xs, lambda, scrape }
    }

    /// Decode one value: the secret, and on a failed code check the Berlekamp-Welch polynomial together with
    /// the positions whose responses are off it.
    fn decode(&self, ys: &[u64]) -> (u64, Option<(Vec<u64>, Vec<usize>)>) {
        if let Some(w) = &self.scrape {
            if mod_dot(w, ys, self.q) != 0 {
                let res = berlekamp_welch_decode_mod(&self.xs, ys, self.t, self.q).unwrap_or_else(|e| {
                    panic!("opening exceeded the committee's correction radius (configuration invariant broken): {e}")
                });
                return (res.poly[0], Some((res.poly, res.liar_positions)));
            }
        }
        (mod_dot(&self.lambda, &ys[..=self.t], self.q), None)
    }
}

/// Reconstruction tables of one responder set over `GF(2^k)` (bit-sliced constants).
struct BinQuorum {
    holders: Vec<usize>,
    xs: Vec<u8>,
    lambda: Vec<[u8; 8]>,
    /// Parity-check rows `w_j x_j^s`, `s < m - t - 1`.
    syndromes: Vec<Vec<[u8; 8]>>,
}

impl BinQuorum {
    fn new(gf: &Gf2k, t: usize, holders: Vec<usize>) -> Self {
        let xs: Vec<u8> = holders.iter().map(|&h| (h + 1) as u8).collect();
        let m = xs.len();
        let lambda = (0..=t)
            .map(|j| {
                let (mut nu, mut de) = (1u8, 1u8);
                for i in 0..=t {
                    if i != j {
                        nu = gf.mul(nu, xs[i]);
                        de = gf.mul(de, xs[i] ^ xs[j]);
                    }
                }
                gf.cols(gf.mul(nu, gf.inv(de)))
            })
            .collect();
        let bary: Vec<u8> = (0..m)
            .map(|j| gf.inv((0..m).filter(|&i| i != j).fold(1u8, |acc, i| gf.mul(acc, xs[i] ^ xs[j]))))
            .collect();
        let syndromes = (0..m.saturating_sub(t + 1))
            .map(|s| (0..m).map(|j| gf.cols(gf.mul(bary[j], gf.pow(xs[j], s as u32)))).collect())
            .collect();
        Self { holders, xs, lambda, syndromes }
    }
}

/// Per-ctx opening engine state.
struct OpenEngine {
    committee: Committee,
    faults: FaultPlan,
    gf: Gf2k,
    dead: Vec<bool>,
    slow: Vec<bool>,
    liar: Vec<bool>,
    evicted: Vec<bool>,
    fault_rng: DetRng,
    verifier_rng: DetRng,
    m61_cache: HashMap<u64, Vec<u64>>,
    bin_cache: HashMap<u64, std::rc::Rc<BinQuorum>>,
    /// Client-boundary reconstruction set (first `t + 1` non-dead holders) and its Lagrange weights.
    client_holders: Vec<usize>,
    client_lambda: Vec<u64>,
    seq: u64,
    audit: ByzantineAudit,
}

fn holder_mask(hs: &[usize]) -> u64 {
    hs.iter().fold(0u64, |m, &h| m | (1u64 << h))
}

impl OpenEngine {
    fn new(committee: Committee, faults: FaultPlan, fault_rng: DetRng, verifier_rng: DetRng) -> Self {
        let n = committee.n;
        let flags = |set: &[usize]| {
            let mut v = vec![false; n];
            for &h in set {
                v[h] = true;
            }
            v
        };
        let dead = flags(&faults.dead);
        let client_holders: Vec<usize> = (0..n).filter(|&h| !dead[h]).take(committee.t + 1).collect();
        let xs: Vec<u64> = client_holders.iter().map(|&h| (h + 1) as u64).collect();
        let client_lambda = lagrange_at_zero(&xs, M61);
        Self {
            gf: Gf2k::for_holders(n),
            slow: flags(&faults.slow),
            liar: flags(&faults.liars),
            evicted: vec![false; n],
            dead,
            committee,
            faults,
            fault_rng,
            verifier_rng,
            m61_cache: HashMap::new(),
            bin_cache: HashMap::new(),
            client_holders,
            client_lambda,
            seq: 0,
            audit: ByzantineAudit::default(),
        }
    }

    /// Fastest `t + 1 + 2 e_live` live, non-evicted holders in arrival order.
    fn select_quorum(&mut self) -> Vec<usize> {
        let n = self.committee.n;
        let evicted = self.evicted.iter().filter(|&&v| v).count();
        let need = self.committee.quorum(self.committee.e.saturating_sub(evicted));
        let live: Vec<usize> = (0..n).filter(|&h| !self.dead[h] && !self.evicted[h]).collect();
        assert!(live.len() >= need, "live holders {} < quorum {need}", live.len());
        if !self.faults.is_active() {
            return live[..need].to_vec();
        }
        let mut arr: Vec<(u64, usize)> = live
            .iter()
            .map(|&h| {
                let base = 1000 + self.fault_rng.below(500);
                (if self.slow[h] { 10 * base } else { base }, h)
            })
            .collect();
        arr.sort_unstable();
        self.audit.hedged_latency_us += arr[need - 1].0;
        self.audit.wait_all_latency_us += arr[arr.len() - 1].0;
        self.audit.stragglers_skipped += (arr.len() - need) as u64;
        self.audit.dead_skipped += self.faults.dead.len() as u64;
        // Decoding depends on the responder set, not on arrival order: keep it sorted so reconstruction tables cache.
        let mut quorum: Vec<usize> = arr[..need].iter().map(|&(_, h)| h).collect();
        quorum.sort_unstable();
        quorum
    }

    /// Whether holder `h` corrupts this value.
    #[inline]
    fn lies(&mut self, h: usize, kind: OpenKind) -> bool {
        self.liar[h]
            && (self.faults.lie_kinds & kind.bit()) != 0
            && self.fault_rng.below(1000) < self.faults.lie_per_mille as u64
    }

    fn blame(&mut self, h: usize, kind: OpenKind, value_index: usize, sent: u64, expected: u64) {
        if let Err(pos) = self.audit.blamed_holders.binary_search(&h) {
            self.audit.blamed_holders.insert(pos, h);
        }
        if !self.audit.slash_receipts.iter().any(|r| r.holder == h && r.kind == kind) {
            let mut hasher = blake3::Hasher::new_derive_key("bonsai-lora/mpc/slash-receipt/v1");
            hasher.update(&(h as u64).to_le_bytes());
            hasher.update(&[kind as u8]);
            hasher.update(&self.seq.to_le_bytes());
            hasher.update(&(value_index as u64).to_le_bytes());
            hasher.update(&sent.to_le_bytes());
            hasher.update(&expected.to_le_bytes());
            self.audit.slash_receipts.push(SlashReceipt {
                holder: h,
                kind,
                opening_seq: self.seq,
                value_index: value_index as u64,
                sent,
                expected,
                digest: *hasher.finalize().as_bytes(),
            });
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
        if q == M61 && holders.len() == self.committee.t + 1 {
            // Unchecked semi-honest quorum: reuse cached Lagrange weights.
            let key = holder_mask(&holders);
            let t = self.committee.t;
            let lambda = self
                .m61_cache
                .entry(key)
                .or_insert_with(|| {
                    let xs: Vec<u64> = holders.iter().map(|&h| (h + 1) as u64).collect();
                    lagrange_at_zero(&xs, M61)
                })
                .clone();
            let xs = holders.iter().map(|&h| (h + 1) as u64).collect();
            return PrimeQuorum { q, t, holders, xs, lambda, scrape: None };
        }
        let rho = loop {
            let r = self.verifier_rng.below(q);
            if r != 0 {
                break r;
            }
        };
        PrimeQuorum::new(q, self.committee.t, holders, rho)
    }

    /// Robustly open values whose holder lanes are read through `lane(value, holder)`.
    fn open_prime(&mut self, kind: OpenKind, q: u64, count: usize, lane: impl Fn(usize, usize) -> u64) -> Vec<u64> {
        if count == 0 {
            return Vec::new();
        }
        let holders = self.begin(count);
        let mut pq = self.prime_quorum(q, holders);
        if pq.scrape.is_some() {
            self.audit.checked_openings += 1;
        }
        let any_liar = pq.holders.iter().any(|&h| self.liar[h]);
        if pq.scrape.is_none() && !any_liar {
            // Semi-honest quorum (m == t + 1, e_live == 0): plain Lagrange reconstruction.
            return (0..count)
                .map(|vi| {
                    pq.holders.iter().zip(&pq.lambda).fold(0u64, |acc, (&h, &l)| {
                        let raw = lane(vi, h);
                        mod_add(acc, mod_mul(l, if q == M61 { raw } else { raw % q }, q), q)
                    })
                })
                .collect();
        }
        let mut erased: Vec<usize> = Vec::new();
        let mut out = Vec::with_capacity(count);
        let mut ys = Vec::with_capacity(pq.holders.len());
        for vi in 0..count {
            ys.clear();
            for j in 0..pq.holders.len() {
                let h = pq.holders[j];
                let raw = lane(vi, h);
                let mut y = if q == M61 { raw } else { raw % q };
                if any_liar && self.lies(h, kind) {
                    y = mod_add(y, 1 + self.fault_rng.below(q - 1), q);
                    self.audit.lies_injected += 1;
                    self.audit.lies_by_kind[kind as usize] += 1;
                }
                ys.push(y);
            }
            self.audit.erased_responses += erased.len() as u64;
            let (v, fix) = pq.decode(&ys);
            if let Some((poly, liars)) = fix {
                self.audit.values_corrected += 1;
                self.audit.corrected_by_kind[kind as usize] += 1;
                for &pos in &liars {
                    let h = pq.holders[pos];
                    let expected = share_fountain::packed_pss::poly_eval_mod(&poly, pq.xs[pos], q);
                    self.blame(h, kind, vi, ys[pos], expected);
                    erased.push(h);
                }
                // Treat the proven liars' remaining responses in this batch as erasures.
                let rest: Vec<usize> = pq.holders.iter().copied().filter(|h| !erased.contains(h)).collect();
                pq = self.prime_quorum(q, rest);
            }
            out.push(v);
        }
        out
    }

    fn bin_quorum(&mut self, holders: Vec<usize>) -> std::rc::Rc<BinQuorum> {
        let key = holder_mask(&holders) ^ ((holders.len() as u64) << 56) ^ ((holders[0] as u64) << 48);
        if let Some(bq) = self.bin_cache.get(&key) {
            if bq.holders == holders {
                return bq.clone();
            }
        }
        let bq = std::rc::Rc::new(BinQuorum::new(&self.gf, self.committee.t, holders));
        self.bin_cache.insert(key, bq.clone());
        bq
    }

    /// Robustly open packed bit words (plane 0 of the decoded `GF(2^k)` lanes).
    fn open_bits(&mut self, kind: OpenKind, words: &BitWords) -> Vec<u64> {
        if words.is_empty() {
            return Vec::new();
        }
        let k = self.gf.k as usize;
        let mut bq = {
            let holders = self.begin(words.len());
            self.bin_quorum(holders)
        };
        let t = self.committee.t;
        let any_liar = bq.holders.iter().any(|&h| self.liar[h]);
        if bq.syndromes.is_empty() && !any_liar {
            // Semi-honest quorum (m == t + 1, e_live == 0): bit-sliced Lagrange reconstruction of plane 0.
            let mut acc = [0u64; 8];
            return (0..words.len())
                .map(|vi| {
                    let w = words.word(vi);
                    acc[..k].fill(0);
                    for (j, &h) in bq.holders.iter().enumerate().take(t + 1) {
                        cmul_xor(&bq.lambda[j], k, &w[h * k..(h + 1) * k], &mut acc[..k]);
                    }
                    acc[0]
                })
                .collect();
        }
        if !bq.syndromes.is_empty() {
            self.audit.checked_openings += 1;
        }
        let mut erased: Vec<usize> = Vec::new();
        let mut out = Vec::with_capacity(words.len());
        let mut ys: Vec<u64> = Vec::new();
        let mut acc = [0u64; 8];
        for vi in 0..words.len() {
            let w = words.word(vi);
            let m = bq.holders.len();
            ys.clear();
            for &h in &bq.holders {
                let start = ys.len();
                ys.extend_from_slice(&w[h * k..(h + 1) * k]);
                if any_liar && self.lies(h, kind) {
                    for j in 0..k {
                        ys[start + j] ^= self.fault_rng.next_u64();
                    }
                    self.audit.lies_injected += 1;
                    self.audit.lies_by_kind[kind as usize] += 1;
                }
            }
            self.audit.erased_responses += erased.len() as u64;
            let mut bad = 0u64;
            for row in &bq.syndromes {
                acc[..k].fill(0);
                for j in 0..m {
                    cmul_xor(&row[j], k, &ys[j * k..(j + 1) * k], &mut acc[..k]);
                }
                bad |= acc[..k].iter().fold(0, |a, &v| a | v);
            }
            acc[..k].fill(0);
            for j in 0..=t {
                cmul_xor(&bq.lambda[j], k, &ys[j * k..(j + 1) * k], &mut acc[..k]);
            }
            let mut value = acc[0];
            if bad != 0 {
                self.audit.values_corrected += 1;
                self.audit.corrected_by_kind[kind as usize] += 1;
                // First evidence per liar position: (lane value sent, lane value of the decoded polynomial).
                let mut liars_all: Vec<(usize, u64, u64)> = Vec::new();
                let mut lanes = bad;
                while lanes != 0 {
                    let lane = lanes.trailing_zeros();
                    lanes &= lanes - 1;
                    let lane_ys: Vec<u8> = (0..m)
                        .map(|j| (0..k).fold(0u8, |a, b| a | ((((ys[j * k + b] >> lane) & 1) as u8) << b)))
                        .collect();
                    let (poly, liars) = gf_berlekamp_welch(&self.gf, &bq.xs, &lane_ys, t)
                        .expect("bit opening exceeded the committee's correction radius (configuration invariant broken)");
                    value = (value & !(1u64 << lane)) | (((poly[0] & 1) as u64) << lane);
                    for pos in liars {
                        if !liars_all.iter().any(|l| l.0 == pos) {
                            let expected = self.gf.poly_eval(&poly, bq.xs[pos]) as u64;
                            liars_all.push((pos, lane_ys[pos] as u64, expected));
                        }
                    }
                }
                for &(pos, sent, expected) in &liars_all {
                    let h = bq.holders[pos];
                    self.blame(h, kind, vi, sent, expected);
                    erased.push(h);
                }
                let rest: Vec<usize> = bq.holders.iter().copied().filter(|h| !erased.contains(h)).collect();
                bq = self.bin_quorum(rest);
            }
            out.push(value);
        }
        out
    }

    /// Client-boundary reconstruction of a stored `M61` share (first `t + 1` non-dead holders).
    fn reconstruct_client(&self, s: &Sh) -> u64 {
        let ys: Vec<u64> = self.client_holders.iter().map(|&h| s.s[h]).collect();
        m61_dot(&self.client_lambda, &ys)
    }
}

// =========================================================================================================
// Offline dealer (input-independent correlated randomness, Shamir-dealt to all N holders)
// =========================================================================================================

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
/// truncation pads, bit-decomposition masks, daBits, and matrix pads `R_M`). Never sees any online secret input.
struct OfflineDealer {
    rng: DetRng,
    n: usize,
    t: usize,
    gf: Gf2k,
    /// `alpha_h^(j + 1)` over `M61`, `[h][j]`.
    alpha_pows: Vec<Vec<u64>>,
    /// Bit-sliced multipliers by `alpha_h^(j + 1)` over `GF(2^k)`, `[h][j]`.
    alpha_pow_cols: Vec<Vec<[u8; 8]>>,
    matrix_pads: Vec<OfflineMatrixPad>,
}

impl OfflineDealer {
    fn new(rng: DetRng, c: &Committee) -> Self {
        let gf = Gf2k::for_holders(c.n);
        let alpha_pows = (0..c.n)
            .map(|h| {
                let a = (h + 1) as u64;
                let mut p = a;
                (0..c.t)
                    .map(|_| {
                        let v = p;
                        p = mul61(p, a);
                        v
                    })
                    .collect()
            })
            .collect();
        let alpha_pow_cols = (0..c.n)
            .map(|h| (1..=c.t).map(|j| gf.cols(gf.pow((h + 1) as u8, j as u32))).collect())
            .collect();
        Self { rng, n: c.n, t: c.t, gf, alpha_pows, alpha_pow_cols, matrix_pads: Vec::new() }
    }

    /// Degree-`t` Shamir sharing of `v` over `M61` with coefficients from `rng`, written to `lanes[..N]`.
    #[inline]
    fn share_into(rng: &mut DetRng, alpha_pows: &[Vec<u64>], t: usize, v: u64, lanes: &mut [u64]) {
        debug_assert!(v < M61);
        let mut coeffs = [0u64; MAX_HOLDERS];
        let coeffs = &mut coeffs[..t];
        for c in coeffs.iter_mut() {
            *c = rng.m61();
        }
        for (lane, pows) in lanes.iter_mut().zip(alpha_pows) {
            // t <= 31 products of two < 2^61 values plus v stay below 2^127.
            let acc = coeffs.iter().zip(pows).fold(v as u128, |acc, (&c, &p)| acc + c as u128 * p as u128);
            *lane = m61_reduce128(acc);
        }
        coeffs.zeroize();
    }

    #[inline]
    fn share_with(rng: &mut DetRng, alpha_pows: &[Vec<u64>], t: usize, v: u64) -> Sh {
        let mut s = Sh { n: alpha_pows.len() as u8, s: [0u64; MAX_HOLDERS] };
        Self::share_into(rng, alpha_pows, t, v, &mut s.s);
        s
    }

    #[inline(always)]
    fn deal_u64(&mut self, v: u64) -> Sh {
        Self::share_with(&mut self.rng, &self.alpha_pows, self.t, v)
    }

    #[inline(always)]
    fn deal_into(&mut self, v: u64, lanes: &mut [u64]) {
        Self::share_into(&mut self.rng, &self.alpha_pows, self.t, v, lanes)
    }

    /// Degree-`t` Shamir sharing of `v mod q` over `F_q` (coefficients rejection-sampled uniform in `[0, q)`).
    fn deal_mod_q(&mut self, v: u64, q: u64) -> ShQ {
        let coeffs: Vec<u64> = (0..self.t).map(|_| self.rng.below(q)).collect();
        let v = v % q;
        let lanes: Vec<u64> = (0..self.n)
            .map(|h| {
                let x = (h + 1) as u64 % q;
                let hi = coeffs.iter().rev().fold(0u64, |acc, &c| mod_mul(mod_add(acc, c, q), x, q));
                mod_add(hi, v, q)
            })
            .collect();
        ShQ::from_lanes(&lanes)
    }

    /// Degree-`t` `GF(2^k)` sharings of packed words `vs` (plane 0) in bit-sliced form.
    fn deal_bits(&mut self, vs: &[u64]) -> BitWords {
        let k = self.gf.k as usize;
        let stride = self.n * k;
        let mut out = BitWords::zeros(stride, k, vs.len());
        let mut coeffs = vec![0u64; self.t * k];
        for (word, &v) in out.p.chunks_exact_mut(stride).zip(vs) {
            for c in coeffs.iter_mut() {
                *c = self.rng.next_u64();
            }
            for h in 0..self.n {
                let sh = &mut word[h * k..(h + 1) * k];
                sh[0] = v;
                for j in 0..self.t {
                    cmul_xor(&self.alpha_pow_cols[h][j], k, &coeffs[j * k..(j + 1) * k], sh);
                }
            }
        }
        coeffs.zeroize();
        out
    }

    /// `count` packed binary Beaver triples `(a, b, a & b)` over 64 lanes.
    fn deal_and_triples(&mut self, count: usize) -> (BitWords, BitWords, BitWords) {
        let a: Vec<u64> = (0..count).map(|_| self.rng.next_u64()).collect();
        let b: Vec<u64> = (0..count).map(|_| self.rng.next_u64()).collect();
        let c: Vec<u64> = a.iter().zip(&b).map(|(&x, &y)| x & y).collect();
        (self.deal_bits(&a), self.deal_bits(&b), self.deal_bits(&c))
    }

    fn register_matrix_pad(&mut self, rows: usize, cols: usize) -> (OfflinePadId, Vec<Sh>) {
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

    fn deal_matrix_pad_product(&mut self, a: &MaskedMatrix, b: &MaskedMatrix) -> Vec<Sh> {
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
/// Online structs NEVER store cleartext `R_M`: only an opaque [`OfflinePadId`] into the isolated
/// offline preprocessing dealer is retained so correlated `[R_A * R_B]` shares can be dealt on demand.
#[derive(Clone, Debug)]
pub struct MaskedMatrix {
    pub rows: usize,
    pub cols: usize,
    /// Shamir share of the random Beaver mask `[R_M]`.
    pub mask_share: Vec<Sh>,
    /// Publicly opened difference `Delta_M = M - R_M mod M61` (information-theoretically uniform).
    pub opened: Vec<u64>,
    pad_id: OfflinePadId,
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
pub struct MpcCtx {
    /// Client/caller CSPRNG stream (client input sharing; independent of the dealer and the engine).
    pub rng: DetRng,
    /// Isolated offline preprocessing dealer.
    offline: OfflineDealer,
    engine: OpenEngine,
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
        let mut fault_rng = DetRng::new(faults.seed);
        fault_rng = fault_rng.derive_substream(b"bonsai-lora/mpc/fault-sim/v2");
        let offline = OfflineDealer::new(offline_rng, &committee);
        let engine = OpenEngine::new(committee, faults, fault_rng, verifier_rng);
        let mut ctx = Self { rng: client_rng, offline, engine, frac, stats: MpcStats::default(), overflow_count_sh: Sh::default() };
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
        OfflineDealer::share_with(&mut self.rng, &self.offline.alpha_pows, self.offline.t, to_m61(v))
    }

    /// Share a real scalar quantized at `2^frac`.
    #[inline]
    pub fn share_f64(&mut self, x: f64, frac: u32) -> Sh {
        let q = (x * (1u64 << frac) as f64).round() as i128;
        self.share_int(q)
    }

    /// Client-side Shamir sharing of `v mod q` over `F_q` (prime `q`).
    pub fn share_mod_q(&mut self, v: u64, q: u64) -> ShQ {
        let coeffs: Vec<u64> = (0..self.offline.t).map(|_| self.rng.below(q)).collect();
        let lanes: Vec<u64> = (0..self.holders())
            .map(|h| {
                let x = (h + 1) as u64 % q;
                let hi = coeffs.iter().rev().fold(0u64, |acc, &c| mod_mul(mod_add(acc, c, q), x, q));
                mod_add(hi, v % q, q)
            })
            .collect();
        ShQ::from_lanes(&lanes)
    }

    /// Client-boundary reconstruction of a `F_q` share (first `t + 1` non-dead holders).
    pub fn open_mod_q_client(&self, s: &ShQ, q: u64) -> u64 {
        let hs = &self.engine.client_holders;
        let xs: Vec<u64> = hs.iter().map(|&h| (h + 1) as u64).collect();
        let ys: Vec<u64> = hs.iter().map(|&h| s.lane(h) % q).collect();
        mod_dot(&lagrange_at_zero(&xs, q), &ys, q)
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
        Sh::zip(a, b, add61)
    }

    #[inline(always)]
    pub fn sub(a: Sh, b: Sh) -> Sh {
        Sh::zip(a, b, sub61)
    }

    #[inline(always)]
    pub fn neg(a: Sh) -> Sh {
        Sh::map(a, |v| sub61(0, v))
    }

    #[inline(always)]
    pub fn mul_pub(a: Sh, c: u64) -> Sh {
        Sh::map(a, |v| mul61(v, c))
    }

    /// Add a public constant (the constant polynomial: every holder lane).
    #[inline(always)]
    pub fn add_pub(a: Sh, c: u64) -> Sh {
        Sh::map(a, |v| add61(v, c))
    }

    /// Share of a public constant `c` (zero communication).
    #[inline(always)]
    pub fn pub_const(c: u64) -> Sh {
        Sh::public(c)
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
        // Flat lane buffers: triples `[i][a | b | c][h]`, masked `[2 i + {0: d, 1: e}][h]`.
        let mut abc = vec![0u64; 3 * n * nh];
        let mut masked = vec![0u64; 2 * n * nh];
        for i in 0..n {
            let ra = self.offline.rng.m61();
            let rb = self.offline.rng.m61();
            let t = &mut abc[3 * i * nh..3 * (i + 1) * nh];
            self.offline.deal_into(ra, &mut t[..nh]);
            self.offline.deal_into(rb, &mut t[nh..2 * nh]);
            self.offline.deal_into(mul61(ra, rb), &mut t[2 * nh..]);
            let m = &mut masked[2 * i * nh..2 * (i + 1) * nh];
            for h in 0..nh {
                m[h] = sub61(x[i].s[h], t[h]);
                m[nh + h] = sub61(y[i].s[h], t[nh + h]);
            }
        }
        let opened = self.engine.open_prime(OpenKind::Beaver, M61, 2 * n, |v, h| masked[v * nh + h]);
        let out = (0..n)
            .map(|i| {
                let (d, e) = (opened[2 * i], opened[2 * i + 1]);
                let de = mul61(d, e);
                let t = &abc[3 * i * nh..3 * (i + 1) * nh];
                let mut z = Sh { n: nh as u8, s: [0u64; MAX_HOLDERS] };
                for h in 0..nh {
                    let acc = t[2 * nh + h] as u128 + t[nh + h] as u128 * d as u128 + t[h] as u128 * e as u128;
                    z.s[h] = add61(m61_reduce128(acc), de);
                }
                z
            })
            .collect();
        self.stats.beaver_mults += n as u64;
        self.stats.rounds += 1;
        self.stats.comm_bytes_per_party += 16 * n as u64;
        out
    }

    // -----------------------------------------------------------------------------------------------------
    // Packed binary layer: GF(2^k) Shamir 64-lane words, batched binary Beaver AND, Kogge-Stone, daBit B2A
    // -----------------------------------------------------------------------------------------------------

    /// Binary Beaver AND of packed words (64 bit-ANDs per word) without round accounting, so that independent
    /// AND batches can share one round. Opens two uniformly masked words (`16 B`) per pair.
    fn and_words_inner(&mut self, x: &BitWords, y: &BitWords) -> BitWords {
        let n = x.len();
        assert_eq!(n, y.len(), "and_words length mismatch");
        let (a, b, c) = self.offline.deal_and_triples(n);
        let opened = self.engine.open_bits(OpenKind::BinaryAnd, &BitWords::concat(&[&x.xor(&a), &y.xor(&b)]));
        let (d, e) = opened.split_at(n);
        let de: Vec<u64> = d.iter().zip(e).map(|(&u, &v)| u & v).collect();
        let z = c.xor(&b.and_pub_each(d)).xor(&a.and_pub_each(e)).xor_pub_each(&de);
        self.stats.bin_and_words += n as u64;
        self.stats.comm_bytes_per_party += 16 * n as u64;
        z
    }

    /// Batched packed binary AND `z[i] = x[i] & y[i]`: ONE round for the whole batch.
    pub fn and_words(&mut self, x: &BitWords, y: &BitWords) -> BitWords {
        let z = self.and_words_inner(x, y);
        if !x.is_empty() {
            self.stats.rounds += 1;
        }
        z
    }

    /// Parallel-prefix Kogge-Stone carry network over packed generate/propagate words of `width` lanes.
    /// On return `g[i]` lane `k` is the group generate of lanes `0..=k`. Costs `ceil(log2(width))` batched
    /// AND rounds for the WHOLE batch (2 words per element per level, 1 on the last level).
    fn kogge_stone(&mut self, g: &mut BitWords, p: &mut BitWords, width: u32) {
        let n = g.len();
        if n == 0 {
            return;
        }
        let mut d = 1u32;
        while d < width {
            let last = 2 * d >= width;
            let (xs, ys) = if last {
                (p.clone(), g.shl(d))
            } else {
                (BitWords::concat(&[p, p]), BitWords::concat(&[&g.shl(d), &p.shl(d)]))
            };
            let z = self.and_words(&xs, &ys);
            // G and P & (G << d) are lane-disjoint (a span cannot both propagate and generate), so OR == XOR.
            *g = g.xor(&z.slice(0..n));
            if !last {
                *p = z.slice(n..2 * n);
            }
            d <<= 1;
        }
    }

    /// ONE round converting several groups of packed words (each with its own lane mask) to `M61` shares via
    /// daBits: each holder broadcasts only its masked selected lanes. Output per group: `[word][lane ascending]`.
    fn b2a_round(&mut self, groups: &[(&BitWords, u64)]) -> Vec<Vec<Sh>> {
        let mut rhos = Vec::new();
        let mut masked_parts = Vec::with_capacity(groups.len());
        for &(words, mask) in groups {
            let rho: Vec<u64> = (0..words.len()).map(|_| self.offline.rng.next_u64() & mask).collect();
            let rho_bin = self.offline.deal_bits(&rho);
            masked_parts.push(words.xor(&rho_bin).and_pub(mask));
            rhos.extend(rho);
        }
        let opened = if rhos.is_empty() {
            Vec::new()
        } else {
            self.engine.open_bits(OpenKind::B2a, &BitWords::concat(&masked_parts.iter().collect::<Vec<_>>()))
        };
        let one = Self::pub_const(1);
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
                    let rk = self.offline.deal_u64((rho >> k) & 1);
                    o.push(if (v >> k) & 1 == 0 { rk } else { Self::sub(one, rk) });
                }
            }
            let lanes = mask.count_ones() as u64;
            self.stats.b2a_bits += lanes * words.len() as u64;
            self.stats.comm_bytes_per_party += lanes.div_ceil(8) * words.len() as u64;
            outs.push(o);
        }
        if groups.iter().any(|(w, m)| !w.is_empty() && *m != 0) {
            self.stats.rounds += 1;
        }
        outs
    }

    /// Fold oblivious overflow indicator shares into the secret-shared audit counter.
    fn absorb_overflow(&mut self, ovf: &[Sh]) {
        for &o in ovf {
            self.overflow_count_sh = Self::add(self.overflow_count_sh, o);
        }
    }

    /// Inputs of the overflow-audit AND `s_59 & s_60` (lane 59), to be merged into the caller's next AND round.
    fn audit_and_inputs(s: &BitWords) -> (BitWords, BitWords) {
        (s.clone(), s.shr(1))
    }

    /// Lane-0 overflow words `s_59 | s_60 = s_59 ^ s_60 ^ (s_59 & s_60)`.
    fn audit_or_words(s: &BitWords, s59_and_s60: &BitWords) -> BitWords {
        s.shr(59).xor(&s.shr(60)).xor(&s59_and_s60.shr(59)).and_pub(1)
    }

    /// Batched masked 61-bit addition core shared by truncation, bit decomposition, and comparisons.
    ///
    /// For each `(x, public_offset, hi_shift)` opens ONLY the uniformly masked `c = (x + public_offset + r) mod M61`
    /// (1 round, `8 B` per element), then evaluates the packed Kogge-Stone carry network of
    /// `x_off = (c + ~r + (1 - w)) mod 2^61` with the exact Mersenne wrap bit `w = r_60 * (1 - c_60)` folded in as
    /// the carry-in (`6` batched AND rounds for the whole batch). Exact for every `x_off < 2^60`; for overflowed
    /// `x_off` the result still has `s_59 | s_60 == 1`, so the overflow audit stays complete.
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
                *mh = add61(add61(x.s[h], public_offset), *mh);
            }
            r_his.push(if hi_shift > 0 { self.offline.deal_u64(r >> hi_shift) } else { Sh::default() });
            rs.push(r);
        }
        let r_bin = self.offline.deal_bits(&rs);
        rs.zeroize();
        let c = self.engine.open_prime(OpenKind::MaskedSum, M61, n, |v, h| masked[v * nh + h]);
        if n > 0 {
            self.stats.rounds += 1;
            self.stats.comm_bytes_per_party += 8 * n as u64;
        }

        let nr = r_bin.xor_pub(MASK61);
        // Carry-in: public 1 when c_60 == 1, else the wrap bit r_60 (lane 0).
        let c60: Vec<u64> = c.iter().map(|&v| (v >> 60) & 1).collect();
        let keep: Vec<u64> = c60.iter().map(|&b| b ^ 1).collect();
        let cin = nr.shr(60).and_pub(1).and_pub_each(&keep).xor_pub_each(&c60);
        let prop = nr.xor_pub_each(&c);
        let mut g = nr.and_pub_each(&c).shl(1).xor(&cin);
        let mut p = prop.shl(1);
        self.kogge_stone(&mut g, &mut p, 62);
        PackedSums { s: prop.xor(&g.and_pub(MASK61)), carry: g, c, r_hi: r_his }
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
    ///
    /// With `x_off = x + 2^58 + 2^(s - 1) = c + ~r + (1 - w) - 2^61 * C_61`:
    /// `floor(x_off / 2^s) = (c >> s) + 2^(61 - s) - 1 - (r >> s) + C_s - 2^(61 - s) * C_61`.
    pub fn trunc_mixed_slice(&mut self, xs: &[Sh], shifts: &[u32]) -> Vec<Sh> {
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
        let (ax, ay) = Self::audit_and_inputs(&sums.s);
        let and = self.and_words(&ax, &ay);
        let ovf_words = Self::audit_or_words(&sums.s, &and);
        let shs: Vec<u32> = items.iter().map(|&(_, _, sh)| sh).collect();
        let carry_words = sums.carry.shr_each(&shs).and_pub(1).xor(&sums.carry.shr(61).and_pub(1).shl(1));
        let outs = self.b2a_round(&[(&carry_words, 0b11), (&ovf_words, 1)]);
        self.absorb_overflow(&outs[1]);

        for (j, &sh) in shs.iter().enumerate() {
            let span = 1u64 << (61 - sh);
            let base = sub61(add61(sums.c[j] >> sh, span - 1), SIGNED_OFFSET >> sh);
            let mut res = Self::sub(Self::pub_const(base), sums.r_hi[j]);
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
                let res = Self::sub(Self::pub_const(sub61(c >> shift, off_hi)), r_hi);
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
    pub fn fmul_slice(&mut self, x: &[Sh], y: &[Sh], shift: u32) -> Vec<Sh> {
        let prod = self.mul_raw_slice(x, y);
        self.trunc_slice(&prod, shift)
    }

    /// Mask and open a secret matrix `m` (`rows x cols`) ONCE using fresh uniform offline pads `R_M`
    /// kept strictly inside `OfflineDealer`, returning a reusable [`MaskedMatrix`]. Leaks zero bits about `m`.
    pub fn mask_matrix(&mut self, m: &[Sh], rows: usize, cols: usize) -> MaskedMatrix {
        assert_eq!(m.len(), rows * cols);
        let (pad_id, mask_share) = self.offline.register_matrix_pad(rows, cols);
        let opened = self.engine.open_prime(OpenKind::MatrixMask, M61, m.len(), |v, h| sub61(m[v].s[h], mask_share[v].s[h]));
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
    /// holder's shares, followed by ONE batched masked truncation of all `m * n` outputs.
    pub fn matmul_masked(&mut self, a: &MaskedMatrix, b: &MaskedMatrix, shift: u32) -> Vec<Sh> {
        assert_eq!(a.cols, b.rows, "matmul_masked dimension mismatch: {} != {}", a.cols, b.rows);
        let (m, k, n) = (a.rows, a.cols, b.cols);
        let c_shares = self.offline.deal_matrix_pad_product(a, b);
        let nh = self.holders();
        let mut acc_all = Vec::with_capacity(m * n);
        let mut lanes = vec![0u128; nh];
        for i in 0..m {
            for j in 0..n {
                // Lane-wise lazy u128 accumulation: sum_p (B_mask[p, j] * dA[i, p] + A_mask[i, p] * dB[p, j]).
                lanes.iter_mut().for_each(|l| *l = 0);
                let mut dd = 0u64;
                for p in 0..k {
                    let da = a.opened[i * k + p];
                    let db = b.opened[p * n + j];
                    let bm = &b.mask_share[p * n + j];
                    let am = &a.mask_share[i * k + p];
                    for (h, l) in lanes.iter_mut().enumerate() {
                        *l += bm.s[h] as u128 * da as u128 + am.s[h] as u128 * db as u128;
                    }
                    if p % 16 == 15 {
                        lanes.iter_mut().for_each(|l| *l = m61_reduce128(*l) as u128);
                    }
                    dd = add61(dd, mul61(da, db));
                }
                let c = c_shares[i * n + j];
                let mut acc = Sh { n: nh as u8, s: [0u64; MAX_HOLDERS] };
                for h in 0..nh {
                    acc.s[h] = add61(add61(c.s[h], m61_reduce128(lanes[h])), dd);
                }
                acc_all.push(acc);
            }
        }
        let out = self.trunc_slice(&acc_all, shift);
        self.stats.beaver_mults += (m * k * n) as u64;
        self.stats.matmul_masked_calls += 1;
        out
    }

    /// Standard one-shot matrix Beaver product `A (m x k) * B (k x n)`, truncated once per output by `shift`.
    pub fn matmul_sec(&mut self, a: &[Sh], b: &[Sh], m: usize, k: usize, n: usize, shift: u32) -> Vec<Sh> {
        let ma = self.mask_matrix(a, m, k);
        let mb = self.mask_matrix(b, k, n);
        self.stats.rounds = self.stats.rounds.saturating_sub(1);
        self.stats.mask_matrix_rounds = self.stats.mask_matrix_rounds.saturating_sub(1);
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

    /// Batched one-hot MSB indicator and clamped bits for positive `x` (obliviously clamping `x <= 0` to `1`).
    ///
    /// Returns row-major `[element][lane]` vectors of [`POS_LANES`] = 58 lanes each (lane 58 of `x + 2^58`'s
    /// positive part is identically zero). Binary pipeline: signed decomposition (7 rounds), one merged AND
    /// round (audit `s_59 & s_60` plus `bits & [x >= 0]`), a 6-level packed suffix-OR, and 1 B2A round.
    fn positive_bits_and_msb_onehot_slice(&mut self, xs: &[Sh]) -> (Vec<Sh>, Vec<Sh>) {
        let n = xs.len();
        let s = self.signed_bits_packed(xs);
        let mask = low_mask(POS_LANES as u32);
        let (a0, a1) = Self::audit_and_inputs(&s);
        let z = self.and_words(&BitWords::concat(&[&a0, &s]), &BitWords::concat(&[&a1, &s.broadcast(58, mask)]));
        let ovf = Self::audit_or_words(&s, &z.slice(0..n));
        let pos = z.slice(n..2 * n).and_pub(mask);

        // Suffix OR: por lane k = OR of pos lanes k..57.
        let mut por = pos.clone();
        let mut d = 1u32;
        while d < POS_LANES as u32 {
            let shifted = por.shr(d);
            let and = self.and_words(&por, &shifted);
            por = por.xor(&shifted).xor(&and);
            d <<= 1;
        }
        let is_zero = por.and_pub(1).xor_pub(1);
        let bits_w = pos.xor(&is_zero);
        let msb_w = por.xor(&por.shr(1)).and_pub(mask).xor(&is_zero);
        let mut outs = self.b2a_round(&[(&bits_w, mask), (&msb_w, mask), (&ovf, 1)]);
        self.absorb_overflow(&outs[2]);
        let msb = outs.swap_remove(1);
        let bits = outs.swap_remove(0);
        (bits, msb)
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

    /// Prefix sums `P[t] = sum_{j < t} bits[j] * 2^j` (`P.len() == bits.len() + 1`).
    fn weighted_prefix(bits: &[Sh]) -> Vec<Sh> {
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
    pub fn inv_sqrt_m61(&mut self, x: Sh, frac: u32) -> Sh {
        self.inv_sqrt_m61_scaled(x, frac, frac)
    }

    /// Scalar form of [`Self::inv_sqrt_m61_scaled_slice`].
    pub fn inv_sqrt_m61_scaled(&mut self, x: Sh, in_frac: u32, out_frac: u32) -> Sh {
        self.inv_sqrt_m61_scaled_slice(&[x], in_frac, out_frac)[0]
    }

    /// Batched generalized oblivious range-reduced Newton-Raphson `1 / sqrt(x)` where input `x` is at scale
    /// `2^in_frac` (e.g., `2 * frac = 36` for un-truncated sum-of-squares) and output is at `2^out_frac`.
    /// Keeps both `x` AND its bit-length `k` secret-shared via one-hot MSB extraction.
    pub fn inv_sqrt_m61_scaled_slice(&mut self, xs: &[Sh], in_frac: u32, out_frac: u32) -> Vec<Sh> {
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
        let u: Vec<Sh> = sel.chunks(POS_LANES).map(|c| c.iter().fold(Self::pub_const(0), |a, &v| Self::add(a, v))).collect();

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
        let u2c2: Vec<Sh> = u2.iter().map(|&v| Self::mul_pub(v, c2)).collect();
        let t2 = self.trunc_slice(&u2c2, out_frac);
        let mut y: Vec<Sh> = (0..n).map(|i| Self::add_pub(Self::add(t1[i], t2[i]), c0)).collect();

        // 4 Newton-Raphson steps: y <- y * (3 - u * y^2) / 2
        let three = to_m61(3i128 << out_frac);
        for _ in 0..4 {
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
        let u: Vec<Sh> = sel.chunks(POS_LANES).map(|c| c.iter().fold(Self::pub_const(0), |a, &v| Self::add(a, v))).collect();

        // Linear minimax seed on [0.5, 1.0]: y0 = 2.9142 - 2.0 * u
        let one_f = (1u64 << out_frac) as f64;
        let c0 = to_m61((2.9142 * one_f).round() as i128);
        let c1 = to_m61((-2.0 * one_f).round() as i128);
        let uc1: Vec<Sh> = u.iter().map(|&v| Self::mul_pub(v, c1)).collect();
        let mut y: Vec<Sh> = self.trunc_slice(&uc1, out_frac).into_iter().map(|v| Self::add_pub(v, c0)).collect();

        let two = to_m61(2i128 << out_frac);
        for _ in 0..4 {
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
        let u: Vec<Sh> = sel.chunks(POS_LANES).map(|c| c.iter().fold(Self::pub_const(0), |a, &v| Self::add(a, v))).collect();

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

    /// Packed binary 64-entry one-hot `1 << idx` of the 6 index lanes `lo..lo + 6` of each word, in 3 AND rounds
    /// (`3 + 1 + 1` words per element). `pre` (round 1) and `post` (round 2) carry the caller's merged AND pairs;
    /// their results are returned alongside.
    fn onehot64_packed(&mut self, words: &BitWords, lo: u32, pre: (BitWords, BitWords)) -> (BitWords, BitWords) {
        let n = words.len();
        // lanes 0..4: (!b0, b0, !b0, b0) & (!b1, !b1, b1, b1) = 2-bit one-hot of index bits (lo + k, lo + k + 1).
        let pair = |k: u32| -> (BitWords, BitWords) {
            let x = words.broadcast(lo + k, 0b1010).xor(&words.broadcast(lo + k, 0b0101).xor_pub(0b0101));
            let y = words.broadcast(lo + k + 1, 0b1100).xor(&words.broadcast(lo + k + 1, 0b0011).xor_pub(0b0011));
            (x, y)
        };
        let ((x0, y0), (x2, y2), (x4, y4)) = (pair(0), pair(2), pair(4));
        let pre_len = pre.0.len();
        let z = self.and_words(&BitWords::concat(&[&pre.0, &x0, &x2, &x4]), &BitWords::concat(&[&pre.1, &y0, &y2, &y4]));
        let pre_out = z.slice(0..pre_len);
        let oh0 = z.slice(pre_len..pre_len + n);
        let oh1 = z.slice(pre_len + n..pre_len + 2 * n);
        let oh2 = z.slice(pre_len + 2 * n..pre_len + 3 * n);

        // Round 2: 16-lane one-hot of bits 0..4 = replicate(oh0, x4) & expand(oh1, 4 lanes each).
        let bx = oh0.xor(&oh0.shl(4)).xor(&oh0.shl(8)).xor(&oh0.shl(12));
        let mut by = oh1.broadcast(0, 0xF);
        for k in 1..4u32 {
            by = by.xor(&oh1.broadcast(k, 0xF << (4 * k)));
        }
        let o16 = self.and_words(&bx, &by);

        // Round 3: 64-lane one-hot = replicate(o16, x4) & expand(oh2, 16 lanes each).
        let cx = o16.xor(&o16.shl(16)).xor(&o16.shl(32)).xor(&o16.shl(48));
        let mut cy = oh2.broadcast(0, 0xFFFF);
        for k in 1..4u32 {
            cy = cy.xor(&oh2.broadcast(k, 0xFFFF << (16 * k)));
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
        // Round 1 (merged): audit AND + suffix-OR level 1 + one-hot round 1.
        let mut h = s.and_pub(hi_mask);
        let (a0, a1) = Self::audit_and_inputs(&s);
        let pre_in = (BitWords::concat(&[&a0, &h]), BitWords::concat(&[&a1, &h.shr(1)]));
        let (onehot, pre) = self.onehot64_packed(&s, idx_lo, pre_in);
        let ovf = Self::audit_or_words(&s, &pre.slice(0..n));
        h = h.xor(&h.shr(1)).xor(&pre.slice(n..2 * n));
        // Rounds 2..: remaining suffix-OR levels (the one-hot rounds 2, 3 ran concurrently in the same depth).
        let span = 58 - hi_start;
        let mut d = 2u32;
        while d < span {
            let shifted = h.shr(d);
            // Levels 2 and 4 depend only on levels 1 and 2, so they ride in one-hot rounds 2 and 3 (already counted).
            let and = if d <= 4 { self.and_words_inner(&h, &shifted) } else { self.and_words(&h, &shifted) };
            h = h.xor(&shifted).xor(&and);
            d <<= 1;
        }
        // Clamp round: above = [x >= 0] & hi_or; in_win = [x >= 0] & !hi_or = [x >= 0] ^ above.
        let nonneg = s.shr(58).and_pub(1);
        let hi_or = h.shr(hi_start).and_pub(1);
        let above_bit = self.and_words(&nonneg, &hi_or);
        // Lane 0: in_win, lane 1: above, lanes 2..2 + idx_lo: t bits.
        let in_win = nonneg.xor(&above_bit);
        let flags = in_win.xor(&above_bit.shl(1)).xor(&s.and_pub(low_mask(idx_lo)).shl(2));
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
        let acc: Vec<Sh> = cs[2].iter().zip(&tc3).map(|(&a, &b)| Self::add(a, b)).collect();
        let tacc = self.fmul_slice(&t_sh, &acc, frac);
        let acc: Vec<Sh> = cs[1].iter().zip(&tacc).map(|(&a, &b)| Self::add(a, b)).collect();
        let tacc = self.fmul_slice(&t_sh, &acc, frac);
        let poly: Vec<Sh> = cs[0].iter().zip(&tacc).map(|(&a, &b)| Self::add(a, b)).collect();

        let in_win: Vec<Sh> = (0..n).map(|e| outs[0][e * fw]).collect();
        let above_sh: Vec<Sh> = (0..n).map(|e| outs[0][e * fw + 1]).collect();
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
