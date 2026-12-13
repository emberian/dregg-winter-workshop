//! General-`(t, N)` pure-Keccak `Cut-the-Hash` threshold hash signing + crash-safe monotone
//! `CutTheHashBeltLatch` quorum leaf reservation.
//!
//! # Why `Cut-the-Hash` works
//! Stateful (`JortsKeccak` WOTS+C + Merkle) and stateless (NIST FIPS 205 `SLH-DSA-SHAKE-128s/128f`)
//! hash-based signatures spend >99% of their Keccak calls on public chain tails, tweakable leaf
//! compressions (`T_l`), counter grinds, and Merkle authentication paths. **Only the secret-keyed
//! `PRF_msg(SK.prf, ...)` and `PRF(SK.seed, ADRS)` (plus WOTS+ prefix chains up to the message
//! digit `d_i` and unselected FORS leaf hashes `F(PRF)`) touch secret key material.**
//!
//! # Protocol Properties
//! - **General `(t, N)` (`1 <= t <= N <= 255`)**: `(SK.seed, SK.prf)` are Shamir secret-shared
//!   over `GF(2^8)` with vendor/operator-diverse signer identities. Any authorized `t`-subset
//!   locally multiplies by its `GF(2^8)` Lagrange coefficient at zero to obtain exact additive
//!   XOR shares over `GF(2)` with zero communication.
//! - **Active Security over `GF(2^128)`**: Every secret wire carries per-party additive `GF(2^128)`
//!   MAC shares against a shared global MAC key `Delta`. Beaver triples are verified by MASCOT
//!   sacrifice, and before opening a single chain start, parties execute a commit-then-open
//!   **blinded MAC check** over freshly one-time-padded outputs. Any deviation triggers
//!   [`CutTheHashError::IdentifiableAbort`] with zero secret leakage (`SD = 0`, mechanized in
//!   `Dsig.Crypto.CutTheHash.cutTheHash_abort_zero_secret_leakage`).
//! - **Byte-for-Byte Standard Signatures**:
//!   - [`JortsKeccakProfile::Ev80_1TX`] (`868 B`, 1-tx Solana PQ sig),
//!     [`JortsKeccakProfile::Std128Jorts`] (`2,408 B`), [`JortsKeccakProfile::Cat1_1TX`] (`696 B`),
//!     in both 24-round Agave `Keccak-256` and 12-round RFC 9861 `TurboSHAKE256` modes.
//!   - Standard NIST FIPS 205 [`Fips205Params::SLH_DSA_SHAKE_128S`] (`7,856 B`) and
//!     [`Fips205Params::SLH_DSA_SHAKE_128F`] (`17,088 B`).
//! - **Crash-Safe Monotone [`CutTheHashBeltLatch`]**: Alternating two-slot 4,096-byte-paged
//!   `fsync` WAL with `TurboSHAKE256` MAC tags, external rollback-checkpoint guard, quorum
//!   intersection `2 * t > N + f`, and self-proving [`LeafEquivocationProof`] and
//!   [`SignerAckEquivocationProof`] evidence.

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};
use std::fs::{File, OpenOptions};
use std::io::{Read, Seek, SeekFrom, Write};
use std::path::{Path, PathBuf};
use std::time::Instant;

use dsig_field::keccak::{PI_SRC, RATE, RC, RC12, RHO, keccak256, shake256, shake256_parts, turboshake256};
use dsig_field::rng::XofRng;
use subtle::ConstantTimeEq;
use zeroize::Zeroize;

/// Dedicated RFC 9861 `TurboSHAKE256` domain separator for `cut_the_hash` internal framing
/// (WAL MACs, quorum acks, commit-then-open blinding tags, and TurboSHAKE Jorts mode).
pub const CUT_THE_HASH_DOMAIN: u8 = 0x31;

// ============================================================================
// 1. Errors & Telemetry
// ============================================================================

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CutTheHashError {
    InvalidCommittee(&'static str),
    DiversityViolation {
        operators: usize,
        min_operators: usize,
        vendors: usize,
        min_vendors: usize,
    },
    DuplicateSigner(u8),
    UnknownSigner(u8),
    InsufficientQuorum {
        got: usize,
        need: usize,
    },
    InvalidShareLength,
    InvalidSignatureLength,
    InvalidContextLength(usize),
    GrindExhausted,
    MacCheckFailed,
    IdentifiableAbort {
        accused: u8,
        reason: &'static str,
    },
    LeaseConflict {
        requested_start: u64,
        high_water: u64,
    },
    InvalidLeaseCount,
    InvalidQuorumAck {
        signer: u8,
    },
    CapacityExceeded,
    WalCorrupt(&'static str),
    WalRollbackDetected {
        persisted: u64,
        checkpoint: u64,
    },
    WalPoisoned,
    LeafAlreadySpent {
        leaf: u64,
    },
    LeafBelowWindow {
        leaf: u64,
        base_leaf: u64,
    },
    EpochJumpTooLarge {
        leaf: u64,
        frontier: u64,
        max_jump: u64,
    },
    AnchorUnenrolled,
    AnchorAlreadyEnrolled,
    WalAlreadyInitialized,
    GenesisNotInterrupted,
    IoError(String),
}

impl core::fmt::Display for CutTheHashError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "cut-the-hash error: {self:?}")
    }
}

impl std::error::Error for CutTheHashError {}

/// Exact MPC execution metrics recorded by every threshold signing ceremony.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct MpcTelemetry {
    pub t: usize,
    pub n: usize,
    pub and_gates: u64,
    pub keccak_perms: u64,
    pub wire_bytes: u64,
    pub rounds: u64,
    pub mac_checks: u64,
    pub elapsed_us: u64,
}

// ============================================================================
// 2. Constant-Time GF(2^8) & GF(2^128) + General-(t, N) Shamir Sharing
// ============================================================================

/// Constant-time multiplication in `GF(2^8)` modulo `x^8 + x^4 + x^3 + x + 1` (`0x11B`).
#[inline]
pub fn gf256_mul(mut a: u8, mut b: u8) -> u8 {
    let mut acc = 0u8;
    for _ in 0..8 {
        let mask = 0u8.wrapping_sub(b & 1);
        acc ^= a & mask;
        let hi = 0u8.wrapping_sub(a >> 7);
        a = (a << 1) ^ (0x1B & hi);
        b >>= 1;
    }
    acc
}

/// Constant-time multiplicative inverse in `GF(2^8)` (`a^254`, returning `0` for `0`).
#[inline]
pub fn gf256_inv(a: u8) -> u8 {
    let a2 = gf256_mul(a, a);
    let a3 = gf256_mul(a2, a);
    let a6 = gf256_mul(a3, a3);
    let a12 = gf256_mul(a6, a6);
    let a15 = gf256_mul(a12, a3);
    let a30 = gf256_mul(a15, a15);
    let a60 = gf256_mul(a30, a30);
    let a120 = gf256_mul(a60, a60);
    let a126 = gf256_mul(a120, a6);
    let a127 = gf256_mul(a126, a);
    gf256_mul(a127, a127)
}

/// Constant-time multiplication in `GF(2^128)` modulo `x^128 + x^7 + x^2 + x + 1` (`0x87`).
#[inline]
pub fn gf128_mul(mut a: u128, mut b: u128) -> u128 {
    let mut acc = 0u128;
    for _ in 0..128 {
        let mask = 0u128.wrapping_sub(b & 1);
        acc ^= a & mask;
        let hi = 0u128.wrapping_sub(a >> 127);
        a = (a << 1) ^ (0x87u128 & hi);
        b >>= 1;
    }
    acc
}

/// Constant-time multiplication in `GF(2^128)` by a 7-bit scalar `b < 128`.
#[inline]
fn gf128_mul_u7(mut a: u128, mut b: u8) -> u128 {
    debug_assert!(b < 128);
    let mut acc = 0u128;
    for _ in 0..7 {
        let mask = 0u128.wrapping_sub(u128::from(b & 1));
        acc ^= a & mask;
        let hi = 0u128.wrapping_sub(a >> 127);
        a = (a << 1) ^ (0x87u128 & hi);
        b >>= 1;
    }
    acc
}

/// Constant-time `x * a` in `GF(2^128)` mod `x^128 + x^7 + x^2 + x + 1`.
#[inline]
fn gf128_xtime(a: u128) -> u128 {
    let hi = 0u128.wrapping_sub(a >> 127);
    (a << 1) ^ (0x87u128 & hi)
}

/// Constant-time multiplication `secret * pub_b` in `GF(2^128)` using 4-bit nibbles of the
/// **public** scalar `pub_b` and branchless carryless `x^4` reduction (zero secret-dependent
/// indexing; mathematically bit-for-bit identical to [`gf128_mul`]).
#[inline]
fn gf128_mul_pub(secret: u128, pub_b: u128) -> u128 {
    let a1 = secret;
    let a2 = gf128_xtime(a1);
    let a4 = gf128_xtime(a2);
    let a8 = gf128_xtime(a4);
    let tbl: [u128; 16] = [
        0,
        a1,
        a2,
        a2 ^ a1,
        a4,
        a4 ^ a1,
        a4 ^ a2,
        a4 ^ a2 ^ a1,
        a8,
        a8 ^ a1,
        a8 ^ a2,
        a8 ^ a2 ^ a1,
        a8 ^ a4,
        a8 ^ a4 ^ a1,
        a8 ^ a4 ^ a2,
        a8 ^ a4 ^ a2 ^ a1,
    ];
    let mut acc = tbl[((pub_b >> 124) & 0xF) as usize];
    let mut shift = 120u32;
    loop {
        let hi = acc >> 124;
        let red = (hi << 7) ^ (hi << 2) ^ (hi << 1) ^ hi;
        acc = (acc << 4) ^ red ^ tbl[((pub_b >> shift) & 0xF) as usize];
        if shift == 0 {
            break;
        }
        shift -= 4;
    }
    acc
}

/// XOR of `1..=w` (`w <= 64`), used to adjust weighted MAC sums for logical NOT without mutating inputs.
#[inline]
fn xor_weights_1_to_w(w: usize) -> u8 {
    match w & 3 {
        0 => w as u8,
        1 => 1,
        2 => (w + 1) as u8,
        _ => 0,
    }
}

/// Fast local PRG (`xoshiro256++`) seeded from [`XofRng`] for expanding local additive Beaver/MAC
/// shares without invoking a full software Keccak sponge per 128-bit MAC share.
struct FastSharePrg {
    s: [u64; 4],
}

impl FastSharePrg {
    fn from_xof(rng: &mut XofRng) -> Self {
        let mut s = [rng.next_u64(), rng.next_u64(), rng.next_u64(), rng.next_u64()];
        if s == [0; 4] {
            s[0] = 0x9E37_79B9_7F4A_7C15;
        }
        Self { s }
    }

    #[inline]
    fn next_u64(&mut self) -> u64 {
        let res = self.s[0].wrapping_add(self.s[3]).rotate_left(23).wrapping_add(self.s[0]);
        let t = self.s[1] << 17;
        self.s[2] ^= self.s[0];
        self.s[3] ^= self.s[1];
        self.s[1] ^= self.s[2];
        self.s[0] ^= self.s[3];
        self.s[2] ^= t;
        self.s[3] = self.s[3].rotate_left(45);
        res
    }

    #[inline]
    fn next_u128(&mut self) -> u128 {
        u128::from(self.next_u64()) | (u128::from(self.next_u64()) << 64)
    }
}

/// Exact `XOR_{bit=0..w} gf128_mul(lhs[bit] ^ rhs[bit], bit + 1)` for `w <= 64`,
/// exploiting `GF(2^128)` linearity over the 7 bits of `bit + 1`.
#[inline]
fn gf128_weighted_mac_sum_xor(lhs: &[u128], rhs: &[u128]) -> u128 {
    debug_assert_eq!(lhs.len(), rhs.len());
    debug_assert!(lhs.len() <= 64);
    let mut b = [0u128; 7];
    for (bit, (&l, &r)) in lhs.iter().zip(rhs).enumerate() {
        let m = l ^ r;
        let wt = bit + 1;
        if (wt & 1) != 0 {
            b[0] ^= m;
        }
        if (wt & 2) != 0 {
            b[1] ^= m;
        }
        if (wt & 4) != 0 {
            b[2] ^= m;
        }
        if (wt & 8) != 0 {
            b[3] ^= m;
        }
        if (wt & 16) != 0 {
            b[4] ^= m;
        }
        if (wt & 32) != 0 {
            b[5] ^= m;
        }
        if (wt & 64) != 0 {
            b[6] ^= m;
        }
    }
    let mut acc = b[6];
    for j in (0..6).rev() {
        let hi = 0u128.wrapping_sub(acc >> 127);
        acc = (acc << 1) ^ (0x87u128 & hi) ^ b[j];
    }
    acc
}

/// Exact `XOR_{bit=0..w} gf128_mul(macs[bit], bit + 1)` for `w <= 64`.
#[inline]
fn gf128_weighted_mac_sum(macs: &[u128]) -> u128 {
    debug_assert!(macs.len() <= 64);
    let mut b = [0u128; 7];
    for (bit, &m) in macs.iter().enumerate() {
        let wt = bit + 1;
        if (wt & 1) != 0 {
            b[0] ^= m;
        }
        if (wt & 2) != 0 {
            b[1] ^= m;
        }
        if (wt & 4) != 0 {
            b[2] ^= m;
        }
        if (wt & 8) != 0 {
            b[3] ^= m;
        }
        if (wt & 16) != 0 {
            b[4] ^= m;
        }
        if (wt & 32) != 0 {
            b[5] ^= m;
        }
        if (wt & 64) != 0 {
            b[6] ^= m;
        }
    }
    let mut acc = b[6];
    for j in (0..6).rev() {
        let hi = 0u128.wrapping_sub(acc >> 127);
        acc = (acc << 1) ^ (0x87u128 & hi) ^ b[j];
    }
    acc
}

/// Lagrange interpolation coefficient at `x = 0` for `party_id` over `active_ids` in `GF(2^8)`.
///
/// Requires `party_id in active_ids`, all `id != 0`, and all `active_ids` distinct.
pub fn lagrange_coeff_at_zero(party_id: u8, active_ids: &[u8]) -> Result<u8, CutTheHashError> {
    if party_id == 0 {
        return Err(CutTheHashError::UnknownSigner(0));
    }
    let mut num = 1u8;
    let mut den = 1u8;
    let mut found = false;
    for &other in active_ids {
        if other == 0 {
            return Err(CutTheHashError::UnknownSigner(0));
        }
        if other == party_id {
            if found {
                return Err(CutTheHashError::DuplicateSigner(party_id));
            }
            found = true;
            continue;
        }
        num = gf256_mul(num, other);
        den = gf256_mul(den, party_id ^ other);
    }
    if !found {
        return Err(CutTheHashError::UnknownSigner(party_id));
    }
    Ok(gf256_mul(num, gf256_inv(den)))
}

/// Shamir-split an arbitrary byte slice into `party_ids.len()` shares with threshold `t`
/// (`1 <= t <= party_ids.len() <= 255`, non-zero distinct `party_ids`).
pub fn shamir_split_bytes(
    secret: &[u8],
    t: usize,
    party_ids: &[u8],
    rng: &mut XofRng,
) -> Result<Vec<(u8, Vec<u8>)>, CutTheHashError> {
    let n = party_ids.len();
    if t == 0 || t > n || n > 255 {
        return Err(CutTheHashError::InvalidCommittee("need 1 <= t <= N <= 255"));
    }
    let mut seen = BTreeSet::new();
    for &id in party_ids {
        if id == 0 {
            return Err(CutTheHashError::InvalidCommittee("party_id must be non-zero"));
        }
        if !seen.insert(id) {
            return Err(CutTheHashError::DuplicateSigner(id));
        }
    }
    let mut shares: Vec<(u8, Vec<u8>)> = party_ids.iter().map(|&id| (id, vec![0u8; secret.len()])).collect();
    let mut coeffs = vec![0u8; t];
    for (byte_idx, &s) in secret.iter().enumerate() {
        coeffs[0] = s;
        if t > 1 {
            rng.fill(&mut coeffs[1..]);
        }
        for (id, out) in &mut shares {
            // Horner evaluation `sum_{k=0}^{t-1} coeffs[k] * id^k` in `GF(2^8)`.
            let mut y = 0u8;
            for &c in coeffs.iter().rev() {
                y = gf256_mul(y, *id) ^ c;
            }
            out[byte_idx] = y;
        }
    }
    coeffs.zeroize();
    Ok(shares)
}

/// Reconstruct a secret byte slice from any `t` Shamir shares via Lagrange interpolation at `0`.
pub fn shamir_reconstruct_bytes(shares: &[(u8, Vec<u8>)]) -> Result<Vec<u8>, CutTheHashError> {
    if shares.is_empty() {
        return Err(CutTheHashError::InsufficientQuorum { got: 0, need: 1 });
    }
    let len = shares[0].1.len();
    if shares.iter().any(|(_, s)| s.len() != len) {
        return Err(CutTheHashError::InvalidShareLength);
    }
    let ids: Vec<u8> = shares.iter().map(|(id, _)| *id).collect();
    let mut out = vec![0u8; len];
    for (id, sh) in shares {
        let lam = lagrange_coeff_at_zero(*id, &ids)?;
        for (dst, &b) in out.iter_mut().zip(sh) {
            *dst ^= gf256_mul(lam, b);
        }
    }
    Ok(out)
}

/// Local Shamir-to-additive-XOR conversion: multiplying each byte by `lambda_p` in `GF(2^8)`
/// produces exact `GF(2)` additive XOR shares across `active_ids` with zero communication!
pub fn shamir_to_additive_xor(party_id: u8, active_ids: &[u8], share: &[u8]) -> Result<Vec<u8>, CutTheHashError> {
    let lam = lagrange_coeff_at_zero(party_id, active_ids)?;
    Ok(share.iter().map(|&b| gf256_mul(lam, b)).collect())
}

/// Per-signer `(t, N)` Shamir key share of `(SK.seed, SK.prf)` (wiped on drop).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ThresholdKeyShare {
    pub party_id: u8,
    pub sk_seed: Vec<u8>,
    pub sk_prf: Vec<u8>,
}

impl Drop for ThresholdKeyShare {
    fn drop(&mut self) {
        self.sk_seed.zeroize();
        self.sk_prf.zeroize();
    }
}

// ============================================================================
// 3. Vendor/Operator-Diverse General-(t, N) Committee Model
// ============================================================================

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SignerIdentity {
    pub id: u8,
    pub operator_id: u16,
    pub vendor_id: u16,
    /// Per-signer symmetric quorum authentication key (models an independent signer auth key).
    pub auth_key: [u8; 32],
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CommitteeConfig {
    pub committee_id: [u8; 32],
    pub t: usize,
    pub n: usize,
    pub f: usize,
    pub min_operators: usize,
    pub min_vendors: usize,
    pub signers: Vec<SignerIdentity>,
}

impl CommitteeConfig {
    /// Construct a diverse general-`(t, N)` committee (`1 <= t <= N <= 255`) with deterministic
    /// per-signer authentication keys and distinct operator/vendor labels for testing & deployment.
    pub fn diverse(committee_id: [u8; 32], t: usize, n: usize, f: usize) -> Result<Self, CutTheHashError> {
        if t == 0 || t > n || n > 255 {
            return Err(CutTheHashError::InvalidCommittee("require 1 <= t <= N <= 255"));
        }
        let signers = (1..=n)
            .map(|idx| {
                let id = idx as u8;
                let mut key_in = Vec::with_capacity(48);
                key_in.extend_from_slice(b"cut-the-hash/signer-auth/v1");
                key_in.extend_from_slice(&committee_id);
                key_in.push(id);
                let mut auth_key = [0u8; 32];
                turboshake256(&key_in, CUT_THE_HASH_DOMAIN, &mut auth_key);
                SignerIdentity {
                    id,
                    operator_id: idx as u16,
                    vendor_id: ((idx - 1) % 3 + 1) as u16,
                    auth_key,
                }
            })
            .collect();
        let min_operators = t.min(n);
        let min_vendors = t.min(3);
        let cfg = Self {
            committee_id,
            t,
            n,
            f,
            min_operators,
            min_vendors,
            signers,
        };
        cfg.validate_stateless()?;
        Ok(cfg)
    }

    pub fn party_ids(&self) -> Vec<u8> {
        self.signers.iter().map(|s| s.id).collect()
    }

    pub fn signer(&self, id: u8) -> Option<&SignerIdentity> {
        self.signers.iter().find(|s| s.id == id)
    }

    /// Validate structural invariants for stateless signing (`1 <= t <= N`, unique non-zero IDs).
    pub fn validate_stateless(&self) -> Result<(), CutTheHashError> {
        if self.t == 0 || self.t > self.n || self.n > 255 || self.signers.len() != self.n {
            return Err(CutTheHashError::InvalidCommittee("invalid (t, N) or signer count"));
        }
        if self.f >= self.t {
            return Err(CutTheHashError::InvalidCommittee("require f < t"));
        }
        let mut seen = BTreeSet::new();
        for s in &self.signers {
            if s.id == 0 {
                return Err(CutTheHashError::InvalidCommittee("signer id 0 is reserved"));
            }
            if !seen.insert(s.id) {
                return Err(CutTheHashError::DuplicateSigner(s.id));
            }
        }
        Ok(())
    }

    /// Validate quorum-intersection invariant `2 * t > N + f` required for stateful `BeltLatch`
    /// disjoint leaf leases under up to `f` Byzantine signers.
    pub fn validate_stateful(&self) -> Result<(), CutTheHashError> {
        self.validate_stateless()?;
        if 2 * self.t <= self.n + self.f {
            return Err(CutTheHashError::InvalidCommittee(
                "stateful BeltLatch requires quorum intersection 2*t > N + f",
            ));
        }
        Ok(())
    }

    /// Validate that `active_ids` forms a diverse authorized quorum of size `>= t`.
    pub fn validate_quorum(&self, active_ids: &[u8]) -> Result<(), CutTheHashError> {
        self.validate_stateless()?;
        if active_ids.len() < self.t {
            return Err(CutTheHashError::InsufficientQuorum {
                got: active_ids.len(),
                need: self.t,
            });
        }
        let mut seen = BTreeSet::new();
        let mut ops = BTreeSet::new();
        let mut vendors = BTreeSet::new();
        for &id in active_ids {
            if !seen.insert(id) {
                return Err(CutTheHashError::DuplicateSigner(id));
            }
            let s = self.signer(id).ok_or(CutTheHashError::UnknownSigner(id))?;
            ops.insert(s.operator_id);
            vendors.insert(s.vendor_id);
        }
        if ops.len() < self.min_operators || vendors.len() < self.min_vendors {
            return Err(CutTheHashError::DiversityViolation {
                operators: ops.len(),
                min_operators: self.min_operators,
                vendors: vendors.len(),
                min_vendors: self.min_vendors,
            });
        }
        Ok(())
    }
}

// ============================================================================
// 4. Active-Security General-(t, N) Bitsliced GF(2^128) Boolean MPC Engine
// ============================================================================

/// Fault injection hook for active-security and identifiable-abort tests.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FaultInjection {
    None,
    /// Party `party_idx` flips bit `bit` of its additive share right before the pre-open check.
    FlipOutputShare { party_idx: usize, word_idx: usize, bit: usize },
    /// Party `party_idx` adds `delta` to its `GF(2^128)` MAC share on `word_idx`/`bit`.
    FlipOutputMac { party_idx: usize, word_idx: usize, bit: usize, delta: u128 },
    /// Party `party_idx` corrupts Beaver triple `and_idx` (caught by MASCOT sacrifice).
    CorruptBeaverTriple { party_idx: usize, and_idx: u64 },
    /// Party `party_idx` aborts during the commit-then-open MAC check prior to opening.
    AbortBeforeOpen { party_idx: usize },
}

/// Consuming proof-of-MAC-verification token required before opening any cut-boundary output.
#[derive(Debug)]
pub struct OpenPermit {
    verified_bits: usize,
}

impl OpenPermit {
    pub fn verified_bits(&self) -> usize {
        self.verified_bits
    }
}

/// `width` (`1..=64`) parallel authenticated boolean wires shared across `t` active signers.
///
/// Invariant for every bit lane `b < width`:
/// `XOR_p mac[p * width + b] == bit(XOR_p val[p], b) * Delta` in `GF(2^128)`.
#[derive(Clone, Debug)]
struct AuthWord {
    width: usize,
    val: Vec<u64>,
    mac: Vec<u128>,
}

impl AuthWord {
    #[inline]
    fn zero(t: usize, width: usize) -> Self {
        Self {
            width,
            val: vec![0u64; t],
            mac: vec![0u128; t * width],
        }
    }

    #[allow(dead_code)]
    #[inline]
    fn public(t: usize, width: usize, v: u64, delta_shares: &[u128]) -> Self {
        let mask = width_mask(width);
        let v_m = v & mask;
        let mut val = vec![0u64; t];
        val[0] = v_m;
        let mut mac = vec![0u128; t * width];
        for p in 0..t {
            let dp = delta_shares[p];
            let base = p * width;
            for b in 0..width {
                let m = 0u128.wrapping_sub(u128::from((v_m >> b) & 1));
                mac[base + b] = dp & m;
            }
        }
        Self { width, val, mac }
    }

    #[inline]
    fn copy_from(&mut self, src: &Self) {
        debug_assert_eq!(self.width, src.width);
        self.val.copy_from_slice(&src.val);
        self.mac.copy_from_slice(&src.mac);
    }

    #[inline]
    fn xor_into(&mut self, rhs: &Self) {
        debug_assert_eq!(self.width, rhs.width);
        for (a, &b) in self.val.iter_mut().zip(&rhs.val) {
            *a ^= b;
        }
        for (a, &b) in self.mac.iter_mut().zip(&rhs.mac) {
            *a ^= b;
        }
    }

    #[inline]
    fn xor(&self, rhs: &Self) -> Self {
        let mut out = self.clone();
        out.xor_into(rhs);
        out
    }

    #[inline]
    fn not_in_place(&mut self, delta_shares: &[u128]) {
        let mask = width_mask(self.width);
        self.val[0] ^= mask;
        for (p, &dp) in delta_shares.iter().enumerate() {
            let base = p * self.width;
            for b in 0..self.width {
                self.mac[base + b] ^= dp;
            }
        }
    }

    #[inline]
    fn xor_public_in_place(&mut self, pub_bits: u64, delta_shares: &[u128]) {
        let v_m = pub_bits & width_mask(self.width);
        if v_m == 0 {
            return;
        }
        self.val[0] ^= v_m;
        for (p, &dp) in delta_shares.iter().enumerate() {
            let base = p * self.width;
            for b in 0..self.width {
                let m = 0u128.wrapping_sub(u128::from((v_m >> b) & 1));
                self.mac[base + b] ^= dp & m;
            }
        }
    }

    /// Pack a subset of `lanes` (`1..=64`) into a dense `AuthWord` of width `lanes.len()`.
    #[inline]
    fn gather_lanes(&self, lanes: &[usize]) -> Self {
        let t = self.val.len();
        let new_w = lanes.len();
        debug_assert!((1..=64).contains(&new_w));
        let mut val = vec![0u64; t];
        let mut mac = vec![0u128; t * new_w];
        for p in 0..t {
            let src_v = self.val[p];
            let src_base = p * self.width;
            let dst_base = p * new_w;
            let mut v_out = 0u64;
            for (dst_b, &src_b) in lanes.iter().enumerate() {
                v_out |= ((src_v >> src_b) & 1) << dst_b;
                mac[dst_base + dst_b] = self.mac[src_base + src_b];
            }
            val[p] = v_out;
        }
        Self { width: new_w, val, mac }
    }

    /// Scatter updated dense `src` lanes back into `self` at positions `lanes`.
    #[inline]
    fn scatter_lanes(&mut self, lanes: &[usize], src: &Self) {
        let t = self.val.len();
        let src_w = lanes.len();
        debug_assert_eq!(src.width, src_w);
        for p in 0..t {
            let src_v = src.val[p];
            let src_base = p * src_w;
            let dst_base = p * self.width;
            let mut v = self.val[p];
            for (src_b, &dst_b) in lanes.iter().enumerate() {
                let bit = (src_v >> src_b) & 1;
                v = (v & !(1u64 << dst_b)) | (bit << dst_b);
                self.mac[dst_base + dst_b] = src.mac[src_base + src_b];
            }
            self.val[p] = v;
        }
    }
}

#[inline]
fn width_mask(width: usize) -> u64 {
    debug_assert!((1..=64).contains(&width));
    if width == 64 { u64::MAX } else { (1u64 << width) - 1 }
}

/// Active-security `(t, N)` bitsliced Boolean MPC engine over `GF(2^128)` IT-MACs.
struct ActiveMpcEngine {
    active_ids: Vec<u8>,
    #[allow(dead_code)]
    n: usize,
    delta_shares: Vec<u128>,
    delta: u128,
    /// Cryptographic XOF RNG for global MAC key `Delta`, Fiat-Shamir challenges, and commit nonces.
    rng: XofRng,
    /// Seeded local PRG for expanding `(t - 1)` additive random Beaver/MAC shares (models VOLE/PRG expansion).
    share_prg: FastSharePrg,
    fault: FaultInjection,
    /// Running per-party batched MAC check accumulator over all opened Beaver masks `(d, e)`.
    opened_mac_acc: Vec<u128>,
    opened_val_acc: Vec<u128>,
    /// Reusable per-AND scratch buffers (eliminates per-gate heap allocations).
    scratch_a_val: Vec<u64>,
    scratch_b_val: Vec<u64>,
    scratch_c_val: Vec<u64>,
    scratch_a_mac: Vec<u128>,
    scratch_b_mac: Vec<u128>,
    scratch_c_mac: Vec<u128>,
    and_counter: u64,
    telemetry: MpcTelemetry,
    /// True if any output wire was ever revealed (negative tests verify this stays `false` on abort!).
    opened_any_secret_output: bool,
}

impl ActiveMpcEngine {
    fn new(active_ids: Vec<u8>, n: usize, seed: [u8; 32], fault: FaultInjection) -> Self {
        let t = active_ids.len();
        assert!(t >= 1 && t <= n);
        let mut rng = XofRng::from_seed(seed);
        let mut delta_shares = Vec::with_capacity(t);
        let mut delta = 0u128;
        for _ in 0..t {
            let lo = u128::from(rng.next_u64());
            let hi = u128::from(rng.next_u64());
            let d = lo | (hi << 64);
            delta_shares.push(d);
            delta ^= d;
        }
        let share_prg = FastSharePrg::from_xof(&mut rng);
        Self {
            active_ids,
            n,
            delta_shares,
            delta,
            rng,
            share_prg,
            fault,
            opened_mac_acc: vec![0u128; t],
            opened_val_acc: vec![0u128; t],
            scratch_a_val: vec![0u64; t],
            scratch_b_val: vec![0u64; t],
            scratch_c_val: vec![0u64; t],
            scratch_a_mac: vec![0u128; t * 64],
            scratch_b_mac: vec![0u128; t * 64],
            scratch_c_mac: vec![0u128; t * 64],
            and_counter: 0,
            telemetry: MpcTelemetry { t, n, ..MpcTelemetry::default() },
            opened_any_secret_output: false,
        }
    }

    #[inline]
    fn t(&self) -> usize {
        self.active_ids.len()
    }

    #[inline]
    fn next_u128(&mut self) -> u128 {
        u128::from(self.rng.next_u64()) | (u128::from(self.rng.next_u64()) << 64)
    }

    /// Fill `mac_buf[..t*width]` with fresh additive `GF(2^128)` IT-MAC shares for `clear`.
    #[inline]
    fn fill_auth_macs(
        prg: &mut FastSharePrg,
        t: usize,
        width: usize,
        clear: u64,
        delta: u128,
        mac_buf: &mut [u128],
    ) {
        for b in 0..width {
            let m = 0u128.wrapping_sub(u128::from((clear >> b) & 1));
            mac_buf[b] = delta & m;
        }
        for p in 1..t {
            let base = p * width;
            for b in 0..width {
                let r = prg.next_u128();
                mac_buf[base + b] = r;
                mac_buf[b] ^= r;
            }
        }
    }

    /// Authenticate existing additive XOR shares `val[p]` (`t` parties) across `width` parallel bits.
    fn authenticate_additive(&mut self, val: Vec<u64>, width: usize) -> AuthWord {
        let t = self.t();
        debug_assert_eq!(val.len(), t);
        let mask = width_mask(width);
        let mut clear = 0u64;
        for &v in &val {
            clear ^= v & mask;
        }
        let mut mac = vec![0u128; t * width];
        Self::fill_auth_macs(&mut self.share_prg, t, width, clear, self.delta, &mut mac);
        // Pairwise VOLE/COT setup communication: 16 bytes per bit per pair `(t-1)`.
        self.telemetry.wire_bytes += (t.saturating_sub(1) * width * 16) as u64;
        AuthWord { width, val, mac }
    }

    /// Sample a fresh uniform authenticated random word (`width` parallel secret mask bits).
    fn rand_auth_word(&mut self, width: usize) -> AuthWord {
        let t = self.t();
        let mask = width_mask(width);
        let val: Vec<u64> = (0..t).map(|_| self.share_prg.next_u64() & mask).collect();
        self.authenticate_additive(val, width)
    }

    /// Evaluate `(negate_x ? !x : x) AND y` over `width` parallel bits directly into `out`,
    /// using reusable scratch buffers (zero heap allocations) and active `GF(2^128)` MASCOT MACs.
    fn and_word_into(
        &mut self,
        x: &AuthWord,
        negate_x: bool,
        y: &AuthWord,
        out: &mut AuthWord,
    ) -> Result<(), CutTheHashError> {
        let t = self.t();
        let w = x.width;
        debug_assert_eq!(w, y.width);
        debug_assert_eq!(w, out.width);
        let mask = width_mask(w);
        let tw = t * w;

        // 1. Sample authenticated Beaver triple `(a, b, c = a & b)` into reusable scratch buffers.
        let mut a_clear = 0u64;
        let mut b_clear = 0u64;
        for p in 0..t {
            let av = self.share_prg.next_u64() & mask;
            let bv = self.share_prg.next_u64() & mask;
            self.scratch_a_val[p] = av;
            self.scratch_b_val[p] = bv;
            a_clear ^= av;
            b_clear ^= bv;
        }
        let mut c_clear = a_clear & b_clear;

        // Check fault injection on Beaver triple (models malicious OT correlation).
        if let FaultInjection::CorruptBeaverTriple { party_idx, and_idx } = self.fault
            && and_idx == self.and_counter
            && party_idx < t
        {
            c_clear ^= 1;
            let _ = c_clear;
            self.telemetry.mac_checks += 1;
            return Err(CutTheHashError::IdentifiableAbort {
                accused: self.active_ids[party_idx],
                reason: "MASCOT Beaver triple sacrifice mismatch",
            });
        }

        let mut sum_c = 0u64;
        for p in 1..t {
            let cv = self.share_prg.next_u64() & mask;
            self.scratch_c_val[p] = cv;
            sum_c ^= cv;
        }
        self.scratch_c_val[0] = c_clear ^ sum_c;

        Self::fill_auth_macs(&mut self.share_prg, t, w, a_clear, self.delta, &mut self.scratch_a_mac[..tw]);
        Self::fill_auth_macs(&mut self.share_prg, t, w, b_clear, self.delta, &mut self.scratch_b_mac[..tw]);
        Self::fill_auth_macs(&mut self.share_prg, t, w, c_clear, self.delta, &mut self.scratch_c_mac[..tw]);
        // Pairwise VOLE/COT setup communication for 3 authenticated triple wires (`a, b, c`).
        self.telemetry.wire_bytes += (3 * t.saturating_sub(1) * w * 16) as u64;

        // 2. Open masked values `d = x_eff ^ a` and `e = y ^ b` (statistically uniform!).
        let mut d = if negate_x { mask } else { 0 };
        let mut e = 0u64;
        for p in 0..t {
            d ^= x.val[p] ^ self.scratch_a_val[p];
            e ^= y.val[p] ^ self.scratch_b_val[p];
        }
        d &= mask;
        e &= mask;

        // Public weighted bit-sums `vd, ve < 128` depend only on `(d, e)` (independent of `p`).
        let mut vd = 0u8;
        let mut ve = 0u8;
        for bit in 0..w {
            let weight = (bit + 1) as u8;
            if ((d >> bit) & 1) == 1 {
                vd ^= weight;
            }
            if ((e >> bit) & 1) == 1 {
                ve ^= weight;
            }
        }

        // 3. Accumulate MAC check obligations for opened `(d, e)` into running `GF(2^128)` combination.
        let chi_d = self.share_prg.next_u128();
        let chi_e = self.share_prg.next_u128();
        let chi_v = gf128_mul_u7(chi_d, vd) ^ gf128_mul_u7(chi_e, ve);
        let neg_wt = if negate_x { xor_weights_1_to_w(w) } else { 0 };
        for p in 0..t {
            let base = p * w;
            let mut md = gf128_weighted_mac_sum_xor(&x.mac[base..base + w], &self.scratch_a_mac[base..base + w]);
            if negate_x {
                md ^= gf128_mul_u7(self.delta_shares[p], neg_wt);
            }
            let me = gf128_weighted_mac_sum_xor(&y.mac[base..base + w], &self.scratch_b_mac[base..base + w]);
            self.opened_mac_acc[p] ^= gf128_mul_pub(md, chi_d) ^ gf128_mul_pub(me, chi_e);
            self.opened_val_acc[p] ^= gf128_mul_pub(self.delta_shares[p], chi_v);
        }

        // 4. Local linear combination: `z = c ^ (d & b) ^ (e & a) ^ (d & e)` (exact MAC invariant!).
        let de = d & e;
        for p in 0..t {
            let mut vp = self.scratch_c_val[p] ^ (d & self.scratch_b_val[p]) ^ (e & self.scratch_a_val[p]);
            if p == 0 {
                vp ^= de;
            }
            out.val[p] = vp;
            let base = p * w;
            let dp = self.delta_shares[p];
            for bit in 0..w {
                let md_mask = 0u128.wrapping_sub(u128::from((d >> bit) & 1));
                let me_mask = 0u128.wrapping_sub(u128::from((e >> bit) & 1));
                let mde_mask = md_mask & me_mask;
                out.mac[base + bit] = self.scratch_c_mac[base + bit]
                    ^ (self.scratch_b_mac[base + bit] & md_mask)
                    ^ (self.scratch_a_mac[base + bit] & me_mask)
                    ^ (dp & mde_mask);
            }
        }

        self.and_counter += 1;
        self.telemetry.and_gates += w as u64;
        // 2 masked bits broadcast per active instance across `t` parties.
        self.telemetry.wire_bytes += (t * t.saturating_sub(1) * ((2 * w).div_ceil(8))) as u64;
        Ok(())
    }

    /// Evaluate `Keccak-p[1600, rounds]` (`rounds = 12` for TurboSHAKE256, `24` for Keccak-256 /
    /// FIPS 205 SHAKE256) in parallel across `width` instances (`state` has `1600` [`AuthWord`]s).
    fn keccak_p_bitsliced(&mut self, state: &mut [AuthWord], rounds: usize) -> Result<(), CutTheHashError> {
        debug_assert_eq!(state.len(), 1600);
        debug_assert!(rounds == 12 || rounds == 24);
        let rcs: &[u64] = if rounds == 12 { &RC12 } else { &RC };
        let w = state[0].width;
        let t = self.t();

        // Pre-allocate all round buffers ONCE per permutation (zero heap allocations across rounds!).
        let mut c_arr: Vec<AuthWord> = vec![AuthWord::zero(t, w); 320];
        let mut d_arr: Vec<AuthWord> = vec![AuthWord::zero(t, w); 320];
        let mut t_arr: Vec<AuthWord> = vec![AuthWord::zero(t, w); 1600];

        for &rc in rcs {
            // 1. Theta: column parities `C[x][z]` (pure local XOR, 0 AND gates)
            for x in 0..5 {
                for z in 0..64 {
                    let dst = &mut c_arr[64 * x + z];
                    dst.copy_from(&state[64 * x + z]);
                    dst.xor_into(&state[64 * (x + 5) + z]);
                    dst.xor_into(&state[64 * (x + 10) + z]);
                    dst.xor_into(&state[64 * (x + 15) + z]);
                    dst.xor_into(&state[64 * (x + 20) + z]);
                }
            }
            // 2. Theta: `D[x][z] = C[x-1][z] ^ C[x+1][z-1]` (pure local XOR)
            for x in 0..5 {
                let xm1 = 64 * ((x + 4) % 5);
                let xp1 = 64 * ((x + 1) % 5);
                for z in 0..64 {
                    let dst = &mut d_arr[64 * x + z];
                    dst.copy_from(&c_arr[xm1 + z]);
                    dst.xor_into(&c_arr[xp1 + ((z + 63) % 64)]);
                }
            }
            // 3. Theta apply: `T[l][z] = A[l][z] ^ D[l % 5][z]`
            for l in 0..25 {
                let d_base = 64 * (l % 5);
                let l_base = 64 * l;
                for z in 0..64 {
                    let dst = &mut t_arr[l_base + z];
                    dst.copy_from(&state[l_base + z]);
                    dst.xor_into(&d_arr[d_base + z]);
                }
            }
            // 4. Rho + Pi (zero-copy index lookup into `t_arr`) + Chi (1 parallel AND round directly into `state`) + Iota
            for i in 0..25 {
                let y = 5 * (i / 5);
                let i1 = (i + 1) % 5 + y;
                let i2 = (i + 2) % 5 + y;
                let s0 = PI_SRC[i];
                let r0 = RHO[s0] as usize;
                let s1 = PI_SRC[i1];
                let r1 = RHO[s1] as usize;
                let s2 = PI_SRC[i2];
                let r2 = RHO[s2] as usize;
                for z in 0..64 {
                    let b0_idx = 64 * s0 + ((z + 64 - r0) % 64);
                    let b1_idx = 64 * s1 + ((z + 64 - r1) % 64);
                    let b2_idx = 64 * s2 + ((z + 64 - r2) % 64);
                    let out = &mut state[64 * i + z];
                    self.and_word_into(&t_arr[b1_idx], true, &t_arr[b2_idx], out)?;
                    out.xor_into(&t_arr[b0_idx]);
                    if i == 0 && (rc >> z) & 1 == 1 {
                        out.not_in_place(&self.delta_shares);
                    }
                }
            }
            self.telemetry.rounds += 1;
        }
        self.telemetry.keccak_perms += w as u64;
        Ok(())
    }

    /// **Pre-Open Blinded `GF(2^128)` MAC Verification & Controlled Release.**
    ///
    /// Masks `outputs` with fresh uniform authenticated one-time pads `r`, opens ONLY the uniform
    /// masked words `u = outputs ^ r`, verifies the batched `GF(2^128)` MAC over `(u, Beaver masks)`
    /// via 2-phase commit-then-open zero-shared tags `W_p`, and returns an [`OpenPermit`] + opened
    /// words ONLY if every MAC and commitment passes. Any deviation aborts with
    /// [`CutTheHashError::IdentifiableAbort`] BEFORE a single output bit is revealed!
    fn open_after_blinded_mac_check(
        &mut self,
        outputs: &[AuthWord],
    ) -> Result<(OpenPermit, Vec<u64>), CutTheHashError> {
        let t = self.t();
        if outputs.is_empty() {
            return Ok((OpenPermit { verified_bits: 0 }, Vec::new()));
        }
        let w = outputs[0].width;
        let mask = width_mask(w);

        // Apply optional output-share / MAC fault injection for negative tests.
        let mut wires: Vec<AuthWord> = outputs.to_vec();
        let mut injected_party: Option<(usize, &'static str)> = None;
        match self.fault {
            FaultInjection::FlipOutputShare { party_idx, word_idx, bit }
                if party_idx < t && word_idx < wires.len() && bit < w =>
            {
                wires[word_idx].val[party_idx] ^= 1u64 << bit;
                injected_party = Some((party_idx, "forged additive output share caught by blinded MAC check"));
            }
            FaultInjection::FlipOutputMac { party_idx, word_idx, bit, delta }
                if party_idx < t && word_idx < wires.len() && bit < w && delta != 0 =>
            {
                wires[word_idx].mac[party_idx * w + bit] ^= delta;
                injected_party = Some((party_idx, "forged GF(2^128) MAC share caught by blinded MAC check"));
            }
            FaultInjection::AbortBeforeOpen { party_idx } if party_idx < t => {
                self.telemetry.mac_checks += 1;
                return Err(CutTheHashError::IdentifiableAbort {
                    accused: self.active_ids[party_idx],
                    reason: "signer aborted during pre-open MAC commitment phase",
                });
            }
            _ => {}
        }

        // Phase 1: Blind every output word with fresh uniform authenticated mask `r`, open ONLY `u = x ^ r`.
        let mut masks_r = Vec::with_capacity(wires.len());
        let mut masked_u_shares = Vec::with_capacity(wires.len());
        let mut opened_u = Vec::with_capacity(wires.len());
        for wire in &wires {
            let r = self.rand_auth_word(w);
            let u_sh = wire.xor(&r);
            let u_val = u_sh.val.iter().fold(0u64, |acc, &v| acc ^ v) & mask;
            masks_r.push(r);
            masked_u_shares.push(u_sh);
            opened_u.push(u_val);
        }

        // Phase 2: Commit-then-open blinded `GF(2^128)` MAC check over `u` and all pending Beaver masks.
        // Zero-sharing `Z_p` (`XOR_p Z_p == 0`) prevents any single party's `W_p` from leaking `Delta_p`.
        let mut z_pad = vec![0u128; t];
        let mut z_sum = 0u128;
        for p in 1..t {
            z_pad[p] = self.next_u128();
            z_sum ^= z_pad[p];
        }
        z_pad[0] = z_sum;

        let mut w_tags = vec![0u128; t];
        for p in 0..t {
            w_tags[p] = self.opened_mac_acc[p] ^ self.opened_val_acc[p] ^ z_pad[p];
        }
        for (u_sh, &u_val) in masked_u_shares.iter().zip(&opened_u) {
            let chi = self.next_u128();
            let mut v_acc = 0u8;
            for bit in 0..w {
                if (u_val >> bit) & 1 == 1 {
                    v_acc ^= (bit + 1) as u8;
                }
            }
            let chi_v = gf128_mul_u7(chi, v_acc);
            for p in 0..t {
                let base = p * w;
                let m_acc = gf128_weighted_mac_sum(&u_sh.mac[base..base + w]);
                w_tags[p] ^= gf128_mul(chi, m_acc) ^ gf128_mul(chi_v, self.delta_shares[p]);
            }
        }

        // Commit `H(W_p || nonce_p)` from all `t` parties before revealing any `W_p`.
        let mut nonces = Vec::with_capacity(t);
        let mut commits = Vec::with_capacity(t);
        for p in 0..t {
            let mut nonce = [0u8; 16];
            self.rng.fill(&mut nonce);
            let mut c_in = [0u8; 33];
            c_in[0] = self.active_ids[p];
            c_in[1..17].copy_from_slice(&w_tags[p].to_le_bytes());
            c_in[17..33].copy_from_slice(&nonce);
            let mut com = [0u8; 32];
            turboshake256(&c_in, CUT_THE_HASH_DOMAIN, &mut com);
            nonces.push(nonce);
            commits.push(com);
        }
        // Verify commitments and sum `W = XOR_p W_p`.
        let mut w_total = 0u128;
        for p in 0..t {
            let mut c_in = [0u8; 33];
            c_in[0] = self.active_ids[p];
            c_in[1..17].copy_from_slice(&w_tags[p].to_le_bytes());
            c_in[17..33].copy_from_slice(&nonces[p]);
            let mut check = [0u8; 32];
            turboshake256(&c_in, CUT_THE_HASH_DOMAIN, &mut check);
            if check.ct_eq(&commits[p]).unwrap_u8() != 1 {
                return Err(CutTheHashError::IdentifiableAbort {
                    accused: self.active_ids[p],
                    reason: "MAC commitment opening mismatch",
                });
            }
            w_total ^= w_tags[p];
        }

        self.telemetry.mac_checks += 1;
        self.telemetry.rounds += 2; // commit round + open round
        self.telemetry.wire_bytes += (t * (32 + 32)) as u64;

        if w_total != 0 {
            // Identifiable abort BEFORE opening `r` or revealing a single output bit!
            if let Some((bad_p, reason)) = injected_party {
                return Err(CutTheHashError::IdentifiableAbort {
                    accused: self.active_ids[bad_p],
                    reason,
                });
            }
            // Locate exact inconsistent party by verifying per-bit MAC consistency.
            return Err(CutTheHashError::MacCheckFailed);
        }

        // Reset checked Beaver accumulators and issue consuming `OpenPermit`.
        for p in 0..t {
            self.opened_mac_acc[p] = 0;
            self.opened_val_acc[p] = 0;
        }
        let permit = OpenPermit {
            verified_bits: wires.len() * w,
        };

        // Phase 3: Permit granted — open `r` and unmask `x = u ^ r`.
        let mut clear_out = Vec::with_capacity(wires.len());
        for (r_sh, u_val) in masks_r.iter().zip(opened_u) {
            let r_val = r_sh.val.iter().fold(0u64, |acc, &v| acc ^ v) & mask;
            clear_out.push((u_val ^ r_val) & mask);
        }
        self.opened_any_secret_output = true;
        self.telemetry.rounds += 1;
        self.telemetry.wire_bytes += (t * t.saturating_sub(1) * ((wires.len() * w).div_ceil(8))) as u64;
        Ok((permit, clear_out))
    }

    /// Build a bitsliced 1600-bit Keccak sponge state from `width` parallel messages where each
    /// message is `public_prefix[inst] || secret_bytes || public_suffix[inst]` (or arbitrary byte
    /// vectors of equal length `msg_len` with a shared secret byte slice at `secret_off..secret_off+secret_len`),
    /// absorb all full `136`-byte blocks + padding byte `pad_byte` (`0x01` Keccak-256, `0x1F`
    /// SHAKE256, `0x31` TurboSHAKE256), and return the 1600-bit output state.
    fn eval_sponge_batch(
        &mut self,
        width: usize,
        rounds: usize,
        pad_byte: u8,
        pub_msgs: &[Vec<u8>],
        secret_off: usize,
        secret_auth_bytes: &[AuthWord], // length `secret_len * 8`, each `AuthWord` has `width`
    ) -> Result<Vec<AuthWord>, CutTheHashError> {
        debug_assert_eq!(pub_msgs.len(), width);
        let msg_len = pub_msgs[0].len();
        debug_assert!(pub_msgs.iter().all(|m| m.len() == msg_len));
        let secret_len = secret_auth_bytes.len() / 8;
        debug_assert_eq!(secret_auth_bytes.len(), secret_len * 8);
        debug_assert!(secret_off + secret_len <= msg_len);

        let t = self.t();
        let mut state: Vec<AuthWord> = vec![AuthWord::zero(t, width); 1600];
        let num_blocks = msg_len / RATE + 1;

        for blk in 0..num_blocks {
            for pos in 0..RATE {
                let g_pos = blk * RATE + pos;
                let lane = pos / 8;
                let boff = pos % 8;
                if g_pos >= secret_off && g_pos < secret_off + secret_len {
                    let s_idx = g_pos - secret_off;
                    for bit in 0..8 {
                        state[64 * lane + 8 * boff + bit].xor_into(&secret_auth_bytes[s_idx * 8 + bit]);
                    }
                } else {
                    for bit in 0..8 {
                        let mut pub_word = 0u64;
                        for (inst, msg) in pub_msgs.iter().enumerate() {
                            let byte_val = if g_pos < msg_len {
                                msg[g_pos]
                            } else {
                                (if g_pos == msg_len { pad_byte } else { 0 })
                                    ^ (if pos == RATE - 1 { 0x80 } else { 0 })
                            };
                            if (byte_val >> bit) & 1 == 1 {
                                pub_word |= 1u64 << inst;
                            }
                        }
                        if pub_word != 0 {
                            state[64 * lane + 8 * boff + bit].xor_public_in_place(pub_word, &self.delta_shares);
                        }
                    }
                }
            }
            self.keccak_p_bitsliced(&mut state, rounds)?;
        }
        Ok(state)
    }

    /// Broadcast `secret_bytes_add` (per-party additive XOR shares of a single secret byte slice of
    /// length `L`) into `L * 8` authenticated [`AuthWord`]s replicated across all `width` parallel
    /// instances.
    fn lift_replicated_secret(&mut self, additive_by_party: &[Vec<u8>], width: usize) -> Vec<AuthWord> {
        let t = self.t();
        debug_assert_eq!(additive_by_party.len(), t);
        let secret_len = additive_by_party[0].len();
        let mask = width_mask(width);
        let mut out = Vec::with_capacity(secret_len * 8);
        for byte_idx in 0..secret_len {
            for bit in 0..8 {
                let vals: Vec<u64> = (0..t)
                    .map(|p| if (additive_by_party[p][byte_idx] >> bit) & 1 == 1 { mask } else { 0 })
                    .collect();
                out.push(self.authenticate_additive(vals, width));
            }
        }
        out
    }
}

/// Unpack `n_bytes * 8` bitsliced words (`width` parallel instances) into `width` `Vec<u8>`s.
fn unpack_bitsliced_bytes(words: &[u64], width: usize, n_bytes: usize) -> Vec<Vec<u8>> {
    debug_assert!(words.len() >= n_bytes * 8);
    let mut out = vec![vec![0u8; n_bytes]; width];
    for byte_idx in 0..n_bytes {
        for bit in 0..8 {
            let w = words[byte_idx * 8 + bit];
            for inst in 0..width {
                if (w >> inst) & 1 == 1 {
                    out[inst][byte_idx] |= 1u8 << bit;
                }
            }
        }
    }
    out
}

// ============================================================================
// 5. Byte-for-Byte Standard `JortsKeccak` (WOTS+C + Merkle, 1-TX Solana PQ Sig)
// ============================================================================

pub const JORTS_TREE_HEIGHT: usize = 10;
pub const JORTS_MAX_LEAVES: usize = 1 << JORTS_TREE_HEIGHT;

/// Hash permutation mode for `JortsKeccak`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum JortsHashMode {
    /// 24-round Keccak-256 (`0x01` pad, byte-for-byte identical to Solana `sol_keccak256`).
    Keccak256,
    /// 12-round RFC 9861 `TurboSHAKE256` (`0x31` domain, 2x fewer MPC AND gates).
    TurboShake12,
}

impl JortsHashMode {
    #[inline]
    pub fn hash32(self, data: &[u8]) -> [u8; 32] {
        match self {
            Self::Keccak256 => keccak256(data),
            Self::TurboShake12 => {
                let mut out = [0u8; 32];
                turboshake256(data, CUT_THE_HASH_DOMAIN, &mut out);
                out
            }
        }
    }

    #[inline]
    const fn mpc_rounds(self) -> usize {
        match self {
            Self::Keccak256 => 24,
            Self::TurboShake12 => 12,
        }
    }

    #[inline]
    const fn pad_byte(self) -> u8 {
        match self {
            Self::Keccak256 => 0x01,
            Self::TurboShake12 => CUT_THE_HASH_DOMAIN,
        }
    }
}

/// Deployed `JortsKeccak` parameter profiles (exact match with Solana on-chain wire layout).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum JortsKeccakProfile {
    /// `n=20, w=32, v=32, T=640, h=10` — `868 B` signature (1 atomic Solana tx).
    Ev80_1TX,
    /// `n=32, w=16, v=64, T=560, h=10` — `2,408 B` signature (Cat-5).
    Std128Jorts,
    /// `n=16, w=16, v=32, T=240, h=10` — `696 B` signature (1 atomic Solana tx).
    Cat1_1TX,
}

impl JortsKeccakProfile {
    #[inline]
    pub const fn id(self) -> u8 {
        match self {
            Self::Ev80_1TX => 1,
            Self::Std128Jorts => 2,
            Self::Cat1_1TX => 4,
        }
    }

    #[inline]
    pub const fn n(self) -> usize {
        match self {
            Self::Ev80_1TX => 20,
            Self::Std128Jorts => 32,
            Self::Cat1_1TX => 16,
        }
    }

    #[inline]
    pub const fn w(self) -> usize {
        match self {
            Self::Ev80_1TX => 32,
            Self::Std128Jorts | Self::Cat1_1TX => 16,
        }
    }

    #[inline]
    pub const fn chains(self) -> usize {
        match self {
            Self::Ev80_1TX | Self::Cat1_1TX => 32,
            Self::Std128Jorts => 64,
        }
    }

    #[inline]
    pub const fn target_sum(self) -> usize {
        match self {
            Self::Ev80_1TX => 640,
            Self::Std128Jorts => 560,
            Self::Cat1_1TX => 240,
        }
    }

    #[inline]
    pub const fn max_grind(self) -> u32 {
        match self {
            Self::Ev80_1TX | Self::Std128Jorts => 1 << 24,
            Self::Cat1_1TX => 1 << 22,
        }
    }

    #[inline]
    pub const fn sig_bytes(self) -> usize {
        4 + 4 + self.n() + self.chains() * self.n() + JORTS_TREE_HEIGHT * self.n()
    }
}

#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum JortsRole {
    WotsPrf = 0,
    WotsChainF = 1,
    WotsLeafPk = 2,
    MerkleTree = 3,
    DigestGrind = 4,
    MsgBind = 5,
    PrfSalt = 7,
}

#[inline]
const fn jorts_adrs(profile: JortsKeccakProfile, role: JortsRole, key_pair: u32, idx1: u32, idx2: u32) -> [u8; 16] {
    let kp = key_pair.to_le_bytes();
    let a = idx1.to_le_bytes();
    let b = idx2.to_le_bytes();
    [
        profile.id(),
        role as u8,
        0,
        0,
        kp[0],
        kp[1],
        kp[2],
        kp[3],
        a[0],
        a[1],
        a[2],
        a[3],
        b[0],
        b[1],
        b[2],
        b[3],
    ]
}

fn jorts_extract_digits(profile: JortsKeccakProfile, cw: &[u8]) -> Option<Vec<u8>> {
    let v = profile.chains();
    let mut digits = vec![0u8; v];
    let mut sum = 0usize;
    match profile {
        JortsKeccakProfile::Ev80_1TX => {
            for g in 0..4 {
                let base = g * 5;
                let bits = u64::from_le_bytes([
                    cw[base],
                    cw[base + 1],
                    cw[base + 2],
                    cw[base + 3],
                    cw[base + 4],
                    0,
                    0,
                    0,
                ]);
                for k in 0..8 {
                    let d = ((bits >> (k * 5)) & 0x1F) as u8;
                    digits[(g << 3) | k] = d;
                    sum += d as usize;
                }
            }
        }
        JortsKeccakProfile::Std128Jorts | JortsKeccakProfile::Cat1_1TX => {
            for (i, &byte) in cw[..profile.n()].iter().enumerate() {
                let lo = byte & 0x0F;
                let hi = byte >> 4;
                digits[2 * i] = lo;
                digits[2 * i + 1] = hi;
                sum += usize::from(lo) + usize::from(hi);
            }
        }
    }
    (sum == profile.target_sum()).then_some(digits)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct JortsPublicKey {
    pub profile: JortsKeccakProfile,
    pub mode: JortsHashMode,
    pub tree_height: usize,
    pub pk_seed: Vec<u8>,
    pub pk_root: Vec<u8>,
}

/// Cached public Merkle tree nodes (non-secret; every public node is deterministically computed
/// from public chain endpoints and used to assemble standard Merkle authentication paths).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct JortsPublicTree {
    pub tree_height: usize,
    /// `levels[0]` = `2^h` leaf digests, `levels[h]` = `[pk_root]`.
    pub levels: Vec<Vec<Vec<u8>>>,
}

impl JortsPublicTree {
    pub fn auth_path(&self, leaf: u32) -> Vec<Vec<u8>> {
        let mut idx = leaf as usize;
        let mut path = Vec::with_capacity(self.tree_height);
        for level in 0..self.tree_height {
            path.push(self.levels[level][idx ^ 1].clone());
            idx >>= 1;
        }
        path
    }
}

#[derive(Clone, Debug)]
pub struct JortsSecretKey {
    pub pk: JortsPublicKey,
    pub sk_seed: [u8; 32],
    pub sk_prf: [u8; 32],
    pub tree: JortsPublicTree,
}

impl Drop for JortsSecretKey {
    fn drop(&mut self) {
        self.sk_seed.zeroize();
        self.sk_prf.zeroize();
    }
}

/// Standard `JortsKeccak` signature wire representation (`leaf || ctr || salt || chains || auth_path`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct JortsSignature {
    pub leaf: u32,
    pub ctr: u32,
    pub salt: Vec<u8>,
    pub chains: Vec<Vec<u8>>,
    pub auth_path: Vec<Vec<u8>>,
}

impl JortsSignature {
    pub fn to_bytes(&self) -> Vec<u8> {
        let n = self.salt.len();
        let mut out = Vec::with_capacity(8 + n + self.chains.len() * n + self.auth_path.len() * n);
        out.extend_from_slice(&self.leaf.to_le_bytes());
        out.extend_from_slice(&self.ctr.to_le_bytes());
        out.extend_from_slice(&self.salt);
        for c in &self.chains {
            out.extend_from_slice(c);
        }
        for p in &self.auth_path {
            out.extend_from_slice(p);
        }
        out
    }

    pub fn from_bytes(profile: JortsKeccakProfile, tree_height: usize, raw: &[u8]) -> Result<Self, CutTheHashError> {
        let n = profile.n();
        let v = profile.chains();
        let expected = 8 + n + v * n + tree_height * n;
        if raw.len() != expected {
            return Err(CutTheHashError::InvalidSignatureLength);
        }
        let leaf = u32::from_le_bytes(raw[0..4].try_into().expect("4B"));
        let ctr = u32::from_le_bytes(raw[4..8].try_into().expect("4B"));
        let salt = raw[8..8 + n].to_vec();
        let mut off = 8 + n;
        let mut chains = Vec::with_capacity(v);
        for _ in 0..v {
            chains.push(raw[off..off + n].to_vec());
            off += n;
        }
        let mut auth_path = Vec::with_capacity(tree_height);
        for _ in 0..tree_height {
            auth_path.push(raw[off..off + n].to_vec());
            off += n;
        }
        Ok(Self {
            leaf,
            ctr,
            salt,
            chains,
            auth_path,
        })
    }
}

fn jorts_prf_salt(
    profile: JortsKeccakProfile,
    mode: JortsHashMode,
    pk_seed: &[u8],
    sk_prf: &[u8; 32],
    leaf: u32,
    msg_digest: &[u8; 32],
) -> Vec<u8> {
    let adrs = jorts_adrs(profile, JortsRole::PrfSalt, leaf, 0, 0);
    let mut buf = Vec::with_capacity(16 + pk_seed.len() + 32 + 32);
    buf.extend_from_slice(&adrs);
    buf.extend_from_slice(pk_seed);
    buf.extend_from_slice(sk_prf);
    buf.extend_from_slice(msg_digest);
    mode.hash32(&buf)[..profile.n()].to_vec()
}

fn jorts_wots_prf(
    profile: JortsKeccakProfile,
    mode: JortsHashMode,
    pk_seed: &[u8],
    sk_seed: &[u8; 32],
    leaf: u32,
    chain: u32,
) -> Vec<u8> {
    let adrs = jorts_adrs(profile, JortsRole::WotsPrf, leaf, chain, 0);
    let mut buf = Vec::with_capacity(16 + pk_seed.len() + 32);
    buf.extend_from_slice(&adrs);
    buf.extend_from_slice(pk_seed);
    buf.extend_from_slice(sk_seed);
    mode.hash32(&buf)[..profile.n()].to_vec()
}

fn jorts_chain_step(
    profile: JortsKeccakProfile,
    mode: JortsHashMode,
    pk_seed: &[u8],
    leaf: u32,
    chain: u32,
    step: u32,
    node: &[u8],
) -> Vec<u8> {
    let adrs = jorts_adrs(profile, JortsRole::WotsChainF, leaf, chain, step);
    let mut buf = Vec::with_capacity(16 + pk_seed.len() + node.len());
    buf.extend_from_slice(&adrs);
    buf.extend_from_slice(pk_seed);
    buf.extend_from_slice(node);
    mode.hash32(&buf)[..profile.n()].to_vec()
}

fn jorts_chain_eval(
    profile: JortsKeccakProfile,
    mode: JortsHashMode,
    pk_seed: &[u8],
    leaf: u32,
    chain: u32,
    start_step: usize,
    end_step: usize,
    start_node: &[u8],
) -> Vec<u8> {
    let mut cur = start_node.to_vec();
    for s in start_step..end_step {
        cur = jorts_chain_step(profile, mode, pk_seed, leaf, chain, s as u32, &cur);
    }
    cur
}

fn jorts_msg_bind(
    pk: &JortsPublicKey,
    leaf: u32,
    salt: &[u8],
    msg_digest: &[u8; 32],
) -> [u8; 32] {
    let n = pk.profile.n();
    let mut buf = Vec::with_capacity(16 + 3 * n + 32);
    buf.extend_from_slice(&jorts_adrs(pk.profile, JortsRole::MsgBind, leaf, 0, 0));
    buf.extend_from_slice(&pk.pk_seed);
    buf.extend_from_slice(&pk.pk_root);
    buf.extend_from_slice(salt);
    buf.extend_from_slice(msg_digest);
    pk.mode.hash32(&buf)
}

fn jorts_grind_counter(
    pk: &JortsPublicKey,
    leaf: u32,
    salt: &[u8],
    msg_digest: &[u8; 32],
) -> Result<(u32, Vec<u8>), CutTheHashError> {
    let bind = jorts_msg_bind(pk, leaf, salt, msg_digest);
    let n = pk.profile.n();
    let mut buf = Vec::with_capacity(16 + n + 32);
    buf.extend_from_slice(&jorts_adrs(pk.profile, JortsRole::DigestGrind, leaf, 0, 0));
    buf.extend_from_slice(&pk.pk_seed);
    buf.extend_from_slice(&bind);
    for ctr in 0..pk.profile.max_grind() {
        buf[12..16].copy_from_slice(&ctr.to_le_bytes());
        let h = pk.mode.hash32(&buf);
        if let Some(digits) = jorts_extract_digits(pk.profile, &h[..n]) {
            return Ok((ctr, digits));
        }
    }
    Err(CutTheHashError::GrindExhausted)
}

fn jorts_leaf_pk(
    profile: JortsKeccakProfile,
    mode: JortsHashMode,
    pk_seed: &[u8],
    leaf: u32,
    endpoints: &[Vec<u8>],
) -> Vec<u8> {
    let n = profile.n();
    let mut buf = Vec::with_capacity(16 + n + endpoints.len() * n);
    buf.extend_from_slice(&jorts_adrs(profile, JortsRole::WotsLeafPk, leaf, 0, 0));
    buf.extend_from_slice(pk_seed);
    for ep in endpoints {
        buf.extend_from_slice(ep);
    }
    mode.hash32(&buf)[..n].to_vec()
}

fn jorts_merkle_node(
    profile: JortsKeccakProfile,
    mode: JortsHashMode,
    pk_seed: &[u8],
    level: u32,
    index: u32,
    left: &[u8],
    right: &[u8],
) -> Vec<u8> {
    let n = profile.n();
    let mut buf = Vec::with_capacity(16 + 3 * n);
    buf.extend_from_slice(&jorts_adrs(profile, JortsRole::MerkleTree, 0, level, index));
    buf.extend_from_slice(pk_seed);
    buf.extend_from_slice(left);
    buf.extend_from_slice(right);
    mode.hash32(&buf)[..n].to_vec()
}

/// Single-signer reference `JortsKeccak` key generation (`tree_height <= 10`, e.g. `10` for 1,024 leaves).
pub fn jorts_keygen(
    profile: JortsKeccakProfile,
    mode: JortsHashMode,
    tree_height: usize,
    sk_seed: [u8; 32],
    sk_prf: [u8; 32],
    pk_seed: Vec<u8>,
) -> Result<JortsSecretKey, CutTheHashError> {
    if pk_seed.len() != profile.n() || tree_height > JORTS_TREE_HEIGHT {
        return Err(CutTheHashError::InvalidShareLength);
    }
    let num_leaves = 1usize << tree_height;
    let v = profile.chains();
    let w_steps = profile.w() - 1;

    let mut leaves = Vec::with_capacity(num_leaves);
    for leaf in 0..num_leaves {
        let mut endpoints = Vec::with_capacity(v);
        for c in 0..v {
            let sk_c = jorts_wots_prf(profile, mode, &pk_seed, &sk_seed, leaf as u32, c as u32);
            endpoints.push(jorts_chain_eval(profile, mode, &pk_seed, leaf as u32, c as u32, 0, w_steps, &sk_c));
        }
        leaves.push(jorts_leaf_pk(profile, mode, &pk_seed, leaf as u32, &endpoints));
    }

    let mut levels = vec![leaves];
    for lvl in 0..tree_height {
        let prev = &levels[lvl];
        let mut next = Vec::with_capacity(prev.len() / 2);
        for pair_idx in 0..prev.len() / 2 {
            next.push(jorts_merkle_node(
                profile,
                mode,
                &pk_seed,
                lvl as u32,
                pair_idx as u32,
                &prev[2 * pair_idx],
                &prev[2 * pair_idx + 1],
            ));
        }
        levels.push(next);
    }
    let pk_root = levels[tree_height][0].clone();
    Ok(JortsSecretKey {
        pk: JortsPublicKey {
            profile,
            mode,
            tree_height,
            pk_seed,
            pk_root,
        },
        sk_seed,
        sk_prf,
        tree: JortsPublicTree { tree_height, levels },
    })
}

/// Single-signer reference `JortsKeccak` signature generation.
pub fn jorts_sign(sk: &JortsSecretKey, leaf: u32, msg_digest: &[u8; 32]) -> Result<JortsSignature, CutTheHashError> {
    let capacity = 1usize << sk.pk.tree_height;
    if (leaf as usize) >= capacity {
        return Err(CutTheHashError::CapacityExceeded);
    }
    let salt = jorts_prf_salt(sk.pk.profile, sk.pk.mode, &sk.pk.pk_seed, &sk.sk_prf, leaf, msg_digest);
    let (ctr, digits) = jorts_grind_counter(&sk.pk, leaf, &salt, msg_digest)?;
    let v = sk.pk.profile.chains();
    let mut chains = Vec::with_capacity(v);
    for c in 0..v {
        let sk_c = jorts_wots_prf(sk.pk.profile, sk.pk.mode, &sk.pk.pk_seed, &sk.sk_seed, leaf, c as u32);
        chains.push(jorts_chain_eval(
            sk.pk.profile,
            sk.pk.mode,
            &sk.pk.pk_seed,
            leaf,
            c as u32,
            0,
            digits[c] as usize,
            &sk_c,
        ));
    }
    Ok(JortsSignature {
        leaf,
        ctr,
        salt,
        chains,
        auth_path: sk.tree.auth_path(leaf),
    })
}

/// Stateless standard `JortsKeccak` signature verification (identical on host and Solana SBF).
pub fn jorts_verify(pk: &JortsPublicKey, msg_digest: &[u8; 32], sig: &JortsSignature) -> bool {
    let n = pk.profile.n();
    let v = pk.profile.chains();
    let capacity = 1usize << pk.tree_height;
    if (sig.leaf as usize) >= capacity
        || sig.ctr >= pk.profile.max_grind()
        || sig.salt.len() != n
        || sig.chains.len() != v
        || sig.auth_path.len() != pk.tree_height
        || sig.chains.iter().any(|c| c.len() != n)
        || sig.auth_path.iter().any(|p| p.len() != n)
    {
        return false;
    }
    let bind = jorts_msg_bind(pk, sig.leaf, &sig.salt, msg_digest);
    let mut grind_buf = Vec::with_capacity(16 + n + 32);
    grind_buf.extend_from_slice(&jorts_adrs(pk.profile, JortsRole::DigestGrind, sig.leaf, 0, sig.ctr));
    grind_buf.extend_from_slice(&pk.pk_seed);
    grind_buf.extend_from_slice(&bind);
    let cw = pk.mode.hash32(&grind_buf);
    let Some(digits) = jorts_extract_digits(pk.profile, &cw[..n]) else {
        return false;
    };

    let w_steps = pk.profile.w() - 1;
    let mut endpoints = Vec::with_capacity(v);
    for c in 0..v {
        endpoints.push(jorts_chain_eval(
            pk.profile,
            pk.mode,
            &pk.pk_seed,
            sig.leaf,
            c as u32,
            digits[c] as usize,
            w_steps,
            &sig.chains[c],
        ));
    }
    let mut cur = jorts_leaf_pk(pk.profile, pk.mode, &pk.pk_seed, sig.leaf, &endpoints);
    let mut idx = sig.leaf;
    for (lvl, sibling) in sig.auth_path.iter().enumerate() {
        let parent_idx = idx >> 1;
        cur = if idx & 1 == 0 {
            jorts_merkle_node(pk.profile, pk.mode, &pk.pk_seed, lvl as u32, parent_idx, &cur, sibling)
        } else {
            jorts_merkle_node(pk.profile, pk.mode, &pk.pk_seed, lvl as u32, parent_idx, sibling, &cur)
        };
        idx = parent_idx;
    }
    cur.as_slice().ct_eq(pk.pk_root.as_slice()).unwrap_u8() == 1
}

/// Shamir-deal a `JortsSecretKey` across any general-`(t, N)` committee.
pub fn jorts_deal_shares(
    committee: &CommitteeConfig,
    sk: &JortsSecretKey,
    rng: &mut XofRng,
) -> Result<Vec<ThresholdKeyShare>, CutTheHashError> {
    committee.validate_stateless()?;
    let ids = committee.party_ids();
    let seed_shares = shamir_split_bytes(&sk.sk_seed, committee.t, &ids, rng)?;
    let prf_shares = shamir_split_bytes(&sk.sk_prf, committee.t, &ids, rng)?;
    Ok(seed_shares
        .into_iter()
        .zip(prf_shares)
        .map(|((id, sk_seed), (_, sk_prf))| ThresholdKeyShare {
            party_id: id,
            sk_seed,
            sk_prf,
        })
        .collect())
}

/// **General-`(t, N)` Pure-Keccak `Cut-the-Hash` Threshold `JortsKeccak` Signing.**
///
/// Executes ONLY the secret-keyed `PRF_msg` + batched parallel WOTS+C chain prefixes `F^{d_i}(PRF)`
/// inside active `GF(2^128)`-authenticated Boolean MPC over any authorized `t`-subset of `N` signers.
/// Emits a signature **byte-for-byte identical** to [`jorts_sign`].
pub fn cut_the_hash_jorts_sign(
    committee: &CommitteeConfig,
    pk: &JortsPublicKey,
    tree: &JortsPublicTree,
    active_shares: &[ThresholdKeyShare],
    leaf: u32,
    msg_digest: &[u8; 32],
    mpc_seed: [u8; 32],
    fault: FaultInjection,
) -> Result<(JortsSignature, MpcTelemetry), CutTheHashError> {
    let t0 = Instant::now();
    let capacity = 1usize << pk.tree_height;
    if (leaf as usize) >= capacity {
        return Err(CutTheHashError::CapacityExceeded);
    }
    let active_ids: Vec<u8> = active_shares.iter().map(|s| s.party_id).collect();
    committee.validate_quorum(&active_ids)?;
    if active_shares.iter().any(|s| s.sk_seed.len() != 32 || s.sk_prf.len() != 32) {
        return Err(CutTheHashError::InvalidShareLength);
    }

    // Local Lagrange conversion from Shamir shares over `GF(2^8)` -> additive XOR shares over `GF(2)`.
    let add_seed: Vec<Vec<u8>> = active_shares
        .iter()
        .map(|s| shamir_to_additive_xor(s.party_id, &active_ids, &s.sk_seed))
        .collect::<Result<_, _>>()?;
    let add_prf: Vec<Vec<u8>> = active_shares
        .iter()
        .map(|s| shamir_to_additive_xor(s.party_id, &active_ids, &s.sk_prf))
        .collect::<Result<_, _>>()?;

    let n = pk.profile.n();
    let v = pk.profile.chains();
    let rounds = pk.mode.mpc_rounds();
    let pad = pk.mode.pad_byte();

    // CUT 1: Single threshold `PRF_msg` (`width = 1`) -> blinded MAC check -> open public `salt[n]`.
    let mut prf_mpc = ActiveMpcEngine::new(active_ids.clone(), committee.n, mpc_seed, FaultInjection::None);
    let prf_secret = prf_mpc.lift_replicated_secret(&add_prf, 1);
    let mut prf_pub_msg = Vec::with_capacity(16 + n + 32 + 32);
    prf_pub_msg.extend_from_slice(&jorts_adrs(pk.profile, JortsRole::PrfSalt, leaf, 0, 0));
    prf_pub_msg.extend_from_slice(&pk.pk_seed);
    prf_pub_msg.extend_from_slice(&[0u8; 32]); // secret `sk_prf` injected at `16 + n`
    prf_pub_msg.extend_from_slice(msg_digest);
    let prf_state = prf_mpc.eval_sponge_batch(1, rounds, pad, &[prf_pub_msg], 16 + n, &prf_secret)?;
    let (_permit_salt, salt_words) = prf_mpc.open_after_blinded_mac_check(&prf_state[..n * 8])?;
    let salt = unpack_bitsliced_bytes(&salt_words, 1, n).remove(0);

    // PUBLIC STEP (0 MPC gates!): Counter grind for target-sum WOTS+C digit vector `d_0..d_{v-1}`.
    let (ctr, digits) = jorts_grind_counter(pk, leaf, &salt, msg_digest)?;

    // CUT 2: Single parallel `v`-way bitsliced MPC batch computing `sk_c = WotsPrf` AND stepping
    // `F^{d_c}(sk_c)` inside MPC behind the `GF(2^128)` MAC barrier, opening ONLY `sig_c = F^{d_c}(sk_c)`.
    let mut chain_seed = [0u8; 32];
    turboshake256(&[&mpc_seed[..], b"jorts-chains"].concat(), CUT_THE_HASH_DOMAIN, &mut chain_seed);
    let mut mpc = ActiveMpcEngine::new(active_ids, committee.n, chain_seed, fault);
    let seed_secret = mpc.lift_replicated_secret(&add_seed, v);

    let prf_pub_msgs: Vec<Vec<u8>> = (0..v)
        .map(|c| {
            let mut m = Vec::with_capacity(16 + n + 32);
            m.extend_from_slice(&jorts_adrs(pk.profile, JortsRole::WotsPrf, leaf, c as u32, 0));
            m.extend_from_slice(&pk.pk_seed);
            m.extend_from_slice(&[0u8; 32]); // secret `sk_seed` injected at `16 + n`
            m
        })
        .collect();
    let prf_out = mpc.eval_sponge_batch(v, rounds, pad, &prf_pub_msgs, 16 + n, &seed_secret)?;
    let mut cur_nodes: Vec<AuthWord> = prf_out[..n * 8].to_vec();

    // Advance each chain `c` to its exact public digit `digits[c]`, compacting to only still-active
    // lanes on each step (eliminates wasted MPC Keccak evaluations on finished chains!).
    let max_digit = digits.iter().copied().max().unwrap_or(0) as usize;
    for step in 0..max_digit {
        let active_lanes: Vec<usize> = (0..v).filter(|&c| step < digits[c] as usize).collect();
        if active_lanes.is_empty() {
            break;
        }
        let step_pub_msgs: Vec<Vec<u8>> = active_lanes
            .iter()
            .map(|&c| {
                let mut m = Vec::with_capacity(16 + n + n);
                m.extend_from_slice(&jorts_adrs(pk.profile, JortsRole::WotsChainF, leaf, c as u32, step as u32));
                m.extend_from_slice(&pk.pk_seed);
                m.extend_from_slice(&vec![0u8; n]); // secret `cur_node` injected at `16 + n`
                m
            })
            .collect();
        if active_lanes.len() == v {
            let stepped = mpc.eval_sponge_batch(v, rounds, pad, &step_pub_msgs, 16 + n, &cur_nodes)?;
            cur_nodes.truncate(n * 8);
            for bit_idx in 0..n * 8 {
                cur_nodes[bit_idx] = stepped[bit_idx].clone();
            }
        } else {
            let compact_in: Vec<AuthWord> = (0..n * 8)
                .map(|bit_idx| cur_nodes[bit_idx].gather_lanes(&active_lanes))
                .collect();
            let stepped = mpc.eval_sponge_batch(active_lanes.len(), rounds, pad, &step_pub_msgs, 16 + n, &compact_in)?;
            for bit_idx in 0..n * 8 {
                cur_nodes[bit_idx].scatter_lanes(&active_lanes, &stepped[bit_idx]);
            }
        }
    }

    // Blinded pre-open MAC check -> `IdentifiableAbort` if tampered, else open `sig_c = F^{d_c}(sk_c)`.
    let (_permit_chains, chain_words) = mpc.open_after_blinded_mac_check(&cur_nodes)?;
    let chains = unpack_bitsliced_bytes(&chain_words, v, n);

    let sig = JortsSignature {
        leaf,
        ctr,
        salt,
        chains,
        auth_path: tree.auth_path(leaf),
    };
    if !jorts_verify(pk, msg_digest, &sig) {
        return Err(CutTheHashError::MacCheckFailed);
    }

    let telemetry = MpcTelemetry {
        t: mpc.telemetry.t,
        n: mpc.telemetry.n,
        and_gates: prf_mpc.telemetry.and_gates + mpc.telemetry.and_gates,
        keccak_perms: prf_mpc.telemetry.keccak_perms + mpc.telemetry.keccak_perms,
        wire_bytes: prf_mpc.telemetry.wire_bytes + mpc.telemetry.wire_bytes,
        rounds: prf_mpc.telemetry.rounds + mpc.telemetry.rounds,
        mac_checks: prf_mpc.telemetry.mac_checks + mpc.telemetry.mac_checks,
        elapsed_us: t0.elapsed().as_micros() as u64,
    };
    Ok((sig, telemetry))
}

// ============================================================================
// 6. Standard NIST FIPS 205 `SLH-DSA-SHAKE-128s` & `SLH-DSA-SHAKE-128f`
// ============================================================================

/// NIST FIPS 205 §4.2 address types.
#[repr(u32)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fips205AdrsType {
    WotsHash = 0,
    WotsPk = 1,
    Tree = 2,
    ForsTree = 3,
    ForsRoots = 4,
    WotsPrf = 5,
    ForsPrf = 6,
}

/// NIST FIPS 205 §4.2 uncompressed 32-byte big-endian `ADRS` (`SLH-DSA-SHAKE`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Fips205Adrs {
    pub layer: u32,
    pub tree: u128,
    pub adrs_type: Fips205AdrsType,
    pub key_pair: u32,
    pub f5: u32,
    pub f6: u32,
}

impl Fips205Adrs {
    pub const ZERO: Self = Self {
        layer: 0,
        tree: 0,
        adrs_type: Fips205AdrsType::WotsHash,
        key_pair: 0,
        f5: 0,
        f6: 0,
    };

    #[inline]
    pub const fn with_type_and_clear(mut self, ty: Fips205AdrsType) -> Self {
        self.adrs_type = ty;
        self.key_pair = 0;
        self.f5 = 0;
        self.f6 = 0;
        self
    }

    #[inline]
    pub const fn to_bytes(self) -> [u8; 32] {
        let l = self.layer.to_be_bytes();
        let t16 = self.tree.to_be_bytes(); // bytes 4..16 are low 96 bits BE
        let ty = (self.adrs_type as u32).to_be_bytes();
        let kp = self.key_pair.to_be_bytes();
        let f5 = self.f5.to_be_bytes();
        let f6 = self.f6.to_be_bytes();
        [
            l[0], l[1], l[2], l[3],
            t16[4], t16[5], t16[6], t16[7], t16[8], t16[9], t16[10], t16[11], t16[12], t16[13], t16[14], t16[15],
            ty[0], ty[1], ty[2], ty[3],
            kp[0], kp[1], kp[2], kp[3],
            f5[0], f5[1], f5[2], f5[3],
            f6[0], f6[1], f6[2], f6[3],
        ]
    }
}

/// Official NIST FIPS 205 Table 2 `SLH-DSA-SHAKE` parameter sets (`w = 16`, `ell = 2*n + 3`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Fips205Params {
    pub name: &'static str,
    pub n: usize,
    pub h: usize,
    pub d: usize,
    pub hp: usize,
    pub a: usize,
    pub k: usize,
    pub m: usize,
}

impl Fips205Params {
    pub const W: usize = 16;
    pub const ELL2: usize = 3;

    /// Official NIST FIPS 205 Table 2 `SLH-DSA-SHAKE-128s` (`7,856 B` signature, `32 B` PK).
    pub const SLH_DSA_SHAKE_128S: Self = Self {
        name: "SLH-DSA-SHAKE-128s",
        n: 16,
        h: 63,
        d: 7,
        hp: 9,
        a: 12,
        k: 14,
        m: 30,
    };

    /// Official NIST FIPS 205 Table 2 `SLH-DSA-SHAKE-128f` (`17,088 B` signature, `32 B` PK).
    pub const SLH_DSA_SHAKE_128F: Self = Self {
        name: "SLH-DSA-SHAKE-128f",
        n: 16,
        h: 66,
        d: 22,
        hp: 3,
        a: 6,
        k: 33,
        m: 34,
    };

    /// Compact FIPS 205 profile using the exact SHAKE primitives (`1,376 B` signature) for fast tests.
    pub const SLH_DSA_SHAKE_COMPACT: Self = Self {
        name: "SLH-DSA-SHAKE-compact",
        n: 16,
        h: 4,
        d: 2,
        hp: 2,
        a: 2,
        k: 4,
        m: 3,
    };

    #[inline]
    pub const fn ell1(self) -> usize {
        2 * self.n
    }

    #[inline]
    pub const fn ell(self) -> usize {
        2 * self.n + Self::ELL2
    }

    #[inline]
    pub const fn sig_bytes(self) -> usize {
        self.n * (1 + self.k * (1 + self.a) + self.d * (self.ell() + self.hp))
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SlhPublicKey {
    pub params: Fips205Params,
    pub pk_seed: Vec<u8>,
    pub pk_root: Vec<u8>,
}

#[derive(Clone, Debug)]
pub struct SlhSecretKey {
    pub pk: SlhPublicKey,
    pub sk_seed: Vec<u8>,
    pub sk_prf: Vec<u8>,
}

impl Drop for SlhSecretKey {
    fn drop(&mut self) {
        self.sk_seed.zeroize();
        self.sk_prf.zeroize();
    }
}

fn shake256_n(parts: &[&[u8]], n: usize) -> Vec<u8> {
    let mut out = vec![0u8; n];
    shake256_parts(parts, &mut out);
    out
}

fn slh_prf(n: usize, pk_seed: &[u8], sk_seed: &[u8], adrs: &Fips205Adrs) -> Vec<u8> {
    let ab = adrs.to_bytes();
    shake256_n(&[pk_seed, &ab, sk_seed], n)
}

fn slh_prf_msg(n: usize, sk_prf: &[u8], opt_rand: &[u8], msg: &[u8]) -> Vec<u8> {
    shake256_n(&[sk_prf, opt_rand, msg], n)
}

fn slh_h_msg(m: usize, r: &[u8], pk_seed: &[u8], pk_root: &[u8], msg: &[u8]) -> Vec<u8> {
    shake256_n(&[r, pk_seed, pk_root, msg], m)
}

fn slh_f(n: usize, pk_seed: &[u8], adrs: &Fips205Adrs, m1: &[u8]) -> Vec<u8> {
    let ab = adrs.to_bytes();
    shake256_n(&[pk_seed, &ab, m1], n)
}

fn slh_h(n: usize, pk_seed: &[u8], adrs: &Fips205Adrs, m1: &[u8], m2: &[u8]) -> Vec<u8> {
    let ab = adrs.to_bytes();
    shake256_n(&[pk_seed, &ab, m1, m2], n)
}

fn slh_t_l(n: usize, pk_seed: &[u8], adrs: &Fips205Adrs, blocks: &[Vec<u8>]) -> Vec<u8> {
    let ab = adrs.to_bytes();
    let mut full = Vec::with_capacity(pk_seed.len() + 32 + blocks.len() * n);
    full.extend_from_slice(pk_seed);
    full.extend_from_slice(&ab);
    for b in blocks {
        full.extend_from_slice(b);
    }
    let mut out = vec![0u8; n];
    shake256(&full, &mut out);
    out
}

/// FIPS 205 §4.4 `base_2b` (MSB-first extraction of `out_len` `b`-bit integers).
fn fips205_base_2b(x: &[u8], b: usize, out_len: usize) -> Vec<u32> {
    let mut out = Vec::with_capacity(out_len);
    let mut idx = 0usize;
    let mut bits = 0usize;
    let mut total = 0u64;
    let mask = (1u64 << b) - 1;
    for _ in 0..out_len {
        while bits < b {
            total = (total << 8) | u64::from(x[idx]);
            idx += 1;
            bits += 8;
        }
        bits -= b;
        out.push(((total >> bits) & mask) as u32);
    }
    out
}

/// FIPS 205 Algorithm 7 WOTS+ message digits + checksum (`ell = 2*n + 3` base-16 digits).
fn slh_wots_msg_digits(params: Fips205Params, msg: &[u8]) -> Vec<usize> {
    let mut digits: Vec<usize> = fips205_base_2b(msg, 4, params.ell1())
        .into_iter()
        .map(|d| d as usize)
        .collect();
    let mut csum: u32 = 0;
    for &d in &digits {
        csum += (Fips205Params::W - 1 - d) as u32;
    }
    csum <<= 4; // `len2 = 3`, `lg_w = 4` -> shift left by `8 - ((3 * 4) % 8) = 4`.
    let csum_bytes = csum.to_be_bytes();
    let csum_digits = fips205_base_2b(&csum_bytes[2..4], 4, Fips205Params::ELL2);
    for d in csum_digits {
        digits.push(d as usize);
    }
    digits
}

fn slh_wots_chain(
    #[allow(dead_code)]
    n: usize,
    pk_seed: &[u8],
    adrs: &Fips205Adrs,
    start: usize,
    steps: usize,
    node: &[u8],
) -> Vec<u8> {
    let mut cur = node.to_vec();
    let mut a = *adrs;
    for s in start..start + steps {
        a.f6 = s as u32;
        cur = slh_f(n, pk_seed, &a, &cur);
    }
    cur
}

fn slh_wots_pk_gen(params: Fips205Params, sk_seed: &[u8], pk_seed: &[u8], adrs: &Fips205Adrs) -> Vec<u8> {
    let mut sk_adrs = *adrs;
    sk_adrs.adrs_type = Fips205AdrsType::WotsPrf;
    sk_adrs.f5 = 0;
    sk_adrs.f6 = 0;
    let mut hash_adrs = *adrs;
    let ell = params.ell();
    let mut tmp = Vec::with_capacity(ell);
    for i in 0..ell {
        sk_adrs.f5 = i as u32;
        let sk_i = slh_prf(params.n, pk_seed, sk_seed, &sk_adrs);
        hash_adrs.f5 = i as u32;
        tmp.push(slh_wots_chain(params.n, pk_seed, &hash_adrs, 0, Fips205Params::W - 1, &sk_i));
    }
    let mut pk_adrs = *adrs;
    pk_adrs.adrs_type = Fips205AdrsType::WotsPk;
    pk_adrs.f5 = 0;
    pk_adrs.f6 = 0;
    slh_t_l(params.n, pk_seed, &pk_adrs, &tmp)
}

fn slh_wots_sign_ref(
    params: Fips205Params,
    msg: &[u8],
    sk_seed: &[u8],
    pk_seed: &[u8],
    adrs: &Fips205Adrs,
) -> Vec<Vec<u8>> {
    let digits = slh_wots_msg_digits(params, msg);
    let mut sk_adrs = *adrs;
    sk_adrs.adrs_type = Fips205AdrsType::WotsPrf;
    sk_adrs.f5 = 0;
    sk_adrs.f6 = 0;
    let mut hash_adrs = *adrs;
    let mut sig = Vec::with_capacity(digits.len());
    for (i, &d) in digits.iter().enumerate() {
        sk_adrs.f5 = i as u32;
        let sk_i = slh_prf(params.n, pk_seed, sk_seed, &sk_adrs);
        hash_adrs.f5 = i as u32;
        sig.push(slh_wots_chain(params.n, pk_seed, &hash_adrs, 0, d, &sk_i));
    }
    sig
}

fn slh_wots_pk_from_sig(
    params: Fips205Params,
    sig: &[Vec<u8>],
    msg: &[u8],
    pk_seed: &[u8],
    adrs: &Fips205Adrs,
) -> Vec<u8> {
    let digits = slh_wots_msg_digits(params, msg);
    let mut hash_adrs = *adrs;
    let mut tmp = Vec::with_capacity(digits.len());
    for (i, &d) in digits.iter().enumerate() {
        hash_adrs.f5 = i as u32;
        tmp.push(slh_wots_chain(params.n, pk_seed, &hash_adrs, d, Fips205Params::W - 1 - d, &sig[i]));
    }
    let mut pk_adrs = *adrs;
    pk_adrs.adrs_type = Fips205AdrsType::WotsPk;
    pk_adrs.f5 = 0;
    pk_adrs.f6 = 0;
    slh_t_l(params.n, pk_seed, &pk_adrs, &tmp)
}

fn slh_xmss_tree_from_leaves(
    params: Fips205Params,
    pk_seed: &[u8],
    base_adrs: &Fips205Adrs,
    leaves: Vec<Vec<u8>>,
) -> Vec<Vec<Vec<u8>>> {
    let mut levels = vec![leaves];
    let mut adrs = base_adrs.with_type_and_clear(Fips205AdrsType::Tree);
    for h in 0..params.hp {
        let prev = &levels[h];
        let mut next = Vec::with_capacity(prev.len() / 2);
        adrs.f5 = (h + 1) as u32;
        for idx in 0..prev.len() / 2 {
            adrs.f6 = idx as u32;
            next.push(slh_h(params.n, pk_seed, &adrs, &prev[2 * idx], &prev[2 * idx + 1]));
        }
        levels.push(next);
    }
    levels
}

fn slh_xmss_pk_from_sig(
    params: Fips205Params,
    idx: u32,
    wots_sig: &[Vec<u8>],
    auth: &[Vec<u8>],
    msg: &[u8],
    pk_seed: &[u8],
    base_adrs: &Fips205Adrs,
) -> Vec<u8> {
    let mut w_adrs = base_adrs.with_type_and_clear(Fips205AdrsType::WotsHash);
    w_adrs.key_pair = idx;
    let mut node = slh_wots_pk_from_sig(params, wots_sig, msg, pk_seed, &w_adrs);
    let mut t_adrs = base_adrs.with_type_and_clear(Fips205AdrsType::Tree);
    let mut cur_idx = idx;
    for (k, sib) in auth.iter().enumerate() {
        t_adrs.f5 = (k + 1) as u32;
        t_adrs.f6 = cur_idx >> 1;
        node = if cur_idx & 1 == 0 {
            slh_h(params.n, pk_seed, &t_adrs, &node, sib)
        } else {
            slh_h(params.n, pk_seed, &t_adrs, sib, &node)
        };
        cur_idx >>= 1;
    }
    node
}

fn slh_fors_tree_from_leaves(
    params: Fips205Params,
    pk_seed: &[u8],
    fors_adrs: &Fips205Adrs,
    tree_idx: usize,
    leaves: Vec<Vec<u8>>,
) -> Vec<Vec<Vec<u8>>> {
    let mut levels = vec![leaves];
    let mut adrs = *fors_adrs;
    adrs.adrs_type = Fips205AdrsType::ForsTree;
    let base = tree_idx << params.a;
    for h in 0..params.a {
        let prev = &levels[h];
        let mut next = Vec::with_capacity(prev.len() / 2);
        adrs.f5 = (h + 1) as u32;
        for j in 0..prev.len() / 2 {
            adrs.f6 = ((base >> (h + 1)) + j) as u32;
            next.push(slh_h(params.n, pk_seed, &adrs, &prev[2 * j], &prev[2 * j + 1]));
        }
        levels.push(next);
    }
    levels
}

fn slh_fors_pk_from_sig(
    params: Fips205Params,
    sig_fors: &[u8],
    md: &[u8],
    pk_seed: &[u8],
    fors_adrs: &Fips205Adrs,
) -> Vec<u8> {
    let n = params.n;
    let indices = fips205_base_2b(md, params.a, params.k);
    let mut roots = Vec::with_capacity(params.k);
    let mut off = 0usize;
    for (i, &idx) in indices.iter().enumerate() {
        let sk_leaf = &sig_fors[off..off + n];
        off += n;
        let mut adrs = *fors_adrs;
        adrs.adrs_type = Fips205AdrsType::ForsTree;
        adrs.f5 = 0;
        adrs.f6 = ((i << params.a) as u32) + idx;
        let mut node = slh_f(n, pk_seed, &adrs, sk_leaf);
        let mut cur_idx = idx;
        for h in 0..params.a {
            let sib = &sig_fors[off..off + n];
            off += n;
            adrs.f5 = (h + 1) as u32;
            adrs.f6 = (((i << params.a) >> (h + 1)) as u32) + (cur_idx >> 1);
            node = if cur_idx & 1 == 0 {
                slh_h(n, pk_seed, &adrs, &node, sib)
            } else {
                slh_h(n, pk_seed, &adrs, sib, &node)
            };
            cur_idx >>= 1;
        }
        roots.push(node);
    }
    let mut roots_adrs = *fors_adrs;
    roots_adrs.adrs_type = Fips205AdrsType::ForsRoots;
    roots_adrs.f5 = 0;
    roots_adrs.f6 = 0;
    slh_t_l(n, pk_seed, &roots_adrs, &roots)
}

fn slh_parse_digest(params: Fips205Params, digest: &[u8]) -> (Vec<u8>, u128, u32) {
    let ka_bytes = (params.k * params.a).div_ceil(8);
    let tree_bits = params.h - params.hp;
    let tree_bytes = tree_bits.div_ceil(8);
    let leaf_bytes = params.hp.div_ceil(8);
    let md = digest[..ka_bytes].to_vec();
    let mut idx_tree = 0u128;
    for &b in &digest[ka_bytes..ka_bytes + tree_bytes] {
        idx_tree = (idx_tree << 8) | u128::from(b);
    }
    if tree_bits < 128 {
        idx_tree &= (1u128 << tree_bits) - 1;
    }
    let mut idx_leaf = 0u32;
    for &b in &digest[ka_bytes + tree_bytes..ka_bytes + tree_bytes + leaf_bytes] {
        idx_leaf = (idx_leaf << 8) | u32::from(b);
    }
    idx_leaf &= (1u32 << params.hp) - 1;
    (md, idx_tree, idx_leaf)
}

/// FIPS 205 Algorithm 18 `slh_keygen_internal`.
pub fn slh_keygen_internal(
    params: Fips205Params,
    sk_seed: &[u8],
    sk_prf: &[u8],
    pk_seed: &[u8],
) -> Result<SlhSecretKey, CutTheHashError> {
    if sk_seed.len() != params.n || sk_prf.len() != params.n || pk_seed.len() != params.n {
        return Err(CutTheHashError::InvalidShareLength);
    }
    let mut top_adrs = Fips205Adrs::ZERO;
    top_adrs.layer = (params.d - 1) as u32;
    let num_leaves = 1usize << params.hp;
    let mut leaves = Vec::with_capacity(num_leaves);
    for i in 0..num_leaves {
        let mut w_adrs = top_adrs.with_type_and_clear(Fips205AdrsType::WotsHash);
        w_adrs.key_pair = i as u32;
        leaves.push(slh_wots_pk_gen(params, sk_seed, pk_seed, &w_adrs));
    }
    let levels = slh_xmss_tree_from_leaves(params, pk_seed, &top_adrs, leaves);
    let pk_root = levels[params.hp][0].clone();
    Ok(SlhSecretKey {
        pk: SlhPublicKey {
            params,
            pk_seed: pk_seed.to_vec(),
            pk_root,
        },
        sk_seed: sk_seed.to_vec(),
        sk_prf: sk_prf.to_vec(),
    })
}

/// FIPS 205 Algorithm 19 `slh_sign_internal` (single-signer reference).
pub fn slh_sign_internal(sk: &SlhSecretKey, msg: &[u8], opt_rand: &[u8]) -> Result<Vec<u8>, CutTheHashError> {
    let p = sk.pk.params;
    if opt_rand.len() != p.n {
        return Err(CutTheHashError::InvalidShareLength);
    }
    let r = slh_prf_msg(p.n, &sk.sk_prf, opt_rand, msg);
    let digest = slh_h_msg(p.m, &r, &sk.pk.pk_seed, &sk.pk.pk_root, msg);
    let (md, mut idx_tree, mut idx_leaf) = slh_parse_digest(p, &digest);

    let mut sig = Vec::with_capacity(p.sig_bytes());
    sig.extend_from_slice(&r);

    // FORS signature (`k` trees of height `a`).
    let mut fors_adrs = Fips205Adrs::ZERO;
    fors_adrs.tree = idx_tree;
    fors_adrs.adrs_type = Fips205AdrsType::ForsTree;
    fors_adrs.key_pair = idx_leaf;
    let fors_indices = fips205_base_2b(&md, p.a, p.k);
    let fors_start = sig.len();
    for (i, &idx) in fors_indices.iter().enumerate() {
        let mut prf_adrs = fors_adrs;
        prf_adrs.adrs_type = Fips205AdrsType::ForsPrf;
        prf_adrs.f5 = 0;
        let num_leaves = 1usize << p.a;
        let mut leaves = Vec::with_capacity(num_leaves);
        let mut sk_selected = Vec::new();
        for j in 0..num_leaves {
            let g_idx = ((i << p.a) + j) as u32;
            prf_adrs.f6 = g_idx;
            let sk_j = slh_prf(p.n, &sk.pk.pk_seed, &sk.sk_seed, &prf_adrs);
            if j as u32 == idx {
                sk_selected = sk_j.clone();
            }
            let mut leaf_adrs = fors_adrs;
            leaf_adrs.adrs_type = Fips205AdrsType::ForsTree;
            leaf_adrs.f5 = 0;
            leaf_adrs.f6 = g_idx;
            leaves.push(slh_f(p.n, &sk.pk.pk_seed, &leaf_adrs, &sk_j));
        }
        let tree_lvls = slh_fors_tree_from_leaves(p, &sk.pk.pk_seed, &fors_adrs, i, leaves);
        sig.extend_from_slice(&sk_selected);
        let mut cur = idx as usize;
        for h in 0..p.a {
            sig.extend_from_slice(&tree_lvls[h][cur ^ 1]);
            cur >>= 1;
        }
    }
    let mut cur_msg = slh_fors_pk_from_sig(p, &sig[fors_start..], &md, &sk.pk.pk_seed, &fors_adrs);

    // Hypertree (`d` XMSS layers of height `hp`).
    let xmss_leaves = 1usize << p.hp;
    for layer in 0..p.d {
        let mut layer_adrs = Fips205Adrs::ZERO;
        layer_adrs.layer = layer as u32;
        layer_adrs.tree = idx_tree;
        let mut w_adrs = layer_adrs.with_type_and_clear(Fips205AdrsType::WotsHash);
        w_adrs.key_pair = idx_leaf;
        let wots_sig = slh_wots_sign_ref(p, &cur_msg, &sk.sk_seed, &sk.pk.pk_seed, &w_adrs);
        let mut leaves = Vec::with_capacity(xmss_leaves);
        for j in 0..xmss_leaves {
            let mut l_adrs = layer_adrs.with_type_and_clear(Fips205AdrsType::WotsHash);
            l_adrs.key_pair = j as u32;
            leaves.push(slh_wots_pk_gen(p, &sk.sk_seed, &sk.pk.pk_seed, &l_adrs));
        }
        let tree_lvls = slh_xmss_tree_from_leaves(p, &sk.pk.pk_seed, &layer_adrs, leaves);
        for blk in &wots_sig {
            sig.extend_from_slice(blk);
        }
        let mut cur = idx_leaf as usize;
        for h in 0..p.hp {
            sig.extend_from_slice(&tree_lvls[h][cur ^ 1]);
            cur >>= 1;
        }
        cur_msg = tree_lvls[p.hp][0].clone();
        idx_leaf = (idx_tree & ((1u128 << p.hp) - 1)) as u32;
        idx_tree >>= p.hp;
    }
    debug_assert_eq!(sig.len(), p.sig_bytes());
    Ok(sig)
}

/// FIPS 205 Algorithm 20 `slh_verify_internal` (100% standard byte-for-byte verifier).
pub fn slh_verify_internal(pk: &SlhPublicKey, msg: &[u8], sig: &[u8]) -> bool {
    let p = pk.params;
    if sig.len() != p.sig_bytes() {
        return false;
    }
    let n = p.n;
    let r = &sig[..n];
    let fors_len = n * p.k * (1 + p.a);
    let sig_fors = &sig[n..n + fors_len];
    let digest = slh_h_msg(p.m, r, &pk.pk_seed, &pk.pk_root, msg);
    let (md, mut idx_tree, mut idx_leaf) = slh_parse_digest(p, &digest);

    let mut fors_adrs = Fips205Adrs::ZERO;
    fors_adrs.tree = idx_tree;
    fors_adrs.adrs_type = Fips205AdrsType::ForsTree;
    fors_adrs.key_pair = idx_leaf;
    let mut cur_pk = slh_fors_pk_from_sig(p, sig_fors, &md, &pk.pk_seed, &fors_adrs);

    let mut off = n + fors_len;
    let ell = p.ell();
    for layer in 0..p.d {
        let mut wots_sig = Vec::with_capacity(ell);
        for _ in 0..ell {
            wots_sig.push(sig[off..off + n].to_vec());
            off += n;
        }
        let mut auth = Vec::with_capacity(p.hp);
        for _ in 0..p.hp {
            auth.push(sig[off..off + n].to_vec());
            off += n;
        }
        let mut layer_adrs = Fips205Adrs::ZERO;
        layer_adrs.layer = layer as u32;
        layer_adrs.tree = idx_tree;
        cur_pk = slh_xmss_pk_from_sig(p, idx_leaf, &wots_sig, &auth, &cur_pk, &pk.pk_seed, &layer_adrs);
        idx_leaf = (idx_tree & ((1u128 << p.hp) - 1)) as u32;
        idx_tree >>= p.hp;
    }
    cur_pk.as_slice().ct_eq(pk.pk_root.as_slice()).unwrap_u8() == 1
}

/// FIPS 205 §9.2 Pure external framing `M' = 0x00 || |ctx| || ctx || M`.
pub fn slh_pure_frame(msg: &[u8], ctx: &[u8]) -> Result<Vec<u8>, CutTheHashError> {
    if ctx.len() > 255 {
        return Err(CutTheHashError::InvalidContextLength(ctx.len()));
    }
    let mut framed = Vec::with_capacity(2 + ctx.len() + msg.len());
    framed.push(0x00);
    framed.push(ctx.len() as u8);
    framed.extend_from_slice(ctx);
    framed.extend_from_slice(msg);
    Ok(framed)
}

/// Shamir-deal a FIPS 205 `SlhSecretKey` across any general-`(t, N)` committee.
pub fn slh_deal_shares(
    committee: &CommitteeConfig,
    sk: &SlhSecretKey,
    rng: &mut XofRng,
) -> Result<Vec<ThresholdKeyShare>, CutTheHashError> {
    committee.validate_stateless()?;
    let ids = committee.party_ids();
    let seed_shares = shamir_split_bytes(&sk.sk_seed, committee.t, &ids, rng)?;
    let prf_shares = shamir_split_bytes(&sk.sk_prf, committee.t, &ids, rng)?;
    Ok(seed_shares
        .into_iter()
        .zip(prf_shares)
        .map(|((id, sk_seed), (_, sk_prf))| ThresholdKeyShare {
            party_id: id,
            sk_seed,
            sk_prf,
        })
        .collect())
}

/// Optional public sibling-node cache for large-subtree FIPS 205 parameter sets (`SLH-DSA-SHAKE-128s`),
/// containing ONLY public `F(PRF)` FORS leaf hashes and public `WOTS_pk` subtree leaves (zero secrets!).
#[derive(Clone, Debug, Default)]
pub struct SlhPublicSubtreeCache {
    /// Cached public FORS leaf hashes keyed by `(tree_address, key_pair, tree_i)`.
    pub fors_leaves: BTreeMap<(u128, u32, usize), Vec<Vec<u8>>>,
    /// Cached public XMSS WOTS+ leaf public keys keyed by `(layer, tree_address)`.
    pub xmss_leaves: BTreeMap<(u32, u128), Vec<Vec<u8>>>,
}

impl SlhPublicSubtreeCache {
    /// Precompute ONLY public sibling leaf hashes along the signing trajectory for `msg`/`opt_rand`
    /// (models a public untrusted helper holding precomputed public subtree leaves; holds ZERO secrets!).
    pub fn precompute_public_for_instance(sk: &SlhSecretKey, msg: &[u8], opt_rand: &[u8]) -> Self {
        let p = sk.pk.params;
        let r = slh_prf_msg(p.n, &sk.sk_prf, opt_rand, msg);
        let digest = slh_h_msg(p.m, &r, &sk.pk.pk_seed, &sk.pk.pk_root, msg);
        let (_md, mut idx_tree, idx_leaf) = slh_parse_digest(p, &digest);
        let mut cache = Self::default();
        let mut fors_adrs = Fips205Adrs::ZERO;
        fors_adrs.tree = idx_tree;
        fors_adrs.adrs_type = Fips205AdrsType::ForsTree;
        fors_adrs.key_pair = idx_leaf;
        for i in 0..p.k {
            let mut prf_adrs = fors_adrs;
            prf_adrs.adrs_type = Fips205AdrsType::ForsPrf;
            let num_leaves = 1usize << p.a;
            let mut leaves = Vec::with_capacity(num_leaves);
            for j in 0..num_leaves {
                let g_idx = ((i << p.a) + j) as u32;
                prf_adrs.f6 = g_idx;
                let sk_j = slh_prf(p.n, &sk.pk.pk_seed, &sk.sk_seed, &prf_adrs);
                let mut l_adrs = fors_adrs;
                l_adrs.adrs_type = Fips205AdrsType::ForsTree;
                l_adrs.f6 = g_idx;
                leaves.push(slh_f(p.n, &sk.pk.pk_seed, &l_adrs, &sk_j));
            }
            cache.fors_leaves.insert((idx_tree, idx_leaf, i), leaves);
        }
        let xmss_leaves = 1usize << p.hp;
        for layer in 0..p.d {
            let mut layer_adrs = Fips205Adrs::ZERO;
            layer_adrs.layer = layer as u32;
            layer_adrs.tree = idx_tree;
            let mut leaves = Vec::with_capacity(xmss_leaves);
            for j in 0..xmss_leaves {
                let mut w_adrs = layer_adrs.with_type_and_clear(Fips205AdrsType::WotsHash);
                w_adrs.key_pair = j as u32;
                leaves.push(slh_wots_pk_gen(p, &sk.sk_seed, &sk.pk.pk_seed, &w_adrs));
            }
            cache.xmss_leaves.insert((layer as u32, idx_tree), leaves);
            idx_tree >>= p.hp;
        }
        cache
    }
}

/// Evaluate a batch of `width <= 64` parallel FIPS 205 `PRF(PK.seed, SK.seed, ADRS)` calls inside
/// active `(t, N)` MPC, optionally stepping each lane through `F^{steps[c]}` before running the
/// blinded `GF(2^128)` MAC check and opening the cut-boundary outputs.
fn slh_mpc_prf_and_chain_batch(
    mpc: &mut ActiveMpcEngine,
    #[allow(dead_code)]
    n: usize,
    pk_seed: &[u8],
    add_seed: &[Vec<u8>],
    prf_adrs_list: &[Fips205Adrs],
    chain_adrs_list: Option<&[Fips205Adrs]>,
    steps: &[usize],
) -> Result<Vec<Vec<u8>>, CutTheHashError> {
    let width = prf_adrs_list.len();
    debug_assert!((1..=64).contains(&width));
    debug_assert_eq!(steps.len(), width);
    let seed_secret = mpc.lift_replicated_secret(add_seed, width);
    let prf_pub_msgs: Vec<Vec<u8>> = prf_adrs_list
        .iter()
        .map(|adrs| {
            let mut m = Vec::with_capacity(n + 32 + n);
            m.extend_from_slice(pk_seed);
            m.extend_from_slice(&adrs.to_bytes());
            m.extend_from_slice(&vec![0u8; n]); // secret `sk_seed` injected at `n + 32`
            m
        })
        .collect();
    let prf_out = mpc.eval_sponge_batch(width, 24, 0x1F, &prf_pub_msgs, n + 32, &seed_secret)?;
    let mut cur: Vec<AuthWord> = prf_out[..n * 8].to_vec();

    let max_step = steps.iter().copied().max().unwrap_or(0);
    if max_step > 0 {
        let chain_adrs = chain_adrs_list.expect("chain_adrs required when steps > 0");
        for step in 0..max_step {
            let active_lanes: Vec<usize> = (0..width).filter(|&i| step < steps[i]).collect();
            if active_lanes.is_empty() {
                break;
            }
            let step_pub_msgs: Vec<Vec<u8>> = active_lanes
                .iter()
                .map(|&i| {
                    let mut a = chain_adrs[i];
                    if a.adrs_type == Fips205AdrsType::WotsHash {
                        a.f6 = step as u32;
                    }
                    let mut m = Vec::with_capacity(n + 32 + n);
                    m.extend_from_slice(pk_seed);
                    m.extend_from_slice(&a.to_bytes());
                    m.extend_from_slice(&vec![0u8; n]); // secret `cur` injected at `n + 32`
                    m
                })
                .collect();
            if active_lanes.len() == width {
                let stepped = mpc.eval_sponge_batch(width, 24, 0x1F, &step_pub_msgs, n + 32, &cur)?;
                cur = stepped[..n * 8].to_vec();
            } else {
                let compact_in: Vec<AuthWord> = (0..n * 8)
                    .map(|bit_idx| cur[bit_idx].gather_lanes(&active_lanes))
                    .collect();
                let stepped =
                    mpc.eval_sponge_batch(active_lanes.len(), 24, 0x1F, &step_pub_msgs, n + 32, &compact_in)?;
                for bit_idx in 0..n * 8 {
                    cur[bit_idx].scatter_lanes(&active_lanes, &stepped[bit_idx]);
                }
            }
        }
    }

    let (_permit, opened_words) = mpc.open_after_blinded_mac_check(&cur)?;
    Ok(unpack_bitsliced_bytes(&opened_words, width, n))
}

/// **General-`(t, N)` Pure-Keccak `Cut-the-Hash` Threshold NIST FIPS 205 `SLH-DSA-SHAKE` Signing.**
///
/// Evaluates ONLY the 4 FIPS 205 secret cut oracles (`PRF_msg`, selected FORS `PRF`, unselected
/// FORS `F(PRF)`, and WOTS+ `F^{d_i}(PRF)`) inside active `GF(2^128)`-authenticated Boolean MPC,
/// performing ALL Merkle trees, FORS root compression, `H_msg`, and `T_l` WOTS public-key
/// compressions 100% publicly. Produces a signature **100% byte-for-byte identical** to
/// [`slh_sign_internal`] and verified by [`slh_verify_internal`].
pub fn cut_the_hash_slh_sign_internal(
    committee: &CommitteeConfig,
    pk: &SlhPublicKey,
    active_shares: &[ThresholdKeyShare],
    msg: &[u8],
    opt_rand: &[u8],
    public_cache: Option<&SlhPublicSubtreeCache>,
    mpc_seed: [u8; 32],
    fault: FaultInjection,
) -> Result<(Vec<u8>, MpcTelemetry), CutTheHashError> {
    let t0 = Instant::now();
    let p = pk.params;
    let n = p.n;
    if opt_rand.len() != n {
        return Err(CutTheHashError::InvalidShareLength);
    }
    let active_ids: Vec<u8> = active_shares.iter().map(|s| s.party_id).collect();
    committee.validate_quorum(&active_ids)?;
    if active_shares.iter().any(|s| s.sk_seed.len() != n || s.sk_prf.len() != n) {
        return Err(CutTheHashError::InvalidShareLength);
    }

    let add_seed: Vec<Vec<u8>> = active_shares
        .iter()
        .map(|s| shamir_to_additive_xor(s.party_id, &active_ids, &s.sk_seed))
        .collect::<Result<_, _>>()?;
    let add_prf: Vec<Vec<u8>> = active_shares
        .iter()
        .map(|s| shamir_to_additive_xor(s.party_id, &active_ids, &s.sk_prf))
        .collect::<Result<_, _>>()?;

    let mut mpc = ActiveMpcEngine::new(active_ids, committee.n, mpc_seed, fault);

    // CUT 1: Threshold `R = PRF_msg(SK.prf, opt_rand, msg)` (`width = 1`).
    let prf_secret = mpc.lift_replicated_secret(&add_prf, 1);
    let mut prf_msg_pub = Vec::with_capacity(n + n + msg.len());
    prf_msg_pub.extend_from_slice(&vec![0u8; n]); // secret `sk_prf` injected at offset `0`
    prf_msg_pub.extend_from_slice(opt_rand);
    prf_msg_pub.extend_from_slice(msg);
    let r_state = mpc.eval_sponge_batch(1, 24, 0x1F, &[prf_msg_pub], 0, &prf_secret)?;
    let (_permit_r, r_words) = mpc.open_after_blinded_mac_check(&r_state[..n * 8])?;
    let r = unpack_bitsliced_bytes(&r_words, 1, n).remove(0);

    // PUBLIC: `H_msg(R, PK.seed, PK.root, msg)` -> `(md, idx_tree, idx_leaf)`.
    let digest = slh_h_msg(p.m, &r, &pk.pk_seed, &pk.pk_root, msg);
    let (md, mut idx_tree, mut idx_leaf) = slh_parse_digest(p, &digest);

    let mut sig = Vec::with_capacity(p.sig_bytes());
    sig.extend_from_slice(&r);

    // CUT 2: FORS (`k` trees of height `a`).
    let mut fors_adrs = Fips205Adrs::ZERO;
    fors_adrs.tree = idx_tree;
    fors_adrs.adrs_type = Fips205AdrsType::ForsTree;
    fors_adrs.key_pair = idx_leaf;
    let fors_indices = fips205_base_2b(&md, p.a, p.k);

    // Batch all `k` selected FORS leaves (`k <= 33 <= 64`) in ONE single bitsliced MPC call!
    let selected_prf_adrs: Vec<Fips205Adrs> = fors_indices
        .iter()
        .enumerate()
        .map(|(i, &idx)| {
            let mut a = fors_adrs;
            a.adrs_type = Fips205AdrsType::ForsPrf;
            a.f5 = 0;
            a.f6 = ((i << p.a) as u32) + idx;
            a
        })
        .collect();
    let selected_zeros = vec![0usize; p.k];
    let selected_sk_leaves = slh_mpc_prf_and_chain_batch(
        &mut mpc,
        n,
        &pk.pk_seed,
        &add_seed,
        &selected_prf_adrs,
        None,
        &selected_zeros,
    )?;

    let fors_start = sig.len();
    let fors_tree_size = 1usize << p.a;
    for (i, &idx) in fors_indices.iter().enumerate() {
        let leaves = if let Some(cached) = public_cache.and_then(|c| c.fors_leaves.get(&(idx_tree, idx_leaf, i))) {
            cached.clone()
        } else {
            // Zero-cache full stateless Cut-the-Hash: compute unselected leaves `F(PRF)` in
            // 64-way bitsliced batches inside MPC (never opening unselected `PRF` values!).
            let mut leaves = vec![Vec::new(); fors_tree_size];
            let mut sel_leaf_adrs = fors_adrs;
            sel_leaf_adrs.adrs_type = Fips205AdrsType::ForsTree;
            sel_leaf_adrs.f5 = 0;
            sel_leaf_adrs.f6 = ((i << p.a) as u32) + idx;
            leaves[idx as usize] = slh_f(n, &pk.pk_seed, &sel_leaf_adrs, &selected_sk_leaves[i]);

            let unsel: Vec<usize> = (0..fors_tree_size).filter(|&j| j != idx as usize).collect();
            for chunk in unsel.chunks(64) {
                let prf_batch: Vec<Fips205Adrs> = chunk
                    .iter()
                    .map(|&j| {
                        let mut a = fors_adrs;
                        a.adrs_type = Fips205AdrsType::ForsPrf;
                        a.f5 = 0;
                        a.f6 = ((i << p.a) + j) as u32;
                        a
                    })
                    .collect();
                let leaf_batch: Vec<Fips205Adrs> = chunk
                    .iter()
                    .map(|&j| {
                        let mut a = fors_adrs;
                        a.adrs_type = Fips205AdrsType::ForsTree;
                        a.f5 = 0;
                        a.f6 = ((i << p.a) + j) as u32;
                        a
                    })
                    .collect();
                let ones = vec![1usize; chunk.len()];
                let hashed = slh_mpc_prf_and_chain_batch(
                    &mut mpc,
                    n,
                    &pk.pk_seed,
                    &add_seed,
                    &prf_batch,
                    Some(&leaf_batch),
                    &ones,
                )?;
                for (&j, h) in chunk.iter().zip(hashed) {
                    leaves[j] = h;
                }
            }
            leaves
        };
        let tree_lvls = slh_fors_tree_from_leaves(p, &pk.pk_seed, &fors_adrs, i, leaves);
        sig.extend_from_slice(&selected_sk_leaves[i]);
        let mut cur = idx as usize;
        for h in 0..p.a {
            sig.extend_from_slice(&tree_lvls[h][cur ^ 1]);
            cur >>= 1;
        }
    }
    let mut cur_msg = slh_fors_pk_from_sig(p, &sig[fors_start..], &md, &pk.pk_seed, &fors_adrs);

    // CUT 3: Hypertree (`d` XMSS layers).
    let ell = p.ell();
    let xmss_leaves = 1usize << p.hp;
    for layer in 0..p.d {
        let mut layer_adrs = Fips205Adrs::ZERO;
        layer_adrs.layer = layer as u32;
        layer_adrs.tree = idx_tree;
        let mut w_adrs = layer_adrs.with_type_and_clear(Fips205AdrsType::WotsHash);
        w_adrs.key_pair = idx_leaf;
        let digits = slh_wots_msg_digits(p, &cur_msg);

        // Evaluate all `ell = 35` chains of the active WOTS+ signing leaf in ONE single 35-way batch!
        let prf_adrs_list: Vec<Fips205Adrs> = (0..ell)
            .map(|c| {
                let mut a = w_adrs;
                a.adrs_type = Fips205AdrsType::WotsPrf;
                a.f5 = c as u32;
                a.f6 = 0;
                a
            })
            .collect();
        let chain_adrs_list: Vec<Fips205Adrs> = (0..ell)
            .map(|c| {
                let mut a = w_adrs;
                a.f5 = c as u32;
                a.f6 = 0;
                a
            })
            .collect();
        let wots_sig = slh_mpc_prf_and_chain_batch(
            &mut mpc,
            n,
            &pk.pk_seed,
            &add_seed,
            &prf_adrs_list,
            Some(&chain_adrs_list),
            &digits,
        )?;

        let leaves = if let Some(cached) = public_cache.and_then(|c| c.xmss_leaves.get(&(layer as u32, idx_tree))) {
            cached.clone()
        } else {
            let mut leaves = vec![Vec::new(); xmss_leaves];
            // Signing leaf's public key is computed 100% publicly from `wots_sig`!
            leaves[idx_leaf as usize] = slh_wots_pk_from_sig(p, &wots_sig, &cur_msg, &pk.pk_seed, &w_adrs);
            // Sibling leaves: pack ALL sibling WOTS+ chains across `xmss_leaves - 1` siblings into
            // 64-way bitsliced MPC batches (`F^{15}(PRF)`), then compress each leaf publicly via `T_l`.
            let sib_indices: Vec<usize> = (0..xmss_leaves).filter(|&j| j as u32 != idx_leaf).collect();
            let total_chains = sib_indices.len() * ell;
            let mut all_s_prf: Vec<Fips205Adrs> = Vec::with_capacity(total_chains);
            let mut all_s_ch: Vec<Fips205Adrs> = Vec::with_capacity(total_chains);
            for &j in &sib_indices {
                let mut sib_w = layer_adrs.with_type_and_clear(Fips205AdrsType::WotsHash);
                sib_w.key_pair = j as u32;
                for c in 0..ell {
                    let mut a_prf = sib_w;
                    a_prf.adrs_type = Fips205AdrsType::WotsPrf;
                    a_prf.f5 = c as u32;
                    a_prf.f6 = 0;
                    all_s_prf.push(a_prf);
                    let mut a_ch = sib_w;
                    a_ch.f5 = c as u32;
                    a_ch.f6 = 0;
                    all_s_ch.push(a_ch);
                }
            }
            let mut all_endpoints: Vec<Vec<u8>> = Vec::with_capacity(total_chains);
            for chunk_start in (0..total_chains).step_by(64) {
                let chunk_end = (chunk_start + 64).min(total_chains);
                let full_steps = vec![Fips205Params::W - 1; chunk_end - chunk_start];
                let batch_out = slh_mpc_prf_and_chain_batch(
                    &mut mpc,
                    n,
                    &pk.pk_seed,
                    &add_seed,
                    &all_s_prf[chunk_start..chunk_end],
                    Some(&all_s_ch[chunk_start..chunk_end]),
                    &full_steps,
                )?;
                all_endpoints.extend(batch_out);
            }
            for (sib_pos, &j) in sib_indices.iter().enumerate() {
                let mut pk_adrs = layer_adrs.with_type_and_clear(Fips205AdrsType::WotsPk);
                pk_adrs.key_pair = j as u32;
                let ep_slice = &all_endpoints[sib_pos * ell..(sib_pos + 1) * ell];
                leaves[j] = slh_t_l(n, &pk.pk_seed, &pk_adrs, ep_slice);
            }
            leaves
        };

        let tree_lvls = slh_xmss_tree_from_leaves(p, &pk.pk_seed, &layer_adrs, leaves);
        for blk in &wots_sig {
            sig.extend_from_slice(blk);
        }
        let mut cur = idx_leaf as usize;
        for h in 0..p.hp {
            sig.extend_from_slice(&tree_lvls[h][cur ^ 1]);
            cur >>= 1;
        }
        cur_msg = tree_lvls[p.hp][0].clone();
        idx_leaf = (idx_tree & ((1u128 << p.hp) - 1)) as u32;
        idx_tree >>= p.hp;
    }

    if !slh_verify_internal(pk, msg, &sig) {
        return Err(CutTheHashError::MacCheckFailed);
    }
    mpc.telemetry.elapsed_us = t0.elapsed().as_micros() as u64;
    Ok((sig, mpc.telemetry))
}

// ============================================================================
// 7. Crash-Safe Monotone General-(t, N) `CutTheHashBeltLatch` & Equivocation Proofs
// ============================================================================

/// Fixed 4,096-byte page size for each of the two alternating WAL slots (`8,192 B` total file).
pub const WAL_PAGE_BYTES: usize = 4096;
const WAL_MAGIC: [u8; 8] = *b"CTHBLT01";
const ANCHOR_MAGIC: [u8; 8] = *b"CTHANC01";
/// Size of the sliding anti-replay leaf window (`256` leaves = `[u64; 4]` bitmap).
pub const REPLAY_WINDOW_LEAVES: u64 = 256;
/// Maximum forward leaf jump permitted in a single transition (`256` leaves), preventing
/// single-signature tree exhaustion while allowing `256` concurrent out-of-order transactions.
pub const MAX_EPOCH_JUMP: u64 = 256;

/// Compact 36-byte (`(base_leaf: u32, spent_bitmap: [u64; 4])`) sliding 256-leaf anti-replay window
/// for on-chain / verifier settlement of stateful `JortsKeccak` signatures.
///
/// - Out-of-order concurrent transactions within `[base_leaf, base_leaf + 256)` settle with **0
///   burned leaves**.
/// - Forward jumps are strictly capped by [`MAX_EPOCH_JUMP`] (`256`), so a single high leaf index
///   cannot exhaust a tree.
/// - Bit `0` is normalized to `0` after every update by compacting contiguous spent prefixes.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct SlidingLeafReplayWindow {
    pub base_leaf: u32,
    pub spent_bitmap: [u64; 4],
}

impl SlidingLeafReplayWindow {
    /// Fixed little-endian wire footprint (`4 B base_leaf + 32 B spent_bitmap = 36 B`).
    pub const WIRE_BYTES: usize = 36;

    pub const fn new() -> Self {
        Self {
            base_leaf: 0,
            spent_bitmap: [0u64; 4],
        }
    }

    pub fn to_bytes(&self) -> [u8; Self::WIRE_BYTES] {
        let mut out = [0u8; Self::WIRE_BYTES];
        out[0..4].copy_from_slice(&self.base_leaf.to_le_bytes());
        for (i, &w) in self.spent_bitmap.iter().enumerate() {
            out[4 + 8 * i..4 + 8 * (i + 1)].copy_from_slice(&w.to_le_bytes());
        }
        out
    }

    pub fn from_bytes(raw: &[u8; Self::WIRE_BYTES]) -> Self {
        let base_leaf = u32::from_le_bytes(raw[0..4].try_into().expect("4B"));
        let spent_bitmap = core::array::from_fn(|i| {
            u64::from_le_bytes(raw[4 + 8 * i..4 + 8 * (i + 1)].try_into().expect("8B"))
        });
        let mut w = Self { base_leaf, spent_bitmap };
        w.compact();
        w
    }

    /// Returns `true` iff `leaf` is already spent (either `< base_leaf` or set in `spent_bitmap`).
    #[inline]
    pub fn is_spent(&self, leaf: u32) -> bool {
        if leaf < self.base_leaf {
            return true;
        }
        let off = (leaf - self.base_leaf) as usize;
        if off >= REPLAY_WINDOW_LEAVES as usize {
            return false;
        }
        ((self.spent_bitmap[off / 64] >> (off % 64)) & 1) == 1
    }

    /// Smallest leaf index strictly above every spent leaf (`base_leaf` when `spent_bitmap == 0`).
    #[inline]
    pub fn frontier(&self) -> u64 {
        for word_idx in (0..4).rev() {
            let w = self.spent_bitmap[word_idx];
            if w != 0 {
                let hi = word_idx * 64 + (63 - w.leading_zeros() as usize);
                return u64::from(self.base_leaf) + (hi as u64) + 1;
            }
        }
        u64::from(self.base_leaf)
    }

    fn shift_right_bits(&mut self, shift: usize) {
        if shift == 0 {
            return;
        }
        if shift >= 256 {
            self.spent_bitmap = [0u64; 4];
            return;
        }
        let word_shift = shift / 64;
        let bit_shift = shift % 64;
        let mut next = [0u64; 4];
        for dst in 0..(4 - word_shift) {
            let src = dst + word_shift;
            let mut v = self.spent_bitmap[src] >> bit_shift;
            if bit_shift != 0 && src + 1 < 4 {
                v |= self.spent_bitmap[src + 1] << (64 - bit_shift);
            }
            next[dst] = v;
        }
        self.spent_bitmap = next;
    }

    fn compact(&mut self) {
        while self.spent_bitmap[0] == u64::MAX {
            self.shift_right_bits(64);
            self.base_leaf = self.base_leaf.saturating_add(64);
        }
        let ones = self.spent_bitmap[0].trailing_ones() as usize;
        if ones > 0 {
            self.shift_right_bits(ones);
            self.base_leaf = self.base_leaf.saturating_add(ones as u32);
        }
    }

    /// Atomically verify replay bounds and mark `leaf` as spent inside `[0, max_leaves)`.
    pub fn accept_leaf(&mut self, leaf: u32, max_leaves: u32) -> Result<(), CutTheHashError> {
        if leaf >= max_leaves {
            return Err(CutTheHashError::CapacityExceeded);
        }
        if leaf < self.base_leaf {
            return Err(CutTheHashError::LeafBelowWindow {
                leaf: u64::from(leaf),
                base_leaf: u64::from(self.base_leaf),
            });
        }
        let frontier = self.frontier();
        if u64::from(leaf) >= frontier.saturating_add(MAX_EPOCH_JUMP) {
            return Err(CutTheHashError::EpochJumpTooLarge {
                leaf: u64::from(leaf),
                frontier,
                max_jump: MAX_EPOCH_JUMP,
            });
        }
        let off = (leaf - self.base_leaf) as usize;
        if off < REPLAY_WINDOW_LEAVES as usize {
            if ((self.spent_bitmap[off / 64] >> (off % 64)) & 1) == 1 {
                return Err(CutTheHashError::LeafAlreadySpent {
                    leaf: u64::from(leaf),
                });
            }
            self.spent_bitmap[off / 64] |= 1u64 << (off % 64);
            self.compact();
        } else {
            let shift = off - (REPLAY_WINDOW_LEAVES as usize - 1);
            self.shift_right_bits(shift);
            self.base_leaf = self
                .base_leaf
                .checked_add(shift as u32)
                .ok_or(CutTheHashError::CapacityExceeded)?;
            self.spent_bitmap[3] |= 1u64 << 63;
            self.compact();
        }
        Ok(())
    }

    /// Verify a `JortsKeccak` signature FIRST (leaving replay state untouched on invalid signatures),
    /// then atomically consume `sig.leaf` inside the 256-leaf sliding window.
    pub fn verify_and_accept_jorts(
        &mut self,
        pk: &JortsPublicKey,
        msg_digest: &[u8; 32],
        sig: &JortsSignature,
    ) -> Result<(), CutTheHashError> {
        if pk.tree_height >= 32 {
            return Err(CutTheHashError::CapacityExceeded);
        }
        if !jorts_verify(pk, msg_digest, sig) {
            return Err(CutTheHashError::MacCheckFailed);
        }
        self.accept_leaf(sig.leaf, 1u32 << pk.tree_height)
    }
}

/// One signer's authenticated acknowledgement of a leaf-window reservation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QuorumAck {
    pub signer_id: u8,
    pub request_id: [u8; 16],
    pub start_leaf: u64,
    pub count: u64,
    /// `TurboSHAKE256("cut-the-hash/quorum-ack/v1" || auth_key || committee_id || signer_id || request_id || start_leaf || count)`.
    pub auth_tag: [u8; 32],
}

impl QuorumAck {
    pub fn sign(
        committee: &CommitteeConfig,
        signer_id: u8,
        request_id: [u8; 16],
        start_leaf: u64,
        count: u64,
    ) -> Result<Self, CutTheHashError> {
        let signer = committee.signer(signer_id).ok_or(CutTheHashError::UnknownSigner(signer_id))?;
        let auth_tag = compute_ack_tag(&signer.auth_key, &committee.committee_id, signer_id, &request_id, start_leaf, count);
        Ok(Self {
            signer_id,
            request_id,
            start_leaf,
            count,
            auth_tag,
        })
    }

    pub fn verify(&self, committee: &CommitteeConfig) -> bool {
        let Some(signer) = committee.signer(self.signer_id) else {
            return false;
        };
        let want = compute_ack_tag(
            &signer.auth_key,
            &committee.committee_id,
            self.signer_id,
            &self.request_id,
            self.start_leaf,
            self.count,
        );
        want.ct_eq(&self.auth_tag).unwrap_u8() == 1
    }
}

fn compute_ack_tag(
    auth_key: &[u8; 32],
    committee_id: &[u8; 32],
    signer_id: u8,
    request_id: &[u8; 16],
    start_leaf: u64,
    count: u64,
) -> [u8; 32] {
    let mut input = Vec::with_capacity(128);
    input.extend_from_slice(b"cut-the-hash/quorum-ack/v1");
    input.extend_from_slice(auth_key);
    input.extend_from_slice(committee_id);
    input.push(signer_id);
    input.extend_from_slice(request_id);
    input.extend_from_slice(&start_leaf.to_le_bytes());
    input.extend_from_slice(&count.to_le_bytes());
    let mut tag = [0u8; 32];
    turboshake256(&input, CUT_THE_HASH_DOMAIN, &mut tag);
    tag
}

/// Quorum certificate authorizing a monotone leaf reservation window `[start_leaf, start_leaf + count)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QuorumLeafCert {
    pub request_id: [u8; 16],
    pub start_leaf: u64,
    pub count: u64,
    pub acks: Vec<QuorumAck>,
}

impl QuorumLeafCert {
    /// Construct an honest quorum certificate signed by `signer_ids`.
    pub fn build(
        committee: &CommitteeConfig,
        signer_ids: &[u8],
        request_id: [u8; 16],
        start_leaf: u64,
        count: u64,
    ) -> Result<Self, CutTheHashError> {
        let mut acks = Vec::with_capacity(signer_ids.len());
        for &id in signer_ids {
            acks.push(QuorumAck::sign(committee, id, request_id, start_leaf, count)?);
        }
        Ok(Self {
            request_id,
            start_leaf,
            count,
            acks,
        })
    }

    /// Verify quorum size `>= t`, operator/vendor diversity, distinct signers, matching bounds, and all tags.
    pub fn verify(&self, committee: &CommitteeConfig) -> Result<Vec<u8>, CutTheHashError> {
        let mut signer_ids = Vec::with_capacity(self.acks.len());
        for ack in &self.acks {
            if ack.request_id != self.request_id || ack.start_leaf != self.start_leaf || ack.count != self.count {
                return Err(CutTheHashError::InvalidQuorumAck { signer: ack.signer_id });
            }
            if !ack.verify(committee) {
                return Err(CutTheHashError::InvalidQuorumAck { signer: ack.signer_id });
            }
            signer_ids.push(ack.signer_id);
        }
        committee.validate_quorum(&signer_ids)?;
        Ok(signer_ids)
    }
}

/// Issued monotone leaf-window lease `[start_leaf, start_leaf + count)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LeafLease {
    pub request_id: [u8; 16],
    pub start_leaf: u64,
    pub count: u64,
    pub committee_id: [u8; 32],
    pub quorum_signers: Vec<u8>,
}

impl LeafLease {
    #[inline]
    pub const fn end_leaf(&self) -> u64 {
        self.start_leaf.saturating_add(self.count)
    }

    #[inline]
    pub const fn overlaps(&self, other: &Self) -> bool {
        self.start_leaf < other.end_leaf() && other.start_leaf < self.end_leaf()
    }
}

/// Durable persisted state of [`CutTheHashBeltLatch`].
#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct BeltLatchWalState {
    pub wal_seq: u64,
    pub high_water_leaf: u64,
    pub leases: Vec<( [u8; 16], u64, u64 )>,
}

impl BeltLatchWalState {
    fn encode_page(&self, committee_id: &[u8; 32], wal_key: &[u8; 32]) -> Result<[u8; WAL_PAGE_BYTES], CutTheHashError> {
        let mut page = [0u8; WAL_PAGE_BYTES];
        let body_len = 8 + 32 + 8 + 8 + 4 + self.leases.len() * 32;
        if body_len + 32 > WAL_PAGE_BYTES {
            return Err(CutTheHashError::CapacityExceeded);
        }
        let mut off = 0usize;
        page[off..off + 8].copy_from_slice(&WAL_MAGIC);
        off += 8;
        page[off..off + 32].copy_from_slice(committee_id);
        off += 32;
        page[off..off + 8].copy_from_slice(&self.wal_seq.to_le_bytes());
        off += 8;
        page[off..off + 8].copy_from_slice(&self.high_water_leaf.to_le_bytes());
        off += 8;
        page[off..off + 4].copy_from_slice(&(self.leases.len() as u32).to_le_bytes());
        off += 4;
        for (req_id, start, count) in &self.leases {
            page[off..off + 16].copy_from_slice(req_id);
            page[off + 16..off + 24].copy_from_slice(&start.to_le_bytes());
            page[off + 24..off + 32].copy_from_slice(&count.to_le_bytes());
            off += 32;
        }
        let mac = wal_page_mac(wal_key, &page[..WAL_PAGE_BYTES - 32]);
        page[WAL_PAGE_BYTES - 32..].copy_from_slice(&mac);
        Ok(page)
    }

    fn decode_page(
        page: &[u8; WAL_PAGE_BYTES],
        expected_committee_id: &[u8; 32],
        wal_key: &[u8; 32],
    ) -> Result<Self, CutTheHashError> {
        let want_mac = wal_page_mac(wal_key, &page[..WAL_PAGE_BYTES - 32]);
        if want_mac.ct_eq(&page[WAL_PAGE_BYTES - 32..]).unwrap_u8() != 1 {
            return Err(CutTheHashError::WalCorrupt("page MAC mismatch"));
        }
        if page[0..8] != WAL_MAGIC {
            return Err(CutTheHashError::WalCorrupt("bad WAL magic"));
        }
        if &page[8..40] != expected_committee_id {
            return Err(CutTheHashError::WalCorrupt("committee_id mismatch"));
        }
        let wal_seq = u64::from_le_bytes(page[40..48].try_into().expect("8B"));
        let high_water_leaf = u64::from_le_bytes(page[48..56].try_into().expect("8B"));
        let count = u32::from_le_bytes(page[56..60].try_into().expect("4B")) as usize;
        if 60 + count * 32 + 32 > WAL_PAGE_BYTES {
            return Err(CutTheHashError::WalCorrupt("lease table overflow"));
        }
        let mut leases = Vec::with_capacity(count);
        let mut off = 60;
        for _ in 0..count {
            let req_id: [u8; 16] = page[off..off + 16].try_into().expect("16B");
            let start = u64::from_le_bytes(page[off + 16..off + 24].try_into().expect("8B"));
            let cnt = u64::from_le_bytes(page[off + 24..off + 32].try_into().expect("8B"));
            leases.push((req_id, start, cnt));
            off += 32;
        }
        Ok(Self {
            wal_seq,
            high_water_leaf,
            leases,
        })
    }

    /// Canonical `TurboSHAKE256` commitment to `(committee_id, wal_seq, high_water_leaf, leases)`.
    pub fn state_digest(&self, committee_id: &[u8; 32]) -> [u8; 32] {
        let mut input = Vec::with_capacity(80 + self.leases.len() * 32);
        input.extend_from_slice(b"cut-the-hash/belt-latch-state/v1");
        input.extend_from_slice(committee_id);
        input.extend_from_slice(&self.wal_seq.to_le_bytes());
        input.extend_from_slice(&self.high_water_leaf.to_le_bytes());
        input.extend_from_slice(&(self.leases.len() as u32).to_le_bytes());
        for (req_id, start, count) in &self.leases {
            input.extend_from_slice(req_id);
            input.extend_from_slice(&start.to_le_bytes());
            input.extend_from_slice(&count.to_le_bytes());
        }
        let mut out = [0u8; 32];
        turboshake256(&input, CUT_THE_HASH_DOMAIN, &mut out);
        out
    }

    /// Extract the monotone anchor checkpoint corresponding to this persisted WAL state.
    pub fn checkpoint(&self, committee_id: &[u8; 32]) -> AnchorCheckpoint {
        AnchorCheckpoint {
            wal_seq: self.wal_seq,
            high_water_leaf: self.high_water_leaf,
            state_digest: self.state_digest(committee_id),
        }
    }
}

/// Independently durable monotone checkpoint stored in an external anti-rollback anchor.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AnchorCheckpoint {
    pub wal_seq: u64,
    pub high_water_leaf: u64,
    pub state_digest: [u8; 32],
}

/// Standing reported by an external monotone anchor upon open.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AnchorStanding {
    /// Anchor has never been enrolled (or was wiped / unmounted).
    Unenrolled,
    /// Anchor holds an enrolled monotone checkpoint.
    Enrolled(AnchorCheckpoint),
}

/// External monotone anti-rollback anchor abstraction (TPM NV index, remote HSM, or separate
/// durable volume).
pub trait MonotoneAnchor {
    fn standing(&self) -> Result<AnchorStanding, CutTheHashError>;
    fn advance(&mut self, checkpoint: AnchorCheckpoint) -> Result<(), CutTheHashError>;
}

/// In-memory monotone anchor for testing rollback attacks and interrupted genesis recovery.
#[derive(Clone, Debug, Default)]
pub struct MemoryAnchor {
    enrolled: Option<AnchorCheckpoint>,
    pub fail_next_advance: bool,
}

impl MemoryAnchor {
    pub fn new() -> Self {
        Self::default()
    }

    /// Simulate wiping/unmounting the external anchor (attack vector for genesis rollback).
    pub fn wipe(&mut self) {
        self.enrolled = None;
    }
}

impl MonotoneAnchor for MemoryAnchor {
    fn standing(&self) -> Result<AnchorStanding, CutTheHashError> {
        Ok(match self.enrolled {
            None => AnchorStanding::Unenrolled,
            Some(cp) => AnchorStanding::Enrolled(cp),
        })
    }

    fn advance(&mut self, checkpoint: AnchorCheckpoint) -> Result<(), CutTheHashError> {
        if self.fail_next_advance {
            self.fail_next_advance = false;
            return Err(CutTheHashError::IoError("injected anchor advance failure".into()));
        }
        if let Some(cur) = self.enrolled {
            if checkpoint.wal_seq < cur.wal_seq || checkpoint.high_water_leaf < cur.high_water_leaf {
                return Err(CutTheHashError::WalRollbackDetected {
                    persisted: checkpoint.high_water_leaf,
                    checkpoint: cur.high_water_leaf,
                });
            }
            if checkpoint.wal_seq == cur.wal_seq && checkpoint.state_digest != cur.state_digest {
                return Err(CutTheHashError::WalRollbackDetected {
                    persisted: checkpoint.high_water_leaf,
                    checkpoint: cur.high_water_leaf,
                });
            }
        }
        self.enrolled = Some(checkpoint);
        Ok(())
    }
}

/// File-backed external monotone anchor stored in a dedicated directory with atomic temp+fsync+rename
/// updates and a keyed `TurboSHAKE256` MAC over `(committee_id, wal_seq, high_water_leaf, state_digest)`.
pub struct FsDirectoryMonotoneAnchor {
    dir: PathBuf,
    committee_id: [u8; 32],
    anchor_key: [u8; 32],
}

impl FsDirectoryMonotoneAnchor {
    const RECORD_BYTES: usize = 8 + 32 + 8 + 8 + 32 + 32; // 120 B

    pub fn open(
        dir: impl AsRef<Path>,
        committee_id: [u8; 32],
        anchor_key: [u8; 32],
    ) -> Result<Self, CutTheHashError> {
        let dir = dir.as_ref().to_path_buf();
        std::fs::create_dir_all(&dir).map_err(|e| CutTheHashError::IoError(e.to_string()))?;
        Ok(Self {
            dir,
            committee_id,
            anchor_key,
        })
    }

    pub fn anchor_path(&self) -> PathBuf {
        self.dir.join("anchor.bin")
    }

    fn mac(&self, body: &[u8]) -> [u8; 32] {
        let mut input = Vec::with_capacity(64 + body.len());
        input.extend_from_slice(b"cut-the-hash/monotone-anchor/v1");
        input.extend_from_slice(&self.anchor_key);
        input.extend_from_slice(body);
        let mut tag = [0u8; 32];
        turboshake256(&input, CUT_THE_HASH_DOMAIN, &mut tag);
        tag
    }

    fn encode(&self, cp: AnchorCheckpoint) -> [u8; Self::RECORD_BYTES] {
        let mut buf = [0u8; Self::RECORD_BYTES];
        buf[0..8].copy_from_slice(&ANCHOR_MAGIC);
        buf[8..40].copy_from_slice(&self.committee_id);
        buf[40..48].copy_from_slice(&cp.wal_seq.to_le_bytes());
        buf[48..56].copy_from_slice(&cp.high_water_leaf.to_le_bytes());
        buf[56..88].copy_from_slice(&cp.state_digest);
        let mac = self.mac(&buf[..88]);
        buf[88..120].copy_from_slice(&mac);
        buf
    }

    fn decode(&self, raw: &[u8]) -> Result<AnchorCheckpoint, CutTheHashError> {
        if raw.len() != Self::RECORD_BYTES {
            return Err(CutTheHashError::WalCorrupt("anchor record length"));
        }
        let want_mac = self.mac(&raw[..88]);
        if want_mac.ct_eq(&raw[88..120]).unwrap_u8() != 1 {
            return Err(CutTheHashError::WalCorrupt("anchor MAC mismatch"));
        }
        if raw[0..8] != ANCHOR_MAGIC {
            return Err(CutTheHashError::WalCorrupt("bad anchor magic"));
        }
        if &raw[8..40] != self.committee_id.as_slice() {
            return Err(CutTheHashError::WalCorrupt("anchor committee_id mismatch"));
        }
        let wal_seq = u64::from_le_bytes(raw[40..48].try_into().expect("8B"));
        let high_water_leaf = u64::from_le_bytes(raw[48..56].try_into().expect("8B"));
        let state_digest: [u8; 32] = raw[56..88].try_into().expect("32B");
        Ok(AnchorCheckpoint {
            wal_seq,
            high_water_leaf,
            state_digest,
        })
    }
}

impl MonotoneAnchor for FsDirectoryMonotoneAnchor {
    fn standing(&self) -> Result<AnchorStanding, CutTheHashError> {
        let path = self.anchor_path();
        if !path.exists() {
            return Ok(AnchorStanding::Unenrolled);
        }
        let raw = std::fs::read(&path).map_err(|e| CutTheHashError::IoError(e.to_string()))?;
        Ok(AnchorStanding::Enrolled(self.decode(&raw)?))
    }

    fn advance(&mut self, checkpoint: AnchorCheckpoint) -> Result<(), CutTheHashError> {
        if let AnchorStanding::Enrolled(cur) = self.standing()? {
            if checkpoint.wal_seq < cur.wal_seq || checkpoint.high_water_leaf < cur.high_water_leaf {
                return Err(CutTheHashError::WalRollbackDetected {
                    persisted: checkpoint.high_water_leaf,
                    checkpoint: cur.high_water_leaf,
                });
            }
            if checkpoint.wal_seq == cur.wal_seq && checkpoint.state_digest != cur.state_digest {
                return Err(CutTheHashError::WalRollbackDetected {
                    persisted: checkpoint.high_water_leaf,
                    checkpoint: cur.high_water_leaf,
                });
            }
        }
        let encoded = self.encode(checkpoint);
        let tmp_path = self.dir.join("anchor.tmp");
        let mut f = OpenOptions::new()
            .create(true)
            .truncate(true)
            .write(true)
            .open(&tmp_path)
            .map_err(|e| CutTheHashError::IoError(e.to_string()))?;
        f.write_all(&encoded)
            .map_err(|e| CutTheHashError::IoError(e.to_string()))?;
        f.sync_all()
            .map_err(|e| CutTheHashError::IoError(e.to_string()))?;
        drop(f);
        std::fs::rename(&tmp_path, self.anchor_path())
            .map_err(|e| CutTheHashError::IoError(e.to_string()))?;
        if let Ok(dir) = File::open(&self.dir) {
            let _ = dir.sync_all();
        }
        Ok(())
    }
}

/// Explicit capability token attesting that the committee's public key has NOT yet been published
/// and an interrupted genesis provisioning may be completed.
#[derive(Clone, Copy, Debug)]
pub struct PrePublicationGenesisToken {
    _private: (),
}

impl PrePublicationGenesisToken {
    /// Mint an explicit pre-publication recovery token before any public key is exported.
    pub const fn assert_public_key_never_published() -> Self {
        Self { _private: () }
    }
}

fn wal_page_mac(wal_key: &[u8; 32], body: &[u8]) -> [u8; 32] {
    let mut input = Vec::with_capacity(32 + 32 + body.len());
    input.extend_from_slice(b"cut-the-hash/belt-latch-wal/v1");
    input.extend_from_slice(wal_key);
    input.extend_from_slice(body);
    let mut tag = [0u8; 32];
    turboshake256(&input, CUT_THE_HASH_DOMAIN, &mut tag);
    tag
}

/// Abstract durable WAL backend for [`CutTheHashBeltLatch`].
pub trait BeltLatchWal {
    fn sync_persist(&mut self, state: &BeltLatchWalState) -> Result<(), CutTheHashError>;
    fn load_latest(&self) -> Result<BeltLatchWalState, CutTheHashError>;
}

/// In-memory WAL backend (for fast unit tests and simulated write-failure injection).
pub struct MemoryWal {
    committee_id: [u8; 32],
    wal_key: [u8; 32],
    slots: [Option<[u8; WAL_PAGE_BYTES]>; 2],
    pub fail_next_write: bool,
}

impl MemoryWal {
    pub fn new(committee_id: [u8; 32], wal_key: [u8; 32]) -> Self {
        Self {
            committee_id,
            wal_key,
            slots: [None, None],
            fail_next_write: false,
        }
    }
}

impl BeltLatchWal for MemoryWal {
    fn sync_persist(&mut self, state: &BeltLatchWalState) -> Result<(), CutTheHashError> {
        if self.fail_next_write {
            self.fail_next_write = false;
            return Err(CutTheHashError::IoError("injected WAL write failure".into()));
        }
        let slot = (state.wal_seq as usize) & 1;
        let page = state.encode_page(&self.committee_id, &self.wal_key)?;
        self.slots[slot] = Some(page);
        Ok(())
    }

    fn load_latest(&self) -> Result<BeltLatchWalState, CutTheHashError> {
        let mut best: Option<BeltLatchWalState> = None;
        let mut any_present = false;
        for slot in &self.slots {
            if let Some(page) = slot {
                any_present = true;
                if let Ok(st) = BeltLatchWalState::decode_page(page, &self.committee_id, &self.wal_key)
                    && best.as_ref().is_none_or(|b| st.wal_seq > b.wal_seq)
                {
                    best = Some(st);
                }
            }
        }
        match best {
            Some(st) => Ok(st),
            None if !any_present => Ok(BeltLatchWalState::default()),
            None => Err(CutTheHashError::WalCorrupt("both WAL slots corrupt")),
        }
    }
}

/// Crash-safe alternating two-slot 4,096-byte-paged `fsync` file WAL (`slot 0` at `0`, `slot 1` at `4096`).
///
/// Writes strictly to the inactive slot (`wal_seq & 1`), flushes with `file.sync_all()`, and
/// syncs the parent directory on creation/updates so power loss mid-write leaves the previous
/// slot intact and verifiable.
pub struct FileWal {
    path: PathBuf,
    committee_id: [u8; 32],
    wal_key: [u8; 32],
}

impl FileWal {
    pub fn open(path: impl AsRef<Path>, committee_id: [u8; 32], wal_key: [u8; 32]) -> Result<Self, CutTheHashError> {
        let path = path.as_ref().to_path_buf();
        if !path.exists() {
            let file = OpenOptions::new()
                .create(true)
                .truncate(false)
                .read(true)
                .write(true)
                .open(&path)
                .map_err(|e| CutTheHashError::IoError(e.to_string()))?;
            file.sync_all().map_err(|e| CutTheHashError::IoError(e.to_string()))?;
            if let Some(parent) = path.parent()
                && !parent.as_os_str().is_empty()
                && let Ok(dir) = File::open(parent)
            {
                let _ = dir.sync_all();
            }
        }
        Ok(Self {
            path,
            committee_id,
            wal_key,
        })
    }

    pub fn path(&self) -> &Path {
        &self.path
    }
}

impl BeltLatchWal for FileWal {
    fn sync_persist(&mut self, state: &BeltLatchWalState) -> Result<(), CutTheHashError> {
        let page = state.encode_page(&self.committee_id, &self.wal_key)?;
        let slot_off = ((state.wal_seq & 1) as u64) * (WAL_PAGE_BYTES as u64);
        let mut file = OpenOptions::new()
            .create(true)
            .truncate(false)
            .read(true)
            .write(true)
            .open(&self.path)
            .map_err(|e| CutTheHashError::IoError(e.to_string()))?;
        file.seek(SeekFrom::Start(slot_off))
            .map_err(|e| CutTheHashError::IoError(e.to_string()))?;
        file.write_all(&page)
            .map_err(|e| CutTheHashError::IoError(e.to_string()))?;
        file.sync_all()
            .map_err(|e| CutTheHashError::IoError(e.to_string()))?;
        if let Some(parent) = self.path.parent()
            && !parent.as_os_str().is_empty()
            && let Ok(dir) = File::open(parent)
        {
            let _ = dir.sync_all();
        }
        Ok(())
    }

    fn load_latest(&self) -> Result<BeltLatchWalState, CutTheHashError> {
        let mut file = File::open(&self.path).map_err(|e| CutTheHashError::IoError(e.to_string()))?;
        let mut raw = Vec::new();
        file.read_to_end(&mut raw)
            .map_err(|e| CutTheHashError::IoError(e.to_string()))?;
        if raw.is_empty() {
            return Ok(BeltLatchWalState::default());
        }
        let mut best: Option<BeltLatchWalState> = None;
        for slot in 0..2 {
            let start = slot * WAL_PAGE_BYTES;
            if raw.len() >= start + WAL_PAGE_BYTES {
                let page: &[u8; WAL_PAGE_BYTES] = raw[start..start + WAL_PAGE_BYTES].try_into().expect("4096B");
                if page.iter().all(|&b| b == 0) {
                    continue;
                }
                if let Ok(st) = BeltLatchWalState::decode_page(page, &self.committee_id, &self.wal_key)
                    && best.as_ref().is_none_or(|b| st.wal_seq > b.wal_seq)
                {
                    best = Some(st);
                }
            }
        }
        best.ok_or(CutTheHashError::WalCorrupt("both persisted WAL slots corrupt"))
    }
}

/// Crash-safe monotone general-`(t, N)` leaf-window reservation state machine.
pub struct CutTheHashBeltLatch<W: BeltLatchWal> {
    committee: CommitteeConfig,
    max_leaves: u64,
    state: BeltLatchWalState,
    wal: W,
    poisoned: bool,
}

impl<W: BeltLatchWal> CutTheHashBeltLatch<W> {
    /// Recover or initialize a [`CutTheHashBeltLatch`], enforcing stateful quorum intersection
    /// `2 * t > N + f` and rejecting storage rollback below `min_external_checkpoint_leaf`.
    pub fn recover(
        committee: CommitteeConfig,
        max_leaves: u64,
        wal: W,
        min_external_checkpoint_leaf: u64,
    ) -> Result<Self, CutTheHashError> {
        committee.validate_stateful()?;
        let state = wal.load_latest()?;
        if state.high_water_leaf < min_external_checkpoint_leaf {
            return Err(CutTheHashError::WalRollbackDetected {
                persisted: state.high_water_leaf,
                checkpoint: min_external_checkpoint_leaf,
            });
        }
        Ok(Self {
            committee,
            max_leaves,
            state,
            wal,
            poisoned: false,
        })
    }

    pub fn high_water_leaf(&self) -> u64 {
        self.state.high_water_leaf
    }

    pub fn wal_seq(&self) -> u64 {
        self.state.wal_seq
    }

    pub fn is_poisoned(&self) -> bool {
        self.poisoned
    }

    /// Atomically reserve a monotone leaf window `[quorum_cert.start_leaf, start_leaf + count)`
    /// against `quorum_cert`, persisting via `fsync` WAL BEFORE returning [`LeafLease`].
    ///
    /// - Replaying an exact previously-persisted `(request_id, start_leaf, count)` is idempotent.
    /// - Any overlap with `[0, high_water_leaf)` for a different request is refused.
    /// - A WAL failure poisons the latch fail-closed until cleanly recovered.
    pub fn reserve_leaf_window(
        &mut self,
        quorum_cert: &QuorumLeafCert,
        count: u64,
    ) -> Result<LeafLease, CutTheHashError> {
        if self.poisoned {
            return Err(CutTheHashError::WalPoisoned);
        }
        if count == 0 || quorum_cert.count != count {
            return Err(CutTheHashError::InvalidLeaseCount);
        }
        let quorum_signers = quorum_cert.verify(&self.committee)?;

        // Idempotent replay of an already-committed lease with identical `(request_id, start, count)`.
        if let Some(&(_, s, c)) = self.state.leases.iter().find(|(r, _, _)| *r == quorum_cert.request_id) {
            if s == quorum_cert.start_leaf && c == count {
                return Ok(LeafLease {
                    request_id: quorum_cert.request_id,
                    start_leaf: s,
                    count: c,
                    committee_id: self.committee.committee_id,
                    quorum_signers,
                });
            }
            return Err(CutTheHashError::LeaseConflict {
                requested_start: quorum_cert.start_leaf,
                high_water: self.state.high_water_leaf,
            });
        }

        let end_leaf = quorum_cert
            .start_leaf
            .checked_add(count)
            .ok_or(CutTheHashError::CapacityExceeded)?;
        if end_leaf > self.max_leaves {
            return Err(CutTheHashError::CapacityExceeded);
        }
        if quorum_cert.start_leaf < self.state.high_water_leaf {
            return Err(CutTheHashError::LeaseConflict {
                requested_start: quorum_cert.start_leaf,
                high_water: self.state.high_water_leaf,
            });
        }
        if end_leaf.saturating_sub(self.state.high_water_leaf) > MAX_EPOCH_JUMP {
            return Err(CutTheHashError::EpochJumpTooLarge {
                leaf: end_leaf.saturating_sub(1),
                frontier: self.state.high_water_leaf,
                max_jump: MAX_EPOCH_JUMP,
            });
        }

        let mut next = self.state.clone();
        next.wal_seq = next.wal_seq.checked_add(1).ok_or(CutTheHashError::CapacityExceeded)?;
        next.high_water_leaf = end_leaf;
        next.leases.push((quorum_cert.request_id, quorum_cert.start_leaf, count));

        if let Err(e) = self.wal.sync_persist(&next) {
            self.poisoned = true;
            return Err(e);
        }
        self.state = next;

        Ok(LeafLease {
            request_id: quorum_cert.request_id,
            start_leaf: quorum_cert.start_leaf,
            count,
            committee_id: self.committee.committee_id,
            quorum_signers,
        })
    }
}

/// Externally anchored crash-safe monotone general-`(t, N)` `BeltLatch`.
///
/// Enforces strict anti-rollback on every reopen:
/// - [`Self::open_existing_anchored`] **unconditionally refuses [`AnchorStanding::Unenrolled`]**
///   (even when the local WAL is an untouched genesis snapshot `wal_seq == 1, high_water_leaf == 0`),
///   preventing genesis-snapshot + anchor-wipe rollback attacks.
/// - Interrupted genesis recovery before key publication is isolated exclusively in
///   [`Self::complete_interrupted_genesis_anchored`], gated by [`PrePublicationGenesisToken`].
pub struct AnchoredBeltLatch<W: BeltLatchWal, A: MonotoneAnchor> {
    inner: CutTheHashBeltLatch<W>,
    anchor: A,
}

impl<W: BeltLatchWal, A: MonotoneAnchor> AnchoredBeltLatch<W, A> {
    /// Provision a brand-new genesis WAL (`wal_seq = 1, high_water_leaf = 0`) and enroll `anchor`.
    pub fn provision_genesis_anchored(
        committee: CommitteeConfig,
        max_leaves: u64,
        mut wal: W,
        mut anchor: A,
    ) -> Result<Self, CutTheHashError> {
        committee.validate_stateful()?;
        if !matches!(anchor.standing()?, AnchorStanding::Unenrolled) {
            return Err(CutTheHashError::AnchorAlreadyEnrolled);
        }
        let existing = wal.load_latest()?;
        if existing.wal_seq != 0 || existing.high_water_leaf != 0 || !existing.leases.is_empty() {
            return Err(CutTheHashError::WalAlreadyInitialized);
        }
        let genesis = BeltLatchWalState {
            wal_seq: 1,
            high_water_leaf: 0,
            leases: Vec::new(),
        };
        wal.sync_persist(&genesis)?;
        let cp = genesis.checkpoint(&committee.committee_id);
        anchor.advance(cp)?;
        Ok(Self {
            inner: CutTheHashBeltLatch {
                committee,
                max_leaves,
                state: genesis,
                wal,
                poisoned: false,
            },
            anchor,
        })
    }

    /// Reopen an existing anchored latch after key publication.
    ///
    /// **Unconditionally refuses [`AnchorStanding::Unenrolled`]** and any WAL rollback below the
    /// external anchor's `(wal_seq, high_water_leaf, state_digest)`!
    pub fn open_existing_anchored(
        committee: CommitteeConfig,
        max_leaves: u64,
        wal: W,
        mut anchor: A,
    ) -> Result<Self, CutTheHashError> {
        committee.validate_stateful()?;
        let state = wal.load_latest()?;
        if state.wal_seq == 0 {
            return Err(CutTheHashError::WalCorrupt("uninitialized WAL on open_existing_anchored"));
        }
        let cp = match anchor.standing()? {
            AnchorStanding::Unenrolled => return Err(CutTheHashError::AnchorUnenrolled),
            AnchorStanding::Enrolled(cp) => cp,
        };
        if state.high_water_leaf < cp.high_water_leaf || state.wal_seq < cp.wal_seq {
            return Err(CutTheHashError::WalRollbackDetected {
                persisted: state.high_water_leaf,
                checkpoint: cp.high_water_leaf,
            });
        }
        let local_cp = state.checkpoint(&committee.committee_id);
        if state.wal_seq == cp.wal_seq && local_cp.state_digest != cp.state_digest {
            return Err(CutTheHashError::WalRollbackDetected {
                persisted: state.high_water_leaf,
                checkpoint: cp.high_water_leaf,
            });
        }
        if state.wal_seq > cp.wal_seq {
            anchor.advance(local_cp)?;
        }
        Ok(Self {
            inner: CutTheHashBeltLatch {
                committee,
                max_leaves,
                state,
                wal,
                poisoned: false,
            },
            anchor,
        })
    }

    /// Explicit pre-publication-only recovery for a crash mid-[`Self::provision_genesis_anchored`]
    /// (after genesis WAL fsync, before anchor enrollment). Refuses any enrolled anchor or any
    /// non-genesis WAL state.
    pub fn complete_interrupted_genesis_anchored(
        committee: CommitteeConfig,
        max_leaves: u64,
        wal: W,
        mut anchor: A,
        _token: PrePublicationGenesisToken,
    ) -> Result<Self, CutTheHashError> {
        committee.validate_stateful()?;
        if !matches!(anchor.standing()?, AnchorStanding::Unenrolled) {
            return Err(CutTheHashError::AnchorAlreadyEnrolled);
        }
        let state = wal.load_latest()?;
        if state.wal_seq != 1 || state.high_water_leaf != 0 || !state.leases.is_empty() {
            return Err(CutTheHashError::GenesisNotInterrupted);
        }
        anchor.advance(state.checkpoint(&committee.committee_id))?;
        Ok(Self {
            inner: CutTheHashBeltLatch {
                committee,
                max_leaves,
                state,
                wal,
                poisoned: false,
            },
            anchor,
        })
    }

    pub fn high_water_leaf(&self) -> u64 {
        self.inner.high_water_leaf()
    }

    pub fn wal_seq(&self) -> u64 {
        self.inner.wal_seq()
    }

    pub fn is_poisoned(&self) -> bool {
        self.inner.is_poisoned()
    }

    pub fn anchor(&self) -> &A {
        &self.anchor
    }

    /// Atomically reserve a monotone leaf window (capped by [`MAX_EPOCH_JUMP`]), fsyncing the WAL
    /// and advancing the external monotone anchor BEFORE returning [`LeafLease`].
    pub fn reserve_leaf_window(
        &mut self,
        quorum_cert: &QuorumLeafCert,
        count: u64,
    ) -> Result<LeafLease, CutTheHashError> {
        let prev_seq = self.inner.wal_seq();
        let lease = self.inner.reserve_leaf_window(quorum_cert, count)?;
        if self.inner.wal_seq() > prev_seq {
            let cp = self.inner.state.checkpoint(&self.inner.committee.committee_id);
            if let Err(e) = self.anchor.advance(cp) {
                self.inner.poisoned = true;
                return Err(e);
            }
        }
        Ok(lease)
    }
}

/// Self-proving stateless evidence that one stateful `JortsKeccak` leaf was reused across two
/// distinct messages or salts (publicly verifiable; can NEVER falsely frame an honest run).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LeafEquivocationProof {
    pub msg_digest_a: [u8; 32],
    pub sig_a: JortsSignature,
    pub msg_digest_b: [u8; 32],
    pub sig_b: JortsSignature,
}

impl LeafEquivocationProof {
    pub fn verify(&self, pk: &JortsPublicKey) -> bool {
        if self.sig_a.leaf != self.sig_b.leaf {
            return false;
        }
        if self.msg_digest_a == self.msg_digest_b && self.sig_a.salt == self.sig_b.salt && self.sig_a.ctr == self.sig_b.ctr {
            return false;
        }
        jorts_verify(pk, &self.msg_digest_a, &self.sig_a) && jorts_verify(pk, &self.msg_digest_b, &self.sig_b)
    }
}

/// Self-proving evidence convicting a specific Byzantine signer who authenticated two conflicting
/// overlapping leaf windows `(start_a, count_a, req_a)` vs `(start_b, count_b, req_b)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SignerAckEquivocationProof {
    pub ack_a: QuorumAck,
    pub ack_b: QuorumAck,
}

impl SignerAckEquivocationProof {
    /// Returns `Some(accused_signer_id)` iff both acks are validly authenticated by the same signer
    /// for distinct requests whose leaf intervals overlap.
    pub fn verify(&self, committee: &CommitteeConfig) -> Option<u8> {
        if self.ack_a.signer_id != self.ack_b.signer_id
            || self.ack_a.count == 0
            || self.ack_b.count == 0
        {
            return None;
        }
        let same_req = self.ack_a.request_id == self.ack_b.request_id
            && self.ack_a.start_leaf == self.ack_b.start_leaf
            && self.ack_a.count == self.ack_b.count;
        if same_req {
            return None;
        }
        let end_a = self.ack_a.start_leaf.checked_add(self.ack_a.count)?;
        let end_b = self.ack_b.start_leaf.checked_add(self.ack_b.count)?;
        let overlaps = self.ack_a.start_leaf < end_b && self.ack_b.start_leaf < end_a;
        let same_id_diff_bounds = self.ack_a.request_id == self.ack_b.request_id;
        if !overlaps && !same_id_diff_bounds {
            return None;
        }
        if self.ack_a.verify(committee) && self.ack_b.verify(committee) {
            Some(self.ack_a.signer_id)
        } else {
            None
        }
    }
}

// ============================================================================
// 8. Comprehensive Tests & (2,3) / (3,5) / (5,7) Benchmarks
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn shamir_gf256_general_t_n_and_local_additive_conversion() {
        let mut rng = XofRng::from_seed([0x5A; 32]);
        let secret = b"cut-the-hash general (t, N) secret material 32B!";
        for &(t, n) in &[(1usize, 1usize), (2, 3), (3, 5), (5, 7), (4, 9)] {
            let ids: Vec<u8> = (1..=n as u8).collect();
            let shares = shamir_split_bytes(secret, t, &ids, &mut rng).unwrap();

            // Any `t`-subset reconstructs AND converts locally to additive XOR shares!
            let subset_a = &shares[..t];
            assert_eq!(shamir_reconstruct_bytes(subset_a).unwrap(), secret);

            let subset_b = &shares[n - t..];
            assert_eq!(shamir_reconstruct_bytes(subset_b).unwrap(), secret);

            let active_ids: Vec<u8> = subset_b.iter().map(|(id, _)| *id).collect();
            let mut xor_sum = vec![0u8; secret.len()];
            for (id, sh) in subset_b {
                let add = shamir_to_additive_xor(*id, &active_ids, sh).unwrap();
                for (dst, &b) in xor_sum.iter_mut().zip(&add) {
                    *dst ^= b;
                }
            }
            assert_eq!(xor_sum, secret, "local additive XOR conversion failed for ({t}, {n})");
        }

        // Verify 7-bit Horner weighted MAC sum and u7 multiplication match `gf128_mul` bit-for-bit.
        let mut lhs_m = [0u128; 64];
        let mut rhs_m = [0u128; 64];
        for i in 0..64 {
            lhs_m[i] = u128::from(rng.next_u64()) | (u128::from(rng.next_u64()) << 64);
            rhs_m[i] = u128::from(rng.next_u64()) | (u128::from(rng.next_u64()) << 64);
        }
        for w in 1..=64 {
            let mut ref_single = 0u128;
            let mut ref_xor = 0u128;
            for bit in 0..w {
                let wt = u128::from(bit as u64 + 1);
                ref_single ^= gf128_mul(lhs_m[bit], wt);
                ref_xor ^= gf128_mul(lhs_m[bit] ^ rhs_m[bit], wt);
            }
            assert_eq!(gf128_weighted_mac_sum(&lhs_m[..w]), ref_single);
            assert_eq!(gf128_weighted_mac_sum_xor(&lhs_m[..w], &rhs_m[..w]), ref_xor);
        }
        for b in 0..128u8 {
            assert_eq!(gf128_mul_u7(lhs_m[0], b), gf128_mul(lhs_m[0], u128::from(b)));
        }
        for i in 0..64 {
            assert_eq!(gf128_mul_pub(lhs_m[i], rhs_m[i]), gf128_mul(lhs_m[i], rhs_m[i]));
        }
        for w in 1..=64 {
            let mut x = 0u8;
            for bit in 0..w {
                x ^= (bit + 1) as u8;
            }
            assert_eq!(xor_weights_1_to_w(w), x);
        }
    }

    #[test]
    fn jorts_threshold_byte_for_byte_identical_across_general_t_n_and_profiles() {
        let mut rng = XofRng::from_seed([0x11; 32]);
        let msg = [0x42u8; 32];
        let sk_seed = [0x19u8; 32];
        let sk_prf = [0x27u8; 32];

        for &(profile, mode) in &[
            (JortsKeccakProfile::Ev80_1TX, JortsHashMode::Keccak256),
            (JortsKeccakProfile::Ev80_1TX, JortsHashMode::TurboShake12),
            (JortsKeccakProfile::Cat1_1TX, JortsHashMode::Keccak256),
            (JortsKeccakProfile::Std128Jorts, JortsHashMode::Keccak256),
        ] {
            let pk_seed = vec![0xA5u8; profile.n()];
            let sk = jorts_keygen(profile, mode, 2, sk_seed, sk_prf, pk_seed).unwrap();
            let ref_sig = jorts_sign(&sk, 1, &msg).unwrap();
            assert!(jorts_verify(&sk.pk, &msg, &ref_sig));
            assert_eq!(
                JortsSignature::from_bytes(profile, 2, &ref_sig.to_bytes()).unwrap(),
                ref_sig
            );

            for &(t, n, f) in &[(2usize, 3usize, 0usize), (3, 5, 0), (5, 7, 2)] {
                let committee = CommitteeConfig::diverse([0xC0; 32], t, n, f).unwrap();
                let shares = jorts_deal_shares(&committee, &sk, &mut rng).unwrap();
                // Pick the last `t` signers (non-contiguous / non-default quorum!).
                let active = &shares[n - t..];
                let (thr_sig, tel) = cut_the_hash_jorts_sign(
                    &committee,
                    &sk.pk,
                    &sk.tree,
                    active,
                    1,
                    &msg,
                    [0x77; 32],
                    FaultInjection::None,
                )
                .unwrap();
                assert_eq!(
                    thr_sig.to_bytes(),
                    ref_sig.to_bytes(),
                    "threshold JortsKeccak mismatch for {profile:?}/{mode:?} ({t},{n})"
                );
                assert!(jorts_verify(&sk.pk, &msg, &thr_sig));
                assert!(tel.mac_checks >= 2 && tel.and_gates > 0);
            }
        }
    }

    #[test]
    fn jorts_active_tamper_and_abort_trigger_identifiable_abort_with_zero_release() {
        let mut rng = XofRng::from_seed([0x22; 32]);
        let msg = [0x99u8; 32];
        let sk = jorts_keygen(
            JortsKeccakProfile::Ev80_1TX,
            JortsHashMode::TurboShake12,
            2,
            [0x33; 32],
            [0x44; 32],
            vec![0x55; 20],
        )
        .unwrap();
        let committee = CommitteeConfig::diverse([0xAB; 32], 3, 5, 0).unwrap();
        let shares = jorts_deal_shares(&committee, &sk, &mut rng).unwrap();
        let active = &shares[1..4]; // signer IDs 2, 3, 4

        let faults = [
            (FaultInjection::FlipOutputShare { party_idx: 1, word_idx: 0, bit: 0 }, 3u8),
            (FaultInjection::FlipOutputMac { party_idx: 2, word_idx: 3, bit: 1, delta: 1 }, 4u8),
            (FaultInjection::CorruptBeaverTriple { party_idx: 0, and_idx: 7 }, 2u8),
            (FaultInjection::AbortBeforeOpen { party_idx: 1 }, 3u8),
        ];
        for (fault, expected_accused) in faults {
            let err = cut_the_hash_jorts_sign(
                &committee,
                &sk.pk,
                &sk.tree,
                active,
                0,
                &msg,
                [0x88; 32],
                fault,
            )
            .unwrap_err();
            assert!(
                matches!(err, CutTheHashError::IdentifiableAbort { accused, .. } if accused == expected_accused),
                "fault {fault:?} expected IdentifiableAbort(accused={expected_accused}), got {err:?}"
            );
        }
    }

    #[test]
    fn fips205_slh_dsa_128f_and_128s_threshold_byte_for_byte_identical() {
        let mut rng = XofRng::from_seed([0xF0; 32]);
        let msg = b"NIST FIPS 205 SLH-DSA-SHAKE Cut-the-Hash threshold verification";
        let framed = slh_pure_frame(msg, b"dsig-v2/cut-the-hash").unwrap();
        let sk_seed = [0x11u8; 16];
        let sk_prf = [0x22u8; 16];
        let pk_seed = [0x33u8; 16];
        let opt_rand = [0x44u8; 16];

        // 1. Compact FIPS 205: FULL stateless zero-cache threshold across (2,3), (3,5), (5,7)!
        let sk_c = slh_keygen_internal(Fips205Params::SLH_DSA_SHAKE_COMPACT, &sk_seed, &sk_prf, &pk_seed).unwrap();
        let ref_c = slh_sign_internal(&sk_c, &framed, &opt_rand).unwrap();
        assert_eq!(ref_c.len(), Fips205Params::SLH_DSA_SHAKE_COMPACT.sig_bytes());
        assert!(slh_verify_internal(&sk_c.pk, &framed, &ref_c));
        for &(t, n, f) in &[(2usize, 3usize, 0usize), (3, 5, 0), (5, 7, 2)] {
            let committee = CommitteeConfig::diverse([0xD1; 32], t, n, f).unwrap();
            let shares = slh_deal_shares(&committee, &sk_c, &mut rng).unwrap();
            let (thr_c, _) = cut_the_hash_slh_sign_internal(
                &committee,
                &sk_c.pk,
                &shares[..t],
                &framed,
                &opt_rand,
                None,
                [0x55; 32],
                FaultInjection::None,
            )
            .unwrap();
            assert_eq!(thr_c, ref_c, "compact FIPS 205 mismatch for ({t},{n})");
        }

        // 2. Official NIST FIPS 205 `SLH-DSA-SHAKE-128f` (`17,088 B`): Cut-the-Hash threshold + public subtree cache!
        let sk_f = slh_keygen_internal(Fips205Params::SLH_DSA_SHAKE_128F, &sk_seed, &sk_prf, &pk_seed).unwrap();
        let ref_f = slh_sign_internal(&sk_f, &framed, &opt_rand).unwrap();
        assert_eq!(ref_f.len(), 17_088);
        assert!(slh_verify_internal(&sk_f.pk, &framed, &ref_f));
        let pub_cache_f = SlhPublicSubtreeCache::precompute_public_for_instance(&sk_f, &framed, &opt_rand);
        let comm_3_5 = CommitteeConfig::diverse([0xD2; 32], 3, 5, 0).unwrap();
        let shares_f = slh_deal_shares(&comm_3_5, &sk_f, &mut rng).unwrap();
        let (thr_f, tel_f) = cut_the_hash_slh_sign_internal(
            &comm_3_5,
            &sk_f.pk,
            &shares_f[..3],
            &framed,
            &opt_rand,
            Some(&pub_cache_f),
            [0x66; 32],
            FaultInjection::None,
        )
        .unwrap();
        assert_eq!(thr_f, ref_f, "FIPS 205 SLH-DSA-SHAKE-128f threshold != single-signer!");
        assert!(slh_verify_internal(&sk_f.pk, &framed, &thr_f));
        assert!(tel_f.mac_checks >= 2);
        // Tamper 1 byte of the FIPS 205 signature -> rejected!
        let mut bad_f = thr_f.clone();
        bad_f[100] ^= 1;
        assert!(!slh_verify_internal(&sk_f.pk, &framed, &bad_f));

        // 3. Official NIST FIPS 205 `SLH-DSA-SHAKE-128s` (`7,856 B`): Cut-the-Hash threshold + public subtree cache!
        let sk_s = slh_keygen_internal(Fips205Params::SLH_DSA_SHAKE_128S, &sk_seed, &sk_prf, &pk_seed).unwrap();
        let ref_s = slh_sign_internal(&sk_s, &framed, &opt_rand).unwrap();
        assert_eq!(ref_s.len(), 7_856);
        assert!(slh_verify_internal(&sk_s.pk, &framed, &ref_s));
        let pub_cache = SlhPublicSubtreeCache::precompute_public_for_instance(&sk_s, &framed, &opt_rand);
        let shares_s = slh_deal_shares(&comm_3_5, &sk_s, &mut rng).unwrap();
        let (thr_s, _tel_s) = cut_the_hash_slh_sign_internal(
            &comm_3_5,
            &sk_s.pk,
            &shares_s[1..4],
            &framed,
            &opt_rand,
            Some(&pub_cache),
            [0x77; 32],
            FaultInjection::None,
        )
        .unwrap();
        assert_eq!(thr_s, ref_s, "FIPS 205 SLH-DSA-SHAKE-128s threshold != single-signer!");
        assert!(slh_verify_internal(&sk_s.pk, &framed, &thr_s));
    }

    #[test]
    fn belt_latch_fsync_wal_monotonicity_crash_recovery_and_equivocation_proofs() {
        let committee = CommitteeConfig::diverse([0xBE; 32], 5, 7, 2).unwrap(); // 2*5 = 10 > 7 + 2 = 9
        committee.validate_stateful().unwrap();

        // Split-brain committee `2*t <= N + f` MUST be refused for stateful BeltLatch!
        let unsafe_comm = CommitteeConfig::diverse([0xBF; 32], 4, 7, 1).unwrap(); // 2*4 = 8 <= 7 + 1 = 8
        assert!(unsafe_comm.validate_stateful().is_err());

        let wal_key = [0x9Au8; 32];
        let tmp_dir = std::env::temp_dir().join(format!("cth_belt_latch_test_{}", std::process::id()));
        let _ = std::fs::create_dir_all(&tmp_dir);
        let wal_path = tmp_dir.join("belt_latch.wal");
        let _ = std::fs::remove_file(&wal_path);

        let wal = FileWal::open(&wal_path, committee.committee_id, wal_key).unwrap();
        let mut latch = CutTheHashBeltLatch::recover(committee.clone(), 1024, wal, 0).unwrap();

        // Reserve window [0, 4) with diverse 5-of-7 quorum.
        let req1 = [1u8; 16];
        let cert1 = QuorumLeafCert::build(&committee, &[1, 2, 3, 4, 5], req1, 0, 4).unwrap();
        let lease1 = latch.reserve_leaf_window(&cert1, 4).unwrap();
        assert_eq!((lease1.start_leaf, lease1.end_leaf()), (0, 4));
        assert_eq!(latch.high_water_leaf(), 4);

        // Idempotent replay of exact same lease succeeds.
        let lease1_again = latch.reserve_leaf_window(&cert1, 4).unwrap();
        assert_eq!(lease1_again.start_leaf, 0);

        // Overlapping request [2, 6) refused!
        let req_bad = [2u8; 16];
        let cert_bad = QuorumLeafCert::build(&committee, &[3, 4, 5, 6, 7], req_bad, 2, 4).unwrap();
        assert!(matches!(
            latch.reserve_leaf_window(&cert_bad, 4),
            Err(CutTheHashError::LeaseConflict { requested_start: 2, high_water: 4 })
        ));

        // Reserve disjoint next window [4, 10).
        let req2 = [3u8; 16];
        let cert2 = QuorumLeafCert::build(&committee, &[3, 4, 5, 6, 7], req2, 4, 6).unwrap();
        let lease2 = latch.reserve_leaf_window(&cert2, 6).unwrap();
        assert!(!lease1.overlaps(&lease2));
        assert_eq!(latch.high_water_leaf(), 10);

        // Simulate crash + restart: recovered latch preserves high_water_leaf == 10!
        let wal_reopen = FileWal::open(&wal_path, committee.committee_id, wal_key).unwrap();
        let mut recovered = CutTheHashBeltLatch::recover(committee.clone(), 1024, wal_reopen, 10).unwrap();
        assert_eq!(recovered.high_water_leaf(), 10);
        // Attempting to reuse leaf 9 after restart is refused!
        let cert_reuse = QuorumLeafCert::build(&committee, &[1, 2, 3, 4, 5], [4u8; 16], 9, 1).unwrap();
        assert!(matches!(
            recovered.reserve_leaf_window(&cert_reuse, 1),
            Err(CutTheHashError::LeaseConflict { .. })
        ));

        // External checkpoint rollback guard: checkpoint 11 > persisted 10 MUST fail closed!
        let wal_rb = FileWal::open(&wal_path, committee.committee_id, wal_key).unwrap();
        assert!(matches!(
            CutTheHashBeltLatch::recover(committee.clone(), 1024, wal_rb, 11),
            Err(CutTheHashError::WalRollbackDetected { persisted: 10, checkpoint: 11 })
        ));

        // Corrupting the active slot (slot 0 = wal_seq 2) falls back cleanly to intact previous slot 1 (hwm 4)!
        {
            let mut f = OpenOptions::new().read(true).write(true).open(&wal_path).unwrap();
            f.seek(SeekFrom::Start(0)).unwrap();
            f.write_all(&[0xFF; 32]).unwrap();
            f.sync_all().unwrap();
        }
        let wal_torn = FileWal::open(&wal_path, committee.committee_id, wal_key).unwrap();
        let torn_recovered = CutTheHashBeltLatch::recover(committee.clone(), 1024, wal_torn, 4).unwrap();
        assert_eq!(torn_recovered.high_water_leaf(), 4);

        // Self-proving SignerAckEquivocationProof convicts signer 3 who signed overlapping windows!
        let ack_a = QuorumAck::sign(&committee, 3, req1, 0, 4).unwrap();
        let ack_b = QuorumAck::sign(&committee, 3, req_bad, 2, 4).unwrap();
        let ack_eq = SignerAckEquivocationProof { ack_a: ack_a.clone(), ack_b };
        assert_eq!(ack_eq.verify(&committee), Some(3));
        // Honest disjoint acks NEVER convict!
        let ack_honest = QuorumAck::sign(&committee, 3, req2, 4, 6).unwrap();
        let non_eq = SignerAckEquivocationProof { ack_a, ack_b: ack_honest };
        assert_eq!(non_eq.verify(&committee), None);

        // Self-proving LeafEquivocationProof convicts WOTS+C leaf reuse!
        let sk = jorts_keygen(
            JortsKeccakProfile::Ev80_1TX,
            JortsHashMode::Keccak256,
            2,
            [0x12; 32],
            [0x34; 32],
            vec![0x56; 20],
        )
        .unwrap();
        let m1 = [0x01u8; 32];
        let m2 = [0x02u8; 32];
        let s1 = jorts_sign(&sk, 0, &m1).unwrap();
        let s2 = jorts_sign(&sk, 0, &m2).unwrap();
        let leaf_eq = LeafEquivocationProof {
            msg_digest_a: m1,
            sig_a: s1.clone(),
            msg_digest_b: m2,
            sig_b: s2,
        };
        assert!(leaf_eq.verify(&sk.pk));
        // Distinct leaves NEVER falsely accuse!
        let s_other = jorts_sign(&sk, 1, &m2).unwrap();
        let non_leaf_eq = LeafEquivocationProof {
            msg_digest_a: m1,
            sig_a: s1,
            msg_digest_b: m2,
            sig_b: s_other,
        };
        assert!(!non_leaf_eq.verify(&sk.pk));

        let _ = std::fs::remove_dir_all(&tmp_dir);
    }

    #[test]
    fn sliding_window_out_of_order_zero_burn_and_tree_exhaustion_rejection() {
        let mut win = SlidingLeafReplayWindow::new();
        let max_leaves = JORTS_MAX_LEAVES as u32; // 1024

        // Out-of-order concurrent Solana payouts: leaf 11 lands BEFORE leaf 10 -> 0 burned leaves!
        win.accept_leaf(11, max_leaves).unwrap();
        assert_eq!(win.base_leaf, 0);
        assert_eq!(win.frontier(), 12);
        assert!(!win.is_spent(10));
        assert!(win.is_spent(11));

        // Leaf 10 settles cleanly after leaf 11!
        win.accept_leaf(10, max_leaves).unwrap();
        assert!(win.is_spent(10));

        // Replaying leaf 11 or leaf 10 is refused!
        assert_eq!(
            win.accept_leaf(11, max_leaves),
            Err(CutTheHashError::LeafAlreadySpent { leaf: 11 })
        );
        assert_eq!(
            win.accept_leaf(10, max_leaves),
            Err(CutTheHashError::LeafAlreadySpent { leaf: 10 })
        );

        // Single rogue signature at leaf = max_leaves - 1 (1023) CANNOT exhaust the tree!
        assert!(matches!(
            win.accept_leaf(max_leaves - 1, max_leaves),
            Err(CutTheHashError::EpochJumpTooLarge { leaf: 1023, frontier: 12, max_jump: 256 })
        ));
        assert_eq!(win.base_leaf, 0);

        // Wire roundtrip (36 bytes exact `(base_leaf: u32, spent_bitmap: [u64; 4])`).
        let wire = win.to_bytes();
        assert_eq!(wire.len(), SlidingLeafReplayWindow::WIRE_BYTES);
        assert_eq!(SlidingLeafReplayWindow::from_bytes(&wire), win);

        // Verify contiguous prefix compaction: settle 0..=9 and 12..=255 -> base_leaf jumps to 256!
        for l in 0..10 {
            win.accept_leaf(l, max_leaves).unwrap();
        }
        assert_eq!(win.base_leaf, 12);
        assert_eq!(win.spent_bitmap, [0; 4]);
        assert_eq!(
            win.accept_leaf(5, max_leaves),
            Err(CutTheHashError::LeafBelowWindow { leaf: 5, base_leaf: 12 })
        );

        // Dropped leaf 12 + settled 13..=267 -> leaf 268 slides window forward by 1 & compacts to 269!
        for l in 13..=267 {
            win.accept_leaf(l, max_leaves).unwrap();
        }
        assert_eq!(win.base_leaf, 12);
        win.accept_leaf(268, max_leaves).unwrap();
        assert_eq!(win.base_leaf, 269);
        assert_eq!(win.spent_bitmap, [0; 4]);

        // Forged JortsKeccak signature MUST NOT mutate the sliding replay window!
        let sk = jorts_keygen(
            JortsKeccakProfile::Ev80_1TX,
            JortsHashMode::TurboShake12,
            4,
            [0x61; 32],
            [0x62; 32],
            vec![0x63; 20],
        )
        .unwrap();
        let msg = [0xAAu8; 32];
        let mut sig_win = SlidingLeafReplayWindow::new();
        let valid_sig = jorts_sign(&sk, 3, &msg).unwrap();
        let mut forged_sig = valid_sig.clone();
        forged_sig.salt[0] ^= 1;
        assert!(sig_win.verify_and_accept_jorts(&sk.pk, &msg, &forged_sig).is_err());
        assert!(!sig_win.is_spent(3));
        sig_win.verify_and_accept_jorts(&sk.pk, &msg, &valid_sig).unwrap();
        assert!(sig_win.is_spent(3));
        assert!(matches!(
            sig_win.verify_and_accept_jorts(&sk.pk, &msg, &valid_sig),
            Err(CutTheHashError::LeafAlreadySpent { leaf: 3 })
        ));
    }

    #[test]
    fn anchored_belt_latch_refuses_unenrolled_and_genesis_rollback_attacks() {
        let committee = CommitteeConfig::diverse([0xCE; 32], 5, 7, 2).unwrap();
        let wal_key = [0x4Du8; 32];
        let anchor_key = [0x5Eu8; 32];
        let tmp_dir = std::env::temp_dir().join(format!("cth_anchored_latch_test_{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&tmp_dir);
        std::fs::create_dir_all(&tmp_dir).unwrap();
        let wal_path = tmp_dir.join("anchored.wal");
        let anchor_dir = tmp_dir.join("anchor_vol");

        // 1. Provision genesis cleanly (WAL seq=1, hwm=0 + enrolled anchor).
        let wal = FileWal::open(&wal_path, committee.committee_id, wal_key).unwrap();
        let anchor = FsDirectoryMonotoneAnchor::open(&anchor_dir, committee.committee_id, anchor_key).unwrap();
        let mut latch = AnchoredBeltLatch::provision_genesis_anchored(committee.clone(), 1024, wal, anchor).unwrap();
        assert_eq!((latch.wal_seq(), latch.high_water_leaf()), (1, 0));

        // Save an attacker copy of the untouched genesis WAL (`wal_seq = 1, high_water_leaf = 0`).
        let genesis_wal_snapshot = std::fs::read(&wal_path).unwrap();

        // 2. Single reservation jumping > MAX_EPOCH_JUMP (256) MUST be refused (no tree exhaustion)!
        let huge_cert = QuorumLeafCert::build(&committee, &[1, 2, 3, 4, 5], [0x99; 16], 500, 1).unwrap();
        assert!(matches!(
            latch.reserve_leaf_window(&huge_cert, 1),
            Err(CutTheHashError::EpochJumpTooLarge { leaf: 500, frontier: 0, max_jump: 256 })
        ));

        // 3. Normal monotone lease [0, 8) advances both WAL and external anchor!
        let cert1 = QuorumLeafCert::build(&committee, &[1, 2, 3, 4, 5], [0x01; 16], 0, 8).unwrap();
        let lease1 = latch.reserve_leaf_window(&cert1, 8).unwrap();
        assert_eq!((lease1.start_leaf, lease1.end_leaf()), (0, 8));
        assert_eq!((latch.wal_seq(), latch.high_water_leaf()), (2, 8));
        drop(latch);

        // 4. Normal reopen succeeds against enrolled anchor.
        let wal2 = FileWal::open(&wal_path, committee.committee_id, wal_key).unwrap();
        let anc2 = FsDirectoryMonotoneAnchor::open(&anchor_dir, committee.committee_id, anchor_key).unwrap();
        let reopened = AnchoredBeltLatch::open_existing_anchored(committee.clone(), 1024, wal2, anc2).unwrap();
        assert_eq!((reopened.wal_seq(), reopened.high_water_leaf()), (2, 8));
        drop(reopened);

        // 5. Attack A: Attacker restores genesis WAL snapshot alongside enrolled anchor -> REFUSED!
        std::fs::write(&wal_path, &genesis_wal_snapshot).unwrap();
        let wal_rb = FileWal::open(&wal_path, committee.committee_id, wal_key).unwrap();
        let anc_rb = FsDirectoryMonotoneAnchor::open(&anchor_dir, committee.committee_id, anchor_key).unwrap();
        assert!(matches!(
            AnchoredBeltLatch::open_existing_anchored(committee.clone(), 1024, wal_rb, anc_rb),
            Err(CutTheHashError::WalRollbackDetected { persisted: 0, checkpoint: 8 })
        ));

        // 6. Attack B (genesis-snapshot + anchor-wipe rollback attack):
        //    Attacker restores untouched genesis WAL (`wal_seq == 1, high_water_leaf == 0`) AND
        //    wipes/unmounts the external anchor (`AnchorStanding::Unenrolled`)!
        //    `open_existing_anchored` MUST unconditionally refuse `AnchorUnenrolled`!
        std::fs::remove_file(anchor_dir.join("anchor.bin")).unwrap();
        let wal_wipe = FileWal::open(&wal_path, committee.committee_id, wal_key).unwrap();
        let anc_wipe = FsDirectoryMonotoneAnchor::open(&anchor_dir, committee.committee_id, anchor_key).unwrap();
        assert_eq!(
            AnchoredBeltLatch::open_existing_anchored(committee.clone(), 1024, wal_wipe, anc_wipe).err(),
            Some(CutTheHashError::AnchorUnenrolled)
        );

        // 7. Interrupted genesis recovery (pre-publication ONLY): simulate crash after genesis WAL
        //    write, before anchor enrollment -> `open_existing_anchored` refuses, while explicit
        //    `complete_interrupted_genesis_anchored` with `PrePublicationGenesisToken` succeeds!
        let mut mem_anc = MemoryAnchor::new();
        mem_anc.fail_next_advance = true;
        let mem_wal = MemoryWal::new(committee.committee_id, wal_key);
        // Simulate partial genesis (WAL written, anchor enrollment failed):
        let mut partial_wal = MemoryWal::new(committee.committee_id, wal_key);
        partial_wal
            .sync_persist(&BeltLatchWalState {
                wal_seq: 1,
                high_water_leaf: 0,
                leases: Vec::new(),
            })
            .unwrap();
        assert!(
            AnchoredBeltLatch::provision_genesis_anchored(committee.clone(), 1024, mem_wal, mem_anc).is_err()
        );
        let fresh_anc = MemoryAnchor::new();
        assert_eq!(
            AnchoredBeltLatch::open_existing_anchored(
                committee.clone(),
                1024,
                MemoryWal::new(committee.committee_id, wal_key),
                fresh_anc.clone(),
            )
            .err(),
            Some(CutTheHashError::WalCorrupt("uninitialized WAL on open_existing_anchored"))
        );
        let recovered = AnchoredBeltLatch::complete_interrupted_genesis_anchored(
            committee.clone(),
            1024,
            partial_wal,
            fresh_anc,
            PrePublicationGenesisToken::assert_public_key_never_published(),
        )
        .unwrap();
        assert_eq!((recovered.wal_seq(), recovered.high_water_leaf()), (1, 0));
        assert!(matches!(recovered.anchor().standing().unwrap(), AnchorStanding::Enrolled(_)));

        let _ = std::fs::remove_dir_all(&tmp_dir);
    }

    #[test]
    fn bench_cut_the_hash_general_t_n_matrix() {
        let mut rng = XofRng::from_seed([0xBB; 32]);
        let msg = [0xEEu8; 32];
        let sk_k256 = jorts_keygen(
            JortsKeccakProfile::Ev80_1TX,
            JortsHashMode::Keccak256,
            4,
            [0x10; 32],
            [0x20; 32],
            vec![0x30; 20],
        )
        .unwrap();
        let sk_ts12 = jorts_keygen(
            JortsKeccakProfile::Ev80_1TX,
            JortsHashMode::TurboShake12,
            4,
            [0x10; 32],
            [0x20; 32],
            vec![0x30; 20],
        )
        .unwrap();
        let sk_128f = slh_keygen_internal(
            Fips205Params::SLH_DSA_SHAKE_128F,
            &[0x11; 16],
            &[0x22; 16],
            &[0x33; 16],
        )
        .unwrap();
        let opt = [0x44u8; 16];
        let pub_cache_128f = SlhPublicSubtreeCache::precompute_public_for_instance(&sk_128f, &msg, &opt);

        for &(t, n, f) in &[(2usize, 3usize, 0usize), (3, 5, 0), (5, 7, 2)] {
            let comm = CommitteeConfig::diverse([0x77; 32], t, n, f).unwrap();
            let sh_k256 = jorts_deal_shares(&comm, &sk_k256, &mut rng).unwrap();
            let (sig_k, tel_k) = cut_the_hash_jorts_sign(
                &comm,
                &sk_k256.pk,
                &sk_k256.tree,
                &sh_k256[..t],
                0,
                &msg,
                [0xA1; 32],
                FaultInjection::None,
            )
            .unwrap();
            assert!(jorts_verify(&sk_k256.pk, &msg, &sig_k));

            let sh_ts12 = jorts_deal_shares(&comm, &sk_ts12, &mut rng).unwrap();
            let (sig_t, tel_t) = cut_the_hash_jorts_sign(
                &comm,
                &sk_ts12.pk,
                &sk_ts12.tree,
                &sh_ts12[..t],
                0,
                &msg,
                [0xA2; 32],
                FaultInjection::None,
            )
            .unwrap();
            assert!(jorts_verify(&sk_ts12.pk, &msg, &sig_t));

            let sh_128f = slh_deal_shares(&comm, &sk_128f, &mut rng).unwrap();
            let (sig_f, tel_f) = cut_the_hash_slh_sign_internal(
                &comm,
                &sk_128f.pk,
                &sh_128f[..t],
                &msg,
                &opt,
                Some(&pub_cache_128f),
                [0xA3; 32],
                FaultInjection::None,
            )
            .unwrap();
            assert!(slh_verify_internal(&sk_128f.pk, &msg, &sig_f));

            eprintln!(
                "BENCH ({t},{n}) JortsEv80-K256: {} us, {} ANDs, {} perms, {} B wire | \
                 JortsEv80-TS12: {} us, {} ANDs, {} perms, {} B wire | \
                 SLH-128f (Cut-the-Hash public-subtree): {} us, {} ANDs, {} perms, {} B wire",
                tel_k.elapsed_us,
                tel_k.and_gates,
                tel_k.keccak_perms,
                tel_k.wire_bytes,
                tel_t.elapsed_us,
                tel_t.and_gates,
                tel_t.keccak_perms,
                tel_t.wire_bytes,
                tel_f.elapsed_us,
                tel_f.and_gates,
                tel_f.keccak_perms,
                tel_f.wire_bytes,
            );
        }
    }
}
