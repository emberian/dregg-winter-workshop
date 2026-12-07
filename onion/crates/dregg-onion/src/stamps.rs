// SPDX-License-Identifier: Apache-2.0 OR MIT
//! `DRGSTMP1`: Relay-bound blinded `$DREGG` bandwidth micro-stamps.
//!
//! ## Cryptographic Design
//! - **ROS-Immune 1-Round Blind Signatures (RFC 9474 Chaumian Blind RSA-2048, `e = 65537`):**
//!   Immune to concurrent ROS attacks that break naive 2-round blind Schnorr over elliptic curves.
//!   Each stamp is `288 B` (`32 B` nonce + `256 B` signature) and verifies in pure zero-unsafe
//!   CIOS Montgomery arithmetic (`17` squarings + `1` multiplication, zero heap allocations).
//! - **Blind Relay-Binding (Zero Cross-Relay Double-Spend, Zero Inter-Relay Gossip, Zero Mint Leak):**
//!   The client encodes the target `relay_id`, `epoch`, and `tier` inside the full-domain hash input
//!   *before* blinding:
//!   `"DRGSTMP1/BLIND_BANDWIDTH_STAMP/v1" || epoch_le8 || relay_id_le4 || tier_u8 || nonce_32`.
//!   The mint signs under a distinct epoch key per tier and learns `0` bits about `relay_id`, `tier` or
//!   `nonce`. Because blinding hides `tier` from the mint, the tier a stamp is worth is fixed by the KEY
//!   that signed it, not by the `tier` byte the client chose: [`TierMintKeys`] holds one key per tier and
//!   refuses a modulus shared between tiers, and the verifier checks each stamp only under the key of
//!   the tier it is being spent as.
//!   Each relay checks `msg.epoch == cur_epoch && msg.relay_id == self.id` and inserts `nonce` into its
//!   local [`ExactNullifierTable`].
//! - **Two Spend Modes:**
//!   - **Mode A ([`EpochPass`]):** Verified once during 1-RTT Sphinx circuit setup, authorizing up to
//!     `authorized_ticks` sealed inside `FS_i` (`0` asymmetric ops on steady-state conveyor ticks).
//!   - **Mode B ([`BlindStamp`]):** Stateless per-packet stamp attached inside an onion layer for
//!     single-shot dead-drop PIR pickups or ad-hoc droplets.

use std::fmt;

use num_bigint_dig::traits::ModInverse;
use num_bigint_dig::BigUint;
use rand::rngs::OsRng;
use rand::RngCore;
use rsa::traits::{PrivateKeyParts, PublicKeyParts};
use rsa::RsaPrivateKey;
use zeroize::Zeroize;

/// Canonical domain separation tag for `DRGSTMP1` Mode B full-domain hashing.
pub const STAMP_DST: &[u8] = b"DRGSTMP1/BLIND_BANDWIDTH_STAMP/v1";
/// Canonical domain separation tag for `DRGSTMP1` Mode A [`EpochPass`] full-domain hashing,
/// binding `authorized_ticks` directly into the signed blind-RSA message.
pub const EPOCH_PASS_DST: &[u8] = b"DRGSTMP1/EPOCH_PASS/v1";
/// RSA modulus bit length (`2048` bits = `32` `u64` limbs).
pub const RSA_BITS: usize = 2048;
/// RSA modulus byte length (`256 B`).
pub const RSA_MOD_BYTES: usize = RSA_BITS / 8;
/// Number of `u64` limbs in a 2048-bit integer (`32`).
pub const RSA_LIMBS: usize = RSA_BITS / 64;
/// Fixed public exponent `e = 65537 = 2^16 + 1`.
pub const RSA_PUBLIC_EXPONENT: u32 = 65537;
/// Serialized length of [`StampMsg`]: `8 + 4 + 1 + 32 = 45 B`.
pub const STAMP_MSG_BYTES: usize = 45;
/// Compact wire length of a [`BlindStamp`]: `32 B` nonce + `256 B` RSA-2048 signature = `288 B`.
pub const BLIND_STAMP_WIRE_BYTES: usize = 32 + RSA_MOD_BYTES;
/// Self-describing [`StampEnvelope`] wire length: `45 B` msg + `256 B` sig = `301 B`.
pub const STAMP_ENVELOPE_WIRE_BYTES: usize = STAMP_MSG_BYTES + RSA_MOD_BYTES;
/// Wire length of an [`EpochPass`]: `301 B` envelope + `4 B` authorized_ticks = `305 B`.
pub const EPOCH_PASS_WIRE_BYTES: usize = STAMP_ENVELOPE_WIRE_BYTES + 4;
/// Default relay-enforced denomination ceiling for one Mode A [`EpochPass`] signature.
///
/// Each Mode A [`StampTier`] maps deterministically to a fixed denomination via
/// [`StampTier::max_authorized_ticks`] and is signed under its own distinct RSA-2048 modulus in
/// [`TierMintKeys`], so a client can never blind an arbitrary denomination against a cheaper key.
pub const DEFAULT_MAX_EPOCH_PASS_TICKS: u32 = 4096;
/// Fixed tick denomination of [`StampTier::ConveyorEpochPassShort`].
pub const SHORT_EPOCH_PASS_TICKS: u32 = 64;
/// Fixed tick denomination of [`StampTier::ConveyorEpochPassMedium`].
pub const MEDIUM_EPOCH_PASS_TICKS: u32 = 512;

/// Bandwidth stamp service tier bound into the blinded message.
///
/// Each tier is signed by a distinct epoch RSA-2048 key in [`TierMintKeys`] so blinding cannot
/// escalate a cheaper tier into a higher-denomination epoch pass.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum StampTier {
    /// Mode A: full epoch pass (`4096` ticks) verified once during 1-RTT Sphinx setup.
    ConveyorEpochPass = 1,
    /// Mode B: stateless single-packet stamp for `dragon_dead_drop` PIR pickup or post.
    StatelessDeadDropPir = 2,
    /// Mode B: stateless single-packet stamp for ad-hoc coded droplet transport.
    StatelessDroplet = 3,
    /// Mode A: short epoch pass (`64` ticks), priced under its own distinct mint RSA key.
    ConveyorEpochPassShort = 4,
    /// Mode A: medium epoch pass (`512` ticks), priced under its own distinct mint RSA key.
    ConveyorEpochPassMedium = 5,
}

impl StampTier {
    /// Total number of distinct service tiers.
    pub const COUNT: usize = 5;

    pub fn from_u8(v: u8) -> Result<Self, StampError> {
        match v {
            1 => Ok(Self::ConveyorEpochPass),
            2 => Ok(Self::StatelessDeadDropPir),
            3 => Ok(Self::StatelessDroplet),
            4 => Ok(Self::ConveyorEpochPassShort),
            5 => Ok(Self::ConveyorEpochPassMedium),
            _ => Err(StampError::InvalidTier(v)),
        }
    }

    /// Canonical tick denomination authorized by one Mode A [`EpochPass`] signed under this tier's
    /// dedicated mint key, or `None` for Mode B stateless single-packet tiers.
    pub const fn max_authorized_ticks(self) -> Option<u32> {
        match self {
            Self::ConveyorEpochPass => Some(DEFAULT_MAX_EPOCH_PASS_TICKS),
            Self::ConveyorEpochPassShort => Some(SHORT_EPOCH_PASS_TICKS),
            Self::ConveyorEpochPassMedium => Some(MEDIUM_EPOCH_PASS_TICKS),
            Self::StatelessDeadDropPir | Self::StatelessDroplet => None,
        }
    }

    /// Returns `true` if this tier is a Mode A [`EpochPass`] denomination.
    pub const fn is_epoch_pass(self) -> bool {
        self.max_authorized_ticks().is_some()
    }
}

/// Errors produced by `DRGSTMP1` minting, unblinding, verification, or nullifier checking.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StampError {
    InvalidWireLength { have: usize, want: usize },
    InvalidTier(u8),
    NonCanonicalInteger,
    WrongEpoch { have: u64, want: u64 },
    WrongRelay { have: u32, want: u32 },
    WrongTier { have: u8, want: u8 },
    InvalidSignature,
    DoubleSpend,
    TickCapExceeded { requested: u32, authorized: u32 },
    NullifierTableFull,
    BadPublicKey(&'static str),
    /// The verifier holds no mint key for this tier, so no stamp of this tier can be accepted.
    NoMintKeyForTier(u8),
    /// The same RSA modulus was offered for two tiers; blinding hides the tier from the mint, so a
    /// shared key would let a stamp bought at one tier's price be spent as any other tier.
    MintKeySharedAcrossTiers { first: u8, second: u8 },
}

impl fmt::Display for StampError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

impl std::error::Error for StampError {}

/// Pre-blinded relay-bound message:
/// `"DRGSTMP1/BLIND_BANDWIDTH_STAMP/v1" || epoch_le8 || relay_id_le4 || tier_u8 || nonce_32`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct StampMsg {
    pub epoch: u64,
    pub relay_id: u32,
    pub tier: u8,
    pub nonce: [u8; 32],
}

impl StampMsg {
    /// Construct a fresh stamp message with an OS-random 256-bit nonce.
    pub fn random(epoch: u64, relay_id: u32, tier: StampTier) -> Self {
        let mut nonce = [0u8; 32];
        OsRng.fill_bytes(&mut nonce);
        Self {
            epoch,
            relay_id,
            tier: tier as u8,
            nonce,
        }
    }

    /// Construct a stamp message with a caller-supplied 256-bit nonce.
    pub fn with_nonce(epoch: u64, relay_id: u32, tier: StampTier, nonce: [u8; 32]) -> Self {
        Self {
            epoch,
            relay_id,
            tier: tier as u8,
            nonce,
        }
    }

    /// Canonical 45-byte wire encoding: `epoch_le8 || relay_id_le4 || tier_u8 || nonce_32`.
    pub fn to_bytes(&self) -> [u8; STAMP_MSG_BYTES] {
        let mut b = [0u8; STAMP_MSG_BYTES];
        b[0..8].copy_from_slice(&self.epoch.to_le_bytes());
        b[8..12].copy_from_slice(&self.relay_id.to_le_bytes());
        b[12] = self.tier;
        b[13..45].copy_from_slice(&self.nonce);
        b
    }

    pub fn from_bytes(b: &[u8]) -> Result<Self, StampError> {
        if b.len() != STAMP_MSG_BYTES {
            return Err(StampError::InvalidWireLength {
                have: b.len(),
                want: STAMP_MSG_BYTES,
            });
        }
        let tier = b[12];
        let _ = StampTier::from_u8(tier)?;
        let mut nonce = [0u8; 32];
        nonce.copy_from_slice(&b[13..45]);
        Ok(Self {
            epoch: u64::from_le_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]]),
            relay_id: u32::from_le_bytes([b[8], b[9], b[10], b[11]]),
            tier,
            nonce,
        })
    }

    /// Full-domain hash `BLAKE3_XOF(STAMP_DST || msg)` mapped into canonical odd `Z_N^*`
    /// (`top bit = 0` so strictly `< N` for any 2048-bit RSA modulus whose top bit is `1`).
    pub fn fdh_bytes_be(&self) -> [u8; RSA_MOD_BYTES] {
        let mut h = blake3::Hasher::new();
        h.update(STAMP_DST);
        h.update(&self.to_bytes());
        let mut out = [0u8; RSA_MOD_BYTES];
        h.finalize_xof().fill(&mut out);
        out[0] &= 0x7f;
        out[RSA_MOD_BYTES - 1] |= 1;
        out
    }

    /// Full-domain hash directly as 32 little-endian `u64` limbs for zero-alloc CIOS verification.
    #[inline]
    pub fn fdh_limbs(&self) -> [u64; RSA_LIMBS] {
        bytes_be_to_limbs(&self.fdh_bytes_be())
    }

    /// Domain-separated full-domain hash for Mode A [`EpochPass`], binding `authorized_ticks`
    /// directly inside the signed blind-RSA message:
    /// `"DRGSTMP1/EPOCH_PASS/v1" || msg_bytes || authorized_ticks_le4`.
    pub fn fdh_epoch_pass_bytes_be(&self, authorized_ticks: u32) -> [u8; RSA_MOD_BYTES] {
        let mut h = blake3::Hasher::new();
        h.update(EPOCH_PASS_DST);
        h.update(&self.to_bytes());
        h.update(&authorized_ticks.to_le_bytes());
        let mut out = [0u8; RSA_MOD_BYTES];
        h.finalize_xof().fill(&mut out);
        out[0] &= 0x7f;
        out[RSA_MOD_BYTES - 1] |= 1;
        out
    }

    /// Mode A [`EpochPass`] full-domain hash directly as 32 little-endian `u64` limbs.
    #[inline]
    pub fn fdh_epoch_pass_limbs(&self, authorized_ticks: u32) -> [u64; RSA_LIMBS] {
        bytes_be_to_limbs(&self.fdh_epoch_pass_bytes_be(authorized_ticks))
    }
}

/// Compact `288 B` wire stamp (`nonce[32] || sig_be[256]`) when `(epoch, relay_id, tier)` are fixed
/// by the surrounding relay/session context.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BlindStamp {
    pub nonce: [u8; 32],
    pub sig: [u8; RSA_MOD_BYTES],
}

impl BlindStamp {
    pub fn to_bytes(&self) -> [u8; BLIND_STAMP_WIRE_BYTES] {
        let mut out = [0u8; BLIND_STAMP_WIRE_BYTES];
        out[0..32].copy_from_slice(&self.nonce);
        out[32..].copy_from_slice(&self.sig);
        out
    }

    pub fn from_bytes(b: &[u8]) -> Result<Self, StampError> {
        if b.len() != BLIND_STAMP_WIRE_BYTES {
            return Err(StampError::InvalidWireLength {
                have: b.len(),
                want: BLIND_STAMP_WIRE_BYTES,
            });
        }
        let mut nonce = [0u8; 32];
        nonce.copy_from_slice(&b[0..32]);
        let mut sig = [0u8; RSA_MOD_BYTES];
        sig.copy_from_slice(&b[32..]);
        Ok(Self { nonce, sig })
    }
}

/// Self-describing stamp carrying both its relay-bound message and 256-byte RSA-2048 signature.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StampEnvelope {
    pub msg: StampMsg,
    pub sig: [u8; RSA_MOD_BYTES],
}

impl StampEnvelope {
    pub fn to_compact(&self) -> BlindStamp {
        BlindStamp {
            nonce: self.msg.nonce,
            sig: self.sig,
        }
    }

    pub fn to_bytes(&self) -> [u8; STAMP_ENVELOPE_WIRE_BYTES] {
        let mut out = [0u8; STAMP_ENVELOPE_WIRE_BYTES];
        out[..STAMP_MSG_BYTES].copy_from_slice(&self.msg.to_bytes());
        out[STAMP_MSG_BYTES..].copy_from_slice(&self.sig);
        out
    }

    pub fn from_bytes(b: &[u8]) -> Result<Self, StampError> {
        if b.len() != STAMP_ENVELOPE_WIRE_BYTES {
            return Err(StampError::InvalidWireLength {
                have: b.len(),
                want: STAMP_ENVELOPE_WIRE_BYTES,
            });
        }
        let msg = StampMsg::from_bytes(&b[..STAMP_MSG_BYTES])?;
        let mut sig = [0u8; RSA_MOD_BYTES];
        sig.copy_from_slice(&b[STAMP_MSG_BYTES..]);
        Ok(Self { msg, sig })
    }
}

/// Mode A Conveyor Epoch Pass: verified once at 1-RTT Sphinx setup to authorize `authorized_ticks`
/// sealed into `FS_i` (`t_end - t_start <= authorized_ticks`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EpochPass {
    pub envelope: StampEnvelope,
    pub authorized_ticks: u32,
}

impl EpochPass {
    pub fn to_bytes(&self) -> [u8; EPOCH_PASS_WIRE_BYTES] {
        let mut out = [0u8; EPOCH_PASS_WIRE_BYTES];
        out[..STAMP_ENVELOPE_WIRE_BYTES].copy_from_slice(&self.envelope.to_bytes());
        out[STAMP_ENVELOPE_WIRE_BYTES..].copy_from_slice(&self.authorized_ticks.to_le_bytes());
        out
    }

    pub fn from_bytes(b: &[u8]) -> Result<Self, StampError> {
        if b.len() != EPOCH_PASS_WIRE_BYTES {
            return Err(StampError::InvalidWireLength {
                have: b.len(),
                want: EPOCH_PASS_WIRE_BYTES,
            });
        }
        let envelope = StampEnvelope::from_bytes(&b[..STAMP_ENVELOPE_WIRE_BYTES])?;
        let t = &b[STAMP_ENVELOPE_WIRE_BYTES..];
        let authorized_ticks = u32::from_le_bytes([t[0], t[1], t[2], t[3]]);
        let tier = StampTier::from_u8(envelope.msg.tier)?;
        let expected_ticks = tier.max_authorized_ticks().ok_or(StampError::WrongTier {
            have: envelope.msg.tier,
            want: StampTier::ConveyorEpochPass as u8,
        })?;
        if authorized_ticks != expected_ticks {
            return Err(StampError::TickCapExceeded {
                requested: authorized_ticks,
                authorized: expected_ticks,
            });
        }
        Ok(Self {
            envelope,
            authorized_ticks,
        })
    }
}

// ============================================================================
// Pure-Rust Zero-Unsafe CIOS Montgomery Arithmetic (2048-bit, 32 x u64 limbs)
// ============================================================================

/// Compute `-n0^{-1} mod 2^64` via Newton-Raphson lifting (requires odd `n0`).
#[inline]
const fn n0_inv_neg(n0: u64) -> u64 {
    let mut inv = n0;
    let mut i = 0;
    while i < 6 {
        inv = inv.wrapping_mul(2u64.wrapping_sub(n0.wrapping_mul(inv)));
        i += 1;
    }
    inv.wrapping_neg()
}

/// Convert a 256-byte big-endian unsigned integer into 32 little-endian `u64` limbs.
#[inline]
pub fn bytes_be_to_limbs(bytes: &[u8; RSA_MOD_BYTES]) -> [u64; RSA_LIMBS] {
    let mut limbs = [0u64; RSA_LIMBS];
    for i in 0..RSA_LIMBS {
        let off = (RSA_LIMBS - 1 - i) * 8;
        limbs[i] = u64::from_be_bytes([
            bytes[off],
            bytes[off + 1],
            bytes[off + 2],
            bytes[off + 3],
            bytes[off + 4],
            bytes[off + 5],
            bytes[off + 6],
            bytes[off + 7],
        ]);
    }
    limbs
}

/// Convert 32 little-endian `u64` limbs into a 256-byte big-endian unsigned integer.
#[inline]
pub fn limbs_to_bytes_be(limbs: &[u64; RSA_LIMBS]) -> [u8; RSA_MOD_BYTES] {
    let mut out = [0u8; RSA_MOD_BYTES];
    for i in 0..RSA_LIMBS {
        let off = (RSA_LIMBS - 1 - i) * 8;
        out[off..off + 8].copy_from_slice(&limbs[i].to_be_bytes());
    }
    out
}

fn biguint_to_bytes_be(x: &BigUint) -> Result<[u8; RSA_MOD_BYTES], StampError> {
    let raw = x.to_bytes_be();
    if raw.len() > RSA_MOD_BYTES {
        return Err(StampError::NonCanonicalInteger);
    }
    let mut out = [0u8; RSA_MOD_BYTES];
    out[RSA_MOD_BYTES - raw.len()..].copy_from_slice(&raw);
    Ok(out)
}

#[inline(always)]
fn ge_limbs(a: &[u64; RSA_LIMBS], b: &[u64; RSA_LIMBS]) -> bool {
    for i in (0..RSA_LIMBS).rev() {
        if a[i] != b[i] {
            return a[i] > b[i];
        }
    }
    true
}

#[inline(always)]
fn is_zero_limbs(a: &[u64; RSA_LIMBS]) -> bool {
    let mut acc = 0u64;
    for &w in a {
        acc |= w;
    }
    acc == 0
}

#[inline(always)]
fn sub_assign_limbs(a: &mut [u64; RSA_LIMBS], b: &[u64; RSA_LIMBS]) {
    let mut borrow = false;
    for i in 0..RSA_LIMBS {
        let (d1, b1) = a[i].overflowing_sub(b[i]);
        let (d2, b2) = d1.overflowing_sub(borrow as u64);
        a[i] = d2;
        borrow = b1 | b2;
    }
}

/// Single-limb multiply-add with single-`u64` carry: `(acc + a * b + carry) -> (lo, hi)`.
/// Exact because `(2^64 - 1) + (2^64 - 1)^2 + (2^64 - 1) = 2^128 - 1`.
#[inline(always)]
fn mac_u64(acc: u64, a: u64, b: u64, carry: u64) -> (u64, u64) {
    let p = (acc as u128)
        .wrapping_add((a as u128).wrapping_mul(b as u128))
        .wrapping_add(carry as u128);
    (p as u64, (p >> 64) as u64)
}

/// Exact CIOS Montgomery multiplication: returns `a * b * R^{-1} mod n` (`R = 2^{2048}`).
#[inline(always)]
fn mont_mul(
    a: &[u64; RSA_LIMBS],
    b: &[u64; RSA_LIMBS],
    n: &[u64; RSA_LIMBS],
    n0_prime: u64,
) -> [u64; RSA_LIMBS] {
    let mut t = [0u64; RSA_LIMBS];
    let mut t_hi = 0u64;

    for &ai in a {
        let mut carry = 0u64;
        for (tj, &bj) in t.iter_mut().zip(b.iter()) {
            let (lo, hi) = mac_u64(*tj, ai, bj, carry);
            *tj = lo;
            carry = hi;
        }
        let (sum, ov1) = t_hi.overflowing_add(carry);
        t_hi = sum;
        let t_hi2 = ov1 as u64;

        let m = t[0].wrapping_mul(n0_prime);
        let (_, mut c2) = mac_u64(t[0], m, n[0], 0);
        for j in 1..RSA_LIMBS {
            let (lo, hi) = mac_u64(t[j], m, n[j], c2);
            t[j - 1] = lo;
            c2 = hi;
        }
        let (sum2, ov2) = t_hi.overflowing_add(c2);
        t[RSA_LIMBS - 1] = sum2;
        t_hi = t_hi2.wrapping_add(ov2 as u64);
    }

    if t_hi != 0 || ge_limbs(&t, n) {
        sub_assign_limbs(&mut t, n);
    }
    t
}

/// Montgomery reduction of a 4096-bit product `u < n * R` into `u * R^{-1} mod n`.
#[inline(always)]
fn mont_reduce_wide(
    mut u: [u64; 2 * RSA_LIMBS],
    n: &[u64; RSA_LIMBS],
    n0_prime: u64,
) -> [u64; RSA_LIMBS] {
    let mut u_top = 0u64;
    for i in 0..RSA_LIMBS {
        let m = u[i].wrapping_mul(n0_prime);
        let (_, mut c) = mac_u64(u[i], m, n[0], 0);
        let row = &mut u[i + 1..i + RSA_LIMBS];
        for (uj, &nj) in row.iter_mut().zip(&n[1..]) {
            let (lo, hi) = mac_u64(*uj, m, nj, c);
            *uj = lo;
            c = hi;
        }
        let (s, mut ov) = u[i + RSA_LIMBS].overflowing_add(c);
        u[i + RSA_LIMBS] = s;
        for w in &mut u[i + RSA_LIMBS + 1..] {
            if !ov {
                break;
            }
            let (s2, ov2) = w.overflowing_add(1);
            *w = s2;
            ov = ov2;
        }
        if ov {
            u_top = u_top.wrapping_add(1);
        }
    }
    let mut out = [0u64; RSA_LIMBS];
    out.copy_from_slice(&u[RSA_LIMBS..]);
    if u_top != 0 || ge_limbs(&out, n) {
        sub_assign_limbs(&mut out, n);
    }
    out
}

/// Dedicated symmetric Montgomery squaring: returns `a^2 * R^{-1} mod n` (`496 + 32` mul vs `1024`).
#[inline(always)]
fn mont_sqr(a: &[u64; RSA_LIMBS], n: &[u64; RSA_LIMBS], n0_prime: u64) -> [u64; RSA_LIMBS] {
    let mut u = [0u64; 2 * RSA_LIMBS];
    // 1. Accumulate strictly upper-triangular cross terms a[i] * a[j] (j > i).
    for i in 0..RSA_LIMBS - 1 {
        let ai = a[i];
        let mut carry = 0u64;
        let dst = &mut u[2 * i + 1..i + RSA_LIMBS];
        for (uj, &aj) in dst.iter_mut().zip(&a[i + 1..]) {
            let (lo, hi) = mac_u64(*uj, ai, aj, carry);
            *uj = lo;
            carry = hi;
        }
        u[i + RSA_LIMBS] = carry;
    }
    // 2. Double all cross terms by shifting `u` left by 1 bit.
    let mut bit = 0u64;
    for w in &mut u {
        let next_bit = *w >> 63;
        *w = (*w << 1) | bit;
        bit = next_bit;
    }
    // 3. Add diagonal squares a[i]^2 at limb positions 2*i and 2*i + 1.
    let mut carry = 0u64;
    for (pair, &ai) in u.chunks_exact_mut(2).zip(a.iter()) {
        let sq = (ai as u128).wrapping_mul(ai as u128);
        let (s0, c0) = pair[0].overflowing_add(sq as u64);
        let (s1, c1) = s0.overflowing_add(carry);
        pair[0] = s1;
        let carry_mid = (c0 as u64).wrapping_add(c1 as u64);
        let (h0, hc0) = pair[1].overflowing_add((sq >> 64) as u64);
        let (h1, hc1) = h0.overflowing_add(carry_mid);
        pair[1] = h1;
        carry = (hc0 as u64).wrapping_add(hc1 as u64);
    }
    mont_reduce_wide(u, n, n0_prime)
}

/// Montgomery un-scaling: returns `x * R^{-1} mod n` in 1024 limb muls (half of `mont_mul(x, 1)`).
#[inline(always)]
fn mont_reduce(x: &[u64; RSA_LIMBS], n: &[u64; RSA_LIMBS], n0_prime: u64) -> [u64; RSA_LIMBS] {
    let mut t = *x;
    let mut t_hi = 0u64;
    for _ in 0..RSA_LIMBS {
        let m = t[0].wrapping_mul(n0_prime);
        let (_, mut c) = mac_u64(t[0], m, n[0], 0);
        for j in 1..RSA_LIMBS {
            let (lo, hi) = mac_u64(t[j], m, n[j], c);
            t[j - 1] = lo;
            c = hi;
        }
        let (sum, ov) = t_hi.overflowing_add(c);
        t[RSA_LIMBS - 1] = sum;
        t_hi = ov as u64;
    }
    if t_hi != 0 || ge_limbs(&t, n) {
        sub_assign_limbs(&mut t, n);
    }
    t
}

/// Compute `x^{65537} mod n` in pure-Rust Montgomery arithmetic (`16` symmetric squarings + `1` mul + reduce).
#[inline]
fn rsa_pow_65537_mont(
    x: &[u64; RSA_LIMBS],
    n: &[u64; RSA_LIMBS],
    r2: &[u64; RSA_LIMBS],
    n0_prime: u64,
) -> [u64; RSA_LIMBS] {
    let x_m = mont_mul(x, r2, n, n0_prime);
    let mut acc = x_m;
    for _ in 0..16 {
        acc = mont_sqr(&acc, n, n0_prime);
    }
    acc = mont_mul(&acc, &x_m, n, n0_prime);
    mont_reduce(&acc, n, n0_prime)
}

/// Compute `(a * b) mod n` in CIOS Montgomery arithmetic for canonical `a, b < n`.
#[inline]
fn mont_product_mod(
    a: &[u64; RSA_LIMBS],
    b: &[u64; RSA_LIMBS],
    n: &[u64; RSA_LIMBS],
    r2: &[u64; RSA_LIMBS],
    n0_prime: u64,
) -> [u64; RSA_LIMBS] {
    let am = mont_mul(a, r2, n, n0_prime);
    mont_mul(&am, b, n, n0_prime)
}

// ============================================================================
// Blind RSA-2048 Public Key, Client Blinding State & Mint
// ============================================================================

/// Public verification key for a `DRGSTMP1` epoch mint (`e = 65537`, 2048-bit modulus).
/// Holds precomputed CIOS Montgomery constants so relay verification allocates zero heap memory.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BlindRsaPublicKey {
    n_bytes: [u8; RSA_MOD_BYTES],
    n: [u64; RSA_LIMBS],
    r2: [u64; RSA_LIMBS],
    n0_prime: u64,
}

impl BlindRsaPublicKey {
    /// Construct from a 256-byte big-endian RSA-2048 modulus (top bit set, odd).
    pub fn from_modulus_be(n_bytes: [u8; RSA_MOD_BYTES]) -> Result<Self, StampError> {
        if (n_bytes[0] & 0x80) == 0 {
            return Err(StampError::BadPublicKey("RSA-2048 modulus must have MSB set"));
        }
        if (n_bytes[RSA_MOD_BYTES - 1] & 1) == 0 {
            return Err(StampError::BadPublicKey("RSA-2048 modulus must be odd"));
        }
        let n = bytes_be_to_limbs(&n_bytes);
        let n_big = BigUint::from_bytes_be(&n_bytes);
        let r2_big = (BigUint::from(1u32) << (2 * RSA_BITS)) % &n_big;
        let r2_bytes = biguint_to_bytes_be(&r2_big)?;
        let r2 = bytes_be_to_limbs(&r2_bytes);
        let n0_prime = n0_inv_neg(n[0]);
        Ok(Self {
            n_bytes,
            n,
            r2,
            n0_prime,
        })
    }

    pub fn modulus_be(&self) -> &[u8; RSA_MOD_BYTES] {
        &self.n_bytes
    }

    fn blind_fdh_limbs(&self, m_limbs: &[u64; RSA_LIMBS]) -> ([u8; RSA_MOD_BYTES], BlindFactor) {
        let n_big = BigUint::from_bytes_be(&self.n_bytes);
        let mut r_bytes = [0u8; RSA_MOD_BYTES];
        let (mut r_limbs, r_inv_limbs) = loop {
            OsRng.fill_bytes(&mut r_bytes);
            r_bytes[0] &= 0x7f;
            r_bytes[RSA_MOD_BYTES - 1] |= 1;
            let cand = BigUint::from_bytes_be(&r_bytes);
            if cand > BigUint::from(1u32) && cand < n_big {
                if let Some(inv) = cand.mod_inverse(&n_big) {
                    if let Some(inv_u) = inv.to_biguint() {
                        if let Ok(inv_bytes) = biguint_to_bytes_be(&inv_u) {
                            break (bytes_be_to_limbs(&r_bytes), bytes_be_to_limbs(&inv_bytes));
                        }
                    }
                }
            }
        };
        r_bytes.zeroize();
        let r_e = rsa_pow_65537_mont(&r_limbs, &self.n, &self.r2, self.n0_prime);
        r_limbs.zeroize();
        let m_blind = mont_product_mod(m_limbs, &r_e, &self.n, &self.r2, self.n0_prime);
        (limbs_to_bytes_be(&m_blind), BlindFactor { r_inv: r_inv_limbs })
    }

    #[inline]
    fn verify_fdh_limbs(&self, expected: &[u64; RSA_LIMBS], sig_be: &[u8; RSA_MOD_BYTES]) -> bool {
        let sig_limbs = bytes_be_to_limbs(sig_be);
        if is_zero_limbs(&sig_limbs) || ge_limbs(&sig_limbs, &self.n) {
            return false;
        }
        let recovered = rsa_pow_65537_mont(&sig_limbs, &self.n, &self.r2, self.n0_prime);
        // Constant-time limb comparison.
        let mut diff = 0u64;
        for i in 0..RSA_LIMBS {
            diff |= recovered[i] ^ expected[i];
        }
        diff == 0
    }

    /// Blind `msg` for minting: returns `(blinded_msg_be, BlindFactor)`.
    /// The mint observes only `blinded_msg_be`, which is uniformly random in `Z_N^*` and reveals
    /// `0` bits about `msg.relay_id`, `msg.epoch`, `msg.tier`, or `msg.nonce`.
    pub fn client_blind(&self, msg: &StampMsg) -> ([u8; RSA_MOD_BYTES], BlindFactor) {
        self.blind_fdh_limbs(&msg.fdh_limbs())
    }

    /// Blind a Mode A [`EpochPass`] message, deriving `authorized_ticks` deterministically from
    /// `msg.tier`'s [`StampTier::max_authorized_ticks`] so the client cannot choose an arbitrary
    /// denomination under this tier's mint key.
    pub fn client_blind_epoch_pass(
        &self,
        msg: &StampMsg,
    ) -> Result<([u8; RSA_MOD_BYTES], BlindFactor), StampError> {
        let tier = StampTier::from_u8(msg.tier)?;
        let authorized_ticks = tier.max_authorized_ticks().ok_or(StampError::WrongTier {
            have: msg.tier,
            want: StampTier::ConveyorEpochPass as u8,
        })?;
        Ok(self.blind_fdh_limbs(&msg.fdh_epoch_pass_limbs(authorized_ticks)))
    }

    /// Unblind the mint's blind signature `s_blind` and verify the resulting stamp before returning.
    pub fn client_unblind(
        &self,
        msg: &StampMsg,
        s_blind_be: &[u8; RSA_MOD_BYTES],
        factor: &BlindFactor,
    ) -> Result<StampEnvelope, StampError> {
        let s_blind = bytes_be_to_limbs(s_blind_be);
        if is_zero_limbs(&s_blind) || ge_limbs(&s_blind, &self.n) {
            return Err(StampError::NonCanonicalInteger);
        }
        let sig_limbs = mont_product_mod(&s_blind, &factor.r_inv, &self.n, &self.r2, self.n0_prime);
        let sig = limbs_to_bytes_be(&sig_limbs);
        if !self.verify_signature(msg, &sig) {
            return Err(StampError::InvalidSignature);
        }
        Ok(StampEnvelope { msg: *msg, sig })
    }

    /// Unblind and verify a Mode A [`EpochPass`], deriving `authorized_ticks` deterministically
    /// from `msg.tier`'s [`StampTier::max_authorized_ticks`].
    pub fn client_unblind_epoch_pass(
        &self,
        msg: &StampMsg,
        s_blind_be: &[u8; RSA_MOD_BYTES],
        factor: &BlindFactor,
    ) -> Result<EpochPass, StampError> {
        let tier = StampTier::from_u8(msg.tier)?;
        let authorized_ticks = tier.max_authorized_ticks().ok_or(StampError::WrongTier {
            have: msg.tier,
            want: StampTier::ConveyorEpochPass as u8,
        })?;
        let s_blind = bytes_be_to_limbs(s_blind_be);
        if is_zero_limbs(&s_blind) || ge_limbs(&s_blind, &self.n) {
            return Err(StampError::NonCanonicalInteger);
        }
        let sig_limbs = mont_product_mod(&s_blind, &factor.r_inv, &self.n, &self.r2, self.n0_prime);
        let sig = limbs_to_bytes_be(&sig_limbs);
        let pass = EpochPass {
            envelope: StampEnvelope { msg: *msg, sig },
            authorized_ticks,
        };
        if !self.verify_epoch_pass_signature(&pass) {
            return Err(StampError::InvalidSignature);
        }
        Ok(pass)
    }

    /// Pure-Rust zero-unsafe CIOS Montgomery RSA-2048 verification (`sig^{65537} mod N == FDH(msg)`).
    /// Rejects non-canonical signatures (`sig == 0 || sig >= N`).
    #[inline]
    pub fn verify_signature(&self, msg: &StampMsg, sig_be: &[u8; RSA_MOD_BYTES]) -> bool {
        self.verify_fdh_limbs(&msg.fdh_limbs(), sig_be)
    }

    /// Pure-Rust zero-unsafe CIOS Montgomery RSA-2048 verification for a Mode A [`EpochPass`],
    /// checking that `pass.authorized_ticks` matches its [`StampTier::max_authorized_ticks`] and
    /// `sig^{65537} mod N == FDH_EPOCH_PASS(msg, authorized_ticks)`.
    #[inline]
    pub fn verify_epoch_pass_signature(&self, pass: &EpochPass) -> bool {
        let Ok(tier) = StampTier::from_u8(pass.envelope.msg.tier) else {
            return false;
        };
        let Some(expected_ticks) = tier.max_authorized_ticks() else {
            return false;
        };
        if pass.authorized_ticks != expected_ticks {
            return false;
        }
        self.verify_fdh_limbs(
            &pass.envelope.msg.fdh_epoch_pass_limbs(expected_ticks),
            &pass.envelope.sig,
        )
    }
}

/// Client-side unblinding secret `r^{-1} mod N`, zeroized on drop.
#[derive(Clone)]
pub struct BlindFactor {
    r_inv: [u64; RSA_LIMBS],
}

impl Drop for BlindFactor {
    fn drop(&mut self) {
        self.r_inv.zeroize();
    }
}

/// Epoch Blind RSA-2048 Mint (`e = 65537`, exact CRT blind signing).
pub struct BlindRsaMint {
    pub public: BlindRsaPublicKey,
    n: BigUint,
    p: BigUint,
    q: BigUint,
    dp: BigUint,
    dq: BigUint,
    qinv: BigUint,
}

impl BlindRsaMint {
    /// Fallible fresh 2048-bit RSA mint keypair generation (`e = 65537`).
    pub fn try_keygen() -> Result<Self, StampError> {
        let mut rng = OsRng;
        let priv_key = RsaPrivateKey::new(&mut rng, RSA_BITS)
            .map_err(|_| StampError::BadPublicKey("RSA-2048 keygen failed"))?;
        Self::from_private_key(&priv_key)
    }

    /// Generate a fresh 2048-bit RSA mint keypair (`e = 65537`).
    pub fn keygen() -> Self {
        Self::try_keygen().expect("RSA-2048 keygen")
    }

    /// Deterministic keygen from a seed (for reproducible tests ONLY).
    pub fn keygen_from_seed(seed: [u8; 32]) -> Self {
        use rand::SeedableRng;
        let mut rng = rand::rngs::StdRng::from_seed(seed);
        let priv_key = RsaPrivateKey::new(&mut rng, RSA_BITS).expect("RSA-2048 seeded keygen");
        Self::from_private_key(&priv_key).expect("RSA-2048 seeded keygen")
    }

    fn from_private_key(priv_key: &RsaPrivateKey) -> Result<Self, StampError> {
        let n = priv_key.n().clone();
        if priv_key.e() != &BigUint::from(RSA_PUBLIC_EXPONENT) {
            return Err(StampError::BadPublicKey("RSA exponent must be 65537"));
        }
        let primes = priv_key.primes();
        if primes.len() < 2 {
            return Err(StampError::BadPublicKey("RSA key missing CRT primes"));
        }
        let p = primes[0].clone();
        let q = primes[1].clone();
        let d = priv_key.d();
        let one = BigUint::from(1u32);
        let dp = d % (&p - &one);
        let dq = d % (&q - &one);
        let qinv = q
            .clone()
            .mod_inverse(&p)
            .and_then(|v| v.to_biguint())
            .ok_or(StampError::BadPublicKey("q not invertible mod p"))?;
        let n_bytes = biguint_to_bytes_be(&n)?;
        let public = BlindRsaPublicKey::from_modulus_be(n_bytes)?;
        Ok(Self {
            public,
            n,
            p,
            q,
            dp,
            dq,
            qinv,
        })
    }

    pub fn public_key(&self) -> &BlindRsaPublicKey {
        &self.public
    }

    /// Blind-sign `m_blind` using base-blinded CRT (`(m_blind * r^e)^d * r^{-1} mod N`) followed
    /// by an RFC 9474 §4.3 post-sign verification (`s^e mod N == m_blind`).
    ///
    /// - Fresh per-invocation base blinding decorrelates CRT timing from the client-chosen input
    ///   (mitigating Brumley-Boneh CRT timing leakage).
    /// - Verifying `s^e mod N == m_blind` before returning aborts on any arithmetic fault
    ///   (mitigating Bellcore CRT fault factorization `gcd(s^e - m, N)`).
    /// - Rejects non-canonical inputs (`m_blind == 0 || m_blind >= N`).
    pub fn mint_blind_sign(
        &self,
        m_blind_be: &[u8; RSA_MOD_BYTES],
    ) -> Result<[u8; RSA_MOD_BYTES], StampError> {
        self.mint_blind_sign_inner(m_blind_be, false)
    }

    fn mint_blind_sign_inner(
        &self,
        m_blind_be: &[u8; RSA_MOD_BYTES],
        inject_crt_fault_for_test: bool,
    ) -> Result<[u8; RSA_MOD_BYTES], StampError> {
        let m_blind_limbs = bytes_be_to_limbs(m_blind_be);
        if is_zero_limbs(&m_blind_limbs) || ge_limbs(&m_blind_limbs, &self.public.n) {
            return Err(StampError::NonCanonicalInteger);
        }

        // Sample fresh invertible CSPRNG base blinder r in Z_N^* and compute m_masked = m * r^e mod N.
        let mut r_bytes = [0u8; RSA_MOD_BYTES];
        let (mut r_limbs, mut r_inv_limbs) = loop {
            OsRng.fill_bytes(&mut r_bytes);
            r_bytes[0] &= 0x7f;
            r_bytes[RSA_MOD_BYTES - 1] |= 1;
            let cand = BigUint::from_bytes_be(&r_bytes);
            if cand > BigUint::from(1u32) && cand < self.n {
                if let Some(inv) = cand.mod_inverse(&self.n) {
                    if let Some(inv_u) = inv.to_biguint() {
                        if let Ok(inv_bytes) = biguint_to_bytes_be(&inv_u) {
                            break (bytes_be_to_limbs(&r_bytes), bytes_be_to_limbs(&inv_bytes));
                        }
                    }
                }
            }
        };
        r_bytes.zeroize();

        let r_e = rsa_pow_65537_mont(
            &r_limbs,
            &self.public.n,
            &self.public.r2,
            self.public.n0_prime,
        );
        r_limbs.zeroize();

        let m_masked_limbs = mont_product_mod(
            &m_blind_limbs,
            &r_e,
            &self.public.n,
            &self.public.r2,
            self.public.n0_prime,
        );
        let m_masked = BigUint::from_bytes_be(&limbs_to_bytes_be(&m_masked_limbs));

        // CRT exponentiation strictly on the randomized masked base `m_masked`.
        let mut m1 = (&m_masked % &self.p).modpow(&self.dp, &self.p);
        let m2 = (&m_masked % &self.q).modpow(&self.dq, &self.q);
        if inject_crt_fault_for_test {
            m1 ^= BigUint::from(1u32);
        }
        let m2_mod_p = &m2 % &self.p;
        let diff = if m1 >= m2_mod_p {
            &m1 - &m2_mod_p
        } else {
            (&m1 + &self.p) - &m2_mod_p
        };
        let h = (&self.qinv * diff) % &self.p;
        let s_masked = m2 + h * &self.q;
        let s_masked_bytes = biguint_to_bytes_be(&s_masked)?;
        let s_masked_limbs = bytes_be_to_limbs(&s_masked_bytes);

        // Unblind `s = s_masked * r^{-1} mod N`.
        let s_blind_limbs = mont_product_mod(
            &s_masked_limbs,
            &r_inv_limbs,
            &self.public.n,
            &self.public.r2,
            self.public.n0_prime,
        );
        r_inv_limbs.zeroize();

        // Mandatory RFC 9474 §4.3 fault check: verify `s^e mod N == m_blind` before returning `s`.
        let recovered = rsa_pow_65537_mont(
            &s_blind_limbs,
            &self.public.n,
            &self.public.r2,
            self.public.n0_prime,
        );
        let mut mismatch = 0u64;
        for i in 0..RSA_LIMBS {
            mismatch |= recovered[i] ^ m_blind_limbs[i];
        }
        if mismatch != 0 || is_zero_limbs(&s_blind_limbs) || ge_limbs(&s_blind_limbs, &self.public.n)
        {
            return Err(StampError::InvalidSignature);
        }

        Ok(limbs_to_bytes_be(&s_blind_limbs))
    }

    /// Convenience helper for local tests/ceremonies: blind, mint-sign, and unblind one stamp.
    pub fn issue_blind_stamp(&self, msg: &StampMsg) -> Result<StampEnvelope, StampError> {
        let (blinded, factor) = self.public.client_blind(msg);
        let s_blind = self.mint_blind_sign(&blinded)?;
        self.public.client_unblind(msg, &s_blind, &factor)
    }

    /// Convenience helper for local tests/ceremonies: blind, mint-sign, and unblind one Mode A
    /// [`EpochPass`], deriving `authorized_ticks` deterministically from `msg.tier`.
    pub fn issue_epoch_pass(&self, msg: &StampMsg) -> Result<EpochPass, StampError> {
        let (blinded, factor) = self.public.client_blind_epoch_pass(msg)?;
        let s_blind = self.mint_blind_sign(&blinded)?;
        self.public.client_unblind_epoch_pass(msg, &s_blind, &factor)
    }
}

// ============================================================================
// Exact 256-Bit Open-Addressed Nullifier Table (0 Collisions, DoS-Hardened)
// ============================================================================

/// Exact open-addressed 256-bit spent-nullifier table (`0` false positives, `0` collisions).
///
/// Stores the full 256-bit nonce `[u8; 32]` in every slot (with an explicit flag for the all-zero
/// nonce) and computes the initial probe bucket with a per-table OS-random keyed BLAKE3 PRF so
/// adversarial nonce selection cannot induce linear-probing collisions or hash-flooding DoS.
#[derive(Clone)]
pub struct ExactNullifierTable {
    slots: Vec<[u8; 32]>,
    mask: usize,
    len: usize,
    max_capacity: usize,
    zero_present: bool,
    hash_key: [u8; 32],
}

impl ExactNullifierTable {
    /// Allocate a table with initial power-of-two capacity `>= initial_capacity` (minimum `64`),
    /// allowed to grow up to `max_capacity` (rounded up to a power of two).
    pub fn new(initial_capacity: usize, max_capacity: usize) -> Self {
        let cap = initial_capacity.max(64).next_power_of_two();
        let max_cap = max_capacity.max(cap).next_power_of_two();
        let mut hash_key = [0u8; 32];
        OsRng.fill_bytes(&mut hash_key);
        Self {
            slots: vec![[0u8; 32]; cap],
            mask: cap - 1,
            len: 0,
            max_capacity: max_cap,
            zero_present: false,
            hash_key,
        }
    }

    #[inline(always)]
    fn is_zero_nonce(nonce: &[u8; 32]) -> bool {
        *nonce == [0u8; 32]
    }

    #[inline(always)]
    fn start_idx_with_mask(&self, nonce: &[u8; 32], mask: usize) -> usize {
        let digest = blake3::keyed_hash(&self.hash_key, nonce);
        let b = digest.as_bytes();
        let h = u64::from_le_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]]);
        (h as usize) & mask
    }

    fn grow(&mut self) -> Result<(), StampError> {
        let new_cap = self.slots.len().checked_mul(2).ok_or(StampError::NullifierTableFull)?;
        if new_cap > self.max_capacity {
            return Err(StampError::NullifierTableFull);
        }
        let new_mask = new_cap - 1;
        let mut new_slots = vec![[0u8; 32]; new_cap];
        for slot in &self.slots {
            if !Self::is_zero_nonce(slot) {
                let mut idx = self.start_idx_with_mask(slot, new_mask);
                while !Self::is_zero_nonce(&new_slots[idx]) {
                    idx = (idx + 1) & new_mask;
                }
                new_slots[idx] = *slot;
            }
        }
        self.slots = new_slots;
        self.mask = new_mask;
        Ok(())
    }

    /// Returns `true` if `nonce` has already been spent (read-only; never mutates the table).
    #[inline]
    pub fn contains(&self, nonce: &[u8; 32]) -> bool {
        if Self::is_zero_nonce(nonce) {
            return self.zero_present;
        }
        let mut idx = self.start_idx_with_mask(nonce, self.mask);
        loop {
            let cur = &self.slots[idx];
            if Self::is_zero_nonce(cur) {
                return false;
            }
            if cur == nonce {
                return true;
            }
            idx = (idx + 1) & self.mask;
        }
    }

    /// Check whether `nonce` has already been spent; if not, record it and return `Ok(true)`.
    /// Returns `Ok(false)` on double-spend, or `Err(StampError::NullifierTableFull)` if the table
    /// hit `max_capacity`.
    #[inline]
    pub fn check_and_insert(&mut self, nonce: &[u8; 32]) -> Result<bool, StampError> {
        if Self::is_zero_nonce(nonce) {
            if self.zero_present {
                return Ok(false);
            }
            if self.is_full() {
                return Err(StampError::NullifierTableFull);
            }
            self.zero_present = true;
            self.len += 1;
            return Ok(true);
        }
        let mut idx = self.start_idx_with_mask(nonce, self.mask);
        loop {
            let cur = &self.slots[idx];
            if Self::is_zero_nonce(cur) {
                // Grow at load 1/2 while below `max_capacity`. At `max_capacity`, refuse past load
                // 7/8: linear probing near load 1 degrades every lookup (including the pre-RSA
                // replay check) to a scan of the whole table.
                if (self.len + 1) * 2 > self.slots.len() {
                    if self.slots.len() < self.max_capacity {
                        self.grow()?;
                        return self.check_and_insert(nonce);
                    } else if (self.len + 1) * 8 > self.slots.len() * 7 {
                        return Err(StampError::NullifierTableFull);
                    }
                }
                self.slots[idx] = *nonce;
                self.len += 1;
                return Ok(true);
            }
            if cur == nonce {
                return Ok(false);
            }
            idx = (idx + 1) & self.mask;
        }
    }

    /// Clear all recorded nullifiers (called on epoch rollover).
    pub fn clear(&mut self) {
        self.slots.fill([0u8; 32]);
        self.zero_present = false;
        self.len = 0;
    }

    pub fn len(&self) -> usize {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Returns `true` if inserting one fresh nonce would exceed the `7/8` load cap at `max_capacity`.
    #[inline]
    pub fn is_full(&self) -> bool {
        self.slots.len() >= self.max_capacity && (self.len + 1) * 8 > self.slots.len() * 7
    }

    pub fn capacity(&self) -> usize {
        self.slots.len()
    }

    pub fn bytes(&self) -> usize {
        self.slots.len() * std::mem::size_of::<[u8; 32]>()
    }
}

// ============================================================================
// Relay Stamp Verifier (Mode A EpochPass + Mode B Stateless Micro-Stamp)
// ============================================================================

/// Per-tier blind-signature mint public keys for one epoch.
///
/// The mint cannot see the blinded `tier` byte, so a single key signing every tier would let a client
/// pay for the cheapest tier and embed `tier = ConveyorEpochPass`. Each tier therefore has its own key,
/// and no two tiers may share a modulus.
#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct TierMintKeys {
    keys: [Option<BlindRsaPublicKey>; StampTier::COUNT],
}

impl TierMintKeys {
    #[inline]
    fn slot(tier: StampTier) -> usize {
        tier as usize - 1
    }

    /// No tiers accepted.
    pub fn new() -> Self {
        Self::default()
    }

    /// Accept exactly one tier, signed by `pk`.
    pub fn single(tier: StampTier, pk: BlindRsaPublicKey) -> Self {
        let mut keys = Self::default();
        keys.keys[Self::slot(tier)] = Some(pk);
        keys
    }

    /// Add (or replace) the key for `tier`, rejecting a modulus already bound to a different tier.
    pub fn with(mut self, tier: StampTier, pk: BlindRsaPublicKey) -> Result<Self, StampError> {
        let slot = Self::slot(tier);
        for (i, existing) in self.keys.iter().enumerate() {
            if i != slot {
                if let Some(other) = existing {
                    if other.modulus_be() == pk.modulus_be() {
                        return Err(StampError::MintKeySharedAcrossTiers {
                            first: i as u8 + 1,
                            second: tier as u8,
                        });
                    }
                }
            }
        }
        self.keys[slot] = Some(pk);
        Ok(self)
    }

    /// The key that signs `tier`, if this verifier accepts that tier.
    pub fn get(&self, tier: StampTier) -> Option<&BlindRsaPublicKey> {
        self.keys[Self::slot(tier)].as_ref()
    }
}

/// Local per-relay `DRGSTMP1` verifier enforcing relay-binding, epoch-binding, tier-binding,
/// CIOS Montgomery RSA-2048 signature validity, and exact double-spend rejection.
#[derive(Clone)]
pub struct RelayStampVerifier {
    relay_id: u32,
    epoch: u64,
    mint_keys: TierMintKeys,
    nullifiers: ExactNullifierTable,
    max_epoch_pass_ticks: u32,
}

impl RelayStampVerifier {
    pub fn new(
        relay_id: u32,
        epoch: u64,
        mint_keys: TierMintKeys,
        initial_capacity: usize,
        max_capacity: usize,
    ) -> Self {
        Self {
            relay_id,
            epoch,
            mint_keys,
            nullifiers: ExactNullifierTable::new(initial_capacity, max_capacity),
            max_epoch_pass_ticks: DEFAULT_MAX_EPOCH_PASS_TICKS,
        }
    }

    /// Configure the relay-enforced denomination ceiling (maximum ticks one `ConveyorEpochPass`
    /// blind signature from `mint_pk` may authorize).
    pub fn with_max_epoch_pass_ticks(mut self, max_epoch_pass_ticks: u32) -> Self {
        self.max_epoch_pass_ticks = max_epoch_pass_ticks;
        self
    }

    pub fn max_epoch_pass_ticks(&self) -> u32 {
        self.max_epoch_pass_ticks
    }

    pub fn relay_id(&self) -> u32 {
        self.relay_id
    }

    pub fn epoch(&self) -> u64 {
        self.epoch
    }

    pub fn spent_count(&self) -> usize {
        self.nullifiers.len()
    }

    /// Rotate to `next_epoch` with its new per-tier epoch mint keys and clear the local nullifier table.
    pub fn rotate_epoch(&mut self, next_epoch: u64, next_mint_keys: TierMintKeys) {
        self.epoch = next_epoch;
        self.mint_keys = next_mint_keys;
        self.nullifiers.clear();
    }

    /// Rotate to `next_epoch` with a new mint key and denomination tick ceiling.
    pub fn rotate_epoch_with_cap(
        &mut self,
        next_epoch: u64,
        next_mint_keys: TierMintKeys,
        max_epoch_pass_ticks: u32,
    ) {
        self.rotate_epoch(next_epoch, next_mint_keys);
        self.max_epoch_pass_ticks = max_epoch_pass_ticks;
    }

    /// Verify and atomically spend a Mode B stateless stamp (`288 B` compact wire form) under
    /// this relay's `(epoch, relay_id, expected_tier)`.
    pub fn verify_and_spend_compact(
        &mut self,
        stamp: &BlindStamp,
        expected_tier: StampTier,
    ) -> Result<(), StampError> {
        let msg = StampMsg {
            epoch: self.epoch,
            relay_id: self.relay_id,
            tier: expected_tier as u8,
            nonce: stamp.nonce,
        };
        self.verify_and_spend_envelope(&StampEnvelope { msg, sig: stamp.sig }, expected_tier)
    }

    /// Verify and atomically spend a self-describing [`StampEnvelope`].
    /// Strictly verifies the RSA-2048 signature BEFORE inserting into the nullifier table so forged
    /// stamps can never pollute or burn honest nonces.
    pub fn verify_and_spend_envelope(
        &mut self,
        env: &StampEnvelope,
        expected_tier: StampTier,
    ) -> Result<(), StampError> {
        if env.msg.epoch != self.epoch {
            return Err(StampError::WrongEpoch {
                have: env.msg.epoch,
                want: self.epoch,
            });
        }
        if env.msg.relay_id != self.relay_id {
            return Err(StampError::WrongRelay {
                have: env.msg.relay_id,
                want: self.relay_id,
            });
        }
        if env.msg.tier != expected_tier as u8 {
            return Err(StampError::WrongTier {
                have: env.msg.tier,
                want: expected_tier as u8,
            });
        }
        let mint_pk = self
            .mint_keys
            .get(expected_tier)
            .ok_or(StampError::NoMintKeyForTier(expected_tier as u8))?;
        // Reject replayed nonces and full-table DoS floods in O(1) BEFORE paying for RSA-2048.
        // Insertion still runs strictly AFTER signature verification so forged stamps never burn nonces.
        if self.nullifiers.contains(&env.msg.nonce) {
            return Err(StampError::DoubleSpend);
        }
        if self.nullifiers.is_full() {
            return Err(StampError::NullifierTableFull);
        }
        if !mint_pk.verify_signature(&env.msg, &env.sig) {
            return Err(StampError::InvalidSignature);
        }
        if !self.nullifiers.check_and_insert(&env.msg.nonce)? {
            return Err(StampError::DoubleSpend);
        }
        Ok(())
    }

    /// Verify and spend a Mode A [`EpochPass`], deriving the pass's authorized tick denomination
    /// deterministically from its [`StampTier`] (`tier.max_authorized_ticks()`), verifying the
    /// signature strictly under that tier's distinct mint key in [`TierMintKeys`], and enforcing
    /// both the relay's denomination ceiling (`tier_ticks <= self.max_epoch_pass_ticks`) and the
    /// setup request's tick budget (`1 <= requested_ticks <= tier_ticks`).
    pub fn verify_and_spend_epoch_pass(
        &mut self,
        pass: &EpochPass,
        requested_ticks: u32,
    ) -> Result<(), StampError> {
        let env = &pass.envelope;
        let tier = StampTier::from_u8(env.msg.tier)?;
        let tier_ticks = tier.max_authorized_ticks().ok_or(StampError::WrongTier {
            have: env.msg.tier,
            want: StampTier::ConveyorEpochPass as u8,
        })?;
        if pass.authorized_ticks != tier_ticks {
            return Err(StampError::TickCapExceeded {
                requested: pass.authorized_ticks,
                authorized: tier_ticks,
            });
        }
        if self.max_epoch_pass_ticks == 0 || tier_ticks > self.max_epoch_pass_ticks {
            return Err(StampError::TickCapExceeded {
                requested: tier_ticks,
                authorized: self.max_epoch_pass_ticks,
            });
        }
        if requested_ticks == 0 || requested_ticks > tier_ticks {
            return Err(StampError::TickCapExceeded {
                requested: requested_ticks,
                authorized: tier_ticks,
            });
        }
        if env.msg.epoch != self.epoch {
            return Err(StampError::WrongEpoch {
                have: env.msg.epoch,
                want: self.epoch,
            });
        }
        if env.msg.relay_id != self.relay_id {
            return Err(StampError::WrongRelay {
                have: env.msg.relay_id,
                want: self.relay_id,
            });
        }
        let mint_pk = self
            .mint_keys
            .get(tier)
            .ok_or(StampError::NoMintKeyForTier(tier as u8))?;
        if self.nullifiers.contains(&env.msg.nonce) {
            return Err(StampError::DoubleSpend);
        }
        if self.nullifiers.is_full() {
            return Err(StampError::NullifierTableFull);
        }
        if !mint_pk.verify_epoch_pass_signature(pass) {
            return Err(StampError::InvalidSignature);
        }
        if !self.nullifiers.check_and_insert(&env.msg.nonce)? {
            return Err(StampError::DoubleSpend);
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cios_montgomery_matches_biguint_modpow_and_roundtrips_blind_stamps() {
        let mint = BlindRsaMint::keygen_from_seed([0x5Au8; 32]);
        let pk = mint.public_key();
        let n_big = BigUint::from_bytes_be(pk.modulus_be());
        let e_big = BigUint::from(RSA_PUBLIC_EXPONENT);

        // Cross-check CIOS Montgomery modpow against BigUint::modpow on 16 random inputs.
        for i in 0..16u8 {
            let mut x_bytes = [0u8; RSA_MOD_BYTES];
            OsRng.fill_bytes(&mut x_bytes);
            x_bytes[0] &= 0x7f;
            let x_big = BigUint::from_bytes_be(&x_bytes);
            let want = biguint_to_bytes_be(&x_big.modpow(&e_big, &n_big)).unwrap();
            let got = limbs_to_bytes_be(&rsa_pow_65537_mont(
                &bytes_be_to_limbs(&x_bytes),
                &pk.n,
                &pk.r2,
                pk.n0_prime,
            ));
            assert_eq!(got, want, "CIOS Montgomery mismatch on vector {i}");
        }

        // End-to-end blind -> mint CRT sign -> unblind -> relay verify.
        let mut verifier = RelayStampVerifier::new(
            7,
            100,
            TierMintKeys::single(StampTier::StatelessDeadDropPir, pk.clone()),
            128,
            4096,
        );
        let msg = StampMsg::random(100, 7, StampTier::StatelessDeadDropPir);
        let (blinded, factor) = pk.client_blind(&msg);
        // Mint learns nothing about msg; blinded != fdh(msg).
        assert_ne!(blinded, msg.fdh_bytes_be());
        let s_blind = mint.mint_blind_sign(&blinded).unwrap();
        let env = pk.client_unblind(&msg, &s_blind, &factor).unwrap();

        // Compact 288-byte wire round-trip.
        let compact = env.to_compact();
        let compact_wire = compact.to_bytes();
        assert_eq!(compact_wire.len(), 288);
        let compact_rt = BlindStamp::from_bytes(&compact_wire).unwrap();
        assert_eq!(compact_rt, compact);

        // First spend succeeds.
        verifier
            .verify_and_spend_compact(&compact_rt, StampTier::StatelessDeadDropPir)
            .unwrap();
        assert_eq!(verifier.spent_count(), 1);

        // Double-spend MUST be rejected.
        assert_eq!(
            verifier.verify_and_spend_compact(&compact_rt, StampTier::StatelessDeadDropPir),
            Err(StampError::DoubleSpend)
        );
    }

    #[test]
    fn relay_bound_stamps_reject_wrong_relay_wrong_epoch_wrong_tier_and_tamper() {
        let mint = BlindRsaMint::keygen_from_seed([0x33u8; 32]);
        let pk = mint.public_key().clone();
        let msg = StampMsg::random(42, 11, StampTier::StatelessDeadDropPir);
        let env = mint.issue_blind_stamp(&msg).unwrap();
        let dd_keys = TierMintKeys::single(StampTier::StatelessDeadDropPir, pk.clone());

        // Wrong relay_id (cross-relay spend attempt without any inter-relay gossip!).
        let mut other_relay = RelayStampVerifier::new(12, 42, dd_keys.clone(), 128, 4096);
        assert_eq!(
            other_relay.verify_and_spend_envelope(&env, StampTier::StatelessDeadDropPir),
            Err(StampError::WrongRelay { have: 11, want: 12 })
        );
        // Even if attacker tries compact spend at relay 12 (forging implicit relay_id=12),
        // the RSA FDH over relay_id=12 fails signature verification!
        assert_eq!(
            other_relay.verify_and_spend_compact(&env.to_compact(), StampTier::StatelessDeadDropPir),
            Err(StampError::InvalidSignature)
        );
        assert_eq!(other_relay.spent_count(), 0);

        // Wrong epoch.
        let mut next_epoch = RelayStampVerifier::new(11, 43, dd_keys.clone(), 128, 4096);
        assert_eq!(
            next_epoch.verify_and_spend_envelope(&env, StampTier::StatelessDeadDropPir),
            Err(StampError::WrongEpoch { have: 42, want: 43 })
        );

        // Wrong tier.
        let mut right_relay = RelayStampVerifier::new(11, 42, dd_keys.clone(), 128, 4096);
        assert_eq!(
            right_relay.verify_and_spend_envelope(&env, StampTier::ConveyorEpochPass),
            Err(StampError::WrongTier { have: 2, want: 1 })
        );

        // 1-bit signature flip MUST be rejected and MUST NOT burn the honest nonce!
        let mut bad_env = env;
        bad_env.sig[128] ^= 0x01;
        assert_eq!(
            right_relay.verify_and_spend_envelope(&bad_env, StampTier::StatelessDeadDropPir),
            Err(StampError::InvalidSignature)
        );
        assert_eq!(right_relay.spent_count(), 0);

        // Non-canonical signature (>= N) MUST be rejected.
        let mut non_canon = env;
        non_canon.sig = *pk.modulus_be();
        assert_eq!(
            right_relay.verify_and_spend_envelope(&non_canon, StampTier::StatelessDeadDropPir),
            Err(StampError::InvalidSignature)
        );

        // Honest stamp STILL spends cleanly after failed forgery attempts!
        right_relay
            .verify_and_spend_envelope(&env, StampTier::StatelessDeadDropPir)
            .unwrap();
        assert_eq!(right_relay.spent_count(), 1);
    }

    #[test]
    fn exact_nullifier_table_grows_has_zero_false_positives_and_catches_replays() {
        let mut tbl = ExactNullifierTable::new(64, 65_536);
        let n = 10_000usize;
        let nonces: Vec<[u8; 32]> = (0..n)
            .map(|i| *blake3::hash(&(i as u64).to_le_bytes()).as_bytes())
            .collect();
        for nonce in &nonces {
            assert!(tbl.check_and_insert(nonce).unwrap(), "false positive on fresh nonce");
        }
        assert_eq!(tbl.len(), n);
        for &idx in &[0usize, 1, 42, 4999, 9999] {
            assert!(!tbl.check_and_insert(&nonces[idx]).unwrap(), "missed replay at {idx}");
        }
        tbl.clear();
        assert_eq!(tbl.len(), 0);
        assert!(tbl.check_and_insert(&nonces[0]).unwrap());
    }

    #[test]
    fn nullifier_table_at_max_capacity_stops_at_load_seven_eighths() {
        let mut tbl = ExactNullifierTable::new(64, 64);
        let mut inserted = 0usize;
        for i in 0u64.. {
            let nonce = *blake3::hash(&i.to_le_bytes()).as_bytes();
            match tbl.check_and_insert(&nonce) {
                Ok(true) => inserted += 1,
                Ok(false) => unreachable!("fresh nonce reported spent"),
                Err(e) => {
                    assert_eq!(e, StampError::NullifierTableFull);
                    break;
                }
            }
        }
        assert_eq!(inserted, 56);
        assert_eq!(tbl.capacity(), 64);
        let first = *blake3::hash(&0u64.to_le_bytes()).as_bytes();
        assert!(tbl.contains(&first));
        assert!(!tbl.check_and_insert(&first).unwrap());
    }

    #[test]
    fn epoch_pass_enforces_tier_derived_tick_cap_and_single_spend() {
        let mint = BlindRsaMint::keygen_from_seed([0x77u8; 32]);
        let pk = mint.public_key().clone();
        let msg = StampMsg::random(5, 1, StampTier::ConveyorEpochPassMedium);
        let pass = mint.issue_epoch_pass(&msg).unwrap();
        assert_eq!(pass.authorized_ticks, MEDIUM_EPOCH_PASS_TICKS);
        let rt = EpochPass::from_bytes(&pass.to_bytes()).unwrap();
        assert_eq!(rt, pass);

        let mut verifier = RelayStampVerifier::new(
            1,
            5,
            TierMintKeys::single(StampTier::ConveyorEpochPassMedium, pk),
            64,
            1024,
        );
        assert_eq!(
            verifier.verify_and_spend_epoch_pass(&rt, MEDIUM_EPOCH_PASS_TICKS + 1),
            Err(StampError::TickCapExceeded {
                requested: MEDIUM_EPOCH_PASS_TICKS + 1,
                authorized: MEDIUM_EPOCH_PASS_TICKS,
            })
        );
        assert_eq!(verifier.spent_count(), 0);

        // Tampering `authorized_ticks` away from the tier's fixed denomination is rejected both on
        // wire decode and by the relay verifier without burning the honest nonce.
        let mut tampered_ticks = rt;
        tampered_ticks.authorized_ticks = 2048;
        assert_eq!(
            EpochPass::from_bytes(&tampered_ticks.to_bytes()),
            Err(StampError::TickCapExceeded {
                requested: 2048,
                authorized: MEDIUM_EPOCH_PASS_TICKS,
            })
        );
        assert_eq!(
            verifier.verify_and_spend_epoch_pass(&tampered_ticks, MEDIUM_EPOCH_PASS_TICKS),
            Err(StampError::TickCapExceeded {
                requested: 2048,
                authorized: MEDIUM_EPOCH_PASS_TICKS,
            })
        );
        assert_eq!(verifier.spent_count(), 0, "tampered pass must not burn honest nonce");

        verifier
            .verify_and_spend_epoch_pass(&rt, MEDIUM_EPOCH_PASS_TICKS)
            .unwrap();
        assert_eq!(
            verifier.verify_and_spend_epoch_pass(&rt, 64),
            Err(StampError::DoubleSpend)
        );
    }

    #[test]
    fn epoch_pass_rejects_client_blinded_denomination_inflation_and_cross_tier_escalation() {
        let short_mint = BlindRsaMint::keygen_from_seed([0x88u8; 32]);
        let full_mint = BlindRsaMint::keygen_from_seed([0x89u8; 32]);
        let short_pk = short_mint.public_key().clone();
        let full_pk = full_mint.public_key().clone();

        let keys = TierMintKeys::single(StampTier::ConveyorEpochPassShort, short_pk.clone())
            .with(StampTier::ConveyorEpochPass, full_pk.clone())
            .unwrap();
        let mut verifier = RelayStampVerifier::new(3, 7, keys, 64, 1024);

        // Attack 1: client pays for a 64-tick Short key, manually blinds an FDH claiming 4096 ticks
        // under `ConveyorEpochPassShort`, and gets it signed by `short_mint`. Rejected!
        let short_msg = StampMsg::random(7, 3, StampTier::ConveyorEpochPassShort);
        let (blinded_inflated, factor) =
            short_pk.blind_fdh_limbs(&short_msg.fdh_epoch_pass_limbs(DEFAULT_MAX_EPOCH_PASS_TICKS));
        let s_blind = short_mint.mint_blind_sign(&blinded_inflated).unwrap();
        let s_limbs = mont_product_mod(
            &bytes_be_to_limbs(&s_blind),
            &factor.r_inv,
            &short_pk.n,
            &short_pk.r2,
            short_pk.n0_prime,
        );
        let inflated_short = EpochPass {
            envelope: StampEnvelope {
                msg: short_msg,
                sig: limbs_to_bytes_be(&s_limbs),
            },
            authorized_ticks: DEFAULT_MAX_EPOCH_PASS_TICKS,
        };
        assert_eq!(
            verifier.verify_and_spend_epoch_pass(&inflated_short, DEFAULT_MAX_EPOCH_PASS_TICKS),
            Err(StampError::TickCapExceeded {
                requested: DEFAULT_MAX_EPOCH_PASS_TICKS,
                authorized: SHORT_EPOCH_PASS_TICKS,
            })
        );
        // Even lowering `authorized_ticks` back to 64 fails signature check because the blinded FDH
        // committed to 4096, not 64.
        let mut downgraded = inflated_short;
        downgraded.authorized_ticks = SHORT_EPOCH_PASS_TICKS;
        assert_eq!(
            verifier.verify_and_spend_epoch_pass(&downgraded, SHORT_EPOCH_PASS_TICKS),
            Err(StampError::InvalidSignature)
        );

        // Attack 2: client pays at the Short desk (64-tick key) but blinds `tier = ConveyorEpochPass`
        // (4096 ticks). The relay looks up the Full tier's distinct modulus -> InvalidSignature!
        let escalated_msg = StampMsg::random(7, 3, StampTier::ConveyorEpochPass);
        let (blinded_esc, esc_factor) = short_pk.client_blind_epoch_pass(&escalated_msg).unwrap();
        let s_esc = short_mint.mint_blind_sign(&blinded_esc).unwrap();
        let esc_pass = short_pk
            .client_unblind_epoch_pass(&escalated_msg, &s_esc, &esc_factor)
            .unwrap();
        assert_eq!(
            verifier.verify_and_spend_epoch_pass(&esc_pass, DEFAULT_MAX_EPOCH_PASS_TICKS),
            Err(StampError::InvalidSignature)
        );
        assert_eq!(verifier.spent_count(), 0);

        // Honest Short pass works up to 64 ticks and rejects 65 ticks; honest Full pass works up to 4096.
        let valid_short = short_mint.issue_epoch_pass(&short_msg).unwrap();
        assert_eq!(
            verifier.verify_and_spend_epoch_pass(&valid_short, SHORT_EPOCH_PASS_TICKS + 1),
            Err(StampError::TickCapExceeded {
                requested: SHORT_EPOCH_PASS_TICKS + 1,
                authorized: SHORT_EPOCH_PASS_TICKS,
            })
        );
        verifier
            .verify_and_spend_epoch_pass(&valid_short, SHORT_EPOCH_PASS_TICKS)
            .unwrap();
        let valid_full = full_mint.issue_epoch_pass(&escalated_msg).unwrap();
        verifier
            .verify_and_spend_epoch_pass(&valid_full, DEFAULT_MAX_EPOCH_PASS_TICKS)
            .unwrap();
        assert_eq!(verifier.spent_count(), 2);
    }

    /// Regression test: `(lo, hi)` and `(lo ^ 2^127, hi ^ 2^127)` MUST be treated as distinct
    /// nonces by `ExactNullifierTable` (0 collisions across the entire 256-bit nonce space),
    /// and the all-zero nonce must also be handled distinctly from empty slots.
    #[test]
    fn exact_nullifier_table_has_no_msb_twin_collisions_and_handles_zero_nonce() {
        let mut tbl = ExactNullifierTable::new(64, 4096);

        // Explicit all-zero nonce + its (2^127, 2^127) twin.
        let zero = [0u8; 32];
        let mut zero_twin = [0u8; 32];
        zero_twin[15] ^= 0x80; // bit 127 of lo (LE)
        zero_twin[31] ^= 0x80; // bit 127 of hi (LE)
        assert!(!tbl.contains(&zero));
        assert!(tbl.check_and_insert(&zero).unwrap());
        assert!(tbl.contains(&zero));
        assert!(!tbl.contains(&zero_twin));
        assert!(tbl.check_and_insert(&zero_twin).unwrap());
        assert!(!tbl.check_and_insert(&zero).unwrap());
        assert!(!tbl.check_and_insert(&zero_twin).unwrap());

        // 256 random `(lo, hi)` pairs with their `(lo ^ 2^127, hi ^ 2^127)` twins.
        for i in 0u64..256 {
            let base = *blake3::hash(&i.to_le_bytes()).as_bytes();
            let lo = u128::from_le_bytes(base[..16].try_into().unwrap());
            let hi = u128::from_le_bytes(base[16..].try_into().unwrap());
            let mut twin = [0u8; 32];
            twin[..16].copy_from_slice(&(lo ^ (1u128 << 127)).to_le_bytes());
            twin[16..].copy_from_slice(&(hi ^ (1u128 << 127)).to_le_bytes());
            assert!(
                tbl.check_and_insert(&base).unwrap(),
                "fresh base nonce {i} rejected"
            );
            assert!(
                tbl.check_and_insert(&twin).unwrap(),
                "twin (lo ^ 2^127, hi ^ 2^127) collided with base nonce {i}"
            );
            assert!(!tbl.check_and_insert(&base).unwrap());
            assert!(!tbl.check_and_insert(&twin).unwrap());
        }
        assert_eq!(tbl.len(), 2 + 256 * 2);
    }

    /// Regression test: RFC 9474 §4.3 post-sign verification catches a CRT fault before returning,
    /// preventing Bellcore key-recovery attacks (`gcd(s^e - m, N)`).
    #[test]
    fn mint_blind_sign_fault_check_aborts_on_crt_fault() {
        let mint = BlindRsaMint::keygen_from_seed([0x6Du8; 32]);
        let msg = StampMsg::random(12, 4, StampTier::StatelessDeadDropPir);
        let (blinded, factor) = mint.public_key().client_blind(&msg);

        // Normal base-blinded CRT signing succeeds and unblinds cleanly.
        let ok_sig = mint.mint_blind_sign(&blinded).unwrap();
        let env = mint
            .public_key()
            .client_unblind(&msg, &ok_sig, &factor)
            .unwrap();
        assert!(mint.public_key().verify_signature(&msg, &env.sig));

        // A 1-bit CRT fault MUST be caught internally and return InvalidSignature (never a faulty s).
        assert_eq!(
            mint.mint_blind_sign_inner(&blinded, true),
            Err(StampError::InvalidSignature)
        );
    }

    /// The mint never sees the blinded tier byte. A client that pays for a cheap `StatelessDroplet`
    /// signature but blinds a message claiming `ConveyorEpochPass` must not obtain an epoch pass.
    #[test]
    fn cheap_tier_signature_does_not_verify_as_epoch_pass() {
        let droplet_mint = BlindRsaMint::keygen_from_seed([0x41u8; 32]);
        let pass_mint = BlindRsaMint::keygen_from_seed([0x42u8; 32]);
        let droplet_pk = droplet_mint.public_key().clone();
        let pass_pk = pass_mint.public_key().clone();

        // A single key may not stand for two tiers.
        assert_eq!(
            TierMintKeys::single(StampTier::StatelessDroplet, droplet_pk.clone())
                .with(StampTier::ConveyorEpochPass, droplet_pk.clone()),
            Err(StampError::MintKeySharedAcrossTiers { first: 3, second: 1 })
        );

        let keys = TierMintKeys::single(StampTier::StatelessDroplet, droplet_pk.clone())
            .with(StampTier::ConveyorEpochPass, pass_pk.clone())
            .unwrap();
        let mut verifier = RelayStampVerifier::new(9, 77, keys, 64, 1024);

        // Attacker blinds an EpochPass message and has it signed at the droplet desk.
        let forged_msg = StampMsg::random(77, 9, StampTier::ConveyorEpochPass);
        let (blinded, factor) = droplet_pk.client_blind_epoch_pass(&forged_msg).unwrap();
        let s_blind = droplet_mint.mint_blind_sign(&blinded).unwrap();
        let forged_pass = droplet_pk
            .client_unblind_epoch_pass(&forged_msg, &s_blind, &factor)
            .unwrap();
        assert_eq!(
            verifier.verify_and_spend_epoch_pass(&forged_pass, 64),
            Err(StampError::InvalidSignature)
        );
        assert_eq!(verifier.spent_count(), 0);

        // An honest droplet stamp and an honest pass both still spend under their own tier keys.
        let droplet = droplet_mint
            .issue_blind_stamp(&StampMsg::random(77, 9, StampTier::StatelessDroplet))
            .unwrap();
        verifier
            .verify_and_spend_compact(&droplet.to_compact(), StampTier::StatelessDroplet)
            .unwrap();
        let pass = pass_mint
            .issue_epoch_pass(&StampMsg::random(77, 9, StampTier::ConveyorEpochPass))
            .unwrap();
        verifier.verify_and_spend_epoch_pass(&pass, 64).unwrap();
        assert_eq!(verifier.spent_count(), 2);

        // A tier with no configured key is refused outright.
        let pir = droplet_mint
            .issue_blind_stamp(&StampMsg::random(77, 9, StampTier::StatelessDeadDropPir))
            .unwrap();
        assert_eq!(
            verifier.verify_and_spend_compact(&pir.to_compact(), StampTier::StatelessDeadDropPir),
            Err(StampError::NoMintKeyForTier(2))
        );
    }

    #[test]
    fn mont_sqr_and_reduce_match_biguint_on_extremes() {
        let mint = BlindRsaMint::keygen_from_seed([0xA5u8; 32]);
        let pk = mint.public_key();
        let n_big = BigUint::from_bytes_be(pk.modulus_be());
        let e_big = BigUint::from(RSA_PUBLIC_EXPONENT);

        let mut vectors: Vec<[u8; RSA_MOD_BYTES]> = vec![
            [0u8; RSA_MOD_BYTES],
            {
                let mut b = [0u8; RSA_MOD_BYTES];
                b[RSA_MOD_BYTES - 1] = 1;
                b
            },
            {
                let mut b = [0u8; RSA_MOD_BYTES];
                b[RSA_MOD_BYTES - 1] = 2;
                b
            },
            biguint_to_bytes_be(&(&n_big - BigUint::from(1u32))).unwrap(),
            biguint_to_bytes_be(&(&n_big - BigUint::from(2u32))).unwrap(),
            biguint_to_bytes_be(&(&n_big >> 1)).unwrap(),
        ];
        for _ in 0..32 {
            let mut b = [0u8; RSA_MOD_BYTES];
            OsRng.fill_bytes(&mut b);
            b[0] &= 0x7f;
            vectors.push(b);
        }
        for (i, x_bytes) in vectors.iter().enumerate() {
            let x_big = BigUint::from_bytes_be(x_bytes);
            let want = biguint_to_bytes_be(&x_big.modpow(&e_big, &n_big)).unwrap();
            let got = limbs_to_bytes_be(&rsa_pow_65537_mont(
                &bytes_be_to_limbs(x_bytes),
                &pk.n,
                &pk.r2,
                pk.n0_prime,
            ));
            assert_eq!(got, want, "extreme vector {i} mismatch");
        }
    }
}
