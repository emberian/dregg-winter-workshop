// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Strict `#![no_std]` zero-alloc RFC 8032 Ed448 signatures over Goldilocks Curve448.
//!
//! Enforces strict canonicality and small-order rejection:
//! - Rejects non-canonical `S >= L` (and non-zero top byte `sig[113]`).
//! - Rejects non-canonical point encodings (`y >= p`, non-zero unused bits in byte 56, or `x == 0 && sign == 1`).
//! - Rejects 4-torsion (small-order) public keys `A` and signature commitments `R` (`[4]P == identity`).
//! - Verifies `[4]S * B == [4]R + [4*k]A` via the degree-4 isogeny `psi: E_{1,-39081} -> E_{-1,-39082}`,
//!   whose kernel is exact 4-torsion (`E[4]`), yielding `S * psi(B) == psi(R) + k * psi(A)`.

use sha3::digest::{ExtendableOutput, ExtendableOutputReset, Update, XofReader};
use sha3::Shake256;
use zeroize::Zeroize;

use crate::curve::{TwistedPoint, UntwistedPoint};
use crate::error::IdError;
use crate::scalar::{Scalar, INV4_MOD_L};

/// Length of an Ed448 secret seed in bytes.
pub const SECRET_KEY_LEN: usize = 57;
/// Length of an Ed448 public verifying key in bytes.
pub const PUBLIC_KEY_LEN: usize = 57;
/// Length of an Ed448 signature in bytes.
pub const SIGNATURE_LEN: usize = 114;

const DOM4_PREFIX: &[u8; 8] = b"SigEd448";

/// RFC 8032 Ed448 signing key (57-byte seed), automatically zeroized on drop.
pub struct Ed448SigningKey([u8; SECRET_KEY_LEN]);

impl Drop for Ed448SigningKey {
    fn drop(&mut self) {
        self.0.zeroize();
    }
}

impl Zeroize for Ed448SigningKey {
    fn zeroize(&mut self) {
        self.0.zeroize();
    }
}

/// Canonical 57-byte Ed448 public verifying key.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Ed448VerifyingKey(pub [u8; PUBLIC_KEY_LEN]);

/// 114-byte Ed448 signature (`R (57 B) || S (57 B)`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Ed448Signature(pub [u8; SIGNATURE_LEN]);

impl Ed448Signature {
    #[inline]
    pub const fn from_bytes(bytes: [u8; SIGNATURE_LEN]) -> Self {
        Self(bytes)
    }

    #[inline]
    pub const fn to_bytes(&self) -> [u8; SIGNATURE_LEN] {
        self.0
    }

    #[inline]
    pub const fn as_bytes(&self) -> &[u8; SIGNATURE_LEN] {
        &self.0
    }

    #[inline]
    pub fn from_slice(slice: &[u8]) -> Result<Self, IdError> {
        if slice.len() != SIGNATURE_LEN {
            return Err(IdError::InvalidLength);
        }
        let mut out = [0u8; SIGNATURE_LEN];
        out.copy_from_slice(slice);
        Ok(Self(out))
    }
}

/// Compute `[s]B` on untwisted Ed448 using the 4-isogeny `psi_hat((s * 4^-1 mod L) * psi(B))`.
#[inline]
fn ed448_mul_base(s: &Scalar) -> UntwistedPoint {
    let s_div4 = s.mul(&INV4_MOD_L);
    TwistedPoint::mul_base_ct(&s_div4).to_untwisted()
}

/// Expand the 57-byte Ed448 seed into `(clamped_scalar, prefix_57)`.
fn expand_seed(seed: &[u8; SECRET_KEY_LEN]) -> (Scalar, [u8; 57]) {
    let mut hasher = Shake256::default();
    hasher.update(seed);
    let mut digest = [0u8; 114];
    XofReader::read(&mut hasher.finalize_xof(), &mut digest);

    let mut scalar_bytes = [0u8; 57];
    scalar_bytes.copy_from_slice(&digest[..57]);
    scalar_bytes[0] &= 0xfc;
    scalar_bytes[55] |= 0x80;
    scalar_bytes[56] = 0x00;

    let s = Scalar::from_bytes_mod_order_57(&scalar_bytes);
    let mut prefix = [0u8; 57];
    prefix.copy_from_slice(&digest[57..114]);

    digest.zeroize();
    scalar_bytes.zeroize();
    (s, prefix)
}

/// Read 114 bytes from a `Shake256` sponge in a dedicated stack frame on SBPFv3 so the
/// sponge state and reader state do not co-exist on the same stack frame.
#[cfg_attr(target_os = "solana", inline(never))]
fn squeeze_114_from_shake(hasher: &mut Shake256, out: &mut [u8; 114]) {
    let mut reader = hasher.finalize_xof_reset();
    XofReader::read(&mut reader, out);
}

/// Compute RFC 8032 §5.2.7 challenge scalar `k = SHAKE256(dom4(0, ctx) || R || A || msg) mod L`.
#[cfg_attr(target_os = "solana", inline(never))]
fn compute_challenge_k(
    context: &[u8],
    r_bytes: &[u8; 57],
    a_bytes: &[u8; 57],
    msg: &[u8],
) -> Scalar {
    let mut hasher = Shake256::default();
    hasher.update(DOM4_PREFIX);
    hasher.update(&[0u8, context.len() as u8]);
    hasher.update(context);
    hasher.update(r_bytes);
    hasher.update(a_bytes);
    hasher.update(msg);
    let mut digest = [0u8; 114];
    squeeze_114_from_shake(&mut hasher, &mut digest);
    Scalar::from_bytes_mod_order_114(&digest)
}

/// Decode a 57-byte Ed448 point and map it through `psi` onto `E_{-1, -39082}`,
/// rejecting non-canonical encodings and 4-torsion (small-order) points.
#[cfg_attr(target_os = "solana", inline(never))]
fn decode_strict_twisted(bytes: &[u8; 57], out: &mut TwistedPoint) -> Result<(), IdError> {
    let untwisted = UntwistedPoint::from_ed448_bytes(bytes)?;
    *out = untwisted.to_twisted();
    if bool::from(out.is_identity()) {
        return Err(IdError::SmallOrderPoint);
    }
    Ok(())
}

impl Ed448SigningKey {
    #[inline]
    pub const fn from_seed(seed: [u8; SECRET_KEY_LEN]) -> Self {
        Self(seed)
    }

    #[inline]
    pub const fn as_seed(&self) -> &[u8; SECRET_KEY_LEN] {
        &self.0
    }

    /// Generate a fresh signing key from a cryptographically secure RNG.
    #[cfg(feature = "std")]
    pub fn from_rng<R: rand::RngCore + rand::CryptoRng>(rng: &mut R) -> Self {
        let mut seed = [0u8; SECRET_KEY_LEN];
        rng.fill_bytes(&mut seed);
        Self(seed)
    }

    /// Generate a fresh signing key from the OS CSPRNG.
    #[cfg(feature = "std")]
    pub fn generate() -> Self {
        Self::from_rng(&mut rand::rngs::OsRng)
    }

    /// Derive the corresponding canonical 57-byte Ed448 verifying key.
    pub fn verifying_key(&self) -> Ed448VerifyingKey {
        let (mut s, mut prefix) = expand_seed(&self.0);
        let pk_bytes = ed448_mul_base(&s).to_ed448_bytes();
        s.zeroize();
        prefix.zeroize();
        Ed448VerifyingKey(pk_bytes)
    }

    /// Sign `msg` with empty RFC 8032 context (`b""`).
    pub fn sign(&self, msg: &[u8]) -> Ed448Signature {
        match self.sign_ctx(&[], msg) {
            Ok(sig) => sig,
            Err(_) => unreachable!(),
        }
    }

    /// Sign `msg` with an explicit RFC 8032 Ed448 context string (`context.len() <= 255`).
    pub fn sign_ctx(&self, context: &[u8], msg: &[u8]) -> Result<Ed448Signature, IdError> {
        if context.len() > 255 {
            return Err(IdError::ContextTooLong);
        }

        let (mut s, mut prefix) = expand_seed(&self.0);
        let a_bytes = ed448_mul_base(&s).to_ed448_bytes();

        let mut r_hasher = Shake256::default();
        r_hasher.update(DOM4_PREFIX);
        r_hasher.update(&[0u8, context.len() as u8]);
        r_hasher.update(context);
        r_hasher.update(&prefix);
        r_hasher.update(msg);
        let mut r_digest = [0u8; 114];
        XofReader::read(&mut r_hasher.finalize_xof(), &mut r_digest);
        let mut r = Scalar::from_bytes_mod_order_114(&r_digest);
        r_digest.zeroize();

        let r_bytes = ed448_mul_base(&r).to_ed448_bytes();
        let k = compute_challenge_k(context, &r_bytes, &a_bytes, msg);
        let sig_s = r.add(&k.mul(&s));

        s.zeroize();
        prefix.zeroize();
        r.zeroize();

        let mut sig = [0u8; SIGNATURE_LEN];
        sig[..57].copy_from_slice(&r_bytes);
        sig[57..114].copy_from_slice(&sig_s.to_bytes_57());
        Ok(Ed448Signature(sig))
    }
}

impl Ed448VerifyingKey {
    /// Parse and validate a 57-byte Ed448 verifying key, rejecting non-canonical encodings
    /// and 4-torsion (small-order) keys.
    pub fn from_bytes(bytes: [u8; PUBLIC_KEY_LEN]) -> Result<Self, IdError> {
        let mut pt = TwistedPoint::IDENTITY;
        decode_strict_twisted(&bytes, &mut pt)?;
        Ok(Self(bytes))
    }

    #[inline]
    pub const fn as_bytes(&self) -> &[u8; PUBLIC_KEY_LEN] {
        &self.0
    }

    /// Strictly verify an Ed448 signature with empty context (`b""`).
    #[inline]
    pub fn verify_strict(&self, msg: &[u8], sig: &Ed448Signature) -> Result<(), IdError> {
        self.verify_ctx_strict(&[], msg, sig)
    }

    /// Strictly verify an Ed448 signature with explicit RFC 8032 context (`context.len() <= 255`).
    ///
    /// Zero-allocation and stack-bounded (`< 1,024 B` per frame on SBPFv3).
    #[cfg_attr(target_os = "solana", inline(never))]
    pub fn verify_ctx_strict(
        &self,
        context: &[u8],
        msg: &[u8],
        sig: &Ed448Signature,
    ) -> Result<(), IdError> {
        if context.len() > 255 {
            return Err(IdError::ContextTooLong);
        }

        // 1. Strictly decode S < L (rejecting S >= L or non-zero top byte).
        let mut s_bytes = [0u8; 57];
        s_bytes.copy_from_slice(&sig.0[57..114]);
        let s = Scalar::from_canonical_57(&s_bytes).ok_or(IdError::NonCanonicalScalar)?;

        // 2. Strictly decode A and R through the degree-4 isogeny psi (rejecting non-canonical
        // encodings and 4-torsion points). Both psi(A) and psi(R) lie in the prime-order-L subgroup.
        let mut a_tw = TwistedPoint::IDENTITY;
        decode_strict_twisted(&self.0, &mut a_tw)?;
        let mut r_bytes = [0u8; 57];
        r_bytes.copy_from_slice(&sig.0[..57]);
        let mut r_tw = TwistedPoint::IDENTITY;
        decode_strict_twisted(&r_bytes, &mut r_tw)?;

        // 3. Compute challenge k and decompose via Antipa/Thue half-GCD:
        //    v * k == (-u if u_neg else u) (mod L), 0 <= u < 2^223, 1 <= v < 2^223.
        // Because v != 0 (mod L) and L is prime, S*B' - k*A' - R' == O iff
        //    w0*B' + w1*(2^223*B') + (+-u)*A' - v*R' == O, where w = v*S mod L.
        let k = compute_challenge_k(context, &r_bytes, &self.0, msg);
        let (u, v, u_neg) = k.half_gcd();
        let (w0, w1) = s.mul_u223(&v).split_223();
        if !u_neg {
            a_tw.neg_inplace();
        }
        r_tw.neg_inplace();

        if TwistedPoint::verify_quad_is_identity(&w0, &w1, &u, &v, &a_tw, &r_tw) {
            Ok(())
        } else {
            Err(IdError::InvalidSignature)
        }
    }
}

/// Randomized batch strict verification of Ed448 signatures under `alloc`.
#[cfg(feature = "alloc")]
pub fn verify_batch_ctx_strict(
    items: &[(&Ed448VerifyingKey, &[u8], &[u8], &Ed448Signature)],
) -> Result<(), IdError> {
    if items.is_empty() {
        return Ok(());
    }
    if items.len() == 1 {
        let (pk, ctx, msg, sig) = items[0];
        return pk.verify_ctx_strict(ctx, msg, sig);
    }

    let mut seed_hasher = Shake256::default();
    seed_hasher.update(b"DRG-ED448-BATCH-v1");
    seed_hasher.update(&(items.len() as u64).to_le_bytes());

    let mut decoded = alloc::vec::Vec::with_capacity(items.len());
    for &(pk, ctx, msg, sig) in items {
        if ctx.len() > 255 {
            return Err(IdError::ContextTooLong);
        }
        let mut s_bytes = [0u8; 57];
        s_bytes.copy_from_slice(&sig.0[57..114]);
        let s = Scalar::from_canonical_57(&s_bytes).ok_or(IdError::NonCanonicalScalar)?;

        let mut a_tw = TwistedPoint::IDENTITY;
        decode_strict_twisted(&pk.0, &mut a_tw)?;
        let mut r_bytes = [0u8; 57];
        r_bytes.copy_from_slice(&sig.0[..57]);
        let mut r_tw = TwistedPoint::IDENTITY;
        decode_strict_twisted(&r_bytes, &mut r_tw)?;
        let k = compute_challenge_k(ctx, &r_bytes, &pk.0, msg);

        seed_hasher.update(&pk.0);
        seed_hasher.update(&sig.0);
        seed_hasher.update(&k.to_bytes());
        decoded.push((s, k, a_tw, r_tw));
    }

    let mut xof = seed_hasher.finalize_xof();
    let mut total_s = Scalar::ZERO;
    let mut rhs = TwistedPoint::IDENTITY;

    for (s, k, a_tw, r_tw) in decoded {
        let mut z_buf = [0u8; 56];
        XofReader::read(&mut xof, &mut z_buf[..16]);
        z_buf[0] |= 1;
        let z = Scalar::from_canonical_bytes(&z_buf).ok_or(IdError::InvalidSignature)?;

        total_s = total_s.add(&z.mul(&s));
        let zk = z.mul(&k);
        rhs = rhs.add(&r_tw.mul_var_ct(&z));
        rhs = rhs.add(&a_tw.mul_var_ct(&zk));
    }

    let lhs = TwistedPoint::mul_base_ct(&total_s);
    if bool::from(lhs.ct_eq_projective(&rhs)) {
        Ok(())
    } else {
        Err(IdError::InvalidSignature)
    }
}
