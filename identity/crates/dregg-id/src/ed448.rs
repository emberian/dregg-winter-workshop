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
use zeroize::{Zeroize, ZeroizeOnDrop};

use crate::curve::{
    build_table2, pack_wnaf_223, quad_straus_resume, ProjectiveNiels, StrausPos, TwistedPoint,
    UntwistedPoint,
};
use crate::field::FieldElement;
use crate::error::IdError;
use crate::scalar::{Scalar, INV4_MOD_L};

/// Length of an Ed448 secret seed in bytes.
pub const SECRET_KEY_LEN: usize = 57;
/// Length of an Ed448 public verifying key in bytes.
pub const PUBLIC_KEY_LEN: usize = 57;
/// Length of an Ed448 signature in bytes.
pub const SIGNATURE_LEN: usize = 114;

const DOM4_PREFIX: &[u8; 8] = b"SigEd448";

/// RFC 8032 Ed448 signing key with precomputed expanded scalar, nonce prefix, and canonical
/// verifying key. Secret material is automatically zeroized on drop.
#[derive(Clone)]
pub struct Ed448SigningKey {
    seed: [u8; SECRET_KEY_LEN],
    scalar: Scalar,
    prefix: [u8; 57],
    vk: Ed448VerifyingKey,
}

impl Drop for Ed448SigningKey {
    fn drop(&mut self) {
        self.zeroize();
    }
}

impl Zeroize for Ed448SigningKey {
    fn zeroize(&mut self) {
        self.seed.zeroize();
        self.scalar.zeroize();
        self.prefix.zeroize();
    }
}

impl ZeroizeOnDrop for Ed448SigningKey {}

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

    /// Strictly validate canonical Ed448 signature encoding without executing the full scalar
    /// multiplication: checks `S < L` (with zero top byte) AND decompresses `R` through the
    /// degree-4 isogeny `psi`, rejecting `y >= p`, non-zero unused bits, `x == 0 && sign == 1`,
    /// off-curve encodings, and 4-torsion small-order points.
    #[cfg_attr(target_os = "solana", inline(never))]
    pub fn validate_canonical_encoding(&self) -> Result<(), IdError> {
        let mut s_bytes = [0u8; 57];
        s_bytes.copy_from_slice(&self.0[57..114]);
        Scalar::from_canonical_57(&s_bytes).ok_or(IdError::NonCanonicalScalar)?;
        let mut r_bytes = [0u8; 57];
        r_bytes.copy_from_slice(&self.0[..57]);
        let mut pt = TwistedPoint::IDENTITY;
        decode_strict_twisted(&r_bytes, &mut pt)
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

/// Read `ED448_CURSOR_TAG_LEN` bytes from a `Shake256` sponge in a dedicated stack frame on SBPFv3.
#[cfg_attr(target_os = "solana", inline(never))]
fn squeeze_tag_from_shake(hasher: &mut Shake256, out: &mut [u8; ED448_CURSOR_TAG_LEN]) {
    let mut reader = hasher.finalize_xof_reset();
    XofReader::read(&mut reader, out);
}

/// Compute `SHAKE256(dom4(0, context) || msg)[..ED448_CURSOR_TAG_LEN]` binding an
/// [`Ed448VerifyCursor`] state buffer to its exact `(context, msg)` pair (`dom4` length-prefixes
/// `context`, making the encoding prefix-free over all valid `(context, msg)` pairs).
#[cfg_attr(target_os = "solana", inline(never))]
fn compute_cursor_tag(context: &[u8], msg: &[u8], out: &mut [u8; ED448_CURSOR_TAG_LEN]) {
    let mut hasher = Shake256::default();
    hasher.update(DOM4_PREFIX);
    hasher.update(&[0u8, context.len() as u8]);
    hasher.update(context);
    hasher.update(msg);
    squeeze_tag_from_shake(&mut hasher, out);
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
    /// Expand a 57-byte RFC 8032 Ed448 seed once, caching `(scalar, prefix, vk)` for
    /// `O(1)` verifying-key access and single-scalarmul signing.
    #[inline]
    pub fn from_seed(seed: [u8; SECRET_KEY_LEN]) -> Self {
        let (scalar, prefix) = expand_seed(&seed);
        let vk = Ed448VerifyingKey(ed448_mul_base(&scalar).to_ed448_bytes());
        Self {
            seed,
            scalar,
            prefix,
            vk,
        }
    }

    #[inline]
    pub const fn as_seed(&self) -> &[u8; SECRET_KEY_LEN] {
        &self.seed
    }

    /// Generate a fresh signing key from a cryptographically secure RNG.
    #[cfg(feature = "std")]
    pub fn from_rng<R: rand::RngCore + rand::CryptoRng>(rng: &mut R) -> Self {
        let mut seed = [0u8; SECRET_KEY_LEN];
        rng.fill_bytes(&mut seed);
        let key = Self::from_seed(seed);
        seed.zeroize();
        key
    }

    /// Generate a fresh signing key from the OS CSPRNG.
    #[cfg(feature = "std")]
    pub fn generate() -> Self {
        Self::from_rng(&mut rand::rngs::OsRng)
    }

    /// Return the cached canonical 57-byte Ed448 verifying key in `O(1)`.
    #[inline]
    pub const fn verifying_key(&self) -> Ed448VerifyingKey {
        self.vk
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

        let mut r_hasher = Shake256::default();
        r_hasher.update(DOM4_PREFIX);
        r_hasher.update(&[0u8, context.len() as u8]);
        r_hasher.update(context);
        r_hasher.update(&self.prefix);
        r_hasher.update(msg);
        let mut r_digest = [0u8; 114];
        XofReader::read(&mut r_hasher.finalize_xof(), &mut r_digest);
        let mut r = Scalar::from_bytes_mod_order_114(&r_digest);
        r_digest.zeroize();

        let r_bytes = ed448_mul_base(&r).to_ed448_bytes();
        let k = compute_challenge_k(context, &r_bytes, &self.vk.0, msg);
        let sig_s = r.add(&k.mul(&self.scalar));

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

// =================================================================================================
// Resumable, zero-alloc, byte-resident strict verification (`Ed448VerifyCursor`)
// =================================================================================================

/// Exact byte length of an [`Ed448VerifyCursor`] state buffer.
pub const ED448_VERIFY_CURSOR_LEN: usize = 1272;
/// Byte length of the `SHAKE256(dom4(0, context) || msg)` binding tag stored inside an
/// [`Ed448VerifyCursor`] (`160` bits: `2^160` second-preimage, `2^80` collision security).
pub const ED448_CURSOR_TAG_LEN: usize = 20;

const CUR_PHASE: usize = 0;
const CUR_ERR: usize = 1;
const CUR_STARTED: usize = 2;
const CUR_UNEG: usize = 3;
const CUR_BIT: usize = 4;
const CUR_IDX: usize = 6; // i0, i1, iu, iv
const CUR_LENS: usize = 10; // w0_len, w1_len, u_len, v_len
const CUR_PK: usize = 14;
const CUR_R: usize = CUR_PK + 57;
const CUR_TAG: usize = CUR_R + 57;
const CUR_NAF_W0: usize = CUR_TAG + ED448_CURSOR_TAG_LEN;
const CUR_NAF_W1: usize = CUR_NAF_W0 + 2 * W_CAP;
const CUR_NAF_U: usize = CUR_NAF_W1 + 2 * W_CAP;
const CUR_NAF_V: usize = CUR_NAF_U + 2 * UV_CAP;
const CUR_PT_A: usize = CUR_NAF_V + 2 * UV_CAP;
const CUR_PT_R: usize = CUR_PT_A + PT_BYTES;
const CUR_PT_ACC: usize = CUR_PT_R + PT_BYTES;
const PT_BYTES: usize = 4 * 56;
// Exact wNAF upper bounds over 224 bit positions: ceil(224 / 6) = 38, ceil(224 / 3) = 75.
const W_CAP: usize = 38;
const UV_CAP: usize = 75;
const _: () = assert!(CUR_TAG + ED448_CURSOR_TAG_LEN == CUR_NAF_W0);
const _: () = assert!(CUR_PT_ACC + PT_BYTES == ED448_VERIFY_CURSOR_LEN);

const PHASE_DECODE_A: u8 = 1;
const PHASE_DECODE_R: u8 = 2;
const PHASE_LOOP: u8 = 3;
const PHASE_ACCEPTED: u8 = 4;
const PHASE_REJECTED: u8 = 5;

/// Progress of an [`Ed448VerifyCursor`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Ed448VerifyStatus {
    /// More work remains; `remaining_units` is an upper bound in Straus bit-iteration units.
    Pending { remaining_units: u32 },
    /// The signature verified strictly (identical verdict to [`Ed448VerifyingKey::verify_ctx_strict`]).
    Accepted,
    /// The signature was rejected (`InvalidSignature`, `SmallOrderPoint`, or an encoding error).
    Rejected(IdError),
}

#[inline]
fn err_code(e: IdError) -> u8 {
    match e {
        IdError::InvalidSignature => 1,
        IdError::SmallOrderPoint => 2,
        IdError::NonCanonicalFieldElement => 3,
        _ => 4,
    }
}

#[inline]
fn err_from_code(c: u8) -> IdError {
    match c {
        1 => IdError::InvalidSignature,
        2 => IdError::SmallOrderPoint,
        3 => IdError::NonCanonicalFieldElement,
        _ => IdError::InvalidEncoding,
    }
}

fn store_point(dst: &mut [u8], pt: &TwistedPoint) {
    dst[0..56].copy_from_slice(&pt.x.to_bytes());
    dst[56..112].copy_from_slice(&pt.y.to_bytes());
    dst[112..168].copy_from_slice(&pt.z.to_bytes());
    dst[168..224].copy_from_slice(&pt.t.to_bytes());
}

fn load_fe(src: &[u8]) -> FieldElement {
    let mut b = [0u8; 56];
    b.copy_from_slice(&src[..56]);
    FieldElement::from_bytes_mod_p(&b)
}

fn load_point(src: &[u8], out: &mut TwistedPoint) {
    out.x = load_fe(&src[0..56]);
    out.y = load_fe(&src[56..112]);
    out.z = load_fe(&src[112..168]);
    out.t = load_fe(&src[168..224]);
}

#[cfg_attr(target_os = "solana", inline(never))]
fn store_naf<const CAP: usize>(dst: &mut [u8], scalar: &[u64; 4], width: u32) -> u8 {
    let (naf, len) = pack_wnaf_223::<CAP>(scalar, width);
    let mut i = 0usize;
    while i < CAP {
        dst[2 * i..2 * i + 2].copy_from_slice(&naf[i].to_le_bytes());
        i += 1;
    }
    len as u8
}

fn load_naf<const CAP: usize>(src: &[u8], out: &mut [u16; CAP]) {
    let mut i = 0usize;
    while i < CAP {
        out[i] = u16::from_le_bytes([src[2 * i], src[2 * i + 1]]);
        i += 1;
    }
}

/// Byte-resident resumable strict Ed448 verifier for runtimes with a per-call compute ceiling
/// (Solana: `1.4M CU` per transaction).
///
/// The full state lives in a caller-owned `[u8; ED448_VERIFY_CURSOR_LEN]` buffer (e.g. a program
/// account's data), so a verification can be split across any number of calls with no allocator
/// and no per-call stack copy of the whole state. The state encoding is target-independent
/// (canonical 56-byte field elements, fixed width-3 `u`/`v` wNAF), so a cursor begun on one
/// platform can be continued on another.
///
/// Work is metered in *units*: one Straus bit-iteration is one unit and each strict point
/// decompression (`A`, then `R`) is [`Self::DECODE_UNITS`]. [`Self::begin`] performs the
/// canonical-`S` check, the `SHAKE256` challenge, the half-GCD split, and wNAF packing.
///
/// The accept/reject verdict is identical to [`Ed448VerifyingKey::verify_ctx_strict`].
pub struct Ed448VerifyCursor<'a> {
    st: &'a mut [u8; ED448_VERIFY_CURSOR_LEN],
}

impl<'a> Ed448VerifyCursor<'a> {
    /// Cost of one strict point decompression in Straus bit-iteration units.
    pub const DECODE_UNITS: u32 = 24;
    /// Upper bound on total units of a verification (`2` decodes + `224` bit-iterations).
    pub const MAX_TOTAL_UNITS: u32 = 2 * Self::DECODE_UNITS + 224;

    /// Begin strict verification of `sig` on `msg` under `context`, writing the initial state
    /// into `st`. Returns `Err` immediately for over-long contexts and non-canonical `S`.
    #[cfg_attr(target_os = "solana", inline(never))]
    pub fn begin(
        st: &'a mut [u8; ED448_VERIFY_CURSOR_LEN],
        pk: &Ed448VerifyingKey,
        context: &[u8],
        msg: &[u8],
        sig: &Ed448Signature,
    ) -> Result<Self, IdError> {
        if context.len() > 255 {
            return Err(IdError::ContextTooLong);
        }
        let mut s_bytes = [0u8; 57];
        s_bytes.copy_from_slice(&sig.0[57..114]);
        let s = Scalar::from_canonical_57(&s_bytes).ok_or(IdError::NonCanonicalScalar)?;
        let mut r_bytes = [0u8; 57];
        r_bytes.copy_from_slice(&sig.0[..57]);

        let k = compute_challenge_k(context, &r_bytes, &pk.0, msg);
        let (u, v, u_neg) = k.half_gcd();
        let (w0, w1) = s.mul_u223(&v).split_223();
        let mut bind_tag = [0u8; ED448_CURSOR_TAG_LEN];
        compute_cursor_tag(context, msg, &mut bind_tag);

        st.fill(0);
        st[CUR_PK..CUR_PK + 57].copy_from_slice(&pk.0);
        st[CUR_R..CUR_R + 57].copy_from_slice(&r_bytes);
        st[CUR_TAG..CUR_TAG + ED448_CURSOR_TAG_LEN].copy_from_slice(&bind_tag);
        st[CUR_UNEG] = u8::from(u_neg);
        st[CUR_LENS] = store_naf::<W_CAP>(&mut st[CUR_NAF_W0..CUR_NAF_W1], &w0, 6);
        st[CUR_LENS + 1] = store_naf::<W_CAP>(&mut st[CUR_NAF_W1..CUR_NAF_U], &w1, 6);
        st[CUR_LENS + 2] = store_naf::<UV_CAP>(&mut st[CUR_NAF_U..CUR_NAF_V], &u, 3);
        st[CUR_LENS + 3] = store_naf::<UV_CAP>(&mut st[CUR_NAF_V..CUR_PT_A], &v, 3);
        let mut cur = Self { st };
        let pos = cur.start_pos();
        cur.store_pos(&pos);
        store_point(&mut cur.st[CUR_PT_ACC..], &TwistedPoint::IDENTITY);
        cur.st[CUR_PHASE] = PHASE_DECODE_A;
        Ok(cur)
    }

    /// Re-attach to a previously begun state buffer without re-hashing `(context, msg)`
    /// (for compute-only crank steps over a program-owned job account; use [`Self::resume_bound`]
    /// or [`Self::finalize_bound`] whenever the caller supplies `(context, msg)`).
    pub fn resume(st: &'a mut [u8; ED448_VERIFY_CURSOR_LEN]) -> Result<Self, IdError> {
        let ok = matches!(
            st[CUR_PHASE],
            PHASE_DECODE_A | PHASE_DECODE_R | PHASE_LOOP | PHASE_ACCEPTED | PHASE_REJECTED
        );
        if !ok || st[CUR_STARTED] > 1 || st[CUR_UNEG] > 1 {
            return Err(IdError::InvalidEncoding);
        }
        let lens_ok = (st[CUR_LENS] as usize) <= W_CAP
            && (st[CUR_LENS + 1] as usize) <= W_CAP
            && (st[CUR_LENS + 2] as usize) <= UV_CAP
            && (st[CUR_LENS + 3] as usize) <= UV_CAP;
        let idx_ok = (0..4).all(|j| st[CUR_IDX + j] <= st[CUR_LENS + j]);
        if !lens_ok || !idx_ok {
            return Err(IdError::InvalidEncoding);
        }
        Ok(Self { st })
    }

    /// Re-attach to a previously begun state buffer and verify in constant time that it was
    /// begun for `(context, msg)` via the embedded `SHAKE256(dom4(0, context) || msg)` tag.
    #[cfg_attr(target_os = "solana", inline(never))]
    pub fn resume_bound(
        st: &'a mut [u8; ED448_VERIFY_CURSOR_LEN],
        context: &[u8],
        msg: &[u8],
    ) -> Result<Self, IdError> {
        let cur = Self::resume(st)?;
        cur.check_binding(context, msg)?;
        Ok(cur)
    }

    /// Return the 20-byte `SHAKE256(dom4(0, context) || msg)` binding tag recorded at [`Self::begin`].
    pub fn binding_tag(&self) -> [u8; ED448_CURSOR_TAG_LEN] {
        let mut tag = [0u8; ED448_CURSOR_TAG_LEN];
        tag.copy_from_slice(&self.st[CUR_TAG..CUR_TAG + ED448_CURSOR_TAG_LEN]);
        tag
    }

    /// Assert in constant time that this cursor was begun for `(context, msg)`.
    #[cfg_attr(target_os = "solana", inline(never))]
    pub fn check_binding(&self, context: &[u8], msg: &[u8]) -> Result<(), IdError> {
        if context.len() > 255 {
            return Err(IdError::ContextTooLong);
        }
        let mut expected = [0u8; ED448_CURSOR_TAG_LEN];
        compute_cursor_tag(context, msg, &mut expected);
        let mut diff = 0u8;
        let mut i = 0usize;
        while i < ED448_CURSOR_TAG_LEN {
            diff |= self.st[CUR_TAG + i] ^ expected[i];
            i += 1;
        }
        if diff == 0 {
            Ok(())
        } else {
            Err(IdError::InvalidSignature)
        }
    }

    /// The verifying key this cursor was begun with.
    pub fn verifying_key(&self) -> Ed448VerifyingKey {
        let mut pk = [0u8; 57];
        pk.copy_from_slice(&self.st[CUR_PK..CUR_PK + 57]);
        Ed448VerifyingKey(pk)
    }

    fn start_pos(&self) -> StrausPos {
        let mut w0 = [0u16; W_CAP];
        let mut w1 = [0u16; W_CAP];
        let mut u = [0u16; UV_CAP];
        let mut v = [0u16; UV_CAP];
        load_naf(&self.st[CUR_NAF_W0..], &mut w0);
        load_naf(&self.st[CUR_NAF_W1..], &mut w1);
        load_naf(&self.st[CUR_NAF_U..], &mut u);
        load_naf(&self.st[CUR_NAF_V..], &mut v);
        StrausPos::start(
            &w0[..self.st[CUR_LENS] as usize],
            &w1[..self.st[CUR_LENS + 1] as usize],
            &u[..self.st[CUR_LENS + 2] as usize],
            &v[..self.st[CUR_LENS + 3] as usize],
        )
    }

    fn load_pos(&self) -> StrausPos {
        StrausPos {
            bit: u16::from_le_bytes([self.st[CUR_BIT], self.st[CUR_BIT + 1]]),
            i0: self.st[CUR_IDX],
            i1: self.st[CUR_IDX + 1],
            iu: self.st[CUR_IDX + 2],
            iv: self.st[CUR_IDX + 3],
            started: self.st[CUR_STARTED] != 0,
            done: false,
        }
    }

    fn store_pos(&mut self, pos: &StrausPos) {
        self.st[CUR_BIT..CUR_BIT + 2].copy_from_slice(&pos.bit.to_le_bytes());
        self.st[CUR_IDX] = pos.i0;
        self.st[CUR_IDX + 1] = pos.i1;
        self.st[CUR_IDX + 2] = pos.iu;
        self.st[CUR_IDX + 3] = pos.iv;
        self.st[CUR_STARTED] = u8::from(pos.started);
    }

    /// Current progress.
    pub fn status(&self) -> Ed448VerifyStatus {
        let loop_units = u16::from_le_bytes([self.st[CUR_BIT], self.st[CUR_BIT + 1]]) as u32 + 1;
        match self.st[CUR_PHASE] {
            PHASE_DECODE_A => Ed448VerifyStatus::Pending {
                remaining_units: 2 * Self::DECODE_UNITS + loop_units,
            },
            PHASE_DECODE_R => Ed448VerifyStatus::Pending {
                remaining_units: Self::DECODE_UNITS + loop_units,
            },
            PHASE_LOOP => Ed448VerifyStatus::Pending {
                remaining_units: loop_units,
            },
            PHASE_ACCEPTED => Ed448VerifyStatus::Accepted,
            _ => Ed448VerifyStatus::Rejected(err_from_code(self.st[CUR_ERR])),
        }
    }

    fn reject(&mut self, e: IdError) -> Ed448VerifyStatus {
        self.st[CUR_PHASE] = PHASE_REJECTED;
        self.st[CUR_ERR] = err_code(e);
        Ed448VerifyStatus::Rejected(e)
    }

    /// Advance by at most `budget_units` units of work (always at least one indivisible chunk
    /// when work remains, so `budget_units >= DECODE_UNITS` guarantees progress per call).
    pub fn step(&mut self, budget_units: u32) -> Ed448VerifyStatus {
        let mut spent = 0u32;
        loop {
            match self.st[CUR_PHASE] {
                PHASE_DECODE_A | PHASE_DECODE_R => {
                    if spent > 0 && spent.saturating_add(Self::DECODE_UNITS) > budget_units {
                        break;
                    }
                    let is_a = self.st[CUR_PHASE] == PHASE_DECODE_A;
                    if let Err(e) = self.decode_phase(is_a) {
                        return self.reject(e);
                    }
                    spent = spent.saturating_add(Self::DECODE_UNITS);
                }
                PHASE_LOOP => {
                    let remaining = budget_units.saturating_sub(spent);
                    if remaining == 0 {
                        break;
                    }
                    let (ran, verdict) = self.loop_phase(remaining);
                    spent = spent.saturating_add(ran);
                    match verdict {
                        Some(true) => self.st[CUR_PHASE] = PHASE_ACCEPTED,
                        Some(false) => return self.reject(IdError::InvalidSignature),
                        None => {}
                    }
                }
                _ => break,
            }
        }
        self.status()
    }

    /// `Ok(())` iff the verification completed and accepted; otherwise the rejection reason
    /// (or `InvalidSignature` if work is still pending).
    pub fn finalize(&self) -> Result<(), IdError> {
        match self.status() {
            Ed448VerifyStatus::Accepted => Ok(()),
            Ed448VerifyStatus::Rejected(e) => Err(e),
            Ed448VerifyStatus::Pending { .. } => Err(IdError::InvalidSignature),
        }
    }

    /// Verify in constant time that this cursor belongs to `(pk, context, msg)` and completed
    /// with `Accepted`. Rejects cross-message, cross-context, or cross-key cursor substitution.
    #[cfg_attr(target_os = "solana", inline(never))]
    pub fn finalize_bound(
        &self,
        pk: &Ed448VerifyingKey,
        context: &[u8],
        msg: &[u8],
    ) -> Result<(), IdError> {
        let mut diff = 0u8;
        let mut i = 0usize;
        while i < PUBLIC_KEY_LEN {
            diff |= self.st[CUR_PK + i] ^ pk.0[i];
            i += 1;
        }
        if diff != 0 {
            return Err(IdError::InvalidSignature);
        }
        self.check_binding(context, msg)?;
        self.finalize()
    }

    #[cfg_attr(target_os = "solana", inline(never))]
    fn decode_phase(&mut self, is_a: bool) -> Result<(), IdError> {
        let (src, dst) = if is_a {
            (CUR_PK, CUR_PT_A)
        } else {
            (CUR_R, CUR_PT_R)
        };
        let mut enc = [0u8; 57];
        enc.copy_from_slice(&self.st[src..src + 57]);
        let mut pt = TwistedPoint::IDENTITY;
        decode_strict_twisted(&enc, &mut pt)?;
        // Same sign convention as `verify_ctx_strict`: A' = -psi(A) unless `u_neg`; R' = -psi(R).
        if !is_a || self.st[CUR_UNEG] == 0 {
            pt.neg_inplace();
        }
        store_point(&mut self.st[dst..dst + PT_BYTES], &pt);
        self.st[CUR_PHASE] = if is_a { PHASE_DECODE_R } else { PHASE_LOOP };
        Ok(())
    }

    /// Frame 1 of the loop phase: unpack the stored wNAF digit lists.
    #[cfg_attr(target_os = "solana", inline(never))]
    fn loop_phase(&mut self, max_bits: u32) -> (u32, Option<bool>) {
        let mut w0 = [0u16; W_CAP];
        let mut w1 = [0u16; W_CAP];
        let mut u = [0u16; UV_CAP];
        let mut v = [0u16; UV_CAP];
        load_naf(&self.st[CUR_NAF_W0..], &mut w0);
        load_naf(&self.st[CUR_NAF_W1..], &mut w1);
        load_naf(&self.st[CUR_NAF_U..], &mut u);
        load_naf(&self.st[CUR_NAF_V..], &mut v);
        let lens = [
            self.st[CUR_LENS] as usize,
            self.st[CUR_LENS + 1] as usize,
            self.st[CUR_LENS + 2] as usize,
            self.st[CUR_LENS + 3] as usize,
        ];
        self.loop_with_a_table(
            &w0[..lens[0]],
            &w1[..lens[1]],
            &u[..lens[2]],
            &v[..lens[3]],
            max_bits,
        )
    }

    /// Frame 2: rebuild `[A', 3A']`.
    #[cfg_attr(target_os = "solana", inline(never))]
    fn loop_with_a_table(
        &mut self,
        w0: &[u16],
        w1: &[u16],
        u: &[u16],
        v: &[u16],
        max_bits: u32,
    ) -> (u32, Option<bool>) {
        let mut pt = TwistedPoint::IDENTITY;
        load_point(&self.st[CUR_PT_A..], &mut pt);
        let mut a_table = [ProjectiveNiels::IDENTITY; 2];
        build_table2(&pt, &mut a_table);
        self.loop_with_r_table(w0, w1, u, v, &a_table, max_bits)
    }

    /// Frame 3: rebuild `[R', 3R']`.
    #[cfg_attr(target_os = "solana", inline(never))]
    fn loop_with_r_table(
        &mut self,
        w0: &[u16],
        w1: &[u16],
        u: &[u16],
        v: &[u16],
        a_table: &[ProjectiveNiels; 2],
        max_bits: u32,
    ) -> (u32, Option<bool>) {
        let mut pt = TwistedPoint::IDENTITY;
        load_point(&self.st[CUR_PT_R..], &mut pt);
        let mut r_table = [ProjectiveNiels::IDENTITY; 2];
        build_table2(&pt, &mut r_table);
        self.loop_eval(w0, w1, u, v, a_table, &r_table, max_bits)
    }

    /// Frame 4: run the resumable Straus-Shamir core on the stored accumulator.
    #[cfg_attr(target_os = "solana", inline(never))]
    #[allow(clippy::too_many_arguments)]
    fn loop_eval(
        &mut self,
        w0: &[u16],
        w1: &[u16],
        u: &[u16],
        v: &[u16],
        a_table: &[ProjectiveNiels; 2],
        r_table: &[ProjectiveNiels; 2],
        max_bits: u32,
    ) -> (u32, Option<bool>) {
        let mut acc = TwistedPoint::IDENTITY;
        load_point(&self.st[CUR_PT_ACC..], &mut acc);
        let mut pos = self.load_pos();
        let ran = quad_straus_resume(w0, w1, u, v, a_table, r_table, &mut acc, &mut pos, max_bits);
        self.store_pos(&pos);
        store_point(&mut self.st[CUR_PT_ACC..CUR_PT_ACC + PT_BYTES], &acc);
        if pos.done {
            (ran, Some(bool::from(acc.is_identity())))
        } else {
            (ran, None)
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

#[cfg(test)]
mod tests {
    use super::*;

    fn assert_zeroize_on_drop<T: Zeroize + ZeroizeOnDrop>() {}

    #[test]
    fn cached_signing_key_zeroizes_secrets_and_matches_uncached_vk() {
        assert_zeroize_on_drop::<Ed448SigningKey>();
        let seed = [0x42u8; SECRET_KEY_LEN];
        let mut sk = Ed448SigningKey::from_seed(seed);
        assert_eq!(sk.as_seed(), &seed);

        let (expected_s, expected_prefix) = expand_seed(&seed);
        let expected_vk = Ed448VerifyingKey(ed448_mul_base(&expected_s).to_ed448_bytes());
        assert_eq!(sk.verifying_key(), expected_vk);
        assert_eq!(sk.scalar.0, expected_s.0);
        assert_eq!(sk.prefix, expected_prefix);

        let sig = sk.sign_ctx(b"DRG-CACHE-TEST", b"hello ed448").expect("sign");
        expected_vk
            .verify_ctx_strict(b"DRG-CACHE-TEST", b"hello ed448", &sig)
            .expect("verify");

        sk.zeroize();
        assert_eq!(sk.seed, [0u8; SECRET_KEY_LEN]);
        assert_eq!(sk.scalar.0, [0u64; 7]);
        assert_eq!(sk.prefix, [0u8; 57]);
    }

    #[test]
    fn cursor_binding_tag_binds_context_message_and_key_without_changing_state_len() {
        assert_eq!(ED448_VERIFY_CURSOR_LEN, 1272);
        let sk = Ed448SigningKey::from_seed([0x29u8; SECRET_KEY_LEN]);
        let sk_cloned = sk.clone();
        let pk = sk.verifying_key();
        assert_eq!(sk_cloned.verifying_key(), pk);

        let other_pk = Ed448SigningKey::from_seed([0x7au8; SECRET_KEY_LEN]).verifying_key();
        let sig = sk.sign_ctx(b"ab", b"cd").expect("sign");

        let mut st = [0u8; ED448_VERIFY_CURSOR_LEN];
        Ed448VerifyCursor::begin(&mut st, &pk, b"ab", b"cd", &sig).expect("begin");

        // `resume_bound` rejects wrong message, wrong context, and prefix-shift `(b"a", b"bcd")`.
        assert_eq!(
            Ed448VerifyCursor::resume_bound(&mut st, b"ab", b"ce").err(),
            Some(IdError::InvalidSignature)
        );
        assert_eq!(
            Ed448VerifyCursor::resume_bound(&mut st, b"ac", b"cd").err(),
            Some(IdError::InvalidSignature)
        );
        assert_eq!(
            Ed448VerifyCursor::resume_bound(&mut st, b"a", b"bcd").err(),
            Some(IdError::InvalidSignature)
        );
        assert_eq!(
            Ed448VerifyCursor::resume_bound(&mut st, &[0u8; 256], b"cd").err(),
            Some(IdError::ContextTooLong)
        );

        // Matching `(b"ab", b"cd")` resumes, steps to Accepted, and passes `finalize_bound`.
        let mut cur = Ed448VerifyCursor::resume_bound(&mut st, b"ab", b"cd").expect("bound resume");
        assert_eq!(cur.step(u32::MAX), Ed448VerifyStatus::Accepted);
        assert_eq!(cur.finalize_bound(&pk, b"ab", b"cd"), Ok(()));

        // Even after `PHASE_ACCEPTED`, substituting the accepted cursor for another message,
        // context, or key is rejected by `resume_bound` / `finalize_bound`!
        assert_eq!(
            cur.finalize_bound(&pk, b"ab", b"other"),
            Err(IdError::InvalidSignature)
        );
        assert_eq!(
            cur.finalize_bound(&pk, b"other", b"cd"),
            Err(IdError::InvalidSignature)
        );
        assert_eq!(
            cur.finalize_bound(&other_pk, b"ab", b"cd"),
            Err(IdError::InvalidSignature)
        );
    }
}
