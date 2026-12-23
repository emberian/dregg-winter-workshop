//! Two-party adaptor signatures from Module-SIS/LWE over `Ring71 = Z_{p61}[X] / Phi_71(X)`: a payment
//! whose signature, once published, gives the payer a short witness.
//!
//! 1. **Keys and statements:**
//!    - Public random-oracle matrix `A_full = [A_left | I_k] in R_q^{k x m}` (`m = 2 * k + 4`,
//!      `R_q = Z_{p61}[X] / Phi_71(X)`, `deg = 70`, `q = p61 = 2^61 - 2^54 + 1`), sized via
//!      [`sis_rank_ring71_for_tier`] at both [`SecurityTier::Everyday80`] (`k = 17`, `m = 38`) and
//!      [`SecurityTier::Standard128`] (`k = 23`, `m = 50`).
//!    - Signer (buyer) keypair: short `s in [-eta_sk, eta_sk]^{70 * m}` sampled from OS CSPRNG
//!      (`/dev/urandom` via [`XofRng::from_os`]) and exact syndrome `pk = A_full * s in R_q^k`.
//!    - Hard relation statement `Y = A_full * y in R_q^k` for short witness `||y||_inf <= B_y`
//!      (capable of embedding any 256-bit witness / decryption key in `{-1, +1}^256` across the
//!      first `4` `Ring71` columns masked by `2 * k` Module-LWE blinding rings, linked to `.zolean`
//!      certificates or patch payloads via 48-byte `DRGLINK/BUS/v1` commitments).
//!
//! 2. **Rejection sampling into the tightened box (`[-(gamma_1 - beta - B_y), gamma_1 - beta - B_y]`):**
//!    - Naive lattice adaptor drafts that reject pre-signatures onto `[-(gamma_1 - beta), gamma_1 - beta]`
//!      without subtracting `B_y` leak `sign(y)` at the boundary because `z = z_tilde + y` can
//!      exceed `gamma_1 - beta` (`Dsig.Crypto.RlweIpfeAndPqAdaptor.tooth_untightened_adaptor_box_leaks_witness_sign`).
//!    - [`presign`] samples `r in [-gamma_1, gamma_1]^{70 * m}`, binds `Y` inside the shifted
//!      commitment `w = A_full * r + Y`, derives Fiat–Shamir challenge `(c_tilde, c)` from
//!      `(pk, msg, w)`, sets `z_tilde = r + c * s`, and enforces the **tightened** box
//!      `||z_tilde||_inf <= gamma_1 - beta - B_y`.
//!    - Consequently:
//!      * [`preverify`] verifies `||z_tilde||_inf <= gamma_1 - beta - B_y` and
//!        `H(pk, msg, A_full * z_tilde - c * pk + Y) == c_tilde` before locking payment;
//!      * [`adapt`] computes `z = z_tilde + y` which always
//!        satisfies `||z||_inf <= gamma_1 - beta`;
//!      * [`verify`] checks standard public signatures `(c_tilde, z)` via `w = A_full * z - c * pk`
//!        with **zero knowledge of `Y`** (scriptless / format-identical to [`sign`]);
//!      * [`extract_witness`] recovers `y = z - z_tilde` atomically from `(presig, sig, Y)`,
//!        verifying `A_full * y == Y` and `||y||_inf <= B_y`.

use core::fmt;

use dsig_field::fp::{Fp, P};
use dsig_field::keccak::TurboShake256;
use dsig_field::rng::XofRng;
use dsig_field::transcript::Transcript;
use dsig_lattice_pcs::ring71::{
    DEG71, RING71_WIRE_BYTES, Ring71Acc, Ring71Coeff, Ring71Ntt, SecurityTier, centered_fp,
    fp_from_signed, sample_chal71_for_tier, sis_rank_ring71_for_tier,
};

use crate::siv::Siv;
use crate::lwe_estimator::{
    assert_lwe_security_tier, uniform_lwe_sigma, zeroize_bytes, zeroize_rings,
};

/// RFC 9861 `TurboSHAKE256` domain byte (`0x1F`).
const TURBOSHAKE_DOMAIN: u8 = 0x1F;

/// Number of `Ring71` elements carrying a 256-bit `{-1, +1}` payload key (`4 * 70 = 280 >= 256`).
pub const WITNESS_KEY_RINGS: usize = 4;

/// Maximum rejection-sampling iterations allowed in [`presign`] / [`sign`] before returning an error
/// (acceptance probability per trial is `> 55%`, so `> 256` consecutive aborts has probability `< 2^-295`).
pub const MAX_REJECTION_TRIALS: usize = 256;

/// Canonical nothing-up-my-sleeve public system CRS seed (`"DRG/PQ-ADAPTOR/SYSTEM-CRS/v1"`).
pub const DEFAULT_SYSTEM_CRS_SEED: [u8; 32] = [
    0x44, 0x52, 0x47, 0x2F, 0x50, 0x51, 0x2D, 0x41, 0x44, 0x41, 0x50, 0x54, 0x4F, 0x52, 0x2F, 0x53,
    0x59, 0x53, 0x2D, 0x43, 0x52, 0x53, 0x2F, 0x76, 0x31, 0x00, 0x71, 0x61, 0x13, 0x37, 0xC0, 0xDE,
];

/// Errors returned during post-quantum adaptor keygen, pre-signing, adaptation, witness extraction,
/// or `DRGLINK/BUS/v1` payload opening.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AdaptorError {
    /// Invalid norm bounds or `gamma_1 <= beta + witness_bound`.
    InvalidParameters,
    /// Operating-system CSPRNG (`/dev/urandom`) read failed.
    Entropy,
    /// Provided witness `y` has wrong dimension or exceeds `||y||_inf <= witness_bound`.
    WitnessNormExceeded,
    /// Statement, key, pre-signature, or signature have mismatched parameter digests.
    ParamsMismatch,
    /// Pre-signature failed tightened box check or challenge verification.
    PreSignatureInvalid,
    /// Public signature failed norm or challenge verification.
    SignatureInvalid,
    /// Pre-signature and adapted signature do not share the same Fiat–Shamir commitment `c_tilde`.
    CommitmentMismatch,
    /// Extracted difference `z - z_tilde` failed `A_full * y == Y` or norm verification.
    ExtractedWitnessInvalid,
    /// Key-committing SIV tag or 48-byte `DRGLINK/BUS/v1` commitment check failed on payload open.
    PayloadVerificationFailed,
    /// Rejection sampling exceeded `MAX_REJECTION_TRIALS`.
    RejectionLimitExceeded,
}

/// Public Module-SIS/LWE and rejection-sampling parameters for post-quantum adaptor signatures.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PqAdaptorParams {
    /// Security tier, which fixes [`Self::module_rank`].
    pub tier: SecurityTier,
    /// Public CRS seed defining `A_left in R_q^{k x (k + 4)}` in `A_full = [A_left | I_k]`.
    pub crs_seed: [u8; 32],
    /// Signer secret-key short norm bound `eta_sk >= 1` (`||s||_inf <= eta_sk`).
    pub eta_sk: i64,
    /// Short witness norm bound `B_y >= 1` (`||y||_inf <= B_y`).
    pub witness_bound: i64,
    /// Masking box half-width `gamma_1` (`r in [-gamma_1, gamma_1]^{70 * m}`).
    pub gamma_1: i64,
}

impl Default for PqAdaptorParams {
    fn default() -> Self {
        Self::new(SecurityTier::Standard128)
    }
}

impl PqAdaptorParams {
    /// Standard shipped parameters for `tier` using [`DEFAULT_SYSTEM_CRS_SEED`].
    pub const fn new(tier: SecurityTier) -> Self {
        Self::with_crs_seed(tier, DEFAULT_SYSTEM_CRS_SEED)
    }

    /// Standard shipped parameters for `tier` under an explicit market / domain `crs_seed`.
    pub const fn with_crs_seed(tier: SecurityTier, crs_seed: [u8; 32]) -> Self {
        let gamma_1 = match tier {
            SecurityTier::Everyday80 => 1i64 << 35,
            SecurityTier::Standard128 => 1i64 << 36,
        };
        Self {
            tier,
            crs_seed,
            eta_sk: 1i64 << 17,
            witness_bound: 1i64 << 17,
            gamma_1,
        }
    }

    /// Module-SIS/LWE row rank `k` over `Ring71` (`17` for `Everyday80`, `23` for `Standard128`).
    pub const fn module_rank(&self) -> usize {
        match self.tier {
            SecurityTier::Everyday80 => 17,
            SecurityTier::Standard128 => 23,
        }
    }

    /// Non-identity column count `k + 4` of `A_left` in `A_full = [A_left | I_k]`.
    pub const fn left_cols(&self) -> usize {
        self.module_rank() + WITNESS_KEY_RINGS
    }

    /// Total secret/witness vector length `m = 2 * k + 4` in `Ring71` elements.
    pub const fn vec_len(&self) -> usize {
        2 * self.module_rank() + WITNESS_KEY_RINGS
    }

    /// Checked `i128` worst-case infinity norm `beta = 2 * ||c||_1 * eta_sk`.
    pub const fn checked_beta_sk(&self) -> Option<i64> {
        if self.eta_sk <= 0 {
            return None;
        }
        let chal_l1 = self.tier.chal71_l1() as i128;
        let prod = 2i128.checked_mul(chal_l1);
        let Some(p) = prod else { return None };
        let Some(b) = p.checked_mul(self.eta_sk as i128) else { return None };
        if b <= 0 || b > i64::MAX as i128 {
            None
        } else {
            Some(b as i64)
        }
    }

    /// Checked `i128` tightened pre-signature acceptance radius `gamma_pre = gamma_1 - beta - B_y`.
    pub const fn checked_gamma_pre(&self) -> Option<i64> {
        let Some(beta) = self.checked_beta_sk() else { return None };
        if self.gamma_1 <= 0 || self.witness_bound <= 0 {
            return None;
        }
        let diff = (self.gamma_1 as i128) - (beta as i128) - (self.witness_bound as i128);
        if diff <= 0 || diff > i64::MAX as i128 {
            None
        } else {
            Some(diff as i64)
        }
    }

    /// Checked `i128` public signature acceptance radius `gamma_sig = gamma_1 - beta`.
    pub const fn checked_gamma_sig(&self) -> Option<i64> {
        let Some(beta) = self.checked_beta_sk() else { return None };
        if self.gamma_1 <= 0 {
            return None;
        }
        let diff = (self.gamma_1 as i128) - (beta as i128);
        if diff <= 0 || diff > i64::MAX as i128 {
            None
        } else {
            Some(diff as i64)
        }
    }

    /// Exact worst-case infinity norm `beta = 2 * ||c||_1 * eta_sk` of `c * s` in `Ring71`
    /// (`||c * s||_inf <= 2 * ||c||_1 * ||s||_inf` under `Phi_71` reduction; saturates on overflow).
    pub const fn beta_sk(&self) -> i64 {
        match self.checked_beta_sk() {
            Some(b) => b,
            None if self.eta_sk <= 0 => 0,
            None => i64::MAX,
        }
    }

    /// Tightened pre-signature acceptance radius `gamma_pre = gamma_1 - beta - B_y`.
    pub const fn gamma_pre(&self) -> i64 {
        match self.checked_gamma_pre() {
            Some(v) => v,
            None => 0,
        }
    }

    /// Public signature acceptance radius `gamma_sig = gamma_1 - beta`.
    pub const fn gamma_sig(&self) -> i64 {
        match self.checked_gamma_sig() {
            Some(v) => v,
            None => 0,
        }
    }

    /// Algebraic worst-case extracted witness norm `B_extract = gamma_sig + gamma_pre`.
    pub const fn extract_bound(&self) -> u64 {
        (self.gamma_sig() as u64).saturating_add(self.gamma_pre() as u64)
    }

    /// Squared Euclidean Module-SIS norm `m * 70 * (2 * gamma_sig)^2` governing witness uniqueness
    /// and signature unforgeability.
    pub const fn sis_beta_sq(&self) -> u128 {
        let two_gs = 2u128.saturating_mul(self.gamma_sig() as u128);
        ((self.vec_len() * DEG71) as u128).saturating_mul(two_gs.saturating_mul(two_gs))
    }

    /// Squared Euclidean inhomogeneous key/witness difference norm `m * 70 * (2 * min(eta_sk, B_y))^2`.
    pub const fn key_witness_sis_beta_sq(&self) -> u128 {
        let min_short = if self.eta_sk < self.witness_bound {
            self.eta_sk
        } else {
            self.witness_bound
        };
        let clamped = if min_short > 0 { min_short as u128 } else { 0 };
        let two_eta = 2u128.saturating_mul(clamped);
        ((self.vec_len() * DEG71) as u128).saturating_mul(two_eta.saturating_mul(two_eta))
    }

    /// Validate norm bounds, checked `i128` parameter derivation, Module-SIS forgery rank,
    /// and primal-uSVP BKZ Core-SVP resistance of both `pk = A_full * s` and `Y = A_full * y`.
    pub fn validate(&self) -> Result<(), AdaptorError> {
        let quarter_p = ((P - 1) / 4) as i64;
        if self.eta_sk <= 0
            || self.witness_bound <= 0
            || self.gamma_1 <= 0
            || self.eta_sk >= quarter_p
            || self.witness_bound >= quarter_p
            || self.gamma_1 >= (P as i64)
        {
            return Err(AdaptorError::InvalidParameters);
        }
        let g_pre = self
            .checked_gamma_pre()
            .ok_or(AdaptorError::InvalidParameters)?;
        let g_sig = self
            .checked_gamma_sig()
            .ok_or(AdaptorError::InvalidParameters)?;
        if g_pre <= 0 || g_sig <= g_pre || (g_sig as u128) >= (((P - 1) / 4) as u128) {
            return Err(AdaptorError::InvalidParameters);
        }
        let k = self.module_rank();
        if sis_rank_ring71_for_tier(self.sis_beta_sq(), k, self.tier) > k
            || sis_rank_ring71_for_tier(self.key_witness_sis_beta_sq(), k, self.tier) > k
        {
            return Err(AdaptorError::InvalidParameters);
        }
        let min_eta = self.eta_sk.min(self.witness_bound);
        let sigma = uniform_lwe_sigma(min_eta);
        let min_beta = match self.tier {
            SecurityTier::Standard128 => 499usize,
            SecurityTier::Everyday80 => 310usize,
        };
        let beta_inhom = assert_lwe_security_tier(
            self.left_cols() * DEG71,
            k * DEG71,
            P as u128,
            sigma,
            self.tier,
        )
        .map_err(|_| AdaptorError::InvalidParameters)?;
        let beta_sq =
            assert_lwe_security_tier(k * DEG71, k * DEG71, P as u128, sigma, self.tier)
                .map_err(|_| AdaptorError::InvalidParameters)?;
        if beta_inhom < min_beta || beta_sq < min_beta {
            return Err(AdaptorError::InvalidParameters);
        }
        Ok(())
    }

    /// Canonical 32-byte digest pinning all parameters and `crs_seed`.
    pub fn binding_digest(&self) -> [u8; 32] {
        let mut h = TurboShake256::new(TURBOSHAKE_DOMAIN);
        h.absorb(b"DRG/PQ-ADAPTOR/PARAMS/v1");
        h.absorb(&[self.tier as u8]);
        h.absorb(&self.crs_seed);
        h.absorb_u64(self.eta_sk as u64);
        h.absorb_u64(self.witness_bound as u64);
        h.absorb_u64(self.gamma_1 as u64);
        h.digest32()
    }
}

/// Public verification key `pk = A_full * s in R_q^k`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PqPublicKey {
    pub params: PqAdaptorParams,
    pub params_digest: [u8; 32],
    a_left_ntt: Vec<Ring71Ntt>,
    pub pk_t: Vec<Ring71Coeff>,
}

impl PqPublicKey {
    /// Canonical wire encoding of `PqPublicKey`:
    /// `tier(1) || crs_seed(32) || eta_sk(8) || witness_bound(8) || gamma_1(8) || k(4) || pk_t(k * 534)`.
    pub fn to_bytes(&self) -> Vec<u8> {
        let tier_b: u8 = match self.params.tier {
            SecurityTier::Everyday80 => 0,
            SecurityTier::Standard128 => 1,
        };
        let mut out = Vec::with_capacity(1 + 32 + 24 + 4 + self.pk_t.len() * RING71_WIRE_BYTES);
        out.push(tier_b);
        out.extend_from_slice(&self.params.crs_seed);
        out.extend_from_slice(&self.params.eta_sk.to_le_bytes());
        out.extend_from_slice(&self.params.witness_bound.to_le_bytes());
        out.extend_from_slice(&self.params.gamma_1.to_le_bytes());
        out.extend_from_slice(&(self.pk_t.len() as u32).to_le_bytes());
        for t_i in &self.pk_t {
            out.extend_from_slice(&t_i.to_wire_bytes());
        }
        out
    }

    /// Decode a canonical [`PqPublicKey`] wire encoding, validating parameters and recomputing
    /// `params_digest` and `a_left_ntt`.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, AdaptorError> {
        const HDR: usize = 1 + 32 + 24 + 4;
        if bytes.len() < HDR {
            return Err(AdaptorError::InvalidParameters);
        }
        let tier = match bytes[0] {
            0 => SecurityTier::Everyday80,
            1 => SecurityTier::Standard128,
            _ => return Err(AdaptorError::InvalidParameters),
        };
        let crs_seed: [u8; 32] = bytes[1..33].try_into().unwrap();
        let eta_sk = i64::from_le_bytes(bytes[33..41].try_into().unwrap());
        let witness_bound = i64::from_le_bytes(bytes[41..49].try_into().unwrap());
        let gamma_1 = i64::from_le_bytes(bytes[49..57].try_into().unwrap());
        let k = u32::from_le_bytes(bytes[57..61].try_into().unwrap()) as usize;
        let params = PqAdaptorParams {
            tier,
            crs_seed,
            eta_sk,
            witness_bound,
            gamma_1,
        };
        params.validate()?;
        if k != params.module_rank() || bytes.len() != HDR + k * RING71_WIRE_BYTES {
            return Err(AdaptorError::InvalidParameters);
        }
        let mut pk_t = Vec::with_capacity(k);
        for chunk in bytes[HDR..].chunks_exact(RING71_WIRE_BYTES) {
            let arr: &[u8; RING71_WIRE_BYTES] = chunk.try_into().unwrap();
            let elem = Ring71Coeff::from_wire_bytes(arr).ok_or(AdaptorError::InvalidParameters)?;
            pk_t.push(elem);
        }
        let params_digest = params.binding_digest();
        let a_left_ntt = expand_a_left_ntt(&params);
        Ok(Self {
            params,
            params_digest,
            a_left_ntt,
            pk_t,
        })
    }
}

/// Signer secret key `s in [-eta_sk, eta_sk]^{70 * m}` (redacted in `Debug`, zeroized on `Drop`).
#[derive(Clone)]
pub struct PqSecretKey {
    pub pk: PqPublicKey,
    s: Vec<Ring71Coeff>,
}

impl fmt::Debug for PqSecretKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PqSecretKey")
            .field("pk", &self.pk)
            .field("s", &"<redacted>")
            .finish()
    }
}

impl Drop for PqSecretKey {
    fn drop(&mut self) {
        zeroize_rings(&mut self.s);
    }
}

/// Public hard-relation statement `Y = A_full * y in R_q^k` locking an adaptor pre-signature.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PqStatementY {
    pub params: PqAdaptorParams,
    pub params_digest: [u8; 32],
    pub(crate) a_left_ntt: Vec<Ring71Ntt>,
    pub y_target: Vec<Ring71Coeff>,
}

/// Short lattice witness `y in [-B_y, B_y]^{70 * m}` satisfying `A_full * y == Y`
/// (redacted in `Debug`, zeroized on `Drop`).
#[derive(Clone, PartialEq, Eq)]
pub struct ShortWitness {
    pub params_digest: [u8; 32],
    pub witness_bound: i64,
    pub y: Vec<Ring71Coeff>,
}

impl fmt::Debug for ShortWitness {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ShortWitness")
            .field("params_digest", &self.params_digest)
            .field("witness_bound", &self.witness_bound)
            .field("y", &"<redacted>")
            .finish()
    }
}

impl Drop for ShortWitness {
    fn drop(&mut self) {
        zeroize_rings(&mut self.y);
    }
}

/// Tightened rejection-sampled pre-signature `(c_tilde, z_tilde)` with `||z_tilde||_inf <= gamma_pre`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PqPreSignature {
    pub params_digest: [u8; 32],
    pub gamma_pre: u64,
    pub gamma_sig: u64,
    pub c_tilde: [u8; 32],
    pub z_tilde: Vec<Ring71Coeff>,
}

/// Standard public post-quantum lattice signature `(c_tilde, z)` with `||z||_inf <= gamma_sig`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PqSignature {
    pub params_digest: [u8; 32],
    pub c_tilde: [u8; 32],
    pub z: Vec<Ring71Coeff>,
}

impl PqSignature {
    /// Canonical wire encoding of `PqSignature`:
    /// `params_digest(32) || c_tilde(32) || z_len(4) || z(z_len * 534)`.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(68 + self.z.len() * RING71_WIRE_BYTES);
        out.extend_from_slice(&self.params_digest);
        out.extend_from_slice(&self.c_tilde);
        out.extend_from_slice(&(self.z.len() as u32).to_le_bytes());
        for zi in &self.z {
            out.extend_from_slice(&zi.to_wire_bytes());
        }
        out
    }

    /// Decode a canonical [`PqSignature`] wire encoding.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, AdaptorError> {
        if bytes.len() < 68 {
            return Err(AdaptorError::InvalidParameters);
        }
        let params_digest: [u8; 32] = bytes[0..32].try_into().unwrap();
        let c_tilde: [u8; 32] = bytes[32..64].try_into().unwrap();
        let z_len = u32::from_le_bytes(bytes[64..68].try_into().unwrap()) as usize;
        if z_len == 0 || z_len > 256 || bytes.len() != 68 + z_len * RING71_WIRE_BYTES {
            return Err(AdaptorError::InvalidParameters);
        }
        let mut z = Vec::with_capacity(z_len);
        for chunk in bytes[68..].chunks_exact(RING71_WIRE_BYTES) {
            let arr: &[u8; RING71_WIRE_BYTES] = chunk.try_into().unwrap();
            let elem = Ring71Coeff::from_wire_bytes(arr).ok_or(AdaptorError::InvalidParameters)?;
            z.push(elem);
        }
        Ok(Self {
            params_digest,
            c_tilde,
            z,
        })
    }
}

/// Key-committing `DRGLINK/BUS/v1` witness-for-payment envelope binding a `.zolean` theorem
/// certificate / answer / patch payload to the 256-bit key embedded inside [`ShortWitness`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DrgLinkWitnessEnvelope {
    pub bus_schema: [u8; 8],
    pub bus_commit48: [u8; 48],
    /// Encrypted `(32-byte bus_salt || payload_bytes)` stream under key-committing `TurboSHAKE256`-SIV.
    pub ciphertext_with_salt: Vec<u8>,
    pub siv_tag: [u8; 32],
}

impl PqSecretKey {
    /// Generate `(pk, sk)` using OS CSPRNG (`/dev/urandom` via [`XofRng::from_os`]) and
    /// [`PqAdaptorParams::default`] (`Standard128`).
    pub fn keygen_default() -> Result<(PqPublicKey, Self), AdaptorError> {
        Self::keygen(PqAdaptorParams::default())
    }

    /// Generate `(pk, sk)` for `params` using OS CSPRNG (`/dev/urandom`).
    pub fn keygen(params: PqAdaptorParams) -> Result<(PqPublicKey, Self), AdaptorError> {
        let mut rng = XofRng::from_os().map_err(|_| AdaptorError::Entropy)?;
        Self::keygen_with_rng(params, &mut rng)
    }

    /// Deterministic-RNG entrypoint for [`Self::keygen`].
    pub fn keygen_with_rng(
        params: PqAdaptorParams,
        rng: &mut XofRng,
    ) -> Result<(PqPublicKey, Self), AdaptorError> {
        params.validate()?;
        let params_digest = params.binding_digest();
        let a_left_ntt = expand_a_left_ntt(&params);
        let s = sample_bounded_rings(rng, params.vec_len(), params.eta_sk);
        let pk_t = mul_a_full(&a_left_ntt, params.module_rank(), params.left_cols(), &s);
        let pk = PqPublicKey {
            params,
            params_digest,
            a_left_ntt,
            pk_t,
        };
        Ok((pk.clone(), Self { pk, s }))
    }

    /// The key for [`Self::from_secret_bytes`], so that a signer keeps it across a restart:
    /// `len(pk)(4) || pk || s(vec_len * 534)`. These bytes are the secret.
    pub fn to_secret_bytes(&self) -> Vec<u8> {
        let pk = self.pk.to_bytes();
        let mut out = Vec::with_capacity(4 + pk.len() + self.s.len() * RING71_WIRE_BYTES);
        out.extend_from_slice(&(pk.len() as u32).to_le_bytes());
        out.extend_from_slice(&pk);
        for s_i in &self.s {
            out.extend_from_slice(&s_i.to_wire_bytes());
        }
        out
    }

    /// The key [`Self::to_secret_bytes`] wrote. A secret that is not short, or is not the secret
    /// of the public key beside it, is refused.
    pub fn from_secret_bytes(bytes: &[u8]) -> Result<Self, AdaptorError> {
        let (pk_len, rest) = bytes.split_first_chunk::<4>().ok_or(AdaptorError::InvalidParameters)?;
        let (pk_bytes, s_bytes) = rest
            .split_at_checked(u32::from_le_bytes(*pk_len) as usize)
            .ok_or(AdaptorError::InvalidParameters)?;
        let pk = PqPublicKey::from_bytes(pk_bytes)?;
        if s_bytes.len() != pk.params.vec_len() * RING71_WIRE_BYTES {
            return Err(AdaptorError::InvalidParameters);
        }
        let mut s = Vec::with_capacity(pk.params.vec_len());
        for chunk in s_bytes.chunks_exact(RING71_WIRE_BYTES) {
            let arr: &[u8; RING71_WIRE_BYTES] = chunk.try_into().unwrap();
            s.push(Ring71Coeff::from_wire_bytes(arr).ok_or(AdaptorError::InvalidParameters)?);
        }
        let short = s.iter().all(|r| r.norm_inf() <= pk.params.eta_sk as u64);
        if !short || mul_a_full(&pk.a_left_ntt, pk.params.module_rank(), pk.params.left_cols(), &s) != pk.pk_t {
            zeroize_rings(&mut s);
            return Err(AdaptorError::InvalidParameters);
        }
        Ok(Self { pk, s })
    }
}

impl ShortWitness {
    /// Sample a fresh random short witness `y in [-B_y, B_y]^{70 * m}` and statement `Y = A_full * y`
    /// using OS CSPRNG (`/dev/urandom`).
    pub fn sample_random(params: PqAdaptorParams) -> Result<(PqStatementY, Self), AdaptorError> {
        let mut rng = XofRng::from_os().map_err(|_| AdaptorError::Entropy)?;
        Self::sample_random_with_rng(params, &mut rng)
    }

    /// Deterministic-RNG entrypoint for [`Self::sample_random`].
    pub fn sample_random_with_rng(
        params: PqAdaptorParams,
        rng: &mut XofRng,
    ) -> Result<(PqStatementY, Self), AdaptorError> {
        params.validate()?;
        let y = sample_bounded_rings(rng, params.vec_len(), params.witness_bound);
        Self::from_rings(params, y)
    }

    /// Embed a 256-bit secret key (`secret_key32`) in `{-1, +1}^256` across the first `4` `Ring71`
    /// rings and mask it with `2 * k` fresh Module-LWE blinding rings sampled from OS CSPRNG.
    pub fn sample_for_key32(
        params: PqAdaptorParams,
        secret_key32: &[u8; 32],
    ) -> Result<(PqStatementY, Self), AdaptorError> {
        let mut rng = XofRng::from_os().map_err(|_| AdaptorError::Entropy)?;
        Self::sample_for_key32_with_rng(params, secret_key32, &mut rng)
    }

    /// Deterministic-RNG entrypoint for [`Self::sample_for_key32`].
    pub fn sample_for_key32_with_rng(
        params: PqAdaptorParams,
        secret_key32: &[u8; 32],
        rng: &mut XofRng,
    ) -> Result<(PqStatementY, Self), AdaptorError> {
        params.validate()?;
        let mut y = sample_bounded_rings(rng, params.vec_len(), params.witness_bound);
        let mag_span = params.witness_bound as u64;
        let mag_limit = u64::MAX - (u64::MAX % mag_span);
        for bit_idx in 0..256usize {
            let bit = (secret_key32[bit_idx / 8] >> (bit_idx % 8)) & 1;
            let mag = loop {
                let v = rng.next_u64();
                if v < mag_limit {
                    break ((v % mag_span) + 1) as i64;
                }
            };
            let signed = if bit == 1 { mag } else { -mag };
            y[bit_idx / DEG71].0[bit_idx % DEG71] = fp_from_signed(signed);
        }
        Self::from_rings(params, y)
    }

    /// Deterministic-seed entrypoint embedding a 256-bit secret key (`secret_key32`) with fresh
    /// per-hop magnitudes `m_k(seed_rho) in [1, B_y]^256` and tail rings `u_k(seed_rho)` expanded
    /// from `(params.binding_digest(), seed_rho)`.
    ///
    /// Because the magnitudes and tail depend solely on `(params, seed_rho)`, any party holding
    /// `seed_rho` obtains an explicit public affine embedding of `secret_key32` into
    /// `[-B_y, B_y]^{70 * m}` with constant norm independent of path length `H`.
    pub fn sample_for_key32_from_seed(
        params: PqAdaptorParams,
        secret_key32: &[u8; 32],
        seed_rho: &[u8; 32],
    ) -> Result<(PqStatementY, Self), AdaptorError> {
        params.validate()?;
        let (mags, mut y) = Self::expand_key32_seed_components(params, seed_rho)?;
        for bit_idx in 0..256usize {
            let bit = (secret_key32[bit_idx / 8] >> (bit_idx % 8)) & 1;
            let signed = if bit == 1 { mags[bit_idx] } else { -mags[bit_idx] };
            y[bit_idx / DEG71].0[bit_idx % DEG71] = fp_from_signed(signed);
        }
        Self::from_rings(params, y)
    }

    /// Deterministically expand `(mags[0..256], tail_rings)` from `(params, seed_rho)` identically
    /// to [`Self::sample_for_key32_from_seed`], with `tail_rings` zeroed in the first `256`
    /// coefficient slots (`0..256`) and populated in all remaining `70 * m - 256` slots.
    pub fn expand_key32_seed_components(
        params: PqAdaptorParams,
        seed_rho: &[u8; 32],
    ) -> Result<([i64; 256], Vec<Ring71Coeff>), AdaptorError> {
        params.validate()?;
        let digest = params.binding_digest();
        let mut rng = XofRng::bound(*seed_rho, b"DRG/PQ-PTLC/KEY32-SEED/v1", &[&digest], &[]);
        let mut tail_rings = sample_bounded_rings(&mut rng, params.vec_len(), params.witness_bound);
        let mag_span = params.witness_bound as u64;
        let mag_limit = u64::MAX - (u64::MAX % mag_span);
        let mut mags = [0i64; 256];
        for (bit_idx, slot) in mags.iter_mut().enumerate() {
            let mag = loop {
                let v = rng.next_u64();
                if v < mag_limit {
                    break ((v % mag_span) + 1) as i64;
                }
            };
            *slot = mag;
            tail_rings[bit_idx / DEG71].0[bit_idx % DEG71] = Fp::ZERO;
        }
        Ok((mags, tail_rings))
    }

    /// Construct a validated `(PqStatementY, ShortWitness)` from explicit short ring elements.
    pub fn from_rings(
        params: PqAdaptorParams,
        y: Vec<Ring71Coeff>,
    ) -> Result<(PqStatementY, Self), AdaptorError> {
        params.validate()?;
        let a_left_ntt = expand_a_left_ntt(&params);
        Self::from_rings_with_a_left(params, a_left_ntt, y)
    }

    pub(crate) fn from_rings_with_a_left(
        params: PqAdaptorParams,
        a_left_ntt: Vec<Ring71Ntt>,
        y: Vec<Ring71Coeff>,
    ) -> Result<(PqStatementY, Self), AdaptorError> {
        params.validate()?;
        if y.len() != params.vec_len()
            || y.iter().any(|r| r.norm_inf() > (params.witness_bound as u64))
        {
            return Err(AdaptorError::WitnessNormExceeded);
        }
        let params_digest = params.binding_digest();
        let y_target = mul_a_full(&a_left_ntt, params.module_rank(), params.left_cols(), &y);
        Ok((
            PqStatementY {
                params,
                params_digest,
                a_left_ntt,
                y_target,
            },
            Self {
                params_digest,
                witness_bound: params.witness_bound,
                y,
            },
        ))
    }

    /// Recover the 256-bit sign-encoded secret key embedded by [`Self::sample_for_key32`].
    pub fn recover_secret_key32(&self) -> Result<[u8; 32], AdaptorError> {
        if self.y.len() < WITNESS_KEY_RINGS || self.witness_bound <= 0 {
            return Err(AdaptorError::ExtractedWitnessInvalid);
        }
        let max_b = self.witness_bound as u64;
        let mut out = [0u8; 32];
        for bit_idx in 0..256usize {
            let coeff = centered_fp(self.y[bit_idx / DEG71].0[bit_idx % DEG71]);
            if coeff == 0 || coeff.unsigned_abs() > max_b {
                return Err(AdaptorError::ExtractedWitnessInvalid);
            }
            if coeff > 0 {
                out[bit_idx / 8] |= 1u8 << (bit_idx % 8);
            }
        }
        Ok(out)
    }
}

/// Standard non-adaptor post-quantum signature on `msg` using OS CSPRNG (`/dev/urandom`),
/// producing the exact same [`PqSignature`] wire format verified by [`verify`].
pub fn sign(sk: &PqSecretKey, msg: &[u8]) -> Result<PqSignature, AdaptorError> {
    let mut rng = XofRng::from_os().map_err(|_| AdaptorError::Entropy)?;
    sign_with_rng(sk, msg, &mut rng)
}

/// Deterministic-RNG entrypoint for [`sign`].
pub fn sign_with_rng(
    sk: &PqSecretKey,
    msg: &[u8],
    rng: &mut XofRng,
) -> Result<PqSignature, AdaptorError> {
    sk.pk.params.validate()?;
    let params = &sk.pk.params;
    let m = params.vec_len();
    let gamma_sig = params.gamma_sig() as u64;
    let s_ntt: Vec<Ring71Ntt> = sk.s.iter().map(Ring71Coeff::to_ntt).collect();

    for _ in 0..MAX_REJECTION_TRIALS {
        let r = sample_bounded_rings(rng, m, params.gamma_1);
        let w = mul_a_full(&sk.pk.a_left_ntt, params.module_rank(), params.left_cols(), &r);
        let c_tilde = hash_commitment(&sk.pk, msg, &w);
        let c_ntt = expand_challenge_poly(&c_tilde, params.tier).to_ntt();
        let z = add_vec_chal_prod(&r, &c_ntt, &s_ntt);
        if vec_norm_inf(&z) <= gamma_sig {
            return Ok(PqSignature {
                params_digest: sk.pk.params_digest,
                c_tilde,
                z,
            });
        }
    }
    Err(AdaptorError::RejectionLimitExceeded)
}

/// Generate a post-quantum pre-signature on `msg` locked to `statement_y` (`Y = A_full * y`) using
/// OS CSPRNG (`/dev/urandom`), enforcing the **tightened** rejection domain
/// `[-(gamma_1 - beta - B_y), gamma_1 - beta - B_y]` to eliminate boundary abort leakage.
pub fn presign(
    sk: &PqSecretKey,
    msg: &[u8],
    statement_y: &PqStatementY,
) -> Result<PqPreSignature, AdaptorError> {
    let mut rng = XofRng::from_os().map_err(|_| AdaptorError::Entropy)?;
    presign_with_rng(sk, msg, statement_y, &mut rng)
}

/// Deterministic-RNG entrypoint for [`presign`].
pub fn presign_with_rng(
    sk: &PqSecretKey,
    msg: &[u8],
    statement_y: &PqStatementY,
    rng: &mut XofRng,
) -> Result<PqPreSignature, AdaptorError> {
    sk.pk.params.validate()?;
    if sk.pk.params_digest != statement_y.params_digest
        || statement_y.y_target.len() != sk.pk.params.module_rank()
    {
        return Err(AdaptorError::ParamsMismatch);
    }
    let params = &sk.pk.params;
    let m = params.vec_len();
    let gamma_pre = params.gamma_pre() as u64;
    let gamma_sig = params.gamma_sig() as u64;
    let s_ntt: Vec<Ring71Ntt> = sk.s.iter().map(Ring71Coeff::to_ntt).collect();

    for _ in 0..MAX_REJECTION_TRIALS {
        let r = sample_bounded_rings(rng, m, params.gamma_1);
        let mut w = mul_a_full(&sk.pk.a_left_ntt, params.module_rank(), params.left_cols(), &r);
        for (wi, yi) in w.iter_mut().zip(statement_y.y_target.iter()) {
            *wi = wi.add(yi);
        }
        let c_tilde = hash_commitment(&sk.pk, msg, &w);
        let c_ntt = expand_challenge_poly(&c_tilde, params.tier).to_ntt();
        let z_tilde = add_vec_chal_prod(&r, &c_ntt, &s_ntt);

        // STRICT tightened box: `||z_tilde||_inf <= gamma_1 - beta - B_y` guarantees both zero
        // secret leakage and 100% deterministic `||z_tilde + y||_inf <= gamma_1 - beta` on adapt.
        if vec_norm_inf(&z_tilde) <= gamma_pre {
            return Ok(PqPreSignature {
                params_digest: sk.pk.params_digest,
                gamma_pre,
                gamma_sig,
                c_tilde,
                z_tilde,
            });
        }
    }
    Err(AdaptorError::RejectionLimitExceeded)
}

/// Buyer/seller pre-verification check before locking on-chain payment: verifies the tightened
/// norm `||z_tilde||_inf <= gamma_1 - beta - B_y` and `H(pk, msg, A_full * z_tilde - c * pk + Y) == c_tilde`.
pub fn preverify(
    pk: &PqPublicKey,
    msg: &[u8],
    statement_y: &PqStatementY,
    presig: &PqPreSignature,
) -> bool {
    if pk.params.validate().is_err() {
        return false;
    }
    let k = pk.params.module_rank();
    let m = pk.params.vec_len();
    let gamma_pre = pk.params.gamma_pre() as u64;
    let gamma_sig = pk.params.gamma_sig() as u64;
    if pk.params_digest != statement_y.params_digest
        || pk.params_digest != presig.params_digest
        || pk.pk_t.len() != k
        || statement_y.y_target.len() != k
        || presig.z_tilde.len() != m
        || presig.gamma_pre != gamma_pre
        || presig.gamma_sig != gamma_sig
    {
        return false;
    }
    if vec_norm_inf(&presig.z_tilde) > gamma_pre {
        return false;
    }

    let c = expand_challenge_poly(&presig.c_tilde, pk.params.tier);
    let c_ntt = c.to_ntt();
    let az = mul_a_full(&pk.a_left_ntt, k, pk.params.left_cols(), &presig.z_tilde);
    let mut w_pre = Vec::with_capacity(k);
    for i in 0..k {
        let c_pk = c_ntt.mul(&pk.pk_t[i].to_ntt()).reduce();
        w_pre.push(az[i].sub(&c_pk).add(&statement_y.y_target[i]));
    }
    hash_commitment(pk, msg, &w_pre) == presig.c_tilde
}

/// Proof-carrying handle certifying that `presig` passed full [`preverify`] against
/// `(pk, msg, statement_y)` (prevents raw adaptation from disclosing `y` on a forged
/// `z_tilde = 0` pre-signature).
#[derive(Clone, Copy, Debug)]
pub struct VerifiedPreSignature<'a> {
    pk: &'a PqPublicKey,
    msg: &'a [u8],
    statement_y: &'a PqStatementY,
    presig: &'a PqPreSignature,
}

impl<'a> VerifiedPreSignature<'a> {
    /// Verify `(pk, msg, statement_y, presig)` and return a proof-carrying [`VerifiedPreSignature`].
    pub fn verify(
        pk: &'a PqPublicKey,
        msg: &'a [u8],
        statement_y: &'a PqStatementY,
        presig: &'a PqPreSignature,
    ) -> Result<Self, AdaptorError> {
        if !preverify(pk, msg, statement_y, presig) {
            return Err(AdaptorError::PreSignatureInvalid);
        }
        Ok(Self {
            pk,
            msg,
            statement_y,
            presig,
        })
    }

    /// Adapt this verified pre-signature with `witness_y` (`z = z_tilde + y`) AND confirm final
    /// signature validity [`verify`] BEFORE returning `sig`.
    pub fn adapt(&self, witness_y: &ShortWitness) -> Result<PqSignature, AdaptorError> {
        adapt(self, witness_y)
    }

    #[inline]
    pub fn presignature(&self) -> &'a PqPreSignature {
        self.presig
    }

    #[inline]
    pub fn statement_y(&self) -> &'a PqStatementY {
        self.statement_y
    }
}

/// Verify `(pk, msg, statement_y, presig)` and construct a [`VerifiedPreSignature`] required by
/// [`adapt`].
pub fn verify_presignature<'a>(
    pk: &'a PqPublicKey,
    msg: &'a [u8],
    statement_y: &'a PqStatementY,
    presig: &'a PqPreSignature,
) -> Result<VerifiedPreSignature<'a>, AdaptorError> {
    VerifiedPreSignature::verify(pk, msg, statement_y, presig)
}

/// Seller adapts a [`VerifiedPreSignature`] with short witness `witness_y` (`z = z_tilde + y`)
/// and verifies the final adapted signature against `(pk, msg)` BEFORE returning it.
pub fn adapt(
    verified: &VerifiedPreSignature<'_>,
    witness_y: &ShortWitness,
) -> Result<PqSignature, AdaptorError> {
    let presig = verified.presig;
    if presig.params_digest != witness_y.params_digest {
        return Err(AdaptorError::ParamsMismatch);
    }
    if presig.z_tilde.len() != witness_y.y.len() || witness_y.witness_bound <= 0 {
        return Err(AdaptorError::WitnessNormExceeded);
    }
    if vec_norm_inf(&witness_y.y) > (witness_y.witness_bound as u64) {
        return Err(AdaptorError::WitnessNormExceeded);
    }
    if vec_norm_inf(&presig.z_tilde) > presig.gamma_pre {
        return Err(AdaptorError::PreSignatureInvalid);
    }
    if presig.gamma_pre.saturating_add(witness_y.witness_bound as u64) != presig.gamma_sig {
        return Err(AdaptorError::PreSignatureInvalid);
    }
    let mut z: Vec<Ring71Coeff> = presig
        .z_tilde
        .iter()
        .zip(witness_y.y.iter())
        .map(|(zt, y)| zt.add(y))
        .collect();
    if vec_norm_inf(&z) > presig.gamma_sig {
        zeroize_rings(&mut z);
        return Err(AdaptorError::SignatureInvalid);
    }
    let sig = PqSignature {
        params_digest: presig.params_digest,
        c_tilde: presig.c_tilde,
        z,
    };
    if !verify(verified.pk, verified.msg, &sig) {
        return Err(AdaptorError::SignatureInvalid);
    }
    Ok(sig)
}

/// Standard public signature verifier (`||z||_inf <= gamma_1 - beta` and
/// `H(pk, msg, A_full * z - c * pk) == c_tilde` — zero knowledge of `statement_y` required.).
pub fn verify(pk: &PqPublicKey, msg: &[u8], sig: &PqSignature) -> bool {
    if pk.params.validate().is_err() {
        return false;
    }
    let k = pk.params.module_rank();
    let m = pk.params.vec_len();
    let gamma_sig = pk.params.gamma_sig() as u64;
    if pk.params_digest != sig.params_digest || pk.pk_t.len() != k || sig.z.len() != m {
        return false;
    }
    if vec_norm_inf(&sig.z) > gamma_sig {
        return false;
    }

    let c_ntt = expand_challenge_poly(&sig.c_tilde, pk.params.tier).to_ntt();
    let az = mul_a_full(&pk.a_left_ntt, k, pk.params.left_cols(), &sig.z);
    let mut w_ver = Vec::with_capacity(k);
    for i in 0..k {
        let c_pk = c_ntt.mul(&pk.pk_t[i].to_ntt()).reduce();
        w_ver.push(az[i].sub(&c_pk));
    }
    hash_commitment(pk, msg, &w_ver) == sig.c_tilde
}

/// Atomically extract short witness `y = z - z_tilde` from `(presig, sig, statement_y)`,
/// verifying `A_full * y == Y` and `||y||_inf <= B_y` with zero committee and zero escrow.
pub fn extract_witness(
    presig: &PqPreSignature,
    sig: &PqSignature,
    statement_y: &PqStatementY,
) -> Result<ShortWitness, AdaptorError> {
    extract_witness_with_bound(
        presig,
        sig,
        statement_y,
        statement_y.params.witness_bound as u64,
    )
}

/// General Module-SIS witness extractor checking the algebraic soundness bound
/// `||z - z_tilde||_inf <= B_extract = gamma_sig + gamma_pre` (`pq_adaptor_extract_sound`).
pub fn extract_relaxed_sis_witness(
    presig: &PqPreSignature,
    sig: &PqSignature,
    statement_y: &PqStatementY,
) -> Result<ShortWitness, AdaptorError> {
    extract_witness_with_bound(presig, sig, statement_y, statement_y.params.extract_bound())
}

fn extract_witness_with_bound(
    presig: &PqPreSignature,
    sig: &PqSignature,
    statement_y: &PqStatementY,
    max_norm: u64,
) -> Result<ShortWitness, AdaptorError> {
    statement_y.params.validate()?;
    if presig.params_digest != sig.params_digest
        || sig.params_digest != statement_y.params_digest
    {
        return Err(AdaptorError::ParamsMismatch);
    }
    if presig.c_tilde != sig.c_tilde {
        return Err(AdaptorError::CommitmentMismatch);
    }
    let m = statement_y.params.vec_len();
    let k = statement_y.params.module_rank();
    if presig.z_tilde.len() != m || sig.z.len() != m || statement_y.y_target.len() != k {
        return Err(AdaptorError::ExtractedWitnessInvalid);
    }
    let y: Vec<Ring71Coeff> = sig
        .z
        .iter()
        .zip(presig.z_tilde.iter())
        .map(|(zi, zti)| zi.sub(zti))
        .collect();
    if vec_norm_inf(&y) > max_norm {
        return Err(AdaptorError::ExtractedWitnessInvalid);
    }
    let ay = mul_a_full(
        &statement_y.a_left_ntt,
        k,
        statement_y.params.left_cols(),
        &y,
    );
    if ay != statement_y.y_target {
        return Err(AdaptorError::ExtractedWitnessInvalid);
    }
    Ok(ShortWitness {
        params_digest: statement_y.params_digest,
        witness_bound: i64::try_from(max_norm).unwrap_or(i64::MAX),
        y,
    })
}

/// Delivery envelope for arbitrary bytes. Its payload digest and byte-stream
/// encoding differ from the three-block word commitment in
/// `dsig_field::drglink::drglink_bus_commit48`. Preserve this wire format:
/// `TurboSHAKE256("DRGLINK/BUS/v1" || bus_schema || payload_digest32 || bus_salt)[0..48]`.
pub fn compute_drglink_bus_commit48(
    bus_schema: &[u8; 8],
    payload: &[u8],
    bus_salt: &[u8; 32],
) -> [u8; 48] {
    let mut ph = TurboShake256::new(TURBOSHAKE_DOMAIN);
    ph.absorb(b"DRG/PQ-ADAPTOR/PAYLOAD-DIGEST/v1");
    ph.absorb_u64(payload.len() as u64);
    ph.absorb(payload);
    let payload_digest = ph.digest32();

    let mut bus = TurboShake256::new(TURBOSHAKE_DOMAIN);
    bus.absorb(b"DRGLINK/BUS/v1");
    bus.absorb(bus_schema);
    bus.absorb(&payload_digest);
    bus.absorb(bus_salt);
    let mut out = [0u8; 48];
    bus.squeeze(&mut out);
    out
}

/// Seal a `.zolean` theorem certificate / answer / patch payload for an atomic witness-for-payment
/// swap under OS CSPRNG (`/dev/urandom`), returning `(statement_y, witness_y, envelope)`.
pub fn seal_drglink_witness_payload(
    params: PqAdaptorParams,
    bus_schema: [u8; 8],
    payload: &[u8],
) -> Result<(PqStatementY, ShortWitness, DrgLinkWitnessEnvelope), AdaptorError> {
    let mut rng = XofRng::from_os().map_err(|_| AdaptorError::Entropy)?;
    seal_drglink_witness_payload_with_rng(params, bus_schema, payload, &mut rng)
}

/// Deterministic-RNG entrypoint for [`seal_drglink_witness_payload`].
pub fn seal_drglink_witness_payload_with_rng(
    params: PqAdaptorParams,
    bus_schema: [u8; 8],
    payload: &[u8],
    rng: &mut XofRng,
) -> Result<(PqStatementY, ShortWitness, DrgLinkWitnessEnvelope), AdaptorError> {
    let mut secret_key32 = [0u8; 32];
    let mut bus_salt = [0u8; 32];
    rng.fill(&mut secret_key32);
    rng.fill(&mut bus_salt);
    let (statement_y, witness_y) =
        ShortWitness::sample_for_key32_with_rng(params, &secret_key32, rng)?;
    let bus_commit48 = compute_drglink_bus_commit48(&bus_schema, payload, &bus_salt);
    let aad = hash_envelope_aad(&statement_y, &bus_schema, &bus_commit48);

    let mut plain_with_salt = Vec::with_capacity(32 + payload.len());
    plain_with_salt.extend_from_slice(&bus_salt);
    plain_with_salt.extend_from_slice(payload);

    let siv_tag = PAYLOAD_SIV.tag(&secret_key32, &aad, &plain_with_salt);
    let ciphertext_with_salt = PAYLOAD_SIV.xor(&secret_key32, &aad, &siv_tag, &plain_with_salt);
    zeroize_bytes(&mut secret_key32);
    zeroize_bytes(&mut bus_salt);
    zeroize_bytes(&mut plain_with_salt);
    Ok((
        statement_y,
        witness_y,
        DrgLinkWitnessEnvelope {
            bus_schema,
            bus_commit48,
            ciphertext_with_salt,
            siv_tag,
        },
    ))
}

/// Open and verify a [`DrgLinkWitnessEnvelope`] using the [`ShortWitness`] extracted on-chain via
/// [`extract_witness`], returning `(verified_payload, verified_bus_salt)`.
pub fn open_drglink_witness_payload(
    statement_y: &PqStatementY,
    envelope: &DrgLinkWitnessEnvelope,
    extracted_witness: &ShortWitness,
) -> Result<(Vec<u8>, [u8; 32]), AdaptorError> {
    if statement_y.params_digest != extracted_witness.params_digest
        || envelope.ciphertext_with_salt.len() < 32
    {
        return Err(AdaptorError::PayloadVerificationFailed);
    }
    let mut secret_key32 = extracted_witness.recover_secret_key32()?;
    let aad = hash_envelope_aad(statement_y, &envelope.bus_schema, &envelope.bus_commit48);
    let mut plain_with_salt = PAYLOAD_SIV.xor(
        &secret_key32,
        &aad,
        &envelope.siv_tag,
        &envelope.ciphertext_with_salt,
    );
    let expected_siv = PAYLOAD_SIV.tag(&secret_key32, &aad, &plain_with_salt);
    zeroize_bytes(&mut secret_key32);
    let mut siv_diff = 0u8;
    for (a, b) in expected_siv.iter().zip(envelope.siv_tag.iter()) {
        siv_diff |= a ^ b;
    }
    if siv_diff != 0 {
        zeroize_bytes(&mut plain_with_salt);
        return Err(AdaptorError::PayloadVerificationFailed);
    }
    let mut bus_salt = [0u8; 32];
    bus_salt.copy_from_slice(&plain_with_salt[..32]);
    let payload = plain_with_salt[32..].to_vec();
    zeroize_bytes(&mut plain_with_salt);
    let expected_bus = compute_drglink_bus_commit48(&envelope.bus_schema, &payload, &bus_salt);
    let mut bus_diff = 0u8;
    for (a, b) in expected_bus.iter().zip(envelope.bus_commit48.iter()) {
        bus_diff |= a ^ b;
    }
    if bus_diff != 0 {
        zeroize_bytes(&mut bus_salt);
        return Err(AdaptorError::PayloadVerificationFailed);
    }
    Ok((payload, bus_salt))
}

pub(crate) fn expand_a_left_ntt(params: &PqAdaptorParams) -> Vec<Ring71Ntt> {
    let k = params.module_rank();
    let cols = params.left_cols();
    let mut xof = TurboShake256::new(TURBOSHAKE_DOMAIN);
    xof.absorb(b"DRG/PQ-ADAPTOR/CRS-A-LEFT/v1");
    xof.absorb(&params.crs_seed);
    xof.absorb_u32(k as u32);
    xof.absorb_u32(cols as u32);
    (0..(k * cols))
        .map(|_| Ring71Coeff(core::array::from_fn(|_| xof.squeeze_fp())).to_ntt())
        .collect()
}

/// Compute `A_full * v = A_left * v[0..left_cols] + v[left_cols..left_cols + k] in R_q^k`.
pub(crate) fn mul_a_full(
    a_left_ntt: &[Ring71Ntt],
    k: usize,
    left_cols: usize,
    v: &[Ring71Coeff],
) -> Vec<Ring71Coeff> {
    debug_assert_eq!(a_left_ntt.len(), k * left_cols);
    debug_assert_eq!(v.len(), left_cols + k);
    let v_left_ntt: Vec<Ring71Ntt> = v[..left_cols].iter().map(Ring71Coeff::to_ntt).collect();
    let mut out = Vec::with_capacity(k);
    for r in 0..k {
        let mut acc = Ring71Acc::ZERO;
        for c in 0..left_cols {
            acc.add_assign(&a_left_ntt[r * left_cols + c].mul(&v_left_ntt[c]));
        }
        out.push(acc.reduce().add(&v[left_cols + r]));
    }
    out
}

/// Compute `A_full^T * g in R_q^{left_cols + k}` where `A_full = [A_left | I_k]`.
pub(crate) fn mul_a_full_transpose(
    a_left_ntt: &[Ring71Ntt],
    k: usize,
    left_cols: usize,
    g: &[Ring71Coeff],
) -> Vec<Ring71Coeff> {
    debug_assert_eq!(a_left_ntt.len(), k * left_cols);
    debug_assert_eq!(g.len(), k);
    let g_ntt: Vec<Ring71Ntt> = g.iter().map(Ring71Coeff::to_ntt).collect();
    let mut out = Vec::with_capacity(left_cols + k);
    for c in 0..left_cols {
        let mut acc = Ring71Acc::ZERO;
        for r in 0..k {
            acc.add_assign(&a_left_ntt[r * left_cols + c].mul(&g_ntt[r]));
        }
        out.push(acc.reduce());
    }
    out.extend_from_slice(g);
    out
}

fn add_vec_chal_prod(
    r: &[Ring71Coeff],
    c_ntt: &Ring71Ntt,
    s_ntt: &[Ring71Ntt],
) -> Vec<Ring71Coeff> {
    r.iter()
        .zip(s_ntt.iter())
        .map(|(ri, si_ntt)| ri.add(&c_ntt.mul(si_ntt).reduce()))
        .collect()
}

fn hash_commitment(pk: &PqPublicKey, msg: &[u8], w_commit: &[Ring71Coeff]) -> [u8; 32] {
    let mut h = TurboShake256::new(TURBOSHAKE_DOMAIN);
    h.absorb(b"DRG/PQ-ADAPTOR/FS-COMMIT/v1");
    h.absorb(&pk.params_digest);
    for t_i in &pk.pk_t {
        h.absorb(&t_i.to_wire_bytes());
    }
    h.absorb_u64(msg.len() as u64);
    h.absorb(msg);
    for w_i in w_commit {
        h.absorb(&w_i.to_wire_bytes());
    }
    h.digest32()
}

fn expand_challenge_poly(c_tilde: &[u8; 32], tier: SecurityTier) -> Ring71Coeff {
    let mut tr = Transcript::new(b"DRG/PQ-ADAPTOR/CHAL-POLY/v1");
    sample_chal71_for_tier(&mut tr, b"c_tilde", c_tilde, tier)
}

fn sample_bounded_rings(rng: &mut XofRng, count: usize, bound: i64) -> Vec<Ring71Coeff> {
    debug_assert!(bound >= 0);
    let span = (2 * (bound as u64)) + 1;
    let limit = u64::MAX - (u64::MAX % span);
    (0..count)
        .map(|_| {
            let coeffs: [Fp; DEG71] = core::array::from_fn(|_| {
                let r = loop {
                    let v = rng.next_u64();
                    if v < limit {
                        break v % span;
                    }
                };
                fp_from_signed((r as i64) - bound)
            });
            Ring71Coeff(coeffs)
        })
        .collect()
}

fn vec_norm_inf(v: &[Ring71Coeff]) -> u64 {
    v.iter().map(Ring71Coeff::norm_inf).max().unwrap_or(0)
}

fn hash_envelope_aad(
    statement_y: &PqStatementY,
    bus_schema: &[u8; 8],
    bus_commit48: &[u8; 48],
) -> [u8; 32] {
    let mut h = TurboShake256::new(TURBOSHAKE_DOMAIN);
    h.absorb(b"DRG/PQ-ADAPTOR/DRGLINK-AAD/v1");
    h.absorb(&statement_y.params_digest);
    for yi in &statement_y.y_target {
        h.absorb(&yi.to_wire_bytes());
    }
    h.absorb(bus_schema);
    h.absorb(bus_commit48);
    h.digest32()
}

const PAYLOAD_SIV: Siv =
    Siv { tag: b"DRG/PQ-ADAPTOR/SIV-TAG/v1", stream: b"DRG/PQ-ADAPTOR/SIV-STREAM/v1" };

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn pq_adaptor_sis_rank_pins_and_direct_sign_parity() {
        for tier in [SecurityTier::Everyday80, SecurityTier::Standard128] {
            let params = PqAdaptorParams::new(tier);
            params.validate().expect("valid tier params");
            assert_eq!(
                sis_rank_ring71_for_tier(params.sis_beta_sq(), params.module_rank(), tier),
                params.module_rank(),
                "Module-SIS rank must meet Core-SVP floor for {tier:?}"
            );
            let (pk, sk) = PqSecretKey::keygen(params).expect("OS keygen");
            let msg = b"direct-onchain-transfer-tx-v1";
            let sig = sign(&sk, msg).expect("direct sign");
            assert!(verify(&pk, msg, &sig));
            assert!(!verify(&pk, b"tampered-tx", &sig));
        }
    }

    #[test]
    fn atomic_proof_for_payment_drglink_zolean_swap_zero_committee() {
        let params = PqAdaptorParams::default(); // Standard128
        let (buyer_pk, buyer_sk) = PqSecretKey::keygen_default().expect("buyer OS keygen");

        // 1. Seller seals a `.zolean` theorem certificate under `DRGLINK/BUS/v1` + short lattice witness `y`.
        let cert_payload = b"zolean-cert:forall x, P(x) -> Q(x):verified-root-0x99aa";
        let (statement_y, seller_witness_y, envelope) =
            seal_drglink_witness_payload(params, *b"ZOLCERT1", cert_payload)
                .expect("seller seals payload");

        // 2. Buyer pre-signs payment transaction locked to `statement_y` and both parties `preverify`.
        let payment_tx = b"pay:100_DRG:buyer->seller:swap_nonce=77";
        let presig = presign(&buyer_sk, payment_tx, &statement_y).expect("buyer presign");
        assert!(preverify(&buyer_pk, payment_tx, &statement_y, &presig));
        assert!(!preverify(&buyer_pk, b"wrong-tx", &statement_y, &presig));

        // Pre-signature is NOT yet a valid on-chain signature (`verify` rejects `z_tilde`.).
        let premature_sig = PqSignature {
            params_digest: presig.params_digest,
            c_tilde: presig.c_tilde,
            z: presig.z_tilde.clone(),
        };
        assert!(!verify(&buyer_pk, payment_tx, &premature_sig));

        // 3. Seller adapts verified `presig` with `seller_witness_y` (0 aborts) and claims payment on-chain.
        let verified_presig =
            verify_presignature(&buyer_pk, payment_tx, &statement_y, &presig).expect("verify presig");
        let onchain_sig = verified_presig.adapt(&seller_witness_y).expect("seller adapt");
        assert!(verify(&buyer_pk, payment_tx, &onchain_sig));

        // 4. Buyer extracts `y = z - z_tilde` directly from on-chain `onchain_sig` + `presig` and
        //    opens the `DRGLINK/BUS/v1`-verified `.zolean` certificate.
        let extracted_y =
            extract_witness(&presig, &onchain_sig, &statement_y).expect("atomic witness extract");
        assert_eq!(extracted_y.y, seller_witness_y.y);
        let (opened_cert, _) = open_drglink_witness_payload(&statement_y, &envelope, &extracted_y)
            .expect("open DRGLINK/BUS/v1 payload");
        assert_eq!(opened_cert, cert_payload);
    }

    #[test]
    fn tightened_box_rejects_untightened_boundary_and_malicious_tampering() {
        let params = PqAdaptorParams::new(SecurityTier::Everyday80);
        let mut rng = XofRng::from_seed([0x5C; 32]);
        let (pk, sk) = PqSecretKey::keygen_with_rng(params, &mut rng).expect("keygen");
        let (stmt_y, wit_y) = ShortWitness::sample_random_with_rng(params, &mut rng).expect("wit");
        let (other_stmt, other_wit) =
            ShortWitness::sample_random_with_rng(params, &mut rng).expect("other wit");

        let msg = b"knowledge-market-order-42";
        let presig = presign_with_rng(&sk, msg, &stmt_y, &mut rng).expect("presign");
        assert!(preverify(&pk, msg, &stmt_y, &presig));
        assert!(!preverify(&pk, msg, &other_stmt, &presig));

        // Boundary tamper: inflating a `z_tilde` coordinate into `(gamma_pre, gamma_sig]` MUST be
        // rejected by `preverify` and `verify_presignature` (preventing untightened boundary sign leakage.).
        let mut untightened_presig = presig.clone();
        untightened_presig.z_tilde[0].0[0] = fp_from_signed(params.gamma_pre() + 1);
        assert!(!preverify(&pk, msg, &stmt_y, &untightened_presig));
        assert!(verify_presignature(&pk, msg, &stmt_y, &untightened_presig).is_err());

        // forged `z_tilde = 0` pre-signature CANNOT construct `VerifiedPreSignature`,
        // preventing witness disclosure without a valid payment pre-signature.
        let forged_zero_presig = PqPreSignature {
            params_digest: presig.params_digest,
            gamma_pre: presig.gamma_pre,
            gamma_sig: presig.gamma_sig,
            c_tilde: [0x5Au8; 32],
            z_tilde: vec![Ring71Coeff::ZERO; presig.z_tilde.len()],
        };
        assert!(verify_presignature(&pk, msg, &stmt_y, &forged_zero_presig).is_err());

        // Out-of-norm witness must be rejected by `adapt`.
        let verified_presig = verify_presignature(&pk, msg, &stmt_y, &presig).expect("valid presig");
        let mut bad_wit = wit_y.clone();
        bad_wit.y[0].0[0] = fp_from_signed(params.witness_bound + 1);
        assert_eq!(adapt(&verified_presig, &bad_wit), Err(AdaptorError::WitnessNormExceeded));

        // Adapting with a valid-norm witness for the WRONG statement `other_stmt` now fails
        // INSIDE `adapt` (before returning or disclosing any adapted signature).
        assert_eq!(adapt(&verified_presig, &other_wit), Err(AdaptorError::SignatureInvalid));

        // overflowing `eta_sk = 1 << 61` decoded from untrusted wire bytes MUST
        // return `Err(InvalidParameters)` without panicking or wrapping `beta_sk` to 0.
        let mut bad_pk_bytes = pk.to_bytes();
        bad_pk_bytes[33..41].copy_from_slice(&(1i64 << 61).to_le_bytes());
        assert_eq!(PqPublicKey::from_bytes(&bad_pk_bytes), Err(AdaptorError::InvalidParameters));

        // Unrelated direct signature on the same message has a different `c_tilde` -> `CommitmentMismatch`.
        let unrelated_sig = sign_with_rng(&sk, msg, &mut rng).expect("unrelated sign");
        assert_eq!(
            extract_witness(&presig, &unrelated_sig, &stmt_y),
            Err(AdaptorError::CommitmentMismatch)
        );
    }

    #[test]
    fn weak_eta2_params_rejected_and_secrets_redacted_in_debug() {
        for tier in [SecurityTier::Everyday80, SecurityTier::Standard128] {
            let mut weak_sk = PqAdaptorParams::new(tier);
            weak_sk.eta_sk = 2;
            assert_eq!(weak_sk.validate(), Err(AdaptorError::InvalidParameters));
            assert!(PqSecretKey::keygen(weak_sk).is_err());

            let mut weak_wit = PqAdaptorParams::new(tier);
            weak_wit.witness_bound = 2;
            assert_eq!(weak_wit.validate(), Err(AdaptorError::InvalidParameters));
            assert!(ShortWitness::sample_random(weak_wit).is_err());
        }

        let params = PqAdaptorParams::new(SecurityTier::Everyday80);
        let mut rng = XofRng::from_seed([0x91; 32]);
        let (_, sk) = PqSecretKey::keygen_with_rng(params, &mut rng).expect("keygen");
        let (_, wit) = ShortWitness::sample_random_with_rng(params, &mut rng).expect("wit");
        assert!(format!("{sk:?}").contains("<redacted>"));
        assert!(format!("{wit:?}").contains("<redacted>"));
    }
}
