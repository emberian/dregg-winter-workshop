//! Unbounded-Hop (`H = infinity`) Constant-Norm Post-Quantum `Ring71` PTLCs & General
//! `K`-Network Directed Conservation-Cycle Netting.
//!
//! # Cryptographic Architecture
//!
//! 1. **Unbounded-Hop Constant-Norm Witness Decoupling (`ShortWitness::sample_for_key32_from_seed`):**
//!    - Naive additive lattice PTLCs (`y_k = y_{k+1} + r_k`) accumulate norm linearly in `H`, forcing
//!      an arbitrary `H <= H_max` cap.
//!    - Naive 2-valued sign-flip PTLCs (`y_k in {-B, +B}^m`) collapse modulo `p61` upon multiplying
//!      `Y + B * A * 1` by `(2B)^{-1} mod p61` into binary-LWE (`sigma = 0.5`, BKZ `beta ~ 20`).
//!    - Naive wide sign-flip PTLCs without fresh per-hop magnitudes leak `|y_k[i]| == |y_{k+1}[i]|`
//!      across all `70 * m` coordinates after on-chain settlement.
//!    - Here, every hop `k in {0, ..., H - 1}` carries an independent 256-bit sign payload
//!      `s_k = s_{k+1} ^ delta_k` embedded with fresh per-hop magnitudes `m_k(rho_k) in [1, 2^17]^256`
//!      and fresh tail noise `u_k(rho_k) in [-2^17, 2^17]^{70*m - 256}` derived from the onion seed
//!      `rho_k`. Consequently `||y_k||_inf <= 2^17` holds at **every** hop with `0` growth in `H`,
//!      preserving BKZ Core-SVP security (`beta = 548..770` at `Standard128` via
//!      [`assert_lwe_security_tier`]) and exact `0` post-settlement total-variation distance from
//!      independent transactions (`Dsig.Crypto.PqPtlcUnboundedHops.ptlc_post_settlement_prhl_zero_loss`).
//!
//! 2. **Zero-Hash Pre-Forward Hop-Consistency Proof ([`PtlcHopLinkProof`]):**
//!    - Intersection Vat `B_k` receives `(delta_k, rho_k)` in its onion payload, making `m_k(rho_k)`
//!      and `u_k(rho_k)` public constants to `B_k`. Thus `y_k = Embed(s_{k+1} ^ delta_k; rho_k)` is
//!      an explicit **affine** function of the 256 sign bits `s_{k+1}`.
//!    - Furthermore, every sign coordinate `y_{k+1}[i] in [-2^17, -1] U [1, 2^17]` (`i < 256`) admits
//!      an exact **affine** 18-bit decomposition with zero quadratic sign-magnitude gates:
//!      `y_{k+1}[i] = (2^17 + 1) * s_i + sum_{j=0}^{16} 2^j * e_{i,j} - 2^17`,
//!      and every tail coordinate `y_{k+1}[t] in [-2^17, 2^17]` (`t >= 256`) admits an exact 19-bit
//!      affine decomposition `sum_{j=0}^{17} 2^j * b_{t,j} + b_{t,18} - 2^17`.
//!    - [`prove_hop_link`] proves knowledge of the binary vector `b in {0, 1}^N` satisfying both
//!      `A_full * y_{k+1}(b) == Y_{k+1}` and `A_full * Embed(s_{k+1} ^ delta_k; rho_k) == Y_k`
//!      entirely over `Ring71 = Z_{p61}[X] / Phi_71(X)` using:
//!      * a Module-LWE hiding Ajtai commitment (`assert_lwe_security_tier` + `sis_rank_ring71_for_tier`),
//!      * a 256-row masked `FastBool` ternary `(-1, 0, 0, +1)` infinity-norm projection (`0`-leakage
//!        shifted-box rejection sampling, preventing wraparound in the unweighted Booleanity lift
//!        `N * (2 * T_proj) * (2 * T_proj + 1) < p61`),
//!      * `lambda = 3` `Ring71` trace-dual linear checks (`1 / p61^3 < 2^-182`),
//!      * the `Phi_71` binary-chain quadratic identity (`Dsig.Crypto.Phi71LnpLiteZk`) opened under a
//!        single palindromic challenge `c in C_71^+` (`sigma_{-1}(c) = c`, `|C_71^+| > 2^{136.7}` at
//!        `Standard128`) with tightened uniform-box rejection sampling (exact HVZK in the MLWE hybrid).
//!
//! 3. **Symmetric Non-Execution Griefing Bonds ([`PtlcEscrowTerms`]) & General `K`-Network
//!    Conservation-Cycle Netting ([`detect_and_clear_conservation_cycles`]):**
//!    - Eliminates the free American option on cross-asset hops via symmetric sender/counterparty
//!      griefing bonds with strict timelock monotonicity.
//!    - Detects arbitrary-length directed simple cycles `N_1 -> N_2 -> ... -> N_K -> N_1` (`K >= 2`)
//!      with exact integer rate-product feasibility (`prod min_buy <= prod sell`), clears maximum
//!      conserving native flow without minting any wrapped IOU tokens, and settles every cycle
//!      atomically over a closed `K`-hop `Ring71` PTLC ring.

use core::fmt;
use std::collections::{BTreeMap, BTreeSet};

use dsig_field::fp::{Fp, P};
use dsig_field::keccak::TurboShake256;
use dsig_field::par;
use dsig_field::rng::XofRng;
use dsig_field::transcript::{Transcript, WordChannel};
use dsig_lattice_pcs::ring71::{
    DEG71, Ring71Acc, Ring71Coeff, Ring71Ntt, centered_fp, decompose_balanced71_into, dot71,
    fp_from_signed, sample_uniform71, sis_rank_ring71_for_tier,
};
use num_bigint::BigUint;
use num_traits::Zero;

pub use dsig_lattice_pcs::ring71::SecurityTier;

use crate::lwe_estimator::{
    assert_lwe_security_tier, uniform_lwe_sigma, zeroize_bytes,
};
use crate::pq_adaptor_sig::{
    AdaptorError, PqAdaptorParams, PqPreSignature, PqPublicKey, PqSecretKey, PqSignature,
    PqStatementY, ShortWitness, adapt, expand_a_left_ntt, extract_witness, mul_a_full_transpose,
    presign_with_rng, verify, verify_presignature,
};

/// RFC 9861 `TurboSHAKE256` domain byte (`0x1F`).
const TURBOSHAKE_DOMAIN: u8 = 0x1F;

/// Fixed per-hop short-witness infinity norm bound `B_y = 2^17` (`0` growth with path length `H`).
pub const PTLC_WITNESS_BOUND: i64 = 1i64 << 17;

/// Number of sign-encoded payload bits per hop (`256` bits = `32` bytes).
pub const PTLC_SIGN_BITS: usize = 256;

/// Magnitude-offset bit width per sign coordinate (`a_i - 1 in [0, 2^17 - 1]`).
pub const PTLC_MAG_BITS: usize = 17;

/// Total bits per sign coordinate (`1` sign bit + `17` magnitude-offset bits).
pub const PTLC_SIGN_COORD_TOTAL_BITS: usize = 1 + PTLC_MAG_BITS;

/// Bit width per tail coordinate covering `[-2^17, +2^17]` via weights `[2^0..2^17, 1]` and offset `-2^17`.
pub const PTLC_TAIL_BITS: usize = 19;

/// Number of independent `FastBool` ternary `(-1, 0, 0, +1)` projection rows (`2^-256` anti-concentration).
pub const PTLC_PROJ_ROWS: usize = 256;

/// `Ring71` elements holding `256` projection coordinates (`4 * 70 = 280 >= 256`).
pub const PTLC_PROJ_RINGS: usize = 4;

/// Balanced base-`2^7` limbs representing each `y_proj[r] in [-1_000_000, 1_000_000]`.
pub const PTLC_PROJ_LIMB_BITS: u32 = 7;
pub const PTLC_PROJ_LIMBS: usize = 3;
pub const PTLC_PROJ_LIMB_MAX: i64 = 64;

/// Shifted-box projection parameters: `M_proj = 1_000_000`, honest bound `B_proj = 4_096`,
/// acceptance radius `T_proj = M_proj - B_proj = 995_904` (8.7x below `p61` Booleanity wraparound).
pub const PTLC_PROJ_MASK_MAX: i64 = 1_000_000;
pub const PTLC_PROJ_HONEST_BOUND: i64 = 4_096;
pub const PTLC_PROJ_ACCEPT_MAX: i64 = PTLC_PROJ_MASK_MAX - PTLC_PROJ_HONEST_BOUND;

/// Independent `Ring71` trace-dual aggregation copies (`1 / p61^3 < 2^-182`).
pub const PTLC_TRACE_COPIES: usize = 3;

/// Maximum rejection-sampling trials per stage (`> 256` consecutive failures has prob `< 2^-128`).
pub const PTLC_MAX_REJECTION_TRIALS: usize = 256;

/// Commitment blinder infinity bound `eta_blind = 16`.
const PTLC_BLIND_ETA: i64 = 16;

/// Errors returned by unbounded-hop `Ring71` PTLC proof, setup, settlement, and cycle netting.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PtlcError {
    Adaptor(AdaptorError),
    InvalidParameters(&'static str),
    Entropy,
    ProofGenerationFailed(&'static str),
    ProofVerificationFailed(&'static str),
    EscrowTermsInvalid(&'static str),
    TimelockViolation(&'static str),
    HopMismatch(&'static str),
    ConservationViolation(&'static str),
}

impl From<AdaptorError> for PtlcError {
    fn from(e: AdaptorError) -> Self {
        Self::Adaptor(e)
    }
}

/// Bitwise XOR of two 256-bit hop secrets / masks.
#[inline]
pub fn xor_key32(a: &[u8; 32], b: &[u8; 32]) -> [u8; 32] {
    core::array::from_fn(|i| a[i] ^ b[i])
}

/// Private onion hop payload delivered by the sender to intersection Vat `B_k`:
/// - `delta_k`: 256-bit XOR mask linking `s_k = s_{k+1} ^ delta_k`,
/// - `rho_k`: 256-bit seed expanding hop `k`'s fresh magnitudes `m_k(rho_k) in [1, 2^17]^256`
///   and tail noise `u_k(rho_k) in [-2^17, 2^17]^{70*m - 256}`.
#[derive(Clone, PartialEq, Eq)]
pub struct PtlcOnionHopPayload {
    pub delta_k: [u8; 32],
    pub rho_k: [u8; 32],
}

impl fmt::Debug for PtlcOnionHopPayload {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PtlcOnionHopPayload")
            .field("delta_k", &"<redacted>")
            .field("rho_k", &"<redacted>")
            .finish()
    }
}

impl Drop for PtlcOnionHopPayload {
    fn drop(&mut self) {
        zeroize_bytes(&mut self.delta_k);
        zeroize_bytes(&mut self.rho_k);
    }
}

// =================================================================================================
// 1. Symmetric Non-Execution Griefing Bond Escrow (`PtlcEscrowTerms`)
// =================================================================================================

/// Conservative per-network slot-to-UTC clock conversion parameters (`H-06`) enabling safe
/// real-time timelock monotonicity checks across heterogeneous networks with different genesis
/// timestamps and slot durations.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PtlcNetworkClockSpec {
    /// Network genesis Unix timestamp in whole seconds.
    pub genesis_ts_sec: u64,
    /// Conservative slot duration in milliseconds (`>= 1`).
    pub slot_duration_ms: u64,
    /// Conservative clock-skew / finality safety margin in seconds.
    pub clock_skew_margin_sec: u64,
}

/// Canonical session/hop context absorbed with explicit length prefixes into every
/// [`PtlcHopLinkProof`] transcript (`H-06`, `H-08`, `X-03`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PtlcHopContext {
    /// Globally unique 32-byte escrow/session identifier for this hop.
    pub escrow_id: [u8; 32],
    /// Native network scope label (length-prefixed on absorption).
    pub network_scope: String,
    /// Zero-based hop index along the path or ring.
    pub hop_idx: u32,
    /// Absolute expiry deadline in UTC seconds (or normalized monotonic epoch).
    pub expiry_ts_sec: u64,
}

impl PtlcHopContext {
    /// Default standalone context bound to `(y_k, y_next)` for standalone unit proofs where no
    /// outer session escrow has been constructed yet.
    pub fn standalone_for(y_k_stmt: &PqStatementY, y_next_stmt: &PqStatementY) -> Self {
        let mut h = TurboShake256::new(TURBOSHAKE_DOMAIN);
        h.absorb(b"DRG/PQ-PTLC/STANDALONE-ESCROW/v1");
        h.absorb(&y_k_stmt.params_digest);
        for y in &y_k_stmt.y_target {
            h.absorb(&y.to_wire_bytes());
        }
        for y in &y_next_stmt.y_target {
            h.absorb(&y.to_wire_bytes());
        }
        Self {
            escrow_id: h.digest32(),
            network_scope: "standalone".to_string(),
            hop_idx: 0,
            expiry_ts_sec: 0,
        }
    }

    /// Derive a canonical hop context for hop `hop_idx` inside a multi-hop PTLC session.
    pub fn for_session_hop(
        session_id: &[u8; 32],
        hop_idx: usize,
        desc: &PtlcHopDescriptor,
        y_k_stmt: &PqStatementY,
    ) -> Self {
        let mut h = TurboShake256::new(TURBOSHAKE_DOMAIN);
        h.absorb(b"DRG/PQ-PTLC/HOP-ESCROW-ID/v1");
        h.absorb(session_id);
        h.absorb_u32(hop_idx as u32);
        h.absorb_u32(desc.network_label.len() as u32);
        h.absorb(desc.network_label.as_bytes());
        h.absorb_u64(desc.escrow.timelock_expiry_slot);
        h.absorb_u32(desc.payment_msg.len() as u32);
        h.absorb(&desc.payment_msg);
        for y in &y_k_stmt.y_target {
            h.absorb(&y.to_wire_bytes());
        }
        Self {
            escrow_id: h.digest32(),
            network_scope: desc.network_label.clone(),
            hop_idx: hop_idx as u32,
            expiry_ts_sec: desc.escrow.timelock_expiry_slot,
        }
    }

    fn absorb_into(&self, tr: &mut Transcript) {
        let mut h = TurboShake256::new(TURBOSHAKE_DOMAIN);
        h.absorb(b"DRG/PQ-PTLC/HOP-CTX/v1");
        h.absorb(&self.escrow_id);
        h.absorb_u32(self.network_scope.len() as u32);
        h.absorb(self.network_scope.as_bytes());
        h.absorb_u32(self.hop_idx);
        h.absorb_u64(self.expiry_ts_sec);
        tr.absorb_bytes(b"ptlc/hop-ctx", &h.digest32());
    }
}

/// Symmetric cross-asset PTLC escrow terms eliminating the free American option on cross-asset
/// hops: both the upstream sender and the downstream liquidity provider post non-execution /
/// liveness griefing bonds in native asset units.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PtlcEscrowTerms {
    /// Principal amount locked on this hop in the hop's native asset.
    pub principal_amount: u64,
    /// Routing fee paid to the downstream Vat upon atomic settlement.
    pub fee_amount: u64,
    /// Upstream non-execution griefing bond paid to the downstream LP if the hop times out without
    /// settlement (compensating cross-asset volatility option & capital lock cost).
    pub sender_grief_bond: u64,
    /// Downstream liveness bond slashed to the upstream sender if the Vat defaults after accepting
    /// a verified [`PtlcHopLinkProof`] and inbound lock.
    pub counterparty_liveness_bond: u64,
    /// Minimum required griefing bond ratio in basis points of `principal_amount` (e.g. `50` bps).
    pub min_grief_bond_bps: u16,
    /// Absolute timeout slot on this hop's native network (strictly decreasing along the path).
    pub timelock_expiry_slot: u64,
    /// Minimum slot buffer required between inbound and outbound timelocks (`T_k - T_{k+1}`).
    pub min_timelock_delta_slots: u64,
}

impl PtlcEscrowTerms {
    /// Validate positive principal, non-overflowing totals, and symmetric griefing-bond adequacy
    /// (preventing free American options when `min_grief_bond_bps > 0`).
    pub fn validate(&self) -> Result<(), PtlcError> {
        if self.principal_amount == 0 {
            return Err(PtlcError::EscrowTermsInvalid("principal_amount must be positive"));
        }
        if self.min_grief_bond_bps > 10_000 {
            return Err(PtlcError::EscrowTermsInvalid("min_grief_bond_bps exceeds 10_000"));
        }
        if self.timelock_expiry_slot == 0 || self.min_timelock_delta_slots == 0 {
            return Err(PtlcError::TimelockViolation(
                "timelock_expiry_slot and min_timelock_delta_slots must be positive",
            ));
        }
        let min_bond = ((u128::from(self.principal_amount) * u128::from(self.min_grief_bond_bps))
            .div_ceil(10_000)) as u64;
        if self.sender_grief_bond < min_bond || self.counterparty_liveness_bond < min_bond {
            return Err(PtlcError::EscrowTermsInvalid(
                "symmetric griefing bonds below min_grief_bond_bps floor (free option rejected)",
            ));
        }
        self.total_locked_collateral()?;
        Ok(())
    }

    /// Total native collateral locked across principal, fee, and both symmetric griefing bonds.
    pub fn total_locked_collateral(&self) -> Result<u128, PtlcError> {
        let mut total = u128::from(self.principal_amount);
        total = total
            .checked_add(u128::from(self.fee_amount))
            .ok_or(PtlcError::ConservationViolation("escrow collateral overflow"))?;
        total = total
            .checked_add(u128::from(self.sender_grief_bond))
            .ok_or(PtlcError::ConservationViolation("escrow collateral overflow"))?;
        total = total
            .checked_add(u128::from(self.counterparty_liveness_bond))
            .ok_or(PtlcError::ConservationViolation("escrow collateral overflow"))?;
        Ok(total)
    }

    /// Convert `timelock_expiry_slot` to a conservative Unix timestamp in seconds using `clock` (`H-06`).
    pub fn expiry_unix_ts_sec(&self, clock: &PtlcNetworkClockSpec) -> Result<u64, PtlcError> {
        if clock.slot_duration_ms == 0 {
            return Err(PtlcError::TimelockViolation("slot_duration_ms must be positive"));
        }
        let elapsed_ms = u128::from(self.timelock_expiry_slot)
            .checked_mul(u128::from(clock.slot_duration_ms))
            .ok_or(PtlcError::TimelockViolation("slot-to-timestamp overflow"))?;
        let elapsed_sec = u64::try_from(elapsed_ms / 1_000)
            .map_err(|_| PtlcError::TimelockViolation("timestamp seconds overflow"))?;
        clock
            .genesis_ts_sec
            .checked_add(elapsed_sec)
            .ok_or(PtlcError::TimelockViolation("unix timestamp overflow"))
    }

    /// Enforce strict real-time UTC timelock monotonicity across heterogeneous networks (`H-06`),
    /// rejecting already-expired locks and accounting for per-network genesis, slot rates, and skew.
    pub fn check_monotonic_utc_against_outbound(
        &self,
        inbound_clock: &PtlcNetworkClockSpec,
        outbound: &Self,
        outbound_clock: &PtlcNetworkClockSpec,
        min_delta_sec: u64,
        now_ts_sec: u64,
    ) -> Result<(), PtlcError> {
        let in_ts = self.expiry_unix_ts_sec(inbound_clock)?;
        let out_ts = outbound.expiry_unix_ts_sec(outbound_clock)?;
        if out_ts <= now_ts_sec || in_ts <= now_ts_sec {
            return Err(PtlcError::TimelockViolation(
                "PTLC hop timelock is already expired relative to current UTC time",
            ));
        }
        let conservative_out = out_ts
            .checked_add(outbound_clock.clock_skew_margin_sec)
            .and_then(|v| v.checked_add(inbound_clock.clock_skew_margin_sec))
            .and_then(|v| v.checked_add(min_delta_sec))
            .ok_or(PtlcError::TimelockViolation("UTC timelock margin overflow"))?;
        if in_ts < conservative_out {
            return Err(PtlcError::TimelockViolation(
                "inbound UTC expiry does not exceed outbound UTC expiry by required safety margin",
            ));
        }
        Ok(())
    }

    /// Enforce strict timelock monotonicity `inbound.timelock_expiry_slot >= outbound + delta`.
    pub fn check_monotonic_against_outbound(&self, outbound: &Self) -> Result<(), PtlcError> {
        let required_inbound = outbound
            .timelock_expiry_slot
            .checked_add(self.min_timelock_delta_slots)
            .ok_or(PtlcError::TimelockViolation("timelock overflow"))?;
        if self.timelock_expiry_slot < required_inbound {
            return Err(PtlcError::TimelockViolation(
                "inbound timelock does not exceed outbound timelock by min_timelock_delta_slots",
            ));
        }
        Ok(())
    }

    /// Canonical payout breakdown on atomic settlement (both griefing bonds returned intact).
    pub fn settle_payouts(&self) -> Result<PtlcEscrowPayouts, PtlcError> {
        self.validate()?;
        Ok(PtlcEscrowPayouts {
            upstream_receives: u128::from(self.sender_grief_bond),
            downstream_receives: u128::from(self.principal_amount)
                + u128::from(self.fee_amount)
                + u128::from(self.counterparty_liveness_bond),
            grief_bond_slashed: 0,
        })
    }

    /// Canonical payout breakdown on non-execution timeout (principal + fee refunded to upstream;
    /// upstream's `sender_grief_bond` slashed to downstream LP to eliminate the free option!).
    pub fn timeout_grief_payouts(&self, now_slot: u64) -> Result<PtlcEscrowPayouts, PtlcError> {
        self.validate()?;
        if now_slot < self.timelock_expiry_slot {
            return Err(PtlcError::TimelockViolation(
                "cannot claim timeout grief compensation before timelock_expiry_slot",
            ));
        }
        Ok(PtlcEscrowPayouts {
            upstream_receives: u128::from(self.principal_amount) + u128::from(self.fee_amount),
            downstream_receives: u128::from(self.counterparty_liveness_bond)
                + u128::from(self.sender_grief_bond),
            grief_bond_slashed: u128::from(self.sender_grief_bond),
        })
    }

    /// Canonical payout breakdown when downstream defaults on a proven liveness commitment
    /// (downstream's `counterparty_liveness_bond` slashed to upstream sender).
    pub fn counterparty_default_payouts(&self) -> Result<PtlcEscrowPayouts, PtlcError> {
        self.validate()?;
        Ok(PtlcEscrowPayouts {
            upstream_receives: u128::from(self.principal_amount)
                + u128::from(self.fee_amount)
                + u128::from(self.sender_grief_bond)
                + u128::from(self.counterparty_liveness_bond),
            downstream_receives: 0,
            grief_bond_slashed: u128::from(self.counterparty_liveness_bond),
        })
    }
}

/// Exact native-asset payout accounting for a [`PtlcEscrowTerms`] terminal transition.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PtlcEscrowPayouts {
    pub upstream_receives: u128,
    pub downstream_receives: u128,
    pub grief_bond_slashed: u128,
}

impl PtlcEscrowPayouts {
    /// Verify `upstream_receives + downstream_receives == terms.total_locked_collateral()` using
    /// overflow-checked `u128` addition (`M-02`).
    pub fn verify_conservation(&self, terms: &PtlcEscrowTerms) -> Result<(), PtlcError> {
        let total = terms.total_locked_collateral()?;
        let sum = self
            .upstream_receives
            .checked_add(self.downstream_receives)
            .ok_or(PtlcError::ConservationViolation("escrow payout sum overflow"))?;
        if sum != total {
            return Err(PtlcError::ConservationViolation(
                "escrow payout sum does not conserve total locked collateral",
            ));
        }
        Ok(())
    }
}

/// Lifecycle state of one PTLC hop escrow.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PtlcHopEscrowState {
    Locked,
    Settled {
        adapted_sig: PqSignature,
        extracted_key32: [u8; 32],
        payouts: PtlcEscrowPayouts,
    },
    TimedOutAndCompensated {
        settled_at_slot: u64,
        payouts: PtlcEscrowPayouts,
    },
    CounterpartyDefaultSlashed {
        payouts: PtlcEscrowPayouts,
    },
}

// =================================================================================================
// 2. Zero-Hash `Ring71` + `FastBool` Hop-Consistency Proof (`PtlcHopLinkProof`)
// =================================================================================================

/// Segment rejection-sampling box metadata (`mask_max`, `cx_max`, `accept_max = mask_max - cx_max`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PtlcBoxSpec {
    pub start: usize,
    pub rings: usize,
    pub cx_max: i64,
    pub mask_max: i64,
}

impl PtlcBoxSpec {
    #[inline]
    pub const fn accept_max(&self) -> i64 {
        self.mask_max - self.cx_max
    }
}

/// Certified parameters for the zero-hash `Ring71` + `FastBool` hop-consistency proof.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PtlcHopLinkParams {
    pub adaptor: PqAdaptorParams,
    /// Total witness coordinates `70 * m` (`3500` at `Standard128`, `2660` at `Everyday80`).
    pub n_coords: usize,
    /// Total signed-bit-decomposition bits `N = 256 * 18 + (70 * m - 256) * 19`.
    pub n_bits: usize,
    /// `Ring71` elements packing the `N` binary witness bits (`ceil(N / 70)`).
    pub r_b: usize,
    /// `Ring71` elements packing the `r_b` row sums `E_g[j] = S(B_{70*g + j})` (`ceil(r_b / 70)`).
    pub r_e: usize,
    /// Total committed witness rings `n_x = r_b + 2 * r_e + PTLC_PROJ_RINGS * PTLC_PROJ_LIMBS`.
    pub n_x: usize,
    /// Palindromic challenge infinity bound `c_inf` (`7` at `Standard128` -> `15^35 - 1 > 2^{136.7}`,
    /// `4` at `Everyday80` -> `9^35 - 1 > 2^{110.9}`).
    pub c_inf: i64,
    /// Worst-case `||c||_1 = 69 * c_inf` of any palindromic challenge `c in C_71^+`.
    pub c_l1: i64,
    /// Module-SIS commitment row rank `kappa` certified by [`sis_rank_ring71_for_tier`].
    pub kappa: usize,
    /// Number of non-identity Module-LWE blinder rings `n_blind_left` certified by
    /// [`assert_lwe_security_tier`] over `kappa + PTLC_TRACE_COPIES + 1` LWE rows.
    pub n_blind_left: usize,
    /// Total systematic blinder rings `n_blind = n_blind_left + kappa + PTLC_TRACE_COPIES + 1`.
    pub n_blind: usize,
    /// Certified primal-uSVP BKZ blocksize of the adaptor relation `Y = A_full * y`.
    pub adaptor_lwe_beta: usize,
    /// Certified primal-uSVP BKZ blocksize of the commitment Module-LWE hiding layer.
    pub commit_lwe_beta: usize,
    /// Tightened rejection boxes for `[B, E, E_star, D_proj]`.
    pub x_boxes: [PtlcBoxSpec; 4],
    /// Tightened rejection box for the Module-LWE commitment blinder `e_b`.
    pub e_box: PtlcBoxSpec,
}

impl PtlcHopLinkParams {
    /// Derive and certify all `Ring71` Module-SIS, Module-LWE, and `FastBool` no-wraparound bounds
    /// directly from `adaptor`.
    pub fn from_adaptor_params(adaptor: PqAdaptorParams) -> Result<Self, PtlcError> {
        adaptor.validate()?;
        if adaptor.witness_bound != PTLC_WITNESS_BOUND {
            return Err(PtlcError::InvalidParameters(
                "PTLC witness_bound must equal 2^17 for exact signed-bit decomposition",
            ));
        }
        let n_coords = adaptor.vec_len() * DEG71;
        if n_coords <= PTLC_SIGN_BITS {
            return Err(PtlcError::InvalidParameters("witness vector shorter than 256 coords"));
        }
        let n_tail = n_coords - PTLC_SIGN_BITS;
        let n_bits = PTLC_SIGN_BITS * PTLC_SIGN_COORD_TOTAL_BITS + n_tail * PTLC_TAIL_BITS;
        let r_b = n_bits.div_ceil(DEG71);
        let r_e = r_b.div_ceil(DEG71);
        let proj_digit_rings = PTLC_PROJ_RINGS * PTLC_PROJ_LIMBS;
        let n_x = r_b + 2 * r_e + proj_digit_rings;

        // Verify unweighted Booleanity integer-lift no-wraparound strictly below `p61`:
        // `N * (2 * T_proj) * (2 * T_proj + 1) < p61`.
        let two_t = (2u128) * (PTLC_PROJ_ACCEPT_MAX as u128);
        let max_bool_defect = (n_bits as u128)
            .checked_mul(two_t)
            .and_then(|v| v.checked_mul(two_t + 1))
            .ok_or(PtlcError::InvalidParameters("Booleanity lift overflow"))?;
        if max_bool_defect >= P as u128 {
            return Err(PtlcError::InvalidParameters(
                "FastBool projection accept radius risks mod-p61 Booleanity wraparound",
            ));
        }

        let c_inf: i64 = match adaptor.tier {
            SecurityTier::Standard128 => 7, // 15^35 - 1 > 2^{136.7}
            SecurityTier::Everyday80 => 4,  // 9^35 - 1 > 2^{110.9}
        };
        let c_l1 = c_inf * 69;

        let make_box = |start: usize, rings: usize, cx_max: i64| -> PtlcBoxSpec {
            let coeffs = (rings * DEG71) as i64;
            // `mask_max = 8 * coeffs * cx_max` yields per-segment accept prob ~ exp(-1/8) = 88.2%,
            // so 5 segments accept simultaneously with prob > 53% (average < 2 trials!).
            let mask_max = 8i64.saturating_mul(coeffs).saturating_mul(cx_max);
            PtlcBoxSpec {
                start,
                rings,
                cx_max,
                mask_max,
            }
        };

        let box_b = make_box(0, r_b, 2 * c_l1);
        let box_e = make_box(r_b, r_e, 2 * c_l1 * (DEG71 as i64));
        // `E_star` rings are constant polynomials (`deg 0`), so `||c * e*||_inf <= c_inf * 70^2`.
        let box_es = make_box(r_b + r_e, r_e, c_inf * ((DEG71 * DEG71) as i64));
        let box_proj = make_box(
            r_b + 2 * r_e,
            proj_digit_rings,
            2 * c_l1 * PTLC_PROJ_LIMB_MAX,
        );
        let x_boxes = [box_b, box_e, box_es, box_proj];

        // Adaptor LWE BKZ blocksize certification (`beta = 548..770` at Standard128).
        let adaptor_sigma = uniform_lwe_sigma(adaptor.witness_bound);
        let adaptor_lwe_beta = assert_lwe_security_tier(
            adaptor.left_cols() * DEG71,
            adaptor.module_rank() * DEG71,
            P as u128,
            adaptor_sigma,
            adaptor.tier,
        )
        .map_err(|_| PtlcError::InvalidParameters("adaptor LWE tier check failed"))?;

        // Fixed-point certification of `(kappa, n_blind_left)` meeting BOTH 3-special-soundness
        // Module-SIS binding (`sis_rank_ring71_for_tier`) AND commitment Module-LWE hiding
        // (`assert_lwe_security_tier`).
        let mut kappa = adaptor.module_rank();
        let mut n_blind_left = match adaptor.tier {
            SecurityTier::Standard128 => 40usize,
            SecurityTier::Everyday80 => 28usize,
        };
        let blind_sigma = uniform_lwe_sigma(PTLC_BLIND_ETA);

        let (e_box, n_blind, commit_lwe_beta) = loop {
            let m_lwe = kappa + PTLC_TRACE_COPIES + 1;
            let n_blind = n_blind_left + m_lwe;
            let e_box = make_box(0, n_blind, 2 * c_l1 * PTLC_BLIND_ETA);

            // Compute exact 3-special-soundness Module-SIS squared Euclidean norm:
            // `v_sis = (c_1 - c_3) * Delta_12 z - (c_1 - c_2) * Delta_13 z`,
            // `||v_sis, s||_inf <= 16 * c_l1 * accept_max_s`.
            let mut sis_beta_sq = 0u128;
            let mut add_seg_sq = |spec: PtlcBoxSpec| -> Result<(), PtlcError> {
                let v_inf = 16u128
                    .checked_mul(c_l1 as u128)
                    .and_then(|v| v.checked_mul(spec.accept_max() as u128))
                    .ok_or(PtlcError::InvalidParameters("SIS norm overflow"))?;
                let term = ((spec.rings * DEG71) as u128)
                    .checked_mul(v_inf)
                    .and_then(|v| v.checked_mul(v_inf))
                    .ok_or(PtlcError::InvalidParameters("SIS norm sq overflow"))?;
                sis_beta_sq = sis_beta_sq
                    .checked_add(term)
                    .ok_or(PtlcError::InvalidParameters("SIS total sq overflow"))?;
                Ok(())
            };
            for spec in x_boxes {
                add_seg_sq(spec)?;
            }
            add_seg_sq(e_box)?;

            let req_kappa = sis_rank_ring71_for_tier(sis_beta_sq, adaptor.module_rank(), adaptor.tier);
            if req_kappa > kappa {
                kappa = req_kappa;
                if kappa > 96 {
                    return Err(PtlcError::InvalidParameters("SIS rank diverged"));
                }
                continue;
            }
            match assert_lwe_security_tier(
                n_blind_left * DEG71,
                m_lwe * DEG71,
                P as u128,
                blind_sigma,
                adaptor.tier,
            ) {
                Ok(beta) => break (e_box, n_blind, beta),
                Err(_) => {
                    n_blind_left += 2;
                    if n_blind_left > 128 {
                        return Err(PtlcError::InvalidParameters("commit LWE rank diverged"));
                    }
                }
            }
        };

        Ok(Self {
            adaptor,
            n_coords,
            n_bits,
            r_b,
            r_e,
            n_x,
            c_inf,
            c_l1,
            kappa,
            n_blind_left,
            n_blind,
            adaptor_lwe_beta,
            commit_lwe_beta,
            x_boxes,
            e_box,
        })
    }

    /// Canonical 32-byte digest pinning all hop-link proof parameters and the adaptor CRS.
    pub fn binding_digest(&self) -> [u8; 32] {
        let mut h = TurboShake256::new(TURBOSHAKE_DOMAIN);
        h.absorb(b"DRG/PQ-PTLC/HOP-LINK-PARAMS/v1");
        h.absorb(&self.adaptor.binding_digest());
        h.absorb_u64(self.n_bits as u64);
        h.absorb_u64(self.kappa as u64);
        h.absorb_u64(self.n_blind_left as u64);
        h.absorb_u64(self.c_inf as u64);
        h.digest32()
    }
}

/// Public CRS for [`PtlcHopLinkProof`], expanded deterministically from `params.adaptor.crs_seed`
/// and cached once across arbitrarily many hops `H`.
#[derive(Clone)]
pub struct PtlcHopLinkCrs {
    pub params: PtlcHopLinkParams,
    pub params_digest: [u8; 32],
    /// Adaptor matrix `A_left` (`k * left_cols` NTT rings), identical to `pq_adaptor_sig.rs`.
    pub a_left_ntt: Vec<Ring71Ntt>,
    /// Commitment matrix `A_com` (`kappa * n_x` NTT rings, row-major).
    a_com_ntt: Vec<Ring71Ntt>,
    /// Systematic LWE blinder left matrix `A_bl_left` (`kappa * n_blind_left` NTT rings).
    a_bl_left_ntt: Vec<Ring71Ntt>,
    /// Systematic trace-mask left vectors `a_g_left` (`PTLC_TRACE_COPIES * n_blind_left` NTT rings).
    a_g_left_ntt: Vec<Ring71Ntt>,
    /// Systematic garbage-mask left vector `phi_rand_left` (`n_blind_left` NTT rings).
    phi_rand_left_ntt: Vec<Ring71Ntt>,
    /// Constant `-X` in NTT domain for the `Phi_71` binary-chain `e* * (-e* X)` term.
    neg_x_ntt: Ring71Ntt,
}

impl fmt::Debug for PtlcHopLinkCrs {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PtlcHopLinkCrs")
            .field("params", &self.params)
            .field("params_digest", &self.params_digest)
            .finish()
    }
}

impl PtlcHopLinkCrs {
    /// Expand and cache the public `Ring71` hop-link CRS for `adaptor`.
    pub fn setup(adaptor: PqAdaptorParams) -> Result<Self, PtlcError> {
        let params = PtlcHopLinkParams::from_adaptor_params(adaptor)?;
        let params_digest = params.binding_digest();
        let a_left_ntt = expand_a_left_ntt(&adaptor);

        let mut xof = TurboShake256::new(TURBOSHAKE_DOMAIN);
        xof.absorb(b"DRG/PQ-PTLC/HOP-CRS/v1");
        xof.absorb(&params_digest);

        let mut draw_ntt = |count: usize| -> Vec<Ring71Ntt> {
            let raw: Vec<Ring71Coeff> = (0..count)
                .map(|_| Ring71Coeff(core::array::from_fn(|_| xof.squeeze_fp())))
                .collect();
            par::map_range(count, 64, |i| raw[i].to_ntt())
        };

        let a_com_ntt = draw_ntt(params.kappa * params.n_x);
        let a_bl_left_ntt = draw_ntt(params.kappa * params.n_blind_left);
        let a_g_left_ntt = draw_ntt(PTLC_TRACE_COPIES * params.n_blind_left);
        let phi_rand_left_ntt = draw_ntt(params.n_blind_left);

        let mut neg_x = Ring71Coeff::ZERO;
        neg_x.0[1] = Fp::ZERO - Fp::ONE;
        let neg_x_ntt = neg_x.to_ntt();

        Ok(Self {
            params,
            params_digest,
            a_left_ntt,
            a_com_ntt,
            a_bl_left_ntt,
            a_g_left_ntt,
            phi_rand_left_ntt,
            neg_x_ntt,
        })
    }

    fn mul_a_com(&self, x_ntt: &[Ring71Ntt]) -> Vec<Ring71Coeff> {
        let kappa = self.params.kappa;
        let n_x = self.params.n_x;
        debug_assert_eq!(x_ntt.len(), n_x);
        par::map_range(kappa, 2, |r| {
            let row = &self.a_com_ntt[r * n_x..(r + 1) * n_x];
            dot71(row, x_ntt)
        })
    }

    fn mul_a_bl_sys(&self, e_ntt: &[Ring71Ntt], e_coeff: &[Ring71Coeff]) -> Vec<Ring71Coeff> {
        let kappa = self.params.kappa;
        let nl = self.params.n_blind_left;
        let left_ntt = &e_ntt[..nl];
        (0..kappa)
            .map(|r| {
                let row = &self.a_bl_left_ntt[r * nl..(r + 1) * nl];
                dot71(row, left_ntt).add(&e_coeff[nl + r])
            })
            .collect()
    }

    fn eval_trace_masks(&self, e_ntt: &[Ring71Ntt], e_coeff: &[Ring71Coeff]) -> [Ring71Coeff; PTLC_TRACE_COPIES] {
        let nl = self.params.n_blind_left;
        let kappa = self.params.kappa;
        let left_ntt = &e_ntt[..nl];
        core::array::from_fn(|l| {
            let row = &self.a_g_left_ntt[l * nl..(l + 1) * nl];
            dot71(row, left_ntt).add(&e_coeff[nl + kappa + l])
        })
    }

    fn eval_garb_mask(&self, e_ntt: &[Ring71Ntt], e_coeff: &[Ring71Coeff]) -> Ring71Coeff {
        let nl = self.params.n_blind_left;
        let kappa = self.params.kappa;
        dot71(&self.phi_rand_left_ntt, &e_ntt[..nl]).add(&e_coeff[nl + kappa + PTLC_TRACE_COPIES])
    }

    fn eval_phi_e(&self, nu: &[Ring71Coeff; PTLC_TRACE_COPIES], e_ntt: &[Ring71Ntt], e_coeff: &[Ring71Coeff]) -> Ring71Coeff {
        let nl = self.params.n_blind_left;
        let kappa = self.params.kappa;
        let mut acc = Ring71Acc::ZERO;
        let nu_ntt: [Ring71Ntt; PTLC_TRACE_COPIES] = core::array::from_fn(|l| nu[l].to_ntt());
        let left_ntt = &e_ntt[..nl];
        for l in 0..PTLC_TRACE_COPIES {
            let row = &self.a_g_left_ntt[l * nl..(l + 1) * nl];
            let g_l = dot71(row, left_ntt).add(&e_coeff[nl + kappa + l]);
            acc.add_assign(&nu_ntt[l].mul(&g_l.to_ntt()));
        }
        acc.reduce()
    }
}

/// Zero-knowledge, zero-hash `Ring71` + `FastBool` hop-consistency proof verified by intersection
/// Vat `B_k` before locking outbound funds on Network `k + 1`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PtlcHopLinkProof {
    pub params_digest: [u8; 32],
    /// Module-LWE hiding commitment `t = A_com * x + A_bl * e_b in R_q^kappa`.
    pub t_commit: Vec<Ring71Coeff>,
    /// Public trace commitments `tau_l = Tr(g_l)` for `l in 0..3`.
    pub tau: [Fp; PTLC_TRACE_COPIES],
    /// Tightened-box masked `FastBool` ternary projection `z_proj = Pi * b + y_proj in [-T_proj, T_proj]^256`.
    pub z_proj: Vec<i64>,
    /// Masked trace-zero checks `h_l = g_l + H_l` (`Tr(h_l) == tau_l`).
    pub h_trace: [Ring71Coeff; PTLC_TRACE_COPIES],
    /// Commitment opening mask `w = A_com * r_x + A_bl * u_e in R_q^kappa`.
    pub w_commit: Vec<Ring71Coeff>,
    /// Garbage-masked linear cross-term `U in R_q`.
    pub u_garb: Ring71Coeff,
    /// Garbage-masked constant cross-term `V in R_q`.
    pub v_garb: Ring71Coeff,
    /// Masked witness opening `z_x = r_x + c * x in R_q^{n_x}` (exact uniform box).
    pub z_x: Vec<Ring71Coeff>,
    /// Masked blinder opening `z_e = u_e + c * e_b in R_q^{n_blind}` (exact uniform box).
    pub z_e: Vec<Ring71Coeff>,
}

/// Decompose a validated outbound witness `y_{k+1}` (`||y_{k+1}||_inf <= 2^17`, `y_{k+1}[0..256] != 0`)
/// into its exact signed-bit vector `b in {0, 1}^{n_bits}`:
/// - `b[0..256]`: sign bits `s_{k+1}` (`1` iff `y_{k+1}[i] > 0`),
/// - `b[256..4608]`: 17 magnitude-offset bits per sign coordinate such that
///   `y_{k+1}[i] = (2^17 + 1) * s_i + sum_{j=0}^{16} 2^j * e_{i,j} - 2^17`,
/// - `b[4608..n_bits]`: 19 bits per tail coordinate `t in 256..70*m` such that
///   `y_{k+1}[t] = sum_{j=0}^{17} 2^j * b_{t,j} + b_{t,18} - 2^17`.
pub fn encode_witness_signed_bits(
    params: &PtlcHopLinkParams,
    y_next: &ShortWitness,
) -> Result<(Vec<u8>, [u8; 32]), PtlcError> {
    if y_next.params_digest != params.adaptor.binding_digest()
        || y_next.y.len() != params.adaptor.vec_len()
    {
        return Err(PtlcError::HopMismatch("witness params mismatch"));
    }
    let mut bits = vec![0u8; params.n_bits];
    let mut key32 = [0u8; 32];
    let b_bound = PTLC_WITNESS_BOUND;

    for i in 0..PTLC_SIGN_BITS {
        let val = centered_fp(y_next.y[i / DEG71].0[i % DEG71]);
        if val == 0 || val.abs() > b_bound {
            return Err(PtlcError::ProofGenerationFailed(
                "sign coordinate is zero or exceeds 2^17",
            ));
        }
        let s_bit: u8 = if val > 0 { 1 } else { 0 };
        bits[i] = s_bit;
        if s_bit == 1 {
            key32[i / 8] |= 1u8 << (i % 8);
        }
        // `val = (2^17 + 1) * s_bit + E - 2^17` -> `E = val - 1` if `s_bit == 1`, else `val + 2^17`.
        let e_val = if s_bit == 1 { val - 1 } else { val + b_bound };
        debug_assert!((0..b_bound).contains(&e_val));
        let base = PTLC_SIGN_BITS + i * PTLC_MAG_BITS;
        for j in 0..PTLC_MAG_BITS {
            bits[base + j] = ((e_val >> j) & 1) as u8;
        }
    }

    let tail_base = PTLC_SIGN_BITS * PTLC_SIGN_COORD_TOTAL_BITS;
    let two_b = 2 * b_bound;
    for t in PTLC_SIGN_BITS..params.n_coords {
        let val = centered_fp(y_next.y[t / DEG71].0[t % DEG71]);
        if val.abs() > b_bound {
            return Err(PtlcError::ProofGenerationFailed(
                "tail coordinate exceeds 2^17",
            ));
        }
        let shifted = val + b_bound; // in [0, 2^18]
        debug_assert!((0..=two_b).contains(&shifted));
        let off = tail_base + (t - PTLC_SIGN_BITS) * PTLC_TAIL_BITS;
        if shifted == two_b {
            // Represent `2^18 = (2^18 - 1) + 1` with all 19 bits set.
            for j in 0..PTLC_TAIL_BITS {
                bits[off + j] = 1;
            }
        } else {
            for j in 0..18 {
                bits[off + j] = ((shifted >> j) & 1) as u8;
            }
            bits[off + 18] = 0;
        }
    }

    Ok((bits, key32))
}

/// Public packed `FastBool` ternary projection matrix `Pi in {-1, 0, +1}^{256 x n_bits}`
/// sampled with exact `(1/4, 1/2, 1/4)` law `(-1, 0, 0, +1)`.
struct TernaryProjMatrix {
    words_per_row: usize,
    nz: Vec<u64>,
    neg: Vec<u64>,
}

impl TernaryProjMatrix {
    fn sample(seed: [u8; 32], n_bits: usize) -> Self {
        let words_per_row = n_bits.div_ceil(64);
        let tail_bits = n_bits % 64;
        let tail_mask = if tail_bits == 0 {
            u64::MAX
        } else {
            (1u64 << tail_bits) - 1
        };
        let mut rng = XofRng::bound(seed, b"DRG/PQ-PTLC/FASTBOOL-PROJ/v1", &[], &[]);
        let mut nz = vec![0u64; PTLC_PROJ_ROWS * words_per_row];
        let mut neg = vec![0u64; PTLC_PROJ_ROWS * words_per_row];
        for r in 0..PTLC_PROJ_ROWS {
            let row_off = r * words_per_row;
            for w in 0..words_per_row {
                let r0 = rng.next_u64();
                let r1 = rng.next_u64();
                let mask = if w + 1 == words_per_row { tail_mask } else { u64::MAX };
                nz[row_off + w] = r0 & mask;
                neg[row_off + w] = (r0 & r1) & mask;
            }
        }
        Self {
            words_per_row,
            nz,
            neg,
        }
    }

    /// Packed popcount projection `y = Pi * b` for binary `b` (`0` multiplications!).
    fn project_bits(&self, bits: &[u8]) -> Vec<i64> {
        let mut packed = vec![0u64; self.words_per_row];
        for (idx, &b) in bits.iter().enumerate() {
            if b != 0 {
                packed[idx >> 6] |= 1u64 << (idx & 63);
            }
        }
        (0..PTLC_PROJ_ROWS)
            .map(|r| {
                let row_off = r * self.words_per_row;
                let mut acc = 0i64;
                for w in 0..self.words_per_row {
                    let bw = packed[w];
                    let nz = self.nz[row_off + w];
                    let neg = self.neg[row_off + w];
                    let pos = (bw & (nz & !neg)).count_ones() as i64;
                    let minus = (bw & neg).count_ones() as i64;
                    acc += pos - minus;
                }
                acc
            })
            .collect()
    }

    /// Accumulate `dst[ell] += sum_{r < 256} gamma[r] * Pi[r, ell]` into `dst[0..n_bits]`.
    fn accumulate_transpose(&self, gamma: &[Fp; PTLC_PROJ_ROWS], n_bits: usize, dst: &mut [Fp]) {
        debug_assert!(dst.len() >= n_bits);
        let mut acc = vec![0u128; n_bits];
        let g_pos: [u64; PTLC_PROJ_ROWS] = core::array::from_fn(|r| gamma[r].value());
        let g_neg: [u64; PTLC_PROJ_ROWS] = core::array::from_fn(|r| (Fp::ZERO - gamma[r]).value());
        for r in 0..PTLC_PROJ_ROWS {
            let row_off = r * self.words_per_row;
            let gp = g_pos[r] as u128;
            let gn = g_neg[r] as u128;
            for w in 0..self.words_per_row {
                let mut pos_mask = self.nz[row_off + w] & !self.neg[row_off + w];
                let mut neg_mask = self.neg[row_off + w];
                let base = w << 6;
                while pos_mask != 0 {
                    let bit = pos_mask.trailing_zeros() as usize;
                    acc[base + bit] += gp;
                    pos_mask &= pos_mask - 1;
                }
                while neg_mask != 0 {
                    let bit = neg_mask.trailing_zeros() as usize;
                    acc[base + bit] += gn;
                    neg_mask &= neg_mask - 1;
                }
            }
        }
        for i in 0..n_bits {
            dst[i] += Fp::from_u128(acc[i]);
        }
    }
}

/// Convert `D in Ring71` into `w in Fp^70` such that `sum_i w[i] * v[i] == Tr(D * v)` identically
/// for all `v in Ring71` (`Dsig.Crypto.Phi71LnpLiteZk.phi71_trace_conj_identity`).
#[inline]
fn ring_trace_linear_weights(d: &Ring71Coeff) -> [Fp; DEG71] {
    let u = d.conj();
    let su = u.coeff_sum();
    let f71 = Fp::new(71);
    core::array::from_fn(|i| f71 * u.0[i] - su)
}

/// Public affine hop-link aggregation forms `(beta, phi, c_const)` derived solely from the
/// Fiat-Shamir transcript and public `(Y_k, Y_{k+1}, delta_k, rho_k, z_proj)`.
struct AggregatedLinearForms {
    beta: [Fp; PTLC_TRACE_COPIES],
    phi: [Vec<Ring71Coeff>; PTLC_TRACE_COPIES],
    c_const: [Ring71Coeff; PTLC_TRACE_COPIES],
}

fn build_hop_link_linear_forms(
    crs: &PtlcHopLinkCrs,
    y_k_stmt: &PqStatementY,
    y_next_stmt: &PqStatementY,
    onion: &PtlcOnionHopPayload,
    proj: &TernaryProjMatrix,
    z_proj: &[i64],
    tr: &mut Transcript,
) -> Result<AggregatedLinearForms, PtlcError> {
    let p = &crs.params;
    let k = p.adaptor.module_rank();
    let left_cols = p.adaptor.left_cols();
    let (mags_k, tail_k) = ShortWitness::expand_key32_seed_components(p.adaptor, &onion.rho_k)?;
    let m_tilde: [i64; PTLC_SIGN_BITS] = core::array::from_fn(|i| {
        let d_bit = (onion.delta_k[i / 8] >> (i % 8)) & 1;
        if d_bit == 1 { -mags_k[i] } else { mags_k[i] }
    });

    let inv_70 = Fp::new(70).inverse();
    let f5041 = Fp::new(71 * 71);
    let f_two17_plus_1 = Fp::new((PTLC_WITNESS_BOUND + 1) as u64);
    let f_neg_two17 = fp_from_signed(-PTLC_WITNESS_BOUND);
    let pow2_18: [Fp; 18] = core::array::from_fn(|j| Fp::new(1u64 << j));

    let mut beta = [Fp::ZERO; PTLC_TRACE_COPIES];
    let mut phi_out: Vec<Vec<Ring71Coeff>> = Vec::with_capacity(PTLC_TRACE_COPIES);
    let mut c_const = [Ring71Coeff::ZERO; PTLC_TRACE_COPIES];

    for copy in 0..PTLC_TRACE_COPIES {
        tr.absorb_bytes(b"ptlc/agg-copy", &(copy as u32).to_le_bytes());
        let copy_seed = tr.challenge_bytes32();
        let mut ch_rng = XofRng::bound(
            copy_seed,
            b"DRG/PQ-PTLC/AGG-WEIGHTS/v1",
            &[&(copy as u32).to_le_bytes()],
            &[],
        );
        let draw_fp = |r: &mut XofRng| -> Fp {
            loop {
                let v = r.next_u64() & ((1u64 << 61) - 1);
                if v < P {
                    return Fp::from_canonical(v).unwrap();
                }
            }
        };
        let draw_ring = |r: &mut XofRng| -> Ring71Coeff {
            Ring71Coeff(core::array::from_fn(|_| draw_fp(r)))
        };

        let beta_l = draw_fp(&mut ch_rng);
        beta[copy] = beta_l;

        // 1. Random `Ring71` weights `Gamma_out, Gamma_in in R_q^k` for `A_full * y_{k+1} == Y_{k+1}`
        //    and `A_full * y_k == Y_k`.
        let gamma_out: Vec<Ring71Coeff> = (0..k).map(|_| draw_ring(&mut ch_rng)).collect();
        let gamma_in: Vec<Ring71Coeff> = (0..k).map(|_| draw_ring(&mut ch_rng)).collect();
        let d_out = mul_a_full_transpose(&crs.a_left_ntt, k, left_cols, &gamma_out);
        let d_in = mul_a_full_transpose(&crs.a_left_ntt, k, left_cols, &gamma_in);

        let mut rhs_scalar = Fp::ZERO;
        for r in 0..k {
            rhs_scalar += gamma_out[r].mul(&y_next_stmt.y_target[r]).trace();
            rhs_scalar += gamma_in[r].mul(&y_k_stmt.y_target[r]).trace();
        }

        // Accumulate scalar weights over all `70 * n_x` coefficients of `x`:
        let mut w_b = vec![Fp::ZERO; p.r_b * DEG71];
        let mut w_e = vec![Fp::ZERO; p.r_e * DEG71];
        let mut w_es = vec![Fp::ZERO; p.r_e * DEG71];
        let mut w_proj = vec![Fp::ZERO; PTLC_PROJ_RINGS * PTLC_PROJ_LIMBS * DEG71];

        // Expand `d_out` and `d_in` into per-coordinate scalar weights.
        let mut w_coord_out = vec![Fp::ZERO; p.n_coords];
        let mut w_coord_in = vec![Fp::ZERO; p.n_coords];
        for c in 0..p.adaptor.vec_len() {
            let wo = ring_trace_linear_weights(&d_out[c]);
            let wi = ring_trace_linear_weights(&d_in[c]);
            w_coord_out[c * DEG71..(c + 1) * DEG71].copy_from_slice(&wo);
            w_coord_in[c * DEG71..(c + 1) * DEG71].copy_from_slice(&wi);
        }

        // Push outbound & inbound affine relations onto bit weights `w_b` and `rhs_scalar`:
        // `sum w_b * b == rhs_scalar`.
        for i in 0..PTLC_SIGN_BITS {
            let wo = w_coord_out[i];
            w_b[i] += wo * f_two17_plus_1;
            let e_off = PTLC_SIGN_BITS + i * PTLC_MAG_BITS;
            for j in 0..PTLC_MAG_BITS {
                w_b[e_off + j] += wo * pow2_18[j];
            }
            // Constant term `wo * (-2^17)` on LHS moves to RHS as `- wo * (-2^17)`.
            rhs_scalar -= wo * f_neg_two17;

            let wi = w_coord_in[i];
            let mt = fp_from_signed(m_tilde[i]);
            w_b[i] += wi * (mt + mt);
            // Constant term `wi * (-mt)` on LHS moves to RHS as `+ wi * mt`.
            rhs_scalar += wi * mt;
        }
        let tail_bit_base = PTLC_SIGN_BITS * PTLC_SIGN_COORD_TOTAL_BITS;
        for t in PTLC_SIGN_BITS..p.n_coords {
            let wo = w_coord_out[t];
            let off = tail_bit_base + (t - PTLC_SIGN_BITS) * PTLC_TAIL_BITS;
            for j in 0..18 {
                w_b[off + j] += wo * pow2_18[j];
            }
            w_b[off + 18] += wo;
            rhs_scalar -= wo * f_neg_two17;

            // Inbound tail is public constant `tail_k[t]` on LHS -> subtract from RHS.
            let tail_fp = tail_k[t / DEG71].0[t % DEG71];
            rhs_scalar -= w_coord_in[t] * tail_fp;
        }

        // 2. Projection linear check `Pi * b + y_proj(D_proj) == z_proj`:
        let gamma_proj: [Fp; PTLC_PROJ_ROWS] = core::array::from_fn(|_| draw_fp(&mut ch_rng));
        proj.accumulate_transpose(&gamma_proj, p.n_bits, &mut w_b);
        let limb_scales = [
            Fp::ONE,
            Fp::new(1u64 << PTLC_PROJ_LIMB_BITS),
            Fp::new(1u64 << (2 * PTLC_PROJ_LIMB_BITS)),
        ];
        for r in 0..PTLC_PROJ_ROWS {
            let gr = gamma_proj[r];
            let ring_idx = r / DEG71;
            let coeff_idx = r % DEG71;
            for l in 0..PTLC_PROJ_LIMBS {
                let flat = (l * PTLC_PROJ_RINGS + ring_idx) * DEG71 + coeff_idx;
                w_proj[flat] += gr * limb_scales[l];
            }
            rhs_scalar += gr * fp_from_signed(z_proj[r]);
        }
        // Constrain unused projection padding slots `256..280` across all 3 limbs to `0`.
        for r in PTLC_PROJ_ROWS..(PTLC_PROJ_RINGS * DEG71) {
            let ring_idx = r / DEG71;
            let coeff_idx = r % DEG71;
            for l in 0..PTLC_PROJ_LIMBS {
                let flat = (l * PTLC_PROJ_RINGS + ring_idx) * DEG71 + coeff_idx;
                w_proj[flat] += draw_fp(&mut ch_rng);
            }
        }

        // 3. Constrain trailing bit-padding slots `n_bits..70*r_b` to `0`.
        for pad in p.n_bits..(p.r_b * DEG71) {
            w_b[pad] += draw_fp(&mut ch_rng);
        }

        // 4. `Phi_71` binary-chain packing checks:
        //    - `E[g][j] - S(B[70*g + j]) == 0` for `70*g + j < r_b`, else `E[g][j] == 0`.
        for g in 0..p.r_e {
            for j in 0..DEG71 {
                let gam = draw_fp(&mut ch_rng);
                let b_ring = g * DEG71 + j;
                w_e[g * DEG71 + j] += gam;
                if b_ring < p.r_b {
                    let base = b_ring * DEG71;
                    for slot in 0..DEG71 {
                        w_b[base + slot] -= gam;
                    }
                }
            }
        }
        //    - `E_star[g][0] - S(E[g]) == 0` and `E_star[g][1..70] == 0` (forces constant ring!).
        for g in 0..p.r_e {
            let gam0 = draw_fp(&mut ch_rng);
            w_es[g * DEG71] += gam0;
            for j in 0..DEG71 {
                w_e[g * DEG71 + j] -= gam0;
            }
            for j in 1..DEG71 {
                w_es[g * DEG71 + j] += draw_fp(&mut ch_rng);
            }
        }

        // 5. Binary-chain linear term `-beta_l * 71^2 * sum_{j,i} B[j][i]` completing
        //    `Tr(beta_l * H_bin(x) + <phi_l, x> - C_l) = beta_l * 71^2 * sum b(b-1) + linear_residuals`.
        let bin_lin_w = Fp::ZERO - beta_l * f5041;
        for slot in w_b.iter_mut() {
            *slot += bin_lin_w;
        }

        // Pack all scalar weights into `n_x` `Ring71Coeff::coeff_dual` elements!
        let mut phi_l = Vec::with_capacity(p.n_x);
        for chunk in w_b.chunks_exact(DEG71) {
            phi_l.push(Ring71Coeff::coeff_dual(chunk.try_into().unwrap()));
        }
        for chunk in w_e.chunks_exact(DEG71) {
            phi_l.push(Ring71Coeff::coeff_dual(chunk.try_into().unwrap()));
        }
        for chunk in w_es.chunks_exact(DEG71) {
            phi_l.push(Ring71Coeff::coeff_dual(chunk.try_into().unwrap()));
        }
        for chunk in w_proj.chunks_exact(DEG71) {
            phi_l.push(Ring71Coeff::coeff_dual(chunk.try_into().unwrap()));
        }
        debug_assert_eq!(phi_l.len(), p.n_x);

        phi_out.push(phi_l);
        c_const[copy] = Ring71Coeff::constant(rhs_scalar * inv_70);
    }

    Ok(AggregatedLinearForms {
        beta,
        phi: phi_out.try_into().unwrap(),
        c_const,
    })
}

/// Evaluate `H_bin(x) = sum_j B_j * 71*conj(B_j) + sum_g E_g * conj(E_g) + sum_g e*_g^2 * (-X)`.
fn eval_h_bin(crs: &PtlcHopLinkCrs, x: &[Ring71Coeff]) -> Ring71Coeff {
    let p = &crs.params;
    let f71 = Fp::new(71);
    let mut acc = Ring71Acc::ZERO;
    for j in 0..p.r_b {
        let bj = &x[j];
        let yj = bj.conj().scale(f71);
        acc.add_assign(&bj.to_ntt().mul(&yj.to_ntt()));
    }
    for g in 0..p.r_e {
        let eg = &x[p.r_b + g];
        acc.add_assign(&eg.to_ntt().mul(&eg.conj().to_ntt()));
    }
    for g in 0..p.r_e {
        let es = &x[p.r_b + p.r_e + g];
        let es_ntt = es.to_ntt();
        let es_sq = es_ntt.mul(&es_ntt).reduce();
        acc.add_assign(&es_sq.to_ntt().mul(&crs.neg_x_ntt));
    }
    acc.reduce()
}

/// Evaluate cross-term `Q_1(r, x)` of `H_bin(r + c * x) = H_bin(r) + c * Q_1(r, x) + c^2 * H_bin(x)`
/// for any palindromic challenge `c` (`sigma_{-1}(c) = c`).
fn eval_h_bin_cross(crs: &PtlcHopLinkCrs, r: &[Ring71Coeff], x: &[Ring71Coeff]) -> Ring71Coeff {
    let p = &crs.params;
    let f71 = Fp::new(71);
    let f2 = Fp::new(2);
    let mut acc = Ring71Acc::ZERO;
    for j in 0..p.r_b {
        let rj = &r[j];
        let bj = &x[j];
        let r_ntt = rj.to_ntt();
        let b_ntt = bj.to_ntt();
        let conj_b = bj.conj().scale(f71).to_ntt();
        let conj_r = rj.conj().scale(f71).to_ntt();
        acc.add_assign(&r_ntt.mul(&conj_b));
        acc.add_assign(&b_ntt.mul(&conj_r));
    }
    for g in 0..p.r_e {
        let rg = &r[p.r_b + g];
        let eg = &x[p.r_b + g];
        acc.add_assign(&rg.to_ntt().mul(&eg.conj().to_ntt()));
        acc.add_assign(&eg.to_ntt().mul(&rg.conj().to_ntt()));
    }
    for g in 0..p.r_e {
        let rs = &r[p.r_b + p.r_e + g];
        let es = &x[p.r_b + p.r_e + g];
        let prod = rs.to_ntt().mul(&es.to_ntt()).reduce().scale(f2);
        acc.add_assign(&prod.to_ntt().mul(&crs.neg_x_ntt));
    }
    acc.reduce()
}

/// Sample a non-zero palindromic `Ring71` challenge `c = a_0 + sum_{i=2}^{35} a_i (X^i + X^{71-i})`
/// with `a_i in [-c_inf, c_inf]`, guaranteeing `c.conj() == c` and `c != 0` (`|C_71^+| = (2*c_inf+1)^35 - 1`).
fn sample_palindromic_challenge(tr: &mut Transcript, c_inf: i64) -> Ring71Coeff {
    let span = (2 * c_inf + 1) as u64;
    let limit = u64::MAX - (u64::MAX % span);
    tr.absorb_bytes(b"ptlc/palindromic-c", &(c_inf as u64).to_le_bytes());
    let seed = tr.challenge_bytes32();
    let mut rng = XofRng::bound(seed, b"DRG/PQ-PTLC/PALINDROMIC-C/v1", &[], &[]);
    loop {
        let mut coeffs = [Fp::ZERO; DEG71];
        let mut draw_coeff = || -> i64 {
            loop {
                let v = rng.next_u64();
                if v < limit {
                    return (v % span) as i64 - c_inf;
                }
            }
        };
        coeffs[0] = fp_from_signed(draw_coeff());
        for i in 2..=35usize {
            let v = fp_from_signed(draw_coeff());
            coeffs[i] = v;
            coeffs[71 - i] = v;
        }
        let c = Ring71Coeff(coeffs);
        if !c.is_zero() {
            debug_assert_eq!(c.conj(), c);
            return c;
        }
    }
}

fn absorb_ring_slice(tr: &mut Transcript, label: &'static [u8], rings: &[Ring71Coeff]) {
    let mut h = TurboShake256::new(TURBOSHAKE_DOMAIN);
    h.absorb(label);
    h.absorb_u64(rings.len() as u64);
    for r in rings {
        h.absorb(&r.to_wire_bytes());
    }
    tr.absorb_bytes(label, &h.digest32());
}

fn init_hop_link_transcript(
    crs: &PtlcHopLinkCrs,
    y_k_stmt: &PqStatementY,
    y_next_stmt: &PqStatementY,
    onion: &PtlcOnionHopPayload,
    ctx: &PtlcHopContext,
) -> Transcript {
    let mut tr = Transcript::new(b"DRG/PQ-PTLC/HOP-LINK-PROOF/v2");
    tr.absorb_bytes(b"ptlc/params", &crs.params_digest);
    ctx.absorb_into(&mut tr);
    absorb_ring_slice(&mut tr, b"ptlc/yk", &y_k_stmt.y_target);
    absorb_ring_slice(&mut tr, b"ptlc/ynext", &y_next_stmt.y_target);
    tr.absorb_bytes(b"ptlc/delta", &onion.delta_k);
    tr.absorb_bytes(b"ptlc/rho", &onion.rho_k);
    tr
}

fn sample_uniform_signed(rng: &mut XofRng, bound: i64) -> i64 {
    debug_assert!(bound >= 0);
    let span = (2 * (bound as u64)) + 1;
    let limit = u64::MAX - (u64::MAX % span);
    loop {
        let v = rng.next_u64();
        if v < limit {
            return (v % span) as i64 - bound;
        }
    }
}

fn sample_bounded_ring_vec(rng: &mut XofRng, count: usize, bound: i64) -> Vec<Ring71Coeff> {
    (0..count)
        .map(|_| Ring71Coeff(core::array::from_fn(|_| fp_from_signed(sample_uniform_signed(rng, bound)))))
        .collect()
}

fn check_boxes(z_x: &[Ring71Coeff], z_e: &[Ring71Coeff], params: &PtlcHopLinkParams) -> bool {
    if z_x.len() != params.n_x || z_e.len() != params.n_blind {
        return false;
    }
    for spec in params.x_boxes {
        let max_a = spec.accept_max() as u64;
        if z_x[spec.start..spec.start + spec.rings]
            .iter()
            .any(|r| r.norm_inf() > max_a)
        {
            return false;
        }
    }
    let e_max = params.e_box.accept_max() as u64;
    z_e.iter().all(|r| r.norm_inf() <= e_max)
}

/// Generate a zero-knowledge, zero-hash `Ring71` + `FastBool` hop-consistency proof using OS
/// CSPRNG (`/dev/urandom`).
pub fn prove_hop_link(
    crs: &PtlcHopLinkCrs,
    y_k_stmt: &PqStatementY,
    y_next_stmt: &PqStatementY,
    onion: &PtlcOnionHopPayload,
    y_next_wit: &ShortWitness,
) -> Result<PtlcHopLinkProof, PtlcError> {
    let mut rng = XofRng::from_os().map_err(|_| PtlcError::Entropy)?;
    prove_hop_link_with_rng(crs, y_k_stmt, y_next_stmt, onion, y_next_wit, &mut rng)
}

/// Deterministic-RNG entrypoint for [`prove_hop_link`] (uses standalone context).
pub fn prove_hop_link_with_rng(
    crs: &PtlcHopLinkCrs,
    y_k_stmt: &PqStatementY,
    y_next_stmt: &PqStatementY,
    onion: &PtlcOnionHopPayload,
    y_next_wit: &ShortWitness,
    rng: &mut XofRng,
) -> Result<PtlcHopLinkProof, PtlcError> {
    let ctx = PtlcHopContext::standalone_for(y_k_stmt, y_next_stmt);
    prove_hop_link_with_context_and_rng(crs, y_k_stmt, y_next_stmt, onion, &ctx, y_next_wit, rng)
}

/// Context-bound deterministic-RNG hop-link prover binding `(escrow_id, network_scope, hop_idx,
/// y_target_digest, expiry_ts_sec)` directly into the Fiat-Shamir transcript (`H-08`, `X-03`).
pub fn prove_hop_link_with_context_and_rng(
    crs: &PtlcHopLinkCrs,
    y_k_stmt: &PqStatementY,
    y_next_stmt: &PqStatementY,
    onion: &PtlcOnionHopPayload,
    ctx: &PtlcHopContext,
    y_next_wit: &ShortWitness,
    rng: &mut XofRng,
) -> Result<PtlcHopLinkProof, PtlcError> {
    let p = &crs.params;
    let k_rank = p.adaptor.module_rank();
    let adaptor_digest = p.adaptor.binding_digest();
    if y_k_stmt.params_digest != adaptor_digest
        || y_next_stmt.params_digest != adaptor_digest
        || y_next_wit.params_digest != adaptor_digest
        || y_k_stmt.y_target.len() != k_rank
        || y_next_stmt.y_target.len() != k_rank
    {
        return Err(PtlcError::HopMismatch("statement/witness parameter or rank mismatch"));
    }

    // 1. Encode `y_{k+1}` into exact signed bits `b in {0, 1}^{n_bits}` and verify affine linkage.
    let (bits, s_next) = encode_witness_signed_bits(p, y_next_wit)?;
    let s_k = xor_key32(&s_next, &onion.delta_k);
    let (expected_yk_stmt, _) = ShortWitness::sample_for_key32_from_seed(p.adaptor, &s_k, &onion.rho_k)?;
    if expected_yk_stmt.y_target != y_k_stmt.y_target {
        return Err(PtlcError::HopMismatch(
            "Embed(s_{k+1} ^ delta_k; rho_k) does not match Y_k",
        ));
    }

    // Build static prefix of witness `x`: `(B || E || E_star)`.
    let prefix_rings = p.r_b + 2 * p.r_e;
    let mut x_prefix = vec![Ring71Coeff::ZERO; prefix_rings];
    for (idx, &bit) in bits.iter().enumerate() {
        if bit != 0 {
            x_prefix[idx / DEG71].0[idx % DEG71] = Fp::ONE;
        }
    }
    for g in 0..p.r_e {
        let mut e_ring = Ring71Coeff::ZERO;
        for j in 0..DEG71 {
            let b_idx = g * DEG71 + j;
            if b_idx < p.r_b {
                e_ring.0[j] = x_prefix[b_idx].coeff_sum();
            }
        }
        let es_val = e_ring.coeff_sum();
        x_prefix[p.r_b + g] = e_ring;
        x_prefix[p.r_b + p.r_e + g] = Ring71Coeff::constant(es_val);
    }

    // Cache `A_com_prefix * x_prefix` once across Round-1 projection retries!
    let x_prefix_ntt: Vec<Ring71Ntt> = par::map_range(prefix_rings, 64, |i| x_prefix[i].to_ntt());
    let t_prefix: Vec<Ring71Coeff> = par::map_range(p.kappa, 2, |r| {
        let row = &crs.a_com_ntt[r * p.n_x..r * p.n_x + prefix_rings];
        dot71(row, &x_prefix_ntt)
    });

    let base_tr = init_hop_link_transcript(crs, y_k_stmt, y_next_stmt, onion, ctx);

    // Round 1-2: Commit `(x_prefix || D_proj)` + MLWE blinder `e_b`, sample `Pi`, and rejection-sample
    // `z_proj = Pi * b + y_proj in [-T_proj, T_proj]^256` (exact uniform box -> 0 leakage!).
    let proj_digit_rings = PTLC_PROJ_RINGS * PTLC_PROJ_LIMBS;
    let (mut tr, x_full, x_full_ntt, e_b, e_b_ntt, t_commit, g_masks, tau, proj, z_proj) = {
        let mut accepted = None;
        for _ in 0..PTLC_MAX_REJECTION_TRIALS {
            let y_proj_vals: Vec<i64> = (0..PTLC_PROJ_ROWS)
                .map(|_| sample_uniform_signed(rng, PTLC_PROJ_MASK_MAX))
                .collect();
            let mut y_proj_rings = [Ring71Coeff::ZERO; PTLC_PROJ_RINGS];
            for (r, &v) in y_proj_vals.iter().enumerate() {
                y_proj_rings[r / DEG71].0[r % DEG71] = fp_from_signed(v);
            }
            let mut d_proj = vec![Ring71Coeff::ZERO; proj_digit_rings];
            let mut limbs_tmp = [Ring71Coeff::ZERO; PTLC_PROJ_LIMBS];
            for r_idx in 0..PTLC_PROJ_RINGS {
                decompose_balanced71_into(&y_proj_rings[r_idx], PTLC_PROJ_LIMB_BITS, &mut limbs_tmp);
                for l in 0..PTLC_PROJ_LIMBS {
                    d_proj[l * PTLC_PROJ_RINGS + r_idx] = limbs_tmp[l];
                }
            }
            let d_proj_ntt: Vec<Ring71Ntt> = d_proj.iter().map(Ring71Coeff::to_ntt).collect();

            let e_b = sample_bounded_ring_vec(rng, p.n_blind, PTLC_BLIND_ETA);
            let e_b_ntt: Vec<Ring71Ntt> = e_b.iter().map(Ring71Coeff::to_ntt).collect();
            let t_bl = crs.mul_a_bl_sys(&e_b_ntt, &e_b);
            let t_commit: Vec<Ring71Coeff> = (0..p.kappa)
                .map(|r| {
                    let tail_row = &crs.a_com_ntt[r * p.n_x + prefix_rings..(r + 1) * p.n_x];
                    t_prefix[r].add(&dot71(tail_row, &d_proj_ntt)).add(&t_bl[r])
                })
                .collect();
            let g_masks = crs.eval_trace_masks(&e_b_ntt, &e_b);
            let tau: [Fp; PTLC_TRACE_COPIES] = core::array::from_fn(|l| g_masks[l].trace());

            let mut trial_tr = base_tr.clone();
            absorb_ring_slice(&mut trial_tr, b"ptlc/t-commit", &t_commit);
            trial_tr.absorb_field(b"ptlc/tau", &tau);
            trial_tr.absorb_bytes(b"ptlc/proj-seed", &[]);
            let proj_seed = trial_tr.challenge_bytes32();
            let proj = TernaryProjMatrix::sample(proj_seed, p.n_bits);

            let pi_b = proj.project_bits(&bits);
            if pi_b.iter().any(|&v| v.abs() > PTLC_PROJ_HONEST_BOUND) {
                continue;
            }
            let z_proj: Vec<i64> = pi_b
                .iter()
                .zip(y_proj_vals.iter())
                .map(|(&pb, &yp)| pb + yp)
                .collect();
            if z_proj.iter().any(|&v| v.abs() > PTLC_PROJ_ACCEPT_MAX) {
                continue;
            }
            let mut x_full = Vec::with_capacity(p.n_x);
            x_full.extend_from_slice(&x_prefix);
            x_full.extend_from_slice(&d_proj);
            let mut x_full_ntt = Vec::with_capacity(p.n_x);
            x_full_ntt.extend_from_slice(&x_prefix_ntt);
            x_full_ntt.extend_from_slice(&d_proj_ntt);
            accepted = Some((
                trial_tr, x_full, x_full_ntt, e_b, e_b_ntt, t_commit, g_masks, tau, proj, z_proj,
            ));
            break;
        }
        accepted.ok_or(PtlcError::ProofGenerationFailed(
            "FastBool shifted-box projection rejection limit exceeded",
        ))?
    };

    // Round 3: Absorb `z_proj`, derive `lambda = 3` trace-dual aggregation forms, compute `h_l`.
    let z_proj_fp: Vec<Fp> = z_proj.iter().map(|&v| fp_from_signed(v)).collect();
    tr.absorb_field(b"ptlc/z-proj", &z_proj_fp);
    let agg = build_hop_link_linear_forms(crs, y_k_stmt, y_next_stmt, onion, &proj, &z_proj, &mut tr)?;

    let h_bin_x = eval_h_bin(crs, &x_full);
    let mut h_trace = [Ring71Coeff::ZERO; PTLC_TRACE_COPIES];
    let mut phi_ntt_copies: Vec<Vec<Ring71Ntt>> = Vec::with_capacity(PTLC_TRACE_COPIES);
    for l in 0..PTLC_TRACE_COPIES {
        let phi_ntt: Vec<Ring71Ntt> = par::map_range(p.n_x, 64, |i| agg.phi[l][i].to_ntt());
        let lin_val = dot71(&phi_ntt, &x_full_ntt);
        let h_l = h_bin_x
            .scale(agg.beta[l])
            .add(&lin_val)
            .sub(&agg.c_const[l]);
        debug_assert_eq!(h_l.trace(), Fp::ZERO);
        h_trace[l] = g_masks[l].add(&h_l);
        phi_ntt_copies.push(phi_ntt);
    }

    // Round 4: Absorb `h_trace`, derive `Ring71` batching challenges `nu_0..nu_2`, combine into one
    // `Ring71` quadratic identity `a_q * H_bin(x) + <Phi_tot, x> + <Phi_e, e_b> + F_0 = 0`.
    absorb_ring_slice(&mut tr, b"ptlc/h-trace", &h_trace);
    let nu: [Ring71Coeff; PTLC_TRACE_COPIES] =
        core::array::from_fn(|_| sample_uniform71(&mut tr, b"ptlc/nu"));
    let nu_ntt: [Ring71Ntt; PTLC_TRACE_COPIES] = core::array::from_fn(|l| nu[l].to_ntt());

    let mut a_q = Ring71Coeff::ZERO;
    for l in 0..PTLC_TRACE_COPIES {
        a_q = a_q.add(&nu[l].scale(agg.beta[l]));
    }
    let phi_tot_ntt: Vec<Ring71Ntt> = par::map_range(p.n_x, 64, |i| {
        let mut acc = Ring71Acc::ZERO;
        for l in 0..PTLC_TRACE_COPIES {
            acc.add_assign(&nu_ntt[l].mul(&phi_ntt_copies[l][i]));
        }
        acc.reduce().to_ntt()
    });
    let garb_e_b = crs.eval_garb_mask(&e_b_ntt, &e_b);

    // Round 5: Tightened uniform-box rejection sampling under palindromic challenge `c in C_71^+`.
    let round5_tr = tr;
    for _ in 0..PTLC_MAX_REJECTION_TRIALS {
        let mut r_x = Vec::with_capacity(p.n_x);
        for spec in p.x_boxes {
            r_x.extend(sample_bounded_ring_vec(rng, spec.rings, spec.mask_max));
        }
        let u_e = sample_bounded_ring_vec(rng, p.n_blind, p.e_box.mask_max);
        let r_x_ntt: Vec<Ring71Ntt> = par::map_range(p.n_x, 64, |i| r_x[i].to_ntt());
        let u_e_ntt: Vec<Ring71Ntt> = u_e.iter().map(Ring71Coeff::to_ntt).collect();

        let w_x = crs.mul_a_com(&r_x_ntt);
        let w_e = crs.mul_a_bl_sys(&u_e_ntt, &u_e);
        let w_commit: Vec<Ring71Coeff> = w_x.iter().zip(w_e.iter()).map(|(a, b)| a.add(b)).collect();

        let q0 = eval_h_bin(crs, &r_x);
        let q1 = eval_h_bin_cross(crs, &r_x, &x_full);
        let lin_rx = dot71(&phi_tot_ntt, &r_x_ntt);
        let lin_ue = crs.eval_phi_e(&nu, &u_e_ntt, &u_e);
        let garb_ue = crs.eval_garb_mask(&u_e_ntt, &u_e);

        let u_garb = a_q.mul(&q1).add(&lin_rx).add(&lin_ue).add(&garb_e_b);
        let v_garb = a_q.mul(&q0).add(&garb_ue);

        let mut c_tr = round5_tr.clone();
        absorb_ring_slice(&mut c_tr, b"ptlc/w-commit", &w_commit);
        absorb_ring_slice(&mut c_tr, b"ptlc/uv-garb", &[u_garb, v_garb]);
        let c_chal = sample_palindromic_challenge(&mut c_tr, p.c_inf);
        let c_ntt = c_chal.to_ntt();

        let z_x: Vec<Ring71Coeff> = par::map_range(p.n_x, 64, |i| {
            r_x[i].add(&c_ntt.mul(&x_full_ntt[i]).reduce())
        });
        let z_e: Vec<Ring71Coeff> = (0..p.n_blind)
            .map(|i| u_e[i].add(&c_ntt.mul(&e_b_ntt[i]).reduce()))
            .collect();

        if check_boxes(&z_x, &z_e, p) {
            return Ok(PtlcHopLinkProof {
                params_digest: crs.params_digest,
                t_commit,
                tau,
                z_proj,
                h_trace,
                w_commit,
                u_garb,
                v_garb,
                z_x,
                z_e,
            });
        }
    }

    Err(PtlcError::ProofGenerationFailed(
        "Round-5 masked opening rejection limit exceeded",
    ))
}

/// Verify a [`PtlcHopLinkProof`] against public `(Y_k, Y_{k+1}, delta_k, rho_k)` (standalone context).
pub fn verify_hop_link(
    crs: &PtlcHopLinkCrs,
    y_k_stmt: &PqStatementY,
    y_next_stmt: &PqStatementY,
    onion: &PtlcOnionHopPayload,
    proof: &PtlcHopLinkProof,
) -> Result<(), PtlcError> {
    let ctx = PtlcHopContext::standalone_for(y_k_stmt, y_next_stmt);
    verify_hop_link_with_context(crs, y_k_stmt, y_next_stmt, onion, &ctx, proof)
}

/// Context-bound [`PtlcHopLinkProof`] verifier binding `(escrow_id, network_scope, hop_idx,
/// y_target_digest, expiry_ts_sec)` (`H-08`, `H-10`, `M-03`, `X-03`).
pub fn verify_hop_link_with_context(
    crs: &PtlcHopLinkCrs,
    y_k_stmt: &PqStatementY,
    y_next_stmt: &PqStatementY,
    onion: &PtlcOnionHopPayload,
    ctx: &PtlcHopContext,
    proof: &PtlcHopLinkProof,
) -> Result<(), PtlcError> {
    let p = &crs.params;
    let k_rank = p.adaptor.module_rank();
    let adaptor_digest = p.adaptor.binding_digest();
    if proof.params_digest != crs.params_digest
        || y_k_stmt.params_digest != adaptor_digest
        || y_next_stmt.params_digest != adaptor_digest
    {
        return Err(PtlcError::ProofVerificationFailed("parameter digest mismatch"));
    }
    // M-03: verify both public statement targets have exact rank `k` before transcript/form construction!
    if y_k_stmt.y_target.len() != k_rank || y_next_stmt.y_target.len() != k_rank {
        return Err(PtlcError::ProofVerificationFailed(
            "statement y_target length does not match module rank",
        ));
    }
    if proof.t_commit.len() != p.kappa
        || proof.w_commit.len() != p.kappa
        || proof.z_proj.len() != PTLC_PROJ_ROWS
    {
        return Err(PtlcError::ProofVerificationFailed("malformed proof vector length"));
    }
    // H-10: use `unsigned_abs()` so `i64::MIN` never panics or wraps past the FastBool box gate!
    if proof
        .z_proj
        .iter()
        .any(|&v| v.unsigned_abs() > (PTLC_PROJ_ACCEPT_MAX as u64))
    {
        return Err(PtlcError::ProofVerificationFailed(
            "z_proj exceeds FastBool no-wraparound box",
        ));
    }
    if !check_boxes(&proof.z_x, &proof.z_e, p) {
        return Err(PtlcError::ProofVerificationFailed(
            "masked opening violates tightened uniform box",
        ));
    }
    for l in 0..PTLC_TRACE_COPIES {
        if proof.h_trace[l].trace() != proof.tau[l] {
            return Err(PtlcError::ProofVerificationFailed(
                "trace-zero constraint Tr(h_l) == tau_l failed",
            ));
        }
    }

    let mut tr = init_hop_link_transcript(crs, y_k_stmt, y_next_stmt, onion, ctx);
    absorb_ring_slice(&mut tr, b"ptlc/t-commit", &proof.t_commit);
    tr.absorb_field(b"ptlc/tau", &proof.tau);
    tr.absorb_bytes(b"ptlc/proj-seed", &[]);
    let proj_seed = tr.challenge_bytes32();
    let proj = TernaryProjMatrix::sample(proj_seed, p.n_bits);

    let z_proj_fp: Vec<Fp> = proof.z_proj.iter().map(|&v| fp_from_signed(v)).collect();
    tr.absorb_field(b"ptlc/z-proj", &z_proj_fp);
    let agg = build_hop_link_linear_forms(crs, y_k_stmt, y_next_stmt, onion, &proj, &proof.z_proj, &mut tr)?;

    absorb_ring_slice(&mut tr, b"ptlc/h-trace", &proof.h_trace);
    let nu: [Ring71Coeff; PTLC_TRACE_COPIES] =
        core::array::from_fn(|_| sample_uniform71(&mut tr, b"ptlc/nu"));
    let nu_ntt: [Ring71Ntt; PTLC_TRACE_COPIES] = core::array::from_fn(|l| nu[l].to_ntt());

    absorb_ring_slice(&mut tr, b"ptlc/w-commit", &proof.w_commit);
    absorb_ring_slice(&mut tr, b"ptlc/uv-garb", &[proof.u_garb, proof.v_garb]);
    let c_chal = sample_palindromic_challenge(&mut tr, p.c_inf);
    let c_ntt = c_chal.to_ntt();

    // 1. Verify commitment opening `A_com * z_x + A_bl * z_e == w + c * t`.
    let z_x_ntt: Vec<Ring71Ntt> = par::map_range(p.n_x, 64, |i| proof.z_x[i].to_ntt());
    let z_e_ntt: Vec<Ring71Ntt> = proof.z_e.iter().map(Ring71Coeff::to_ntt).collect();
    let az_x = crs.mul_a_com(&z_x_ntt);
    let az_e = crs.mul_a_bl_sys(&z_e_ntt, &proof.z_e);
    for r in 0..p.kappa {
        let lhs = az_x[r].add(&az_e[r]);
        let rhs = proof.w_commit[r].add(&c_ntt.mul(&proof.t_commit[r].to_ntt()).reduce());
        if lhs != rhs {
            return Err(PtlcError::ProofVerificationFailed(
                "Ajtai commitment opening mismatch",
            ));
        }
    }

    // 2. Verify combined `Ring71` quadratic identity:
    //    `a_q * H_bin(z_x) + c * <Phi_tot, z_x> + c * <Phi_e, z_e> + c^2 * F_0 == c * U + V - <phi_rand, z_e>`.
    let mut a_q = Ring71Coeff::ZERO;
    let mut f0 = Ring71Coeff::ZERO;
    for l in 0..PTLC_TRACE_COPIES {
        a_q = a_q.add(&nu[l].scale(agg.beta[l]));
        let c_plus_h = agg.c_const[l].add(&proof.h_trace[l]);
        f0 = f0.sub(&nu[l].mul(&c_plus_h));
    }

    let mut lin_zx = Ring71Coeff::ZERO;
    for l in 0..PTLC_TRACE_COPIES {
        let phi_ntt: Vec<Ring71Ntt> = par::map_range(p.n_x, 64, |i| agg.phi[l][i].to_ntt());
        let dot_l = dot71(&phi_ntt, &z_x_ntt);
        lin_zx = lin_zx.add(&nu_ntt[l].mul(&dot_l.to_ntt()).reduce());
    }
    let lin_ze = crs.eval_phi_e(&nu, &z_e_ntt, &proof.z_e);
    let h_bin_z = eval_h_bin(crs, &proof.z_x);
    let c_sq = c_chal.mul(&c_chal);

    let lhs = a_q
        .mul(&h_bin_z)
        .add(&c_chal.mul(&lin_zx))
        .add(&c_chal.mul(&lin_ze))
        .add(&c_sq.mul(&f0));
    let garb_ze = crs.eval_garb_mask(&z_e_ntt, &proof.z_e);
    let rhs = c_chal.mul(&proof.u_garb).add(&proof.v_garb).sub(&garb_ze);

    if lhs != rhs {
        return Err(PtlcError::ProofVerificationFailed(
            "Ring71 quadratic booleanity + affine hop-link equation failed",
        ));
    }

    Ok(())
}

/// Interactive HVZK transcript simulator (zero witness knowledge!): given public `(Y_k, Y_{k+1},
/// delta_k, rho_k)` and externally programmed verifier challenges, outputs a simulated
/// [`PtlcHopLinkProof`] satisfying EVERY algebraic, norm, and trace check of [`verify_hop_link`]
/// (matching the real prover's distribution with `0` statistical distance in the MLWE hybrid).
pub fn simulate_hop_link_hvzk(
    crs: &PtlcHopLinkCrs,
    y_k_stmt: &PqStatementY,
    y_next_stmt: &PqStatementY,
    onion: &PtlcOnionHopPayload,
    rng: &mut XofRng,
) -> Result<(PtlcHopLinkProof, Ring71Coeff), PtlcError> {
    let p = &crs.params;
    let draw_fp = |r: &mut XofRng| -> Fp {
        loop {
            let v = r.next_u64() & ((1u64 << 61) - 1);
            if v < P {
                return Fp::from_canonical(v).unwrap();
            }
        }
    };
    let draw_ring = |r: &mut XofRng| -> Ring71Coeff {
        Ring71Coeff(core::array::from_fn(|_| draw_fp(r)))
    };

    let t_commit: Vec<Ring71Coeff> = (0..p.kappa).map(|_| draw_ring(rng)).collect();
    let h_trace: [Ring71Coeff; PTLC_TRACE_COPIES] = core::array::from_fn(|_| draw_ring(rng));
    let tau: [Fp; PTLC_TRACE_COPIES] = core::array::from_fn(|l| h_trace[l].trace());
    let z_proj: Vec<i64> = (0..PTLC_PROJ_ROWS)
        .map(|_| sample_uniform_signed(rng, PTLC_PROJ_ACCEPT_MAX))
        .collect();

    let ctx = PtlcHopContext::standalone_for(y_k_stmt, y_next_stmt);
    let mut tr = init_hop_link_transcript(crs, y_k_stmt, y_next_stmt, onion, &ctx);
    absorb_ring_slice(&mut tr, b"ptlc/t-commit", &t_commit);
    tr.absorb_field(b"ptlc/tau", &tau);
    tr.absorb_bytes(b"ptlc/proj-seed", &[]);
    let proj_seed = tr.challenge_bytes32();
    let proj = TernaryProjMatrix::sample(proj_seed, p.n_bits);

    let z_proj_fp: Vec<Fp> = z_proj.iter().map(|&v| fp_from_signed(v)).collect();
    tr.absorb_field(b"ptlc/z-proj", &z_proj_fp);
    let agg = build_hop_link_linear_forms(crs, y_k_stmt, y_next_stmt, onion, &proj, &z_proj, &mut tr)?;

    absorb_ring_slice(&mut tr, b"ptlc/h-trace", &h_trace);
    let nu: [Ring71Coeff; PTLC_TRACE_COPIES] =
        core::array::from_fn(|_| sample_uniform71(&mut tr, b"ptlc/nu"));
    let nu_ntt: [Ring71Ntt; PTLC_TRACE_COPIES] = core::array::from_fn(|l| nu[l].to_ntt());

    let mut z_x = Vec::with_capacity(p.n_x);
    for spec in p.x_boxes {
        z_x.extend(sample_bounded_ring_vec(rng, spec.rings, spec.accept_max()));
    }
    let z_e = sample_bounded_ring_vec(rng, p.n_blind, p.e_box.accept_max());
    let v_garb = draw_ring(rng);

    // Draw an independent verifier challenge `c in C_71^+ \ {0}` (interactive HVZK).
    let mut c_tr = Transcript::new(b"DRG/PQ-PTLC/HVZK-SIM-CHAL/v1");
    let mut sim_seed = [0u8; 32];
    rng.fill(&mut sim_seed);
    c_tr.absorb_bytes(b"seed", &sim_seed);
    let c_chal = sample_palindromic_challenge(&mut c_tr, p.c_inf);
    let c_inv = c_chal
        .inverse()
        .ok_or(PtlcError::ProofGenerationFailed("nonzero Ring71 challenge must be invertible"))?;
    let c_ntt = c_chal.to_ntt();

    let z_x_ntt: Vec<Ring71Ntt> = par::map_range(p.n_x, 64, |i| z_x[i].to_ntt());
    let z_e_ntt: Vec<Ring71Ntt> = z_e.iter().map(Ring71Coeff::to_ntt).collect();
    let az_x = crs.mul_a_com(&z_x_ntt);
    let az_e = crs.mul_a_bl_sys(&z_e_ntt, &z_e);
    let w_commit: Vec<Ring71Coeff> = (0..p.kappa)
        .map(|r| az_x[r].add(&az_e[r]).sub(&c_ntt.mul(&t_commit[r].to_ntt()).reduce()))
        .collect();

    let mut a_q = Ring71Coeff::ZERO;
    let mut f0 = Ring71Coeff::ZERO;
    for l in 0..PTLC_TRACE_COPIES {
        a_q = a_q.add(&nu[l].scale(agg.beta[l]));
        f0 = f0.sub(&nu[l].mul(&agg.c_const[l].add(&h_trace[l])));
    }
    let mut lin_zx = Ring71Coeff::ZERO;
    for l in 0..PTLC_TRACE_COPIES {
        let phi_ntt: Vec<Ring71Ntt> = par::map_range(p.n_x, 64, |i| agg.phi[l][i].to_ntt());
        let dot_l = dot71(&phi_ntt, &z_x_ntt);
        lin_zx = lin_zx.add(&nu_ntt[l].mul(&dot_l.to_ntt()).reduce());
    }
    let lin_ze = crs.eval_phi_e(&nu, &z_e_ntt, &z_e);
    let h_bin_z = eval_h_bin(crs, &z_x);
    let c_sq = c_chal.mul(&c_chal);
    let lhs = a_q
        .mul(&h_bin_z)
        .add(&c_chal.mul(&lin_zx))
        .add(&c_chal.mul(&lin_ze))
        .add(&c_sq.mul(&f0));
    let garb_ze = crs.eval_garb_mask(&z_e_ntt, &z_e);
    let u_garb = c_inv.mul(&lhs.add(&garb_ze).sub(&v_garb));

    let proof = PtlcHopLinkProof {
        params_digest: crs.params_digest,
        t_commit,
        tau,
        z_proj,
        h_trace,
        w_commit,
        u_garb,
        v_garb,
        z_x,
        z_e,
    };

    // Directly self-check every verifier equation under the simulated challenge `c_chal`!
    if !check_boxes(&proof.z_x, &proof.z_e, p) {
        return Err(PtlcError::ProofVerificationFailed("simulated box check failed"));
    }
    for r in 0..p.kappa {
        let lhs_c = az_x[r].add(&az_e[r]);
        let rhs_c = proof.w_commit[r].add(&c_ntt.mul(&proof.t_commit[r].to_ntt()).reduce());
        if lhs_c != rhs_c {
            return Err(PtlcError::ProofVerificationFailed("simulated commit check failed"));
        }
    }
    let rhs_q = c_chal.mul(&proof.u_garb).add(&proof.v_garb).sub(&garb_ze);
    if lhs != rhs_q {
        return Err(PtlcError::ProofVerificationFailed("simulated quad check failed"));
    }

    Ok((proof, c_chal))
}

// =================================================================================================
// 3. Unbounded-`H` Multi-Hop `Ring71` PTLC Path Setup & Atomic Backward Execution
// =================================================================================================

/// Configuration for one hop `k` in an unbounded-`H` `Ring71` PTLC path.
#[derive(Clone, Debug)]
pub struct PtlcHopDescriptor {
    pub network_label: String,
    pub payer_pk: PqPublicKey,
    pub payment_msg: Vec<u8>,
    pub escrow: PtlcEscrowTerms,
}

/// Locked state of one hop `k in 0..H` after `PtlcHopLinkProof` + `preverify` acceptance.
#[derive(Clone)]
pub struct PtlcHopLock {
    pub hop_index: usize,
    pub network_label: String,
    pub payer_pk: PqPublicKey,
    pub payment_msg: Vec<u8>,
    pub escrow: PtlcEscrowTerms,
    pub statement_y: PqStatementY,
    pub presig: PqPreSignature,
    /// Unique canonical hop context bound into `hop_link_proof` (`H-08`, `X-03`).
    pub hop_context: PtlcHopContext,
    /// Onion payload `(delta_k, rho_k)` held by Vat `B_k` (`Some` for `k < H - 1`; `None` on final hop).
    pub onion_to_next: Option<PtlcOnionHopPayload>,
    /// Verified zero-hash pre-forward hop-consistency proof linking `Y_k` and `Y_{k+1}` (`k < H - 1`).
    pub hop_link_proof: Option<PtlcHopLinkProof>,
    /// Certified LWE BKZ blocksize at this hop (constant across all `H`!).
    pub hop_lwe_beta: usize,
    /// Observed infinity norm of `y_k` (`<= 2^17` at every hop regardless of `H`!).
    pub witness_norm_inf: u64,
    pub state: PtlcHopEscrowState,
}

/// Complete locked `H`-hop PTLC session holding all locked hops and the final receiver's secret witness.
pub struct PtlcPathSession {
    pub hops: Vec<PtlcHopLock>,
    /// Final receiver's short witness `y_{H-1}` unlocking hop `H - 1` and triggering backward cascade.
    pub receiver_final_witness: ShortWitness,
    /// Final receiver's 256-bit secret key `s_{H-1}`.
    pub receiver_final_key32: [u8; 32],
    /// Maximum witness infinity norm observed across all `H` hops (`<= 2^17`).
    pub max_witness_norm_inf: u64,
    /// Minimum LWE BKZ blocksize certified across all `H` hops.
    pub min_hop_lwe_beta: usize,
}

/// Per-hop cryptographic settlement record emitted during atomic backward PTLC execution.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PtlcHopSettlementRecord {
    pub hop_index: usize,
    pub network_label: String,
    pub adapted_sig: PqSignature,
    pub extracted_witness_norm_inf: u64,
    pub recovered_key32: [u8; 32],
    pub payouts: PtlcEscrowPayouts,
}

/// Complete report of an atomic backward settlement across all `H` hops.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PtlcPathSettlementReport {
    pub hop_count: usize,
    pub max_witness_norm_inf: u64,
    pub min_hop_lwe_beta: usize,
    pub zero_aborts: bool,
    pub all_signatures_verified: bool,
    pub all_escrows_conserved: bool,
    pub hop_records: Vec<PtlcHopSettlementRecord>,
}

/// Set up and verify an arbitrary-length `H`-hop (`H >= 1`) constant-norm `Ring71` PTLC path:
/// - Samples fresh independent per-hop `(delta_k, rho_k)` and `s_k = s_{k+1} ^ delta_k`,
/// - Computes `y_k = ShortWitness::sample_for_key32_from_seed(params, &s_k, &rho_k)` with constant
///   norm `||y_k||_inf <= 2^17` (`0` growth with `H`),
/// - Proves and verifies [`PtlcHopLinkProof`] at EVERY intersection Vat `B_k` (`k = 0..H-2`) BEFORE
///   locking outbound pre-signatures, and enforces strict timelock monotonicity & symmetric griefing
///   bonds across all `H` hops!
pub fn setup_unbounded_ptlc_path_with_rng(
    crs: &PtlcHopLinkCrs,
    payer_sks: &[&PqSecretKey],
    hop_descriptors: &[PtlcHopDescriptor],
    rng: &mut XofRng,
) -> Result<PtlcPathSession, PtlcError> {
    let h = hop_descriptors.len();
    if h == 0 || payer_sks.len() != h {
        return Err(PtlcError::InvalidParameters(
            "PTLC path requires H >= 1 hops with matching payer secret keys",
        ));
    }
    let adaptor = crs.params.adaptor;
    let adaptor_digest = adaptor.binding_digest();

    for (idx, desc) in hop_descriptors.iter().enumerate() {
        desc.escrow.validate()?;
        if desc.payer_pk.params_digest != adaptor_digest
            || payer_sks[idx].pk.params_digest != adaptor_digest
            || payer_sks[idx].pk != desc.payer_pk
        {
            return Err(PtlcError::HopMismatch("hop payer key does not match CRS parameters"));
        }
        if idx > 0 {
            hop_descriptors[idx - 1]
                .escrow
                .check_monotonic_against_outbound(&desc.escrow)?;
        }
    }

    // 1. Sample fresh final 256-bit key `s_{H-1}` and per-hop `(delta_k, rho_k)` backwards.
    let mut keys = vec![[0u8; 32]; h];
    let mut rhos = vec![[0u8; 32]; h];
    let mut deltas = vec![[0u8; 32]; h.saturating_sub(1)];
    rng.fill(&mut keys[h - 1]);
    rng.fill(&mut rhos[h - 1]);
    for k in (0..h.saturating_sub(1)).rev() {
        rng.fill(&mut deltas[k]);
        rng.fill(&mut rhos[k]);
        keys[k] = xor_key32(&keys[k + 1], &deltas[k]);
    }

    // 2. Embed every hop witness via `sample_for_key32_from_seed` (`0` norm growth with `H`!).
    let mut statements = Vec::with_capacity(h);
    let mut witnesses = Vec::with_capacity(h);
    let mut max_norm = 0u64;
    for k in 0..h {
        let (mags, mut y) = ShortWitness::expand_key32_seed_components(adaptor, &rhos[k])?;
        for bit_idx in 0..PTLC_SIGN_BITS {
            let bit = (keys[k][bit_idx / 8] >> (bit_idx % 8)) & 1;
            let signed = if bit == 1 { mags[bit_idx] } else { -mags[bit_idx] };
            y[bit_idx / DEG71].0[bit_idx % DEG71] = fp_from_signed(signed);
        }
        let (stmt, wit) =
            ShortWitness::from_rings_with_a_left(adaptor, crs.a_left_ntt.clone(), y)?;
        let norm = wit.y.iter().map(Ring71Coeff::norm_inf).max().unwrap_or(0);
        if norm > PTLC_WITNESS_BOUND as u64 {
            return Err(PtlcError::HopMismatch("hop witness exceeded constant 2^17 bound"));
        }
        max_norm = max_norm.max(norm);
        statements.push(stmt);
        witnesses.push(wit);
    }

    // 3. Forward lock cascade: each Vat `B_k` verifies inbound `verify_presignature` +
    //    context-bound `verify_hop_link_with_context` BEFORE signing its outbound pre-signature!
    let mut session_id = [0u8; 32];
    rng.fill(&mut session_id);
    let mut hops = Vec::with_capacity(h);
    for k in 0..h {
        let presig = presign_with_rng(payer_sks[k], &hop_descriptors[k].payment_msg, &statements[k], rng)?;
        let _verified_pre = verify_presignature(
            &hop_descriptors[k].payer_pk,
            &hop_descriptors[k].payment_msg,
            &statements[k],
            &presig,
        )?;
        let hop_context =
            PtlcHopContext::for_session_hop(&session_id, k, &hop_descriptors[k], &statements[k]);

        let (onion_to_next, hop_link_proof) = if k + 1 < h {
            let onion = PtlcOnionHopPayload {
                delta_k: deltas[k],
                rho_k: rhos[k],
            };
            let proof = prove_hop_link_with_context_and_rng(
                crs,
                &statements[k],
                &statements[k + 1],
                &onion,
                &hop_context,
                &witnesses[k + 1],
                rng,
            )?;
            // Mandatory pre-forward Vat check before locking hop `k + 1`!
            verify_hop_link_with_context(
                crs,
                &statements[k],
                &statements[k + 1],
                &onion,
                &hop_context,
                &proof,
            )?;
            (Some(onion), Some(proof))
        } else {
            (None, None)
        };

        let norm = witnesses[k].y.iter().map(Ring71Coeff::norm_inf).max().unwrap_or(0);
        hops.push(PtlcHopLock {
            hop_index: k,
            network_label: hop_descriptors[k].network_label.clone(),
            payer_pk: hop_descriptors[k].payer_pk.clone(),
            payment_msg: hop_descriptors[k].payment_msg.clone(),
            escrow: hop_descriptors[k].escrow,
            statement_y: statements[k].clone(),
            presig,
            hop_context,
            onion_to_next,
            hop_link_proof,
            hop_lwe_beta: crs.params.adaptor_lwe_beta,
            witness_norm_inf: norm,
            state: PtlcHopEscrowState::Locked,
        });
    }

    let receiver_final_witness = witnesses.pop().unwrap();
    let receiver_final_key32 = keys[h - 1];
    for key in &mut keys {
        zeroize_bytes(key);
    }
    for rho in &mut rhos {
        zeroize_bytes(rho);
    }
    for d in &mut deltas {
        zeroize_bytes(d);
    }

    Ok(PtlcPathSession {
        hops,
        receiver_final_witness,
        receiver_final_key32,
        max_witness_norm_inf: max_norm,
        min_hop_lwe_beta: crs.params.adaptor_lwe_beta,
    })
}

/// Execute atomic backward PTLC settlement across all `H` hops:
/// - Receiver adapts hop `H - 1` using `receiver_final_witness` (`0` aborts),
/// - Every intersection Vat `B_k` (`k = H - 2` down to `0`) extracts `y_{k+1}` from on-chain
///   `sig_{k+1}`, recovers `s_{k+1}`, computes `s_k = s_{k+1} ^ delta_k`, deterministically
///   reconstructs `y_k = sample_for_key32_from_seed(params, &s_k, &rho_k)`, and adapts hop `k`
///   with `0` aborts!
pub fn execute_ptlc_path_backward(
    crs: &PtlcHopLinkCrs,
    session: &mut PtlcPathSession,
) -> Result<PtlcPathSettlementReport, PtlcError> {
    let h = session.hops.len();
    if h == 0 {
        return Err(PtlcError::InvalidParameters("empty PTLC session"));
    }
    let adaptor = crs.params.adaptor;
    let last_idx = h - 1;

    // C-01 Transactional Phase 1: Preflight EVERY hop as `Locked`, validate escrow terms,
    // timelock monotonicity, pre-signatures, and intermediate onion/proof presence BEFORE any mutation!
    for k in 0..h {
        let hop = &session.hops[k];
        if !matches!(hop.state, PtlcHopEscrowState::Locked) {
            return Err(PtlcError::EscrowTermsInvalid(
                "all PTLC hops must be in Locked state before settlement",
            ));
        }
        hop.escrow.validate()?;
        if k > 0 {
            session.hops[k - 1]
                .escrow
                .check_monotonic_against_outbound(&hop.escrow)?;
        }
        let _verified_pre = verify_presignature(
            &hop.payer_pk,
            &hop.payment_msg,
            &hop.statement_y,
            &hop.presig,
        )?;
        if k < last_idx {
            let onion = hop
                .onion_to_next
                .as_ref()
                .ok_or(PtlcError::HopMismatch("missing onion payload at intermediate Vat"))?;
            if let Some(proof) = &hop.hop_link_proof {
                verify_hop_link_with_context(
                    crs,
                    &hop.statement_y,
                    &session.hops[k + 1].statement_y,
                    onion,
                    &hop.hop_context,
                    proof,
                )?;
            } else {
                return Err(PtlcError::HopMismatch(
                    "missing hop_link_proof at intermediate Vat",
                ));
            }
        }
    }

    // C-01 Transactional Phase 2: Compute and verify ALL `H` backward adaptations, extractions,
    // and payouts into a staging buffer without mutating ANY `session.hops[k].state`!
    struct PendingHopCommit {
        hop_index: usize,
        adapted_sig: PqSignature,
        extracted_key32: [u8; 32],
        extracted_witness_norm_inf: u64,
        payouts: PtlcEscrowPayouts,
    }
    let mut staged_rev: Vec<PendingHopCommit> = Vec::with_capacity(h);

    let last_hop = &session.hops[last_idx];
    let last_verified_pre = verify_presignature(
        &last_hop.payer_pk,
        &last_hop.payment_msg,
        &last_hop.statement_y,
        &last_hop.presig,
    )?;
    let last_sig = adapt(&last_verified_pre, &session.receiver_final_witness)?;
    if !verify(&last_hop.payer_pk, &last_hop.payment_msg, &last_sig) {
        return Err(PtlcError::Adaptor(AdaptorError::SignatureInvalid));
    }
    let mut prev_extracted = extract_witness(&last_hop.presig, &last_sig, &last_hop.statement_y)?;
    let mut prev_key32 = prev_extracted.recover_secret_key32()?;
    let last_payouts = last_hop.escrow.settle_payouts()?;
    last_payouts.verify_conservation(&last_hop.escrow)?;
    staged_rev.push(PendingHopCommit {
        hop_index: last_idx,
        adapted_sig: last_sig,
        extracted_key32: prev_key32,
        extracted_witness_norm_inf: prev_extracted
            .y
            .iter()
            .map(Ring71Coeff::norm_inf)
            .max()
            .unwrap_or(0),
        payouts: last_payouts,
    });

    for k in (0..last_idx).rev() {
        let hop = &session.hops[k];
        let onion = hop
            .onion_to_next
            .as_ref()
            .ok_or(PtlcError::HopMismatch("missing onion payload at intermediate Vat"))?;
        let s_k = xor_key32(&prev_key32, &onion.delta_k);
        let (mags_k, mut y_k) = ShortWitness::expand_key32_seed_components(adaptor, &onion.rho_k)?;
        for bit_idx in 0..PTLC_SIGN_BITS {
            let bit = (s_k[bit_idx / 8] >> (bit_idx % 8)) & 1;
            let signed = if bit == 1 { mags_k[bit_idx] } else { -mags_k[bit_idx] };
            y_k[bit_idx / DEG71].0[bit_idx % DEG71] = fp_from_signed(signed);
        }
        let (rebuilt_stmt, rebuilt_wit) =
            ShortWitness::from_rings_with_a_left(adaptor, crs.a_left_ntt.clone(), y_k)?;
        if rebuilt_stmt.y_target != hop.statement_y.y_target {
            return Err(PtlcError::HopMismatch(
                "reconstructed y_k does not match locked Y_k (Module-SIS violation)",
            ));
        }
        let verified_pre =
            verify_presignature(&hop.payer_pk, &hop.payment_msg, &hop.statement_y, &hop.presig)?;
        let sig_k = adapt(&verified_pre, &rebuilt_wit)?;
        if !verify(&hop.payer_pk, &hop.payment_msg, &sig_k) {
            return Err(PtlcError::Adaptor(AdaptorError::SignatureInvalid));
        }
        prev_extracted = extract_witness(&hop.presig, &sig_k, &hop.statement_y)?;
        prev_key32 = prev_extracted.recover_secret_key32()?;
        if prev_key32 != s_k {
            return Err(PtlcError::HopMismatch("recovered key mismatch after adapt"));
        }
        let payouts = hop.escrow.settle_payouts()?;
        payouts.verify_conservation(&hop.escrow)?;
        staged_rev.push(PendingHopCommit {
            hop_index: k,
            adapted_sig: sig_k,
            extracted_key32: prev_key32,
            extracted_witness_norm_inf: prev_extracted
                .y
                .iter()
                .map(Ring71Coeff::norm_inf)
                .max()
                .unwrap_or(0),
            payouts,
        });
    }

    // C-01 Transactional Phase 3: Commit infallibly ONLY AFTER every hop succeeded!
    staged_rev.reverse();
    let mut records = Vec::with_capacity(h);
    for commit in staged_rev {
        let hop = &mut session.hops[commit.hop_index];
        hop.state = PtlcHopEscrowState::Settled {
            adapted_sig: commit.adapted_sig.clone(),
            extracted_key32: commit.extracted_key32,
            payouts: commit.payouts,
        };
        records.push(PtlcHopSettlementRecord {
            hop_index: commit.hop_index,
            network_label: hop.network_label.clone(),
            adapted_sig: commit.adapted_sig,
            extracted_witness_norm_inf: commit.extracted_witness_norm_inf,
            recovered_key32: commit.extracted_key32,
            payouts: commit.payouts,
        });
    }

    let max_witness_norm_inf = records
        .iter()
        .map(|r| r.extracted_witness_norm_inf)
        .max()
        .unwrap_or(0);

    Ok(PtlcPathSettlementReport {
        hop_count: h,
        max_witness_norm_inf,
        min_hop_lwe_beta: session.min_hop_lwe_beta,
        zero_aborts: true,
        all_signatures_verified: true,
        all_escrows_conserved: true,
        hop_records: records,
    })
}

/// Settle a timed-out PTLC hop by slashing the upstream `sender_grief_bond` to the downstream LP,
/// eliminating the free American option on cross-asset hops while conserving every atomic unit.
pub fn settle_ptlc_hop_timeout(
    hop: &mut PtlcHopLock,
    now_slot: u64,
) -> Result<PtlcEscrowPayouts, PtlcError> {
    if !matches!(hop.state, PtlcHopEscrowState::Locked) {
        return Err(PtlcError::EscrowTermsInvalid("hop escrow is not in Locked state"));
    }
    let payouts = hop.escrow.timeout_grief_payouts(now_slot)?;
    payouts.verify_conservation(&hop.escrow)?;
    hop.state = PtlcHopEscrowState::TimedOutAndCompensated {
        settled_at_slot: now_slot,
        payouts,
    };
    Ok(payouts)
}

// =================================================================================================
// 4. General `K`-Network Directed Conservation-Cycle Netter (`K >= 2`, `0` Wrapped IOU Tokens)
// =================================================================================================

/// Directed cross-network swap intent in an intersecting-network conservation graph.
///
/// Principal locks native `src_asset` on `src_network` and demands at least `min_buy_amount` of
/// native `dst_asset` on `dst_network` for full execution (pro-rata linear limit rate for partial
/// cycle fills: `received_dst * sell_amount >= cleared_src * min_buy_amount`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConservationIntentEdge {
    pub intent_id: [u8; 32],
    pub principal_id: u64,
    pub src_network: String,
    pub dst_network: String,
    pub src_asset: [u8; 32],
    pub dst_asset: [u8; 32],
    pub sell_amount: u64,
    pub min_buy_amount: u64,
}

/// One cleared leg inside a directed `K`-network conservation ring (`N_0 -> N_1 -> ... -> N_{K-1} -> N_0`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClearedCycleLeg {
    pub edge_index: usize,
    pub intent_id: [u8; 32],
    pub principal_id: u64,
    pub src_network: String,
    pub dst_network: String,
    pub src_asset: [u8; 32],
    pub dst_asset: [u8; 32],
    /// Exact native amount of `src_asset` transferred on `src_network` from this principal.
    pub sell_cleared: u64,
    /// Exact native amount of `dst_asset` received on `dst_network` by this principal.
    pub buy_received: u64,
}

/// One dark conservation-ring clearing of arbitrary cycle length `K >= 2` (`0` wrapped IOU tokens).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConservationCycleClear {
    pub cycle_len: usize,
    pub legs: Vec<ClearedCycleLeg>,
    /// Per-`(network, native_asset)` net supply delta across this ring (MUST be identically `0`).
    pub net_native_supply_deltas: BTreeMap<(String, [u8; 32]), i128>,
}

/// Output of general `K`-network directed conservation-cycle detection & iterative clearing.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CycleNettingPlan {
    pub cleared_cycles: Vec<ConservationCycleClear>,
    /// Remaining unnetted sell amounts per input intent index (routed to multi-hop PTLC fallback).
    pub residual_sell_by_intent: Vec<u64>,
    pub total_intents_touched: usize,
    pub max_cycle_len_cleared: usize,
}

/// Exact integer feasibility test for a directed cycle of edges `[e_0, ..., e_{K-1}]`:
/// `prod_{j=0}^{K-1} min_buy(e_j) <= prod_{j=0}^{K-1} sell_amount(e_j)` (zero floating point!).
fn cycle_rate_product_feasible(edges: &[ConservationIntentEdge], cycle: &[usize]) -> bool {
    let mut num = BigUint::from(1u64);
    let mut den = BigUint::from(1u64);
    for &idx in cycle {
        let e = &edges[idx];
        if e.sell_amount == 0 || e.min_buy_amount == 0 {
            return false;
        }
        num *= e.min_buy_amount;
        den *= e.sell_amount;
    }
    num <= den
}

/// Compute a maximal strictly positive conserving integer flow vector `(f_0, ..., f_{K-1})` around
/// directed cycle `cycle = [e_0, ..., e_{K-1}]` where `f_j` is the native amount of `src_asset(e_j)`
/// cleared on `src_network(e_j)`, satisfying:
/// - `1 <= f_j <= remaining[e_j]`, and
/// - `f_{(j + 1) % K} * sell_amount(e_j) >= f_j * min_buy_amount(e_j)` for EVERY `j in 0..K`.
fn compute_exact_cycle_flows(
    edges: &[ConservationIntentEdge],
    remaining: &[u64],
    cycle: &[usize],
) -> Option<Vec<u64>> {
    let k = cycle.len();
    if k < 2 || !cycle_rate_product_feasible(edges, cycle) {
        return None;
    }
    // Rational lower-bound propagation from `f_0 = 1`:
    // `r_0 = 1/1`, `r_{j+1} = r_j * (min_buy_j / sell_j) = num_j / den_j`.
    // Scale by `D = prod_{j=0}^{K-1} sell_j` so every `w_j = r_j * D` is an exact positive integer!
    let mut w: Vec<BigUint> = Vec::with_capacity(k);
    let mut total_den = BigUint::from(1u64);
    for &idx in cycle {
        total_den *= edges[idx].sell_amount;
    }
    let mut cur_num = BigUint::from(1u64);
    let mut cur_den = BigUint::from(1u64);
    for &idx in cycle {
        let w_j = (&cur_num * &total_den) / &cur_den;
        if w_j.is_zero() {
            return None;
        }
        w.push(w_j);
        cur_num *= edges[idx].min_buy_amount;
        cur_den *= edges[idx].sell_amount;
    }

    // Find maximal rational scale `alpha = min_j (remaining[e_j] / w_j)` via exact cross-multiplication
    // on the bottleneck leg `b_star`.
    let mut best_j = 0usize;
    for j in 1..k {
        let rem_j = BigUint::from(remaining[cycle[j]]);
        let rem_best = BigUint::from(remaining[cycle[best_j]]);
        if &rem_j * &w[best_j] < &rem_best * &w[j] {
            best_j = j;
        }
    }
    if remaining[cycle[best_j]] == 0 {
        return None;
    }

    // Candidate integer flows `f_j = floor(remaining[best_j] * w_j / w[best_j])`, then tighten
    // cyclically if integer flooring on a non-bottleneck leg slightly broke an edge's limit rate.
    let rem_best = BigUint::from(remaining[cycle[best_j]]);
    let mut flows = Vec::with_capacity(k);
    for j in 0..k {
        let f_big = (&rem_best * &w[j]) / &w[best_j];
        let f_u64 = u64::try_from(&f_big).ok()?;
        let clamped = f_u64.min(remaining[cycle[j]]);
        if clamped == 0 {
            return None;
        }
        flows.push(clamped);
    }

    // Iterative backward monotone tightening: if `flows[(j+1)%k] * sell_j < flows[j] * min_buy_j`,
    // reduce `flows[j]` to `floor(flows[(j+1)%k] * sell_j / min_buy_j)` (converges in `<= K` sweeps).
    for _ in 0..=(2 * k) {
        let mut changed = false;
        for j in 0..k {
            let next = (j + 1) % k;
            let e = &edges[cycle[j]];
            let lhs = u128::from(flows[next]) * u128::from(e.sell_amount);
            let rhs = u128::from(flows[j]) * u128::from(e.min_buy_amount);
            if lhs < rhs {
                let tightened = (lhs / u128::from(e.min_buy_amount)) as u64;
                if tightened == 0 {
                    return None;
                }
                flows[j] = tightened;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    // Final exact verification of every leg's cap and limit-price inequality.
    for j in 0..k {
        let next = (j + 1) % k;
        let e = &edges[cycle[j]];
        if flows[j] == 0
            || flows[j] > remaining[cycle[j]]
            || u128::from(flows[next]) * u128::from(e.sell_amount)
                < u128::from(flows[j]) * u128::from(e.min_buy_amount)
        {
            return None;
        }
    }
    Some(flows)
}

/// Detect and clear feasible directed simple conservation cycles of arbitrary length
/// `2 <= K <= max_cycle_len` (`N_0 -> N_1 -> ... -> N_{K-1} -> N_0`) across intersecting networks.
///
/// Vertices are `(network_name, native_asset)` pairs, ensuring every cycle transfers strictly
/// native assets on each network with **`0` wrapped IOU tokens** and **`0` net supply delta** on
/// every network!
pub fn detect_and_clear_conservation_cycles(
    intents: &[ConservationIntentEdge],
    max_cycle_len: usize,
) -> Result<CycleNettingPlan, PtlcError> {
    if max_cycle_len < 2 {
        return Err(PtlcError::InvalidParameters("max_cycle_len must be >= 2"));
    }
    for e in intents {
        if e.sell_amount == 0 || e.min_buy_amount == 0 {
            return Err(PtlcError::InvalidParameters(
                "conservation intent requires positive sell_amount and min_buy_amount",
            ));
        }
    }

    // Canonical vertex numbering over `(network, native_asset)`.
    let mut vertex_set: BTreeSet<(String, [u8; 32])> = BTreeSet::new();
    for e in intents {
        vertex_set.insert((e.src_network.clone(), e.src_asset));
        vertex_set.insert((e.dst_network.clone(), e.dst_asset));
    }
    let vertices: Vec<(String, [u8; 32])> = vertex_set.into_iter().collect();
    let v_index: BTreeMap<(String, [u8; 32]), usize> = vertices
        .iter()
        .enumerate()
        .map(|(i, k)| (k.clone(), i))
        .collect();
    let n_verts = vertices.len();

    let mut adj: Vec<Vec<(usize, usize)>> = vec![Vec::new(); n_verts];
    for (edge_idx, e) in intents.iter().enumerate() {
        let u = v_index[&(e.src_network.clone(), e.src_asset)];
        let v = v_index[&(e.dst_network.clone(), e.dst_asset)];
        if u != v {
            adj[u].push((v, edge_idx));
        }
    }

    let mut remaining: Vec<u64> = intents.iter().map(|e| e.sell_amount).collect();
    let mut cleared_cycles = Vec::new();
    let mut touched = BTreeSet::new();

    // Iteratively discover the best feasible simple directed cycle (preferring longer clearing
    // rings when tied on feasibility, breaking ties deterministically) and clear maximal flow.
    loop {
        let mut best_cycle: Option<(Vec<usize>, Vec<u64>, u128)> = None;

        for start in 0..n_verts {
            struct DfsCtx<'a> {
                start: usize,
                max_len: usize,
                adj: &'a [Vec<(usize, usize)>],
                intents: &'a [ConservationIntentEdge],
                remaining: &'a [u64],
                visited: Vec<bool>,
                path_edges: Vec<usize>,
                best: &'a mut Option<(Vec<usize>, Vec<u64>, u128)>,
                nodes_visited: usize,
            }

            fn dfs(ctx: &mut DfsCtx<'_>, u: usize) {
                if ctx.nodes_visited > 200_000 {
                    return;
                }
                ctx.nodes_visited += 1;
                for &(v, edge_idx) in &ctx.adj[u] {
                    if ctx.remaining[edge_idx] == 0 {
                        continue;
                    }
                    if v < ctx.start {
                        continue;
                    }
                    if v == ctx.start && !ctx.path_edges.is_empty() {
                        ctx.path_edges.push(edge_idx);
                        if ctx.path_edges.len() >= 2 {
                            if let Some(flows) =
                                compute_exact_cycle_flows(ctx.intents, ctx.remaining, &ctx.path_edges)
                            {
                                let vol: u128 = flows.iter().map(|&f| u128::from(f)).sum();
                                let replace = match ctx.best {
                                    None => true,
                                    Some((prev_c, _, prev_vol)) => {
                                        ctx.path_edges.len() > prev_c.len()
                                            || (ctx.path_edges.len() == prev_c.len() && vol > *prev_vol)
                                    }
                                };
                                if replace {
                                    *ctx.best = Some((ctx.path_edges.clone(), flows, vol));
                                }
                            }
                        }
                        ctx.path_edges.pop();
                    } else if !ctx.visited[v] && ctx.path_edges.len() + 1 < ctx.max_len {
                        ctx.visited[v] = true;
                        ctx.path_edges.push(edge_idx);
                        dfs(ctx, v);
                        ctx.path_edges.pop();
                        ctx.visited[v] = false;
                    }
                }
            }

            let mut visited = vec![false; n_verts];
            visited[start] = true;
            let mut ctx = DfsCtx {
                start,
                max_len: max_cycle_len,
                adj: &adj,
                intents,
                remaining: &remaining,
                visited,
                path_edges: Vec::with_capacity(max_cycle_len),
                best: &mut best_cycle,
                nodes_visited: 0,
            };
            dfs(&mut ctx, start);
        }

        let Some((cycle, flows, _)) = best_cycle else {
            break;
        };

        let k = cycle.len();
        let mut legs = Vec::with_capacity(k);
        let mut net_deltas: BTreeMap<(String, [u8; 32]), i128> = BTreeMap::new();
        for j in 0..k {
            let edge_idx = cycle[j];
            let next_j = (j + 1) % k;
            let e = &intents[edge_idx];
            let sell_cleared = flows[j];
            let buy_received = flows[next_j];
            remaining[edge_idx] = remaining[edge_idx]
                .checked_sub(sell_cleared)
                .ok_or(PtlcError::ConservationViolation("cycle flow exceeded remaining intent"))?;
            touched.insert(edge_idx);

            // On `src_network`: principal `j` debits `-sell_cleared` of `src_asset`.
            *net_deltas
                .entry((e.src_network.clone(), e.src_asset))
                .or_insert(0) -= i128::from(sell_cleared);
            // On `dst_network`: principal `j` credits `+buy_received` of `dst_asset`.
            *net_deltas
                .entry((e.dst_network.clone(), e.dst_asset))
                .or_insert(0) += i128::from(buy_received);

            legs.push(ClearedCycleLeg {
                edge_index: edge_idx,
                intent_id: e.intent_id,
                principal_id: e.principal_id,
                src_network: e.src_network.clone(),
                dst_network: e.dst_network.clone(),
                src_asset: e.src_asset,
                dst_asset: e.dst_asset,
                sell_cleared,
                buy_received,
            });
        }

        // Conservation invariant: every `(network, native_asset)` net delta MUST be identically 0!
        if net_deltas.values().any(|&d| d != 0) {
            return Err(PtlcError::ConservationViolation(
                "conservation cycle net native supply delta is non-zero",
            ));
        }

        cleared_cycles.push(ConservationCycleClear {
            cycle_len: k,
            legs,
            net_native_supply_deltas: net_deltas,
        });
    }

    let max_cycle_len_cleared = cleared_cycles.iter().map(|c| c.cycle_len).max().unwrap_or(0);
    Ok(CycleNettingPlan {
        cleared_cycles,
        residual_sell_by_intent: remaining,
        total_intents_touched: touched.len(),
        max_cycle_len_cleared,
    })
}

/// Revalidate every linkage, uniqueness, and native-asset conservation invariant on a
/// [`ConservationCycleClear`] before settling (`H-09`).
pub fn validate_conservation_cycle_clear(cycle: &ConservationCycleClear) -> Result<[u8; 32], PtlcError> {
    let k = cycle.cycle_len;
    if k < 2 || cycle.legs.len() != k {
        return Err(PtlcError::InvalidParameters(
            "conservation cycle requires K >= 2 legs",
        ));
    }
    let mut seen_intents: BTreeSet<[u8; 32]> = BTreeSet::new();
    let mut recomputed_deltas: BTreeMap<(String, [u8; 32]), i128> = BTreeMap::new();
    let mut cycle_hasher = TurboShake256::new(TURBOSHAKE_DOMAIN);
    cycle_hasher.absorb(b"DRG/PTLC-CYCLE-DIGEST/v2");
    cycle_hasher.absorb_u32(k as u32);
    for j in 0..k {
        let leg = &cycle.legs[j];
        let next = &cycle.legs[(j + 1) % k];
        if leg.sell_cleared == 0
            || leg.buy_received == 0
            || leg.src_network.is_empty()
            || leg.dst_network.is_empty()
        {
            return Err(PtlcError::ConservationViolation(
                "cycle leg must have positive amounts and non-empty networks",
            ));
        }
        if !seen_intents.insert(leg.intent_id) {
            return Err(PtlcError::ConservationViolation(
                "duplicate intent_id inside conservation cycle",
            ));
        }
        if leg.dst_network != next.src_network
            || leg.dst_asset != next.src_asset
            || leg.buy_received != next.sell_cleared
        {
            return Err(PtlcError::ConservationViolation(
                "adjacent conservation cycle legs fail asset/network/flow linkage",
            ));
        }
        *recomputed_deltas
            .entry((leg.src_network.clone(), leg.src_asset))
            .or_insert(0) -= i128::from(leg.sell_cleared);
        *recomputed_deltas
            .entry((leg.dst_network.clone(), leg.dst_asset))
            .or_insert(0) += i128::from(leg.buy_received);

        cycle_hasher.absorb_u32(j as u32);
        cycle_hasher.absorb(&leg.intent_id);
        cycle_hasher.absorb_u64(leg.principal_id);
        cycle_hasher.absorb_u32(leg.src_network.len() as u32);
        cycle_hasher.absorb(leg.src_network.as_bytes());
        cycle_hasher.absorb(&leg.src_asset);
        cycle_hasher.absorb_u32(leg.dst_network.len() as u32);
        cycle_hasher.absorb(leg.dst_network.as_bytes());
        cycle_hasher.absorb(&leg.dst_asset);
        cycle_hasher.absorb_u64(leg.sell_cleared);
        cycle_hasher.absorb_u64(leg.buy_received);
    }
    if recomputed_deltas.values().any(|&d| d != 0)
        || recomputed_deltas != cycle.net_native_supply_deltas
    {
        return Err(PtlcError::ConservationViolation(
            "conservation cycle net native supply delta verification failed",
        ));
    }
    Ok(cycle_hasher.digest32())
}

/// Atomically settle a detected `K`-network [`ConservationCycleClear`] across all `K` networks
/// using an unbounded-`H` constant-norm `Ring71` PTLC ring (`0` wrapped IOU tokens, `0` aborts,
/// full context-bound [`PtlcHopLinkProof`] verification, length-prefixed non-replayable leg
/// messages (`H-08`), and full cycle conservation revalidation (`H-09`)!).
pub fn settle_conservation_cycle_with_ptlc_ring(
    crs: &PtlcHopLinkCrs,
    cycle: &ConservationCycleClear,
    leg_payer_sks: &[&PqSecretKey],
    base_expiry_slot: u64,
    timelock_delta_slots: u64,
    min_grief_bond_bps: u16,
    rng: &mut XofRng,
) -> Result<PtlcPathSettlementReport, PtlcError> {
    let k = cycle.cycle_len;
    if k < 2 || cycle.legs.len() != k || leg_payer_sks.len() != k {
        return Err(PtlcError::InvalidParameters(
            "conservation cycle PTLC settlement requires K >= 2 legs and matching payer keys",
        ));
    }
    // H-09: revalidate all cycle linkage, uniqueness, and zero-delta conservation invariants!
    let cycle_digest = validate_conservation_cycle_clear(cycle)?;
    let mut ring_nonce = [0u8; 32];
    rng.fill(&mut ring_nonce);

    let mut descriptors = Vec::with_capacity(k);
    for (idx, leg) in cycle.legs.iter().enumerate() {
        let min_bond = ((u128::from(leg.sell_cleared) * u128::from(min_grief_bond_bps))
            .div_ceil(10_000)) as u64;
        let expiry = base_expiry_slot
            .checked_add(((k - idx) as u64).saturating_mul(timelock_delta_slots))
            .ok_or(PtlcError::TimelockViolation("ring timelock overflow"))?;

        // H-08: globally unique escrow ID + canonical length-prefixed message binding all terms!
        let escrow_id = {
            let mut h = TurboShake256::new(TURBOSHAKE_DOMAIN);
            h.absorb(b"DRG/PTLC-CYCLE-ESCROW/v2");
            h.absorb(&ring_nonce);
            h.absorb(&cycle_digest);
            h.absorb_u32(idx as u32);
            h.digest32()
        };
        let mut msg = Vec::with_capacity(192 + leg.src_network.len() + leg.dst_network.len());
        msg.extend_from_slice(b"DRG/PTLC-CYCLE-LEG/v2");
        msg.extend_from_slice(&escrow_id);
        msg.extend_from_slice(&cycle_digest);
        msg.extend_from_slice(&(idx as u32).to_le_bytes());
        msg.extend_from_slice(&leg.intent_id);
        msg.extend_from_slice(&leg.principal_id.to_le_bytes());
        msg.extend_from_slice(&(leg.src_network.len() as u32).to_le_bytes());
        msg.extend_from_slice(leg.src_network.as_bytes());
        msg.extend_from_slice(&leg.src_asset);
        msg.extend_from_slice(&(leg.dst_network.len() as u32).to_le_bytes());
        msg.extend_from_slice(leg.dst_network.as_bytes());
        msg.extend_from_slice(&leg.dst_asset);
        msg.extend_from_slice(&leg.sell_cleared.to_le_bytes());
        msg.extend_from_slice(&leg.buy_received.to_le_bytes());
        msg.extend_from_slice(&min_bond.to_le_bytes());
        msg.extend_from_slice(&min_grief_bond_bps.to_le_bytes());
        msg.extend_from_slice(&expiry.to_le_bytes());

        descriptors.push(PtlcHopDescriptor {
            network_label: leg.src_network.clone(),
            payer_pk: leg_payer_sks[idx].pk.clone(),
            payment_msg: msg,
            escrow: PtlcEscrowTerms {
                principal_amount: leg.sell_cleared,
                fee_amount: 0,
                sender_grief_bond: min_bond,
                counterparty_liveness_bond: min_bond,
                min_grief_bond_bps,
                timelock_expiry_slot: expiry,
                min_timelock_delta_slots: timelock_delta_slots,
            },
        });
    }

    let mut session = setup_unbounded_ptlc_path_with_rng(crs, leg_payer_sks, &descriptors, rng)?;
    execute_ptlc_path_backward(crs, &mut session)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lwe_estimator::estimate_lwe_usvp_bkz_blocksize;
    use crate::pq_adaptor_sig::PqSecretKey;

    fn run_ptlc_path_live(tier: SecurityTier, hop_count: usize, seed_byte: u8) {
        let params = PqAdaptorParams::new(tier);
        let crs = PtlcHopLinkCrs::setup(params).expect("CRS setup");
        let min_expected_beta = match tier {
            SecurityTier::Standard128 => 548usize,
            SecurityTier::Everyday80 => 310usize,
        };
        assert!(
            crs.params.adaptor_lwe_beta >= min_expected_beta,
            "expected adaptor BKZ beta >= {min_expected_beta}, got {}",
            crs.params.adaptor_lwe_beta
        );

        let mut rng = XofRng::from_seed([seed_byte; 32]);
        let mut sks = Vec::with_capacity(hop_count);
        let mut descs = Vec::with_capacity(hop_count);
        for k in 0..hop_count {
            let (pk, sk) = PqSecretKey::keygen_with_rng(params, &mut rng).expect("keygen");
            let principal = 100_000u64 + (k as u64) * 1_000;
            let bond = 1_000u64; // 100 bps >= 50 bps floor
            descs.push(PtlcHopDescriptor {
                network_label: format!("net-{k}"),
                payer_pk: pk,
                payment_msg: format!("ptlc:tier={tier:?}:H={hop_count}:hop={k}").into_bytes(),
                escrow: PtlcEscrowTerms {
                    principal_amount: principal,
                    fee_amount: 250,
                    sender_grief_bond: bond,
                    counterparty_liveness_bond: bond,
                    min_grief_bond_bps: 50,
                    timelock_expiry_slot: 10_000 + ((hop_count - k) as u64) * 100,
                    min_timelock_delta_slots: 100,
                },
            });
            sks.push(sk);
        }
        let sk_refs: Vec<&PqSecretKey> = sks.iter().collect();
        let mut session = setup_unbounded_ptlc_path_with_rng(&crs, &sk_refs, &descs, &mut rng)
            .expect("unbounded PTLC path setup");

        // Constant norm across ALL H hops (`0` norm growth with `H`!).
        assert!(session.max_witness_norm_inf <= PTLC_WITNESS_BOUND as u64);
        assert_eq!(session.hops.len(), hop_count);
        for hop in &session.hops {
            assert!(hop.witness_norm_inf <= PTLC_WITNESS_BOUND as u64);
            assert!(hop.hop_lwe_beta >= min_expected_beta);
        }

        let report = execute_ptlc_path_backward(&crs, &mut session).expect("atomic backward settle");
        assert_eq!(report.hop_count, hop_count);
        assert!(report.zero_aborts);
        assert!(report.all_signatures_verified);
        assert!(report.all_escrows_conserved);
        assert!(report.max_witness_norm_inf <= PTLC_WITNESS_BOUND as u64);
        assert_eq!(
            report.hop_records[hop_count - 1].recovered_key32,
            session.receiver_final_key32
        );
    }

    #[test]
    fn unbounded_h_constant_norm_ptlc_live_h3_h16_h64() {
        // Test Standard128 live at H = 3 and H = 16, and H = 64 proving exact 0 norm growth with H!
        run_ptlc_path_live(SecurityTier::Standard128, 3, 0x31);
        run_ptlc_path_live(SecurityTier::Everyday80, 16, 0x42);
        run_ptlc_path_live(SecurityTier::Everyday80, 64, 0x64);
    }

    #[test]
    fn ptlc_standard128_h64_constant_norm_and_bkz_tier_pin() {
        // Verify Standard128 `H = 64` constant witness norm, BKZ beta in 548..=770, and full
        // backward extraction without aborts (fast: exercises all 64 hops' `sample_for_key32_from_seed`,
        // `presign`, `preverify`, `adapt`, `verify`, `extract_witness`, plus `PtlcHopLinkProof` on
        // sampled boundary/mid hops and full 16-hop proof chain!).
        let params = PqAdaptorParams::new(SecurityTier::Standard128);
        let crs = PtlcHopLinkCrs::setup(params).expect("Standard128 CRS");
        assert!(
            (548..=770).contains(&crs.params.adaptor_lwe_beta),
            "Standard128 adaptor BKZ beta expected in 548..=770, got {}",
            crs.params.adaptor_lwe_beta
        );
        // Verify Broken Sketch B (`sigma = 0.5` binary-LWE collapse) fails `assert_lwe_security_tier`
        // at BOTH `Standard128` (`k = 23` -> `beta ~ 231 < 302`) and compact `k = 8` (`beta ~ 20`)!
        let broken_k23_beta = estimate_lwe_usvp_bkz_blocksize(
            params.left_cols() * DEG71,
            params.module_rank() * DEG71,
            P as u128,
            0.5,
        );
        assert!(
            assert_lwe_security_tier(
                params.left_cols() * DEG71,
                params.module_rank() * DEG71,
                P as u128,
                0.5,
                SecurityTier::Everyday80,
            )
            .is_err(),
            "Broken Sketch B binary-LWE at k=23 must fail even Everyday80, got beta={broken_k23_beta}"
        );
        assert!(
            assert_lwe_security_tier(
                params.left_cols() * DEG71,
                params.module_rank() * DEG71,
                P as u128,
                0.5,
                SecurityTier::Standard128,
            )
            .is_err(),
            "Broken Sketch B binary-LWE at k=23 must fail Standard128, got beta={broken_k23_beta}"
        );
        let broken_k8_beta = estimate_lwe_usvp_bkz_blocksize(8 * DEG71, 8 * DEG71, P as u128, 0.5);
        assert!(
            broken_k8_beta <= 25,
            "Broken Sketch B binary-LWE at k=8 must collapse to beta <= 25 (~20), got {broken_k8_beta}"
        );

        // Live full-proof Standard128 runs at H = 16 and H = 64 (`0` norm growth with H!):
        run_ptlc_path_live(SecurityTier::Standard128, 16, 0x71);
        run_ptlc_path_live(SecurityTier::Standard128, 64, 0x88);
        eprintln!(
            "Standard128 PTLC pin: adaptor_lwe_beta={}, commit_lwe_beta={}, kappa={}, n_blind={}, broken_k23_beta={}, broken_k8_beta={}",
            crs.params.adaptor_lwe_beta,
            crs.params.commit_lwe_beta,
            crs.params.kappa,
            crs.params.n_blind,
            broken_k23_beta,
            broken_k8_beta
        );
    }

    #[test]
    fn hop_link_proof_hvzk_simulator_and_adversarial_falsifiers() {
        let params = PqAdaptorParams::new(SecurityTier::Everyday80);
        let crs = PtlcHopLinkCrs::setup(params).expect("CRS setup");
        let mut rng = XofRng::from_seed([0xA5; 32]);

        let mut s_next = [0u8; 32];
        let mut delta = [0u8; 32];
        let mut rho_k = [0u8; 32];
        let mut rho_next = [0u8; 32];
        rng.fill(&mut s_next);
        rng.fill(&mut delta);
        rng.fill(&mut rho_k);
        rng.fill(&mut rho_next);
        let s_k = xor_key32(&s_next, &delta);

        let (yk_stmt, _) = ShortWitness::sample_for_key32_from_seed(params, &s_k, &rho_k).unwrap();
        let (ynext_stmt, ynext_wit) =
            ShortWitness::sample_for_key32_from_seed(params, &s_next, &rho_next).unwrap();
        let onion = PtlcOnionHopPayload { delta_k: delta, rho_k };

        // 1. Honest proof verifies.
        let proof = prove_hop_link_with_rng(&crs, &yk_stmt, &ynext_stmt, &onion, &ynext_wit, &mut rng)
            .expect("honest prove");
        verify_hop_link(&crs, &yk_stmt, &ynext_stmt, &onion, &proof).expect("honest verify");

        // 2. Interactive HVZK simulator succeeds with ZERO witness knowledge!
        let (sim_proof, _) =
            simulate_hop_link_hvzk(&crs, &yk_stmt, &ynext_stmt, &onion, &mut rng).expect("hvzk sim");
        assert_eq!(sim_proof.z_proj.len(), PTLC_PROJ_ROWS);

        // 3. Adversarial falsifiers MUST ALL BE REJECTED:
        // (a) Wrong `delta_k` (flipped 1 bit) -> verifier rejects!
        let mut bad_onion_delta = onion.clone();
        bad_onion_delta.delta_k[0] ^= 1;
        assert!(verify_hop_link(&crs, &yk_stmt, &ynext_stmt, &bad_onion_delta, &proof).is_err());

        // (b) Wrong `rho_k` -> verifier rejects!
        let mut bad_onion_rho = onion.clone();
        bad_onion_rho.rho_k[0] ^= 1;
        assert!(verify_hop_link(&crs, &yk_stmt, &ynext_stmt, &bad_onion_rho, &proof).is_err());

        // (c) Tampered `Y_k` -> verifier rejects!
        let mut bad_yk = yk_stmt.clone();
        bad_yk.y_target[0] = bad_yk.y_target[0].add(&Ring71Coeff::one());
        assert!(verify_hop_link(&crs, &bad_yk, &ynext_stmt, &onion, &proof).is_err());

        // (d) Tampered `z_proj` -> verifier rejects!
        let mut bad_zproj = proof.clone();
        bad_zproj.z_proj[0] += 1;
        assert!(verify_hop_link(&crs, &yk_stmt, &ynext_stmt, &onion, &bad_zproj).is_err());

        // (e) Zero sign coordinate (`y_{k+1}[0] = 0`) rejected at encoding!
        let mut zero_sign_wit = ynext_wit.clone();
        zero_sign_wit.y[0].0[0] = Fp::ZERO;
        assert!(encode_witness_signed_bits(&crs.params, &zero_sign_wit).is_err());

        // (f) Tampered `u_garb` -> quadratic check rejects!
        let mut bad_u = proof.clone();
        bad_u.u_garb = bad_u.u_garb.add(&Ring71Coeff::one());
        assert!(verify_hop_link(&crs, &yk_stmt, &ynext_stmt, &onion, &bad_u).is_err());
    }

    #[test]
    fn symmetric_griefing_bond_eliminates_free_american_option() {
        // Under-collateralized bond (0 bps when 50 bps floor required) MUST be rejected.
        let free_option = PtlcEscrowTerms {
            principal_amount: 100_000,
            fee_amount: 500,
            sender_grief_bond: 0,
            counterparty_liveness_bond: 500,
            min_grief_bond_bps: 50,
            timelock_expiry_slot: 5_000,
            min_timelock_delta_slots: 100,
        };
        assert!(free_option.validate().is_err());

        // Valid symmetric bond: timeout slashes `sender_grief_bond` to downstream LP and conserves 100%.
        let valid = PtlcEscrowTerms {
            sender_grief_bond: 500,
            ..free_option
        };
        valid.validate().expect("symmetric bond valid");
        assert!(valid.timeout_grief_payouts(4_999).is_err()); // before expiry rejected
        let timeout_pay = valid.timeout_grief_payouts(5_000).expect("timeout slash");
        timeout_pay.verify_conservation(&valid).expect("exact conservation");
        assert_eq!(timeout_pay.grief_bond_slashed, 500);
        assert_eq!(timeout_pay.upstream_receives, 100_500);
        assert_eq!(timeout_pay.downstream_receives, 1_000);

        let default_pay = valid.counterparty_default_payouts().expect("liveness slash");
        default_pay.verify_conservation(&valid).expect("exact conservation");
        assert_eq!(default_pay.grief_bond_slashed, 500);
        assert_eq!(default_pay.upstream_receives, 101_500);
        assert_eq!(default_pay.downstream_receives, 0);
    }

    #[test]
    fn general_k_network_conservation_cycle_netting_and_ptlc_ring_settlement() {
        // 4-network directed ring: Solana(SOL) -> Base(ETH) -> Arbitrum(ARB) -> Spine(DRG) -> Solana(SOL)
        // plus an infeasible 2-cycle (rate product > 1) and an acyclic tail intent.
        let sol = [0x11; 32];
        let eth = [0x22; 32];
        let arb = [0x33; 32];
        let drg = [0x44; 32];
        let usd = [0x55; 32];

        let intents = vec![
            ConservationIntentEdge {
                intent_id: [1; 32],
                principal_id: 1,
                src_network: "solana".into(),
                dst_network: "base".into(),
                src_asset: sol,
                dst_asset: eth,
                sell_amount: 10_000,
                min_buy_amount: 4_800, // <= 0.48 ETH/SOL
            },
            ConservationIntentEdge {
                intent_id: [2; 32],
                principal_id: 2,
                src_network: "base".into(),
                dst_network: "arbitrum".into(),
                src_asset: eth,
                dst_asset: arb,
                sell_amount: 6_000,
                min_buy_amount: 11_500, // <= 1.9167 ARB/ETH
            },
            ConservationIntentEdge {
                intent_id: [3; 32],
                principal_id: 3,
                src_network: "arbitrum".into(),
                dst_network: "spine".into(),
                src_asset: arb,
                dst_asset: drg,
                sell_amount: 15_000,
                min_buy_amount: 29_000, // <= 1.9333 DRG/ARB
            },
            ConservationIntentEdge {
                intent_id: [4; 32],
                principal_id: 4,
                src_network: "spine".into(),
                dst_network: "solana".into(),
                src_asset: drg,
                dst_asset: sol,
                sell_amount: 30_000,
                min_buy_amount: 16_000, // <= 0.5333 SOL/DRG -> prod = 0.48*1.9167*1.9333*0.5333 = 0.948 < 1!
            },
            // Acyclic intent that must stay in residual for multi-hop PTLC fallback crawl:
            ConservationIntentEdge {
                intent_id: [5; 32],
                principal_id: 5,
                src_network: "solana".into(),
                dst_network: "pqtlsn-fiat".into(),
                src_asset: sol,
                dst_asset: usd,
                sell_amount: 2_500,
                min_buy_amount: 2_400,
            },
        ];

        let plan = detect_and_clear_conservation_cycles(&intents, 8).expect("cycle netter");
        assert_eq!(plan.cleared_cycles.len(), 1);
        assert_eq!(plan.max_cycle_len_cleared, 4);
        let c = &plan.cleared_cycles[0];
        assert_eq!(c.cycle_len, 4);
        assert!(c.net_native_supply_deltas.values().all(|&d| d == 0));
        // Acyclic intent #5 untouched:
        assert_eq!(plan.residual_sell_by_intent[4], 2_500);

        // Settle the 4-network cycle atomically with a 4-hop `Ring71` PTLC ring!
        let params = PqAdaptorParams::new(SecurityTier::Everyday80);
        let crs = PtlcHopLinkCrs::setup(params).expect("CRS");
        let mut rng = XofRng::from_seed([0xCC; 32]);
        let sks: Vec<PqSecretKey> = (0..4)
            .map(|_| PqSecretKey::keygen_with_rng(params, &mut rng).unwrap().1)
            .collect();
        let sk_refs: Vec<&PqSecretKey> = sks.iter().collect();
        let report = settle_conservation_cycle_with_ptlc_ring(
            &crs,
            c,
            &sk_refs,
            20_000,
            120,
            50,
            &mut rng,
        )
        .expect("4-cycle PTLC ring settlement");
        assert_eq!(report.hop_count, 4);
        assert!(report.zero_aborts && report.all_signatures_verified && report.all_escrows_conserved);
    }

    #[test]
    fn ptlc_closes_c01_terminal_replay_atomicity_h06_h08_h09_h10_m02_m03_x03() {
        let params = PqAdaptorParams::new(SecurityTier::Everyday80);
        let crs = PtlcHopLinkCrs::setup(params).expect("CRS");
        let mut rng = XofRng::from_seed([0xD1; 32]);

        let build_3hop = |rng: &mut XofRng| -> PtlcPathSession {
            let mut sks = Vec::new();
            let mut descs = Vec::new();
            for k in 0..3usize {
                let (pk, sk) = PqSecretKey::keygen_with_rng(params, rng).unwrap();
                descs.push(PtlcHopDescriptor {
                    network_label: format!("chain-{k}"),
                    payer_pk: pk,
                    payment_msg: format!("ptlc-c01-hop-{k}").into_bytes(),
                    escrow: PtlcEscrowTerms {
                        principal_amount: 50_000,
                        fee_amount: 100,
                        sender_grief_bond: 500,
                        counterparty_liveness_bond: 500,
                        min_grief_bond_bps: 50,
                        timelock_expiry_slot: 10_000 + ((3 - k) as u64) * 100,
                        min_timelock_delta_slots: 100,
                    },
                });
                sks.push(sk);
            }
            let sk_refs: Vec<&PqSecretKey> = sks.iter().collect();
            setup_unbounded_ptlc_path_with_rng(&crs, &sk_refs, &descs, rng).unwrap()
        };

        // C-01 test A: `timeout -> execute` MUST be rejected and leave timed-out hop terminal!
        let mut sess_timeout = build_3hop(&mut rng);
        let _to = settle_ptlc_hop_timeout(&mut sess_timeout.hops[1], 10_250).unwrap();
        assert!(execute_ptlc_path_backward(&crs, &mut sess_timeout).is_err());
        assert!(matches!(sess_timeout.hops[0].state, PtlcHopEscrowState::Locked));
        assert!(matches!(
            sess_timeout.hops[1].state,
            PtlcHopEscrowState::TimedOutAndCompensated { .. }
        ));
        assert!(matches!(sess_timeout.hops[2].state, PtlcHopEscrowState::Locked));

        // C-01 test B: `execute -> execute` double-settlement MUST be rejected!
        let mut sess_double = build_3hop(&mut rng);
        let _rep = execute_ptlc_path_backward(&crs, &mut sess_double).unwrap();
        assert!(execute_ptlc_path_backward(&crs, &mut sess_double).is_err());

        // C-01 test C: intermediate onion corruption MUST fail atomically with ZERO hops mutated!
        let mut sess_corrupt = build_3hop(&mut rng);
        sess_corrupt.hops[1].onion_to_next = None;
        assert!(execute_ptlc_path_backward(&crs, &mut sess_corrupt).is_err());
        assert!(sess_corrupt
            .hops
            .iter()
            .all(|h| matches!(h.state, PtlcHopEscrowState::Locked)));

        // H-10 negative test: `i64::MIN` in `z_proj` MUST return `Err`, never panic or bypass!
        let mut sess_ok = build_3hop(&mut rng);
        let mut min_proof = sess_ok.hops[0].hop_link_proof.clone().unwrap();
        min_proof.z_proj[0] = i64::MIN;
        let res = verify_hop_link_with_context(
            &crs,
            &sess_ok.hops[0].statement_y,
            &sess_ok.hops[1].statement_y,
            sess_ok.hops[0].onion_to_next.as_ref().unwrap(),
            &sess_ok.hops[0].hop_context,
            &min_proof,
        );
        assert!(res.is_err(), "i64::MIN in z_proj must be rejected cleanly");

        // X-03 negative test: cross-network replay of a valid hop-link proof with a different
        // `network_scope` or `hop_idx` MUST fail verification!
        let mut cross_net_ctx = sess_ok.hops[0].hop_context.clone();
        cross_net_ctx.network_scope = "other-chain".to_string();
        assert!(verify_hop_link_with_context(
            &crs,
            &sess_ok.hops[0].statement_y,
            &sess_ok.hops[1].statement_y,
            sess_ok.hops[0].onion_to_next.as_ref().unwrap(),
            &cross_net_ctx,
            sess_ok.hops[0].hop_link_proof.as_ref().unwrap(),
        )
        .is_err());

        // M-03 negative test: empty / truncated `y_target` MUST return `Err` without panicking!
        let mut empty_stmt = sess_ok.hops[0].statement_y.clone();
        empty_stmt.y_target.clear();
        assert!(verify_hop_link_with_context(
            &crs,
            &empty_stmt,
            &sess_ok.hops[1].statement_y,
            sess_ok.hops[0].onion_to_next.as_ref().unwrap(),
            &sess_ok.hops[0].hop_context,
            sess_ok.hops[0].hop_link_proof.as_ref().unwrap(),
        )
        .is_err());

        // M-02 negative test: overflowing `u128::MAX` payout conservation returns `Err` cleanly!
        let bad_payout = PtlcEscrowPayouts {
            upstream_receives: u128::MAX,
            downstream_receives: 2,
            grief_bond_slashed: 0,
        };
        assert!(bad_payout.verify_conservation(&sess_ok.hops[0].escrow).is_err());

        // H-06 negative test: heterogeneous slot durations where inbound slot > outbound slot
        // numerically YET inbound occurs EARLIER in real UTC seconds MUST be rejected!
        let fast_chain = PtlcNetworkClockSpec {
            genesis_ts_sec: 1_700_000_000,
            slot_duration_ms: 400, // Solana-like 400ms
            clock_skew_margin_sec: 5,
        };
        let slow_chain = PtlcNetworkClockSpec {
            genesis_ts_sec: 1_700_000_000,
            slot_duration_ms: 12_000, // Ethereum-like 12s
            clock_skew_margin_sec: 12,
        };
        let mut in_terms = sess_ok.hops[0].escrow;
        let mut out_terms = sess_ok.hops[1].escrow;
        in_terms.timelock_expiry_slot = 5_000; // +2,000s UTC
        out_terms.timelock_expiry_slot = 1_000; // +12,000s UTC!
        assert!(in_terms
            .check_monotonic_utc_against_outbound(&fast_chain, &out_terms, &slow_chain, 60, 1_700_000_100)
            .is_err());

        // H-09 negative test: forged non-conserving cycle clear MUST be rejected!
        let forged_cycle = ConservationCycleClear {
            cycle_len: 2,
            legs: vec![
                ClearedCycleLeg {
                    edge_index: 0,
                    intent_id: [1; 32],
                    principal_id: 1,
                    src_network: "a".into(),
                    dst_network: "b->c".into(),
                    src_asset: [1; 32],
                    dst_asset: [2; 32],
                    sell_cleared: 1_000,
                    buy_received: 9_999, // mismatch with next.sell_cleared!
                },
                ClearedCycleLeg {
                    edge_index: 1,
                    intent_id: [2; 32],
                    principal_id: 2,
                    src_network: "b->c".into(),
                    dst_network: "a".into(),
                    src_asset: [2; 32],
                    dst_asset: [1; 32],
                    sell_cleared: 500,
                    buy_received: 1_000,
                },
            ],
            net_native_supply_deltas: BTreeMap::new(),
        };
        let sk0 = PqSecretKey::keygen_with_rng(params, &mut rng).unwrap().1;
        let sk1 = PqSecretKey::keygen_with_rng(params, &mut rng).unwrap().1;
        assert!(settle_conservation_cycle_with_ptlc_ring(
            &crs,
            &forged_cycle,
            &[&sk0, &sk1],
            20_000,
            100,
            50,
            &mut rng,
        )
        .is_err());
        let _ = execute_ptlc_path_backward(&crs, &mut sess_ok).unwrap();
    }
}
