// SPDX-License-Identifier: AGPL-3.0-or-later
//! Zero-ceremony multi-venue `FlowEpochKey` derivation via cyclotomic Galois automorphisms and
//! zero-downtime asynchronous pre-`ROLL` roster handover over `R_q = Z_q[X]/(X^256 + 1)`
//! (`Q0 = 2^61 - 2^54 + 1`, `Q1 = 2^61 - 139263`), matching Lean `PanZk.Pool.FlowSilentHandover`.
//!
//! ### Overview
//! 1. **Cyclotomic Galois Multi-Venue Key Expansion**:
//!    - For any odd exponent `k ∈ (Z/512Z)^×` — in particular `k_v = 5^v mod 512` (128 pairwise
//!      distinct automorphisms derived deterministically from `venue_id` or venue index) —
//!      `σ_k(f)(X) = f(X^k) mod (X^256 + 1)` is a signed monomial permutation of the 256
//!      coefficients and a ring automorphism of `R_{Q0} × R_{Q1}` preserving both `l_inf`
//!      shortness bounds and `l_2` norms (`PanZk.Pool.FlowSilentHandover.automorphism_ring_hom`,
//!      `automorphism_preserves_norm_bound`).
//!    - In the 256-point radix-2 negacyclic NTT domain (`flow_curve::crt_ntt256`), `σ_k` acts as
//!      a pure slot permutation `π_k(j) = bitrev8((((2 * bitrev8(j) + 1) * k) % 512) / 2)`
//!      (`crtNtt256_galoisAuto`), deriving `(A_v, b_v, s_{i,v})` locally with `0` extra dealing
//!      rounds and `0` L1 bytes.
//! 2. **Asynchronous Pre-`ROLL` Delta Handover & Proactive Zero-Sum Share Refresh**:
//!    - Across dynamic roster turnover `R_e -> R_{e+1}` (`R_e = C ⊔ X`, `R_{e+1} = C ⊔ E`),
//!      continuing seats `C` keep their V3S-verified `(s_c, b_c)` with zero re-dealing, exiting
//!      seats `X` subtract out publicly, and entering seats `E` asynchronously post
//!      [`SeatDeltaAnnouncement`]s before `ROLL`:
//!      `b_{e+1} = b_e + sum_{j in E} b_j - sum_{k in X} b_k`.
//!    - Any online `t_e`-quorum of `R_e` reshares ALL continuing seats' backup shares (including
//!      up to `f_e` offline continuing seats!) directly to degree `d_{e+1} = t_{e+1} - 1` on
//!      `R_{e+1}` plus proactive zero-sum refresh polynomials `Z_m(0) = 0`, enabling immediate
//!      batch-0 clearing across all concurrent venues with zero downtime.
//!
//! Designed with zero filesystem/OS dependencies so `prover-wasm` / `wallet-wasm` can mount it
//! directly on `wasm32-unknown-unknown`.

#![forbid(unsafe_code)]

/// Operator protocol. The all-seat types below are local reference and migration helpers.
#[cfg(feature = "full")]
pub mod ceremony;

use std::collections::BTreeSet;
use std::sync::Arc;

use dreggference_wire::pool5::DrgPool5Note;
use dsig_field::keccak::TurboShake256;
use zeroize::Zeroize;

use super::flow_curve::{
    CrtPoly, FLOW_DEGREE, FLOW_EFF_U_ERR_BOUND, FLOW_EFF_W_ERR_BOUND,
    FLOW_MODULUS_Q, FLOW_NU_U, FLOW_NU_W, FLOW_RANK, FLOW_SHORT_BOUND, FlowEpochKey, FlowError,
    FlowHintSlabShare, FlowOrderCiphertext, FlowOrderSpec, FlowOrderWitness, FlowSeatSecret,
    FlowStepSchedule, FlowV3sShortnessCert, PrssTerm, Q0, Q1, add_mod, binom_bounded, bitrev8,
    compress_crt_coeff, crt_intt256, crt_ntt256, crt_ntt_pointwise_mul_acc, crt_poly_add,
    crt_poly_sub, crt_reconstruct_centered, derive_seat_pubkey_and_sign, enumerate_combinations,
    eval_shamir_crt, expand_flow_matrix_ntt, flow_escrow_app_tag, i128_to_crt, inv_mod_prime,
    lagrange_at_point_crt, lagrange_at_zero_crt, mul_mod, neg_mod, pack_u_compressed,
    pack_w_compressed, sample_hint_flood_poly, sample_short_poly, shake256_xof, signed_poly_to_crt,
    sub_mod, zero_crt_vec, zero_i64_vec, zero_u128_vec,
};
use super::flow_keeper::{FlowPayee, flow_terms};
use super::flow_share_proof::MOST_SLOTS;

// ============================================================================
// 1. Cyclotomic Galois Automorphisms Over `R_{Q0} x R_{Q1}` (Coeff & NTT Form)
// ============================================================================

/// Modular inverse `k^{-1} mod 512` (`k^{127} mod 512` since `exp((Z/512Z)^×) = 128`) for odd `k`.
#[inline]
pub const fn galois_inv_512(k: u16) -> u16 {
    let mut base = (k as u32) & 511;
    let mut exp = 127u32;
    let mut acc = 1u32;
    while exp != 0 {
        if (exp & 1) == 1 {
            acc = (acc * base) & 511;
        }
        base = (base * base) & 511;
        exp >>= 1;
    }
    acc as u16
}

/// Deterministic order-128 cyclotomic venue exponent `5^(venue_index % 128) mod 512` (always odd).
///
/// Lean `PanZk.Pool.FlowSilentHandover.venueGaloisExp_inj_128` proves all 128 values for
/// `venue_index in 0..128` are pairwise distinct odd elements of `(Z/512Z)^×`.
#[inline]
pub const fn galois_exp_pow5(venue_index: u8) -> u16 {
    let mut base = 5u32;
    let mut exp = (venue_index & 0x7f) as u32;
    let mut acc = 1u32;
    while exp != 0 {
        if (exp & 1) == 1 {
            acc = (acc * base) & 511;
        }
        base = (base * base) & 511;
        exp >>= 1;
    }
    acc as u16
}

/// Deterministically derive the odd cyclotomic exponent `k_v = 5^v mod 512` for `venue_id`.
pub fn venue_galois_exp(venue_id: &[u8; 32]) -> u16 {
    let mut ts = TurboShake256::new(0x1F);
    ts.absorb(b"ssq/flow-curve/venue-galois-exp/v1");
    ts.absorb(venue_id);
    let mut raw = [0u8; 8];
    ts.squeeze(&mut raw);
    let v = (u64::from_le_bytes(raw) & 0x7f) as u8;
    galois_exp_pow5(v)
}

/// Pure NTT slot permutation `π_k(j) = bitrev8((((2 * bitrev8(j) + 1) * k) % 512) / 2)`.
///
/// Matches Lean `PanZk.Pool.FlowSilentHandover.galoisNttPerm`.
#[inline]
pub const fn galois_ntt_slot(j: usize, k: u16) -> usize {
    let e = (((2 * (bitrev8(j as u8) as u32) + 1) * (k as u32)) & 511) >> 1;
    bitrev8(e as u8) as usize
}

/// Apply the cyclotomic Galois automorphism `σ_k(f)(X) = f(X^k) mod (X^256 + 1)` directly to a
/// coefficient-domain CRT polynomial over `R_{Q0} × R_{Q1}` (`Q0 = Riesel61`, `Q1 = 2^61 - 139263`).
///
/// Rejects even exponents `k` (`k % 2 == 0`), which are not automorphisms of `R_q`.
pub fn galois_automorphism_rq(poly: &CrtPoly, k: u16) -> Result<CrtPoly, FlowError> {
    if (k & 1) == 0 {
        return Err(FlowError::InvalidParameters);
    }
    let k_inv = galois_inv_512(k) as usize;
    let mut out = [[0u64; 2]; FLOW_DEGREE];
    for (i, dst) in out.iter_mut().enumerate() {
        let prod = (i * k_inv) & 511;
        let src = prod & 255;
        let c0 = poly[src][0] % Q0;
        let c1 = poly[src][1] % Q1;
        if prod < 256 {
            *dst = [c0, c1];
        } else {
            *dst = [neg_mod(c0, Q0), neg_mod(c1, Q1)];
        }
    }
    Ok(out)
}

/// Apply `σ_k` to a signed integer polynomial in `Z[X]/(X^256 + 1)`.
///
/// Preserves exact `l_inf` shortness bounds and exact `l_2^2` Euclidean norms
/// (`PanZk.Pool.FlowSilentHandover.automorphism_preserves_norm_bound`).
pub fn galois_automorphism_int(
    poly: &[i64; FLOW_DEGREE],
    k: u16,
) -> Result<[i64; FLOW_DEGREE], FlowError> {
    if (k & 1) == 0 {
        return Err(FlowError::InvalidParameters);
    }
    let k_inv = galois_inv_512(k) as usize;
    let mut out = [0i64; FLOW_DEGREE];
    for (i, dst) in out.iter_mut().enumerate() {
        let prod = (i * k_inv) & 511;
        let src = prod & 255;
        *dst = if prod < 256 { poly[src] } else { -poly[src] };
    }
    Ok(out)
}

/// Apply `σ_k` in the 256-point radix-2 negacyclic NTT domain (`pure slot permutation π_k`).
///
/// Satisfies `crt_ntt256(&galois_automorphism_rq(p, k)?) == galois_automorphism_ntt(&crt_ntt256(p), k)?`
/// (`PanZk.Pool.FlowSilentHandover.crtNtt256_galoisAuto`).
pub fn galois_automorphism_ntt(poly_hat: &CrtPoly, k: u16) -> Result<CrtPoly, FlowError> {
    if (k & 1) == 0 {
        return Err(FlowError::InvalidParameters);
    }
    let mut out = [[0u64; 2]; FLOW_DEGREE];
    for (j, dst) in out.iter_mut().enumerate() {
        *dst = poly_hat[galois_ntt_slot(j, k)];
    }
    Ok(out)
}

fn galois_automorphism_vec_ntt(
    v: &[CrtPoly; FLOW_RANK],
    k: u16,
) -> Result<Box<[CrtPoly; FLOW_RANK]>, FlowError> {
    if (k & 1) == 0 {
        return Err(FlowError::InvalidParameters);
    }
    let mut out = zero_crt_vec();
    for r in 0..FLOW_RANK {
        out[r] = galois_automorphism_ntt(&v[r], k)?;
    }
    Ok(out)
}

/// Build the 256-byte NTT slot permutation table `perm[j] = galois_ntt_slot(j, k)` on the stack.
#[inline]
fn galois_ntt_perm_table(k: u16) -> Result<[u8; FLOW_DEGREE], FlowError> {
    if (k & 1) == 0 {
        return Err(FlowError::InvalidParameters);
    }
    let mut perm = [0u8; FLOW_DEGREE];
    for (j, slot) in perm.iter_mut().enumerate() {
        *slot = galois_ntt_slot(j, k) as u8;
    }
    Ok(perm)
}

/// Accumulate `acc += σ_k(base_a_hat) ⊙ rhs_hat` directly from the shared `Arc` base matrix
/// using a 256-byte stack permutation table (`0 B` heap allocation per venue order).
#[inline]
fn crt_ntt_pointwise_mul_acc_permuted(
    acc: &mut CrtPoly,
    base_a_hat: &CrtPoly,
    perm: &[u8; FLOW_DEGREE],
    rhs_hat: &CrtPoly,
) {
    for i in 0..FLOW_DEGREE {
        let a = base_a_hat[usize::from(perm[i])];
        let b = rhs_hat[i];
        acc[i][0] = add_mod(acc[i][0], mul_mod(a[0], b[0], Q0), Q0);
        acc[i][1] = add_mod(acc[i][1], mul_mod(a[1], b[1], Q1), Q1);
    }
}

/// Expand the venue-derived rank-25 public matrix `\hat{A}_v = σ_{k_v}(\hat{A})` in NTT form.
///
/// Heap-allocated so callers on `wasm32-unknown-unknown` (`1 MiB` stack limit) never place the
/// `2.5 MiB` matrix on the stack.
pub fn expand_venue_matrix_ntt(
    matrix_seed: &[u8; 32],
    galois_exp: u16,
) -> Result<Vec<Box<[CrtPoly; FLOW_RANK]>>, FlowError> {
    let perm = galois_ntt_perm_table(galois_exp)?;
    let base = expand_flow_matrix_ntt(matrix_seed);
    let mut out: Vec<Box<[CrtPoly; FLOW_RANK]>> = (0..FLOW_RANK).map(|_| zero_crt_vec()).collect();
    for r in 0..FLOW_RANK {
        for c in 0..FLOW_RANK {
            let src = &base[r][c];
            let dst = &mut out[r][c];
            for j in 0..FLOW_DEGREE {
                dst[j] = src[usize::from(perm[j])];
            }
        }
    }
    Ok(out)
}

// ============================================================================
// 2. Zero-Ceremony Multi-Venue `FlowEpochKey` & `FlowSeatSecret` Derivation
// ============================================================================

/// Venue-specialized public key `(A_v, b_v) = (σ_{k_v}(A), σ_{k_v}(b))` derived locally from a
/// single standing [`FlowEpochKey`] with `0` extra dealing rounds and `0` L1 bytes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VenueFlowKey {
    pub venue_id: [u8; 32],
    pub galois_exp: u16,
    /// Epoch key whose `b_agg` equals `σ_{k_v}(base.b_agg)` in NTT form.
    pub epoch_key: FlowEpochKey,
}

fn schedule_escrow_terms(
    schedule: &FlowStepSchedule,
    payee: Option<&FlowPayee>,
) -> Result<[u8; 32], FlowError> {
    let Some(to) = payee else {
        return Ok(schedule.digest());
    };
    let spec = schedule
        .as_limit_order()
        .ok_or(FlowError::EscrowCommitmentMismatch)?;
    Ok(flow_terms(&spec, to))
}

impl VenueFlowKey {
    /// Venue-specialized NTT public matrix `\hat{A}_v = σ_{k_v}(\hat{A})`.
    pub fn matrix_ntt(&self) -> Result<Vec<Box<[CrtPoly; FLOW_RANK]>>, FlowError> {
        expand_venue_matrix_ntt(&self.epoch_key.matrix_seed, self.galois_exp)
    }

    /// Encrypt a single-limit [`FlowOrderSpec`] under this venue's derived key `(A_v, b_v)`.
    pub fn encrypt_limit_order(
        &self,
        spec: FlowOrderSpec,
        collateral_per_lot: u64,
        escrow_note: DrgPool5Note,
        payee: FlowPayee,
        enc_seed: &[u8; 32],
    ) -> Result<(FlowOrderCiphertext, FlowOrderWitness), FlowError> {
        let schedule = FlowStepSchedule::from_limit_order(spec)?;
        self.encrypt_order(schedule, collateral_per_lot, escrow_note, Some(payee), enc_seed)
    }

    /// Encrypt a multi-tick [`FlowStepSchedule`] under `(A_v, b_v)` and build its 26-NTT witness.
    pub fn encrypt_order(
        &self,
        schedule: FlowStepSchedule,
        collateral_per_lot: u64,
        escrow_note: DrgPool5Note,
        payee: Option<FlowPayee>,
        enc_seed: &[u8; 32],
    ) -> Result<(FlowOrderCiphertext, FlowOrderWitness), FlowError> {
        let buy_max = schedule
            .max_buy_lots()
            .ok_or(FlowError::AggregateVolumeOverflow)?;
        let sell_max = schedule
            .max_sell_lots()
            .ok_or(FlowError::AggregateVolumeOverflow)?;
        if buy_max == 0 && sell_max == 0 {
            return Err(FlowError::ZeroQuantity);
        }
        let max_lots = buy_max.max(sell_max);
        let required_collateral = max_lots
            .checked_mul(collateral_per_lot)
            .ok_or(FlowError::AggregateVolumeOverflow)?;
        if escrow_note.amount < required_collateral {
            return Err(FlowError::InsufficientEscrowCollateral {
                have: escrow_note.amount,
                need: required_collateral,
            });
        }
        let expected_tag = flow_escrow_app_tag(
            &self.venue_id,
            &schedule_escrow_terms(&schedule, payee.as_ref())?,
            collateral_per_lot,
        );
        if escrow_note.app_tag != expected_tag {
            return Err(FlowError::EscrowCommitmentMismatch);
        }
        let escrow_note_cm = escrow_note.commitment();

        let perm = galois_ntt_perm_table(self.galois_exp)?;
        let a_base = expand_flow_matrix_ntt(&self.epoch_key.matrix_seed);
        let mut r_o = zero_i64_vec();
        let mut e_1 = zero_i64_vec();
        let mut r_hat = zero_crt_vec();
        for i in 0..FLOW_RANK {
            r_o[i] = sample_short_poly(b"ssq/flow-curve/r_o/v1", enc_seed, i as u16);
            e_1[i] = sample_short_poly(b"ssq/flow-curve/e_1/v1", enc_seed, (FLOW_RANK + i) as u16);
            r_hat[i] = crt_ntt256(&signed_poly_to_crt(&r_o[i]));
        }
        let e_2 = sample_short_poly(b"ssq/flow-curve/e_2/v1", enc_seed, (2 * FLOW_RANK) as u16);

        let mut u_comp = zero_u128_vec();
        for i in 0..FLOW_RANK {
            let mut row_hat = [[0u64; 2]; FLOW_DEGREE];
            for j in 0..FLOW_RANK {
                crt_ntt_pointwise_mul_acc_permuted(&mut row_hat, &a_base[i][j], &perm, &r_hat[j]);
            }
            let u_full = crt_poly_add(&crt_intt256(&row_hat), &signed_poly_to_crt(&e_1[i]));
            for c in 0..FLOW_DEGREE {
                u_comp[i][c] = compress_crt_coeff(u_full[c], FLOW_NU_U);
            }
        }

        let mut b_dot_r_hat = [[0u64; 2]; FLOW_DEGREE];
        for j in 0..FLOW_RANK {
            crt_ntt_pointwise_mul_acc(&mut b_dot_r_hat, &self.epoch_key.b_agg[j], &r_hat[j]);
        }
        let w_base = crt_poly_add(&crt_intt256(&b_dot_r_hat), &signed_poly_to_crt(&e_2));
        let w_full = crt_poly_add(&w_base, &schedule.scaled_crt_poly());
        let mut w_comp = [0u128; FLOW_DEGREE];
        for c in 0..FLOW_DEGREE {
            w_comp[c] = compress_crt_coeff(w_full[c], FLOW_NU_W);
        }

        let ct = FlowOrderCiphertext {
            escrow_note_cm,
            venue_id: self.venue_id,
            u_compressed: pack_u_compressed(&u_comp),
            w_compressed: pack_w_compressed(&w_comp),
        };
        let witness = FlowOrderWitness {
            r_o,
            e_1,
            e_2,
            schedule,
            collateral_per_lot,
            escrow_note,
            payee,
        };
        Ok((ct, witness))
    }

    /// Verify the 26-NTT `Pool5Spend` relation under this venue's derived `(A_v, b_v)`.
    pub fn verify_order_ntt_relation(
        &self,
        ct: &FlowOrderCiphertext,
        witness: &FlowOrderWitness,
    ) -> Result<(), FlowError> {
        if ct.venue_id != self.venue_id {
            return Err(FlowError::VenueMismatch);
        }
        if witness.escrow_note.commitment() != ct.escrow_note_cm {
            return Err(FlowError::EscrowCommitmentMismatch);
        }
        let buy_max = witness
            .schedule
            .max_buy_lots()
            .ok_or(FlowError::AggregateVolumeOverflow)?;
        let sell_max = witness
            .schedule
            .max_sell_lots()
            .ok_or(FlowError::AggregateVolumeOverflow)?;
        if buy_max == 0 && sell_max == 0 {
            return Err(FlowError::ZeroQuantity);
        }
        let expected_tag = flow_escrow_app_tag(
            &ct.venue_id,
            &schedule_escrow_terms(&witness.schedule, witness.payee.as_ref())?,
            witness.collateral_per_lot,
        );
        if witness.escrow_note.app_tag != expected_tag {
            return Err(FlowError::EscrowCommitmentMismatch);
        }
        let need = buy_max
            .max(sell_max)
            .checked_mul(witness.collateral_per_lot)
            .ok_or(FlowError::AggregateVolumeOverflow)?;
        if witness.escrow_note.amount < need {
            return Err(FlowError::InsufficientEscrowCollateral {
                have: witness.escrow_note.amount,
                need,
            });
        }
        for row in witness.r_o.iter() {
            if row.iter().any(|&v| v.unsigned_abs() > FLOW_SHORT_BOUND as u64) {
                return Err(FlowError::WitnessNormExceeded);
            }
        }

        let perm = galois_ntt_perm_table(self.galois_exp)?;
        let a_base = expand_flow_matrix_ntt(&self.epoch_key.matrix_seed);
        let mut r_hat = zero_crt_vec();
        for j in 0..FLOW_RANK {
            r_hat[j] = crt_ntt256(&signed_poly_to_crt(&witness.r_o[j]));
        }

        let u_decomp = ct.decompress_u()?;
        let w_decomp = ct.decompress_w()?;

        for i in 0..FLOW_RANK {
            let mut prod_u_hat = [[0u64; 2]; FLOW_DEGREE];
            for j in 0..FLOW_RANK {
                crt_ntt_pointwise_mul_acc_permuted(
                    &mut prod_u_hat,
                    &a_base[i][j],
                    &perm,
                    &r_hat[j],
                );
            }
            let a_mul_r = crt_intt256(&prod_u_hat);
            let tilde_e1 = crt_poly_sub(&u_decomp[i], &a_mul_r);
            for coeff in tilde_e1 {
                if crt_reconstruct_centered(coeff).abs() > FLOW_EFF_U_ERR_BOUND {
                    return Err(FlowError::NttRelationFailed);
                }
            }
        }

        let mut prod_w_hat = [[0u64; 2]; FLOW_DEGREE];
        for j in 0..FLOW_RANK {
            crt_ntt_pointwise_mul_acc(&mut prod_w_hat, &self.epoch_key.b_agg[j], &r_hat[j]);
        }
        let b_dot_r = crt_intt256(&prod_w_hat);
        let w_minus_br = crt_poly_sub(&w_decomp, &b_dot_r);
        let tilde_e2 = crt_poly_sub(&w_minus_br, &witness.schedule.scaled_crt_poly());
        for coeff in tilde_e2 {
            if crt_reconstruct_centered(coeff).abs() > FLOW_EFF_W_ERR_BOUND {
                return Err(FlowError::NttRelationFailed);
            }
        }
        Ok(())
    }
}

impl FlowEpochKey {
    /// Locally derive a venue-specific [`VenueFlowKey`] `(σ_{k_v}(A), σ_{k_v}(b))` from this
    /// standing epoch key using `k_v = venue_galois_exp(venue_id)` (`0` extra dealing rounds).
    pub fn derive_venue_key(&self, venue_id: &[u8; 32]) -> VenueFlowKey {
        let exp = venue_galois_exp(venue_id);
        self.derive_venue_key_with_exp(*venue_id, exp)
            .expect("venue_galois_exp is always odd")
    }

    /// Locally derive a [`VenueFlowKey`] at an explicit odd cyclotomic exponent `galois_exp`
    /// (e.g. `galois_exp_pow5(venue_index)` for guaranteed pairwise-distinct keys across up to
    /// 128 registered venues).
    pub fn derive_venue_key_with_exp(
        &self,
        venue_id: [u8; 32],
        galois_exp: u16,
    ) -> Result<VenueFlowKey, FlowError> {
        let mut derived = self.clone();
        derived.b_agg = galois_automorphism_vec_ntt(&self.b_agg, galois_exp)?;
        Ok(VenueFlowKey {
            venue_id,
            galois_exp,
            epoch_key: derived,
        })
    }
}

impl FlowSeatSecret {
    /// Locally derive this seat's venue-specific secret share `σ_{k_v}(s_i)` for `venue_id`
    /// (`0` interactive rounds, preserves Shamir degree `2f`, backup shares, and signing key).
    pub fn derive_venue_secret(&self, venue_id: &[u8; 32]) -> FlowSeatSecret {
        let exp = venue_galois_exp(venue_id);
        self.derive_venue_secret_with_exp(exp)
            .expect("venue_galois_exp is always odd")
    }

    /// Locally derive this seat's secret share at an explicit odd cyclotomic exponent `galois_exp`.
    pub fn derive_venue_secret_with_exp(&self, galois_exp: u16) -> Result<FlowSeatSecret, FlowError> {
        let s_shamir_ntt = galois_automorphism_vec_ntt(&self.s_shamir_ntt, galois_exp)?;
        let s_additive_ntt = galois_automorphism_vec_ntt(&self.s_additive_ntt, galois_exp)?;
        let mut backup_from_dealer_ntt = Vec::with_capacity(self.backup_from_dealer_ntt.len());
        for dealer_share in &self.backup_from_dealer_ntt {
            backup_from_dealer_ntt.push(*galois_automorphism_vec_ntt(dealer_share, galois_exp)?);
        }
        Ok(FlowSeatSecret {
            releases: Arc::clone(&self.releases),
            seat: self.seat,
            num_seats: self.num_seats,
            threshold: self.threshold,
            s_shamir_ntt,
            s_additive_ntt,
            backup_from_dealer_ntt,
            local_flood_seed: self.local_flood_seed,
            prss_terms: self.prss_terms.clone(),
            hint_slab: self.hint_slab.clone(),
            signing_secret: self.signing_secret,
            escrow: self.escrow.clone(),
        })
    }
}

/// Free-function alias for [`FlowEpochKey::derive_venue_key`].
pub fn derive_venue_flow_key(base_key: &FlowEpochKey, venue_id: &[u8; 32]) -> VenueFlowKey {
    base_key.derive_venue_key(venue_id)
}

/// Free-function alias for [`FlowSeatSecret::derive_venue_secret`].
pub fn derive_venue_seat_share(base_share: &FlowSeatSecret, venue_id: &[u8; 32]) -> FlowSeatSecret {
    base_share.derive_venue_secret(venue_id)
}

// ============================================================================
// 3. Asynchronous Pre-`ROLL` Delta Handover & Proactive Zero-Sum Share Refresh
// ============================================================================

/// Overdetermined `26 x 25` VSS commitment height (`FLOW_RANK + 1`) preventing `(\hat{A}^T)^{-1}`
/// forgery of `backup_evals_ntt` against `b_dealer_ntt` under Rank-25 Module-SIS.
pub const FLOW_VSS_ROWS: usize = FLOW_RANK + 1;
const HANDOVER_POK_WEIGHT: usize = 32;
const HANDOVER_S_BETA: i64 = (HANDOVER_POK_WEIGHT as i64) * FLOW_SHORT_BOUND;
const HANDOVER_S_MASK_BOUND: i64 = 1 << 21;
const HANDOVER_VSS_NOISE_BOUND: i64 = 1 << 20;
const HANDOVER_VSS_BETA: i64 = (HANDOVER_POK_WEIGHT as i64) * HANDOVER_VSS_NOISE_BOUND;
const HANDOVER_VSS_MASK_BOUND: i64 = 1 << 37;

/// Lyubashevsky Fiat–Shamir with Aborts zero-knowledge proof of knowledge of short
/// `(s_j, e_j^+)` (`||z_s||_\infty, ||z_e^+||_\infty <= M_0 - \beta_0`) opening
/// `B_{j, 0}^+ = [b_dealer_ntt; b_extra_row0_ntt] = \hat{A}_{vss} \hat{s}_j + \hat{e}_j^+`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EnteringShortnessPok {
    pub b_extra_row0_ntt: CrtPoly,
    pub challenge_seed: [u8; 32],
    pub z_s_coeffs: Box<[[i64; FLOW_DEGREE]; FLOW_RANK]>,
    pub z_e_plus_coeffs: Box<[[i64; FLOW_DEGREE]; FLOW_VSS_ROWS]>,
}

/// Overdetermined `26 x 25` Module-LWE / Module-SIS polynomial coefficient commitment
/// `B_{j, d}^+ = \hat{A}_{vss} C_{j, d} + \hat{E}_{j, d}^+` (`1 <= d < t_{e+1}`) paired with a
/// mixed Fiat–Shamir with Aborts proof that `E_{j, d}^+` is short while `C_{j, d} \in \hat{R}_Q^{25}`
/// remains uniform mod `Q`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VssCoeffCommitPok {
    pub b_plus_ntt: Box<[CrtPoly; FLOW_VSS_ROWS]>,
    pub challenge_seed: [u8; 32],
    pub z_c_ntt: Box<[CrtPoly; FLOW_RANK]>,
    pub z_e_plus_coeffs: Box<[[i64; FLOW_DEGREE]; FLOW_VSS_ROWS]>,
}

/// Local dealer record. Never broadcast this structure. It contains *all* evaluations.
/// The native ceremony sends only proofs publicly and one sealed opening to each seat.
///
/// Carries its V3S-certified public linear contribution `b_j = A^T s_j + e_j`, a real
/// Fiat–Shamir with Aborts shortness proof [`EnteringShortnessPok`] defeating rogue cancellation
/// keys, verifiable `26 x 25` LWE polynomial coefficient commitments [`VssCoeffCommitPok`]
/// (`1 <= d < t_{e+1}`), and degree-`d_{e+1}` Shamir backup shares `P_j^{(e+1)}(\alpha'_{i'})`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SeatDeltaAnnouncement {
    pub new_seat: u16,
    pub seat_weight: u64,
    pub seat_pubkey: [u8; 32],
    pub v3s_cert: FlowV3sShortnessCert,
    pub degree0_pok: EnteringShortnessPok,
    pub vss_higher_commits: Vec<VssCoeffCommitPok>,
    /// Degree-`d_{e+1}` Shamir evaluations `P_j(\alpha'_{i'})` in NTT form (`len == new_num_seats`).
    pub backup_evals_ntt: Vec<[CrtPoly; FLOW_RANK]>,
}

/// Local secret material held by an entering validator alongside its public [`SeatDeltaAnnouncement`].
#[derive(Clone)]
pub struct EnteringSeatDeal {
    pub announcement: SeatDeltaAnnouncement,
    /// Per-recipient VSS noise evaluations `\hat{E}_j^+(\alpha'_{i'})` (`len == new_num_seats`),
    /// delivered privately per recipient so `< t` parties never reconstruct `e_j = E_j(0)`.
    pub(crate) backup_noise_evals_ntt: Vec<Box<[CrtPoly; FLOW_VSS_ROWS]>>,
    pub(crate) s_additive_ntt: [CrtPoly; FLOW_RANK],
    pub(crate) local_flood_seed: [u8; 32],
    pub(crate) signing_secret: [u8; 32],
}

impl Drop for EnteringSeatDeal {
    fn drop(&mut self) {
        for evaluation in &mut self.announcement.backup_evals_ntt {
            evaluation.as_flattened_mut().as_flattened_mut().zeroize();
        }
        for noise_vec in &mut self.backup_noise_evals_ntt {
            for poly in noise_vec.iter_mut() {
                for c in poly {
                    c.zeroize();
                }
            }
        }
        for poly in &mut self.s_additive_ntt {
            for c in poly {
                c.zeroize();
            }
        }
        self.local_flood_seed.zeroize();
        self.signing_secret.zeroize();
    }
}

/// Resharing + proactive zero-sum refresh packet emitted pre-`ROLL` by one online seat `m` of
/// the old epoch `R_e` (`m in Q`, `|Q| = t_e`).
///
/// Reshares EVERY continuing seat `c in C` (including up to `f_e` offline continuing seats!) from
/// epoch `e` (degree `d_e`) to epoch `e + 1` (degree `d_{e+1}`) without reconstructing `s_c`,
/// and adds a zero-constant degree-`d_{e+1}` refresh polynomial `Z_m(0) = 0`.
#[derive(Clone)]
pub struct ContinuingSeatResharePacket {
    pub from_old_seat: u16,
    /// Reshared evaluations `[c_idx][new_seat] = H_{c, m}(\alpha'_{new_seat})` with
    /// `H_{c, m}(0) = \lambda_{Q, m}(0) * P_c^{(e)}(\alpha_m)`.
    pub reshare_evals_ntt: Vec<Vec<[CrtPoly; FLOW_RANK]>>,
    /// Proactive degree-`d_{e+1}` zero-constant refresh evaluations `[new_seat] = Z_m(\alpha'_{new_seat})`.
    pub zero_sum_refresh_evals_ntt: Vec<[CrtPoly; FLOW_RANK]>,
    /// Per-subset PRSS entropy contribution when `\binom{N_{e+1}}{t_{e+1} - 1} <= 252`.
    pub prss_contributions: Vec<[u8; 32]>,
    /// Per-new-seat degree-`(t_{e+1} - 1)` Shamir slot-pad evaluations `[new_seat][slot]` when
    /// `N_{e+1} > 10` (`\binom{N_{e+1}}{t_{e+1} - 1} > 252`) and a finite slot window is supplied,
    /// eliminating exponential CNF PRSS subsets (`DsigReal.RoundKeySharing` interpolation).
    pub slot_pad_evals: Vec<Vec<CrtPoly>>,
}

/// Standalone degree-`d` zero-sum refresh evaluations (`Z(0) = 0`) for in-epoch proactive refresh.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZeroSumRefreshPacket {
    pub dealer_tag: u16,
    pub evals_ntt: Vec<[CrtPoly; FLOW_RANK]>,
}

/// Result of applying an epoch handover `R_e -> R_{e+1}` at `ROLL`.
pub struct HandoverOutcome {
    pub new_epoch_key: FlowEpochKey,
    /// Public per-seat `b_dealer_ntt` for epoch `e + 1` (needed when any of these seats later exit).
    pub new_dealer_b: Vec<[CrtPoly; FLOW_RANK]>,
    /// Updated [`FlowSeatSecret`] for each online seat in `R_{e+1}` (`None` for continuing seats
    /// that remained offline across `ROLL`).
    pub new_seat_secrets: Vec<Option<FlowSeatSecret>>,
}

struct XofModSampler {
    ts: TurboShake256,
    buf: [u8; 136],
    pos: usize,
}

impl XofModSampler {
    fn new(domain: &[u8], parts: &[&[u8]]) -> Self {
        let mut ts = TurboShake256::new(0x1F);
        ts.absorb(domain);
        for p in parts {
            ts.absorb(p);
        }
        Self {
            ts,
            buf: [0u8; 136],
            pos: 136,
        }
    }

    fn next_mod(&mut self, q: u64) -> u64 {
        let mask61 = (1u64 << 61) - 1;
        loop {
            if self.pos + 8 > self.buf.len() {
                self.ts.squeeze(&mut self.buf);
                self.pos = 0;
            }
            let v = u64::from_le_bytes(self.buf[self.pos..self.pos + 8].try_into().unwrap()) & mask61;
            self.pos += 8;
            if v < q {
                return v;
            }
        }
    }
}

/// Lagrange basis coefficients `L_m(alpha)` at `alpha = target_seat + 1` for the `threshold`
/// interpolation nodes `x_0 = 0, x_1 = 1, ..., x_{threshold - 1} = threshold - 1` (`DsigReal.RoundKeySharing`).
pub(super) fn lagrange_zero_and_base_crt(threshold: usize, target_seat: usize) -> Vec<[u64; 2]> {
    let a = (target_seat as u64) + 1;
    (0..threshold)
        .map(|m| {
            let xm = m as u64;
            let (mut num0, mut den0) = (1u64, 1u64);
            let (mut num1, mut den1) = (1u64, 1u64);
            for r in 0..threshold {
                if r == m {
                    continue;
                }
                let xr = r as u64;
                num0 = mul_mod(num0, sub_mod(a, xr, Q0), Q0);
                den0 = mul_mod(den0, sub_mod(xm, xr, Q0), Q0);
                num1 = mul_mod(num1, sub_mod(a, xr, Q1), Q1);
                den1 = mul_mod(den1, sub_mod(xm, xr, Q1), Q1);
            }
            [
                mul_mod(num0, inv_mod_prime(den0, Q0), Q0),
                mul_mod(num1, inv_mod_prime(den1, Q1), Q1),
            ]
        })
        .collect()
}

/// Expand one base seat's uniform CRT slot pad for `log_seq` from its 32-byte pairwise dealer seed.
pub(super) fn expand_base_slot_pad(seed: &[u8; 32], log_seq: u64) -> CrtPoly {
    let mut sampler = XofModSampler::new(
        b"ssq/flow-handover/shamir-pad-base/v1",
        &[seed, &log_seq.to_le_bytes()],
    );
    let mut out = [[0u64; 2]; FLOW_DEGREE];
    for c in &mut out {
        *c = [sampler.next_mod(Q0), sampler.next_mod(Q1)];
    }
    out
}

/// Deal `slots` independent degree-`(threshold - 1)` Shamir Hint-MLWE slot-pad polynomials with
/// short constant term `P_k(0) = e_flood(first_log_seq + k)` in `(-2^64, 2^64)^{256}`:
/// - Base seats `0..threshold - 1` each receive only ONE 32-byte seed (`0 B/slot` on the wire).
/// - Non-base seats `(threshold - 1)..num_seats` receive exact Lagrange evaluations `[j_off][slot]`.
pub(super) fn deal_dealer_slot_pads(
    dealer_pad_seed: &[u8; 32],
    first_log_seq: u64,
    slots: u32,
    num_seats: usize,
    threshold: usize,
) -> (Vec<[u8; 32]>, Vec<Vec<CrtPoly>>) {
    deal_dealer_slot_pads_ext(dealer_pad_seed, first_log_seq, slots, 0, num_seats, threshold)
}

/// Same as [`deal_dealer_slot_pads`], additionally appending `extra_check_slots` (`0` or `2`):
/// - extra slot `0` (index `slots`): short-bounded smudging mask (`|e_test| < 2^{88}`, `24` bits wider
///   than real slots) used to mask the boundedness check across ALL `slots` real slots;
/// - extra slot `1` (index `slots + 1`): full-field uniform CRT mask used to mask the Schwartz–Zippel
///   degree-`(threshold - 1)` RS consistency check across ALL `slots` real slots.
pub(super) fn deal_dealer_slot_pads_ext(
    dealer_pad_seed: &[u8; 32],
    first_log_seq: u64,
    slots: u32,
    extra_check_slots: usize,
    num_seats: usize,
    threshold: usize,
) -> (Vec<[u8; 32]>, Vec<Vec<CrtPoly>>) {
    let total_slots = (slots as usize) + extra_check_slots;
    let base_len = threshold - 1;
    let ext_len = num_seats - base_len;
    let base_seeds: Vec<[u8; 32]> = (0..base_len)
        .map(|b| {
            let mut s = [0u8; 32];
            shake256_xof(
                &[b"ssq/flow-handover/shamir-pad-seed/v1", dealer_pad_seed, &(b as u16).to_le_bytes()],
                &mut s,
            );
            s
        })
        .collect();
    let weights: Vec<Vec<[u64; 2]>> = (0..ext_len)
        .map(|j_off| lagrange_zero_and_base_crt(threshold, base_len + j_off))
        .collect();
    let mut ext_evals = vec![vec![[[0u64; 2]; FLOW_DEGREE]; total_slots]; ext_len];
    let mut base_polys = vec![[[0u64; 2]; FLOW_DEGREE]; base_len];
    for k in 0..total_slots {
        let log_seq = first_log_seq.wrapping_add(k as u64);
        let e0: CrtPoly = if k < slots as usize {
            let flood = sample_hint_flood_poly(dealer_pad_seed, &[0; 32], log_seq, &[0; 32], 0x5348_5044);
            core::array::from_fn(|c| i128_to_crt(flood[c]))
        } else if k == slots as usize {
            // Smudging verification mask in (-2^88, 2^88) (24 bits wider than 2^64 real slot flood).
            let flood = sample_hint_flood_poly(dealer_pad_seed, &[0; 32], log_seq, &[0; 32], 0x5348_564D);
            core::array::from_fn(|c| i128_to_crt(flood[c] << 24))
        } else {
            // Full-field uniform constant term for zero-leakage Schwartz-Zippel RS verification.
            let mut sampler = XofModSampler::new(
                b"ssq/flow-handover/shamir-pad-rs-mask/v1",
                &[dealer_pad_seed, &log_seq.to_le_bytes()],
            );
            core::array::from_fn(|_| [sampler.next_mod(Q0), sampler.next_mod(Q1)])
        };
        for (b, seed) in base_seeds.iter().enumerate() {
            base_polys[b] = expand_base_slot_pad(seed, log_seq);
        }
        for (j_off, w) in weights.iter().enumerate() {
            let out = &mut ext_evals[j_off][k];
            for c in 0..FLOW_DEGREE {
                // Chunk in groups of <= 32 products (< 2^127 < u128::MAX) to avoid u128 overflow at t <= 128.
                let mut acc0 = u128::from(w[0][0]) * u128::from(e0[c][0]);
                let mut acc1 = u128::from(w[0][1]) * u128::from(e0[c][1]);
                let mut count = 1usize;
                for (b, bp) in base_polys.iter().enumerate() {
                    acc0 += u128::from(w[b + 1][0]) * u128::from(bp[c][0]);
                    acc1 += u128::from(w[b + 1][1]) * u128::from(bp[c][1]);
                    count += 1;
                    if count == 32 {
                        acc0 %= u128::from(Q0);
                        acc1 %= u128::from(Q1);
                        count = 0;
                    }
                }
                out[c] = [(acc0 % u128::from(Q0)) as u64, (acc1 % u128::from(Q1)) as u64];
            }
        }
    }
    (base_seeds, ext_evals)
}

fn deal_degree_d_poly_evals(
    sampler: &mut XofModSampler,
    constant_term: &[CrtPoly; FLOW_RANK],
    degree: usize,
    num_targets: usize,
) -> Vec<[CrtPoly; FLOW_RANK]> {
    let mut evals = vec![[[[[0u64; 2]; FLOW_DEGREE]; FLOW_RANK]; 1][0]; num_targets];
    let mut coeffs = vec![[0u64; 2]; degree + 1];
    for r in 0..FLOW_RANK {
        for c in 0..FLOW_DEGREE {
            coeffs[0] = constant_term[r][c];
            for d_idx in 1..=degree {
                coeffs[d_idx] = [sampler.next_mod(Q0), sampler.next_mod(Q1)];
            }
            for (target, slot) in evals.iter_mut().enumerate() {
                slot[r][c] = eval_shamir_crt(&coeffs, (target as u64) + 1);
            }
        }
    }
    evals
}

fn expand_handover_vss_extra_row_ntt(matrix_seed: &[u8; 32]) -> Box<[CrtPoly; FLOW_RANK]> {
    let mut sampler = XofModSampler::new(b"ssq/flow-handover/vss-extra-row/v1", &[matrix_seed]);
    let mut row = zero_crt_vec();
    for poly in row.iter_mut() {
        for c in poly.iter_mut() {
            *c = [sampler.next_mod(Q0), sampler.next_mod(Q1)];
        }
    }
    row
}

fn apply_vss_matrix_ntt(
    a_hat: &[Box<[CrtPoly; FLOW_RANK]>],
    a_extra_hat: &[CrtPoly; FLOW_RANK],
    vec_ntt: &[CrtPoly; FLOW_RANK],
) -> Box<[CrtPoly; FLOW_VSS_ROWS]> {
    let mut out = Box::new([[[0u64; 2]; FLOW_DEGREE]; FLOW_VSS_ROWS]);
    for i in 0..FLOW_RANK {
        let mut acc = [[0u64; 2]; FLOW_DEGREE];
        for j in 0..FLOW_RANK {
            crt_ntt_pointwise_mul_acc(&mut acc, &a_hat[j][i], &vec_ntt[j]);
        }
        out[i] = acc;
    }
    let mut extra = [[0u64; 2]; FLOW_DEGREE];
    for j in 0..FLOW_RANK {
        crt_ntt_pointwise_mul_acc(&mut extra, &a_extra_hat[j], &vec_ntt[j]);
    }
    out[FLOW_RANK] = extra;
    out
}

fn expand_sparse_ternary_challenge(seed: &[u8; 32]) -> ([i64; FLOW_DEGREE], CrtPoly) {
    let mut ts = TurboShake256::new(0x1F);
    ts.absorb(b"ssq/flow-handover/challenge-ball/v1");
    ts.absorb(seed);
    let mut coeffs = [0i64; FLOW_DEGREE];
    let mut placed = 0usize;
    let mut buf = [0u8; 64];
    let mut pos = buf.len();
    while placed < HANDOVER_POK_WEIGHT {
        if pos + 2 > buf.len() {
            ts.squeeze(&mut buf);
            pos = 0;
        }
        let idx = usize::from(buf[pos]);
        let sign = if (buf[pos + 1] & 1) == 0 { 1i64 } else { -1i64 };
        pos += 2;
        if coeffs[idx] == 0 {
            coeffs[idx] = sign;
            placed += 1;
        }
    }
    let ntt = crt_ntt256(&signed_poly_to_crt(&coeffs));
    (coeffs, ntt)
}

fn negacyclic_mul_sparse_ternary(
    c_coeffs: &[i64; FLOW_DEGREE],
    f_coeffs: &[i64; FLOW_DEGREE],
) -> [i64; FLOW_DEGREE] {
    let mut out = [0i64; FLOW_DEGREE];
    for (i, &ci) in c_coeffs.iter().enumerate() {
        if ci == 0 {
            continue;
        }
        for (j, &fj) in f_coeffs.iter().enumerate() {
            let k = i + j;
            if k < FLOW_DEGREE {
                out[k] += ci * fj;
            } else {
                out[k - FLOW_DEGREE] -= ci * fj;
            }
        }
    }
    out
}

fn sample_uniform_bounded_poly(
    domain: &[u8],
    seed: &[u8; 32],
    attempt: u32,
    poly_idx: u16,
    bound: i64,
) -> [i64; FLOW_DEGREE] {
    let span = (2 * bound + 1) as u64;
    let limit = u64::MAX - (u64::MAX % span);
    let mut ts = TurboShake256::new(0x1F);
    ts.absorb(domain);
    ts.absorb(seed);
    ts.absorb(&attempt.to_le_bytes());
    ts.absorb(&poly_idx.to_le_bytes());
    let mut buf = [0u8; 136];
    let mut pos = buf.len();
    let mut out = [0i64; FLOW_DEGREE];
    for dst in &mut out {
        loop {
            if pos + 8 > buf.len() {
                ts.squeeze(&mut buf);
                pos = 0;
            }
            let raw = u64::from_le_bytes(buf[pos..pos + 8].try_into().unwrap());
            pos += 8;
            if raw < limit {
                *dst = ((raw % span) as i64) - bound;
                break;
            }
        }
    }
    out
}

#[allow(clippy::too_many_arguments)]
fn handover_pok_challenge_seed(
    domain: &[u8],
    matrix_seed: &[u8; 32],
    new_num_seats: usize,
    new_threshold: usize,
    new_seat: u16,
    seat_weight: u64,
    seat_pubkey: &[u8; 32],
    degree_idx: u16,
    b_plus_ntt: &[CrtPoly; FLOW_VSS_ROWS],
    w_plus_ntt: &[CrtPoly; FLOW_VSS_ROWS],
) -> [u8; 32] {
    let mut ts = TurboShake256::new(0x1F);
    ts.absorb(domain);
    ts.absorb(matrix_seed);
    ts.absorb(&(new_num_seats as u32).to_le_bytes());
    ts.absorb(&(new_threshold as u32).to_le_bytes());
    ts.absorb(&new_seat.to_le_bytes());
    ts.absorb(&seat_weight.to_le_bytes());
    ts.absorb(seat_pubkey);
    ts.absorb(&degree_idx.to_le_bytes());
    for poly in b_plus_ntt.iter().chain(w_plus_ntt.iter()) {
        for c in poly {
            ts.absorb(&c[0].to_le_bytes());
            ts.absorb(&c[1].to_le_bytes());
        }
    }
    let mut out = [0u8; 32];
    ts.squeeze(&mut out);
    out
}

fn c_ntt_mul_poly(c_ntt: &CrtPoly, p_ntt: &CrtPoly) -> CrtPoly {
    let mut out = [[0u64; 2]; FLOW_DEGREE];
    crt_ntt_pointwise_mul_acc(&mut out, c_ntt, p_ntt);
    out
}

impl SeatDeltaAnnouncement {
    /// Verify the entering seat's public Fiat–Shamir with Aborts shortness proof on
    /// `b_dealer_ntt` and all `26 x 25` VSS polynomial coefficient commitments (`1 <= d < t`).
    pub fn verify_public_proofs(
        &self,
        matrix_seed: &[u8; 32],
        expected_seat: u16,
        new_num_seats: usize,
        new_threshold: usize,
    ) -> Result<(), FlowError> {
        if self.backup_evals_ntt.len() != new_num_seats {
            return Err(FlowError::InvalidParameters);
        }
        if self.backup_evals_ntt.iter().flatten().flatten().any(|c| c[0] >= Q0 || c[1] >= Q1) {
            return Err(FlowError::NonCanonicalResidue);
        }
        self.verify_commitments(matrix_seed, expected_seat, new_num_seats, new_threshold)
    }

    fn verify_commitments(
        &self, matrix_seed: &[u8; 32], expected_seat: u16, new_num_seats: usize, new_threshold: usize,
    ) -> Result<(), FlowError> {
        if new_num_seats == 0
            || new_num_seats > 2048
            || new_threshold == 0
            || new_threshold > new_num_seats
            || self.new_seat != expected_seat
            || usize::from(expected_seat) >= new_num_seats
            || self.seat_weight == 0
            || self.seat_pubkey == [0u8; 32]
            || self.v3s_cert.dealer_seat != expected_seat
            || !self.v3s_cert.valid_public(&self.v3s_cert.b_dealer_ntt)
            || self.vss_higher_commits.len() != new_threshold - 1
        {
            return Err(FlowError::InvalidParameters);
        }
        if self.degree0_pok.b_extra_row0_ntt.iter().any(|c| c[0] >= Q0 || c[1] >= Q1) {
            return Err(FlowError::NonCanonicalResidue);
        }

        let max_z0 = HANDOVER_S_MASK_BOUND - HANDOVER_S_BETA;
        if self
            .degree0_pok
            .z_s_coeffs
            .iter()
            .flatten()
            .chain(self.degree0_pok.z_e_plus_coeffs.iter().flatten())
            .any(|&v| v.unsigned_abs() > max_z0 as u64)
        {
            return Err(FlowError::InvalidParameters);
        }

        let a_hat = expand_flow_matrix_ntt(matrix_seed);
        let a_extra_hat = expand_handover_vss_extra_row_ntt(matrix_seed);

        // 1. Verify degree-0 FS-with-Aborts shortness PoK on [b_dealer_ntt; b_extra_row0_ntt].
        let mut b0_plus = Box::new([[[0u64; 2]; FLOW_DEGREE]; FLOW_VSS_ROWS]);
        b0_plus[..FLOW_RANK].copy_from_slice(&self.v3s_cert.b_dealer_ntt);
        b0_plus[FLOW_RANK] = self.degree0_pok.b_extra_row0_ntt;

        let mut z_s_ntt = zero_crt_vec();
        for r in 0..FLOW_RANK {
            z_s_ntt[r] = crt_ntt256(&signed_poly_to_crt(&self.degree0_pok.z_s_coeffs[r]));
        }
        let az0 = apply_vss_matrix_ntt(&a_hat, &a_extra_hat, &z_s_ntt);
        let (_, c0_ntt) = expand_sparse_ternary_challenge(&self.degree0_pok.challenge_seed);
        let mut w0_plus = Box::new([[[0u64; 2]; FLOW_DEGREE]; FLOW_VSS_ROWS]);
        for row in 0..FLOW_VSS_ROWS {
            let ze_ntt = crt_ntt256(&signed_poly_to_crt(&self.degree0_pok.z_e_plus_coeffs[row]));
            let lhs = crt_poly_add(&az0[row], &ze_ntt);
            let cb = c_ntt_mul_poly(&c0_ntt, &b0_plus[row]);
            w0_plus[row] = crt_poly_sub(&lhs, &cb);
        }
        let expected_c0 = handover_pok_challenge_seed(
            b"ssq/flow-handover/deg0-pok/v1",
            matrix_seed,
            new_num_seats,
            new_threshold,
            self.new_seat,
            self.seat_weight,
            &self.seat_pubkey,
            0,
            &b0_plus,
            &w0_plus,
        );
        if expected_c0 != self.degree0_pok.challenge_seed {
            return Err(FlowError::InvalidParameters);
        }

        Self::verify_higher(matrix_seed, new_num_seats, new_threshold, self.new_seat,
            self.seat_weight, &self.seat_pubkey, &self.vss_higher_commits)
    }

    fn verify_higher(
        matrix_seed: &[u8; 32], new_num_seats: usize, new_threshold: usize, seat: u16,
        weight: u64, public: &[u8; 32], higher: &[VssCoeffCommitPok],
    ) -> Result<(), FlowError> {
        let a_hat = expand_flow_matrix_ntt(matrix_seed);
        let a_extra_hat = expand_handover_vss_extra_row_ntt(matrix_seed);
        // 2. Verify mixed FS-with-Aborts PoK on every higher-degree VSS commitment B_{j, d}^+.
        let max_ze_vss = HANDOVER_VSS_MASK_BOUND - HANDOVER_VSS_BETA;
        for (idx, vss) in higher.iter().enumerate() {
            if vss
                .b_plus_ntt
                .iter()
                .flatten()
                .chain(vss.z_c_ntt.iter().flatten())
                .any(|c| c[0] >= Q0 || c[1] >= Q1)
            {
                return Err(FlowError::NonCanonicalResidue);
            }
            if vss
                .z_e_plus_coeffs
                .iter()
                .flatten()
                .any(|&v| v.unsigned_abs() > max_ze_vss as u64)
            {
                return Err(FlowError::InvalidParameters);
            }
            let az_d = apply_vss_matrix_ntt(&a_hat, &a_extra_hat, &vss.z_c_ntt);
            let (_, cd_ntt) = expand_sparse_ternary_challenge(&vss.challenge_seed);
            let mut wd_plus = Box::new([[[0u64; 2]; FLOW_DEGREE]; FLOW_VSS_ROWS]);
            for row in 0..FLOW_VSS_ROWS {
                let ze_ntt = crt_ntt256(&signed_poly_to_crt(&vss.z_e_plus_coeffs[row]));
                let lhs = crt_poly_add(&az_d[row], &ze_ntt);
                let cb = c_ntt_mul_poly(&cd_ntt, &vss.b_plus_ntt[row]);
                wd_plus[row] = crt_poly_sub(&lhs, &cb);
            }
            let expected_cd = handover_pok_challenge_seed(
                b"ssq/flow-handover/vss-pok/v1",
                matrix_seed,
                new_num_seats,
                new_threshold,
                seat,
                weight,
                public,
                (idx + 1) as u16,
                &vss.b_plus_ntt,
                &wd_plus,
            );
            if expected_cd != vss.challenge_seed {
                return Err(FlowError::InvalidParameters);
            }
        }
        Ok(())
    }

    /// Asynchronously deal an entering seat's short secret, V3S shortness certificate,
    /// Fiat–Shamir with Aborts PoK, `26 x 25` VSS polynomial commitments, and degree-`new_threshold - 1`
    /// Shamir backup evaluations prior to `ROLL`.
    pub fn deal_entering_seat(
        matrix_seed: &[u8; 32],
        dealer_seed: [u8; 32],
        new_seat: u16,
        new_num_seats: usize,
        new_threshold: usize,
        seat_weight: u64,
    ) -> Result<EnteringSeatDeal, FlowError> {
        if new_num_seats == 0
            || new_num_seats > 2048
            || new_threshold == 0
            || new_threshold > new_num_seats
            || usize::from(new_seat) >= new_num_seats
            || seat_weight == 0
        {
            return Err(FlowError::InvalidParameters);
        }
        let a_hat = expand_flow_matrix_ntt(matrix_seed);
        let a_extra_hat = expand_handover_vss_extra_row_ntt(matrix_seed);

        let mut s_raw = zero_i64_vec();
        let mut s_ntt = zero_crt_vec();
        let mut e_plus_raw = Box::new([[0i64; FLOW_DEGREE]; FLOW_VSS_ROWS]);
        let mut e_plus_ntt = Box::new([[[0u64; 2]; FLOW_DEGREE]; FLOW_VSS_ROWS]);
        for r in 0..FLOW_RANK {
            s_raw[r] = sample_short_poly(b"ssq/flow-handover/enter-s/v1", &dealer_seed, r as u16);
            e_plus_raw[r] = sample_short_poly(
                b"ssq/flow-handover/enter-e/v1",
                &dealer_seed,
                (FLOW_RANK + r) as u16,
            );
            s_ntt[r] = crt_ntt256(&signed_poly_to_crt(&s_raw[r]));
            e_plus_ntt[r] = crt_ntt256(&signed_poly_to_crt(&e_plus_raw[r]));
        }
        e_plus_raw[FLOW_RANK] = sample_short_poly(
            b"ssq/flow-handover/enter-e-extra/v1",
            &dealer_seed,
            (2 * FLOW_RANK) as u16,
        );
        e_plus_ntt[FLOW_RANK] = crt_ntt256(&signed_poly_to_crt(&e_plus_raw[FLOW_RANK]));

        // Public 26x25 contribution B_{j, 0}^+ = A_{vss} s_j + e_j^+
        let as_plus = apply_vss_matrix_ntt(&a_hat, &a_extra_hat, &s_ntt);
        let mut b0_plus_ntt = Box::new([[[0u64; 2]; FLOW_DEGREE]; FLOW_VSS_ROWS]);
        for row in 0..FLOW_VSS_ROWS {
            b0_plus_ntt[row] = crt_poly_add(&as_plus[row], &e_plus_ntt[row]);
        }
        let mut b_dealer_ntt = zero_crt_vec();
        b_dealer_ntt.copy_from_slice(&b0_plus_ntt[..FLOW_RANK]);

        // V3S random ternary projection v_0 = R (s_j || e_j) + y
        let mut proj_buf = vec![0u8; 64 * FLOW_RANK * 2 * FLOW_DEGREE / 4];
        shake256_xof(
            &[
                b"ssq/flow-curve/v3s-R/v1",
                matrix_seed,
                &new_seat.to_le_bytes(),
            ],
            &mut proj_buf,
        );
        let mut blind_buf = [0u8; 64];
        shake256_xof(&[b"ssq/flow-handover/v3s-y/v1", &dealer_seed], &mut blind_buf);
        let mut projection_v0 = [0i64; 64];
        let mut bit_cursor = 0usize;
        for (row_idx, out_v) in projection_v0.iter_mut().enumerate() {
            let mut sum = (blind_buf[row_idx] as i8) as i64;
            for src in [&*s_raw, &e_plus_raw[..FLOW_RANK]] {
                for poly in src {
                    for &val in poly {
                        let byte = proj_buf[bit_cursor / 4];
                        let crumb = (byte >> (2 * (bit_cursor % 4))) & 3;
                        bit_cursor += 1;
                        if crumb == 1 {
                            sum += val;
                        } else if crumb == 2 {
                            sum -= val;
                        }
                    }
                }
            }
            *out_v = sum;
        }
        let v3s_cert = FlowV3sShortnessCert {
            dealer_seat: new_seat,
            b_dealer_ntt: *b_dealer_ntt,
            projection_v0,
        };

        let mut signing_secret = [0u8; 32];
        shake256_xof(
            &[
                b"ssq/flow-handover/enter-sig-key/v1",
                &dealer_seed,
                &new_seat.to_le_bytes(),
            ],
            &mut signing_secret,
        );
        let mut local_flood_seed = [0u8; 32];
        shake256_xof(
            &[
                b"ssq/flow-handover/enter-flood/v1",
                &dealer_seed,
                &new_seat.to_le_bytes(),
            ],
            &mut local_flood_seed,
        );
        let (seat_pubkey, _) = derive_seat_pubkey_and_sign(&signing_secret, None);

        // Lyubashevsky FS-with-Aborts shortness proof for degree-0 (s_j, e_j^+).
        let max_z0 = HANDOVER_S_MASK_BOUND - HANDOVER_S_BETA;
        let degree0_pok = {
            let mut attempt = 0u32;
            loop {
                let mut y_s = Box::new([[0i64; FLOW_DEGREE]; FLOW_RANK]);
                let mut y_s_ntt = zero_crt_vec();
                for r in 0..FLOW_RANK {
                    y_s[r] = sample_uniform_bounded_poly(
                        b"ssq/flow-handover/deg0-ys/v1",
                        &dealer_seed,
                        attempt,
                        r as u16,
                        HANDOVER_S_MASK_BOUND,
                    );
                    y_s_ntt[r] = crt_ntt256(&signed_poly_to_crt(&y_s[r]));
                }
                let ay = apply_vss_matrix_ntt(&a_hat, &a_extra_hat, &y_s_ntt);
                let mut y_e = Box::new([[0i64; FLOW_DEGREE]; FLOW_VSS_ROWS]);
                let mut w0_plus = Box::new([[[0u64; 2]; FLOW_DEGREE]; FLOW_VSS_ROWS]);
                for row in 0..FLOW_VSS_ROWS {
                    y_e[row] = sample_uniform_bounded_poly(
                        b"ssq/flow-handover/deg0-ye/v1",
                        &dealer_seed,
                        attempt,
                        (FLOW_RANK + row) as u16,
                        HANDOVER_S_MASK_BOUND,
                    );
                    let ye_ntt = crt_ntt256(&signed_poly_to_crt(&y_e[row]));
                    w0_plus[row] = crt_poly_add(&ay[row], &ye_ntt);
                }
                let challenge_seed = handover_pok_challenge_seed(
                    b"ssq/flow-handover/deg0-pok/v1",
                    matrix_seed,
                    new_num_seats,
                    new_threshold,
                    new_seat,
                    seat_weight,
                    &seat_pubkey,
                    0,
                    &b0_plus_ntt,
                    &w0_plus,
                );
                let (c_coeffs, _) = expand_sparse_ternary_challenge(&challenge_seed);
                let mut z_s = Box::new([[0i64; FLOW_DEGREE]; FLOW_RANK]);
                let mut z_e = Box::new([[0i64; FLOW_DEGREE]; FLOW_VSS_ROWS]);
                let mut accept = true;
                for r in 0..FLOW_RANK {
                    let cs = negacyclic_mul_sparse_ternary(&c_coeffs, &s_raw[r]);
                    for k in 0..FLOW_DEGREE {
                        let v = y_s[r][k] + cs[k];
                        if v.unsigned_abs() > max_z0 as u64 {
                            accept = false;
                            break;
                        }
                        z_s[r][k] = v;
                    }
                    if !accept {
                        break;
                    }
                }
                if accept {
                    for row in 0..FLOW_VSS_ROWS {
                        let ce = negacyclic_mul_sparse_ternary(&c_coeffs, &e_plus_raw[row]);
                        for k in 0..FLOW_DEGREE {
                            let v = y_e[row][k] + ce[k];
                            if v.unsigned_abs() > max_z0 as u64 {
                                accept = false;
                                break;
                            }
                            z_e[row][k] = v;
                        }
                        if !accept {
                            break;
                        }
                    }
                }
                if accept {
                    break EnteringShortnessPok {
                        b_extra_row0_ntt: b0_plus_ntt[FLOW_RANK],
                        challenge_seed,
                        z_s_coeffs: z_s,
                        z_e_plus_coeffs: z_e,
                    };
                }
                attempt = attempt.wrapping_add(1);
            }
        };

        let (vss_higher_commits, backup_evals_ntt, backup_noise_evals_ntt) =
            Self::share_constant(matrix_seed, dealer_seed, new_seat, new_num_seats, new_threshold,
                seat_weight, seat_pubkey, &s_ntt, &e_plus_ntt);
        Ok(EnteringSeatDeal {
            announcement: SeatDeltaAnnouncement {
                new_seat,
                seat_weight,
                seat_pubkey,
                v3s_cert,
                degree0_pok,
                vss_higher_commits,
                backup_evals_ntt,
            },
            backup_noise_evals_ntt,
            s_additive_ntt: *s_ntt,
            local_flood_seed,
            signing_secret,
        })
    }

    /// Reuse the same higher coefficient proofs for a fresh short secret or a weighted old evaluation.
    fn share_constant(
        matrix_seed: &[u8; 32], dealer_seed: [u8; 32], new_seat: u16, new_num_seats: usize,
        new_threshold: usize, seat_weight: u64, seat_pubkey: [u8; 32],
        s_ntt: &[CrtPoly; FLOW_RANK], e_plus_ntt: &[CrtPoly; FLOW_VSS_ROWS],
    ) -> (Vec<VssCoeffCommitPok>, Vec<[CrtPoly; FLOW_RANK]>, Vec<Box<[CrtPoly; FLOW_VSS_ROWS]>>) {
        let a_hat = expand_flow_matrix_ntt(matrix_seed);
        let a_extra_hat = expand_handover_vss_extra_row_ntt(matrix_seed);
        // Sample uniform mod-Q Shamir coefficient polynomials C_{j, 1..t-1} and bounded VSS noise
        // polynomials E_{j, 1..t-1}^+, commit B_{j, d}^+ = A_{vss} C_{j, d} + E_{j, d}^+, and prove shortness.
        let deg = new_threshold - 1;
        let mut sampler = XofModSampler::new(
            b"ssq/flow-handover/enter-backup/v1",
            &[&dealer_seed, &new_seat.to_le_bytes()],
        );
        let mut c_polys_ntt: Vec<Box<[CrtPoly; FLOW_RANK]>> = Vec::with_capacity(deg);
        let mut e_polys_ntt: Vec<Box<[CrtPoly; FLOW_VSS_ROWS]>> = Vec::with_capacity(deg);
        let mut vss_higher_commits = Vec::with_capacity(deg);
        let max_ze_vss = HANDOVER_VSS_MASK_BOUND - HANDOVER_VSS_BETA;

        for d_idx in 1..=deg {
            let mut c_d = zero_crt_vec();
            for r in 0..FLOW_RANK {
                for c in 0..FLOW_DEGREE {
                    c_d[r][c] = [sampler.next_mod(Q0), sampler.next_mod(Q1)];
                }
            }
            let mut e_d_raw = Box::new([[0i64; FLOW_DEGREE]; FLOW_VSS_ROWS]);
            let mut e_d_ntt = Box::new([[[0u64; 2]; FLOW_DEGREE]; FLOW_VSS_ROWS]);
            for row in 0..FLOW_VSS_ROWS {
                e_d_raw[row] = sample_uniform_bounded_poly(
                    b"ssq/flow-handover/vss-ed/v1",
                    &dealer_seed,
                    d_idx as u32,
                    row as u16,
                    HANDOVER_VSS_NOISE_BOUND,
                );
                e_d_ntt[row] = crt_ntt256(&signed_poly_to_crt(&e_d_raw[row]));
            }
            let ac_d = apply_vss_matrix_ntt(&a_hat, &a_extra_hat, &c_d);
            let mut b_d_plus = Box::new([[[0u64; 2]; FLOW_DEGREE]; FLOW_VSS_ROWS]);
            for row in 0..FLOW_VSS_ROWS {
                b_d_plus[row] = crt_poly_add(&ac_d[row], &e_d_ntt[row]);
            }

            let mut attempt = 0u32;
            let commit_pok = loop {
                let mut y_c_sampler = XofModSampler::new(
                    b"ssq/flow-handover/vss-yc/v1",
                    &[
                        &dealer_seed,
                        &(d_idx as u16).to_le_bytes(),
                        &attempt.to_le_bytes(),
                    ],
                );
                let mut y_c = zero_crt_vec();
                for r in 0..FLOW_RANK {
                    for c in 0..FLOW_DEGREE {
                        y_c[r][c] = [y_c_sampler.next_mod(Q0), y_c_sampler.next_mod(Q1)];
                    }
                }
                let ay_c = apply_vss_matrix_ntt(&a_hat, &a_extra_hat, &y_c);
                let mut y_e = Box::new([[0i64; FLOW_DEGREE]; FLOW_VSS_ROWS]);
                let mut wd_plus = Box::new([[[0u64; 2]; FLOW_DEGREE]; FLOW_VSS_ROWS]);
                for row in 0..FLOW_VSS_ROWS {
                    y_e[row] = sample_uniform_bounded_poly(
                        b"ssq/flow-handover/vss-ye/v1",
                        &dealer_seed,
                        (d_idx as u32) * 65_536 + attempt,
                        row as u16,
                        HANDOVER_VSS_MASK_BOUND,
                    );
                    let ye_ntt = crt_ntt256(&signed_poly_to_crt(&y_e[row]));
                    wd_plus[row] = crt_poly_add(&ay_c[row], &ye_ntt);
                }
                let challenge_seed = handover_pok_challenge_seed(
                    b"ssq/flow-handover/vss-pok/v1",
                    matrix_seed,
                    new_num_seats,
                    new_threshold,
                    new_seat,
                    seat_weight,
                    &seat_pubkey,
                    d_idx as u16,
                    &b_d_plus,
                    &wd_plus,
                );
                let (c_coeffs, c_ntt) = expand_sparse_ternary_challenge(&challenge_seed);
                let mut z_e = Box::new([[0i64; FLOW_DEGREE]; FLOW_VSS_ROWS]);
                let mut accept = true;
                for row in 0..FLOW_VSS_ROWS {
                    let ce = negacyclic_mul_sparse_ternary(&c_coeffs, &e_d_raw[row]);
                    for k in 0..FLOW_DEGREE {
                        let v = y_e[row][k] + ce[k];
                        if v.unsigned_abs() > max_ze_vss as u64 {
                            accept = false;
                            break;
                        }
                        z_e[row][k] = v;
                    }
                    if !accept {
                        break;
                    }
                }
                if accept {
                    let mut z_c = zero_crt_vec();
                    for r in 0..FLOW_RANK {
                        let cc = c_ntt_mul_poly(&c_ntt, &c_d[r]);
                        z_c[r] = crt_poly_add(&y_c[r], &cc);
                    }
                    break VssCoeffCommitPok {
                        b_plus_ntt: b_d_plus,
                        challenge_seed,
                        z_c_ntt: z_c,
                        z_e_plus_coeffs: z_e,
                    };
                }
                attempt = attempt.wrapping_add(1);
            };
            vss_higher_commits.push(commit_pok);
            c_polys_ntt.push(c_d);
            e_polys_ntt.push(e_d_ntt);
        }

        // Evaluate P_j(\alpha_i) and \hat{E}_j^+(\alpha_i) at \alpha_i = i + 1 for 0 <= i < new_num_seats.
        let mut backup_evals_ntt = vec![[[[[0u64; 2]; FLOW_DEGREE]; FLOW_RANK]; 1][0]; new_num_seats];
        let mut backup_noise_evals_ntt: Vec<Box<[CrtPoly; FLOW_VSS_ROWS]>> = (0..new_num_seats)
            .map(|_| Box::new([[[0u64; 2]; FLOW_DEGREE]; FLOW_VSS_ROWS]))
            .collect();
        let mut coeffs = vec![[0u64; 2]; deg + 1];
        for r in 0..FLOW_RANK {
            for c in 0..FLOW_DEGREE {
                coeffs[0] = s_ntt[r][c];
                for d_idx in 1..=deg {
                    coeffs[d_idx] = c_polys_ntt[d_idx - 1][r][c];
                }
                for (target, slot) in backup_evals_ntt.iter_mut().enumerate() {
                    slot[r][c] = eval_shamir_crt(&coeffs, (target as u64) + 1);
                }
            }
        }
        for row in 0..FLOW_VSS_ROWS {
            for c in 0..FLOW_DEGREE {
                coeffs[0] = e_plus_ntt[row][c];
                for d_idx in 1..=deg {
                    coeffs[d_idx] = e_polys_ntt[d_idx - 1][row][c];
                }
                for (target, slot) in backup_noise_evals_ntt.iter_mut().enumerate() {
                    slot[row][c] = eval_shamir_crt(&coeffs, (target as u64) + 1);
                }
            }
        }

        for coefficient in &mut c_polys_ntt {
            coefficient.as_flattened_mut().as_flattened_mut().zeroize();
        }
        for coefficient in &mut e_polys_ntt {
            coefficient.as_flattened_mut().as_flattened_mut().zeroize();
        }
        (vss_higher_commits, backup_evals_ntt, backup_noise_evals_ntt)
    }
}

impl EnteringSeatDeal {
    /// Verify the entering seat's public proofs AND verify every recipient's `26 x 25` LWE VSS
    /// evaluation equation `A_{vss} P_j(\alpha_i) + \hat{E}_j^+(\alpha_i) == \sum_{d=0}^{t-1} B_{j, d}^+ \alpha_i^d`
    /// plus exact degree-`<= t - 1` codeword consistency and bounded reconstructed noise.
    pub fn verify_complete(
        &self,
        matrix_seed: &[u8; 32],
        expected_seat: u16,
        new_num_seats: usize,
        new_threshold: usize,
    ) -> Result<(), FlowError> {
        let ann = &self.announcement;
        ann.verify_public_proofs(matrix_seed, expected_seat, new_num_seats, new_threshold)?;
        if self.backup_noise_evals_ntt.len() != new_num_seats {
            return Err(FlowError::InvalidParameters);
        }
        if self
            .backup_noise_evals_ntt
            .iter()
            .flat_map(|b| b.iter())
            .flatten()
            .any(|c| c[0] >= Q0 || c[1] >= Q1)
        {
            return Err(FlowError::NonCanonicalResidue);
        }

        let a_hat = expand_flow_matrix_ntt(matrix_seed);
        let a_extra_hat = expand_handover_vss_extra_row_ntt(matrix_seed);
        let deg = new_threshold - 1;

        let mut b0_plus = Box::new([[[0u64; 2]; FLOW_DEGREE]; FLOW_VSS_ROWS]);
        b0_plus[..FLOW_RANK].copy_from_slice(&ann.v3s_cert.b_dealer_ntt);
        b0_plus[FLOW_RANK] = ann.degree0_pok.b_extra_row0_ntt;

        let mut coeffs = vec![[0u64; 2]; deg + 1];
        for i in 0..new_num_seats {
            let alpha_i = (i as u64) + 1;
            let ap_i = apply_vss_matrix_ntt(&a_hat, &a_extra_hat, &ann.backup_evals_ntt[i]);
            for row in 0..FLOW_VSS_ROWS {
                let lhs = crt_poly_add(&ap_i[row], &self.backup_noise_evals_ntt[i][row]);
                for c in 0..FLOW_DEGREE {
                    coeffs[0] = b0_plus[row][c];
                    for d_idx in 1..=deg {
                        coeffs[d_idx] = ann.vss_higher_commits[d_idx - 1].b_plus_ntt[row][c];
                    }
                    let rhs = eval_shamir_crt(&coeffs, alpha_i);
                    if lhs[c] != rhs {
                        return Err(FlowError::InconsistentShareCodeword);
                    }
                }
            }

            // Individual recipient centered-norm bound whenever unreduced integer evaluation fits `< Q / 8`.
            let mut max_eval_norm: Option<u128> = Some(FLOW_SHORT_BOUND as u128);
            let mut alpha_pow: Option<u128> = Some(1);
            for _ in 1..=deg {
                alpha_pow = alpha_pow.and_then(|p| p.checked_mul(u128::from(alpha_i)));
                let term = alpha_pow
                    .and_then(|p| p.checked_mul(HANDOVER_VSS_NOISE_BOUND as u128));
                max_eval_norm = match (max_eval_norm, term) {
                    (Some(acc), Some(t)) => acc.checked_add(t),
                    _ => None,
                };
            }
            if let Some(bound) = max_eval_norm.filter(|&b| b < FLOW_MODULUS_Q / 8) {
                for row in 0..FLOW_VSS_ROWS {
                    let e_coeffs = crt_intt256(&self.backup_noise_evals_ntt[i][row]);
                    if e_coeffs
                        .iter()
                        .any(|&x| crt_reconstruct_centered(x).unsigned_abs() > bound)
                    {
                        return Err(FlowError::InconsistentShareCodeword);
                    }
                }
            }
        }

        // Exact degree-`<= t - 1` Reed-Solomon codeword check across all extra seats `t..new_n`,
        // plus verification that the reconstructed constant noise E_j^+(0) is short (`<= M_0`).
        let base_seats: Vec<u16> = (0..new_threshold as u16).collect();
        for extra_idx in new_threshold..new_num_seats {
            let w_at = lagrange_at_point_crt(&base_seats, extra_idx as u16);
            for r in 0..FLOW_RANK {
                for c in 0..FLOW_DEGREE {
                    let (mut exp0, mut exp1) = (0u64, 0u64);
                    for (s_i, lw) in (0..new_threshold).zip(&w_at) {
                        exp0 = add_mod(exp0, mul_mod(lw[0], ann.backup_evals_ntt[s_i][r][c][0], Q0), Q0);
                        exp1 = add_mod(exp1, mul_mod(lw[1], ann.backup_evals_ntt[s_i][r][c][1], Q1), Q1);
                    }
                    if [exp0, exp1] != ann.backup_evals_ntt[extra_idx][r][c] {
                        return Err(FlowError::InconsistentShareCodeword);
                    }
                }
            }
        }
        let lambdas0 = lagrange_at_zero_crt(&base_seats);
        let max_e0 = (HANDOVER_S_MASK_BOUND * 2) as u128;
        for row in 0..FLOW_VSS_ROWS {
            let mut e0_ntt = [[0u64; 2]; FLOW_DEGREE];
            for (s_i, lw) in (0..new_threshold).zip(&lambdas0) {
                for c in 0..FLOW_DEGREE {
                    e0_ntt[c][0] = add_mod(
                        e0_ntt[c][0],
                        mul_mod(lw[0], self.backup_noise_evals_ntt[s_i][row][c][0], Q0),
                        Q0,
                    );
                    e0_ntt[c][1] = add_mod(
                        e0_ntt[c][1],
                        mul_mod(lw[1], self.backup_noise_evals_ntt[s_i][row][c][1], Q1),
                        Q1,
                    );
                }
            }
            let e0_coeffs = crt_intt256(&e0_ntt);
            if e0_coeffs
                .iter()
                .any(|&x| crt_reconstruct_centered(x).unsigned_abs() > max_e0)
            {
                return Err(FlowError::InconsistentShareCodeword);
            }
        }
        Ok(())
    }
}

impl ContinuingSeatResharePacket {
    /// Emit one online old seat's pre-`ROLL` resharing + proactive zero-sum refresh packet for a
    /// `t_old`-quorum `online_old_quorum` resharing all `continuing_old_seats` (including offline
    /// ones!) into a new committee `(new_num_seats, new_threshold)`.
    pub fn build(
        old_secret: &FlowSeatSecret,
        online_old_quorum: &[u16],
        continuing_old_seats: &[u16],
        new_num_seats: usize,
        new_threshold: usize,
        refresh_seed: [u8; 32],
    ) -> Result<Self, FlowError> {
        Self::build_inner(
            old_secret,
            online_old_quorum,
            continuing_old_seats,
            new_num_seats,
            new_threshold,
            refresh_seed,
            None,
        )
    }

    /// Same as [`Self::build`], additionally dealing degree-`(new_threshold - 1)` Shamir slot pads
    /// over `first_log_seq..first_log_seq + slots` when `new_num_seats > 10` (`\binom{N}{t-1} > 252`),
    /// enabling non-interactive `partial_decrypt` and `FlowShareKeys` proofs at `N` up to `128`.
    #[allow(clippy::too_many_arguments)]
    pub fn build_with_slot_window(
        old_secret: &FlowSeatSecret,
        online_old_quorum: &[u16],
        continuing_old_seats: &[u16],
        new_num_seats: usize,
        new_threshold: usize,
        refresh_seed: [u8; 32],
        first_log_seq: u64,
        slots: u32,
    ) -> Result<Self, FlowError> {
        if !(1..=MOST_SLOTS).contains(&slots) || first_log_seq.checked_add(u64::from(slots)).is_none() {
            return Err(FlowError::InvalidParameters);
        }
        Self::build_inner(
            old_secret,
            online_old_quorum,
            continuing_old_seats,
            new_num_seats,
            new_threshold,
            refresh_seed,
            Some((first_log_seq, slots)),
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn build_inner(
        old_secret: &FlowSeatSecret,
        online_old_quorum: &[u16],
        continuing_old_seats: &[u16],
        new_num_seats: usize,
        new_threshold: usize,
        refresh_seed: [u8; 32],
        slot_window: Option<(u64, u32)>,
    ) -> Result<Self, FlowError> {
        if online_old_quorum.len() != usize::from(old_secret.threshold)
            || new_num_seats == 0
            || new_num_seats > 2048
            || new_threshold == 0
            || new_threshold > new_num_seats
        {
            return Err(FlowError::InvalidParameters);
        }
        let mut uniq = BTreeSet::new();
        if online_old_quorum
            .iter()
            .any(|&s| s >= old_secret.num_seats || !uniq.insert(s))
        {
            return Err(FlowError::InvalidParameters);
        }
        let my_pos = online_old_quorum
            .iter()
            .position(|&s| s == old_secret.seat)
            .ok_or(FlowError::InvalidParameters)?;
        let lambdas = lagrange_at_zero_crt(online_old_quorum);
        let my_lambda = lambdas[my_pos];
        let deg_new = new_threshold - 1;

        let mut reshare_evals_ntt = Vec::with_capacity(continuing_old_seats.len());
        for &c_old in continuing_old_seats {
            let c_idx = usize::from(c_old);
            let backup = old_secret
                .backup_from_dealer_ntt
                .get(c_idx)
                .ok_or(FlowError::SeatOutOfRange(c_old))?;
            // Constant term H_{c, m}(0) = \lambda_{Q, m}(0) * P_c^{(e)}(\alpha_m)
            let mut scaled = [[[[0u64; 2]; FLOW_DEGREE]; FLOW_RANK]; 1][0];
            for r in 0..FLOW_RANK {
                for coeff in 0..FLOW_DEGREE {
                    scaled[r][coeff] = [
                        mul_mod(my_lambda[0], backup[r][coeff][0], Q0),
                        mul_mod(my_lambda[1], backup[r][coeff][1], Q1),
                    ];
                }
            }
            let mut sampler = XofModSampler::new(
                b"ssq/flow-handover/reshare-poly/v1",
                &[
                    &refresh_seed,
                    &old_secret.seat.to_le_bytes(),
                    &c_old.to_le_bytes(),
                ],
            );
            reshare_evals_ntt.push(deal_degree_d_poly_evals(
                &mut sampler,
                &scaled,
                deg_new,
                new_num_seats,
            ));
        }

        // Proactive degree-`deg_new` zero-constant refresh polynomial Z_m(0) = 0
        let zero_const = [[[[0u64; 2]; FLOW_DEGREE]; FLOW_RANK]; 1][0];
        let mut z_sampler = XofModSampler::new(
            b"ssq/flow-handover/zero-refresh/v1",
            &[&refresh_seed, &old_secret.seat.to_le_bytes()],
        );
        let zero_sum_refresh_evals_ntt =
            deal_degree_d_poly_evals(&mut z_sampler, &zero_const, deg_new, new_num_seats);

        let prss_contributions = if let Some(n_combs) = binom_bounded(new_num_seats, deg_new, 252) {
            let mut out = Vec::with_capacity(n_combs);
            for comb_idx in 0..n_combs {
                let mut contrib = [0u8; 32];
                shake256_xof(
                    &[
                        b"ssq/flow-handover/prss-contrib/v1",
                        &refresh_seed,
                        &old_secret.seat.to_le_bytes(),
                        &(comb_idx as u32).to_le_bytes(),
                    ],
                    &mut contrib,
                );
                out.push(contrib);
            }
            out
        } else {
            Vec::new()
        };

        let slot_pad_evals = if prss_contributions.is_empty()
            && let Some((first_log_seq, slots)) = slot_window
        {
            let mut pad_seed = [0u8; 32];
            shake256_xof(
                &[b"ssq/flow-handover/reshare-pad/v1", &refresh_seed, &old_secret.seat.to_le_bytes()],
                &mut pad_seed,
            );
            let (base_seeds, ext_evals) =
                deal_dealer_slot_pads(&pad_seed, first_log_seq, slots, new_num_seats, new_threshold);
            let mut per_seat = Vec::with_capacity(new_num_seats);
            for seed in &base_seeds {
                per_seat.push(
                    (0..slots as usize)
                        .map(|k| expand_base_slot_pad(seed, first_log_seq + k as u64))
                        .collect(),
                );
            }
            per_seat.extend(ext_evals);
            per_seat
        } else {
            Vec::new()
        };

        Ok(Self {
            from_old_seat: old_secret.seat,
            reshare_evals_ntt,
            zero_sum_refresh_evals_ntt,
            prss_contributions,
            slot_pad_evals,
        })
    }
}

/// Deal a standalone degree-`threshold - 1` proactive zero-sum refresh packet (`Z(0) = 0`)
/// preserving the aggregate key `s` and `b_agg` while re-randomizing every seat's Shamir share.
pub fn deal_zero_sum_refresh(
    dealer_tag: u16,
    num_seats: usize,
    threshold: usize,
    refresh_seed: [u8; 32],
) -> Result<ZeroSumRefreshPacket, FlowError> {
    if num_seats == 0 || num_seats > 2048 || threshold == 0 || threshold > num_seats {
        return Err(FlowError::InvalidParameters);
    }
    let zero_const = [[[[0u64; 2]; FLOW_DEGREE]; FLOW_RANK]; 1][0];
    let mut sampler = XofModSampler::new(
        b"ssq/flow-handover/standalone-zero-refresh/v1",
        &[&refresh_seed, &dealer_tag.to_le_bytes()],
    );
    let evals_ntt = deal_degree_d_poly_evals(&mut sampler, &zero_const, threshold - 1, num_seats);
    Ok(ZeroSumRefreshPacket {
        dealer_tag,
        evals_ntt,
    })
}

/// Apply one or more proactive zero-sum degree-`2f` refresh packets to validator Shamir shares.
///
/// Leaves `b_agg`, `s_additive_ntt`, and reconstructed `S(0) = s` identically unchanged while
/// freshly re-randomizing every seat's Shamir share `s_shamir_ntt` against mobile adversaries.
pub fn apply_zero_sum_refresh(
    seats: &mut [FlowSeatSecret],
    packets: &[ZeroSumRefreshPacket],
) -> Result<(), FlowError> {
    for pkt in packets {
        for seat in seats.iter_mut() {
            let delta = pkt
                .evals_ntt
                .get(usize::from(seat.seat))
                .ok_or(FlowError::SeatOutOfRange(seat.seat))?;
            if delta.iter().flatten().any(|c| c[0] >= Q0 || c[1] >= Q1) {
                return Err(FlowError::NonCanonicalResidue);
            }
            for r in 0..FLOW_RANK {
                seat.s_shamir_ntt[r] = crt_poly_add(&seat.s_shamir_ntt[r], &delta[r]);
            }
        }
    }
    Ok(())
}

fn build_prss_for_epoch(
    new_num_seats: usize,
    deg_new: usize,
    packets: &[ContinuingSeatResharePacket],
) -> Vec<Vec<PrssTerm>> {
    let mut prss_per_seat: Vec<Vec<PrssTerm>> = (0..new_num_seats).map(|_| Vec::new()).collect();
    if binom_bounded(new_num_seats, deg_new, 252).is_none() {
        return prss_per_seat;
    }
    let zero_sets = enumerate_combinations(new_num_seats, deg_new);
    if packets.iter().any(|p| p.prss_contributions.len() != zero_sets.len()) {
        return prss_per_seat;
    }
    for (comb_idx, a_set) in zero_sets.iter().enumerate() {
        // Combine online quorum PRSS contributions for subset A.
        let mut ts = TurboShake256::new(0x1F);
        ts.absorb(b"ssq/flow-handover/prss-combine/v1");
        ts.absorb(&(comb_idx as u32).to_le_bytes());
        for pkt in packets {
            ts.absorb(&pkt.from_old_seat.to_le_bytes());
            ts.absorb(&pkt.prss_contributions[comb_idx]);
        }
        let mut subset_seed = [0u8; 32];
        ts.squeeze(&mut subset_seed);

        let (mut den0, mut den1) = (1u64, 1u64);
        for &a in a_set {
            let alpha_a = (a as u64) + 1;
            den0 = mul_mod(den0, neg_mod(alpha_a, Q0), Q0);
            den1 = mul_mod(den1, neg_mod(alpha_a, Q1), Q1);
        }
        let inv_den0 = inv_mod_prime(den0, Q0);
        let inv_den1 = inv_mod_prime(den1, Q1);

        for (i, terms) in prss_per_seat.iter_mut().enumerate() {
            if a_set.contains(&i) {
                continue;
            }
            let alpha_i = (i as u64) + 1;
            let (mut num0, mut num1) = (1u64, 1u64);
            for &a in a_set {
                let alpha_a = (a as u64) + 1;
                num0 = mul_mod(num0, sub_mod(alpha_i, alpha_a, Q0), Q0);
                num1 = mul_mod(num1, sub_mod(alpha_i, alpha_a, Q1), Q1);
            }
            terms.push(PrssTerm {
                seed: subset_seed,
                z_at_seat: [mul_mod(num0, inv_den0, Q0), mul_mod(num1, inv_den1, Q1)],
            });
        }
    }
    prss_per_seat
}

/// Apply an asynchronous pre-`ROLL` epoch handover `R_e -> R_{e+1}` (`PanZk.Pool.FlowSilentHandover`).
///
/// - **Public key delta** (`delta_handover_key_homomorphism`):
///   `b_{e+1} = b_e + sum_{j in entering} b_j - sum_{k in exiting} b_k`.
///   Continuing seats carry their V3S-verified `b_c` forward with zero re-dealing.
/// - **Zero-downtime secret migration** (`zero_downtime_under_offline_continuing_seats`):
///   An online `t_e`-quorum of `R_e` reshares ALL continuing seats' backup shares (including up to
///   `f_e` offline continuing seats whose entry in `continuing_online_secrets` is `None`!) to
///   degree `new_threshold - 1` on `R_{e+1}` and folds in proactive zero-sum refresh polynomials.
#[allow(clippy::too_many_arguments)]
pub fn apply_epoch_handover(
    prev_key: &FlowEpochKey,
    prev_dealer_b: &[[CrtPoly; FLOW_RANK]],
    continuing_old_seats: &[u16],
    exiting_old_seats: &[u16],
    entering_deals: &[EnteringSeatDeal],
    online_quorum_packets: &[ContinuingSeatResharePacket],
    new_threshold: usize,
    continuing_online_secrets: &[Option<&FlowSeatSecret>],
) -> Result<HandoverOutcome, FlowError> {
    apply_epoch_handover_with_window(
        prev_key,
        prev_dealer_b,
        continuing_old_seats,
        exiting_old_seats,
        entering_deals,
        online_quorum_packets,
        new_threshold,
        continuing_online_secrets,
        None,
    )
}

/// Same as [`apply_epoch_handover`], assembling degree-`(new_threshold - 1)` Shamir `FlowHintSlabShare`
/// slot pads for `slot_window = Some((first_log_seq, slots))` whenever `new_n > 10` (`\binom{N}{t-1} > 252`).
#[allow(clippy::too_many_arguments)]
pub fn apply_epoch_handover_with_window(
    prev_key: &FlowEpochKey,
    prev_dealer_b: &[[CrtPoly; FLOW_RANK]],
    continuing_old_seats: &[u16],
    exiting_old_seats: &[u16],
    entering_deals: &[EnteringSeatDeal],
    online_quorum_packets: &[ContinuingSeatResharePacket],
    new_threshold: usize,
    continuing_online_secrets: &[Option<&FlowSeatSecret>],
    slot_window: Option<(u64, u32)>,
) -> Result<HandoverOutcome, FlowError> {
    prev_key.check_shape()?;
    let old_n = prev_key.num_seats();
    if prev_dealer_b.len() != old_n
        || continuing_online_secrets.len() != continuing_old_seats.len()
    {
        return Err(FlowError::InvalidParameters);
    }

    // Verify continuing ⊔ exiting is an exact disjoint partition of 0..old_n.
    let mut seen_old = vec![false; old_n];
    for &s in continuing_old_seats.iter().chain(exiting_old_seats.iter()) {
        let idx = usize::from(s);
        if idx >= old_n || seen_old[idx] {
            return Err(FlowError::InvalidParameters);
        }
        seen_old[idx] = true;
    }
    if seen_old.iter().any(|&v| !v) {
        return Err(FlowError::InvalidParameters);
    }

    let c_len = continuing_old_seats.len();
    let e_len = entering_deals.len();
    let new_n = c_len + e_len;
    if new_n == 0 || new_n > 2048 || new_threshold == 0 || new_threshold > new_n {
        return Err(FlowError::InvalidParameters);
    }

    // Verify entering seats occupy canonical slots c_len..new_n with verified FS-with-Aborts
    // shortness proofs and 26x25 Module-SIS VSS backup polynomial consistency.
    for (offset, deal) in entering_deals.iter().enumerate() {
        let expected_seat = (c_len + offset) as u16;
        deal.verify_complete(&prev_key.matrix_seed, expected_seat, new_n, new_threshold)?;
    }

    // Verify online old quorum packets: exact threshold distinct old seats with matching shapes.
    let old_t = prev_key.sharing_degree() + 1;
    if online_quorum_packets.len() != old_t {
        return Err(FlowError::InsufficientQuorumWeight {
            got: online_quorum_packets.len() as u64,
            need: old_t as u64,
        });
    }
    let mut seen_quorum = BTreeSet::new();
    for pkt in online_quorum_packets {
        if usize::from(pkt.from_old_seat) >= old_n || !seen_quorum.insert(pkt.from_old_seat) {
            return Err(FlowError::DuplicateSeat(pkt.from_old_seat));
        }
        if pkt.reshare_evals_ntt.len() != c_len
            || pkt.zero_sum_refresh_evals_ntt.len() != new_n
            || pkt.reshare_evals_ntt.iter().any(|v| v.len() != new_n)
        {
            return Err(FlowError::InvalidParameters);
        }
        if pkt
            .reshare_evals_ntt
            .iter()
            .flatten()
            .flatten()
            .flatten()
            .chain(pkt.zero_sum_refresh_evals_ntt.iter().flatten().flatten())
            .any(|c| c[0] >= Q0 || c[1] >= Q1)
        {
            return Err(FlowError::NonCanonicalResidue);
        }
    }

    // 1. Delta public-key update: b_{e+1} = b_e + sum_{j in Enter} b_j - sum_{k in Exit} b_k
    let mut new_b_agg = prev_key.b_agg.clone();
    for deal in entering_deals {
        for r in 0..FLOW_RANK {
            new_b_agg[r] = crt_poly_add(&new_b_agg[r], &deal.announcement.v3s_cert.b_dealer_ntt[r]);
        }
    }
    for &k_old in exiting_old_seats {
        let b_exit = &prev_dealer_b[usize::from(k_old)];
        for r in 0..FLOW_RANK {
            new_b_agg[r] = crt_poly_sub(&new_b_agg[r], &b_exit[r]);
        }
    }

    // 2. Assemble new public metadata (weights, pubkeys, dealer_b).
    let mut seat_weights = Vec::with_capacity(new_n);
    let mut seat_pubkeys = Vec::with_capacity(new_n);
    let mut new_dealer_b = Vec::with_capacity(new_n);
    for &c_old in continuing_old_seats {
        let idx = usize::from(c_old);
        seat_weights.push(prev_key.seat_weights[idx]);
        seat_pubkeys.push(prev_key.seat_pubkeys[idx]);
        new_dealer_b.push(prev_dealer_b[idx]);
    }
    for deal in entering_deals {
        seat_weights.push(deal.announcement.seat_weight);
        seat_pubkeys.push(deal.announcement.seat_pubkey);
        new_dealer_b.push(deal.announcement.v3s_cert.b_dealer_ntt);
    }

    let new_epoch_key = FlowEpochKey {
        matrix_seed: prev_key.matrix_seed,
        b_agg: new_b_agg,
        threshold_weight: new_threshold as u64,
        seat_weights,
        seat_pubkeys,
    };
    new_epoch_key.check_shape()?;

    // 3. Reconstruct per-new-seat degree-(new_threshold - 1) backup shares + refreshed Shamir share.
    let mut prss_per_seat =
        build_prss_for_epoch(new_n, new_threshold - 1, online_quorum_packets);
    let mut hint_slab_per_seat: Vec<Option<FlowHintSlabShare>> = vec![None; new_n];
    if let Some((first_log_seq, slots)) = slot_window
        && binom_bounded(new_n, new_threshold - 1, 252).is_none()
    {
        if !(1..=MOST_SLOTS).contains(&slots) || first_log_seq.checked_add(u64::from(slots)).is_none() {
            return Err(FlowError::InvalidParameters);
        }
        for pkt in online_quorum_packets {
            if pkt.slot_pad_evals.len() != new_n
                || pkt.slot_pad_evals.iter().any(|v| v.len() != slots as usize)
            {
                return Err(FlowError::InvalidParameters);
            }
            if pkt
                .slot_pad_evals
                .iter()
                .flatten()
                .flatten()
                .any(|c| c[0] >= Q0 || c[1] >= Q1)
            {
                return Err(FlowError::NonCanonicalResidue);
            }
        }
        for (new_seat, slot_out) in hint_slab_per_seat.iter_mut().enumerate() {
            let mut evals = vec![[[0u64; 2]; FLOW_DEGREE]; slots as usize];
            for pkt in online_quorum_packets {
                for (acc, pad) in evals.iter_mut().zip(&pkt.slot_pad_evals[new_seat]) {
                    *acc = crt_poly_add(acc, pad);
                }
            }
            *slot_out = Some(FlowHintSlabShare {
                first_log_seq,
                hint_evals: evals,
            });
        }
    }
    let mut new_seat_secrets = Vec::with_capacity(new_n);

    for new_seat in 0..new_n {
        // Backup share from each dealer in R_{e+1}:
        // - Dealers 0..c_len: sum over online old quorum Q of H_{c, m}(\alpha'_{new_seat})
        // - Dealers c_len..new_n: entering seat j's P_j(\alpha'_{new_seat})
        let mut backup_from_dealer_ntt = Vec::with_capacity(new_n);
        let mut s_shamir_ntt = Box::new([[[0u64; 2]; FLOW_DEGREE]; FLOW_RANK]);

        for c_idx in 0..c_len {
            let mut share_c = [[[[0u64; 2]; FLOW_DEGREE]; FLOW_RANK]; 1][0];
            for pkt in online_quorum_packets {
                let eval = &pkt.reshare_evals_ntt[c_idx][new_seat];
                for r in 0..FLOW_RANK {
                    share_c[r] = crt_poly_add(&share_c[r], &eval[r]);
                }
            }
            for r in 0..FLOW_RANK {
                s_shamir_ntt[r] = crt_poly_add(&s_shamir_ntt[r], &share_c[r]);
            }
            backup_from_dealer_ntt.push(share_c);
        }

        for deal in entering_deals {
            let share_j = deal.announcement.backup_evals_ntt[new_seat];
            for r in 0..FLOW_RANK {
                s_shamir_ntt[r] = crt_poly_add(&s_shamir_ntt[r], &share_j[r]);
            }
            backup_from_dealer_ntt.push(share_j);
        }

        // Fold proactive zero-sum refresh polynomials Z_m(\alpha'_{new_seat}) into s_shamir_ntt.
        for pkt in online_quorum_packets {
            let z_eval = &pkt.zero_sum_refresh_evals_ntt[new_seat];
            for r in 0..FLOW_RANK {
                s_shamir_ntt[r] = crt_poly_add(&s_shamir_ntt[r], &z_eval[r]);
            }
        }

        let seat_secret = if new_seat < c_len {
            let old_opt = continuing_online_secrets[new_seat];
            old_opt.map(|old_sk| FlowSeatSecret {
                releases: Default::default(),
                seat: new_seat as u16,
                num_seats: new_n as u16,
                threshold: new_threshold as u16,
                s_shamir_ntt,
                s_additive_ntt: old_sk.s_additive_ntt.clone(),
                backup_from_dealer_ntt,
                local_flood_seed: old_sk.local_flood_seed,
                prss_terms: core::mem::take(&mut prss_per_seat[new_seat]),
                hint_slab: hint_slab_per_seat[new_seat].take(),
                signing_secret: old_sk.signing_secret,
                escrow: None,
            })
        } else {
            let deal = &entering_deals[new_seat - c_len];
            Some(FlowSeatSecret {
                releases: Default::default(),
                seat: new_seat as u16,
                num_seats: new_n as u16,
                threshold: new_threshold as u16,
                s_shamir_ntt,
                s_additive_ntt: Box::new(deal.s_additive_ntt),
                backup_from_dealer_ntt,
                local_flood_seed: deal.local_flood_seed,
                prss_terms: core::mem::take(&mut prss_per_seat[new_seat]),
                hint_slab: hint_slab_per_seat[new_seat].take(),
                signing_secret: deal.signing_secret,
                escrow: None,
            })
        };
        new_seat_secrets.push(seat_secret);
    }

    Ok(HandoverOutcome {
        new_epoch_key,
        new_dealer_b,
        new_seat_secrets,
    })
}

/// Stateful pre-`ROLL` asynchronous handover coordinator collecting entering-seat deals and
/// online-quorum resharing packets before finalizing `ROLL`.
pub struct AsyncFlowHandover {
    prev_key: FlowEpochKey,
    prev_dealer_b: Vec<[CrtPoly; FLOW_RANK]>,
    continuing_old_seats: Vec<u16>,
    exiting_old_seats: Vec<u16>,
    new_threshold: usize,
    entering_deals: Vec<EnteringSeatDeal>,
    quorum_packets: Vec<ContinuingSeatResharePacket>,
    slot_window: Option<(u64, u32)>,
}

impl AsyncFlowHandover {
    /// Start staging an asynchronous pre-`ROLL` handover from `prev_key` (`prev_dealer_b`) with
    /// explicit continuing and exiting old seat partitions.
    pub fn new(
        prev_key: FlowEpochKey,
        prev_dealer_b: Vec<[CrtPoly; FLOW_RANK]>,
        continuing_old_seats: Vec<u16>,
        exiting_old_seats: Vec<u16>,
        new_threshold: usize,
    ) -> Result<Self, FlowError> {
        prev_key.check_shape()?;
        if prev_dealer_b.len() != prev_key.num_seats() {
            return Err(FlowError::InvalidParameters);
        }
        Ok(Self {
            prev_key,
            prev_dealer_b,
            continuing_old_seats,
            exiting_old_seats,
            new_threshold,
            entering_deals: Vec::new(),
            quorum_packets: Vec::new(),
            slot_window: None,
        })
    }

    /// Attach a finite `(first_log_seq, slots)` Shamir slot-pad window for `N_{e+1} > 10`.
    pub fn with_slot_window(mut self, first_log_seq: u64, slots: u32) -> Self {
        self.slot_window = Some((first_log_seq, slots));
        self
    }

    /// Post an entering seat's asynchronous V3S deal before `ROLL`.
    pub fn post_entering_deal(&mut self, deal: EnteringSeatDeal) -> Result<(), FlowError> {
        let expected_seat = (self.continuing_old_seats.len() + self.entering_deals.len()) as u16;
        let claimed_new_n = deal.announcement.backup_evals_ntt.len();
        if claimed_new_n <= usize::from(expected_seat) || claimed_new_n < self.new_threshold {
            return Err(FlowError::InvalidParameters);
        }
        deal.verify_complete(
            &self.prev_key.matrix_seed,
            expected_seat,
            claimed_new_n,
            self.new_threshold,
        )?;
        self.entering_deals.push(deal);
        Ok(())
    }

    /// Post an online old seat's resharing + zero-sum refresh packet before `ROLL`.
    pub fn post_reshare_packet(
        &mut self,
        packet: ContinuingSeatResharePacket,
    ) -> Result<(), FlowError> {
        if self
            .quorum_packets
            .iter()
            .any(|p| p.from_old_seat == packet.from_old_seat)
        {
            return Err(FlowError::DuplicateSeat(packet.from_old_seat));
        }
        self.quorum_packets.push(packet);
        Ok(())
    }

    /// Finalize `ROLL` once entering deals and `t_old` resharing packets have arrived.
    pub fn finalize_roll(
        self,
        continuing_online_secrets: &[Option<&FlowSeatSecret>],
    ) -> Result<HandoverOutcome, FlowError> {
        apply_epoch_handover_with_window(
            &self.prev_key,
            &self.prev_dealer_b,
            &self.continuing_old_seats,
            &self.exiting_old_seats,
            &self.entering_deals,
            &self.quorum_packets,
            self.new_threshold,
            continuing_online_secrets,
            self.slot_window,
        )
    }
}

// ============================================================================
// 4. Unit Tests & Lean-Rust KATs
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use crate::solana_squared::flow_curve::{
        FlowKeyDeal, FlowSide, reconstruct_excess_demand,
        reconstruct_excess_demand_quorum_folded, sum_flow_batch,
    };

    #[test]
    fn zero_alloc_permuted_dot_matches_expanded_venue_matrix() {
        assert_eq!(galois_ntt_perm_table(2), Err(FlowError::InvalidParameters));
        let matrix_seed = [0x42; 32];
        let base_a = expand_flow_matrix_ntt(&matrix_seed);
        let mut r_hat = zero_crt_vec();
        for j in 0..FLOW_RANK {
            let r_raw = sample_short_poly(b"ssq/flow-curve/r_o/v1", &[0x99; 32], j as u16);
            r_hat[j] = crt_ntt256(&signed_poly_to_crt(&r_raw));
        }

        for &v_idx in &[0u8, 1, 7, 15, 63, 127] {
            let exp = galois_exp_pow5(v_idx);
            let perm = galois_ntt_perm_table(exp).unwrap();
            let expanded = expand_venue_matrix_ntt(&matrix_seed, exp).unwrap();

            for i in 0..FLOW_RANK {
                let mut fast_acc = [[0u64; 2]; FLOW_DEGREE];
                let mut ref_acc = [[0u64; 2]; FLOW_DEGREE];
                for j in 0..FLOW_RANK {
                    crt_ntt_pointwise_mul_acc_permuted(
                        &mut fast_acc,
                        &base_a[i][j],
                        &perm,
                        &r_hat[j],
                    );
                    crt_ntt_pointwise_mul_acc(&mut ref_acc, &expanded[i][j], &r_hat[j]);
                }
                assert_eq!(fast_acc, ref_acc);
            }
        }
    }

    const PAYEE: FlowPayee = FlowPayee {
        money_owner: [0x71; 32],
        goods_owner: [0x72; 32],
        salt: [0x73; 24],
    };

    fn make_escrow_note(
        venue_id: [u8; 32],
        spec: FlowOrderSpec,
        collateral_per_lot: u64,
        amount: u64,
        seed: u8,
    ) -> DrgPool5Note {
        DrgPool5Note {
            asset_id: [0x11; 32],
            amount,
            owner_root: [seed; 32],
            app_tag: flow_escrow_app_tag(&venue_id, &flow_terms(&spec, &PAYEE), collateral_per_lot),
            salt: [seed ^ 0x5a; 24],
        }
    }

    fn negacyclic_mul_crt(a: &CrtPoly, b: &CrtPoly) -> CrtPoly {
        let mut out = [[0u64; 2]; FLOW_DEGREE];
        for i in 0..FLOW_DEGREE {
            for j in 0..FLOW_DEGREE {
                let p0 = mul_mod(a[i][0], b[j][0], Q0);
                let p1 = mul_mod(a[i][1], b[j][1], Q1);
                if i + j < FLOW_DEGREE {
                    out[i + j][0] = add_mod(out[i + j][0], p0, Q0);
                    out[i + j][1] = add_mod(out[i + j][1], p1, Q1);
                } else {
                    let idx = i + j - FLOW_DEGREE;
                    out[idx][0] = sub_mod(out[idx][0], p0, Q0);
                    out[idx][1] = sub_mod(out[idx][1], p1, Q1);
                }
            }
        }
        out
    }

    #[test]
    fn galois_automorphism_homomorphism_norm_and_ntt_intertwining_kat() {
        // 1. Exact KAT pinned in Lean `PanZk.Pool.FlowSilentHandover.rust_galois_kat_agreement`.
        assert_eq!(galois_exp_pow5(0), 1);
        assert_eq!(galois_exp_pow5(1), 5);
        assert_eq!(galois_exp_pow5(2), 25);
        assert_eq!(galois_exp_pow5(3), 125);
        assert_eq!(galois_exp_pow5(4), 113);
        assert_eq!(galois_inv_512(5), 205);
        assert_eq!(galois_inv_512(25), 41);
        assert_eq!(galois_ntt_slot(0, 5), 64);
        assert_eq!(galois_ntt_slot(1, 5), 65);

        // 2. Every odd k < 512 has exact inverse mod 512, and even k is refused.
        assert_eq!(
            galois_automorphism_rq(&[[0; 2]; FLOW_DEGREE], 2),
            Err(FlowError::InvalidParameters)
        );
        for m in 0..256u16 {
            let k = 2 * m + 1;
            let ki = galois_inv_512(k);
            assert_eq!(((k as u32) * (ki as u32)) & 511, 1);
            assert_eq!(galois_inv_512(ki), k);
        }

        // 3. 128 pairwise-distinct exponents 5^v mod 512.
        let distinct: BTreeSet<u16> = (0..128u8).map(galois_exp_pow5).collect();
        assert_eq!(distinct.len(), 128);

        // 4. Ring automorphism + exact NTT intertwining across ALL 128 exponents 5^v mod 512!
        let mut a = [[0u64; 2]; FLOW_DEGREE];
        let mut b = [[0u64; 2]; FLOW_DEGREE];
        let mut e_short = [0i64; FLOW_DEGREE];
        for i in 0..FLOW_DEGREE {
            let iu = i as u64;
            a[i] = [(17 * iu * iu + 5 * iu + 3) % Q0, (29 * iu + 7) % Q1];
            b[i] = [(31 * iu + 11) % Q0, (13 * iu * iu + 2) % Q1];
            e_short[i] = ((i % 9) as i64) - 4; // in [-4, 4]
        }
        let a_plus_b = crt_poly_add(&a, &b);
        let a_mul_b = negacyclic_mul_crt(&a, &b);
        let a_hat = crt_ntt256(&a);
        let orig_linf = e_short.iter().map(|v| v.unsigned_abs()).max().unwrap();
        let orig_l2: i128 = e_short.iter().map(|&v| (v as i128) * (v as i128)).sum();

        for v in 0..128u8 {
            let k = galois_exp_pow5(v);
            let sa = galois_automorphism_rq(&a, k).unwrap();
            let sb = galois_automorphism_rq(&b, k).unwrap();
            assert_eq!(
                galois_automorphism_rq(&a_plus_b, k).unwrap(),
                crt_poly_add(&sa, &sb)
            );
            // Exact NTT intertwining: NTT(σ_k(a)) == π_k(NTT(a))
            assert_eq!(crt_ntt256(&sa), galois_automorphism_ntt(&a_hat, k).unwrap());
            // Exact inverse: σ_{k^-1}(σ_k(a)) == a
            assert_eq!(galois_automorphism_rq(&sa, galois_inv_512(k)).unwrap(), a);
            // Exact norm preservation on signed polynomials
            let se = galois_automorphism_int(&e_short, k).unwrap();
            assert_eq!(se.iter().map(|x| x.unsigned_abs()).max().unwrap(), orig_linf);
            assert_eq!(
                se.iter().map(|&x| (x as i128) * (x as i128)).sum::<i128>(),
                orig_l2
            );
            // Check exact negacyclic multiplication homomorphism on a sample of exponents
            if v < 16 {
                assert_eq!(
                    galois_automorphism_rq(&a_mul_b, k).unwrap(),
                    negacyclic_mul_crt(&sa, &sb)
                );
            }
        }
    }

    #[test]
    fn sixteen_distinct_venues_single_dealing_zero_extra_rounds() {
        // ONE standing epoch dealing (N = 7, t = 5, 0 extra dealing rounds across 16 venues!)
        let deal = FlowKeyDeal::deal_seeded([0x55; 32], 7, 5, 0, 0).unwrap();

        let mut derived_b_set = BTreeSet::new();
        for v_idx in 0..16u8 {
            let mut venue_id = [0u8; 32];
            venue_id[0] = v_idx + 1;
            venue_id[31] = 0xE0 ^ v_idx;
            let exp = galois_exp_pow5(v_idx);
            let venue_key = deal
                .epoch_key
                .derive_venue_key_with_exp(venue_id, exp)
                .unwrap();
            assert!(
                derived_b_set.insert(venue_key.epoch_key.b_agg[0][0]),
                "each of the 16 venues must derive a distinct public key"
            );

            let buy_spec = FlowOrderSpec {
                side: FlowSide::Buy,
                lot_qty: 200 + 37 * u64::from(v_idx),
                limit_tick: 40 + (v_idx * 3) % 80,
            };
            let sell_spec = FlowOrderSpec {
                side: FlowSide::Sell,
                lot_qty: 150 + 29 * u64::from(v_idx),
                limit_tick: 20 + (v_idx * 5) % 80,
            };

            let buy_note = make_escrow_note(venue_id, buy_spec, 10, buy_spec.lot_qty * 10, v_idx);
            let sell_note =
                make_escrow_note(venue_id, sell_spec, 10, sell_spec.lot_qty * 10, 128 + v_idx);
            let (ct_buy, wit_buy) = venue_key
                .encrypt_limit_order(buy_spec, 10, buy_note, PAYEE, &[v_idx + 1; 32])
                .unwrap();
            let (ct_sell, wit_sell) = venue_key
                .encrypt_limit_order(sell_spec, 10, sell_note, PAYEE, &[v_idx + 65; 32])
                .unwrap();

            venue_key.verify_order_ntt_relation(&ct_buy, &wit_buy).unwrap();
            venue_key
                .verify_order_ntt_relation(&ct_sell, &wit_sell)
                .unwrap();

            // Cross-venue isolation: ciphertext encrypted for venue v_idx != 0 fails under venue 0's key!
            if v_idx > 0 {
                let wrong_key = deal
                    .epoch_key
                    .derive_venue_key_with_exp(venue_id, galois_exp_pow5(0))
                    .unwrap();
                assert_eq!(
                    wrong_key.verify_order_ntt_relation(&ct_buy, &wit_buy),
                    Err(FlowError::NttRelationFailed)
                );
            }

            let agg = sum_flow_batch(&[ct_buy, ct_sell]);
            let log_seq = 1_000 + u64::from(v_idx);
            // Any 5-of-7 seats derive their venue secrets locally with 0 interaction and decrypt!
            let active_seats = [0usize, 1, 3, 5, 6];
            let shares: Vec<_> = active_seats
                .iter()
                .map(|&idx| {
                    let sk_v = deal.seat_secrets[idx]
                        .derive_venue_secret_with_exp(exp)
                        .unwrap();
                    sk_v.partial_decrypt(&agg, log_seq).unwrap()
                })
                .collect();
            let curve = reconstruct_excess_demand(&venue_key.epoch_key, &agg, log_seq, &shares)
                .unwrap();

            assert_eq!(
                curve.buy_demand_by_tick[usize::from(buy_spec.limit_tick)],
                buy_spec.lot_qty
            );
            assert_eq!(
                curve.buy_demand_by_tick[usize::from(buy_spec.limit_tick) + 1],
                0
            );
            assert_eq!(
                curve.sell_supply_by_tick[usize::from(sell_spec.limit_tick)],
                sell_spec.lot_qty
            );
            assert_eq!(
                curve.sell_supply_by_tick[usize::from(sell_spec.limit_tick) - 1],
                0
            );
        }
    }

    #[test]
    fn epoch_handover_n7_to_n9_four_venues_offline_continuing_seats_and_zero_sum_refresh() {
        // Epoch 0: N = 7, t = 5 (f_0 = 2).
        let deal0 = FlowKeyDeal::deal_seeded([0xA0; 32], 7, 5, 0, 0).unwrap();
        let prev_dealer_b: Vec<[CrtPoly; FLOW_RANK]> = deal0
            .v3s_certs
            .iter()
            .map(|c| c.b_dealer_ntt)
            .collect();

        // Roster turnover N = 7 -> N = 9 (t_1 = 7, f_1 = 2):
        // - Continuing seats C = [0, 1, 2, 3, 4] (5 continuing)
        // - Exiting seats X = [5, 6] (2 exiting)
        // - Entering seats E = 4 new seats (new indices 5, 6, 7, 8)
        // - OFFLINE CONTINUING SEATS: seats 0 and 1 (f_0 = 2 continuing seats!) are COMPLETELY OFFLINE
        //   during BOTH pre-ROLL handover AND epoch-1 batch-0 clearing!
        let continuing_old = vec![0u16, 1, 2, 3, 4];
        let exiting_old = vec![5u16, 6];
        let online_old_quorum = vec![2u16, 3, 4, 5, 6]; // t_0 = 5 online old seats
        let new_n = 9usize;
        let new_t = 7usize;

        let mut handover = AsyncFlowHandover::new(
            deal0.epoch_key.clone(),
            prev_dealer_b.clone(),
            continuing_old.clone(),
            exiting_old.clone(),
            new_t,
        )
        .unwrap();

        // 4 entering seats asynchronously deal & post before ROLL.
        let mut entering_b_sum = [[[[0u64; 2]; FLOW_DEGREE]; FLOW_RANK]; 1][0];
        for offset in 0..4u16 {
            let new_seat = (continuing_old.len() as u16) + offset;
            let deal_e = SeatDeltaAnnouncement::deal_entering_seat(
                &deal0.epoch_key.matrix_seed,
                [0xB0 + offset as u8; 32],
                new_seat,
                new_n,
                new_t,
                1,
            )
            .unwrap();
            for r in 0..FLOW_RANK {
                entering_b_sum[r] = crt_poly_add(
                    &entering_b_sum[r],
                    &deal_e.announcement.v3s_cert.b_dealer_ntt[r],
                );
            }
            handover.post_entering_deal(deal_e).unwrap();
        }

        // Only the 5 online old seats [2, 3, 4, 5, 6] emit resharing + zero-sum refresh packets!
        // Offline continuing seats 0 and 1 emit NOTHING!
        for &m in &online_old_quorum {
            let pkt = ContinuingSeatResharePacket::build(
                &deal0.seat_secrets[usize::from(m)],
                &online_old_quorum,
                &continuing_old,
                new_n,
                new_t,
                [0xC0 + m as u8; 32],
            )
            .unwrap();
            handover.post_reshare_packet(pkt).unwrap();
        }

        // Continuing seats 0 and 1 stay None (offline across ROLL!).
        let continuing_online_secrets: Vec<Option<&FlowSeatSecret>> = vec![
            None,
            None,
            Some(&deal0.seat_secrets[2]),
            Some(&deal0.seat_secrets[3]),
            Some(&deal0.seat_secrets[4]),
        ];
        let mut outcome = handover.finalize_roll(&continuing_online_secrets).unwrap();

        // Verify exact delta public-key homomorphism:
        // b_1 == sum_{c in C} b_c + sum_{j in E} b_j == b_0 + sum E - sum X!
        let mut direct_b1 = entering_b_sum;
        for &c_old in &continuing_old {
            for r in 0..FLOW_RANK {
                direct_b1[r] = crt_poly_add(&direct_b1[r], &prev_dealer_b[usize::from(c_old)][r]);
            }
        }
        assert_eq!(*outcome.new_epoch_key.b_agg, direct_b1);
        assert_eq!(outcome.new_epoch_key.num_seats(), 9);
        assert_eq!(outcome.new_epoch_key.threshold_weight, 7);
        assert!(outcome.new_seat_secrets[0].is_none());
        assert!(outcome.new_seat_secrets[1].is_none());

        // Also test standalone proactive zero-sum share refresh on the 7 online seats of Epoch 1:
        let mut online_e1_secrets: Vec<FlowSeatSecret> = outcome
            .new_seat_secrets
            .drain(..)
            .flatten()
            .collect();
        assert_eq!(online_e1_secrets.len(), 7);
        let before_refresh_share = online_e1_secrets[0].s_shamir_ntt.clone();
        let z_pkt = deal_zero_sum_refresh(0, new_n, new_t, [0xD7; 32]).unwrap();
        apply_zero_sum_refresh(&mut online_e1_secrets, &[z_pkt]).unwrap();
        assert_ne!(
            online_e1_secrets[0].s_shamir_ntt, before_refresh_share,
            "proactive zero-sum refresh must re-randomize individual Shamir shares"
        );

        // 4 concurrent venues clear IDENTICAL AggregateExcessDemand curves across Epoch 0 (N=7)
        // and Epoch 1 batch 0 (N=9, with 2 continuing seats still offline!), using BOTH
        // non-interactive `partial_decrypt` AND `partial_decrypt_for_quorum`!
        let venues: [[u8; 32]; 4] = [
            [0x11; 32],
            [0x22; 32],
            [0x33; 32],
            [0x44; 32],
        ];
        let venue_orders: [(FlowOrderSpec, FlowOrderSpec); 4] = [
            (
                FlowOrderSpec { side: FlowSide::Buy, lot_qty: 500, limit_tick: 60 },
                FlowOrderSpec { side: FlowSide::Sell, lot_qty: 320, limit_tick: 45 },
            ),
            (
                FlowOrderSpec { side: FlowSide::Buy, lot_qty: 1_250, limit_tick: 95 },
                FlowOrderSpec { side: FlowSide::Sell, lot_qty: 880, limit_tick: 30 },
            ),
            (
                FlowOrderSpec { side: FlowSide::Buy, lot_qty: 777, limit_tick: 72 },
                FlowOrderSpec { side: FlowSide::Sell, lot_qty: 999, limit_tick: 55 },
            ),
            (
                FlowOrderSpec { side: FlowSide::Buy, lot_qty: 410, limit_tick: 110 },
                FlowOrderSpec { side: FlowSide::Sell, lot_qty: 640, limit_tick: 18 },
            ),
        ];

        let e1_quorum_ids: Vec<u16> = online_e1_secrets.iter().map(|s| s.seat).collect();
        assert_eq!(e1_quorum_ids, vec![2, 3, 4, 5, 6, 7, 8]);

        for (v_i, (&venue_id, &(buy_spec, sell_spec))) in
            venues.iter().zip(venue_orders.iter()).enumerate()
        {
            // Derive venue keys via `derive_venue_flow_key` / `FlowEpochKey::derive_venue_key`!
            let vkey0 = derive_venue_flow_key(&deal0.epoch_key, &venue_id);
            let vkey1 = outcome.new_epoch_key.derive_venue_key(&venue_id);
            assert_eq!(vkey0.galois_exp, vkey1.galois_exp);

            let buy_note = make_escrow_note(venue_id, buy_spec, 5, buy_spec.lot_qty * 5, v_i as u8);
            let sell_note =
                make_escrow_note(venue_id, sell_spec, 5, sell_spec.lot_qty * 5, 10 + v_i as u8);

            // Epoch 0 clearing on venue_id
            let (ct0_b, wit0_b) = vkey0
                .encrypt_limit_order(buy_spec, 5, buy_note.clone(), PAYEE, &[0x10 + v_i as u8; 32])
                .unwrap();
            let (ct0_s, wit0_s) = vkey0
                .encrypt_limit_order(sell_spec, 5, sell_note.clone(), PAYEE, &[0x20 + v_i as u8; 32])
                .unwrap();
            vkey0.verify_order_ntt_relation(&ct0_b, &wit0_b).unwrap();
            vkey0.verify_order_ntt_relation(&ct0_s, &wit0_s).unwrap();
            let agg0 = sum_flow_batch(&[ct0_b, ct0_s]);
            let shares0: Vec<_> = deal0.seat_secrets[..5]
                .iter()
                .map(|sk| derive_venue_seat_share(sk, &venue_id).partial_decrypt(&agg0, 0).unwrap())
                .collect();
            let curve0 =
                reconstruct_excess_demand(&vkey0.epoch_key, &agg0, 0, &shares0).unwrap();

            // Epoch 1 batch-0 clearing on venue_id with continuing seats 0 & 1 STILL OFFLINE!
            let (ct1_b, wit1_b) = vkey1
                .encrypt_limit_order(buy_spec, 5, buy_note, PAYEE, &[0x30 + v_i as u8; 32])
                .unwrap();
            let (ct1_s, wit1_s) = vkey1
                .encrypt_limit_order(sell_spec, 5, sell_note, PAYEE, &[0x40 + v_i as u8; 32])
                .unwrap();
            vkey1.verify_order_ntt_relation(&ct1_b, &wit1_b).unwrap();
            vkey1.verify_order_ntt_relation(&ct1_s, &wit1_s).unwrap();
            let agg1 = sum_flow_batch(&[ct1_b, ct1_s]);

            // (a) Non-interactive PRSS partial_decrypt with only the 7 online seats (2..=8)
            let shares1: Vec<_> = online_e1_secrets
                .iter()
                .map(|sk| sk.derive_venue_secret(&venue_id).partial_decrypt(&agg1, 0).unwrap())
                .collect();

            // Colluding 2f_1 = 6 seats refused!
            assert!(matches!(
                reconstruct_excess_demand(&vkey1.epoch_key, &agg1, 0, &shares1[..6]),
                Err(FlowError::InsufficientQuorumWeight { got: 6, need: 7 })
            ));

            let curve1_prss =
                reconstruct_excess_demand(&vkey1.epoch_key, &agg1, 0, &shares1).unwrap();
            assert_eq!(curve1_prss, curve0);

            // (b) Quorum-folded backup recovery (works at any N up to 2,048!)
            let q_shares1: Vec<_> = online_e1_secrets
                .iter()
                .map(|sk| {
                    sk.derive_venue_secret(&venue_id)
                        .partial_decrypt_for_quorum(&agg1, 1, &e1_quorum_ids)
                        .unwrap()
                })
                .collect();
            let curve1_q = reconstruct_excess_demand_quorum_folded(
                &vkey1.epoch_key,
                &agg1,
                1,
                &q_shares1,
            )
            .unwrap();
            assert_eq!(curve1_q.buy_demand_by_tick, curve0.buy_demand_by_tick);
            assert_eq!(curve1_q.sell_supply_by_tick, curve0.sell_supply_by_tick);
        }
    }

    #[test]
    fn rogue_cancellation_key_and_mismatched_backup_evals_are_rejected_in_handover() {
        // Epoch 0: N = 4, t = 3 (f = 1). Seat 3 exits, seats [0, 1, 2] continue, and new seat 3 enters (new_n = 4, new_t = 3).
        let deal0 = FlowKeyDeal::deal_seeded([0x61; 32], 4, 3, 0, 0).unwrap();
        let prev_dealer_b: Vec<[CrtPoly; FLOW_RANK]> =
            deal0.v3s_certs.iter().map(|c| c.b_dealer_ntt).collect();
        let continuing_old = vec![0u16, 1, 2];
        let exiting_old = vec![3u16];
        let online_quorum = vec![0u16, 1, 2];
        let new_n = 4usize;
        let new_t = 3usize;

        let honest_enter = SeatDeltaAnnouncement::deal_entering_seat(
            &deal0.epoch_key.matrix_seed,
            [0xE1; 32],
            3,
            new_n,
            new_t,
            1,
        )
        .unwrap();
        let packets: Vec<ContinuingSeatResharePacket> = online_quorum
            .iter()
            .map(|&m| {
                ContinuingSeatResharePacket::build(
                    &deal0.seat_secrets[usize::from(m)],
                    &online_quorum,
                    &continuing_old,
                    new_n,
                    new_t,
                    [0xD0 + m as u8; 32],
                )
                .unwrap()
            })
            .collect();
        let cont_secrets: Vec<Option<&FlowSeatSecret>> = vec![
            Some(&deal0.seat_secrets[0]),
            Some(&deal0.seat_secrets[1]),
            Some(&deal0.seat_secrets[2]),
        ];

        // 1. Rogue cancellation attack: b_rogue = b^* - b_0 + b_exit (which previously passed
        // tautological `valid_public(&ann.v3s_cert.b_dealer_ntt)` with `projection_v0 = [1, 0, ...]`).
        let mut rogue_deal = honest_enter.clone();
        for r in 0..FLOW_RANK {
            let b_star_minus_b0 = crt_poly_sub(
                &honest_enter.announcement.v3s_cert.b_dealer_ntt[r],
                &deal0.epoch_key.b_agg[r],
            );
            rogue_deal.announcement.v3s_cert.b_dealer_ntt[r] =
                crt_poly_add(&b_star_minus_b0, &prev_dealer_b[3][r]);
        }
        rogue_deal.announcement.v3s_cert.projection_v0 = [0i64; 64];
        rogue_deal.announcement.v3s_cert.projection_v0[0] = 1;
        // Confirm the legacy tautological check alone would have passed:
        assert!(
            rogue_deal
                .announcement
                .v3s_cert
                .valid_public(&rogue_deal.announcement.v3s_cert.b_dealer_ntt)
        );
        // Both AsyncFlowHandover::post_entering_deal and apply_epoch_handover MUST reject!
        let mut h1 = AsyncFlowHandover::new(
            deal0.epoch_key.clone(),
            prev_dealer_b.clone(),
            continuing_old.clone(),
            exiting_old.clone(),
            new_t,
        )
        .unwrap();
        assert_eq!(
            h1.post_entering_deal(rogue_deal.clone()),
            Err(FlowError::InvalidParameters)
        );
        assert_eq!(
            apply_epoch_handover(
                &deal0.epoch_key,
                &prev_dealer_b,
                &continuing_old,
                &exiting_old,
                &[rogue_deal],
                &packets,
                new_t,
                &cont_secrets,
            )
            .err(),
            Some(FlowError::InvalidParameters)
        );

        // 2. Poisoned/diverging backup_evals_ntt attack: valid `b_dealer_ntt` and degree-0 PoK,
        // while zeroing or perturbing `backup_evals_ntt` so `S(0) != s_{new}`.
        let mut poisoned_backup = honest_enter.clone();
        poisoned_backup.announcement.backup_evals_ntt[0][0][0][0] =
            add_mod(poisoned_backup.announcement.backup_evals_ntt[0][0][0][0], 1, Q0);
        let mut h2 = AsyncFlowHandover::new(
            deal0.epoch_key.clone(),
            prev_dealer_b.clone(),
            continuing_old.clone(),
            exiting_old.clone(),
            new_t,
        )
        .unwrap();
        assert_eq!(
            h2.post_entering_deal(poisoned_backup.clone()),
            Err(FlowError::InconsistentShareCodeword)
        );
        assert_eq!(
            apply_epoch_handover(
                &deal0.epoch_key,
                &prev_dealer_b,
                &continuing_old,
                &exiting_old,
                &[poisoned_backup],
                &packets,
                new_t,
                &cont_secrets,
            )
            .err(),
            Some(FlowError::InconsistentShareCodeword)
        );

        // 3. Degree-inflation attack: extra share at seat >= t deviates from degree-(t-1) polynomial.
        let mut degree_inflated = honest_enter.clone();
        degree_inflated.announcement.backup_evals_ntt[3][0][0][0] =
            add_mod(degree_inflated.announcement.backup_evals_ntt[3][0][0][0], 1, Q0);
        assert_eq!(
            degree_inflated.verify_complete(&deal0.epoch_key.matrix_seed, 3, new_n, new_t),
            Err(FlowError::InconsistentShareCodeword)
        );

        // 4. Honest entering deal still passes both checks and finalizes cleanly.
        assert!(
            apply_epoch_handover(
                &deal0.epoch_key,
                &prev_dealer_b,
                &continuing_old,
                &exiting_old,
                &[honest_enter],
                &packets,
                new_t,
                &cont_secrets,
            )
            .is_ok()
        );
    }
}
