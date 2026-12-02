//! 3-Custodian Rotating-Dealer `DPF`-Shifted Taylor Splines with `B61Ext5` SPDZ Linear MACs.
//!
//! ## Model
//! Three custodians and a MAC preprocessor `P` ([`SpdzLayerContext`]), which holds the MAC key and is trusted;
//! at most one custodian is corrupt. Privacy is argued for a semi-honest corrupt custodian. For integrity, the
//! gate's key dealer `c` (a custodian) may deviate: the checks of [`crate::mask_bind`] bind its keys to its
//! authenticated mask, under the assumptions listed there.
//! - Role rotation per gate `g`: `(Dealer = c, EvalA = (c+1)%3, EvalB = (c+2)%3)`.
//! - Dealer `c` sends `u_c = x_c + r_c (mod 2^32)` ONE-WAY to `EvalA` and `EvalB`.
//! - `EvalA` and `EvalB` exchange `u_A, u_B` ONLY with each other, never back to Dealer `c`.
//! - All correlated randomness comes from counters reserved on the context's [`crate::prg::DealerPrg`], so two
//!   layers evaluated on one context never share a stream. In-process the streams are one PRG; by party:
//!   `c` chooses the masks and the `DPF` root seeds (and, only under [`FaultInjection::legacy_scalar_output`], the
//!   old scalar output's `r_low` shares and 2PC triples); `P` deals the blinding pads, every authenticated value,
//!   the Beaver triples and square tuples of [`crate::mask_bind`] and the one-hot check tuples.
//! - Every zero check is final only after [`SpdzLayerContext::verify_layer_batch`]; a caller that skips it does
//!   not get the wire binding.
//!
//! ## What the MACs bind
//! The dealer authenticates only values it sampled (`r_p + s_p`, and uniform `rho`s). Each wire's input share
//! `x_p` and carry bit are authenticated by the owner broadcasting `v - rho` against a dealer-authenticated
//! `[rho]` (see [`crate::spdz`]); no code in this module can read the MAC key. Each wire contributes the
//! zero-check `[x_p] + [r_p + s_p] - 2^ring [carry_p] - (u_p + s_p)`, which opens to zero iff the
//! broadcast `u_p` equals `x_p + r_p mod 2^ring` for the `x_p` the owner committed to. One batched
//! Fiat–Shamir `B61Ext5` check per layer covers all gates.
//!
//! ## What the one-hot check binds
//! Every gate's reconstructed `DPF` output `u = DPF_a + DPF_b` must be a unit vector `e_alpha`. The evaluator pair
//! checks `rho (A_0^2 - B_0 + nu (C_0 - 1)) = 0` on shares ([`scalar_one_hot_residual`]), the payload-`1` case of
//! the check in [`crate::vec_spline3pc`], with `chi, nu, rho` hashed from the pair's seed (which the dealer never
//! sees) and both keys' correction words, and one residual opened per layer. A unit-sum test `sum_i u_i == 1`
//! alone accepts `(1 - delta) e_alpha + delta e_{alpha + 1}`
//! (`scalar_blended_key_passes_unit_sum_fails_one_hot`). The one-hot check alone does not prove
//! `alpha = -r_top`: a key at any other index is also a unit vector and passes it.
//!
//! ## What the mask-binding check binds
//! The position, through [`crate::mask_bind`] (which states the parties, the steps and the assumptions). The key
//! dealer's mask parts enter as authenticated inputs and the wire zero-checks use exactly those `[r_p]`; the dealer
//! inputs the bits of `r_a + r_b + r_c`, which are square-checked and tied to the authenticated sum, and
//! `W = omega^{-r_top}` is computed from them inside the MPC. Each evaluator inputs
//! `A_p = sum_i omega^i u_{p,i}` from its own `EvalFull` output and `[A_a] + [A_b] - [W]` is a zero check. All of
//! it goes through the layer's batched MAC check. For `u = e_alpha` the binding check holds iff
//! `alpha = -r_top (mod K)` (`mask_bound_key` in `lean/Hfhss/MaskBinding.lean`).
//!
//! An earlier version (commit 302a43b) bound the key to a `W` the key dealer dealt from its own stream, so a
//! corrupt dealer could shift the key and `W` together and pass; that is
//! `a_shifted_key_with_matching_bits_passes_dealer_w_fails_tie` in `tests/mask_binding.rs`, with
//! [`FaultInjection::legacy_dealer_w`] reproducing the old design.
//!
//! The output polynomial of the scalar gates is evaluated inside the same MPC (step 6 of [`crate::mask_bind`]):
//! `[r_low]` from the tied bits, the evaluators' coefficient shares as authenticated inputs, the MAC preprocessor's
//! Beaver triples. Before that the key dealer dealt the `r_low` shares and 2PC triples unchecked; that construction
//! is kept as [`FaultInjection::legacy_scalar_output`] for the controls `scalar_r_low_old_accepts_new_rejects` and
//! `output_triple_old_accepts_new_rejects`. "Accepted" means the layer function returned `Ok` and
//! [`SpdzLayerContext::verify_layer_batch`] passed.
//!
//! ## PRGs
//! The DPF GGM tree expands seeds with `TurboSHAKE128` ([`crate::dpf`]); every dealer stream and the
//! Fiat–Shamir challenge use `TurboSHAKE256` ([`crate::turboshake`]).

use crate::dpf::{dpf_eval_full_into, dpf_gen, DpfKey};
use crate::field61::{
    fp61_add, fp61_dot_lazy, fp61_dot_rot, fp61_mul, fp61_neg, fp61_reduce_u64, fp61_root_of_unity, fp61_sub, AuthShare3, B61Ext5, P61,
};
use crate::mask_bind::{bind_finish, bind_prepare, BindFlags, BindPrep, BindSpec};
use crate::prg::DrawRange;
use crate::tables::{SplineTable4096, BUCKET_BITS, FRAC_BITS, K_BUCKETS};
use crate::turboshake::turboshake256;
use crate::vec_spline3pc::{check_open_share, check_tuple_shares, check_z_share, GateCoeffs, SketchShare};

pub use crate::spdz::SpdzLayerContext;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SplineError {
    DealerBroadcastMismatch { gate: usize },
    SpdzMacCheckFailed { residual: B61Ext5, opened_sum: B61Ext5 },
    ResidualCommitmentMismatch { party: usize },
    /// The one-hot check (scalar gates here, vector payloads in [`crate::vec_spline3pc`]) opened a non-zero
    /// batched residual.
    OneHotCheckFailed { gates: usize, residual: u64 },
    /// A square check `b^2 = b` of [`crate::mask_bind`] opened non-zero: a claimed mask bit or carry is not a bit.
    BitCheckFailed { gate: usize },
    /// The linear tie `sum_i 2^i b_i + 2^R w = r_a + r_b + r_c` opened non-zero: the bits are not those of the
    /// authenticated mask.
    MaskTieFailed { gate: usize },
    /// The binding zero check `A - W` opened non-zero: the key is not at `-r_top (mod K)` for the authenticated
    /// mask, or (vector gates) its payload is not `r_low^m`.
    MaskBindingFailed { gate: usize },
}

/// Structural view observed by Dealer `c` during gate execution: contains ONLY blinded `pub_a, pub_b`
/// (`u_a + s_a mod p61`, `u_b + s_b mod p61`), NEVER `u_a`, `u_b`, or `hat_x`!
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DealerTranscriptView {
    pub blinded_pub_a: u64,
    pub blinded_pub_b: u64,
}

pub type SplineLayerResult = Result<(Vec<[u64; 3]>, Vec<DealerTranscriptView>, usize), SplineError>;

#[derive(Clone, Debug, Default)]
pub struct FaultInjection {
    pub corrupt_dpf_leaf_delta: Option<(usize, u64)>,
    pub corrupt_eval_a_u_delta: Option<(usize, u32)>,
    pub corrupt_eval_a_hide_clear: bool,
    /// Malicious dealer: `+delta` / `-delta` on two slots of `alpha`'s leaf block of payload component 0 (unit sum kept).
    pub blend_adjacent_leaf_delta: Option<(usize, u64)>,
    /// Malicious dealer (scalar gates): deal `beta e_alpha` instead of `e_alpha` at gate `g` (`beta = 0`: the zero
    /// vector, which only the `nu (C_0 - 1)` term of the one-hot check catches).
    pub dpf_beta: Option<(usize, u64)>,
    /// Malicious key dealer: generate gate `g`'s key at `alpha + j (mod K)` instead of `alpha = -r_top`. The pair
    /// still reconstructs a unit vector, so the unit-sum and one-hot checks both pass; the lookup reads row `j`
    /// buckets away from the right one.
    pub shift_alpha: Option<(usize, usize)>,
    /// Malicious key dealer (vector gates): build gate `g`'s payload `(1, r', r'^2, ...)` from `r' = r_low + delta`
    /// instead of the mask's `r_low`, at the right `alpha`. The one-hot check passes.
    pub payload_r_low_delta: Option<(usize, u64)>,
    /// Malicious key dealer: with [`Self::shift_alpha`], input the bits of `r_full - j 2^F`, the mask the shifted
    /// key belongs to, instead of those of `r_full`.
    pub bits_follow_key: bool,
    /// Malicious key dealer: at gate `g` flip claimed bit `i` (key honest).
    pub flip_bit: Option<(usize, usize)>,
    /// Malicious key dealer: at gate `g` shift the key by `j` and input non-bit values for `b_F` and `b_0` chosen
    /// so that the linear tie holds and the computed `W` equals `omega^{alpha + j}` (vector gates: payload built
    /// from the matching `r_low`). Only the square check catches it.
    pub nonbit_shift: Option<(usize, usize)>,
    /// Corrupt custodian `c` substitutes its own input share at gate `g`: `x_c' = x_c + j 2^F` and
    /// `r_c' = r_c - j 2^F` (so `u_c` is unchanged), then deals honestly for that mask.
    pub substitute_own_share: Option<(usize, usize)>,
    /// Evaluator changes one reported table coefficient after key evaluation.
    pub coefficient_delta: Option<(usize, usize, u64)>,
    /// The design of 302a43b: the key dealer supplies `W` (here: inputs `W_m` matching the key it generated); no
    /// bits, square checks or tie.
    pub legacy_dealer_w: bool,
    /// Weakened checker: skip the binding zero check `A - W`.
    pub skip_mask_binding: bool,
    /// Weakened checker: skip the square checks of the bits and carries.
    pub skip_square_check: bool,
    /// Weakened checker: skip the linear tie.
    pub skip_mask_tie: bool,
    /// Weakened checker (scalar gates): skip the one-hot check.
    pub skip_one_hot: bool,
    /// Malicious key dealer (scalar gates): reconstruct `e_alpha + delta e_alpha - delta omega^{alpha - i} e_i` for
    /// the next slot `i` of `alpha`'s leaf block. Not a unit vector, but `sum_i omega^i u_i = omega^alpha`, so the
    /// binding check passes; only the one-hot check rejects it.
    pub blend_binding_preserving: Option<(usize, u64)>,
    /// Malicious key dealer (scalar gates), aiming at `r_low + delta` in the output polynomial. With
    /// [`Self::legacy_scalar_output`]: deal the evaluators shares of `r_low + delta` and its powers. Otherwise its
    /// only handle is the bits: input those of `r_a + r_b + r_c + delta`.
    pub scalar_r_low_delta: Option<(usize, u64)>,
    /// Malicious key dealer (scalar gates), aiming at an additive error in the output product. With
    /// [`Self::legacy_scalar_output`]: deal a 2PC Beaver triple whose product share for `b` is off by `delta`.
    /// Otherwise its only handle is its broadcast share of the first opening of the output product: off by `delta`.
    pub output_triple_delta: Option<(usize, u64)>,
    /// The scalar output of 302a43b..03962f8: the key dealer deals the `r_low` shares and the 2PC Beaver triples of
    /// the output polynomial, unchecked.
    pub legacy_scalar_output: bool,
    /// The scalar output of e86b0d7: the value shares of the authenticated `[y]`, the key dealer's included, leave
    /// the MPC without their MACs.
    pub legacy_output_shares: bool,
    /// Malicious key dealer (scalar gates): add `delta` to its share of the output. With
    /// [`Self::legacy_output_shares`]: to its value share of `[y]`. Otherwise: to its share of the re-sharing
    /// opening of `y - rho`.
    pub output_share_delta: Option<(usize, u64)>,
}

impl FaultInjection {
    /// The payload the dealer puts at `alpha` on gate `gate` (`1` unless [`Self::dpf_beta`] targets it).
    pub fn beta(&self, gate: usize) -> u64 {
        match self.dpf_beta {
            Some((g, b)) if g == gate => b,
            _ => 1,
        }
    }

    /// The index the key dealer puts the point at on gate `gate` (`alpha` unless [`Self::shift_alpha`] targets it).
    pub fn key_alpha(&self, gate: usize, alpha: usize, buckets: usize) -> usize {
        match self.shift_alpha {
            Some((g, j)) if g == gate => (alpha + j) & (buckets - 1),
            _ => alpha,
        }
    }

    /// Apply the key-side scalar faults that need `alpha` to a key pair.
    pub(crate) fn scalar_key_faults(&self, gate: usize, k_bits: usize, alpha: usize, k_a: &mut DpfKey, k_b: &mut DpfKey) {
        if let Some((g, delta)) = self.blend_binding_preserving {
            if g == gate {
                let slots = crate::dpf::DPF_LEAF_SLOTS;
                let (j0, j1) = (alpha % slots, (alpha + 1) % slots);
                let i1 = alpha - j0 + j1;
                let k = 1usize << k_bits;
                let w = fp61_root_of_unity(k_bits);
                let shift = crate::field61::fp61_pow(w, ((alpha + k - i1) % k) as u64);
                let d = fp61_reduce_u64(delta);
                k_a.leaf_cw[j0] = fp61_add(k_a.leaf_cw[j0], d);
                k_a.leaf_cw[j1] = fp61_sub(k_a.leaf_cw[j1], fp61_mul(d, shift));
                k_b.leaf_cw = k_a.leaf_cw;
            }
        }
    }

    /// Legacy scalar output: the error in the dealt 2PC triple's product share for `b` on gate `gate`.
    pub(crate) fn legacy_triple_delta(&self, gate: usize) -> u64 {
        match self.output_triple_delta {
            Some((g, d)) if g == gate && self.legacy_scalar_output => fp61_reduce_u64(d),
            _ => 0,
        }
    }

    /// The `r_low` whose shares the key dealer deals to the evaluators of a scalar gate (legacy output only).
    pub(crate) fn dealt_r_low(&self, gate: usize, r_low: u64) -> u64 {
        match self.scalar_r_low_delta {
            Some((g, d)) if g == gate && self.legacy_scalar_output => fp61_add(r_low, fp61_reduce_u64(d)),
            _ => r_low,
        }
    }

    /// Custodian `c`'s `(x_c, r_c)` on gate `gate` after [`Self::substitute_own_share`] (ring `2^ring_bits`).
    pub fn own_share(&self, gate: usize, x_c: u32, r_c: u32, frac_bits: usize, ring_bits: usize) -> (u32, u32) {
        let mask = ((1u64 << ring_bits) - 1) as u32;
        match self.substitute_own_share {
            Some((g, j)) if g == gate => {
                let d = ((j as u64) << frac_bits) as u32;
                (x_c.wrapping_add(d) & mask, r_c.wrapping_sub(d) & mask)
            }
            _ => (x_c, r_c),
        }
    }

    /// The `r_low` the key dealer builds a vector payload from on gate `gate`.
    pub fn payload_r_low(&self, gate: usize, r_low: u64) -> u64 {
        match self.payload_r_low_delta {
            Some((g, d)) if g == gate => fp61_add(r_low, fp61_reduce_u64(d)),
            _ => r_low,
        }
    }
}

/// `[omega_K^i for i < K]`, `K = 2^k_bits`, the evaluators' public weights for the mask-binding sum.
pub fn omega_powers(k_bits: usize) -> Vec<u64> {
    let w = fp61_root_of_unity(k_bits);
    let mut out = Vec::with_capacity(1 << k_bits);
    let mut x = 1u64;
    for _ in 0..1usize << k_bits {
        out.push(x);
        x = fp61_mul(x, w);
    }
    out
}

/// Per gate: output shares, dealer view, zero checks (wires and [`crate::mask_bind`]), key bytes, the pair's
/// one-hot residual `rho Z` and the mask-binding flags.
pub(crate) type GateChunkResult = Result<Vec<([u64; 3], DealerTranscriptView, Vec<AuthShare3>, usize, u64, BindFlags)>, SplineError>;

/// One wire of a gate: party `p`'s input share `x_p`, dealer mask `r_p`, broadcast `u_w`, blind `s_bl`.
#[derive(Clone, Copy)]
pub(crate) struct Wire {
    pub(crate) party: usize,
    pub(crate) x_p: u32,
    pub(crate) r_p: u32,
    pub(crate) u_w: u32,
    pub(crate) s_bl: u64,
}

/// One wire's authenticated values: the zero check, the key dealer's mask part `[r_p]` and the owner's carry.
#[derive(Clone, Copy)]
pub(crate) struct WireAuth {
    pub(crate) z: AuthShare3,
    pub(crate) r: AuthShare3,
    pub(crate) carry: AuthShare3,
}

/// Authenticated zero-check `[x_p] + [r_p] + [s_p] - 2^R [carry_p] - (u_p + s_p)` for one wire (`k` indexes the
/// wire within the layer's auth reservation). `[x_p]`, `[carry_p]` are inputs of the owner `p`, `[r_p]` an input of
/// the key dealer (each: broadcast `v - rho` against `P`'s `[rho]`), `[s_p]` a blind `P` deals. The returned `[r_p]`
/// is the one [`crate::mask_bind`] ties the claimed mask bits to.
#[inline]
pub(crate) fn wire_zero_check(ctx: &SpdzLayerContext, auth: &DrawRange, k: u64, w: Wire, source: Option<AuthShare3>, ring_bits: u32) -> WireAuth {
    let alpha_sh = ctx.alpha_shares();
    let carry = ((w.x_p as u64 + w.r_p as u64) >> ring_bits) & 1;
    let (rho_k_sh, rho_k) = ctx.dealer_auth_random(auth, b"dark-nonlin/spline/auth-carry-input", k);
    let (rho_r_sh, rho_r) = ctx.dealer_auth_random(auth, b"dark-nonlin/spline/auth-mask-input", k);
    let x_auth = source.unwrap_or_else(|| {
        let (pad, rho) = ctx.dealer_auth_random(auth, b"dark-nonlin/spline/auth-x-input", k);
        pad.add_public(fp61_sub(w.x_p as u64, rho), alpha_sh)
    });
    let k_auth = rho_k_sh.add_public(fp61_sub(carry, rho_k), alpha_sh);
    let r_auth = rho_r_sh.add_public(fp61_sub(w.r_p as u64, rho_r), alpha_sh);
    let s_auth = ctx.dealer_auth(auth, b"dark-nonlin/spline/auth-blind", k, w.s_bl);
    let pub_u = fp61_add(w.u_w as u64, w.s_bl);
    let z = x_auth.add(r_auth).add(s_auth).sub(k_auth.scale(1u64 << ring_bits)).add_public(fp61_neg(pub_u), alpha_sh);
    WireAuth { z, r: r_auth, carry: k_auth }
}

/// The three wires of a gate (in `[c, a, b]` order), with the lying-evaluator fault applied to wire `a`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn gate_wires(
    ctx: &SpdzLayerContext, auth: &DrawRange, g64: u64, source: Option<&[AuthShare3; 3]>, wires: &[Wire; 3], ring_bits: u32, a: usize, u_a_honest: u32, faults: &FaultInjection,
) -> [WireAuth; 3] {
    std::array::from_fn(|wi| {
        let w = wires[wi];
        let mut wa = wire_zero_check(ctx, auth, 3 * g64 + wi as u64, w, source.map(|s| s[w.party]), ring_bits);
        if w.party == a && faults.corrupt_eval_a_hide_clear && w.u_w != u_a_honest {
            wa.z.val[a] = fp61_add(wa.z.val[a], fp61_sub(w.u_w as u64, u_a_honest as u64));
        }
        wa
    })
}

pub(crate) fn run_gates(
    n: usize,
    ctx: &mut SpdzLayerContext,
    check_one_hot: bool,
    eval_chunk: impl Fn(&SpdzLayerContext, &DrawRange, &DrawRange, &PairSeeds, usize, usize) -> GateChunkResult + Sync,
) -> SplineLayerResult {
    if n == 0 {
        return Ok((Vec::new(), Vec::new(), 0));
    }
    let ctx_ro: &SpdzLayerContext = ctx;
    let gate_rng = ctx_ro.prg().reserve(n as u64);
    let auth_rng = ctx_ro.prg().reserve(3 * n as u64);
    let pairs = PairSeeds::draw();
    let workers = std::thread::available_parallelism().map(|p| p.get()).unwrap_or(4).min(24);
    let results: Vec<_> = if n >= 16 && workers > 1 {
        let chunk = n.div_ceil(workers);
        let f = &eval_chunk;
        let (g, a, ps) = (&gate_rng, &auth_rng, &pairs);
        std::thread::scope(|s| {
            let handles: Vec<_> = (0..n).step_by(chunk).map(|lo| s.spawn(move || f(ctx_ro, g, a, ps, lo, (lo + chunk).min(n)))).collect();
            let mut all = Vec::with_capacity(n);
            for h in handles { all.extend(h.join().unwrap()?); }
            Ok(all)
        })?
    } else {
        eval_chunk(ctx_ro, &gate_rng, &auth_rng, &pairs, 0, n)?
    };

    let (mut outputs, mut views, mut kb_out) = (Vec::with_capacity(n), Vec::with_capacity(n), 0);
    let mut zs = Vec::with_capacity(3 * n);
    let mut residual = 0u64;
    let mut flags = Vec::with_capacity(n);
    for (y, v, z, kb, rz, fl) in results {
        outputs.push(y);
        views.push(v);
        zs.extend_from_slice(&z);
        kb_out = kb;
        residual = fp61_add(residual, rz);
        flags.push(fl);
    }
    ctx.record_zero_checks(&zs);
    if check_one_hot && residual != 0 {
        return Err(SplineError::OneHotCheckFailed { gates: n, residual });
    }
    check_bind_flags(&flags)?;
    Ok((outputs, views, kb_out))
}

/// The first gate whose square check, linear tie or binding zero check opened non-zero, in that order. The opened
/// values are public; the layer's MAC check confirms they are the values the shares hold.
pub(crate) fn check_bind_flags(flags: &[BindFlags]) -> Result<(), SplineError> {
    if let Some(g) = flags.iter().position(|f| f.square_failed) {
        return Err(SplineError::BitCheckFailed { gate: g });
    }
    if let Some(g) = flags.iter().position(|f| f.tie_failed) {
        return Err(SplineError::MaskTieFailed { gate: g });
    }
    if let Some(g) = flags.iter().position(|f| f.binding_failed) {
        return Err(SplineError::MaskBindingFailed { gate: g });
    }
    Ok(())
}

/// Evaluator-pair seeds of one layer: pair `(c + 1, c + 2)` holds `seeds[c]`; dealer `c` never reads it.
pub(crate) struct PairSeeds([[u8; 16]; 3]);

impl PairSeeds {
    /// The seed of the pair that evaluates the gates dealt by custodian `c`.
    pub(crate) fn seed(&self, c: usize) -> &[u8; 16] {
        &self.0[c]
    }

    /// Fresh OS entropy, not the layer's [`crate::prg::DealerPrg`]: every dealt correlation comes from that PRG,
    /// so a seed drawn from it would let the dealer recompute `chi, nu, rho` and search for a non-unit key whose
    /// residual vanishes. Here the challenges are independent of everything the dealer knows.
    pub(crate) fn draw() -> Self {
        Self(evaluator_pair_seeds())
    }
}

/// Three 16-byte evaluator-pair seeds from `/dev/urandom` (panics if it cannot be read: there is no fallback).
pub(crate) fn evaluator_pair_seeds() -> [[u8; 16]; 3] {
    use std::io::Read;
    let mut b = [0u8; 48];
    std::fs::File::open("/dev/urandom")
        .and_then(|mut f| f.read_exact(&mut b))
        .expect("OS entropy source /dev/urandom unavailable for the evaluator-pair seeds");
    std::array::from_fn(|c| b[16 * c..16 * c + 16].try_into().unwrap())
}

/// Correction words of a scalar key, the part both evaluators of a pair received from the dealer.
fn dpf_cw_bytes(k: &DpfKey) -> Vec<u8> {
    let mut out = Vec::with_capacity(4 + 16 * k.s_cw.len() + 8 * k.leaf_cw.len());
    out.extend_from_slice(&k.t_cw_packed.to_le_bytes());
    for cw in &k.s_cw {
        out.extend_from_slice(cw);
    }
    for &w in &k.leaf_cw {
        out.extend_from_slice(&w.to_le_bytes());
    }
    out
}

/// `sum_i v_i z^i` by Horner.
#[inline]
fn horner(v: &[u64], z: u64) -> u64 {
    v.iter().rev().fold(0u64, |acc, &x| fp61_add(fp61_mul(acc, z), x))
}

/// The evaluator pair's one-hot residual `rho (A_0^2 - B_0 + nu (C_0 - 1))` for one scalar gate, where
/// `A_0 = sum_i u_i chi^i`, `B_0 = sum_i u_i chi^{2i}`, `C_0 = sum_i u_i` and `u = vec_a + vec_b`. It is zero iff
/// (up to the challenge) `u` is a unit vector: two non-zero entries leave `A_0^2 - B_0` a non-zero polynomial
/// of degree `<= 2K - 2` in `chi`, one entry `c != 1` leaves `(c^2 - c) chi^{2 alpha}` or `nu (c - 1)`.
/// A non-unit `u` passes for at most `(2K - 1) p61` of the `p61^2` pairs `(chi, nu)`
/// (`scalar_one_hot_sound` in `lean/Hfhss/ScalarOneHot.lean`; `K = 4096`: `<= 8191 / p61 < 2^-47`), plus `1/p61`
/// for the `rho` batching.
///
/// `f = (chi, nu, rho)` comes from [`scalar_gate_challenges`]: hashed from the pair seed, the gate index and
/// both keys' correction words, so the dealer has fixed the keys before they exist. `tw = (x, s_x, s_xx)` is the
/// dealer's sharing of `(x, x^2)` (uniform `x`), fixed with the keys; `e = A_0 - x` is the one value the pair
/// opens. Shares are computed per evaluator with [`check_open_share`] and [`check_z_share`] and summed, as the
/// pair would after exchanging them.
pub(crate) fn scalar_one_hot_residual(f: &[u64; 3], vec_a: &[u64], vec_b: &[u64], tw: [u64; 3]) -> u64 {
    let (chi, gc) = (f[0], GateCoeffs { lambda: Vec::new(), mu: 0, nu: f[1], rho: f[2] });
    let chi2 = fp61_mul(chi, chi);
    let sketch = |v: &[u64]| SketchShare { a0: horner(v, chi), b0: horner(v, chi2), c0: v.iter().fold(0, |s, &x| fp61_add(s, x)), ..Default::default() };
    let (sk_a, sk_b) = (sketch(vec_a), sketch(vec_b));
    let [t_a, t_b] = check_tuple_shares(tw[0], 0, [tw[1], tw[2], 0, 0]);
    let (e_a, d_a) = check_open_share(&sk_a, &t_a);
    let (e_b, d_b) = check_open_share(&sk_b, &t_b);
    let (e, d) = (fp61_add(e_a, e_b), fp61_add(d_a, d_b));
    fp61_add(check_z_share(true, &sk_a, &t_a, e, d, &gc), check_z_share(false, &sk_b, &t_b, e, d, &gc))
}

/// `(chi, nu, rho)` of one scalar gate, hashed from the pair seed, the gate index and both keys' correction words.
pub(crate) fn scalar_gate_challenges(pair_seed: &[u8; 16], gate: u64, k_a: &DpfKey, k_b: &DpfKey) -> [u64; 3] {
    let (cw_a, cw_b) = (dpf_cw_bytes(k_a), dpf_cw_bytes(k_b));
    let mut inp = Vec::with_capacity(64 + cw_a.len() + cw_b.len());
    inp.extend_from_slice(b"dark-nonlin/spline/one-hot-gate/v1");
    inp.extend_from_slice(pair_seed);
    inp.extend_from_slice(&gate.to_le_bytes());
    for cw in [&cw_a, &cw_b] {
        inp.extend_from_slice(&(cw.len() as u32).to_le_bytes());
        inp.extend_from_slice(cw);
    }
    let mut raw = [0u8; 48];
    turboshake256(&inp, 0x1F, &mut raw);
    std::array::from_fn(|i| crate::field61::fp61_reduce128(u128::from_le_bytes(raw[16 * i..16 * i + 16].try_into().unwrap())))
}

/// One scalar gate's mask-side binding (steps 1-4 of [`crate::mask_bind`]) from its wires.
#[allow(clippy::too_many_arguments)]
pub(crate) fn scalar_bind_prepare(
    ctx: &SpdzLayerContext, auth: &DrawRange, g64: u64, spec: &BindSpec, gate: usize, faults: &FaultInjection, w: &[WireAuth; 3],
    r_parts: [u32; 3], key_alpha: usize,
) -> BindPrep {
    let r_sum = r_parts.iter().map(|&r| r as u64).sum::<u64>();
    let r_low = r_sum & ((1u64 << spec.frac_bits) - 1);
    bind_prepare(ctx, auth, g64, spec, gate, faults, [w[0].r, w[1].r, w[2].r], [w[0].carry, w[1].carry, w[2].carry], r_sum, r_low, key_alpha, r_low)
}

/// Steps 5 and 6 of [`crate::mask_bind`] for a scalar gate: binding inputs `A_p = sum_i omega^i vec_p[i]`, then the
/// authenticated output polynomial on the coefficient shares `coeffs` (`(c_{j,a}, c_{j,b})`, `j = 0..=d`). Returns
/// the output shares, the zero checks and the flags. With [`FaultInjection::legacy_scalar_output`] the caller
/// computes the output itself and only `zs, flags` here are used.
#[allow(clippy::too_many_arguments)]
pub(crate) fn scalar_bind_output(
    ctx: &SpdzLayerContext, auth: &DrawRange, prep: &BindPrep, w: &[WireAuth; 3], vec_a: &[u64], vec_b: &[u64], omega_pw: &[u64],
    coeffs: &[(u64, u64)], columns: &[&[u64]], hat_top: usize, hat_low: u64, gate: usize, faults: &FaultInjection,
) -> ([u64; 3], Vec<AuthShare3>, BindFlags) {
    let a_sh = [(fp61_dot_lazy(vec_a, omega_pw), fp61_dot_lazy(vec_b, omega_pw))];
    let (mut zs, flags, y) = crate::mask_bind::bind_finish_scalar_output(ctx, auth, prep, &a_sh, coeffs, (vec_a, vec_b), columns, hat_top, hat_low, gate, faults);
    zs.splice(0..0, w.iter().map(|x| x.z));
    (y, zs, flags)
}

/// The evaluators' binding inputs `A_p = sum_i omega^i vec_p[i]` and step 5 of [`crate::mask_bind`] (legacy output).
#[allow(clippy::too_many_arguments)]
pub(crate) fn scalar_bind_finish(
    ctx: &SpdzLayerContext, auth: &DrawRange, prep: &BindPrep, w: &[WireAuth; 3], vec_a: &[u64], vec_b: &[u64], omega_pw: &[u64], faults: &FaultInjection,
) -> (Vec<AuthShare3>, BindFlags) {
    let a_sh = [(fp61_dot_lazy(vec_a, omega_pw), fp61_dot_lazy(vec_b, omega_pw))];
    let (mut zs, flags) = bind_finish(ctx, auth, prep, &a_sh, faults);
    zs.splice(0..0, w.iter().map(|x| x.z));
    (zs, flags)
}

/// Malicious-dealer fault: `+delta` / `-delta` on leaf slots `alpha mod 8` and `(alpha + 1) mod 8` of both keys
/// (the second wraps to slot 0 of the same block when `alpha = 7 mod 8`), so the pair reconstructs
/// `e_alpha + delta e_j - delta e_{j'}` inside `alpha`'s leaf block: still summing to one.
pub fn blend_scalar_adjacent_leaf_slots(k_a: &mut DpfKey, k_b: &mut DpfKey, alpha: usize, delta: u64) {
    let (j0, j1) = (alpha % crate::dpf::DPF_LEAF_SLOTS, (alpha + 1) % crate::dpf::DPF_LEAF_SLOTS);
    k_a.leaf_cw[j0] = fp61_add(k_a.leaf_cw[j0], fp61_reduce_u64(delta));
    k_a.leaf_cw[j1] = fp61_sub(k_a.leaf_cw[j1], fp61_reduce_u64(delta));
    k_b.leaf_cw = k_a.leaf_cw;
}

pub fn eval_spline_layer_3pc(
    table: &SplineTable4096,
    x_shares: &[impl crate::convert::SplineInput],
    ctx: &mut SpdzLayerContext,
    faults: &FaultInjection,
) -> SplineLayerResult {
    run_gates(x_shares.len(), ctx, !faults.skip_one_hot, |ctx, rng, auth, pairs, lo, hi| {
        let omega_pw = omega_powers(BUCKET_BITS);
        let spec = BindSpec { k_bits: BUCKET_BITS, frac_bits: FRAC_BITS, payload_len: 1 };
        let mut vec_a = vec![0u64; K_BUCKETS];
        let mut vec_b = vec![0u64; K_BUCKETS];
        let mut out = Vec::with_capacity(hi - lo);

        for (gate, xs) in x_shares.iter().enumerate().take(hi).skip(lo) {
            let g64 = gate as u64;
            let (c, a, b) = (gate % 3, (gate + 1) % 3, (gate + 2) % 3);

            // 1. Dealer ring masks `(r_a, r_b, r_c)`
            let dm = rng.words::<2>(b"dark-nonlin/spline/dealer-mask", g64);
            let (r_a, r_b, r_c) = (dm[0] as u32, (dm[0] >> 32) as u32, dm[1] as u32);
            let (input_tags, xs) = (xs.tags(), xs.words());
            let (x_c, r_c) = faults.own_share(gate, xs[c], r_c, FRAC_BITS, 32);

            let r_full = r_a.wrapping_add(r_b).wrapping_add(r_c);
            let r_top = (r_full >> FRAC_BITS) as usize;
            let alpha_idx = faults.key_alpha(gate, (K_BUCKETS - r_top) & (K_BUCKETS - 1), K_BUCKETS);
            let r_low = (r_full & ((1u32 << FRAC_BITS) - 1)) as u64;

            // 2. DPF root seeds `(seed0, seed1)`
            let dpf_bytes = rng.bytes::<32>(b"dark-nonlin/spline/dpf-seeds", g64);
            let seed0: [u8; 16] = dpf_bytes[0..16].try_into().unwrap();
            let seed1: [u8; 16] = dpf_bytes[16..32].try_into().unwrap();
            let (mut k_a, mut k_b): (DpfKey, DpfKey) = dpf_gen(BUCKET_BITS, alpha_idx, faults.beta(gate), P61, seed0, seed1);
            let kb = 20 + 16 * k_a.s_cw.len() + 64;
            if let Some((fg, delta)) = faults.corrupt_dpf_leaf_delta {
                if fg == gate { k_a.leaf_cw[0] = fp61_add(k_a.leaf_cw[0], fp61_reduce_u64(delta)); }
            }
            if let Some((fg, delta)) = faults.blend_adjacent_leaf_delta {
                if fg == gate { blend_scalar_adjacent_leaf_slots(&mut k_a, &mut k_b, alpha_idx, delta); }
            }
            faults.scalar_key_faults(gate, BUCKET_BITS, alpha_idx, &mut k_a, &mut k_b);
            let tw = auth.fp61_at::<3>(b"dark-nonlin/bind/one-hot-tuple", 3 * g64, 0);

            let (u_c, u_a_honest, u_b_honest) = (x_c.wrapping_add(r_c), xs[a].wrapping_add(r_a), xs[b].wrapping_add(r_b));
            let u_a_wire = match faults.corrupt_eval_a_u_delta { Some((fg, d)) if fg == gate => u_a_honest.wrapping_add(d), _ => u_a_honest };
            let hat_x = u_a_wire.wrapping_add(u_b_honest).wrapping_add(u_c);

            // 3. Evaluator transcript blinding pads `(s_a, s_b)`
            let blinds = rng.fp61::<2>(b"dark-nonlin/spline/blind-pads", g64);
            let (s_a_clear, s_b_clear) = (blinds[0], blinds[1]);
            let view = DealerTranscriptView { blinded_pub_a: fp61_add(u_a_wire as u64, s_a_clear), blinded_pub_b: fp61_add(u_b_honest as u64, s_b_clear) };

            let wires = [
                Wire { party: c, x_p: xs[c], r_p: r_c, u_w: u_c, s_bl: 0 },
                Wire { party: a, x_p: xs[a], r_p: r_a, u_w: u_a_wire, s_bl: s_a_clear },
                Wire { party: b, x_p: xs[b], r_p: r_b, u_w: u_b_honest, s_bl: s_b_clear },
            ];
            let wa = gate_wires(ctx, auth, g64, input_tags, &wires, 32, a, u_a_honest, faults);
            let prep = scalar_bind_prepare(ctx, auth, g64, &spec, gate, faults, &wa, [r_c, r_a, r_b], alpha_idx);

            dpf_eval_full_into(&k_a, &mut vec_a);
            dpf_eval_full_into(&k_b, &mut vec_b);
            let rz = scalar_one_hot_residual(&scalar_gate_challenges(pairs.seed(c), g64, &k_a, &k_b), &vec_a, &vec_b, tw);
            let (hat_top, hat_low) = ((hat_x >> FRAC_BITS) as usize, (hat_x & ((1u32 << FRAC_BITS) - 1)) as u64);
            let hat_top = hat_top & (K_BUCKETS - 1);
            let (a0_a, a1_a) = (fp61_dot_rot(&vec_a, &table.a0, hat_top), fp61_dot_rot(&vec_a, &table.a1, hat_top));
            let (a0_b, a1_b) = (fp61_dot_rot(&vec_b, &table.a0, hat_top), fp61_dot_rot(&vec_b, &table.a1, hat_top));
            let (y, zs, fl) = if faults.legacy_scalar_output {
                let (zs, fl) = scalar_bind_finish(ctx, auth, &prep, &wa, &vec_a, &vec_b, &omega_pw, faults);
                // Legacy: the key dealer's `r_low` share and 2PC Beaver triple.
                let rlow_sh0 = rng.fp61::<1>(b"dark-nonlin/spline/rlow-share", g64)[0];
                let bv = rng.fp61::<5>(b"dark-nonlin/spline/beaver-2pc", g64);
                let r_low = faults.dealt_r_low(gate, r_low);
                (eval_linear_term(c, a, b, a0_a, a0_b, a1_a, a1_b, hat_low, r_low, rlow_sh0, &bv, faults.legacy_triple_delta(gate)), zs, fl)
            } else {
                scalar_bind_output(ctx, auth, &prep, &wa, &vec_a, &vec_b, &omega_pw, &[(a0_a, a0_b), (a1_a, a1_b)], &[&table.a0, &table.a1], hat_top, hat_low, gate, faults)
            };
            out.push((y, view, zs, kb, rz, fl));
        }
        Ok(out)
    })
}

#[inline]
#[allow(clippy::too_many_arguments)]
fn eval_linear_term(
    c: usize, a: usize, b: usize, a0_a: u64, a0_b: u64, a1_a: u64, a1_b: u64,
    hat_low: u64, r_low: u64, r_low_a: u64, bv: &[u64; 5], bad: u64,
) -> [u64; 3] {
    let r_low_b = fp61_sub(r_low, r_low_a);
    let (ba_a, ba_b, bb_a, bb_b, bc_a) = (bv[0], bv[1], bv[2], bv[3], bv[4]);
    let bc_b = fp61_add(fp61_sub(fp61_mul(fp61_add(ba_a, ba_b), fp61_add(bb_a, bb_b)), bc_a), bad);
    let (e, f) = (fp61_add(fp61_sub(a1_a, ba_a), fp61_sub(a1_b, ba_b)), fp61_add(fp61_sub(r_low_a, bb_a), fp61_sub(r_low_b, bb_b)));
    let prod_a = fp61_add(bc_a, fp61_add(fp61_mul(e, bb_a), fp61_mul(f, ba_a)));
    let prod_b = fp61_add(bc_b, fp61_add(fp61_mul(e, bb_b), fp61_add(fp61_mul(f, ba_b), fp61_mul(e, f))));
    let mut y = [0u64; 3];
    y[c] = 0;
    y[a] = fp61_sub(fp61_add(a0_a, fp61_mul(a1_a, hat_low)), prod_a);
    y[b] = fp61_sub(fp61_add(a0_b, fp61_mul(a1_b, hat_low)), prod_b);
    y
}

use crate::tables::{
    SplineTable256Quad, K_QUAD_BUCKETS, QUAD_BUCKET_BITS, QUAD_FRAC_BITS, QUAD_RING_BITS, QUAD_RING_MASK,
};

/// 3-Custodian 256-Bucket Degree-2 Quadratic Taylor `DPF` Spline (`c0 + c1*dx + c2*dx^2` over `Fp61`, `Q46`):
/// `16x` fewer `EvalFull` leaves & dot-product iterations than 4096-bucket linear, `164 B` DPF keys!
pub fn eval_quad_spline_layer_3pc(
    table: &SplineTable256Quad,
    x_shares: &[impl crate::convert::SplineInput],
    ctx: &mut SpdzLayerContext,
    faults: &FaultInjection,
) -> SplineLayerResult {
    run_gates(x_shares.len(), ctx, !faults.skip_one_hot, |ctx, rng, auth, pairs, lo, hi| {
        let omega_pw = omega_powers(QUAD_BUCKET_BITS);
        let spec = BindSpec { k_bits: QUAD_BUCKET_BITS, frac_bits: QUAD_FRAC_BITS, payload_len: 1 };
        let mut vec_a = [0u64; K_QUAD_BUCKETS];
        let mut vec_b = [0u64; K_QUAD_BUCKETS];
        let mut out = Vec::with_capacity(hi - lo);
        let frac_mask = (1u32 << QUAD_FRAC_BITS) - 1;

        for (gate, xs) in x_shares.iter().enumerate().take(hi).skip(lo) {
            let g64 = gate as u64;
            let (c, a, b) = (gate % 3, (gate + 1) % 3, (gate + 2) % 3);

            let dm = rng.words::<2>(b"dark-nonlin/qspline/dealer-mask", g64);
            let (r_a, r_b, r_c) = (dm[0] as u32 & QUAD_RING_MASK, (dm[0] >> 32) as u32 & QUAD_RING_MASK, dm[1] as u32 & QUAD_RING_MASK);
            let (input_tags, xs) = (xs.tags(), xs.words());
            let (x_c, r_c) = faults.own_share(gate, xs[c], r_c, QUAD_FRAC_BITS, QUAD_RING_BITS);

            let r_full = r_a.wrapping_add(r_b).wrapping_add(r_c) & QUAD_RING_MASK;
            let r_top = (r_full >> QUAD_FRAC_BITS) as usize;
            let alpha_idx = faults.key_alpha(gate, (K_QUAD_BUCKETS - r_top) & (K_QUAD_BUCKETS - 1), K_QUAD_BUCKETS);
            let r_low = (r_full & frac_mask) as u64;

            let dpf_bytes = rng.bytes::<32>(b"dark-nonlin/qspline/dpf-seeds", g64);
            let seed0: [u8; 16] = dpf_bytes[0..16].try_into().unwrap();
            let seed1: [u8; 16] = dpf_bytes[16..32].try_into().unwrap();
            let (mut k_a, mut k_b): (DpfKey, DpfKey) = dpf_gen(QUAD_BUCKET_BITS, alpha_idx, faults.beta(gate), P61, seed0, seed1);
            let kb = 20 + 16 * k_a.s_cw.len() + 64;
            if let Some((fg, delta)) = faults.corrupt_dpf_leaf_delta {
                if fg == gate { k_a.leaf_cw[0] = fp61_add(k_a.leaf_cw[0], fp61_reduce_u64(delta)); }
            }
            if let Some((fg, delta)) = faults.blend_adjacent_leaf_delta {
                if fg == gate { blend_scalar_adjacent_leaf_slots(&mut k_a, &mut k_b, alpha_idx, delta); }
            }
            faults.scalar_key_faults(gate, QUAD_BUCKET_BITS, alpha_idx, &mut k_a, &mut k_b);
            let tw = auth.fp61_at::<3>(b"dark-nonlin/bind/one-hot-tuple", 3 * g64, 0);

            let u_c = (x_c + r_c) & QUAD_RING_MASK;
            let u_a_honest = (xs[a] + r_a) & QUAD_RING_MASK;
            let u_b_honest = (xs[b] + r_b) & QUAD_RING_MASK;
            let u_a_wire = match faults.corrupt_eval_a_u_delta {
                Some((fg, d)) if fg == gate => u_a_honest.wrapping_add(d) & QUAD_RING_MASK,
                _ => u_a_honest,
            };
            let hat_x = u_a_wire.wrapping_add(u_b_honest).wrapping_add(u_c) & QUAD_RING_MASK;

            let blinds = rng.fp61::<2>(b"dark-nonlin/qspline/blind-pads", g64);
            let (s_a_clear, s_b_clear) = (blinds[0], blinds[1]);
            let view = DealerTranscriptView {
                blinded_pub_a: fp61_add(u_a_wire as u64, s_a_clear),
                blinded_pub_b: fp61_add(u_b_honest as u64, s_b_clear),
            };

            let wires = [
                Wire { party: c, x_p: xs[c], r_p: r_c, u_w: u_c, s_bl: 0 },
                Wire { party: a, x_p: xs[a], r_p: r_a, u_w: u_a_wire, s_bl: s_a_clear },
                Wire { party: b, x_p: xs[b], r_p: r_b, u_w: u_b_honest, s_bl: s_b_clear },
            ];
            let wa = gate_wires(ctx, auth, g64, input_tags, &wires, QUAD_RING_BITS as u32, a, u_a_honest, faults);
            let prep = scalar_bind_prepare(ctx, auth, g64, &spec, gate, faults, &wa, [r_c, r_a, r_b], alpha_idx);

            dpf_eval_full_into(&k_a, &mut vec_a);
            dpf_eval_full_into(&k_b, &mut vec_b);
            let rz = scalar_one_hot_residual(&scalar_gate_challenges(pairs.seed(c), g64, &k_a, &k_b), &vec_a, &vec_b, tw);
            let (hat_top, hat_low) = ((hat_x >> QUAD_FRAC_BITS) as usize, (hat_x & frac_mask) as u64);
            let hat_top = hat_top & (K_QUAD_BUCKETS - 1);
            let dot = |v: &[u64], t: &[u64]| fp61_dot_rot(v, t, hat_top);
            let (c0_a, c1_a, c2_a) = (dot(&vec_a, &table.c0), dot(&vec_a, &table.c1), dot(&vec_a, &table.c2));
            let (c0_b, c1_b, c2_b) = (dot(&vec_b, &table.c0), dot(&vec_b, &table.c1), dot(&vec_b, &table.c2));
            let (y, zs, fl) = if faults.legacy_scalar_output {
                let (zs, fl) = scalar_bind_finish(ctx, auth, &prep, &wa, &vec_a, &vec_b, &omega_pw, faults);
                let r_sh = rng.fp61::<2>(b"dark-nonlin/qspline/rlow-shares", g64);
                let bv = rng.fp61::<10>(b"dark-nonlin/qspline/beaver-quad", g64);
                let r_low = faults.dealt_r_low(gate, r_low);
                let r_low_sq = fp61_mul(r_low, r_low);
                let bad = faults.legacy_triple_delta(gate);
                (eval_quad_term(c, a, b, c0_a, c0_b, c1_a, c1_b, c2_a, c2_b, hat_low, r_low, r_low_sq, &r_sh, &bv, bad), zs, fl)
            } else {
                let co = [(c0_a, c0_b), (c1_a, c1_b), (c2_a, c2_b)];
                scalar_bind_output(ctx, auth, &prep, &wa, &vec_a, &vec_b, &omega_pw, &co, &[&table.c0, &table.c1, &table.c2], hat_top, hat_low, gate, faults)
            };
            out.push((y, view, zs, kb, rz, fl));
        }
        Ok(out)
    })
}

#[inline]
pub(crate) fn beaver_mul_2pc(x_a: u64, x_b: u64, y_a: u64, y_b: u64, bv5: &[u64], bad: u64) -> (u64, u64) {
    let (ba_a, ba_b, bb_a, bb_b, bc_a) = (bv5[0], bv5[1], bv5[2], bv5[3], bv5[4]);
    let bc_b = fp61_add(fp61_sub(fp61_mul(fp61_add(ba_a, ba_b), fp61_add(bb_a, bb_b)), bc_a), bad);
    let e = fp61_add(fp61_sub(x_a, ba_a), fp61_sub(x_b, ba_b));
    let f = fp61_add(fp61_sub(y_a, bb_a), fp61_sub(y_b, bb_b));
    let p_a = fp61_add(bc_a, fp61_add(fp61_mul(e, bb_a), fp61_mul(f, ba_a)));
    let p_b = fp61_add(bc_b, fp61_add(fp61_mul(e, bb_b), fp61_add(fp61_mul(f, ba_b), fp61_mul(e, f))));
    (p_a, p_b)
}

#[inline]
#[allow(clippy::too_many_arguments)]
fn eval_quad_term(
    c: usize, a: usize, b: usize,
    c0_a: u64, c0_b: u64, c1_a: u64, c1_b: u64, c2_a: u64, c2_b: u64,
    hat_low: u64, r_low: u64, r_low_sq: u64, r_sh: &[u64; 2], bv: &[u64; 10], bad: u64,
) -> [u64; 3] {
    let (r1_a, r1_b) = (r_sh[0], fp61_sub(r_low, r_sh[0]));
    let (r2_a, r2_b) = (r_sh[1], fp61_sub(r_low_sq, r_sh[1]));
    let hl_sq = fp61_reduce_u64(hat_low * hat_low);
    let two_hl = fp61_add(hat_low, hat_low);

    // `(c0 + c1*hat_low + c2*hat_low^2) - (c1 + 2*c2*hat_low)*r_low + c2*(r_low^2)`
    let base_a = fp61_add(c0_a, fp61_add(fp61_mul(c1_a, hat_low), fp61_mul(c2_a, hl_sq)));
    let base_b = fp61_add(c0_b, fp61_add(fp61_mul(c1_b, hat_low), fp61_mul(c2_b, hl_sq)));
    let slope_a = fp61_add(c1_a, fp61_mul(c2_a, two_hl));
    let slope_b = fp61_add(c1_b, fp61_mul(c2_b, two_hl));

    let (lin_a, lin_b) = beaver_mul_2pc(slope_a, slope_b, r1_a, r1_b, &bv[0..5], bad);
    let (quad_a, quad_b) = beaver_mul_2pc(c2_a, c2_b, r2_a, r2_b, &bv[5..10], 0);
    let mut y = [0u64; 3];
    y[c] = 0;
    y[a] = fp61_add(fp61_sub(base_a, lin_a), quad_a);
    y[b] = fp61_add(fp61_sub(base_b, lin_b), quad_b);
    y
}

#[cfg(test)]
mod one_hot_tests {
    use super::*;
    use crate::dpf::dpf_eval_full;

    /// The zero vector (`beta = 0`) has `A(chi)^2 - A(chi^2) = 0` at every `chi`; only `nu (C_0 - 1) = -nu` makes the
    /// residual non-zero. Control: the residual with that term dropped (`nu = 0` in the formula) is zero.
    #[test]
    fn zero_vector_caught_only_by_the_nu_term() {
        let (ka, kb) = dpf_gen(BUCKET_BITS, 77, 0, P61, [8; 16], [9; 16]);
        let (va, vb) = (dpf_eval_full(&ka), dpf_eval_full(&kb));
        assert!(va.iter().zip(&vb).all(|(&x, &y)| fp61_add(x, y) == 0), "beta = 0 reconstructs the zero vector");
        let seeds = evaluator_pair_seeds();
        let rz = scalar_one_hot_residual(&scalar_gate_challenges(&seeds[0], 3, &ka, &kb), &va, &vb, [11, 12, 13]);
        assert_ne!(rz, 0, "the nu term must reject the zero vector");
        // Weakened checker: the same sketch without the nu term.
        let gc = GateCoeffs { lambda: Vec::new(), mu: 0, nu: 0, rho: 1 };
        let z = |v: &[u64]| SketchShare { a0: horner(v, 5), b0: horner(v, 25), c0: v.iter().fold(0, |s, &x| fp61_add(s, x)), ..Default::default() };
        let (sa, sb) = (z(&va), z(&vb));
        let [ta, tb] = check_tuple_shares(11, 0, [12, 13, 0, 0]);
        let (ea, da) = check_open_share(&sa, &ta);
        let (eb, db) = check_open_share(&sb, &tb);
        let (e, d) = (fp61_add(ea, eb), fp61_add(da, db));
        let weak = fp61_add(check_z_share(true, &sa, &ta, e, d, &gc), check_z_share(false, &sb, &tb, e, d, &gc));
        assert_eq!(weak, 0, "without the nu term the zero vector passes");
    }

    /// The pair seeds do not come from the layer's dealer PRG (`draw` takes no context): two draws differ.
    #[test]
    fn pair_seeds_independent_of_dealer_seed() {
        let (a, b) = (PairSeeds::draw(), PairSeeds::draw());
        assert_ne!(a.0, b.0);
        assert!(a.0.iter().all(|s| s != &[0u8; 16]));
    }
}
