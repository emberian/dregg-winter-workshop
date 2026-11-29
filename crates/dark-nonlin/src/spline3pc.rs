//! 3-Custodian Rotating-Dealer `DPF`-Shifted Taylor Splines with `B61Ext5` SPDZ Linear MACs.
//!
//! ## Model
//! Semi-honest privacy against 1 corrupt custodian, with a trusted dealer per gate who knows the MAC key.
//! - Role rotation per gate `g`: `(Dealer = c, EvalA = (c+1)%3, EvalB = (c+2)%3)`.
//! - Dealer `c` sends `u_c = x_c + r_c (mod 2^32)` ONE-WAY to `EvalA` and `EvalB`.
//! - `EvalA` and `EvalB` exchange `u_A, u_B` ONLY with each other, never back to Dealer `c`.
//! - All correlated randomness (dealer masks, DPF root seeds, blinding pads, `r_low` shares, 2PC triples,
//!   MAC preprocessing) comes from counters reserved on the context's [`crate::prg::DealerPrg`], so two
//!   layers evaluated on one context never share a stream.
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
//! `alpha = -r_top`: a key at any other index is also a unit vector and passes it
//! (`shifted_alpha_passes_one_hot_only_and_fails_binding` in `tests/mask_binding.rs`, binding check off).
//!
//! ## What the mask-binding check binds
//! The position. `K` is a power of two dividing `p61 - 1`, and [`omega_powers`] lists the powers of a primitive
//! `K`-th root of unity `omega` ([`crate::field61::fp61_root_of_unity`]). For each gate the preprocessing deals
//! 2-of-2 shares of `W = omega^{-r_top}` ([`mask_binding_target`]), computed from the same `r_full` whose shares
//! the wire zero-checks bind. Each evaluator computes `A_p = sum_i omega^i u_{p,i}` on its own `EvalFull` output,
//! and the pair checks `sum_g sigma_g ((A_a - W_a) + (A_b - W_b)) = 0` ([`scalar_mask_binding_z`]), with `sigma_g`
//! hashed with `chi, nu, rho` from the pair seed and the keys. For `u = e_alpha` the gate term is
//! `sigma_g (omega^alpha - omega^{-r_top})`, zero iff `alpha = -r_top (mod K)` because `omega` has order exactly
//! `K` (`mask_binding_sound` in `lean/Hfhss/MaskBinding.lean`). A key at a wrong index that passes the one-hot
//! check therefore leaves a non-zero term, and the batched sum vanishes for at most one value of that gate's
//! `sigma_g` given the others: error `1 / p61` per layer, on top of the one-hot check's. The check is opened
//! after the one-hot check, so `u` is a unit vector by then (up to that check's error). Honest layers open `0`, so
//! the opening reveals nothing. What it rests on: `W` is part of the trusted preprocessing (like `r_low`'s
//! shares and the Beaver triples), not MAC-authenticated; a preprocessor that deals a wrong `W` is outside this
//! threat model. The key dealer, which [`FaultInjection`] models, is not trusted for `alpha`.
//!
//! ## PRGs
//! The DPF GGM tree expands seeds with `TurboSHAKE128` ([`crate::dpf`]); every dealer stream and the
//! Fiat–Shamir challenge use `TurboSHAKE256` ([`crate::turboshake`]).

use crate::dpf::{dpf_eval_full_into, dpf_gen, DpfKey};
use crate::field61::{
    fp61_add, fp61_dot_lazy, fp61_dot_rot, fp61_mul, fp61_neg, fp61_pow, fp61_reduce_u64, fp61_root_of_unity, fp61_sub, AuthShare3, B61Ext5, P61,
};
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
    /// The mask-binding check opened a non-zero batched residual: some gate's key sits at an index other than
    /// `-r_top (mod K)` for its authenticated mask, or (vector gates) carries a payload other than `r_low^m`.
    MaskBindingFailed { gates: usize, residual: u64 },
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
    /// Weakened checker: skip the mask-binding check (to show what the one-hot check alone accepts).
    pub skip_mask_binding: bool,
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

/// `omega_K^{-r_top} = (omega_K^{K - 1})^{r_top}`: the value `sum_i omega_K^i u_i` takes for the unit vector
/// `u = e_alpha` exactly when `alpha = -r_top (mod K)` (`mask_binding_sound` in `lean/Hfhss/MaskBinding.lean`).
/// The trusted preprocessor computes it from the same `r_full` whose shares the wire zero-checks bind.
pub fn mask_binding_target(k_bits: usize, r_top: usize) -> u64 {
    let w = fp61_root_of_unity(k_bits);
    fp61_pow(fp61_pow(w, (1u64 << k_bits) - 1), r_top as u64)
}

/// Trusted preprocessing of one scalar gate's binding check: 2-of-2 shares `(W_a, W_b)` of
/// [`mask_binding_target`], one uniform draw from the layer stream (`W_a`) and `W_b = W - W_a`.
pub(crate) fn mask_binding_shares(rng: &DrawRange, label: &'static [u8], g: u64, k_bits: usize, r_top: usize) -> [u64; 2] {
    let w = mask_binding_target(k_bits, r_top);
    let s = rng.fp61::<1>(label, g)[0];
    [s, fp61_sub(w, s)]
}

/// Per gate: output shares, dealer view, wire zero-checks, key bytes, the pair's one-hot residual `rho Z` and its
/// mask-binding residual `sigma (A_omega - W)`.
pub(crate) type GateChunkResult = Result<Vec<([u64; 3], DealerTranscriptView, [AuthShare3; 3], usize, u64, u64)>, SplineError>;

/// One wire of a gate: party `p`'s input share `x_p`, dealer mask `r_p`, broadcast `u_w`, blind `s_bl`.
#[derive(Clone, Copy)]
pub(crate) struct Wire {
    pub(crate) party: usize,
    pub(crate) x_p: u32,
    pub(crate) r_p: u32,
    pub(crate) u_w: u32,
    pub(crate) s_bl: u64,
}

/// Authenticated zero-check for one wire (`k` indexes the wire within the layer's auth reservation).
#[inline]
pub(crate) fn wire_zero_check(ctx: &SpdzLayerContext, auth: &DrawRange, k: u64, w: Wire, ring_bits: u32) -> AuthShare3 {
    let alpha_sh = ctx.alpha_shares();
    let carry = ((w.x_p as u64 + w.r_p as u64) >> ring_bits) & 1;
    let (rho_x_sh, rho_x) = ctx.dealer_auth_random(auth, b"dark-nonlin/spline/auth-x-input", k);
    let (rho_k_sh, rho_k) = ctx.dealer_auth_random(auth, b"dark-nonlin/spline/auth-carry-input", k);
    // Owner broadcasts `x_p - rho_x` and `carry - rho_k`; everyone adds them with their own `alpha_p`.
    let x_auth = rho_x_sh.add_public(fp61_sub(w.x_p as u64, rho_x), alpha_sh);
    let k_auth = rho_k_sh.add_public(fp61_sub(carry, rho_k), alpha_sh);
    let rs_auth = ctx.dealer_auth(auth, b"dark-nonlin/spline/auth-dealer-mask", k, fp61_add(w.r_p as u64, w.s_bl));
    let pub_u = fp61_add(w.u_w as u64, w.s_bl);
    x_auth.add(rs_auth).sub(k_auth.scale(1u64 << ring_bits)).add_public(fp61_neg(pub_u), alpha_sh)
}

pub(crate) fn run_gates(
    n: usize,
    ctx: &mut SpdzLayerContext,
    check_binding: bool,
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
    let (mut residual, mut bind) = (0u64, 0u64);
    for (y, v, z, kb, rz, rb) in results {
        outputs.push(y);
        views.push(v);
        zs.extend_from_slice(&z);
        kb_out = kb;
        residual = fp61_add(residual, rz);
        bind = fp61_add(bind, rb);
    }
    ctx.record_zero_checks(&zs);
    if residual != 0 {
        return Err(SplineError::OneHotCheckFailed { gates: n, residual });
    }
    if check_binding && bind != 0 {
        return Err(SplineError::MaskBindingFailed { gates: n, residual: bind });
    }
    Ok((outputs, views, kb_out))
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
/// `f = (chi, nu, rho, _)` comes from [`scalar_gate_challenges`]: hashed from the pair seed, the gate index and
/// both keys' correction words, so the dealer has fixed the keys before they exist. `tw = (x, s_x, s_xx)` is the
/// dealer's sharing of `(x, x^2)` (uniform `x`), fixed with the keys; `e = A_0 - x` is the one value the pair
/// opens. Shares are computed per evaluator with [`check_open_share`] and [`check_z_share`] and summed, as the
/// pair would after exchanging them.
pub(crate) fn scalar_one_hot_residual(f: &[u64; 4], vec_a: &[u64], vec_b: &[u64], tw: [u64; 3]) -> u64 {
    let (chi, gc) = (f[0], GateCoeffs { lambda: Vec::new(), mu: 0, nu: f[1], rho: f[2], sigma: Vec::new() });
    let chi2 = fp61_mul(chi, chi);
    let sketch = |v: &[u64]| SketchShare { a0: horner(v, chi), b0: horner(v, chi2), c0: v.iter().fold(0, |s, &x| fp61_add(s, x)), ..Default::default() };
    let (sk_a, sk_b) = (sketch(vec_a), sketch(vec_b));
    let [t_a, t_b] = check_tuple_shares(tw[0], 0, [tw[1], tw[2], 0, 0]);
    let (e_a, d_a) = check_open_share(&sk_a, &t_a);
    let (e_b, d_b) = check_open_share(&sk_b, &t_b);
    let (e, d) = (fp61_add(e_a, e_b), fp61_add(d_a, d_b));
    fp61_add(check_z_share(true, &sk_a, &t_a, e, d, &gc), check_z_share(false, &sk_b, &t_b, e, d, &gc))
}

/// `(chi, nu, rho, sigma)` of one scalar gate, hashed from the pair seed, the gate index and both keys' correction
/// words. `sigma` weights the gate's mask-binding residual.
pub(crate) fn scalar_gate_challenges(pair_seed: &[u8; 16], gate: u64, k_a: &DpfKey, k_b: &DpfKey) -> [u64; 4] {
    let (cw_a, cw_b) = (dpf_cw_bytes(k_a), dpf_cw_bytes(k_b));
    let mut inp = Vec::with_capacity(64 + cw_a.len() + cw_b.len());
    inp.extend_from_slice(b"dark-nonlin/spline/one-hot-gate/v1");
    inp.extend_from_slice(pair_seed);
    inp.extend_from_slice(&gate.to_le_bytes());
    for cw in [&cw_a, &cw_b] {
        inp.extend_from_slice(&(cw.len() as u32).to_le_bytes());
        inp.extend_from_slice(cw);
    }
    let mut raw = [0u8; 64];
    turboshake256(&inp, 0x1F, &mut raw);
    std::array::from_fn(|i| crate::field61::fp61_reduce128(u128::from_le_bytes(raw[16 * i..16 * i + 16].try_into().unwrap())))
}

/// The pair's mask-binding residual `sigma ((A_a - W_a) + (A_b - W_b))` of one scalar gate, `A_p = sum_i omega^i
/// vec_p[i]` computed by evaluator `p` on its own `EvalFull` output and `W_p` its share of
/// [`mask_binding_target`]. For `u = vec_a + vec_b = e_alpha` it is `sigma (omega^alpha - omega^{-r_top})`, zero
/// iff `alpha = -r_top (mod K)` (`omega` has order exactly `K`).
pub(crate) fn scalar_mask_binding_z(sigma: u64, vec_a: &[u64], vec_b: &[u64], omega_pw: &[u64], w_sh: [u64; 2]) -> u64 {
    let d_a = fp61_sub(fp61_dot_lazy(vec_a, omega_pw), w_sh[0]);
    let d_b = fp61_sub(fp61_dot_lazy(vec_b, omega_pw), w_sh[1]);
    fp61_mul(sigma, fp61_add(d_a, d_b))
}

/// Both residuals of one scalar gate, from one challenge hash: `(one-hot, mask-binding)`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn scalar_gate_residuals(
    pair_seed: &[u8; 16], gate: u64, k_a: &DpfKey, k_b: &DpfKey, vec_a: &[u64], vec_b: &[u64], tw: [u64; 3], omega_pw: &[u64], w_sh: [u64; 2],
) -> (u64, u64) {
    let f = scalar_gate_challenges(pair_seed, gate, k_a, k_b);
    (scalar_one_hot_residual(&f, vec_a, vec_b, tw), scalar_mask_binding_z(f[3], vec_a, vec_b, omega_pw, w_sh))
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
    x_shares: &[[u32; 3]],
    ctx: &mut SpdzLayerContext,
    faults: &FaultInjection,
) -> SplineLayerResult {
    run_gates(x_shares.len(), ctx, !faults.skip_mask_binding, |ctx, rng, auth, pairs, lo, hi| {
        let omega_pw = omega_powers(BUCKET_BITS);
        let mut vec_a = vec![0u64; K_BUCKETS];
        let mut vec_b = vec![0u64; K_BUCKETS];
        let mut out = Vec::with_capacity(hi - lo);

        for (gate, xs) in x_shares.iter().enumerate().take(hi).skip(lo) {
            let g64 = gate as u64;
            let (c, a, b) = (gate % 3, (gate + 1) % 3, (gate + 2) % 3);

            // 1. Dealer ring masks `(r_a, r_b, r_c)`
            let dm = rng.words::<2>(b"dark-nonlin/spline/dealer-mask", g64);
            let (r_a, r_b, r_c) = (dm[0] as u32, (dm[0] >> 32) as u32, dm[1] as u32);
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
            let tw = rng.fp61::<3>(b"dark-nonlin/spline/one-hot-tuple", g64);
            let w_sh = mask_binding_shares(rng, b"dark-nonlin/spline/mask-bind-share", g64, BUCKET_BITS, r_top);

            let (u_c, u_a_honest, u_b_honest) = (xs[c].wrapping_add(r_c), xs[a].wrapping_add(r_a), xs[b].wrapping_add(r_b));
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
            let z_arr = std::array::from_fn(|wi| {
                let w = wires[wi];
                let mut z = wire_zero_check(ctx, auth, 3 * g64 + wi as u64, w, 32);
                if w.party == a && faults.corrupt_eval_a_hide_clear && w.u_w != u_a_honest {
                    z.val[a] = fp61_add(z.val[a], fp61_sub(w.u_w as u64, u_a_honest as u64));
                }
                z
            });

            dpf_eval_full_into(&k_a, &mut vec_a);
            dpf_eval_full_into(&k_b, &mut vec_b);
            let (rz, rb) = scalar_gate_residuals(pairs.seed(c), g64, &k_a, &k_b, &vec_a, &vec_b, tw, &omega_pw, w_sh);

            let (hat_top, hat_low) = ((hat_x >> FRAC_BITS) as usize, (hat_x & ((1u32 << FRAC_BITS) - 1)) as u64);
            let hat_top = hat_top & (K_BUCKETS - 1);
            let (a0_a, a1_a) = (fp61_dot_rot(&vec_a, &table.a0, hat_top), fp61_dot_rot(&vec_a, &table.a1, hat_top));
            let (a0_b, a1_b) = (fp61_dot_rot(&vec_b, &table.a0, hat_top), fp61_dot_rot(&vec_b, &table.a1, hat_top));
            // 4. `r_low` share and 2PC Beaver triple
            let rlow_sh0 = rng.fp61::<1>(b"dark-nonlin/spline/rlow-share", g64)[0];
            let bv = rng.fp61::<5>(b"dark-nonlin/spline/beaver-2pc", g64);
            out.push((eval_linear_term(c, a, b, a0_a, a0_b, a1_a, a1_b, hat_low, r_low, rlow_sh0, &bv), view, z_arr, kb, rz, rb));
        }
        Ok(out)
    })
}

#[inline]
#[allow(clippy::too_many_arguments)]
fn eval_linear_term(
    c: usize, a: usize, b: usize, a0_a: u64, a0_b: u64, a1_a: u64, a1_b: u64,
    hat_low: u64, r_low: u64, r_low_a: u64, bv: &[u64; 5],
) -> [u64; 3] {
    let r_low_b = fp61_sub(r_low, r_low_a);
    let (ba_a, ba_b, bb_a, bb_b, bc_a) = (bv[0], bv[1], bv[2], bv[3], bv[4]);
    let bc_b = fp61_sub(fp61_mul(fp61_add(ba_a, ba_b), fp61_add(bb_a, bb_b)), bc_a);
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
    x_shares: &[[u32; 3]],
    ctx: &mut SpdzLayerContext,
    faults: &FaultInjection,
) -> SplineLayerResult {
    run_gates(x_shares.len(), ctx, !faults.skip_mask_binding, |ctx, rng, auth, pairs, lo, hi| {
        let omega_pw = omega_powers(QUAD_BUCKET_BITS);
        let mut vec_a = [0u64; K_QUAD_BUCKETS];
        let mut vec_b = [0u64; K_QUAD_BUCKETS];
        let mut out = Vec::with_capacity(hi - lo);
        let frac_mask = (1u32 << QUAD_FRAC_BITS) - 1;

        for (gate, xs) in x_shares.iter().enumerate().take(hi).skip(lo) {
            let g64 = gate as u64;
            let (c, a, b) = (gate % 3, (gate + 1) % 3, (gate + 2) % 3);

            let dm = rng.words::<2>(b"dark-nonlin/qspline/dealer-mask", g64);
            let (r_a, r_b, r_c) = (dm[0] as u32 & QUAD_RING_MASK, (dm[0] >> 32) as u32 & QUAD_RING_MASK, dm[1] as u32 & QUAD_RING_MASK);
            let r_full = r_a.wrapping_add(r_b).wrapping_add(r_c) & QUAD_RING_MASK;
            let r_top = (r_full >> QUAD_FRAC_BITS) as usize;
            let alpha_idx = faults.key_alpha(gate, (K_QUAD_BUCKETS - r_top) & (K_QUAD_BUCKETS - 1), K_QUAD_BUCKETS);
            let r_low = (r_full & frac_mask) as u64;
            let r_low_sq = fp61_reduce_u64(r_low * r_low);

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
            let tw = rng.fp61::<3>(b"dark-nonlin/qspline/one-hot-tuple", g64);
            let w_sh = mask_binding_shares(rng, b"dark-nonlin/qspline/mask-bind-share", g64, QUAD_BUCKET_BITS, r_top);

            let u_c = (xs[c] + r_c) & QUAD_RING_MASK;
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
            let z_arr = std::array::from_fn(|wi| {
                let w = wires[wi];
                let mut z = wire_zero_check(ctx, auth, 3 * g64 + wi as u64, w, QUAD_RING_BITS as u32);
                if w.party == a && faults.corrupt_eval_a_hide_clear && w.u_w != u_a_honest {
                    z.val[a] = fp61_add(z.val[a], fp61_sub(w.u_w as u64, u_a_honest as u64));
                }
                z
            });

            dpf_eval_full_into(&k_a, &mut vec_a);
            dpf_eval_full_into(&k_b, &mut vec_b);
            let (rz, rb) = scalar_gate_residuals(pairs.seed(c), g64, &k_a, &k_b, &vec_a, &vec_b, tw, &omega_pw, w_sh);

            let (hat_top, hat_low) = ((hat_x >> QUAD_FRAC_BITS) as usize, (hat_x & frac_mask) as u64);
            let hat_top = hat_top & (K_QUAD_BUCKETS - 1);
            let dot = |v: &[u64], t: &[u64]| fp61_dot_rot(v, t, hat_top);
            let (c0_a, c1_a, c2_a) = (dot(&vec_a, &table.c0), dot(&vec_a, &table.c1), dot(&vec_a, &table.c2));
            let (c0_b, c1_b, c2_b) = (dot(&vec_b, &table.c0), dot(&vec_b, &table.c1), dot(&vec_b, &table.c2));
            let r_sh = rng.fp61::<2>(b"dark-nonlin/qspline/rlow-shares", g64);
            let bv = rng.fp61::<10>(b"dark-nonlin/qspline/beaver-quad", g64);
            let y = eval_quad_term(c, a, b, c0_a, c0_b, c1_a, c1_b, c2_a, c2_b, hat_low, r_low, r_low_sq, &r_sh, &bv);
            out.push((y, view, z_arr, kb, rz, rb));
        }
        Ok(out)
    })
}

#[inline]
pub(crate) fn beaver_mul_2pc(x_a: u64, x_b: u64, y_a: u64, y_b: u64, bv5: &[u64]) -> (u64, u64) {
    let (ba_a, ba_b, bb_a, bb_b, bc_a) = (bv5[0], bv5[1], bv5[2], bv5[3], bv5[4]);
    let bc_b = fp61_sub(fp61_mul(fp61_add(ba_a, ba_b), fp61_add(bb_a, bb_b)), bc_a);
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
    hat_low: u64, r_low: u64, r_low_sq: u64, r_sh: &[u64; 2], bv: &[u64; 10],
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

    let (lin_a, lin_b) = beaver_mul_2pc(slope_a, slope_b, r1_a, r1_b, &bv[0..5]);
    let (quad_a, quad_b) = beaver_mul_2pc(c2_a, c2_b, r2_a, r2_b, &bv[5..10]);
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
    /// residual non-zero. Tooth: the residual with that term dropped (`nu = 0` in the formula) is zero.
    #[test]
    fn zero_vector_caught_only_by_the_nu_term() {
        let (ka, kb) = dpf_gen(BUCKET_BITS, 77, 0, P61, [8; 16], [9; 16]);
        let (va, vb) = (dpf_eval_full(&ka), dpf_eval_full(&kb));
        assert!(va.iter().zip(&vb).all(|(&x, &y)| fp61_add(x, y) == 0), "beta = 0 reconstructs the zero vector");
        let seeds = evaluator_pair_seeds();
        let rz = scalar_one_hot_residual(&scalar_gate_challenges(&seeds[0], 3, &ka, &kb), &va, &vb, [11, 12, 13]);
        assert_ne!(rz, 0, "the nu term must reject the zero vector");
        // Weakened checker: the same sketch without the nu term.
        let gc = GateCoeffs { lambda: Vec::new(), mu: 0, nu: 0, rho: 1, sigma: Vec::new() };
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
