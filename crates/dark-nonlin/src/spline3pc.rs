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
//! Fiat–Shamir `B61Ext5` check per layer covers all gates. The DPF unit-sum check (`sum_i DPF(i) == 1`)
//! catches a malformed leaf correction word; it does not prove the key is a unit vector at `-r_top`.
//!
//! ## PRGs
//! The DPF GGM tree expands seeds with `TurboSHAKE128` ([`crate::dpf`]); every dealer stream and the
//! Fiat–Shamir challenge use `TurboSHAKE256` ([`crate::turboshake`]).

use crate::dpf::{dpf_eval_full_into, dpf_gen, DpfKey};
use crate::field61::{fp61_add, fp61_mul, fp61_neg, fp61_sub, AuthShare3, B61Ext5, P61};
use crate::prg::DrawRange;
use crate::tables::{SplineTable4096, BUCKET_BITS, FRAC_BITS, K_BUCKETS};

pub use crate::spdz::SpdzLayerContext;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SplineError {
    MalformedDpfUnitSum { gate: usize, got_sum: u64 },
    DealerBroadcastMismatch { gate: usize },
    SpdzMacCheckFailed { residual: B61Ext5, opened_sum: B61Ext5 },
    ResidualCommitmentMismatch { party: usize },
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
}

pub(crate) type GateChunkResult = Result<Vec<([u64; 3], DealerTranscriptView, [AuthShare3; 3], usize)>, SplineError>;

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
    eval_chunk: impl Fn(&SpdzLayerContext, &DrawRange, &DrawRange, usize, usize) -> GateChunkResult + Sync,
) -> SplineLayerResult {
    if n == 0 {
        return Ok((Vec::new(), Vec::new(), 0));
    }
    let ctx_ro: &SpdzLayerContext = ctx;
    let gate_rng = ctx_ro.prg().reserve(n as u64);
    let auth_rng = ctx_ro.prg().reserve(3 * n as u64);
    let workers = std::thread::available_parallelism().map(|p| p.get()).unwrap_or(4).min(24);
    let results: Vec<_> = if n >= 16 && workers > 1 {
        let chunk = n.div_ceil(workers);
        let f = &eval_chunk;
        let (g, a) = (&gate_rng, &auth_rng);
        std::thread::scope(|s| {
            let handles: Vec<_> = (0..n).step_by(chunk).map(|lo| s.spawn(move || f(ctx_ro, g, a, lo, (lo + chunk).min(n)))).collect();
            let mut all = Vec::with_capacity(n);
            for h in handles { all.extend(h.join().unwrap()?); }
            Ok(all)
        })?
    } else {
        eval_chunk(ctx_ro, &gate_rng, &auth_rng, 0, n)?
    };

    let (mut outputs, mut views, mut kb_out) = (Vec::with_capacity(n), Vec::with_capacity(n), 0);
    let mut zs = Vec::with_capacity(3 * n);
    for (y, v, z, kb) in results { outputs.push(y); views.push(v); zs.extend_from_slice(&z); kb_out = kb; }
    ctx.record_zero_checks(&zs);
    Ok((outputs, views, kb_out))
}

pub fn eval_spline_layer_3pc(
    table: &SplineTable4096,
    x_shares: &[[u32; 3]],
    ctx: &mut SpdzLayerContext,
    faults: &FaultInjection,
) -> SplineLayerResult {
    run_gates(x_shares.len(), ctx, |ctx, rng, auth, lo, hi| {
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
            let alpha_idx = (K_BUCKETS - ((r_full >> FRAC_BITS) as usize)) & (K_BUCKETS - 1);
            let r_low = (r_full & ((1u32 << FRAC_BITS) - 1)) as u64;

            // 2. DPF root seeds `(seed0, seed1)`
            let dpf_bytes = rng.bytes::<32>(b"dark-nonlin/spline/dpf-seeds", g64);
            let seed0: [u8; 16] = dpf_bytes[0..16].try_into().unwrap();
            let seed1: [u8; 16] = dpf_bytes[16..32].try_into().unwrap();
            let (mut k_a, k_b): (DpfKey, DpfKey) = dpf_gen(BUCKET_BITS, alpha_idx, 1, P61, seed0, seed1);
            let kb = 20 + 16 * k_a.s_cw.len() + 64;
            if let Some((fg, delta)) = faults.corrupt_dpf_leaf_delta {
                if fg == gate { k_a.leaf_cw[0] = fp61_add(k_a.leaf_cw[0], delta % P61); }
            }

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
            let unit_sum = fp61_add(vec_a.iter().fold(0, |s, &v| fp61_add(s, v)), vec_b.iter().fold(0, |s, &v| fp61_add(s, v)));
            if unit_sum != 1 { return Err(SplineError::MalformedDpfUnitSum { gate, got_sum: unit_sum }); }

            let (hat_top, hat_low) = ((hat_x >> FRAC_BITS) as usize, (hat_x & ((1u32 << FRAC_BITS) - 1)) as u64);
            let (mut a0_a, mut a1_a, mut a0_b, mut a1_b) = (0u64, 0u64, 0u64, 0u64);
            for i in 0..K_BUCKETS {
                let idx = (i + hat_top) & (K_BUCKETS - 1);
                a0_a = fp61_add(a0_a, fp61_mul(vec_a[i], table.a0[idx]));
                a1_a = fp61_add(a1_a, fp61_mul(vec_a[i], table.a1[idx]));
                a0_b = fp61_add(a0_b, fp61_mul(vec_b[i], table.a0[idx]));
                a1_b = fp61_add(a1_b, fp61_mul(vec_b[i], table.a1[idx]));
            }
            // 4. `r_low` share and 2PC Beaver triple
            let rlow_sh0 = rng.fp61::<1>(b"dark-nonlin/spline/rlow-share", g64)[0];
            let bv = rng.fp61::<5>(b"dark-nonlin/spline/beaver-2pc", g64);
            out.push((eval_linear_term(c, a, b, a0_a, a0_b, a1_a, a1_b, hat_low, r_low, rlow_sh0, &bv), view, z_arr, kb));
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
    run_gates(x_shares.len(), ctx, |ctx, rng, auth, lo, hi| {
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
            let alpha_idx = (K_QUAD_BUCKETS - ((r_full >> QUAD_FRAC_BITS) as usize)) & (K_QUAD_BUCKETS - 1);
            let r_low = (r_full & frac_mask) as u64;
            let r_low_sq = (r_low * r_low) % P61;

            let dpf_bytes = rng.bytes::<32>(b"dark-nonlin/qspline/dpf-seeds", g64);
            let seed0: [u8; 16] = dpf_bytes[0..16].try_into().unwrap();
            let seed1: [u8; 16] = dpf_bytes[16..32].try_into().unwrap();
            let (mut k_a, k_b): (DpfKey, DpfKey) = dpf_gen(QUAD_BUCKET_BITS, alpha_idx, 1, P61, seed0, seed1);
            let kb = 20 + 16 * k_a.s_cw.len() + 64;
            if let Some((fg, delta)) = faults.corrupt_dpf_leaf_delta {
                if fg == gate { k_a.leaf_cw[0] = fp61_add(k_a.leaf_cw[0], delta % P61); }
            }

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
            let unit_sum = fp61_add(vec_a.iter().fold(0, |s, &v| fp61_add(s, v)), vec_b.iter().fold(0, |s, &v| fp61_add(s, v)));
            if unit_sum != 1 { return Err(SplineError::MalformedDpfUnitSum { gate, got_sum: unit_sum }); }

            let (hat_top, hat_low) = ((hat_x >> QUAD_FRAC_BITS) as usize, (hat_x & frac_mask) as u64);
            let (mut c0_a, mut c1_a, mut c2_a, mut c0_b, mut c1_b, mut c2_b) = (0u64, 0u64, 0u64, 0u64, 0u64, 0u64);
            for i in 0..K_QUAD_BUCKETS {
                let idx = (i + hat_top) & (K_QUAD_BUCKETS - 1);
                c0_a = fp61_add(c0_a, fp61_mul(vec_a[i], table.c0[idx]));
                c1_a = fp61_add(c1_a, fp61_mul(vec_a[i], table.c1[idx]));
                c2_a = fp61_add(c2_a, fp61_mul(vec_a[i], table.c2[idx]));
                c0_b = fp61_add(c0_b, fp61_mul(vec_b[i], table.c0[idx]));
                c1_b = fp61_add(c1_b, fp61_mul(vec_b[i], table.c1[idx]));
                c2_b = fp61_add(c2_b, fp61_mul(vec_b[i], table.c2[idx]));
            }
            let r_sh = rng.fp61::<2>(b"dark-nonlin/qspline/rlow-shares", g64);
            let bv = rng.fp61::<10>(b"dark-nonlin/qspline/beaver-quad", g64);
            let y = eval_quad_term(c, a, b, c0_a, c0_b, c1_a, c1_b, c2_a, c2_b, hat_low, r_low, r_low_sq, &r_sh, &bv);
            out.push((y, view, z_arr, kb));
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
    let hl_sq = (hat_low * hat_low) % P61;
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
