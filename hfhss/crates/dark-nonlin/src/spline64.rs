//! 64-bucket cubic `DPF` spline (`SiLU`) for the 3-custodian rotating-dealer protocol of [`crate::spline3pc`].
//!
//! - **Table.** 64 knots `x_b = x_min + b h` (`h = width / 64`); per bucket a cubic in `u = (x - x_b) / h`
//!   interpolated at the four Chebyshev nodes of `[-1, 1]`. The protocol evaluates bucket `x_top + carry` at
//!   `dx = x_low - carry * 2^F`, so every cubic must be accurate on `[x_b - h, x_b + h)`; on `[-8, 8)`
//!   ([`SplineTable64Cubic::sup_error`] sweeps every ring point and both carries) the error is `1.0e-5`.
//!   A quadratic on the same 64 buckets reaches only `2e-4`, hence degree 3.
//! - **Fixed point.** Ring `Z_{2^18}` (6 bucket bits, `F = 12` fraction bits); coefficients are stored per
//!   `tick^j` at `Q54`, so `c_3` keeps `54 - 36 = 18` fractional bits and every output `|y| < 16` (domains up to
//!   `[-16, 16)`) stays below `2^58`, the exact-unwrap bound of [`crate::convert`].
//! - **Gate.** As in the quadratic gate: the dealer masks the input, a `DPF` at `-r_top` rotates the table,
//!   evaluators `a`, `b` dot it with each coefficient column, and the cubic in `dx = hat_low - r_low` is evaluated
//!   inside the authenticated MPC of [`crate::mask_bind`] (step 6: `[r_low]` from the tied bits, three Beaver
//!   products with the MAC preprocessor's triples). The earlier construction, where the dealer dealt 2-of-2 shares
//!   of `r_low, r_low^2, r_low^3` and three 2PC triples, is [`FaultInjection::legacy_scalar_output`].
//! - **Batched `EvalFull`.** Gates run in pairs and their four keys (`k_a`, `k_b` of each) expand together with
//!   [`crate::dpf::dpf_eval_full_batch4`]: every GGM level uses the 4-way permutation, including the root.
//! - **Valid domain.** `[x_min, x_min + width - h)`: an input in the top bucket whose low bits carry wraps
//!   to bucket 0, and inputs outside the ring window wrap mod `2^18`. Callers pick `width` from a public bound.

use crate::dpf::{dpf_eval_full_batch4, dpf_eval_full_into, dpf_gen, DpfKey};
use crate::field61::{fp61_add, fp61_dot_rot, fp61_from_i64, fp61_mul, fp61_reduce_u64, fp61_sub, P61};
use crate::mask_bind::{BindFlags, BindPrep, BindSpec};
use crate::prg::DrawRange;
use crate::spline3pc::{
    beaver_mul_2pc, blend_scalar_adjacent_leaf_slots, gate_wires, omega_powers, run_gates, scalar_bind_finish, scalar_bind_output, scalar_bind_prepare,
    scalar_gate_challenges, scalar_one_hot_residual, DealerTranscriptView, FaultInjection, PairSeeds, SpdzLayerContext, SplineError,
    SplineLayerResult, Wire, WireAuth,
};

pub const K64: usize = 64;
pub const BUCKET_BITS64: usize = 6;
pub const FRAC_BITS64: usize = 12;
pub const RING_BITS64: usize = BUCKET_BITS64 + FRAC_BITS64;
pub const RING_MASK64: u32 = (1u32 << RING_BITS64) - 1;
pub const OUT_SCALE_BITS64: u32 = 54;
/// `DPF` key bytes per evaluator per gate (`20 + 16 * (6 - 3) + 64`).
pub const DPF_KEY_BYTES64: usize = 20 + 16 * (BUCKET_BITS64 - 3) + 64;
/// Online bytes per gate of the legacy output ([`FaultInjection::legacy_scalar_output`]): `u_c` to `a` and `b`,
/// `u_a <-> u_b` (3-byte ring elements), the two blinded `Fp61` values the dealer sees, and three 2PC Beaver
/// openings (`e, f` both ways, 8 bytes each). The default path's authenticated inputs and openings are not counted.
pub const ONLINE_BYTES_PER_GATE64: usize = 2 * 3 + 2 * 3 + 2 * 8 + 3 * 2 * 2 * 8;

fn silu(x: f64) -> f64 {
    x / (1.0 + (-x).exp())
}

/// Solve the 4x4 Vandermonde system `sum_j c_j u_i^j = y_i`.
fn cubic_through(us: &[f64; 4], ys: &[f64; 4]) -> [f64; 4] {
    let mut m = [[0f64; 5]; 4];
    for i in 0..4 {
        for j in 0..4 {
            m[i][j] = us[i].powi(j as i32);
        }
        m[i][4] = ys[i];
    }
    for col in 0..4 {
        let piv = (col..4).max_by(|&a, &b| m[a][col].abs().total_cmp(&m[b][col].abs())).unwrap();
        m.swap(col, piv);
        for row in 0..4 {
            if row != col {
                let f = m[row][col] / m[col][col];
                for k in col..5 {
                    m[row][k] -= f * m[col][k];
                }
            }
        }
    }
    std::array::from_fn(|j| m[j][4] / m[j][j])
}

/// Public 64-bucket cubic table over `Fp61` (`c[j][b]` multiplies `dx^j`, `dx` in ticks, output `Q54`).
#[derive(Clone, Debug)]
pub struct SplineTable64Cubic {
    pub x_min: f64,
    pub width: f64,
    pub c: [[u64; K64]; 4],
}

impl SplineTable64Cubic {
    pub fn silu() -> Self {
        Self::silu_range(-8.0, 16.0)
    }

    pub fn silu_range(x_min: f64, width: f64) -> Self {
        Self::from_fn(x_min, width, silu)
    }

    pub fn from_fn(x_min: f64, width: f64, f: impl Fn(f64) -> f64) -> Self {
        let h = width / K64 as f64;
        let nodes: [f64; 4] = std::array::from_fn(|i| ((2 * i + 1) as f64 * std::f64::consts::PI / 8.0).cos());
        let mut c = [[0u64; K64]; 4];
        for b in 0..K64 {
            let knot = x_min + b as f64 * h;
            let poly = cubic_through(&nodes, &nodes.map(|u| f(knot + u * h)));
            for (j, &pj) in poly.iter().enumerate() {
                let scale = (2f64).powi(OUT_SCALE_BITS64 as i32 - (j * FRAC_BITS64) as i32);
                c[j][b] = fp61_from_i64((pj * scale).round() as i64);
            }
        }
        Self { x_min, width, c }
    }

    pub fn tick(&self) -> f64 {
        self.width / ((1u64 << RING_BITS64) as f64)
    }

    /// Ring encoding of `x` (no clamping: the caller keeps `x` inside the valid domain).
    pub fn encode_ring(&self, x: f64) -> u32 {
        (((x - self.x_min) / self.tick()).round() as i64 as u32) & RING_MASK64
    }

    /// Exact fixed-point value of bucket `b` at signed tick offset `dx` (what the 3PC gate opens to).
    pub fn eval_bucket_fp61(&self, b: usize, dx: i64) -> u64 {
        let mut acc = 0u64;
        let mut pw = 1i64;
        for j in 0..4 {
            acc = fp61_add(acc, fp61_mul(self.c[j][b & (K64 - 1)], fp61_from_i64(pw)));
            pw *= dx;
        }
        acc
    }

    pub fn decode_fp61_f64(y: u64) -> f64 {
        let s = if y <= P61 / 2 { y as i64 } else { -((P61 - y) as i64) };
        s as f64 / (2f64).powi(OUT_SCALE_BITS64 as i32)
    }

    /// Sup error against `f` over every ring point of the valid domain and both carry cases.
    pub fn sup_error(&self, f: impl Fn(f64) -> f64) -> f64 {
        let frac = 1i64 << FRAC_BITS64;
        let top_valid = (1u32 << RING_BITS64) - (1u32 << FRAC_BITS64);
        let mut worst = 0f64;
        for xr in 0..top_valid {
            let x = self.x_min + xr as f64 * self.tick();
            let (b, low) = ((xr >> FRAC_BITS64) as usize, (xr as i64) & (frac - 1));
            let want = f(x);
            let e0 = (Self::decode_fp61_f64(self.eval_bucket_fp61(b, low)) - want).abs();
            let e1 = (Self::decode_fp61_f64(self.eval_bucket_fp61(b + 1, low - frac)) - want).abs();
            worst = worst.max(e0).max(e1);
        }
        worst
    }
}

pub fn share_u18_3pc(x_ring: u32, seed: &[u8], tag: u64) -> [u32; 3] {
    let sh = crate::tables::share_u32_3pc(x_ring & RING_MASK64, seed, tag);
    let (x0, x1) = (sh[0] & RING_MASK64, sh[1] & RING_MASK64);
    [x0, x1, x_ring.wrapping_sub(x0).wrapping_sub(x1) & RING_MASK64]
}

/// Dealer and broadcast phase of one gate, up to (not including) `EvalFull`.
struct Prep {
    gate: usize,
    roles: (usize, usize, usize),
    k_a: DpfKey,
    k_b: DpfKey,
    hat_x: u32,
    r_low: u64,
    view: DealerTranscriptView,
    wa: [WireAuth; 3],
    tw: [u64; 3],
    bind: BindPrep,
}

const SPEC64: BindSpec = BindSpec { k_bits: BUCKET_BITS64, frac_bits: FRAC_BITS64, payload_len: 1 };

fn prep_gate(ctx: &SpdzLayerContext, rng: &DrawRange, auth: &DrawRange, gate: usize, xs: &impl crate::convert::SplineInput, faults: &FaultInjection) -> Prep {
    let g64 = gate as u64;
    let (c, a, b) = (gate % 3, (gate + 1) % 3, (gate + 2) % 3);
    let dm = rng.words::<2>(b"dark-nonlin/cspline64/dealer-mask", g64);
    let (r_a, r_b, r_c) = (dm[0] as u32 & RING_MASK64, (dm[0] >> 32) as u32 & RING_MASK64, dm[1] as u32 & RING_MASK64);
    let (input_tags, xs) = (xs.tags(), xs.words());
    let (x_c, r_c) = faults.own_share(gate, xs[c], r_c, FRAC_BITS64, RING_BITS64);

    let r_full = r_a.wrapping_add(r_b).wrapping_add(r_c) & RING_MASK64;
    let r_top = (r_full >> FRAC_BITS64) as usize;
    let alpha_idx = faults.key_alpha(gate, (K64 - r_top) & (K64 - 1), K64);
    let r_low = (r_full & ((1u32 << FRAC_BITS64) - 1)) as u64;

    let dpf_bytes = rng.bytes::<32>(b"dark-nonlin/cspline64/dpf-seeds", g64);
    let (mut k_a, mut k_b) = dpf_gen(BUCKET_BITS64, alpha_idx, faults.beta(gate), P61, dpf_bytes[0..16].try_into().unwrap(), dpf_bytes[16..32].try_into().unwrap());
    if let Some((fg, delta)) = faults.corrupt_dpf_leaf_delta {
        if fg == gate {
            k_a.leaf_cw[0] = fp61_add(k_a.leaf_cw[0], fp61_reduce_u64(delta));
        }
    }
    if let Some((fg, delta)) = faults.blend_adjacent_leaf_delta {
        if fg == gate {
            blend_scalar_adjacent_leaf_slots(&mut k_a, &mut k_b, alpha_idx, delta);
        }
    }
    faults.scalar_key_faults(gate, BUCKET_BITS64, alpha_idx, &mut k_a, &mut k_b);
    let tw = auth.fp61_at::<3>(b"dark-nonlin/bind/one-hot-tuple", 3 * g64, 0);

    let u_c = (x_c + r_c) & RING_MASK64;
    let u_a_honest = (xs[a] + r_a) & RING_MASK64;
    let u_b = (xs[b] + r_b) & RING_MASK64;
    let u_a_wire = match faults.corrupt_eval_a_u_delta {
        Some((fg, d)) if fg == gate => u_a_honest.wrapping_add(d) & RING_MASK64,
        _ => u_a_honest,
    };
    let hat_x = u_a_wire.wrapping_add(u_b).wrapping_add(u_c) & RING_MASK64;

    let blinds = rng.fp61::<2>(b"dark-nonlin/cspline64/blind-pads", g64);
    let view = DealerTranscriptView {
        blinded_pub_a: fp61_add(u_a_wire as u64, blinds[0]),
        blinded_pub_b: fp61_add(u_b as u64, blinds[1]),
    };
    let wires = [
        Wire { party: c, x_p: xs[c], r_p: r_c, u_w: u_c, s_bl: 0 },
        Wire { party: a, x_p: xs[a], r_p: r_a, u_w: u_a_wire, s_bl: blinds[0] },
        Wire { party: b, x_p: xs[b], r_p: r_b, u_w: u_b, s_bl: blinds[1] },
    ];
    let wa = gate_wires(ctx, auth, g64, input_tags, &wires, RING_BITS64 as u32, a, u_a_honest, faults);
    let bind = scalar_bind_prepare(ctx, auth, g64, &SPEC64, gate, faults, &wa, [r_c, r_a, r_b], alpha_idx);
    Prep { gate, roles: (c, a, b), k_a, k_b, hat_x, r_low, view, wa, tw, bind }
}

type GateOut = ([u64; 3], DealerTranscriptView, Vec<crate::field61::AuthShare3>, usize, u64, BindFlags);

/// Per-chunk context of [`finish_gate`].
struct Fin<'a> {
    ctx: &'a SpdzLayerContext,
    auth: &'a DrawRange,
    rng: &'a DrawRange,
    pairs: &'a PairSeeds,
    omega_pw: &'a [u64],
    faults: &'a FaultInjection,
}

fn finish_gate(table: &SplineTable64Cubic, f: &Fin, p: Prep, vec_a: &[u64; K64], vec_b: &[u64; K64]) -> Result<GateOut, SplineError> {
    let (rng, pairs) = (f.rng, f.pairs);
    let g64 = p.gate as u64;
    let (c, a, b) = p.roles;
    let rz = scalar_one_hot_residual(&scalar_gate_challenges(pairs.seed(c), g64, &p.k_a, &p.k_b), vec_a, vec_b, p.tw);
    let hat_top = (p.hat_x >> FRAC_BITS64) as usize;
    let hl = (p.hat_x & ((1u32 << FRAC_BITS64) - 1)) as u64;
    let hat_top = hat_top & (K64 - 1);
    let ca: [u64; 4] = std::array::from_fn(|j| fp61_dot_rot(vec_a, &table.c[j], hat_top));
    let cb: [u64; 4] = std::array::from_fn(|j| fp61_dot_rot(vec_b, &table.c[j], hat_top));
    if !f.faults.legacy_scalar_output {
        let co: [(u64, u64); 4] = std::array::from_fn(|j| (ca[j], cb[j]));
        let (y, zs, fl) = scalar_bind_output(f.ctx, f.auth, &p.bind, &p.wa, vec_a, vec_b, f.omega_pw, &co, &table.c.each_ref().map(|v| v.as_slice()), hat_top, hl, p.gate, f.faults);
        return Ok((y, p.view, zs, DPF_KEY_BYTES64, rz, fl));
    }
    let (zs, fl) = scalar_bind_finish(f.ctx, f.auth, &p.bind, &p.wa, vec_a, vec_b, f.omega_pw, f.faults);
    // Legacy: the key dealer's 2-of-2 shares of `r_low^j`, then local shares of `dx^j = (hl - r_low)^j`.
    let rs = rng.fp61::<3>(b"dark-nonlin/cspline64/rpow-shares", g64);
    let r = f.faults.dealt_r_low(p.gate, p.r_low);
    let (r1, r2, r3) = (r, r * r, r * r * r);
    let (r1a, r2a, r3a) = (rs[0], rs[1], rs[2]);
    let (r1b, r2b, r3b) = (fp61_sub(r1, r1a), fp61_sub(r2, r2a), fp61_sub(r3, r3a));
    let (hl2, hl3) = (hl * hl, hl * hl * hl);
    let m = |x: u64, y: u64| fp61_mul(fp61_reduce_u64(x), y);
    let d1a = fp61_sub(hl, r1a);
    let d1b = fp61_sub(0, r1b);
    let d2a = fp61_add(fp61_sub(hl2, m(2 * hl, r1a)), r2a);
    let d2b = fp61_add(fp61_sub(0, m(2 * hl, r1b)), r2b);
    let d3a = fp61_sub(fp61_add(fp61_sub(hl3, m(3 * hl2, r1a)), m(3 * hl, r2a)), r3a);
    let d3b = fp61_sub(fp61_add(fp61_sub(0, m(3 * hl2, r1b)), m(3 * hl, r2b)), r3b);
    let bv = rng.fp61::<15>(b"dark-nonlin/cspline64/beaver-cubic", g64);
    let (p1a, p1b) = beaver_mul_2pc(ca[1], cb[1], d1a, d1b, &bv[0..5], f.faults.legacy_triple_delta(p.gate));
    let (p2a, p2b) = beaver_mul_2pc(ca[2], cb[2], d2a, d2b, &bv[5..10], 0);
    let (p3a, p3b) = beaver_mul_2pc(ca[3], cb[3], d3a, d3b, &bv[10..15], 0);
    let mut y = [0u64; 3];
    y[c] = 0;
    y[a] = fp61_add(fp61_add(ca[0], p1a), fp61_add(p2a, p3a));
    y[b] = fp61_add(fp61_add(cb[0], p1b), fp61_add(p2b, p3b));
    Ok((y, p.view, zs, DPF_KEY_BYTES64, rz, fl))
}

/// 3-custodian 64-bucket cubic spline layer on `Z_{2^18}` input shares; `Fp61` output shares at `Q54`.
/// Pairs of gates share one [`dpf_eval_full_batch4`] call.
pub fn eval_cubic64_spline_layer_3pc(
    table: &SplineTable64Cubic,
    x_shares: &[impl crate::convert::SplineInput],
    ctx: &mut SpdzLayerContext,
    faults: &FaultInjection,
) -> SplineLayerResult {
    run_gates(x_shares.len(), ctx, !faults.skip_one_hot, |ctx, rng, auth, pairs, lo, hi| {
        let omega_pw = omega_powers(BUCKET_BITS64);
        let fin = Fin { ctx, auth, rng, pairs, omega_pw: &omega_pw, faults };
        let mut out = Vec::with_capacity(hi - lo);
        let mut g = lo;
        while g < hi {
            if g + 1 < hi {
                let p0 = prep_gate(ctx, rng, auth, g, &x_shares[g], faults);
                let p1 = prep_gate(ctx, rng, auth, g + 1, &x_shares[g + 1], faults);
                let (mut va0, mut vb0, mut va1, mut vb1) = ([0u64; K64], [0u64; K64], [0u64; K64], [0u64; K64]);
                dpf_eval_full_batch4([&p0.k_a, &p0.k_b, &p1.k_a, &p1.k_b], [&mut va0, &mut vb0, &mut va1, &mut vb1]);
                out.push(finish_gate(table, &fin, p0, &va0, &vb0)?);
                out.push(finish_gate(table, &fin, p1, &va1, &vb1)?);
                g += 2;
            } else {
                let p0 = prep_gate(ctx, rng, auth, g, &x_shares[g], faults);
                let (mut va, mut vb) = ([0u64; K64], [0u64; K64]);
                dpf_eval_full_into(&p0.k_a, &mut va);
                dpf_eval_full_into(&p0.k_b, &mut vb);
                out.push(finish_gate(table, &fin, p0, &va, &vb)?);
                g += 1;
            }
        }
        Ok(out)
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cubic64_silu_sup_error_on_minus8_8() {
        let t = SplineTable64Cubic::silu();
        let e = t.sup_error(silu);
        assert!(e < 5e-5, "sup error {e}");
        assert!(e > 1e-7, "suspiciously exact: {e}");
    }

    #[test]
    fn cubic64_3pc_matches_silu_spdz_verifies_and_rejects_tampering() {
        let t = SplineTable64Cubic::silu();
        let sup = t.sup_error(silu);
        let xs: Vec<f64> = (0..301).map(|i| -7.9 + 15.6 * (i as f64) / 300.0).collect();
        let shares: Vec<[u32; 3]> = xs.iter().enumerate().map(|(i, &x)| share_u18_3pc(t.encode_ring(x), b"c64", i as u64)).collect();
        let mut ctx = SpdzLayerContext::new([0x44; 16]);
        let (ys, views, kb) = eval_cubic64_spline_layer_3pc(&t, &shares, &mut ctx, &FaultInjection::default()).unwrap();
        ctx.verify_layer_batch(b"c64-test").unwrap();
        assert_eq!((views.len(), kb), (xs.len(), DPF_KEY_BYTES64));
        for (i, (&x, y)) in xs.iter().zip(&ys).enumerate() {
            let xq = t.x_min + (t.encode_ring(x) as f64) * t.tick();
            let got = SplineTable64Cubic::decode_fp61_f64(fp61_add(fp61_add(y[0], y[1]), y[2]));
            assert!((got - silu(xq)).abs() <= sup + 1e-12, "gate {i}: x {x} got {got} want {}", silu(xq));
        }
        let mut ctx2 = SpdzLayerContext::new([0x45; 16]);
        let bad = FaultInjection { corrupt_dpf_leaf_delta: Some((7, 5)), ..Default::default() };
        assert!(matches!(eval_cubic64_spline_layer_3pc(&t, &shares, &mut ctx2, &bad), Err(SplineError::OneHotCheckFailed { .. })));
        let mut ctx3 = SpdzLayerContext::new([0x46; 16]);
        let lie = FaultInjection { corrupt_eval_a_u_delta: Some((11, 3)), corrupt_eval_a_hide_clear: true, ..Default::default() };
        eval_cubic64_spline_layer_3pc(&t, &shares, &mut ctx3, &lie).unwrap();
        assert!(ctx3.verify_layer_batch(b"c64-test").is_err(), "a lying evaluator passed the MAC check");
    }
}
