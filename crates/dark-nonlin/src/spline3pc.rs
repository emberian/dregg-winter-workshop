//! 3-Custodian Rotating-Dealer `DPF`-Shifted Taylor Splines with `B61Ext5` SPDZ Linear MACs.
//!
//! ## Privacy Threshold = 1 Corrupt Custodian
//! - Role rotation per gate `g`: `(Dealer = c, EvalA = (c+1)%3, EvalB = (c+2)%3)`.
//! - Dealer `c` sends `u_c = x_c + r_c (mod 2^32)` ONE-WAY to `EvalA` and `EvalB`.
//! - `EvalA` and `EvalB` exchange `u_A, u_B` ONLY with each other — NEVER back to Dealer `c`!
//! - Malicious integrity: verifiable DPF unit seed-sum `sum_i DPF(i) == 1 (mod p61)` + ONE batched
//!   `B61Ext5` SPDZ linear MAC check per layer (`1 / p61^5 < 2^-304` soundness, zero `Shout` overhead!).

use crate::dpf::{dpf_eval_full_into, dpf_gen, DpfKey};
use crate::field61::{fp61_add, fp61_mul, fp61_sub, AuthShare3, B61Ext5, P61};
use crate::tables::{SplineTable4096, BUCKET_BITS, FRAC_BITS, K_BUCKETS};
use crate::turboshake::{ts256_domain_bytes, ts256_domain_words, ts256_fp61_vec};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SplineError {
    MalformedDpfUnitSum { gate: usize, got_sum: u64 },
    DealerBroadcastMismatch { gate: usize },
    SpdzMacCheckFailed { residual: B61Ext5, opened_sum: B61Ext5 },
}

/// Structural view observed by Dealer `c` during gate execution: contains ONLY blinded `pub_a, pub_b`
/// (`u_a + s_a mod p61`, `u_b + s_b mod p61`), NEVER `u_a`, `u_b`, or `hat_x`!
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DealerTranscriptView {
    pub blinded_pub_a: u64,
    pub blinded_pub_b: u64,
}

pub type SplineLayerResult = Result<(Vec<[u64; 3]>, Vec<DealerTranscriptView>, usize), SplineError>;

#[derive(Clone, Debug)]
pub struct SpdzLayerContext {
    pub alpha_shares: [B61Ext5; 3],
    pub prg_seed: [u8; 16],
    zero_checks: Vec<AuthShare3>,
}

impl SpdzLayerContext {
    pub fn new(master_seed: [u8; 16]) -> Self {
        let a0 = B61Ext5(ts256_fp61_vec::<5>(&master_seed, b"dark-nonlin/spdz-alpha", 0));
        let a1 = B61Ext5(ts256_fp61_vec::<5>(&master_seed, b"dark-nonlin/spdz-alpha", 1));
        let a2 = B61Ext5(ts256_fp61_vec::<5>(&master_seed, b"dark-nonlin/spdz-alpha", 2));
        Self { alpha_shares: [a0, a1, a2], prg_seed: master_seed, zero_checks: Vec::new() }
    }

    #[inline]
    pub fn alpha(&self) -> B61Ext5 { self.alpha_shares[0].add(self.alpha_shares[1]).add(self.alpha_shares[2]) }

    /// Domain-separated `TurboSHAKE256` authenticated scalar share generation (`0` byte reuse).
    #[inline]
    pub fn auth_det_scalar(prg_seed: &[u8; 16], alpha: B61Ext5, nonce: u64, clear_v: u64) -> AuthShare3 {
        let v = clear_v % P61;
        let st = ts256_fp61_vec::<12>(prg_seed, b"dark-nonlin/spdz-auth", nonce);
        let r0 = st[0];
        let r1 = st[1];
        let r2 = fp61_sub(v, fp61_add(r0, r1));
        let m0 = B61Ext5([st[2], st[3], st[4], st[5], st[6]]);
        let m1 = B61Ext5([st[7], st[8], st[9], st[10], st[11]]);
        let m2 = alpha.scale_base(v).sub(m0).sub(m1);
        AuthShare3 { val: [r0, r1, r2], mac: [m0, m1, m2] }
    }

    /// Execute ONE parallelized batched `B61Ext5` SPDZ linear MAC check across all recorded layer broadcasts.
    pub fn verify_layer_batch(&self, challenge_seed: &[u8]) -> Result<(), SplineError> {
        let ch_slice = &challenge_seed[..challenge_seed.len().min(64)];
        let n = self.zero_checks.len();
        let workers = std::thread::available_parallelism().map(|p| p.get()).unwrap_or(4).min(24);
        let eval_slice = |base: usize, zs: &[AuthShare3]| -> (B61Ext5, [B61Ext5; 3]) {
            let mut os = B61Ext5::ZERO;
            let mut ma = [B61Ext5::ZERO; 3];
            for (b3, trio) in zs.chunks(3).enumerate() {
                let raw15 = ts256_fp61_vec::<15>(ch_slice, b"dark-nonlin/spdz-chal3", (base / 3 + b3) as u64 + 1);
                for (sub, z) in trio.iter().enumerate() {
                    let chi = B61Ext5(raw15[5 * sub..5 * (sub + 1)].try_into().unwrap());
                    let z_open = fp61_add(fp61_add(z.val[0], z.val[1]), z.val[2]);
                    os = os.add(chi.scale_base(z_open));
                    for (acc, &zm) in ma.iter_mut().zip(z.mac.iter()) { *acc = acc.add(chi.mul(zm)); }
                }
            }
            (os, ma)
        };
        let (opened_sum, mac_acc) = if n >= 96 && workers > 1 {
            let chunk = (n.div_ceil(workers * 3)) * 3;
            std::thread::scope(|s| {
                let hs: Vec<_> = self.zero_checks.chunks(chunk).enumerate().map(|(ci, ch)| s.spawn(move || eval_slice(ci * chunk, ch))).collect();
                let (mut os, mut ma) = (B61Ext5::ZERO, [B61Ext5::ZERO; 3]);
                for h in hs {
                    let (o, m) = h.join().unwrap();
                    os = os.add(o);
                    for k in 0..3 { ma[k] = ma[k].add(m[k]); }
                }
                (os, ma)
            })
        } else {
            eval_slice(0, &self.zero_checks)
        };
        let mut residual = B61Ext5::ZERO;
        for (&acc, &ash) in mac_acc.iter().zip(self.alpha_shares.iter()) {
            residual = residual.add(acc.sub(ash.mul(opened_sum)));
        }
        if opened_sum != B61Ext5::ZERO || residual != B61Ext5::ZERO {
            return Err(SplineError::SpdzMacCheckFailed { residual, opened_sum });
        }
        Ok(())
    }
}

#[derive(Clone, Debug, Default)]
pub struct FaultInjection {
    pub corrupt_dpf_leaf_delta: Option<(usize, u64)>,
    pub corrupt_eval_a_u_delta: Option<(usize, u32)>,
    pub corrupt_eval_a_hide_clear: bool,
}

type GateChunkResult = Result<Vec<([u64; 3], DealerTranscriptView, [AuthShare3; 3], usize)>, SplineError>;

pub fn eval_spline_layer_3pc(
    table: &SplineTable4096,
    x_shares: &[[u32; 3]],
    ctx: &mut SpdzLayerContext,
    faults: &FaultInjection,
) -> SplineLayerResult {
    let n = x_shares.len();
    let (alpha_full, alpha_sh, prg_seed) = (ctx.alpha(), ctx.alpha_shares, ctx.prg_seed);
    let workers = std::thread::available_parallelism().map(|p| p.get()).unwrap_or(4).min(24);

    let eval_chunk = |base_gate: usize, chunk_xs: &[[u32; 3]]| -> GateChunkResult {
        let mut vec_a = vec![0u64; K_BUCKETS];
        let mut vec_b = vec![0u64; K_BUCKETS];
        let mut out = Vec::with_capacity(chunk_xs.len());
        let two_pow_32 = (1u64 << 32) % P61;

        for (off, xs) in chunk_xs.iter().enumerate() {
            let gate = base_gate + off;
            let g64 = gate as u64;
            let (c, a, b) = (gate % 3, (gate + 1) % 3, (gate + 2) % 3);

            // 1. Independent TurboSHAKE256 stream for dealer ring masks `(r_a, r_b, r_c)`
            let dm = ts256_domain_words::<2>(&prg_seed, b"dark-nonlin/spline/dealer-mask", g64);
            let (r_a, r_b, r_c) = (dm[0] as u32, (dm[0] >> 32) as u32, dm[1] as u32);
            let r_full = r_a.wrapping_add(r_b).wrapping_add(r_c);
            let alpha_idx = (K_BUCKETS - ((r_full >> FRAC_BITS) as usize)) & (K_BUCKETS - 1);
            let r_low = (r_full & ((1u32 << FRAC_BITS) - 1)) as u64;

            // 2. Independent TurboSHAKE256 stream for DPF root seeds `(seed0, seed1)`
            let dpf_bytes = ts256_domain_bytes::<32>(&prg_seed, b"dark-nonlin/spline/dpf-seeds", g64);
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

            // 3. Independent TurboSHAKE256 stream for evaluator transcript blinding pads `(s_a, s_b)`
            let blinds = ts256_fp61_vec::<2>(&prg_seed, b"dark-nonlin/spline/blind-pads", g64);
            let (s_a_clear, s_b_clear) = (blinds[0], blinds[1]);
            let view = DealerTranscriptView { blinded_pub_a: fp61_add(u_a_wire as u64, s_a_clear), blinded_pub_b: fp61_add(u_b_honest as u64, s_b_clear) };

            let wires = [(c, xs[c], r_c, u_c, 0u64), (a, xs[a], r_a, u_a_wire, s_a_clear), (b, xs[b], r_b, u_b_honest, s_b_clear)];
            let z_arr = std::array::from_fn(|wi| {
                let (p_idx, x_p, r_p, u_w, s_bl) = wires[wi];
                let base_n = g64 * 16 + (wi as u64) * 4 + 1;
                let auth_x = SpdzLayerContext::auth_det_scalar(&prg_seed, alpha_full, base_n, x_p as u64);
                let auth_r = SpdzLayerContext::auth_det_scalar(&prg_seed, alpha_full, base_n + 1, r_p as u64);
                let auth_s = SpdzLayerContext::auth_det_scalar(&prg_seed, alpha_full, base_n + 2, s_bl);
                let auth_k = SpdzLayerContext::auth_det_scalar(&prg_seed, alpha_full, base_n + 3, ((x_p as u64 + r_p as u64) >> 32) & 1);
                let zero_sh = AuthShare3 { val: [0; 3], mac: [B61Ext5::ZERO; 3] };
                let neg_u = zero_sh.sub(zero_sh.add_public(fp61_add(u_w as u64, s_bl), &alpha_sh)).add(auth_s);
                let mut z = auth_x.add(auth_r).add(neg_u).sub(auth_k.scale(two_pow_32));
                if p_idx == a && faults.corrupt_eval_a_hide_clear && u_w != u_a_honest {
                    z.val[a] = fp61_add(z.val[a], fp61_sub(u_w as u64, u_a_honest as u64));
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
            // 4. Independent TurboSHAKE256 streams for `r_low` share and Beaver triple
            let rlow_sh0 = ts256_fp61_vec::<1>(&prg_seed, b"dark-nonlin/spline/rlow-share", g64)[0];
            let bv = ts256_fp61_vec::<5>(&prg_seed, b"dark-nonlin/spline/beaver-2pc", g64);
            out.push((eval_linear_term(c, a, b, a0_a, a0_b, a1_a, a1_b, hat_low, r_low, rlow_sh0, &bv), view, z_arr, kb));
        }
        Ok(out)
    };

    let results: Vec<_> = if n >= 16 && workers > 1 {
        let chunk = n.div_ceil(workers);
        std::thread::scope(|s| {
            let handles: Vec<_> = x_shares.chunks(chunk).enumerate().map(|(ci, ch)| s.spawn(move || eval_chunk(ci * chunk, ch))).collect();
            let mut all = Vec::with_capacity(n);
            for h in handles { all.extend(h.join().unwrap()?); }
            Ok(all)
        })?
    } else {
        eval_chunk(0, x_shares)?
    };

    let (mut outputs, mut views, mut kb_out) = (Vec::with_capacity(n), Vec::with_capacity(n), 0);
    for (y, v, zs, kb) in results { outputs.push(y); views.push(v); ctx.zero_checks.extend_from_slice(&zs); kb_out = kb; }
    Ok((outputs, views, kb_out))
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
    let n = x_shares.len();
    let (alpha_full, alpha_sh, prg_seed) = (ctx.alpha(), ctx.alpha_shares, ctx.prg_seed);
    let workers = std::thread::available_parallelism().map(|p| p.get()).unwrap_or(4).min(24);

    let eval_chunk = |base_gate: usize, chunk_xs: &[[u32; 3]]| -> GateChunkResult {
        let mut vec_a = [0u64; K_QUAD_BUCKETS];
        let mut vec_b = [0u64; K_QUAD_BUCKETS];
        let mut out = Vec::with_capacity(chunk_xs.len());
        let two_pow_ring = 1u64 << QUAD_RING_BITS;
        let frac_mask = (1u32 << QUAD_FRAC_BITS) - 1;

        for (off, xs) in chunk_xs.iter().enumerate() {
            let gate = base_gate + off;
            let g64 = gate as u64;
            let (c, a, b) = (gate % 3, (gate + 1) % 3, (gate + 2) % 3);

            let dm = ts256_domain_words::<2>(&prg_seed, b"dark-nonlin/qspline/dealer-mask", g64);
            let (r_a, r_b, r_c) = (dm[0] as u32 & QUAD_RING_MASK, (dm[0] >> 32) as u32 & QUAD_RING_MASK, dm[1] as u32 & QUAD_RING_MASK);
            let r_full = r_a.wrapping_add(r_b).wrapping_add(r_c) & QUAD_RING_MASK;
            let alpha_idx = (K_QUAD_BUCKETS - ((r_full >> QUAD_FRAC_BITS) as usize)) & (K_QUAD_BUCKETS - 1);
            let r_low = (r_full & frac_mask) as u64;
            let r_low_sq = (r_low * r_low) % P61;

            let dpf_bytes = ts256_domain_bytes::<32>(&prg_seed, b"dark-nonlin/qspline/dpf-seeds", g64);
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

            let blinds = ts256_fp61_vec::<2>(&prg_seed, b"dark-nonlin/qspline/blind-pads", g64);
            let (s_a_clear, s_b_clear) = (blinds[0], blinds[1]);
            let view = DealerTranscriptView {
                blinded_pub_a: fp61_add(u_a_wire as u64, s_a_clear),
                blinded_pub_b: fp61_add(u_b_honest as u64, s_b_clear),
            };

            let wires = [(c, xs[c], r_c, u_c, 0u64), (a, xs[a], r_a, u_a_wire, s_a_clear), (b, xs[b], r_b, u_b_honest, s_b_clear)];
            let z_arr = std::array::from_fn(|wi| {
                let (p_idx, x_p, r_p, u_w, s_bl) = wires[wi];
                let carry_k = ((x_p + r_p) >> QUAD_RING_BITS) as u64;
                let lhs_v = fp61_sub(fp61_add(fp61_add(x_p as u64, r_p as u64), s_bl), carry_k * two_pow_ring);
                let auth_lhs = SpdzLayerContext::auth_det_scalar(&prg_seed, alpha_full, (1u64 << 56) + g64 * 4 + wi as u64, lhs_v);
                let zero_sh = AuthShare3 { val: [0; 3], mac: [B61Ext5::ZERO; 3] };
                let mut z = auth_lhs.sub(zero_sh.add_public(fp61_add(u_w as u64, s_bl), &alpha_sh));
                if p_idx == a && faults.corrupt_eval_a_hide_clear && u_w != u_a_honest {
                    z.val[a] = fp61_add(z.val[a], fp61_sub(u_w as u64, u_a_honest as u64));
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
            let r_sh = ts256_fp61_vec::<2>(&prg_seed, b"dark-nonlin/qspline/rlow-shares", g64);
            let bv = ts256_fp61_vec::<10>(&prg_seed, b"dark-nonlin/qspline/beaver-quad", g64);
            let y = eval_quad_term(c, a, b, c0_a, c0_b, c1_a, c1_b, c2_a, c2_b, hat_low, r_low, r_low_sq, &r_sh, &bv);
            out.push((y, view, z_arr, kb));
        }
        Ok(out)
    };

    let results: Vec<_> = if n >= 16 && workers > 1 {
        let chunk = n.div_ceil(workers);
        std::thread::scope(|s| {
            let handles: Vec<_> = x_shares.chunks(chunk).enumerate().map(|(ci, ch)| s.spawn(move || eval_chunk(ci * chunk, ch))).collect();
            let mut all = Vec::with_capacity(n);
            for h in handles { all.extend(h.join().unwrap()?); }
            Ok(all)
        })?
    } else {
        eval_chunk(0, x_shares)?
    };

    let (mut outputs, mut views, mut kb_out) = (Vec::with_capacity(n), Vec::with_capacity(n), 0);
    for (y, v, zs, kb) in results { outputs.push(y); views.push(v); ctx.zero_checks.extend_from_slice(&zs); kb_out = kb; }
    Ok((outputs, views, kb_out))
}

#[inline]
fn beaver_mul_2pc(x_a: u64, x_b: u64, y_a: u64, y_b: u64, bv5: &[u64]) -> (u64, u64) {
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
