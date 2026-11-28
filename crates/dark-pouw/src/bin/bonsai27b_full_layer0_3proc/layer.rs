//! The custodian program: the full layer-0 block on additive `Fp61` shares.
//!
//! Fixed-point plan (fraction bits): residual `2^24`; normed activations `2^16`; ternary group scales `2^16`;
//! unnormalized `H_1024` adds `2^5`; conv weights `2^12`; dense `a`/`b` weights `2^16`. Every linear map is
//! local on each custodian's share (zero bytes); every product or nonlinearity goes through [`Party`].

use super::model::*;
use super::mpc::*;
use dark_nonlin::field61::{fp61_add, fp61_mul, fp61_sub, P61};
use dark_nonlin::vec_spline3pc::VecSplineTable;
use dark_pouw::bonsai_ternary_pouw::{signed_fwht_fp61, GROUP, HADAMARD_BLOCK};
use dark_pouw::par::par_map;

pub const FX: u32 = 24;
pub const FN: u32 = 16;
pub const FQ: u32 = 16;
pub const FROT: u32 = 5;
pub const FCW: u32 = 12;
pub const FDW: u32 = 16;
pub const FNW: u32 = 8; // RMSNorm weights (times sqrt(dim))

fn qint(v: f64, frac: u32) -> u64 {
    fp_from_i128((v * (2f64).powi(frac as i32)).round() as i128)
}

/// Ternary projection with integer group scales `q = round(s * 2^16)`.
pub struct IntProj {
    pub codes: Vec<i8>,
    pub q: Vec<u64>,
    pub signs: Vec<i8>,
    pub n: usize,
    pub k: usize,
}

impl IntProj {
    pub fn from(p: &TernaryProj) -> Self {
        Self { codes: p.codes.clone(), q: p.scales.iter().map(|&s| qint(s as f64, FQ)).collect(), signs: p.signs.clone(), n: p.rows, k: p.cols }
    }

    /// `[X] W^T` on one share: each 61-bit share entry is split into 8 unsigned byte planes; per
    /// `(row, 128-group)` the eight `u8 x s8` dot products accumulate exactly in `i32` (`|.| <= 128 * 255`),
    /// recombine by shifts into an `i128`, reduce once into `Fp61`, and take the group scale.
    pub fn gemm(&self, x: &[u64], t: usize) -> Vec<u64> {
        let (n, k) = (self.n, self.k);
        let g = k / GROUP;
        assert_eq!(x.len(), t * k);
        let mut planes = vec![0u8; t * 8 * k];
        for r in 0..t {
            for c in 0..k {
                let v = x[r * k + c];
                for l in 0..8 {
                    planes[(r * 8 + l) * k + c] = (v >> (8 * l)) as u8;
                }
            }
        }
        const NB: usize = 32;
        let blocks = par_map(n.div_ceil(NB), |cb| {
            let (n0, n1) = (cb * NB, ((cb + 1) * NB).min(n));
            let mut out = vec![0u64; t * (n1 - n0)];
            for j in n0..n1 {
                let cr = &self.codes[j * k..(j + 1) * k];
                let qr = &self.q[j * g..(j + 1) * g];
                for r in 0..t {
                    let mut acc = 0u64;
                    for gi in 0..g {
                        let cs = &cr[gi * GROUP..(gi + 1) * GROUP];
                        let mut p: i128 = 0;
                        for l in 0..8 {
                            let pl = &planes[(r * 8 + l) * k + gi * GROUP..(r * 8 + l) * k + (gi + 1) * GROUP];
                            let mut s = 0i32;
                            for c in 0..GROUP {
                                s += cs[c] as i32 * pl[c] as i32;
                            }
                            p += (s as i128) << (8 * l);
                        }
                        acc = fp61_add(acc, fp61_mul(fp_from_i128(p), qr[gi]));
                    }
                    out[r * (n1 - n0) + (j - n0)] = acc;
                }
            }
            out
        });
        let mut y = vec![0u64; t * n];
        for (cb, blk) in blocks.into_iter().enumerate() {
            let (n0, n1) = (cb * NB, ((cb + 1) * NB).min(n));
            for r in 0..t {
                y[r * n + n0..r * n + n1].copy_from_slice(&blk[r * (n1 - n0)..(r + 1) * (n1 - n0)]);
            }
        }
        y
    }

    /// Exact reference for one output entry (`i128` over the full share value), used by the self-check.
    pub fn entry_ref(&self, x: &[u64], r: usize, j: usize) -> u64 {
        let k = self.k;
        let mut acc = 0u64;
        for gi in 0..k / GROUP {
            let mut p: i128 = 0;
            for c in gi * GROUP..(gi + 1) * GROUP {
                p += self.codes[j * k + c] as i128 * x[r * k + c] as i128;
            }
            acc = fp61_add(acc, fp61_mul(fp_from_i128(p), self.q[j * (k / GROUP) + gi]));
        }
        acc
    }
}

pub fn rotate(x: &[u64], t: usize, signs: &[i8]) -> Vec<u64> {
    let k = signs.len();
    let mut y = x.to_vec();
    for r in 0..t {
        signed_fwht_fp61(&mut y[r * k..(r + 1) * k], signs, HADAMARD_BLOCK);
    }
    y
}

fn dense(x: &[u64], t: usize, w: &[i64], rows: usize, cols: usize) -> Vec<u64> {
    let mut y = vec![0u64; t * rows];
    for r in 0..t {
        for o in 0..rows {
            let mut acc: i128 = 0;
            for c in 0..cols {
                acc += w[o * cols + c] as i128 * x[r * cols + c] as i128;
            }
            y[r * rows + o] = fp_from_i128(acc);
        }
    }
    y
}

fn add(a: &[u64], b: &[u64]) -> Vec<u64> {
    a.iter().zip(b).map(|(&x, &y)| fp61_add(x, y)).collect()
}

fn scale_cols(x: &[u64], w: &[u64]) -> Vec<u64> {
    let n = w.len();
    x.iter().enumerate().map(|(i, &v)| fp61_mul(v, w[i % n])).collect()
}

fn row_sums(x: &[u64], group: usize) -> Vec<u64> {
    x.chunks_exact(group).map(|c| c.iter().fold(0, |s, &v| fp61_add(s, v))).collect()
}

/// Wide-range `rsqrt` site: spline initial guess `rsqrt(max(w, W/64))` on `[-W/64, W - W/64)`, then Newton
/// steps `y <- y (3 - w y^2) / 2`, which increase monotonically towards `w^-1/2` from below.
pub struct RsqrtSite {
    pub table: VecSplineTable,
    pub fw: u32,
    pub w_val_bits: u32,
    pub fy: u32,
    pub y_int_bits: u32,
    pub newton: usize,
    pub fwn: u32,
}

impl RsqrtSite {
    pub fn new(w_max_pow2: f64, fw: u32, w_val_bits: u32, fy: u32, y_int_bits: u32, newton: usize, fwn: u32) -> Self {
        let floor = w_max_pow2 / 64.0;
        let table = VecSplineTable::quad256(-floor, w_max_pow2, move |w| 1.0 / w.max(floor).sqrt());
        Self { table, fw, w_val_bits, fy, y_int_bits, newton, fwn }
    }
}

pub fn rsqrt_wide(p: &mut Party, s: &RsqrtSite, w: &[u64]) -> Vec<u64> {
    let tables = [s.table.clone()];
    let spec = SplineSpec { tables: &tables, tab_of: None, in_frac: s.fw, val_bits: s.w_val_bits };
    let mut y = p.spline_to(&spec, w, s.fy, s.y_int_bits);
    if s.newton == 0 {
        return y;
    }
    let wn = p.trunc(w, s.w_val_bits, s.fw - s.fwn);
    const FS: u32 = 20;
    for _ in 0..s.newton {
        let sq = p.square(&y);
        let sq = p.trunc(&sq, 2 * s.fy + 2 * s.y_int_bits + 1, 2 * s.fy - FS);
        let pr = p.mul(&wn, &sq);
        let pr = p.trunc(&pr, s.fwn + FS + 2, s.fwn);
        let three = 3u64 << FS;
        let t: Vec<u64> = pr.iter().map(|&v| if p.id == 0 { fp61_sub(three, v) } else { fp61_sub(0, v) }).collect();
        let yt = p.mul(&y, &t);
        y = p.trunc(&yt, s.fy + FS + s.y_int_bits + 2, FS + 1);
    }
    y
}

/// Public per-custodian configuration of the block.
pub struct Plan {
    pub silu64: VecSplineTable,
    pub silu16: VecSplineTable,
    pub sigmoid: VecSplineTable,
    pub gtabs: Vec<VecSplineTable>,
    pub exp: VecSplineTable,
    pub rs_in: RsqrtSite,
    pub rs_qk: RsqrtSite,
    pub rs_g: RsqrtSite,
    pub rs_post: RsqrtSite,
    pub qkv: IntProj,
    pub z: IntProj,
    pub out: IntProj,
    pub gate: IntProj,
    pub up: IntProj,
    pub down: IntProj,
    pub wa: Vec<i64>,
    pub wb: Vec<i64>,
    pub conv: Vec<i64>,
    pub ln_in: Vec<u64>,
    pub ln_post: Vec<u64>,
    pub norm_w: Vec<u64>,
}

impl Plan {
    pub fn new(m: &Layer0) -> Self {
        let gtabs = (0..NV)
            .map(|h| {
                let (al, dt) = (m.a_log[h] as f64, m.dt_bias[h] as f64);
                VecSplineTable::quad256(-32.0, 64.0, move |a| -al.exp() * softplus(a + dt))
            })
            .collect();
        let sd = (D as f64).sqrt();
        Self {
            silu64: VecSplineTable::quad256(-64.0, 128.0, silu),
            silu16: VecSplineTable::quad256(-16.0, 32.0, silu),
            sigmoid: VecSplineTable::quad256(-32.0, 64.0, sigmoid),
            gtabs,
            exp: VecSplineTable::from_fn(12, 10, 2, 46, -512.0, 1024.0, |x| x.min(0.5).exp()),
            //                 W      fw  val  fy int newton fwn
            rs_in: RsqrtSite::new(4.0, 48, 51, 20, 3, 2, 30),
            rs_qk: RsqrtSite::new(4096.0, 32, 45, 20, 4, 16, 30),
            rs_g: RsqrtSite::new(128.0, 44, 52, 20, 7, 16, 36),
            rs_post: RsqrtSite::new(2048.0, 40, 52, 24, 1, 2, 30),
            qkv: IntProj::from(&m.qkv),
            z: IntProj::from(&m.z),
            out: IntProj::from(&m.out),
            gate: IntProj::from(&m.gate),
            up: IntProj::from(&m.up),
            down: IntProj::from(&m.down),
            wa: m.a.w.iter().map(|&v| (v as f64 * (1u64 << FDW) as f64).round() as i64).collect(),
            wb: m.b.w.iter().map(|&v| (v as f64 * (1u64 << FDW) as f64).round() as i64).collect(),
            conv: m.conv.iter().map(|&v| (v as f64 * (1u64 << FCW) as f64).round() as i64).collect(),
            ln_in: m.ln_in.iter().map(|&w| qint(w as f64 * sd, FNW)).collect(),
            ln_post: m.ln_post.iter().map(|&w| qint(w as f64 * sd, FNW)).collect(),
            norm_w: m.norm_w.iter().map(|&w| qint(w as f64 * (HD as f64).sqrt(), 10)).collect(),
        }
    }
}

/// Hook for the outsourced projection (Mode B); `None` evaluates `out_proj` locally.
pub type OutProjHook<'a> = Option<&'a mut dyn FnMut(&mut Party, &[u64], usize) -> Vec<u64>>;

/// Run the block on `x0` (shares at `2^24`, `t x D`). `trace` opens named intermediates to the client.
pub fn run_block(p: &mut Party, plan: &Plan, x0: &[u64], t: usize, trace: bool, mut out_hook: OutProjHook) -> Vec<u64> {
    let tr = |p: &mut Party, name: &str, frac: u32, v: &[u64]| {
        if trace {
            p.open_to_client(name, frac, v);
        }
    };
    // ---- input RMSNorm ----
    p.net.set_stage("rmsnorm_in");
    let sq = p.square(x0);
    let ss = row_sums(&sq, D);
    let eps_in = qint(D as f64 * EPS, 2 * FX);
    let w: Vec<u64> = ss.iter().map(|&v| if p.id == 0 { fp61_add(v, eps_in) } else { v }).collect();
    let y = rsqrt_wide(p, &plan.rs_in, &w);
    let pr = p.mul_rows(x0, &y, D); // 2^(24+20)
    let pr = scale_cols(&pr, &plan.ln_in); // 2^52
    let xn1 = p.trunc(&pr, 58, 44 + FNW - FN);
    tr(p, "xn1", FN, &xn1);

    // ---- projections (local) ----
    p.net.set_stage("linear_gdn_in");
    let xr = rotate(&xn1, t, &plan.qkv.signs);
    let qkv = plan.qkv.gemm(&xr, t); // 2^37
    let xz = if plan.z.signs == plan.qkv.signs { xr } else { rotate(&xn1, t, &plan.z.signs) };
    let z = plan.z.gemm(&xz, t);
    let a = dense(&xn1, t, &plan.wa, NV, D); // 2^32
    let b = dense(&xn1, t, &plan.wb, NV, D);
    tr(p, "qkv", FN + FROT + FQ, &qkv);
    // conv1d (causal, depthwise), 2^49
    let mut conv = vec![0u64; t * QKV];
    for r in 0..t {
        for ch in 0..QKV {
            let mut acc: i128 = 0;
            for j in 0..CONV_K {
                if let Some(src) = (r + j).checked_sub(CONV_K - 1) {
                    acc += plan.conv[ch * CONV_K + j] as i128 * qkv[src * QKV + ch] as i128;
                }
            }
            conv[r * QKV + ch] = fp_from_i128(acc);
        }
    }
    p.net.set_stage("silu_conv");
    let t64 = [plan.silu64.clone()];
    let cfrac = FN + FROT + FQ + FCW;
    let conv_act = p.spline_to(&SplineSpec { tables: &t64, tab_of: None, in_frac: cfrac, val_bits: cfrac + 6 }, &conv, 16, 7);
    tr(p, "conv_act", 16, &conv_act);
    let (mut qk, mut v) = (Vec::with_capacity(t * 2 * KEY_DIM), Vec::with_capacity(t * VAL_DIM));
    for r in 0..t {
        qk.extend_from_slice(&conv_act[r * QKV..r * QKV + 2 * KEY_DIM]);
        v.extend_from_slice(&conv_act[r * QKV + 2 * KEY_DIM..(r + 1) * QKV]);
    }

    // ---- q/k L2 norms ----
    p.net.set_stage("l2norm_qk");
    let sq = p.square(&qk); // 2^32
    let ss = row_sums(&sq, HD); // t x 32 heads
    let eps_qk = qint(EPS, 32);
    let w: Vec<u64> = ss.iter().map(|&v| if p.id == 0 { fp61_add(v, eps_qk) } else { v }).collect();
    let y = rsqrt_wide(p, &plan.rs_qk, &w); // 2^20
    let pr = p.mul_rows(&qk, &y, HD); // 2^36
    let qscale = qint(1.0 / (HD as f64).sqrt(), 12);
    let pr: Vec<u64> = pr
        .iter()
        .enumerate()
        .map(|(i, &v)| if (i % (2 * KEY_DIM)) < KEY_DIM { fp61_mul(v, qscale) } else { fp61_mul(v, 1 << 12) })
        .collect(); // 2^48
    let qkn = p.trunc(&pr, 49, 24);
    tr(p, "qkn", 24, &qkn);

    // ---- gates ----
    p.net.set_stage("gates_beta_g");
    let tsg = [plan.sigmoid.clone()];
    let beta = p.spline_to(&SplineSpec { tables: &tsg, tab_of: None, in_frac: FN + FDW, val_bits: FN + FDW + 5 }, &b, 24, 1);
    let tab_of: Vec<u16> = (0..t * NV).map(|i| (i % NV) as u16).collect();
    let g = p.spline_to(&SplineSpec { tables: &plan.gtabs, tab_of: Some(&tab_of), in_frac: FN + FDW, val_bits: FN + FDW + 5 }, &a, 20, 6);
    tr(p, "beta", 24, &beta);
    tr(p, "g", 20, &g);

    // ---- decay matrix Gamma_ts = exp(c_t - c_s), s < t ----
    p.net.set_stage("decay_exp");
    let mut cum = vec![0u64; t * NV];
    for r in 0..t {
        for h in 0..NV {
            cum[r * NV + h] = if r == 0 { g[h] } else { fp61_add(cum[(r - 1) * NV + h], g[r * NV + h]) };
        }
    }
    let mut dlt = Vec::with_capacity(NV * t * (t - 1) / 2);
    for h in 0..NV {
        for ti in 0..t {
            for si in 0..ti {
                dlt.push(fp61_sub(cum[ti * NV + h], cum[si * NV + h]));
            }
        }
    }
    let texp = [plan.exp.clone()];
    let gam = p.spline_to(&SplineSpec { tables: &texp, tab_of: None, in_frac: 20, val_bits: 30 }, &dlt, 24, 1);
    let pair_idx = |h: usize, ti: usize, si: usize| h * t * (t - 1) / 2 + ti * (ti - 1) / 2 + si;

    // ---- GDN core (dealer 0 for the pair-held matrix work) ----
    p.net.set_stage("gdn_gram");
    const D0: usize = 0;
    let qkp = p.to_pair(&qkn, D0);
    let heads = |off: usize| -> Vec<Vec<u64>> {
        (0..NK).map(|h| (0..t).flat_map(|r| qkp[r * 2 * KEY_DIM + off + h * HD..r * 2 * KEY_DIM + off + (h + 1) * HD].to_vec()).collect()).collect()
    };
    let (qh, kh) = (heads(0), heads(KEY_DIM));
    let kt: Vec<Vec<u64>> = kh.iter().map(|m| (0..HD * t).map(|i| m[(i % t) * HD + i / t]).collect()).collect();
    let kk = p.matmul_pair(D0, &kh, &kh, t, HD, t, true);
    let qkm = p.matmul_pair(D0, &qh, &kt, t, HD, t, false);
    let flat: Vec<u64> = kk.iter().chain(qkm.iter()).flatten().copied().collect();
    let flat = p.trunc_d(&flat, 49, 24, Some(D0)); // 2^24
    let (kk24, qk24) = flat.split_at(NK * t * t);
    tr(p, "qk24", 24, qk24);

    p.net.set_stage("gdn_mix");
    let npairs = gam.len();
    let mut gk = Vec::with_capacity(2 * npairs);
    let mut gq = Vec::with_capacity(npairs);
    for h in 0..NV {
        let kh_ = h / (NV / NK);
        for ti in 0..t {
            for si in 0..ti {
                gk.push(kk24[kh_ * t * t + ti * t + si]);
                gq.push(qk24[kh_ * t * t + ti * t + si]);
            }
        }
    }
    let mut gg = gam.clone();
    gg.extend_from_slice(&gam);
    gk.extend_from_slice(&gq);
    let prod = p.mul(&gg, &gk); // 2^48
    let (pk, pq) = prod.split_at(npairs);
    let pk = p.trunc(pk, 49, 24);
    let bmap: Vec<u32> = {
        let mut m = Vec::with_capacity(npairs);
        for h in 0..NV {
            for ti in 0..t {
                for _si in 0..ti {
                    m.push((ti * NV + h) as u32);
                }
            }
        }
        m
    };
    let lb = p.mul_map(&pk, &beta, &bmap); // 2^48
    let lb = p.trunc_d(&lb, 49, 24, Some(D0)); // L at 2^24
    let pq = p.trunc_d(pq, 49, 20, Some(D0)); // P off-diagonal at 2^28
    let vmap: Vec<u32> = (0..t * VAL_DIM).map(|i| ((i / VAL_DIM) * NV + (i % VAL_DIM) / HD) as u32).collect();
    let bv = p.mul_map(&v, &beta, &vmap); // 2^40
    let bv = p.trunc_d(&bv, 46, 18, Some(D0)); // 2^22
    let mut lmat = vec![vec![0u64; t * t]; NV];
    let mut pmat = vec![vec![0u64; t * t]; NV];
    let mut bvh = vec![vec![0u64; t * HD]; NV];
    for h in 0..NV {
        let kh_ = h / (NV / NK);
        for ti in 0..t {
            for si in 0..ti {
                lmat[h][ti * t + si] = lb[pair_idx(h, ti, si)];
                pmat[h][ti * t + si] = pq[pair_idx(h, ti, si)];
            }
            pmat[h][ti * t + ti] = fp61_mul(qk24[kh_ * t * t + ti * t + ti], 1 << 4);
            for j in 0..HD {
                bvh[h][ti * HD + j] = bv[ti * VAL_DIM + h * HD + j];
            }
        }
    }
    p.net.set_stage("gdn_forward_sub");
    let core_h = p.gdn_forward_sub(D0, &lmat, &pmat, &bvh, t, HD, 24, 28, 22, 22, 6, 3);
    let mut core = vec![0u64; t * VAL_DIM];
    for h in 0..NV {
        for ti in 0..t {
            core[ti * VAL_DIM + h * HD..ti * VAL_DIM + (h + 1) * HD].copy_from_slice(&core_h[h][ti * HD..(ti + 1) * HD]);
        }
    }
    tr(p, "core", 22, &core);

    // ---- gated RMSNorm ----
    p.net.set_stage("gated_norm");
    let sq = p.square(&core); // 2^44
    let ss = row_sums(&sq, HD);
    let eps_g = qint(HD as f64 * EPS, 44);
    let w: Vec<u64> = ss.iter().map(|&v| if p.id == 0 { fp61_add(v, eps_g) } else { v }).collect();
    let y = rsqrt_wide(p, &plan.rs_g, &w); // 2^20
    let o = p.mul_rows(&core, &y, HD); // 2^42
    let o = scale_cols(&o, &plan.norm_w); // 2^52
    let o = p.trunc(&o, 56, 32); // 2^20
    let sz = p.spline_to(&SplineSpec { tables: &t64, tab_of: None, in_frac: FN + FROT + FQ, val_bits: FN + FROT + FQ + 6 }, &z, 20, 7);
    let gated = p.mul(&o, &sz); // 2^40
    let gated = p.trunc(&gated, 49, 20);
    tr(p, "gated", 20, &gated);

    // ---- out_proj + residual ----
    p.net.set_stage("out_proj");
    let gr = rotate(&gated, t, &plan.out.signs); // 2^25
    let attn24 = if let Some(hook) = out_hook.as_mut() {
        hook(p, &gr, t)
    } else {
        let attn = plan.out.gemm(&gr, t); // 2^41
        p.trunc(&attn, 47, 17)
    };
    let h1 = add(x0, &attn24);
    tr(p, "attn", 24, &attn24);
    tr(p, "h1", 24, &h1);

    // ---- post RMSNorm ----
    p.net.set_stage("rmsnorm_post");
    let h20 = p.trunc(&h1, 30, 4);
    let sq = p.square(&h20); // 2^40
    let ss = row_sums(&sq, D);
    let eps_p = qint(D as f64 * EPS, 40);
    let w: Vec<u64> = ss.iter().map(|&v| if p.id == 0 { fp61_add(v, eps_p) } else { v }).collect();
    let y = rsqrt_wide(p, &plan.rs_post, &w); // 2^24
    let pr = p.mul_rows(&h20, &y, D); // 2^44
    let pr = scale_cols(&pr, &plan.ln_post); // 2^52
    let xn2 = p.trunc(&pr, 55, 52 - FN);
    tr(p, "xn2", FN, &xn2);

    // ---- SwiGLU MLP ----
    p.net.set_stage("linear_mlp_gate_up");
    let xr2 = rotate(&xn2, t, &plan.gate.signs);
    let gt = plan.gate.gemm(&xr2, t); // 2^37
    let upv = plan.up.gemm(&xr2, t);
    tr(p, "gate", FN + FROT + FQ, &gt);
    p.net.set_stage("silu_mlp");
    let t16 = [plan.silu16.clone()];
    let sg = p.spline_to(&SplineSpec { tables: &t16, tab_of: None, in_frac: FN + FROT + FQ, val_bits: FN + FROT + FQ + 4 }, &gt, 20, 5);
    let up24 = p.trunc(&upv, 37 + 5, 13);
    let act = p.mul(&sg, &up24); // 2^44
    let act = p.trunc(&act, 49, 24); // 2^20
    tr(p, "act", 20, &act);
    p.net.set_stage("linear_mlp_down");
    let ar = rotate(&act, t, &plan.down.signs); // 2^25
    let dn = plan.down.gemm(&ar, t); // 2^41
    p.net.set_stage("residual_out");
    let dn24 = p.trunc(&dn, 47, 17);
    tr(p, "down", 24, &dn24);
    let y = add(&h1, &dn24);
    p.net.set_stage("done");
    let _ = P61;
    y
}
