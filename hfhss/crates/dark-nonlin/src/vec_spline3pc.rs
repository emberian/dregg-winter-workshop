//! One-online-round vector-payload `DPF` splines with a verifiable one-hot check.
//!
//! ## Gate
//! Rotating dealer `c`, evaluators `a = c + 1`, `b = c + 2` (mod 3), input shares in `Z_{2^R}`,
//! `R = k_bits + frac_bits`. The dealer's mask is `r = r_top 2^F + r_low`; the evaluators open
//! `hat = x + r mod 2^R` exactly as in [`crate::spline3pc`]. Writing `hat = hat_top 2^F + hl`, the protocol
//! evaluates bucket `b = hat_top - r_top` at `dx = hl - r_low in (-2^F, 2^F)`, so every bucket polynomial is
//! fitted on the two-sided window `[x_b - h, x_b + h)` and no comparison is needed.
//!
//! The dealer's [`crate::aes_ggm`] key pair shares `beta * [i == -r_top]` with the payload
//! `beta = (1, r_low, r_low^2, ..., r_low^d)`. Evaluator `p` then holds shares of `S_{m,j} = r_low^m c_j[b]` as
//! `sum_i v^{(m)}_{p,i} c_j[(i + hat_top) mod K]` and outputs
//!
//! `y_p = sum_m (-1)^m sum_{j >= m} binom(j, m) hl^{j - m} S_{m,j}`,
//!
//! whose sum is `sum_j c_j[b] (hl - r_low)^j` (`vector_payload_spline_deg2` / `_deg3` in
//! `lean/Hfhss/VectorSplineAndOneHot.lean`). The output needs no Beaver triples and no second round: its online
//! traffic is the masked opening (`u_c` one-way to `a` and `b`, `u_a <-> u_b`). The checks add messages: the
//! one-hot check's `e, d`, and the mask-binding inputs `A^{(m)}_p - rho` after `EvalFull`
//! ([`VecSplineStats::online_bind_input_bytes_per_gate`]); the mask-side openings of [`crate::mask_bind`]
//! depend only on the mask and can run before the input is known.
//!
//! ## One-hot check
//! A unit-sum test `sum_i v^{(0)}_i == 1` alone accepts `(1 - delta) e_alpha + delta e_{alpha+1}`
//! ([`tests::rejects_old_unit_sum_accepts_blended_key_new_check_rejects`]). Here each evaluator pair holds a
//! pairwise seed the dealer never sees. After all correction words of a batch ([`ONE_HOT_BATCH`] gates) have
//! arrived, the pair hashes that seed with their digest into a batch challenge `chi` ([`OneHotBatch`]) and
//! per-gate coefficients `lambda, mu, nu, rho` ([`GateCoeffs`]), and checks, on shares,
//!
//! `Z = (A_0^2 - B_0) + mu (A_lambda - C_lambda A_0) + nu (C_0 - 1) = 0`,
//!
//! with `A_0 = sum_i u_i chi^i`, `B_0 = sum_i u_i chi^{2i}`, `C_0 = sum_i u_i` for `u = v^{(0)}`, and
//! `A_lambda`, `C_lambda` the same sums over `w = sum_{m >= 1} lambda_m v^{(m)}`. For `u = e_alpha` the first term
//! is `chi^{2 alpha} - chi^{2 alpha} = 0`; if `u` has two non-zero entries, `A_0(chi)^2 - B_0(chi)` is a non-zero
//! polynomial of degree at most `2K - 2` (its coefficient at `i_0 + j_0`, the two lowest support indices, is
//! `2 u_{i_0} u_{j_0}`), so a fixed malformed key survives with probability at most `(2K - 2) / p61`
//! (`one_hot_sketch_soundness` in the Lean file). The two products `A_0^2` and `C_lambda A_0` use one dealer
//! tuple `(x, x^2, y, x y)`; the dealer fixes keys and tuples before `chi` exists, so a bad tuple only adds a
//! constant the dealer chose blindly. The pair opens `e = A_0 - x`, `d = C_lambda - y` (uniform) and, once per
//! layer, `sum_g rho_g Z_g`.
//!
//! The check binds the support of every payload component to one index `alpha` and the first component to
//! `e_alpha`. It does not bind `alpha` to `-r_top` or the payload to `(1, r_low, r_low^2, ...)` for the mask's
//! `r_low`; the mask-binding check below does.
//!
//! ## Mask-binding check
//! [`crate::mask_bind`]: `[W] = omega^{-r_top}` and `[r_low]` are computed inside the MPC from the bits of the key
//! dealer's authenticated mask, `[W_m] = [r_low]^m [W]`, each evaluator inputs
//! `A^{(m)}_p = sum_i omega^i v^{(m)}_{p,i}`, and `[A^{(m)}_a] + [A^{(m)}_b] - [W_m]` is a zero check for every
//! `m <= d`. Once the one-hot check holds, `v^{(m)} = beta_m e_alpha` with `beta_0 = 1`, so `A^{(m)} = beta_m
//! omega^alpha`: the `m = 0` check holds iff `alpha = -r_top (mod K)` and, given that, the `m`-th iff
//! `beta_m = r_low^m` for the `r_low` of the authenticated mask (`mask_bound_payload` in
//! `lean/Hfhss/MaskBinding.lean`: either the payload is `(S mod 2^F)^m`, or it has an entry off `alpha`, which the
//! `mu` term catches except for at most one `lambda_m` and `K p61` of the `p61^2` pairs `(chi, mu)`:
//! `vector_support_sound`; control `rejects_payload_component_off_support_rejected`, with a `mu = 0` control). The
//! vector gate has no dealer-dealt Beaver triples, so its output is bound to the authenticated mask up to the
//! assumptions in [`crate::mask_bind`] (honest MAC preprocessor; the key dealer may still substitute its own input
//! share).
//! "Accepted" means [`eval_vec_spline_layer_3pc`] returned `Ok` and [`SpdzLayerContext::verify_layer_batch`]
//! passed: the one-hot residual is checked in the layer only, the binding zero checks in both.

use crate::aes_ggm::{vdpf_eval_full_into, vdpf_gen, AesGgm, VdpfKey, VdpfScratch};
use crate::field61::{fp61_add, fp61_dot_lazy, fp61_dot_rot, fp61_from_i64, fp61_mul, fp61_reduce128, fp61_reduce_u64, fp61_sub, P61};
use crate::field61::AuthShare3;
use crate::mask_bind::{bind_finish, bind_prepare, BindFlags, BindPrep, BindSpec};
use crate::spline3pc::{check_bind_flags, gate_wires, omega_powers, DealerTranscriptView, FaultInjection, SpdzLayerContext, SplineError, Wire, WireAuth};
use crate::turboshake::turboshake256;

/// Public `K`-bucket degree-`d` table over `Fp61`: `c[j][b]` multiplies `dx^j` (`dx` in ticks), output `Q_out`.
#[derive(Clone, Debug)]
pub struct VecSplineTable {
    pub k_bits: usize,
    pub frac_bits: usize,
    pub degree: usize,
    pub out_bits: u32,
    pub x_min: f64,
    pub width: f64,
    pub c: Vec<Vec<u64>>,
}

/// Solve the `n x n` Vandermonde system `sum_j c_j u_i^j = y_i`.
fn poly_through(us: &[f64], ys: &[f64]) -> Vec<f64> {
    let n = us.len();
    let mut m: Vec<Vec<f64>> = (0..n).map(|i| (0..n).map(|j| us[i].powi(j as i32)).chain(std::iter::once(ys[i])).collect()).collect();
    for col in 0..n {
        let piv = (col..n).max_by(|&a, &b| m[a][col].abs().total_cmp(&m[b][col].abs())).unwrap();
        m.swap(col, piv);
        for row in 0..n {
            if row != col {
                let f = m[row][col] / m[col][col];
                for k in col..=n {
                    m[row][k] -= f * m[col][k];
                }
            }
        }
    }
    (0..n).map(|j| m[j][n] / m[j][j]).collect()
}

fn binom(n: usize, k: usize) -> u64 {
    (0..k).fold(1u64, |acc, i| acc * (n - i) as u64 / (i as u64 + 1))
}

impl VecSplineTable {
    /// Per bucket, the degree-`d` interpolant of `f` at the `d + 1` Chebyshev nodes of the two-sided window.
    pub fn from_fn(k_bits: usize, frac_bits: usize, degree: usize, out_bits: u32, x_min: f64, width: f64, f: impl Fn(f64) -> f64) -> Self {
        assert!((3..=12).contains(&k_bits) && k_bits + frac_bits <= 24 && (1..=3).contains(&degree));
        assert!(out_bits as usize >= degree * frac_bits && out_bits <= 58);
        let k = 1usize << k_bits;
        let h = width / k as f64;
        let n = degree + 1;
        let nodes: Vec<f64> = (0..n).map(|i| ((2 * i + 1) as f64 * std::f64::consts::PI / (2 * n) as f64).cos()).collect();
        let mut c = vec![vec![0u64; k]; n];
        for b in 0..k {
            let knot = x_min + b as f64 * h;
            let ys: Vec<f64> = nodes.iter().map(|&u| f(knot + u * h)).collect();
            let poly = poly_through(&nodes, &ys);
            for (j, &pj) in poly.iter().enumerate() {
                let scale = (2f64).powi(out_bits as i32 - (j * frac_bits) as i32);
                c[j][b] = fp61_from_i64((pj * scale).round() as i64);
            }
        }
        Self { k_bits, frac_bits, degree, out_bits, x_min, width, c }
    }

    /// 256 buckets, degree 2, 14 fraction bits (22-bit ring), `Q46`.
    pub fn quad256(x_min: f64, width: f64, f: impl Fn(f64) -> f64) -> Self {
        Self::from_fn(8, 14, 2, 46, x_min, width, f)
    }

    /// 64 buckets, degree 3, 12 fraction bits (18-bit ring), `Q54`.
    pub fn cubic64(x_min: f64, width: f64, f: impl Fn(f64) -> f64) -> Self {
        Self::from_fn(6, 12, 3, 54, x_min, width, f)
    }

    pub fn buckets(&self) -> usize {
        1 << self.k_bits
    }

    pub fn ring_bits(&self) -> usize {
        self.k_bits + self.frac_bits
    }

    pub fn ring_mask(&self) -> u32 {
        ((1u64 << self.ring_bits()) - 1) as u32
    }

    pub fn payload_len(&self) -> usize {
        self.degree + 1
    }

    pub fn tick(&self) -> f64 {
        self.width / ((1u64 << self.ring_bits()) as f64)
    }

    /// Ring encoding of `x` (no clamping).
    pub fn encode_ring(&self, x: f64) -> u32 {
        (((x - self.x_min) / self.tick()).round() as i64 as u32) & self.ring_mask()
    }

    /// Exact value of bucket `b` at signed tick offset `dx`.
    pub fn eval_bucket_fp61(&self, b: usize, dx: i64) -> u64 {
        let mut acc = 0u64;
        let dxf = fp61_from_i64(dx);
        let mut pw = 1u64;
        for j in 0..=self.degree {
            acc = fp61_add(acc, fp61_mul(self.c[j][b & (self.buckets() - 1)], pw));
            pw = fp61_mul(pw, dxf);
        }
        acc
    }

    pub fn decode(&self, y: u64) -> f64 {
        let s = if y <= P61 / 2 { y as i64 } else { -((P61 - y) as i64) };
        s as f64 / (2f64).powi(self.out_bits as i32)
    }

    /// Sup error against `f` over every ring point of `[x_min, x_min + width - h)` and both window cases.
    pub fn sup_error(&self, f: impl Fn(f64) -> f64) -> f64 {
        let frac = 1i64 << self.frac_bits;
        let top_valid = (1u32 << self.ring_bits()) - (1u32 << self.frac_bits);
        let mut worst = 0f64;
        for xr in 0..top_valid {
            let x = self.x_min + xr as f64 * self.tick();
            let (b, low) = ((xr >> self.frac_bits) as usize, (xr as i64) & (frac - 1));
            let want = f(x);
            let e0 = (self.decode(self.eval_bucket_fp61(b, low)) - want).abs();
            let e1 = (self.decode(self.eval_bucket_fp61(b + 1, low - frac)) - want).abs();
            worst = worst.max(e0).max(e1);
        }
        worst
    }

    /// `binom(j, m) hl^{j - m} (-1)^m` for every `(m, j)` with `j >= m`, flattened row-major over `m`.
    #[inline]
    fn recombine_coeffs(&self, hl: u64) -> Vec<u64> {
        let d = self.degree;
        let mut hp = vec![1u64; d + 1];
        for i in 1..=d {
            hp[i] = fp61_mul(hp[i - 1], hl);
        }
        let mut out = Vec::with_capacity((d + 1) * (d + 2) / 2);
        for m in 0..=d {
            for j in m..=d {
                let v = fp61_mul(binom(j, m), hp[j - m]);
                out.push(if m % 2 == 1 { fp61_sub(0, v) } else { v });
            }
        }
        out
    }
}

/// Dealer side of one gate: keys for `(1, r_low, ..., r_low^d) * [i == -r_top]`.
pub fn vspline_deal(g: &AesGgm, table: &VecSplineTable, r_full: u32, seed_a: [u8; 16], seed_b: [u8; 16]) -> (VdpfKey, VdpfKey) {
    let k = table.buckets();
    let r_full = r_full & table.ring_mask();
    let r_top = (r_full >> table.frac_bits) as usize;
    let r_low = (r_full & ((1u32 << table.frac_bits) - 1)) as u64;
    vspline_deal_at(g, table, (k - r_top) & (k - 1), r_low, seed_a, seed_b)
}

/// Keys for `(1, r_low, ..., r_low^d) * [i == alpha]` with `alpha` and `r_low` given directly (what a key dealer
/// that ignores the mask could deal).
pub fn vspline_deal_at(g: &AesGgm, table: &VecSplineTable, alpha: usize, r_low: u64, seed_a: [u8; 16], seed_b: [u8; 16]) -> (VdpfKey, VdpfKey) {
    let mut beta = vec![1u64; table.payload_len()];
    for m in 1..beta.len() {
        beta[m] = fp61_mul(beta[m - 1], r_low);
    }
    vdpf_gen(g, table.k_bits, alpha, &beta, seed_a, seed_b)
}

/// Batch challenge of one evaluator pair: `chi` and its power tables, fixed by hashing the pair seed with the
/// digest of every correction word the dealer sent for the batch.
#[derive(Clone, Debug)]
pub struct OneHotBatch {
    pub chi: u64,
    seed: [u8; 32],
    pw: Vec<u64>,
    pw2: Vec<u64>,
}

/// Per-gate coefficients `(lambda_1.., mu, nu, rho)` drawn from the batch seed.
#[derive(Clone, Debug)]
pub struct GateCoeffs {
    pub lambda: Vec<u64>,
    pub mu: u64,
    pub nu: u64,
    pub rho: u64,
}

/// `TurboSHAKE256` digest of a batch's correction words, in gate order.
pub fn cw_digest<'a>(cws: impl IntoIterator<Item = &'a [u8]>) -> [u8; 32] {
    let mut inp = b"dark-nonlin/vspline/cw-digest/v1".to_vec();
    for cw in cws {
        inp.extend_from_slice(&(cw.len() as u32).to_le_bytes());
        inp.extend_from_slice(cw);
    }
    let mut d = [0u8; 32];
    turboshake256(&inp, 0x1F, &mut d);
    d
}

impl OneHotBatch {
    /// The dealer knows the digest but not `pair_seed`, so `chi` is unpredictable to it until it has committed.
    pub fn derive(pair_seed: &[u8; 16], batch: u64, digest: &[u8; 32], buckets: usize) -> Self {
        let mut inp = b"dark-nonlin/vspline/one-hot-batch/v1".to_vec();
        inp.extend_from_slice(pair_seed);
        inp.extend_from_slice(&batch.to_le_bytes());
        inp.extend_from_slice(digest);
        let mut raw = [0u8; 48];
        turboshake256(&inp, 0x1F, &mut raw);
        let chi = fp61_reduce128(u128::from_le_bytes(raw[0..16].try_into().unwrap()));
        let seed: [u8; 32] = raw[16..48].try_into().unwrap();
        let chi2 = fp61_mul(chi, chi);
        let (mut pw, mut pw2) = (Vec::with_capacity(buckets), Vec::with_capacity(buckets));
        let (mut p1, mut p2) = (1u64, 1u64);
        for _ in 0..buckets {
            pw.push(p1);
            pw2.push(p2);
            p1 = fp61_mul(p1, chi);
            p2 = fp61_mul(p2, chi2);
        }
        Self { chi, seed, pw, pw2 }
    }

    pub fn gate(&self, gate: u64, payload_len: usize) -> GateCoeffs {
        let mut inp = Vec::with_capacity(48);
        inp.extend_from_slice(&self.seed);
        inp.extend_from_slice(&gate.to_le_bytes());
        let n = 3 + payload_len;
        let mut raw = [0u8; 16 * 8];
        turboshake256(&inp, 0x1F, &mut raw[..16 * n]);
        let f: Vec<u64> = raw[..16 * n].chunks_exact(16).map(|c| fp61_reduce128(u128::from_le_bytes(c.try_into().unwrap()))).collect();
        GateCoeffs { mu: f[0], nu: f[1], rho: f[2], lambda: f[3..3 + payload_len].to_vec() }
    }
}

/// One evaluator's shares of the sketch values.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct SketchShare {
    pub a0: u64,
    pub b0: u64,
    pub al: u64,
    pub cl: u64,
    pub c0: u64,
}

/// Dealer tuple `(x, x^2, y, x y)`, one evaluator's additive share.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct CheckTupleShare {
    pub x: u64,
    pub xx: u64,
    pub y: u64,
    pub xy: u64,
}

/// Split a fresh tuple from four uniform `x, y` and two share masks `s` into shares for evaluators 0 and 1.
pub fn check_tuple_shares(x: u64, y: u64, masks: [u64; 4]) -> [CheckTupleShare; 2] {
    let (xx, xy) = (fp61_mul(x, x), fp61_mul(x, y));
    let s0 = CheckTupleShare { x: masks[0], xx: masks[1], y: masks[2], xy: masks[3] };
    let s1 = CheckTupleShare { x: fp61_sub(x, s0.x), xx: fp61_sub(xx, s0.xx), y: fp61_sub(y, s0.y), xy: fp61_sub(xy, s0.xy) };
    [s0, s1]
}

/// Reusable per-worker buffers.
#[derive(Default, Debug)]
pub struct VecSplineScratch {
    pub vdpf: VdpfScratch,
    pub full: Vec<u64>,
}

impl VecSplineScratch {
    pub fn new() -> Self {
        Self::default()
    }
}

/// Evaluator: `EvalFull` once, then the output share and, when `chal` is given, the sketch shares.
pub fn vspline_eval_share(
    g: &AesGgm,
    table: &VecSplineTable,
    key: &VdpfKey,
    hat: u32,
    chal: Option<(&OneHotBatch, &GateCoeffs)>,
    sc: &mut VecSplineScratch,
) -> (u64, SketchShare) {
    let k = table.buckets();
    let l = table.payload_len();
    assert_eq!((key.domain_bits, key.payload_len), (table.k_bits, l));
    sc.full.resize(k * l, 0);
    vdpf_eval_full_into(g, key, &mut sc.full, &mut sc.vdpf);
    let hat = hat & table.ring_mask();
    let hat_top = (hat >> table.frac_bits) as usize;
    let hl = (hat & ((1u32 << table.frac_bits) - 1)) as u64;
    let coef = table.recombine_coeffs(hl);
    let mut y = 0u64;
    let mut idx = 0;
    for m in 0..l {
        let v = &sc.full[m * k..(m + 1) * k];
        for j in m..l {
            y = fp61_add(y, fp61_mul(coef[idx], fp61_dot_rot(v, &table.c[j], hat_top)));
            idx += 1;
        }
    }
    let mut sk = SketchShare::default();
    if let Some((bt, gc)) = chal {
        assert_eq!(bt.pw.len(), k);
        let v0 = &sc.full[0..k];
        sk.a0 = fp61_dot_lazy(v0, &bt.pw);
        sk.b0 = fp61_dot_lazy(v0, &bt.pw2);
        sk.c0 = v0.iter().fold(0, |s, &v| fp61_add(s, v));
        for m in 1..l {
            let v = &sc.full[m * k..(m + 1) * k];
            let am = fp61_dot_lazy(v, &bt.pw);
            let cm = v.iter().fold(0, |s, &x| fp61_add(s, x));
            sk.al = fp61_add(sk.al, fp61_mul(gc.lambda[m], am));
            sk.cl = fp61_add(sk.cl, fp61_mul(gc.lambda[m], cm));
        }
    }
    (y, sk)
}

/// Evaluator's half of the check openings: `(e_p, d_p) = (A_0 - x, C_lambda - y)`.
#[inline]
pub fn check_open_share(sk: &SketchShare, t: &CheckTupleShare) -> (u64, u64) {
    (fp61_sub(sk.a0, t.x), fp61_sub(sk.cl, t.y))
}

/// Evaluator's share of `rho * Z` once `e, d` are open. `lead` is true for exactly one evaluator of the pair.
#[inline]
pub fn check_z_share(lead: bool, sk: &SketchShare, t: &CheckTupleShare, e: u64, d: u64, ch: &GateCoeffs) -> u64 {
    let mut a0sq = fp61_add(fp61_mul(fp61_add(e, e), t.x), t.xx);
    let mut cla0 = fp61_add(fp61_add(fp61_mul(d, t.x), fp61_mul(e, t.y)), t.xy);
    let mut c0m1 = sk.c0;
    if lead {
        a0sq = fp61_add(a0sq, fp61_mul(e, e));
        cla0 = fp61_add(cla0, fp61_mul(d, e));
        c0m1 = fp61_sub(c0m1, 1);
    }
    let z = fp61_add(
        fp61_add(fp61_sub(a0sq, sk.b0), fp61_mul(ch.mu, fp61_sub(sk.al, cla0))),
        fp61_mul(ch.nu, c0m1),
    );
    fp61_mul(ch.rho, z)
}

/// Shift a key's leaf correction so the pair reconstructs `e_alpha + delta e_j - delta e_{j+1}` on component 0
/// (`j = alpha mod 8`, both slots in `alpha`'s leaf block): the vector still sums to one.
pub fn blend_adjacent_leaf_slots(key: &mut VdpfKey, alpha_slot: usize, delta: u64) {
    let l = key.payload_len;
    let (j0, j1) = (alpha_slot % 8, (alpha_slot + 1) % 8);
    key.leaf_cw[j0 * l] = fp61_add(key.leaf_cw[j0 * l], fp61_reduce_u64(delta));
    key.leaf_cw[j1 * l] = fp61_sub(key.leaf_cw[j1 * l], fp61_reduce_u64(delta));
}

/// `(output shares, dealer views, key bytes per evaluator)`, as in [`crate::spline3pc`].
pub type VecLayerOutput = (Vec<[u64; 3]>, Vec<DealerTranscriptView>, usize);

/// Per-layer statistics of [`eval_vec_spline_layer_3pc`].
#[derive(Clone, Copy, Debug, Default)]
pub struct VecSplineStats {
    pub gates: usize,
    pub key_bytes_per_evaluator: usize,
    /// Masked opening: `u_c` to two evaluators plus `u_a <-> u_b`, ring elements of `ceil(R / 8)` bytes.
    pub online_spline_bytes_per_gate: usize,
    /// One-hot check: `e, d` both ways (`Fp61`, 8 bytes each), amortised final opening excluded.
    pub online_check_bytes_per_gate: usize,
    /// Mask binding: each evaluator broadcasts `A^{(m)}_p - rho` for `m <= d` (`Fp61`, 8 bytes each); the
    /// zero checks are opened in the layer's MAC check and the mask-side openings are excluded.
    pub online_bind_input_bytes_per_gate: usize,
    pub online_rounds_spline: usize,
}

/// Gates per one-hot batch: one `chi` per evaluator pair per batch.
pub const ONE_HOT_BATCH: usize = 4096;

struct Dealt {
    k_a: VdpfKey,
    k_b: VdpfKey,
    hat: u32,
    view: DealerTranscriptView,
    wa: [WireAuth; 3],
    tuple: [CheckTupleShare; 2],
    bind: BindPrep,
}

fn par_chunks<T: Send>(lo: usize, hi: usize, f: impl Fn(usize, usize) -> Result<Vec<T>, SplineError> + Sync) -> Result<Vec<T>, SplineError> {
    let n = hi - lo;
    let workers = std::thread::available_parallelism().map(|p| p.get()).unwrap_or(4).min(24);
    if n < 64 || workers < 2 {
        return f(lo, hi);
    }
    let chunk = n.div_ceil(workers);
    let f = &f;
    std::thread::scope(|s| {
        let hs: Vec<_> = (lo..hi).step_by(chunk).map(|a| s.spawn(move || f(a, (a + chunk).min(hi)))).collect();
        let mut all = Vec::with_capacity(n);
        for h in hs {
            all.extend(h.join().unwrap()?);
        }
        Ok(all)
    })
}

/// In-process 3-custodian layer: dealer, both evaluators, SPDZ wire zero-checks and the one-hot check.
/// Returns the `Fp61` output shares at `Q_out` (dealer share `0`) like [`crate::spline3pc`].
pub fn eval_vec_spline_layer_3pc(
    table: &VecSplineTable,
    x_shares: &[impl crate::convert::SplineInput],
    ctx: &mut SpdzLayerContext,
    faults: &FaultInjection,
) -> Result<(VecLayerOutput, VecSplineStats), SplineError> {
    let g = AesGgm::new();
    let ring_bits = table.ring_bits() as u32;
    let mask = table.ring_mask();
    let l = table.payload_len();
    let k = table.buckets();
    let n = x_shares.len();
    let kb = VdpfKey::key_bytes(table.k_bits, l);
    let rb = table.ring_bits().div_ceil(8);
    let stats = VecSplineStats {
        gates: n,
        key_bytes_per_evaluator: kb,
        online_spline_bytes_per_gate: 4 * rb,
        online_check_bytes_per_gate: 2 * 2 * 8,
        online_bind_input_bytes_per_gate: 2 * l * 8,
        online_rounds_spline: 1,
    };
    if n == 0 {
        return Ok(((Vec::new(), Vec::new(), kb), stats));
    }
    // Evaluator-pair seeds: pair `(c+1, c+2)` holds `pair[c]`. OS entropy, never the dealer's PRG (see
    // [`crate::spline3pc`]): a seed the dealer can recompute lets it fix `chi` and then choose the other key.
    let pair_seeds = crate::spline3pc::evaluator_pair_seeds();
    let rng = ctx.prg().reserve(n as u64);
    let auth = ctx.prg().reserve(3 * n as u64);
    let ctx_ro: &SpdzLayerContext = ctx;
    let spec = BindSpec { k_bits: table.k_bits, frac_bits: table.frac_bits, payload_len: l };
    let omega_pw = omega_powers(table.k_bits);
    let (mut ys, mut views, mut zs) = (Vec::with_capacity(n), Vec::with_capacity(n), Vec::with_capacity(3 * n));
    let mut flags: Vec<BindFlags> = Vec::with_capacity(n);
    let mut z_total = 0u64;
    for (bi, blo) in (0..n).step_by(ONE_HOT_BATCH).enumerate() {
        let bhi = (blo + ONE_HOT_BATCH).min(n);
        // Dealer phase for the whole batch.
        let dealt: Vec<Dealt> = par_chunks(blo, bhi, |lo, hi| {
            let mut out = Vec::with_capacity(hi - lo);
            for gate in lo..hi {
                let xs = &x_shares[gate];
                let g64 = gate as u64;
                let (c, a, b) = (gate % 3, (gate + 1) % 3, (gate + 2) % 3);
                let dm = rng.words::<2>(b"dark-nonlin/vspline/dealer-mask", g64);
                let (r_a, r_b, r_c) = (dm[0] as u32 & mask, (dm[0] >> 32) as u32 & mask, dm[1] as u32 & mask);
                let (input_tags, xs) = (xs.tags(), xs.words());
                let (x_c, r_c) = faults.own_share(gate, xs[c], r_c, table.frac_bits, table.ring_bits());

                let r_full = r_a.wrapping_add(r_b).wrapping_add(r_c) & mask;
                let seeds = rng.bytes::<32>(b"dark-nonlin/vspline/vdpf-seeds", g64);
                let r_top = (r_full >> table.frac_bits) as usize;
                let r_low = (r_full & ((1u32 << table.frac_bits) - 1)) as u64;
                let alpha = faults.key_alpha(gate, (k - r_top) & (k - 1), k);
                let (s_a, s_b) = (seeds[0..16].try_into().unwrap(), seeds[16..32].try_into().unwrap());
                let r_sum = r_a as u64 + r_b as u64 + r_c as u64;
                let (_, nonbit_r_low) = crate::mask_bind::dealer_bits(&spec, gate, r_sum, r_low, faults);
                let payload_r_low = faults.payload_r_low(gate, nonbit_r_low);
                let (mut k_a, mut k_b) = vspline_deal_at(&g, table, alpha, payload_r_low, s_a, s_b);
                if let Some((fg, delta)) = faults.corrupt_dpf_leaf_delta {
                    if fg == gate {
                        k_a.leaf_cw[0] = fp61_add(k_a.leaf_cw[0], fp61_reduce_u64(delta));
                        k_b.leaf_cw[0] = k_a.leaf_cw[0];
                    }
                }
                if let Some((fg, delta)) = faults.blend_adjacent_leaf_delta {
                    if fg == gate {
                        blend_adjacent_leaf_slots(&mut k_a, alpha, delta);
                        k_b.leaf_cw = k_a.leaf_cw.clone();
                    }
                }
                let u_c = (x_c.wrapping_add(r_c)) & mask;
                let u_a_honest = (xs[a].wrapping_add(r_a)) & mask;
                let u_b = (xs[b].wrapping_add(r_b)) & mask;
                let u_a_wire = match faults.corrupt_eval_a_u_delta {
                    Some((fg, d)) if fg == gate => u_a_honest.wrapping_add(d) & mask,
                    _ => u_a_honest,
                };
                let hat = u_a_wire.wrapping_add(u_b).wrapping_add(u_c) & mask;
                let blinds = rng.fp61::<2>(b"dark-nonlin/vspline/blind-pads", g64);
                let view = DealerTranscriptView { blinded_pub_a: fp61_add(u_a_wire as u64, blinds[0]), blinded_pub_b: fp61_add(u_b as u64, blinds[1]) };
                let wires = [
                    Wire { party: c, x_p: xs[c], r_p: r_c, u_w: u_c, s_bl: 0 },
                    Wire { party: a, x_p: xs[a], r_p: r_a, u_w: u_a_wire, s_bl: blinds[0] },
                    Wire { party: b, x_p: xs[b], r_p: r_b, u_w: u_b, s_bl: blinds[1] },
                ];
                let wa = gate_wires(ctx_ro, &auth, g64, input_tags, &wires, ring_bits, a, u_a_honest, faults);
                let r_auth = [wa[0].r, wa[1].r, wa[2].r];
                let carries = [wa[0].carry, wa[1].carry, wa[2].carry];
                let bind = bind_prepare(ctx_ro, &auth, g64, &spec, gate, faults, r_auth, carries, r_sum, r_low, alpha, payload_r_low);
                let tw = auth.fp61_at::<6>(b"dark-nonlin/bind/check-tuple", 3 * g64, 0);
                let tuple = check_tuple_shares(tw[0], tw[1], [tw[2], tw[3], tw[4], tw[5]]);
                out.push(Dealt { k_a, k_b, hat, view, wa, tuple, bind });
            }
            Ok(out)
        })?;
        // Each pair hashes the correction words both of its members received, then derives its batch challenge.
        let batches: Vec<OneHotBatch> = (0..3)
            .map(|c| {
                let cws: Vec<Vec<u8>> = (blo..bhi).filter(|g| g % 3 == c).flat_map(|g| [dealt[g - blo].k_a.cw_bytes(), dealt[g - blo].k_b.cw_bytes()]).collect();
                OneHotBatch::derive(&pair_seeds[c], bi as u64, &cw_digest(cws.iter().map(|v| v.as_slice())), k)
            })
            .collect();
        // Evaluator phase.
        let evals: Vec<([u64; 3], u64, Vec<AuthShare3>, BindFlags)> = par_chunks(blo, bhi, |lo, hi| {
            let mut sc = VecSplineScratch::new();
            let mut out = Vec::with_capacity(hi - lo);
            for gate in lo..hi {
                let d = &dealt[gate - blo];
                let (c, a, b) = (gate % 3, (gate + 1) % 3, (gate + 2) % 3);
                let gc = batches[c].gate(gate as u64, l);
                // Each evaluator's binding inputs `A^{(m)}_p = sum_i omega^i v^{(m)}_{p,i}` from its own `EvalFull`.
                let binding_inputs = |full: &[u64]| -> Vec<u64> { (0..l).map(|m| fp61_dot_lazy(&full[m * k..(m + 1) * k], &omega_pw)).collect() };
                let (y_a, sk_a) = vspline_eval_share(&g, table, &d.k_a, d.hat, Some((&batches[c], &gc)), &mut sc);
                let a_a = binding_inputs(&sc.full);
                let (y_b, sk_b) = vspline_eval_share(&g, table, &d.k_b, d.hat, Some((&batches[c], &gc)), &mut sc);
                let a_b = binding_inputs(&sc.full);
                let a_sh: Vec<(u64, u64)> = a_a.into_iter().zip(a_b).collect();
                let (mut bz, fl) = bind_finish(ctx_ro, &auth, &d.bind, &a_sh, faults);
                bz.splice(0..0, d.wa.iter().map(|w| w.z));
                let [t_a, t_b] = &d.tuple;
                let (e_a, d_a) = check_open_share(&sk_a, t_a);
                let (e_b, d_b) = check_open_share(&sk_b, t_b);
                let (e, dd) = (fp61_add(e_a, e_b), fp61_add(d_a, d_b));
                let zg = fp61_add(check_z_share(true, &sk_a, t_a, e, dd, &gc), check_z_share(false, &sk_b, t_b, e, dd, &gc));
                let mut y = [0u64; 3];
                y[a] = y_a;
                y[b] = y_b;
                out.push((y, zg, bz, fl));
            }
            Ok(out)
        })?;
        for (d, (y, zg, bz, fl)) in dealt.into_iter().zip(evals) {
            ys.push(y);
            views.push(d.view);
            zs.extend_from_slice(&bz);
            z_total = fp61_add(z_total, zg);
            flags.push(fl);
        }
    }
    ctx.record_zero_checks(&zs);
    if z_total != 0 {
        return Err(SplineError::OneHotCheckFailed { gates: n, residual: z_total });
    }
    check_bind_flags(&flags)?;
    Ok(((ys, views, kb), stats))
}

// =================================================================================================
// Direct-to-RSS Single-Traversal Vector Spline over `M61 = 2^61 - 1` (`0` Post-Eval Reshare Comm)
// =================================================================================================

use crate::rns_trunc::{m61_add, m61_from_i128, m61_mul, m61_neg, M61};
use crate::rss_direct_fss::{
    rss_direct_dpf_eval_full, rss_direct_dpf_gen, FssRing, Rss3PcKeygenParty, Rss3PcKeygenStats,
    RssBitShare, RssDirectDpfKey, RssShare,
};

impl VecSplineTable {
    /// Convert this table's centered signed fixed-point coefficients to `M61 = 2^61 - 1`.
    pub fn coeffs_m61(&self) -> Vec<Vec<u64>> {
        self.c
            .iter()
            .map(|row| {
                row.iter()
                    .map(|&y| {
                        let signed = if y <= P61 / 2 { y as i128 } else { -((P61 - y) as i128) };
                        m61_from_i128(signed)
                    })
                    .collect()
            })
            .collect()
    }

    /// Decode a centered `M61` fixed-point output at `Q_{out_bits}`.
    pub fn decode_m61(&self, y: u64) -> f64 {
        let s = if y <= M61 / 2 { y as i64 } else { -((M61 - y) as i64) };
        s as f64 / (2f64).powi(self.out_bits as i32)
    }

    fn recombine_coeffs_m61(&self, hl: u64) -> Vec<u64> {
        let d = self.degree;
        let mut hp = vec![1u64; d + 1];
        for i in 1..=d {
            hp[i] = m61_mul(hp[i - 1], hl);
        }
        let mut out = Vec::with_capacity((d + 1) * (d + 2) / 2);
        for m in 0..=d {
            for j in m..=d {
                let v = m61_mul(binom(j, m), hp[j - m]);
                out.push(if m % 2 == 1 { m61_neg(v) } else { v });
            }
        }
        out
    }
}

/// Deal a single-traversal direct-to-RSS vector-payload DPF key triple `[k0, k1, k2]` over `M61`
/// for `(1, r_low, ..., r_low^d) * [i == -r_top]`.
pub fn vspline_rss_direct_deal_m61(
    table: &VecSplineTable,
    r_full: u32,
    root_seeds: [[u8; 16]; 3],
    rng_seed: [u8; 32],
) -> [RssDirectDpfKey; 3] {
    let k = table.buckets();
    let r_full = r_full & table.ring_mask();
    let r_top = (r_full >> table.frac_bits) as usize;
    let r_low = (r_full & ((1u32 << table.frac_bits) - 1)) as u64;
    let alpha = ((k - r_top) & (k - 1)) as u64;
    let mut beta = vec![1u64; table.payload_len()];
    for m in 1..beta.len() {
        beta[m] = m61_mul(beta[m - 1], r_low);
    }
    rss_direct_dpf_gen(table.k_bits, alpha, &beta, FssRing::M61, root_seeds, rng_seed, true)
}

/// Dealer-free 3PC distributed message-passing generation of a direct-to-RSS vector-payload DPF
/// spline correlation over `M61` (`(1, r_low, ..., r_low^d) * [i == (-r_top) mod K]`).
///
/// Each party `p in 0..3` executes in an isolated thread receiving ONLY its `(2, 3)` binary RSS bit
/// shares `r_full_bits_lsb[p]` (`table.ring_bits()` bits), its own `root_seeds[p]`, and its two
/// pairwise PRZS seeds, exchanging real wire messages without ANY party reconstructing `r_full`,
/// `r_top`, `alpha`, `r_low`, `beta`, or peers' `root_seed`s.
pub fn vspline_rss_direct_dkg_3pc_m61(
    table: &VecSplineTable,
    r_full_bits_lsb: [Vec<RssBitShare>; 3],
    root_seeds: [[u8; 16]; 3],
    pair_seeds: [[u8; 32]; 3],
) -> ([RssDirectDpfKey; 3], [RssShare; 3], Rss3PcKeygenStats) {
    let ring_bits = table.ring_bits();
    let frac_bits = table.frac_bits;
    let k_bits = table.k_bits;
    let degree = table.degree;
    let [p0, p1, p2] = Rss3PcKeygenParty::spawn_connected_triple(pair_seeds);
    let [rb0, rb1, rb2] = r_full_bits_lsb;

    let run_one = |mut p: Rss3PcKeygenParty, my_bits: Vec<RssBitShare>, own_root: [u8; 16]| {
        assert_eq!(my_bits.len(), ring_bits);
        let me = p.party;
        let r_low_bits = &my_bits[0..frac_bits];
        let r_top_bits = &my_bits[frac_bits..ring_bits];

        // 1. `alpha = (-r_top) mod 2^k_bits` in binary RSS.
        let alpha_bits = p.binary_neg_mod2n(r_top_bits);

        // 2. Convert `r_low` bits to `M61` RSS and full mask bits to `Z_{2^64}` RSS.
        let low_m61 = p.b2a_ring_batch(r_low_bits, FssRing::M61);
        let mut r_low_rss = RssShare::default();
        for (j, &b) in low_m61.iter().enumerate() {
            r_low_rss = r_low_rss.add(b.scale(1u64 << j, FssRing::M61), FssRing::M61);
        }

        let all_z64 = p.b2a_ring_batch(&my_bits, FssRing::Z2_64);
        let mut r_mask_z64 = RssShare::default();
        for (j, &b) in all_z64.iter().enumerate() {
            r_mask_z64 = r_mask_z64.add(b.scale(1u64 << j, FssRing::Z2_64), FssRing::Z2_64);
        }

        // 3. Payload powers `(1, r_low, ..., r_low^degree)` over `M61`.
        let one_m61 = match me {
            0 => RssShare { s0: 1, s1: 0 },
            1 => RssShare { s0: 0, s1: 0 },
            2 => RssShare { s0: 0, s1: 1 },
            _ => unreachable!(),
        };
        let mut beta_rss = Vec::with_capacity(degree + 1);
        beta_rss.push(one_m61);
        if degree >= 1 {
            beta_rss.push(r_low_rss);
        }
        for m in 2..=degree {
            let prev = beta_rss[m - 1];
            let next_pw = p.mul_ring_batch(&[prev], &[r_low_rss], FssRing::M61)[0];
            beta_rss.push(next_pw);
        }

        // 4. Distributed 3PC direct-to-RSS DPF keygen with early termination (`leaf_bits = 3`).
        let key = p.keygen_dpf(k_bits, &alpha_bits, &beta_rss, FssRing::M61, own_root, true);
        (key, r_mask_z64, p.rounds, p.bytes_sent)
    };

    let (r0, r1, r2) = std::thread::scope(|s| {
        let h0 = s.spawn(move || run_one(p0, rb0, root_seeds[0]));
        let h1 = s.spawn(move || run_one(p1, rb1, root_seeds[1]));
        let h2 = s.spawn(move || run_one(p2, rb2, root_seeds[2]));
        (h0.join().unwrap(), h1.join().unwrap(), h2.join().unwrap())
    });

    let stats = Rss3PcKeygenStats {
        domain_bits: k_bits,
        rounds_per_party: [r0.2, r1.2, r2.2],
        bytes_sent_per_party: [r0.3, r1.3, r2.3],
    };
    ([r0.0, r1.0, r2.0], [r0.1, r1.1, r2.1], stats)
}

/// Evaluate one party's direct-to-RSS vector spline share over `M61` in a single GGM traversal:
/// directly outputs a valid `(2, 3)` `RssShare` with **0 post-eval reshare communication**.
pub fn vspline_rss_direct_eval_share_m61(
    table: &VecSplineTable,
    coeffs_m61: &[Vec<u64>],
    key: &RssDirectDpfKey,
    hat: u32,
) -> RssShare {
    let k = table.buckets();
    let l = table.payload_len();
    assert_eq!((key.domain_bits, key.payload_len, key.ring), (table.k_bits, l, FssRing::M61));
    let full = rss_direct_dpf_eval_full(key);
    let hat = hat & table.ring_mask();
    let hat_top = (hat >> table.frac_bits) as usize;
    let hl = (hat & ((1u32 << table.frac_bits) - 1)) as u64;
    let coef = table.recombine_coeffs_m61(hl);
    let mut y = RssShare::default();
    let mut idx = 0;
    for m in 0..l {
        let v = &full[m * k..(m + 1) * k];
        for j in m..l {
            let mut dot0 = 0u64;
            let mut dot1 = 0u64;
            let tab = &coeffs_m61[j];
            for i in 0..k {
                let c = tab[(i + hat_top) & (k - 1)];
                dot0 = m61_add(dot0, m61_mul(v[i].s0, c));
                dot1 = m61_add(dot1, m61_mul(v[i].s1, c));
            }
            let s_mj = RssShare { s0: dot0, s1: dot1 };
            y = y.add(s_mj.scale(coef[idx], FssRing::M61), FssRing::M61);
            idx += 1;
        }
    }
    y
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::spline64::share_u18_3pc;
    use crate::tables::share_u22_3pc;

    fn silu(x: f64) -> f64 {
        x / (1.0 + (-x).exp())
    }

    fn share(table: &VecSplineTable, xr: u32, tag: u64) -> [u32; 3] {
        if table.ring_bits() == 22 { share_u22_3pc(xr, b"vs", tag) } else { share_u18_3pc(xr, b"vs", tag) }
    }

    #[test]
    fn vector_payload_spline_matches_table_and_silu_both_configs() {
        for table in [VecSplineTable::quad256(-8.0, 16.0, silu), VecSplineTable::cubic64(-8.0, 16.0, silu)] {
            let sup = table.sup_error(silu);
            assert!(sup < 2e-5, "sup {sup}");
            let xs: Vec<f64> = (0..257).map(|i| -7.9 + 15.6 * (i as f64) / 256.0).collect();
            let shares: Vec<[u32; 3]> = xs.iter().enumerate().map(|(i, &x)| share(&table, table.encode_ring(x), i as u64)).collect();
            let mut ctx = SpdzLayerContext::new([0x51; 16]);
            let ((ys, views, kb), st) = eval_vec_spline_layer_3pc(&table, &shares, &mut ctx, &FaultInjection::default()).unwrap();
            ctx.verify_layer_batch(b"vspline-test").unwrap();
            assert_eq!(views.len(), xs.len());
            assert_eq!(kb, VdpfKey::key_bytes(table.k_bits, table.payload_len()));
            assert_eq!(st.online_rounds_spline, 1);
            for (i, (&x, y)) in xs.iter().zip(&ys).enumerate() {
                let xq = table.x_min + (table.encode_ring(x) as f64) * table.tick();
                let got = table.decode(fp61_add(fp61_add(y[0], y[1]), y[2]));
                assert!((got - silu(xq)).abs() <= sup + 1e-12, "gate {i}: x {x} got {got}");
            }
        }
    }

    #[test]
    fn lying_evaluator_still_caught_by_spdz_macs() {
        let table = VecSplineTable::quad256(-8.0, 16.0, silu);
        let shares: Vec<[u32; 3]> = (0..40).map(|i| share(&table, table.encode_ring(-4.0 + 0.2 * i as f64), i)).collect();
        let mut ctx = SpdzLayerContext::new([0x52; 16]);
        let lie = FaultInjection { corrupt_eval_a_u_delta: Some((11, 3)), corrupt_eval_a_hide_clear: true, ..Default::default() };
        eval_vec_spline_layer_3pc(&table, &shares, &mut ctx, &lie).unwrap();
        assert!(ctx.verify_layer_batch(b"vspline-test").is_err());
    }

    /// A unit-sum test `sum_i u_i == 1` accepts a dealer key whose reconstruction is
    /// `(1 - delta) e_alpha + delta e_{alpha + 1}`; the one-hot check rejects it (and a single-slot shift).
    #[test]
    fn rejects_old_unit_sum_accepts_blended_key_new_check_rejects() {
        let g = AesGgm::new();
        for table in [VecSplineTable::quad256(-8.0, 16.0, silu), VecSplineTable::cubic64(-8.0, 16.0, silu)] {
            let k = table.buckets();
            let r_full = 0x2_a5c3 & table.ring_mask();
            let alpha = (k - (r_full >> table.frac_bits) as usize) & (k - 1);
            let (mut ka, mut kb) = vspline_deal(&g, &table, r_full, [3; 16], [9; 16]);
            let delta = 0x1234_5678u64;
            blend_adjacent_leaf_slots(&mut ka, alpha, delta);
            kb.leaf_cw = ka.leaf_cw.clone();
            let mut sc = VecSplineScratch::new();
            let hat = 0x1_0101 & table.ring_mask();
            let (_, _) = vspline_eval_share(&g, &table, &ka, hat, None, &mut sc);
            let va = sc.full[..k].to_vec();
            vspline_eval_share(&g, &table, &kb, hat, None, &mut sc);
            let vb = sc.full[..k].to_vec();
            let u: Vec<u64> = va.iter().zip(&vb).map(|(&x, &y)| fp61_add(x, y)).collect();
            // Old check: passes.
            let unit_sum = u.iter().fold(0, |s, &v| fp61_add(s, v));
            assert_eq!(unit_sum, 1, "blended key must keep unit sum");
            // Reconstruction really is a blend, not a unit vector.
            let nz: Vec<usize> = (0..k).filter(|&i| u[i] != 0).collect();
            assert_eq!(nz.len(), 2);
            assert!(nz.contains(&alpha));
            assert!(u[alpha] == fp61_sub(1, delta) || u[alpha] == fp61_add(1, delta));
            // New check: rejects for every one of 64 independent pair seeds.
            let mut rejected = 0;
            for s in 0..64u8 {
                let bt = OneHotBatch::derive(&[s; 16], 0, &cw_digest([ka.cw_bytes().as_slice()]), k);
                let ch = bt.gate(7, table.payload_len());
                let (_, sa) = vspline_eval_share(&g, &table, &ka, hat, Some((&bt, &ch)), &mut sc);
                let (_, sb) = vspline_eval_share(&g, &table, &kb, hat, Some((&bt, &ch)), &mut sc);
                let [ta, tb] = check_tuple_shares(11, 13, [1, 2, 3, 4]);
                let (ea, da) = check_open_share(&sa, &ta);
                let (eb, db) = check_open_share(&sb, &tb);
                let (e, d) = (fp61_add(ea, eb), fp61_add(da, db));
                let z = fp61_add(check_z_share(true, &sa, &ta, e, d, &ch), check_z_share(false, &sb, &tb, e, d, &ch));
                rejected += (z != 0) as usize;
            }
            assert_eq!(rejected, 64);
            // Honest key: Z = 0 under every challenge.
            let (ka, kb) = vspline_deal(&g, &table, r_full, [3; 16], [9; 16]);
            for s in 0..16u8 {
                let bt = OneHotBatch::derive(&[s; 16], 0, &cw_digest([ka.cw_bytes().as_slice()]), k);
                let ch = bt.gate(7, table.payload_len());
                let (_, sa) = vspline_eval_share(&g, &table, &ka, hat, Some((&bt, &ch)), &mut sc);
                let (_, sb) = vspline_eval_share(&g, &table, &kb, hat, Some((&bt, &ch)), &mut sc);
                let [ta, tb] = check_tuple_shares(5, 6, [7, 8, 9, 10]);
                let (ea, da) = check_open_share(&sa, &ta);
                let (eb, db) = check_open_share(&sb, &tb);
                let (e, d) = (fp61_add(ea, eb), fp61_add(da, db));
                let z = fp61_add(check_z_share(true, &sa, &ta, e, d, &ch), check_z_share(false, &sb, &tb, e, d, &ch));
                assert_eq!(z, 0);
            }
        }
        // Layer level: blended key rejected, single-slot shift rejected, honest accepted.
        let table = VecSplineTable::quad256(-8.0, 16.0, silu);
        let shares: Vec<[u32; 3]> = (0..48).map(|i| share(&table, table.encode_ring(-6.0 + 0.25 * i as f64), i)).collect();
        let mut ctx = SpdzLayerContext::new([0x53; 16]);
        let bad = FaultInjection { blend_adjacent_leaf_delta: Some((17, 99)), ..Default::default() };
        assert!(matches!(eval_vec_spline_layer_3pc(&table, &shares, &mut ctx, &bad), Err(SplineError::OneHotCheckFailed { .. })));
        let mut ctx = SpdzLayerContext::new([0x54; 16]);
        let bad = FaultInjection { corrupt_dpf_leaf_delta: Some((5, 1)), ..Default::default() };
        assert!(matches!(eval_vec_spline_layer_3pc(&table, &shares, &mut ctx, &bad), Err(SplineError::OneHotCheckFailed { .. })));
    }

    /// A payload component off the support of `e_alpha` is caught by the `mu` term even though
    /// component 0 is a perfect unit vector.
    #[test]
    fn rejects_payload_component_off_support_rejected() {
        let g = AesGgm::new();
        let table = VecSplineTable::quad256(-8.0, 16.0, silu);
        let k = table.buckets();
        let r_full = 0x1_2345;
        let alpha = (k - (r_full >> table.frac_bits) as usize) & (k - 1);
        let (mut ka, mut kb) = vspline_deal(&g, &table, r_full, [1; 16], [2; 16]);
        let slot = (alpha + 3) % 8;
        ka.leaf_cw[slot * 3 + 2] = fp61_add(ka.leaf_cw[slot * 3 + 2], 77);
        kb.leaf_cw = ka.leaf_cw.clone();
        let mut sc = VecSplineScratch::new();
        let bt = OneHotBatch::derive(&[4; 16], 0, &cw_digest([ka.cw_bytes().as_slice()]), k);
        let ch = bt.gate(1, 3);
        let (_, sa) = vspline_eval_share(&g, &table, &ka, 0, Some((&bt, &ch)), &mut sc);
        let (_, sb) = vspline_eval_share(&g, &table, &kb, 0, Some((&bt, &ch)), &mut sc);
        assert_eq!(fp61_add(sa.c0, sb.c0), 1);
        let [ta, tb] = check_tuple_shares(21, 22, [23, 24, 25, 26]);
        let (ea, da) = check_open_share(&sa, &ta);
        let (eb, db) = check_open_share(&sb, &tb);
        let (e, d) = (fp61_add(ea, eb), fp61_add(da, db));
        assert_ne!(fp61_add(check_z_share(true, &sa, &ta, e, d, &ch), check_z_share(false, &sb, &tb, e, d, &ch)), 0);
        // Weakened checker: the same residual with `mu = 0` accepts the off-support payload.
        let weak = GateCoeffs { mu: 0, ..ch.clone() };
        assert_eq!(fp61_add(check_z_share(true, &sa, &ta, e, d, &weak), check_z_share(false, &sb, &tb, e, d, &weak)), 0);
    }

    /// A dealer who knows the pair seed fixes `chi` from `k_a` and then edits `k_b` only. The batch digest therefore
    /// covers both keys: changing `k_b`'s leaf words leaves a `k_a`-only digest (the previous design) unchanged
    /// and changes the one the pairs now hash.
    #[test]
    fn batch_digest_binds_both_keys() {
        let g = AesGgm::new();
        let table = VecSplineTable::quad256(-8.0, 16.0, silu);
        let (ka, kb) = vspline_deal(&g, &table, 0x1_2345 & table.ring_mask(), [3; 16], [9; 16]);
        let mut kb2 = kb.clone();
        kb2.leaf_cw[0] = fp61_add(kb2.leaf_cw[0], 1);
        let old = |b: &VdpfKey| { let _ = b; cw_digest([ka.cw_bytes()].iter().map(|v| v.as_slice())) };
        let new = |b: &VdpfKey| cw_digest([ka.cw_bytes(), b.cw_bytes()].iter().map(|v| v.as_slice()));
        assert_eq!(old(&kb), old(&kb2), "a k_a-only digest does not see the edit");
        assert_ne!(new(&kb), new(&kb2), "the two-key digest does");
        let seed = [7u8; 16];
        assert_ne!(OneHotBatch::derive(&seed, 0, &new(&kb), 256).chi, OneHotBatch::derive(&seed, 0, &new(&kb2), 256).chi);
    }

    #[test]
    fn direct_rss_vector_spline_m61_reconstructs_silu_zero_reshare() {
        for table in [VecSplineTable::quad256(-8.0, 16.0, silu), VecSplineTable::cubic64(-8.0, 16.0, silu)] {
            let sup = table.sup_error(silu);
            let cm = table.coeffs_m61();
            for (gi, &x) in [-7.25f64, -2.5, -0.1, 0.0, 0.75, 3.3, 6.9].iter().enumerate() {
                let xr = table.encode_ring(x);
                let r_full = ((gi as u32).wrapping_mul(0x1_3579) ^ 0x2_468a) & table.ring_mask();
                let hat = xr.wrapping_add(r_full) & table.ring_mask();
                let keys = vspline_rss_direct_deal_m61(
                    &table,
                    r_full,
                    [[gi as u8 + 1; 16], [gi as u8 + 2; 16], [gi as u8 + 3; 16]],
                    [gi as u8 + 9; 32],
                );
                let sh: [RssShare; 3] = std::array::from_fn(|p| {
                    vspline_rss_direct_eval_share_m61(&table, &cm, &keys[p], hat)
                });
                let rec = RssShare::reconstruct(&sh, FssRing::M61).expect("direct RSS spline must be consistent");
                let xq = table.x_min + (xr as f64) * table.tick();
                let got = table.decode_m61(rec);
                assert!((got - silu(xq)).abs() <= sup + 1e-12, "gate {gi} x={x} got={got}");
            }
        }
    }

    #[test]
    fn vspline_rss_direct_dkg_3pc_m61_distributed_reconstructs_silu_with_wrap() {
        let pair_seeds = [[0x51; 32], [0x62; 32], [0x73; 32]];
        // Test cubic64 (18-bit ring, k_bits=6, degree=3) and quad-small (k_bits=5, frac_bits=10, degree=2)
        // across inputs including wraparound `xr + r_full >= 2^ring_bits`!
        let tables = [
            VecSplineTable::from_fn(5, 10, 2, 36, -8.0, 16.0, silu),
            VecSplineTable::cubic64(-8.0, 16.0, silu),
        ];
        for table in tables {
            let sup = table.sup_error(silu);
            let cm = table.coeffs_m61();
            let ring_bits = table.ring_bits();
            let ring_mask = table.ring_mask();
            for (gi, &x) in [-6.8f64, -1.25, 0.0, 2.4, 6.5].iter().enumerate() {
                let xr = table.encode_ring(x);
                // Pick a large `r_full` near `ring_mask` so `xr + r_full >= 2^ring_bits` wraps past 0!
                let r_full = (ring_mask - (gi as u32 * 137 + 19)) & ring_mask;
                let r_bits = RssBitShare::share_u64_bits(r_full as u64, ring_bits, [0x90 + gi as u8; 32]);
                let (keys, r_mask_sh, stats) = vspline_rss_direct_dkg_3pc_m61(
                    &table,
                    r_bits,
                    [[gi as u8 + 11; 16], [gi as u8 + 22; 16], [gi as u8 + 33; 16]],
                    pair_seeds,
                );
                assert!(stats.rounds_per_party[0] > 0 && stats.bytes_sent_per_party[0] > 0);
                let r_rec = (RssShare::reconstruct(&r_mask_sh, FssRing::Z2_64).unwrap() as u32) & ring_mask;
                assert_eq!(r_rec, r_full);

                let hat = xr.wrapping_add(r_rec) & ring_mask;
                let sh: [RssShare; 3] = std::array::from_fn(|p| {
                    vspline_rss_direct_eval_share_m61(&table, &cm, &keys[p], hat)
                });
                let rec = RssShare::reconstruct(&sh, FssRing::M61).unwrap();
                let xq = table.x_min + (xr as f64) * table.tick();
                let got = table.decode_m61(rec);
                assert!((got - silu(xq)).abs() <= sup + 1e-12, "3pc dkg gate {gi} x={x} got={got}");
            }
        }
    }
}
