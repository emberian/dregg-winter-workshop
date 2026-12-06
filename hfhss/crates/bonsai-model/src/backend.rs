//! Pluggable linear-projection seam (`ProjectionBackend`) generalizing Mode B's single-layer `out_proj` hook to
//! **every** projection of the Bonsai 2.5 trunk, `blk.64` MTP head, and LM head:
//! - GDN: `GdnQkv`, `GdnZ`, `GdnOut`
//! - Full Attention: `AttnQ`, `AttnK`, `AttnV`, `AttnO`
//! - SwiGLU MLP: `MlpGate`, `MlpUp`, `MlpDown`
//! - MTP (`blk.64`): `MtpEh`
//! - Output: `LmHead`
//!
//! Implementations shipped here:
//! - [`LocalShareMatmul`]: existing 3-custodian local Walsh-Hadamard + packed ternary GEMM (0 communication bytes).
//! - [`OverrideProjection`]: wraps any backend and intercepts selected `(layer, kind)` projections (e.g., Mode B
//!   outsourcing `(0, ProjKind::GdnOut)` to a Matrix-LWE PoUW miner without ad-hoc hook plumbing).
//! - [`StreamReinsPIReBackend`]: ready-to-implement `dreggference` StreamReinsPIRe adapter crossing the `ZmExt2 <-> Z_q`
//!   boundary via checked [`Party::convert_to_mod_checked`] and [`Party::import_from_mod_checked`].
//! - [`DropletFleetBackend`]: ready-to-implement `dragons-breath` sprayed `M31` droplet-fleet adapter crossing the
//!   co-held `ZmExt2 <-> M31` boundary via [`Party::convert_to_coheld_mod_checked`] and
//!   [`Party::import_from_coheld_mod_checked`].
//! - [`ClearProjectionBackend`] / [`LocalClearMatmul`]: cleartext `f64`/`f32` projection seam for reference & client
//!   engines.

use crate::config::{ProjDescriptor, ProjKind};
use crate::hadamard::{signed_fwht_ring, GROUP};
use crate::layer_rns::{tv, ProjR};
use dark_3pc_core::mpc::ring::linear::{self, Codes};
use dark_3pc_core::mpc::ring::{Arith, AuthRing, Aw, Fm61, Fp61, ZmExt2};
use dark_3pc_core::mpc::Party;

/// Native Mersenne-31 prime (`2^31 - 1`) used by `dragons-breath` / `dsig-field` droplet fleets.
pub const M31: u64 = (1u64 << 31) - 1;
/// Native Mersenne-61 prime (`2^61 - 1`) used by `share-fountain` packed Shamir committees.
pub const M61: u64 = (1u64 << 61) - 1;

/// Pluggable 3PC linear-projection backend over wire ring `R`.
///
/// Receives **unrotated** authenticated input `x` (`t x desc.in_dim` at fixed-point scale `2^desc.in_frac`),
/// applies the projection's Hadamard rotation (`desc.hadamard_block`, `proj.signs`), evaluates `x W^T`, and returns
/// authenticated output (`t x desc.out_dim` at scale `2^desc.out_frac`, applying `desc.out_shift` if non-zero).
pub trait ProjectionBackend<R: AuthRing> {
    fn project(&mut self, p: &mut Party, desc: ProjDescriptor, proj: &ProjR, x: &Aw<R>, t: usize) -> Aw<R>;

    /// Evaluate two projections sharing the same unrotated input `x` (such as `[GdnQkv | GdnZ]` or
    /// `[MlpGate | MlpUp]`). Default delegates to two [`ProjectionBackend::project`] calls; [`LocalShareMatmul`]
    /// overrides this to reuse the Hadamard rotation when both projections share the same sign vector.
    fn project_pair(
        &mut self,
        p: &mut Party,
        desc_a: ProjDescriptor,
        proj_a: &ProjR,
        desc_b: ProjDescriptor,
        proj_b: &ProjR,
        x: &Aw<R>,
        t: usize,
    ) -> (Aw<R>, Aw<R>) {
        let a = self.project(p, desc_a, proj_a, x, t);
        let b = self.project(p, desc_b, proj_b, x, t);
        (a, b)
    }

    /// Evaluate three projections sharing the same unrotated input `x` (such as `[AttnQ | AttnK | AttnV]`).
    fn project_triple(
        &mut self,
        p: &mut Party,
        desc_a: ProjDescriptor,
        proj_a: &ProjR,
        desc_b: ProjDescriptor,
        proj_b: &ProjR,
        desc_c: ProjDescriptor,
        proj_c: &ProjR,
        x: &Aw<R>,
        t: usize,
    ) -> (Aw<R>, Aw<R>, Aw<R>) {
        let a = self.project(p, desc_a, proj_a, x, t);
        let b = self.project(p, desc_b, proj_b, x, t);
        let c = self.project(p, desc_c, proj_c, x, t);
        (a, b, c)
    }
}

/// Default 3-custodian local projection backend: local Walsh-Hadamard + local packed/unpacked ternary GEMM (0 peer
/// bytes), followed by verified truncation when `desc.out_shift > 0`.
#[derive(Clone, Copy, Debug, Default)]
pub struct LocalShareMatmul;

impl LocalShareMatmul {
    #[inline]
    fn finish<R: AuthRing>(p: &mut Party, desc: ProjDescriptor, raw: Aw<R>) -> Aw<R> {
        if desc.out_shift > 0 {
            tv(p, &raw, desc.out_vb, desc.out_shift)
        } else {
            raw
        }
    }
}

impl<R: AuthRing> ProjectionBackend<R> for LocalShareMatmul {
    fn project(&mut self, p: &mut Party, desc: ProjDescriptor, proj: &ProjR, x: &Aw<R>, t: usize) -> Aw<R> {
        debug_assert_eq!(proj.n, desc.out_dim);
        debug_assert_eq!(proj.k, desc.in_dim);
        let xr = signed_fwht_ring(x, t, &proj.signs, desc.hadamard_block);
        let y = R::ternary_gemm_w(&proj.codes, &proj.q, proj.n, proj.k, &xr, t);
        Self::finish(p, desc, y)
    }

    fn project_pair(
        &mut self,
        p: &mut Party,
        desc_a: ProjDescriptor,
        proj_a: &ProjR,
        desc_b: ProjDescriptor,
        proj_b: &ProjR,
        x: &Aw<R>,
        t: usize,
    ) -> (Aw<R>, Aw<R>) {
        let xa = signed_fwht_ring(x, t, &proj_a.signs, desc_a.hadamard_block);
        let ya = R::ternary_gemm_w(&proj_a.codes, &proj_a.q, proj_a.n, proj_a.k, &xa, t);
        let xb = if proj_b.signs == proj_a.signs && desc_b.hadamard_block == desc_a.hadamard_block {
            xa
        } else {
            signed_fwht_ring(x, t, &proj_b.signs, desc_b.hadamard_block)
        };
        let yb = R::ternary_gemm_w(&proj_b.codes, &proj_b.q, proj_b.n, proj_b.k, &xb, t);
        (Self::finish(p, desc_a, ya), Self::finish(p, desc_b, yb))
    }

    fn project_triple(
        &mut self,
        p: &mut Party,
        desc_a: ProjDescriptor,
        proj_a: &ProjR,
        desc_b: ProjDescriptor,
        proj_b: &ProjR,
        desc_c: ProjDescriptor,
        proj_c: &ProjR,
        x: &Aw<R>,
        t: usize,
    ) -> (Aw<R>, Aw<R>, Aw<R>) {
        let xa = signed_fwht_ring(x, t, &proj_a.signs, desc_a.hadamard_block);
        let ya = R::ternary_gemm_w(&proj_a.codes, &proj_a.q, proj_a.n, proj_a.k, &xa, t);
        let xb = if proj_b.signs == proj_a.signs && desc_b.hadamard_block == desc_a.hadamard_block {
            xa.clone()
        } else {
            signed_fwht_ring(x, t, &proj_b.signs, desc_b.hadamard_block)
        };
        let yb = R::ternary_gemm_w(&proj_b.codes, &proj_b.q, proj_b.n, proj_b.k, &xb, t);
        let xc = if proj_c.signs == proj_a.signs && desc_c.hadamard_block == desc_a.hadamard_block {
            xa
        } else {
            signed_fwht_ring(x, t, &proj_c.signs, desc_c.hadamard_block)
        };
        let yc = R::ternary_gemm_w(&proj_c.codes, &proj_c.q, proj_c.n, proj_c.k, &xc, t);
        (Self::finish(p, desc_a, ya), Self::finish(p, desc_b, yb), Self::finish(p, desc_c, yc))
    }
}

/// Wrapper backend that intercepts one specific `(layer, kind)` projection (e.g., Mode B outsourcing
/// `(0, ProjKind::GdnOut)` to a Matrix-LWE PoUW miner) and delegates all other projections to `inner`.
///
/// The override closure receives `(party, desc, rotated_x, t)` — matching Mode B's rotated-activation seam!
pub struct OverrideProjection<B, F> {
    pub inner: B,
    pub target_layer: usize,
    pub target_kind: ProjKind,
    pub override_fn: F,
}

impl<B, F> OverrideProjection<B, F> {
    pub fn new(inner: B, target_layer: usize, target_kind: ProjKind, override_fn: F) -> Self {
        Self { inner, target_layer, target_kind, override_fn }
    }
}

impl<R, B, F> ProjectionBackend<R> for OverrideProjection<B, F>
where
    R: AuthRing,
    B: ProjectionBackend<R>,
    F: FnMut(&mut Party, ProjDescriptor, &Aw<R>, usize) -> Aw<R>,
{
    fn project(&mut self, p: &mut Party, desc: ProjDescriptor, proj: &ProjR, x: &Aw<R>, t: usize) -> Aw<R> {
        if desc.layer == self.target_layer && desc.kind == self.target_kind {
            let xr = signed_fwht_ring(x, t, &proj.signs, desc.hadamard_block);
            (self.override_fn)(p, desc, &xr, t)
        } else {
            self.inner.project(p, desc, proj, x, t)
        }
    }
}

// ------------------------------------------------------------------------------------------------------
// Exact mod-q ternary matvec helper (shared by StreamReinsPIRe & DropletFleet reference/executor paths)
// ------------------------------------------------------------------------------------------------------

/// Exact ternary matrix-vector product modulo `q` on a single share `x_q` (`t x K`, entries in `[0, q)`):
/// `y[r, row] = sum_{g=0}^{K/GROUP - 1} round_scale(q_g) * sum_{j in group g} code[row, j] * x_q[r, j] (mod q)`.
///
/// `scale_shift` right-shifts each `proj.q` group scale (rounding to nearest) before reduction mod `q` so the
/// accumulated signed product fits strictly inside `(-q/2, q/2)` for smaller moduli such as `M31`.
pub fn ternary_matvec_mod_q(proj: &ProjR, x_q: &[u64], t: usize, q: u64, scale_shift: u32) -> Vec<u64> {
    const M61_MOD: u64 = (1u64 << 61) - 1;
    let (n, k) = (proj.n, proj.k);
    assert_eq!(x_q.len(), t * k);
    assert_eq!(k % GROUP, 0);
    let ng = k / GROUP;
    let qi = q as i128;
    let qu = q as u128;
    let half = if scale_shift > 0 { 1i128 << (scale_shift - 1) } else { 0 };
    let is_m61 = q == M61_MOD;
    let can_lazy_u128 = q < (1u64 << 61);
    let mut out = vec![0u64; t * n];
    let mut row_codes = vec![0i8; k];
    let mut qs_mod = vec![0u64; ng];
    for row in 0..n {
        match &proj.codes {
            Codes::I8(c) => row_codes.copy_from_slice(&c[row * k..(row + 1) * k]),
            Codes::Packed(words) => {
                let wpr = k / 16;
                let rw = &words[row * wpr..(row + 1) * wpr];
                for (wi, &w) in rw.iter().enumerate() {
                    let base = wi * 16;
                    for s in 0..16 {
                        row_codes[base + s] = (((w >> (2 * s)) & 3) as i8).wrapping_sub(1);
                    }
                }
            }
        }
        // Hoist group-scale reduction out of the token loop.
        for g in 0..ng {
            let qraw = proj.q[row * ng + g];
            let qs = if scale_shift == 0 {
                qraw
            } else if qraw >= 0 {
                (qraw + half) >> scale_shift
            } else {
                -((-qraw + half) >> scale_shift)
            };
            qs_mod[g] = qs.rem_euclid(qi) as u64;
        }
        for r in 0..t {
            let xr = &x_q[r * k..(r + 1) * k];
            if is_m61 {
                let mut acc = 0u128;
                let mut res = 0u64;
                for g in 0..ng {
                    let base = g * GROUP;
                    let mut gsum = 0i128;
                    for j in 0..GROUP {
                        gsum = gsum.wrapping_add((row_codes[base + j] as i128).wrapping_mul(xr[base + j] as i128));
                    }
                    // Branchless reduction mod M61 for |gsum| <= 128 * M61 < 2^68.
                    let u = gsum.wrapping_add(128 * (M61_MOD as i128)) as u128;
                    let lo = (u as u64) & M61_MOD;
                    let hi = (u >> 61) as u64;
                    let s = lo.wrapping_add(hi);
                    let gm = if s >= M61_MOD { s.wrapping_sub(M61_MOD) } else { s };
                    acc = acc.wrapping_add((qs_mod[g] as u128).wrapping_mul(gm as u128));
                    if g % 32 == 31 || g + 1 == ng {
                        // Fold u128 (< 2^127) mod M61
                        let a0 = (acc as u64) & M61_MOD;
                        let mid = ((acc >> 61) as u64) & M61_MOD;
                        let top = (acc >> 122) as u64;
                        let mut f = a0.wrapping_add(mid).wrapping_add(top);
                        f = (f & M61_MOD).wrapping_add(f >> 61);
                        if f >= M61_MOD {
                            f = f.wrapping_sub(M61_MOD);
                        }
                        let sum = res.wrapping_add(f);
                        res = if sum >= M61_MOD { sum.wrapping_sub(M61_MOD) } else { sum };
                        acc = 0;
                    }
                }
                out[r * n + row] = res;
            } else if can_lazy_u128 {
                let mut acc = 0u128;
                let mut res = 0u128;
                for g in 0..ng {
                    let base = g * GROUP;
                    let mut gsum = 0i128;
                    for j in 0..GROUP {
                        gsum = gsum.wrapping_add((row_codes[base + j] as i128).wrapping_mul(xr[base + j] as i128));
                    }
                    let gm = gsum.rem_euclid(qi) as u128;
                    acc = acc.wrapping_add((qs_mod[g] as u128).wrapping_mul(gm));
                    if g % 32 == 31 || g + 1 == ng {
                        res = (res + (acc % qu)) % qu;
                        acc = 0;
                    }
                }
                out[r * n + row] = res as u64;
            } else {
                let mut acc: i128 = 0;
                for g in 0..ng {
                    let base = g * GROUP;
                    let mut gsum = 0i128;
                    for j in 0..GROUP {
                        gsum = gsum.wrapping_add((row_codes[base + j] as i128).wrapping_mul(xr[base + j] as i128));
                    }
                    acc = (acc + (qs_mod[g] as i128) * gsum.rem_euclid(qi)).rem_euclid(qi);
                }
                out[r * n + row] = acc.rem_euclid(qi) as u64;
            }
        }
    }
    out
}

// ------------------------------------------------------------------------------------------------------
// dreggference StreamReinsPIRe backend seam (checked ZmExt2 <-> mod q)
// ------------------------------------------------------------------------------------------------------

/// Executor trait for `dreggference` StreamReinsPIRe linear projections over shares modulo `q`.
pub trait StreamReinsPIReExecutor {
    /// Working ring/field modulus `q` (`2 <= q < 2^56`, e.g., `M31` or a larger NTT prime).
    fn modulus(&self) -> u64;

    /// Right-shift applied to the rotated activation (`2^(in_frac + frot)`) before exporting mod `q`,
    /// and right-shift applied to the ternary group scales (`2^FQ`) inside the executor.
    /// Returns `(act_shift, scale_shift, export_vb)`.
    fn quant_params(&self, desc: ProjDescriptor) -> (u32, u32, u32);

    /// Execute the linear projection on this party's mod-`q` activation share `x_q` (`t x desc.in_dim`),
    /// returning this party's mod-`q` output share (`t x desc.out_dim`).
    fn matvec_mod_q(&mut self, desc: ProjDescriptor, proj: &ProjR, x_q: &[u64], t: usize) -> Vec<u64>;

    /// Optional public per-column fixed-point multipliers `(col_scales_fp, extra_frac_bits)` applied
    /// locally to the imported `ZmExt2` output share (preserving MAC2 with 0 communication rounds).
    ///
    /// Used by per-column `ColMaxNorm7` executors so weight columns of arbitrary dynamic range
    /// (`0.001..4.0`) keep full 7-bit intra-column precision inside the ring (`m_{g,j} in [-127, 127]`,
    /// `scale_shift = 0`) and apply `col_scale[j]` at `2^(FQ + extra_frac_bits)` cleanly on the
    /// imported `ZmExt2` share before truncating to `desc.out_frac`.
    fn post_col_scales(&self, _desc: ProjDescriptor, _proj: &ProjR) -> Option<(Vec<i128>, u32)> {
        None
    }
}

/// Checked `dreggference` StreamReinsPIRe [`ProjectionBackend`] over `ZmExt2`:
/// 1. Local Walsh-Hadamard rotation (`desc.hadamard_block`),
/// 2. Checked export to mod-`q` shares via [`Party::convert_to_mod_checked`],
/// 3. External StreamReinsPIRe evaluation via [`StreamReinsPIReExecutor::matvec_mod_q`],
/// 4. Checked import back into `ZmExt2` via [`Party::import_from_mod_checked`],
/// 5. Optional MAC2-preserving per-column public rescale (`post_col_scales`) + verified truncation to `desc.out_frac`.
pub struct StreamReinsPIReBackend<E> {
    pub executor: E,
}

impl<E> StreamReinsPIReBackend<E> {
    pub fn new(executor: E) -> Self {
        Self { executor }
    }
}

impl<E: StreamReinsPIReExecutor> ProjectionBackend<ZmExt2> for StreamReinsPIReBackend<E> {
    fn project(&mut self, p: &mut Party, desc: ProjDescriptor, proj: &ProjR, x: &Aw<ZmExt2>, t: usize) -> Aw<ZmExt2> {
        let q = self.executor.modulus();
        let frot = desc.hadamard_block.trailing_zeros() / 2;
        let (act_shift, scale_shift, export_vb) = self.executor.quant_params(desc);
        let xr = signed_fwht_ring(x, t, &proj.signs, desc.hadamard_block);
        let x_in = if act_shift > 0 {
            tv(p, &xr, (desc.in_frac + frot + 8).min(58), act_shift)
        } else {
            xr
        };
        let x_q = p.convert_to_mod_checked(&x_in, q, export_vb.min(58));
        let y_q = self.executor.matvec_mod_q(desc, proj, &x_q, t);
        assert_eq!(y_q.len(), t * desc.out_dim, "StreamReinsPIReExecutor output length mismatch");
        let y_zm = p.import_from_mod_checked(&y_q, q, true);
        let (y_scaled, extra_frac) = match self.executor.post_col_scales(desc, proj) {
            Some((col_scales_fp, f_col)) => {
                assert_eq!(
                    col_scales_fp.len(),
                    desc.out_dim,
                    "StreamReinsPIReExecutor post_col_scales length mismatch"
                );
                let scaled = y_zm.lin(
                    |v| linear::scale_cols::<Fp61>(v, &col_scales_fp),
                    |v| linear::scale_cols::<Fm61>(v, &col_scales_fp),
                );
                (scaled, f_col)
            }
            None => (y_zm, 0),
        };
        let exec_out_frac = desc.in_frac + frot + crate::layer::FQ + extra_frac - act_shift - scale_shift;
        if exec_out_frac > desc.out_frac {
            let vb = (desc.out_vb + extra_frac + u32::from(extra_frac > 0))
                .saturating_sub(act_shift + scale_shift)
                .min(58);
            tv(p, &y_scaled, vb, exec_out_frac - desc.out_frac)
        } else if exec_out_frac < desc.out_frac {
            let up = ZmExt2::from_i128(1i128 << (desc.out_frac - exec_out_frac));
            y_scaled.scale(up)
        } else {
            y_scaled
        }
    }
}

// ------------------------------------------------------------------------------------------------------
// dragons-breath DropletFleet backend seam (co-held checked ZmExt2 <-> M31)
// ------------------------------------------------------------------------------------------------------

/// Executor trait for `dragons-breath` sprayed `M31` droplet-fleet linear projections over co-held shares.
pub trait DropletFleetExecutor {
    /// Working field modulus (defaults to [`M31`] = `2^31 - 1`).
    fn modulus(&self) -> u64 {
        M31
    }

    /// Quantization shifts `(act_shift, scale_shift, export_vb)` ensuring the signed output stays in `(-q/2, q/2)`.
    fn quant_params(&self, desc: ProjDescriptor) -> (u32, u32, u32);

    /// Evaluate the projection across the droplet fleet on co-held shares `(x_mine, x_held)` modulo `q`,
    /// returning co-held `(y_mine, y_held)` modulo `q`.
    fn spray_and_eval(&mut self, desc: ProjDescriptor, proj: &ProjR, x_mine: &[u64], x_held: &[u64], t: usize) -> (Vec<u64>, Vec<u64>);
}

/// Checked `dragons-breath` DropletFleet [`ProjectionBackend`] over `ZmExt2`:
/// Uses [`Party::convert_to_coheld_mod_checked`] and [`Party::import_from_coheld_mod_checked`] so any single-party
/// `+1` deviation across the `M31` droplet boundary aborts via MAC verification!
pub struct DropletFleetBackend<E> {
    pub executor: E,
}

impl<E> DropletFleetBackend<E> {
    pub fn new(executor: E) -> Self {
        Self { executor }
    }
}

impl<E: DropletFleetExecutor> ProjectionBackend<ZmExt2> for DropletFleetBackend<E> {
    fn project(&mut self, p: &mut Party, desc: ProjDescriptor, proj: &ProjR, x: &Aw<ZmExt2>, t: usize) -> Aw<ZmExt2> {
        let q = self.executor.modulus();
        let frot = desc.hadamard_block.trailing_zeros() / 2;
        let (act_shift, scale_shift, export_vb) = self.executor.quant_params(desc);
        let xr = signed_fwht_ring(x, t, &proj.signs, desc.hadamard_block);
        let x_in = if act_shift > 0 {
            tv(p, &xr, (desc.in_frac + frot + 8).min(58), act_shift)
        } else {
            xr
        };
        let (x_mine, x_held) = p.convert_to_coheld_mod_checked(&x_in, q, export_vb.min(58));
        let (y_mine, y_held) = self.executor.spray_and_eval(desc, proj, &x_mine, &x_held, t);
        assert_eq!(y_mine.len(), t * desc.out_dim, "DropletFleetExecutor y_mine length mismatch");
        assert_eq!(y_held.len(), t * desc.out_dim, "DropletFleetExecutor y_held length mismatch");
        let y_zm = p.import_from_coheld_mod_checked(&y_mine, &y_held, q, true);
        let exec_out_frac = desc.in_frac + frot + crate::layer::FQ - act_shift - scale_shift;
        if exec_out_frac > desc.out_frac {
            tv(p, &y_zm, desc.out_vb.saturating_sub(act_shift + scale_shift).min(58), exec_out_frac - desc.out_frac)
        } else if exec_out_frac < desc.out_frac {
            let up = ZmExt2::from_i128(1i128 << (desc.out_frac - exec_out_frac));
            y_zm.scale(up)
        } else {
            y_zm
        }
    }
}

// ------------------------------------------------------------------------------------------------------
// Share-Fountain Packed Shamir backend seam (Regime A Cross-Token & Regime B Fused Packed StreamReinsPIRe)
// ------------------------------------------------------------------------------------------------------

/// Operating regime for a [`ShareFountainBackend`] linear projection.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ShareFountainRegime {
    /// Regime A (Distributed GPU Fleet, no FHE): Cross-`(User x MTP-Token)` uniform-share packing
    /// (`l = min(128, U * T)`), zero GEMM repacking rounds and zero extra bytes.
    RegimeACrossToken,
    /// Regime B (Single Cloud GPU + FHE): Fused Algebraic Packed Query + GPU-prepacked `B*_b(alpha_i)` +
    /// Packed BFV decryption over 58-bit Proth `Q_STREAM` (`93.3x` online reduction at `Batch = 8`).
    RegimeBPackedStream,
}

/// Executor trait for `share-fountain` packed Shamir linear projections wired into [`ProjectionBackend`].
pub trait ShareFountainExecutor {
    /// Active packing / transport regime (`RegimeACrossToken` or `RegimeBPackedStream`).
    fn regime(&self) -> ShareFountainRegime;

    /// Working modulus `q` for checked `ZmExt2 <-> Z_q` bridge (`2 <= q < 2^56`, used by `RegimeACrossToken`).
    fn modulus(&self) -> u64;

    /// Quantization shifts `(act_shift, scale_shift, export_vb)` ensuring outputs stay wrap-free.
    fn quant_params(&self, desc: ProjDescriptor) -> (u32, u32, u32);

    /// Execute the secret-shared linear projection directly on 3PC authenticated `Aw<ZmExt2>` shares `x`
    /// (`t x desc.in_dim`, unrotated at `desc.in_frac`), returning authenticated `Aw<ZmExt2>` shares of
    /// `H_block(signs * x) * W^T` at scale `desc.in_frac + frot + FQ - act_shift - scale_shift` with
    /// ZERO cleartext openings of `x` or `y`.
    fn project_shares(
        &mut self,
        p: &mut Party,
        desc: ProjDescriptor,
        proj: &ProjR,
        x: &Aw<ZmExt2>,
        t: usize,
    ) -> Aw<ZmExt2>;
}

/// Checked `share-fountain` [`ProjectionBackend`] adapter over `ZmExt2`:
/// bridges Bonsai trunk/MTP/LM-head projections into either Regime A (Cross-`(User x MTP-Token)` uniform-share
/// matvec with zero GEMM repacking) or Regime B (Fused Algebraic Packed `StreamReinsPIRe` over 58-bit `Q_STREAM`
/// with masked `ZmExt2 <-> M61` share conversions and zero cleartext openings).
pub struct ShareFountainBackend<E> {
    pub executor: E,
}

impl<E> ShareFountainBackend<E> {
    pub fn new(executor: E) -> Self {
        Self { executor }
    }
}

impl<E: ShareFountainExecutor> ProjectionBackend<ZmExt2> for ShareFountainBackend<E> {
    fn project(&mut self, p: &mut Party, desc: ProjDescriptor, proj: &ProjR, x: &Aw<ZmExt2>, t: usize) -> Aw<ZmExt2> {
        let frot = desc.hadamard_block.trailing_zeros() / 2;
        let (act_shift, scale_shift, _export_vb) = self.executor.quant_params(desc);
        let y_zm = self.executor.project_shares(p, desc, proj, x, t);
        assert_eq!(y_zm.len(), t * desc.out_dim, "ShareFountainExecutor output length mismatch");
        let exec_out_frac = desc.in_frac + frot + crate::layer::FQ - act_shift - scale_shift;
        if exec_out_frac > desc.out_frac {
            tv(p, &y_zm, desc.out_vb.saturating_sub(act_shift + scale_shift).min(58), exec_out_frac - desc.out_frac)
        } else if exec_out_frac < desc.out_frac {
            let up = ZmExt2::from_i128(1i128 << (desc.out_frac - exec_out_frac));
            y_zm.scale(up)
        } else {
            y_zm
        }
    }
}

// ------------------------------------------------------------------------------------------------------
// Cleartext projection seam (for client-side / reference Bonsai execution)
// ------------------------------------------------------------------------------------------------------

/// Cleartext projection backend trait (`f32` activations -> `f32` outputs) for reference & client engines.
pub trait ClearProjectionBackend {
    fn project_clear(&mut self, desc: ProjDescriptor, proj: &dyn crate::model::DynProj, x: &[f32], t: usize) -> Vec<f32>;
}

/// Default cleartext local matmul backend (calls the weight's own Hadamard + ternary matvec).
#[derive(Clone, Copy, Debug, Default)]
pub struct LocalClearMatmul;

impl ClearProjectionBackend for LocalClearMatmul {
    fn project_clear(&mut self, _desc: ProjDescriptor, proj: &dyn crate::model::DynProj, x: &[f32], t: usize) -> Vec<f32> {
        proj.apply_rows_dyn(x, t)
    }
}
