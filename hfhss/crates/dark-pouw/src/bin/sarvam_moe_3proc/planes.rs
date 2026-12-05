//! The MoE layer's wire ring ([`MoeRing`]): `Fp61` (one plane, the bit-dealt gates of `vgates.rs`, `--trunc-bits`)
//! or `Zm = F_p61 x F_m61` (two planes, the pair-seeded truncation `trunc_rns` and the two-plane spline, the default).
//! Everything above this module is written once over `R: MoeRing`; this module holds what differs between the rings
//! (the spline, the centered lift of an opened element) and the plane-generic linear algebra with public weights.
//!
//! Every helper at `R = Fp61` computes exactly the field elements the `Fp61` code computed (the plane functions are
//! the old ones with the reduction taken from the plane, and a linear map at `Fp61` uses only its first plane).

use super::mpc::ring::{Arith, Aw, Fp61, Plane, Ring, Zm};
use dark_nonlin::rns_trunc::{crt_centered, p61_inv_mod_m61};
use super::mpc::{fp_signed, Party, SplineSpec};
use super::moe::ExpertAccess;
use super::ops::Rsqrt;

/// What the MoE layer needs of its wire ring beyond [`Ring`].
pub trait MoeRing: Ring {
    /// `"fp61"` or `"zm"`, recorded in the run's JSON.
    const PATH: &'static str;
    /// Number of planes (`1` at `Fp61`, `2` at `Zm`).
    const PLANES: usize;
    /// Bound on one truncation's error in output ulps: `1.5` for `trunc_v` (`round(x / 2^s) + e`, `e in {-1, 0, 1}`),
    /// `2` for `trunc_rns` (`trunc_error_bound`).
    const TRUNC_ULPS: f64;
    /// Verified spline of `x` (`spec.in_frac` fraction bits) to the table's `Q_out` output.
    fn spline(p: &mut Party, spec: &SplineSpec, x: &Aw<Self>) -> Aw<Self>;
    /// Verified spline, then the ring's truncation of its output to `2^out_frac` (`|f| < 2^out_int_bits`).
    fn spline_to(p: &mut Party, spec: &SplineSpec, x: &Aw<Self>, out_frac: u32, out_int_bits: u32) -> Aw<Self>;
    /// The integer an opened element names (the centered lift).
    fn signed(e: Self::E) -> i128;
    /// Window check of a spline input `x` (`|x| < 2^vb` honest): at `Zm` a `range_check_rns_split` that accepts every
    /// `|x| < 2^(vb - 1)` and aborts on anything outside `(-7 2^(vb - 3), 7 2^(vb - 3))`, so an accepted input is inside
    /// the table's window `[-2^vb, 2^vb)` (the two-plane spline has no range check of its own and reads an
    /// out-of-window input modulo its ring). At `Fp61` nothing: `spline_v`'s input truncation range-checks it.
    fn window_check(p: &mut Party, x: &Aw<Self>, vb: u32);
    /// A strategy that exists only at `Fp61` (`pir`, `oram`); any other ring refuses it.
    fn fp61_only_strategy(name: &str) -> Result<Box<dyn ExpertAccess<Self>>, String>;
}

impl MoeRing for Fp61 {
    const PATH: &'static str = "fp61";
    const PLANES: usize = 1;
    const TRUNC_ULPS: f64 = 1.5;
    fn spline(p: &mut Party, spec: &SplineSpec, x: &Aw<Self>) -> Aw<Self> {
        p.spline_v(spec, &x.to_au()).into()
    }
    fn spline_to(p: &mut Party, spec: &SplineSpec, x: &Aw<Self>, out_frac: u32, out_int_bits: u32) -> Aw<Self> {
        p.spline_to_v(spec, &x.to_au(), out_frac, out_int_bits).into()
    }
    fn signed(e: u64) -> i128 {
        fp_signed(e)
    }
    fn window_check(_p: &mut Party, _x: &Aw<Self>, _vb: u32) {}
    fn fp61_only_strategy(name: &str) -> Result<Box<dyn ExpertAccess<Self>>, String> {
        super::fp61_strategy(name)
    }
}

impl MoeRing for Zm {
    const PATH: &'static str = "zm";
    const PLANES: usize = 2;
    const TRUNC_ULPS: f64 = 2.0;
    fn spline(p: &mut Party, spec: &SplineSpec, x: &Aw<Self>) -> Aw<Self> {
        (&p.spline_v2(spec, &x.to_au2())).into()
    }
    fn spline_to(p: &mut Party, spec: &SplineSpec, x: &Aw<Self>, out_frac: u32, out_int_bits: u32) -> Aw<Self> {
        (&p.spline_to_v2(spec, &x.to_au2(), out_frac, out_int_bits)).into()
    }
    fn signed(e: (u64, u64)) -> i128 {
        crt_centered(e.0, e.1, p61_inv_mod_m61())
    }
    fn window_check(p: &mut Party, x: &Aw<Self>, vb: u32) {
        // w = x + 2^(vb - 1) in [0, 2^vb) for honest x; accepted w in (-3 2^(vb - 3), 2^vb + 3 2^(vb - 3)) (j = 3)
        let w = p.add_const_r(x, ri::<Zm>(1i128 << (vb - 1)));
        p.range_check_rns_split(&w, vb, 3);
    }
    fn fp61_only_strategy(name: &str) -> Result<Box<dyn ExpertAccess<Self>>, String> {
        Err(format!("strategy {name} has no two-plane construction (its DPF-PIR or ORAM shuffle is over Fp61 only); run it with --trunc-bits"))
    }
}

/// Verified truncation by `s` of `|x| < 2^vb` in the ring (`trunc_v` at `Fp61`, `trunc_rns` at `Zm`); identity for
/// `s = 0` or an empty input.
pub fn tv<R: MoeRing>(p: &mut Party, x: &Aw<R>, vb: u32, s: u32) -> Aw<R> {
    if s == 0 || x.len() == 0 {
        x.clone()
    } else {
        R::trunc(p, x, vb, s, None)
    }
}

/// The integer `c` in the ring.
pub fn ri<R: Arith>(c: i128) -> R::E {
    R::from_i128(c)
}

/// `rsqrt`: on two-plane `Zm` (`R::BYTES == 16`), uses the 2-step exponent-seeded `rsqrt_exp_zm` (`~16-22` online
/// rounds); on `Fp61` (`--trunc-bits`), runs [`Rsqrt::eval`] Newton steps from public seed `1`.
pub fn rsqrt_eval<R: MoeRing>(rs: &Rsqrt, p: &mut Party, v: &Aw<R>) -> Aw<R> {
    if R::BYTES == 16 {
        let mut ws = Vec::with_capacity(2 * v.len());
        let mut ms = Vec::with_capacity(2 * v.len());
        R::words(&v.v, &mut ws);
        R::words(&v.m, &mut ms);
        let vz = Aw::<Zm> {
            v: ws.chunks_exact(2).map(|w| (w[0], w[1])).collect(),
            m: ms.chunks_exact(2).map(|w| (w[0], w[1])).collect(),
        };
        let yz = rs.eval_legacy_zm(p, &vz);
        let mut ev = Vec::with_capacity(16 * yz.len());
        let mut em = Vec::with_capacity(16 * yz.len());
        ev.extend_from_slice(&Zm::enc(&yz.v));
        em.extend_from_slice(&Zm::enc(&yz.m));
        return Aw { v: super::net::wire_value(R::dec(&ev)), m: super::net::wire_value(R::dec(&em)) };
    }
    let fy = rs.fy;
    const FS: u32 = 20;
    const FVN: u32 = 36;
    let tr = |p: &mut Party, x: &Aw<R>, vb: u32, s: u32| if s == 0 { x.clone() } else { R::trunc(p, x, vb, s, None) };
    let vn = if rs.fv > FVN { tr(p, v, rs.fv + 1, rs.fv - FVN) } else { scale(v, ri::<R>(1i128 << (FVN - rs.fv))) };
    let mut y = p.add_const_r(&Aw::<R>::zeros(v.len()), ri::<R>(1i128 << fy));
    for _ in 0..rs.newton {
        let sq = p.square_r(&y);
        let sq = tr(p, &sq, 2 * fy + 2 * rs.y_int + 1, 2 * fy - FS);
        let pr = p.mul_r(&vn, &sq);
        let pr = tr(p, &pr, FVN + FS + 2, FVN);
        let t = p.add_const_r(&pr.neg(), ri::<R>(3i128 << FS));
        let yt = p.mul_r(&y, &t);
        y = tr(p, &yt, fy + FS + rs.y_int + 2, FS + 1);
    }
    y
}

/// Row sums of groups of `g`, in plane `F`.
pub fn group_sums_f<F: Plane>(v: &[u64], g: usize) -> Vec<u64> {
    v.chunks_exact(g).map(|c| c.iter().fold(0, |s, &a| F::add(s, a))).collect()
}

/// The plane reduction of an exact integer accumulator.
#[inline]
pub fn to_plane<F: Plane>(acc: i128) -> u64 {
    F::from_i128(acc)
}

/// Every element times the public `c`.
pub fn scale<R: Ring>(x: &Aw<R>, c: R::E) -> Aw<R> {
    Aw { v: x.v.iter().map(|&a| R::mul(a, c)).collect(), m: x.m.iter().map(|&a| R::mul(a, c)).collect() }
}
