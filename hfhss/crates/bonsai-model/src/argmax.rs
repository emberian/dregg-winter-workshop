//! Greedy token selection and exact integer comparison inside 3PC (`Fp61` and `ZmExt2`).
//!
//! Self-contained port of the exact two-level integer comparison (`RnsCompare.lean`: `greater_exact` / `greater_sound`)
//! and knockout argmax tree, lifted cleanly with zero cross-binary `#[path]` includes.

use dark_3pc_core::mpc::ring::{AuthRing, Aw, Fp61, ZmExt2};
use dark_3pc_core::mpc::{fp_from_i128, Party, SplineSpec};
use dark_nonlin::vec_spline3pc::VecSplineTable;

/// Total width of an [`int_table`] (`2^12` one-tick buckets).
pub const INT_TABLE_WIDTH: i64 = 4096;
/// [`greater`]'s first truncation shift.
pub const CMP_S: u32 = 9;
/// [`greater`]'s truncation input bound: `|delta| < 2^CMP_VB`.
pub const CMP_VB: u32 = 20;
/// [`greater`]'s domain: `|delta| <= CMP_DELTA_MAX` keeps the first read off the ring's wrap.
pub const CMP_DELTA_MAX: i64 = (1 << CMP_VB) - (1 << 10);

/// Wire ring supporting un-truncated exact integer splines for [`greater`] and [`argmax_index`].
pub trait MoeRing: AuthRing {
    fn spline(p: &mut Party, spec: &SplineSpec, x: &Aw<Self>) -> Aw<Self>;
}

impl MoeRing for Fp61 {
    fn spline(p: &mut Party, spec: &SplineSpec, x: &Aw<Self>) -> Aw<Self> {
        p.spline_v(spec, &x.to_au()).into()
    }
}

impl MoeRing for ZmExt2 {
    fn spline(p: &mut Party, spec: &SplineSpec, x: &Aw<Self>) -> Aw<Self> {
        (&p.spline_v2_ext2(spec, &x.to_au2_ext())).into()
    }
}

fn fp_i(v: i64) -> u64 {
    fp_from_i128(v as i128)
}

/// One-tick table of an integer function on `[lo, lo + 4096)`, exact in both window cases.
pub fn int_table(lo: i64, f: impl Fn(i64) -> i64) -> VecSplineTable {
    let k = INT_TABLE_WIDTH as usize;
    let mut c0 = vec![0u64; k];
    let mut c1 = vec![0u64; k];
    for b in 0..k {
        let y = lo + b as i64;
        let prev = if b == 0 { f(lo + INT_TABLE_WIDTH - 1) } else { f(y - 1) };
        c0[b] = fp_i(f(y));
        c1[b] = fp_i(f(y) - prev);
    }
    VecSplineTable {
        k_bits: 12,
        frac_bits: 0,
        degree: 1,
        out_bits: 0,
        x_min: lo as f64,
        width: INT_TABLE_WIDTH as f64,
        c: vec![c0, c1],
    }
}

/// The tables [`greater`] reads: `[y >= 2]`, `[-2 <= y <= 1]` (on `y`) and `[v >= 0]` (on `delta_2`).
pub struct CmpTables {
    pub level: [VecSplineTable; 2],
    pub sign: [VecSplineTable; 1],
}

impl CmpTables {
    pub fn new() -> Self {
        let lo = -INT_TABLE_WIDTH / 2;
        Self {
            level: [int_table(lo, |y| (y >= 2) as i64), int_table(lo, |y| (-2..=1).contains(&y) as i64)],
            sign: [int_table(lo, |v| (v >= 0) as i64)],
        }
    }
}

impl Default for CmpTables {
    fn default() -> Self {
        Self::new()
    }
}

/// Exact `[a_i beats b_i]` for integer-valued authenticated `a`, `b` with `|2 (a - b)| + 1 <= CMP_DELTA_MAX`;
/// `a_wins_tie[i]` decides equal values. Output values are exact `0` or `1`.
pub fn greater<R: MoeRing>(p: &mut Party, tabs: &CmpTables, a: &Aw<R>, b: &Aw<R>, a_wins_tie: &[bool]) -> Aw<R> {
    let n = a.len();
    assert!(b.len() == n && a_wins_tie.len() == n);
    if n == 0 {
        return Aw::zeros(0);
    }
    let delta = a.sub(b).scale(R::from_i128(2));
    let tie: Vec<R::E> = a_wins_tie.iter().map(|&w| R::from_i128(if w { 1 } else { -1 })).collect();
    let delta = p.add_public_vec_r(&delta, &tie);
    let y = R::trunc_w(p, &delta, CMP_VB, CMP_S, None);
    let mut yy = y.clone();
    yy.extend(&y);
    let tab_of: Vec<u16> = (0..2 * n).map(|i| (i >= n) as u16).collect();
    let spec = SplineSpec { tables: &tabs.level, tab_of: Some(&tab_of), in_frac: 0, val_bits: CMP_VB - CMP_S + 1 };
    let gi = R::spline(p, &spec, &yy);
    let (ge, inner) = (gi.range(0..n), gi.range(n..2 * n));
    let d2 = p.mul_r(&inner, &delta);
    let sspec = SplineSpec { tables: &tabs.sign, tab_of: None, in_frac: 0, val_bits: 11 };
    let s = R::spline(p, &sspec, &d2);
    let tail = p.mul_r(&inner, &s);
    ge.add(&tail)
}

/// Index (as an authenticated integer, one element) of the largest of the integer-valued `logits`, the lowest index
/// among equal maxima. Every pairwise difference must be below `2^19 - 2^9`.
pub fn argmax_index<R: MoeRing>(p: &mut Party, tabs: &CmpTables, logits: &Aw<R>) -> Aw<R> {
    let n = logits.len();
    assert!(n >= 1);
    let mut vals = logits.clone();
    let idx: Vec<R::E> = (0..n).map(|i| R::from_i128(i as i128)).collect();
    let mut ids = p.add_public_vec_r(&Aw::<R>::zeros(n), &idx);
    while vals.len() > 1 {
        let m = vals.len();
        let half = m / 2;
        let ev: Vec<usize> = (0..half).map(|i| 2 * i).collect();
        let od: Vec<usize> = (0..half).map(|i| 2 * i + 1).collect();
        let (a, b) = (vals.gather(&ev), vals.gather(&od));
        let (ia, ib) = (ids.gather(&ev), ids.gather(&od));
        let bit = greater(p, tabs, &a, &b, &vec![true; half]);
        let mut x = a.sub(&b);
        x.extend(&ia.sub(&ib));
        let map: Vec<u32> = (0..2 * half).map(|i| (i % half) as u32).collect();
        let prod = p.mul_map_r(&x, &bit, &map);
        let mut nv = b.add(&prod.range(0..half));
        let mut ni = ib.add(&prod.range(half..2 * half));
        if m % 2 == 1 {
            nv.extend(&vals.range(m - 1..m));
            ni.extend(&ids.range(m - 1..m));
        }
        vals = nv;
        ids = ni;
    }
    ids
}

#[cfg(test)]
mod tests {
    use super::*;
    use dark_3pc_core::mpc::ring::Arith;
    use dark_3pc_core::net::Mesh;
    use dark_nonlin::rns_trunc::{crt_centered, p61_inv_mod_m61};
    use dark_nonlin::turboshake::turboshake128;
    use std::panic::{catch_unwind, AssertUnwindSafe};

    fn seed(tag: &str, i: usize, j: usize) -> [u8; 32] {
        let mut h = [0u8; 32];
        turboshake128(format!("argmax/{tag}/{}/{}", i.min(j), i.max(j)).as_bytes(), 0x1F, &mut h);
        h
    }

    fn run(tag: &str, logits: Vec<i128>, tamper: Option<(&'static str, usize)>, weak: bool) -> Option<i128> {
        let (meshes, _clients) = Mesh::local_three().expect("local_three");
        let tag = tag.to_string();
        let hs: Vec<_> = meshes
            .into_iter()
            .map(|mesh| {
                let (tag, logits) = (tag.clone(), logits.clone());
                std::thread::spawn(move || {
                    let id = mesh.id;
                    let pair: [[u8; 32]; 3] = std::array::from_fn(|j| if j == id { [0u8; 32] } else { seed(&tag, id, j) });
                    let mut p = Party::new(mesh, pair, seed(&tag, id, id + 10));
                    p.checks.mac = !weak;
                    if let Some((c, who)) = tamper {
                        if who == id || who == 3 {
                            p.tamper = Some(c.into());
                        }
                    }
                    catch_unwind(AssertUnwindSafe(|| {
                        let mine: Vec<(u64, u64)> = logits.iter().map(|&v| if p.id == 0 { ZmExt2::from_i128(v) } else { ZmExt2::zero() }).collect();
                        let x: Aw<ZmExt2> = p.auth3_r::<ZmExt2>(&mine);
                        let tabs = CmpTables::new();
                        let ix = argmax_index(&mut p, &tabs, &x);
                        let (z, mz) = p.open_any_r::<ZmExt2>(2, &ix, "argmax_open");
                        if p.id != 2 {
                            p.record_r::<ZmExt2>(2, &z, &mz);
                        }
                        p.flush();
                        z.first().map(|&(a, b)| crt_centered(a, b, p61_inv_mod_m61()))
                    }))
                    .ok()
                    .flatten()
                })
            })
            .collect();
        let per: Vec<Option<i128>> = hs.into_iter().map(|h| h.join().unwrap()).collect();
        match (per[0], per[1]) {
            (Some(a), Some(b)) if a == b => Some(a),
            _ => None,
        }
    }

    fn cleartext(l: &[i128]) -> i128 {
        let mut best = 0;
        for (i, &v) in l.iter().enumerate() {
            if v > l[best] {
                best = i;
            }
        }
        best as i128
    }

    #[test]
    fn argmax_index_is_the_cleartext_argmax() {
        let lim = (CMP_DELTA_MAX as i128 - 1) / 2;
        for (k, l) in [
            vec![5i128, -3, 9, 9, 2],
            vec![-7, -7, -7],
            vec![0, 1],
            (0..37).map(|i| ((i * 7919) % 101) as i128 - 50).collect::<Vec<_>>(),
            vec![-lim / 2, lim / 2, lim / 2 - 1, -lim / 2],
            vec![42],
        ]
        .into_iter()
        .enumerate()
        {
            assert_eq!(run(&format!("ok{k}"), l.clone(), None, false), Some(cleartext(&l)), "logits {l:?}");
        }
    }

    #[cfg(feature = "fault-injection")]
    #[test]
    fn rejects_a_wrong_selection_opening_that_the_weakened_checker_accepts() {
        let l: Vec<i128> = vec![3, 100, -5, 7];
        assert_eq!(run("dev-real", l.clone(), Some(("mul_out", 3)), false), None);
        let w = run("dev-weak", l.clone(), Some(("mul_out", 3)), true);
        assert!(w.is_some() && w != Some(cleartext(&l)), "weakened: {w:?}");
    }
}
