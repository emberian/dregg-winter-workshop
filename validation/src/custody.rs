// q = 2^27 * p61 in its two CRT coordinates over odd-conductor subring C_{127}^{(7)} (deg_W = 18,
// n_Y = max(d, 256), gcd(2*n_Y, 127) = 1, N_sec >= 4,608). Zero cleartext `u` ever touches a worker.
use crate::*;
use std::fs::{self, File};
use std::io::{self, Read};
use std::os::unix::net::UnixStream;
use std::path::Path;

pub const C127_DEG: usize = 18;

pub const C127_OMEGA_D27: [u64; C127_DEG] = [
    126_316_608, 87_730_902, 71_695_334, 75_902_779, 14_707_263, 110_258_608,
    82_760_731, 129_165_223, 38_263_933, 82_554_089, 117_212_589, 99_009_996,
    102_411_051, 39_576_250, 121_788_260, 85_436_708, 68_351_206, 23_253_477,
];
pub const C127_OMEGA_P61: [u64; C127_DEG] = [
    481_733_779_344_616_470, 903_717_472_011_722_908, 1_759_140_970_985_718_766,
    403_932_469_915_682_070, 1_594_480_613_687_092_913, 872_994_261_770_212_932,
    707_249_492_338_211_582, 2_067_414_908_805_983_290, 2_213_691_417_066_987_663,
    31_469_366_044_722_733, 1_604_706_030_035_271_666, 1_890_765_772_733_421_749,
    1_199_772_856_093_687_105, 1_828_929_575_790_201_800, 156_289_158_610_186_157,
    807_650_598_584_254_674, 578_164_438_530_007_266, 1_488_354_313_989_925_976,
];
pub const C127_W0_D27: [u64; C127_DEG] = [
    37_395_938, 57_202_854, 56_289_349, 45_694_244, 123_337_779, 31_802_845,
    114_522_013, 111_486_047, 50_544_862, 107_859_129, 119_788_111, 35_367_775,
    32_164_148, 44_271_160, 122_781_225, 64_871_956, 118_405_024, 68_392_822,
];
pub const C127_W0_P61: [u64; C127_DEG] = [
    864_443_338_171_318_518, 2_185_121_137_605_343_217, 1_083_990_389_608_059_121,
    206_725_751_750_841_390, 1_228_592_476_872_444_284, 70_826_970_741_784_738,
    1_290_677_239_150_543_363, 67_505_118_143_990_871, 204_453_456_806_776_517,
    1_977_790_656_678_100_001, 2_064_539_942_984_036_642, 1_373_257_181_521_563_802,
    176_963_414_465_562_501, 1_698_812_892_938_685_387, 1_848_609_075_911_524_566,
    1_958_000_543_893_077_898, 1_532_959_414_265_797_213, 757_188_494_828_457_693,
];

pub const BIAS51: u64 = 1u64 << 51;
pub const MASK43: u64 = (1u64 << 43) - 1;

#[inline]
pub fn ny_for(d: usize) -> usize {
    d.max(256).next_power_of_two()
}

#[inline]
pub fn nsec_for(d: usize) -> usize {
    C127_DEG * ny_for(d)
}

#[derive(Clone, Copy, Default, Debug, PartialEq, Eq)]
pub struct Q(pub u64, pub u64);
impl Q {
    #[inline(always)]
    pub fn small(x: i64) -> Self {
        Self(x as u64 & LOW, x.rem_euclid(P as i64) as u64)
    }
    #[inline(always)]
    pub fn rand(r: &mut Entropy) -> Self {
        Self(r.word() & LOW, r.field())
    }
    #[inline(always)]
    pub fn plus(self, b: Self) -> Self {
        Self((self.0 + b.0) & LOW, add(self.1, b.1))
    }
    #[inline(always)]
    pub fn minus(self, b: Self) -> Self {
        Self(self.0.wrapping_sub(b.0) & LOW, sub(self.1, b.1))
    }
    #[inline(always)]
    pub fn times(self, b: Self) -> Self {
        Self(self.0.wrapping_mul(b.0) & LOW, mul(self.1, b.1))
    }
    #[inline(always)]
    pub fn words(self) -> [u64; 2] {
        [self.0, self.1]
    }
}

/// Lazy 64-MAC dot product over `Z_{2^27 * p61}`.
#[inline]
pub fn dot_q(a: &[Q], b: &[Q]) -> Q {
    assert_eq!(a.len(), b.len());
    let mut acc_d = 0u64;
    let mut total_p = 0u64;
    let mut idx = 0;
    let n = a.len();
    while idx + 64 <= n {
        let mut acc_p = 0u128;
        for k in 0..64 {
            let x = a[idx + k];
            let y = b[idx + k];
            acc_d = acc_d.wrapping_add(x.0.wrapping_mul(y.0));
            acc_p += (x.1 as u128) * (y.1 as u128);
        }
        total_p = add(total_p, reduce_p61_u128(acc_p));
        idx += 64;
    }
    if idx < n {
        let mut acc_p = 0u128;
        for (&x, &y) in a[idx..].iter().zip(&b[idx..]) {
            acc_d = acc_d.wrapping_add(x.0.wrapping_mul(y.0));
            acc_p += (x.1 as u128) * (y.1 as u128);
        }
        total_p = add(total_p, reduce_p61_u128(acc_p));
    }
    Q(acc_d & LOW, total_p)
}

/// Negacyclic convolution in `Z_q[Y]/(Y^{ny} + 1)` where `a` has length `ny` and `b` has length `<= ny`.
pub fn negacyclic_sparse(a: &[Q], b: &[Q]) -> Vec<Q> {
    let ny = a.len();
    assert!(b.len() <= ny);
    let mut out = vec![Q::default(); ny];
    for (j, &y) in b.iter().enumerate() {
        if y == Q::default() {
            continue;
        }
        for (i, &x) in a.iter().enumerate() {
            let k = i + j;
            let v = x.times(y);
            if k < ny {
                out[k] = out[k].plus(v);
            } else {
                out[k - ny] = out[k - ny].minus(v);
            }
        }
    }
    out
}

pub fn period_to_slots_q(per: &[Q; C127_DEG]) -> [Q; C127_DEG] {
    let mut slots = [Q::default(); C127_DEG];
    for (l, slot) in slots.iter_mut().enumerate() {
        let mut acc_d = 0u64;
        let mut acc_p = 0u128;
        for (w, &pw) in per.iter().enumerate() {
            let idx = (l + w) % C127_DEG;
            acc_d = acc_d.wrapping_add(C127_OMEGA_D27[idx].wrapping_mul(pw.0));
            acc_p += (C127_OMEGA_P61[idx] as u128) * (pw.1 as u128);
        }
        *slot = Q(acc_d & LOW, reduce_p61_u128(acc_p));
    }
    slots
}

/// Samples ternary secret `s in O_M[Y]/(Y^{ny}+1)`, returning `(s_slots, s_conj_slots)` (each `nsec` `Q`s).
pub fn sample_subring_secret(d: usize, rng: &mut Entropy) -> (Vec<Q>, Vec<Q>) {
    let ny = ny_for(d);
    let nsec = C127_DEG * ny;
    let mut s_slots = vec![Q::default(); nsec];
    for y in 0..ny {
        let per: [Q; C127_DEG] =
            std::array::from_fn(|_| Q::small((rng.word() % 3) as i64 - 1));
        let sl = period_to_slots_q(&per);
        for (l, &sl_l) in sl.iter().enumerate() {
            s_slots[l * ny + y] = sl_l;
        }
    }
    let mut s_conj = vec![Q::default(); nsec];
    for l in 0..C127_DEG {
        let base = l * ny;
        s_conj[base] = s_slots[base];
        for y in 1..ny {
            s_conj[base + y] = Q::default().minus(s_slots[base + ny - y]);
        }
    }
    (s_slots, s_conj)
}

/// Encrypts `query` (`len == d`) under `s_conj_slots` (`len == nsec`) in `O_M[Y]/(Y^{ny}+1)`
/// and projects via `L_0` weights to `(b_l0[0..d], a_weighted[0..nsec])`.
pub fn connector(s_conj_slots: &[Q], d: usize, query: &[i64], rng: &mut Entropy) -> (Vec<Q>, Vec<Q>) {
    let ny = ny_for(d);
    let nsec = C127_DEG * ny;
    assert_eq!(s_conj_slots.len(), nsec);
    assert_eq!(query.len(), d);

    let mut a_slots = vec![Q::default(); nsec];
    let mut e_slots = vec![Q::default(); nsec];
    for y in 0..ny {
        let a_per: [Q; C127_DEG] = std::array::from_fn(|_| Q::rand(rng));
        let e_per: [Q; C127_DEG] = std::array::from_fn(|_| {
            let noise = (rng.word() & 1) as i64 - (rng.word() & 1) as i64;
            Q::small(noise)
        });
        let asl = period_to_slots_q(&a_per);
        let esl = period_to_slots_q(&e_per);
        for l in 0..C127_DEG {
            a_slots[l * ny + y] = asl[l];
            e_slots[l * ny + y] = esl[l];
        }
    }

    let mut b_l0 = vec![Q::default(); d];
    let mut a_weighted = Vec::with_capacity(nsec);
    for l in 0..C127_DEG {
        let base = l * ny;
        let w0 = Q(C127_W0_D27[l], C127_W0_P61[l]);
        let sa = negacyclic_sparse(&s_conj_slots[base..base + ny], &a_slots[base..base + ny]);
        for (j, dst_b) in b_l0.iter_mut().enumerate() {
            let msg = Q::small(DELTA as i64 * query[j]);
            let b_lj = msg.plus(e_slots[base + j]).minus(sa[j]);
            *dst_b = dst_b.plus(w0.times(b_lj));
        }
        for y in 0..ny {
            a_weighted.push(w0.times(a_slots[base + y]));
        }
    }
    (b_l0, a_weighted)
}

/// Local single-custodian matrix contraction over `d` rows of stride `d + nsec`.
pub fn contract(matrix_rows: &[Q], d: usize, nsec: usize, b_l0: &[Q], a_weighted: &[Q]) -> Vec<Q> {
    let stride = d + nsec;
    assert_eq!(matrix_rows.len(), d * stride);
    matrix_rows
        .chunks_exact(stride)
        .map(|row| dot_q(&row[..d], b_l0).plus(dot_q(&row[d..], a_weighted)))
        .collect()
}

pub fn share_q_vec(vals: &[Q], rng: &mut Entropy) -> [Vec<Q>; 3] {
    let mut out = std::array::from_fn(|_| Vec::with_capacity(vals.len()));
    for &v in vals {
        let a = Q::rand(rng);
        let b = Q::rand(rng);
        let c = v.minus(a).minus(b);
        out[0].push(a);
        out[1].push(b);
        out[2].push(c);
    }
    out
}

pub fn correlations(rng: &mut Entropy, n: usize) -> [Vec<u64>; 3] {
    let mut out = std::array::from_fn(|_| Vec::with_capacity(3 * n));
    for _ in 0..n {
        let r = rng.word() & (HALF - 1);
        let b = rng.word() & 1;
        let pad = (r + (HALF * b)) & LOW;
        let a0 = rng.word() & LOW;
        let a1 = rng.word() & LOW;
        let low = [a0, a1, pad.wrapping_sub(a0 + a1) & LOW];
        let rs = rng.shares(r);
        let bs = rng.shares(b);
        for i in 0..3 {
            out[i].extend([low[i], rs[i], bs[i]]);
        }
    }
    out
}

/// Offline correlations for zero-oracle 3-party Riesel-61 top-slice share lift `[m]_{p61} -> [m]_q`
/// (`5` words per scalar: `[pad16, rl_43, bl_43, rk_27, drk_43]`).
pub fn lift_correlations(rng: &mut Entropy, n: usize) -> [Vec<u64>; 3] {
    let mut out = std::array::from_fn(|_| Vec::with_capacity(5 * n));
    for _ in 0..n {
        let r_l = rng.word() & 0x7fff;
        let b_l = rng.word() & 1;
        let r_k = rng.word() & LOW;

        let p = (r_l + (b_l << 15)) & 0xffff;
        let p0 = rng.word() & 0xffff;
        let p1 = rng.word() & 0xffff;
        let pad16 = [p0, p1, p.wrapping_sub(p0).wrapping_sub(p1) & 0xffff];

        let rl0 = rng.word() & MASK43;
        let rl1 = rng.word() & MASK43;
        let rl = [rl0, rl1, r_l.wrapping_sub(rl0).wrapping_sub(rl1) & MASK43];

        let bl0 = rng.word() & MASK43;
        let bl1 = rng.word() & MASK43;
        let bl = [bl0, bl1, b_l.wrapping_sub(bl0).wrapping_sub(bl1) & MASK43];

        let rk0 = rng.word() & LOW;
        let rk1 = rng.word() & LOW;
        let rk = [rk0, rk1, r_k.wrapping_sub(rk0).wrapping_sub(rk1) & LOW];

        let drk_v = (r_k << 16) & MASK43;
        let dk0 = rng.word() & MASK43;
        let dk1 = rng.word() & MASK43;
        let drk = [dk0, dk1, drk_v.wrapping_sub(dk0).wrapping_sub(dk1) & MASK43];

        for i in 0..3 {
            out[i].extend([pad16[i], rl[i], bl[i], rk[i], drk[i]]);
        }
    }
    out
}

/// Offline Beaver correlation for `public-k / shared-u` rank-1 dual-share update:
/// `[a_u (d), b_sk (nsec), c_usk = a_u ⊗ b_sk (d * nsec)]` in `Q`s.
pub fn beaver_pubk_correlations(d: usize, nsec: usize, rng: &mut Entropy) -> [Vec<u64>; 3] {
    let au: Vec<Q> = (0..d).map(|_| Q::rand(rng)).collect();
    let bsk: Vec<Q> = (0..nsec).map(|_| Q::rand(rng)).collect();
    let mut c_usk = Vec::with_capacity(d * nsec);
    for &u in &au {
        for &s in &bsk {
            c_usk.push(u.times(s));
        }
    }
    let au_s = share_q_vec(&au, rng);
    let bsk_s = share_q_vec(&bsk, rng);
    let c_s = share_q_vec(&c_usk, rng);
    std::array::from_fn(|i| {
        au_s[i]
            .iter()
            .chain(&bsk_s[i])
            .chain(&c_s[i])
            .flat_map(|q| q.words())
            .collect()
    })
}

/// Offline Beaver correlation for `dual-shared (k_sh, u_sh)` rank-1 update:
/// `[a_s (nsec), b_k (d), c_sk = a_s * b_k (nsec), a_u (d), c_uk = a_u ⊗ b_k (d*d), b_sk (nsec), c_usk = a_u ⊗ b_sk (d*nsec)]`.
pub fn beaver_shk_correlations(d: usize, rng: &mut Entropy) -> [Vec<u64>; 3] {
    let ny = ny_for(d);
    let nsec = C127_DEG * ny;
    let a_s: Vec<Q> = (0..nsec).map(|_| Q::rand(rng)).collect();
    let b_k: Vec<Q> = (0..d).map(|_| Q::rand(rng)).collect();
    let mut c_sk = Vec::with_capacity(nsec);
    for l in 0..C127_DEG {
        let prod = negacyclic_sparse(&a_s[l * ny..(l + 1) * ny], &b_k);
        c_sk.extend_from_slice(&prod);
    }
    let a_u: Vec<Q> = (0..d).map(|_| Q::rand(rng)).collect();
    let mut c_uk = Vec::with_capacity(d * d);
    for &u in &a_u {
        for &k in &b_k {
            c_uk.push(u.times(k));
        }
    }
    let b_sk: Vec<Q> = (0..nsec).map(|_| Q::rand(rng)).collect();
    let mut c_usk = Vec::with_capacity(d * nsec);
    for &u in &a_u {
        for &s in &b_sk {
            c_usk.push(u.times(s));
        }
    }

    let as_sh = share_q_vec(&a_s, rng);
    let bk_sh = share_q_vec(&b_k, rng);
    let csk_sh = share_q_vec(&c_sk, rng);
    let au_sh = share_q_vec(&a_u, rng);
    let cuk_sh = share_q_vec(&c_uk, rng);
    let bsk_sh = share_q_vec(&b_sk, rng);
    let cusk_sh = share_q_vec(&c_usk, rng);

    std::array::from_fn(|i| {
        as_sh[i]
            .iter()
            .chain(&bk_sh[i])
            .chain(&csk_sh[i])
            .chain(&au_sh[i])
            .chain(&cuk_sh[i])
            .chain(&bsk_sh[i])
            .chain(&cusk_sh[i])
            .flat_map(|q| q.words())
            .collect()
    })
}

/// Zero-sum degree-2 `Ext` polynomial masks across 3 custodians so 3-party `ADJOINT` sumcheck
/// reveals `P(0), P(1), P(2)` with zero leakage of any custodian's private `u_sh`.
pub fn zero_sum_poly_masks(rounds: usize, rng: &mut Entropy) -> [Vec<u64>; 3] {
    let mut out = std::array::from_fn(|_| Vec::with_capacity(15 * rounds));
    for _ in 0..rounds {
        for _ in 0..3 {
            let m0 = epoch::Ext::random(rng);
            let m1 = epoch::Ext::random(rng);
            let m2 = epoch::Ext::default().minus(m0).minus(m1);
            out[0].extend(m0.0);
            out[1].extend(m1.0);
            out[2].extend(m2.0);
        }
    }
    out
}

#[inline]
pub fn masked(x: &[Q], pads: &[u64]) -> Vec<u64> {
    x.iter()
        .zip(pads.as_chunks::<3>().0)
        .map(|(v, c)| (v.0 + c[0]) & LOW)
        .collect()
}

#[inline]
pub fn extract(id: usize, x: &[Q], pads: &[u64], opened: &[u64], inv: u64) -> Vec<u64> {
    let public = u64::from(id == 0);
    x.iter()
        .zip(pads.as_chunks::<3>().0)
        .zip(opened)
        .map(|((v, c), &z)| {
            let bit = if z & HALF == 0 {
                c[2]
            } else {
                sub(public, c[2])
            };
            let noise = sub(add(public * (z & (HALF - 1)), mul(HALF, bit)), c[1]);
            mul(sub(v.1, noise), inv)
        })
        .collect()
}

#[inline]
pub fn lift_round1_vec(id: usize, u_sh_p61: &[u64], lift_pads: &[u64]) -> (Vec<u64>, Vec<u64>, Vec<u64>) {
    let mut y_adj = Vec::with_capacity(u_sh_p61.len());
    let mut x_lift = Vec::with_capacity(u_sh_p61.len());
    let mut z_l = Vec::with_capacity(u_sh_p61.len());
    let bias14 = if id == 0 { 1u64 << 14 } else { 0 };
    for (&u_p, lc) in u_sh_p61.iter().zip(lift_pads.as_chunks::<5>().0) {
        let yc = if id == 0 { add(u_p, BIAS51) } else { u_p };
        let xl = (516 * (yc >> 54) + bias14) & MASK43;
        let zl = (xl + lc[0]) & 0xffff;
        y_adj.push(yc);
        x_lift.push(xl);
        z_l.push(zl);
    }
    (y_adj, x_lift, z_l)
}

#[inline]
pub fn lift_round2_vec(id: usize, x_lift: &[u64], lift_pads: &[u64], z_l_open: &[u64]) -> Vec<u64> {
    let pub_f = u64::from(id == 0);
    x_lift
        .iter()
        .zip(lift_pads.as_chunks::<5>().0)
        .zip(z_l_open)
        .map(|((&xl, lc), &zl)| {
            let u_lo = zl & 0x7fff;
            let z_top = (zl >> 15) & 1;
            let c_sh = if z_top == 0 {
                lc[2]
            } else {
                pub_f.wrapping_sub(lc[2]) & MASK43
            };
            let e_sh = pub_f
                .wrapping_mul(u_lo)
                .wrapping_add(c_sh << 15)
                .wrapping_sub(lc[1])
                & MASK43;
            xl.wrapping_sub(e_sh).wrapping_add(lc[4]) & MASK43
        })
        .collect()
}

#[inline]
pub fn lift_finish_vec(id: usize, y_adj: &[u64], lift_pads: &[u64], k_plus_rk: &[u64]) -> Vec<Q> {
    y_adj
        .iter()
        .zip(lift_pads.as_chunks::<5>().0)
        .zip(k_plus_rk)
        .map(|((&yc, lc), &kpr)| {
            let base = if id == 0 { kpr } else { 0 };
            let k_sh_d = base.wrapping_sub(lc[3]) & LOW;
            let p_coord = if id == 0 { sub(yc, BIAS51) } else { yc };
            Q((yc & LOW).wrapping_sub(k_sh_d) & LOW, p_coord)
        })
        .collect()
}

pub const INIT: u64 = 1;
pub const BEGIN: u64 = 2;
pub const FINISH: u64 = 3;
pub const COMMIT: u64 = 4;
pub const STATUS: u64 = 5;
pub const STOP: u64 = 6;
pub const BIO: u64 = 7;
pub const POLY: u64 = 8;
pub const FOLD: u64 = 9;
pub const STALE: u64 = 10;
pub const NETWORK: u64 = 11;
pub const ADJOINT: u64 = 12;
pub const STEP_P: u64 = 13;
pub const STEP_L1: u64 = 14;
pub const STEP_L2: u64 = 15;
pub const STEP_UPD: u64 = 16;
pub const STEP_Y: u64 = 17;
pub const GDN_BENCH: u64 = 18;
pub const OK: u64 = 0;

pub fn read_q(words: &[u64]) -> io::Result<Vec<Q>> {
    ensure(words.len().is_multiple_of(2), "partial CRT word")?;
    words
        .as_chunks::<2>()
        .0
        .iter()
        .map(|p| {
            ensure(p[0] < DELTA && p[1] < P, "invalid CRT residue")?;
            Ok(Q(p[0], p[1]))
        })
        .collect()
}

struct BeaverPubK {
    a_u: Vec<Q>,
    b_sk: Vec<Q>,
    c_usk: Vec<Q>,
}

struct BeaverShK {
    a_s: Vec<Q>,
    b_k: Vec<Q>,
    c_sk: Vec<Q>,
    a_u: Vec<Q>,
    c_uk: Vec<Q>,
    b_sk: Vec<Q>,
    c_usk: Vec<Q>,
}

enum StepBeaver {
    PubK(Vec<BeaverPubK>),
    ShK(Vec<BeaverShK>),
}

struct PendingStep {
    x_p: Vec<Q>,
    v_sh: Vec<u64>,
    k_pub: Vec<u64>,
    dk_open: Vec<Q>,
    sk_sh: Vec<Q>,
    y_adj: Vec<u64>,
    x_lift: Vec<u64>,
    u_sh_q: Vec<Q>,
}

struct ActiveEpoch {
    d: usize,
    ny: usize,
    nsec: usize,
    t: usize,
    mode: u64,
    step: usize,
    next: Vec<Q>,
    corr_p: Vec<u64>,
    corr_y: Vec<u64>,
    lift_corr: Vec<u64>,
    beaver: StepBeaver,
    poly_masks: Vec<[epoch::Ext; 3]>,
    all_openings: Vec<u64>,
    p_shares: Vec<u64>,
    u_shares_p61: Vec<u64>,
    keys_pub: Vec<u64>,
    y_raw_vals: Vec<Q>,
    y_pads: Vec<u64>,
    pending: Option<PendingStep>,
}

struct PreparedHalf {
    p_shares: Vec<u64>,
    y_raw_vals: Vec<Q>,
    y_pads: Vec<u64>,
    next: Vec<Q>,
    d: usize,
    t: usize,
    keys_pub: Vec<u64>,
    u_shares_p61: Vec<u64>,
    poly_masks: Vec<[epoch::Ext; 3]>,
}

struct AdjointProver {
    table: epoch::ProductSum,
    masks: Vec<[epoch::Ext; 3]>,
    round: usize,
}

struct RankInfo {
    d: usize,
    t: usize,
    keys_pub: Vec<u64>,
    u_sh_p61: Vec<u64>,
    poly_masks: Vec<[epoch::Ext; 3]>,
}

fn parse_beaver_pubk(words: &[u64], d: usize, nsec: usize, t: usize) -> io::Result<Vec<BeaverPubK>> {
    let q_per = d + nsec + d * nsec;
    ensure(words.len() == 2 * q_per * t, "invalid pubk beaver size")?;
    let mut out = Vec::with_capacity(t);
    for chunk in words.chunks_exact(2 * q_per) {
        let qs = read_q(chunk)?;
        let (a_u, rest) = qs.split_at(d);
        let (b_sk, c_usk) = rest.split_at(nsec);
        out.push(BeaverPubK {
            a_u: a_u.to_vec(),
            b_sk: b_sk.to_vec(),
            c_usk: c_usk.to_vec(),
        });
    }
    Ok(out)
}

fn parse_beaver_shk(words: &[u64], d: usize, nsec: usize, t: usize) -> io::Result<Vec<BeaverShK>> {
    let q_per = nsec + d + nsec + d + d * d + nsec + d * nsec;
    ensure(words.len() == 2 * q_per * t, "invalid shk beaver size")?;
    let mut out = Vec::with_capacity(t);
    for chunk in words.chunks_exact(2 * q_per) {
        let qs = read_q(chunk)?;
        let (a_s, r1) = qs.split_at(nsec);
        let (b_k, r2) = r1.split_at(d);
        let (c_sk, r3) = r2.split_at(nsec);
        let (a_u, r4) = r3.split_at(d);
        let (c_uk, r5) = r4.split_at(d * d);
        let (b_sk, c_usk) = r5.split_at(nsec);
        out.push(BeaverShK {
            a_s: a_s.to_vec(),
            b_k: b_k.to_vec(),
            c_sk: c_sk.to_vec(),
            a_u: a_u.to_vec(),
            c_uk: c_uk.to_vec(),
            b_sk: b_sk.to_vec(),
            c_usk: c_usk.to_vec(),
        });
    }
    Ok(out)
}

#[allow(clippy::too_many_arguments)]
fn apply_beaver_outer(
    id: usize,
    dst: &mut [Q],
    rows: usize,
    cols: usize,
    du: &[Q],
    db: &[Q],
    a_u: &[Q],
    b_vec: &[Q],
    c_mat: &[Q],
) {
    for i in 0..rows {
        let du_i = du[i];
        let au_i = a_u[i];
        let dst_row = &mut dst[i * cols..(i + 1) * cols];
        let c_row = &c_mat[i * cols..(i + 1) * cols];
        for j in 0..cols {
            let pub_term = if id == 0 { du_i.times(db[j]) } else { Q::default() };
            let delta = pub_term
                .plus(du_i.times(b_vec[j]))
                .plus(au_i.times(db[j]))
                .plus(c_row[j]);
            dst_row[j] = dst_row[j].plus(delta);
        }
    }
}

// The high-water mark is independent of the committed snapshot. A validated
// prepared snapshot survives a worker restart during the commit broadcast.
pub fn serve(id: usize, dir: &Path, mut ctrl: UnixStream, malicious_range: bool) -> io::Result<()> {
    let lock = File::options()
        .write(true)
        .create(true)
        .truncate(false)
        .open(dir.join("lock"))?;
    lock.try_lock().map_err(io::Error::other)?;
    let path = dir.join("checkpoint");
    let load = || -> io::Result<(u64, Vec<u64>, Vec<Q>)> {
        let v = decode(&fs::read(&path)?)?;
        ensure(
            v.len() >= 2 && v[1] <= v.len() as u64 - 2,
            "invalid checkpoint",
        )?;
        let cut = 2 + v[1] as usize;
        Ok((v[0], v[2..cut].to_vec(), read_q(&v[cut..])?))
    };
    let (mut base, mut previous, mut state) = if path.exists() {
        load()?
    } else {
        (0, vec![], vec![])
    };
    let mut high = if dir.join("spent").exists() {
        u64::from_le_bytes(
            fs::read(dir.join("spent"))?
                .try_into()
                .map_err(|_| invalid("torn latch"))?,
        )
    } else {
        0
    };
    ensure(high >= base, "lost epoch latch")?;

    let mut active: Option<ActiveEpoch> = None;
    let mut half: Option<PreparedHalf> = None;
    let mut range: Option<epoch::ProductSum> = None;
    let mut adj_prover: Option<AdjointProver> = None;
    let mut rank_info: Option<RankInfo> = None;

    loop {
        let req = recv(&mut ctrl)?;
        let (&op, p) = req
            .split_first()
            .ok_or_else(|| invalid("missing command"))?;
        let response = match op {
            INIT => {
                ensure(!path.exists() && high == 0, "existing enrollment")?;
                state = read_q(p)?;
                ensure(!state.is_empty(), "empty enrollment")?;
                let mut record = vec![0, 0];
                record.extend(p);
                durable(dir, "checkpoint", &encode(&record))?;
                vec![OK]
            }
            STATUS => {
                let mut v = vec![high, base];
                v.extend(&previous);
                v
            }
            BEGIN => {
                ensure(p.len() >= 5, "short begin")?;
                let (epoch, parent, d, t, mode) =
                    (p[0], p[1], p[2] as usize, p[3] as usize, p[4]);
                if epoch <= high || parent != base {
                    vec![STALE]
                } else {
                    let ny = ny_for(d);
                    let nsec = C127_DEG * ny;
                    ensure(
                        (1..=512).contains(&d)
                            && (1..=1024).contains(&t)
                            && (mode == 0 || mode == 1)
                            && state.len() == nsec + d * (d + nsec),
                        "invalid crossing shape",
                    )?;
                    let adj_rounds = t.next_power_of_two().trailing_zeros() as usize;
                    let c_p_len = 3 * t * d;
                    let c_y_len = 3 * t * d;
                    let l_len = 5 * t * d;
                    let m_len = 15 * adj_rounds;
                    let header_off = 5 + c_p_len + c_y_len + l_len + m_len;
                    ensure(p.len() > header_off, "short offline correlations")?;

                    let corr_p = p[5..5 + c_p_len].to_vec();
                    let corr_y = p[5 + c_p_len..5 + c_p_len + c_y_len].to_vec();
                    let lift_corr = p[5 + c_p_len + c_y_len..5 + c_p_len + c_y_len + l_len].to_vec();
                    let mask_words = &p[5 + c_p_len + c_y_len + l_len..header_off];
                    ensure(
                        corr_p
                            .as_chunks::<3>()
                            .0
                            .iter()
                            .chain(corr_y.as_chunks::<3>().0)
                            .all(|v| v[0] < DELTA && v[1] < P && v[2] < P)
                            && mask_words.iter().all(|&v| v < P),
                        "invalid correlation residue",
                    )?;
                    let mut poly_masks = Vec::with_capacity(adj_rounds);
                    for r_words in mask_words.as_chunks::<15>().0 {
                        poly_masks.push(std::array::from_fn(|j| {
                            epoch::Ext(r_words[5 * j..5 * j + 5].try_into().unwrap())
                        }));
                    }
                    let beaver = if mode == 0 {
                        StepBeaver::PubK(parse_beaver_pubk(&p[header_off..], d, nsec, t)?)
                    } else {
                        StepBeaver::ShK(parse_beaver_shk(&p[header_off..], d, nsec, t)?)
                    };

                    high = epoch;
                    durable(dir, "spent", &high.to_le_bytes())?;
                    active = Some(ActiveEpoch {
                        d,
                        ny,
                        nsec,
                        t,
                        mode,
                        step: 0,
                        next: state.clone(),
                        corr_p,
                        corr_y,
                        lift_corr,
                        beaver,
                        poly_masks,
                        all_openings: Vec::with_capacity(2 * t * d),
                        p_shares: Vec::with_capacity(t * d),
                        u_shares_p61: Vec::with_capacity(t * d),
                        keys_pub: Vec::with_capacity(t * d),
                        y_raw_vals: Vec::with_capacity(t * d),
                        y_pads: Vec::with_capacity(3 * t * d),
                        pending: None,
                    });
                    half = None;
                    range = None;
                    adj_prover = None;
                    rank_info = None;
                    vec![OK]
                }
            }
            STEP_P => {
                let ep = active.as_mut().ok_or_else(|| invalid("no active epoch"))?;
                ensure(ep.pending.is_none() && ep.step < ep.t, "step out of order")?;
                let (d, nsec) = (ep.d, ep.nsec);
                let ct_words = 2 * (d + nsec);
                let expected_len = ct_words + d + if ep.mode == 0 { d } else { 2 * d };
                ensure(p.len() == expected_len, "invalid STEP_P payload")?;

                let ct_k = read_q(&p[..ct_words])?;
                let v_sh = p[ct_words..ct_words + d].to_vec();
                ensure(v_sh.iter().all(|&x| x < P), "invalid v_sh residue")?;

                let (k_pub, k_sh) = if ep.mode == 0 {
                    let kp = p[ct_words + d..].to_vec();
                    ensure(kp.iter().all(|&x| x < P), "invalid public k")?;
                    ep.keys_pub.extend_from_slice(&kp);
                    (kp, vec![])
                } else {
                    (vec![], read_q(&p[ct_words + d..])?)
                };

                let mut x_p = contract(&ep.next[nsec..], d, nsec, &ct_k[..d], &ct_k[d..]);
                if id == 0 {
                    for v in &mut x_p {
                        *v = v.plus(Q::small(QUARTER as i64));
                    }
                }
                let cp_slice = &ep.corr_p[ep.step * 3 * d..(ep.step + 1) * 3 * d];
                let mut open_p = masked(&x_p, cp_slice);
                if malicious_range && ep.step == 0 {
                    open_p[0] = DELTA;
                }
                ep.all_openings.extend_from_slice(&open_p);

                let mut resp = open_p;
                if let StepBeaver::ShK(ref bvs) = ep.beaver {
                    let bv = &bvs[ep.step];
                    for (&s_i, &as_i) in ep.next[..nsec].iter().zip(&bv.a_s) {
                        resp.extend(s_i.minus(as_i).words());
                    }
                    for (&k_i, &bk_i) in k_sh.iter().zip(&bv.b_k) {
                        resp.extend(k_i.minus(bk_i).words());
                    }
                }

                ep.pending = Some(PendingStep {
                    x_p,
                    v_sh,
                    k_pub,
                    dk_open: vec![],
                    sk_sh: vec![],
                    y_adj: vec![],
                    x_lift: vec![],
                    u_sh_q: vec![],
                });
                resp
            }
            STEP_L1 => {
                let ep = active.as_mut().ok_or_else(|| invalid("no active epoch"))?;
                let st = ep.pending.as_mut().ok_or_else(|| invalid("missing STEP_P"))?;
                let (d, ny, nsec) = (ep.d, ep.ny, ep.nsec);
                let expected = if ep.mode == 0 {
                    d
                } else {
                    d + 2 * (nsec + d)
                };
                ensure(p.len() == expected, "invalid STEP_L1 payload")?;
                let z_p = &p[..d];
                ensure(z_p.iter().all(|&x| x < DELTA), "noncanonical z_p")?;

                let cp_slice = &ep.corr_p[ep.step * 3 * d..(ep.step + 1) * 3 * d];
                let p_sh = extract(id, &st.x_p, cp_slice, z_p, INV_DELTA);
                let u_sh_p61: Vec<u64> = st
                    .v_sh
                    .iter()
                    .zip(&p_sh)
                    .map(|(&vi, &pi)| sub(vi, pi))
                    .collect();
                ep.p_shares.extend_from_slice(&p_sh);
                ep.u_shares_p61.extend_from_slice(&u_sh_p61);

                // Compute [sk_t]_{q, id} = [s(Y, eta) * k_t]_{q, id}
                let mut sk_sh = Vec::with_capacity(nsec);
                if ep.mode == 0 {
                    let k_q: Vec<Q> = st
                        .k_pub
                        .iter()
                        .map(|&kv| {
                            let signed = if kv > P / 2 {
                                -((P - kv) as i64)
                            } else {
                                kv as i64
                            };
                            Q::small(signed)
                        })
                        .collect();
                    for l in 0..C127_DEG {
                        let prod = negacyclic_sparse(&ep.next[l * ny..(l + 1) * ny], &k_q);
                        sk_sh.extend_from_slice(&prod);
                    }
                } else {
                    let ds_dk = read_q(&p[d..])?;
                    let (ds, dk) = ds_dk.split_at(nsec);
                    st.dk_open = dk.to_vec();
                    let StepBeaver::ShK(ref bvs) = ep.beaver else {
                        unreachable!()
                    };
                    let bv = &bvs[ep.step];
                    for l in 0..C127_DEG {
                        let r_ny = l * ny..(l + 1) * ny;
                        let t1 = negacyclic_sparse(&ds[r_ny.clone()], &bv.b_k);
                        let t2 = negacyclic_sparse(&bv.a_s[r_ny.clone()], dk);
                        let t_pub = if id == 0 {
                            negacyclic_sparse(&ds[r_ny.clone()], dk)
                        } else {
                            vec![Q::default(); ny]
                        };
                        for y in 0..ny {
                            sk_sh.push(
                                t_pub[y]
                                    .plus(t1[y])
                                    .plus(t2[y])
                                    .plus(bv.c_sk[l * ny + y]),
                            );
                        }
                    }
                }
                st.sk_sh = sk_sh;

                let lc_slice = &ep.lift_corr[ep.step * 5 * d..(ep.step + 1) * 5 * d];
                let (y_adj, x_lift, z_l) = lift_round1_vec(id, &u_sh_p61, lc_slice);
                st.y_adj = y_adj;
                st.x_lift = x_lift;
                z_l
            }
            STEP_L2 => {
                let ep = active.as_mut().ok_or_else(|| invalid("no active epoch"))?;
                let st = ep.pending.as_ref().ok_or_else(|| invalid("missing STEP_L1"))?;
                let d = ep.d;
                ensure(p.len() == d && p.iter().all(|&x| x < 0x10000), "invalid z_l")?;
                let lc_slice = &ep.lift_corr[ep.step * 5 * d..(ep.step + 1) * 5 * d];
                lift_round2_vec(id, &st.x_lift, lc_slice, p)
            }
            STEP_UPD => {
                let ep = active.as_mut().ok_or_else(|| invalid("no active epoch"))?;
                let st = ep.pending.as_mut().ok_or_else(|| invalid("missing STEP_L2"))?;
                let (d, nsec) = (ep.d, ep.nsec);
                ensure(p.len() == d && p.iter().all(|&x| x < DELTA), "invalid k_plus_rk")?;
                let lc_slice = &ep.lift_corr[ep.step * 5 * d..(ep.step + 1) * 5 * d];
                let u_sh_q = lift_finish_vec(id, &st.y_adj, lc_slice, p);

                let (a_u, b_sk) = match ep.beaver {
                    StepBeaver::PubK(ref bvs) => (&bvs[ep.step].a_u, &bvs[ep.step].b_sk),
                    StepBeaver::ShK(ref bvs) => (&bvs[ep.step].a_u, &bvs[ep.step].b_sk),
                };
                let mut resp = Vec::with_capacity(2 * (d + nsec));
                for (&u_i, &au_i) in u_sh_q.iter().zip(a_u) {
                    resp.extend(u_i.minus(au_i).words());
                }
                for (&sk_i, &bsk_i) in st.sk_sh.iter().zip(b_sk) {
                    resp.extend(sk_i.minus(bsk_i).words());
                }
                st.u_sh_q = u_sh_q;
                resp
            }
            STEP_Y => {
                let mut ep = active.take().ok_or_else(|| invalid("no active epoch"))?;
                let st = ep.pending.take().ok_or_else(|| invalid("missing STEP_UPD"))?;
                let (d, nsec) = (ep.d, ep.nsec);
                let du_dsk_words = 2 * (d + nsec);
                let ct_words = 2 * (d + nsec);
                ensure(p.len() == du_dsk_words + ct_words, "invalid STEP_Y payload")?;

                let du_dsk = read_q(&p[..du_dsk_words])?;
                let (du, dsk) = du_dsk.split_at(d);
                let ct_q = read_q(&p[du_dsk_words..])?;

                let stride = d + nsec;
                match ep.beaver {
                    StepBeaver::PubK(ref bvs) => {
                        let bv = &bvs[ep.step];
                        let k_q: Vec<Q> = st
                            .k_pub
                            .iter()
                            .map(|&kv| {
                                let signed = if kv > P / 2 {
                                    -((P - kv) as i64)
                                } else {
                                    kv as i64
                                };
                                Q::small(signed)
                            })
                            .collect();
                        for (i, row) in ep.next[nsec..].chunks_exact_mut(stride).enumerate() {
                            let ui = st.u_sh_q[i];
                            for (rj, &kj) in row[..d].iter_mut().zip(&k_q) {
                                *rj = rj.plus(ui.times(kj));
                            }
                            let c_row = &bv.c_usk[i * nsec..(i + 1) * nsec];
                            let du_i = du[i];
                            let au_i = bv.a_u[i];
                            for m in 0..nsec {
                                let pub_t = if id == 0 {
                                    du_i.times(dsk[m])
                                } else {
                                    Q::default()
                                };
                                let delta = pub_t
                                    .plus(du_i.times(bv.b_sk[m]))
                                    .plus(au_i.times(dsk[m]))
                                    .plus(c_row[m]);
                                row[d + m] = row[d + m].plus(delta);
                            }
                        }
                    }
                    StepBeaver::ShK(ref bvs) => {
                        let bv = &bvs[ep.step];
                        let dk = &st.dk_open;
                        for (i, row) in ep.next[nsec..].chunks_exact_mut(stride).enumerate() {
                            let du_i = du[i];
                            let au_i = bv.a_u[i];
                            let cuk_row = &bv.c_uk[i * d..(i + 1) * d];
                            for j in 0..d {
                                let pub_t = if id == 0 {
                                    du_i.times(dk[j])
                                } else {
                                    Q::default()
                                };
                                let delta = pub_t
                                    .plus(du_i.times(bv.b_k[j]))
                                    .plus(au_i.times(dk[j]))
                                    .plus(cuk_row[j]);
                                row[j] = row[j].plus(delta);
                            }
                            let cusk_row = &bv.c_usk[i * nsec..(i + 1) * nsec];
                            for m in 0..nsec {
                                let pub_t = if id == 0 {
                                    du_i.times(dsk[m])
                                } else {
                                    Q::default()
                                };
                                let delta = pub_t
                                    .plus(du_i.times(bv.b_sk[m]))
                                    .plus(au_i.times(dsk[m]))
                                    .plus(cusk_row[m]);
                                row[d + m] = row[d + m].plus(delta);
                            }
                        }
                    }
                }

                let mut x_y = contract(&ep.next[nsec..], d, nsec, &ct_q[..d], &ct_q[d..]);
                if id == 0 {
                    for v in &mut x_y {
                        *v = v.plus(Q::small(QUARTER as i64));
                    }
                }
                let cy_slice = &ep.corr_y[ep.step * 3 * d..(ep.step + 1) * 3 * d];
                let open_y = masked(&x_y, cy_slice);
                ep.all_openings.extend_from_slice(&open_y);
                ep.y_raw_vals.extend(x_y);
                ep.y_pads.extend_from_slice(cy_slice);
                ep.step += 1;

                if ep.step == ep.t {
                    range = Some(epoch::ProductSum::range(&ep.all_openings));
                    half = Some(PreparedHalf {
                        p_shares: ep.p_shares,
                        y_raw_vals: ep.y_raw_vals,
                        y_pads: ep.y_pads,
                        next: ep.next,
                        d: ep.d,
                        t: ep.t,
                        keys_pub: ep.keys_pub,
                        u_shares_p61: ep.u_shares_p61,
                        poly_masks: ep.poly_masks,
                    });
                } else {
                    active = Some(ep);
                }
                open_y
            }
            POLY => {
                if let Some(table) = range.as_ref() {
                    ensure(table.remaining() > 1, "spent polynomial")?;
                    table.polynomial().into_iter().flat_map(|e| e.0).collect()
                } else if let Some(ap) = adj_prover.as_ref() {
                    ensure(ap.table.remaining() > 1, "spent adjoint polynomial")?;
                    let poly = ap.table.polynomial();
                    let m = ap.masks[ap.round];
                    [
                        poly[0].plus(m[0]),
                        poly[1].plus(m[1]),
                        poly[2].plus(m[2]),
                    ]
                    .into_iter()
                    .flat_map(|e| e.0)
                    .collect()
                } else {
                    return Err(invalid("no sumcheck instance"));
                }
            }
            FOLD => {
                ensure(p.len() == 5 && p.iter().all(|&x| x < P), "invalid challenge")?;
                let chal = epoch::Ext(p.try_into().unwrap());
                if let Some(table) = range.as_mut() {
                    ensure(table.remaining() > 1, "spent range fold")?;
                    table.fold(chal);
                    vec![OK]
                } else if let Some(ap) = adj_prover.as_mut() {
                    ensure(ap.table.remaining() > 1, "spent adjoint fold")?;
                    ap.table.fold(chal);
                    ap.round += 1;
                    if ap.table.remaining() == 1 {
                        // Return terminal (f[0], g_id[0]) so verifier checks f[0] * sum_id g_id[0] == claim!
                        let mut out = vec![OK];
                        out.extend(ap.table.f[0].0);
                        out.extend(ap.table.g[0].0);
                        out
                    } else {
                        vec![OK]
                    }
                } else {
                    return Err(invalid("no sumcheck instance"));
                }
            }
            FINISH => {
                ensure(
                    p.first() == Some(&high)
                        && range.as_ref().is_some_and(|t| t.remaining() == 1),
                    "incomplete opening",
                )?;
                let prep = half.take().ok_or_else(|| invalid("spent opening"))?;
                ensure(
                    p.len() == prep.y_raw_vals.len() + 1 && p[1..].iter().all(|&v| v < DELTA),
                    "noncanonical opening",
                )?;
                let y = extract(id, &prep.y_raw_vals, &prep.y_pads, &p[1..], INV_DELTA);
                let mut py = Vec::with_capacity(prep.p_shares.len() + y.len());
                py.extend_from_slice(&prep.p_shares);
                py.extend_from_slice(&y);

                let mut record = vec![high, py.len() as u64];
                record.extend(&py);
                record.extend(prep.next.into_iter().flat_map(Q::words));
                durable(dir, "prepared", &encode(&record))?;
                range = None;
                rank_info = Some(RankInfo {
                    d: prep.d,
                    t: prep.t,
                    keys_pub: prep.keys_pub,
                    u_sh_p61: prep.u_shares_p61,
                    poly_masks: prep.poly_masks,
                });
                py
            }
            ADJOINT => {
                let RankInfo {
                    d,
                    t,
                    keys_pub,
                    u_sh_p61,
                    poly_masks,
                } = rank_info
                    .take()
                    .ok_or_else(|| invalid("missing rank updates"))?;
                ensure(
                    half.is_none()
                        && keys_pub.len() == d * t
                        && p.len() == d * t + 5 * (2 * d + 2 * t)
                        && p.iter().all(|&v| v < P),
                    "invalid adjoint challenge",
                )?;
                let (q, words) = p.split_at(d * t);
                let exts: Vec<epoch::Ext> = words
                    .as_chunks::<5>()
                    .0
                    .iter()
                    .map(|&v| epoch::Ext(v))
                    .collect();
                let table = epoch::adjoint_factors(
                    &keys_pub,
                    &u_sh_p61,
                    q,
                    &exts[..d],
                    &exts[d..2 * d],
                    &exts[2 * d..2 * d + t],
                    &exts[2 * d + t..],
                )
                .0;
                if table.remaining() == 1 {
                    let mut out = vec![OK];
                    out.extend(table.f[0].0);
                    out.extend(table.g[0].0);
                    out
                } else {
                    adj_prover = Some(AdjointProver {
                        table,
                        masks: poly_masks,
                        round: 0,
                    });
                    vec![OK]
                }
            }
            COMMIT => {
                ensure(p == [high] && high != 0, "wrong commit epoch")?;
                adj_prover = None;
                if base != high {
                    let prepared = dir.join("prepared");
                    let mut f = File::open(&prepared)?;
                    let mut tag = [0; 8];
                    f.read_exact(&mut tag)?;
                    ensure(tag == high.to_le_bytes(), "wrong prepared epoch")?;
                    fs::rename(prepared, &path)?;
                    File::open(dir)?.sync_all()?;
                    (base, previous, state) = load()?;
                }
                vec![OK]
            }
            NETWORK => {
                network(id, dir, &mut ctrl, p)?;
                vec![OK]
            }
            GDN_BENCH => {
                gdn_bench_worker(id, &mut ctrl, p)?;
                vec![OK]
            }
            BIO => {
                crate::biometric::worker(id, dir, &mut ctrl, p)?;
                vec![OK]
            }
            STOP => {
                send(&mut ctrl, &[OK])?;
                return Ok(());
            }
            _ => return Err(invalid("unknown command")),
        };
        send(&mut ctrl, &response)?;
    }
}

// Independent socket sessions share a bounded head-computation pool inside
// this worker over odd-conductor C_{127}^{(7)} (N_sec = 18 * ny >= 4,608).
fn network(id: usize, dir: &Path, c: &mut UnixStream, p: &[u64]) -> io::Result<()> {
    use std::os::unix::net::UnixListener;
    use std::sync::{mpsc, Arc, Mutex};
    ensure(p.len() >= 4, "network setup")?;
    let (d, h, threads, b) = (p[0] as usize, p[1] as usize, p[2] as usize, p[3] as usize);
    let nsec = nsec_for(d);
    let head_q = d * (d + nsec);
    let ct_q_head = d + nsec;
    ensure(
        (1..=512).contains(&d)
            && (1..=64).contains(&h)
            && (1..=22).contains(&threads)
            && (1..=32).contains(&b)
            && p.len() == 4 + 2 * h * head_q,
        "network geometry",
    )?;
    let state = read_q(&p[4..])?;
    let controller = isolation::peer(c)?;
    let addr = dir.join("network");
    let listen = UnixListener::bind(&addr)?;
    send(c, &[OK])?;
    type Job = (usize, Arc<Vec<Q>>, mpsc::Sender<(usize, Vec<Q>)>);
    let (queue, jobs) = mpsc::channel::<Job>();
    let jobs = Mutex::new(jobs);
    std::thread::scope(|scope| -> io::Result<()> {
        for _ in 0..threads {
            let state_ref = &state;
            let jobs_ref = &jobs;
            scope.spawn(move || loop {
                let task = jobs_ref.lock().unwrap().recv();
                let Ok((head, ct, reply)) = task else { break };
                let row = &state_ref[head * head_q..(head + 1) * head_q];
                let start = head * ct_q_head;
                let out = contract(
                    row,
                    d,
                    nsec,
                    &ct[start..start + d],
                    &ct[start + d..start + ct_q_head],
                );
                let _ = reply.send((head, out));
            });
        }
        let mut clients = Vec::with_capacity(b);
        for slot in 0..b {
            let (mut sock, _) = listen.accept()?;
            ensure(
                isolation::peer(&sock)? == controller,
                "network peer identity",
            )?;
            let q = queue.clone();
            clients.push(scope.spawn(move || -> io::Result<()> {
                let prep = recv(&mut sock)?;
                let stride = 3 * h * d;
                ensure(
                    !prep.is_empty()
                        && prep.len().is_multiple_of(stride)
                        && prep
                            .as_chunks::<3>()
                            .0
                            .iter()
                            .all(|p| p[0] < DELTA && p[1] < P && p[2] < P),
                    "invalid masks",
                )?;
                let latch = format!("network-{slot}");
                let base = if dir.join(&latch).exists() {
                    u64::from_le_bytes(
                        fs::read(dir.join(&latch))?
                            .try_into()
                            .map_err(|_| invalid("torn network latch"))?,
                    )
                } else {
                    0
                };
                send(&mut sock, &[base])?;
                for (round, pads) in prep.chunks_exact(stride).enumerate() {
                    let request = recv(&mut sock)?;
                    let epoch = base
                        .checked_add(1 + round as u64)
                        .ok_or_else(|| invalid("spent epoch space"))?;
                    ensure(
                        request.len() == 1 + 2 * h * ct_q_head && request[0] == epoch,
                        "unexpected network request",
                    )?;
                    let ct = Arc::new(read_q(&request[1..])?);
                    let (tx, rx) = mpsc::channel();
                    for j in 0..h {
                        q.send((j, ct.clone(), tx.clone()))
                            .map_err(io::Error::other)?;
                    }
                    drop(tx);
                    let mut x = vec![Q::default(); h * d];
                    for (j, head) in rx {
                        x[j * d..(j + 1) * d].copy_from_slice(&head);
                    }
                    if id == 0 {
                        for v in &mut x {
                            *v = v.plus(Q::small(QUARTER as i64));
                        }
                    }
                    durable(dir, &latch, &epoch.to_le_bytes())?;
                    send(&mut sock, &masked(&x, pads))?;
                    let opened = recv(&mut sock)?;
                    ensure(
                        opened.len() == h * d && opened.iter().all(|&v| v < DELTA),
                        "invalid batch opening",
                    )?;
                    send(&mut sock, &extract(id, &x, pads, &opened, INV_DELTA))?;
                }
                Ok(())
            }));
        }
        drop(queue);
        for task in clients {
            task.join().unwrap()?;
        }
        Ok(())
    })?;
    fs::remove_file(addr)
}

/// Multi-head 3-OS-process `Dark-GDN` continual step worker (`C_{127}^{(7)}`, `N_sec = 4,608`)
/// executing real multi-round socket crossings (`ct_k -> p_t -> u_sh -> Riesel lift -> Beaver update -> ct_q -> y_t`)
/// in BOTH `pubk` (`mode = 0`) and `shk` (`mode = 1`, dual-shared `(k_sh, u_sh)`) modes!
fn gdn_bench_worker(id: usize, ctrl: &mut UnixStream, p: &[u64]) -> io::Result<()> {
    ensure(p.len() >= 5, "short GDN_BENCH setup")?;
    let (d, h, threads, mode, total_steps) = (
        p[0] as usize,
        p[1] as usize,
        p[2] as usize,
        p[3],
        p[4] as usize,
    );
    let ny = ny_for(d);
    let nsec = C127_DEG * ny;
    let head_state_q = nsec + d * (d + nsec);
    let cp_len = 3 * total_steps * h * d;
    let cy_len = 3 * total_steps * h * d;
    let lc_len = 5 * total_steps * h * d;
    let state_words = 2 * h * head_state_q;
    let off0 = 5 + state_words;
    let off1 = off0 + cp_len + cy_len + lc_len;
    ensure(
        (1..=256).contains(&d)
            && (1..=32).contains(&h)
            && (1..=22).contains(&threads)
            && (mode == 0 || mode == 1)
            && p.len() > off1,
        "invalid GDN_BENCH geometry",
    )?;

    let mut heads_state: Vec<Vec<Q>> = p[5..off0]
        .chunks_exact(2 * head_state_q)
        .map(read_q)
        .collect::<io::Result<_>>()?;
    let corr_p = &p[off0..off0 + cp_len];
    let corr_y = &p[off0 + cp_len..off0 + cp_len + cy_len];
    let lift_corr = &p[off0 + cp_len + cy_len..off1];

    // Parse per-head Beaver bank (cycled cleanly across benchmark steps; fresh dkop + lift pads per step)
    let beaver = if mode == 0 {
        StepBeaver::PubK(parse_beaver_pubk(&p[off1..], d, nsec, h)?)
    } else {
        StepBeaver::ShK(parse_beaver_shk(&p[off1..], d, nsec, h)?)
    };

    send(ctrl, &[OK])?;

    let chunk_h = h.div_ceil(threads);
    let ct_h_q = d + nsec;

    for step in 0..total_steps {
        // Round 1: recv [ct_k (h * ct_h_q Qs), v_sh (h * d u64s), k_pub (h*d) OR k_sh (h*d Qs)]
        let r1 = recv(ctrl)?;
        let ct_words = 2 * h * ct_h_q;
        let exp_r1 = ct_words + h * d + if mode == 0 { h * d } else { 2 * h * d };
        ensure(r1.len() == exp_r1, "GDN R1 shape")?;
        let ct_k = read_q(&r1[..ct_words])?;
        let v_sh = &r1[ct_words..ct_words + h * d];
        let (k_pub, k_sh) = if mode == 0 {
            (&r1[ct_words + h * d..], Vec::new())
        } else {
            (&[][..], read_q(&r1[ct_words + h * d..])?)
        };

        let mut x_p = vec![Q::default(); h * d];
        std::thread::scope(|s| {
            for (cid, (st_ch, xp_ch)) in heads_state
                .chunks(chunk_h)
                .zip(x_p.chunks_mut(chunk_h * d))
                .enumerate()
            {
                let h0 = cid * chunk_h;
                let ctk_ref = &ct_k;
                s.spawn(move || {
                    for ( idx, st_h) in st_ch.iter().enumerate() {
                        let hh = h0 + idx;
                        let cs = hh * ct_h_q;
                        let out = contract(
                            &st_h[nsec..],
                            d,
                            nsec,
                            &ctk_ref[cs..cs + d],
                            &ctk_ref[cs + d..cs + ct_h_q],
                        );
                        xp_ch[idx * d..(idx + 1) * d].copy_from_slice(&out);
                    }
                });
            }
        });
        if id == 0 {
            for v in &mut x_p {
                *v = v.plus(Q::small(QUARTER as i64));
            }
        }
        let cp_step = &corr_p[step * 3 * h * d..(step + 1) * 3 * h * d];
        let mut msg1 = masked(&x_p, cp_step);
        if let StepBeaver::ShK(ref bvs) = beaver {
            for hh in 0..h {
                for (&s_i, &as_i) in heads_state[hh][..nsec].iter().zip(&bvs[hh].a_s) {
                    msg1.extend(s_i.minus(as_i).words());
                }
                for (&k_i, &bk_i) in k_sh[hh * d..(hh + 1) * d].iter().zip(&bvs[hh].b_k) {
                    msg1.extend(k_i.minus(bk_i).words());
                }
            }
        }
        send(ctrl, &msg1)?;

        // Round 2: recv z_p (+ ds, dk in shk) -> extract p_sh, u_sh = v_sh - p_sh, compute sk_sh, send z_l
        let r2 = recv(ctrl)?;
        let z_p = &r2[..h * d];
        let p_sh = extract(id, &x_p, cp_step, z_p, INV_DELTA);
        let u_sh_p61: Vec<u64> = v_sh.iter().zip(&p_sh).map(|(&vi, &pi)| sub(vi, pi)).collect();

        let (ds_all, dk_all) = if mode == 1 {
            let qs = read_q(&r2[h * d..])?;
            let mut ds_v = Vec::with_capacity(h * nsec);
            let mut dk_v = Vec::with_capacity(h * d);
            for ch in qs.chunks_exact(nsec + d) {
                ds_v.extend_from_slice(&ch[..nsec]);
                dk_v.extend_from_slice(&ch[nsec..]);
            }
            (ds_v, dk_v)
        } else {
            (Vec::new(), Vec::new())
        };

        let mut sk_sh = vec![Q::default(); h * nsec];
        std::thread::scope(|s| {
            for (cid, (st_ch, sk_ch)) in heads_state
                .chunks(chunk_h)
                .zip(sk_sh.chunks_mut(chunk_h * nsec))
                .enumerate()
            {
                let h0 = cid * chunk_h;
                let bv_ref = &beaver;
                let ds_ref = &ds_all;
                let dk_ref = &dk_all;
                s.spawn(move || {
                    for (idx, st_h) in st_ch.iter().enumerate() {
                        let hh = h0 + idx;
                        let dst_sk = &mut sk_ch[idx * nsec..(idx + 1) * nsec];
                        match bv_ref {
                            StepBeaver::PubK(_) => {
                                let k_q: Vec<Q> = k_pub[hh * d..(hh + 1) * d]
                                    .iter()
                                    .map(|&kv| {
                                        let sg = if kv > P / 2 { -((P - kv) as i64) } else { kv as i64 };
                                        Q::small(sg)
                                    })
                                    .collect();
                                for l in 0..C127_DEG {
                                    let prod = negacyclic_sparse(&st_h[l * ny..(l + 1) * ny], &k_q);
                                    dst_sk[l * ny..(l + 1) * ny].copy_from_slice(&prod);
                                }
                            }
                            StepBeaver::ShK(bvs) => {
                                let bv = &bvs[hh];
                                let ds_h = &ds_ref[hh * nsec..(hh + 1) * nsec];
                                let dk_h = &dk_ref[hh * d..(hh + 1) * d];
                                for l in 0..C127_DEG {
                                    let r_ny = l * ny..(l + 1) * ny;
                                    let t1 = negacyclic_sparse(&ds_h[r_ny.clone()], &bv.b_k);
                                    let t2 = negacyclic_sparse(&bv.a_s[r_ny.clone()], dk_h);
                                    let t_pub = if id == 0 {
                                        negacyclic_sparse(&ds_h[r_ny.clone()], dk_h)
                                    } else {
                                        vec![Q::default(); ny]
                                    };
                                    for y in 0..ny {
                                        dst_sk[l * ny + y] = t_pub[y]
                                            .plus(t1[y])
                                            .plus(t2[y])
                                            .plus(bv.c_sk[l * ny + y]);
                                    }
                                }
                            }
                        }
                    }
                });
            }
        });

        let lc_step = &lift_corr[step * 5 * h * d..(step + 1) * 5 * h * d];
        let (y_adj, x_lift, z_l) = lift_round1_vec(id, &u_sh_p61, lc_step);
        send(ctrl, &z_l)?;

        // Round 3: recv z_l_open -> send dm
        let z_l_open = recv(ctrl)?;
        let dm = lift_round2_vec(id, &x_lift, lc_step, &z_l_open);
        send(ctrl, &dm)?;

        // Round 4: recv k_plus_rk -> finish lift u_sh_q, send Beaver masked deltas (du, dsk)
        let k_plus_rk = recv(ctrl)?;
        let u_sh_q = lift_finish_vec(id, &y_adj, lc_step, &k_plus_rk);
        let mut msg4 = Vec::with_capacity(2 * h * (d + nsec));
        for hh in 0..h {
            let (au_h, bsk_h) = match beaver {
                StepBeaver::PubK(ref bvs) => (&bvs[hh].a_u, &bvs[hh].b_sk),
                StepBeaver::ShK(ref bvs) => (&bvs[hh].a_u, &bvs[hh].b_sk),
            };
            for (&u_i, &au_i) in u_sh_q[hh * d..(hh + 1) * d].iter().zip(au_h) {
                msg4.extend(u_i.minus(au_i).words());
            }
            for (&sk_i, &bsk_i) in sk_sh[hh * nsec..(hh + 1) * nsec].iter().zip(bsk_h) {
                msg4.extend(sk_i.minus(bsk_i).words());
            }
        }
        send(ctrl, &msg4)?;

        // Round 5: recv [du_dsk, ct_q] -> apply rank-1 dual-share update + contract ct_q -> send open_y
        let r5 = recv(ctrl)?;
        let du_dsk_words = 2 * h * (d + nsec);
        let du_dsk_qs = read_q(&r5[..du_dsk_words])?;
        let ct_q = read_q(&r5[du_dsk_words..])?;

        let mut x_y = vec![Q::default(); h * d];
        std::thread::scope(|s| {
            for (cid, (st_ch, xy_ch)) in heads_state
                .chunks_mut(chunk_h)
                .zip(x_y.chunks_mut(chunk_h * d))
                .enumerate()
            {
                let h0 = cid * chunk_h;
                let bv_ref = &beaver;
                let dudsk_ref = &du_dsk_qs;
                let uq_ref = &u_sh_q;
                let dk_ref = &dk_all;
                let ctq_ref = &ct_q;
                s.spawn(move || {
                    let stride = d + nsec;
                    for (idx, st_h) in st_ch.iter_mut().enumerate() {
                        let hh = h0 + idx;
                        let dd_h = &dudsk_ref[hh * (d + nsec)..(hh + 1) * (d + nsec)];
                        let (du_h, dsk_h) = dd_h.split_at(d);
                        let u_h = &uq_ref[hh * d..(hh + 1) * d];

                        match bv_ref {
                            StepBeaver::PubK(bvs) => {
                                let bv = &bvs[hh];
                                let k_q: Vec<Q> = k_pub[hh * d..(hh + 1) * d]
                                    .iter()
                                    .map(|&kv| {
                                        let sg = if kv > P / 2 { -((P - kv) as i64) } else { kv as i64 };
                                        Q::small(sg)
                                    })
                                    .collect();
                                for (i, row) in st_h[nsec..].chunks_exact_mut(stride).enumerate() {
                                    let ui = u_h[i];
                                    for (rj, &kj) in row[..d].iter_mut().zip(&k_q) {
                                        *rj = rj.plus(ui.times(kj));
                                    }
                                    apply_beaver_outer(
                                        id,
                                        &mut row[d..],
                                        1,
                                        nsec,
                                        &du_h[i..i + 1],
                                        dsk_h,
                                        &bv.a_u[i..i + 1],
                                        &bv.b_sk,
                                        &bv.c_usk[i * nsec..(i + 1) * nsec],
                                    );
                                }
                            }
                            StepBeaver::ShK(bvs) => {
                                let bv = &bvs[hh];
                                let dk_h = &dk_ref[hh * d..(hh + 1) * d];
                                for (i, row) in st_h[nsec..].chunks_exact_mut(stride).enumerate() {
                                    apply_beaver_outer(
                                        id,
                                        &mut row[..d],
                                        1,
                                        d,
                                        &du_h[i..i + 1],
                                        dk_h,
                                        &bv.a_u[i..i + 1],
                                        &bv.b_k,
                                        &bv.c_uk[i * d..(i + 1) * d],
                                    );
                                    apply_beaver_outer(
                                        id,
                                        &mut row[d..],
                                        1,
                                        nsec,
                                        &du_h[i..i + 1],
                                        dsk_h,
                                        &bv.a_u[i..i + 1],
                                        &bv.b_sk,
                                        &bv.c_usk[i * nsec..(i + 1) * nsec],
                                    );
                                }
                            }
                        }

                        let cs = hh * ct_h_q;
                        let out = contract(
                            &st_h[nsec..],
                            d,
                            nsec,
                            &ctq_ref[cs..cs + d],
                            &ctq_ref[cs + d..cs + ct_h_q],
                        );
                        xy_ch[idx * d..(idx + 1) * d].copy_from_slice(&out);
                    }
                });
            }
        });
        if id == 0 {
            for v in &mut x_y {
                *v = v.plus(Q::small(QUARTER as i64));
            }
        }
        let cy_step = &corr_y[step * 3 * h * d..(step + 1) * 3 * h * d];
        send(ctrl, &masked(&x_y, cy_step))?;

        // Round 6: recv z_y -> return [p_sh || y_sh]
        let z_y = recv(ctrl)?;
        let y_sh = extract(id, &x_y, cy_step, &z_y, INV_DELTA);
        let mut out_py = Vec::with_capacity(2 * h * d);
        out_py.extend_from_slice(&p_sh);
        out_py.extend_from_slice(&y_sh);
        send(ctrl, &out_py)?;
    }

    Ok(())
}
