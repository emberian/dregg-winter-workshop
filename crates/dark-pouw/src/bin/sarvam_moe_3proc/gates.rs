//! Exact comparison and top-k selection on authenticated shares over the wire ring ([`MoeRing`]): the bit-dealt gates
//! of `bonsai27b_full_layer0_3proc/vgates.rs` at `Fp61`, the pair-seeded truncation and two-plane spline at `Zm`.
//!
//! ## Exact integer tables
//! A verified spline reads one of two adjacent buckets (the "window cases" of `VecSplineTable::sup_error`), and a
//! corrupt key dealer can make it evaluate the point one tick below its input (`vgates.rs`, "Bit-dealt spline").
//! [`int_table`] makes every bucket one tick wide (`frac_bits = 0`, degree 1, `Q0` output) with `c0[b] = f(y_b)` and
//! `c1[b] = f(y_b) - f(y_b - 1)`: the first window case reads `c0[b] = f(y_b)`, the second reads bucket `b + 1` at
//! offset `-1`, `c0[b + 1] - c1[b + 1] = f(y_b)`. So the bit-dealt gate returns exactly `f(y)` or `f(y - 1)` (the
//! dealer's one-tick shift) for an integer input `y` in the table's window, as an integer, with no truncation; the
//! two-plane `spline_v2` always reads the first window case, `f(y)`.
//!
//! ## Exact strict comparison ([`greater`])
//! For integer scores `a`, `b`, `delta = 2 (a - b) + tie` with `tie = +1` when `a` wins ties and `-1` otherwise is odd,
//! and `[delta > 0]` is the strict order "`a` beats `b`". Domain: `|delta| <= CMP_DELTA_MAX = 2^20 - 2^10`. Two levels,
//! the same tables and constants in both rings; the argument is `lean/Hfhss/RnsCompare.lean` (`greater_exact`) and
//! does not go through `round(delta / 2^S)`:
//! 1. `y` is the ring's truncation of `delta` by `S = 9` (`d = 512`). Both truncations satisfy `-2 d < d y - delta < 2 d`:
//!    `trunc_rns` (`Zm`) by `trunc_error_bound`, `trunc_v` (`Fp61`) because `y = round(delta / d) + e`, `e in {-1, 0, 1}`.
//!    The spline reads the level-one tables `[y >= 2]` and `[-2 <= y <= 1]` at `y_obs = y - j`: `j = 0` for the two-plane
//!    `spline_v2` (a one-tick table has no fraction bits, so no borrow), `j in {0, 1}` for the bit-dealt `spline_v` (a
//!    corrupt key dealer's one-tick shift). Then `y_obs >= 2` gives `delta > d (y_obs + j) - 2 d >= 0`, and
//!    `y_obs <= -3` gives `delta < 0` (`RnsCompare.decisive`); in the middle band `-2 <= y_obs <= 1`, `|delta| < 4 d = 2048`
//!    (`middle_band`). The old bound `|delta| <= 3.5 d = 1792` of the bit-dealt argument does not hold under `trunc_rns`
//!    (`old_middle_bound_fails`: `delta = -2045` reaches the middle band with exact reads).
//! 2. `delta_2 = [-2 <= y_obs <= 1] delta` (a Beaver product) is in the sign table's window `[-2048, 2048)`, and the
//!    table `[v >= 0]` read at `delta_2 - j'` (`j' in {0, 1}`, `0` for `spline_v2`, whose shift-0 input is opened without
//!    rounding) is the sign of the odd `delta_2`.
//!
//! The first read stays in `[-2048, 2048)` over the whole domain (`level_one_window`: `y > delta / d - 2 >= -2048`), so
//! no read wraps to the other end of the ring. `[a beats b] = [y_obs >= 2] + [-2 <= y_obs <= 1] [delta_2 >= 0]` is
//! then exact (0 or 1) for every mask and every deviation the gates' own checks let through (`greater_sound` composes
//! it with `trunc_sound`, the gate's own output formula). There is no margin left on either table: a read one tick
//! above its input, or two ticks below, gives a wrong answer (`greater_wrong_with_upward_shift`,
//! `greater_wrong_with_two_tick_shift`), so a spline used here must read at `z` or `z - 1`.
//!
//! Neither truncation's range check is needed for exactness: the caller proves the domain from public bounds
//! ([`super::moe::route`]); `trunc_v` (`Fp61`) still range-checks its output, `trunc_rns` (`Zm`) has no range check, and
//! an input outside the domain would read a wrapped table value instead of aborting.
//!
//! ## Top-k ([`topk_tournament`])
//! `k` rounds of a knockout tree over the `E` scores of each token: at each node the left child (lower expert indices)
//! wins ties, the winner's value is `b + [a beats b] (a - b)` and its one-hot is `[a beats b] oh_l ++ (1 - [a beats b])
//! oh_r`. The root's one-hot is the round's selection, one row of the secret `k x E` one-hot `O`; the selected score
//! is then lowered by `BIG` (local), below every unselected score. The order is the strict total order "higher score,
//! then lower index", so the `k` rows select `k` distinct experts, exactly the cleartext top-k under that order.
//! Per round: `E - 1` comparisons in `ceil(log2 E)` levels.

use super::mpc::ring::Aw;
use super::mpc::{Party, SplineSpec};
use super::planes::{ri, scale, MoeRing};
use dark_nonlin::vec_spline3pc::VecSplineTable;

/// Total width of an [`int_table`] (`2^12` one-tick buckets).
pub const INT_TABLE_WIDTH: i64 = 4096;
/// [`greater`]'s first truncation shift.
pub const CMP_S: u32 = 9;
/// [`greater`]'s truncation input bound: `|delta| < 2^CMP_VB`.
pub const CMP_VB: u32 = 20;
/// [`greater`]'s domain: `|delta| <= CMP_DELTA_MAX` keeps the first read off the ring's wrap (module doc).
pub const CMP_DELTA_MAX: i64 = (1 << CMP_VB) - (1 << 10);

fn fp_i(v: i64) -> u64 {
    super::mpc::fp_from_i128(v as i128)
}

/// One-tick table of an integer function on `[lo, lo + 4096)`, exact in both window cases (module doc). The bucket
/// before the first wraps to the last, as the gate's ring does.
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
    VecSplineTable { k_bits: 12, frac_bits: 0, degree: 1, out_bits: 0, x_min: lo as f64, width: INT_TABLE_WIDTH as f64, c: vec![c0, c1] }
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

/// Exact `[a_i beats b_i]` for integer-valued authenticated `a`, `b` with `|2 (a - b)| + 1 <= CMP_DELTA_MAX`;
/// `a_wins_tie[i]` decides equal values (module doc). Values exactly 0 or 1.
pub fn greater<R: MoeRing>(p: &mut Party, tabs: &CmpTables, a: &Aw<R>, b: &Aw<R>, a_wins_tie: &[bool]) -> Aw<R> {
    let n = a.len();
    assert!(b.len() == n && a_wins_tie.len() == n);
    if n == 0 {
        return Aw::zeros(0);
    }
    // delta = 2 (a - b) +- 1
    let delta = scale(&a.sub(b), ri::<R>(2));
    let tie: Vec<R::E> = a_wins_tie.iter().map(|&w| ri::<R>(if w { 1 } else { -1 })).collect();
    let delta = p.add_public_vec_r(&delta, &tie);
    let y = <R as super::mpc::ring::AuthRing>::trunc_w(p, &delta, CMP_VB, CMP_S, None);
    // Both level-one tables read the same `y` (two independent truncations of `delta` could land on either side of a
    // threshold and make the sum 2).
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

/// One node of the knockout tree: the leaf range it covers.
#[derive(Clone)]
struct Node {
    lo: usize,
    hi: usize,
}

/// Top-`k` of each token's `e` integer scores (`c`, `t x e` row-major, every pairwise difference within
/// [`greater`]'s bound after lowering by `big`). Returns the one-hot `O` (`t x k x e`, row `i` the `i`-th selected
/// expert), exactly 0/1. `big` must exceed the largest score minus the smallest.
pub fn topk_tournament<R: MoeRing>(p: &mut Party, tabs: &CmpTables, c: &Aw<R>, t: usize, e: usize, k: usize, big: i64) -> Aw<R> {
    assert_eq!(c.len(), t * e);
    assert!(k >= 1 && k <= e);
    let mut cur = c.clone();
    let mut out = Aw::<R>::zeros(t * k * e);
    for round in 0..k {
        // Per token: the level's values and one-hots (each over its node's leaf range).
        let mut vals: Vec<Aw<R>> = (0..t).map(|r| cur.range(r * e..(r + 1) * e)).collect();
        // A leaf's one-hot is the public constant 1 over its single slot.
        let one = p.add_const_r(&Aw::<R>::zeros(1), ri::<R>(1));
        let mut ohs: Vec<Vec<Aw<R>>> = (0..t).map(|_| vec![one.clone(); e]).collect();
        let mut nodes: Vec<Node> = (0..e).map(|i| Node { lo: i, hi: i + 1 }).collect();
        while nodes.len() > 1 {
            let half = nodes.len() / 2;
            // Batch every comparison of this level over all tokens.
            let (mut a, mut b) = (Aw::<R>::default(), Aw::<R>::default());
            for v in &vals {
                a.extend(&v.gather(&(0..half).map(|i| 2 * i).collect::<Vec<_>>()));
                b.extend(&v.gather(&(0..half).map(|i| 2 * i + 1).collect::<Vec<_>>()));
            }
            let wins = vec![true; t * half];
            let bit = greater(p, tabs, &a, &b, &wins);
            // One Beaver call: bit * (a - b), bit * oh_l, bit * oh_r for every node, mapped to the node's bit.
            let mut x = a.sub(&b);
            let mut map: Vec<u32> = (0..(t * half) as u32).collect();
            for (r, oh) in ohs.iter().enumerate() {
                for i in 0..half {
                    let bi = (r * half + i) as u32;
                    for side in [2 * i, 2 * i + 1] {
                        x.extend(&oh[side]);
                        map.extend(std::iter::repeat(bi).take(oh[side].len()));
                    }
                }
            }
            let prod = p.mul_map_r(&x, &bit, &map);
            let mut off = t * half;
            let mut nvals = Vec::with_capacity(t);
            let mut nohs = Vec::with_capacity(t);
            for r in 0..t {
                let mut nv = Aw::<R>::default();
                let mut no = Vec::with_capacity(nodes.len().div_ceil(2));
                for i in 0..half {
                    let j = r * half + i;
                    // winner value b + bit (a - b)
                    nv.extend(&b.range(j..j + 1).add(&prod.range(j..j + 1)));
                    let (ll, rl) = (ohs[r][2 * i].len(), ohs[r][2 * i + 1].len());
                    let bl = prod.range(off..off + ll);
                    off += ll;
                    let br = prod.range(off..off + rl);
                    off += rl;
                    // [bit oh_l, oh_r - bit oh_r]
                    let mut oh = bl;
                    oh.extend(&ohs[r][2 * i + 1].sub(&br));
                    no.push(oh);
                }
                if nodes.len() % 2 == 1 {
                    let last = nodes.len() - 1;
                    nv.extend(&vals[r].range(last..last + 1));
                    no.push(ohs[r][last].clone());
                }
                nvals.push(nv);
                nohs.push(no);
            }
            let mut nn: Vec<Node> = (0..half).map(|i| Node { lo: nodes[2 * i].lo, hi: nodes[2 * i + 1].hi }).collect();
            if nodes.len() % 2 == 1 {
                nn.push(nodes[nodes.len() - 1].clone());
            }
            nodes = nn;
            vals = nvals;
            ohs = nohs;
        }
        assert_eq!((nodes[0].lo, nodes[0].hi), (0, e));
        let bigf = ri::<R>(big as i128);
        for r in 0..t {
            let oh = &ohs[r][0];
            assert_eq!(oh.len(), e);
            for j in 0..e {
                out.v[(r * k + round) * e + j] = oh.v[j];
                out.m[(r * k + round) * e + j] = oh.m[j];
            }
            // lower the selected score by `big`
            for j in 0..e {
                cur.v[r * e + j] = R::sub(cur.v[r * e + j], R::mul(bigf, oh.v[j]));
                cur.m[r * e + j] = <R as super::mpc::ring::AuthRing>::mac_sub(cur.m[r * e + j], <R as super::mpc::ring::AuthRing>::mac_scale(bigf, oh.m[j]));
            }
        }
    }
    out
}
