//! Exact comparison and top-k selection on authenticated shares, from the verified gates of
//! `bonsai27b_full_layer0_3proc/vgates.rs` (bit-dealt truncation, bit-dealt spline, Beaver products).
//!
//! ## Exact integer tables
//! A verified spline reads one of two adjacent buckets (the "window cases" of `VecSplineTable::sup_error`), and a
//! corrupt key dealer can make it evaluate the point one tick below its input (`vgates.rs`, "Bit-dealt spline").
//! [`int_table`] makes every bucket one tick wide (`frac_bits = 0`, degree 1, `Q0` output) with `c0[b] = f(y_b)` and
//! `c1[b] = f(y_b) - f(y_b - 1)`: the first window case reads `c0[b] = f(y_b)`, the second reads bucket `b + 1` at
//! offset `-1`, `c0[b + 1] - c1[b + 1] = f(y_b)`. So the gate returns exactly `f(y)` or `f(y - 1)` (the dealer's
//! one-tick shift) for an integer input `y` in the table's window, as an integer, with no truncation.
//!
//! ## Exact strict comparison ([`greater`])
//! For integer scores `a`, `b`, `delta = 2 (a - b) + tie` with `tie = +1` when `a` wins ties and `-1` otherwise is odd,
//! and `[delta > 0]` is the strict order "`a` beats `b`". Domain: `|delta| <= CMP_DELTA_MAX = 2^20 - 2^10`. Two levels:
//! 1. `y = trunc_v(delta, VB, S)` is `round(delta / 2^S) + e`, `e in {0, 1}` (`e = -1` needs `2^S | delta + 2^(S-1)`,
//!    impossible for odd `delta`); the spline reads `y_obs in {y, y - 1}`, so `y_obs - round(delta / 2^S) in {-1, 0, 1}`.
//!    `y_obs >= 2` gives `round >= 1`, `delta > 0`; `y_obs <= -3` gives `round <= -2`, `delta < 0`; in between,
//!    `|round| <= 3`, so `|delta| <= 3.5 2^S = 1792`, inside a one-tick table.
//! 2. `delta_2 = [-2 <= y_obs <= 1] delta` (a Beaver product) is always in that table's window, and the table
//!    `[v >= 0]` read at `delta_2` or `delta_2 - 1` is the sign of the odd `delta_2` either way.
//!
//! On the domain `|round(delta / 2^S)| <= 2046`, so `y` and `y - 1` stay in `[-2047, 2047]`, inside the tables'
//! `[-2048, 2048)`: the one-tick read never wraps to the other end of the ring (at `y = -2048` it would read
//! `f(2047)`). `[a beats b] = [y_obs >= 2] + [-2 <= y_obs <= 1] [delta_2 >= 0]` is then exact (0 or 1) for every mask
//! and every dealer deviation the gates' own checks let through. The caller proves the domain from public bounds
//! ([`super::moe::route`]).
//!
//! ## Top-k ([`topk_tournament`])
//! `k` rounds of a knockout tree over the `E` scores of each token: at each node the left child (lower expert indices)
//! wins ties, the winner's value is `b + [a beats b] (a - b)` and its one-hot is `[a beats b] oh_l ++ (1 - [a beats b])
//! oh_r`. The root's one-hot is the round's selection, one row of the secret `k x E` one-hot `O`; the selected score
//! is then lowered by `BIG` (local), below every unselected score. The order is the strict total order "higher score,
//! then lower index", so the `k` rows select `k` distinct experts, exactly the cleartext top-k under that order.
//! Per round: `E - 1` comparisons in `ceil(log2 E)` levels.

use super::mpc::{fp_from_i128, Au, Party, SplineSpec};
use dark_nonlin::field61::{fp61_mul, fp61_sub};
use dark_nonlin::vec_spline3pc::VecSplineTable;

/// Total width of an [`int_table`] (`2^12` one-tick buckets).
pub const INT_TABLE_WIDTH: i64 = 4096;
/// [`greater`]'s first truncation shift.
pub const CMP_S: u32 = 9;
/// [`greater`]'s truncation input bound: `|delta| < 2^CMP_VB`.
pub const CMP_VB: u32 = 20;
/// [`greater`]'s domain: `|delta| <= CMP_DELTA_MAX` keeps the one-tick read off the ring's wrap (module doc).
pub const CMP_DELTA_MAX: i64 = (1 << CMP_VB) - (1 << 10);

fn fp_i(v: i64) -> u64 {
    fp_from_i128(v as i128)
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

/// Exact `[a_i beats b_i]` for integer-valued authenticated `a`, `b` with `|2 (a - b)| + 1 <= CMP_DELTA_MAX`; `a_wins_tie[i]`
/// decides equal values (module doc). Output pair-held, values exactly 0 or 1.
pub fn greater(p: &mut Party, tabs: &CmpTables, a: &Au, b: &Au, a_wins_tie: &[bool]) -> Au {
    let n = a.len();
    assert!(b.len() == n && a_wins_tie.len() == n);
    if n == 0 {
        return Au::zeros(0);
    }
    // delta = 2 (a - b) +- 1
    let two = 2u64;
    let dv: Vec<u64> = (0..n).map(|i| fp61_mul(two, fp61_sub(a.v[i], b.v[i]))).collect();
    let dm: Vec<u64> = (0..n).map(|i| fp61_mul(two, fp61_sub(a.m[i], b.m[i]))).collect();
    let mut delta = Au { v: dv, m: dm };
    let tie: Vec<u64> = a_wins_tie.iter().map(|&w| if w { 1 } else { fp_i(-1) }).collect();
    delta = p.add_public_vec(&delta, &tie);
    let y = p.trunc_v(&delta, CMP_VB, CMP_S, true, None);
    let mut yy = y.clone();
    yy.extend(&y);
    let tab_of: Vec<u16> = (0..2 * n).map(|i| (i >= n) as u16).collect();
    let spec = SplineSpec { tables: &tabs.level, tab_of: Some(&tab_of), in_frac: 0, val_bits: CMP_VB - CMP_S + 1 };
    let gi = p.spline_v(&spec, &yy);
    let (ge, inner) = (gi.range(0..n), gi.range(n..2 * n));
    let d2 = p.mul(&inner, &delta);
    let sspec = SplineSpec { tables: &tabs.sign, tab_of: None, in_frac: 0, val_bits: 11 };
    let s = p.spline_v(&sspec, &d2);
    let tail = p.mul(&inner, &s);
    ge.add(&tail)
}

/// `x - c y` elementwise for a public `c`.
fn sub_scaled(x: &Au, y: &Au, c: u64) -> Au {
    Au {
        v: x.v.iter().zip(&y.v).map(|(&a, &b)| fp61_sub(a, fp61_mul(c, b))).collect(),
        m: x.m.iter().zip(&y.m).map(|(&a, &b)| fp61_sub(a, fp61_mul(c, b))).collect(),
    }
}

/// One node of the knockout tree: index of its value in the level's value vector, and the leaf range it covers.
#[derive(Clone)]
struct Node {
    lo: usize,
    hi: usize,
}

/// Top-`k` of each token's `e` integer scores (`c`, `t x e` row-major, every pairwise difference within
/// [`greater`]'s bound after lowering by `big`). Returns the one-hot `O` (`t x k x e`, row `i` the `i`-th selected
/// expert), exactly 0/1. `big` must exceed the largest score minus the smallest.
pub fn topk_tournament(p: &mut Party, tabs: &CmpTables, c: &Au, t: usize, e: usize, k: usize, big: i64) -> Au {
    assert_eq!(c.len(), t * e);
    assert!(k >= 1 && k <= e);
    let mut cur = c.clone();
    let mut out = Au { v: vec![0; t * k * e], m: vec![0; t * k * e] };
    for round in 0..k {
        // Per token: the level's values (Au rows) and one-hots (each over its node's leaf range).
        let mut vals: Vec<Au> = (0..t).map(|r| cur.range(r * e..(r + 1) * e)).collect();
        // A leaf's one-hot is the public constant 1 over its single slot.
        let one = p.add_const(&Au::zeros(1), 1);
        let mut ohs: Vec<Vec<Au>> = (0..t).map(|_| vec![one.clone(); e]).collect();
        let mut nodes: Vec<Node> = (0..e).map(|i| Node { lo: i, hi: i + 1 }).collect();
        while nodes.len() > 1 {
            let half = nodes.len() / 2;
            // Batch every comparison of this level over all tokens.
            let (mut a, mut b) = (Au::default(), Au::default());
            for v in &vals {
                a.extend(&v.gather(&(0..half).map(|i| 2 * i).collect::<Vec<_>>()));
                b.extend(&v.gather(&(0..half).map(|i| 2 * i + 1).collect::<Vec<_>>()));
            }
            let wins = vec![true; t * half];
            let bit = greater(p, tabs, &a, &b, &wins);
            // One Beaver call: bit * (a - b), bit * oh_l, bit * oh_r for every node, mapped to the node's bit.
            let mut x = Au { v: a.v.iter().zip(&b.v).map(|(&u, &w)| fp61_sub(u, w)).collect(), m: a.m.iter().zip(&b.m).map(|(&u, &w)| fp61_sub(u, w)).collect() };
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
            let prod = p.mul_map(&x, &bit, &map);
            let mut off = t * half;
            let mut nvals = Vec::with_capacity(t);
            let mut nohs = Vec::with_capacity(t);
            for r in 0..t {
                let mut nv = Au::default();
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
                    oh.extend(&sub_scaled(&ohs[r][2 * i + 1], &br, 1));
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
        let bigf = fp_i(big);
        for r in 0..t {
            let oh = &ohs[r][0];
            assert_eq!(oh.len(), e);
            for j in 0..e {
                out.v[(r * k + round) * e + j] = oh.v[j];
                out.m[(r * k + round) * e + j] = oh.m[j];
            }
            // lower the selected score by `big`
            for j in 0..e {
                cur.v[r * e + j] = fp61_sub(cur.v[r * e + j], fp61_mul(bigf, oh.v[j]));
                cur.m[r * e + j] = fp61_sub(cur.m[r * e + j], fp61_mul(bigf, oh.m[j]));
            }
        }
    }
    out
}
