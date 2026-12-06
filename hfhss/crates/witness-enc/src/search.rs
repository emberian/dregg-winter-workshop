//! The decryption search (Praxis, Section 5.2): the integer `t` of least absolute value with
//! `t Psi = Lambda'` and `|t| <= bound`, by baby steps and giant steps outward from zero.
//!
//! Elements of `G_T` are compared by sign class: `G_T` lies in the norm-one subgroup of
//! `F_{p^12} = F_{p^6}[w]`, where the inverse is the conjugate, so the `F_{p^6}` part `c0`
//! names `{V, -V}`. One table of baby steps `b Psi`, `0 <= b < bb`, then serves `+b` and `-b`.
//! The table stores 64-bit fingerprints of the names; every fingerprint match is checked by a
//! full scalar multiplication, so a fingerprint collision costs time, never a wrong answer.

use ark_bn254::{Bn254, Fr};
use ark_ec::pairing::PairingOutput;
use ark_ff::{CyclotomicMultSubgroup, Zero};
use rayon::prelude::*;
use std::sync::Mutex;
use std::sync::atomic::{AtomicU64, Ordering};

pub type Gt = PairingOutput<Bn254>;

pub fn signed(t: i128) -> Fr {
    let m = Fr::from(t.unsigned_abs());
    if t < 0 {
        -m
    } else {
        m
    }
}

/// Fast cyclotomic scalar multiplication `[k]_T` in `G_T` using Granger–Scott cyclotomic squarings
/// and cheap conjugation for negative exponents.
#[inline]
fn gt_mul_u128(base: &Gt, k: u128) -> Gt {
    if k == 0 || base.is_zero() {
        return Gt::zero();
    }
    if k == 1 {
        return *base;
    }
    let limbs = [k as u64, (k >> 64) as u64];
    let len = if limbs[1] == 0 { 1 } else { 2 };
    PairingOutput(base.0.cyclotomic_exp(&limbs[..len]))
}

#[inline]
fn gt_mul_signed(base: &Gt, t: i128) -> Gt {
    let mut v = gt_mul_u128(base, t.unsigned_abs());
    if t < 0 {
        v.0.cyclotomic_inverse_in_place();
    }
    v
}

/// A 64-bit fingerprint of the sign class of `v`: two limbs of its `F_{p^6}` part, in the
/// field's internal (Montgomery) representation, which is canonical.
pub fn fingerprint(v: &Gt) -> u64 {
    let c0 = &v.0.c0;
    let a = c0.c0.c0.0 .0[0];
    let b = c0.c1.c1.0 .0[1];
    a ^ b.rotate_left(29)
}

/// Statistics of one search.
#[derive(Clone, Debug, Default)]
pub struct SearchStats {
    pub baby_steps: u64,
    pub giant_steps: u64,
    pub full_checks: u64,
}

/// Giant positions `j` in the first round of [`search_capped`]; each later round doubles.
const FIRST_ROUND: i128 = 2048;

/// Default baby-step count for an expected `|t|` of about `spread`, capped by memory.
pub fn baby_steps_for(spread: f64, max_table_bytes: usize) -> usize {
    let ideal = spread.max(1.0).sqrt().ceil() as usize;
    ideal.clamp(1, (max_table_bytes / 16).max(1)).min(u32::MAX as usize)
}

/// Find `t` with `t base = target` and `|t| <= bound`. As `base` has prime order `q > 2 bound`,
/// at most one such `t` exists. Giant steps run outward from zero in rounds of growing width,
/// split across threads; each round finishes before the next starts.
pub fn search(base: Gt, target: Gt, bound: u128, babies: usize) -> (Option<i128>, SearchStats) {
    search_capped(base, target, bound, babies, None)
}

/// [`search`] that gives up after `max_giant` giant steps, rounded up to whole `j` (both signs;
/// the paper's capped search, Section 5.2). A cap below what `bound` needs can miss a `t` that
/// exists.
///
/// The result and the statistics do not depend on thread count or scheduling. The windows
/// `j stride + [-(bb - 1), bb - 1]` tile the integers, so the `t` lies under exactly one giant
/// position `(sign, j)`. Workers publish the least `j` with a hit and skip only positions above
/// it, so every position at or below the final `j` is searched in full. The statistics count
/// those positions (`giant_steps`) and the full checks made at them (`full_checks`), not the
/// work a worker did past the hit before it saw the hit.
pub fn search_capped(base: Gt, target: Gt, bound: u128, babies: usize, max_giant: Option<u64>) -> (Option<i128>, SearchStats) {
    let mut st = SearchStats::default();
    if base.is_zero() {
        return (if target.is_zero() { Some(0) } else { None }, st);
    }
    let babies = babies.max(1);
    // Baby table: `(fingerprint, index)`, sorted.
    // Every `k in 1..babies` is uniquely `m * 2^j` (`m` odd): step odd `m` by `base2 = [2]base`
    // (`babies / 2` `Fq12::mul`s) and generate `2m, 4m, ...` via `cyclotomic_square_in_place`
    // (~4.5x cheaper than `Fq12::mul`), halving `Fq12` multiplications with zero extra memory.
    let mut base2 = base;
    base2.0.cyclotomic_square_in_place();
    let num_odds = babies / 2;
    const ODD_CHUNK: usize = 1 << 12;
    let odd_chunks = num_odds.div_ceil(ODD_CHUNK);
    let parts: Vec<Vec<(u64, u32)>> = (0..odd_chunks)
        .into_par_iter()
        .map(|ci| {
            let o_lo = ci * ODD_CHUNK;
            let o_hi = (o_lo + ODD_CHUNK).min(num_odds);
            let mut local = Vec::with_capacity((o_hi - o_lo) * 2 + 1);
            if ci == 0 {
                local.push((fingerprint(&Gt::zero()), 0u32));
            }
            let first_odd = 2 * o_lo + 1;
            let mut v_odd = gt_mul_u128(&base, first_odd as u128);
            for oi in o_lo..o_hi {
                let m = 2 * oi + 1;
                local.push((fingerprint(&v_odd), m as u32));
                let mut idx = m << 1;
                if idx < babies {
                    let mut v_dbl = v_odd;
                    while idx < babies {
                        v_dbl.0.cyclotomic_square_in_place();
                        local.push((fingerprint(&v_dbl), idx as u32));
                        idx <<= 1;
                    }
                }
                if oi + 1 < o_hi {
                    v_odd += base2;
                }
            }
            local
        })
        .collect();
    let mut table: Vec<(u64, u32)> = if parts.is_empty() {
        vec![(fingerprint(&Gt::zero()), 0u32)]
    } else {
        let mut flat = Vec::with_capacity(babies);
        for part in parts {
            flat.extend_from_slice(&part);
        }
        flat
    };
    debug_assert_eq!(table.len(), babies);
    table.par_sort_unstable();
    // 16-bit top-prefix bucket directory (256 KiB) for large baby tables: shrinks giant-step lookup
    // from `log2(babies)` random DRAM probes to 1-2 cache lines.
    const PREFIX_BITS: usize = 16;
    const PREFIX_BUCKETS: usize = 1 << PREFIX_BITS;
    let prefix_index: Option<Vec<u32>> = if babies >= 4096 {
        let mut off = vec![0u32; PREFIX_BUCKETS + 1];
        for &(fp, _) in &table {
            off[((fp >> (64 - PREFIX_BITS)) as usize) + 1] += 1;
        }
        for i in 1..=PREFIX_BUCKETS {
            off[i] += off[i - 1];
        }
        Some(off)
    } else {
        None
    };

    st.baby_steps = babies as u64;
    let stride = (2 * babies - 1) as i128;
    let rounds = (bound as i128 / stride) + 1;
    // Giant positions `(sign, j)` with `0 <= j < end`; `(-1, 0)` repeats `(+1, 0)` and is skipped.
    let positions = |end: i128| (2 * end - 1).max(0) as u64;
    let best_j = AtomicU64::new(u64::MAX);
    let hit: Mutex<Option<i128>> = Mutex::new(None);
    // `(j, full checks at j)` for every position that made a check.
    let checks: Mutex<Vec<(i128, u64)>> = Mutex::new(Vec::new());
    // The least `end` with `positions(end) >= m`.
    let limit = max_giant.map_or(rounds + 1, |m| (rounds + 1).min((m as i128 + 2) / 2));
    let threads = rayon::current_num_threads().max(1) as i128;
    // Precompute `giant` and `-giant` once outside the parallel rounds loop.
    let giant_pos = gt_mul_u128(&base, stride as u128);
    let mut giant_neg = giant_pos;
    giant_neg.0.cyclotomic_inverse_in_place();

    // Rounds of growing width over |j|: all of a round is searched before the next. The widths
    // do not depend on `threads`, so neither does where a capped search stops.
    let mut lo: i128 = 0;
    let mut width: i128 = FIRST_ROUND;
    while lo < limit && best_j.load(Ordering::Acquire) == u64::MAX {
        let hi = (lo + width).min(limit);
        let per = ((hi - lo) + threads - 1) / threads;
        (0..threads).into_par_iter().for_each(|th| {
            let a = lo + th * per;
            let b = (a + per).min(hi);
            if a >= b {
                return;
            }
            for (sign, step) in [(1i128, giant_neg), (-1i128, giant_pos)] {
                if sign == -1 && a == 0 && b == 1 {
                    continue;
                }
                let mut cur = target - gt_mul_signed(&base, sign * a * stride);
                for j in a..b {
                    if j as u64 > best_j.load(Ordering::Acquire) {
                        break;
                    }
                    if !(sign == -1 && j == 0) {
                        let mut made = 0u64;
                        let fp = fingerprint(&cur);
                        let (lo_idx, hi_idx) = match &prefix_index {
                            Some(off) => {
                                let bkt = (fp >> (64 - PREFIX_BITS)) as usize;
                                (off[bkt] as usize, off[bkt + 1] as usize)
                            }
                            None => (0, table.len()),
                        };
                        let slice = &table[lo_idx..hi_idx];
                        let s = slice.partition_point(|e| e.0 < fp);
                        for e in slice[s..].iter().take_while(|e| e.0 == fp) {
                            for t in [sign * j * stride + e.1 as i128, sign * j * stride - e.1 as i128] {
                                if t.unsigned_abs() > bound {
                                    continue;
                                }
                                made += 1;
                                if gt_mul_signed(&base, t) == target {
                                    *hit.lock().unwrap() = Some(t);
                                    best_j.fetch_min(j as u64, Ordering::AcqRel);
                                }
                            }
                        }
                        if made > 0 {
                            checks.lock().unwrap().push((j, made));
                        }
                    }
                    cur += step;
                }
            }
        });
        lo = hi;
        width *= 2;
    }
    let end = match best_j.into_inner() {
        u64::MAX => lo,
        j => j as i128 + 1,
    };
    st.giant_steps = positions(end);
    st.full_checks = checks.into_inner().unwrap().iter().filter(|&&(j, _)| j < end).map(|&(_, n)| n).sum();
    (hit.into_inner().unwrap(), st)
}

/// Bytes of a compressed `G_T` element.
pub fn gt_bytes(v: &Gt) -> Vec<u8> {
    use ark_serialize::CanonicalSerialize;
    let mut b = Vec::with_capacity(384);
    v.serialize_compressed(&mut b).expect("serialize G_T");
    b
}

#[cfg(test)]
mod tests {
    use super::*;
    use ark_ec::PrimeGroup;

    #[test]
    fn finds_every_small_integer_and_refuses_outside_the_bound() {
        let g = Gt::generator();
        for t in -40i128..=40 {
            let (r, _) = search(g, g * signed(t), 40, 3);
            assert_eq!(r, Some(t), "t = {t}");
        }
        assert_eq!(search(g, g * signed(41), 40, 3).0, None);
        assert_eq!(search(g, g * signed(-41), 40, 3).0, None);
    }

    #[test]
    fn result_and_stats_do_not_depend_on_the_thread_count() {
        let g = Gt::generator();
        let run = |threads: usize, t: i128, cap: Option<u64>| {
            let pool = rayon::ThreadPoolBuilder::new().num_threads(threads).build().unwrap();
            let (r, st) = pool.install(|| search_capped(g, g * signed(t), 4000, 4, cap));
            (r, st.baby_steps, st.giant_steps, st.full_checks)
        };
        for (t, cap) in [(0, None), (5, None), (-6, None), (1000, None), (-3999, None), (4001, None), (-2500, Some(300))] {
            let want = run(1, t, cap);
            for threads in [2, 3, 8] {
                assert_eq!(run(threads, t, cap), want, "t = {t}, threads = {threads}");
            }
            if t.abs() <= 4000 && cap.is_none() {
                assert_eq!(want.0, Some(t));
            }
        }
    }
}
