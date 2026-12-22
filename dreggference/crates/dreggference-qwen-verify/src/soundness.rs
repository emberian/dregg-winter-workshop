// SPDX-License-Identifier: AGPL-3.0-or-later
//! The soundness ledger at the only dimensions the verifier accepts, in thousandths of a bit. The
//! same arithmetic is evaluated by the Lean kernel in `dsig-v2/lean-real/DsigReal/Qwen24lLedger.lean`.

#[allow(unused_imports)]
use crate::par::*;
use crate::whir::{ONLINE_WHIR_STAGES, PUBLIC_WEIGHT_WHIR_STAGES};
use alloc::vec::Vec;

pub type MilliBits = i64;

/// `floor(1000 * log2(P^{10} - P)) = 309_068` (`2^{309068} < (P^{10} - P)^{1000} < P^{10000} < 2^{309069}`).
pub const FIELD_MILLIBITS: MilliBits = 309_068;

/// `8000 * 50 = 400_000` millibits (`400`-bit `cSHAKE256` Merkle digests).
pub const DIGEST_MILLIBITS: MilliBits = 400_000;

/// `ceil(1000 * log2(320))` (`[CDHZ25]` Theorems A.1 & 6.9).
pub const QROM_RBR_CONST: MilliBits = 8_322;

/// `ceil(1000 * log2(6380))` (`[CDHZ25]` Theorems 11.3 & 8.3 + 512-bit transcript chain).
pub const QROM_MERKLE_CONST: MilliBits = 12_640;

/// Round-offset & verifier-query slack for `t >= 2^{24}`, `k < 512`, `q_V + k <= 32_768`.
pub const QROM_ROUND_SLACK: MilliBits = 23;

pub const STAGE_LIST_CAP: u128 = 16_384;

pub fn log2_lo(x: u128) -> MilliBits {
    assert!(x > 0);
    let lz = x.leading_zeros();
    let exponent = (127 - lz) as i64;
    let mut y = (x << lz) >> 64;
    let mut frac = 0i64;
    for bit in (0..24).rev() {
        y = (y * y) >> 63;
        if y >= 1u128 << 64 {
            y >>= 1;
            frac |= 1 << bit;
        }
    }
    exponent * 1000 + (frac * 1000) / (1 << 24)
}

pub fn log2_hi(x: u128) -> MilliBits {
    if x.is_power_of_two() {
        log2_lo(x)
    } else {
        log2_lo(x) + 2
    }
}

pub fn log2_one_plus(d: MilliBits) -> MilliBits {
    const EIGHTHS: [i64; 8] = [1000, 918, 841, 772, 708, 649, 595, 546];
    assert!(d >= 0);
    let steps = d / 125;
    let shift = steps / 8;
    if shift >= 40 {
        return 1;
    }
    (((1443 * EIGHTHS[(steps % 8) as usize] + 999) / 1000) >> shift).min(999) + 1
}

pub fn sum_bits(a: MilliBits, b: MilliBits) -> MilliBits {
    a.min(b) - log2_one_plus((a - b).abs())
}

pub fn query_bits_without_replacement(
    n: u128,
    agreement: u128,
    queries: usize,
) -> Option<MilliBits> {
    if agreement < queries as u128 {
        return None;
    }
    assert!(agreement <= n);
    let mut mantissa = 1u128 << 64;
    let mut exponent = 0i64;
    for i in 0..queries as u128 {
        mantissa = (mantissa * (agreement - i)).div_ceil(n - i);
        while mantissa < 1u128 << 63 {
            mantissa *= 2;
            exponent += 1;
        }
    }
    Some(exponent * 1000 + 64_000 - log2_hi(mantissa))
}

pub fn query_bits_maclaurin(n: u128, agreement: u128, queries: usize) -> MilliBits {
    assert!(agreement <= n && n > 0);
    let mut mantissa = 1u128 << 64;
    let mut exponent = 0i64;
    for _ in 0..queries {
        mantissa = (mantissa * agreement).div_ceil(n);
        while mantissa < 1u128 << 63 {
            mantissa *= 2;
            exponent += 1;
        }
    }
    exponent * 1000 + 64_000 - log2_hi(mantissa)
}

pub fn johnson_list(n: u128, agree: u128, d: u128) -> Option<u128> {
    let den = (agree * agree).checked_sub(n * d).filter(|&v| v > 0)?;
    Some(n * agree.checked_sub(d)? / den)
}

pub fn interpolation_margin_o1(
    n: u128,
    d: u128,
    a: u128,
    m: u128,
    big_d: u128,
) -> Option<(u128, i128)> {
    let big_m = big_d.min((m * a).checked_sub(big_d + 1)? / d);
    if big_m == 0 {
        return None;
    }
    let cap_a = (m * a - big_d) as i128;
    let cap_b = (big_d + 1) as i128;
    let mm = big_m as i128;
    let dd = d as i128;
    let sum1 = mm * (mm + 1) / 2;
    let sum2 = mm * (mm + 1) * (2 * mm + 1) / 6;
    let lhs = cap_a * cap_b * (mm + 1) - (cap_a + dd * cap_b) * sum1 + dd * sum2;

    let ss = big_m.min(m - 1) as i128;
    let m_i = m as i128;
    let s_sum1 = ss * (ss + 1) / 2;
    let s_sum2 = ss * (ss + 1) * (2 * ss + 1) / 6;
    let rhs = (n as i128) * (m_i * cap_b * (ss + 1) - (m_i + cap_b) * s_sum1 + s_sum2);
    Some((big_m, lhs - rhs))
}

fn interpolation_witness(n: u128, d: u128, a: u128, m: u128) -> Option<(u128, u128)> {
    let margin =
        |big_d: u128| interpolation_margin_o1(n, d, a, m, big_d).map_or(i128::MIN, |v| v.1);
    let (mut lo, mut hi) = (
        1u128,
        ((2 * m + 1) * (2 * m + 1) * n).div_ceil(12 * d).max(2),
    );
    while hi - lo > 2 {
        let third = (hi - lo) / 3;
        let (left, right) = (lo + third, hi - third);
        if margin(left) < margin(right) {
            lo = left + 1;
        } else {
            hi = right - 1;
        }
    }
    let peak = (lo..=hi).max_by_key(|&v| margin(v))?;
    if margin(peak) <= 0 {
        return None;
    }
    let (mut lo, mut hi) = (1u128, peak);
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if margin(mid) > 0 {
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }
    interpolation_margin_o1(n, d, a, m, lo)
        .filter(|&(_, mg)| mg > 0)
        .map(|(bm, _)| (lo, bm))
}

fn affine_fold_numerator(n: u128, d: u128, a: u128) -> Option<u128> {
    let b = a.checked_sub(1)?;
    let list = johnson_list(n, b, d + 1)?;
    let list0 = johnson_list(n, b, d)?;
    let mut m = 1u128;
    while m <= 1024 {
        if let Some((big_d, big_m)) = interpolation_witness(n, d, a, m) {
            let nonpersistent = (2 * log2_hi(big_d))
                .max(2000 + 2 * log2_hi(d) + 2 * log2_hi(big_m) + 3 * log2_hi(big_d))
                + 1000
                + 2 * log2_hi(n);
            if nonpersistent < FIELD_MILLIBITS {
                return Some(list + 2 * list0 + 1);
            }
        }
        m *= 2;
    }
    None
}

fn stage_lists(fibers: u128, blowup: u128, folds: u32, a: u128) -> Option<u128> {
    let mut worst = 0u128;
    for level in 0..folds {
        let scale = 1u128 << level;
        let n = fibers * scale;
        worst = worst.max(affine_fold_numerator(n, n / blowup + 2, a * scale)?);
    }
    (u128::from(folds) * worst + 1 < STAGE_LIST_CAP).then_some(worst)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WhirStageSoundnessBound {
    pub blowup: usize,
    pub step_vars: usize,
    pub queries: usize,
    pub fibers: u128,
    pub agreement: u128,
    pub word_list: u128,
    pub list: u128,
    pub query_bits: MilliBits,
    pub fold_bits: MilliBits,
}

pub fn compute_whir_stage_bound(
    blowup: usize,
    step_vars: usize,
    queries: usize,
    rem_after: usize,
    agreement_override: Option<u128>,
) -> Option<WhirStageSoundnessBound> {
    let fibers = (blowup as u128) << rem_after;
    let folds = step_vars as u32;
    let top = fibers.checked_sub(u128::from(folds))?;
    let a = match agreement_override {
        Some(ov) => ov.min(top),
        None => {
            stage_lists(fibers, blowup as u128, folds, top)?;
            let (mut lo, mut hi) = (1u128, top);
            while lo < hi {
                let mid = lo + (hi - lo) / 2;
                if stage_lists(fibers, blowup as u128, folds, mid).is_some() {
                    hi = mid;
                } else {
                    lo = mid + 1;
                }
            }
            lo
        }
    };
    let list = stage_lists(fibers, blowup as u128, folds, a)?;
    let points = fibers << folds;
    let word_list = johnson_list(points, a << folds, points / (blowup as u128) + 2)?;
    let qb_fib = query_bits_without_replacement(
        fibers,
        a + u128::from(folds),
        queries.min(fibers as usize),
    )?;
    let qb_mac = query_bits_maclaurin(points, (a + u128::from(folds)) << folds, queries);
    Some(WhirStageSoundnessBound {
        blowup,
        step_vars,
        queries,
        fibers,
        agreement: a,
        word_list,
        list,
        query_bits: qb_fib.min(qb_mac),
        fold_bits: FIELD_MILLIBITS - log2_hi(list),
    })
}

pub fn mask_line_bad_challenges(blowup: usize, rem: usize, m: u128) -> (u128, u128) {
    let fibers = (blowup as u128) << rem;
    let k = (1u128 << rem) + 2;
    let big_d = k - 1;
    let covers = |a: u128| (2 * m * a) * (2 * m * a) >= (2 * m + 1) * (2 * m + 1) * fibers * k;
    let (mut lo, mut hi) = (1u128, fibers);
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if covers(mid) {
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }
    let cube = (2 * m + 1) * (2 * m + 1) * (2 * m + 1);
    let b_cf = (cube * fibers * fibers).div_ceil(3 * big_d);
    (lo, b_cf)
}

pub fn compute_whir_cascade_soundness(
    log_cells: usize,
    num_claims: usize,
    front_sc_rounds: usize,
    specs: &[(usize, usize, usize)],
) -> (
    MilliBits,
    MilliBits,
    u128,
    MilliBits,
    Vec<WhirStageSoundnessBound>,
) {
    let mut rem = log_cells;
    let mut base = Vec::with_capacity(specs.len());
    for &(b, s, q) in specs {
        rem -= s;
        base.push(compute_whir_stage_bound(b, s, q, rem, None).expect("valid WHIR stage"));
    }
    let (b0, s0, q0) = specs[0];
    let rem0 = log_cells - s0;

    (3..=512u128)
        .into_par_iter()
        .filter_map(|m| {
            let (thr, b_cf) = mask_line_bad_challenges(b0, rem0, m);
            let mut stages = base.clone();
            if thr > base[0].agreement {
                let st0 = compute_whir_stage_bound(b0, s0, q0, rem0, Some(thr))?;
                stages[0] = st0;
            }
            let pairs = johnson_list(stages[0].fibers, stages[0].agreement, (1u128 << rem0) + 1)
                .expect("Johnson pairs");
            let mask_bits = FIELD_MILLIBITS - log2_hi((b_cf + pairs).max(1));

            let mut events = Vec::with_capacity(4 + front_sc_rounds + stages.len() * 3);
            events.push(mask_bits);
            events
                .push(FIELD_MILLIBITS - log2_hi((num_claims.max(1) as u128) * stages[0].word_list));
            for _ in 0..front_sc_rounds {
                events.push(FIELD_MILLIBITS - log2_hi(2 * stages[0].word_list));
            }
            let mut r_cur = log_cells;
            for (i, st) in stages.iter().enumerate() {
                let deg = (1u128 << r_cur) + 2;
                let ood = (2 * (FIELD_MILLIBITS - log2_hi(deg)) + 1000 - 2 * log2_hi(st.word_list))
                    .min(FIELD_MILLIBITS - log2_hi(2 * st.word_list));
                events.push(ood);
                for _ in 0..st.step_vars {
                    events.push(st.fold_bits);
                }
                let mut q_b = st.query_bits - 1000;
                if let Some(next) = stages.get(i + 1) {
                    let batch_b =
                        FIELD_MILLIBITS - log2_hi((st.queries as u128 + 2) * next.word_list) - 1000;
                    q_b = q_b.min(batch_b);
                }
                events.push(q_b);
                r_cur -= st.step_vars;
            }

            let worst_round = *events.iter().min().unwrap();
            let union_bits = events[1..]
                .iter()
                .fold(events[0], |acc, &b| sum_bits(acc, b));
            Some((union_bits, worst_round, m, mask_bits, stages))
        })
        .max_by(|a, b| a.0.cmp(&b.0).then_with(|| b.2.cmp(&a.2)))
        .expect("feasible WHIR cascade soundness")
}

pub fn qrom_sum_bits(rbr_bits: MilliBits, log_t: MilliBits) -> MilliBits {
    sum_bits(
        rbr_bits - QROM_RBR_CONST - QROM_ROUND_SLACK - 2 * log_t,
        DIGEST_MILLIBITS - QROM_MERKLE_CONST - QROM_ROUND_SLACK - 3 * log_t,
    )
}

pub fn compute_qrom_work_bits(rbr_bits: MilliBits, rounds: usize) -> MilliBits {
    assert!(
        rounds < 512,
        "QROM_ROUND_SLACK requires k < 512, got {rounds}"
    );
    let rbr_term = (rbr_bits - QROM_RBR_CONST - QROM_ROUND_SLACK) / 2;
    let dig_term = (DIGEST_MILLIBITS - QROM_MERKLE_CONST - QROM_ROUND_SLACK) / 3;
    let (lo, hi) = (24_000, rbr_term.min(dig_term));
    assert!(qrom_sum_bits(rbr_bits, lo) >= 0 && hi >= lo);
    (lo..=hi)
        .rev()
        .find(|&w| qrom_sum_bits(rbr_bits, w) >= 0)
        .unwrap()
}

pub fn classical_sum_bits(rbr_bits: MilliBits, log_t: MilliBits) -> MilliBits {
    sum_bits(rbr_bits - log_t, DIGEST_MILLIBITS - 2_000 - 2 * log_t)
}

pub fn compute_classical_work_bits(rbr_bits: MilliBits) -> MilliBits {
    let hi = rbr_bits.min((DIGEST_MILLIBITS - 2_000) / 2);
    (0..=hi)
        .rev()
        .find(|&w| classical_sum_bits(rbr_bits, w) >= 0)
        .unwrap()
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Full24LSoundnessSummary {
    pub field_millibits: MilliBits,
    pub digest_millibits: MilliBits,
    pub total_interactive_rounds: usize,
    pub worst_round_rbr_bits: MilliBits,
    pub composed_union_rbr_bits: MilliBits,
    pub qrom_work_bits: MilliBits,
    pub qrom_work_bits_from_worst_round: MilliBits,
    pub classical_work_bits: MilliBits,
    pub d1b_union_rbr_bits: MilliBits,
    pub einsum_union_rbr_bits: MilliBits,
    pub pub_weight_whir_union_bits: MilliBits,
    pub pub_weight_mask_m: u128,
    pub pub_weight_mask_bits: MilliBits,
    pub online_whir_union_bits: MilliBits,
    pub online_mask_m: u128,
    pub online_mask_bits: MilliBits,
}

/// Deterministic integer-millibit Composed Soundness Calculator for `Full24LayerQwen35Receipt`:
/// charges every `D1b` tuple compression / pole / GKR round, every `BlindedEinSum` / linear weld
/// round, and both `PublicWeight` & `Online` Johnson-radius WHIR cascades.
pub fn compute_full_24l_composed_soundness(
    range_dims: &[(usize, usize)],
    lut_dims_and_cols: &[(usize, usize, usize)],
    einsum_round_counts: &[usize],
    num_weight_claims: usize,
    num_online_claims_total: usize,
    total_interactive_rounds: usize,
) -> Full24LSoundnessSummary {
    assert!(total_interactive_rounds < 512);

    // 1. Charge all `D1b` range & tuple-LUT rounds:
    let mut d1b_events: Vec<MilliBits> = Vec::new();
    for &(m_wit, m_tab) in range_dims {
        let poles = (1u128 << m_wit) + (1u128 << m_tab);
        d1b_events.push(FIELD_MILLIBITS - log2_hi(poles));
        for step in 0..=m_wit {
            d1b_events.push(FIELD_MILLIBITS); // `eta`
            for _ in 0..step {
                d1b_events.push(FIELD_MILLIBITS - log2_hi(3)); // cubic GKR round
            }
            d1b_events.push(FIELD_MILLIBITS); // `r_bit`
        }
    }
    for &(m_wit, m_tab, n_cols) in lut_dims_and_cols {
        let deg_c = (n_cols.saturating_sub(1).max(1)) as u128;
        let bad_beta = deg_c * (1u128 << m_tab) + deg_c * (1u128 << (2 * m_tab - 1));
        d1b_events.push(FIELD_MILLIBITS - log2_hi(bad_beta));
        let poles = (1u128 << m_wit) + (1u128 << m_tab);
        d1b_events.push(FIELD_MILLIBITS - log2_hi(poles));
        for step in 0..=m_wit {
            d1b_events.push(FIELD_MILLIBITS);
            for _ in 0..step {
                d1b_events.push(FIELD_MILLIBITS - log2_hi(3));
            }
            d1b_events.push(FIELD_MILLIBITS);
        }
    }
    let worst_d1b = *d1b_events.iter().min().unwrap();
    let d1b_union = d1b_events[1..]
        .iter()
        .fold(d1b_events[0], |acc, &b| sum_bits(acc, b));

    // 2. Charge all 64 `BlindedEinSum` checks + Schwartz-Zippel `z_*` + linear welds:
    let mut es_events: Vec<MilliBits> = Vec::new();
    for &m in einsum_round_counts {
        es_events.push(FIELD_MILLIBITS - log2_hi(28)); // initial `z_*` SZ check
        es_events.push(FIELD_MILLIBITS); // `rho`
        for _ in 0..m {
            es_events.push(FIELD_MILLIBITS - log2_hi(3)); // degree-3 sumcheck round
        }
    }
    // 18 direct linear welds + `pad_gam` (degree <= 22):
    for _ in 0..18 {
        es_events.push(FIELD_MILLIBITS - log2_hi(22));
    }
    let worst_es = *es_events.iter().min().unwrap();
    let einsum_union = es_events[1..]
        .iter()
        .fold(es_events[0], |acc, &b| sum_bits(acc, b));

    // 3. Charge `PublicWeightOpeningProof24L` (`mc = 22, mr = 9` -> `31` front rounds):
    let (pub_union, pub_worst, pub_m, pub_mask, _) =
        compute_whir_cascade_soundness(22, num_weight_claims, 9 + 22, &PUBLIC_WEIGHT_WHIR_STAGES);

    // 4. Charge `OnlineWhirBatchOpeningProofExt10` (`mc = 19, mr <= 7`, `4` matrices + `20` csc):
    let (onl_union, onl_worst, onl_m, onl_mask, _) = compute_whir_cascade_soundness(
        20,
        num_online_claims_total,
        (19 + 7) * 4 + 20,
        &ONLINE_WHIR_STAGES,
    );

    let worst_round_rbr_bits = worst_d1b.min(worst_es).min(pub_worst).min(onl_worst);
    let composed_union_rbr_bits = sum_bits(
        sum_bits(d1b_union, einsum_union),
        sum_bits(pub_union, onl_union),
    );
    let qrom_work_bits = compute_qrom_work_bits(composed_union_rbr_bits, total_interactive_rounds);
    let qrom_work_bits_from_worst_round =
        compute_qrom_work_bits(worst_round_rbr_bits, total_interactive_rounds);
    let classical_work_bits = compute_classical_work_bits(composed_union_rbr_bits);

    Full24LSoundnessSummary {
        field_millibits: FIELD_MILLIBITS,
        digest_millibits: DIGEST_MILLIBITS,
        total_interactive_rounds,
        worst_round_rbr_bits,
        composed_union_rbr_bits,
        qrom_work_bits,
        qrom_work_bits_from_worst_round,
        classical_work_bits,
        d1b_union_rbr_bits: d1b_union,
        einsum_union_rbr_bits: einsum_union,
        pub_weight_whir_union_bits: pub_union,
        pub_weight_mask_m: pub_m,
        pub_weight_mask_bits: pub_mask,
        online_whir_union_bits: onl_union,
        online_mask_m: onl_m,
        online_mask_bits: onl_mask,
    }
}

#[cfg(test)]
mod tests {
    use crate::receipt::canonical_full_24l_soundness_summary;

    /// `DsigReal.Qwen24lLedger.ledger`, in thousandths of a bit.
    #[test]
    fn ledger_equals_the_lean_theorem() {
        let s = canonical_full_24l_soundness_summary();
        assert_eq!(s.d1b_union_rbr_bits, 273_678);
        assert_eq!(s.einsum_union_rbr_bits, 296_434);
        assert_eq!(s.pub_weight_whir_union_bits, 267_931);
        assert_eq!(s.online_whir_union_bits, 270_550);
        assert_eq!(s.composed_union_rbr_bits, 267_652);
        assert_eq!(s.worst_round_rbr_bits, 269_202);
        assert_eq!(s.qrom_work_bits, 128_825);
        assert_eq!(s.classical_work_bits, 198_999);
        assert_eq!(s.total_interactive_rounds, 480);
    }
}
