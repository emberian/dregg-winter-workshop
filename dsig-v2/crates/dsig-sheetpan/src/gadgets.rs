//! High-throughput SIMD `RowBinExtRegion` gadgets for flat `SpineStep` recursive verification:
//! 1. Sum-check chains: degree-2 (`[c0, c2]`), Gruen (`[c1, c2]`), degree-3 Lagrange
//!    (`[p0, p2, p3]`) and degree-3 monomial (`[c0, c2, c3]`);
//! 2. [`SumcheckHighDegLayout`]: degree-8 (`bshout.prod`) and degree-9 (`SelfShout.prod`) Lagrange
//!    chains using zero-mul char-2 pair polynomials `q_m(r) = r^2 ^ r ^ C_m`;
//! 3. (the Keccak GKR verifier is [`crate::keccak_gkr`]);
//! 4. [`FinalMleLayout`]: 10-step binary-tree `final_mle` evaluation;
//! 5. [`Layer0BaseFoldLayout`] & [`Layer1BaseFoldLayout`]: the affine BaseFold
//!    `lo + (alpha + x + beta y)(lo + hi)` with the in-circuit Frobenius twiddle recurrence
//!    `(tw^2 ^ tw) * g0_inv[s] == tw_next` (which is also `y = f(x)`).

pub mod wrap_fiber;

use dsig_binfield::{BinExt, GF2_64};
use dsig_field::Field;

use crate::structured::{LaneRef, RowBinExtLin, RowBinExtRegion, RowBinExtTerm};

/// Compute `(s_tab[0..64], t_tab[0..5])` matching `RingFrobCoeffs::new(&pows)` directly via
/// Euler's trace-dual identities.
pub fn extract_ring_frob_factors(pows: &[BinExt; 320]) -> ([BinExt; 64], [BinExt; 5]) {
    let tab_x = dsig_binfield::pcs::dual_x_frob_tables();
    let tab_y = dsig_binfield::pcs::dual_y_frob_tables();
    let mut s_tab = [BinExt::ZERO; 64];
    for a in 0..64 {
        s_tab[a] = dsig_binfield::ext::dot_gf64(&pows[..64], &tab_x[a]);
    }
    let mut t_tab = [BinExt::ZERO; 5];
    for b in 0..5 {
        let mut acc = BinExt::ZERO;
        for v in 0..5 {
            if tab_y[b][v] != 0 {
                let mut m = tab_y[b][v];
                let mut g = BinExt::ZERO;
                while m != 0 {
                    let bit = m.trailing_zeros() as usize;
                    let mut p = BinExt::ONE;
                    for _ in 0..bit {
                        p = p.mul_y();
                    }
                    g ^= p;
                    m &= m - 1;
                }
                acc ^= pows[64 * v] * g;
            }
        }
        t_tab[b] = acc;
    }
    (s_tab, t_tab)
}

/// Compute exact subspace normalization constants `g0_inv[s] = (basis^{(s)}[0])^{-1}` matching
/// [`dsig_binfield::pcs::Subspaces::coset`], satisfying
/// `twiddle(s + 1, j) == (twiddle(s, 2 * j)^2 ^ twiddle(s, 2 * j)) * g0_inv[s + 1]`.
pub fn subspace_g0_invs(d: usize, max_steps: usize) -> Vec<GF2_64> {
    let mut basis: Vec<GF2_64> = (0..d).map(|i| GF2_64(1u64 << i)).collect();
    let mut invs = Vec::with_capacity(max_steps);
    for _ in 0..max_steps {
        let g0_inv = basis[0].inverse();
        invs.push(g0_inv);
        let tw: Vec<GF2_64> = basis[1..].iter().map(|&b| b * g0_inv).collect();
        basis = tw.iter().map(|&w| w.square() ^ w).collect();
    }
    invs
}

// ------------------------------------------------------------------------------------------------
// 1. SumcheckChainGadget (deg-2, Gruen, deg-3)
// ------------------------------------------------------------------------------------------------

/// Emit 2 `RowBinExtRow`s enforcing `count` chained degree-2 `[c0, c2]` sumcheck rounds.
///
/// Lane `l` holds: `0: claim, 1: c0, 2: c2, 3: r, 4: t = r * c2` (`slots 5, 6, 7` remain free!).
/// Writes `next_claim` into `Shift(+1)` `slot 0`.
pub fn emit_sumcheck_deg2_rows(reg: &mut RowBinExtRegion, start: usize, count: usize) {
    if count == 0 {
        return;
    }
    reg.push_mul(start, count, RowBinExtLin::same(3), RowBinExtLin::same(2), RowBinExtLin::same(4));
    reg.push_mul(
        start,
        count,
        RowBinExtLin::same(3),
        RowBinExtLin::same(0).with_term(RowBinExtTerm::same(2)).with_term(RowBinExtTerm::same(4)),
        RowBinExtLin::same(1).with_term(RowBinExtTerm::shifted(0, 0, 1)),
    );
}

/// Fill `count` chained degree-2 `[c0, c2]` rounds starting at `start`, returning `f_final`.
pub fn fill_sumcheck_deg2(
    seg_words: &mut [u64],
    start: usize,
    init_claim: BinExt,
    rounds: &[[BinExt; 2]],
    challenges: &[BinExt],
) -> BinExt {
    assert_eq!(rounds.len(), challenges.len());
    let mut claim = init_claim;
    for (k, (&[c0, c2], &r)) in rounds.iter().zip(challenges).enumerate() {
        let t = r * c2;
        let next = c0 ^ (r * (claim ^ c2 ^ t));
        RowBinExtRegion::write_slot(seg_words, 3, start + k, 0, claim);
        RowBinExtRegion::write_slot(seg_words, 3, start + k, 1, c0);
        RowBinExtRegion::write_slot(seg_words, 3, start + k, 2, c2);
        RowBinExtRegion::write_slot(seg_words, 3, start + k, 3, r);
        RowBinExtRegion::write_slot(seg_words, 3, start + k, 4, t);
        claim = next;
    }
    RowBinExtRegion::write_slot(seg_words, 3, start + rounds.len(), 0, claim);
    claim
}

/// Write a boundary lane at `lane` terminating a deg-2 `[c0, c2]` chain (`final_claim` in `slot 0`)
/// and starting the next chain (`next_init` in `Shift(+1)` `slot 0`) with zero coupling between them!
pub fn fill_sumcheck_deg2_boundary(seg_words: &mut [u64], lane: usize, final_claim: BinExt, next_init: BinExt) {
    RowBinExtRegion::write_slot(seg_words, 3, lane, 0, final_claim);
    RowBinExtRegion::write_slot(seg_words, 3, lane, 1, next_init);
    for s in 2..5 {
        RowBinExtRegion::write_slot(seg_words, 3, lane, s, BinExt::ZERO);
    }
}

/// Emit 4 `RowBinExtRow`s enforcing `count` chained degree-2 Lagrange `[p0, p2]` rounds
/// (`verify_rounds(..., deg = 2)` used by `SelfShoutCo` `k_rounds` and `lin_rounds`).
///
/// Lane `l` holds: `0: claim, 1: p0, 2: p2, 3: r, 4: c2, 5: claim * X, 6: (r^2 ^ r) * c2`
/// (`slot 7` remains free!). Writes `next_claim` into `Shift(+1)` `slot 0`.
pub fn emit_sumcheck_deg2_lagrange_rows(reg: &mut RowBinExtRegion, start: usize, count: usize) {
    if count == 0 {
        return;
    }
    let node_x = BinExt::domain_node(2);
    let x2_plus_x = node_x.square() ^ node_x;

    // 1. `slot 5 = claim * X`.
    reg.push_mul(start, count, RowBinExtLin::same(0), RowBinExtLin::constant(node_x), RowBinExtLin::same(5));
    // 2. `c2 * (X^2 ^ X) == p2 ^ p0 ^ (claim * X)`.
    reg.push_mul(
        start,
        count,
        RowBinExtLin::same(4),
        RowBinExtLin::constant(x2_plus_x),
        RowBinExtLin::same(2).with_term(RowBinExtTerm::same(1)).with_term(RowBinExtTerm::same(5)),
    );
    // 3. `slot 6 = (r^2 ^ r) * c2`.
    reg.push_mul(
        start,
        count,
        RowBinExtLin::same(3).with_term(RowBinExtTerm::same_frob(3, 1)),
        RowBinExtLin::same(4),
        RowBinExtLin::same(6),
    );
    // 4. `claim * r == next_claim ^ p0 ^ slot 6`.
    reg.push_mul(
        start,
        count,
        RowBinExtLin::same(0),
        RowBinExtLin::same(3),
        RowBinExtLin::zero()
            .with_term(RowBinExtTerm::shifted(0, 0, 1))
            .with_term(RowBinExtTerm::same(1))
            .with_term(RowBinExtTerm::same(6)),
    );
}

/// Fill `count` chained degree-2 Lagrange `[p0, p2]` rounds starting at `start`, returning `f_final`.
pub fn fill_sumcheck_deg2_lagrange(
    seg_words: &mut [u64],
    start: usize,
    init_claim: BinExt,
    rounds: &[Vec<BinExt>],
    challenges: &[BinExt],
) -> BinExt {
    assert_eq!(rounds.len(), challenges.len());
    let node_x = BinExt::domain_node(2);
    let x2_plus_x_inv = (node_x.square() ^ node_x).inverse();
    let mut claim = init_claim;
    for (k, (msg, &r)) in rounds.iter().zip(challenges).enumerate() {
        assert_eq!(msg.len(), 2);
        let (p0, p2) = (msg[0], msg[1]);
        let cx = claim * node_x;
        let c2 = (p2 ^ p0 ^ cx) * x2_plus_x_inv;
        let q_r = (r.square() ^ r) * c2;
        let next = p0 ^ (claim * r) ^ q_r;
        RowBinExtRegion::write_slot(seg_words, 3, start + k, 0, claim);
        RowBinExtRegion::write_slot(seg_words, 3, start + k, 1, p0);
        RowBinExtRegion::write_slot(seg_words, 3, start + k, 2, p2);
        RowBinExtRegion::write_slot(seg_words, 3, start + k, 3, r);
        RowBinExtRegion::write_slot(seg_words, 3, start + k, 4, c2);
        RowBinExtRegion::write_slot(seg_words, 3, start + k, 5, cx);
        RowBinExtRegion::write_slot(seg_words, 3, start + k, 6, q_r);
        claim = next;
    }
    RowBinExtRegion::write_slot(seg_words, 3, start + rounds.len(), 0, claim);
    claim
}

/// Write a boundary lane terminating a deg-2 Lagrange `[p0, p2]` chain (`final_claim` in `slot 0`)
/// and starting the next chain (`next_init` in `Shift(+1)` `slot 0`) with zero coupling between them!
pub fn fill_sumcheck_deg2_lagrange_boundary(seg_words: &mut [u64], lane: usize, final_claim: BinExt, next_init: BinExt) {
    let node_x = BinExt::domain_node(2);
    let cx = final_claim * node_x;
    RowBinExtRegion::write_slot(seg_words, 3, lane, 0, final_claim);
    RowBinExtRegion::write_slot(seg_words, 3, lane, 1, next_init);
    RowBinExtRegion::write_slot(seg_words, 3, lane, 2, next_init ^ cx);
    RowBinExtRegion::write_slot(seg_words, 3, lane, 3, BinExt::ZERO);
    RowBinExtRegion::write_slot(seg_words, 3, lane, 4, BinExt::ZERO);
    RowBinExtRegion::write_slot(seg_words, 3, lane, 5, cx);
    RowBinExtRegion::write_slot(seg_words, 3, lane, 6, BinExt::ZERO);
}

/// Emit 3 `RowBinExtRow`s enforcing `count` chained Gruen degree-2 sumcheck rounds (`KeccakCo` main).
///
/// Lane `l` holds: `0: claim, 1: c1, 2: c2, 3: r_t, 4: r, 5: t0, 6: t1` (`slot 7` remains free!).
pub fn emit_sumcheck_gruen_rows(reg: &mut RowBinExtRegion, start: usize, count: usize) {
    if count == 0 {
        return;
    }
    reg.push_mul(
        start,
        count,
        RowBinExtLin::same(3),
        RowBinExtLin::same(1).with_term(RowBinExtTerm::same(2)),
        RowBinExtLin::same(5),
    );
    reg.push_mul(start, count, RowBinExtLin::same(4), RowBinExtLin::same(2), RowBinExtLin::same(6));
    reg.push_mul(
        start,
        count,
        RowBinExtLin::same(4),
        RowBinExtLin::same(1).with_term(RowBinExtTerm::same(6)),
        RowBinExtLin::same(0).with_term(RowBinExtTerm::same(5)).with_term(RowBinExtTerm::shifted(0, 0, 1)),
    );
}

/// Fill `count` chained Gruen rounds starting at `start`, returning `f_final`.
pub fn fill_sumcheck_gruen(
    seg_words: &mut [u64],
    start: usize,
    init_claim: BinExt,
    rounds_flat: &[BinExt],
    r_ts: &[BinExt],
    challenges: &[BinExt],
) -> BinExt {
    let n = challenges.len();
    assert_eq!(rounds_flat.len(), 2 * n);
    assert_eq!(r_ts.len(), n);
    let mut claim = init_claim;
    for k in 0..n {
        let (c1, c2) = (rounds_flat[2 * k], rounds_flat[2 * k + 1]);
        let r_t = r_ts[k];
        let r = challenges[k];
        let t0 = r_t * (c1 ^ c2);
        let t1 = r * c2;
        let next = (claim ^ t0) ^ (r * (c1 ^ t1));
        RowBinExtRegion::write_slot(seg_words, 3, start + k, 0, claim);
        RowBinExtRegion::write_slot(seg_words, 3, start + k, 1, c1);
        RowBinExtRegion::write_slot(seg_words, 3, start + k, 2, c2);
        RowBinExtRegion::write_slot(seg_words, 3, start + k, 3, r_t);
        RowBinExtRegion::write_slot(seg_words, 3, start + k, 4, r);
        RowBinExtRegion::write_slot(seg_words, 3, start + k, 5, t0);
        RowBinExtRegion::write_slot(seg_words, 3, start + k, 6, t1);
        claim = next;
    }
    RowBinExtRegion::write_slot(seg_words, 3, start + n, 0, claim);
    claim
}

/// Write a boundary lane terminating a Gruen chain (`final_claim` in `slot 0`) and starting the
/// next chain (`next_init` in `Shift(+1)` `slot 0`) with zero coupling between them!
pub fn fill_sumcheck_gruen_boundary(seg_words: &mut [u64], lane: usize, final_claim: BinExt, next_init: BinExt) {
    let diff = final_claim ^ next_init;
    RowBinExtRegion::write_slot(seg_words, 3, lane, 0, final_claim);
    RowBinExtRegion::write_slot(seg_words, 3, lane, 1, diff);
    RowBinExtRegion::write_slot(seg_words, 3, lane, 2, BinExt::ZERO);
    RowBinExtRegion::write_slot(seg_words, 3, lane, 3, BinExt::ONE);
    RowBinExtRegion::write_slot(seg_words, 3, lane, 4, BinExt::ZERO);
    RowBinExtRegion::write_slot(seg_words, 3, lane, 5, diff);
    RowBinExtRegion::write_slot(seg_words, 3, lane, 6, BinExt::ZERO);
}

/// Emit 3 `RowBinExtRow`s enforcing `count` chained degree-3 monomial rounds `[c0, c2, c3]`
/// (`c1 = claim + c2 + c3`, next claim `c0 + r (c1 + r (c2 + r c3))`: the Keccak GKR positions).
///
/// Lane `l` holds: `0: claim, 1: c0, 2: c2, 3: c3, 4: r, 5: t = r c3, 6: u = r (c2 + t)` (`slot 7` free).
/// Writes `next_claim` into `Shift(+1)` `slot 0`.
pub fn emit_sumcheck_deg3_monomial_rows(reg: &mut RowBinExtRegion, start: usize, count: usize) {
    if count == 0 {
        return;
    }
    reg.push_mul(start, count, RowBinExtLin::same(4), RowBinExtLin::same(3), RowBinExtLin::same(5));
    reg.push_mul(start, count, RowBinExtLin::same(4), RowBinExtLin::same(2).with_same(5), RowBinExtLin::same(6));
    reg.push_mul(
        start,
        count,
        RowBinExtLin::same(4),
        RowBinExtLin::same(0).with_same(2).with_same(3).with_same(6),
        RowBinExtLin::same(1).with_term(RowBinExtTerm::shifted(0, 0, 1)),
    );
}

/// Fill `count` chained degree-3 monomial `[c0, c2, c3]` rounds starting at `start`, returning `f_final`.
pub fn fill_sumcheck_deg3_monomial(
    seg_words: &mut [u64],
    start: usize,
    init_claim: BinExt,
    rounds: &[[BinExt; 3]],
    challenges: &[BinExt],
) -> BinExt {
    assert_eq!(rounds.len(), challenges.len());
    let mut claim = init_claim;
    for (k, (&[c0, c2, c3], &r)) in rounds.iter().zip(challenges).enumerate() {
        let t = r * c3;
        let u = r * (c2 ^ t);
        let next = c0 ^ r * (claim ^ c2 ^ c3 ^ u);
        for (slot, v) in [claim, c0, c2, c3, r, t, u].into_iter().enumerate() {
            RowBinExtRegion::write_slot(seg_words, 3, start + k, slot, v);
        }
        claim = next;
    }
    RowBinExtRegion::write_slot(seg_words, 3, start + rounds.len(), 0, claim);
    claim
}

/// Write a boundary lane terminating a degree-3 monomial chain (`final_claim` in `slot 0`) and
/// starting the next (`next_init` in `Shift(+1)` `slot 0`).
pub fn fill_sumcheck_deg3_monomial_boundary(seg_words: &mut [u64], lane: usize, final_claim: BinExt, next_init: BinExt) {
    RowBinExtRegion::write_slot(seg_words, 3, lane, 0, final_claim);
    RowBinExtRegion::write_slot(seg_words, 3, lane, 1, next_init);
    for slot in 2..7 {
        RowBinExtRegion::write_slot(seg_words, 3, lane, slot, BinExt::ZERO);
    }
}

/// Emit 4 `RowBinExtRow`s enforcing `count` chained degree-3 Lagrange rounds (`[p0, p2, p3]`).
pub fn emit_sumcheck_deg3_rows(reg: &mut RowBinExtRegion, start: usize, count: usize) {
    if count == 0 {
        return;
    }
    let node_x = BinExt::domain_node(2);
    let x2_plus_x = node_x.square() ^ node_x;

    reg.push_mul(start, count, RowBinExtLin::same(0), RowBinExtLin::same(4), RowBinExtLin::same(5));
    reg.push_mul(
        start,
        count,
        RowBinExtLin::same(2).with_term(RowBinExtTerm::same(3)),
        RowBinExtLin::same(4).with_const(node_x),
        RowBinExtLin::same(6),
    );
    reg.push_mul(
        start,
        count,
        RowBinExtLin::same(4).with_term(RowBinExtTerm::same_frob(4, 1)),
        RowBinExtLin::same(2)
            .with_term(RowBinExtTerm::same(1))
            .with_term(RowBinExtTerm::same(5))
            .with_term(RowBinExtTerm::same(6)),
        RowBinExtLin::same(7),
    );
    reg.push_mul(
        start,
        count,
        RowBinExtLin::zero()
            .with_term(RowBinExtTerm::shifted(0, 0, 1))
            .with_term(RowBinExtTerm::same(1))
            .with_term(RowBinExtTerm::same(5)),
        RowBinExtLin::constant(x2_plus_x),
        RowBinExtLin::same(7),
    );
}

/// Fill `count` chained degree-3 `[p0, p2, p3]` rounds starting at `start`, returning `f_final`.
pub fn fill_sumcheck_deg3(
    seg_words: &mut [u64],
    start: usize,
    init_claim: BinExt,
    rounds: &[Vec<BinExt>],
    challenges: &[BinExt],
) -> BinExt {
    assert_eq!(rounds.len(), challenges.len());
    let node_x = BinExt::domain_node(2);
    let x2_plus_x_inv = (node_x.square() ^ node_x).inverse();
    let mut claim = init_claim;
    for (k, (msg, &r)) in rounds.iter().zip(challenges).enumerate() {
        assert_eq!(msg.len(), 3);
        let (p0, p2, p3) = (msg[0], msg[1], msg[2]);
        let a = claim * r;
        let b = (p2 ^ p3) * (r ^ node_x);
        let c = (r.square() ^ r) * (p2 ^ p0 ^ a ^ b);
        let next = p0 ^ a ^ (c * x2_plus_x_inv);
        RowBinExtRegion::write_slot(seg_words, 3, start + k, 0, claim);
        RowBinExtRegion::write_slot(seg_words, 3, start + k, 1, p0);
        RowBinExtRegion::write_slot(seg_words, 3, start + k, 2, p2);
        RowBinExtRegion::write_slot(seg_words, 3, start + k, 3, p3);
        RowBinExtRegion::write_slot(seg_words, 3, start + k, 4, r);
        RowBinExtRegion::write_slot(seg_words, 3, start + k, 5, a);
        RowBinExtRegion::write_slot(seg_words, 3, start + k, 6, b);
        RowBinExtRegion::write_slot(seg_words, 3, start + k, 7, c);
        claim = next;
    }
    RowBinExtRegion::write_slot(seg_words, 3, start + rounds.len(), 0, claim);
    claim
}

/// Write a boundary lane terminating a deg-3 `[p0, p2, p3]` chain (`final_claim` in `slot 0`)
/// and starting the next chain (`next_init` in `Shift(+1)` `slot 0`) with zero coupling between them!
pub fn fill_sumcheck_deg3_boundary(seg_words: &mut [u64], lane: usize, final_claim: BinExt, next_init: BinExt) {
    RowBinExtRegion::write_slot(seg_words, 3, lane, 0, final_claim);
    RowBinExtRegion::write_slot(seg_words, 3, lane, 1, next_init);
    for s in 2..8 {
        RowBinExtRegion::write_slot(seg_words, 3, lane, s, BinExt::ZERO);
    }
}

/// Emit 4 `RowBinExtRow`s enforcing `count` chained degree-4 monomial Horner `[c0, c2, c3, c4]` rounds.
///
/// Lane `start + k` holds: `0: claim, 1: c0, 2: c2, 3: c3, 4: c4, 5: r, 6: t1, 7: t2`, while
/// `t3` lives in `slot 7` of `t3_slot7_base + k` (reusing free `slot 7` of Deg-2 lanes!).
/// Writes `next_claim` into `Shift(+1)` `slot 0`.
pub fn emit_sumcheck_deg4_monomial_rows(
    reg: &mut RowBinExtRegion,
    start: usize,
    count: usize,
    t3_slot7_base: usize,
) {
    if count == 0 {
        return;
    }
    let delta = t3_slot7_base as i32 - start as i32;
    // 1. `t1 = c4 * r ^ c3`
    reg.push_mul(
        start,
        count,
        RowBinExtLin::same(4),
        RowBinExtLin::same(5),
        RowBinExtLin::same(3).with_term(RowBinExtTerm::same(6)),
    );
    // 2. `t2 = t1 * r ^ c2`
    reg.push_mul(
        start,
        count,
        RowBinExtLin::same(6),
        RowBinExtLin::same(5),
        RowBinExtLin::same(2).with_term(RowBinExtTerm::same(7)),
    );
    // 3. `t3 = t2 * r ^ (claim ^ c2 ^ c3 ^ c4)`
    reg.push_mul(
        start,
        count,
        RowBinExtLin::same(7),
        RowBinExtLin::same(5),
        RowBinExtLin::same(0)
            .with_term(RowBinExtTerm::same(2))
            .with_term(RowBinExtTerm::same(3))
            .with_term(RowBinExtTerm::same(4))
            .with_term(RowBinExtTerm::shifted(7, 0, delta)),
    );
    // 4. `next_claim = t3 * r ^ c0`
    reg.push_mul(
        start,
        count,
        RowBinExtLin::zero().with_term(RowBinExtTerm::shifted(7, 0, delta)),
        RowBinExtLin::same(5),
        RowBinExtLin::same(1).with_term(RowBinExtTerm::shifted(0, 0, 1)),
    );
}

/// Fill `count` chained degree-4 monomial Horner `[c0, c2, c3, c4]` rounds starting at `start`,
/// placing `t3` in `slot 7` of `t3_slot7_base + k`, returning `f_final`.
pub fn fill_sumcheck_deg4_monomial(
    seg_words: &mut [u64],
    start: usize,
    t3_slot7_base: usize,
    init_claim: BinExt,
    rounds: &[[BinExt; 4]],
    challenges: &[BinExt],
) -> BinExt {
    assert_eq!(rounds.len(), challenges.len());
    let mut claim = init_claim;
    for (k, (&[c0, c2, c3, c4], &r)) in rounds.iter().zip(challenges).enumerate() {
        let c1 = claim ^ c2 ^ c3 ^ c4;
        let t1 = (c4 * r) ^ c3;
        let t2 = (t1 * r) ^ c2;
        let t3 = (t2 * r) ^ c1;
        let next = (t3 * r) ^ c0;
        RowBinExtRegion::write_slot(seg_words, 3, start + k, 0, claim);
        RowBinExtRegion::write_slot(seg_words, 3, start + k, 1, c0);
        RowBinExtRegion::write_slot(seg_words, 3, start + k, 2, c2);
        RowBinExtRegion::write_slot(seg_words, 3, start + k, 3, c3);
        RowBinExtRegion::write_slot(seg_words, 3, start + k, 4, c4);
        RowBinExtRegion::write_slot(seg_words, 3, start + k, 5, r);
        RowBinExtRegion::write_slot(seg_words, 3, start + k, 6, t1);
        RowBinExtRegion::write_slot(seg_words, 3, start + k, 7, t2);
        RowBinExtRegion::write_slot(seg_words, 3, t3_slot7_base + k, 7, t3);
        claim = next;
    }
    RowBinExtRegion::write_slot(seg_words, 3, start + rounds.len(), 0, claim);
    claim
}

/// Write a boundary lane terminating a deg-4 monomial chain (`final_claim` in `slot 0`) and
/// starting the next chain (`next_init` in `Shift(+1)` `slot 0`), with `t3 = final_claim` at `t3_lane`.
pub fn fill_sumcheck_deg4_monomial_boundary(
    seg_words: &mut [u64],
    lane: usize,
    t3_lane: usize,
    final_claim: BinExt,
    next_init: BinExt,
) {
    RowBinExtRegion::write_slot(seg_words, 3, lane, 0, final_claim);
    RowBinExtRegion::write_slot(seg_words, 3, lane, 1, next_init);
    for s in 2..8 {
        RowBinExtRegion::write_slot(seg_words, 3, lane, s, BinExt::ZERO);
    }
    RowBinExtRegion::write_slot(seg_words, 3, t3_lane, 7, final_claim);
}

// ------------------------------------------------------------------------------------------------
// 2. SumcheckHighDegLayout (deg-8 & deg-9, 16-aligned blocks, zero-mul pair polynomials q_m(r))
// ------------------------------------------------------------------------------------------------

/// Precompute barycentric Lagrange weights `w_j = (prod_{k != j} (x_j ^ x_k))^{-1}` for `0..=deg`.
fn barycentric_weights(deg: usize) -> Vec<BinExt> {
    let nodes: Vec<BinExt> = (0..=deg).map(|j| BinExt::domain_node(j as u64)).collect();
    (0..=deg)
        .map(|j| {
            let mut denom = BinExt::ONE;
            for k in 0..=deg {
                if k != j {
                    denom *= nodes[j] ^ nodes[k];
                }
            }
            denom.inverse()
        })
        .collect()
}

/// Shift every `LaneRef::Shift` / `LaneRef::Same` term in `lin` by `delta`.
fn shift_lin(lin: &RowBinExtLin, delta: i32) -> RowBinExtLin {
    let mut out = RowBinExtLin::constant(lin.constant);
    for &t in &lin.terms {
        let lr = match t.lane_ref {
            LaneRef::Same => if delta == 0 { LaneRef::Same } else { LaneRef::Shift(delta) },
            LaneRef::Shift(d) => {
                let nd = d + delta;
                if nd == 0 { LaneRef::Same } else { LaneRef::Shift(nd) }
            }
            other => other,
        };
        out.terms.push(RowBinExtTerm { slot: t.slot, frob: t.frob, gf64_word: t.gf64_word, lane_ref: lr });
    }
    out.canonicalize();
    out
}

/// Compact `16`-aligned `RowBinExtRegion` gadget verifying `count <= 15` chained degree-8 (`bshout.prod`)
/// or degree-9 (`SelfShout.prod`) Lagrange sumcheck rounds (`[p0, p2, ..., pD]`).
///
/// Block layout (`stride = 16`, `base_lane` must be a multiple of `16`):
/// - Block `0` (`base + 0..16`): `slot 0 = claim` (lane `count` holds `f_final`!), `slot 1 = r`, `slots 2..8 = p0, p2, p3, p4, p5, p6`.
/// - Block `1` (`base + 16..32`): `slots 0..2 = p7, p8` (plus `slot 2 = p9` for `deg = 9`).
/// - Blocks `2..5` (`deg = 9`, `5 * 16 = 80` lanes, `24` rows) or `2..6` (`deg = 8`, `6 * 16 = 96` lanes, `27` rows):
///   intermediate products.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SumcheckHighDegLayout {
    pub base_lane: usize,
    pub count: usize,
    /// `8` (`9` nodes), `9` (`10` nodes), or `10` (`11` nodes).
    pub deg: usize,
}

impl SumcheckHighDegLayout {
    pub const STRIDE: usize = 32;

    pub fn num_blocks(&self) -> usize {
        match self.deg {
            8 => 6,
            9 => 5,
            10 => 7,
            _ => panic!("SumcheckHighDegLayout supports deg 8, 9, or 10"),
        }
    }

    pub fn num_lanes(&self) -> usize {
        self.num_blocks() * Self::STRIDE
    }

    /// Location `(lane, slot)` of round `k`'s `claim` (`k == count` is `f_final`).
    pub fn claim_loc(&self, k: usize) -> (usize, usize) {
        assert!(k <= self.count && self.count < Self::STRIDE);
        (self.base_lane + k, 0)
    }

    /// Location `(lane, slot)` of round `k`'s challenge `r`.
    pub fn chal_loc(&self, k: usize) -> (usize, usize) {
        assert!(k < self.count);
        (self.base_lane + k, 1)
    }

    /// Location `(lane, slot)` of round `k`'s absorbed message element `idx in 0..deg` (`[p0, p2, ..., pD]`).
    pub fn msg_loc(&self, k: usize, idx: usize) -> (usize, usize) {
        assert!(k < self.count && idx < self.deg);
        if idx < 6 {
            (self.base_lane + k, 2 + idx)
        } else {
            (self.base_lane + Self::STRIDE + k, idx - 6)
        }
    }

    pub fn emit_rows(&self, reg: &mut RowBinExtRegion) {
        assert!(self.base_lane.is_multiple_of(Self::STRIDE));
        assert!(self.count > 0 && self.count < Self::STRIDE);
        let base = self.base_lane;
        let cnt = self.count;
        let s = Self::STRIDE as i32;
        let rref = |blk: usize, sl: u32| -> RowBinExtLin {
            if blk == 0 {
                RowBinExtLin::same(sl)
            } else {
                RowBinExtLin::zero().with_term(RowBinExtTerm::shifted(sl, 0, blk as i32 * s))
            }
        };
        let mut cur = 2 * 8usize; // blocks 2..
        let mut alloc = || -> (usize, u32) {
            let idx = cur;
            cur += 1;
            (idx / 8, (idx % 8) as u32)
        };
        let emit_mul = |reg: &mut RowBinExtRegion, blk: usize, sl: u32, a: &RowBinExtLin, b: &RowBinExtLin| {
            let delta = -(blk as i32 * s);
            reg.push_mul(base + blk * Self::STRIDE, cnt, shift_lin(a, delta), shift_lin(b, delta), RowBinExtLin::same(sl));
        };

        let claim = rref(0, 0);
        let next_claim = RowBinExtLin::zero().with_term(RowBinExtTerm::shifted(0, 0, 1));
        let r = rref(0, 1);
        let r_sq_plus_r = RowBinExtLin::same(1).with_term(RowBinExtTerm::same_frob(1, 1));
        // `y[0] = p0`, `y[1] = claim ^ p0`, `y[j] = msg[j - 1]` for `j >= 2`.
        let p0 = rref(0, 2);
        let mut y: Vec<RowBinExtLin> = Vec::with_capacity(self.deg + 1);
        y.push(p0.clone());
        y.push(claim.xor_with(&p0));
        for idx in 1..self.deg {
            if idx < 6 {
                y.push(rref(0, (2 + idx) as u32));
            } else {
                y.push(rref(1, (idx - 6) as u32));
            }
        }
        let q_pair = |m: usize| -> RowBinExtLin {
            let xm = BinExt::domain_node((2 * m) as u64);
            let cm = xm.square() ^ xm;
            r_sq_plus_r.clone().with_const(cm)
        };
        let w = barycentric_weights(self.deg);

        // Shared `p01 = q0 * q1`, `p23 = q2 * q3`, `p0123 = p01 * p23`.
        let (b_p01, s_p01) = alloc();
        emit_mul(reg, b_p01, s_p01, &q_pair(0), &q_pair(1));
        let p01 = rref(b_p01, s_p01);

        let (b_p23, s_p23) = alloc();
        emit_mul(reg, b_p23, s_p23, &q_pair(2), &q_pair(3));
        let p23 = rref(b_p23, s_p23);

        let (b_p0123, s_p0123) = alloc();
        emit_mul(reg, b_p0123, s_p0123, &p01, &p23);
        let p0123 = rref(b_p0123, s_p0123);

        if self.deg == 10 {
            // deg == 10: 5 pairs (asymmetric weights) + singleton `x_10`.
            let p4 = q_pair(4);
            let t10 = r.clone().with_const(BinExt::domain_node(10));
            let (b_p4t, s_p4t) = alloc();
            emit_mul(reg, b_p4t, s_p4t, &p4, &t10);
            let p4t = rref(b_p4t, s_p4t);

            let (b_p23t, s_p23t) = alloc();
            emit_mul(reg, b_p23t, s_p23t, &p23, &p4t);
            let p23t = rref(b_p23t, s_p23t);

            let (b_p01t, s_p01t) = alloc();
            emit_mul(reg, b_p01t, s_p01t, &p01, &p4t);
            let p01t = rref(b_p01t, s_p01t);

            let mut big_q = Vec::with_capacity(6);
            for (a, b) in [
                (&q_pair(1), &p23t),
                (&q_pair(0), &p23t),
                (&q_pair(3), &p01t),
                (&q_pair(2), &p01t),
                (&p0123, &t10),
                (&p0123, &p4),
            ] {
                let (bq, sq) = alloc();
                emit_mul(reg, bq, sq, a, b);
                big_q.push(rref(bq, sq));
            }

            let mut terms = Vec::with_capacity(5);
            for m in 0..5usize {
                let xm = BinExt::domain_node((2 * m) as u64);
                let (ba, sa) = alloc();
                emit_mul(reg, ba, sa, &y[2 * m], &RowBinExtLin::constant(w[2 * m]));
                let a_ref = rref(ba, sa);
                let (bb, sb) = alloc();
                emit_mul(reg, bb, sb, &y[2 * m + 1], &RowBinExtLin::constant(w[2 * m + 1]));
                let b_ref = rref(bb, sb);
                let (bu, su) = alloc();
                emit_mul(reg, bu, su, &a_ref.xor_with(&b_ref), &r.clone().with_const(xm));
                let (bt, st) = alloc();
                emit_mul(reg, bt, st, &a_ref.xor_with(&rref(bu, su)), &big_q[m]);
                terms.push(rref(bt, st));
            }
            let (b10, s10) = alloc();
            emit_mul(reg, b10, s10, &y[10], &RowBinExtLin::constant(w[10]));
            let a10 = rref(b10, s10);
            let mut rhs = next_claim;
            for t_lin in &terms {
                rhs = rhs.xor_with(t_lin);
            }
            let delta = -(b10 as i32 * s);
            reg.push_mul(
                base + b10 * Self::STRIDE,
                cnt,
                shift_lin(&a10, delta),
                shift_lin(&big_q[5], delta),
                shift_lin(&rhs, delta),
            );
            debug_assert!(cur <= self.num_blocks() * 8);
            return;
        }

        let tail_fac = if self.deg == 9 { q_pair(4) } else { r.clone().with_const(BinExt::domain_node(8)) };
        let (b_p23t, s_p23t) = alloc();
        emit_mul(reg, b_p23t, s_p23t, &p23, &tail_fac);
        let p23t = rref(b_p23t, s_p23t);

        let (b_p01t, s_p01t) = alloc();
        emit_mul(reg, b_p01t, s_p01t, &p01, &tail_fac);
        let p01t = rref(b_p01t, s_p01t);

        let mut big_q = Vec::with_capacity(5);
        for (a, b) in [(&q_pair(1), &p23t), (&q_pair(0), &p23t), (&q_pair(3), &p01t), (&q_pair(2), &p01t)] {
            let (bq, sq) = alloc();
            emit_mul(reg, bq, sq, a, b);
            big_q.push(rref(bq, sq));
        }
        big_q.push(p0123);

        if self.deg == 9 {
            // 5 symmetric pairs: `w[2m] == w[2m+1]`.
            let mut terms = Vec::with_capacity(4);
            for m in 0..5usize {
                let xm = BinExt::domain_node((2 * m) as u64);
                let (bl, sl) = alloc();
                emit_mul(reg, bl, sl, &y[2 * m].xor_with(&y[2 * m + 1]), &r.clone().with_const(xm));
                let pair_val = y[2 * m].xor_with(&rref(bl, sl));
                let (bu, su) = alloc();
                emit_mul(reg, bu, su, &pair_val, &RowBinExtLin::constant(w[2 * m]));
                let u_ref = rref(bu, su);
                if m < 4 {
                    let (bt, st) = alloc();
                    emit_mul(reg, bt, st, &u_ref, &big_q[m]);
                    terms.push(rref(bt, st));
                } else {
                    // Fold `m == 4` directly into `next_claim ^ t0 ^ t1 ^ t2 ^ t3 == u_4 * Q_4`!
                    let mut rhs = next_claim.clone();
                    for t_lin in &terms {
                        rhs = rhs.xor_with(t_lin);
                    }
                    let delta = -(bu as i32 * s);
                    reg.push_mul(
                        base + bu * Self::STRIDE,
                        cnt,
                        shift_lin(&u_ref, delta),
                        shift_lin(&big_q[4], delta),
                        shift_lin(&rhs, delta),
                    );
                }
            }
            debug_assert!(cur <= self.num_blocks() * 8);
        } else {
            // deg == 8: 4 pairs (asymmetric weights) + singleton `x_8`.
            let mut terms = Vec::with_capacity(4);
            for m in 0..4usize {
                let xm = BinExt::domain_node((2 * m) as u64);
                let (ba, sa) = alloc();
                emit_mul(reg, ba, sa, &y[2 * m], &RowBinExtLin::constant(w[2 * m]));
                let a_ref = rref(ba, sa);
                let (bb, sb) = alloc();
                emit_mul(reg, bb, sb, &y[2 * m + 1], &RowBinExtLin::constant(w[2 * m + 1]));
                let b_ref = rref(bb, sb);
                let (bu, su) = alloc();
                emit_mul(reg, bu, su, &a_ref.xor_with(&b_ref), &r.clone().with_const(xm));
                let (bt, st) = alloc();
                emit_mul(reg, bt, st, &a_ref.xor_with(&rref(bu, su)), &big_q[m]);
                terms.push(rref(bt, st));
            }
            let (b8, s8) = alloc();
            emit_mul(reg, b8, s8, &y[8], &RowBinExtLin::constant(w[8]));
            let a8 = rref(b8, s8);
            let mut rhs = next_claim;
            for t_lin in &terms {
                rhs = rhs.xor_with(t_lin);
            }
            let delta = -(b8 as i32 * s);
            reg.push_mul(
                base + b8 * Self::STRIDE,
                cnt,
                shift_lin(&a8, delta),
                shift_lin(&big_q[4], delta),
                shift_lin(&rhs, delta),
            );
            debug_assert!(cur <= self.num_blocks() * 8);
        }
    }

    /// Fill all `count` chained degree-8/9 rounds in `seg_words`, returning `f_final`.
    pub fn fill(
        &self,
        seg_words: &mut [u64],
        init_claim: BinExt,
        rounds: &[Vec<BinExt>],
        challenges: &[BinExt],
    ) -> BinExt {
        assert_eq!(rounds.len(), self.count);
        assert_eq!(challenges.len(), self.count);
        let base = self.base_lane;
        let w = barycentric_weights(self.deg);
        let mut claim = init_claim;

        for k in 0..self.count {
            let msg = &rounds[k];
            assert_eq!(msg.len(), self.deg);
            let r = challenges[k];
            let set = |seg_words: &mut [u64], blk: usize, sl: usize, v: BinExt| {
                RowBinExtRegion::write_slot(seg_words, 3, base + blk * Self::STRIDE + k, sl, v);
            };
            set(seg_words, 0, 0, claim);
            set(seg_words, 0, 1, r);
            for (idx, &v) in msg.iter().enumerate() {
                if idx < 6 {
                    set(seg_words, 0, 2 + idx, v);
                } else {
                    set(seg_words, 1, idx - 6, v);
                }
            }
            let mut y = Vec::with_capacity(self.deg + 1);
            y.push(msg[0]);
            y.push(claim ^ msg[0]);
            y.extend_from_slice(&msg[1..]);

            let r_sq_plus_r = r.square() ^ r;
            let q_pair = |m: usize| {
                let xm = BinExt::domain_node((2 * m) as u64);
                r_sq_plus_r ^ xm.square() ^ xm
            };

            let mut cur = 2 * 8usize;
            let mut put = |seg_words: &mut [u64], v: BinExt| {
                let idx = cur;
                cur += 1;
                set(seg_words, idx / 8, idx % 8, v);
                v
            };

            let p01 = put(seg_words, q_pair(0) * q_pair(1));
            let p23 = put(seg_words, q_pair(2) * q_pair(3));
            let p0123 = put(seg_words, p01 * p23);
            let mut next = BinExt::ZERO;
            if self.deg == 10 {
                let p4 = q_pair(4);
                let t10 = r ^ BinExt::domain_node(10);
                let p4t = put(seg_words, p4 * t10);
                let p23t = put(seg_words, p23 * p4t);
                let p01t = put(seg_words, p01 * p4t);
                let big_q = [
                    put(seg_words, q_pair(1) * p23t),
                    put(seg_words, q_pair(0) * p23t),
                    put(seg_words, q_pair(3) * p01t),
                    put(seg_words, q_pair(2) * p01t),
                    put(seg_words, p0123 * t10),
                    put(seg_words, p0123 * p4),
                ];
                for m in 0..5usize {
                    let xm = BinExt::domain_node((2 * m) as u64);
                    let a = put(seg_words, y[2 * m] * w[2 * m]);
                    let b = put(seg_words, y[2 * m + 1] * w[2 * m + 1]);
                    let u = put(seg_words, (a ^ b) * (r ^ xm));
                    let t_val = put(seg_words, (a ^ u) * big_q[m]);
                    next ^= t_val;
                }
                let a10 = put(seg_words, y[10] * w[10]);
                next ^= a10 * big_q[5];
                claim = next;
                continue;
            }
            let tail_fac = if self.deg == 9 { q_pair(4) } else { r ^ BinExt::domain_node(8) };
            let p23t = put(seg_words, p23 * tail_fac);
            let p01t = put(seg_words, p01 * tail_fac);
            let big_q = [
                put(seg_words, q_pair(1) * p23t),
                put(seg_words, q_pair(0) * p23t),
                put(seg_words, q_pair(3) * p01t),
                put(seg_words, q_pair(2) * p01t),
                p0123,
            ];

            if self.deg == 9 {
                for m in 0..5usize {
                    let xm = BinExt::domain_node((2 * m) as u64);
                    let lin = put(seg_words, (y[2 * m] ^ y[2 * m + 1]) * (r ^ xm));
                    let u = put(seg_words, (y[2 * m] ^ lin) * w[2 * m]);
                    let t_val = u * big_q[m];
                    if m < 4 {
                        put(seg_words, t_val);
                    }
                    next ^= t_val;
                }
            } else {
                for m in 0..4usize {
                    let xm = BinExt::domain_node((2 * m) as u64);
                    let a = put(seg_words, y[2 * m] * w[2 * m]);
                    let b = put(seg_words, y[2 * m + 1] * w[2 * m + 1]);
                    let u = put(seg_words, (a ^ b) * (r ^ xm));
                    let t_val = put(seg_words, (a ^ u) * big_q[m]);
                    next ^= t_val;
                }
                let a8 = put(seg_words, y[8] * w[8]);
                next ^= a8 * big_q[4];
            }
            claim = next;
        }
        RowBinExtRegion::write_slot(seg_words, 3, base + self.count, 0, claim);
        claim
    }
}

// ------------------------------------------------------------------------------------------------
// 4. FinalMleLayout (`final_vars = 10`, `258` lanes)
// ------------------------------------------------------------------------------------------------

/// Layout for `final_mle` (`dot(final_coeffs[0..1024], mono(r_hi[0..10]))`) inside `alg_aux`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FinalMleLayout {
    pub coeffs_base: usize,
    pub fold_base: usize,
}

impl FinalMleLayout {
    pub const FINAL_VARS: usize = 12;
    pub const COEFF_LANES: usize = 512;
    pub const FOLD_LANES: usize = 514;

    pub fn r_hi_loc(&self, k: usize) -> (usize, usize) {
        assert!(k < Self::FINAL_VARS);
        (self.fold_base + 512 + (k / 8), k % 8)
    }

    pub fn out_loc(&self) -> (usize, usize) {
        (self.fold_base + 511, 0)
    }

    pub fn emit_rows(&self, reg: &mut RowBinExtRegion) {
        let r_term = |k: usize| {
            let (l, s) = self.r_hi_loc(k);
            RowBinExtLin::zero().with_term(RowBinExtTerm {
                slot: s as u32,
                frob: 0,
                gf64_word: None,
                lane_ref: LaneRef::Fixed(l as u32),
            })
        };
        let c_off0 = (self.coeffs_base as i32) - 2 * (self.fold_base as i32);
        for pair in 0..4usize {
            reg.push_mul(
                self.fold_base,
                256,
                RowBinExtLin::zero().with_term(RowBinExtTerm::child((2 * pair + 1) as u32, 0, c_off0)),
                r_term(0),
                RowBinExtLin::zero()
                    .with_term(RowBinExtTerm::child((2 * pair) as u32, 0, c_off0))
                    .with_term(RowBinExtTerm::same(pair as u32)),
            );
            reg.push_mul(
                self.fold_base,
                256,
                RowBinExtLin::zero().with_term(RowBinExtTerm::child((2 * pair + 1) as u32, 0, c_off0 + 1)),
                r_term(0),
                RowBinExtLin::zero()
                    .with_term(RowBinExtTerm::child((2 * pair) as u32, 0, c_off0 + 1))
                    .with_term(RowBinExtTerm::same((4 + pair) as u32)),
            );
        }

        let mut src_start = self.fold_base;
        let mut dst_start = self.fold_base + 256;
        for step in 1..9usize {
            let dst_lanes = 256 >> step;
            let off = (src_start as i32) - 2 * (dst_start as i32);
            for pair in 0..4usize {
                reg.push_mul(
                    dst_start,
                    dst_lanes,
                    RowBinExtLin::zero().with_term(RowBinExtTerm::child((2 * pair + 1) as u32, 0, off)),
                    r_term(step),
                    RowBinExtLin::zero()
                        .with_term(RowBinExtTerm::child((2 * pair) as u32, 0, off))
                        .with_term(RowBinExtTerm::same(pair as u32)),
                );
                reg.push_mul(
                    dst_start,
                    dst_lanes,
                    RowBinExtLin::zero().with_term(RowBinExtTerm::child((2 * pair + 1) as u32, 0, off + 1)),
                    r_term(step),
                    RowBinExtLin::zero()
                        .with_term(RowBinExtTerm::child((2 * pair) as u32, 0, off + 1))
                        .with_term(RowBinExtTerm::same((4 + pair) as u32)),
                );
            }
            src_start = dst_start;
            dst_start += dst_lanes;
        }
        debug_assert_eq!(dst_start, self.fold_base + 511);
        for pair in 0..4usize {
            reg.push_mul(
                dst_start,
                1,
                RowBinExtLin::zero().with_term(RowBinExtTerm::shifted((2 * pair + 1) as u32, 0, -1)),
                r_term(9),
                RowBinExtLin::zero()
                    .with_term(RowBinExtTerm::shifted((2 * pair) as u32, 0, -1))
                    .with_term(RowBinExtTerm::same((4 + pair) as u32)),
            );
        }
        for pair in 0..2usize {
            reg.push_mul(
                dst_start,
                1,
                RowBinExtLin::same((4 + 2 * pair + 1) as u32),
                r_term(10),
                RowBinExtLin::same((4 + 2 * pair) as u32).with_term(RowBinExtTerm::same((2 + pair) as u32)),
            );
        }
        reg.push_mul(
            dst_start,
            1,
            RowBinExtLin::same(3),
            r_term(11),
            RowBinExtLin::same(2).with_term(RowBinExtTerm::same(0)),
        );
    }

    pub fn fill(&self, seg_words: &mut [u64], final_coeffs: &[BinExt], r_hi: &[BinExt]) -> BinExt {
        assert_eq!(final_coeffs.len(), 1 << Self::FINAL_VARS);
        assert_eq!(r_hi.len(), Self::FINAL_VARS);
        for (i, &c) in final_coeffs.iter().enumerate() {
            RowBinExtRegion::write_slot(seg_words, 3, self.coeffs_base + (i >> 3), i & 7, c);
        }
        for (k, &r) in r_hi.iter().enumerate() {
            let (l, s) = self.r_hi_loc(k);
            RowBinExtRegion::write_slot(seg_words, 3, l, s, r);
        }
        let mut cur = final_coeffs.to_vec();
        let mut dst_start = self.fold_base;
        for step in 0..9usize {
            let half = cur.len() / 2;
            let mut next = Vec::with_capacity(half);
            for i in 0..half {
                let v = cur[2 * i] ^ (r_hi[step] * cur[2 * i + 1]);
                RowBinExtRegion::write_slot(seg_words, 3, dst_start + (i >> 3), i & 7, v);
                next.push(v);
            }
            dst_start += half / 8;
            cur = next;
        }
        let mut s9 = [BinExt::ZERO; 4];
        for i in 0..4 {
            s9[i] = cur[2 * i] ^ (r_hi[9] * cur[2 * i + 1]);
            RowBinExtRegion::write_slot(seg_words, 3, dst_start, 4 + i, s9[i]);
        }
        let s10_0 = s9[0] ^ (r_hi[10] * s9[1]);
        let s10_1 = s9[2] ^ (r_hi[10] * s9[3]);
        RowBinExtRegion::write_slot(seg_words, 3, dst_start, 2, s10_0);
        RowBinExtRegion::write_slot(seg_words, 3, dst_start, 3, s10_1);
        let out = s10_0 ^ (r_hi[11] * s10_1);
        RowBinExtRegion::write_slot(seg_words, 3, dst_start, 0, out);
        out
    }
}

// ------------------------------------------------------------------------------------------------
// 5. Layer0BaseFoldLayout & Layer1BaseFoldLayout (affine fold, Frobenius twiddle recurrence)
// ------------------------------------------------------------------------------------------------

/// The map `f_s(t) = (t^2 + t) g0_inv[s + 1]` that takes the step-`s` coordinate of a pair to the
/// next step's: `f_s(twiddle(s, j)) = point(s + 1, j)`, the `y` of the affine fold of pair `j`.
#[inline]
pub fn next_coordinate(t: GF2_64, g0_inv_next: GF2_64) -> GF2_64 {
    (t.square() ^ t) * g0_inv_next
}

/// Linear part of `subs.twiddle(step, j)` without the step's coset offset `subs.twiddle(step, 0)`.
/// Used when adding a low-index delta onto a lane base twiddle that already carries the coset offset.
#[inline]
fn lin_twiddle(subs: &dsig_binfield::pcs::Subspaces, step: usize, j: usize) -> GF2_64 {
    subs.twiddle(step, j) ^ subs.twiddle(step, 0)
}

/// Layer 0 BaseFold (`64 GF2_64 -> 1 BinExt` across `q_count` queries, steps `0..6`) inside `fold0`
/// (`packed_gf64_slots = 0b11`, `18 * q_count + 2` lanes). Each pair `(lo, hi)` at the step-`s`
/// coordinate `x` folds to `lo + (alpha_s + x + beta_s y)(lo + hi)`, `y = f_s(x)`
/// ([`next_coordinate`], `dsig_binfield::pcs::fold_pair`).
///
/// For each lane `l = 8*q + sub` (`sub in 0..8`):
/// - `slot 0` (`packed_gf64`): `8` `GF2_64` fiber symbols `f[8*sub .. 8*sub + 8]`.
/// - `slot 1` (`packed_gf64`): `word 0 = tw0_lane = o_0 ^ (((pos0[q] << 3) | sub) << 3)` (pinned from
///   `S_WORDS`, already carrying the step-0 coset offset `o_0 = subs.twiddle(0, 0)`),
///   `words 1..7 = tw1_lane..tw6_lane` enforced by 6 Frobenius recurrence rows
///   `tw_s = f_(s-1)(tw_(s-1))` (which automatically map `o_(s-1) -> o_s`).
/// - `slots 2..6`: `4` Step-0 outputs using `tw0_lane ^ const(lin_twiddle(subs, 0, u))`.
/// - `slots 6..8`: `2` Step-1 outputs using `tw1_lane ^ const(lin_twiddle(subs, 1, u))`.
///
/// For `step2_base + 2*q + half` (`step2_base = 8 * q_count`):
/// - `slots 0..4`: `4` Step-2 outputs (reading `Stride4` `slots 6, 7` and `tw2_lane` in `slot 1, word 2`),
/// - `slots 4..6`: `2` Step-3 outputs (reading `tw3_lane` in `slot 1, word 3` of `Stride4(s4_off + 2*u)`),
/// - `slot 6`: `1` Step-4 output (reading `tw4_lane` in `slot 1, word 4` of `Stride4(s4_off)`),
/// - `slot 7`: (at even lane `step2_base + 2*q`) `layer0_folded[q]` (reading `tw5_lane` in `slot 1, word 5` of `Stride4(s4_off)`).
///
/// `chal_lane()`: `slots 0..6` the `alpha`s, `slots 6, 7` `beta_0, beta_1`; `chal_lane() + 1`:
/// `slots 0..4` `beta_2..beta_5`.
///
/// For `m_base() + l` (one lane per lane `l` of the first block), the products `beta_s * y`:
/// `slot 0 = beta_0 tw1`, `slot 1 = beta_0 (tw1 + twiddle(1, 1))`, `slot 2 = beta_1 tw2`, and
/// `slot 1 + s = beta_s tw_(s+1)` for `s in 2..6`. A step-0 pair `u` has `y = tw1 + (u & 1) +
/// twiddle(1, u >> 1)`, a step-1 pair `u` has `y = tw2 + u`, and from step 2 on `y` is the next
/// twiddle word of the lane whose twiddle is `x`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Layer0BaseFoldLayout {
    pub q_count: usize,
}

impl Layer0BaseFoldLayout {
    pub fn step2_base(&self) -> usize {
        8 * self.q_count
    }

    pub fn chal_lane(&self) -> usize {
        10 * self.q_count
    }

    /// `(lane, slot)` of `beta_step` (`step in 0..6`).
    pub fn beta_loc(&self, step: usize) -> (usize, usize) {
        assert!(step < 6);
        if step < 2 { (self.chal_lane(), 6 + step) } else { (self.chal_lane() + 1, step - 2) }
    }

    pub fn m_base(&self) -> usize {
        10 * self.q_count + 2
    }

    pub fn total_lanes(&self) -> usize {
        self.m_base() + 8 * self.q_count
    }

    /// Location of `layer0_folded[q]` inside `fold0`: `(step2_base + 2 * q, slot 7)`.
    pub fn out_loc(&self, q: usize) -> (usize, usize) {
        (self.step2_base() + 2 * q, 7)
    }

    pub fn emit_rows(&self, reg: &mut RowBinExtRegion, subs: &dsig_binfield::pcs::Subspaces, g0_invs: &[GF2_64]) {
        let qn = self.q_count;
        let s2 = self.step2_base();
        let cl = self.chal_lane() as u32;
        let mb = self.m_base() as i32;
        let fixed = |(l, s): (usize, usize)| RowBinExtTerm { slot: s as u32, frob: 0, gf64_word: None, lane_ref: LaneRef::Fixed(l as u32) };
        let r_chal = |step: u32| RowBinExtLin::zero().with_term(RowBinExtTerm { slot: step, frob: 0, gf64_word: None, lane_ref: LaneRef::Fixed(cl) });
        let beta = |step: usize| fixed(self.beta_loc(step));

        // 6 Frobenius twiddle recurrence rows (`s = 1..7`): `tw_s = f_(s-1)(tw_(s-1))` in `slot 1`.
        for step in 1..7usize {
            let prev_w = (step - 1) as u8;
            let sq_term = RowBinExtTerm { slot: 1, frob: 1, gf64_word: Some(prev_w), lane_ref: LaneRef::Same };
            reg.push_mul(
                0,
                8 * qn,
                RowBinExtLin::zero().with_term(sq_term).with_term(RowBinExtTerm::same_gf64(1, prev_w)),
                RowBinExtLin::constant(BinExt::from_gf64(g0_invs[step])),
                RowBinExtLin::zero().with_term(RowBinExtTerm::same_gf64(1, step as u8)),
            );
        }

        // The `beta_s * y` products, one lane per first-block lane.
        let m_rows: [(usize, u8, GF2_64); 7] = [
            (0, 1, GF2_64::ZERO),
            (0, 1, lin_twiddle(subs, 1, 1)),
            (1, 2, GF2_64::ZERO),
            (2, 3, GF2_64::ZERO),
            (3, 4, GF2_64::ZERO),
            (4, 5, GF2_64::ZERO),
            (5, 6, GF2_64::ZERO),
        ];
        for (slot, &(step, word, c)) in m_rows.iter().enumerate() {
            reg.push_mul(
                self.m_base(),
                8 * qn,
                RowBinExtLin::zero().with_term(beta(step)),
                RowBinExtLin::zero().with_term(RowBinExtTerm::shifted_gf64(1, word, -mb)).with_const(BinExt::from_gf64(c)),
                RowBinExtLin::same(slot as u32),
            );
        }
        let m_same = |slot: u32| RowBinExtTerm::shifted(slot, 0, mb);

        // Step 0 (`8 GF2_64 -> 4 BinExt`).
        for u in 0..4u8 {
            let f_lo = RowBinExtTerm::same_gf64(0, 2 * u);
            let f_hi = RowBinExtTerm::same_gf64(0, 2 * u + 1);
            let mut a = r_chal(0)
                .with_term(RowBinExtTerm::same_gf64(1, 0))
                .with_const(BinExt::from_gf64(lin_twiddle(subs, 0, u as usize)))
                .with_term(m_same((u >> 1) as u32));
            if u & 1 == 1 {
                a = a.with_term(beta(0));
            }
            reg.push_mul(
                0,
                8 * qn,
                a,
                RowBinExtLin::zero().with_term(f_lo).with_term(f_hi),
                RowBinExtLin::zero().with_term(f_lo).with_term(RowBinExtTerm::same(2 + u as u32)),
            );
        }

        // Step 1 (`4 BinExt -> 2 BinExt`).
        for u in 0..2u8 {
            let mut a = r_chal(1)
                .with_term(RowBinExtTerm::same_gf64(1, 1))
                .with_const(BinExt::from_gf64(lin_twiddle(subs, 1, u as usize)))
                .with_term(m_same(2));
            if u == 1 {
                a = a.with_term(beta(1));
            }
            reg.push_mul(
                0,
                8 * qn,
                a,
                RowBinExtLin::same(2 + 2 * u as u32).with_term(RowBinExtTerm::same(2 + 2 * u as u32 + 1)),
                RowBinExtLin::same(2 + 2 * u as u32).with_term(RowBinExtTerm::same(6 + u as u32)),
            );
        }

        // Steps 2..6 read the twiddle `x` of a first-block lane through `Stride4` and its `beta y` at
        // the same offset in the `m` block.
        let s4_off = -(4 * s2 as i32);
        let tw_at = |word: u8, off: i32| RowBinExtTerm { slot: 1, frob: 0, gf64_word: Some(word), lane_ref: LaneRef::Stride4(s4_off + off) };
        let m_at = |slot: u32, off: i32| RowBinExtTerm { slot, frob: 0, gf64_word: None, lane_ref: LaneRef::Stride4(s4_off + off + mb) };

        // Step 2 (`16 -> 8`, reading `Stride4` `slots 6, 7`).
        for k in 0..4i32 {
            let lo = RowBinExtTerm { slot: 6, frob: 0, gf64_word: None, lane_ref: LaneRef::Stride4(s4_off + k) };
            let hi = RowBinExtTerm { slot: 7, frob: 0, gf64_word: None, lane_ref: LaneRef::Stride4(s4_off + k) };
            reg.push_mul(
                s2,
                2 * qn,
                r_chal(2).with_term(tw_at(2, k)).with_term(m_at(3, k)),
                RowBinExtLin::zero().with_term(lo).with_term(hi),
                RowBinExtLin::zero().with_term(lo).with_term(RowBinExtTerm::same(k as u32)),
            );
        }

        // Step 3 (`8 -> 4`).
        for u in 0..2i32 {
            reg.push_mul(
                s2,
                2 * qn,
                r_chal(3).with_term(tw_at(3, 2 * u)).with_term(m_at(4, 2 * u)),
                RowBinExtLin::same((2 * u) as u32).with_term(RowBinExtTerm::same((2 * u + 1) as u32)),
                RowBinExtLin::same((2 * u) as u32).with_term(RowBinExtTerm::same((4 + u) as u32)),
            );
        }

        // Step 4 (`4 -> 2`).
        reg.push_mul(
            s2,
            2 * qn,
            r_chal(4).with_term(tw_at(4, 0)).with_term(m_at(5, 0)),
            RowBinExtLin::same(4).with_term(RowBinExtTerm::same(5)),
            RowBinExtLin::same(4).with_term(RowBinExtTerm::same(6)),
        );

        // Step 5 (`2 -> 1`).
        reg.push_mul(
            s2,
            2 * qn - 1,
            r_chal(5).with_term(tw_at(5, 0)).with_term(m_at(6, 0)),
            RowBinExtLin::same(6).with_term(RowBinExtTerm::shifted(6, 0, 1)),
            RowBinExtLin::same(6).with_term(RowBinExtTerm::same(7)),
        );
    }

    #[allow(clippy::too_many_arguments)]
    pub fn fill(
        &self,
        seg_words: &mut [u64],
        queries: &[usize],
        fibers: &[[GF2_64; 64]],
        alphas: &[BinExt; 6],
        betas: &[BinExt; 6],
        subs: &dsig_binfield::pcs::Subspaces,
        g0_invs: &[GF2_64],
    ) -> Vec<BinExt> {
        use dsig_binfield::pcs::fold_pair;
        let qn = self.q_count;
        assert_eq!(queries.len(), qn);
        assert_eq!(fibers.len(), qn);
        let s2 = self.step2_base();
        let mb = self.m_base();

        for (step, &a) in alphas.iter().enumerate() {
            RowBinExtRegion::write_slot(seg_words, 3, self.chal_lane(), step, a);
        }
        for (step, &b) in betas.iter().enumerate() {
            let (l, s) = self.beta_loc(step);
            RowBinExtRegion::write_slot(seg_words, 3, l, s, b);
        }

        let mut folded_out = Vec::with_capacity(qn);
        let mut all_tws = vec![[GF2_64::ZERO; 7]; 8 * qn];
        for q_idx in 0..qn {
            let q = queries[q_idx];
            let fib = &fibers[q_idx];
            let mut s1_vals = [BinExt::ZERO; 16];
            for sub in 0..8usize {
                let lane = 8 * q_idx + sub;
                let base0 = (lane << 3) * 8;
                let base1 = ((lane << 3) | 1) * 8;
                for w in 0..8 {
                    seg_words[base0 + w] = fib[8 * sub + w].0;
                }
                let tws = &mut all_tws[lane];
                tws[0] = subs.twiddle(0, ((q << 3) | sub) << 2);
                for step in 1..7usize {
                    tws[step] = next_coordinate(tws[step - 1], g0_invs[step]);
                }
                for (w, t) in tws.iter().enumerate() {
                    seg_words[base1 + w] = t.0;
                }
                let tws = *tws;
                let m = [
                    betas[0].mul_gf64(tws[1]),
                    betas[0].mul_gf64(tws[1] ^ lin_twiddle(subs, 1, 1)),
                    betas[1].mul_gf64(tws[2]),
                    betas[2].mul_gf64(tws[3]),
                    betas[3].mul_gf64(tws[4]),
                    betas[4].mul_gf64(tws[5]),
                    betas[5].mul_gf64(tws[6]),
                ];
                for (slot, &v) in m.iter().enumerate() {
                    RowBinExtRegion::write_slot(seg_words, 3, mb + lane, slot, v);
                }
                let mut s0 = [BinExt::ZERO; 4];
                for u in 0..4 {
                    let x = tws[0] ^ lin_twiddle(subs, 0, u);
                    let lo = BinExt::from_gf64(fib[8 * sub + 2 * u]);
                    let hi = BinExt::from_gf64(fib[8 * sub + 2 * u + 1]);
                    s0[u] = fold_pair(lo, hi, x, next_coordinate(x, g0_invs[1]), alphas[0], betas[0]);
                    RowBinExtRegion::write_slot(seg_words, 3, lane, 2 + u, s0[u]);
                }
                for u in 0..2 {
                    let x = tws[1] ^ lin_twiddle(subs, 1, u);
                    let v = fold_pair(s0[2 * u], s0[2 * u + 1], x, next_coordinate(x, g0_invs[2]), alphas[1], betas[1]);
                    s1_vals[2 * sub + u] = v;
                    RowBinExtRegion::write_slot(seg_words, 3, lane, 6 + u, v);
                }
            }
            let tw = |sub: usize, step: usize| all_tws[8 * q_idx + sub][step];
            let mut s4_vals = [BinExt::ZERO; 2];
            for half in 0..2usize {
                let l_dst = s2 + 2 * q_idx + half;
                let mut s2_v = [BinExt::ZERO; 4];
                for k in 0..4 {
                    let sub = 4 * half + k;
                    let (lo, hi) = (s1_vals[2 * sub], s1_vals[2 * sub + 1]);
                    s2_v[k] = fold_pair(lo, hi, tw(sub, 2), tw(sub, 3), alphas[2], betas[2]);
                    RowBinExtRegion::write_slot(seg_words, 3, l_dst, k, s2_v[k]);
                }
                let mut s3_v = [BinExt::ZERO; 2];
                for u in 0..2 {
                    let sub = 4 * half + 2 * u;
                    s3_v[u] = fold_pair(s2_v[2 * u], s2_v[2 * u + 1], tw(sub, 3), tw(sub, 4), alphas[3], betas[3]);
                    RowBinExtRegion::write_slot(seg_words, 3, l_dst, 4 + u, s3_v[u]);
                }
                s4_vals[half] = fold_pair(s3_v[0], s3_v[1], tw(4 * half, 4), tw(4 * half, 5), alphas[4], betas[4]);
                RowBinExtRegion::write_slot(seg_words, 3, l_dst, 6, s4_vals[half]);
            }
            let out5 = fold_pair(s4_vals[0], s4_vals[1], tw(0, 5), tw(0, 6), alphas[5], betas[5]);
            RowBinExtRegion::write_slot(seg_words, 3, s2 + 2 * q_idx, 7, out5);
            folded_out.push(out5);
        }
        // Satisfy the step-5 row on odd lanes `s2 + 2*q_idx + 1` (`q_idx < qn - 1`): it reads the
        // twiddles of lane `8*q_idx + 4`.
        for q_idx in 0..qn.saturating_sub(1) {
            let odd_l = s2 + 2 * q_idx + 1;
            let lo = RowBinExtRegion::read_slot(seg_words, 3, odd_l, 6);
            let hi = RowBinExtRegion::read_slot(seg_words, 3, odd_l + 1, 6);
            let t = all_tws[8 * q_idx + 4];
            RowBinExtRegion::write_slot(seg_words, 3, odd_l, 7, fold_pair(lo, hi, t[5], t[6], alphas[5], betas[5]));
        }
        folded_out
    }
}

/// SSP1 folds six bits before opening its 16-symbol extension fibers.
pub type Layer1BaseFoldLayout = ExtensionFoldLayout<6>;

/// Four extension rounds after START base rounds, with 12 residual variables.
/// The first two lanes per query contain all 16 symbols. The next two
/// hold their fold tree. Slot 7 of the second fold lane stores the four
/// twiddles and the aligned incoming twiddle (word 4). Their recurrence
/// ends at slot 1 of the codeword lane. Its slots 0 and 2 hold the low
/// codeword evaluation and the high coefficient's coordinate respectively.
/// The caller must bind the incoming coordinate, symbols, challenges and
/// polynomial openings. SSP1 supplies the high coordinate externally.
/// SDW1 additionally constrains the twelve steps computing it here.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ExtensionFoldLayout<const START: usize> {
    pub fiber_base: usize,
    pub fold_base: usize,
    pub chal_lane: usize,
    pub q_count: usize,
}

impl<const START: usize> ExtensionFoldLayout<START> {
    /// `q_count` lanes of `beta * y` products, one lane per query (after `chal_lane`).
    pub const fn m_base(&self) -> usize {
        self.chal_lane + 1
    }

    /// `q_count` lanes whose `slot 0` holds the final codeword of the low coefficients at the query,
    /// `slot 1` the final `y` and `slot 2` `L_q` (both `GF2_64` in word `0`: the twiddle slot `7`
    /// of the `s1` lanes is a `BinExt` slot, its words `5..8` the zero tail).
    pub const fn cw_base(&self) -> usize {
        self.m_base() + self.q_count
    }

    /// The final polynomial's high coefficient `c_H`.
    pub const fn high_loc(&self) -> (usize, usize) {
        (self.cw_base() + self.q_count, 0)
    }

    /// One past the gadget's last lane.
    pub const fn end_lane(&self) -> usize {
        self.high_loc().0 + 1 + if START == 7 { self.q_count } else { 0 }
    }

    pub fn split_out_loc(&self, q: usize) -> (usize, usize) {
        (self.fold_base + self.q_count + q, 6)
    }

    pub fn split_tw_lane(&self, q: usize) -> usize {
        self.fold_base + self.q_count + q
    }

    pub fn high_coordinate(last: GF2_64, g0_invs: &[GF2_64]) -> GF2_64 {
        (START + 5..=START + 16).fold(last, |t, s| next_coordinate(t, g0_invs[s]))
    }

    // Use the four free codeword slots and one additional lane per
    // query. Avoid slot 7, which is packed throughout this region.
    fn coordinate_slot(&self, i: usize) -> (usize, u32) {
        match i {
            0 => (self.cw_base(), 1),
            1..=4 => (self.cw_base(), 2 + i as u32),
            5..=11 => (self.high_loc().0 + 1, (i - 5) as u32),
            12 => (self.cw_base(), 2),
            _ => unreachable!(),
        }
    }

    pub fn emit_rows(&self, reg: &mut RowBinExtRegion, subs: &dsig_binfield::pcs::Subspaces, g0_invs: &[GF2_64]) {
        let qn = self.q_count;
        let fb = self.fiber_base;
        let s0_base = self.fold_base;
        let s1_base = self.fold_base + qn;
        let cl = self.chal_lane as u32;
        let chal = |slot: u32| RowBinExtTerm { slot, frob: 0, gf64_word: None, lane_ref: LaneRef::Fixed(cl) };
        let r_chal = |local: u32| RowBinExtLin::zero().with_term(chal(local));
        let beta = |local: u32| chal(4 + local);

        // Aligned incoming twiddle to the final coordinate of the fiber.
        let to_cw = (self.cw_base() as i32) - (s1_base as i32);
        let last_y_term = RowBinExtTerm::shifted_gf64(1, 0, to_cw);
        for (src_w, dst, step_global) in [
            (4u8, RowBinExtTerm::same_gf64(7, 0), 0usize),
            (0, RowBinExtTerm::same_gf64(7, 1), 1),
            (1, RowBinExtTerm::same_gf64(7, 2), 2),
            (2, RowBinExtTerm::same_gf64(7, 3), 3),
            (3, last_y_term, 4),
        ] {
            let sq = RowBinExtTerm { slot: 7, frob: 1, gf64_word: Some(src_w), lane_ref: LaneRef::Same };
            reg.push_mul(
                s1_base,
                qn,
                RowBinExtLin::zero().with_term(sq).with_term(RowBinExtTerm::same_gf64(7, src_w)),
                RowBinExtLin::constant(BinExt::from_gf64(g0_invs[START + step_global])),
                RowBinExtLin::zero().with_term(dst),
            );
        }

        if START == 7 {
            for i in 0..12 {
                let (lane, slot) = self.coordinate_slot(i);
                let (dst, out) = self.coordinate_slot(i + 1);
                let x = RowBinExtTerm::same_gf64(slot, 0);
                reg.push_mul(
                    lane, qn,
                    RowBinExtLin::zero().with_term(x).with_term(RowBinExtTerm { frob: 1, ..x }),
                    RowBinExtLin::constant(BinExt::from_gf64(g0_invs[START + 5 + i])),
                    RowBinExtLin::zero().with_term(RowBinExtTerm::shifted(out, 0, dst as i32 - lane as i32)),
                );
            }
        }

        // The `beta * y` products.
        let mb = self.m_base();
        let to_s1 = (s1_base as i32) - (mb as i32);
        let to_cw_m = (self.cw_base() as i32) - (mb as i32);
        let m_rows: [(u32, RowBinExtTerm, GF2_64); 8] = [
            (0, RowBinExtTerm::shifted_gf64(7, 1, to_s1), lin_twiddle(subs, START + 1, 0)),
            (0, RowBinExtTerm::shifted_gf64(7, 1, to_s1), lin_twiddle(subs, START + 1, 1)),
            (0, RowBinExtTerm::shifted_gf64(7, 1, to_s1), lin_twiddle(subs, START + 1, 2)),
            (0, RowBinExtTerm::shifted_gf64(7, 1, to_s1), lin_twiddle(subs, START + 1, 3)),
            (1, RowBinExtTerm::shifted_gf64(7, 2, to_s1), lin_twiddle(subs, START + 2, 0)),
            (1, RowBinExtTerm::shifted_gf64(7, 2, to_s1), lin_twiddle(subs, START + 2, 1)),
            (2, RowBinExtTerm::shifted_gf64(7, 3, to_s1), GF2_64::ZERO),
            (3, RowBinExtTerm::shifted_gf64(1, 0, to_cw_m), GF2_64::ZERO),
        ];
        for (slot, &(local, y, c)) in m_rows.iter().enumerate() {
            reg.push_mul(
                mb,
                qn,
                RowBinExtLin::zero().with_term(beta(local)),
                RowBinExtLin::zero().with_term(y).with_const(BinExt::from_gf64(c)),
                RowBinExtLin::same(slot as u32),
            );
        }

        // First round (on the `s0` lanes).
        let f_child_off = (fb as i32) - 2 * (s0_base as i32);
        let tw0_term = RowBinExtTerm { slot: 7, frob: 0, gf64_word: Some(0), lane_ref: LaneRef::Shift(qn as i32) };
        let m_from_s0 = (mb as i32) - (s0_base as i32);
        for u in 0..8usize {
            let c_off = f_child_off + (u / 4) as i32;
            let s_lo = (2 * (u % 4)) as u32;
            let s_hi = s_lo + 1;
            let mut a = r_chal(0)
                .with_term(tw0_term)
                .with_const(BinExt::from_gf64(lin_twiddle(subs, START, u)))
                .with_term(RowBinExtTerm::shifted((u >> 1) as u32, 0, m_from_s0));
            if u & 1 == 1 {
                a = a.with_term(beta(0));
            }
            reg.push_mul(
                s0_base,
                qn,
                a,
                RowBinExtLin::zero()
                    .with_term(RowBinExtTerm::child(s_lo, 0, c_off))
                    .with_term(RowBinExtTerm::child(s_hi, 0, c_off)),
                RowBinExtLin::zero()
                    .with_term(RowBinExtTerm::child(s_lo, 0, c_off))
                    .with_term(RowBinExtTerm::same(u as u32)),
            );
        }

        // Last three rounds (on the `s1` lanes).
        let m_from_s1 = -to_s1;
        for u in 0..4usize {
            let mut a = r_chal(1)
                .with_term(RowBinExtTerm::same_gf64(7, 1))
                .with_const(BinExt::from_gf64(lin_twiddle(subs, START + 1, u)))
                .with_term(RowBinExtTerm::shifted(4 + (u >> 1) as u32, 0, m_from_s1));
            if u & 1 == 1 {
                a = a.with_term(beta(1));
            }
            reg.push_mul(
                s1_base,
                qn,
                a,
                RowBinExtLin::zero()
                    .with_term(RowBinExtTerm::shifted((2 * u) as u32, 0, -(qn as i32)))
                    .with_term(RowBinExtTerm::shifted((2 * u + 1) as u32, 0, -(qn as i32))),
                RowBinExtLin::zero()
                    .with_term(RowBinExtTerm::shifted((2 * u) as u32, 0, -(qn as i32)))
                    .with_term(RowBinExtTerm::same(u as u32)),
            );
        }
        for u in 0..2usize {
            let mut a = r_chal(2)
                .with_term(RowBinExtTerm::same_gf64(7, 2))
                .with_const(BinExt::from_gf64(lin_twiddle(subs, START + 2, u)))
                .with_term(RowBinExtTerm::shifted(6, 0, m_from_s1));
            if u == 1 {
                a = a.with_term(beta(2));
            }
            reg.push_mul(
                s1_base,
                qn,
                a,
                RowBinExtLin::same((2 * u) as u32).with_term(RowBinExtTerm::same((2 * u + 1) as u32)),
                RowBinExtLin::same((2 * u) as u32).with_term(RowBinExtTerm::same((4 + u) as u32)),
            );
        }
        reg.push_mul(
            s1_base,
            qn,
            r_chal(3).with_term(RowBinExtTerm::same_gf64(7, 3)).with_term(RowBinExtTerm::shifted(7, 0, m_from_s1)),
            RowBinExtLin::same(4).with_term(RowBinExtTerm::same(5)),
            RowBinExtLin::same(4).with_term(RowBinExtTerm::same(6)),
        );

        // The final codeword at `p`: `c_H * L_q == folded + cw_low[p]`.
        let (hl, hs) = self.high_loc();
        reg.push_mul(
            s1_base,
            qn,
            RowBinExtLin::zero().with_term(RowBinExtTerm::fixed(hs as u32, 0, hl as u32)),
            RowBinExtLin::zero().with_term(RowBinExtTerm::shifted_gf64(2, 0, to_cw)),
            RowBinExtLin::same(6).with_term(RowBinExtTerm::shifted(0, 0, to_cw)),
        );
    }

    /// Fill the gadget; `cw_low[q]` is the low coefficients' final codeword at query `q`'s point.
    /// Returns the folded values.
    #[allow(clippy::too_many_arguments)]
    pub fn fill(
        &self,
        seg_words: &mut [u64],
        queries_layer1: &[usize],
        fibers: &[[BinExt; 16]],
        alphas: &[BinExt; 4],
        betas: &[BinExt; 4],
        high: BinExt,
        cw_low: &[BinExt],
        subs: &dsig_binfield::pcs::Subspaces,
        g0_invs: &[GF2_64],
    ) -> Vec<BinExt> {
        use dsig_binfield::pcs::fold_pair;
        let qn = self.q_count;
        assert_eq!(queries_layer1.len(), qn);
        assert_eq!(fibers.len(), qn);
        assert_eq!(cw_low.len(), qn);
        for k in 0..4 {
            RowBinExtRegion::write_slot(seg_words, 3, self.chal_lane, k, alphas[k]);
            RowBinExtRegion::write_slot(seg_words, 3, self.chal_lane, 4 + k, betas[k]);
        }
        let (hl, hs) = self.high_loc();
        RowBinExtRegion::write_slot(seg_words, 3, hl, hs, high);
        let s0_base = self.fold_base;
        let s1_base = self.fold_base + qn;
        let mb = self.m_base();
        let mut out = Vec::with_capacity(qn);
        for q_idx in 0..qn {
            let q1 = queries_layer1[q_idx];
            let fib = &fibers[q_idx];
            for u in 0..8 {
                RowBinExtRegion::write_slot(seg_words, 3, self.fiber_base + 2 * q_idx, u, fib[u]);
                RowBinExtRegion::write_slot(seg_words, 3, self.fiber_base + 2 * q_idx + 1, u, fib[8 + u]);
            }
            let aligned = subs.twiddle(START - 1, q1 << 4);
            let mut w = [GF2_64::ZERO; 4];
            let mut cur = aligned;
            for (step, wk) in w.iter_mut().enumerate() {
                cur = next_coordinate(cur, g0_invs[START + step]);
                *wk = cur;
            }
            let last_y = next_coordinate(w[3], g0_invs[START + 4]);
            let mut l_q = last_y;
            for i in 1..=12 {
                l_q = next_coordinate(l_q, g0_invs[START + 4 + i]);
                if START == 7 && i < 12 {
                    let (base, slot) = self.coordinate_slot(i);
                    RowBinExtRegion::write_slot(seg_words, 3, base + q_idx, slot as usize, BinExt::from_gf64(l_q));
                }
            }
            let tw_word_off = (((s1_base + q_idx) << 3) | 7) * 8;
            for step in 0..4 {
                seg_words[tw_word_off + step] = w[step].0;
            }
            seg_words[tw_word_off + 4] = aligned.0;
            RowBinExtRegion::write_slot(seg_words, 3, self.cw_base() + q_idx, 1, BinExt::from_gf64(last_y));
            RowBinExtRegion::write_slot(seg_words, 3, self.cw_base() + q_idx, 2, BinExt::from_gf64(l_q));

            let m = [
                betas[0].mul_gf64(w[1] ^ lin_twiddle(subs, START + 1, 0)),
                betas[0].mul_gf64(w[1] ^ lin_twiddle(subs, START + 1, 1)),
                betas[0].mul_gf64(w[1] ^ lin_twiddle(subs, START + 1, 2)),
                betas[0].mul_gf64(w[1] ^ lin_twiddle(subs, START + 1, 3)),
                betas[1].mul_gf64(w[2] ^ lin_twiddle(subs, START + 2, 0)),
                betas[1].mul_gf64(w[2] ^ lin_twiddle(subs, START + 2, 1)),
                betas[2].mul_gf64(w[3]),
                betas[3].mul_gf64(last_y),
            ];
            for (slot, &v) in m.iter().enumerate() {
                RowBinExtRegion::write_slot(seg_words, 3, mb + q_idx, slot, v);
            }

            let mut s0 = [BinExt::ZERO; 8];
            for u in 0..8 {
                let x = w[0] ^ lin_twiddle(subs, START, u);
                s0[u] = fold_pair(fib[2 * u], fib[2 * u + 1], x, next_coordinate(x, g0_invs[START + 1]), alphas[0], betas[0]);
                RowBinExtRegion::write_slot(seg_words, 3, s0_base + q_idx, u, s0[u]);
            }
            let mut s1 = [BinExt::ZERO; 4];
            for u in 0..4 {
                let x = w[1] ^ lin_twiddle(subs, START + 1, u);
                s1[u] = fold_pair(s0[2 * u], s0[2 * u + 1], x, next_coordinate(x, g0_invs[START + 2]), alphas[1], betas[1]);
                RowBinExtRegion::write_slot(seg_words, 3, s1_base + q_idx, u, s1[u]);
            }
            let mut s2 = [BinExt::ZERO; 2];
            for u in 0..2 {
                let x = w[2] ^ lin_twiddle(subs, START + 2, u);
                s2[u] = fold_pair(s1[2 * u], s1[2 * u + 1], x, next_coordinate(x, g0_invs[START + 3]), alphas[2], betas[2]);
                RowBinExtRegion::write_slot(seg_words, 3, s1_base + q_idx, 4 + u, s2[u]);
            }
            let v3 = fold_pair(s2[0], s2[1], w[3], last_y, alphas[3], betas[3]);
            RowBinExtRegion::write_slot(seg_words, 3, s1_base + q_idx, 6, v3);
            RowBinExtRegion::write_slot(seg_words, 3, self.cw_base() + q_idx, 0, cw_low[q_idx]);
            out.push(v3);
        }
        out
    }
}

// ------------------------------------------------------------------------------------------------
// 6. SigmaLayout (65 lanes in `alg_extra` with `packed_gf64_slots = 1 << 7`) & EqTreeLayout
// ------------------------------------------------------------------------------------------------

/// Compact `65`-lane `RowBinExtRegion` gadget computing `BinPcs`'s Ring-Switching `sigma` from
/// the 320 `GF2_64` bit-transposed words `ck[64*d + b]` (`d in 0..5, b in 0..64`) in `10` rows!
///
/// Layout (`base_lane .. base_lane + 65`, `packed_gf64_slots |= 1 << 7`):
/// - `base_lane + b` (`b in 0..64`):
///   - `slot 7` (`packed_gf64`): `words 0..5 = ck[b], ck[64+b], ck[128+b], ck[192+b], ck[256+b]`
///   - `slot 0`: `alpha^b`, `slots 1..5`: Horner steps `h3, h2, h1, h0`,
///   - `slot 5`: `alpha^b * h0`, `slot 6`: running XOR sum (`base_lane + 63, slot 6 == sigma`!)
/// - `base_lane + 64`: `slot 0 = alpha`, `slot 1 = a64 = alpha^{64}` (enforced via `frob = 6`!).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SigmaLayout {
    pub base_lane: usize,
}

impl SigmaLayout {
    pub const NUM_LANES: usize = 65;

    pub fn alpha_loc(&self) -> (usize, usize) {
        (self.base_lane + 64, 0)
    }

    pub fn out_loc(&self) -> (usize, usize) {
        (self.base_lane + 63, 6)
    }

    pub fn emit_rows(&self, reg: &mut RowBinExtRegion) {
        let b = self.base_lane;
        let alpha_ref = RowBinExtLin::zero().with_term(RowBinExtTerm::fixed(0, 0, (b + 64) as u32));
        let a64_ref = RowBinExtLin::zero().with_term(RowBinExtTerm::fixed(1, 0, (b + 64) as u32));

        // 1. `a64 == alpha^{2^6} = frob(6)(alpha)`.
        reg.push_lin(b + 64, 1, RowBinExtLin::same(1).with_term(RowBinExtTerm::same_frob(0, 6)));
        // 2. `alpha^b` in `slot 0`.
        reg.push_lin(b, 1, RowBinExtLin::same(0).with_const(BinExt::ONE));
        reg.push_mul(
            b + 1,
            63,
            RowBinExtLin::zero().with_term(RowBinExtTerm::shifted(0, 0, -1)),
            alpha_ref,
            RowBinExtLin::same(0),
        );
        // 3. Horner over `d = 4, 3, 2, 1, 0` in `slot 7` (`packed_gf64` words `0..5`):
        //    `h3 = ck[4]*a64 ^ ck[3]` (slot 1), `h2 = h3*a64 ^ ck[2]` (slot 2),
        //    `h1 = h2*a64 ^ ck[1]` (slot 3), `h0 = h1*a64 ^ ck[0]` (slot 4).
        reg.push_mul(
            b,
            64,
            RowBinExtLin::zero().with_term(RowBinExtTerm::same_gf64(7, 4)),
            a64_ref.clone(),
            RowBinExtLin::same(1).with_term(RowBinExtTerm::same_gf64(7, 3)),
        );
        reg.push_mul(
            b,
            64,
            RowBinExtLin::same(1),
            a64_ref.clone(),
            RowBinExtLin::same(2).with_term(RowBinExtTerm::same_gf64(7, 2)),
        );
        reg.push_mul(
            b,
            64,
            RowBinExtLin::same(2),
            a64_ref.clone(),
            RowBinExtLin::same(3).with_term(RowBinExtTerm::same_gf64(7, 1)),
        );
        reg.push_mul(
            b,
            64,
            RowBinExtLin::same(3),
            a64_ref,
            RowBinExtLin::same(4).with_term(RowBinExtTerm::same_gf64(7, 0)),
        );
        // 4. `term[b] = alpha^b * h0` (slot 5) + running XOR sum in `slot 6`.
        reg.push_mul(b, 64, RowBinExtLin::same(0), RowBinExtLin::same(4), RowBinExtLin::same(5));
        reg.push_lin(b, 1, RowBinExtLin::same(5).with_term(RowBinExtTerm::same(6)));
        reg.push_lin(
            b + 1,
            63,
            RowBinExtLin::same(5)
                .with_term(RowBinExtTerm::same(6))
                .with_term(RowBinExtTerm::shifted(6, 0, -1)),
        );
    }

    pub fn fill(&self, seg_words: &mut [u64], alpha: BinExt, ck: &[u64; 320]) -> BinExt {
        let b = self.base_lane;
        let mut a64 = alpha;
        for _ in 0..6 {
            a64 = a64.square();
        }
        RowBinExtRegion::write_slot(seg_words, 3, b + 64, 0, alpha);
        RowBinExtRegion::write_slot(seg_words, 3, b + 64, 1, a64);

        let mut ap = BinExt::ONE;
        let mut run = BinExt::ZERO;
        for bit in 0..64usize {
            let s7_off = (((b + bit) << 3) | 7) * 8;
            for d in 0..5usize {
                seg_words[s7_off + d] = ck[64 * d + bit];
            }
            for d in 5..8usize {
                seg_words[s7_off + d] = 0;
            }
            let h3 = BinExt::from_gf64(GF2_64(ck[256 + bit])) * a64 ^ BinExt::from_gf64(GF2_64(ck[192 + bit]));
            let h2 = h3 * a64 ^ BinExt::from_gf64(GF2_64(ck[128 + bit]));
            let h1 = h2 * a64 ^ BinExt::from_gf64(GF2_64(ck[64 + bit]));
            let h0 = h1 * a64 ^ BinExt::from_gf64(GF2_64(ck[bit]));
            let term = ap * h0;
            run ^= term;
            RowBinExtRegion::write_slot(seg_words, 3, b + bit, 0, ap);
            RowBinExtRegion::write_slot(seg_words, 3, b + bit, 1, h3);
            RowBinExtRegion::write_slot(seg_words, 3, b + bit, 2, h2);
            RowBinExtRegion::write_slot(seg_words, 3, b + bit, 3, h1);
            RowBinExtRegion::write_slot(seg_words, 3, b + bit, 4, h0);
            RowBinExtRegion::write_slot(seg_words, 3, b + bit, 5, term);
            RowBinExtRegion::write_slot(seg_words, 3, b + bit, 6, run);
            ap *= alpha;
        }
        run
    }
}

/// Compact factored `eq_table(r[0..vars])` gadget (`vars in 6..=9`) inside a `RowBinExtRegion`
/// (zero `bshout` queries, zero `EvalVm` `Mul2` ops!).
///
/// Uses `hi_scratch_lane_start .. hi_scratch_lane_start + 2^(vars-3)` (`slot 7` of otherwise-free
/// lanes such as unused Gruen `slot 7`s) to hold `eq_table(r[3..vars])`, so the main allocation
/// at `base_lane` uses ONLY **`4 + 2^(vars - 3)`** lanes (`68` lanes for `vars = 9`, `36` for `vars = 8`,
/// `12` for `vars = 6`)!
///
/// Also automatically exposes `eq_lo[0..8]` at `base_lane + 2` and `eq_mid[0..8] = eq_table(r[3..6])`
/// at `base_lane + 3`, so any prefix `k in 4..=6` or full `vars` is immediately available.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EqTreeLayout {
    pub base_lane: usize,
    /// `6`, `7`, `8`, or `9`.
    pub vars: usize,
    /// Starting lane of `1 << (vars - 3)` lanes whose `slot 7` stores `eq_table(r[3..vars])`.
    pub hi_slot7_base: usize,
}

impl EqTreeLayout {
    pub fn hi_lanes(&self) -> usize {
        assert!((6..=9).contains(&self.vars));
        1usize << (self.vars - 3)
    }

    pub fn r_loc(&self, idx: usize) -> (usize, usize) {
        assert!(idx < self.vars);
        if idx < 8 {
            (self.base_lane, idx)
        } else {
            (self.base_lane + 1, 0)
        }
    }

    /// Lane holding `eq_table(r[0..3])` (`8` slots).
    pub fn lo_lane(&self) -> usize {
        self.base_lane + 2
    }

    /// Lane holding `eq_table(r[3..6])` (`8` slots).
    pub fn mid_lane(&self) -> usize {
        self.base_lane + 3
    }

    /// Starting lane of `eq_table(r[0..vars])` (`2^(vars-3)` lanes x `8` slots = `2^vars` entries).
    pub fn out_base(&self) -> usize {
        self.base_lane + 4
    }

    pub fn total_lanes(&self) -> usize {
        4 + self.hi_lanes()
    }

    /// Arena `SlotId` of entry `idx in 0..(1 << self.vars)` in `eq_table(r[0..vars])`.
    pub fn entry_slot(&self, idx: usize) -> u16 {
        assert!(idx < (1usize << self.vars));
        ((self.out_base() * 8) + idx) as u16
    }

    /// Arena `SlotId` of entry `idx in 0..8` in `eq_table(r[0..3])`.
    pub fn lo_slot(&self, idx: usize) -> u16 {
        assert!(idx < 8);
        ((self.lo_lane() * 8) + idx) as u16
    }

    /// Arena `SlotId` of entry `idx in 0..8` in `eq_table(r[3..6])`.
    pub fn mid_slot(&self, idx: usize) -> u16 {
        assert!(idx < 8);
        ((self.mid_lane() * 8) + idx) as u16
    }

    /// Emit `eq_table(r[0..3])`, `eq_table(r[3..6])`, `eq_table(r[3..vars])` into `hi_slot7_base`,
    /// and outer product `out[l][s] = eq_hi[l] * eq_lo[s]`.
    pub fn emit_rows(&self, reg: &mut RowBinExtRegion) {
        assert!((6..=9).contains(&self.vars));
        let b = self.base_lane;
        let r_ref = |idx: usize| -> RowBinExtLin {
            let (l, s) = self.r_loc(idx);
            RowBinExtLin::zero().with_term(RowBinExtTerm::fixed(s as u32, 0, l as u32))
        };

        // Helper: emit 3-var eq_table from `(v0, v1, v2)` using scratch `(scr_lane, scr_base_slot)` (needs 5 slots? no, we have lane `b+1` slots `1..8` = 7 slots, so do `lo` using `b+1` slots `1..6` and `mid` directly using `out`? Even cleaner: use `b+1` slots `1..6` for `lo`, then `hi_slot7_base` has `hi_lanes >= 8` lanes! Actually `b+1` only has 7 free slots (`1..8`), so store `m34` at `(b+1, 6)` and `hi34[0..4]` in `hi_slot7_base + 0..4` (`slot 7`)? No, `hi_slot7_base` holds `eq_hi`! Just use 1 more lane `b + 2` for `mid` scratch — wait: `5` lanes total (`b+0..b+5`) is ONLY 1 extra lane! Let's check: we can store `eq_lo` in `b+2`, `eq_mid` in `b+3`, and compute `eq_mid` WITHOUT extra scratch using `b+1` slot 6 (`m34`) and `b+3` slots `4..8` directly as `hi34[0..4]`!!).
        // CHECK THAT: in `eq_table(v0, v1, v2)`: `out[4 + u] == e2[u] * v2` IS `hi[u]`, and `out[u] == e2[u] ^ out[4 + u]`!!
        // ZERO SCRATCH NEEDED FOR `hi[0..4]` — ONLY `1` SLOT FOR `m = v0 * v1`!!
        // So `b + 1` needs ONLY:
        //   - `slot 0`: `r[8]` (if `vars == 9`)
        //   - `slot 1`: `m01 = r[0] * r[1]`
        //   - `slot 2`: `m34 = r[3] * r[4]`
        //   - `slot 3`: `m67 = r[6] * r[7]` (if `vars >= 8`)
        //   - `slots 4..8`: `eq_top[0..4]` (`eq_table(r[6..8])` or `eq_hi_top[0..4]` if `vars == 9`!)
        // Wait: for `vars == 9`, `r[6..9]` (`8` entries) fits in `b + 1`? We only need `L2[a]` (`a in 0..8`) = `8` Fixed scalars, OR compute `eq_hi` by doubling in `hi_slot7_base`!
        // Look how clean doubling in `hi_slot7_base` is:
        //   - `l in 0..8`: `hi_slot7[l] == mid[l]` (`8` lin rows for `l=0..8`? Wait: `mid[0..8]` is 1 lane with 8 slots, so copying 8 slots to 8 lanes is 8 lin rows — OR even cleaner: `mid[0..8]` IS ALREADY in `b+3` slots `0..8`, so for `vars == 6`, `hi_slot7_base` isn't even needed: `out[l][s] = Fixed(mid, l) * Fixed(lo, s)`? No, `l` varies!)
        //   - Copy `mid[0..8]` -> `hi_slot7[0..8]`: `8` lin rows (1 lane each).
        //   - If `vars >= 7`: `hi_slot7[8..16] = hi_slot7[0..8] * r[6]` (`1` mul row, `count = 8`!) AND wait — we can't overwrite `hi_slot7[0..8]` in-place in a single-slot array!
        //   - Instead, put `eq_top[0..top_n]` (`top_n = 1 << (vars - 6) <= 8`) cleanly:
        //     - `top_n == 1` (`vars == 6`): `hi_slot7[0..8] = mid[0..8]` (`8` rows).
        //     - `top_n == 2` (`vars == 7`): `hi_slot7[0..8] = mid[0..8] * (1^r6)`, `hi_slot7[8..16] = mid[0..8] * r6`!
        //     - `top_n == 4` (`vars == 8`): `eq_top[0..4]` in `(b+1, slots 4..8)` (`1` mul `m67` + `4` lins -> `eq_top[a]`), then `hi_slot7[8*a + u] = eq_top[a] * mid[u]`? Better: copy `mid[0..8]` to `hi_slot7[0..8]` (`8` rows? Wait: for `a in 0..4`, `hi_slot7[8*a + u]` needs `mid[u]` multiplied by `eq_top[a]`, which for `a = 0` would overwrite `hi_slot7[0..8]`!).
        //     - EVEN CLEANER: for `a in 0..top_n`, just store `mid[0..8]` in `b+3` slots `0..8` AND emit `out[8*a + u][s]`? No, that's `top_n * 8` rows.
        //     - Look at **`mid` stored in `8` lanes (`hi_slot7`? No, `b+3` is 1 lane of 8 slots)**:
        //       Copy `mid[u]` (`u in 0..8`) into `hi_slot7[8*(top_n - 1) + u]` (`8` lin rows, into the LAST block!),
        //       then for `a in 0..top_n - 1` (`count = 8`, reading from the LAST block via `Shift`!):
        //       `hi_slot7[8*a + u] = raw_mid[u] * eq_top[a]` (`top_n - 1` mul rows, `count = 8`!) — WAIT: `a == top_n - 1` STILL overwrites `raw_mid[u]`, unless `hi_slot7[8*(top_n-1) + u]` is computed as `raw_mid[u] ^ sum_{a < top_n - 1} hi_slot7[8*a + u]`? Still needs `raw_mid` somewhere!
        //       So just use `8` extra `slot 7` lanes (`hi_slot7_base + hi_lanes .. + hi_lanes + 8`) for `raw_mid[0..8]`? YES!! Or `top_n` uses `(b + 1)` + `(b + 3)` directly:
        //       Actually, `raw_mid[0..8]` is ONLY **`8` `slot 7` lanes**! Putting `raw_mid[0..8]` right at `hi_slot7_base` (`8` lanes) and `eq_hi[0..hi_lanes]` at `hi_slot7_base + 8` (`hi_lanes` lanes) costs ZERO extra `alg_main` lanes (only `8` free Gruen `slot 7`s)! Wait: `103` free Gruen `slot 7`s holds `64 + 32 + 8 = 104`! Let's check: for `vars = 6`, we don't even need `eq_hi` separate from `raw_mid` (`8` lanes total!), for `vars = 8` we need `32` (`raw_mid` in `8` lanes of `out`? NO — `raw_mid` can live in `slot 7` of `r_lane`? No, we have `259` Deg-2 lanes too!! `slot 7` of Deg-2 lanes `789..1048` has **`259` MORE COMPLETELY FREE `slot 7`s!!**).
        //       OH!! WE HAVE `259 + 103 = 362` FREE `slot 7` LANES!!
        //       So using `hi_slot7_base` (`8` lanes for `raw_mid`, followed by `hi_lanes` lanes for `eq_hi`, total `8 + hi_lanes` free `slot 7`s) is **SO SIMPLE AND CLEAN**!

        // Step 1: `eq_lo[0..8] = eq_table(r[0..3])` in `lo_lane` (`b + 2`).
        reg.push_mul(b + 1, 1, r_ref(0), r_ref(1), RowBinExtLin::same(1));
        let m01 = RowBinExtLin::zero().with_term(RowBinExtTerm::fixed(1, 0, (b + 1) as u32));
        let e2_lo = [
            RowBinExtLin::constant(BinExt::ONE).xor_with(&r_ref(0)).xor_with(&r_ref(1)).xor_with(&m01),
            r_ref(0).xor_with(&m01),
            r_ref(1).xor_with(&m01),
            m01,
        ];
        for u in 0..4usize {
            reg.push_mul(b + 2, 1, e2_lo[u].clone(), r_ref(2), RowBinExtLin::same((4 + u) as u32));
            reg.push_lin(b + 2, 1, e2_lo[u].clone().with_term(RowBinExtTerm::same((4 + u) as u32)).with_term(RowBinExtTerm::same(u as u32)));
        }

        // Step 2: `eq_mid[0..8] = eq_table(r[3..6])` in `mid_lane` (`b + 3`).
        reg.push_mul(b + 1, 1, r_ref(3), r_ref(4), RowBinExtLin::same(2));
        let m34 = RowBinExtLin::zero().with_term(RowBinExtTerm::fixed(2, 0, (b + 1) as u32));
        let e2_mid = [
            RowBinExtLin::constant(BinExt::ONE).xor_with(&r_ref(3)).xor_with(&r_ref(4)).xor_with(&m34),
            r_ref(3).xor_with(&m34),
            r_ref(4).xor_with(&m34),
            m34,
        ];
        for u in 0..4usize {
            reg.push_mul(b + 3, 1, e2_mid[u].clone(), r_ref(5), RowBinExtLin::same((4 + u) as u32));
            reg.push_lin(b + 3, 1, e2_mid[u].clone().with_term(RowBinExtTerm::same((4 + u) as u32)).with_term(RowBinExtTerm::same(u as u32)));
        }

        // Step 3: Copy `mid[0..8]` into `hi_slot7_base + 0..8` (`slot 7`).
        let hs = self.hi_slot7_base;
        for u in 0..8usize {
            reg.push_lin(
                hs + u,
                1,
                RowBinExtLin::same(7).with_term(RowBinExtTerm::fixed(u as u32, 0, (b + 3) as u32)),
            );
        }

        // Step 4: Expand `eq_hi[0..hi_lanes]` into `eq_hi_base` (`slot 7`):
        // - `vars == 6`: `eq_hi_base = hs` (`8` lanes, done!).
        // - `vars in 7..=9`: `eq_top[0..top_n]` (`top_n = 1 << (vars - 6)`) times `raw_mid[0..8]` into `hs + 8 .. hs + 8 + hi_lanes`!
        let eq_hi_base = if self.vars == 6 {
            hs
        } else {
            let eq_top_lins: Vec<RowBinExtLin> = match self.vars {
                7 => vec![RowBinExtLin::constant(BinExt::ONE).xor_with(&r_ref(6)), r_ref(6)],
                8 => {
                    reg.push_mul(b + 1, 1, r_ref(6), r_ref(7), RowBinExtLin::same(3));
                    let m67 = RowBinExtLin::zero().with_term(RowBinExtTerm::fixed(3, 0, (b + 1) as u32));
                    vec![
                        RowBinExtLin::constant(BinExt::ONE).xor_with(&r_ref(6)).xor_with(&r_ref(7)).xor_with(&m67),
                        r_ref(6).xor_with(&m67),
                        r_ref(7).xor_with(&m67),
                        m67,
                    ]
                }
                9 => {
                    reg.push_mul(b + 1, 1, r_ref(6), r_ref(7), RowBinExtLin::same(3));
                    let m67 = RowBinExtLin::zero().with_term(RowBinExtTerm::fixed(3, 0, (b + 1) as u32));
                    let e2_top = [
                        RowBinExtLin::constant(BinExt::ONE).xor_with(&r_ref(6)).xor_with(&r_ref(7)).xor_with(&m67),
                        r_ref(6).xor_with(&m67),
                        r_ref(7).xor_with(&m67),
                        m67,
                    ];
                    for u in 0..4usize {
                        reg.push_mul(b + 1, 1, e2_top[u].clone(), r_ref(8), RowBinExtLin::same((4 + u) as u32));
                    }
                    let mut v = Vec::with_capacity(8);
                    for u in 0..4usize {
                        let hi_u = RowBinExtLin::zero().with_term(RowBinExtTerm::fixed((4 + u) as u32, 0, (b + 1) as u32));
                        v.push(e2_top[u].xor_with(&hi_u));
                    }
                    for u in 0..4usize {
                        v.push(RowBinExtLin::zero().with_term(RowBinExtTerm::fixed((4 + u) as u32, 0, (b + 1) as u32)));
                    }
                    v
                }
                _ => unreachable!(),
            };
            let dst_base = hs + 8;
            for (a, top_lin) in eq_top_lins.iter().enumerate() {
                let dst = dst_base + 8 * a;
                let shift = (hs as i32) - (dst as i32);
                reg.push_mul(
                    dst,
                    8,
                    RowBinExtLin::zero().with_term(RowBinExtTerm::shifted(7, 0, shift)),
                    top_lin.clone(),
                    RowBinExtLin::same(7),
                );
            }
            dst_base
        };

        // Step 5: Outer product `out[l][s] = eq_hi[l] * Fixed(lo_lane, s)` (`8` rows!).
        let out_b = self.out_base();
        let shift = (eq_hi_base as i32) - (out_b as i32);
        for s in 0..8u32 {
            reg.push_mul(
                out_b,
                self.hi_lanes(),
                RowBinExtLin::zero().with_term(RowBinExtTerm::shifted(7, 0, shift)),
                RowBinExtLin::zero().with_term(RowBinExtTerm::fixed(s, 0, (b + 2) as u32)),
                RowBinExtLin::same(s),
            );
        }
    }

    /// Number of `slot 7` scratch lanes consumed starting at `hi_slot7_base`.
    pub fn hi_slot7_lanes_used(&self) -> usize {
        if self.vars == 6 { 8 } else { 8 + self.hi_lanes() }
    }

    pub fn fill(&self, seg_words: &mut [u64], r: &[BinExt]) {
        assert_eq!(r.len(), self.vars);
        let b = self.base_lane;
        for (i, &rv) in r.iter().enumerate() {
            let (l, s) = self.r_loc(i);
            RowBinExtRegion::write_slot(seg_words, 3, l, s, rv);
        }
        let fill_eq3 = |r0: BinExt, r1: BinExt, r2: BinExt| -> (BinExt, [BinExt; 8]) {
            let m01 = r0 * r1;
            let e2 = [BinExt::ONE ^ r0 ^ r1 ^ m01, r0 ^ m01, r1 ^ m01, m01];
            let mut out = [BinExt::ZERO; 8];
            for u in 0..4 {
                let h = e2[u] * r2;
                out[u] = e2[u] ^ h;
                out[4 + u] = h;
            }
            (m01, out)
        };
        let (m01, eq_lo) = fill_eq3(r[0], r[1], r[2]);
        let (m34, eq_mid) = fill_eq3(r[3], r[4], r[5]);
        RowBinExtRegion::write_slot(seg_words, 3, b + 1, 1, m01);
        RowBinExtRegion::write_slot(seg_words, 3, b + 1, 2, m34);
        for u in 0..8 {
            RowBinExtRegion::write_slot(seg_words, 3, b + 2, u, eq_lo[u]);
            RowBinExtRegion::write_slot(seg_words, 3, b + 3, u, eq_mid[u]);
            RowBinExtRegion::write_slot(seg_words, 3, self.hi_slot7_base + u, 7, eq_mid[u]);
        }

        let eq_hi: Vec<BinExt> = if self.vars == 6 {
            eq_mid.to_vec()
        } else {
            let eq_top: Vec<BinExt> = match self.vars {
                7 => vec![BinExt::ONE ^ r[6], r[6]],
                8 => {
                    let m67 = r[6] * r[7];
                    RowBinExtRegion::write_slot(seg_words, 3, b + 1, 3, m67);
                    vec![BinExt::ONE ^ r[6] ^ r[7] ^ m67, r[6] ^ m67, r[7] ^ m67, m67]
                }
                9 => {
                    let (m67, top8) = fill_eq3(r[6], r[7], r[8]);
                    RowBinExtRegion::write_slot(seg_words, 3, b + 1, 3, m67);
                    for u in 0..4 {
                        RowBinExtRegion::write_slot(seg_words, 3, b + 1, 4 + u, top8[4 + u]);
                    }
                    top8.to_vec()
                }
                _ => unreachable!(),
            };
            let dst_base = self.hi_slot7_base + 8;
            let mut out = Vec::with_capacity(self.hi_lanes());
            for (a, &tv) in eq_top.iter().enumerate() {
                for u in 0..8 {
                    let v = eq_mid[u] * tv;
                    RowBinExtRegion::write_slot(seg_words, 3, dst_base + 8 * a + u, 7, v);
                    out.push(v);
                }
            }
            out
        };

        let out_b = self.out_base();
        for (l, &hv) in eq_hi.iter().enumerate() {
            for s in 0..8 {
                RowBinExtRegion::write_slot(seg_words, 3, out_b + l, s, hv * eq_lo[s]);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_binfield::BinTranscript;
    use dsig_binfield::pcs::Subspaces;
    use dsig_binfield::poly::mle_eval;
    use dsig_field::rng::SplitMix64;
    use dsig_field::sumcheck::{encode_round_evals, verify_rounds};
    use dsig_slab::Layout;

    #[test]
    fn all_compact_gadgets_match_ground_truth_verifiers() {
        let mut rng = SplitMix64::new(0xC0DE_4242);
        let ext = |rng: &mut SplitMix64| BinExt([(); 5].map(|_| GF2_64(rng.next_u64())));

        // 1. SumcheckChain (deg-2, Gruen, deg-3) + SumcheckHighDeg (deg-8, deg-9, deg-10) against real `verify_rounds`!
        {
            let layout = Layout::new(&[("sc", 22)]).unwrap(); // 1024 lanes x 8 slots
            let seg = layout.id("sc").unwrap();
            let mut reg = RowBinExtRegion::new(seg, 10, 3);
            emit_sumcheck_deg2_rows(&mut reg, 0, 5);
            emit_sumcheck_gruen_rows(&mut reg, 10, 4);
            emit_sumcheck_deg3_rows(&mut reg, 20, 4);
            let hd8 = SumcheckHighDegLayout { base_lane: 32, count: 13, deg: 8 };
            let hd9 = SumcheckHighDegLayout { base_lane: 224, count: 17, deg: 9 };
            let hd10 = SumcheckHighDegLayout { base_lane: 384, count: 12, deg: 10 };
            hd8.emit_rows(&mut reg);
            hd9.emit_rows(&mut reg);
            hd10.emit_rows(&mut reg);

            let mut seg_w = vec![0u64; layout.words()];

            let c0 = ext(&mut rng);
            let d2_rounds: Vec<[BinExt; 2]> = (0..5).map(|_| [ext(&mut rng), ext(&mut rng)]).collect();
            let d2_chals: Vec<BinExt> = (0..5).map(|_| ext(&mut rng)).collect();
            let got2 = fill_sumcheck_deg2(&mut seg_w, 0, c0, &d2_rounds, &d2_chals);
            let mut exp2 = c0;
            for (&[a, b], &r) in d2_rounds.iter().zip(&d2_chals) {
                exp2 = a ^ (r * ((exp2 ^ b) ^ (r * b)));
            }
            assert_eq!(got2, exp2);

            let cg = ext(&mut rng);
            let g_rounds: Vec<BinExt> = (0..8).map(|_| ext(&mut rng)).collect();
            let g_rts: Vec<BinExt> = (0..4).map(|_| ext(&mut rng)).collect();
            let g_chals: Vec<BinExt> = (0..4).map(|_| ext(&mut rng)).collect();
            let gotg = fill_sumcheck_gruen(&mut seg_w, 10, cg, &g_rounds, &g_rts, &g_chals);
            let mut expg = cg;
            for k in 0..4 {
                let (c1, c2) = (g_rounds[2 * k], g_rounds[2 * k + 1]);
                let c0 = expg ^ (g_rts[k] * (c1 ^ c2));
                expg = c0 ^ (g_chals[k] * (c1 ^ (g_chals[k] * c2)));
            }
            assert_eq!(gotg, expg);

            // Helper to synthesize valid degree-`d` sumcheck messages & verify via `verify_rounds`.
            let synth_deg = |rng: &mut SplitMix64, deg: usize, rounds: usize| -> (BinExt, Vec<Vec<BinExt>>, Vec<BinExt>, BinExt) {
                let init = ext(rng);
                let mut cur = init;
                let mut msgs = Vec::with_capacity(rounds);
                let mut tp = BinTranscript::new(b"hd");
                for _ in 0..rounds {
                    let mut coeffs: Vec<BinExt> = (0..=deg).map(|_| ext(rng)).collect();
                    let mut s = cur;
                    for &c in &coeffs[2..] {
                        s ^= c;
                    }
                    coeffs[1] = s;
                    let eval = |x: BinExt| {
                        let mut acc = BinExt::ZERO;
                        for &c in coeffs.iter().rev() {
                            acc = (acc * x) ^ c;
                        }
                        acc
                    };
                    let full: Vec<BinExt> = (0..=deg).map(|j| eval(BinExt::domain_node(j as u64))).collect();
                    let msg = encode_round_evals(&full);
                    tp.absorb_ext(b"r", &msg);
                    let r = tp.challenge_ext();
                    cur = eval(r);
                    msgs.push(msg);
                }
                let mut tv = BinTranscript::new(b"hd");
                let (chals, fin) = verify_rounds(&mut tv, b"r", init, &msgs, rounds, deg).unwrap();
                assert_eq!(fin, cur);
                (init, msgs, chals, fin)
            };

            let (c3, m3, r3, f3) = synth_deg(&mut rng, 3, 4);
            assert_eq!(fill_sumcheck_deg3(&mut seg_w, 20, c3, &m3, &r3), f3);

            let (c8, m8, r8, f8) = synth_deg(&mut rng, 8, 13);
            assert_eq!(hd8.fill(&mut seg_w, c8, &m8, &r8), f8);

            let (c9, m9, r9, f9) = synth_deg(&mut rng, 9, 17);
            assert_eq!(hd9.fill(&mut seg_w, c9, &m9, &r9), f9);

            let (c10, m10, r10, f10) = synth_deg(&mut rng, 10, 12);
            assert_eq!(hd10.fill(&mut seg_w, c10, &m10, &r10), f10);

            reg.check_witness(&seg_w).unwrap();
        }

        // 2b. Collapsed single-block sumcheck boundary lanes (all 5 kinds: deg2, deg2_lag, gruen, deg3, deg4)!
        {
            let layout = Layout::new(&[("b", 19)]).unwrap(); // 128 lanes
            let seg = layout.id("b").unwrap();
            let mut reg = RowBinExtRegion::new(seg, 7, 3);
            // 2 deg-2 chains (len 3 + boundary + len 2 -> 6 active lanes at 0..6, 7 total 0..7)
            emit_sumcheck_deg2_rows(&mut reg, 0, 6);
            // 2 deg-2 lagrange chains (len 2 + boundary + len 2 -> 5 active lanes at 10..15)
            emit_sumcheck_deg2_lagrange_rows(&mut reg, 10, 5);
            // 2 gruen chains (len 2 + boundary + len 2 -> 5 active lanes at 20..25)
            emit_sumcheck_gruen_rows(&mut reg, 20, 5);
            // 2 deg-3 chains (len 2 + boundary + len 2 -> 5 active lanes at 30..35)
            emit_sumcheck_deg3_rows(&mut reg, 30, 5);
            // 2 deg-4 monomial chains (len 2 + boundary + len 2 -> 5 active lanes at 40..45, t3 at 50..55)
            emit_sumcheck_deg4_monomial_rows(&mut reg, 40, 5, 50);
            // 2 deg-3 monomial chains (len 2 + boundary + len 2 -> 5 active lanes at 60..65)
            emit_sumcheck_deg3_monomial_rows(&mut reg, 60, 5);

            let mut w = vec![0u64; layout.words()];
            let r2a: Vec<[BinExt; 2]> = (0..3).map(|_| [ext(&mut rng), ext(&mut rng)]).collect();
            let c2a: Vec<BinExt> = (0..3).map(|_| ext(&mut rng)).collect();
            let r2b: Vec<[BinExt; 2]> = (0..2).map(|_| [ext(&mut rng), ext(&mut rng)]).collect();
            let c2b: Vec<BinExt> = (0..2).map(|_| ext(&mut rng)).collect();
            let init2b = ext(&mut rng);
            let fin2a = fill_sumcheck_deg2(&mut w, 0, ext(&mut rng), &r2a, &c2a);
            fill_sumcheck_deg2_boundary(&mut w, 3, fin2a, init2b);
            fill_sumcheck_deg2(&mut w, 4, init2b, &r2b, &c2b);

            let synth_d = |rng: &mut SplitMix64, deg: usize, rounds: usize| -> (BinExt, Vec<Vec<BinExt>>, Vec<BinExt>) {
                let init = ext(rng);
                let mut cur = init;
                let mut msgs = Vec::new();
                let mut chals = Vec::new();
                for _ in 0..rounds {
                    let mut coeffs: Vec<BinExt> = (0..=deg).map(|_| ext(rng)).collect();
                    let mut s = cur;
                    for &c in &coeffs[2..] { s ^= c; }
                    coeffs[1] = s;
                    let eval = |x: BinExt| coeffs.iter().rev().fold(BinExt::ZERO, |a, &c| (a * x) ^ c);
                    let full: Vec<BinExt> = (0..=deg).map(|j| eval(BinExt::domain_node(j as u64))).collect();
                    msgs.push(encode_round_evals(&full));
                    let r = ext(rng);
                    cur = eval(r);
                    chals.push(r);
                }
                (init, msgs, chals)
            };
            let (il_a, ml_a, rl_a) = synth_d(&mut rng, 2, 2);
            let (il_b, ml_b, rl_b) = synth_d(&mut rng, 2, 2);
            let fin_la = fill_sumcheck_deg2_lagrange(&mut w, 10, il_a, &ml_a, &rl_a);
            fill_sumcheck_deg2_lagrange_boundary(&mut w, 12, fin_la, il_b);
            fill_sumcheck_deg2_lagrange(&mut w, 13, il_b, &ml_b, &rl_b);

            let (ig_a, ig_b) = (ext(&mut rng), ext(&mut rng));
            let fin_ga = fill_sumcheck_gruen(
                &mut w, 20, ig_a,
                &(0..4).map(|_| ext(&mut rng)).collect::<Vec<_>>(),
                &(0..2).map(|_| ext(&mut rng)).collect::<Vec<_>>(),
                &(0..2).map(|_| ext(&mut rng)).collect::<Vec<_>>(),
            );
            fill_sumcheck_gruen_boundary(&mut w, 22, fin_ga, ig_b);
            fill_sumcheck_gruen(
                &mut w, 23, ig_b,
                &(0..4).map(|_| ext(&mut rng)).collect::<Vec<_>>(),
                &(0..2).map(|_| ext(&mut rng)).collect::<Vec<_>>(),
                &(0..2).map(|_| ext(&mut rng)).collect::<Vec<_>>(),
            );

            let (i3_a, m3_a, r3_a) = synth_d(&mut rng, 3, 2);
            let (i3_b, m3_b, r3_b) = synth_d(&mut rng, 3, 2);
            let fin_3a = fill_sumcheck_deg3(&mut w, 30, i3_a, &m3_a, &r3_a);
            fill_sumcheck_deg3_boundary(&mut w, 32, fin_3a, i3_b);
            fill_sumcheck_deg3(&mut w, 33, i3_b, &m3_b, &r3_b);

            let (i4_a, i4_b) = (ext(&mut rng), ext(&mut rng));
            let m4_a: Vec<[BinExt; 4]> = (0..2).map(|_| core::array::from_fn(|_| ext(&mut rng))).collect();
            let c4_a: Vec<BinExt> = (0..2).map(|_| ext(&mut rng)).collect();
            let m4_b: Vec<[BinExt; 4]> = (0..2).map(|_| core::array::from_fn(|_| ext(&mut rng))).collect();
            let c4_b: Vec<BinExt> = (0..2).map(|_| ext(&mut rng)).collect();
            let fin_4a = fill_sumcheck_deg4_monomial(&mut w, 40, 50, i4_a, &m4_a, &c4_a);
            fill_sumcheck_deg4_monomial_boundary(&mut w, 42, 52, fin_4a, i4_b);
            fill_sumcheck_deg4_monomial(&mut w, 43, 53, i4_b, &m4_b, &c4_b);

            // Degree-3 monomial `[c0, c2, c3]`: the next claim is `q(r)`, `q(0) + q(1) = claim`.
            let m3m: Vec<[BinExt; 3]> = (0..4).map(|_| core::array::from_fn(|_| ext(&mut rng))).collect();
            let c3m: Vec<BinExt> = (0..4).map(|_| ext(&mut rng)).collect();
            let (i3m_a, i3m_b) = (ext(&mut rng), ext(&mut rng));
            let expect = |init: BinExt, m: &[[BinExt; 3]], c: &[BinExt]| {
                m.iter().zip(c).fold(init, |claim, (&[c0, c2, c3], &r)| {
                    let c1 = claim ^ c2 ^ c3;
                    c0 ^ c1 * r ^ c2 * r.square() ^ c3 * r.square() * r
                })
            };
            let fin_3m_a = fill_sumcheck_deg3_monomial(&mut w, 60, i3m_a, &m3m[..2], &c3m[..2]);
            assert_eq!(fin_3m_a, expect(i3m_a, &m3m[..2], &c3m[..2]));
            fill_sumcheck_deg3_monomial_boundary(&mut w, 62, fin_3m_a, i3m_b);
            let fin_3m_b = fill_sumcheck_deg3_monomial(&mut w, 63, i3m_b, &m3m[2..], &c3m[2..]);
            assert_eq!(fin_3m_b, expect(i3m_b, &m3m[2..], &c3m[2..]));

            reg.check_witness(&w).unwrap();
            // A changed `c3` of the first monomial round is refused.
            let mut bad = w.clone();
            let c3_word = ((60 << 3) | 3) * 8;
            bad[c3_word] ^= 1;
            assert!(reg.check_witness(&bad).is_err());
        }

        // 3. FinalMleLayout (`final_vars = 12`)
        {
            let layout = Layout::new(&[("fm", 23)]).unwrap(); // 2048 lanes x 8 slots
            let seg = layout.id("fm").unwrap();
            let mut reg = RowBinExtRegion::new(seg, 11, 3);
            let fm = FinalMleLayout { coeffs_base: 0, fold_base: 512 };
            fm.emit_rows(&mut reg);
            let mut seg_w = vec![0u64; layout.words()];
            let coeffs: Vec<BinExt> = (0..4096).map(|_| ext(&mut rng)).collect();
            let r_hi: Vec<BinExt> = (0..12).map(|_| ext(&mut rng)).collect();
            let got_mle = fm.fill(&mut seg_w, &coeffs, &r_hi);
            let mut hyp = coeffs.clone();
            for h in 0..12usize {
                let half = 1usize << h;
                for blk in hyp.chunks_exact_mut(half << 1) {
                    let (lo, hi) = blk.split_at_mut(half);
                    for (a, b) in lo.iter().zip(hi.iter_mut()) {
                        *b ^= *a;
                    }
                }
            }
            assert_eq!(got_mle, mle_eval(&hyp, &r_hi));
            reg.check_witness(&seg_w).unwrap();
        }

    }

    /// The layer-0 and layer-1 fold gadgets compute the affine fold of the native verifier
    /// (`dsig_binfield::pcs::fold_pair` at `(twiddle(s, j), point(s + 1, j))`) and refuse a changed
    /// `beta y` product, the scalar fold's output, and a final codeword without the high
    /// coefficient's term.
    #[test]
    fn affine_fold_gadgets_match_the_native_fold() {
        let mut rng = SplitMix64::new(0xAFF1);
        let ext = |rng: &mut SplitMix64| BinExt([(); 5].map(|_| GF2_64(rng.next_u64())));
        // The affine fold of every opened pair, against `dsig_binfield::pcs::fold_pair` at `(twiddle(s, j), point(s + 1, j))`, and the
        //    layer-1 output against `cw_low + c_H * L_q`.
        {
            use dsig_binfield::pcs::fold_pair;
            let subs = Subspaces::coset(23, 23);
            let g0_invs = subspace_g0_invs(23, 23);
            let qn = 8usize;
            // Odd queries have the top bit set, so their `L_q` is not zero.
            let queries0: Vec<usize> = (0..qn).map(|i| ((i * 1337 + 42) | ((i & 1) << 16)) & ((1 << 17) - 1)).collect();
            let queries1: Vec<usize> = queries0.iter().map(|&q| q >> 4).collect();
            let alphas0: [BinExt; 6] = core::array::from_fn(|_| ext(&mut rng));
            let betas0: [BinExt; 6] = core::array::from_fn(|_| ext(&mut rng));
            let alphas1: [BinExt; 4] = core::array::from_fn(|_| ext(&mut rng));
            let betas1: [BinExt; 4] = core::array::from_fn(|_| ext(&mut rng));
            let fibs0: Vec<[GF2_64; 64]> = (0..qn).map(|_| core::array::from_fn(|_| GF2_64(rng.next_u64()))).collect();
            let fibs1: Vec<[BinExt; 16]> = (0..qn).map(|_| core::array::from_fn(|_| ext(&mut rng))).collect();
            let fold = |mut cur: Vec<BinExt>, q: usize, step0: usize, alphas: &[BinExt], betas: &[BinExt]| {
                let k = cur.len().trailing_zeros() as usize;
                for local in 0..k {
                    let base_j = q << (k - 1 - local);
                    let s = step0 + local;
                    cur = (0..cur.len() / 2)
                        .map(|u| {
                            let j = base_j + u;
                            fold_pair(cur[2 * u], cur[2 * u + 1], subs.twiddle(s, j), subs.point(s + 1, j), alphas[local], betas[local])
                        })
                        .collect();
                }
                cur[0]
            };

            let layout0 = Layout::new(&[("f0", 20)]).unwrap(); // 256 lanes
            let mut reg0 = RowBinExtRegion::new(layout0.id("f0").unwrap(), 8, 3);
            reg0.packed_gf64_slots = 0b11;
            let s0 = Layer0BaseFoldLayout { q_count: qn };
            assert!(s0.total_lanes() <= 256);
            s0.emit_rows(&mut reg0, &subs, &g0_invs);
            let mut w0 = vec![0u64; layout0.words()];
            let got0 = s0.fill(&mut w0, &queries0, &fibs0, &alphas0, &betas0, &subs, &g0_invs);
            reg0.check_witness(&w0).unwrap();
            for (idx, &q) in queries0.iter().enumerate() {
                let fib: Vec<BinExt> = fibs0[idx].iter().map(|&x| BinExt::from_gf64(x)).collect();
                assert_eq!(got0[idx], fold(fib, q, 0, &alphas0, &betas0));
            }
            // Refusals: a changed `beta y` product, a fold output of the scalar fold (`beta = 0`)
            // in place of the affine one.
            let mut bad = w0.clone();
            let v = RowBinExtRegion::read_slot(&bad, 3, s0.m_base() + 3, 4);
            RowBinExtRegion::write_slot(&mut bad, 3, s0.m_base() + 3, 4, v ^ BinExt::ONE);
            assert!(reg0.check_witness(&bad).is_err());
            let mut scalar = vec![0u64; layout0.words()];
            let got_scalar = s0.fill(&mut scalar, &queries0, &fibs0, &alphas0, &[BinExt::ZERO; 6], &subs, &g0_invs);
            assert_ne!(got_scalar[0], got0[0]);
            let mut bad = w0.clone();
            let (ol, os) = s0.out_loc(0);
            RowBinExtRegion::write_slot(&mut bad, 3, ol, os, got_scalar[0]);
            assert!(reg0.check_witness(&bad).is_err());

            let layout1 = Layout::new(&[("f1", 18)]).unwrap(); // 64 lanes
            let mut reg1 = RowBinExtRegion::new(layout1.id("f1").unwrap(), 6, 3);
            reg1.packed_gf64_slots = 1 << 7;
            let s1 = Layer1BaseFoldLayout { fiber_base: 0, fold_base: 2 * qn, chal_lane: 4 * qn, q_count: qn };
            assert!(s1.end_lane() <= 64);
            s1.emit_rows(&mut reg1, &subs, &g0_invs);
            let high = ext(&mut rng);
            let expect1: Vec<BinExt> = queries1.iter().zip(&fibs1).map(|(&q1, f)| fold(f.to_vec(), q1, 6, &alphas1, &betas1)).collect();
            // `L_q` is the step-22 coordinate of the query's final-domain point (`d_final = 13` here).
            for &q1 in &queries1 {
                let y9 = subs.point(10, q1);
                assert_eq!(Layer1BaseFoldLayout::high_coordinate(y9, &g0_invs), subs.point(22, q1 >> 12));
            }
            let cw_low: Vec<BinExt> = queries1
                .iter()
                .zip(&expect1)
                .map(|(&q1, &e)| e ^ high.mul_gf64(subs.point(22, q1 >> 12)))
                .collect();
            let mut w1 = vec![0u64; layout1.words()];
            let got1 = s1.fill(&mut w1, &queries1, &fibs1, &alphas1, &betas1, high, &cw_low, &subs, &g0_invs);
            assert_eq!(got1, expect1);
            reg1.check_witness(&w1).unwrap();
            // Refusals: the codeword without the high coefficient's term, and another high coefficient.
            let mut bad = w1.clone();
            assert_ne!(cw_low[1], expect1[1]);
            RowBinExtRegion::write_slot(&mut bad, 3, s1.cw_base() + 1, 0, expect1[1]);
            assert!(reg1.check_witness(&bad).is_err());
            let mut bad = w1.clone();
            let (hl, hs) = s1.high_loc();
            RowBinExtRegion::write_slot(&mut bad, 3, hl, hs, high ^ BinExt::ONE);
            assert!(reg1.check_witness(&bad).is_err());
        }
    }
}
