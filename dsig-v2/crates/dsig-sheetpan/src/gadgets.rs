//! High-throughput SIMD `RowBinExtRegion` gadgets for flat `SpineStep` recursive verification:
//! 1. [`SumcheckChainGadget`]: degree-2 (`[c0, c2]`), Gruen (`[c1, c2]`), and degree-3 (`[p0, p2, p3]`);
//! 2. [`SumcheckHighDegLayout`]: degree-8 (`bshout.prod`) and degree-9 (`SelfShout.prod`) Lagrange
//!    chains using zero-mul char-2 pair polynomials `q_m(r) = r^2 ^ r ^ C_m`;
//! 3. [`KeccakGkrLayout`]: power-of-2 aligned 12-layer `TurboShake12` Keccak-GKR verifier
//!    (`iota_eval`, `ChiGate::eval`, and `ChiGate::wiring_eval` via side-by-side `8x8` Karatsuba);
//! 4. [`FinalMleLayout`]: 10-step binary-tree `final_mle` evaluation;
//! 5. [`Layer0BaseFoldLayout`] & [`Layer1BaseFoldLayout`]: the affine BaseFold
//!    `lo + (alpha + x + beta y)(lo + hi)` with the in-circuit Frobenius twiddle recurrence
//!    `(tw^2 ^ tw) * g0_inv[s] == tw_next` (which is also `y = f(x)`).

use dsig_binfield::{BinExt, GF2_64};
use dsig_field::Field;
use dsig_field::keccak::{PI_SRC, RC, RHO};
use dsig_slab::SegId;

use crate::structured::{LaneRef, LinkRangeRule, RowBinExtLin, RowBinExtRegion, RowBinExtTerm};

/// Unpacked view of a non-mixed `TurboShake12` [`dsig_keccak_gkr::GkrProof`] decoded from canonical
/// `to_bytes()` wire representation.
#[derive(Clone, Debug)]
pub struct UnpackedGkrLayer {
    pub main: Vec<BinExt>,
    pub finals: [BinExt; 3],
    pub wiring: Vec<BinExt>,
    pub below: BinExt,
}

#[derive(Clone, Debug)]
pub struct UnpackedGkrProof {
    pub log_instances: usize,
    pub top: BinExt,
    pub layers: Vec<UnpackedGkrLayer>,
}

/// Unpack a `TurboShake12` `GkrProof` from its canonical byte encoding.
pub fn unpack_turboshake12_gkr_proof(proof: &dsig_keccak_gkr::GkrProof) -> Option<UnpackedGkrProof> {
    let bytes = proof.to_bytes();
    if bytes.len() < 2 || bytes[0] != 1 {
        return None;
    }
    let log_instances = bytes[1] as usize;
    let n = 11 + log_instances;
    let mut rest = &bytes[2..];
    let mut take = |count: usize| -> Option<Vec<BinExt>> {
        let (head, tail) = rest.split_at_checked(count * dsig_binfield::BIN_EXT_BYTES)?;
        rest = tail;
        Some(
            head.chunks_exact(dsig_binfield::BIN_EXT_BYTES)
                .map(|c| BinExt::from_bytes(c.try_into().unwrap()))
                .collect(),
        )
    };
    let top = take(1)?[0];
    let mut layers = Vec::with_capacity(12);
    for _ in 0..12 {
        let main = take(2 * n)?;
        let fin_v = take(3)?;
        let wiring = take(2 * 11)?;
        let below = take(1)?[0];
        layers.push(UnpackedGkrLayer { main, finals: [fin_v[0], fin_v[1], fin_v[2]], wiring, below });
    }
    if !rest.is_empty() {
        return None;
    }
    Some(UnpackedGkrProof { log_instances, top, layers })
}

/// Bit positions that can ever be set in any FIPS 202 `Keccak-f[1600]` round constant `RC[0..24]`.
pub const KECCAK_RC_BITS: [usize; 7] = [0, 1, 3, 7, 15, 31, 63];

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
/// [`dsig_binfield::pcs::Subspaces::new`], satisfying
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
// 3. KeccakGkrLayout: 100% power-of-2 aligned 12-layer TurboShake12 verifier (`~330` rows, `1,024` lanes)
// ------------------------------------------------------------------------------------------------

pub const KECCAK_GKR_LAYERS: usize = 12;
pub const KECCAK_GKR_STRIDE: usize = 16;

/// Inputs for one layer (`l_idx in 0..12`, GKR layer `12 - l_idx`, `RC[23 - l_idx]`) of [`KeccakGkrLayout`].
#[derive(Clone, Debug)]
pub struct KeccakLayerInputs {
    pub rx: [BinExt; 11],
    pub rho_x: [BinExt; 11],
    pub ru: [BinExt; 11],
    pub gamma: BinExt,
    pub finals: [BinExt; 3],
    pub claim_in: BinExt,
    pub main_init: BinExt,
    pub main_final: BinExt,
    pub wire_init: BinExt,
    pub wire_final: BinExt,
    pub below: BinExt,
}

fn keccak_used_rotations() -> Vec<usize> {
    let mut used = [false; 64];
    for &rot in &RHO {
        let r = rot as usize;
        used[r] = true;
        used[(r + 1) & 63] = true;
    }
    (0..64).filter(|&r| used[r]).collect()
}

/// 100% power-of-2 aligned 12-layer `TurboShake12` Keccak-GKR verifier (`<= 1,024` lanes, `<= 335` rows,
/// `<= 4` terms per row) using side-by-side `K_EQ3` (`64`-aligned), `K_KARAT` (`32`-aligned),
/// `K_EQ25` (`32`-aligned), and materialized `c_lo`/`hi_rot`/`c_u`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct KeccakGkrLayout {
    /// Must be a multiple of `64` inside its `RowBinExtRegion`.
    pub base_lane: usize,
    pub seg: SegId,
    /// Fixed lane/slot holding `nz_bit` (`0` at genesis, `1` at `height >= 1`).
    pub nz_bit_lane: usize,
    pub nz_bit_slot: u32,
}

// Fixed relative lane offsets inside `KeccakGkrLayout` (all power-of-2 aligned!).
const KG_IN_OFF: usize = 0;       // 11 * 16 = 176 lanes (`0..176`, inputs + iota + chi + wire_check)
const KG_EQ3_OFF: usize = 192;    // 64 lanes (`192..256`, 4 tables side-by-side: X_lo, X_hi, U_lo, U_hi)
const KG_KARAT_OFF: usize = 256;  // 6 * 32 = 192 lanes (`256..448`: 4*32 Karat prods + 2*32 materialized c_lo/c_hi)
const KG_EQ25_OFF: usize = 448;   // 5 * 32 = 160 lanes (`448..608`: 1*32 inputs + 4*32 E_lane_x/E_lane_u)
const KG_HIROT_PACKED: usize = 176; // 16 lanes (`176..192`: materialized `hi_rot[0..8]`)
const KG_CU_PACKED: usize = 608;    // 16 lanes (`608..624`: materialized `c_u[0..5]`)
const KG_ZTW_PACKED: usize = 624;   // 26 * 16 = 416 lanes (`624..1040`: Z, T, W)

impl KeccakGkrLayout {
    pub const NUM_LANES: usize = KG_ZTW_PACKED + 26 * 16; // 1,040 lanes!

    /// Slot `(lane, slot)` for each input block `blk in 0..7`, `slot in 0..8`, `l_idx in 0..12`.
    pub fn input_loc(&self, blk: usize, slot: usize, l_idx: usize) -> (usize, usize) {
        (self.base_lane + KG_IN_OFF + blk * 16 + l_idx, slot)
    }

    /// Emit the 6 `LinkRangeRule`s feeding `K_EQ3` and `K_EQ25` inputs from `K_IN` (`count = 12`).
    pub fn emit_input_links(&self, out: &mut Vec<LinkRangeRule>) {
        let b = self.base_lane;
        let link3 = |src_l: usize, src_s: usize, dst_l: usize| -> LinkRangeRule {
            let mut pairs = Vec::with_capacity(15);
            for k in 0..3usize {
                for limb in 0..5usize {
                    pairs.push(((src_s + k) * 8 + limb, k * 8 + limb));
                }
            }
            LinkRangeRule {
                src_seg: self.seg,
                src_word_base: src_l * 64,
                src_stride_log: 6,
                dst_seg: self.seg,
                dst_word_base: dst_l * 64,
                dst_stride_log: 6,
                count: KECCAK_GKR_LAYERS,
                word_pairs: pairs,
            }
        };
        // `K_EQ3`: X_lo (`rho_x[0..3]` at blk 2 s 0..3), X_hi (`rho_x[3..6]` at blk 2 s 3..6),
        //          U_lo (`ru[0..3]` at blk 4 s 0..3), U_hi (`ru[3..6]` at blk 4 s 3..6).
        out.push(link3(b + 2 * 16, 0, b + KG_EQ3_OFF));
        out.push(link3(b + 2 * 16, 3, b + KG_EQ3_OFF + 16));
        out.push(link3(b + 4 * 16, 0, b + KG_EQ3_OFF + 32));
        out.push(link3(b + 4 * 16, 3, b + KG_EQ3_OFF + 48));

        // `K_EQ25`: `rho_x[6..11]` (blk 2 s 6..8 + blk 3 s 0..3) -> `KG_EQ25_OFF + 0..12`,
        //           `ru[6..11]` (blk 4 s 6..8 + blk 5 s 0..3) -> `KG_EQ25_OFF + 16..28`.
        for (src_blk_lo, dst_off) in [(2usize, 0usize), (4usize, 16usize)] {
            let mut p_lo = Vec::with_capacity(10);
            for k in 0..2usize {
                for limb in 0..5usize {
                    p_lo.push(((6 + k) * 8 + limb, k * 8 + limb));
                }
            }
            out.push(LinkRangeRule {
                src_seg: self.seg,
                src_word_base: (b + src_blk_lo * 16) * 64,
                src_stride_log: 6,
                dst_seg: self.seg,
                dst_word_base: (b + KG_EQ25_OFF + dst_off) * 64,
                dst_stride_log: 6,
                count: KECCAK_GKR_LAYERS,
                word_pairs: p_lo,
            });
            let mut p_hi = Vec::with_capacity(15);
            for k in 0..3usize {
                for limb in 0..5usize {
                    p_hi.push((k * 8 + limb, (2 + k) * 8 + limb));
                }
            }
            out.push(LinkRangeRule {
                src_seg: self.seg,
                src_word_base: (b + (src_blk_lo + 1) * 16) * 64,
                src_stride_log: 6,
                dst_seg: self.seg,
                dst_word_base: (b + KG_EQ25_OFF + dst_off) * 64,
                dst_stride_log: 6,
                count: KECCAK_GKR_LAYERS,
                word_pairs: p_hi,
            });
        }
    }

    pub fn emit_rows(&self, reg: &mut RowBinExtRegion) {
        assert_eq!(reg.seg, self.seg);
        assert!(self.base_lane.is_multiple_of(64));
        let base = self.base_lane;
        let nz = RowBinExtLin::zero().with_term(RowBinExtTerm {
            slot: self.nz_bit_slot,
            frob: 0,
            gf64_word: None,
            lane_ref: LaneRef::Fixed(self.nz_bit_lane as u32),
        });

        // Helper: `RowBinExtLin` referencing `(abs_off_from_base, slot)` relative to `base`.
        let abs_ref = |off: usize, sl: u32| -> RowBinExtLin {
            if off == 0 {
                RowBinExtLin::same(sl)
            } else {
                RowBinExtLin::zero().with_term(RowBinExtTerm::shifted(sl, 0, off as i32))
            }
        };
        let emit_mul_at = |reg: &mut RowBinExtRegion, dst_off: usize, cnt: usize, dst_sl: u32, a: &RowBinExtLin, b: &RowBinExtLin| {
            let d = -(dst_off as i32);
            reg.push_mul(base + dst_off, cnt, shift_lin(a, d), shift_lin(b, d), RowBinExtLin::same(dst_sl));
        };
        let emit_lin_at = |reg: &mut RowBinExtRegion, dst_off: usize, cnt: usize, dst_sl: u32, rhs: &RowBinExtLin| {
            let d = -(dst_off as i32);
            reg.push_lin(base + dst_off, cnt, shift_lin(rhs, d).with_term(RowBinExtTerm::same(dst_sl)));
        };

        // --- 1. `K_IN` + `iota_eval` + `ChiGate::eval` (`11` blocks of `16`, `active_count = 12`) ---
        let rx: [RowBinExtLin; 11] = core::array::from_fn(|i| {
            if i < 8 { abs_ref(0, i as u32) } else { abs_ref(16, (i - 8) as u32) }
        });
        let gamma = abs_ref(16, 3);
        let g2 = RowBinExtLin::zero().with_term(RowBinExtTerm::shifted(3, 1, 16));
        let finals = [abs_ref(16, 4), abs_ref(16, 5), abs_ref(16, 6)];
        let claim_in = abs_ref(16, 7);
        let main_init = abs_ref(3 * 16, 3);
        let main_final = abs_ref(3 * 16, 4);
        let wire_final = abs_ref(3 * 16, 6);
        let below = abs_ref(3 * 16, 7);
        let rc_bits: [RowBinExtLin; 7] = core::array::from_fn(|i| abs_ref(6 * 16, i as u32));

        let mut in_cur = 7 * 8usize;
        let mut alloc_in = || -> (usize, u32) {
            let idx = in_cur;
            in_cur += 1;
            ((idx / 8) * 16, (idx % 8) as u32)
        };
        let mut pref_1: Vec<RowBinExtLin> = Vec::with_capacity(7);
        pref_1.push(RowBinExtLin::constant(BinExt::ONE));
        pref_1.push(rx[0].clone());
        for k in 2..=6 {
            let (off, sl) = alloc_in();
            emit_mul_at(reg, off, 12, sl, &pref_1[k - 1], &rx[k - 1]);
            pref_1.push(abs_ref(off, sl));
        }
        let mut suff_0 = vec![RowBinExtLin::zero(); 11];
        suff_0[10] = RowBinExtLin::constant(BinExt::ONE).xor_with(&rx[10]);
        for k in (0..10).rev() {
            let (off, sl) = alloc_in();
            let one_rx = RowBinExtLin::constant(BinExt::ONE).xor_with(&rx[k]);
            emit_mul_at(reg, off, 12, sl, &suff_0[k + 1], &one_rx);
            suff_0[k] = abs_ref(off, sl);
        }
        let mut iota = RowBinExtLin::zero();
        for k in 0..7 {
            let (oe, se) = alloc_in();
            emit_mul_at(reg, oe, 12, se, &pref_1[k], &suff_0[k]);
            let (or, sr) = alloc_in();
            emit_mul_at(reg, or, 12, sr, &rc_bits[k], &abs_ref(oe, se));
            iota = iota.xor_with(&abs_ref(or, sr));
        }
        // Check `nz * (main_init ^ claim_in ^ iota) == 0`.
        let main_diff = main_init.xor_with(&claim_in).xor_with(&iota);
        reg.push_mul(base + 6 * 16, 12, nz.clone(), shift_lin(&main_diff, -(6 * 16)), RowBinExtLin::zero());

        // `ChiGate::eval`: `finals[1] * finals[2]` in `(6*16, slot 7)`.
        emit_mul_at(reg, 6 * 16, 12, 7, &finals[1], &finals[2]);
        let chi_diff = main_final.xor_with(&finals[0]).xor_with(&finals[2]).xor_with(&abs_ref(6 * 16, 7));
        reg.push_mul(base + 6 * 16, 12, nz.clone(), shift_lin(&chi_diff, -(6 * 16)), RowBinExtLin::zero());

        // --- 2. `K_EQ3` (`64` lanes at `KG_EQ3_OFF`: X_lo, X_hi, U_lo, U_hi in parallel, `5` rows!) ---
        // Each lane holds `slots 0, 1, 2 = v0, v1, v2`; computes `slot 3 = m01`, `slots 4..8 = hi[0..4]`.
        reg.push_mul(base + KG_EQ3_OFF, 64, RowBinExtLin::same(0), RowBinExtLin::same(1), RowBinExtLin::same(3));
        let e2_same = [
            RowBinExtLin::constant(BinExt::ONE)
                .with_term(RowBinExtTerm::same(0))
                .with_term(RowBinExtTerm::same(1))
                .with_term(RowBinExtTerm::same(3)),
            RowBinExtLin::same(0).with_term(RowBinExtTerm::same(3)),
            RowBinExtLin::same(1).with_term(RowBinExtTerm::same(3)),
            RowBinExtLin::same(3),
        ];
        for u in 0..4usize {
            reg.push_mul(base + KG_EQ3_OFF, 64, e2_same[u].clone(), RowBinExtLin::same(2), RowBinExtLin::same((4 + u) as u32));
        }

        // --- 3. `K_KARAT` (`c_lo` at `0..12`, `c_hi` at `16..28` in `32`-aligned blocks at `KG_KARAT_OFF`) ---
        // Relative to `KG_KARAT_OFF` (offset 0 for `c_lo`, +16 for `c_hi`):
        // `X` is at `KG_EQ3_OFF` (`shift = KG_EQ3_OFF - KG_KARAT_OFF = -64`),
        // `U` is at `KG_EQ3_OFF + 32` (`shift = -32`).
        let eq3_of = |off: usize| -> [RowBinExtLin; 8] {
            let v0 = abs_ref(off, 0);
            let v1 = abs_ref(off, 1);
            let m01 = abs_ref(off, 3);
            let hi = [abs_ref(off, 4), abs_ref(off, 5), abs_ref(off, 6), abs_ref(off, 7)];
            let e2_0 = RowBinExtLin::constant(BinExt::ONE).xor_with(&v0).xor_with(&v1).xor_with(&m01);
            let e2_1 = v0.xor_with(&m01);
            let e2_2 = v1.xor_with(&m01);
            let e2_3 = m01;
            [
                e2_0.xor_with(&hi[0]),
                e2_1.xor_with(&hi[1]),
                e2_2.xor_with(&hi[2]),
                e2_3.xor_with(&hi[3]),
                hi[0].clone(),
                hi[1].clone(),
                hi[2].clone(),
                hi[3].clone(),
            ]
        };
        let x_eq3 = eq3_of(KG_EQ3_OFF);
        let u_eq3 = eq3_of(KG_EQ3_OFF + 32);
        let u_rev: [RowBinExtLin; 8] = core::array::from_fn(|i| u_eq3[7 - i].clone());

        let mut k_next = 0usize;
        let c_lin = karatsuba_lin_strided(&x_eq3, &u_rev, reg, base, KG_KARAT_OFF, 32, 32, &mut k_next);
        debug_assert_eq!(k_next, 27);
        // Materialize `c_lo[0..15]` (at `0..12`) and `c_hi[0..15]` (at `16..28`) into blocks `4, 5` of `KG_KARAT_OFF` (`15` rows!).
        let c_mat_off = KG_KARAT_OFF + 4 * 32;
        for d in 0..15usize {
            let dst_off = c_mat_off + (d / 8) * 32;
            let dst_sl = (d % 8) as u32;
            emit_lin_at(reg, dst_off, 32, dst_sl, &c_lin[d]);
        }
        // Materialize `hi_rot[0..8]` into `KG_HIROT_PACKED` (`16` lanes, `active_count = 12`, `8` linear rows).
        // `c_hi[d]` is at `c_mat_off + 16 + (d/8)*32`, `slot d%8`!
        let c_lo_ref = |d: usize| abs_ref(c_mat_off + (d / 8) * 32, (d % 8) as u32);
        let c_hi_ref = |d: usize| abs_ref(c_mat_off + 16 + (d / 8) * 32, (d % 8) as u32);
        for r in 0..8usize {
            let hr = if r == 0 { c_hi_ref(7) } else { c_hi_ref(7 + r).xor_with(&c_hi_ref(r - 1)) };
            emit_lin_at(reg, KG_HIROT_PACKED, 12, r as u32, &hr);
        }
        let hi_rot_ref = |r: usize| abs_ref(KG_HIROT_PACKED, r as u32);

        // --- 4. `K_EQ25` (`E_lane_x` at `0..12`, `E_lane_u` at `16..28` in `32`-aligned blocks at `KG_EQ25_OFF`) ---
        // Block 0 (`KG_EQ25_OFF`): `slots 0..5 = v0..v4`, `slot 5 = m01`, `slot 6 = m34`, `slot 7 = q24`.
        // Block 1 (`+32`): `slots 0..4 = hi[0..4]` (eq3), `slots 4..8 = q0[0..4]`.
        // Block 2 (`+64`): `slots 0..4 = q0[4..8]`, `slots 4..8 = q1[0..4]`.
        // Block 3 (`+96`): `slots 0..4 = q1[4..8]`, `slots 4..8 = q2[0..4]`.
        // Block 4 (`+128`): `slots 0..4 = q2[4..8]` (`4` spare slots).
        let eq25_v: [RowBinExtLin; 5] = core::array::from_fn(|i| abs_ref(KG_EQ25_OFF, i as u32));
        emit_mul_at(reg, KG_EQ25_OFF, 32, 5, &eq25_v[0], &eq25_v[1]);
        let m01_25 = abs_ref(KG_EQ25_OFF, 5);
        let e2_25 = [
            RowBinExtLin::constant(BinExt::ONE).xor_with(&eq25_v[0]).xor_with(&eq25_v[1]).xor_with(&m01_25),
            eq25_v[0].xor_with(&m01_25),
            eq25_v[1].xor_with(&m01_25),
            m01_25,
        ];
        for u in 0..4usize {
            emit_mul_at(reg, KG_EQ25_OFF + 32, 32, u as u32, &e2_25[u], &eq25_v[2]);
        }
        let lo_25: [RowBinExtLin; 8] = core::array::from_fn(|u| {
            if u < 4 {
                e2_25[u].xor_with(&abs_ref(KG_EQ25_OFF + 32, u as u32))
            } else {
                abs_ref(KG_EQ25_OFF + 32, (u - 4) as u32)
            }
        });
        emit_mul_at(reg, KG_EQ25_OFF, 32, 6, &eq25_v[3], &eq25_v[4]);
        let m34 = abs_ref(KG_EQ25_OFF, 6);
        let hi0 = RowBinExtLin::constant(BinExt::ONE).xor_with(&eq25_v[3]).xor_with(&eq25_v[4]).xor_with(&m34);
        let hi1 = eq25_v[3].xor_with(&m34);
        let hi2 = eq25_v[4].xor_with(&m34);
        let hi3 = m34;

        let q_slot = |idx: usize| -> (usize, u32) {
            // idx 0..24 maps to slots 4..28 across blocks 1..5 (`+32 .. +160`), idx 24 maps to `(KG_EQ25_OFF, 7)`.
            if idx == 24 {
                (KG_EQ25_OFF, 7)
            } else {
                let s_abs = 4 + idx;
                (KG_EQ25_OFF + (1 + s_abs / 8) * 32, (s_abs % 8) as u32)
            }
        };
        for u in 0..8usize {
            let (o0, s0) = q_slot(u);
            emit_mul_at(reg, o0, 32, s0, &lo_25[u], &hi0);
            let (o1, s1) = q_slot(8 + u);
            emit_mul_at(reg, o1, 32, s1, &lo_25[u], &hi1);
            let (o2, s2) = q_slot(16 + u);
            emit_mul_at(reg, o2, 32, s2, &lo_25[u], &hi2);
        }
        let (o24, s24) = q_slot(24);
        emit_mul_at(reg, o24, 32, s24, &lo_25[0], &hi3);

        let e_lane_x: [RowBinExtLin; 25] = core::array::from_fn(|i| {
            let (o, s) = q_slot(i);
            abs_ref(o, s)
        });
        let e_lane_u: [RowBinExtLin; 25] = core::array::from_fn(|i| {
            let (o, s) = q_slot(i);
            abs_ref(o + 16, s)
        });

        // --- 5. Materialize `c_u[0..5]` into `KG_CU_PACKED` (`5` linear rows) ---
        for x in 0..5usize {
            let cu_x = e_lane_u[x]
                .xor_with(&e_lane_u[x + 5])
                .xor_with(&e_lane_u[x + 10])
                .xor_with(&e_lane_u[x + 15])
                .xor_with(&e_lane_u[x + 20]);
            emit_lin_at(reg, KG_CU_PACKED, 12, x as u32, &cu_x);
        }
        let c_u: [RowBinExtLin; 5] = core::array::from_fn(|x| abs_ref(KG_CU_PACKED, x as u32));

        // --- 6. `Z_shift[43]` (`81` muls), `T[25]` (`50` muls), `eg1+eg2+W_b*T` (`75` muls) in `KG_ZTW_PACKED` (`26 * 16`) ---
        let mut ztw_cur = 0usize;
        let mut alloc_ztw = || -> (usize, u32) {
            let idx = ztw_cur;
            ztw_cur += 1;
            (KG_ZTW_PACKED + (idx / 8) * 16, (idx % 8) as u32)
        };

        let used_rots = keccak_used_rotations();
        let mut z_shift: Vec<Option<RowBinExtLin>> = vec![None; 64];
        for &r in &used_rots {
            let r_lo = r & 7;
            let r_hi = r >> 3;
            let (o0, s0) = alloc_ztw();
            emit_mul_at(reg, o0, 12, s0, &c_lo_ref(7 + r_lo), &hi_rot_ref(r_hi));
            if r_lo == 0 {
                z_shift[r] = Some(abs_ref(o0, s0));
            } else {
                let (o1, s1) = alloc_ztw();
                emit_mul_at(reg, o1, 12, s1, &c_lo_ref(r_lo - 1), &hi_rot_ref((r_hi + 1) & 7));
                z_shift[r] = Some(abs_ref(o0, s0).xor_with(&abs_ref(o1, s1)));
            }
        }

        let mut t_vec: Vec<RowBinExtLin> = Vec::with_capacity(25);
        for src in 0..25usize {
            let x = src % 5;
            let rot = RHO[src] as usize;
            let u0 = e_lane_u[src].xor_with(&c_u[(x + 4) % 5]);
            let u1 = &c_u[(x + 1) % 5];
            let (o0, s0) = alloc_ztw();
            emit_mul_at(reg, o0, 12, s0, &u0, z_shift[rot].as_ref().unwrap());
            let (o1, s1) = alloc_ztw();
            emit_mul_at(reg, o1, 12, s1, u1, z_shift[(rot + 1) & 63].as_ref().unwrap());
            t_vec.push(abs_ref(o0, s0).xor_with(&abs_ref(o1, s1)));
        }

        let mut eg1 = Vec::with_capacity(25);
        let mut eg2 = Vec::with_capacity(25);
        for i in 0..25 {
            let (o1, s1) = alloc_ztw();
            emit_mul_at(reg, o1, 12, s1, &gamma, &e_lane_x[i]);
            eg1.push(abs_ref(o1, s1));
            let (o2, s2) = alloc_ztw();
            emit_mul_at(reg, o2, 12, s2, &g2, &e_lane_x[i]);
            eg2.push(abs_ref(o2, s2));
        }

        let mut w_eval = RowBinExtLin::zero();
        for b_lane in 0..25usize {
            let (x, y) = (b_lane % 5, b_lane / 5);
            let p1 = (x + 4) % 5 + 5 * y;
            let p2 = (x + 3) % 5 + 5 * y;
            let wb = e_lane_x[b_lane].xor_with(&eg1[p1]).xor_with(&eg2[p2]);
            let (od, sd) = alloc_ztw();
            emit_mul_at(reg, od, 12, sd, &wb, &t_vec[PI_SRC[b_lane]]);
            w_eval = w_eval.xor_with(&abs_ref(od, sd));
        }
        // Final `w_eval * below == wire_final` gated by `nz_bit`.
        let (ow, sw) = alloc_ztw();
        emit_mul_at(reg, ow, 12, sw, &w_eval, &below);
        let wire_diff = wire_final.xor_with(&abs_ref(ow, sw));
        reg.push_mul(base + ow, 12, nz, shift_lin(&wire_diff, -(ow as i32)), RowBinExtLin::zero());
        debug_assert!(ztw_cur <= 26 * 8);
    }

    /// Fill all witness slots for all 12 layers inside `seg_words`.
    pub fn fill(&self, seg_words: &mut [u64], layers: &[KeccakLayerInputs; KECCAK_GKR_LAYERS]) {
        let base = self.base_lane;
        let used_rots = keccak_used_rotations();

        for (l_idx, inp) in layers.iter().enumerate() {
            let set = |seg_words: &mut [u64], lane_off: usize, sl: usize, v: BinExt| {
                RowBinExtRegion::write_slot(seg_words, 3, base + lane_off + l_idx, sl, v);
            };
            // 1. Inputs & iota & chi.
            for i in 0..8 {
                set(seg_words, 0, i, inp.rx[i]);
                set(seg_words, 2 * 16, i, inp.rho_x[i]);
                set(seg_words, 4 * 16, i, inp.ru[i]);
            }
            for i in 0..3 {
                set(seg_words, 16, i, inp.rx[8 + i]);
                set(seg_words, 3 * 16, i, inp.rho_x[8 + i]);
                set(seg_words, 5 * 16, i, inp.ru[8 + i]);
            }
            set(seg_words, 16, 3, inp.gamma);
            set(seg_words, 16, 4, inp.finals[0]);
            set(seg_words, 16, 5, inp.finals[1]);
            set(seg_words, 16, 6, inp.finals[2]);
            set(seg_words, 16, 7, inp.claim_in);
            set(seg_words, 3 * 16, 3, inp.main_init);
            set(seg_words, 3 * 16, 4, inp.main_final);
            set(seg_words, 3 * 16, 5, inp.wire_init);
            set(seg_words, 3 * 16, 6, inp.wire_final);
            set(seg_words, 3 * 16, 7, inp.below);

            let rc = RC[23 - l_idx];
            let rc_bits: [BinExt; 7] = core::array::from_fn(|k| BinExt::from_bit(((rc >> KECCAK_RC_BITS[k]) & 1) == 1));
            for k in 0..7 {
                set(seg_words, 6 * 16, k, rc_bits[k]);
            }
            set(seg_words, 6 * 16, 7, inp.finals[1] * inp.finals[2]);

            let mut in_cur = 7 * 8usize;
            let mut put_in = |seg_words: &mut [u64], v: BinExt| {
                let idx = in_cur;
                in_cur += 1;
                set(seg_words, (idx / 8) * 16, idx % 8, v);
                v
            };
            let mut pref_1 = [BinExt::ONE; 7];
            pref_1[1] = inp.rx[0];
            for k in 2..=6 {
                pref_1[k] = put_in(seg_words, pref_1[k - 1] * inp.rx[k - 1]);
            }
            let mut suff_0 = [BinExt::ZERO; 11];
            suff_0[10] = BinExt::ONE ^ inp.rx[10];
            for k in (0..10).rev() {
                suff_0[k] = put_in(seg_words, suff_0[k + 1] * (BinExt::ONE ^ inp.rx[k]));
            }
            for k in 0..7 {
                let ej_k = put_in(seg_words, pref_1[k] * suff_0[k]);
                put_in(seg_words, rc_bits[k] * ej_k);
            }

            // 2. K_EQ3 (4 tables at `KG_EQ3_OFF + {0, 16, 32, 48}`).
            let fill_eq3 = |seg_words: &mut [u64], off: usize, v: [BinExt; 3]| -> [BinExt; 8] {
                set(seg_words, off, 0, v[0]);
                set(seg_words, off, 1, v[1]);
                set(seg_words, off, 2, v[2]);
                let m01 = v[0] * v[1];
                set(seg_words, off, 3, m01);
                let e2 = [BinExt::ONE ^ v[0] ^ v[1] ^ m01, v[0] ^ m01, v[1] ^ m01, m01];
                let mut hi = [BinExt::ZERO; 4];
                for u in 0..4 {
                    hi[u] = e2[u] * v[2];
                    set(seg_words, off, 4 + u, hi[u]);
                }
                [e2[0] ^ hi[0], e2[1] ^ hi[1], e2[2] ^ hi[2], e2[3] ^ hi[3], hi[0], hi[1], hi[2], hi[3]]
            };
            let x_lo = fill_eq3(seg_words, KG_EQ3_OFF, [inp.rho_x[0], inp.rho_x[1], inp.rho_x[2]]);
            let x_hi = fill_eq3(seg_words, KG_EQ3_OFF + 16, [inp.rho_x[3], inp.rho_x[4], inp.rho_x[5]]);
            let u_lo = fill_eq3(seg_words, KG_EQ3_OFF + 32, [inp.ru[0], inp.ru[1], inp.ru[2]]);
            let u_hi = fill_eq3(seg_words, KG_EQ3_OFF + 48, [inp.ru[3], inp.ru[4], inp.ru[5]]);

            // 3. K_KARAT (`c_lo` at `+0`, `c_hi` at `+16`) + materialized `c_lo, c_hi, hi_rot`.
            let u_lo_rev: [BinExt; 8] = core::array::from_fn(|i| u_lo[7 - i]);
            let u_hi_rev: [BinExt; 8] = core::array::from_fn(|i| u_hi[7 - i]);
            let mut k_next = 0usize;
            let c_lo = karatsuba_fill_strided(&x_lo, &u_lo_rev, seg_words, base + KG_KARAT_OFF + l_idx, 32, &mut k_next);
            k_next = 0;
            let c_hi = karatsuba_fill_strided(&x_hi, &u_hi_rev, seg_words, base + KG_KARAT_OFF + 16 + l_idx, 32, &mut k_next);

            let c_mat_off = KG_KARAT_OFF + 4 * 32;
            for d in 0..15 {
                set(seg_words, c_mat_off + (d / 8) * 32, d % 8, c_lo[d]);
                set(seg_words, c_mat_off + 16 + (d / 8) * 32, d % 8, c_hi[d]);
            }
            let hi_rot: [BinExt; 8] = core::array::from_fn(|r| if r == 0 { c_hi[7] } else { c_hi[7 + r] ^ c_hi[r - 1] });
            for r in 0..8 {
                set(seg_words, KG_HIROT_PACKED, r, hi_rot[r]);
            }

            // 4. K_EQ25 (`E_lane_x` at `+0`, `E_lane_u` at `+16`).
            let fill_eq25 = |seg_words: &mut [u64], sub_off: usize, v: [BinExt; 5]| -> [BinExt; 25] {
                for i in 0..5 {
                    set(seg_words, KG_EQ25_OFF + sub_off, i, v[i]);
                }
                let m01 = v[0] * v[1];
                set(seg_words, KG_EQ25_OFF + sub_off, 5, m01);
                let e2 = [BinExt::ONE ^ v[0] ^ v[1] ^ m01, v[0] ^ m01, v[1] ^ m01, m01];
                let mut hi = [BinExt::ZERO; 4];
                for u in 0..4 {
                    hi[u] = e2[u] * v[2];
                    set(seg_words, KG_EQ25_OFF + 32 + sub_off, u, hi[u]);
                }
                let lo = [e2[0] ^ hi[0], e2[1] ^ hi[1], e2[2] ^ hi[2], e2[3] ^ hi[3], hi[0], hi[1], hi[2], hi[3]];
                let m34 = v[3] * v[4];
                set(seg_words, KG_EQ25_OFF + sub_off, 6, m34);
                let hi0 = BinExt::ONE ^ v[3] ^ v[4] ^ m34;
                let hi1 = v[3] ^ m34;
                let hi2 = v[4] ^ m34;
                let hi3 = m34;
                let mut out = [BinExt::ZERO; 25];
                let write_q = |seg_words: &mut [u64], idx: usize, val: BinExt| {
                    if idx == 24 {
                        set(seg_words, KG_EQ25_OFF + sub_off, 7, val);
                    } else {
                        let s_abs = 4 + idx;
                        set(seg_words, KG_EQ25_OFF + (1 + s_abs / 8) * 32 + sub_off, s_abs % 8, val);
                    }
                };
                for u in 0..8 {
                    out[u] = lo[u] * hi0;
                    write_q(seg_words, u, out[u]);
                    out[8 + u] = lo[u] * hi1;
                    write_q(seg_words, 8 + u, out[8 + u]);
                    out[16 + u] = lo[u] * hi2;
                    write_q(seg_words, 16 + u, out[16 + u]);
                }
                out[24] = lo[0] * hi3;
                write_q(seg_words, 24, out[24]);
                out
            };
            let e_lane_x = fill_eq25(seg_words, 0, [inp.rho_x[6], inp.rho_x[7], inp.rho_x[8], inp.rho_x[9], inp.rho_x[10]]);
            let e_lane_u = fill_eq25(seg_words, 16, [inp.ru[6], inp.ru[7], inp.ru[8], inp.ru[9], inp.ru[10]]);

            // 5. Materialized `c_u[0..5]`.
            let c_u: [BinExt; 5] = core::array::from_fn(|x| {
                let v = e_lane_u[x] ^ e_lane_u[x + 5] ^ e_lane_u[x + 10] ^ e_lane_u[x + 15] ^ e_lane_u[x + 20];
                set(seg_words, KG_CU_PACKED, x, v);
                v
            });

            // 6. Z_shift, T, eg1/eg2, W_b * T, w_eval * below.
            let mut ztw_cur = 0usize;
            let mut put_ztw = |seg_words: &mut [u64], v: BinExt| {
                let idx = ztw_cur;
                ztw_cur += 1;
                set(seg_words, KG_ZTW_PACKED + (idx / 8) * 16, idx % 8, v);
                v
            };
            let mut z_shift = [BinExt::ZERO; 64];
            for &r in &used_rots {
                let r_lo = r & 7;
                let r_hi = r >> 3;
                let p0 = put_ztw(seg_words, c_lo[7 + r_lo] * hi_rot[r_hi]);
                if r_lo == 0 {
                    z_shift[r] = p0;
                } else {
                    let p1 = put_ztw(seg_words, c_lo[r_lo - 1] * hi_rot[(r_hi + 1) & 7]);
                    z_shift[r] = p0 ^ p1;
                }
            }
            let mut t_vec = [BinExt::ZERO; 25];
            for src in 0..25usize {
                let x = src % 5;
                let rot = RHO[src] as usize;
                let p0 = put_ztw(seg_words, (e_lane_u[src] ^ c_u[(x + 4) % 5]) * z_shift[rot]);
                let p1 = put_ztw(seg_words, c_u[(x + 1) % 5] * z_shift[(rot + 1) & 63]);
                t_vec[src] = p0 ^ p1;
            }
            let g2 = inp.gamma.square();
            let mut eg1 = [BinExt::ZERO; 25];
            let mut eg2 = [BinExt::ZERO; 25];
            for i in 0..25 {
                eg1[i] = put_ztw(seg_words, inp.gamma * e_lane_x[i]);
                eg2[i] = put_ztw(seg_words, g2 * e_lane_x[i]);
            }
            let mut w_eval = BinExt::ZERO;
            for b_lane in 0..25usize {
                let (x, y) = (b_lane % 5, b_lane / 5);
                let p1 = (x + 4) % 5 + 5 * y;
                let p2 = (x + 3) % 5 + 5 * y;
                let wb = e_lane_x[b_lane] ^ eg1[p1] ^ eg2[p2];
                w_eval ^= put_ztw(seg_words, wb * t_vec[PI_SRC[b_lane]]);
            }
            put_ztw(seg_words, w_eval * inp.below);
        }

        // Fill padding lanes `12..16` for power-of-2 aligned `K_EQ3` (`64`), `K_KARAT` (`32`), and `K_EQ25` (`32`)
        // with zero inputs so their constant-`1` `eq(0, 0) = 1` terms satisfy all rows across the full block!
        let zero_3 = [BinExt::ZERO; 3];
        let zero_5 = [BinExt::ZERO; 5];
        for pad_idx in KECCAK_GKR_LAYERS..16 {
            let set_p = |seg_words: &mut [u64], lane_off: usize, sl: usize, v: BinExt| {
                RowBinExtRegion::write_slot(seg_words, 3, base + lane_off + pad_idx, sl, v);
            };
            let fill_eq3_p = |seg_words: &mut [u64], off: usize| -> [BinExt; 8] {
                for s in 0..8 {
                    set_p(seg_words, off, s, BinExt::ZERO);
                }
                let _ = zero_3;
                [BinExt::ONE, BinExt::ZERO, BinExt::ZERO, BinExt::ZERO, BinExt::ZERO, BinExt::ZERO, BinExt::ZERO, BinExt::ZERO]
            };
            let x_lo = fill_eq3_p(seg_words, KG_EQ3_OFF);
            let x_hi = fill_eq3_p(seg_words, KG_EQ3_OFF + 16);
            let u_lo = fill_eq3_p(seg_words, KG_EQ3_OFF + 32);
            let u_hi = fill_eq3_p(seg_words, KG_EQ3_OFF + 48);
            let u_rev: [BinExt; 8] = core::array::from_fn(|i| u_lo[7 - i]);
            let u_hi_rev: [BinExt; 8] = core::array::from_fn(|i| u_hi[7 - i]);
            let mut k_next = 0usize;
            let c_lo = karatsuba_fill_strided(&x_lo, &u_rev, seg_words, base + KG_KARAT_OFF + pad_idx, 32, &mut k_next);
            k_next = 0;
            let c_hi = karatsuba_fill_strided(&x_hi, &u_hi_rev, seg_words, base + KG_KARAT_OFF + 16 + pad_idx, 32, &mut k_next);
            let c_mat_off = KG_KARAT_OFF + 4 * 32;
            for d in 0..15 {
                set_p(seg_words, c_mat_off + (d / 8) * 32, d % 8, c_lo[d]);
                set_p(seg_words, c_mat_off + 16 + (d / 8) * 32, d % 8, c_hi[d]);
            }
            for sub_off in [0usize, 16usize] {
                for i in 0..5 {
                    set_p(seg_words, KG_EQ25_OFF + sub_off, i, zero_5[i]);
                }
                set_p(seg_words, KG_EQ25_OFF + sub_off, 5, BinExt::ZERO);
                set_p(seg_words, KG_EQ25_OFF + sub_off, 6, BinExt::ZERO);
                set_p(seg_words, KG_EQ25_OFF + sub_off, 7, BinExt::ZERO);
                for u in 0..4 {
                    set_p(seg_words, KG_EQ25_OFF + 32 + sub_off, u, BinExt::ZERO);
                }
                // `lo_25[0] = 1, hi0 = 1 -> q[0] = 1`, all other `q[1..24] = 0`.
                for idx in 0..24 {
                    let s_abs = 4 + idx;
                    let val = if idx == 0 { BinExt::ONE } else { BinExt::ZERO };
                    set_p(seg_words, KG_EQ25_OFF + (1 + s_abs / 8) * 32 + sub_off, s_abs % 8, val);
                }
            }
        }
    }
}

/// Single-`LaneKey` SSA `RowBinExtRegion(lane_vars = 4, slot_vars = 9)` 12-layer `TurboShake12`
/// Keccak-GKR verifier (`16` lanes x `512` slots, active lanes `0..12`, `tail_lane_end = 12`).
///
/// Every SSA row `i in 0..KG_SSA_ROWS (408)` enforces `A_i * B_i ^ slot(i) == 0` with `C_i = slot(i)`
/// alone (zero extra terms in `C_i`!), collapsing the entire `C`-side inner weight across 408 rows
/// into a single `eq_shifted_range(r_row, rho_slot, 0, 0, 408)` evaluation (`~6` VM lanes instead
/// of `204` `Dot2` lanes) with ZERO internal `LinkRangeRule`s!
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct KeccakGkrCompactLayout {
    pub seg: SegId,
}

impl KeccakGkrCompactLayout {
    pub const SLOT_VARS: usize = 9;
    pub const LANE_VARS: usize = 4;
    pub const IN_BASE: usize = 448;
    pub const SLOT_RX: usize = Self::IN_BASE; // 448..459 (11)
    pub const SLOT_RHO_X: usize = Self::SLOT_RX + 11; // 459..470 (11)
    pub const SLOT_RU: usize = Self::SLOT_RHO_X + 11; // 470..481 (11)
    pub const SLOT_GAMMA: usize = Self::SLOT_RU + 11; // 481
    pub const SLOT_FINALS: usize = Self::SLOT_GAMMA + 1; // 482..485 (3)
    pub const SLOT_CLAIM_IN: usize = Self::SLOT_FINALS + 3; // 485
    pub const SLOT_MAIN_INIT: usize = Self::SLOT_CLAIM_IN + 1; // 486
    pub const SLOT_MAIN_FINAL: usize = Self::SLOT_MAIN_INIT + 1; // 487
    pub const SLOT_WIRE_FINAL: usize = Self::SLOT_MAIN_FINAL + 1; // 488
    pub const SLOT_BELOW: usize = Self::SLOT_WIRE_FINAL + 1; // 489
    pub const SLOT_RC_BITS: usize = Self::SLOT_BELOW + 1; // 490..497 (7)
    /// Lane `0`, slot `497` holds `nz_bit` (`0` at genesis, `1` at `height >= 1`).
    pub const SLOT_NZ_BIT: usize = Self::SLOT_RC_BITS + 7; // 497
    pub const NZ_BIT_LANE: usize = 0;

    /// Word offset inside `seg` of `(layer, slot)` (`lane * 4096 + slot * 8`).
    #[inline]
    pub fn slot_word_off(layer: usize, slot: usize) -> usize {
        ((layer << Self::SLOT_VARS) | slot) * 8
    }

    pub fn emit_rows(&self, reg: &mut RowBinExtRegion) {
        assert_eq!(reg.seg, self.seg);
        assert_eq!(reg.lane_vars, Self::LANE_VARS);
        assert_eq!(reg.slot_vars, Self::SLOT_VARS);
        assert!(reg.rows.is_empty(), "KeccakGkrCompactLayout requires SSA rows to start at row 0");

        let mut next_slot = 0usize;
        let push_mul = |reg: &mut RowBinExtRegion, next_slot: &mut usize, a: RowBinExtLin, b: RowBinExtLin| -> RowBinExtLin {
            let s = *next_slot;
            assert_eq!(reg.rows.len(), s);
            assert!(s < Self::IN_BASE, "KeccakGkrCompactLayout SSA slot overflow: {s}");
            reg.push_mul(0, KECCAK_GKR_LAYERS, a, b, RowBinExtLin::same(s as u32));
            *next_slot += 1;
            RowBinExtLin::same(s as u32)
        };
        // Materialize linear combination as `rhs * ONE ^ slot(s) == 0` so `C_s` stays pure `slot(s)`!
        let push_mat = |reg: &mut RowBinExtRegion, next_slot: &mut usize, rhs: RowBinExtLin| -> RowBinExtLin {
            push_mul(reg, next_slot, rhs, RowBinExtLin::constant(BinExt::ONE))
        };

        let rx: [RowBinExtLin; 11] = core::array::from_fn(|i| RowBinExtLin::same((Self::SLOT_RX + i) as u32));
        let rho_x: [RowBinExtLin; 11] = core::array::from_fn(|i| RowBinExtLin::same((Self::SLOT_RHO_X + i) as u32));
        let ru: [RowBinExtLin; 11] = core::array::from_fn(|i| RowBinExtLin::same((Self::SLOT_RU + i) as u32));
        let gamma = RowBinExtLin::same(Self::SLOT_GAMMA as u32);
        let g2 = RowBinExtLin::zero().with_term(RowBinExtTerm::same_frob(Self::SLOT_GAMMA as u32, 1));
        let finals: [RowBinExtLin; 3] = core::array::from_fn(|i| RowBinExtLin::same((Self::SLOT_FINALS + i) as u32));
        let claim_in = RowBinExtLin::same(Self::SLOT_CLAIM_IN as u32);
        let main_init = RowBinExtLin::same(Self::SLOT_MAIN_INIT as u32);
        let main_final = RowBinExtLin::same(Self::SLOT_MAIN_FINAL as u32);
        let wire_final = RowBinExtLin::same(Self::SLOT_WIRE_FINAL as u32);
        let below = RowBinExtLin::same(Self::SLOT_BELOW as u32);
        let rc_bits: [RowBinExtLin; 7] = core::array::from_fn(|i| RowBinExtLin::same((Self::SLOT_RC_BITS + i) as u32));
        let nz = RowBinExtLin::zero().with_term(RowBinExtTerm::fixed(Self::SLOT_NZ_BIT as u32, 0, Self::NZ_BIT_LANE as u32));

        // 1. `iota_eval` (`29` SSA rows) + `ChiGate::eval` (`1` SSA row).
        let mut pref_1: Vec<RowBinExtLin> = Vec::with_capacity(7);
        pref_1.push(RowBinExtLin::constant(BinExt::ONE));
        pref_1.push(rx[0].clone());
        for k in 2..=6 {
            let v = push_mul(reg, &mut next_slot, pref_1[k - 1].clone(), rx[k - 1].clone());
            pref_1.push(v);
        }
        let mut suff_0 = vec![RowBinExtLin::zero(); 11];
        suff_0[10] = RowBinExtLin::constant(BinExt::ONE).xor_with(&rx[10]);
        for k in (0..10).rev() {
            let one_rx = RowBinExtLin::constant(BinExt::ONE).xor_with(&rx[k]);
            suff_0[k] = push_mul(reg, &mut next_slot, suff_0[k + 1].clone(), one_rx);
        }
        let mut iota = RowBinExtLin::zero();
        for k in 0..7 {
            let ej = push_mul(reg, &mut next_slot, pref_1[k].clone(), suff_0[k].clone());
            let term = push_mul(reg, &mut next_slot, rc_bits[k].clone(), ej);
            iota = iota.xor_with(&term);
        }
        let f1_f2 = push_mul(reg, &mut next_slot, finals[1].clone(), finals[2].clone());

        // 2. `K_EQ3` (`4` tables x `5` muls = `20` SSA rows).
        let mut emit_eq3 = |v: [&RowBinExtLin; 3]| -> [RowBinExtLin; 8] {
            let m01 = push_mul(reg, &mut next_slot, v[0].clone(), v[1].clone());
            let e2 = [
                RowBinExtLin::constant(BinExt::ONE).xor_with(v[0]).xor_with(v[1]).xor_with(&m01),
                v[0].xor_with(&m01),
                v[1].xor_with(&m01),
                m01,
            ];
            let hi: [RowBinExtLin; 4] = core::array::from_fn(|u| push_mul(reg, &mut next_slot, e2[u].clone(), v[2].clone()));
            [
                e2[0].xor_with(&hi[0]),
                e2[1].xor_with(&hi[1]),
                e2[2].xor_with(&hi[2]),
                e2[3].xor_with(&hi[3]),
                hi[0].clone(),
                hi[1].clone(),
                hi[2].clone(),
                hi[3].clone(),
            ]
        };
        let x_lo = emit_eq3([&rho_x[0], &rho_x[1], &rho_x[2]]);
        let x_hi = emit_eq3([&rho_x[3], &rho_x[4], &rho_x[5]]);
        let u_lo = emit_eq3([&ru[0], &ru[1], &ru[2]]);
        let u_hi = emit_eq3([&ru[3], &ru[4], &ru[5]]);

        // 3. `K_KARAT` (`27 + 27` muls + `15 + 15` mat = `84` SSA rows).
        let u_lo_rev: [RowBinExtLin; 8] = core::array::from_fn(|i| u_lo[7 - i].clone());
        let u_hi_rev: [RowBinExtLin; 8] = core::array::from_fn(|i| u_hi[7 - i].clone());
        let c_lo_raw = karatsuba_ssa(&x_lo, &u_lo_rev, reg, &mut next_slot);
        let c_hi_raw = karatsuba_ssa(&x_hi, &u_hi_rev, reg, &mut next_slot);
        let c_lo: [RowBinExtLin; 15] = core::array::from_fn(|d| push_mat(reg, &mut next_slot, c_lo_raw[d].clone()));
        let c_hi: [RowBinExtLin; 15] = core::array::from_fn(|d| push_mat(reg, &mut next_slot, c_hi_raw[d].clone()));
        let hi_rot: [RowBinExtLin; 8] = core::array::from_fn(|r| {
            if r == 0 { c_hi[7].clone() } else { c_hi[7 + r].xor_with(&c_hi[r - 1]) }
        });

        // 4. `K_EQ25` (`2` tables x `31` muls = `62` SSA rows) + `c_u` (`5` mat rows).
        let mut emit_eq25 = |v: [&RowBinExtLin; 5]| -> [RowBinExtLin; 25] {
            let m01 = push_mul(reg, &mut next_slot, v[0].clone(), v[1].clone());
            let e2 = [
                RowBinExtLin::constant(BinExt::ONE).xor_with(v[0]).xor_with(v[1]).xor_with(&m01),
                v[0].xor_with(&m01),
                v[1].xor_with(&m01),
                m01,
            ];
            let hi3: [RowBinExtLin; 4] = core::array::from_fn(|u| push_mul(reg, &mut next_slot, e2[u].clone(), v[2].clone()));
            let lo8: [RowBinExtLin; 8] = [
                e2[0].xor_with(&hi3[0]),
                e2[1].xor_with(&hi3[1]),
                e2[2].xor_with(&hi3[2]),
                e2[3].xor_with(&hi3[3]),
                hi3[0].clone(),
                hi3[1].clone(),
                hi3[2].clone(),
                hi3[3].clone(),
            ];
            let m34 = push_mul(reg, &mut next_slot, v[3].clone(), v[4].clone());
            let hi_top = [
                RowBinExtLin::constant(BinExt::ONE).xor_with(v[3]).xor_with(v[4]).xor_with(&m34),
                v[3].xor_with(&m34),
                v[4].xor_with(&m34),
                m34,
            ];
            let mut out = Vec::with_capacity(25);
            for h in 0..3 {
                for u in 0..8 {
                    out.push(push_mul(reg, &mut next_slot, lo8[u].clone(), hi_top[h].clone()));
                }
            }
            out.push(push_mul(reg, &mut next_slot, lo8[0].clone(), hi_top[3].clone()));
            out.try_into().unwrap()
        };
        let e_lane_x = emit_eq25([&rho_x[6], &rho_x[7], &rho_x[8], &rho_x[9], &rho_x[10]]);
        let e_lane_u = emit_eq25([&ru[6], &ru[7], &ru[8], &ru[9], &ru[10]]);
        let c_u: [RowBinExtLin; 5] = core::array::from_fn(|x| {
            let cu_x = e_lane_u[x]
                .xor_with(&e_lane_u[x + 5])
                .xor_with(&e_lane_u[x + 10])
                .xor_with(&e_lane_u[x + 15])
                .xor_with(&e_lane_u[x + 20]);
            push_mat(reg, &mut next_slot, cu_x)
        });

        // 5. `z_shift` (`81` muls), `T[25]` (`50` muls), `eg1 + eg2 + W_b*T` (`75` muls), `w_eval*below` (`1` mul).
        let used_rots = keccak_used_rotations();
        let mut z_shift: Vec<Option<RowBinExtLin>> = vec![None; 64];
        for &r in &used_rots {
            let r_lo = r & 7;
            let r_hi = r >> 3;
            let p0 = push_mul(reg, &mut next_slot, c_lo[7 + r_lo].clone(), hi_rot[r_hi].clone());
            if r_lo == 0 {
                z_shift[r] = Some(p0);
            } else {
                let p1 = push_mul(reg, &mut next_slot, c_lo[r_lo - 1].clone(), hi_rot[(r_hi + 1) & 7].clone());
                z_shift[r] = Some(p0.xor_with(&p1));
            }
        }
        let mut t_vec: Vec<RowBinExtLin> = Vec::with_capacity(25);
        for src in 0..25usize {
            let x = src % 5;
            let rot = RHO[src] as usize;
            let u0 = e_lane_u[src].xor_with(&c_u[(x + 4) % 5]);
            let p0 = push_mul(reg, &mut next_slot, u0, z_shift[rot].as_ref().unwrap().clone());
            let p1 = push_mul(reg, &mut next_slot, c_u[(x + 1) % 5].clone(), z_shift[(rot + 1) & 63].as_ref().unwrap().clone());
            t_vec.push(p0.xor_with(&p1));
        }
        let mut eg1 = Vec::with_capacity(25);
        let mut eg2 = Vec::with_capacity(25);
        for i in 0..25 {
            eg1.push(push_mul(reg, &mut next_slot, gamma.clone(), e_lane_x[i].clone()));
            eg2.push(push_mul(reg, &mut next_slot, g2.clone(), e_lane_x[i].clone()));
        }
        let mut w_eval = RowBinExtLin::zero();
        for b_lane in 0..25usize {
            let (x, y) = (b_lane % 5, b_lane / 5);
            let p1 = (x + 4) % 5 + 5 * y;
            let p2 = (x + 3) % 5 + 5 * y;
            let wb = e_lane_x[b_lane].xor_with(&eg1[p1]).xor_with(&eg2[p2]);
            let prod = push_mul(reg, &mut next_slot, wb, t_vec[PI_SRC[b_lane]].clone());
            w_eval = w_eval.xor_with(&prod);
        }
        let w_below = push_mul(reg, &mut next_slot, w_eval, below);
        debug_assert_eq!(next_slot, 402);

        // 6. Final 3 `nz_bit`-gated verification checks + 1 limb-zero pin on `nz_bit` (`406` rows total!).
        let main_diff = main_init.xor_with(&claim_in).xor_with(&iota);
        reg.push_mul(0, KECCAK_GKR_LAYERS, nz.clone(), main_diff, RowBinExtLin::zero());
        let chi_diff = main_final.xor_with(&finals[0]).xor_with(&finals[2]).xor_with(&f1_f2);
        reg.push_mul(0, KECCAK_GKR_LAYERS, nz.clone(), chi_diff, RowBinExtLin::zero());
        let wire_diff = wire_final.xor_with(&w_below);
        reg.push_mul(0, KECCAK_GKR_LAYERS, nz, wire_diff, RowBinExtLin::zero());
        reg.push_lin(
            Self::NZ_BIT_LANE,
            1,
            RowBinExtLin::same(Self::SLOT_NZ_BIT as u32)
                .with_term(RowBinExtTerm::same_gf64(Self::SLOT_NZ_BIT as u32, 0)),
        );
    }

    /// Fill all witness slots for all 12 layers + `nz_bit` in lane `0`, slot `497`.
    pub fn fill(&self, seg_words: &mut [u64], nz_bit: BinExt, layers: &[KeccakLayerInputs; KECCAK_GKR_LAYERS]) {
        let used_rots = keccak_used_rotations();
        RowBinExtRegion::write_slot(seg_words, Self::SLOT_VARS, Self::NZ_BIT_LANE, Self::SLOT_NZ_BIT, nz_bit);

        for (l_idx, inp) in layers.iter().enumerate() {
            let set = |seg_words: &mut [u64], slot: usize, v: BinExt| {
                RowBinExtRegion::write_slot(seg_words, Self::SLOT_VARS, l_idx, slot, v);
            };
            for i in 0..11 {
                set(seg_words, Self::SLOT_RX + i, inp.rx[i]);
                set(seg_words, Self::SLOT_RHO_X + i, inp.rho_x[i]);
                set(seg_words, Self::SLOT_RU + i, inp.ru[i]);
            }
            set(seg_words, Self::SLOT_GAMMA, inp.gamma);
            for i in 0..3 {
                set(seg_words, Self::SLOT_FINALS + i, inp.finals[i]);
            }
            set(seg_words, Self::SLOT_CLAIM_IN, inp.claim_in);
            set(seg_words, Self::SLOT_MAIN_INIT, inp.main_init);
            set(seg_words, Self::SLOT_MAIN_FINAL, inp.main_final);
            set(seg_words, Self::SLOT_WIRE_FINAL, inp.wire_final);
            set(seg_words, Self::SLOT_BELOW, inp.below);

            let rc = RC[23 - l_idx];
            let rc_bits: [BinExt; 7] = core::array::from_fn(|k| BinExt::from_bit(((rc >> KECCAK_RC_BITS[k]) & 1) == 1));
            for k in 0..7 {
                set(seg_words, Self::SLOT_RC_BITS + k, rc_bits[k]);
            }

            let mut cur = 0usize;
            let put = |seg_words: &mut [u64], cur: &mut usize, v: BinExt| -> BinExt {
                let s = *cur;
                *cur += 1;
                RowBinExtRegion::write_slot(seg_words, Self::SLOT_VARS, l_idx, s, v);
                v
            };

            // 1. iota + chi
            let mut pref_1 = [BinExt::ONE; 7];
            pref_1[1] = inp.rx[0];
            for k in 2..=6 {
                pref_1[k] = put(seg_words, &mut cur, pref_1[k - 1] * inp.rx[k - 1]);
            }
            let mut suff_0 = [BinExt::ZERO; 11];
            suff_0[10] = BinExt::ONE ^ inp.rx[10];
            for k in (0..10).rev() {
                suff_0[k] = put(seg_words, &mut cur, suff_0[k + 1] * (BinExt::ONE ^ inp.rx[k]));
            }
            for k in 0..7 {
                let ej = put(seg_words, &mut cur, pref_1[k] * suff_0[k]);
                put(seg_words, &mut cur, rc_bits[k] * ej);
            }
            put(seg_words, &mut cur, inp.finals[1] * inp.finals[2]);

            // 2. K_EQ3
            let fill_eq3 = |seg_words: &mut [u64], cur: &mut usize, v: [BinExt; 3]| -> [BinExt; 8] {
                let m01 = put(seg_words, cur, v[0] * v[1]);
                let e2 = [BinExt::ONE ^ v[0] ^ v[1] ^ m01, v[0] ^ m01, v[1] ^ m01, m01];
                let hi: [BinExt; 4] = core::array::from_fn(|u| put(seg_words, cur, e2[u] * v[2]));
                [e2[0] ^ hi[0], e2[1] ^ hi[1], e2[2] ^ hi[2], e2[3] ^ hi[3], hi[0], hi[1], hi[2], hi[3]]
            };
            let x_lo = fill_eq3(seg_words, &mut cur, [inp.rho_x[0], inp.rho_x[1], inp.rho_x[2]]);
            let x_hi = fill_eq3(seg_words, &mut cur, [inp.rho_x[3], inp.rho_x[4], inp.rho_x[5]]);
            let u_lo = fill_eq3(seg_words, &mut cur, [inp.ru[0], inp.ru[1], inp.ru[2]]);
            let u_hi = fill_eq3(seg_words, &mut cur, [inp.ru[3], inp.ru[4], inp.ru[5]]);

            // 3. K_KARAT
            let u_lo_rev: [BinExt; 8] = core::array::from_fn(|i| u_lo[7 - i]);
            let u_hi_rev: [BinExt; 8] = core::array::from_fn(|i| u_hi[7 - i]);
            let c_lo = karatsuba_ssa_fill(&x_lo, &u_lo_rev, seg_words, l_idx, &mut cur);
            let c_hi = karatsuba_ssa_fill(&x_hi, &u_hi_rev, seg_words, l_idx, &mut cur);
            for d in 0..15 {
                put(seg_words, &mut cur, c_lo[d]);
            }
            for d in 0..15 {
                put(seg_words, &mut cur, c_hi[d]);
            }
            let hi_rot: [BinExt; 8] = core::array::from_fn(|r| if r == 0 { c_hi[7] } else { c_hi[7 + r] ^ c_hi[r - 1] });

            // 4. K_EQ25 + c_u
            let fill_eq25 = |seg_words: &mut [u64], cur: &mut usize, v: [BinExt; 5]| -> [BinExt; 25] {
                let m01 = put(seg_words, cur, v[0] * v[1]);
                let e2 = [BinExt::ONE ^ v[0] ^ v[1] ^ m01, v[0] ^ m01, v[1] ^ m01, m01];
                let hi3: [BinExt; 4] = core::array::from_fn(|u| put(seg_words, cur, e2[u] * v[2]));
                let lo8 = [e2[0] ^ hi3[0], e2[1] ^ hi3[1], e2[2] ^ hi3[2], e2[3] ^ hi3[3], hi3[0], hi3[1], hi3[2], hi3[3]];
                let m34 = put(seg_words, cur, v[3] * v[4]);
                let hi_top = [BinExt::ONE ^ v[3] ^ v[4] ^ m34, v[3] ^ m34, v[4] ^ m34, m34];
                let mut out = [BinExt::ZERO; 25];
                for h in 0..3 {
                    for u in 0..8 {
                        out[8 * h + u] = put(seg_words, cur, lo8[u] * hi_top[h]);
                    }
                }
                out[24] = put(seg_words, cur, lo8[0] * hi_top[3]);
                out
            };
            let e_lane_x = fill_eq25(seg_words, &mut cur, [inp.rho_x[6], inp.rho_x[7], inp.rho_x[8], inp.rho_x[9], inp.rho_x[10]]);
            let e_lane_u = fill_eq25(seg_words, &mut cur, [inp.ru[6], inp.ru[7], inp.ru[8], inp.ru[9], inp.ru[10]]);
            let c_u: [BinExt; 5] = core::array::from_fn(|x| {
                put(seg_words, &mut cur, e_lane_u[x] ^ e_lane_u[x + 5] ^ e_lane_u[x + 10] ^ e_lane_u[x + 15] ^ e_lane_u[x + 20])
            });

            // 5. z_shift, T, eg1, eg2, W_b * T, w_eval * below
            let mut z_shift = [BinExt::ZERO; 64];
            for &r in &used_rots {
                let r_lo = r & 7;
                let r_hi = r >> 3;
                let p0 = put(seg_words, &mut cur, c_lo[7 + r_lo] * hi_rot[r_hi]);
                if r_lo == 0 {
                    z_shift[r] = p0;
                } else {
                    let p1 = put(seg_words, &mut cur, c_lo[r_lo - 1] * hi_rot[(r_hi + 1) & 7]);
                    z_shift[r] = p0 ^ p1;
                }
            }
            let mut t_vec = [BinExt::ZERO; 25];
            for src in 0..25usize {
                let x = src % 5;
                let rot = RHO[src] as usize;
                let p0 = put(seg_words, &mut cur, (e_lane_u[src] ^ c_u[(x + 4) % 5]) * z_shift[rot]);
                let p1 = put(seg_words, &mut cur, c_u[(x + 1) % 5] * z_shift[(rot + 1) & 63]);
                t_vec[src] = p0 ^ p1;
            }
            let g2 = inp.gamma.square();
            let mut eg1 = [BinExt::ZERO; 25];
            let mut eg2 = [BinExt::ZERO; 25];
            for i in 0..25 {
                eg1[i] = put(seg_words, &mut cur, inp.gamma * e_lane_x[i]);
                eg2[i] = put(seg_words, &mut cur, g2 * e_lane_x[i]);
            }
            let mut w_eval = BinExt::ZERO;
            for b_lane in 0..25usize {
                let (x, y) = (b_lane % 5, b_lane / 5);
                let p1 = (x + 4) % 5 + 5 * y;
                let p2 = (x + 3) % 5 + 5 * y;
                let wb = e_lane_x[b_lane] ^ eg1[p1] ^ eg2[p2];
                w_eval ^= put(seg_words, &mut cur, wb * t_vec[PI_SRC[b_lane]]);
            }
            put(seg_words, &mut cur, w_eval * inp.below);
            debug_assert_eq!(cur, 402);
        }
    }
}

fn karatsuba_ssa(
    a: &[RowBinExtLin],
    b: &[RowBinExtLin],
    reg: &mut RowBinExtRegion,
    next_slot: &mut usize,
) -> Vec<RowBinExtLin> {
    let n = a.len();
    if n == 1 {
        let s = *next_slot;
        assert_eq!(reg.rows.len(), s);
        reg.push_mul(0, KECCAK_GKR_LAYERS, a[0].clone(), b[0].clone(), RowBinExtLin::same(s as u32));
        *next_slot += 1;
        return vec![RowBinExtLin::same(s as u32)];
    }
    let m = n / 2;
    let a_sum: Vec<RowBinExtLin> = (0..m).map(|i| a[i].xor_with(&a[m + i])).collect();
    let b_sum: Vec<RowBinExtLin> = (0..m).map(|i| b[i].xor_with(&b[m + i])).collect();
    let z0 = karatsuba_ssa(&a[..m], &b[..m], reg, next_slot);
    let z2 = karatsuba_ssa(&a[m..], &b[m..], reg, next_slot);
    let z1 = karatsuba_ssa(&a_sum, &b_sum, reg, next_slot);
    let mut out = vec![RowBinExtLin::zero(); 2 * n - 1];
    for i in 0..(2 * m - 1) {
        out[i] = out[i].xor_with(&z0[i]);
        let mid = z1[i].xor_with(&z0[i]).xor_with(&z2[i]);
        out[i + m] = out[i + m].xor_with(&mid);
        out[i + 2 * m] = out[i + 2 * m].xor_with(&z2[i]);
    }
    out
}

fn karatsuba_ssa_fill(
    a: &[BinExt],
    b: &[BinExt],
    seg_words: &mut [u64],
    layer: usize,
    next_slot: &mut usize,
) -> Vec<BinExt> {
    let n = a.len();
    if n == 1 {
        let s = *next_slot;
        *next_slot += 1;
        let v = a[0] * b[0];
        RowBinExtRegion::write_slot(seg_words, KeccakGkrCompactLayout::SLOT_VARS, layer, s, v);
        return vec![v];
    }
    let m = n / 2;
    let a_sum: Vec<BinExt> = (0..m).map(|i| a[i] ^ a[m + i]).collect();
    let b_sum: Vec<BinExt> = (0..m).map(|i| b[i] ^ b[m + i]).collect();
    let z0 = karatsuba_ssa_fill(&a[..m], &b[..m], seg_words, layer, next_slot);
    let z2 = karatsuba_ssa_fill(&a[m..], &b[m..], seg_words, layer, next_slot);
    let z1 = karatsuba_ssa_fill(&a_sum, &b_sum, seg_words, layer, next_slot);
    let mut out = vec![BinExt::ZERO; 2 * n - 1];
    for i in 0..(2 * m - 1) {
        out[i] ^= z0[i];
        out[i + m] ^= z1[i] ^ z0[i] ^ z2[i];
        out[i + 2 * m] ^= z2[i];
    }
    out
}

#[allow(clippy::too_many_arguments)]
fn karatsuba_lin_strided(
    a: &[RowBinExtLin],
    b: &[RowBinExtLin],
    reg: &mut RowBinExtRegion,
    base_lane: usize,
    prod_base_off: usize,
    stride: usize,
    active_count: usize,
    next_slot: &mut usize,
) -> Vec<RowBinExtLin> {
    let n = a.len();
    if n == 1 {
        let idx = *next_slot;
        *next_slot += 1;
        let off = prod_base_off + (idx / 8) * stride;
        let sl = (idx % 8) as u32;
        let d = -(off as i32);
        reg.push_mul(base_lane + off, active_count, shift_lin(&a[0], d), shift_lin(&b[0], d), RowBinExtLin::same(sl));
        return vec![RowBinExtLin::zero().with_term(RowBinExtTerm::shifted(sl, 0, off as i32))];
    }
    let m = n / 2;
    let a_sum: Vec<RowBinExtLin> = (0..m).map(|i| a[i].xor_with(&a[m + i])).collect();
    let b_sum: Vec<RowBinExtLin> = (0..m).map(|i| b[i].xor_with(&b[m + i])).collect();
    let z0 = karatsuba_lin_strided(&a[..m], &b[..m], reg, base_lane, prod_base_off, stride, active_count, next_slot);
    let z2 = karatsuba_lin_strided(&a[m..], &b[m..], reg, base_lane, prod_base_off, stride, active_count, next_slot);
    let z1 = karatsuba_lin_strided(&a_sum, &b_sum, reg, base_lane, prod_base_off, stride, active_count, next_slot);
    let mut out = vec![RowBinExtLin::zero(); 2 * n - 1];
    for i in 0..(2 * m - 1) {
        out[i] = out[i].xor_with(&z0[i]);
        let mid = z1[i].xor_with(&z0[i]).xor_with(&z2[i]);
        out[i + m] = out[i + m].xor_with(&mid);
        out[i + 2 * m] = out[i + 2 * m].xor_with(&z2[i]);
    }
    out
}

fn karatsuba_fill_strided(
    a: &[BinExt],
    b: &[BinExt],
    seg_words: &mut [u64],
    base_lane_for_layer: usize,
    stride: usize,
    next_slot: &mut usize,
) -> Vec<BinExt> {
    let n = a.len();
    if n == 1 {
        let idx = *next_slot;
        *next_slot += 1;
        let v = a[0] * b[0];
        RowBinExtRegion::write_slot(seg_words, 3, base_lane_for_layer + (idx / 8) * stride, idx % 8, v);
        return vec![v];
    }
    let m = n / 2;
    let a_sum: Vec<BinExt> = (0..m).map(|i| a[i] ^ a[m + i]).collect();
    let b_sum: Vec<BinExt> = (0..m).map(|i| b[i] ^ b[m + i]).collect();
    let z0 = karatsuba_fill_strided(&a[..m], &b[..m], seg_words, base_lane_for_layer, stride, next_slot);
    let z2 = karatsuba_fill_strided(&a[m..], &b[m..], seg_words, base_lane_for_layer, stride, next_slot);
    let z1 = karatsuba_fill_strided(&a_sum, &b_sum, seg_words, base_lane_for_layer, stride, next_slot);
    let mut out = vec![BinExt::ZERO; 2 * n - 1];
    for i in 0..(2 * m - 1) {
        out[i] ^= z0[i];
        out[i + m] ^= z1[i] ^ z0[i] ^ z2[i];
        out[i + 2 * m] ^= z2[i];
    }
    out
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

/// Layer 0 BaseFold (`64 GF2_64 -> 1 BinExt` across `q_count` queries, steps `0..6`) inside `fold0`
/// (`packed_gf64_slots = 0b11`, `18 * q_count + 2` lanes). Each pair `(lo, hi)` at the step-`s`
/// coordinate `x` folds to `lo + (alpha_s + x + beta_s y)(lo + hi)`, `y = f_s(x)`
/// ([`next_coordinate`], `dsig_binfield::pcs::fold_pair`).
///
/// For each lane `l = 8*q + sub` (`sub in 0..8`):
/// - `slot 0` (`packed_gf64`): `8` `GF2_64` fiber symbols `f[8*sub .. 8*sub + 8]`.
/// - `slot 1` (`packed_gf64`): `word 0 = tw0_lane = ((pos0[q] << 3) | sub) << 3` (pinned from `S_WORDS`),
///   `words 1..7 = tw1_lane..tw6_lane` enforced by 6 Frobenius recurrence rows
///   `tw_s = f_(s-1)(tw_(s-1))`.
/// - `slots 2..6`: `4` Step-0 outputs using `tw0_lane ^ const(subs.twiddle(0, u))`.
/// - `slots 6..8`: `2` Step-1 outputs using `tw1_lane ^ const(subs.twiddle(1, u))`.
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
            (0, 1, subs.twiddle(1, 1)),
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
                .with_const(BinExt::from_gf64(subs.twiddle(0, u as usize)))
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
                .with_const(BinExt::from_gf64(subs.twiddle(1, u as usize)))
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
                tws[0] = GF2_64((((q << 3) | sub) as u64) << 3);
                for step in 1..7usize {
                    tws[step] = next_coordinate(tws[step - 1], g0_invs[step]);
                }
                for (w, t) in tws.iter().enumerate() {
                    seg_words[base1 + w] = t.0;
                }
                let tws = *tws;
                let m = [
                    betas[0].mul_gf64(tws[1]),
                    betas[0].mul_gf64(tws[1] ^ subs.twiddle(1, 1)),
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
                    let x = tws[0] ^ subs.twiddle(0, u);
                    let lo = BinExt::from_gf64(fib[8 * sub + 2 * u]);
                    let hi = BinExt::from_gf64(fib[8 * sub + 2 * u + 1]);
                    s0[u] = fold_pair(lo, hi, x, next_coordinate(x, g0_invs[1]), alphas[0], betas[0]);
                    RowBinExtRegion::write_slot(seg_words, 3, lane, 2 + u, s0[u]);
                }
                for u in 0..2 {
                    let x = tws[1] ^ subs.twiddle(1, u);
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

/// Layer 1 BaseFold (`16 BinExt -> 1 BinExt` across `q_count` queries, steps `6..10`) and the check
/// of its output against the final codeword, `5 * q_count + 2` lanes from `fiber_base`.
///
/// `slot 7` (`packed_gf64`) of `fold_base + q_count + q` stores `words 0..4 = tw_base1[0..4]` (the
/// step `6..10` twiddles), `word 4 = tw5_aligned` (from `S_WORDS`), `word 5 = f_9(tw_base1[3])`
/// (the step-9 `y`), all constrained by 5 Frobenius recurrence rows, and `word 6 = L_q` (from
/// `S_WORDS`), the coordinate `point(22, p >> 12)` of the query's final-domain point `p` that
/// multiplies the final polynomial's high coefficient.
///
/// `chal_lane`: `slots 0..4` the `alpha`s, `slots 4..8` the `beta`s of steps `6..10`.
/// `m_base() + q`: `slots 0..4 = beta_6 (tw_base1[1] + twiddle(7, v))`, `slots 4, 5 = beta_7
/// (tw_base1[2] + twiddle(8, v))`, `slot 6 = beta_8 tw_base1[3]`, `slot 7 = beta_9 word 5`.
/// `cw_base() + q`, `slot 0`: the codeword of the final polynomial's low coefficients at `p`
/// (looked up in `CW`); the gadget enforces `folded = cw + c_H L_q`, `c_H` at [`Self::high_loc`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Layer1BaseFoldLayout {
    pub fiber_base: usize,
    pub fold_base: usize,
    pub chal_lane: usize,
    pub q_count: usize,
}

impl Layer1BaseFoldLayout {
    /// `q_count` lanes of `beta * y` products, one lane per query (after `chal_lane`).
    pub const fn m_base(&self) -> usize {
        self.chal_lane + 1
    }

    /// `q_count` lanes whose `slot 0` holds the final codeword of the low coefficients at the query.
    pub const fn cw_base(&self) -> usize {
        self.m_base() + self.q_count
    }

    /// The final polynomial's high coefficient `c_H`.
    pub const fn high_loc(&self) -> (usize, usize) {
        (self.cw_base() + self.q_count, 0)
    }

    /// One past the gadget's last lane.
    pub const fn end_lane(&self) -> usize {
        self.high_loc().0 + 1
    }

    pub fn split_out_loc(&self, q: usize) -> (usize, usize) {
        (self.fold_base + self.q_count + q, 6)
    }

    pub fn split_tw_lane(&self, q: usize) -> usize {
        self.fold_base + self.q_count + q
    }

    /// `L_q` from the step-9 `y` (`point(10, p)`): `f_21 ... f_10`, which takes `point(10, p)` to
    /// `point(22, p >> 12)` (`f_s(1) = 0`).
    pub fn high_coordinate(y9: GF2_64, g0_invs: &[GF2_64]) -> GF2_64 {
        (11..=22).fold(y9, |t, s| next_coordinate(t, g0_invs[s]))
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

        // 5 Frobenius recurrence rows: `word 4 = tw5_aligned` -> `words 0..4 = tw_base1[0..4]` -> `word 5`.
        for (src_w, dst_w, step_global) in [(4u8, 0u8, 6usize), (0, 1, 7), (1, 2, 8), (2, 3, 9), (3, 5, 10)] {
            let sq = RowBinExtTerm { slot: 7, frob: 1, gf64_word: Some(src_w), lane_ref: LaneRef::Same };
            reg.push_mul(
                s1_base,
                qn,
                RowBinExtLin::zero().with_term(sq).with_term(RowBinExtTerm::same_gf64(7, src_w)),
                RowBinExtLin::constant(BinExt::from_gf64(g0_invs[step_global])),
                RowBinExtLin::zero().with_term(RowBinExtTerm::same_gf64(7, dst_w)),
            );
        }

        // The `beta * y` products.
        let mb = self.m_base();
        let to_s1 = (s1_base as i32) - (mb as i32);
        let m_rows: [(u32, u8, GF2_64); 8] = [
            (0, 1, subs.twiddle(7, 0)),
            (0, 1, subs.twiddle(7, 1)),
            (0, 1, subs.twiddle(7, 2)),
            (0, 1, subs.twiddle(7, 3)),
            (1, 2, subs.twiddle(8, 0)),
            (1, 2, subs.twiddle(8, 1)),
            (2, 3, GF2_64::ZERO),
            (3, 5, GF2_64::ZERO),
        ];
        for (slot, &(local, word, c)) in m_rows.iter().enumerate() {
            reg.push_mul(
                mb,
                qn,
                RowBinExtLin::zero().with_term(beta(local)),
                RowBinExtLin::zero().with_term(RowBinExtTerm::shifted_gf64(7, word, to_s1)).with_const(BinExt::from_gf64(c)),
                RowBinExtLin::same(slot as u32),
            );
        }

        // Step 6 (on the `s0` lanes).
        let f_child_off = (fb as i32) - 2 * (s0_base as i32);
        let tw0_term = RowBinExtTerm { slot: 7, frob: 0, gf64_word: Some(0), lane_ref: LaneRef::Shift(qn as i32) };
        let m_from_s0 = (mb as i32) - (s0_base as i32);
        for u in 0..8usize {
            let c_off = f_child_off + (u / 4) as i32;
            let s_lo = (2 * (u % 4)) as u32;
            let s_hi = s_lo + 1;
            let mut a = r_chal(0)
                .with_term(tw0_term)
                .with_const(BinExt::from_gf64(subs.twiddle(6, u)))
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

        // Steps 7, 8, 9 (on the `s1` lanes).
        let m_from_s1 = -to_s1;
        for u in 0..4usize {
            let mut a = r_chal(1)
                .with_term(RowBinExtTerm::same_gf64(7, 1))
                .with_const(BinExt::from_gf64(subs.twiddle(7, u)))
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
                .with_const(BinExt::from_gf64(subs.twiddle(8, u)))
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
            RowBinExtLin::zero().with_term(RowBinExtTerm::same_gf64(7, 6)),
            RowBinExtLin::same(6).with_term(RowBinExtTerm::shifted(0, 0, (self.cw_base() as i32) - (s1_base as i32))),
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
            let tw5_aligned = subs.twiddle(5, q1 << 4);
            let mut w = [GF2_64::ZERO; 4];
            let mut cur = tw5_aligned;
            for (step, wk) in w.iter_mut().enumerate() {
                cur = next_coordinate(cur, g0_invs[6 + step]);
                *wk = cur;
            }
            let y9 = next_coordinate(w[3], g0_invs[10]);
            let l_q = Self::high_coordinate(y9, g0_invs);
            let tw_word_off = (((s1_base + q_idx) << 3) | 7) * 8;
            for step in 0..4 {
                seg_words[tw_word_off + step] = w[step].0;
            }
            seg_words[tw_word_off + 4] = tw5_aligned.0;
            seg_words[tw_word_off + 5] = y9.0;
            seg_words[tw_word_off + 6] = l_q.0;

            let m = [
                betas[0].mul_gf64(w[1] ^ subs.twiddle(7, 0)),
                betas[0].mul_gf64(w[1] ^ subs.twiddle(7, 1)),
                betas[0].mul_gf64(w[1] ^ subs.twiddle(7, 2)),
                betas[0].mul_gf64(w[1] ^ subs.twiddle(7, 3)),
                betas[1].mul_gf64(w[2] ^ subs.twiddle(8, 0)),
                betas[1].mul_gf64(w[2] ^ subs.twiddle(8, 1)),
                betas[2].mul_gf64(w[3]),
                betas[3].mul_gf64(y9),
            ];
            for (slot, &v) in m.iter().enumerate() {
                RowBinExtRegion::write_slot(seg_words, 3, mb + q_idx, slot, v);
            }

            let mut s0 = [BinExt::ZERO; 8];
            for u in 0..8 {
                let x = w[0] ^ subs.twiddle(6, u);
                s0[u] = fold_pair(fib[2 * u], fib[2 * u + 1], x, next_coordinate(x, g0_invs[7]), alphas[0], betas[0]);
                RowBinExtRegion::write_slot(seg_words, 3, s0_base + q_idx, u, s0[u]);
            }
            let mut s1 = [BinExt::ZERO; 4];
            for u in 0..4 {
                let x = w[1] ^ subs.twiddle(7, u);
                s1[u] = fold_pair(s0[2 * u], s0[2 * u + 1], x, next_coordinate(x, g0_invs[8]), alphas[1], betas[1]);
                RowBinExtRegion::write_slot(seg_words, 3, s1_base + q_idx, u, s1[u]);
            }
            let mut s2 = [BinExt::ZERO; 2];
            for u in 0..2 {
                let x = w[2] ^ subs.twiddle(8, u);
                s2[u] = fold_pair(s1[2 * u], s1[2 * u + 1], x, next_coordinate(x, g0_invs[9]), alphas[2], betas[2]);
                RowBinExtRegion::write_slot(seg_words, 3, s1_base + q_idx, 4 + u, s2[u]);
            }
            let v3 = fold_pair(s2[0], s2[1], w[3], y9, alphas[3], betas[3]);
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
                let (chals, fin) = verify_rounds(tv.inner_mut(), b"r", init, &msgs, rounds, deg).unwrap();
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

        // 2. Aligned KeccakGkrLayout against a REAL `dsig_keccak_gkr::prove` TurboShake12 proof!
        {
            let states: Vec<[u64; 25]> = (0..64).map(|_| [(); 25].map(|_| rng.next_u64())).collect();
            let mut tp = BinTranscript::new(b"kgkr");
            let (_bndry, proof) = dsig_keccak_gkr::prove(dsig_keccak_gkr::Variant::TurboShake12, b"st", &states, &mut tp);

            let mut tv = BinTranscript::new(b"kgkr");
            let mut tv_ref = tv.clone();
            let _ = dsig_keccak_gkr::verify(dsig_keccak_gkr::Variant::TurboShake12, 64, b"st", &proof, &mut tv_ref).unwrap();

            let unpacked = unpack_turboshake12_gkr_proof(&proof).unwrap();
            tv.absorb(b"keccak-bin-gkr/params", &[1u8, 6u8]);
            tv.absorb(b"keccak-bin-gkr/statement-boundary", b"st");
            let r0 = tv.challenge_exts(11 + 6);
            tv.absorb_ext(b"keccak-gkr/top", &[unpacked.top]);
            let mut claim = unpacked.top;
            let mut point = r0;
            let mut layer_inps = Vec::with_capacity(12);
            for (lp, l) in unpacked.layers.iter().zip((1..=12usize).rev()) {
                let (rx_s, rb_s) = point.split_at(11);
                let ej_r = dsig_binfield::poly::eq_table(rx_s);
                let mut v = RC[12 + (l - 1)];
                let mut iota = BinExt::ZERO;
                while v != 0 {
                    iota ^= ej_r[v.trailing_zeros() as usize];
                    v &= v - 1;
                }
                let main_init = claim ^ iota;
                let mut cur = main_init;
                let mut rho_b = Vec::with_capacity(6);
                let mut rho_x = Vec::with_capacity(11);
                let mut chunks = lp.main.chunks_exact(2);
                for &r_t in rb_s {
                    let c = chunks.next().unwrap();
                    let c0 = cur ^ (r_t * (c[0] ^ c[1]));
                    tv.absorb_ext(b"keccak-gkr/main", c);
                    let x = tv.challenge_ext();
                    cur = c0 ^ (x * (c[0] ^ (x * c[1])));
                    rho_b.push(x);
                }
                for &r_t in rx_s {
                    let c = chunks.next().unwrap();
                    let c0 = cur ^ (r_t * (c[0] ^ c[1]));
                    tv.absorb_ext(b"keccak-gkr/main", c);
                    let x = tv.challenge_ext();
                    cur = c0 ^ (x * (c[0] ^ (x * c[1])));
                    rho_x.push(x);
                }
                let main_final = cur;
                tv.absorb_ext(b"keccak-gkr/finals", &lp.finals);
                let gamma = tv.challenge_ext();
                let wire_init = lp.finals[0] ^ (gamma * (lp.finals[1] ^ (gamma * lp.finals[2])));
                let mut wclaim = wire_init;
                let mut ru = Vec::with_capacity(11);
                for c in lp.wiring.chunks_exact(2) {
                    let c1 = wclaim ^ c[1];
                    tv.absorb_ext(b"keccak-gkr/wire", c);
                    let x = tv.challenge_ext();
                    wclaim = c[0] ^ (x * (c1 ^ (x * c[1])));
                    ru.push(x);
                }
                tv.absorb_ext(b"keccak-gkr/below", &[lp.below]);
                layer_inps.push(KeccakLayerInputs {
                    rx: rx_s.try_into().unwrap(),
                    rho_x: rho_x.try_into().unwrap(),
                    ru: ru.clone().try_into().unwrap(),
                    gamma,
                    finals: lp.finals,
                    claim_in: claim,
                    main_init,
                    main_final,
                    wire_init,
                    wire_final: wclaim,
                    below: lp.below,
                });
                point = ru.into_iter().chain(rho_b).collect();
                claim = lp.below;
            }
            let arr: [KeccakLayerInputs; 12] = layer_inps.try_into().unwrap();
            let layout = Layout::new(&[("k", 23)]).unwrap(); // 2048 lanes x 8 slots
            let seg = layout.id("k").unwrap();
            let kg = KeccakGkrLayout { base_lane: 64, seg, nz_bit_lane: 0, nz_bit_slot: 0 };
            let mut reg = RowBinExtRegion::new(seg, 11, 3);
            kg.emit_rows(&mut reg);
            assert!(reg.rows.len() <= 345, "aligned KeccakGkr rows = {}", reg.rows.len());

            let mut links = Vec::new();
            kg.emit_input_links(&mut links);
            assert_eq!(links.len(), 8);

            let mut seg_w = vec![0u64; layout.words()];
            RowBinExtRegion::write_slot(&mut seg_w, 3, 0, 0, BinExt::ONE);
            kg.fill(&mut seg_w, &arr);
            reg.check_witness(&seg_w).unwrap();
            for r in &links {
                let ss = layout.word_range(r.src_seg).start + r.src_word_base;
                let ds = layout.word_range(r.dst_seg).start + r.dst_word_base;
                for l in 0..r.count {
                    for &(sw, dw) in &r.word_pairs {
                        assert_eq!(seg_w[ss + (l << r.src_stride_log) + sw], seg_w[ds + (l << r.dst_stride_log) + dw]);
                    }
                }
            }

            // Also verify `KeccakGkrCompactLayout` (single `LaneKey`, `slot_vars = 9`, `lane_vars = 4`, `tail_lane_end = 12`)
            // AND prove it inside `UnifiedStepCo` with non-zero co-resident data in lanes `12..16`!
            let c_layout = Layout::new(&[("kg", 22)]).unwrap();
            let c_seg = c_layout.id("kg").unwrap();
            let c_kg = KeccakGkrCompactLayout { seg: c_seg };
            let mut c_reg = RowBinExtRegion::new(c_seg, 4, 9);
            c_reg.tail_lane_end = KECCAK_GKR_LAYERS;
            c_kg.emit_rows(&mut c_reg);
            assert_eq!(c_reg.rows.len(), 406);
            let mut c_words = vec![0u64; c_layout.words()];
            c_kg.fill(&mut c_words, BinExt::ONE, &arr);
            // Write non-zero tail words in lane 12 (outside `tail_lane_end = 12`) to verify co-resident isolation!
            c_words[KeccakGkrCompactLayout::slot_word_off(12, 0) + 5] = 0xDEAD_BEEF;
            c_reg.check_witness(&c_words).unwrap();

            // Tampering any layer's `below` must fail `c_reg.check_witness` when `nz_bit == 1`.
            let mut bad_words = c_words.clone();
            bad_words[KeccakGkrCompactLayout::slot_word_off(3, KeccakGkrCompactLayout::SLOT_BELOW)] ^= 1;
            assert!(c_reg.check_witness(&bad_words).is_err());

            // Prove & verify `c_reg` inside `UnifiedStepCo`!
            let spec = crate::unified::UnifiedStepSpec {
                word_regions: vec![],
                binext_regions: vec![c_reg],
                link_ranges: vec![],
                link_triples: vec![],
                dynamic_positions: vec![],
                min_link_dims: [0; 3],
                bshout: None,
                ring_frob: None,
                fft_gkr: None,
                refill_eval: None,
                transcript: None,
                squeeze: None,
            };
            let mut xrng = dsig_field::rng::XofRng::from_seed([7; 32]);
            let mut tp_u = BinTranscript::new(b"kg-compact");
            let mut sp_u = dsig_slab::SlabProver::commit(c_layout.clone(), c_words, dsig_binfield::BinTarget::Classical128, b"kg", &mut tp_u).unwrap();
            let uni = crate::unified::UnifiedStepCo { spec: &spec, vk_digest: [0x11; 50], dynamic_values: &[], prior_claims: &[] };
            let pr_u = sp_u.run(&uni, &mut xrng, &mut tp_u).unwrap();
            let op_u = sp_u.open(&mut tp_u).unwrap();
            let mut tv_u = BinTranscript::new(b"kg-compact");
            let mut sv_u = dsig_slab::SlabVerifier::new(c_layout, &op_u.commitment, dsig_binfield::BinTarget::Classical128, b"kg", &mut tv_u).unwrap();
            sv_u.run(&uni, &pr_u, &mut tv_u).unwrap();
            sv_u.finish(&op_u, &mut tv_u).unwrap();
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

            reg.check_witness(&w).unwrap();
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
            let subs = Subspaces::new(23, 23);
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
