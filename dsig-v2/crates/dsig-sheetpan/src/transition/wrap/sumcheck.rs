//! The one-claim SDW1, SFR2 and SFQ1 openings. Public boundary: joint evaluation
//! point and value, supplied by the preceding inner reduction.
use super::transcript::Ports;
use crate::gadgets::{FinalMleLayout, FinalMleTree, SigmaLayout, extract_ring_frob_factors};
use crate::structured::{
    LinkRangeRule, RowBinExtLin as L, RowBinExtRegion as Region, RowBinExtTerm as T,
    StructWordLin as W, StructWordRegion, StructWordTerm as U,
};
use crate::unified::UnifiedStepSpec;
use dsig_binfield::{
    BinExt as E, GF2_64,
    pcs::{dual_y_frob_tables, powers_alpha},
};
use dsig_slab::{Layout, SegId, binext_mul::apply_frob, word_ops::ShiftOp};

pub fn pins(point: &[E], value: E) -> Vec<u64> {
    point
        .iter()
        .chain([&value])
        .flat_map(|v| v.0.map(|l| l.0))
        .collect()
}

// Seven groups of 64 lanes at the top of the tape. Preserve the
// original 512-lane reservation for SDW1.
fn transpose_start(vars: usize) -> usize {
    (1 << (vars - 11)) - 512
}
const SIGMA: usize = 576;
const POINT: usize = 650 * 8;
pub(super) const POINT_WORD: usize = POINT * 8;
pub(super) const VALUE_WORD: usize = (POINT + 29) * 8;
const SCRATCH: usize = POINT + 30;
const MLE: FinalMleLayout = FinalMleLayout {
    coeffs_base: 0,
    fold_base: 512,
};
const WEIGHT: usize = (MLE.fold_base + FinalMleLayout::FOLD_LANES) * 8;
// Short tails fit between the high coefficient and the transcript state.
// Consume the original low coefficients directly at the absorb source.
const SHORT: FinalMleTree<9> = FinalMleTree {
    coeffs_base: 0,
    // Leave 1,024 contiguous slots for the full degree-512 FFT.
    fold_base: 2 * FinalMleTree::<9>::COEFF_LANES,
};

fn link(
    spec: &mut UnifiedStepSpec,
    a: SegId,
    aw: usize,
    sa: usize,
    b: SegId,
    bw: usize,
    sb: usize,
    n: usize,
) {
    spec.link_ranges.push(LinkRangeRule {
        src_seg: a,
        src_word_base: aw,
        src_stride_log: sa,
        dst_seg: b,
        dst_word_base: bw,
        dst_stride_log: sb,
        count: n,
        word_pairs: (0..5).map(|i| (i, i)).collect(),
    });
}

// Transpose the 64 lanes into the 320 binary coefficients. Each
// butterfly swaps the high half of one word and low half of the other.
fn transpose(
    layout: &Layout,
    t: &Ports,
    words: &mut [u64],
    spec: &mut UnifiedStepSpec,
) -> [u64; 320] {
    let vars = layout.segment(t.tape).vars;
    let start = transpose_start(vars);
    let mut reg = StructWordRegion::new(t.tape, vars - 11, 5);
    let base = layout.word_range(t.tape).start;
    let data = layout.word_range(t.seg).start;
    link(spec, t.seg, t.lane_evals_word, 3, t.tape, start * 32, 5, 64);
    for i in 0..64 {
        for j in 0..5 {
            words[base + (start + i) * 32 + j] = words[data + t.lane_evals_word + i * 8 + j];
        }
    }
    for (s, sh) in [32u8, 16, 8, 4, 2, 1].into_iter().enumerate() {
        let a = start + s * 64;
        let delta = (a + 64) as i32 - 2 * a as i32;
        let mask = u64::MAX / ((1u64 << sh) + 1);
        for j in 0..5u32 {
            let prev = U::shifted(j, ShiftOp::Id, 32);
            reg.push_and(
                a,
                32,
                W::zero()
                    .with_term(U::same(j, ShiftOp::Srl(sh)))
                    .with_term(prev),
                W::from_const(mask),
                W::same(j + 5),
            );
            reg.push_xor(
                a,
                32,
                W::same(j)
                    .with_term(U::same(j + 5, ShiftOp::Sll(sh)))
                    .with_term(U::child(j, ShiftOp::Id, delta)),
            );
            reg.push_xor(
                a,
                32,
                W::same(j + 5)
                    .with_term(prev)
                    .with_term(U::child(j, ShiftOp::Id, delta + 1)),
            );
            for i in 0..32 {
                let from = base + (a + i) * 32 + j as usize;
                let to = base + (a + 64 + 2 * i) * 32 + j as usize;
                let (l, r) = (words[from], words[from + 32 * 32]);
                let d = ((l >> sh) ^ r) & mask;
                words[from + 5] = d;
                words[to] = l ^ (d << sh);
                words[to + 32] = r ^ d;
            }
        }
    }
    let end = (start + 6 * 64) * 32;
    link(spec, t.tape, end, 5, t.seg, SIGMA * 64 + 56, 6, 64);
    spec.word_regions.push(reg);
    core::array::from_fn(|k| words[base + end + 32 * (k % 64) + k / 64])
}

// Scalar operations use fixed references within a single segment. Each
// product emits its constraint and its witness at the same address.
struct Arena<'a> {
    reg: Region,
    w: &'a mut [u64],
    next: usize,
}
fn fixed(id: usize, f: u16) -> L {
    L::zero().with_term(T::fixed((id % 512) as u32, f, (id / 512) as u32))
}
fn at(i: usize) -> L {
    fixed(i, 0)
}
fn read(w: &[u64], i: usize) -> E {
    Region::read_slot(w, 0, i, 0)
}
impl Arena<'_> {
    fn input(&mut self, v: E) -> usize {
        let i = self.next;
        self.next += 1;
        Region::write_slot(self.w, 0, i, 0, v);
        i
    }
    fn val(&self, a: &L) -> E {
        a.terms.iter().fold(a.constant, |x, t| {
            let crate::structured::LaneRef::Fixed(i) = t.lane_ref else {
                unreachable!()
            };
            x ^ apply_frob(read(self.w, i as usize * 512 + t.slot as usize), t.frob)
        })
    }
    fn mul(&mut self, a: L, b: L) -> L {
        let v = self.val(&a) * self.val(&b);
        let out = at(self.input(v));
        self.reg.push_mul(0, 1, a, b, out.clone());
        out
    }
    fn check(&mut self, a: L, b: L) {
        self.reg.push_lin(0, 1, a.xor_with(&b));
    }
}

pub fn compile_into(
    layout: &Layout,
    seg: SegId,
    t: &Ports,
    point: &[E],
    value: E,
    words: &mut [u64],
    spec: &mut UnifiedStepSpec,
) -> Result<(), String> {
    // Fold counts are checked against registered parameters by the
    // transcript compiler. Six low coordinates select ring lanes.
    let folds = t.folds.len();
    let final_vars = match (point.len(), folds) {
        (29, 11) => 12,
        (29, 14) | (27, 12) | (26, 11) => 9,
        _ => return Err("unsupported opening dimensions".into()),
    };
    let word_vars = folds + final_vars;
    let vars = layout.segment(seg).vars;
    if !(vars == 23 || (final_vars == 9 && vars == 22))
        || layout.segment(t.seg).vars != 22
        || !(21..=22).contains(&layout.segment(t.tape).vars)
        || seg == t.seg
        || seg == t.tape
        || words.len() != layout.words()
        || t.final_word != 0
        || t.calls > transpose_start(layout.segment(t.tape).vars)
    {
        return Err("opening sumcheck layout".into());
    }
    let ck = transpose(layout, t, words, spec);
    let mut small = Region::new(t.seg, 10, 3);
    small.tail_lane_start = t.eta_word / 64;
    let mut coeff_tails = Region::new(t.seg, 10, 3);
    let high_lane = 1usize << (final_vars - 3);
    coeff_tails.tail_lane_end = high_lane + 1;
    // The high coefficient is the sole live slot in its lane.
    coeff_tails.push_lin(high_lane, 1, L::same(1));
    spec.binext_regions.push(coeff_tails);
    let sigma = SigmaLayout { base_lane: SIGMA };
    sigma.emit_rows(&mut small);
    spec.binext_regions.push(small);
    let d = layout.word_range(t.seg);
    let alpha = t.start_word / 8;
    let a = read(&words[d.clone()], alpha);
    sigma.fill(&mut words[d.clone()], a, &ck);
    link(spec, t.seg, t.start_word, 3, t.seg, (SIGMA + 64) * 64, 3, 1);
    // Keep the value port fixed across schedules. The two vacant slots
    // on the shorter path are neither pinned nor read by any equation.
    for slot in (POINT..POINT + point.len()).chain([VALUE_WORD / 8]) {
        spec.dynamic_positions
            .extend(d.start + 8 * slot..d.start + 8 * slot + 5);
    }
    let mut p = Arena {
        reg: Region::new(t.seg, 4, 9),
        w: &mut words[d.clone()],
        next: POINT,
    };
    p.reg.tail_lane_end = 0;
    for &v in point {
        p.input(v);
    }
    p.next = VALUE_WORD / 8;
    p.input(value);
    assert_eq!(p.next, SCRATCH);
    let mut lanes: Vec<_> = (0..64).map(|i| at(t.lane_evals_word / 8 + i)).collect();
    for j in 0..6 {
        lanes = lanes
            .chunks_exact(2)
            .map(|v| v[0].xor_with(&p.mul(at(POINT + j), v[0].xor_with(&v[1]))))
            .collect();
    }
    p.check(lanes[0].clone(), at(VALUE_WORD / 8));

    let mut claim = at((SIGMA + 63) * 8 + 6);
    for i in 0..word_vars {
        let m = t.round_word / 8 + i * 8;
        let r = at(t.alpha_word / 8 + i * 8);
        let c2 = at(m + 1);
        let mut c0 = at(m);
        if i < folds {
            let e = at(m + 2).xor_with(&p.mul(r.clone(), at(m + 3)));
            c0 = c0.xor_with(&p.mul(at(t.beta_word / 8 + i), e));
        }
        let h = claim.xor_with(&c2).xor_with(&p.mul(r.clone(), c2));
        claim = c0.xor_with(&p.mul(r, h));
    }
    let end = p.next;
    p.mul(claim, L::constant(E::ONE));
    let coeff = ring_coeffs(&mut p, alpha, a);
    spec.binext_regions.push(p.reg);
    let r: Vec<_> = (0..word_vars)
        .map(|i| read(&words[d.clone()], t.alpha_word / 8 + 8 * i))
        .collect();
    let e = read(&words[d.clone()], end);
    if final_vars == 9 {
        let mut reg = Region::new(t.seg, 10, 3);
        reg.tail_lane_start = SHORT.fold_base;
        reg.tail_lane_end = SHORT.fold_base + FinalMleTree::<9>::FOLD_LANES;
        SHORT.emit_rows(&mut reg);
        spec.binext_regions.push(reg);
        link(
            spec,
            t.seg,
            t.alpha_word + 64 * folds,
            6,
            t.seg,
            SHORT.r_hi_loc(0).0 * 64,
            3,
            final_vars,
        );
        SHORT.fold_in_place(&mut words[d.clone()], &r[folds..]);
        packed_weight(
            layout,
            seg,
            (t.seg, t.alpha_word),
            coeff.0,
            end,
            word_vars,
            words,
            spec,
        );
        return Ok(());
    }
    {
        let mut reg = Region::new(seg, 11, 3);
        MLE.emit_rows(&mut reg);
        spec.binext_regions.push(reg);
        link(spec, t.seg, t.final_word, 3, seg, 0, 3, 1 << final_vars);
        link(
            spec,
            t.seg,
            t.alpha_word + 64 * folds,
            6,
            seg,
            MLE.r_hi_loc(0).0 * 64,
            3,
            final_vars,
        );
        let final_low: Vec<_> = (0..1 << final_vars)
            .map(|i| read(&words[d.clone()], t.final_word / 8 + i))
            .collect();
        MLE.fill(&mut words[layout.word_range(seg)], &final_low, &r[folds..]);
    }
    let mut q = Arena {
        reg: Region::new(seg, vars - 18, 9),
        w: &mut words[layout.word_range(seg)],
        next: WEIGHT,
    };
    q.reg.tail_lane_end = 0;
    let mle = at(MLE.out_loc().0 * 8);
    let c = q.next;
    for i in 0..320 {
        q.input(coeff.1[i]);
    }
    link(spec, t.seg, coeff.0 * 8, 3, seg, c * 8, 3, 320);
    let z = q.next;
    for &v in &point[6..] {
        q.input(v);
    }
    link(spec, t.seg, (POINT + 6) * 8, 3, seg, z * 8, 3, 23);
    let rp = q.next;
    for v in r {
        q.input(v);
    }
    link(spec, t.seg, t.alpha_word, 6, seg, rp * 8, 3, 23);
    let target = q.input(e);
    link(spec, t.seg, end * 8, 3, seg, target * 8, 3, 1);
    let mut w = L::zero();
    for i in 0..320 {
        let mut u = at(c + i);
        for j in 0..23 {
            let factor = at(rp + j)
                .xor_with(&fixed(z + j, i as u16))
                .with_const(E::ONE);
            u = q.mul(u, factor);
        }
        w = w.xor_with(&u);
    }
    let rhs = q.mul(w, mle);
    q.check(rhs, at(target));

    spec.binext_regions.push(q.reg);
    Ok(())
}

// The 320 trace-dual summands occupy 16 lanes of 20 exponents. Within a
// lane each row uses a fixed local Frobenius power. Across lanes a checked
// recurrence advances every coordinate by 20 powers. Each coordinate
// contributes 20 product rows and one recurrence row.
#[allow(clippy::too_many_arguments)]
fn packed_weight(
    layout: &Layout,
    seg: SegId,
    (source, alpha_word): (SegId, usize),
    coeff: usize,
    end: usize,
    dim: usize,
    words: &mut [u64],
    spec: &mut UnifiedStepSpec,
) {
    const LANES: usize = 16;
    const N: usize = 20;
    const Z: usize = N;
    let product = Z + dim;
    let sum_slot = product + dim * N;
    // Last eight slots of each lane are reserved for global challenges
    // and the terminal claim and polynomial value.
    const fn global(i: usize) -> usize {
        (i / 8) * 512 + 504 + i % 8
    }
    debug_assert!(sum_slot < global(0));
    let data = layout.word_range(source).start;
    let dst = layout.word_range(seg).start;
    let mut input = |from: usize, stride: usize, to: usize, count: usize| {
        link(spec, source, from, stride, seg, to * 8, 3, count);
        for i in 0..count {
            let pos = data + from + (i << stride);
            words.copy_within(pos..pos + 5, dst + (to + i) * 8);
        }
    };
    for lane in 0..LANES {
        input((coeff + lane * N) * 8, 3, lane * 512, N);
    }
    input((POINT + 6) * 8, 3, Z, dim);
    for j in (0..dim).step_by(8) {
        input(alpha_word + 64 * j, 6, global(j), (dim - j).min(8));
    }
    input(end * 8, 3, global(dim), 1);
    input(SHORT.out_loc().0 * 64, 3, global(dim + 1), 1);

    let mut reg = Region::new(seg, layout.segment(seg).vars - 18, 9);
    for slot in Z as u32..product as u32 {
        reg.push_lin(
            1,
            LANES - 1,
            L::same(slot).with_term(T::shifted(slot, N as u16, -1)),
        );
    }
    let mut sum = L::same(sum_slot as u32);
    for i in 0..N {
        let mut u = L::same(i as u32);
        for j in 0..dim {
            let factor = at(global(j))
                .with_const(E::ONE)
                .with_term(T::same_frob((Z + j) as u32, i as u16));
            let out = L::same((product + i * dim + j) as u32);
            reg.push_mul(0, LANES, u, factor, out.clone());
            u = out;
        }
        sum = sum.xor_with(&u);
    }
    reg.push_lin(0, LANES, sum);
    let weight = (0..LANES).fold(L::zero(), |v, lane| v.xor_with(&at(lane * 512 + sum_slot)));
    reg.push_mul(0, 1, weight, at(global(dim + 1)), at(global(dim)));
    spec.binext_regions.push(reg);

    let table = &mut words[layout.word_range(seg)];
    let mut z: Vec<_> = (0..dim).map(|j| read(table, Z + j)).collect();
    for lane in 0..LANES {
        for (j, &v) in z.iter().enumerate() {
            Region::write_slot(table, 9, lane, Z + j, v);
        }
        let mut sum = E::ZERO;
        for i in 0..N {
            let mut u = read(table, lane * 512 + i);
            for (j, v) in z.iter_mut().enumerate() {
                u *= E::ONE ^ *v ^ read(table, global(j));
                Region::write_slot(table, 9, lane, product + i * dim + j, u);
                *v = v.square();
            }
            sum ^= u;
        }
        Region::write_slot(table, 9, lane, sum_slot, sum);
    }
}

// Euler's identity for the trace-dual x factors. At alpha = x the
// Lagrange basis element is 1. (1 + d*inv)*(1 + y) = 0 enforces this
// even when d*y = f(alpha) degenerates to 0 = 0.
fn ring_coeffs(p: &mut Arena<'_>, alpha: usize, a: E) -> (usize, [E; 320]) {
    let (s, _) = extract_ring_frob_factors(&powers_alpha(a));
    let a3 = p.mul(at(alpha), fixed(alpha, 1));
    let f = fixed(alpha, 6)
        .xor_with(&fixed(alpha, 2))
        .xor_with(&a3)
        .xor_with(&at(alpha))
        .with_const(E::ONE);
    let mut x = E::from_gf64(GF2_64(2));
    let mut xs = vec![];
    for v in s {
        let d = p.mul(at(alpha).with_const(x), L::constant(x.square() ^ E::ONE));
        let denom = p.val(&d);
        let inv = p.input(if denom == E::ZERO {
            E::ZERO
        } else {
            denom.inverse()
        });
        let mask = p.mul(d.clone(), at(inv)).with_const(E::ONE);
        let y = p.input(v);
        p.reg
            .push_mul(0, 1, mask, at(y).with_const(E::ONE), L::zero());
        p.reg.push_mul(0, 1, d, at(y), f.clone());
        xs.push(at(y));
        x = x.square();
    }
    let a192 = p.mul(fixed(alpha, 6), fixed(alpha, 7));
    let powers = [
        L::constant(E::ONE),
        fixed(alpha, 6),
        fixed(alpha, 7),
        a192,
        fixed(alpha, 8),
    ];
    let mut ys = vec![];
    for row in dual_y_frob_tables() {
        let mut y = L::zero();
        for (&mask, pow) in row.iter().zip(&powers) {
            let v = (0..5)
                .rev()
                .fold(E::ZERO, |v, i| v.mul_y() ^ E::from_bit(mask >> i & 1 != 0));
            y = y.xor_with(&p.mul(pow.clone(), L::constant(v)));
        }
        ys.push(y);
    }
    let start = p.next;
    for i in 0..320 {
        p.mul(xs[i % 64].clone(), ys[i % 5].clone());
    }
    (start, core::array::from_fn(|i| read(p.w, start + i)))
}

#[cfg(test)]
mod tests {
    use super::super::transcript;
    use super::*;
    use crate::unified::UnifiedStepCo;
    use dsig_binfield::{BinTarget, BinTranscript, wire::Reader};
    use dsig_field::rng::XofRng;
    use dsig_slab::{Bits, KeccakCo, SlabOpening, SlabProver, SlabVerifier};

    #[test]
    fn packed_weight_matches_native_frobenius_sum() {
        check_packed::<23>();
        check_packed::<21>();
    }

    fn check_packed<const DIM: usize>() {
        let layout = Layout::new(&[("d", 22), ("m", 22)]).unwrap();
        let data = layout.id("d").unwrap();
        let mle = layout.id("m").unwrap();
        let mut words = vec![0; layout.words()];
        let mut rng = dsig_field::rng::SplitMix64::new(0x53465232);
        let mut sample = || E([(); 5].map(|_| GF2_64(rng.next_u64())));
        let coeff = dsig_binfield::pcs::RingFrobCoeffs::new(&powers_alpha(sample()));
        let z: [E; DIM] = core::array::from_fn(|_| sample());
        let r: [E; DIM] = core::array::from_fn(|_| sample());
        let result = sample();
        let target = coeff.eval(&r, &z, E::ONE) * result;
        let source = &mut words[layout.word_range(data)];
        for (i, &v) in coeff.coeffs().iter().enumerate() {
            Region::write_slot(source, 0, i, 0, v);
        }
        for j in 0..DIM {
            Region::write_slot(source, 0, POINT + 6 + j, 0, z[j]);
            Region::write_slot(source, 0, 400 + 8 * j, 0, r[j]);
        }
        Region::write_slot(source, 0, SHORT.out_loc().0 * 8, 0, result);
        Region::write_slot(source, 0, 320, 0, target);
        let mut spec = super::super::opening::empty();
        packed_weight(
            &layout,
            mle,
            (data, 400 * 8),
            0,
            320,
            DIM,
            &mut words,
            &mut spec,
        );
        spec.validate(&layout).unwrap();
        let check = |words: &[u64]| {
            spec.check_witness(
                &Bits {
                    layout: &layout,
                    words,
                },
                &[],
            )
        };
        check(&words).unwrap();
        assert_eq!(spec.binext_regions[0].rows.len(), DIM * 21 + 2);
        // Last exponent block: transported coefficient, advanced coordinate,
        // last product and lane sum. Also re-pin a bad target consistently.
        let sum = 20 + DIM * 21;
        for slot in [19, 20, sum - 1, sum] {
            let i = layout.word_range(mle).start + 8 * (15 * 512 + slot);
            words[i] ^= 1;
            assert!(check(&words).is_err());
            words[i] ^= 1;
        }
        words[layout.word_range(data).start + 8 * 320] ^= 1;
        words[layout.word_range(mle).start + 8 * (2 * 512 + 504 + DIM % 8)] ^= 1;
        assert!(check(&words).unwrap_err().contains("binext_region"));
    }

    #[test]
    fn folded_tails_match_native_monomial_evaluation() {
        fn check<const V: usize>(tree: FinalMleTree<V>) {
            let mut reg = Region::new(SegId(0), V - 1, 3);
            tree.emit_rows(&mut reg);
            let mut words = vec![0; reg.num_lanes() * 64];
            let mut rng = dsig_field::rng::SplitMix64::new(0x53465232);
            let mut sample = || E([(); 5].map(|_| GF2_64(rng.next_u64())));
            let mut coeffs: Vec<_> = (0..1 << V).map(|_| sample()).collect();
            let r: [E; V] = core::array::from_fn(|_| sample());
            let got = tree.fill(&mut words, &coeffs, &r);
            for j in 0..V {
                for block in coeffs.chunks_exact_mut(2 << j) {
                    let (lo, hi) = block.split_at_mut(1 << j);
                    for (x, &a) in hi.iter_mut().zip(lo.iter()) {
                        *x ^= a;
                    }
                }
            }
            assert_eq!(got, dsig_binfield::poly::mle_eval(&coeffs, &r));
            reg.check_witness(&words).unwrap();
            for (lane, slot) in [
                (tree.coeffs_base + FinalMleTree::<V>::COEFF_LANES - 1, 7),
                (tree.fold_base, 0),
                tree.r_hi_loc(V - 1),
                tree.out_loc(),
            ] {
                let pos = lane * 64 + slot * 8;
                words[pos] ^= 1;
                assert!(reg.check_witness(&words).is_err());
                words[pos] ^= 1;
            }
        }
        check(SHORT);
        check(MLE);
    }

    #[test]
    fn ring_weight_at_vanishing_denominator() {
        let mut w = vec![0; 1 << 16];
        let mut arena = Arena {
            reg: Region::new(SegId(0), 4, 9),
            w: &mut w,
            next: 0,
        };
        let a = E::from_gf64(GF2_64(2));
        arena.input(a);
        let (_, coeff) = ring_coeffs(&mut arena, 0, a);
        assert_eq!(
            &coeff,
            dsig_binfield::pcs::RingFrobCoeffs::new(&powers_alpha(a)).coeffs()
        );
        arena.reg.check_witness(arena.w).unwrap();
    }

    #[test]
    #[ignore = "set DWW_WRAP_FIBERS, DWW_WRAP_STATE and DWW_WRAP_CLAIM to matching SDW1 exports"]
    fn sdw1_sumcheck() {
        let get = |key| std::fs::read(std::env::var_os(key).unwrap()).unwrap();
        let state = get("DWW_WRAP_STATE");
        let mut r = Reader::new(&state);
        let prefix = core::array::from_fn(|_| r.word().unwrap());
        let claim = get("DWW_WRAP_CLAIM");
        let mut r = Reader::new(&claim);
        let z = r.exts(29).unwrap();
        let value = r.ext().unwrap();
        let wire = get("DWW_WRAP_FIBERS");
        let op = SlabOpening::from_bytes(&wire[11 * 80 + 116 * 8..]).unwrap();
        let layout = Layout::new(&[("k", 23), ("t", 22), ("d", 22), ("a", 23)]).unwrap();
        let id = |s| layout.id(s).unwrap();
        let segs = transcript::Segs {
            keccak: id("k"),
            data: id("d"),
            tape: id("t"),
        };
        let mut spec = UnifiedStepSpec {
            word_regions: vec![],
            binext_regions: vec![],
            link_ranges: vec![],
            link_triples: vec![],
            dynamic_positions: vec![],
            min_link_dims: [0; 3],
            bshout: None,
            ring_frob: None,
            fft_gkr: None,
            transcript: None,
            squeeze: None,
        };
        let mut words = vec![0; layout.words()];
        let t =
            transcript::compile_into(&layout, segs, prefix, &op, &mut words, &mut spec).unwrap();
        compile_into(&layout, id("a"), &t, &z, value, &mut words, &mut spec).unwrap();
        let mut public = t.pins.clone();
        public.extend(pins(&z, value));
        spec.validate(&layout).unwrap();
        let check = |w: &[u64]| {
            spec.check_witness(
                &Bits {
                    layout: &layout,
                    words: w,
                },
                &public,
            )
        };
        check(&words).unwrap();
        for (seg, offset) in [
            (t.seg, t.round_word + 10 * 64 + 24),
            (t.seg, t.final_word + 5),
            (t.seg, POINT * 8),
            (id("a"), WEIGHT * 8),
        ] {
            let j = layout.word_range(seg).start + offset;
            words[j] ^= 1;
            assert!(check(&words).is_err());
            words[j] ^= 1;
        }
        let decide = |words: Vec<u64>, public: &[u64]| {
            let co = KeccakCo {
                variant: dsig_keccak_gkr::Variant::TurboShake12,
                seg: segs.keccak,
                instances: transcript::INSTANCES,
            };
            let mut rng = XofRng::from_seed([1; 32]);
            let mut tp = BinTranscript::new(b"pcs");
            let mut sp = SlabProver::commit(
                layout.clone(),
                words,
                BinTarget::Classical128,
                b"pcs",
                &mut tp,
            )
            .unwrap();
            let k = sp.run(&co, &mut rng, &mut tp).unwrap();
            let claims = sp.take_claims();
            let u = UnifiedStepCo {
                spec: &spec,
                vk_digest: spec.spec_digest(),
                dynamic_values: public,
                prior_claims: &claims,
            };
            let p = sp.run(&u, &mut rng, &mut tp).unwrap();
            let op = sp.open(&mut tp).unwrap();
            let mut tv = BinTranscript::new(b"pcs");
            let mut sv = SlabVerifier::new(
                layout.clone(),
                &op.commitment,
                BinTarget::Classical128,
                b"pcs",
                &mut tv,
            )
            .unwrap();
            sv.run(&co, &k, &mut tv).unwrap();
            let claims = sv.take_claims();
            sv.run(
                &UnifiedStepCo {
                    prior_claims: &claims,
                    ..u
                },
                &p,
                &mut tv,
            )
            .is_ok()
                && sv.finish(&op, &mut tv).is_ok()
        };
        assert!(decide(words.clone(), &public));
        // Re-pin a wrong value consistently; only the ring switch now fails.
        words[layout.word_range(t.seg).start + (POINT + 29) * 8] ^= 1;
        public[t.pins.len() + 29 * 5] ^= 1;
        assert!(!decide(words, &public));
    }
}
