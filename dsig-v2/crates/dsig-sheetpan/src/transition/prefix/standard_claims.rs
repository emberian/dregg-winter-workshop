//! Lift the four SFR2 coprocessor claims, check the ragged outer terminal,
//! and bind the unified inner chain to those claims plus the remaining
//! (already scaled) obligations. The caller must bind both remainder ports.
use super::{
    standard_lookup::StandardLookup,
    standard_unified::{self, Slots},
};
use crate::keccak_gkr::packed::FoldedKeccak;
use crate::structured::{LinkRangeRule, RowBinExtLin as L, RowBinExtRegion as Region};
use crate::unified::{UnifiedStepProof, UnifiedStepSpec};
use dsig_binfield::BinExt as E;
use dsig_binfield::poly::eq_eval;
use dsig_slab::{Claim, Layout, SegId};

pub const VARS: usize = 19;
pub const TARGET_WORD: usize = 0;
pub const WEIGHT_WORD: usize = 8;
const N: usize = 29;
const SLOT_VARS: usize = VARS - 9;

fn link(spec: &mut UnifiedStepSpec, src: SegId, dst: SegId, slots: &[(usize, usize)]) {
    for chunk in slots.chunks(51) {
        spec.link_ranges.push(LinkRangeRule {
            src_seg: src,
            src_word_base: 0,
            src_stride_log: 0,
            dst_seg: dst,
            dst_word_base: 0,
            dst_stride_log: 0,
            count: 1,
            word_pairs: chunk
                .iter()
                .flat_map(|&(a, b)| (0..5).map(move |i| (8 * a + i, 8 * b + i)))
                .collect(),
        });
    }
}

pub fn prepare(
    layout: &Layout,
    main: SegId,
    child_layout: &Layout,
    kg: &FoldedKeccak,
    ss: &StandardLookup,
    words: &mut [u64],
    spec: &mut UnifiedStepSpec,
) -> Result<[Claim; 4], String> {
    if child_layout.bit_vars() != N
        || layout.segment(main).vars < 16
        || words.len() != layout.words()
    {
        return Err("SFR2 prior layout".into());
    }
    let k = child_layout.id("keccak").ok_or("missing Keccak segment")?;
    let [(o, ov), (i, iv)] = kg.boundary_slots();
    let [(a, av), (q, qv)] = ss.boundary_slots();
    let inputs = [
        (kg.seg, o.to_vec(), ov, k, Some(E::ONE)),
        (kg.seg, i.to_vec(), iv, k, Some(E::ZERO)),
        (ss.seg, a, av, ss.arena, None),
        (ss.seg, q, qv, ss.queries, None),
    ];
    let mut reg = Region::new(main, layout.segment(main).vars - 16, 7);
    reg.tail_lane_end = 1;
    let mut prior = Vec::new();
    for (j, (source, low, value, local, io)) in inputs.into_iter().enumerate() {
        let row = &words[layout.word_range(source)];
        let mut z: Vec<_> = low
            .iter()
            .map(|&s| Region::read_slot(row, 0, s, 0))
            .collect();
        z.extend(io);
        if z.len() != child_layout.segment(local).vars {
            return Err("prior claim dimension".into());
        }
        let point = child_layout.lift(local, &z);
        let v = Region::read_slot(row, 0, value, 0);
        let base = j * 32;
        let mut copies: Vec<_> = low
            .iter()
            .enumerate()
            .map(|(i, &slot)| (slot, base + i))
            .collect();
        copies.push((value, base + N));
        link(spec, source, main, &copies);
        for (i, &x) in point.iter().enumerate().skip(low.len()) {
            reg.push_lin(0, 1, L::same((base + i) as u32).with_const(x));
        }
        for (i, &x) in point.iter().chain([&v]).enumerate() {
            Region::write_slot(&mut words[layout.word_range(main)], 0, base + i, 0, x);
        }
        prior.push((point, v));
    }
    spec.binext_regions.push(reg);
    prior.try_into().map_err(|_| "expected four claims".into())
}

/// Reference witness decomposition only. The prior contribution is recomputed
/// from the linked fields rather than accepted from this calculation.
pub fn subtract_prior(prior: &[Claim; 4], alpha: E, rho: &[E], mut full: [E; 2]) -> [E; 2] {
    let mut power = E::ONE;
    for (z, v) in prior {
        full[0] ^= power * *v;
        full[1] ^= power * eq_eval(z, rho);
        power *= alpha;
    }
    full
}

struct Arithmetic {
    reg: Region,
    wires: Vec<E>,
    copies: Vec<(usize, usize)>,
}
impl Arithmetic {
    fn input(&mut self, v: E) -> L {
        let i = self.wires.len();
        self.wires.push(v);
        L::same(i as u32)
    }
    fn read(&mut self, src: &[u64], slot: usize) -> L {
        self.copies.push((slot, self.wires.len()));
        self.input(Region::read_slot(src, 0, slot, 0))
    }
    fn eval(&self, a: &L) -> E {
        // Only same-lane identity terms are constructed by this builder.
        a.terms
            .iter()
            .fold(a.constant, |x, t| x ^ self.wires[t.slot as usize])
    }
    fn mul(&mut self, a: L, b: L) -> L {
        let c = self.input(self.eval(&a) * self.eval(&b));
        self.reg.push_mul(0, 1, a, b, c.clone());
        c
    }
    fn eq(&mut self, point: &[L], other: &[L]) -> L {
        point
            .iter()
            .zip(other)
            .fold(L::constant(E::ONE), |acc, (x, y)| {
                self.mul(acc, x.xor_with(y).with_const(E::ONE))
            })
    }
    fn horner(&mut self, alpha: &L, terms: impl DoubleEndedIterator<Item = L>) -> L {
        terms
            .rev()
            .reduce(|acc, x| self.mul(acc, alpha.clone()).xor_with(&x))
            .unwrap()
    }
}

#[allow(clippy::too_many_arguments)]
pub fn finish(
    layout: &Layout,
    main: SegId,
    seg: SegId,
    slots: &Slots,
    proof: &UnifiedStepProof,
    child_spec: &UnifiedStepSpec,
    remainder: [E; 2],
    words: &mut [u64],
    spec: &mut UnifiedStepSpec,
) -> Result<(), String> {
    let max = child_spec.max_outer_vars();
    if words.len() != layout.words()
        || main == seg
        || layout.segment(seg).vars != VARS
        || slots.rho.len() != N
        || slots.r_outer.len() != max
        || slots.tau_outer.len() != max
        || slots.word_finals.len() != child_spec.word_regions.len()
        || slots.be_finals.len() != child_spec.binext_regions.len()
        || max == 0
        || slots.word_finals.is_empty()
    {
        return Err("SFR2 claims shape".into());
    }
    let mut b = Arithmetic {
        reg: Region::new(seg, 0, SLOT_VARS),
        wires: vec![],
        copies: vec![],
    };
    let rest_target = b.input(remainder[0]);
    let rest_weight = b.input(remainder[1]);
    let src = &words[layout.word_range(main)];
    let ai = b.read(src, slots.alpha_in);
    let rho: Vec<_> = slots.rho.iter().map(|&i| b.read(src, i)).collect();
    let mut targets = Vec::new();
    let mut weights = Vec::new();
    for j in 0..4 {
        let point: Vec<_> = (0..N).map(|i| b.read(src, j * 32 + i)).collect();
        weights.push(b.eq(&point, &rho));
        targets.push(b.read(src, j * 32 + N));
    }
    let target = rest_target.xor_with(&b.horner(&ai, targets.into_iter()));
    let weight = rest_weight.xor_with(&b.horner(&ai, weights.into_iter()));
    let table = b.read(src, slots.table_val);

    // Ragged regions have different widths. Their common eq(tau,r) is
    // factored outside the Horner sum. Missing high variables are zero.
    let tau: Vec<_> = slots.tau_outer.iter().map(|&i| b.read(src, i)).collect();
    let outer: Vec<_> = slots.r_outer.iter().map(|&i| b.read(src, i)).collect();
    let eq = b.eq(&tau, &outer);
    let mut suffix = vec![L::constant(E::ONE); max + 1];
    for j in (0..max).rev() {
        suffix[j] = b.mul(suffix[j + 1].clone(), outer[j].clone().with_const(E::ONE));
    }
    let sizes = child_spec
        .word_regions
        .iter()
        .map(|x| x.outer_vars())
        .chain(child_spec.binext_regions.iter().map(|x| x.outer_vars()));
    let mut terms = Vec::new();
    for (&triple, n) in slots.word_finals.iter().chain(&slots.be_finals).zip(sizes) {
        let [a, h, c] = triple.map(|i| b.read(src, i));
        let residual = b.mul(a, h).xor_with(&c);
        terms.push(if n == max {
            residual
        } else {
            b.mul(residual, suffix[n].clone())
        });
    }
    let ao = b.read(src, slots.alpha_outer);
    let total = b.horner(&ao, terms.into_iter());
    let final_outer = b.read(src, slots.outer_final);
    b.reg.push_mul(0, 1, eq, total, final_outer);

    standard_unified::fill_inner(layout, main, proof, b.eval(&target), words)?;
    let src = &words[layout.word_range(main)];
    let init = b.read(src, slots.inner_init);
    let terminal = b.read(src, slots.inner_final);
    b.reg.push_lin(0, 1, target.xor_with(&init));
    b.reg.push_mul(0, 1, weight, table, terminal);
    let w = &mut words[layout.word_range(seg)];
    if b.wires.len() > w.len() / 8 {
        return Err("SFR2 claim arena exhausted".into());
    }
    for (i, v) in b.wires.into_iter().enumerate() {
        Region::write_slot(w, 0, i, 0, v);
    }
    link(spec, main, seg, &b.copies);
    spec.binext_regions.push(b.reg);
    Ok(())
}

#[test]
fn lifted_priors_and_ragged_finals() {
    use crate::gadgets::emit_sumcheck_deg2_rows;
    use crate::structured::{StructWordRegion, quad_next_claim};
    use crate::transition::join::wrap::opening::empty;
    use dsig_binfield::BinTranscript;
    use dsig_slab::Bits;

    let child = Layout::new(&[("aux", 28), ("keccak", 25), ("cw", 24), ("reads", 17)]).unwrap();
    let layout = Layout::new(&[
        ("main", standard_unified::SEGMENT_VARS),
        ("kg", crate::keccak_gkr::packed::SEGMENT_VARS),
        ("ss", super::standard_lookup::SEGMENT_VARS),
        ("claims", VARS),
    ])
    .unwrap();
    let main = layout.id("main").unwrap();
    let seg = layout.id("claims").unwrap();
    let kg = FoldedKeccak {
        seg: layout.id("kg").unwrap(),
    };
    let ss = StandardLookup {
        seg: layout.id("ss").unwrap(),
        arena: child.id("cw").unwrap(),
        queries: child.id("reads").unwrap(),
    };
    let mut words = vec![0; layout.words()];
    let mut rng = BinTranscript::new(b"SFR2/claims-ragged");
    for (s, boundary) in [
        (kg.seg, kg.boundary_slots().map(|(p, v)| (p.to_vec(), v))),
        (ss.seg, ss.boundary_slots()),
    ] {
        for (p, v) in boundary {
            for slot in p.into_iter().chain([v]) {
                Region::write_slot(
                    &mut words[layout.word_range(s)],
                    0,
                    slot,
                    0,
                    rng.challenge_ext(),
                );
            }
        }
    }
    let mut spec = empty();
    let prior = prepare(&layout, main, &child, &kg, &ss, &mut words, &mut spec).unwrap();
    assert_eq!(prior[0].0[24], E::ONE);
    assert_eq!(prior[1].0[24], E::ZERO);
    let mut widths = empty();
    widths
        .word_regions
        .push(StructWordRegion::new(ss.arena, 9, 9));
    widths.binext_regions.push(Region::new(ss.queries, 5, 3));
    let max = widths.max_outer_vars();
    let inner = standard_unified::INNER;
    let slots = Slots {
        alpha_in: 200,
        table_val: 201,
        alpha_outer: 202,
        outer_final: 203,
        word_finals: vec![[204, 205, 206]],
        be_finals: vec![[207, 208, 209]],
        tau_outer: (220..220 + max).collect(),
        r_outer: (260..260 + max).collect(),
        inner_init: inner * 8,
        inner_final: (inner + N) * 8,
        rho: (0..N).map(|i| (inner + i) * 8 + 3).collect(),
        ..Slots::default()
    };
    let w = &mut words[layout.word_range(main)];
    let mut sample = |i| {
        let x = rng.challenge_ext();
        Region::write_slot(w, 0, i, 0, x);
        x
    };
    let alpha = sample(slots.alpha_in);
    let beta = sample(slots.alpha_outer);
    let [a, b, c] = slots.word_finals[0].map(&mut sample);
    let [d, e, f] = slots.be_finals[0].map(&mut sample);
    let tau: Vec<_> = slots.tau_outer.iter().copied().map(&mut sample).collect();
    let r: Vec<_> = slots.r_outer.iter().copied().map(&mut sample).collect();
    let rho: Vec<_> = slots.rho.iter().copied().map(&mut sample).collect();
    let mask = r[5..].iter().fold(E::ONE, |acc, &x| acc * (E::ONE ^ x));
    let outer = eq_eval(&tau, &r) * ((a * b) ^ c ^ (beta * mask * ((d * e) ^ f)));
    Region::write_slot(w, 0, slots.outer_final, 0, outer);
    let target = rng.challenge_ext();
    let inner_messages: Vec<_> = (0..N)
        .map(|_| [rng.challenge_ext(), rng.challenge_ext()])
        .collect();
    let weight = inner_messages
        .iter()
        .zip(&rho)
        .fold(target, |v, (&msg, &x)| quad_next_claim(v, msg, x));
    Region::write_slot(w, 0, slots.table_val, 0, E::ONE);
    let proof = UnifiedStepProof {
        outer: vec![],
        word_finals: vec![],
        be_finals: vec![],
        bshout: None,
        ring_frob: None,
        fft_gkr: None,
        inner: inner_messages,
        table_val: E::ONE,
    };
    let mut chain = Region::new(main, standard_unified::SEGMENT_VARS - 12, 3);
    emit_sumcheck_deg2_rows(&mut chain, inner, N);
    spec.binext_regions.push(chain);
    let rest = subtract_prior(&prior, alpha, &rho, [target, weight]);
    finish(
        &layout, main, seg, &slots, &proof, &widths, rest, &mut words, &mut spec,
    )
    .unwrap();
    spec.validate(&layout).unwrap();
    let check = |w: &[u64]| {
        spec.check_witness(
            &Bits {
                layout: &layout,
                words: w,
            },
            &[],
        )
    };
    check(&words).unwrap();
    for (s, i) in [
        (main, 24 * 8),
        (main, 8 * (32 * 3 + 28)),
        (main, slots.outer_final * 8),
        (main, slots.rho[0] * 8),
        (main, slots.table_val * 8),
        (seg, TARGET_WORD),
        (seg, WEIGHT_WORD),
    ] {
        let at = layout.word_range(s).start + i;
        words[at] ^= 1;
        assert!(check(&words).is_err());
        words[at] ^= 1;
    }
}
