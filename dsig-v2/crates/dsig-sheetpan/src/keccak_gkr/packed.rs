//! The SDG2 two-view and SFR2 single-view Keccak reductions share a 23-variable
//! Keccak GKR segment, including lanes that SSP1 lends to its EvalVm.
//! The transcript and the two outgoing claims must be bound by the caller.

use super::{KECCAK_GKR_LAYERS as N, KECCAK_RC_BITS, KeccakGkrLayout as K, KeccakLayerWitness, V};
use crate::circuit_layout::STEP_KECCAK_LOG_INSTANCES;
use crate::gadgets::{
    fill_sumcheck_deg2, fill_sumcheck_deg3_monomial, fill_sumcheck_deg3_monomial_boundary,
    fill_sumcheck_gruen, fill_sumcheck_gruen_boundary,
};
use crate::structured::{
    LinkRangeRule, RowBinExtLin as Lin, RowBinExtRegion as Region, RowBinExtTerm as Term,
};
use crate::transcript_tape::{SqueezeDstSpan, TranscriptRecorder};
use dsig_binfield::BinExt;
use dsig_keccak_gkr::{GkrProof, ROW_VARS, Variant, rmfe::PACK};
use dsig_slab::SegId;

pub const STATEMENT: &[u8] = b"dsig-sheetpan/packed-keccak/v1";
pub const SEGMENT_VARS: usize = K::LANE_VARS + K::SLOT_VARS + 9;
// The statement absorbed by the ordinary Slab KeccakCo. Exercise the
// actual coprocessor in tests so a change on either side is detected.
const SLAB_STATEMENT: &[u8] = b"dsig-spine/keccak";
const POS: usize = ROW_VARS;
const INPUT: usize = POS + PACK.trailing_zeros() as usize;
const PACKED_POINT: usize = POS + STEP_KECCAK_LOG_INSTANCES + 1;
const FOLDED_POINT: usize = POS + 13;
const MAX_PACKS: usize = PACKED_POINT - INPUT;
const LAST: usize = N - 1;

// KA and KB hold 512 slots per lane. Reinterpret unused lanes 12..16
// and 30 as groups of 64 small lanes for the existing sumcheck gadgets.
// Each chain occupies one extra small lane for its final claim.
const PACK_BASE: usize = K::VM_LANE_START * 64;
const POS_BASE: usize = PACK_BASE + N * (MAX_PACKS + 1);
const SPLIT: usize = (K::VM_LANE_END * 64 - POS_BASE) / (POS + 1);
const POS_TAIL: usize = (K::KB_LANE0 + N + 1) * 64;
const INPUT_BASE: usize = POS_TAIL + (N - SPLIT) * (POS + 1);
const BOUNDARY: usize = 31;
const R0: usize = (BOUNDARY + 1) * 512 - PACKED_POINT;
#[cfg(test)]
const TOP: usize = R0 - 1;
#[cfg(test)]
const BELOW: usize = R0 - 2;
const _: () = assert!(SPLIT < N && INPUT_BASE + INPUT + 1 <= BOUNDARY * 64);

fn positions(l: usize) -> usize {
    if l < SPLIT {
        POS_BASE + l * (POS + 1)
    } else {
        POS_TAIL + (l - SPLIT) * (POS + 1)
    }
}
fn ka(l: usize, slot: usize) -> usize {
    K::slot_word_off(l, slot) / 8
}
fn kb(l: usize, slot: usize) -> usize {
    ka(K::kb_lane(l), slot)
}
fn next_rc(l: usize) -> u64 {
    if l == LAST {
        0
    } else {
        dsig_field::keccak::RC[22 - l]
    }
}

/// SDG2 appends a view selector as the last coordinate. Split that
/// coordinate off before inserting I/O and lifting the local segment.
pub type PackedKeccak = KeccakReduction<PACKED_POINT>;

/// The ordinary KeccakCo of an SFR2 or compact key, over
/// `2^log_instances` instances: 13 for an 8,192-row Keccak segment and 14
/// for a 16,384-row one. Append I/O directly after the last instance
/// coordinate, then lift into the parent table. The position and boundary
/// slots are those of [`KeccakReduction`]. Only the pack chains lengthen.
#[derive(Clone, Copy, Debug)]
pub struct FoldedKeccak {
    pub seg: SegId,
    pub log_instances: usize,
}

impl FoldedKeccak {
    /// The reduction of a KeccakCo with `instances` instances.
    pub fn new(seg: SegId, instances: usize) -> Result<Self, &'static str> {
        if !matches!(instances, 8192 | 16384) {
            return Err("unsupported folded Keccak instance count");
        }
        Ok(Self {
            seg,
            log_instances: instances.ilog2() as usize,
        })
    }

    fn schedule(&self) -> Schedule {
        Schedule {
            seg: self.seg,
            point: POS + self.log_instances,
            header: SLAB_STATEMENT,
        }
    }

    /// Segment-relative BinExt slot numbers, each eight u64 words.
    /// The output claim comes first, then the input claim.
    pub fn boundary_slots(&self) -> [(Vec<usize>, usize); 2] {
        self.schedule().boundary_slots()
    }

    pub fn regions(&self) -> Vec<Region> {
        self.schedule().regions()
    }
    pub fn links(&self) -> Vec<LinkRangeRule> {
        self.schedule().links()
    }
    pub fn record(
        &self,
        rec: &mut TranscriptRecorder,
        dst: &mut Vec<SqueezeDstSpan>,
        proof: &GkrProof,
        words: &mut [u64],
    ) -> Result<(), &'static str> {
        self.schedule().record(rec, dst, proof, words)
    }
}

/// POINT fixes both the recursive key and its Fiat–Shamir schedule.
/// Keep the position and boundary slots fixed across the two layouts.
/// Only the packed chains shrink from eleven rounds to nine per layer.
#[derive(Clone, Copy, Debug)]
pub struct KeccakReduction<const POINT: usize> {
    pub seg: SegId,
}

impl<const POINT: usize> KeccakReduction<POINT> {
    const HEADER: &'static [u8] = match POINT {
        PACKED_POINT => STATEMENT,
        FOLDED_POINT => SLAB_STATEMENT,
        _ => panic!("unsupported Keccak reduction width"),
    };

    fn schedule(&self) -> Schedule {
        Schedule {
            seg: self.seg,
            point: POINT,
            header: Self::HEADER,
        }
    }

    /// Segment-relative BinExt slot numbers, each eight u64 words.
    /// The output claim comes first, then the input claim.
    pub fn boundary_slots(&self) -> [([usize; POINT], usize); 2] {
        self.schedule()
            .boundary_slots()
            .map(|(z, v)| (z.try_into().unwrap(), v))
    }

    pub fn regions(&self) -> Vec<Region> {
        self.schedule().regions()
    }
    pub fn links(&self) -> Vec<LinkRangeRule> {
        self.schedule().links()
    }
    pub fn record(
        &self,
        rec: &mut TranscriptRecorder,
        dst: &mut Vec<SqueezeDstSpan>,
        proof: &GkrProof,
        words: &mut [u64],
    ) -> Result<(), &'static str> {
        self.schedule().record(rec, dst, proof, words)
    }
}

// A 27-variable forest slice has at most 13 additional coordinates in
// Slab's 40-variable domain. Keep both legacy profiles byte-for-byte
// identical. For longer pack chains use the unused *fronts* of KB lanes
// 16 and 29. Their only reserved slots start at B_MU and B_F respectively.
const MAX_POINT: usize = FOLDED_POINT + 13;
const LONG_POS: usize = PACK_BASE + N * (MAX_POINT - INPUT + 1);
const LONG_MID: usize = (K::KB_LANE0 + N) * 64;
const LONG_INPUT: usize = POS_TAIL + 4 * (POS + 1);
const _: () = assert!(
    (LONG_POS + 3 * (POS + 1)) * 8 <= (K::KB_LANE0 - 1) * 512 + K::B_MU
        && (LONG_MID + 5 * (POS + 1)) * 8 <= (K::KB_LANE0 + N) * 512 + K::B_F
        && LONG_INPUT + INPUT + 1 <= BOUNDARY * 64
);

#[derive(Clone, Copy)]
pub(crate) struct Schedule {
    seg: SegId,
    point: usize,
    header: &'static [u8],
}

impl Schedule {
    fn rounds(self) -> usize {
        self.point - INPUT
    }
    fn packs(self, l: usize) -> usize {
        PACK_BASE + l * (self.rounds() + 1)
    }
    fn wide(self) -> bool {
        self.point > PACKED_POINT
    }
    fn pos(self, l: usize) -> usize {
        if !self.wide() {
            positions(l)
        } else if l < 3 {
            LONG_POS + l * (POS + 1)
        } else if l < 8 {
            LONG_MID + (l - 3) * (POS + 1)
        } else {
            POS_TAIL + (l - 8) * (POS + 1)
        }
    }
    fn input(self) -> usize {
        if self.wide() { LONG_INPUT } else { INPUT_BASE }
    }
    fn r0(self) -> usize {
        if self.wide() {
            (BOUNDARY + 1) * 512 - MAX_POINT
        } else {
            R0
        }
    }
    fn top(self) -> usize {
        self.r0() - 1
    }
    fn below(self) -> usize {
        self.r0() - 2
    }
    pub(crate) fn boundary_slots(&self) -> [(Vec<usize>, usize); 2] {
        let output = (self.r0()..self.r0() + self.point).collect();
        let input = (0..self.point)
            .map(|i| {
                if i < INPUT {
                    (self.input() + i) * 8 + 3
                } else {
                    (self.packs(LAST) + i - INPUT) * 8 + 4
                }
            })
            .collect();
        [(output, self.top()), (input, self.below())]
    }
    pub fn regions(&self) -> Vec<Region> {
        let kg = K { seg: self.seg };
        let (mut a, mut b) = kg.regions();
        kg.emit_rows(&mut a, &mut b);
        // The two large regions check canonical slot tails for all lanes.
        a.tail_lane_end = b.tail_lane_start;
        b.tail_lane_end = 1 << K::LANE_VARS;
        // Both verifier profiles always have a predecessor. There is no genesis bypass or
        // external constant lookup for the next round's iota mask.
        b.push_lin(
            K::NZ_LANE,
            1,
            Lin::same(K::A_NZ as u32).with_const(BinExt::ONE),
        );
        for l in 0..N {
            for (i, z) in KECCAK_RC_BITS.iter().enumerate() {
                let bit = BinExt::from_bit(next_rc(l) >> z & 1 != 0);
                b.push_lin(
                    K::kb_lane(l),
                    1,
                    Lin::same((K::B_RC + i) as u32).with_const(bit),
                );
            }
        }
        Boundary {
            schedule: *self,
            rows: Some(&mut b),
            words: None,
            next: BOUNDARY * 512,
        }
        .run();

        let mut chains = Region::new(self.seg, 11, 3);
        chains.tail_lane_end = 0;
        crate::lean_piece::gruen_chain(&mut chains, PACK_BASE, self.packs(N) - PACK_BASE - 1)
            .expect("Dsig.Sheetpan.Chain.gruen at the fixed Keccak pack chain");
        // Each contiguous group has one boundary lane between rounds.
        let mut start = 0;
        for end in 1..=N {
            if end == N || self.pos(end) != self.pos(end - 1) + POS + 1 {
                crate::lean_piece::deg3m_chain(
                    &mut chains,
                    self.pos(start),
                    (end - start) * (POS + 1) - 1,
                )
                .expect("Dsig.Sheetpan.Chain.deg3m at the fixed Keccak position chains");
                start = end;
            }
        }
        // The template is compiled in and its three parameters fit in u64.
        crate::lean_piece::deg2_chain(&mut chains, self.input(), INPUT)
            .expect("Dsig.Sheetpan.Chain.deg2 at a fixed Keccak input chain");
        vec![a, b, chains]
    }

    pub fn links(&self) -> Vec<LinkRangeRule> {
        let mut links = vec![];
        let mut link = |src, src_stride_log, dst, dst_stride_log, count| {
            links.push(LinkRangeRule {
                src_seg: self.seg,
                src_word_base: src * 8,
                src_stride_log,
                dst_seg: self.seg,
                dst_word_base: dst * 8,
                dst_stride_log,
                count,
                word_pairs: (0..5).map(|i| (i, i)).collect(),
            });
        };
        for l in 0..N {
            let (p, x) = (self.packs(l), self.pos(l));
            if l == 0 {
                link(self.r0() + INPUT, 3, p * 8 + 3, 6, self.rounds());
            } else {
                link(self.packs(l - 1) * 8 + 4, 6, p * 8 + 3, 6, self.rounds());
            }
            link(kb(l, K::B_UEVAL), 3, p * 8, 3, 1);
            link((p + self.rounds()) * 8, 3, x * 8, 3, 1);
            link(x * 8 + 4, 6, ka(l, K::A_X), 3, POS);
            let (ux, end) = if l == LAST {
                (self.input() * 8 + 3, self.input() + INPUT)
            } else {
                (self.pos(l + 1) * 8 + 4, self.pos(l + 1) + POS)
            };
            link(ux, 6, ka(l, K::A_UX), 3, POS);
            link(end * 8, 3, ka(l, K::A_END_NEXT), 3, 1);
        }
        link(kb(LAST, K::B_V), 3, self.input() * 8, 3, 1);
        links
    }

    /// Start immediately after the run index, stop immediately before
    /// SelfShout. Fill one segment and record the transcript bindings.
    /// This synthesizes even when the GKR equations do not hold.
    pub fn record(
        &self,
        rec: &mut TranscriptRecorder,
        dst: &mut Vec<SqueezeDstSpan>,
        proof: &GkrProof,
        words: &mut [u64],
    ) -> Result<(), &'static str> {
        if words.len() != 1 << (SEGMENT_VARS - 6)
            || proof.variant() != Variant::TurboShake12
            || proof.log_instances() as usize != (self.point - POS)
            || !proof.has_valid_shape()
        {
            return Err("bad packed Keccak shape");
        }
        let draw = |rec: &mut TranscriptRecorder, slot, dst: &mut Vec<SqueezeDstSpan>| {
            dst.push(SqueezeDstSpan {
                sqz_word_offset: rec.squeezed_words(),
                sqz_word_stride: 0,
                seg: self.seg,
                base_word: slot * 8,
                stride_words: 0,
                count: 1,
                elem_words: 5,
            });
            rec.challenge_ext().0
        };
        rec.absorb_const_small(&[Variant::TurboShake12.tag(), (self.point - POS) as u8]);
        rec.absorb_const_header(self.header);
        let r0: Vec<_> = (0..self.point)
            .map(|i| draw(rec, self.r0() + i, dst))
            .collect();
        for (i, x) in r0.iter().copied().enumerate() {
            Region::write_slot(words, 0, self.r0() + i, 0, x);
        }
        rec.absorb_witness_exts(self.seg, self.top() * 8, proof.top());
        Region::write_slot(words, 0, self.top(), 0, proof.top()[0]);
        let mut y = [[BinExt::ZERO; MAX_POINT - INPUT]; N];
        let mut layers = Vec::with_capacity(N);
        for (l, lp) in proof.layers().iter().enumerate() {
            rec.absorb_witness_exts(self.seg, kb(l, K::B_U) * 8, &lp.product);
            let s = draw(rec, kb(l, K::B_S), dst);
            // As in SSP1 we take the first draw and constrain both inverses.
            if !dsig_keccak_gkr::generates(s) {
                return Err("packed Keccak challenge lies in a proper subfield");
            }
            for (k, msg) in lp.packs.chunks_exact(2).enumerate() {
                let base = (self.packs(l) + k) * 8;
                rec.absorb_witness_exts(self.seg, (base + 1) * 8, msg);
                y[l][k] = draw(rec, base + 4, dst);
            }
            let mut rho_x = [BinExt::ZERO; POS];
            for (k, msg) in lp.positions.chunks_exact(3).enumerate() {
                let base = (self.pos(l) + k) * 8;
                rec.absorb_witness_exts(self.seg, (base + 1) * 8, msg);
                rho_x[k] = draw(rec, base + 4, dst);
            }
            rec.absorb_witness_exts(self.seg, kb(l, K::B_T) * 8, &lp.values);
            layers.push(KeccakLayerWitness {
                s,
                product: lp.product.clone(),
                values: lp.values,
                rho_x,
                next_rho_x: [BinExt::ZERO; POS],
                beta: draw(rec, ka(l, K::A_BETA), dst),
                end_next: BinExt::ZERO,
                rc_next: next_rc(l),
            });
        }
        let mut input = [BinExt::ZERO; INPUT];
        for (i, msg) in proof.bottom().chunks_exact(2).enumerate() {
            let base = (self.input() + i) * 8;
            rec.absorb_witness_exts(self.seg, (base + 1) * 8, msg);
            input[i] = draw(rec, base + 3, dst);
        }
        rec.absorb_witness_exts(self.seg, self.below() * 8, proof.below());
        Region::write_slot(words, 0, self.below(), 0, proof.below()[0]);

        let kg = K { seg: self.seg };
        let layers: &mut [KeccakLayerWitness; N] = layers.as_mut_slice().try_into().unwrap();
        for l in 0..LAST {
            layers[l].next_rho_x = layers[l + 1].rho_x;
        }
        layers[LAST].next_rho_x.copy_from_slice(&input[..POS]);
        // Learn U(s), F and the bottom mu before filling the chains.
        let out = kg.start_layers(words, BinExt::ONE, layers);
        let mut pack_end = [BinExt::ZERO; N];
        let mut end = [BinExt::ZERO; N];
        for (l, lp) in proof.layers().iter().enumerate() {
            let point = if l == 0 {
                &r0[INPUT..]
            } else {
                &y[l - 1][..self.rounds()]
            };
            pack_end[l] = fill_sumcheck_gruen(
                words,
                self.packs(l),
                out[l].u_at_s,
                &lp.packs,
                point,
                &y[l][..self.rounds()],
            );
            end[l] = fill_sumcheck_deg3_monomial(
                words,
                self.pos(l),
                pack_end[l],
                lp.positions.as_chunks::<3>().0,
                &layers[l].rho_x,
            );
        }
        for l in 0..LAST {
            fill_sumcheck_gruen_boundary(
                words,
                self.packs(l) + self.rounds(),
                pack_end[l],
                out[l + 1].u_at_s,
            );
            if self.pos(l + 1) == self.pos(l) + POS + 1 {
                fill_sumcheck_deg3_monomial_boundary(
                    words,
                    self.pos(l) + POS,
                    end[l],
                    pack_end[l + 1],
                );
            }
            layers[l].end_next = end[l + 1];
        }
        layers[LAST].end_next = fill_sumcheck_deg2(
            words,
            self.input(),
            out[LAST].v_next,
            proof.bottom().as_chunks::<2>().0,
            &input,
        );
        let (mu, top, factor) = Boundary {
            schedule: *self,
            rows: None,
            words: Some(words),
            next: BOUNDARY * 512,
        }
        .run();
        kg.finish_layers(words, BinExt::ONE, (&mu, top, factor), layers, &out);
        Ok(())
    }
}

// The boundary is small enough to execute directly in lane 31. The same
// program emits rows and fills their assigned slots. Read the existing
// layer and sumcheck lanes directly, without an arena of mirror values.
struct Boundary<'a> {
    schedule: Schedule,
    rows: Option<&'a mut Region>,
    words: Option<&'a mut [u64]>,
    next: usize,
}

impl Boundary<'_> {
    fn read(&self, id: usize) -> V {
        let value = self
            .words
            .as_ref()
            .map_or(BinExt::ZERO, |w| Region::read_slot(w, 0, id, 0));
        let t = Term::fixed((id % 512) as u32, 0, (id / 512) as u32);
        V {
            lin: Lin::zero().with_term(t),
            v: value,
        }
    }

    fn mul(&mut self, a: &V, b: &V) -> V {
        let id = self.next;
        assert!(id < self.schedule.below());
        self.next += 1;
        let out = V::slot(id % 512, a.v * b.v);
        if let Some(r) = &mut self.rows {
            r.push_mul(BOUNDARY, 1, a.lin.clone(), b.lin.clone(), out.lin.clone());
        }
        if let Some(w) = &mut self.words {
            Region::write_slot(w, 0, id, 0, out.v);
        }
        out
    }

    fn check(&mut self, id: usize, v: &V) {
        let diff = self.read(id).xor(v);
        if let Some(r) = &mut self.rows {
            r.push_lin(BOUNDARY, 1, diff.lin);
        }
    }

    fn product(&mut self, mut it: impl Iterator<Item = V>) -> V {
        let first = it.next().unwrap();
        it.fold(first, |a, b| self.mul(&a, &b))
    }

    fn run(mut self) -> ([BinExt; PACK], BinExt, BinExt) {
        let r: [V; INPUT] = core::array::from_fn(|i| self.read(self.schedule.r0() + i));
        let x: [V; POS] = core::array::from_fn(|i| self.read(ka(0, K::A_X + i)));
        let place = |v: &V, i, z: usize| {
            if (z >> i) & 1 == 0 {
                v.xor(&V::one())
            } else {
                v.clone()
            }
        };
        let mut mu = vec![V::one()];
        for bit in &r[POS..] {
            for i in 0..mu.len() {
                let hi = self.mul(&mu[i], bit);
                mu[i] = mu[i].xor(&hi);
                mu.push(hi);
            }
        }
        let first = ka(K::KB_LANE0 - 1, K::B_MU);
        for (i, m) in mu.iter().enumerate() {
            self.check(first + i, m);
        }

        let mut top = self.read(self.schedule.top());
        let rc = dsig_field::keccak::RC[23];
        for z in KECCAK_RC_BITS {
            if rc >> z & 1 != 0 {
                top = top.xor(&self.product((0..POS).map(|i| place(&r[i], i, z))));
            }
        }
        self.check(ka(K::KB_LANE0 - 1, K::B_V), &top);

        // Exactly 1600 positions: three disjoint dyadic intervals.
        let mut weight = V::zero();
        for (base, free) in [(0, 10), (1024, 9), (1536, 6)] {
            let mut part = self.product((0..free).map(|i| V::one().xor(&r[i]).xor(&x[i])));
            for i in free..POS {
                part = self.mul(&part, &place(&r[i], i, base));
                part = self.mul(&part, &place(&x[i], i, base));
            }
            weight = weight.xor(&part);
        }
        let top_end = self.mul(&weight, &self.read(kb(0, K::B_F)));
        self.check((self.schedule.pos(0) + POS) * 8, &top_end);

        let mut folded: Vec<V> = (0..PACK)
            .map(|i| self.read(kb(LAST, K::B_MU + i)))
            .collect();
        for i in POS..INPUT {
            let t = self.read((self.schedule.input() + i) * 8 + 3);
            folded = folded
                .chunks_exact(2)
                .map(|p| p[0].xor(&self.mul(&p[0].xor(&p[1]), &t)))
                .collect();
        }
        let factor = self.mul(&folded[0], &self.read(self.schedule.below()));
        self.check(kb(N, K::B_F), &factor);
        (core::array::from_fn(|i| mu[i].v), top.v, factor.v)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::unified::UnifiedStepCo;
    use dsig_binfield::{BIN_EXT_BYTES, BinTarget};
    use dsig_field::rng::{SplitMix64, XofRng};
    use crate::unified::UnifiedStepSpec;
    use dsig_binfield::BinTranscript;
    use dsig_slab::{Bits, Layout, SlabProver, SlabVerifier};

    // Check a recorded reduction against the native verifier, immediately
    // after absorbing run index zero.
    fn differential<const POINT: usize>(
        mut rec: TranscriptRecorder,
        mut native: BinTranscript,
        proof: &GkrProof,
    ) -> Result<(Layout, UnifiedStepSpec, Vec<u64>), String> {
        let layout = Layout::new(&[("kg", SEGMENT_VARS)]).map_err(|e| format!("{e:?}"))?;
        let kg = KeccakReduction::<POINT> {
            seg: layout.id("kg").unwrap(),
        };
        let spec = UnifiedStepSpec {
            word_regions: vec![],
            binext_regions: kg.regions(),
            link_ranges: kg.links(),
            link_triples: vec![],
            dynamic_positions: vec![],
            min_link_dims: [0; 3],
            bshout: None,
            ring_frob: None,
            fft_gkr: None,
            transcript: None,
            squeeze: None,
        };
        spec.validate(&layout).map_err(|e| format!("{e:?}"))?;
        let mut words = vec![0; layout.words()];
        let mut dst = vec![];
        let prefix = rec.squeezed_words();
        kg.record(&mut rec, &mut dst, proof, &mut words)?;
        spec.check_witness(
            &Bits {
                layout: &layout,
                words: &words,
            },
            &[],
        )?;

        let claims = dsig_keccak_gkr::verify(
            Variant::TurboShake12,
            1 << (POINT - POS),
            KeccakReduction::<POINT>::HEADER,
            proof,
            &mut native,
        )
        .map_err(|e| format!("native packed Keccak: {e:?}"))?;
        if claims.len() != 2 {
            return Err("packed Keccak claim count".into());
        }
        for ((point, value), claim) in kg.boundary_slots().into_iter().zip(claims) {
            if point
                .map(|id| Region::read_slot(&words, 0, id, 0))
                .as_slice()
                != claim.point
                || Region::read_slot(&words, 0, value, 0) != claim.value
            {
                return Err("packed Keccak boundary mismatch".into());
            }
        }
        if rec.challenge_ext().0 != native.challenge_ext() {
            return Err("packed Keccak transcript mismatch".into());
        }

        // Check every absorb location against the wire payload, and every
        // squeeze destination against the corresponding permutation output.
        let tape = rec.finish();
        let count = 2 + N * (2 + (POINT - INPUT) + POS) + INPUT;
        let start = tape
            .witness_spans
            .len()
            .checked_sub(count)
            .ok_or("missing packed Keccak absorbs")?;
        let mut payload = vec![];
        for span in &tape.witness_spans[start..] {
            if !matches!(
                span.elem_kind,
                crate::transcript_tape::WitnessElemKind::BinExtSlots { .. }
            ) || !span.validate(&layout)
                || span.count != 1
            {
                return Err("packed Keccak absorb out of bounds".into());
            }
            for i in 0..span.words_per_lane() / 5 {
                let at = span.base_word + 8 * i;
                payload.extend(words[at..at + 5].iter().flat_map(|x| x.to_le_bytes()));
            }
        }
        if payload != proof.to_bytes()[16..] {
            return Err("packed Keccak absorb slot mismatch".into());
        }
        let squeezed: Vec<_> = tape
            .call_outputs
            .iter()
            .zip(tape.call_used_words)
            .flat_map(|(out, n)| out[..n].iter().copied())
            .collect();
        if prefix + 5 * (dst.len() + 1) != squeezed.len() {
            return Err("packed Keccak squeeze count".into());
        }
        for (i, span) in dst.iter().enumerate() {
            let off = prefix + i * 5;
            if span.sqz_word_offset != off
                || span.seg != kg.seg
                || span.count != 1
                || span.elem_words != 5
                || words.get(span.base_word..span.base_word + 5) != Some(&squeezed[off..off + 5])
            {
                return Err("packed Keccak squeeze slot mismatch".into());
            }
        }
        Ok((layout, spec, words))
    }

    #[test]
    fn packed_keccak_matches_native_and_constrains_the_view_round() {
        exercise::<PACKED_POINT>(STATEMENT);
    }

    #[test]
    fn folded_keccak_matches_native_and_constrains_all_pack_rounds() {
        exercise::<FOLDED_POINT>(SLAB_STATEMENT);
    }

    fn exercise<const POINT: usize>(header: &[u8]) {
        let label = b"packed-keccak-test";
        let variant = Variant::TurboShake12;
        let mut rng = SplitMix64::new(0x73646732);
        let states: Vec<_> = (0..1 << (POINT - POS))
            .map(|_| [(); 25].map(|_| rng.next_u64()))
            .collect();
        let (_, proof) =
            dsig_keccak_gkr::prove(variant, header, &states, &mut BinTranscript::new(label));
        let (layout, spec, mut words) = differential::<POINT>(
            TranscriptRecorder::new(label),
            BinTranscript::new(label),
            &proof,
        )
        .unwrap();
        let kg = KeccakReduction::<POINT> {
            seg: layout.id("kg").unwrap(),
        };
        if POINT == FOLDED_POINT {
            // Read the actual Slab statement, append the I/O bit, and
            // lift through the segment selector. The native verifier
            // must agree on both 29-coordinate claims in the same order.
            use dsig_slab::{CoVerifier, KeccakCo};
            let table = Layout::new(&[("other", 28), ("tree", 25)]).unwrap();
            let co = KeccakCo {
                seg: table.id("tree").unwrap(),
                instances: 1 << 13,
                variant,
            };
            let claims = co
                .verify(&table, &proof, &mut BinTranscript::new(label))
                .unwrap();
            assert_eq!(claims.len(), 2);
            for (j, (xyz, val)) in kg.boundary_slots().into_iter().enumerate() {
                let mut point = xyz.map(|id| Region::read_slot(&words, 0, id, 0)).to_vec();
                point.push(BinExt::from_bit(j == 0));
                let lifted = table.lift(co.seg, &point);
                assert_eq!(lifted.len(), 29);
                assert_eq!(claims[j], (lifted, Region::read_slot(&words, 0, val, 0)));
            }
            let other = PackedKeccak { seg: kg.seg };
            assert!(
                other
                    .record(
                        &mut TranscriptRecorder::new(label),
                        &mut vec![],
                        &proof,
                        &mut words
                    )
                    .is_err()
            );
        }
        let check = |words: &[u64]| {
            spec.check_witness(
                &Bits {
                    layout: &layout,
                    words,
                },
                &[],
            )
        };
        let wire = proof.to_bytes();
        // All three regions and the links in one real Slab opening.
        let target = BinTarget::Everyday80;
        let co = UnifiedStepCo {
            spec: &spec,
            vk_digest: spec.spec_digest(),
            dynamic_values: &[],
            prior_claims: &[],
            bound: false,
        };
        let mut tp = BinTranscript::new(label);
        let mut sp =
            SlabProver::commit(layout.clone(), words.clone(), target, dsig_binfield::Destination::Chain, label, &mut tp).unwrap();
        let p = sp
            .run(&co, &mut XofRng::from_seed([11; 32]), &mut tp)
            .unwrap();
        let opening = sp.open(&mut tp).unwrap();
        let mut tv = BinTranscript::new(label);
        let mut sv =
            SlabVerifier::new(layout.clone(), &opening.commitment, target, dsig_binfield::Destination::Chain, label, &mut tv).unwrap();
        sv.run(&co, &p, &mut tv).unwrap();
        sv.finish(&opening, &mut tv).unwrap();

        for slot in [
            ka(K::NZ_LANE, K::A_NZ),
            kb(LAST, K::B_RC),
            R0 + POINT - 1,
            TOP,
            BELOW,
        ] {
            words[slot * 8] ^= 1;
            assert!(check(&words).is_err(), "unconstrained slot {slot}");
            words[slot * 8] ^= 1;
        }

        // Mutate the last pack message on either side of
        // the position-chain split. Recompute all dependent witnesses.
        let layer = &proof.layers()[0];
        let width =
            layer.product.len() + layer.packs.len() + layer.positions.len() + layer.values.len();
        for l in [0, SPLIT - 1, SPLIT, LAST] {
            let mut bytes = wire.clone();
            let index =
                1 + l * width + layer.product.len() + 2 * ((POINT - INPUT) - 1);
            bytes[16 + BIN_EXT_BYTES * index] ^= 1;
            let bad = GkrProof::from_bytes(&bytes).unwrap();
            assert!(
                dsig_keccak_gkr::verify(
                    variant,
                    states.len(),
                    header,
                    &bad,
                    &mut BinTranscript::new(label)
                )
                .is_err()
            );
            kg.record(
                &mut TranscriptRecorder::new(label),
                &mut vec![],
                &bad,
                &mut words,
            )
            .unwrap();
            assert!(check(&words).is_err(), "accepted changed pack at layer {l}");
        }
    }
}
