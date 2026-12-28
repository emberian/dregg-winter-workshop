//! The Keccak GKR segment of a cycle key: the verifier of its child's `KeccakCo`, over 8,192 or
//! 16,384 instances, in a 23-variable segment. Its rows and links are
//! `Dsig.Sheetpan.KeccakRows.template` ([`FoldedKeccak::install`]); this module fills the segment
//! and records the transcript bindings. The caller binds the two outgoing claims.

use super::{KECCAK_GKR_LAYERS as N, KECCAK_RC_BITS, KeccakGkrLayout as K, KeccakLayerWitness};
use crate::circuit_layout::STEP_KECCAK_LOG_INSTANCES;
use crate::gadgets::{
    fill_sumcheck_deg2, fill_sumcheck_deg3_monomial, fill_sumcheck_deg3_monomial_boundary,
    fill_sumcheck_gruen, fill_sumcheck_gruen_boundary,
};
use crate::structured::RowBinExtRegion as Region;
use crate::transcript_tape::{SqueezeDstSpan, TranscriptRecorder};
use crate::unified::UnifiedStepSpec;
use dsig_binfield::BinExt;
use dsig_keccak_gkr::{GkrProof, ROW_VARS, Variant, rmfe::PACK};
use dsig_slab::{Layout, SegId};

pub const SEGMENT_VARS: usize = K::LANE_VARS + K::SLOT_VARS + 9;
// The statement absorbed by the ordinary Slab KeccakCo. Exercise the
// actual coprocessor in tests so a change on either side is detected.
const SLAB_STATEMENT: &[u8] = b"dsig-spine/keccak";
const POS: usize = ROW_VARS;
const INPUT: usize = POS + PACK.trailing_zeros() as usize;
/// The room for the output point at the end of lane 31 (`KeccakRows.r0`).
const POINT_ROOM: usize = POS + STEP_KECCAK_LOG_INSTANCES + 1;
const MAX_PACKS: usize = POINT_ROOM - INPUT;
const LAST: usize = N - 1;

// KA and KB hold 512 slots per lane. Lanes 12..16 and 30 are groups of 64
// small lanes for the sum-check chains (`KeccakRows.chains`). Each chain
// occupies one extra small lane for its final claim.
const PACK_BASE: usize = K::VM_LANE_START * 64;
const POS_BASE: usize = PACK_BASE + N * (MAX_PACKS + 1);
const SPLIT: usize = (K::VM_LANE_END * 64 - POS_BASE) / (POS + 1);
const POS_TAIL: usize = (K::KB_LANE0 + N + 1) * 64;
const INPUT_BASE: usize = POS_TAIL + (N - SPLIT) * (POS + 1);
const BOUNDARY: usize = 31;
const R0: usize = (BOUNDARY + 1) * 512 - POINT_ROOM;
const TOP: usize = R0 - 1;
const BELOW: usize = R0 - 2;
const _: () = assert!(SPLIT < N && INPUT_BASE + INPUT + 1 <= BOUNDARY * 64);

/// `KeccakRows.pos`: the first small lane of layer `l`'s position chain.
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

/// The ordinary KeccakCo of a cycle child, over `2^log_instances`
/// instances: 13 for an 8,192-row Keccak segment and 14 for a 16,384-row
/// one. Append I/O directly after the last instance coordinate, then lift
/// into the parent table. Only the pack chains lengthen.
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

    fn point(&self) -> usize {
        POS + self.log_instances
    }
    /// The pack rounds of a layer, the one parameter of `KeccakRows.template`.
    fn rounds(&self) -> usize {
        self.point() - INPUT
    }
    fn packs(&self, l: usize) -> usize {
        PACK_BASE + l * (self.rounds() + 1)
    }

    /// Segment-relative BinExt slot numbers, each eight u64 words.
    /// The output claim comes first, then the input claim.
    pub fn boundary_slots(&self) -> [(Vec<usize>, usize); 2] {
        let output = (R0..R0 + self.point()).collect();
        let input = (0..self.point())
            .map(|i| {
                if i < INPUT {
                    (INPUT_BASE + i) * 8 + 3
                } else {
                    (self.packs(LAST) + i - INPUT) * 8 + 4
                }
            })
            .collect();
        [(output, TOP), (input, BELOW)]
    }

    /// Register the segment's three regions and its links,
    /// `Dsig.Sheetpan.KeccakRows.template` at this key's pack rounds.
    pub fn install(&self, layout: &Layout, spec: &mut UnifiedStepSpec) -> Result<(), String> {
        crate::lean_piece::keccak_segment(self.rounds())?.install_constraints(layout, &[self.seg], spec)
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
            || proof.log_instances() as usize != self.log_instances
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
        rec.absorb_const_small(&[Variant::TurboShake12.tag(), self.log_instances as u8]);
        rec.absorb_const_header(SLAB_STATEMENT);
        let r0: Vec<_> = (0..self.point()).map(|i| draw(rec, R0 + i, dst)).collect();
        for (i, x) in r0.iter().copied().enumerate() {
            Region::write_slot(words, 0, R0 + i, 0, x);
        }
        rec.absorb_witness_exts(self.seg, TOP * 8, proof.top());
        Region::write_slot(words, 0, TOP, 0, proof.top()[0]);
        let mut y = [[BinExt::ZERO; MAX_PACKS]; N];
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
                let base = (positions(l) + k) * 8;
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
            let base = (INPUT_BASE + i) * 8;
            rec.absorb_witness_exts(self.seg, (base + 1) * 8, msg);
            input[i] = draw(rec, base + 3, dst);
        }
        rec.absorb_witness_exts(self.seg, BELOW * 8, proof.below());
        Region::write_slot(words, 0, BELOW, 0, proof.below()[0]);

        let kg = K { seg: self.seg };
        let layers: &mut [KeccakLayerWitness; N] = layers.as_mut_slice().try_into().unwrap();
        for l in 0..LAST {
            layers[l].next_rho_x = layers[l + 1].rho_x;
        }
        layers[LAST].next_rho_x.copy_from_slice(&input[..POS]);
        // Learn U(s), F and the bottom mu before filling the chains.
        let out = kg.start_layers(words, layers);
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
                positions(l),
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
            if positions(l + 1) == positions(l) + POS + 1 {
                fill_sumcheck_deg3_monomial_boundary(
                    words,
                    positions(l) + POS,
                    end[l],
                    pack_end[l + 1],
                );
            }
            layers[l].end_next = end[l + 1];
        }
        layers[LAST].end_next = fill_sumcheck_deg2(
            words,
            INPUT_BASE,
            out[LAST].v_next,
            proof.bottom().as_chunks::<2>().0,
            &input,
        );
        let (mu, top, factor) = Boundary {
            words: &mut *words,
            next: BOUNDARY * 512,
        }
        .run();
        kg.finish_layers(words, BinExt::ONE, (&mu, top, factor), layers, &out);
        Ok(())
    }
}

// The witness of lane 31 (`KeccakRows.ends31`): its products in the order of
// the rows, read from the layer and sum-check lanes.
struct Boundary<'a> {
    words: &'a mut [u64],
    next: usize,
}

impl Boundary<'_> {
    fn read(&self, id: usize) -> BinExt {
        Region::read_slot(self.words, 0, id, 0)
    }

    fn mul(&mut self, a: BinExt, b: BinExt) -> BinExt {
        let id = self.next;
        assert!(id < BELOW);
        self.next += 1;
        let v = a * b;
        Region::write_slot(self.words, 0, id, 0, v);
        v
    }

    fn product(&mut self, mut it: impl Iterator<Item = BinExt>) -> BinExt {
        let first = it.next().unwrap();
        it.fold(first, |a, b| self.mul(a, b))
    }

    fn run(mut self) -> ([BinExt; PACK], BinExt, BinExt) {
        let r: [BinExt; INPUT] = core::array::from_fn(|i| self.read(R0 + i));
        let x: [BinExt; POS] = core::array::from_fn(|i| self.read(ka(0, K::A_X + i)));
        let place = |v: BinExt, i, z: usize| if (z >> i) & 1 == 0 { v ^ BinExt::ONE } else { v };
        let mut mu = vec![BinExt::ONE];
        for &bit in &r[POS..] {
            for i in 0..mu.len() {
                let hi = self.mul(mu[i], bit);
                mu[i] ^= hi;
                mu.push(hi);
            }
        }

        let mut top = self.read(TOP);
        let rc = dsig_field::keccak::RC[23];
        for z in KECCAK_RC_BITS {
            if rc >> z & 1 != 0 {
                top ^= self.product((0..POS).map(|i| place(r[i], i, z)));
            }
        }

        // Exactly 1600 positions: three disjoint dyadic intervals.
        let mut weight = BinExt::ZERO;
        for (base, free) in [(0, 10), (1024, 9), (1536, 6)] {
            let mut part = self.product((0..free).map(|i| BinExt::ONE ^ r[i] ^ x[i]));
            for i in free..POS {
                part = self.mul(part, place(r[i], i, base));
                part = self.mul(part, place(x[i], i, base));
            }
            weight ^= part;
        }
        self.mul(weight, self.read(kb(0, K::B_F)));

        let mut folded: Vec<BinExt> = (0..PACK).map(|i| self.read(kb(LAST, K::B_MU + i))).collect();
        for i in POS..INPUT {
            let t = self.read((INPUT_BASE + i) * 8 + 3);
            folded = folded.chunks_exact(2).map(|p| p[0] ^ self.mul(p[0] ^ p[1], t)).collect();
        }
        let factor = self.mul(folded[0], self.read(BELOW));
        (core::array::from_fn(|i| mu[i]), top, factor)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::unified::UnifiedStepCo;
    use dsig_binfield::{BIN_EXT_BYTES, BinTarget, BinTranscript};
    use dsig_field::rng::{SplitMix64, XofRng};
    use dsig_slab::{Bits, SlabProver, SlabVerifier};

    fn empty_spec() -> UnifiedStepSpec {
        UnifiedStepSpec {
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
        }
    }

    // Check a recorded reduction against the native verifier, immediately
    // after absorbing run index zero.
    fn differential(
        kg: &FoldedKeccak,
        layout: &Layout,
        mut rec: TranscriptRecorder,
        mut native: BinTranscript,
        proof: &GkrProof,
    ) -> Result<(UnifiedStepSpec, Vec<u64>), String> {
        let mut spec = empty_spec();
        kg.install(layout, &mut spec)?;
        spec.validate(layout).map_err(|e| format!("{e:?}"))?;
        let mut words = vec![0; layout.words()];
        let mut dst = vec![];
        let prefix = rec.squeezed_words();
        kg.record(&mut rec, &mut dst, proof, &mut words)?;
        spec.check_witness(&Bits { layout, words: &words }, &[])?;

        let claims = dsig_keccak_gkr::verify(
            Variant::TurboShake12,
            1 << kg.log_instances,
            SLAB_STATEMENT,
            proof,
            &mut native,
        )
        .map_err(|e| format!("native packed Keccak: {e:?}"))?;
        if claims.len() != 2 {
            return Err("packed Keccak claim count".into());
        }
        for ((point, value), claim) in kg.boundary_slots().into_iter().zip(claims) {
            let read: Vec<_> = point.iter().map(|&id| Region::read_slot(&words, 0, id, 0)).collect();
            if read != claim.point || Region::read_slot(&words, 0, value, 0) != claim.value {
                return Err("packed Keccak boundary mismatch".into());
            }
        }
        if rec.challenge_ext().0 != native.challenge_ext() {
            return Err("packed Keccak transcript mismatch".into());
        }

        // Check every absorb location against the wire payload, and every
        // squeeze destination against the corresponding permutation output.
        let tape = rec.finish();
        let count = 2 + N * (2 + kg.rounds() + POS) + INPUT;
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
            ) || !span.validate(layout)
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
        Ok((spec, words))
    }

    #[test]
    fn folded_keccak_matches_native_and_constrains_all_pack_rounds() {
        let label = b"packed-keccak-test";
        let variant = Variant::TurboShake12;
        let layout = Layout::new(&[("kg", SEGMENT_VARS)]).unwrap();
        let kg = FoldedKeccak::new(layout.id("kg").unwrap(), 8192).unwrap();
        let mut rng = SplitMix64::new(0x73646732);
        let states: Vec<_> = (0..1 << kg.log_instances).map(|_| [(); 25].map(|_| rng.next_u64())).collect();
        let (_, proof) = dsig_keccak_gkr::prove(variant, SLAB_STATEMENT, &states, &mut BinTranscript::new(label));
        let (spec, mut words) =
            differential(&kg, &layout, TranscriptRecorder::new(label), BinTranscript::new(label), &proof).unwrap();

        // Read the actual Slab statement, append the I/O bit, and lift
        // through the segment selector. The native verifier must agree on
        // both 29-coordinate claims in the same order.
        use dsig_slab::{CoVerifier, KeccakCo};
        let table = Layout::new(&[("other", 28), ("tree", 25)]).unwrap();
        let co = KeccakCo {
            seg: table.id("tree").unwrap(),
            instances: 1 << 13,
            variant,
        };
        let claims = co.verify(&table, &proof, &mut BinTranscript::new(label)).unwrap();
        assert_eq!(claims.len(), 2);
        for (j, (xyz, val)) in kg.boundary_slots().into_iter().enumerate() {
            let mut point: Vec<_> = xyz.iter().map(|&id| Region::read_slot(&words, 0, id, 0)).collect();
            point.push(BinExt::from_bit(j == 0));
            let lifted = table.lift(co.seg, &point);
            assert_eq!(lifted.len(), 29);
            assert_eq!(claims[j], (lifted, Region::read_slot(&words, 0, val, 0)));
        }
        let check = |words: &[u64]| spec.check_witness(&Bits { layout: &layout, words }, &[]);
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
        let p = sp.run(&co, &mut XofRng::from_seed([11; 32]), &mut tp).unwrap();
        let opening = sp.open(&mut tp).unwrap();
        let mut tv = BinTranscript::new(label);
        let mut sv =
            SlabVerifier::new(layout.clone(), &opening.commitment, target, dsig_binfield::Destination::Chain, label, &mut tv).unwrap();
        sv.run(&co, &p, &mut tv).unwrap();
        sv.finish(&opening, &mut tv).unwrap();

        for slot in [ka(K::NZ_LANE, K::A_NZ), kb(LAST, K::B_RC), R0 + kg.point() - 1, TOP, BELOW] {
            words[slot * 8] ^= 1;
            assert!(check(&words).is_err(), "unconstrained slot {slot}");
            words[slot * 8] ^= 1;
        }

        // Mutate the last pack message on either side of
        // the position-chain split. Recompute all dependent witnesses.
        let layer = &proof.layers()[0];
        let width = layer.product.len() + layer.packs.len() + layer.positions.len() + layer.values.len();
        for l in [0, SPLIT - 1, SPLIT, LAST] {
            let mut bytes = wire.clone();
            let index = 1 + l * width + layer.product.len() + 2 * (kg.rounds() - 1);
            bytes[16 + BIN_EXT_BYTES * index] ^= 1;
            let bad = GkrProof::from_bytes(&bytes).unwrap();
            assert!(
                dsig_keccak_gkr::verify(variant, states.len(), SLAB_STATEMENT, &bad, &mut BinTranscript::new(label)).is_err()
            );
            kg.record(&mut TranscriptRecorder::new(label), &mut vec![], &bad, &mut words).unwrap();
            assert!(check(&words).is_err(), "accepted changed pack at layer {l}");
        }
    }
}
