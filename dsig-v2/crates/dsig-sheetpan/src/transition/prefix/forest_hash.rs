//! Shared SFF1 prefix. The first 24 Keccak coordinates address positions
//! and instances. The view selector must move *after* I/O and segment
//! selection when the claim is lifted to the committed table.
use super::super::{
    link, read, tape,
    tuple_lookup::{self, TupleLookup},
};
use super::*;
use crate::keccak_gkr::packed::{SEGMENT_VARS, Schedule};
use crate::structured::{RowBinExtLin as L, RowBinExtRegion as Region};
use crate::transcript_tape::{SqueezeDstSpan, TranscriptRecorder};
use crate::unified::UnifiedStepSpec;
use dsig_slab::SegId;

struct Prefix {
    layout: Layout,
    words: Vec<u64>,
    spec: UnifiedStepSpec,
    public: Vec<u64>,
    rec: TranscriptRecorder,
    dst: Vec<SqueezeDstSpan>,
}

impl Prefix {
    fn id(&self, name: &str) -> SegId {
        self.layout.id(name).expect("registered prefix segment")
    }

    fn new(
        outer: &Layout,
        header: &[u8],
        root: &[u8; 48],
        views: &[View<'_>],
    ) -> Result<Self, String> {
        let k = views.len();
        let header_words = header.len().div_ceil(8);
        let header_bits = 6 + (header_words + 6).next_power_of_two().ilog2() as usize;
        let mut segments = vec![
            ("kg".to_string(), SEGMENT_VARS),
            ("header".to_string(), header_bits),
            ("joint".to_string(), forest_input::vars(k)?),
        ];
        let calls = 1024
            + 1024 * k
            + (header_words + views.iter().map(|v| v.1.len()).sum::<usize>()).div_ceil(16);
        segments.push((
            "tape".to_string(),
            12 + calls.next_power_of_two().ilog2() as usize,
        ));
        for i in 0..k {
            segments.push((
                format!("main{i}"),
                super::super::standard_unified::SEGMENT_VARS,
            ));
            segments.push((format!("lookup{i}"), tuple_lookup::SEGMENT_VARS));
        }
        let shapes: Vec<_> = segments.iter().map(|(n, v)| (n.as_str(), *v)).collect();
        let layout = Layout::new(&shapes).map_err(reason)?;
        let mut words = vec![0; layout.words()];
        let mut spec = super::super::wrap::opening::empty();
        let mut rec = TranscriptRecorder::new(LABEL);
        let pcs = dsig_binfield::pcs::BinPcsParams::for_target(
            outer.committed_vars(),
            BinTarget::Classical128,
        )
        .map_err(reason)?;
        rec.absorb_const_words(&pcs.descriptor_words());
        rec.absorb_const_words(&outer.descriptor_words());
        rec.absorb_const_count(header.len());
        let h = layout.id("header").ok_or(BAD)?;
        let start = layout.word_range(h).start;
        let public: Vec<_> = header
            .chunks(8)
            .chain(root.chunks(8))
            .map(|chunk| {
                let mut buf = [0; 8];
                buf[..chunk.len()].copy_from_slice(chunk);
                u64::from_le_bytes(buf)
            })
            .collect();
        // The diagnostic binds both inputs. A parent can link the last
        // six words to its colocated PCS verifier instead.
        words[start..start + public.len()].copy_from_slice(&public);
        spec.dynamic_positions.extend(start..start + public.len());
        rec.absorb_witness_words(h, 0, &public);
        rec.absorb_const_word(0);
        Ok(Self {
            layout,
            words,
            spec,
            public,
            rec,
            dst: vec![],
        })
    }

    fn hash(&mut self, bits: usize, proof: &GkrProof) -> Result<Schedule, String> {
        let seg = self.id("kg");
        let kg = Schedule::forest(seg, bits, HASH)?;
        kg.record(
            &mut self.rec,
            &mut self.dst,
            proof,
            &mut self.words[self.layout.word_range(seg)],
        )?;
        self.spec.binext_regions.extend(kg.regions());
        self.spec.link_ranges.extend(kg.links());
        Ok(kg)
    }

    fn lookup(
        &mut self,
        i: usize,
        child: &Layout,
        proof: &SelfShoutProof,
    ) -> Result<TupleLookup, String> {
        let seg = self.id(&format!("lookup{i}"));
        let ss = TupleLookup {
            seg,
            arena: child.id("tuples").ok_or(BAD)?,
            queries: child.id("reads").ok_or(BAD)?,
        };
        // All coprocessors share a single Slab run counter in SFF1.
        ss.record(
            &mut self.rec,
            &mut self.dst,
            proof,
            &mut self.words[self.layout.word_range(seg)],
        )?;
        self.spec.binext_regions.extend(ss.regions());
        Ok(ss)
    }

    /// Copy the producer's coordinates into the consumer's lanes and
    /// constrain each inserted selector as a registered constant.
    #[allow(clippy::too_many_arguments)]
    fn lift(
        &mut self,
        src: SegId,
        dst: SegId,
        slot: usize,
        child: &Layout,
        table: SegId,
        (offsets, value): (Vec<usize>, usize),
        io: Option<BinExt>,
    ) -> Result<Claim, String> {
        let low = child.segment(table).vars - usize::from(io.is_some());
        if offsets.len() < low {
            return Err(BAD.into());
        }
        let row = &self.words[self.layout.word_range(src)];
        let mut local: Vec<_> = offsets[..low].iter().map(|&i| read(row, i)).collect();
        local.extend(io);
        let mut z = child.lift(table, &local);
        z.extend(offsets[low..].iter().map(|&i| read(row, i)));
        let v = read(row, value);
        let mut fixed = Region::new(dst, 0, self.layout.segment(dst).vars - 9);
        fixed.tail_lane_end = 0;
        for (i, &x) in z.iter().enumerate() {
            if (low..WIDTH).contains(&i) {
                fixed.push_lin(0, 1, L::same((slot + i) as u32).with_const(x));
            } else {
                let offset = if i < low { i } else { i - WIDTH + low };
                link(
                    &mut self.spec,
                    src,
                    8 * offsets[offset],
                    dst,
                    8 * (slot + i),
                    5,
                );
            }
        }
        link(&mut self.spec, src, 8 * value, dst, 8 * (slot + z.len()), 5);
        self.spec.binext_regions.push(fixed);
        Ok((z, v))
    }
}

pub(super) struct Endpoints {
    pub queries: Vec<Vec<BinExt>>,
    pub state: [u64; 25],
    pub claim: Claim,
}

pub(super) struct Input {
    pub queries: Vec<Vec<BinExt>>,
    pub layout: Layout,
    pub spec: UnifiedStepSpec,
    pub words: Vec<u64>,
    pub public: Vec<u64>,
    pub tape: tape::Ports,
    pub ports: forest_input::Ports,
    k: usize,
}

impl Input {
    pub(super) fn check(&self) -> Result<(), String> {
        self.spec.validate(&self.layout).map_err(reason)?;
        self.spec.check_witness(
            &Bits {
                layout: &self.layout,
                words: &self.words,
            },
            &self.public,
        )
    }
    pub(super) fn report(&self) -> String {
        let rows: usize = self
            .spec
            .binext_regions
            .iter()
            .flat_map(|r| &r.rows)
            .map(|r| r.active_count)
            .sum();
        format!(
            "views={} joint_rounds={} joint_vars={} active_rows={rows} tape_calls={} recursive_table_vars={} public_words={} opening_claims=1 native=public_queries,pcs",
            self.k,
            self.ports.point.len(),
            self.layout.segment(self.ports.seg).vars,
            self.tape.calls,
            self.layout.bit_vars(),
            self.public.len()
        )
    }
}

/// Compile the actual receipt. No call to a native GKR, lookup, unified
/// prefix or sumcheck verifier occurs here. The returned witness carries
/// two obligations for the enclosing circuit: prove the tape permutations
/// with KeccakCo, and bind the final state, root and opening claim to PCS.
pub(super) fn compile(
    forest: &Forest<'_>,
    outer: &Layout,
    header: &[u8],
    root: &[u8; 48],
    p: &Reduction,
    supplied: Option<&Endpoints>,
) -> Result<Input, String> {
    let k = forest.views.len();
    if p.proofs.len() != k || p.reads.len() != k {
        return Err(BAD.into());
    }
    forest_input::shape(&p.proofs, outer.bit_vars())?;
    let mut input = Prefix::new(outer, header, root, forest.views)?;
    let kg = input.hash(forest.bits, &p.hash)?;
    let joint = input.id("joint");
    let key = forest.views[0].0;
    let mut claims = vec![];
    for (i, pair) in kg.boundary_slots().into_iter().enumerate() {
        let slot = forest_input::boundary(k)? + i * (outer.bit_vars() + 1);
        claims.push(input.lift(
            input.id("kg"),
            joint,
            slot,
            &key.layout,
            key.keccak[0].seg,
            pair,
            Some(BinExt::from_bit(i == 0)),
        )?);
    }
    let mut priors = Vec::with_capacity(k);
    for (i, (key, _)) in forest.views.iter().enumerate() {
        let ss = input.lookup(i, &key.layout, &p.reads[i])?;
        let mut local = vec![];
        for (j, (pair, table)) in ss
            .boundary_slots()
            .into_iter()
            .zip([ss.arena, ss.queries])
            .enumerate()
        {
            local.push(input.lift(
                ss.seg,
                input.id(&format!("main{i}")),
                32 * j,
                &key.layout,
                table,
                pair,
                None,
            )?);
        }
        priors.push(local);
    }
    let mut slices = Vec::with_capacity(k);
    for (i, prior) in priors.iter().enumerate() {
        let seg = input.id(&format!("main{i}"));
        let (key, pins) = forest.views[i];
        let slots = super::super::standard_unified::record_forest(
            &input.layout,
            seg,
            &key.spec,
            pins,
            prior,
            &p.proofs[i],
            &mut input.rec,
            &mut input.dst,
            &mut input.words,
            &mut input.spec,
        )?;
        input.public.extend_from_slice(pins);
        slices.push(forest_local::Local { seg, slots });
    }
    let Prefix {
        layout,
        mut spec,
        mut words,
        mut public,
        mut rec,
        mut dst,
    } = input;
    let mut ports = forest_input::record(
        &layout, joint, &claims, &p.proofs, &mut rec, &mut dst, &mut words,
    )?;
    // In registration mode the zero assignment only determines wiring.
    // Public responses always use the receiver's actual coordinates.
    if let Some(out) = supplied {
        if out.claim.0.len() != outer.bit_vars() || out.queries.len() != k {
            return Err(BAD.into());
        }
        ports.point.clone_from(&out.claim.0);
        ports.value = out.claim.1;
    }
    let joint_base = layout.word_range(joint).start;
    for (j, &x) in ports.point.iter().enumerate() {
        let pos = joint_base + ports.point_word + 64 * j;
        spec.dynamic_positions.extend(pos..pos + 5);
        public.extend(x.0.map(|limb| limb.0));
    }
    let pos = joint_base + ports.value_word;
    spec.dynamic_positions.extend(pos..pos + 5);
    public.extend(ports.value.0.map(|limb| limb.0));
    let mut queries = Vec::with_capacity(k);
    let mut targets = Vec::with_capacity(k);
    let mut weights = Vec::with_capacity(k);
    for (i, slice) in slices.into_iter().enumerate() {
        let [target, weight] = slice.finish(
            &layout,
            &mut words,
            &mut spec,
            &mut public,
            forest.views[i],
            forest.digests[i],
            &ports,
            i,
            supplied.map(|r| r.queries[i].as_slice()),
            &mut queries,
        )?;
        targets.push(target);
        weights.push(weight);
    }
    forest_input::compile_into(&layout, &ports, &targets, &weights, &mut words, &mut spec)?;
    let tape = tape::compile_into(
        &layout,
        layout.id("tape").ok_or(BAD)?,
        rec,
        &dst,
        &mut words,
        &mut spec,
    )?;
    let state_base = layout.word_range(tape.seg).start + tape.state_word;
    spec.dynamic_positions.extend(state_base..state_base + 25);
    public.extend(supplied.map_or(tape.state, |r| r.state));
    Ok(Input {
        queries,
        layout,
        spec,
        public,
        words,
        tape,
        ports,
        k,
    })
}

#[test]
fn forest_keccak_long_chains_match_native_and_preserve_selector() {
    // k=5..8 first exercises the spill into the unused KB boundary
    // lanes. Neither of the unary profiles reaches these slots.
    let bits = 3;
    let layout = Layout::new(&[("kg", SEGMENT_VARS)]).unwrap();
    let seg = layout.id("kg").unwrap();
    let kg = Schedule::forest(seg, bits, HASH).unwrap();
    let n = INSTANCES << bits;
    let states: Vec<_> = (0..n).map(|i| [i as u64; 25]).collect();
    let (_, proof) = dsig_keccak_gkr::prove(
        Variant::TurboShake12,
        HASH,
        &states,
        &mut BinTranscript::new(LABEL),
    );
    let mut native = BinTranscript::new(LABEL);
    let claims =
        dsig_keccak_gkr::verify(Variant::TurboShake12, n, HASH, &proof, &mut native).unwrap();
    let mut spec = super::super::wrap::opening::empty();
    spec.binext_regions.extend(kg.regions());
    spec.link_ranges.extend(kg.links());
    spec.validate(&layout).unwrap();
    let mut rec = TranscriptRecorder::new(LABEL);
    let mut words = vec![0; layout.words()];
    kg.record(&mut rec, &mut vec![], &proof, &mut words)
        .unwrap();
    assert_eq!(rec.challenge_ext().0, native.challenge_ext());
    for ((point, value), claim) in kg.boundary_slots().into_iter().zip(&claims) {
        assert_eq!(point.len(), 24 + bits);
        assert!(
            point
                .iter()
                .map(|&slot| read(&words, slot))
                .eq(claim.point.iter().copied())
        );
        assert_eq!(read(&words, value), claim.value);
    }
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
    let [(top, _), _] = kg.boundary_slots();
    words[8 * top[23 + bits]] ^= 1;
    assert!(check(&words).is_err());

    let limit = Schedule::forest(seg, 13, HASH).unwrap();
    let mut widest = super::super::wrap::opening::empty();
    widest.binext_regions.extend(limit.regions());
    widest.link_ranges.extend(limit.links());
    widest.validate(&layout).unwrap();
    assert!(Schedule::forest(seg, 14, HASH).is_err());
}
