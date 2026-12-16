//! SDW1 PCS transcript. Continue the existing recorder for a full join.
//! A standalone SDO1 verifier instead starts immediately after align().
//! A fixed 25-word state is the boundary with the prefix verifier. It
//! includes rate word 16, so the zero-origin SSP1 tape cannot be used
//! unchanged. Here we bind every padded absorb word by exact XOR links.

use crate::structured::{LinkRangeRule, LinkTripleRule, StructWordLin as Lin, StructWordRegion};
use crate::transcript_tape::{
    SqueezeCheckSpec, SqueezeDstSpan, TranscriptRecorder, WitnessElemKind,
};
use crate::unified::UnifiedStepSpec;
use dsig_binfield::BinExt;
use dsig_field::keccak::{DOMAIN_DUPLEX, State, keccak_p12};
use dsig_slab::{Layout, SegId, SlabOpening};

pub const INSTANCES: usize = 2048;
const OUT: usize = INSTANCES * 32;
const PREFIX: usize = 34048;
const ROOT: usize = PREFIX + 32;
const INNER: usize = ROOT + 8;
const NONCE: usize = INNER + 8;
const POW: usize = NONCE + 1;
const QUERY: usize = POW + 1;
const ETA: usize = 34304;
const START: usize = ETA + 8;
const LANES: usize = START + 8;
const ROUNDS: usize = 34944;
const ALPHA: usize = ROUNDS + 32;
const BETA: usize = ROUNDS + 23 * 64;
const FINAL: usize = 0;

#[derive(Clone, Copy)]
pub struct Segs {
    /// 23 variables. Run KeccakCo over all 2048 pairs in this segment.
    pub keccak: SegId,
    /// 22 variables, padded blocks with 32 words per lane.
    pub tape: SegId,
    /// 22 variables, absorb and squeeze ports.
    pub data: SegId,
}

pub struct Ports {
    pub tape: SegId,
    pub seg: SegId,
    pub final_word: usize,
    pub lane_evals_word: usize,
    pub eta_word: usize,
    pub start_word: usize,
    /// Stride 64. Each round has c0 and c2 at offsets 0 and 8.
    /// Fold rounds also use offsets 16 and 24 for e0 and e1.
    pub round_word: usize,
    pub alpha_word: usize,
    pub beta_word: usize,
    pub query_word: usize,
    pub state_word: usize,
    pub root_word: usize,
    pub inner_root_word: usize,
    pub folds: Vec<(BinExt, BinExt)>,
    pub raw_queries: Vec<u64>,
    pub pins: Vec<u64>,
    pub calls: usize,
}

struct Tape<'a> {
    rec: TranscriptRecorder,
    seg: SegId,
    data: &'a mut [u64],
    dst: Vec<SqueezeDstSpan>,
}

impl Tape<'_> {
    fn write(&mut self, at: usize, v: BinExt) {
        self.data[at..at + 5].copy_from_slice(&v.0.map(|x| x.0));
    }
    fn exts(&mut self, at: usize, values: &[BinExt]) {
        for (i, &v) in values.iter().enumerate() {
            self.write(at + 8 * i, v);
        }
        self.rec.absorb_witness_exts(self.seg, at, values);
    }
    fn dst(&mut self, base_word: usize, elem_words: usize) {
        self.dst.push(SqueezeDstSpan {
            sqz_word_offset: self.rec.squeezed_words(),
            sqz_word_stride: 0,
            seg: self.seg,
            base_word,
            stride_words: 0,
            count: 1,
            elem_words,
        });
    }
    fn ext(&mut self, at: usize) -> BinExt {
        self.dst(at, 5);
        let x = self.rec.challenge_ext().0;
        self.write(at, x);
        x
    }
    fn word(&mut self, at: usize) -> u64 {
        self.dst(at, 1);
        let x = self.rec.draw_word().0;
        self.data[at] = x;
        x
    }
}

fn root(bytes: &[u8; 48]) -> [u64; 6] {
    core::array::from_fn(|i| u64::from_le_bytes(bytes[i * 8..i * 8 + 8].try_into().unwrap()))
}

/// Append these constraints to a combined verifier. Append the returned
/// public pins to its dynamic values in the same order. Bind both roots
/// to the Merkle verifier. The first root was absorbed before this suffix.
/// All offsets are segment-relative words. Alpha advances by 64, beta
/// and final coefficients by 8, raw query draws by one.
pub fn compile_into(
    layout: &Layout,
    segs: Segs,
    state: State,
    op: &SlabOpening,
    words: &mut [u64],
    spec: &mut UnifiedStepSpec,
) -> Result<Ports, String> {
    compile_tape(layout, segs, Origin::Standalone(state), op, words, spec).map(|(ports, _)| ports)
}

/// The standalone SDO1 boundary starts from externally supplied state.
/// A folded join continues recording on the exact same transcript.
pub(in crate::transition::join) enum Origin {
    Standalone(State),
    Joined(TranscriptRecorder, Vec<SqueezeDstSpan>),
}

pub(in crate::transition::join) fn compile_tape(
    layout: &Layout,
    segs: Segs,
    origin: Origin,
    op: &SlabOpening,
    words: &mut [u64],
    spec: &mut UnifiedStepSpec,
) -> Result<(Ports, usize), String> {
    let joined = matches!(origin, Origin::Joined(..));
    let (mut recorder, dst) = match origin {
        Origin::Standalone(state) => (TranscriptRecorder::from_aligned_state(state), Vec::new()),
        Origin::Joined(rec, dst) => (rec, dst),
    };
    let (state, prior) = recorder.checkpoint();
    if joined && !(1..=INSTANCES).contains(&prior) {
        return Err("invalid verifier prefix length".into());
    }
    let p = &op.pcs;
    let params = super::params().map_err(|e| format!("{e:?}"))?;
    if op.batch.is_some()
        || p.lane_evals.len() != 1
        || p.sumcheck.len() != 23
        || p.fold_terms.len() != 11
        || p.inner_roots.len() != 1
        || p.final_coeffs.len() != 4097
        || params.queries != 116
    {
        return Err("SDW1 transcript shape".into());
    }
    let Segs { keccak, tape, data } = segs;
    if words.len() != layout.words()
        || spec.squeeze.is_some()
        || data == tape
        || [
            (keccak, if joined { 25 } else { 23 }),
            (tape, 22),
            (data, 22),
        ]
        .iter()
        .any(|(seg, vars)| layout.segments().get(seg.0).is_none_or(|s| s.vars != *vars))
    {
        return Err("SDW1 transcript layout".into());
    }
    let dw = layout.word_range(data);
    let mut t = Tape {
        rec: recorder,
        seg: data,
        data: &mut words[dw.clone()],
        dst,
    };
    let outer = root(&op.commitment.root);
    let inner = root(&p.inner_roots[0]);
    t.data[PREFIX..PREFIX + 25].copy_from_slice(&state);
    t.data[ROOT..ROOT + 6].copy_from_slice(&outer);
    t.data[INNER..INNER + 6].copy_from_slice(&inner);
    let mut pins = vec![];
    for (at, values) in [
        (PREFIX, state.as_slice()),
        (ROOT, outer.as_slice()),
        (INNER, inner.as_slice()),
    ] {
        spec.dynamic_positions
            .extend(dw.start + at..dw.start + at + values.len());
        pins.extend_from_slice(values);
    }
    t.exts(LANES, &p.lane_evals[0]);
    t.ext(ETA);
    t.ext(START);
    let mut folds = vec![];
    for (i, msg) in p.sumcheck.iter().enumerate() {
        if i == 11 {
            t.exts(FINAL, &p.final_coeffs);
        }
        let at = ROUNDS + 64 * i;
        t.exts(at, msg);
        if i < 11 {
            t.exts(at + 16, &p.fold_terms[i]);
            folds.push((t.ext(at + 32), t.ext(BETA + 8 * i)));
            if i == 6 {
                t.rec.absorb_witness_words(data, INNER, &inner);
            }
        } else {
            t.ext(at + 32);
        }
    }
    t.data[NONCE] = p.pow_nonce;
    t.rec.absorb_witness_words(data, NONCE, &[p.pow_nonce]);
    t.word(POW);
    let raw_queries = (0..params.queries).map(|i| t.word(QUERY + i)).collect();
    let rec = t.rec.finish();
    let calls = rec.call_inputs.len() - prior;
    if calls > INSTANCES {
        return Err("SDW1 transcript call overflow".into());
    }
    let mut ctrl = StructWordRegion::new(data, 11, 5);
    ctrl.push_and(
        POW / 32,
        1,
        Lin::same((POW % 32) as u32),
        Lin::from_const((1u64 << params.pow_bits) - 1),
        Lin::zero(),
    );
    spec.word_regions.push(ctrl);

    let auth_start = if joined {
        crate::gadgets::wrap_fiber::auth::check_space(prior + calls, params.queries)
            .map_err(|_| "insufficient Keccak rows for opening authentication")?;
        // A single argument now covers every absorb, squeeze and
        // capacity handoff, including the prefix-to-PCS permutation.
        let ports = crate::transition::join::prefix::tape::compile_recorded(
            layout, keccak, rec, &t.dst, words, spec,
        )?;
        let out = layout.word_range(keccak).len() / 2;
        spec.link_ranges.push(LinkRangeRule {
            src_seg: keccak,
            src_word_base: out + 32 * (prior - 1),
            src_stride_log: 0,
            dst_seg: data,
            dst_word_base: PREFIX,
            dst_stride_log: 0,
            count: 1,
            word_pairs: (0..25).map(|i| (i, i)).collect(),
        });
        ports.calls
    } else {
        compile_standalone(layout, segs, rec, &t.dst, words, spec)?;
        0
    };
    Ok((
        Ports {
            tape,
            seg: data,
            final_word: FINAL,
            lane_evals_word: LANES,
            eta_word: ETA,
            start_word: START,
            round_word: ROUNDS,
            alpha_word: ALPHA,
            beta_word: BETA,
            query_word: QUERY,
            state_word: PREFIX,
            root_word: ROOT,
            inner_root_word: INNER,
            folds,
            raw_queries,
            pins,
            calls,
        },
        auth_start,
    ))
}

fn compile_standalone(
    layout: &Layout,
    segs: Segs,
    rec: crate::transcript_tape::RecordedTranscript,
    dst: &[SqueezeDstSpan],
    words: &mut [u64],
    spec: &mut UnifiedStepSpec,
) -> Result<(), String> {
    let Segs { keccak, tape, data } = segs;
    let dw = layout.word_range(data);
    let calls = rec.call_inputs.len();
    spec.squeeze = Some(SqueezeCheckSpec {
        keccak_seg: keccak,
        call_runs: SqueezeCheckSpec::coalesce_call_used(&rec.call_used_words),
        dst_spans: SqueezeCheckSpec::coalesce_dst_spans(dst),
    });
    // Each 16-word message sits at the start of a padded 32-word lane.
    // Keeping the five limbs of each extension together at its source
    // also allows the ring, FFT and fiber verifiers to reuse these ports.
    let tw = layout.word_range(tape);
    let mut pairs = Vec::new();
    for span in rec.witness_spans {
        for j in 0..span.words_per_lane() {
            let src = span.base_word
                + match span.elem_kind {
                    WitnessElemKind::BinExtSlots { .. } => 8 * (j / 5) + j % 5,
                    WitnessElemKind::RawWords { .. } => j,
                };
            let off = span.stream_word_offset + j;
            let dst = 32 * (off / 16) + off % 16;
            words[tw.start + dst] = words[dw.start + src];
            pairs.push((src, dst));
        }
    }
    for chunk in pairs.chunks(128) {
        spec.link_ranges.push(LinkRangeRule {
            src_seg: data,
            src_word_base: 0,
            src_stride_log: 0,
            dst_seg: tape,
            dst_word_base: 0,
            dst_stride_log: 0,
            count: 1,
            word_pairs: chunk.to_vec(),
        });
    }
    let mut padding = StructWordRegion::new(tape, 11, 5);
    let mut start = 0;
    while start < calls {
        let k = rec.call_k_words[start];
        let mut end = start + 1;
        while end < calls && rec.call_k_words[end] == k {
            end += 1;
        }
        for w in k..=16 {
            let c = if w == k { DOMAIN_DUPLEX as u64 } else { 0 }
                ^ if w == 16 { 1u64 << 63 } else { 0 };
            padding.push_xor(start, end - start, Lin::same(w as u32).with_const(c));
            for i in start..end {
                words[tw.start + i * 32 + w] = c;
            }
        }
        start = end;
    }
    spec.word_regions.push(padding);
    // Every call links the full capacity and XORs its padded message
    // into the preceding rate. Call zero takes its predecessor from the
    // supplied aligned state, the rest from KeccakCo outputs.
    for (prev, base, first, n) in [(data, PREFIX, 0, 1), (keccak, OUT, 1, calls - 1)] {
        spec.link_triples.push(LinkTripleRule {
            a_seg: prev,
            a_word_base: base,
            a_stride_log: 5,
            b_seg: tape,
            b_word_base: first * 32,
            b_stride_log: 5,
            c_seg: keccak,
            c_word_base: first * 32,
            c_stride_log: 5,
            count: n,
            word_triples: (0..17).map(|w| (w, w, w)).collect(),
        });
        spec.link_ranges.push(LinkRangeRule {
            src_seg: prev,
            src_word_base: base,
            src_stride_log: 5,
            dst_seg: keccak,
            dst_word_base: first * 32,
            dst_stride_log: 5,
            count: n,
            word_pairs: (17..25).map(|w| (w, w)).collect(),
        });
    }
    let kw = &mut words[layout.word_range(keccak)];
    kw.fill(0);
    let mut empty = [0; 25];
    keccak_p12(&mut empty);
    for i in 0..INSTANCES {
        if i < calls {
            kw[32 * i..32 * i + 25].copy_from_slice(&rec.call_inputs[i]);
        }
        kw[OUT + 32 * i..OUT + 32 * i + 25]
            .copy_from_slice(rec.call_outputs.get(i).unwrap_or(&empty));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::unified::UnifiedStepCo;
    use dsig_binfield::{BinTarget, BinTranscript, wire::Reader};
    use dsig_field::rng::XofRng;
    use dsig_keccak_gkr::Variant;
    use dsig_slab::{Bits, KeccakCo, SlabProver, SlabVerifier};

    #[test]
    #[ignore = "set DWW_WRAP_FIBERS and DWW_WRAP_STATE to the matching SDW1 exports"]
    fn actual_pcs_transcript() {
        let files = |key| std::fs::read(std::env::var_os(key).unwrap()).unwrap();
        let state = files("DWW_WRAP_STATE");
        let mut r = Reader::new(&state);
        let prefix = core::array::from_fn(|_| r.word().unwrap());
        r.finish().unwrap();
        let wire = files("DWW_WRAP_FIBERS");
        let mut r = Reader::new(&wire);
        let expected: Vec<_> = (0..11)
            .map(|_| (r.ext().unwrap(), r.ext().unwrap()))
            .collect();
        let raw: Vec<_> = (0..116).map(|_| r.word().unwrap()).collect();
        let opening = SlabOpening::from_bytes(r.rest()).unwrap();
        exercise(prefix, opening, expected, raw);
    }

    #[test]
    fn fixed_pcs_suffix() {
        use dsig_binfield::{BinCommitment, BinPcsProof};
        let prefix = core::array::from_fn(|i| i as u64 + 1);
        let mut native = BinTranscript::from_aligned_state(prefix);
        let p = BinPcsProof {
            lane_evals: vec![[BinExt::ONE; 64]],
            sumcheck: vec![[BinExt::ONE, BinExt::ZERO]; 23],
            fold_terms: vec![[BinExt::ZERO, BinExt::ONE]; 11],
            inner_roots: vec![[7; 48]],
            final_coeffs: vec![BinExt::ONE; 4097],
            openings: vec![],
            // First valid nonce for this fixed message stream.
            pow_nonce: 398277,
            canopies: vec![],
        };
        native.absorb_ext(b"binpcs/lanes", &p.lane_evals[0]);
        native.challenge_ext();
        native.challenge_ext();
        let mut folds = vec![];
        for (i, msg) in p.sumcheck.iter().enumerate() {
            if i == 11 {
                native.absorb_ext(b"binpcs/final", &p.final_coeffs);
            }
            native.absorb_ext(b"binpcs/sumcheck", msg);
            if i < 11 {
                native.absorb_ext(b"binpcs/fold_terms", &p.fold_terms[i]);
                folds.push((native.challenge_ext(), native.challenge_ext()));
                if i == 6 {
                    native.absorb_digest(b"binpcs/inner_root", &p.inner_roots[0]);
                }
            } else {
                native.challenge_ext();
            }
        }
        native.absorb_word(b"binpcs/pow", p.pow_nonce);
        assert_eq!(native.draw_word() & ((1 << 20) - 1), 0);
        let raw = (0..116).map(|_| native.draw_word()).collect();
        exercise(
            prefix,
            SlabOpening {
                commitment: BinCommitment { root: [8; 48] },
                batch: None,
                pcs: p,
            },
            folds,
            raw,
        );
    }

    fn exercise(
        prefix: State,
        opening: SlabOpening,
        expected: Vec<(BinExt, BinExt)>,
        raw: Vec<u64>,
    ) {
        let layout = Layout::new(&[("k", 23), ("t", 22), ("d", 22)]).unwrap();
        let segs = Segs {
            keccak: layout.id("k").unwrap(),
            tape: layout.id("t").unwrap(),
            data: layout.id("d").unwrap(),
        };
        let mut words = vec![0; layout.words()];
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
        let empty = spec.clone();
        let ports = compile_into(&layout, segs, prefix, &opening, &mut words, &mut spec).unwrap();
        assert_eq!(expected, ports.folds);
        assert_eq!(raw, ports.raw_queries);
        spec.validate(&layout).unwrap();
        let check = |words: &[u64]| {
            spec.check_witness(
                &Bits {
                    words,
                    layout: &layout,
                },
                &ports.pins,
            )
        };
        check(&words).unwrap();
        eprintln!(
            "SDW1 PCS: {} calls, {} row templates, {} ranges",
            ports.calls,
            spec.word_regions
                .iter()
                .map(|r| r.rows.len())
                .sum::<usize>(),
            spec.link_ranges.len()
        );
        for (seg, i) in [
            (segs.data, PREFIX + 16),
            (segs.data, ROOT),
            (segs.data, INNER),
            (segs.data, FINAL + 4096 * 8),
            (segs.data, NONCE),
            (segs.data, POW),
            (segs.data, ALPHA + 64 * 10),
            (segs.data, BETA),
            (segs.data, QUERY + 115),
            (segs.tape, 16),
            (segs.keccak, 32 + 24),
        ] {
            let j = layout.word_range(seg).start + i;
            words[j] ^= 1;
            assert!(check(&words).is_err(), "open transcript port {seg:?}+{i}");
            words[j] ^= 1;
        }
        let decide = |words: Vec<u64>| {
            let label = b"sdw1-pcs-suffix";
            let target = BinTarget::Classical128;
            let co = KeccakCo {
                seg: segs.keccak,
                instances: INSTANCES,
                variant: Variant::TurboShake12,
            };
            let mut tp = BinTranscript::new(label);
            let mut sp = SlabProver::commit(layout.clone(), words, target, label, &mut tp).unwrap();
            let mut rng = XofRng::from_seed([12; 32]);
            let k = sp.run(&co, &mut rng, &mut tp).unwrap();
            let digest = spec.spec_digest();
            let prev = sp.take_claims();
            let u = UnifiedStepCo {
                spec: &spec,
                vk_digest: digest,
                dynamic_values: &ports.pins,
                prior_claims: &prev,
            };
            let p = sp.run(&u, &mut rng, &mut tp).unwrap();
            let open = sp.open(&mut tp).unwrap();
            let mut tv = BinTranscript::new(label);
            let mut sv =
                SlabVerifier::new(layout.clone(), &open.commitment, target, label, &mut tv)
                    .unwrap();
            sv.run(&co, &k, &mut tv).unwrap();
            let prev = sv.take_claims();
            let v = UnifiedStepCo {
                prior_claims: &prev,
                ..u
            };
            sv.run(&v, &p, &mut tv).is_ok() && sv.finish(&open, &mut tv).is_ok()
        };
        assert!(decide(words.clone()));
        // Rebuild the entire suffix with a failed grind. All challenge
        // slots agree with the new Keccak outputs. Only the 20 low bits
        // rule it out. No native verdict or nonce-dependent wiring.
        let mut changed = opening.clone();
        let mut bad_words = vec![0; layout.words()];
        // A different nonce can also be valid, so select a failed one.
        let found = (1..=16).any(|delta| {
            changed.pcs.pow_nonce = opening.pcs.pow_nonce ^ delta;
            let mut bad_spec = empty.clone();
            let bad = compile_into(
                &layout,
                segs,
                prefix,
                &changed,
                &mut bad_words,
                &mut bad_spec,
            )
            .unwrap();
            assert_eq!(spec.spec_digest(), bad_spec.spec_digest());
            assert_eq!(ports.pins, bad.pins);
            bad_words[layout.word_range(segs.data).start + POW] & ((1 << 20) - 1) != 0
        });
        assert!(found);
        assert!(check(&bad_words).is_err());
        assert!(!decide(bad_words));
        // Forge the last query in both its destination and its source.
        // It is the last of 117 draws (one grinding word and 116 draws)
        // and has no outgoing chain link. KeccakCo must catch it.
        words[layout.word_range(segs.data).start + QUERY + 115] ^= 1;
        words[layout.word_range(segs.keccak).start + OUT + 32 * (ports.calls - 1) + 116 % 17] ^= 1;
        check(&words).unwrap();
        assert!(!decide(words));
    }
}
