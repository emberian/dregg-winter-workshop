//! The in-circuit verifier of a child's pointer link (`PointerLinkCo`,
//! indexed and bound): the cycle's codeword lookup
//! (`transition::wrap::successor::codeword`) and the recursive step's
//! canopy lookup (`circuit_layout::verifier_coprocessors`), verified by the
//! rows Lean lowers from its transparent verifier.
//!
//! `PanZk.Zkvm.TransparentLinks.verify` is the link's verifier as a
//! `TransparentVm` program; `PanZk.Zkvm.TransparentSheetpan` lowers it to
//! one region of rows over the cells of the replay segment (cell `c` is
//! slot `c % 64` of lane `c / 64`) and to the order in which the step's
//! transcript replays the child's: absorb these cells, draw into that cell.
//! `lake exe transparent-sheetpan-emit` writes both for each shape, by name
//! (`descriptors/<name>.{spg,sps}`). `TransparentSheetpan.region_sound`:
//! rows that hold, with input cells that hold the child's absorbed and
//! drawn values, make the program accept the child's transcript.
//!
//! [`LinkReplay::record`] replays the schedule, writing each absorbed value
//! (the child proof's values in the order the verifier receives them,
//! [`PointerLinkProof::sent_in_order`]) and each drawn challenge into its
//! cell. [`LinkReplay::install`] registers the rows; the rows that define a
//! cell write it, the program's claims included. The claims are the link's
//! table claims in its order (the target part, then the host segment, then
//! the pointer segment), each a lifted point and a value; their segment
//! coordinates are cells of the replay segment ([`LinkReplay::claims`]).
//! The emitted program lifts with every selector zero, so the coordinates
//! past a segment's own are not the child's: the caller lifts by the child
//! layout.
use crate::lean_piece::Template;
use crate::structured::RowBinExtRegion as Region;
use crate::transcript_tape::{SqueezeDstSpan, TranscriptRecorder};
use crate::unified::UnifiedStepSpec;
use dsig_binfield::BinExt as E;
use dsig_slab::{Layout, PointerLinkCo, PointerLinkProof, SegId};
use std::sync::OnceLock;

type R<T> = Result<T, String>;

/// `TransparentSheetpanEmit.shapes`, by name.
const SHAPES: [(&str, &[u8], &[u8]); 3] = [
    (
        "tuple_link_13_7",
        include_bytes!("../descriptors/tuple_link_13_7.spg"),
        include_bytes!("../descriptors/tuple_link_13_7.sps"),
    ),
    (
        "tuple_link_14_8",
        include_bytes!("../descriptors/tuple_link_14_8.spg"),
        include_bytes!("../descriptors/tuple_link_14_8.sps"),
    ),
    (
        "canopy_link",
        include_bytes!("../descriptors/canopy_link.spg"),
        include_bytes!("../descriptors/canopy_link.sps"),
    ),
];

/// `SPS1`.
const MAGIC: u64 = 0x3153_5053;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Ev {
    Absorb { cell: usize, n: usize },
    Word(u64),
    Draw(usize),
}

/// One emitted shape: the program's rows and its schedule.
struct Shape {
    template: Template,
    /// `PointerLinkCo::transparent_shape`, selectors zero.
    shape: Vec<u64>,
    lane_vars: usize,
    events: Vec<Ev>,
    exports: Vec<usize>,
}

impl Shape {
    fn decode(spg: &[u8], sps: &[u8]) -> R<Self> {
        if sps.len() % 8 != 0 {
            return Err("link schedule length".into());
        }
        let ws: Vec<u64> = sps.chunks_exact(8).map(|c| u64::from_le_bytes(c.try_into().unwrap())).collect();
        let mut it = ws.into_iter();
        let mut next = || it.next().ok_or_else(|| "short link schedule".to_string());
        if next()? != MAGIC {
            return Err("not an SPS1 schedule".into());
        }
        let n = next()? as usize;
        let shape = (0..n).map(|_| next()).collect::<R<Vec<_>>>()?;
        let _cells = next()?;
        let lane_vars = next()? as usize;
        let n = next()? as usize;
        let mut events = Vec::with_capacity(n);
        for _ in 0..n {
            let (tag, a, b) = (next()?, next()?, next()?);
            events.push(match tag {
                0 => Ev::Absorb { cell: a as usize, n: b as usize },
                1 => Ev::Word(a),
                2 => Ev::Draw(a as usize),
                _ => return Err("link schedule step".into()),
            });
        }
        let n = next()? as usize;
        let exports = (0..n).map(|_| next().map(|c| c as usize)).collect::<R<Vec<_>>>()?;
        if next().is_ok() {
            return Err("link schedule has trailing words".into());
        }
        Ok(Self { template: Template::decode(spg)?, shape, lane_vars, events, exports })
    }

    fn segment_vars(&self) -> usize {
        9 + 6 + self.lane_vars
    }
}

fn shapes() -> &'static [R<Shape>] {
    static SHAPES_LOADED: OnceLock<Vec<R<Shape>>> = OnceLock::new();
    SHAPES_LOADED.get_or_init(|| SHAPES.iter().map(|(_, spg, sps)| Shape::decode(spg, sps)).collect())
}

/// A link's shape with its segment selectors zero, as the emitter writes it.
fn normalized(co: &PointerLinkCo, layout: &Layout) -> Option<Vec<u64>> {
    let mut s = co.transparent_shape(layout)?;
    // bit_vars shared indexed parts columns, then per part: seg_vars seg_sel entry slot cols..
    let (parts, cols) = (s[3] as usize, s[4] as usize);
    let mut at = 5;
    for _ in 0..parts {
        s[at + 1] = 0;
        at += 4 + cols;
    }
    let chunks = s[at] as usize;
    at += 1 + chunks;
    let hosts = s[at] as usize;
    at += 1;
    let coords = cols + usize::from(s[2] == 1);
    for _ in 0..hosts {
        s[at + 1] = 0;
        s[at + 5] = 0;
        let ports = s[at + 6] as usize;
        at += 7 + ports * (1 + coords);
    }
    (at == s.len()).then_some(s)
}

/// The replay of one child's codeword lookup in segment `seg`.
#[derive(Clone, Copy, Debug)]
pub struct LinkReplay {
    pub seg: SegId,
    shape: usize,
    /// The child's target, host and pointer segments, in claim order.
    segs: [SegId; 3],
    bit_vars: usize,
}

impl LinkReplay {
    /// The replay of `co`, the lookup of a child of layout `child`, in
    /// segment `seg`; an error unless Lean emitted its shape.
    pub fn new(seg: SegId, co: &PointerLinkCo, child: &Layout) -> R<Self> {
        // The table's width, like the selectors, enters the program only in the constant
        // coordinates that lift its claims: one emitted program serves every width.
        let want = normalized(co, child).ok_or("pointer link shape")?;
        let shape = shapes()
            .iter()
            .position(|s| s.as_ref().is_ok_and(|s| s.shape[1..] == want[1..]))
            .ok_or("no emitted replay for this pointer link shape")?;
        let bit_vars = shapes()[shape].as_ref().map_err(Clone::clone)?.shape[0] as usize;
        let ([part], [host]) = (co.target().parts.as_slice(), co.hosts()) else {
            return Err("a replayed link has one part and one host".into());
        };
        Ok(Self { seg, shape, segs: [part.seg, host.seg, host.ptr_seg], bit_vars })
    }

    fn shape(&self) -> &'static Shape {
        shapes()[self.shape].as_ref().expect("emitted link shape")
    }

    /// Variables of the replay segment of the emitted shape `name`.
    pub fn segment_vars(name: &str) -> R<usize> {
        let k = SHAPES.iter().position(|s| s.0 == name).ok_or("no emitted link shape of this name")?;
        shapes()[k].as_ref().map(Shape::segment_vars).map_err(Clone::clone)
    }

    /// Replay the child's transcript of its lookup into the segment's
    /// words `words`: every absorbed value and drawn challenge in its cell.
    /// The caller has recorded the run counter.
    pub fn record(
        &self,
        rec: &mut TranscriptRecorder,
        dst: &mut Vec<SqueezeDstSpan>,
        proof: &PointerLinkProof,
        words: &mut [u64],
    ) -> R<()> {
        let s = self.shape();
        if words.len() != 1 << (s.segment_vars() - 6) {
            return Err("link replay segment".into());
        }
        let sent = proof.sent_in_order(false);
        let absorbed: usize = s.events.iter().map(|e| if let Ev::Absorb { n, .. } = e { *n } else { 0 }).sum();
        if sent.len() != absorbed {
            return Err("pointer link proof shape".into());
        }
        words.fill(0);
        let mut values = sent.into_iter();
        for &e in &s.events {
            match e {
                Ev::Absorb { cell, n } => {
                    let vs: Vec<E> = values.by_ref().take(n).collect();
                    for (j, &v) in vs.iter().enumerate() {
                        Region::write_slot(words, 0, cell + j, 0, v);
                    }
                    rec.absorb_witness_exts(self.seg, cell * 8, &vs);
                }
                Ev::Word(w) => rec.absorb_const_words(&[w]),
                Ev::Draw(cell) => {
                    dst.push(SqueezeDstSpan {
                        sqz_word_offset: rec.squeezed_words(),
                        sqz_word_stride: 0,
                        seg: self.seg,
                        base_word: cell * 8,
                        stride_words: 0,
                        count: 1,
                        elem_words: 5,
                    });
                    Region::write_slot(words, 0, cell, 0, rec.challenge_ext().0);
                }
            }
        }
        Ok(())
    }

    /// Register the rows over the replay segment and write the cells they
    /// define, after [`Self::record`].
    pub fn install(&self, layout: &Layout, words: &mut [u64], spec: &mut UnifiedStepSpec) -> R<()> {
        if layout.segment(self.seg).vars != self.shape().segment_vars() {
            return Err("link replay segment".into());
        }
        self.shape().template.piece(&[])?.install(layout, &[self.seg], words, spec)
    }

    /// [`Self::record`] and [`Self::install`] on a table of the replay
    /// segment alone: the segment's words, every cell written.
    pub fn replay(
        &self,
        rec: &mut TranscriptRecorder,
        dst: &mut Vec<SqueezeDstSpan>,
        proof: &PointerLinkProof,
    ) -> R<Vec<u64>> {
        let (one, seg) = self.alone()?;
        let mut words = vec![0; one.words()];
        self.record(rec, dst, proof, &mut words)?;
        self.shape().template.piece(&[])?.install(&one, &[seg], &mut words, &mut scratch())?;
        Ok(words)
    }

    /// The region of the replay's rows, over segment `self.seg` of `layout`.
    pub fn region(&self, layout: &Layout) -> R<Region> {
        let (one, seg) = self.alone()?;
        let mut spec = scratch();
        self.shape().template.piece(&[])?.install(&one, &[seg], &mut vec![0; one.words()], &mut spec)?;
        let (Some(mut region), true) = (spec.binext_regions.pop(), spec.binext_regions.is_empty()) else {
            return Err("a link replay is one region".into());
        };
        region.seg = self.seg;
        region.validate(layout).map_err(|e| format!("link replay region: {e:?}"))?;
        Ok(region)
    }

    /// A layout of the replay segment alone, and its id.
    fn alone(&self) -> R<(Layout, SegId)> {
        let one = Layout::new(&[("replay", self.shape().segment_vars())]).map_err(|e| format!("{e:?}"))?;
        let seg = one.id("replay").ok_or("replay segment")?;
        Ok((one, seg))
    }

    /// Per claim (target part, host, pointer segment): the child segment,
    /// the replay cells of its segment coordinates and the cell of its value.
    pub fn claims(&self, child: &Layout) -> [(SegId, Vec<usize>, usize); 3] {
        let ex = &self.shape().exports;
        let n = self.bit_vars + 1;
        std::array::from_fn(|k| {
            let seg = self.segs[k];
            let vars = child.segment(seg).vars;
            (seg, ex[k * n..k * n + vars].to_vec(), ex[k * n + self.bit_vars])
        })
    }
}

fn scratch() -> UnifiedStepSpec {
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

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_binfield::BinTranscript;
    use dsig_field::rng::XofRng;
    use dsig_slab::{Bits, CoProver, CoVerifier, LinkHost, LinkPort, LinkTarget, TargetPart};

    /// A child table of a cycle shape with `2^entry` tuples and `2^lanes`
    /// reads of them, and its lookup: `(13, 7)` in a chain's 27-variable
    /// table, `(14, 8)` in a tree's 28-variable one (`standard::cycle_layout`
    /// widens `tuples`, `reads` and `ptrs` by one).
    fn child(seed: u8, entry: usize, lanes: usize) -> (Layout, PointerLinkCo, Vec<u64>) {
        let tree = usize::from(entry == 14);
        let layout = Layout::new(&[
            ("aux", 26 + tree),
            ("tree", 25 + tree),
            ("tuples", entry + 9),
            ("reads", lanes + 9),
            ("ptrs", lanes + 6),
        ])
        .unwrap();
        let co = PointerLinkCo::new(
            &layout,
            LinkTarget {
                parts: vec![TargetPart {
                    seg: layout.id("tuples").unwrap(),
                    entry_vars: entry,
                    slot_vars: 9,
                    columns: vec![0, 64, 128, 192, 256],
                }],
                indexed: true,
            },
            vec![LinkHost {
                seg: layout.id("reads").unwrap(),
                lane_vars: lanes,
                stride_vars: 9,
                ptr_seg: layout.id("ptrs").unwrap(),
                ports: vec![LinkPort { en_word: 7, addr_word: Some(5), val_words: (0..5).collect() }],
            }],
        )
        .unwrap()
        .bound();
        let mut words = vec![0u64; layout.words()];
        let mut rng = BinTranscript::new(&[seed]);
        let tuples = layout.word_range(layout.id("tuples").unwrap()).start;
        for j in 0..1 << entry {
            for c in 0..5 {
                words[tuples + 8 * j + c] = rng.draw_word();
            }
        }
        let reads = layout.word_range(layout.id("reads").unwrap()).start;
        for q in 0..1 << lanes {
            let addr = (rng.draw_word() as usize) & ((1 << entry) - 1);
            let at = reads + 8 * q;
            for c in 0..5 {
                words[at + c] = words[tuples + 8 * addr + c];
            }
            words[at + 5] = addr as u64;
            words[at + 7] = 1;
        }
        co.fill_pointers(&layout, &mut words);
        (layout, co, words)
    }

    /// The replay of `co`'s proof on table `cw` of `child` absorbs and draws
    /// exactly what the native verifier does, its rows hold, its region
    /// holds on the cells [`LinkReplay::replay`] writes, and its claims are
    /// the verifier's; a changed proof value leaves a row that fails.
    fn check(name: &str, child: &Layout, co: &PointerLinkCo, cw: &[u64]) {
        const DOMAIN: &[u8] = b"link-replay";
        let table = Bits { layout: child, words: cw };
        let (proof, _) = co.prove(&table, &mut XofRng::from_seed([3; 32]), &mut BinTranscript::new(DOMAIN)).unwrap();
        let mut native = BinTranscript::new(DOMAIN);
        let claims = co.verify(child, &proof, &mut native).unwrap();
        native.align();

        let layout = Layout::new(&[("ss", LinkReplay::segment_vars(name).unwrap())]).unwrap();
        let link = LinkReplay::new(layout.id("ss").unwrap(), co, child).unwrap();
        let run = |proof: &PointerLinkProof| {
            let mut rec = TranscriptRecorder::new(DOMAIN);
            let mut words = vec![0; layout.words()];
            let mut spec = scratch();
            link.record(&mut rec, &mut vec![], proof, &mut words[layout.word_range(link.seg)]).unwrap();
            link.install(&layout, &mut words, &mut spec).unwrap();
            let ok = spec.check_witness(&Bits { layout: &layout, words: &words }, &[]);
            (rec.checkpoint().0, words, ok)
        };
        let (state, words, ok) = run(&proof);
        assert_eq!(state, *native.state());
        ok.unwrap();
        let w = &words[layout.word_range(link.seg)];
        for ((seg, low, value), claim) in link.claims(child).iter().zip(&claims) {
            let point: Vec<_> = low.iter().map(|&c| Region::read_slot(w, 0, c, 0)).collect();
            assert_eq!(child.lift(*seg, &point), claim.0);
            assert_eq!(Region::read_slot(w, 0, *value, 0), claim.1);
        }
        let mut rec = TranscriptRecorder::new(DOMAIN);
        assert_eq!(link.replay(&mut rec, &mut vec![], &proof).unwrap(), w);
        let mut spec = scratch();
        spec.binext_regions.push(link.region(&layout).unwrap());
        spec.check_witness(&Bits { layout: &layout, words: &words }, &[]).unwrap();
        let mut bad = proof.clone();
        bad.hosts[0].coords[0] += E::ONE;
        assert!(run(&bad).2.is_err());
        let mut bad = proof;
        bad.index_rounds[4][1] += E::ONE;
        assert!(run(&bad).2.is_err());
    }

    #[test]
    fn replay_matches_the_native_verifier() {
        let (child, co, cw) = child(7, 13, 7);
        check("tuple_link_13_7", &child, &co, &cw);
    }

    /// The lookup of a tree key: two openings' codewords in one arena.
    #[test]
    fn tree_replay_matches_the_native_verifier() {
        let (child, co, cw) = child(9, 14, 8);
        assert_eq!(child.bit_vars(), 28);
        check("tuple_link_14_8", &child, &co, &cw);
    }

    /// The recursive step's canopy lookup on its own layout: `2^18` arena
    /// words, each query lane's seventeen ports reading some of them.
    #[test]
    fn canopy_replay_matches_the_native_verifier() {
        use crate::circuit_layout::{CANOPY_Q_EN_WORD, CANOPY_Q_PORTS, STEP_Q, build_step_layout, verifier_coprocessors};
        let (layout, segs) = build_step_layout();
        let (_, co) = verifier_coprocessors(&layout, &segs);
        let mut words = vec![0u64; layout.words()];
        let mut rng = BinTranscript::new(b"canopy-replay");
        let arena = layout.word_range(segs.canopy).start;
        for j in 0..1 << 18 {
            words[arena + j] = rng.draw_word();
        }
        let reads = layout.word_range(segs.canopy_q).start;
        for q in 0..STEP_Q {
            for p in 0..CANOPY_Q_PORTS {
                let addr = (rng.draw_word() as usize) & ((1 << 18) - 1);
                words[reads + 64 * q + 2 * p] = words[arena + addr];
                words[reads + 64 * q + 2 * p + 1] = addr as u64;
            }
            words[reads + 64 * q + CANOPY_Q_EN_WORD] = 1;
        }
        co.fill_pointers(&layout, &mut words);
        check("canopy_link", &layout, &co, &words);
    }
}
