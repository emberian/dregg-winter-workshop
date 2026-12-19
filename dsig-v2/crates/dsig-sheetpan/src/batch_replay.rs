//! The in-circuit verifier of the recursive step's batch coprocessor
//! (`SimdWordAndCo` over the registered word system): the rows of the
//! compiled word-row receiver `WordRowsC.receive`, recorded on the system's
//! statement and lowered by Lean (`Dsig.Verifier.BatchRows`).
//!
//! `lake exe leaf-rows wordrows` writes, for one word system's receiver
//! statement ([`WordSystem::receiver_words`]), the rows of segment
//! `batchrows` (`descriptors/batch_rows_<name>.spg`) and the order in which
//! the step's transcript replays the parent's proof into them
//! (`descriptors/batch_rows_<name>.sps`, `SPS1`, the statement words as its
//! shape): the received values in event order, each in a slot, and each
//! challenge drawn into a slot. `BatchRows.batch_sound`: on a table on which
//! the rows hold, with the transcript port holding, the compiled receiver
//! accepts at the model the slots hold, and the output slot is its value.
//!
//! [`BatchReplay::record`] absorbs the coprocessor's header (its own
//! [`SimdWordAndCo::header_words`]) and replays the schedule; the exported
//! slots are the claim's segment coordinates (the inner point, then the
//! outer point's lane coordinates) and its value. The emitted rows are one
//! artifact for each registered word system ([`SYSTEMS`]); a system with
//! none has no recursive key.
use crate::link_replay::Replay;
use crate::structured::RowBinExtRegion as Region;
use crate::transcript_tape::{SqueezeDstSpan, TranscriptRecorder};
use crate::unified::UnifiedStepSpec;
use dsig_binfield::BinExt as E;
use dsig_slab::word_ops::{SimdWordAndCo, SimdWordAndProof, WordSystem};
use dsig_slab::{Layout, SegId};
use std::sync::OnceLock;

type R<T> = Result<T, String>;

/// The registered word systems' emitted rows (`scripts/emit-all` job `dsig/batch-rows`): the
/// receipt slot circuit, and the transition programs of `tests/transition.rs` and
/// `tests/permutation.rs`.
const SYSTEMS: [(&str, &[u8], &[u8]); 4] = [
    (
        "receipt",
        include_bytes!("../descriptors/batch_rows_receipt.spg"),
        include_bytes!("../descriptors/batch_rows_receipt.sps"),
    ),
    (
        "transition_mixer",
        include_bytes!("../descriptors/batch_rows_transition_mixer.spg"),
        include_bytes!("../descriptors/batch_rows_transition_mixer.sps"),
    ),
    (
        "transition_store",
        include_bytes!("../descriptors/batch_rows_transition_store.spg"),
        include_bytes!("../descriptors/batch_rows_transition_store.sps"),
    ),
    (
        "transition_permutation",
        include_bytes!("../descriptors/batch_rows_transition_permutation.spg"),
        include_bytes!("../descriptors/batch_rows_transition_permutation.sps"),
    ),
];

fn replays() -> &'static [R<Replay>] {
    static LOADED: OnceLock<Vec<R<Replay>>> = OnceLock::new();
    LOADED.get_or_init(|| SYSTEMS.iter().map(|(_, spg, sps)| Replay::decode(spg, sps)).collect())
}

/// The replay of a parent's batch proof in segment `seg`.
#[derive(Clone, Debug)]
pub struct BatchReplay {
    pub seg: SegId,
    system: usize,
    /// The coprocessor's segment and header words.
    batch: SegId,
    header: Vec<u64>,
    /// Outer rounds (`6 + rowVars + lanes` of the product rows) and inner rounds
    /// (`6 + wordVars`).
    outer: usize,
    inner: usize,
}

impl BatchReplay {
    /// The replay of `co` (on `layout`) in segment `seg`; an error unless
    /// Lean emitted rows for its word system.
    pub fn new(seg: SegId, co: &SimdWordAndCo<'_>, layout: &Layout) -> R<Self> {
        let system = Self::find(co.system, co.lane_vars)?;
        let header = co.header_words(layout).map_err(|e| format!("batch header: {e:?}"))?;
        let outer = 6 + co.system.split_linear().0.transparent_row_vars() + co.lane_vars;
        let inner = 6 + co.system.transparent_word_vars();
        Ok(Self { seg, system, batch: co.seg, header, outer, inner })
    }

    fn find(system: &WordSystem, lane_vars: usize) -> R<usize> {
        let words = system.receiver_words(lane_vars);
        replays()
            .iter()
            .position(|r| r.as_ref().is_ok_and(|r| r.shape == words))
            .ok_or_else(|| "no emitted batch rows for this word system".into())
    }

    fn replay_of(&self) -> &'static Replay {
        replays()[self.system].as_ref().expect("emitted batch rows")
    }

    /// Variables of the replay segment for `system` with `lane_vars` lane variables.
    pub fn segment_vars(system: &WordSystem, lane_vars: usize) -> R<usize> {
        let k = Self::find(system, lane_vars)?;
        replays()[k].as_ref().map(Replay::segment_vars).map_err(Clone::clone)
    }

    /// The proof's values in the order the receiver receives them: the outer
    /// rounds, the finals, the inner rounds, the segment's value.
    fn sent(&self, proof: &SimdWordAndProof) -> R<Vec<E>> {
        if proof.outer.len() != self.outer || proof.outer.iter().any(|m| m.len() != 3) || proof.inner.len() != self.inner {
            return Err("batch proof shape".into());
        }
        Ok(proof.outer.iter().flatten().chain(&proof.finals).chain(proof.inner.iter().flatten()).chain([&proof.seg_val]).copied().collect())
    }

    /// Absorb the coprocessor's header and replay the parent's proof into the
    /// segment's words `words`. The caller has recorded the run counter.
    pub fn record(
        &self,
        rec: &mut TranscriptRecorder,
        dst: &mut Vec<SqueezeDstSpan>,
        proof: &SimdWordAndProof,
        words: &mut [u64],
    ) -> R<()> {
        let sent = self.sent(proof)?;
        rec.absorb_const_words(&self.header);
        self.replay_of().record(self.seg, rec, dst, sent, words)
    }

    /// Register the rows over the replay segment and write the slots they
    /// define, after [`Self::record`].
    pub fn install(&self, layout: &Layout, words: &mut [u64], spec: &mut UnifiedStepSpec) -> R<()> {
        self.replay_of().install(self.seg, layout, words, spec)
    }

    /// [`Self::record`] and [`Self::install`] on a table of the replay
    /// segment alone: the segment's words, every slot written.
    pub fn replay(&self, rec: &mut TranscriptRecorder, dst: &mut Vec<SqueezeDstSpan>, proof: &SimdWordAndProof) -> R<Vec<u64>> {
        let sent = self.sent(proof)?;
        rec.absorb_const_words(&self.header);
        self.replay_of().replay(self.seg, rec, dst, sent)
    }

    /// The region of the rows, over segment `self.seg` of `layout`.
    pub fn region(&self, layout: &Layout) -> R<Region> {
        self.replay_of().region(self.seg, layout)
    }

    /// The all-zero proof of the shape the replay takes.
    pub fn zero_proof(&self) -> SimdWordAndProof {
        SimdWordAndProof {
            outer: vec![vec![E::ZERO; 3]; self.outer],
            finals: [E::ZERO; 3],
            inner: vec![[E::ZERO; 2]; self.inner],
            seg_val: E::ZERO,
        }
    }

    /// The claim: the coprocessor's segment, the replay slots of its segment
    /// coordinates and the slot of its value.
    pub fn claim(&self) -> (SegId, Vec<usize>, usize) {
        let ex = &self.replay_of().exports;
        let (value, point) = ex.split_last().expect("a batch replay exports its claim");
        (self.batch, point.to_vec(), *value)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::link_replay::scratch;
    use dsig_binfield::BinTranscript;
    use dsig_field::rng::XofRng;
    use dsig_slab::word_ops::WordCircuitBundle;
    use dsig_slab::{Bits, CoProver, CoVerifier};

    const MIX: &[u8] = include_bytes!("../descriptors/transition_mixer.wprg");

    /// The mixer transition's lanes: state `(a, b, c, d)` and a message.
    fn mix([a, b, c, d]: [u64; 4], message: u64) -> [u64; 64] {
        let mut lane = [0; 64];
        lane[..9].copy_from_slice(&[a, b, c, d, b, c, d, a ^ message ^ (b & c), message]);
        lane
    }

    /// The replay of a batch proof absorbs and draws exactly what the native
    /// verifier does, its rows hold, the exported claim is the verifier's,
    /// and a changed proof value leaves a row that fails.
    #[test]
    fn batch_replay_matches_the_native_verifier() {
        const DOMAIN: &[u8] = b"batch-replay";
        let mut sys = WordCircuitBundle::from_lean_wprg_bytes(MIX).unwrap().and_system;
        sys.pad_square(64);
        let lane_vars = 12 - sys.transparent_word_vars();
        let vars = BatchReplay::segment_vars(&sys, lane_vars).unwrap();
        let layout = Layout::new(&[("batch", 18), ("rows", vars)]).unwrap();
        let co = SimdWordAndCo::new(&layout, "batch", &sys, lane_vars).unwrap();
        let lanes: Vec<[u64; 64]> = (0..1u64 << lane_vars).map(|l| mix([1 + l, 17, 23 * l, 41], 3 * l + 5)).collect();
        let mut words = vec![0u64; layout.words()];
        co.fill(&layout, &lanes, &mut words);
        let table = Bits { layout: &layout, words: &words };
        let (proof, _) = co.prove(&table, &mut XofRng::from_seed([5; 32]), &mut BinTranscript::new(DOMAIN)).unwrap();
        let mut native = BinTranscript::new(DOMAIN);
        let claims = co.verify(&layout, &proof, &mut native).unwrap();
        native.align();

        let rep = BatchReplay::new(layout.id("rows").unwrap(), &co, &layout).unwrap();
        let run = |proof: &SimdWordAndProof| {
            let mut rec = TranscriptRecorder::new(DOMAIN);
            let mut words = vec![0; layout.words()];
            let mut spec = scratch();
            rep.record(&mut rec, &mut vec![], proof, &mut words[layout.word_range(rep.seg)]).unwrap();
            rep.install(&layout, &mut words, &mut spec).unwrap();
            let ok = spec.check_witness(&Bits { layout: &layout, words: &words }, &[]);
            (rec.checkpoint().0, words, ok)
        };
        let (state, cells, ok) = run(&proof);
        assert_eq!(state, *native.state());
        ok.unwrap();
        let w = &cells[layout.word_range(rep.seg)];
        let (seg, low, value) = rep.claim();
        let point: Vec<_> = low.iter().map(|&c| Region::read_slot(w, 0, c, 0)).collect();
        assert_eq!(layout.lift(seg, &point), claims[0].0);
        assert_eq!(Region::read_slot(w, 0, value, 0), claims[0].1);
        let mut rec = TranscriptRecorder::new(DOMAIN);
        assert_eq!(rep.replay(&mut rec, &mut vec![], &proof).unwrap(), w);
        let mut spec = scratch();
        spec.binext_regions.push(rep.region(&layout).unwrap());
        spec.check_witness(&Bits { layout: &layout, words: &cells }, &[]).unwrap();
        let mut bad = proof.clone();
        bad.outer[2][1] += E::ONE;
        assert!(run(&bad).2.is_err());
        let mut bad = proof.clone();
        bad.inner[1][0] += E::ONE;
        assert!(run(&bad).2.is_err());
        let mut bad = proof;
        bad.seg_val += E::ONE;
        assert!(run(&bad).2.is_err());
    }
}
