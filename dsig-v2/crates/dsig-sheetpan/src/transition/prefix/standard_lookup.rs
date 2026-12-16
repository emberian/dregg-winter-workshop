//! Single-view SFR2 SelfShout. The segment identifiers are the receiver's
//! child codeword and read segments. The caller absorbs the Slab run index
//! before recording and lifts both outgoing points through that layout.
pub use super::lookup::SEGMENT_VARS;
#[cfg(test)]
use super::lookup::WireWord;
use super::lookup::{Form, Lookup};
use crate::structured::RowBinExtRegion;
use crate::transcript_tape::{SqueezeDstSpan, TranscriptRecorder};
use dsig_slab::{SegId, SelfShoutProof};

#[derive(Clone, Copy, Debug)]
pub struct StandardLookup {
    pub seg: SegId,
    pub arena: SegId,
    pub queries: SegId,
}

impl StandardLookup {
    fn core(&self) -> Lookup {
        Lookup {
            seg: self.seg,
            form: Form::Single {
                arena: self.arena,
                queries: self.queries,
            },
        }
    }

    pub fn record(
        &self,
        rec: &mut TranscriptRecorder,
        dst: &mut Vec<SqueezeDstSpan>,
        proof: &SelfShoutProof,
        words: &mut [u64],
    ) -> Result<(), &'static str> {
        self.core().record(rec, dst, proof, words)
    }

    pub fn regions(&self) -> Vec<RowBinExtRegion> {
        self.core().regions()
    }

    /// All 24 local coordinates of the arena and all 17 of the reads.
    /// Slot numbers are segment-relative, with eight words per slot.
    pub fn boundary_slots(&self) -> [(Vec<usize>, usize); 2] {
        self.core().boundary_slots()
    }

    #[cfg(test)]
    pub fn proof_words(&self) -> Vec<WireWord> {
        self.core().proof_words()
    }
    #[cfg(test)]
    pub fn challenge_slots(&self) -> Vec<usize> {
        self.core().challenge_slots()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_binfield::{BinExt as E, BinTranscript};
    use dsig_field::rng::XofRng;
    use dsig_slab::{Bits, CoProver, CoVerifier, Layout, SelfShoutCo, ShoutDigitBase};

    #[test]
    fn standard_lookup_matches_native() {
        let label = b"standard-lookup-test";
        let mut rng = XofRng::from_seed([46; 32]);
        let child =
            Layout::new(&[("head", 14), ("arena", 24), ("tail", 15), ("queries", 17)]).unwrap();
        let co =
            SelfShoutCo::new(&child, "arena", "queries", 18, 10, 6, ShoutDigitBase::Base4).unwrap();
        let mut table = vec![0; child.words()];
        let arena: Vec<_> = (0..1 << 18).map(|_| rng.next_u64()).collect();
        let queries: Vec<_> = (0..1 << 10)
            .map(|i| {
                let a = match i % 4 {
                    0 => 0,
                    1 => (1 << 18) - 1,
                    _ => rng.next_u64() as usize & ((1 << 18) - 1),
                };
                (a, arena[a])
            })
            .collect();
        co.fill_arena(&child, &arena, &mut table);
        co.fill_queries(&child, &queries, &mut table);
        let (proof, claims) = co
            .prove(
                &Bits {
                    layout: &child,
                    words: &table,
                },
                &mut rng,
                &mut BinTranscript::new(label),
            )
            .unwrap();
        let mut native = BinTranscript::new(label);
        assert_eq!(claims, co.verify(&child, &proof, &mut native).unwrap());
        let lookup = StandardLookup {
            seg: SegId(0),
            arena: co.arena_seg,
            queries: co.query_seg,
        };
        let mut rec = TranscriptRecorder::new(label);
        let mut words = vec![0; 1 << (SEGMENT_VARS - 6)];
        let mut dst = vec![];
        lookup
            .record(&mut rec, &mut dst, &proof, &mut words)
            .unwrap();
        let regions = lookup.regions();
        let valid = |w: &[u64]| regions.iter().all(|reg| reg.check_witness(w).is_ok());
        assert!(valid(&words));
        assert_eq!(rec.challenge_ext().0, native.challenge_ext());
        let slots = lookup.challenge_slots();
        assert_eq!(slots.len(), dst.len());
        for (slot, s) in slots.into_iter().zip(dst) {
            assert_eq!(s.base_word, slot * 8);
            assert_eq!(s.elem_words, 5);
        }
        let wire: Vec<_> = lookup
            .proof_words()
            .into_iter()
            .flat_map(|w| match w {
                WireWord::Fixed(x) => x.to_le_bytes(),
                WireWord::Witness(i) => words[i].to_le_bytes(),
            })
            .collect();
        assert_eq!(wire, proof.to_bytes());
        for ((coords, value), seg) in lookup
            .boundary_slots()
            .into_iter()
            .zip([co.arena_seg, co.query_seg])
        {
            let pt = coords
                .iter()
                .map(|&i| RowBinExtRegion::read_slot(&words, 0, i, 0))
                .collect::<Vec<E>>();
            let val = RowBinExtRegion::read_slot(&words, 0, value, 0);
            let lifted = child.lift(seg, &pt);
            let expected = if seg == co.arena_seg {
                &claims[0]
            } else {
                &claims[1]
            };
            assert_eq!(&(lifted, val), expected);
            words[value * 8] ^= 1;
            assert!(!valid(&words));
            words[value * 8] ^= 1;
        }
        let mut bad = proof.clone();
        bad.prod_rounds[9][9] ^= E::ONE;
        lookup
            .record(
                &mut TranscriptRecorder::new(label),
                &mut vec![],
                &bad,
                &mut words,
            )
            .unwrap();
        assert!(!valid(&words));
        bad.prod_rounds[9].pop();
        assert!(
            lookup
                .record(
                    &mut TranscriptRecorder::new(label),
                    &mut vec![],
                    &bad,
                    &mut words
                )
                .is_err()
        );
    }
}
