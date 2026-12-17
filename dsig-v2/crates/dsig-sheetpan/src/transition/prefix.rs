//! The recursive cycle ([`Cycle`]): keys that verify their children's
//! proofs in circuit and apply a registered [`Program`].
use super::wrap::{self, opening};
use super::*;
use crate::unified::{UnifiedStepCo, UnifiedStepProof, UnifiedStepSpec};
use dsig_binfield::{
    BinExt, BinTranscript,
    wire::{Reader, Writer},
};
use dsig_field::rng::XofRng;
use dsig_keccak_gkr::GkrProof;
use dsig_slab::{Layout, SelfShoutProof, SlabOpening};
use crate::keccak_gkr::packed::SEGMENT_VARS;
use crate::structured::{LinkRangeRule, RowBinExtLin as L, RowBinExtRegion};
use crate::transcript_tape::TranscriptRecorder;
use dsig_keccak_gkr::Variant;
use dsig_slab::SegId;
#[path = "prefix/lookup.rs"]
mod lookup;
#[path = "prefix/tape.rs"]
pub(crate) mod tape;

#[path = "prefix/query.rs"]
mod query;
#[path = "prefix/standard.rs"]
mod standard;
#[path = "prefix/standard_claims.rs"]
mod standard_claims;
#[path = "prefix/standard_fft.rs"]
mod standard_fft;
#[path = "prefix/standard_target.rs"]
mod standard_target;
#[path = "prefix/standard_unified.rs"]
mod standard_unified;
#[path = "prefix/tuple_lookup.rs"]
mod tuple_lookup;

#[path = "prefix/cycle_key.rs"]
mod cycle_key;
#[path = "prefix/work.rs"]
mod work;
pub use work::{Capacity, Digest, Ports, Program, Start};
#[path = "prefix/dynamic_header.rs"]
mod dynamic_header;
#[path = "prefix/line_gate.rs"]
mod line_gate;
#[path = "prefix/line_poly.rs"]
mod line_poly;
#[path = "prefix/pin_gate.rs"]
mod pin_gate;
#[path = "prefix/uniform.rs"]
mod uniform;
pub use standard::{Accepted, Count, Cycle, Held, Size};

fn reason(e: impl std::fmt::Debug) -> String {
    format!("{e:?}")
}

fn part<'a>(r: &mut Reader<'a>) -> Result<&'a [u8], StepError> {
    let n = r.count().ok_or(StepError::Codec)?;
    r.part(n).ok_or(StepError::Codec)
}

fn read(words: &[u64], slot: usize) -> BinExt {
    RowBinExtRegion::read_slot(words, 0, slot, 0)
}
