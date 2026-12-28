//! Unified single-inner-sumcheck coprocessor ([`UnifiedStepCo`]) for `SpineStep` IVC.
//!
//! Combines into ONE coprocessor invocation (emitting **1** single table claim `(rho, m~(rho))`
//! for `BinPcs::open`, eliminating a separate `BatchProof` and `O(K)` separate inner sumchecks):
//! 1. Multi-region [`StructWordRegion`] constraints (one shared ragged degree-3 outer sumcheck);
//! 2. Multi-region [`RowBinExtRegion`] constraints (one shared ragged degree-3 outer sumcheck);
//! 3. Structured 2-way [`LinkRangeRule`] copies, 3-way [`LinkTripleRule`] XORs, and dynamic public
//!    statement word pinning (`dynamic_positions` / `dynamic_values`);
//! 4. Optional [`TranscriptCheckSpec`] verifying the entire parent `BinTranscript` word duplex
//!    (single bivariate polynomial identity over `(zeta, eta)`);
//! 5. Optional prior coprocessor claims (`prior_claims`) folded directly into the same single
//!    `bit_vars`-round degree-2 inner sumcheck on the whole committed table.

use crate::weight_sink::WeightSink;
use dsig_binfield::ext::mul_add_slice;
use dsig_binfield::poly::{eq_at_index, eq_eval, eq_table};
use dsig_binfield::{BIN_EXT_BYTES, BinExt, BinTranscript, GF2_64};
use dsig_field::par;
use dsig_field::rng::XofRng;
use dsig_slab::binext_mul::SLOT_BIT_VARS;
use dsig_binfield::wire::{Reader, Writer};
use dsig_slab::hidden::{Algebra, Coprocessor, FieldPayload, HiddenShape, Plain, PublicHeader, Tx, Val};
use dsig_slab::{Bits, Claim, CoProver, CoVerifier, Layout, SegId};

use crate::bshout::{BinExtShoutProof, BinExtShoutSpec};
use crate::fft_gkr::{Radix4FftGkrProof, Radix4FftGkrSpec};
use crate::ring_frob_gkr::{RingFrobGkrProof, RingFrobGkrSpec};
use crate::structured::{
    LaneRef, LinkRangeRule, LinkTripleRule, RangeSums, RowBinExtRegion, RowSimdBinExtCo, StridedSums,
    StructWordRegion, StructuredError, StructuredWordCo, eq_prefix, eq_shifted_range,
    expand_gf64_frob_weights, read_quad_rounds, shift_bilinear,
    tilde_beta_gf64, write_quad_rounds,
};
#[cfg(test)]
use crate::structured::eval_strided_word_sum;
use dsig_slab::word_ops::ShiftOp;
use crate::transcript_tape::{SqueezeCheckSpec, TranscriptCheckSpec};

const BIT_VARS: usize = 6;
const BINEXT_BITS: usize = 320;

pub const LABEL_UNI_BIND: &[u8] = b"dsig-recursion/uni/v1";
pub const LABEL_UNI_VK: &[u8] = b"dsig-recursion/uni/vk";
pub const LABEL_UNI_STMT: &[u8] = b"dsig-recursion/uni/stmt";
pub const LABEL_UNI_PRIOR: &[u8] = b"dsig-recursion/uni/prior";
pub const LABEL_UNI_OUTER: &[u8] = b"dsig-recursion/uni/outer";
pub const LABEL_UNI_W_FINALS: &[u8] = b"dsig-recursion/uni/w-finals";
pub const LABEL_UNI_BE_FINALS: &[u8] = b"dsig-recursion/uni/be-finals";
pub const LABEL_UNI_INNER: &[u8] = b"dsig-recursion/uni/inner";
pub const LABEL_UNI_VAL: &[u8] = b"dsig-recursion/uni/val";

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum UnifiedError {
    Shape,
    OuterFinal,
    InnerFinal,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UnifiedStepProof {
    pub outer: Vec<Vec<BinExt>>,
    pub word_finals: Vec<[BinExt; 3]>,
    pub be_finals: Vec<[BinExt; 3]>,
    pub bshout: Option<BinExtShoutProof>,
    pub ring_frob: Option<RingFrobGkrProof>,
    pub fft_gkr: Option<Radix4FftGkrProof>,
    pub inner: Vec<[BinExt; 2]>,
    pub table_val: BinExt,
}

impl UnifiedStepProof {
    pub fn byte_len(&self) -> usize {
        let oo: usize = self.outer.iter().map(Vec::len).sum();
        let bs = self.bshout.as_ref().map_or(0, BinExtShoutProof::byte_len);
        let rf = self.ring_frob.as_ref().map_or(0, RingFrobGkrProof::byte_len);
        let fg = self.fft_gkr.as_ref().map_or(0, Radix4FftGkrProof::byte_len);
        bs + rf + fg + BIN_EXT_BYTES * (oo + 3 * self.word_finals.len() + 3 * self.be_finals.len() + 2 * self.inner.len() + 1)
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Writer::new();
        w.rounds(&self.outer);
        w.count(self.word_finals.len());
        for f in &self.word_finals {
            w.exts(f);
        }
        w.count(self.be_finals.len());
        for f in &self.be_finals {
            w.exts(f);
        }
        match &self.bshout {
            None => w.flag(0),
            Some(bs) => {
                w.flag(1);
                let b = bs.to_bytes();
                w.count(b.len());
                w.part(&b);
            }
        }
        match &self.ring_frob {
            None => w.flag(0),
            Some(rf) => {
                w.flag(1);
                let b = rf.to_bytes();
                w.count(b.len());
                w.part(&b);
            }
        }
        match &self.fft_gkr {
            None => w.flag(0),
            Some(fg) => {
                w.flag(1);
                let b = fg.to_bytes();
                w.count(b.len());
                w.part(&b);
            }
        }
        write_quad_rounds(&mut w, &self.inner);
        w.ext(self.table_val);
        w.finish()
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let mut r = Reader::new(bytes);
        let outer = r.rounds()?;
        // Reader::exts checks the count against remaining bytes before
        // allocation. Region counts are shape-specific, with no 64-region
        // limit in the prover or spec.
        let nw = r.count()?;
        let wf_flat = r.exts(nw.checked_mul(3)?)?;
        let word_finals: Vec<[BinExt; 3]> = wf_flat.chunks_exact(3).map(|c| [c[0], c[1], c[2]]).collect();
        let nb = r.count()?;
        let bf_flat = r.exts(nb.checked_mul(3)?)?;
        let be_finals: Vec<[BinExt; 3]> = bf_flat.chunks_exact(3).map(|c| [c[0], c[1], c[2]]).collect();
        let bshout = match r.flag()? {
            0 => None,
            1 => {
                let len = r.count()?;
                Some(BinExtShoutProof::from_bytes(r.part(len)?)?)
            }
            _ => return None,
        };
        let ring_frob = match r.flag()? {
            0 => None,
            1 => {
                let len = r.count()?;
                Some(RingFrobGkrProof::from_bytes(r.part(len)?)?)
            }
            _ => return None,
        };
        let fft_gkr = match r.flag()? {
            0 => None,
            1 => {
                let len = r.count()?;
                Some(Radix4FftGkrProof::from_bytes(r.part(len)?)?)
            }
            _ => return None,
        };
        let inner = read_quad_rounds(&mut r)?;
        let table_val = r.ext()?;
        r.finish()?;
        Some(Self { outer, word_finals, be_finals, bshout, ring_frob, fft_gkr, inner, table_val })
    }
}

/// Static circuit definition shared across all heights of `SpineStep` IVC.
#[derive(Clone, Debug)]
pub struct UnifiedStepSpec {
    pub word_regions: Vec<StructWordRegion>,
    pub binext_regions: Vec<RowBinExtRegion>,
    pub link_ranges: Vec<LinkRangeRule>,
    pub link_triples: Vec<LinkTripleRule>,
    /// Global word indices pinned to the per-proof public statement words (`dynamic_values`).
    pub dynamic_positions: Vec<usize>,
    /// Minimum shared `(r_vars, l_vars, p_vars)` ceilings fixing link challenge counts.
    pub min_link_dims: [usize; 3],
    pub bshout: Option<BinExtShoutSpec>,
    pub ring_frob: Option<RingFrobGkrSpec>,
    pub fft_gkr: Option<Radix4FftGkrSpec>,
    pub transcript: Option<TranscriptCheckSpec>,
    pub squeeze: Option<SqueezeCheckSpec>,
}

impl UnifiedStepSpec {
    pub fn max_word_outer_vars(&self) -> usize {
        self.word_regions.iter().map(StructWordRegion::outer_vars).max().unwrap_or(0)
    }

    pub fn max_be_outer_vars(&self) -> usize {
        self.binext_regions.iter().map(RowBinExtRegion::outer_vars).max().unwrap_or(0)
    }

    pub fn max_outer_vars(&self) -> usize {
        self.max_word_outer_vars().max(self.max_be_outer_vars())
    }

    /// Print the size of each rule family under `DSIG_SLAB_TRACE`, beside the phase laps of
    /// [`UnifiedStepCo`]: per segment, the word regions' and extension regions' rows and outer
    /// points (the outer zero-check's terms), and per pair of segments the word pairs and
    /// triples the link rules weigh.
    pub fn trace_families(&self, layout: &Layout) {
        use std::collections::BTreeMap;
        let name = |s: SegId| layout.segment(s).name.clone();
        let mut words: BTreeMap<String, [usize; 3]> = BTreeMap::new();
        for r in &self.word_regions {
            let e = words.entry(name(r.seg)).or_default();
            *e = [e[0] + 1, e[1] + r.rows.len(), e[2] + (1usize << r.outer_vars())];
        }
        let mut exts: BTreeMap<String, [usize; 3]> = BTreeMap::new();
        for r in &self.binext_regions {
            let e = exts.entry(name(r.seg)).or_default();
            *e = [e[0] + 1, e[1] + r.rows.len(), e[2] + (1usize << r.outer_vars())];
        }
        let mut links: BTreeMap<String, [usize; 2]> = BTreeMap::new();
        for r in &self.link_ranges {
            let e = links.entry(format!("{}->{}", name(r.src_seg), name(r.dst_seg))).or_default();
            *e = [e[0] + 1, e[1] + r.count * r.word_pairs.len()];
        }
        for r in &self.link_triples {
            let e = links.entry(format!("{}^{}->{}", name(r.a_seg), name(r.b_seg), name(r.c_seg))).or_default();
            *e = [e[0] + 1, e[1] + r.count * r.word_triples.len()];
        }
        let fmt3 = |m: &BTreeMap<String, [usize; 3]>| {
            m.iter().map(|(k, [n, rows, pts])| format!("{k}: {n} regions {rows} rows {pts} points")).collect::<Vec<_>>().join("; ")
        };
        eprintln!("[uni] families: word regions {{{}}}", fmt3(&words));
        eprintln!("[uni] families: extension regions {{{}}}", fmt3(&exts));
        eprintln!(
            "[uni] families: links (rules, word pairs or triples) {{{}}}",
            links.iter().map(|(k, [n, w])| format!("{k}: {n} {w}")).collect::<Vec<_>>().join("; ")
        );
        eprintln!(
            "[uni] families: dynamic positions {}, transcript calls {}, shout {}, Frobenius GKR {}, FFT GKR {}, squeeze {}",
            self.dynamic_positions.len(),
            self.transcript.as_ref().map_or(0, |t| t.t_calls),
            self.bshout.is_some(),
            self.ring_frob.is_some(),
            self.fft_gkr.is_some(),
            self.squeeze.is_some(),
        );
    }

    /// Evaluation of the fixed copy and XOR incidence matrix. Excludes
    /// the low-bit equality factor, dynamic pins and outer link scale.
    pub(crate) fn link_weight(
        &self, layout:&Layout, eq_tr:&[BinExt], tau_l:&[BinExt], tau_p:&[BinExt],
        beta_t:BinExt, rho_hi:&[BinExt],
    )->BinExt {
        let eq_tp = eq_table(tau_p);
        let mut w_link = BinExt::ZERO;
        let mut fixed = FixedQuery::new(rho_hi, &eq_tp);
        let mut strided = StridedSums::new(tau_l, rho_hi);
        let lane_zero = eq_at_index(tau_l, 0);

        for (ri, r) in self.link_ranges.iter().enumerate() {
            let er = eq_tr[ri];
            if er == BinExt::ZERO || r.count == 0 {
                continue;
            }
            let s_start = layout.word_range(r.src_seg).start + r.src_word_base;
            let d_start = layout.word_range(r.dst_seg).start + r.dst_word_base;
            if r.count == 1 && rho_hi.len() <= 26 {
                w_link ^= (er * lane_zero) * fixed.sum(s_start, d_start, &r.word_pairs);
                continue;
            }
            for (pi, &(sw, dw)) in r.word_pairs.iter().enumerate() {
                let s_w = strided.get(0, s_start + sw, r.src_stride_log, r.count);
                let d_w = strided.get(1, d_start + dw, r.dst_stride_log, r.count);
                w_link ^= (er * eq_tp[pi]) * (s_w ^ d_w);
            }
        }
        for (ti, r) in self.link_triples.iter().enumerate() {
            let et = beta_t * eq_tr[ti];
            if et == BinExt::ZERO || r.count == 0 {
                continue;
            }
            let a_start = layout.word_range(r.a_seg).start + r.a_word_base;
            let b_start = layout.word_range(r.b_seg).start + r.b_word_base;
            let c_start = layout.word_range(r.c_seg).start + r.c_word_base;
            for (pi, &(aw, bw, cw)) in r.word_triples.iter().enumerate() {
                let aw_s = strided.get(0, a_start + aw, r.a_stride_log, r.count);
                let bw_s = strided.get(1, b_start + bw, r.b_stride_log, r.count);
                let cw_s = strided.get(2, c_start + cw, r.c_stride_log, r.count);
                w_link ^= (et * eq_tp[pi]) * (aw_s ^ bw_s ^ cw_s);
            }
        }
        w_link
    }

    pub fn link_dims(&self) -> (usize, usize, usize) {
        let max_r = self
            .link_ranges
            .len()
            .max(self.link_triples.len())
            .max(self.dynamic_positions.len())
            .max(1);
        let max_l = self
            .link_ranges
            .iter()
            .map(|r| r.count)
            .chain(self.link_triples.iter().map(|r| r.count))
            .max()
            .unwrap_or(1)
            .max(1);
        let max_p = self
            .link_ranges
            .iter()
            .map(|r| r.word_pairs.len())
            .chain(self.link_triples.iter().map(|r| r.word_triples.len()))
            .max()
            .unwrap_or(1)
            .max(1);
        let r_vars = (max_r.next_power_of_two().trailing_zeros() as usize).max(self.min_link_dims[0]);
        let l_vars = (max_l.next_power_of_two().trailing_zeros() as usize).max(self.min_link_dims[1]);
        let p_vars = (max_p.next_power_of_two().trailing_zeros() as usize).max(self.min_link_dims[2]);
        (r_vars, l_vars, p_vars)
    }

    /// Canonical digest bytes of the entire static specification (used to compute `step_vk_digest`).
    pub fn append_digest_bytes(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(b"dsig-recursion/unified-spec/v1");
        out.extend_from_slice(&(self.word_regions.len() as u64).to_le_bytes());
        for r in &self.word_regions {
            r.append_digest_bytes(out);
        }
        out.extend_from_slice(&(self.binext_regions.len() as u64).to_le_bytes());
        for r in &self.binext_regions {
            r.append_digest_bytes(out);
        }
        out.extend_from_slice(&(self.link_ranges.len() as u64).to_le_bytes());
        for r in &self.link_ranges {
            for x in [
                r.src_seg.0,
                r.src_word_base,
                r.src_stride_log,
                r.dst_seg.0,
                r.dst_word_base,
                r.dst_stride_log,
                r.count,
                r.word_pairs.len(),
            ] {
                out.extend_from_slice(&(x as u64).to_le_bytes());
            }
            for &(sw, dw) in &r.word_pairs {
                out.extend_from_slice(&(sw as u64).to_le_bytes());
                out.extend_from_slice(&(dw as u64).to_le_bytes());
            }
        }
        out.extend_from_slice(&(self.link_triples.len() as u64).to_le_bytes());
        for r in &self.link_triples {
            for x in [
                r.a_seg.0,
                r.a_word_base,
                r.a_stride_log,
                r.b_seg.0,
                r.b_word_base,
                r.b_stride_log,
                r.c_seg.0,
                r.c_word_base,
                r.c_stride_log,
                r.count,
                r.word_triples.len(),
            ] {
                out.extend_from_slice(&(x as u64).to_le_bytes());
            }
            for &(aw, bw, cw) in &r.word_triples {
                out.extend_from_slice(&(aw as u64).to_le_bytes());
                out.extend_from_slice(&(bw as u64).to_le_bytes());
                out.extend_from_slice(&(cw as u64).to_le_bytes());
            }
        }
        out.extend_from_slice(&(self.dynamic_positions.len() as u64).to_le_bytes());
        for &p in &self.dynamic_positions {
            out.extend_from_slice(&(p as u64).to_le_bytes());
        }
        for &m in &self.min_link_dims {
            out.extend_from_slice(&(m as u64).to_le_bytes());
        }
        match &self.bshout {
            None => out.push(0),
            Some(bs) => {
                out.push(1);
                bs.append_digest_bytes(out);
            }
        }
        match &self.ring_frob {
            None => out.push(0),
            Some(rf) => {
                out.push(1);
                rf.append_digest_bytes(out);
            }
        }
        match &self.fft_gkr {
            None => out.push(0),
            Some(fg) => {
                out.push(1);
                fg.append_digest_bytes(out);
            }
        }
        match &self.transcript {
            None => out.push(0),
            Some(ts) => {
                out.push(1);
                ts.append_digest_bytes(out);
            }
        }
        match &self.squeeze {
            None => out.push(0),
            Some(sq) => {
                out.push(1);
                sq.append_digest_bytes(out);
            }
        }
    }

    /// Compute the 50-byte canonical `TurboSHAKE256` digest of this specification directly from
    /// [`Self::append_digest_bytes`].
    pub fn spec_digest(&self) -> [u8; 50] {
        let mut bytes = Vec::new();
        self.append_digest_bytes(&mut bytes);
        let mut out = [0u8; 50];
        dsig_field::keccak::turboshake256(&bytes, dsig_field::keccak::DOMAIN_GATE_TABLE, &mut out);
        out
    }

    pub fn validate(&self, layout: &Layout) -> Result<(), UnifiedError> {
        let nw = layout.words();
        let table_word_vars = layout.bit_vars() - BIT_VARS;
        for r in &self.word_regions {
            r.validate(layout).map_err(|_: StructuredError| UnifiedError::Shape)?;
        }
        for r in &self.binext_regions {
            r.validate(layout).map_err(|_: StructuredError| UnifiedError::Shape)?;
        }
        for r in &self.link_ranges {
            if layout.segments().get(r.src_seg.0).is_none()
                || layout.segments().get(r.dst_seg.0).is_none()
                || r.src_stride_log > table_word_vars
                || r.dst_stride_log > table_word_vars
            {
                return Err(UnifiedError::Shape);
            }
            let sr = layout.word_range(r.src_seg);
            let dr = layout.word_range(r.dst_seg);
            if r.count > 0 {
                let last = r.count - 1;
                let ss = last.checked_shl(r.src_stride_log as u32).ok_or(UnifiedError::Shape)?;
                let ds = last.checked_shl(r.dst_stride_log as u32).ok_or(UnifiedError::Shape)?;
                for &(sw, dw) in &r.word_pairs {
                    let se = sr.start.checked_add(r.src_word_base).and_then(|v| v.checked_add(ss)).and_then(|v| v.checked_add(sw)).ok_or(UnifiedError::Shape)?;
                    let de = dr.start.checked_add(r.dst_word_base).and_then(|v| v.checked_add(ds)).and_then(|v| v.checked_add(dw)).ok_or(UnifiedError::Shape)?;
                    if se >= sr.end || de >= dr.end {
                        return Err(UnifiedError::Shape);
                    }
                }
            }
        }
        for r in &self.link_triples {
            if layout.segments().get(r.a_seg.0).is_none()
                || layout.segments().get(r.b_seg.0).is_none()
                || layout.segments().get(r.c_seg.0).is_none()
                || r.a_stride_log > table_word_vars
                || r.b_stride_log > table_word_vars
                || r.c_stride_log > table_word_vars
            {
                return Err(UnifiedError::Shape);
            }
            let ar = layout.word_range(r.a_seg);
            let br = layout.word_range(r.b_seg);
            let cr = layout.word_range(r.c_seg);
            if r.count > 0 {
                let last = r.count - 1;
                let aspan = last.checked_shl(r.a_stride_log as u32).ok_or(UnifiedError::Shape)?;
                let bspan = last.checked_shl(r.b_stride_log as u32).ok_or(UnifiedError::Shape)?;
                let cspan = last.checked_shl(r.c_stride_log as u32).ok_or(UnifiedError::Shape)?;
                for &(aw, bw, cw) in &r.word_triples {
                    let ae = ar.start.checked_add(r.a_word_base).and_then(|v| v.checked_add(aspan)).and_then(|v| v.checked_add(aw)).ok_or(UnifiedError::Shape)?;
                    let be = br.start.checked_add(r.b_word_base).and_then(|v| v.checked_add(bspan)).and_then(|v| v.checked_add(bw)).ok_or(UnifiedError::Shape)?;
                    let ce = cr.start.checked_add(r.c_word_base).and_then(|v| v.checked_add(cspan)).and_then(|v| v.checked_add(cw)).ok_or(UnifiedError::Shape)?;
                    if ae >= ar.end || be >= br.end || ce >= cr.end {
                        return Err(UnifiedError::Shape);
                    }
                }
            }
        }
        if self.dynamic_positions.iter().any(|&p| p >= nw) {
            return Err(UnifiedError::Shape);
        }
        if let Some(bs) = &self.bshout {
            if !bs.validate(layout) {
                return Err(UnifiedError::Shape);
            }
        }
        if let Some(rf) = &self.ring_frob {
            if !rf.validate(layout) {
                return Err(UnifiedError::Shape);
            }
        }
        if let Some(fg) = &self.fft_gkr {
            if !fg.validate(layout) {
                return Err(UnifiedError::Shape);
            }
        }
        if let Some(ts) = &self.transcript {
            if !ts.validate(layout) {
                return Err(UnifiedError::Shape);
            }
        }
        if let Some(sq) = &self.squeeze {
            if !sq.validate(layout) {
                return Err(UnifiedError::Shape);
            }
        }
        Ok(())
    }

    /// Check all word regions, BinExt regions, link ranges, link triples, bshout, and dynamic pins on `table`.
    pub fn check_witness(&self, table: &Bits<'_>, dynamic_values: &[u64]) -> Result<(), String> {
        if dynamic_values.len() != self.dynamic_positions.len() {
            return Err("dynamic_values length mismatch".to_string());
        }
        for (mi, r) in self.word_regions.iter().enumerate() {
            if let Err((l, row)) = r.check_witness_table(table) {
                return Err(format!("word_region[{mi}] failed at lane={l}, row={row}"));
            }
        }
        if let Some(bs) = &self.bshout {
            if let Err(q) = bs.check_witness(table.layout, table.words) {
                return Err(format!("bshout failed at query={q}"));
            }
        }
        for (mi, r) in self.binext_regions.iter().enumerate() {
            if let Err((l, row)) = r.check_witness(table.segment(r.seg)) {
                return Err(format!("binext_region[{mi}] failed at lane={l}, row={row}"));
            }
        }
        for (ri, r) in self.link_ranges.iter().enumerate() {
            let sr = table.layout.word_range(r.src_seg);
            let dr = table.layout.word_range(r.dst_seg);
            for l in 0..r.count {
                for &(sw, dw) in &r.word_pairs {
                    let si = sr.start + r.src_word_base + (l << r.src_stride_log) + sw;
                    let di = dr.start + r.dst_word_base + (l << r.dst_stride_log) + dw;
                    if table.words[si] != table.words[di] {
                        return Err(format!("link_range[{ri}] mismatch at l={l}, pair=({sw},{dw}): {:#x} != {:#x}", table.words[si], table.words[di]));
                    }
                }
            }
        }
        for (ti, r) in self.link_triples.iter().enumerate() {
            let ar = table.layout.word_range(r.a_seg);
            let br = table.layout.word_range(r.b_seg);
            let cr = table.layout.word_range(r.c_seg);
            for l in 0..r.count {
                for &(aw, bw, cw) in &r.word_triples {
                    let ai = ar.start + r.a_word_base + (l << r.a_stride_log) + aw;
                    let bi = br.start + r.b_word_base + (l << r.b_stride_log) + bw;
                    let ci = cr.start + r.c_word_base + (l << r.c_stride_log) + cw;
                    if (table.words[ai] ^ table.words[bi]) != table.words[ci] {
                        return Err(format!("link_triple[{ti}] mismatch at l={l}, triple=({aw},{bw},{cw})"));
                    }
                }
            }
        }
        for (fi, (&wp, &val)) in self.dynamic_positions.iter().zip(dynamic_values).enumerate() {
            if table.words[wp] != val {
                return Err(format!("dynamic_pin[{fi}] at word {wp}: {:#x} != {:#x}", table.words[wp], val));
            }
        }
        if let Some(sq) = &self.squeeze {
            sq.check_witness(table.layout, table.words)?;
        }
        Ok(())
    }
}

/// Live invocation handle binding [`UnifiedStepSpec`] to a proof's `vk_digest`, `dynamic_values`,
/// and `prior_claims`.
pub struct UnifiedStepCo<'a> {
    pub spec: &'a UnifiedStepSpec,
    /// 50-byte canonical `step_vk_digest` bound into the transcript.
    pub vk_digest: [u8; 50],
    /// Public statement words pinned to `spec.dynamic_positions`.
    pub dynamic_values: &'a [u64],
    /// Prior coprocessor claims folded into this coprocessor's single table sumcheck.
    pub prior_claims: &'a [Claim],
    /// The transcript this argument runs on already holds the statement words and the prior
    /// claims, and the argument absorbs neither again: a Slab proof whose statement carries
    /// the words (`transition::wrap::opening::Key::statement`, absorbed at its head) and whose
    /// prior claims are those of coprocessors run on the same transcript before this one, each
    /// point drawn from it and each value absorbed into it by the coprocessor that made the
    /// claim. Elsewhere the argument absorbs the words and every prior claim itself.
    pub bound: bool,
}

impl<'a> UnifiedStepCo<'a> {
    fn check_statement(&self, layout: &Layout) -> Result<(), UnifiedError> {
        self.spec.validate(layout)?;
        if self.dynamic_values.len() != self.spec.dynamic_positions.len()
            || self.prior_claims.iter().any(|(z, _)| z.len() != layout.bit_vars())
        {
            return Err(UnifiedError::Shape);
        }
        Ok(())
    }

    fn bind_public(&self, h: &mut PublicHeader<'_>) {
        h.absorb_app_digest(LABEL_UNI_BIND, &self.spec.spec_digest());
        h.absorb_app_digest(LABEL_UNI_VK, &self.vk_digest);
        if !self.bound {
            h.absorb_words(LABEL_UNI_STMT, self.dynamic_values);
        }
        h.absorb_count(LABEL_UNI_PRIOR, self.prior_claims.len());
    }

    // The prior claims are a transparent run's: their values are public there. A hiding run
    // leaves every claim to the slab's own batch and has none.
    fn absorb_prior(&self, t: &mut BinTranscript) {
        if self.bound {
            return;
        }
        for (z, v) in self.prior_claims {
            t.absorb_ext(LABEL_UNI_PRIOR, z);
            t.absorb_ext(LABEL_UNI_PRIOR, &[*v]);
        }
    }

    fn bind_header(&self, layout: &Layout, t: &mut BinTranscript) -> Result<(), UnifiedError> {
        self.check_statement(layout)?;
        self.bind_public(&mut PublicHeader::new(t));
        self.absorb_prior(t);
        Ok(())
    }

    fn bind_header_in(&self, layout: &Layout, tx: &mut Tx<'_>) -> Result<(), UnifiedError> {
        self.check_statement(layout)?;
        tx.bind_public_header(|h| self.bind_public(h));
        if !self.prior_claims.is_empty() {
            self.absorb_prior(tx.transparent().ok_or(UnifiedError::Shape)?);
        }
        Ok(())
    }
}

/// Add `scale * eq(z, x)` on the Boolean cube. A lifted claim's trailing
/// Boolean coordinates select a single aligned segment in little-endian
/// order. Factor the remaining equality into two small tables so even an
/// unrestricted point needs only O(sqrt(N)) scratch, with no divisions.
pub(crate) fn add_prior_claim(weights: &mut [BinExt], z: &[BinExt], scale: BinExt) {
    debug_assert_eq!(weights.len(), 1usize << z.len());
    let Some((start, low, high)) = prior_claim_stream(z, scale) else {
        return;
    };
    let block = low.len();
    let segment = &mut weights[start..start + block * high.len()];
    par::for_each_aligned_chunk_mut(segment, block, (1usize << 13).div_ceil(block), |off, chunk| {
        for (dst, &factor) in chunk.chunks_exact_mut(block).zip(&high[off / block..]) {
            if factor != BinExt::ZERO {
                mul_add_slice(factor, &low, dst);
            }
        }
    });
}

/// [`add_prior_claim`] as a stream: `scale * eq(z, x)` is `high[j] * low[i]` at
/// `start + j |low| + i` over its segment, `high` already scaled; `None` when `scale` is zero.
pub(crate) fn prior_claim_stream(z: &[BinExt], scale: BinExt) -> Option<(usize, Vec<BinExt>, Vec<BinExt>)> {
    if scale == BinExt::ZERO {
        return None;
    }
    let mut vars = z.len();
    let mut start = 0;
    while vars > 0 {
        let coord = z[vars - 1];
        if coord == BinExt::ONE {
            start |= 1 << (vars - 1);
        } else if coord != BinExt::ZERO {
            break;
        }
        vars -= 1;
    }
    let (lo, hi) = z[..vars].split_at(vars.div_ceil(2));
    let high = eq_table(hi).into_iter().map(|f| scale * f).collect();
    Some((start, eq_table(lo), high))
}

/// Singleton link ranges address a fixed word directly. Splitting the
/// equality polynomial keeps lookup setup at O(sqrt(words)), without
/// divisions at Boolean coordinates.
struct WordEquality {
    low: Vec<BinExt>,
    high: Vec<BinExt>,
}
impl WordEquality {
    fn new(point: &[BinExt]) -> Self {
        let (lo, hi) = point.split_at(point.len() / 2);
        Self { low: eq_table(lo), high: eq_table(hi) }
    }
    fn get(&self, index: usize) -> BinExt {
        self.low[index % self.low.len()] * self.high[index / self.low.len()]
    }
}

/// A static extension operand is five consecutive words in an eight-word
/// slot. For slot j in any link list, precontract the same low factor
/// `sum_{i=0..4} eq(tau_pair, 5*j+i) eq(rho_word[..3], i)`.
/// Pair indices keep their original order, including on duplicate reads.
/// This is a local evaluator choice and changes no proof messages.
struct SlotEquality {
    addresses: WordEquality,
    factors: Vec<BinExt>,
}

impl SlotEquality {
    fn new(point: &[BinExt], pairs: &[BinExt]) -> Self {
        let limb = eq_table(&point[..3]);
        let factors = pairs.chunks_exact(5).take(51).map(|row| {
            row.iter().zip(&limb).fold(BinExt::ZERO, |v, (&x, &y)| v ^ x * y)
        }).collect();
        Self { addresses: WordEquality::new(&point[3..]), factors }
    }

    fn sum(&self, src: usize, dst: usize, pairs: &[(usize, usize)]) -> BinExt {
        let mut sum = BinExt::ZERO;
        for (j, row) in pairs.chunks_exact(5).enumerate() {
            let (s, d) = row[0];
            let a = self.addresses.get((src + s) >> 3);
            let b = self.addresses.get((dst + d) >> 3);
            sum ^= self.factors[j] * (a ^ b);
        }
        sum
    }
}

/// The wire only fixes a list of word pairs, so always validate the
/// entire list before selecting the factored path.
pub(crate) fn slot_list(src: usize, dst: usize, pairs: &[(usize, usize)]) -> bool {
    (10..=255).contains(&pairs.len()) && pairs.len().is_multiple_of(5) && pairs.chunks_exact(5).all(|row| {
        let (s, d) = row[0];
        ((src + s) | (dst + d)) & 7 == 0 && (1..5).all(|i| row[i] == (s + i, d + i))
    })
}

/// Lazy caches shared by all singleton rules of one verifier query.
pub(crate) struct FixedQuery<'a> {
    point: &'a [BinExt],
    pairs: &'a [BinExt],
    words: Option<WordEquality>,
    slots: Option<SlotEquality>,
}

impl<'a> FixedQuery<'a> {
    pub(crate) fn new(point: &'a [BinExt], pairs: &'a [BinExt]) -> Self {
        Self { point, pairs, words: None, slots: None }
    }

    pub(crate) fn literal(&mut self, src: usize, dst: usize, pairs: &[(usize, usize)]) -> BinExt {
        let words = self.words.get_or_insert_with(|| WordEquality::new(self.point));
        let mut sum = BinExt::ZERO;
        for (pi, &(sw, dw)) in pairs.iter().enumerate() {
            sum ^= self.pairs[pi] * (words.get(src + sw) ^ words.get(dst + dw));
        }
        sum
    }

    pub(crate) fn sum(&mut self, src: usize, dst: usize, pairs: &[(usize, usize)]) -> BinExt {
        if self.point.len() >= 3 && slot_list(src, dst, pairs) {
            let slots = self.slots.get_or_insert_with(|| SlotEquality::new(self.point, self.pairs));
            return slots.sum(src, dst, pairs);
        }
        self.literal(src, dst, pairs)
    }
}

#[test]
fn fixed_slot_queries_match_literal_words() {
    let mut t = BinTranscript::new(b"folded-slot-query");
    for bits in [4, 10, 23] {
        for n in [1, 2, 3, 13, 51, 52] {
            let slots = 1usize << (bits - 3);
            let mut pairs: Vec<_> = (0..n).flat_map(|j| {
                (0..5).map(move |i| (8 * ((j / 3) % slots) + i, 8 * ((j + 1) % slots) + i))
            }).collect();
            let mut point = t.challenge_exts(bits);
            let mut tau = t.challenge_exts(9);
            for mode in 0..4 {
                if mode == 1 { point.fill(BinExt::ZERO); tau.fill(BinExt::ZERO); }
                if mode == 2 { point.fill(BinExt::ONE); tau.fill(BinExt::ONE); }
                if mode == 3 { point = t.challenge_exts(bits); tau = t.challenge_exts(9); }
                let pair_eq = eq_table(&tau);
                let mut q = FixedQuery::new(&point, &pair_eq);
                assert_eq!(q.sum(0, 0, &pairs), q.literal(0, 0, &pairs));
                assert_eq!(q.slots.is_some(), (2..=51).contains(&n));
                // A malformed final limb must send the entire rule to
                // the literal path, even after a long aligned prefix.
                pairs.last_mut().unwrap().1 ^= 1;
                assert!(!slot_list(0, 0, &pairs));
                assert_eq!(q.sum(0, 0, &pairs), q.literal(0, 0, &pairs));
                pairs.last_mut().unwrap().1 ^= 1;
                assert_eq!(q.sum(1, 2, &pairs), q.literal(1, 2, &pairs));
            }
        }
    }
}

#[test]
fn fixed_address_queries_match_strided_sums() {
    let mut t = BinTranscript::new(b"one-link");
    for bits in [0, 5, 16, 23] {
        let mut rho = t.challenge_exts(bits);
        let mut lane = t.challenge_exts(12);
        for case in 0..3 {
            if case == 1 { rho.fill(BinExt::ONE); lane.fill(BinExt::ZERO); }
            if case == 2 { rho.fill(BinExt::ZERO); lane[0] = BinExt::ONE; }
            let factored = WordEquality::new(&rho);
            for idx in [0, (1 << bits) / 2, (1 << bits) - 1] {
                for stride in [0, bits.min(6)] {
                    assert_eq!(eq_at_index(&lane, 0) * factored.get(idx),
                        eval_strided_word_sum(&lane, &rho, idx, stride, 1));
                }
            }
        }
    }
}

/// Segment selector product `eq(rho[seg.vars..], seg.offset >> seg.vars)`.
#[inline]
fn seg_selector_eq(layout: &Layout, seg: SegId, rho: &[BinExt]) -> BinExt {
    let s = layout.segment(seg);
    eq_at_index(&rho[s.vars..], s.offset >> s.vars)
}

impl CoProver for UnifiedStepCo<'_> {
    type Proof = UnifiedStepProof;
    type Error = UnifiedError;

    fn prove(
        &self,
        table: &Bits<'_>,
        _rng: &mut XofRng,
        t: &mut BinTranscript,
    ) -> Result<(UnifiedStepProof, Vec<Claim>), UnifiedError> {
        self.prove_tx(table, &mut Tx::plain(t))
    }
}

impl CoVerifier for UnifiedStepCo<'_> {
    type Proof = UnifiedStepProof;
    type Error = UnifiedError;

    fn verify(
        &self,
        layout: &Layout,
        proof: &UnifiedStepProof,
        t: &mut BinTranscript,
    ) -> Result<Vec<Claim>, UnifiedError> {
        self.verify_with(layout, proof, &mut Plain, t)
    }
}

impl UnifiedStepProof {
    /// Every field element of the proof in the order the prover sends it: the outer rounds, the
    /// word and extension finals, the FFT argument, the inner rounds and the table value. `None`
    /// for a proof with a BinExtShout or RingFrob part, which have only the transparent wire.
    pub fn to_fields(&self) -> Option<Vec<BinExt>> {
        if self.bshout.is_some() || self.ring_frob.is_some() {
            return None;
        }
        let mut out = Vec::new();
        self.outer.iter().for_each(|m| out.extend_from_slice(m));
        self.word_finals.iter().chain(&self.be_finals).for_each(|f| out.extend_from_slice(f));
        if let Some(fg) = &self.fft_gkr {
            out.push(fg.cw_val);
            for l in &fg.layers {
                l.rounds.iter().for_each(|r| out.extend_from_slice(r));
                out.extend_from_slice(&l.finals);
            }
        }
        self.inner.iter().for_each(|r| out.extend_from_slice(r));
        out.push(self.table_val);
        Some(out)
    }
}

impl UnifiedStepSpec {
    /// The shape of a hiding run on `layout`: the field elements the prover sends and one product
    /// of hidden values per outer region. `None` when the spec has a BinExtShout or RingFrob part,
    /// which have no hiding implementation.
    pub fn hidden_shape(&self, layout: &Layout) -> Option<HiddenShape> {
        if self.bshout.is_some() || self.ring_frob.is_some() {
            return None;
        }
        let regions = self.word_regions.len() + self.binext_regions.len();
        let outer = if regions > 0 { 3 * self.max_outer_vars() } else { 0 };
        let fft = self.fft_gkr.as_ref().map_or(0, Radix4FftGkrSpec::sends);
        Some(HiddenShape { sends: outer + 3 * regions + fft + 2 * layout.bit_vars() + 1, products: regions })
    }

    /// The proof whose [`UnifiedStepProof::to_fields`] is `fields`, its structure read from this
    /// spec; `None` unless the length is exactly [`Self::hidden_shape`]'s.
    pub fn proof_from_fields(&self, layout: &Layout, fields: &[BinExt]) -> Option<UnifiedStepProof> {
        if self.hidden_shape(layout)?.sends != fields.len() {
            return None;
        }
        let mut rest = fields;
        let mut take = |n: usize| {
            let (head, tail) = rest.split_at(n);
            rest = tail;
            head
        };
        let regions = self.word_regions.len() + self.binext_regions.len();
        let outer_rounds = if regions > 0 { self.max_outer_vars() } else { 0 };
        let outer = (0..outer_rounds).map(|_| take(3).to_vec()).collect();
        let mut triple = || -> [BinExt; 3] { take(3).try_into().expect("three") };
        let word_finals = (0..self.word_regions.len()).map(|_| triple()).collect();
        let be_finals = (0..self.binext_regions.len()).map(|_| triple()).collect();
        let fft_gkr = self.fft_gkr.as_ref().map(|fg| {
            let cw_val = take(1)[0];
            let layers = (0..fg.num_layers())
                .map(|l| crate::fft_gkr::Radix4FftLayerProof {
                    rounds: (0..fg.d_final() - 2 * l - 2).map(|_| take(4).try_into().expect("four")).collect(),
                    finals: take(4).try_into().expect("four"),
                })
                .collect();
            Radix4FftGkrProof { cw_val, layers }
        });
        let inner = (0..layout.bit_vars()).map(|_| take(2).try_into().expect("two")).collect();
        let table_val = take(1)[0];
        Some(UnifiedStepProof { outer, word_finals, be_finals, bshout: None, ring_frob: None, fft_gkr, inner, table_val })
    }
}

/// [`UnifiedStepCo`] in `dsig_slab::hidden`'s mode, on the same prover and verifier as the
/// transparent traits above: every message goes through the channel and the verifier computes
/// on the mode's values. The payload is the sent field elements in send order
/// ([`UnifiedStepProof::to_fields`]), read back by [`UnifiedStepSpec::proof_from_fields`]. A
/// spec with a BinExtShout or RingFrob part, and prior claims (public only in a transparent
/// run; a hiding run leaves every claim to the slab's batch), are refused in the hiding mode.
impl Coprocessor for UnifiedStepCo<'_> {
    type Proof = FieldPayload;
    type Error = UnifiedError;

    fn hidden_shape(&self, layout: &Layout) -> HiddenShape {
        self.spec.hidden_shape(layout).unwrap_or(HiddenShape { sends: 0, products: 0 })
    }

    fn prove_in(&self, table: &Bits<'_>, _rng: &mut XofRng, tx: &mut Tx<'_>) -> Result<(FieldPayload, Vec<Claim>), UnifiedError> {
        self.spec.hidden_shape(table.layout).ok_or(UnifiedError::Shape)?;
        let (proof, claims) = self.prove_tx(table, tx)?;
        Ok((FieldPayload::new(proof.to_fields().ok_or(UnifiedError::Shape)?), claims))
    }

    fn verify_in<A: Algebra>(
        &self,
        layout: &Layout,
        proof: &FieldPayload,
        a: &mut A,
        t: &mut BinTranscript,
    ) -> Result<Vec<(Vec<BinExt>, A::V)>, UnifiedError> {
        let proof = self.spec.proof_from_fields(layout, proof.as_slice()).ok_or(UnifiedError::Shape)?;
        self.verify_with(layout, &proof, a, t)
    }
}

/// What [`UnifiedStepCo`] sent before its table sum-check and what the weights of that
/// sum-check are made from: the proof so far, the outer point and each argument's obligation.
struct PrefixMessages {
    proof: UnifiedStepProof,
    r_outer: Vec<BinExt>,
    bshout: Option<crate::bshout::BinExtShoutObligation>,
    ring_frob: Option<crate::ring_frob_gkr::RingFrobGkrObligation>,
    fft_gkr: Option<crate::fft_gkr::Radix4FftGkrObligation>,
}

/// `(Y^{2^f})^k` for `k < 5`.
pub(crate) fn frob_y_powers(f: usize) -> [BinExt; 5] {
    let mut y = BinExt::Y;
    for _ in 0..f {
        y = y.square();
    }
    let mut powers = [BinExt::ONE; 5];
    for k in 1..5 {
        powers[k] = powers[k - 1] * y;
    }
    powers
}

/// Add `coeff * (X^j)^{2^f}` at bit `j` of `word` for every `(word, f, coeff)`. The words of
/// one `f` share their 64 bit weights.
pub(crate) fn add_frob_words(w_table: &mut (impl WeightSink + ?Sized), mut entries: Vec<(usize, u16, BinExt)>) {
    entries.sort_unstable_by_key(|&(_, f, _)| f);
    let mut rest = entries.as_slice();
    while let Some(&(_, f, _)) = rest.first() {
        let (run, tail) = rest.split_at(rest.iter().position(|e| e.1 != f).unwrap_or(rest.len()));
        let mut bits = [BinExt::ZERO; 64];
        expand_gf64_frob_weights(&mut bits, f, BinExt::ONE);
        w_table.add_word_product(&bits, |add| {
            for &(word, _, coeff) in run {
                add(&[word], coeff);
            }
        });
        rest = tail;
    }
}

impl<'a> UnifiedStepCo<'a> {
    /// Prove in the mode of `tx`. The proof carries the values as sent; the claim carries the
    /// table's true value. The messages before the table sum-check are sent once. Their weights
    /// are added once: projected onto the table's low six variables for the first six inner
    /// rounds and recorded, then the record is bound at those rounds' point.
    fn prove_tx(&self, table: &Bits<'_>, tx: &mut Tx<'_>) -> Result<(UnifiedStepProof, Vec<Claim>), UnifiedError> {
        assert_eq!(table.words.len()*64,1usize<<table.layout.bit_vars());
        if dsig_slab::slab::trace_enabled() {
            self.spec.trace_families(table.layout);
        }
        let mut phase = dsig_slab::slab::PhaseTimer::start();
        let sent = self.prove_messages(table, tx)?;
        phase.lap("uni/messages");
        let mut cross = crate::weight_sink::Cross::new(table.words);
        let mut recorded = crate::weight_sink::Recorded::default();
        self.add_weights(table.layout, &sent, &mut |n| tx.draw_challenges(n), &mut crate::weight_sink::Tee::new(&mut cross, &mut recorded));
        let (rounds, point) = cross.rounds(LABEL_UNI_INNER, tx);
        phase.lap("uni/weights projected, six rounds");
        // One weight per word of the table (80 MiB at 2^27 bits), mostly zero: the recorded weights
        // bound at the six rounds' point, kept as streams and points, and written whole only where
        // the rounds run (VRAM or an arena buffer).
        let weights = recorded.bind(&point, table.words.len());
        phase.lap("uni/weights bound");
        let (inner, rho, table_val) = crate::weight_sink::finish(
            weights, table.words, LABEL_UNI_INNER, tx, rounds, point,
        );
        phase.lap("uni/remaining rounds");
        let mut proof = sent.proof;
        proof.inner = inner;
        proof.table_val = tx.send(LABEL_UNI_VAL, &[table_val])[0];
        Ok((proof, vec![(rho, table_val)]))
    }

    /// Verify in the mode of `a`; the claim's value is the mode's.
    fn verify_with<A: Algebra>(
        &self,
        layout: &Layout,
        proof: &UnifiedStepProof,
        a: &mut A,
        t: &mut BinTranscript,
    ) -> Result<Vec<(Vec<BinExt>, A::V)>, UnifiedError> {
        let (target, weight) = self.verify_prefix_in(layout, proof, a, t)?;
        // 4. Verify single whole-table inner sumcheck.
        let (rho, f_inner) = dsig_slab::hidden::verify_quad_rounds(a, t, LABEL_UNI_INNER, target, &proof.inner, layout.bit_vars())
            .ok_or(UnifiedError::Shape)?;
        let table_val = a.recv(t, LABEL_UNI_VAL, &[proof.table_val]).pop().ok_or(UnifiedError::Shape)?;
        let mut phase = dsig_slab::slab::PhaseTimer::start();
        let w = weight(&rho);
        phase.lap("uni/verify: linear query at the inner sumcheck point");
        if !a.zero(f_inner + table_val.clone() * w) {
            return Err(UnifiedError::InnerFinal);
        }
        Ok(vec![(rho, table_val)])
    }

    /// Stop before the linear table sumcheck: send the messages, then add their weights
    /// from the transcript's draws.
    #[cfg(test)]
    pub(crate) fn prove_prefix_into(
        &self, table: &Bits<'_>, tx: &mut Tx<'_>, w_table: &mut (impl WeightSink + ?Sized),
    ) -> Result<UnifiedStepProof, UnifiedError> {
        let sent = self.prove_messages(table, tx)?;
        self.add_weights(table.layout, &sent, &mut |n| tx.draw_challenges(n), w_table);
        Ok(sent.proof)
    }

    /// Everything the prover sends before the linear table sumcheck: the outer zero-check with
    /// its finals and the lookup, Frobenius and FFT arguments.
    fn prove_messages(&self, table: &Bits<'_>, tx: &mut Tx<'_>) -> Result<PrefixMessages, UnifiedError> {
        let layout = table.layout;
        let mut phase = dsig_slab::slab::PhaseTimer::start();
        self.bind_header_in(layout, tx)?;

        // 1. Merged ragged degree-3 outer sumcheck covering ALL word_regions and binext_regions!
        let k_w = self.spec.word_regions.len();
        let k_be = self.spec.binext_regions.len();
        let k_total = k_w + k_be;
        let w_max = self.spec.max_outer_vars();

        let (outer, r_outer, word_finals, be_finals) = if k_total > 0 {
            let tau = tx.draw_challenges(w_max);
            let alpha = tx.draw_challenge();
            // Prepare bit-packed word regions (`wm >= 6`) and BinExt regions (`wm >= 0`), each
            // region a task of the pool.
            let packed_w = par::map_range(k_w, 1, |m| {
                let reg = &self.spec.word_regions[m];
                let rv = reg.row_vars();
                let lv = reg.lane_vars;
                let n_words = 1usize << (rv + lv);
                let seg_words = table.segment(reg.seg);
                let mut aw = vec![0u64; n_words];
                let mut bw = vec![0u64; n_words];
                let mut cw = vec![0u64; n_words];
                for (i, row) in reg.rows.iter().enumerate() {
                    let b_cross_sw = row.b_cross.map(|bc| (bc, table.segment(bc.seg)));
                    for l in row.active_start..row.active_start + row.active_count {
                        let idx = (l << rv) | i;
                        aw[idx] = StructWordRegion::eval_lin(&row.a, seg_words, reg.word_vars, l);
                        let mut vb = StructWordRegion::eval_lin(&row.b, seg_words, reg.word_vars, l);
                        if let Some((bc, b_sw)) = b_cross_sw {
                            let bl = bc.lane_base + (l - row.active_start);
                            vb ^= bc.op.apply(b_sw[(bl << bc.word_vars) | (bc.word_idx as usize)]);
                        }
                        bw[idx] = vb;
                        cw[idx] = StructWordRegion::eval_lin(&row.c, seg_words, reg.word_vars, l);
                    }
                }
                [aw, bw, cw]
            });
            phase.lap("uni/messages/row values: word regions");

            let active_be = par::map_range(k_be, 1, |m| {
                let reg = &self.spec.binext_regions[m];
                let rv = reg.row_vars();
                let lv = reg.lane_vars;
                let wm = rv + lv;
                let seg_words = table.segment(reg.seg);
                let size = 1usize << wm;
                let mut a = vec![BinExt::ZERO; size];
                let mut b = vec![BinExt::ZERO; size];
                let mut c = vec![BinExt::ZERO; size];
                for (i, row) in reg.rows.iter().enumerate() {
                    for l in row.active_start..row.active_start + row.active_count {
                        let idx = (l << rv) | i;
                        a[idx] = RowBinExtRegion::eval_lin_words(&row.a, seg_words, reg.slot_vars, l);
                        b[idx] = RowBinExtRegion::eval_lin_words(&row.b, seg_words, reg.slot_vars, l);
                        c[idx] = RowBinExtRegion::eval_lin_words(&row.c, seg_words, reg.slot_vars, l);
                    }
                }
                [a, b, c]
            });

            phase.lap("uni/messages/row values: binext regions");
            let (rounds, point, mut word_finals) =
                dsig_slab::word_ops::prove_mixed_zerocheck_in(&tau, alpha, packed_w, active_be, LABEL_UNI_OUTER, tx);
            phase.lap("uni/messages/outer zero-check");
            let be_finals = word_finals.split_off(k_w);
            let mut send = |label: &[u8], fins: Vec<[BinExt; 3]>| -> Vec<[BinExt; 3]> {
                fins.iter().map(|fin| {
                    let s = tx.send(label, fin);
                    [s[0], s[1], s[2]]
                }).collect()
            };
            let word_finals = send(LABEL_UNI_W_FINALS, word_finals);
            let be_finals = send(LABEL_UNI_BE_FINALS, be_finals);
            (rounds, point, word_finals, be_finals)
        } else {
            (Vec::new(), Vec::new(), Vec::new(), Vec::new())
        };

        // 2b. Optional BinExt-native SelfShout sumchecks (folded into single inner sumcheck below!).
        // BinExtShout and RingFrob have only the transparent implementation.
        let bshout_res = match &self.spec.bshout {
            Some(bs) => Some(bs.prove(layout, table.words, tx.transparent().ok_or(UnifiedError::Shape)?)),
            None => None,
        };
        // 2c. Optional RingFrob 5-layer binary-tree GKR (folded into single inner sumcheck below!).
        let rf_res = match &self.spec.ring_frob {
            Some(rf) => Some(rf.prove(layout, table.words, tx.transparent().ok_or(UnifiedError::Shape)?)),
            None => None,
        };
        // 2d. Optional Radix-4 Additive FFT GKR (folded into single inner sumcheck below!).
        let fft_res = self.spec.fft_gkr.as_ref().map(|fg| fg.prove_in(layout, table.words, tx));

        let (bshout_proof, bshout) = bshout_res.unzip();
        let (ring_frob_proof, ring_frob) = rf_res.unzip();
        let (fft_gkr_proof, fft_gkr) = fft_res.unzip();
        Ok(PrefixMessages {
            proof: UnifiedStepProof {
                outer, word_finals, be_finals,
                bshout: bshout_proof,
                ring_frob: ring_frob_proof,
                fft_gkr: fft_gkr_proof,
                inner: Vec::new(),
                table_val: BinExt::ZERO,
            },
            r_outer,
            bshout,
            ring_frob,
            fft_gkr,
        })
    }

    /// Add the weights of the table sum-check that `sent` leaves to it, scaled by the powers of
    /// the batching challenge. `draw` gives the challenges in the order
    /// [`Self::linear_query`] reads them; given the same draws it adds the same weights.
    fn add_weights(
        &self,
        layout: &Layout,
        sent: &PrefixMessages,
        draw: &mut dyn FnMut(usize) -> Vec<BinExt>,
        w_table: &mut (impl WeightSink + ?Sized),
    ) {
        let k_w = self.spec.word_regions.len();
        let k_be = self.spec.binext_regions.len();
        let r_outer = &sent.r_outer;

        // 3. Draw inner batching & sub-protocol challenges.
        let alpha_in = draw(1)[0];
        let mut a_cur = BinExt::ONE;
        let mut next_a = || {
            let v = a_cur;
            a_cur *= alpha_in;
            v
        };

        debug_assert_eq!(w_table.len(), 1usize << layout.bit_vars());
        let mut phase = dsig_slab::slab::PhaseTimer::start();

        // 3a. Prior claims folded directly into `w_table`.
        for (z, _) in self.prior_claims {
            w_table.add_eq(z, next_a());
        }

        phase.lap("uni/weights: prior claims");

        // 3b. Word regions inner weights (shared `gamma_w` across disjoint word regions!).
        // A term adds `coeff * eq(r_j, dst)` at bit `src(dst)` of one word per lane, so the terms
        // of one operation share its 64 bit weights and each lane emits a word and a coefficient.
        if k_w > 0 {
            let gamma = draw(1)[0];
            let g2 = gamma.square();
            let eq_r_j = eq_table(&r_outer[..BIT_VARS]);
            let scales: Vec<BinExt> = self.spec.word_regions.iter().map(|_| next_a()).collect();
            let mut ops: Vec<ShiftOp> = Vec::new();
            for reg in &self.spec.word_regions {
                for row in &reg.rows {
                    let terms = [&row.a, &row.b, &row.c].into_iter().flat_map(|lin| lin.terms.iter().map(|t| t.op));
                    for op in terms.chain(row.b_cross.map(|bc| bc.op)) {
                        if !ops.contains(&op) {
                            ops.push(op);
                        }
                    }
                }
            }
            // Per region: the row coefficients and the lane table, shared by every operation.
            let mut regions: Vec<_> = self.spec.word_regions.iter().zip(&scales).map(|(reg, &sc)| {
                let rv = reg.row_vars();
                let mut eq_r_i = eq_prefix(&r_outer[BIT_VARS..BIT_VARS + rv], reg.rows.len());
                for e in &mut eq_r_i {
                    *e *= sc;
                }
                let r_lane = &r_outer[BIT_VARS + rv..BIT_VARS + rv + reg.lane_vars];
                (eq_r_i, eq_table(r_lane), RangeSums::new(r_lane))
            }).collect();
            let side_g = [BinExt::ONE, gamma, g2];
            for op in ops {
                let mut bits = [BinExt::ZERO; 64];
                for dst_bit in 0..64 {
                    if let Some(src_bit) = op.src_bit(dst_bit) {
                        bits[src_bit] ^= eq_r_j[dst_bit];
                    }
                }
                w_table.add_word_product(&bits, |add| {
                    for (reg, (eq_r_i, eq_r_lane, ranges)) in self.spec.word_regions.iter().zip(&mut regions) {
                        let seg_word_start = layout.segment(reg.seg).offset >> BIT_VARS;
                        for (i, row) in reg.rows.iter().enumerate() {
                            let ei = eq_r_i[i];
                            if ei == BinExt::ZERO || row.active_count == 0 {
                                continue;
                            }
                            let lanes = row.active_start..row.active_start + row.active_count;
                            for (side, lin) in [&row.a, &row.b, &row.c].iter().enumerate() {
                                if !lin.terms.iter().any(|t| t.op == op) {
                                    continue;
                                }
                                let eg = ei * side_g[side];
                                for term in lin.terms.iter().filter(|t| t.op == op) {
                                    match term.lane_ref {
                                        LaneRef::Fixed(fl) => {
                                            let coeff = eg * ranges.get(row.active_start, row.active_count);
                                            add(&[seg_word_start + (((fl as usize) << reg.word_vars) | (term.word_idx as usize))], coeff);
                                        }
                                        _ => {
                                            for l in lanes.clone() {
                                                let dst_l = term.lane_ref.resolve(l);
                                                add(&[seg_word_start + ((dst_l << reg.word_vars) | (term.word_idx as usize))], eg * eq_r_lane[l]);
                                            }
                                        }
                                    }
                                }
                            }
                            if let Some(bc) = row.b_cross.filter(|bc| bc.op == op) {
                                let eg = ei * gamma;
                                let bc_word_start = layout.segment(bc.seg).offset >> BIT_VARS;
                                for l in lanes.clone() {
                                    let bl = bc.lane_base + (l - row.active_start);
                                    add(&[bc_word_start + ((bl << bc.word_vars) | (bc.word_idx as usize))], eg * eq_r_lane[l]);
                                }
                            }
                        }
                    }
                });
            }
        }

        phase.lap("uni/weights: word regions");

        // 3c. BinExt regions inner weights (shared `gamma_be` & shared canonical tail point!).
        if k_be > 0 {
            let gamma = draw(1)[0];
            let g2 = gamma.square();
            let g3 = g2 * gamma;
            let max_sv = self.spec.binext_regions.iter().map(|r| r.slot_vars).max().unwrap_or(0);
            let max_lv = self.spec.binext_regions.iter().map(|r| r.lane_vars).max().unwrap_or(0);
            let tau_tail_bit = draw(SLOT_BIT_VARS);
            let tau_tail_slot_all = draw(max_sv);
            let tau_tail_lane_all = draw(max_lv);
            let tail_bits: [BinExt; 64] = eq_table(&tau_tail_bit[..BIT_VARS]).try_into().expect("six variables");
            let tail_words = eq_table(&tau_tail_bit[BIT_VARS..]);
            let tail_grid: Vec<(usize, BinExt)> = ((BINEXT_BITS >> BIT_VARS)..tail_words.len()).map(|b| (b, tail_words[b])).collect();
            let mut x_basis = [BinExt::ZERO; 64];
            expand_gf64_frob_weights(&mut x_basis, 0, BinExt::ONE);
            let mut y = BinExt::ONE;
            let y_powers: Vec<(usize, BinExt)> = (0..BINEXT_BITS >> BIT_VARS).map(|k| {
                let v = (k, y);
                y = y.mul_y();
                v
            }).collect();
            // `(word, f, coeff)`: `coeff * (X^j)^{2^f}` at bit `j` of `word`, over all regions.
            let mut frob_words: Vec<(usize, u16, BinExt)> = Vec::new();

            for reg in &self.spec.binext_regions {
                let sc = next_a();
                let tau_tail_slot = &tau_tail_slot_all[..reg.slot_vars];
                let tau_tail_lane = &tau_tail_lane_all[..reg.lane_vars];

                let rv = reg.row_vars();
                let r_i = &r_outer[..rv];
                let r_lane = &r_outer[rv..rv + reg.lane_vars];
                let eq_r_i = eq_prefix(r_i, reg.rows.len());
                let eq_r_lane = eq_table(r_lane);
                let seg_bit_start = layout.segment(reg.seg).offset;

                let n_lanes = reg.num_lanes();
                let n_slots = reg.num_slots();

                let mut slot_id = vec![BinExt::ZERO; n_lanes * n_slots];
                let mut frob_acc: Vec<(usize, u16, BinExt)> = Vec::new();
                let mut gf64_acc: Vec<(usize, u8, u16, BinExt)> = Vec::new();
                let mut ranges = RangeSums::new(r_lane);
                for (i, row) in reg.rows.iter().enumerate() {
                    let ei = sc * eq_r_i[i];
                    if ei == BinExt::ZERO || row.active_count == 0 {
                        continue;
                    }
                    let side_g = [BinExt::ONE, gamma, g2];
                    for (side, lin) in [&row.a, &row.b, &row.c].iter().enumerate() {
                        if lin.terms.is_empty() {
                            continue;
                        }
                        let eg = ei * side_g[side];
                        for &term in &lin.terms {
                            match term.lane_ref {
                                LaneRef::Fixed(fl) => {
                                    let coeff = eg * ranges.get(row.active_start, row.active_count);
                                    let dst = ((fl as usize) << reg.slot_vars) | (term.slot as usize);
                                    match term.gf64_word {
                                        None if term.frob == 0 => slot_id[dst] ^= coeff,
                                        None => frob_acc.push((dst, term.frob, coeff)),
                                        Some(w) => gf64_acc.push((dst, w, term.frob % 64, coeff)),
                                    }
                                }
                                _ => {
                                    for l in row.active_start..row.active_start + row.active_count {
                                        let coeff = eg * eq_r_lane[l];
                                        let dst_l = term.lane_ref.resolve(l);
                                        let dst = (dst_l << reg.slot_vars) | (term.slot as usize);
                                        match term.gf64_word {
                                            None if term.frob == 0 => slot_id[dst] ^= coeff,
                                            None => frob_acc.push((dst, term.frob, coeff)),
                                            Some(w) => gf64_acc.push((dst, w, term.frob % 64, coeff)),
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
                // A slot's own value weighs bit `64 k + j` by `Y^k X^j`: five words of the X basis.
                let seg_word_start = seg_bit_start >> BIT_VARS;
                let slot_words = 1usize << (SLOT_BIT_VARS - BIT_VARS);
                w_table.add_word_grid(&x_basis, seg_word_start, slot_words, &slot_id, &y_powers);
                // A Frobenius image weighs bit `64 k + j` of its slot by
                // `(Y^{2^f})^k (X^{2^f})^j`: five word terms of the X basis of `f mod 64`.
                frob_acc.sort_unstable_by_key(|&(d, f, _)| (f, d));
                let mut y_pows = (usize::MAX, [BinExt::ONE; 5]);
                let mut idx = 0;
                while idx < frob_acc.len() {
                    let (dst, f, mut coeff) = frob_acc[idx];
                    idx += 1;
                    while idx < frob_acc.len() && frob_acc[idx].0 == dst && frob_acc[idx].1 == f {
                        coeff ^= frob_acc[idx].2;
                        idx += 1;
                    }
                    if coeff != BinExt::ZERO {
                        let f = (f as usize) % BINEXT_BITS;
                        if y_pows.0 != f {
                            y_pows = (f, frob_y_powers(f));
                        }
                        let word = (seg_bit_start + (dst << SLOT_BIT_VARS)) >> BIT_VARS;
                        frob_words.push((word, (f & 63) as u16, coeff));
                        for k in 1..5 {
                            frob_words.push((word + k, (f & 63) as u16, coeff * y_pows.1[k]));
                        }
                    }
                }
                gf64_acc.sort_unstable_by_key(|&(d, w, f, _)| (d, w, f));
                let mut idx = 0;
                while idx < gf64_acc.len() {
                    let (dst, w, f, mut coeff) = gf64_acc[idx];
                    idx += 1;
                    while idx < gf64_acc.len()
                        && gf64_acc[idx].0 == dst
                        && gf64_acc[idx].1 == w
                        && gf64_acc[idx].2 == f
                    {
                        coeff ^= gf64_acc[idx].3;
                        idx += 1;
                    }
                    if coeff != BinExt::ZERO {
                        let word = (seg_bit_start + (dst << SLOT_BIT_VARS) + ((w as usize) << BIT_VARS)) >> BIT_VARS;
                        frob_words.push((word, f % 64, coeff));
                    }
                }

                let eq_ts = eq_table(tau_tail_slot);
                let eq_tl = eq_table(tau_tail_lane);
                let (t_start, t_end) = reg.tail_lane_range();
                // Canonical extension tails consist of three complete words, each slot's weighed
                // by its lane's and its own equality factor. The low six coordinates are shared.
                let lane_factors: Vec<BinExt> = (0..n_lanes).map(|l| {
                    if (t_start..t_end).contains(&l) { sc * g3 * eq_tl[l] } else { BinExt::ZERO }
                }).collect();
                let tail_rows = par::fill_vec(n_lanes * n_slots, BinExt::ZERO, 1 << 12, |off, part| {
                    for (i, row) in part.iter_mut().enumerate() {
                        let (l, s) = ((off + i) >> reg.slot_vars, (off + i) & (n_slots - 1));
                        if !reg.is_packed_gf64_slot(s) {
                            *row = lane_factors[l] * eq_ts[s];
                        }
                    }
                });
                w_table.add_word_grid(&tail_bits, seg_bit_start >> BIT_VARS, 1 << (SLOT_BIT_VARS - BIT_VARS), &tail_rows, &tail_grid);
            }
            add_frob_words(w_table, frob_words);
        }

        phase.lap("uni/weights: binext regions");

        // 3d. Link ranges, link triples, and dynamic public statement word pins (shared `tau_r, tau_l, tau_p`!).
        let sc_link = next_a();
        let (r_vars, l_vars, p_vars) = self.spec.link_dims();
        let tau_b = draw(BIT_VARS);
        let tau_r = draw(r_vars);
        let tau_l = draw(l_vars);
        let tau_p = draw(p_vars);
        let beta_t = draw(1)[0];
        let beta_f = draw(1)[0];

        let eq_tb = eq_table(&tau_b);
        let eq_tr = eq_table(&tau_r);
        let eq_tl = eq_table(&tau_l);
        let eq_tp = eq_table(&tau_p);

        // Stream link coefficients straight into the current six-bit
        // projection instead of allocating another table-wide vector.
        w_table.add_word_product(&eq_tb, |add| {
            for (ri, r) in self.spec.link_ranges.iter().enumerate() {
                let er = sc_link * eq_tr[ri];
                if er == BinExt::ZERO || r.count == 0 {
                    continue;
                }
                let s_start = layout.word_range(r.src_seg).start + r.src_word_base;
                let d_start = layout.word_range(r.dst_seg).start + r.dst_word_base;
                for l in 0..r.count {
                    let erl = er * eq_tl[l];
                    let s_off = s_start + (l << r.src_stride_log);
                    let d_off = d_start + (l << r.dst_stride_log);
                    for (pi, &(sw, dw)) in r.word_pairs.iter().enumerate() {
                        let wt = erl * eq_tp[pi];
                        add(&[s_off + sw, d_off + dw], wt);
                    }
                }
            }
            for (ti, r) in self.spec.link_triples.iter().enumerate() {
                let et = sc_link * beta_t * eq_tr[ti];
                if et == BinExt::ZERO || r.count == 0 {
                    continue;
                }
                let a_start = layout.word_range(r.a_seg).start + r.a_word_base;
                let b_start = layout.word_range(r.b_seg).start + r.b_word_base;
                let c_start = layout.word_range(r.c_seg).start + r.c_word_base;
                for l in 0..r.count {
                    let etl = et * eq_tl[l];
                    let a_off = a_start + (l << r.a_stride_log);
                    let b_off = b_start + (l << r.b_stride_log);
                    let c_off = c_start + (l << r.c_stride_log);
                    for (pi, &(aw, bw, cw)) in r.word_triples.iter().enumerate() {
                        let wt = etl * eq_tp[pi];
                        add(&[a_off + aw, b_off + bw, c_off + cw], wt);
                    }
                }
            }
        });
        w_table.add_gf64_product(|add| {
            for (fi, &wp) in self.spec.dynamic_positions.iter().enumerate() {
                let coeff = sc_link * beta_f * eq_tr[fi];
                if coeff != BinExt::ZERO {
                    add(&[wp], coeff);
                }
            }
        });

        phase.lap("uni/weights: links and dynamic positions");

        // 3e. Optional BinExtShout linear obligations.
        if let (Some(bs), Some(bs_ob)) = (&self.spec.bshout, &sent.bshout) {
            let sc_arena = next_a();
            let sc_val = next_a();
            let sc_ind = next_a();
            bs.accumulate_weights(layout, bs_ob, sc_arena, sc_val, sc_ind, w_table);
        }

        // 3e'. Optional RingFrobGkr linear obligations.
        if let (Some(rf), Some(rf_ob)) = (&self.spec.ring_frob, &sent.ring_frob) {
            let sc_rf = next_a();
            rf.accumulate_weights(layout, rf_ob, sc_rf, w_table);
        }

        // 3e''. Optional Radix4FftGkr linear obligations.
        if let (Some(fg), Some(fg_ob)) = (&self.spec.fft_gkr, &sent.fft_gkr) {
            let sc_cw = next_a();
            let sc_coeffs = next_a();
            fg.accumulate_weights(layout, fg_ob, sc_cw, sc_coeffs, w_table);
        }

        // 3f. Optional BinTranscript word-duplex identity.
        if let Some(ts) = &self.spec.transcript {
            let sc_tr = next_a();
            let zeta = draw(1)[0];
            let eta = draw(1)[0];
            ts.accumulate_weights(layout, sc_tr, zeta, eta, w_table);
        }

        // 3g. Optional SqueezeCheckSpec polynomial squeeze-stream binding (homogeneous, target += 0).
        if let Some(sq) = &self.spec.squeeze {
            let sc_sq = next_a();
            let zeta_sqz = draw(1)[0];
            sq.accumulate_weights(layout, sc_sq, zeta_sqz, w_table);
        }
        phase.lap("uni/weights: shout, Frobenius, FFT, transcript and squeeze obligations");
    }

    /// Return the public right-hand side and a function evaluating its
    /// weight at the eventual opening point. This is an incomplete decision.
    #[cfg(test)]
    pub(crate) fn verify_prefix<'b>(
        &'b self, layout: &'b Layout, proof: &UnifiedStepProof, t: &mut BinTranscript,
    ) -> Result<(BinExt, impl FnOnce(&[BinExt]) -> BinExt + use<'a, 'b>), UnifiedError> {
        self.verify_prefix_in(layout, proof, &mut Plain, t)
    }

    /// [`Self::verify_prefix`] in the mode of `a`: the right-hand side is a value of the mode.
    /// The hiding mode takes one product of hidden values per outer region (`A B` of its finals).
    pub(crate) fn verify_prefix_in<'b, A: Algebra>(
        &'b self, layout: &'b Layout, proof: &UnifiedStepProof, a: &mut A, t: &mut BinTranscript,
    ) -> Result<(A::V, impl FnOnce(&[BinExt]) -> BinExt + use<'a, 'b, A>), UnifiedError> {
        self.bind_header(layout, t)?;
        let k_w = self.spec.word_regions.len();
        let k_be = self.spec.binext_regions.len();
        let k_total = k_w + k_be;
        if proof.word_finals.len() != k_w || proof.be_finals.len() != k_be {
            return Err(UnifiedError::Shape);
        }

        // 1. Merged ragged outer sumcheck verification.
        let (r_outer, word_finals, be_finals) = if k_total > 0 {
            let w_max = self.spec.max_outer_vars();
            let tau = t.challenge_exts(w_max);
            let alpha = t.challenge_ext();
            let (r_outer, f_outer) =
                dsig_slab::hidden::verify_rounds(a, t, LABEL_UNI_OUTER, A::V::from(BinExt::ZERO), &proof.outer, w_max, 3)
                    .ok_or(UnifiedError::Shape)?;
            let mut recv = |label: &[u8], fins: &[[BinExt; 3]]| -> Option<Vec<[A::V; 3]>> {
                fins.iter().map(|fin| a.recv(t, label, fin).try_into().ok()).collect()
            };
            let word_finals = recv(LABEL_UNI_W_FINALS, &proof.word_finals).ok_or(UnifiedError::Shape)?;
            let be_finals = recv(LABEL_UNI_BE_FINALS, &proof.be_finals).ok_or(UnifiedError::Shape)?;
            let eq_all = eq_eval(&tau, &r_outer);
            let mut suf_1_r = vec![BinExt::ONE; w_max + 1];
            for q in (0..w_max).rev() {
                suf_1_r[q] = suf_1_r[q + 1] * (BinExt::ONE ^ r_outer[q]);
            }
            let mut expected = f_outer;
            let mut ap = BinExt::ONE;
            let regions = self.spec.word_regions.iter().map(StructWordRegion::outer_vars)
                .chain(self.spec.binext_regions.iter().map(RowBinExtRegion::outer_vars));
            for (vars, [va, vb, vc]) in regions.zip(word_finals.iter().chain(&be_finals).cloned()) {
                expected = expected + (a.mul(va, vb) + vc) * (ap * eq_all * suf_1_r[vars]);
                ap *= alpha;
            }
            if !a.zero(expected) {
                return Err(UnifiedError::OuterFinal);
            }
            (r_outer, word_finals, be_finals)
        } else {
            if !proof.outer.is_empty() {
                return Err(UnifiedError::Shape);
            }
            (Vec::new(), Vec::new(), Vec::new())
        };

        // 2b. Optional BinExtShout verification.
        let bshout_ob = match (&self.spec.bshout, &proof.bshout) {
            (Some(bs), Some(bs_proof)) => Some(bs.verify(bs_proof, t).ok_or(UnifiedError::Shape)?),
            (None, None) => None,
            _ => return Err(UnifiedError::Shape),
        };
        // 2c. Optional RingFrobGkr verification.
        let rf_ob = match (&self.spec.ring_frob, &proof.ring_frob) {
            (Some(rf), Some(rf_proof)) => Some(rf.verify(rf_proof, t).ok_or(UnifiedError::Shape)?),
            (None, None) => None,
            _ => return Err(UnifiedError::Shape),
        };
        // 2d. Optional Radix4FftGkr verification.
        let fft_ob = match (&self.spec.fft_gkr, &proof.fft_gkr) {
            (Some(fg), Some(fg_proof)) => Some(fg.verify_in(a, fg_proof, t).ok_or(UnifiedError::Shape)?),
            (None, None) => None,
            _ => return Err(UnifiedError::Shape),
        };

        self.linear_query(layout, Some((&word_finals[..], &be_finals[..])), 0, r_outer, bshout_ob, rf_ob, fft_ob, None, &mut |n| t.challenge_exts(n))
    }

    /// Separate the public linear query from the transcript interpreter.
    /// With finals omitted, the caller reserves the first powers for its
    /// constrained prior claims. Zero scalar obligations then leave only
    /// the public correction and the registered table weight.
    /// The right-hand side is a value of the verifier's mode (`V`): the finals and the FFT
    /// obligation's claims enter it linearly, everything else is public.
    #[allow(clippy::too_many_arguments, clippy::type_complexity)]
    pub(crate) fn linear_query<'b, V: Val>(
        &'b self,
        layout: &'b Layout,
        finals: Option<(&[[V; 3]], &[[V; 3]])>,
        skip_prior: usize,
        r_outer: Vec<BinExt>,
        bshout_ob: Option<crate::bshout::BinExtShoutObligation>,
        rf_ob: Option<crate::ring_frob_gkr::RingFrobGkrObligation>,
        fft_ob: Option<crate::fft_gkr::Radix4FftGkrObligation<V>>,
        // Only the registered, separately decided matrix fold supplies
        // this value. All direct readers evaluate the full expression.
        static_link: Option<BinExt>,
        draw: &mut dyn FnMut(usize) -> Vec<BinExt>,
    ) -> Result<(V, impl FnOnce(&[BinExt]) -> BinExt + use<'a, 'b, V>), UnifiedError> {
        let k_w = self.spec.word_regions.len();
        let k_be = self.spec.binext_regions.len();
        // 3. Draw inner challenges & accumulate scalar target.
        let alpha_in = draw(1)[0];
        let mut a_cur = BinExt::ONE;
        for _ in 0..skip_prior { a_cur *= alpha_in; }
        let mut next_a = || {
            let v = a_cur;
            a_cur *= alpha_in;
            v
        };

        // The public part of the right-hand side; the finals and the FFT claims join it at the end.
        let mut target = BinExt::ZERO;
        let mut hidden = V::from(BinExt::ZERO);

        let mut prior_scales = Vec::with_capacity(self.prior_claims.len());
        for (_, v) in self.prior_claims {
            let sc = next_a();
            target ^= sc * *v;
            prior_scales.push(sc);
        }

        let (word_gamma, word_scales, eq_r_j) = if k_w > 0 {
            let gamma = draw(1)[0];
            let g2 = gamma.square();
            let eq_r_j = eq_table(&r_outer[..BIT_VARS]);
            let mut scales = Vec::with_capacity(k_w);
            for (m, reg) in self.spec.word_regions.iter().enumerate() {
                let sc = next_a();
                let rv = reg.row_vars();
                let r_i = &r_outer[BIT_VARS..BIT_VARS + rv];
                let r_lane = &r_outer[BIT_VARS + rv..BIT_VARS + rv + reg.lane_vars];
                let const_sum = StructuredWordCo::eval_region_const_sum(reg, &eq_r_j, r_i, r_lane, gamma);
                if let Some((word_finals, _)) = finals {
                    let [va, vb, vc] = word_finals[m].clone();
                    hidden = hidden + (va + vb * gamma + vc * g2) * sc;
                }
                target ^= sc * const_sum;
                scales.push(sc);
            }
            (Some(gamma), scales, eq_r_j)
        } else {
            (None, Vec::new(), Vec::new())
        };

        let (be_gamma, shared_tail, be_scales) = if k_be > 0 {
            let gamma = draw(1)[0];
            let g2 = gamma.square();
            let max_sv = self.spec.binext_regions.iter().map(|r| r.slot_vars).max().unwrap_or(0);
            let max_lv = self.spec.binext_regions.iter().map(|r| r.lane_vars).max().unwrap_or(0);
            let tail = (draw(SLOT_BIT_VARS), draw(max_sv), draw(max_lv));
            let mut scales = Vec::with_capacity(k_be);
            for (m, reg) in self.spec.binext_regions.iter().enumerate() {
                let sc = next_a();
                let rv = reg.row_vars();
                let r_i = &r_outer[..rv];
                let r_lane = &r_outer[rv..rv + reg.lane_vars];
                let const_sum = RowSimdBinExtCo::eval_region_const_sum(reg, r_i, r_lane, gamma);
                if let Some((_, be_finals)) = finals {
                    let [va, vb, vc] = be_finals[m].clone();
                    hidden = hidden + (va + vb * gamma + vc * g2) * sc;
                }
                target ^= sc * const_sum;
                scales.push(sc);
            }
            (Some(gamma), Some(tail), scales)
        } else {
            (None, None, Vec::new())
        };

        let sc_link = next_a();
        let (r_vars, l_vars, p_vars) = self.spec.link_dims();
        let tau_b = draw(BIT_VARS);
        let tau_r = draw(r_vars);
        let tau_l = draw(l_vars);
        let tau_p = draw(p_vars);
        let beta_t = draw(1)[0];
        let beta_f = draw(1)[0];

        let eq_tr = eq_table(&tau_r);
        let mut dyn_sum = BinExt::ZERO;
        for (fi, &val) in self.dynamic_values.iter().enumerate() {
            dyn_sum ^= eq_tr[fi].mul_gf64(GF2_64(val));
        }
        target ^= (sc_link * beta_f) * dyn_sum;

        let bshout_scales = if let Some(ob) = &bshout_ob {
            let sc_arena = next_a();
            let sc_val = next_a();
            let sc_ind = next_a();
            target ^= (sc_arena * ob.t_val) ^ (sc_val * ob.read) ^ (sc_ind * ob.ind_target);
            Some((sc_arena, sc_val, sc_ind))
        } else {
            None
        };

        let rf_scale = if let Some(ob) = &rf_ob {
            let sc_rf = next_a();
            target ^= sc_rf * ob.linear_target;
            Some(sc_rf)
        } else {
            None
        };

        let fft_scales = if let Some(ob) = &fft_ob {
            let sc_cw = next_a();
            let sc_coeffs = next_a();
            hidden = hidden + ob.cw_val.clone() * sc_cw + ob.coeffs_val.clone() * sc_coeffs;
            Some((sc_cw, sc_coeffs))
        } else {
            None
        };

        let tr_params = if let Some(ts) = &self.spec.transcript {
            let sc_tr = next_a();
            let zeta = draw(1)[0];
            let eta = draw(1)[0];
            target ^= sc_tr * ts.eval_public_target(zeta, eta);
            Some((sc_tr, zeta, eta))
        } else {
            None
        };

        let sq_params = if self.spec.squeeze.is_some() {
            let sc_sq = next_a();
            let zeta_sqz = draw(1)[0];
            Some((sc_sq, zeta_sqz))
        } else {
            None
        };

        Ok((hidden + V::from(target), move |rho: &[BinExt]| {
            // 5. Evaluate total analytical weight `W_total(rho)`.
            let mut w_total = BinExt::ZERO;

            for ((z, _), &sc) in self.prior_claims.iter().zip(&prior_scales) {
                w_total ^= sc * eq_eval(z, rho);
            }

            if let Some(gamma) = word_gamma {
                for (reg, &sc) in self.spec.word_regions.iter().zip(&word_scales) {
                    let rv = reg.row_vars();
                    let r_i = &r_outer[BIT_VARS..BIT_VARS + rv];
                    let r_lane = &r_outer[BIT_VARS + rv..BIT_VARS + rv + reg.lane_vars];
                    let seg_w = StructuredWordCo::eval_region_weight(reg, &eq_r_j, r_i, r_lane, &rho[..reg.segment_vars()], gamma);
                    w_total ^= sc * seg_selector_eq(layout, reg.seg, rho) * seg_w;
                    if reg.rows.iter().any(|r| r.b_cross.is_some()) {
                        let eq_r_i = eq_prefix(r_i, reg.rows.len());
                        let eq_rho_j = eq_table(&rho[..BIT_VARS]);
                        for (i, row) in reg.rows.iter().enumerate() {
                            if let Some(bc) = row.b_cross {
                                if row.active_count == 0 {
                                    continue;
                                }
                                let bc_sel = seg_selector_eq(layout, bc.seg, rho);
                                let rho_bc_w = &rho[BIT_VARS..BIT_VARS + bc.word_vars];
                                let rho_bc_lane = &rho[BIT_VARS + bc.word_vars..BIT_VARS + bc.word_vars + bc.lane_vars];
                                let w_eq = eq_at_index(rho_bc_w, bc.word_idx as usize);
                                let lw = if r_lane.len() == rho_bc_lane.len() {
                                    eq_shifted_range(r_lane, rho_bc_lane, row.active_start, bc.lane_base, row.active_count)
                                } else if r_lane.len() < rho_bc_lane.len() {
                                    let mut ext = r_lane.to_vec();
                                    ext.resize(rho_bc_lane.len(), BinExt::ZERO);
                                    eq_shifted_range(&ext, rho_bc_lane, row.active_start, bc.lane_base, row.active_count)
                                } else {
                                    let mut ext = rho_bc_lane.to_vec();
                                    ext.resize(r_lane.len(), BinExt::ZERO);
                                    eq_shifted_range(r_lane, &ext, row.active_start, bc.lane_base, row.active_count)
                                };
                                let bw = shift_bilinear(bc.op, &eq_r_j, &eq_rho_j);
                                w_total ^= (sc * gamma * eq_r_i[i]) * bc_sel * bw * w_eq * lw;
                            }
                        }
                    }
                }
            }

            if let (Some(gamma), Some((ttb, tts_all, ttl_all))) = (be_gamma, &shared_tail) {
                for (reg, &sc) in self.spec.binext_regions.iter().zip(&be_scales) {
                    let rv = reg.row_vars();
                    let r_i = &r_outer[..rv];
                    let r_lane = &r_outer[rv..rv + reg.lane_vars];
                    let seg_w = RowSimdBinExtCo::eval_region_weight(
                        reg,
                        r_i,
                        r_lane,
                        ttb,
                        &tts_all[..reg.slot_vars],
                        &ttl_all[..reg.lane_vars],
                        &rho[..reg.segment_vars()],
                        gamma,
                    );
                    w_total ^= sc * seg_selector_eq(layout, reg.seg, rho) * seg_w;
                }
            }

            {
                let rho_lo = &rho[..BIT_VARS];
                let rho_hi = &rho[BIT_VARS..];
                let eq_lo = eq_eval(&tau_b, rho_lo);
                let w_link = static_link.unwrap_or_else(|| {
                    self.spec.link_weight(layout, &eq_tr, &tau_l, &tau_p, beta_t, rho_hi)
                });
                let mut w_dyn = BinExt::ZERO;
                if !self.spec.dynamic_positions.is_empty() {
                    let words = WordEquality::new(rho_hi);
                    for (fi, &wp) in self.spec.dynamic_positions.iter().enumerate() {
                        w_dyn ^= eq_tr[fi] * words.get(wp);
                    }
                }
                w_total ^= sc_link * ((eq_lo * w_link) ^ (beta_f * tilde_beta_gf64(0, rho_lo) * w_dyn));
            }

            if let (Some(bs), Some(ob), Some((sc_a, sc_v, sc_i))) = (&self.spec.bshout, &bshout_ob, bshout_scales) {
                w_total ^= bs.eval_weight(layout, ob, sc_a, sc_v, sc_i, rho);
            }

            if let (Some(rf), Some(ob), Some(sc_rf)) = (&self.spec.ring_frob, &rf_ob, rf_scale) {
                w_total ^= rf.eval_weight(layout, ob, sc_rf, rho);
            }

            if let (Some(fg), Some(ob), Some((sc_cw, sc_coeffs))) = (&self.spec.fft_gkr, &fft_ob, fft_scales) {
                w_total ^= fg.eval_weight(layout, ob, sc_cw, sc_coeffs, rho);
            }

            if let (Some(ts), Some((sc_tr, zeta, eta))) = (&self.spec.transcript, tr_params) {
                w_total ^= ts.eval_weight(layout, sc_tr, zeta, eta, rho);
            }

            if let (Some(sq), Some((sc_sq, zeta_sqz))) = (&self.spec.squeeze, sq_params) {
                w_total ^= sq.eval_weight(layout, sc_sq, zeta_sqz, rho);
            }

            w_total
        }))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::structured::{RowBinExtLin, RowBinExtTerm, StructWordLin, StructWordTerm};
    use crate::transcript_tape::TranscriptRecorder;
    use dsig_binfield::{BinTarget, ext::pair_products_c02, poly::fold};
    use dsig_field::rng::SplitMix64;
    use dsig_slab::word_ops::ShiftOp;
    use dsig_slab::{KeccakCo, SlabProver, SlabVerifier, keccak::Variant};

    #[test]
    fn packed_inner_matches_dense_messages_and_point() {
        let mut rng = SplitMix64::new(0xa25e_6f24);
        for vars in [6, 9, 16] {
            let words: Vec<u64> = (0..1usize << (vars - BIT_VARS))
                .map(|i| match i % 5 {
                    1 => 0,
                    2 => u64::MAX,
                    _ => rng.next_u64(),
                })
                .collect();
            let mut t = BinTranscript::new(b"packed-inner-test");
            let mut weights = t.challenge_exts(1 << vars);
            let mut values: Vec<_> = (0..weights.len())
                .map(|i| BinExt::from_bit((words[i / 64] >> (i % 64)) & 1 == 1))
                .collect();
            let mut reference = t.clone();
            let (rounds, point, value) = crate::structured::prove_quad_bits(weights.clone(), &words, LABEL_UNI_INNER, &mut t);
            assert_eq!(rounds.len(), vars);
            for (msg, r) in rounds.iter().zip(point) {
                let direct = pair_products_c02(&weights, &values);
                assert_eq!(*msg, direct);
                reference.absorb_ext(LABEL_UNI_INNER, &direct);
                assert_eq!(r, reference.challenge_ext());
                weights = fold(&weights, r);
                values = fold(&values, r);
            }
            assert_eq!(value, values[0]);
            assert_eq!(reference.challenge_ext(), t.challenge_ext());
        }
    }

    #[test]
    fn factored_prior_claims_match_dense_equality() {
        let mut rng = SplitMix64::new(0xcbe8_0972);
        let mut random = || BinExt([(); 5].map(|_| GF2_64(rng.next_u64())));
        let mut got = vec![random(); 1 << 16];
        let mut expected = got.clone();
        for vars in [16, 15, 9, 1, 0] {
            let mut z: Vec<_> = (0..vars).map(|_| random()).collect();
            if vars > 2 {
                z[0] = BinExt::ZERO;
                z[vars - 2] = BinExt::ONE;
            }
            z.extend((vars..16).map(|i| BinExt::from_bit(i % 2 == 1)));
            let scale = random();
            add_prior_claim(&mut got, &z, scale);
            add_prior_claim(&mut got, &z, BinExt::ZERO);
            for (v, e) in expected.iter_mut().zip(eq_table(&z)) {
                *v ^= scale * e;
            }
            assert_eq!(got, expected);
        }
    }

    /// A Keccak segment whose duplex capacity a word region chains and whose calls a recorded
    /// transcript checks, an extension region of products, one three-way XOR link and one
    /// public word, with a table that meets them.
    struct Fixture {
        layout: Layout,
        words: Vec<u64>,
        spec: UnifiedStepSpec,
        keccak_co: KeccakCo,
        pub_word_val: u64,
        aux_start: usize,
        k_seg: SegId,
    }

    fn fixture() -> Fixture {
        let mut rng = SplitMix64::new(0x1234_5678);
        let mut rand_ext = || BinExt([(); 5].map(|_| GF2_64(rng.next_u64())));

        // Layout: keccak (128 perms -> 19), alg (16 lanes x 4 slots -> 15), aux (32w -> 11)
        let layout = Layout::new(&[("keccak", 19), ("alg", 15), ("aux", 11)]).unwrap();
        let k_seg = layout.id("keccak").unwrap();
        let alg_seg = layout.id("alg").unwrap();
        let aux_seg = layout.id("aux").unwrap();

        let mut words = vec![0u64; layout.words()];

        // Fill alg: lanes 0..8 compute slot1 = slot0 * fixed(0, slot3)
        let shared = rand_ext();
        let mut alg_reg = RowBinExtRegion::new(alg_seg, 4, 2);
        alg_reg.push_mul(
            0,
            8,
            RowBinExtLin::same(0),
            RowBinExtLin::zero().with_term(RowBinExtTerm::fixed(3, 0, 0)),
            RowBinExtLin::same(1),
        );
        {
            let sw = &mut words[layout.word_range(alg_seg)];
            RowBinExtRegion::write_slot(sw, 2, 0, 3, shared);
            for l in 0..8 {
                let x = rand_ext();
                let y = x * shared;
                RowBinExtRegion::write_slot(sw, 2, l, 0, x);
                RowBinExtRegion::write_slot(sw, 2, l, 1, y);
            }
        }

        // Record a real mini BinTranscript absorbing alg[0..4].slot0 and squeezing 4 challenges!
        let mut rec = TranscriptRecorder::new(b"uni-inner-proto");
        let alg_start = layout.word_range(alg_seg).start;
        for l in 0..4usize {
            let x = RowBinExtRegion::read_slot(&words[layout.word_range(alg_seg)], 2, l, 0);
            rec.absorb_witness_exts(alg_seg, l * 32, &[x]);
            let _ = rec.challenge_ext();
        }
        let trace = rec.finish();
        let t_calls = trace.call_inputs.len();
        assert!(t_calls <= 128);

        let mut zero_out = [0u64; 25];
        dsig_field::keccak::keccak_p12(&mut zero_out);
        let mut k_in = vec![[0u64; 25]; 128];
        let mut k_out = vec![zero_out; 128];
        for p in 0..t_calls {
            k_in[p] = trace.call_inputs[p];
            k_out[p] = trace.call_outputs[p];
        }
        words[layout.word_range(k_seg)].copy_from_slice(&dsig_keccak_gkr::stacked_boundary_words(&k_in, &k_out));

        // Co-resident StructuredWordRegion on S_KECCAK checking duplex capacity chaining!
        let mut k_wreg = StructWordRegion::new(k_seg, 8, 5); // 256 half-states x 32 words
        for w in 17..25u32 {
            k_wreg.push_xor(0, 1, StructWordLin::same(w));
            if t_calls > 1 {
                k_wreg.push_xor(
                    1,
                    t_calls - 1,
                    StructWordLin::same(w).with_term(StructWordTerm::shifted(w, ShiftOp::Id, 128 - 1)),
                );
            }
        }

        // Put a 3-way XOR check: aux[20] = alg[0].limb0 ^ alg[1].limb0
        let aux_start = layout.word_range(aux_seg).start;
        words[aux_start + 20] = words[alg_start] ^ words[alg_start + 32];
        let pub_word_pos = aux_start + 21;
        let pub_word_val = 0xCAFE_BABE_1337_0042u64;
        words[pub_word_pos] = pub_word_val;

        let ts_spec = TranscriptCheckSpec {
            keccak_seg: k_seg,
            t_calls,
            pad_runs: TranscriptCheckSpec::coalesce_pad_runs(&trace.call_k_words),
            const_runs: trace.const_runs,
            const_words_table: None,
            witness_spans: TranscriptCheckSpec::coalesce_spans(&trace.witness_spans),
            restarts: vec![],
        };

        let spec = UnifiedStepSpec {
            word_regions: vec![k_wreg],
            binext_regions: vec![alg_reg],
            link_ranges: vec![],
            link_triples: vec![LinkTripleRule {
                a_seg: alg_seg,
                a_word_base: 0,
                a_stride_log: 5,
                b_seg: alg_seg,
                b_word_base: 32,
                b_stride_log: 5,
                c_seg: aux_seg,
                c_word_base: 20,
                c_stride_log: 0,
                count: 1,
                word_triples: vec![(0, 0, 0)],
            }],
            dynamic_positions: vec![pub_word_pos],
            min_link_dims: [0; 3],
            bshout: None,
            ring_frob: None,
            fft_gkr: None,
            transcript: Some(ts_spec),
            squeeze: None,
        };
        assert!(spec.check_witness(&Bits { layout: &layout, words: &words }, &[pub_word_val]).is_ok());

        let keccak_co = KeccakCo { variant: Variant::TurboShake12, seg: k_seg, instances: 128 };
        Fixture { layout, words, spec, keccak_co, pub_word_val, aux_start, k_seg }
    }

    #[test]
    fn unified_step_co_combines_word_binext_links_transcript_and_prior_claims() {
        let Fixture { layout, words, spec, keccak_co, pub_word_val, aux_start, k_seg } = fixture();
        let vk_digest = [0x5Au8; 50];

        let run = |tbl: Vec<u64>, dyn_val: u64| -> Result<(), ()> {
            let reference_words = tbl.clone();
            let mut xrng = XofRng::from_seed([77; 32]);
            let mut tp = BinTranscript::new(b"uni-test");
            let mut sp = SlabProver::commit(layout.clone(), tbl, BinTarget::Everyday80, dsig_binfield::Destination::Chain, b"u", &mut tp).unwrap();
            let k_proof = sp.run(&keccak_co, &mut xrng, &mut tp).unwrap();
            let prior = sp.take_claims();
            assert_eq!(prior.len(), 2);
            let uni = UnifiedStepCo { spec: &spec, vk_digest, dynamic_values: &[dyn_val], prior_claims: &prior, bound: false };
            let bits = Bits { layout: &layout, words: &reference_words };
            let mut old_t = tp.clone();
            let mut new_t = tp.clone();
            let (new, _) = uni.prove(&bits, &mut xrng, &mut new_t).unwrap();
            let mut weights = vec![BinExt::ZERO; 1 << layout.bit_vars()];
            let mut old = uni.prove_prefix_into(&bits, &mut Tx::plain(&mut old_t), &mut weights).unwrap();
            let (rounds, _, value) = crate::structured::prove_quad_bits(weights, bits.words, LABEL_UNI_INNER, &mut old_t);
            old_t.absorb_ext(LABEL_UNI_VAL, &[value]);
            old.inner = rounds;
            old.table_val = value;
            assert_eq!(old,new);
            assert_eq!(old_t.challenge_ext(),new_t.challenge_ext());
            let u_proof = sp.run(&uni, &mut xrng, &mut tp).unwrap();
            assert_eq!(sp.claims(), 1, "unified coprocessor collapses prior + internal checks to 1 claim!");
            let op = sp.open(&mut tp).unwrap();

            assert_eq!(UnifiedStepProof::from_bytes(&u_proof.to_bytes()).unwrap(), u_proof);

            let mut tv = BinTranscript::new(b"uni-test");
            let mut sv = SlabVerifier::new(layout.clone(), &op.commitment, BinTarget::Everyday80, dsig_binfield::Destination::Chain, b"u", &mut tv).unwrap();
            sv.run(&keccak_co, &k_proof, &mut tv).map_err(|_| ())?;
            let v_prior = sv.take_claims();
            let v_uni = UnifiedStepCo { spec: &spec, vk_digest, dynamic_values: &[dyn_val], prior_claims: &v_prior, bound: false };
            sv.run(&v_uni, &u_proof, &mut tv).map_err(|_| ())?;
            sv.finish(&op, &mut tv).map_err(|_| ())
        };

        assert!(run(words.clone(), pub_word_val).is_ok());
        // Tamper dynamic public statement value -> rejected!
        assert!(run(words.clone(), pub_word_val ^ 1).is_err());
        // Tamper 3-way XOR word -> rejected!
        let mut bad_xor = words.clone();
        bad_xor[aux_start + 20] ^= 1;
        assert!(run(bad_xor, pub_word_val).is_err());
        // Tamper duplex input padding word 16 -> rejected!
        let mut bad_tr = words;
        bad_tr[layout.word_range(k_seg).start + 16] ^= 1;
        assert!(run(bad_tr, pub_word_val).is_err());
    }

    // The transparent mode of the hiding implementation sends exactly the transparent prover's
    // messages, with and without prior claims, and its verifier reaches the same claims on the
    // same transcript.
    #[test]
    fn plain_mode_matches_the_transparent_prover() {
        let f = fixture();
        let bits = Bits { layout: &f.layout, words: &f.words };
        let mut rng = XofRng::from_seed([5; 32]);
        let mut tp = BinTranscript::new(b"uni-modes");
        let mut sp = SlabProver::commit(f.layout.clone(), f.words.clone(), BinTarget::Everyday80, dsig_binfield::Destination::Chain, b"u", &mut tp).unwrap();
        sp.run(&f.keccak_co, &mut rng, &mut tp).unwrap();
        let prior = sp.take_claims();
        for prior_claims in [&prior[..], &[][..]] {
            let uni = UnifiedStepCo { spec: &f.spec, vk_digest: [7; 50], dynamic_values: &[f.pub_word_val], prior_claims, bound: false };
            let (mut a, mut b) = (tp.clone(), tp.clone());
            let (pa, ca) = CoProver::prove(&uni, &bits, &mut rng, &mut a).unwrap();
            let (pb, cb) = uni.prove_in(&bits, &mut rng, &mut Tx::plain(&mut b)).unwrap();
            assert_eq!(pa.to_fields().unwrap(), pb.as_slice());
            assert_eq!(f.spec.proof_from_fields(&f.layout, pb.as_slice()).as_ref(), Some(&pa));
            assert_eq!(pb.len(), uni.hidden_shape(&f.layout).sends);
            assert_eq!(ca, cb);
            assert_eq!(a.challenge_ext(), b.challenge_ext());

            let (mut a, mut b) = (tp.clone(), tp.clone());
            assert_eq!(CoVerifier::verify(&uni, &f.layout, &pa, &mut a).unwrap(), ca);
            assert_eq!(uni.verify_in(&f.layout, &pb, &mut Plain, &mut b).unwrap(), ca);
            assert_eq!(a.challenge_ext(), b.challenge_ext());
        }
    }

    /// [`UnifiedStepCo`] proved and verified in `dsig_slab::hidden`'s mode on the uniform opening.
    mod hidden {
        use super::*;
        use crate::fft_gkr::{CodewordOrder, eval_additive_fft_layers, write_planar_cw};
        use dsig_binfield::BinZkProfile;
        use dsig_slab::BinExtSystem;
        use dsig_slab::zk::{ZkSlabError, ZkSlabProver, ZkSlabVerifier};

        /// Commit `words`, run `prover` hiding, open; a fresh receiver replays `receiver` (the same
        /// coprocessor, possibly with another public statement) and checks the opening.
        fn hidden(layout: &Layout, words: &[u64], prover: &UnifiedStepCo<'_>, receiver: &UnifiedStepCo<'_>) -> Result<(), String> {
            let shapes = vec![prover.hidden_shape(layout).mask_shape()];
            let mut rng = XofRng::from_seed([3; 32]);
            for _ in 0..16 {
                let mut t = BinTranscript::new(b"uni-hidden");
                let mut p = ZkSlabProver::commit_uniform(layout.clone(), words, &shapes, b"stmt", BinZkProfile::Everyday80, &dsig_slab::zk::PlanChoice::Table(dsig_binfield::Destination::Chain), &mut rng, &mut t)
                    .map_err(|e| format!("commit: {e:?}"))?;
                let proof = p.run_hidden(prover, &mut rng, &mut t).map_err(|e| format!("prove: {e:?}"))?;
                assert_eq!(proof.products().len(), prover.hidden_shape(layout).products);
                let opening = match p.open_uniform(&mut t) {
                    Ok(o) => o,
                    Err(ZkSlabError::GeneralPosition) => continue,
                    Err(e) => return Err(format!("open: {e:?}")),
                };
                let mut t = BinTranscript::new(b"uni-hidden");
                let mut v = ZkSlabVerifier::new_uniform(layout.clone(), &shapes, &opening, b"stmt", BinZkProfile::Everyday80, &dsig_slab::zk::PlanChoice::Table(dsig_binfield::Destination::Chain), &mut t)
                    .map_err(|e| format!("receiver: {e:?}"))?;
                v.run_hidden(receiver, &proof, &mut t).map_err(|e| format!("run: {e:?}"))?;
                return v.finish_uniform(&opening, &mut t).map_err(|e| format!("finish: {e:?}"));
            }
            Err("general position retries exhausted".into())
        }

        fn co<'a>(spec: &'a UnifiedStepSpec, values: &'a [u64], prior_claims: &'a [Claim]) -> UnifiedStepCo<'a> {
            UnifiedStepCo { spec, vk_digest: [7; 50], dynamic_values: values, prior_claims, bound: false }
        }

        #[test]
        fn hidden_mode_proves_regions_links_transcript_and_public_words() {
            let f = fixture();
            let (public, other) = ([f.pub_word_val], [f.pub_word_val ^ 1]);
            let uni = co(&f.spec, &public, &[]);
            assert_eq!(uni.hidden_shape(&f.layout).products, 2);
            hidden(&f.layout, &f.words, &uni, &uni).unwrap();
            // The receiver's public word is not the table's.
            assert!(hidden(&f.layout, &f.words, &uni, &co(&f.spec, &other, &[])).is_err());
            // A table whose three-way XOR link fails: the prover's checks of its own pads stop it.
            let mut bad = f.words.clone();
            bad[f.aux_start + 20] ^= 1;
            assert_eq!(hidden(&f.layout, &bad, &uni, &uni).unwrap_err(), "prove: Masks");
            // Prior claims are public only in a transparent run.
            let prior = [(vec![BinExt::ZERO; f.layout.bit_vars()], BinExt::ONE)];
            let with_prior = co(&f.spec, &public, &prior);
            assert!(hidden(&f.layout, &f.words, &with_prior, &with_prior).is_err());
        }

        #[test]
        fn hidden_mode_proves_the_fft_relation() {
            let (total_folds, final_vars, log_inv_rate) = (4usize, 6usize, 3usize);
            let d_final = final_vars + log_inv_rate;
            let layout = Layout::new(&[("cw", 6 + d_final + 3), ("coeffs", SLOT_BIT_VARS + final_vars)]).unwrap();
            let fg = Radix4FftGkrSpec {
                order: CodewordOrder::Planar,
                d0: total_folds + d_final,
                total_folds,
                final_vars,
                log_inv_rate,
                cw_seg: layout.id("cw").unwrap(),
                coeffs_seg: layout.id("coeffs").unwrap(),
                coeffs_sub: 0,
                batch_vars: 0,
            };
            let mut rng = dsig_field::rng::SplitMix64::new(0x0ff7);
            let coeffs: Vec<BinExt> = (0..1 << final_vars).map(|_| BinExt([(); 5].map(|_| GF2_64(rng.next_u64())))).collect();
            let mut words = vec![0u64; layout.words()];
            let code = eval_additive_fft_layers(&coeffs, fg.d0, total_folds, final_vars, log_inv_rate);
            write_planar_cw(&mut words[layout.word_range(fg.cw_seg)], d_final, &code[0]);
            for (i, &c) in coeffs.iter().enumerate() {
                BinExtSystem::write_slot(&mut words[layout.word_range(fg.coeffs_seg)], i, c);
            }
            let spec = UnifiedStepSpec {
                word_regions: vec![],
                binext_regions: vec![],
                link_ranges: vec![],
                link_triples: vec![],
                dynamic_positions: vec![],
                min_link_dims: [0; 3],
                bshout: None,
                ring_frob: None,
                fft_gkr: Some(fg),
                transcript: None,
                squeeze: None,
            };
            let uni = UnifiedStepCo { spec: &spec, vk_digest: [9; 50], dynamic_values: &[], prior_claims: &[], bound: false };
            assert_eq!(uni.hidden_shape(&layout), HiddenShape { sends: fg.sends() + 2 * layout.bit_vars() + 1, products: 0 });
            hidden(&layout, &words, &uni, &uni).unwrap();
            // One codeword position that is not the transform of the coefficients.
            words[layout.word_range(fg.cw_seg).start + 5] ^= 1 << 9;
            assert_eq!(hidden(&layout, &words, &uni, &uni).unwrap_err(), "prove: Masks");
        }

        /// The hiding run of the unified reduction shows one view for two tables of the FFT
        /// relation (two coefficient vectors and their codewords): the second table's pads are
        /// the first's shifted (`PanZk.Zkvm.CycleSeal.sealed_view_hiding`'s `clear` for
        /// `UnifiedStepCo`, `Dsig.Crypto.HiddenAlgebra.view_shift`).
        #[test]
        fn two_tables_show_one_view() {
            let (total_folds, final_vars, log_inv_rate) = (4usize, 6usize, 3usize);
            let d_final = final_vars + log_inv_rate;
            let layout = Layout::new(&[("cw", 6 + d_final + 3), ("coeffs", SLOT_BIT_VARS + final_vars)]).unwrap();
            let fg = Radix4FftGkrSpec {
                order: CodewordOrder::Planar,
                d0: total_folds + d_final,
                total_folds,
                final_vars,
                log_inv_rate,
                cw_seg: layout.id("cw").unwrap(),
                coeffs_seg: layout.id("coeffs").unwrap(),
                coeffs_sub: 0,
                batch_vars: 0,
            };
            let table = |seed: u64| {
                let mut rng = dsig_field::rng::SplitMix64::new(seed);
                let coeffs: Vec<BinExt> = (0..1 << final_vars).map(|_| BinExt([(); 5].map(|_| GF2_64(rng.next_u64())))).collect();
                let mut words = vec![0u64; layout.words()];
                let code = eval_additive_fft_layers(&coeffs, fg.d0, total_folds, final_vars, log_inv_rate);
                write_planar_cw(&mut words[layout.word_range(fg.cw_seg)], d_final, &code[0]);
                for (i, &c) in coeffs.iter().enumerate() {
                    BinExtSystem::write_slot(&mut words[layout.word_range(fg.coeffs_seg)], i, c);
                }
                words
            };
            let spec = UnifiedStepSpec {
                word_regions: vec![],
                binext_regions: vec![],
                link_ranges: vec![],
                link_triples: vec![],
                dynamic_positions: vec![],
                min_link_dims: [0; 3],
                bshout: None,
                ring_frob: None,
                fft_gkr: Some(fg),
                transcript: None,
                squeeze: None,
            };
            let uni = UnifiedStepCo { spec: &spec, vk_digest: [9; 50], dynamic_values: &[], prior_claims: &[], bound: false };
            dsig_slab::hidden::two_views::one_view_two_witnesses(&layout, &uni, &table(0x0ff7), &table(0x51ed), &|p: &dsig_slab::hidden::FieldPayload| {
                p.as_slice().to_vec()
            });
        }
    }
}

#[cfg(test)]
#[test]
fn unified_codec_allows_more_than_64_finals() {
    let p = UnifiedStepProof {
        outer: vec![],
        word_finals: vec![[BinExt::ONE; 3]; 65],
        be_finals: vec![[BinExt::ZERO; 3]; 67],
        bshout: None,
        ring_frob: None,
        fft_gkr: None,
        inner: vec![],
        table_val: BinExt::ONE,
    };
    let bytes = p.to_bytes();
    assert_eq!(UnifiedStepProof::from_bytes(&bytes).unwrap().to_bytes(), bytes);
    assert!(UnifiedStepProof::from_bytes(&bytes[..bytes.len() / 2]).is_none());
}
