//! Unified single-inner-sumcheck coprocessor ([`UnifiedStepCo`]) for `SpineStep` IVC.
//!
//! Combines into ONE coprocessor invocation (emitting **1** single table claim `(rho, m~(rho))`
//! for `BinPcs::open`, eliminating a separate `BatchProof` and `O(K)` separate inner sumchecks):
//! 1. Multi-region [`StructWordRegion`] constraints (one shared ragged degree-3 outer sumcheck);
//! 2. Multi-region [`RowBinExtRegion`] constraints (one shared ragged degree-3 outer sumcheck);
//! 3. Structured 2-way [`LinkRangeRule`] copies, 3-way [`LinkTripleRule`] XORs, and dynamic public
//!    statement word pinning (`dynamic_positions` / `dynamic_values`);
//! 4. Optional [`TranscriptCheckSpec`] verifying the entire parent `BinTranscript` duplex sponge
//!    (global `H_zeta` absorb stream + per-refill `Psi_zeta` squeeze-clone/feedback identity);
//! 5. Optional prior coprocessor claims (`prior_claims`) folded directly into the same single
//!    `bit_vars`-round degree-2 inner sumcheck on the whole committed table.

use dsig_binfield::ext::pair_products_c02;
use dsig_binfield::poly::{eq_at_index, eq_eval, eq_table, fold};
use dsig_binfield::{BIN_EXT_BYTES, BinExt, BinTranscript, GF2_64};
use dsig_field::{Field, par};
use dsig_field::rng::XofRng;
use dsig_field::sumcheck::{encode_round_evals, verify_rounds};
use dsig_spine::binext_mul::SLOT_BIT_VARS;
use dsig_spine::wiring::codec::{Reader, Writer};
use dsig_spine::{Bits, Claim, CoProver, CoVerifier, Layout, SegId};

use crate::bshout::{BinExtShoutProof, BinExtShoutSpec};
use crate::fft_gkr::{Radix4FftGkrProof, Radix4FftGkrSpec};
use crate::ring_frob_gkr::{RingFrobGkrProof, RingFrobGkrSpec};
use crate::structured::{
    LaneRef, LinkRangeRule, LinkTripleRule, RowBinExtRegion, RowSimdBinExtCo, StructWordRegion,
    StructuredError, StructuredWordCo, eq_range_sum, eq_shifted_range, eval_strided_word_sum,
    expand_binext_frob_weights, expand_gf64_frob_weights, read_quad_rounds, shift_bilinear,
    tilde_beta_gf64, verify_quad_inner, write_quad_rounds,
};
use crate::transcript_tape::{RefillEvalProof, RefillEvalSpec, SqueezeCheckSpec, TranscriptCheckSpec};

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
    pub refill_eval: Option<RefillEvalProof>,
    pub inner: Vec<[BinExt; 2]>,
    pub table_val: BinExt,
}

impl UnifiedStepProof {
    pub fn byte_len(&self) -> usize {
        let oo: usize = self.outer.iter().map(Vec::len).sum();
        let bs = self.bshout.as_ref().map_or(0, BinExtShoutProof::byte_len);
        let rf = self.ring_frob.as_ref().map_or(0, RingFrobGkrProof::byte_len);
        let fg = self.fft_gkr.as_ref().map_or(0, Radix4FftGkrProof::byte_len);
        let re = self.refill_eval.as_ref().map_or(0, RefillEvalProof::byte_len);
        bs + rf + fg + re + BIN_EXT_BYTES * (oo + 3 * self.word_finals.len() + 3 * self.be_finals.len() + 2 * self.inner.len() + 1)
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Writer::default();
        w.rounds(&self.outer);
        w.u32(self.word_finals.len());
        for f in &self.word_finals {
            w.exts(f);
        }
        w.u32(self.be_finals.len());
        for f in &self.be_finals {
            w.exts(f);
        }
        match &self.bshout {
            None => w.0.push(0),
            Some(bs) => {
                w.0.push(1);
                let b = bs.to_bytes();
                w.u32(b.len());
                w.0.extend_from_slice(&b);
            }
        }
        match &self.ring_frob {
            None => w.0.push(0),
            Some(rf) => {
                w.0.push(1);
                let b = rf.to_bytes();
                w.u32(b.len());
                w.0.extend_from_slice(&b);
            }
        }
        match &self.fft_gkr {
            None => w.0.push(0),
            Some(fg) => {
                w.0.push(1);
                let b = fg.to_bytes();
                w.u32(b.len());
                w.0.extend_from_slice(&b);
            }
        }
        match &self.refill_eval {
            None => w.0.push(0),
            Some(re) => {
                w.0.push(1);
                let b = re.to_bytes();
                w.u32(b.len());
                w.0.extend_from_slice(&b);
            }
        }
        write_quad_rounds(&mut w, &self.inner);
        w.ext(self.table_val);
        w.0
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let mut r = Reader(bytes);
        let outer = r.rounds()?;
        let nw = r.u32()?;
        if nw > 64 {
            return None;
        }
        let wf_flat = r.exts(nw.checked_mul(3)?)?;
        let word_finals: Vec<[BinExt; 3]> = wf_flat.chunks_exact(3).map(|c| [c[0], c[1], c[2]]).collect();
        let nb = r.u32()?;
        if nb > 64 {
            return None;
        }
        let bf_flat = r.exts(nb.checked_mul(3)?)?;
        let be_finals: Vec<[BinExt; 3]> = bf_flat.chunks_exact(3).map(|c| [c[0], c[1], c[2]]).collect();
        let (&tag, rest) = r.0.split_first()?;
        r.0 = rest;
        let bshout = match tag {
            0 => None,
            1 => {
                let len = r.u32()?;
                let (slice, tail) = r.0.split_at_checked(len)?;
                r.0 = tail;
                Some(BinExtShoutProof::from_bytes(slice)?)
            }
            _ => return None,
        };
        let (&rf_tag, rf_rest) = r.0.split_first()?;
        r.0 = rf_rest;
        let ring_frob = match rf_tag {
            0 => None,
            1 => {
                let len = r.u32()?;
                let (slice, tail) = r.0.split_at_checked(len)?;
                r.0 = tail;
                Some(RingFrobGkrProof::from_bytes(slice)?)
            }
            _ => return None,
        };
        let (&fg_tag, fg_rest) = r.0.split_first()?;
        r.0 = fg_rest;
        let fft_gkr = match fg_tag {
            0 => None,
            1 => {
                let len = r.u32()?;
                let (slice, tail) = r.0.split_at_checked(len)?;
                r.0 = tail;
                Some(Radix4FftGkrProof::from_bytes(slice)?)
            }
            _ => return None,
        };
        let (&re_tag, re_rest) = r.0.split_first()?;
        r.0 = re_rest;
        let refill_eval = match re_tag {
            0 => None,
            1 => {
                let len = r.u32()?;
                let (slice, tail) = r.0.split_at_checked(len)?;
                r.0 = tail;
                Some(RefillEvalProof::from_bytes(slice)?)
            }
            _ => return None,
        };
        let inner = read_quad_rounds(&mut r)?;
        let table_val = r.ext()?;
        r.finish()?;
        Some(Self { outer, word_finals, be_finals, bshout, ring_frob, fft_gkr, refill_eval, inner, table_val })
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
    pub refill_eval: Option<RefillEvalSpec>,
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
        match &self.refill_eval {
            None => out.push(0),
            Some(re) => {
                out.push(1);
                re.append_digest_bytes(out);
            }
        }
        match &self.transcript {
            None => out.push(0),
            Some(ts) => {
                out.push(1);
                for x in [
                    ts.keccak_seg.0,
                    ts.hk_seg.0,
                    ts.hk_base_word,
                    ts.hk_stride_words,
                    ts.tail_seg.0,
                    ts.tail_base_word,
                    ts.t_abs,
                    ts.t_refill,
                    ts.tail_len,
                    ts.refills.len(),
                    ts.const_runs.len(),
                    ts.witness_spans.len(),
                ] {
                    out.extend_from_slice(&(x as u64).to_le_bytes());
                }
                for rf in &ts.refills {
                    out.extend_from_slice(&(rf.offset_bytes as u64).to_le_bytes());
                    out.extend_from_slice(&(rf.a_k as u64).to_le_bytes());
                    out.extend_from_slice(&(rf.p_k as u64).to_le_bytes());
                }
                for (off, bytes) in &ts.const_runs {
                    out.extend_from_slice(&(*off as u64).to_le_bytes());
                    out.extend_from_slice(&(bytes.len() as u64).to_le_bytes());
                    out.extend_from_slice(bytes);
                }
                match &ts.const_bytes_table {
                    None => out.push(0),
                    Some(ct) => {
                        out.push(1);
                        ct.append_digest_bytes(out);
                    }
                }
                for sp in &ts.witness_spans {
                    for x in [
                        sp.stream_byte_offset,
                        sp.seg.0,
                        sp.base_word,
                        sp.stride_words,
                        sp.count,
                        sp.stream_byte_stride,
                        sp.bytes_per_lane(),
                    ] {
                        out.extend_from_slice(&(x as u64).to_le_bytes());
                    }
                }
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
        if let Some(re) = &self.refill_eval {
            if !re.validate(layout) {
                return Err(UnifiedError::Shape);
            }
        }
        if let Some(ts) = &self.transcript {
            if let Some(ct) = &ts.const_bytes_table {
                if !ts.const_runs.is_empty() || !ct.validate(layout) {
                    return Err(UnifiedError::Shape);
                }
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
        if let Some(re) = &self.refill_eval {
            let sw = &table.words[table.layout.word_range(re.scalar_seg)];
            let dw = &table.words[table.layout.word_range(re.data_seg)];
            let eta = RowBinExtRegion::read_slot(sw, 3, re.eta_loc.0, re.eta_loc.1);
            let rho_kl: Vec<BinExt> = re
                .rho_kl_locs
                .iter()
                .map(|&(l, s)| RowBinExtRegion::read_slot(sw, 3, l, s))
                .collect();
            let c_pad = RowBinExtRegion::read_slot(sw, 3, re.c_pad_sum_loc.0, re.c_pad_sum_loc.1);
            let w_out = RowBinExtRegion::read_slot(sw, 3, re.w_out_refill_loc.0, re.w_out_refill_loc.1);
            let w_a = RowBinExtRegion::read_slot(sw, 3, re.w_a_sum_loc.0, re.w_a_sum_loc.1);
            let mut exp_pad = BinExt::ZERO;
            let mut exp_out = BinExt::ZERO;
            let mut eta_p = BinExt::ONE;
            for k in 0..re.t_refill {
                let z_pk = RowBinExtRegion::read_slot(dw, 3, re.zpk_lane_start + (k >> 3), k & 7);
                exp_pad ^= eta_p * z_pk;
                exp_out ^= (eta_p * eq_at_index(&rho_kl, re.t_abs + k)) * z_pk;
                eta_p *= eta;
            }
            let mut exp_a = BinExt::ZERO;
            for &(a_hi, ks, kc) in &re.a_hi_runs {
                let eq_hi = eq_at_index(&rho_kl[6..], a_hi);
                let mut ep = crate::transcript_tape::pow_ext(eta, ks as u64);
                for t in 0..kc {
                    let k = ks + t;
                    let eqa = RowBinExtRegion::read_slot(dw, 3, re.eq_a_lo_lane_start + (k >> 3), k & 7);
                    exp_a ^= (eq_hi * ep) * eqa;
                    ep *= eta;
                }
            }
            if c_pad != exp_pad || w_out != exp_out || w_a != exp_a {
                return Err(format!(
                    "refill_eval mismatch: pad_ok={} out_ok={} a_ok={}",
                    c_pad == exp_pad,
                    w_out == exp_out,
                    w_a == exp_a
                ));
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
}

impl<'a> UnifiedStepCo<'a> {
    fn bind_header(&self, layout: &Layout, t: &mut BinTranscript) -> Result<(), UnifiedError> {
        self.spec.validate(layout)?;
        if self.dynamic_values.len() != self.spec.dynamic_positions.len()
            || self.prior_claims.iter().any(|(z, _)| z.len() != layout.bit_vars())
        {
            return Err(UnifiedError::Shape);
        }
        let derived_spec_digest = self.spec.spec_digest();
        t.absorb(LABEL_UNI_BIND, &derived_spec_digest);
        t.absorb(LABEL_UNI_VK, &self.vk_digest);
        let mut stmt_bytes = Vec::with_capacity(self.dynamic_values.len() * 8);
        for &w in self.dynamic_values {
            stmt_bytes.extend_from_slice(&w.to_le_bytes());
        }
        t.absorb(LABEL_UNI_STMT, &stmt_bytes);
        t.absorb(LABEL_UNI_PRIOR, &(self.prior_claims.len() as u64).to_le_bytes());
        for (z, v) in self.prior_claims {
            t.absorb_ext(LABEL_UNI_PRIOR, z);
            t.absorb_ext(LABEL_UNI_PRIOR, &[*v]);
        }
        Ok(())
    }
}

/// Parallel bit-packed round 0 + in-place folding for the whole-table degree-2 inner sumcheck.
fn prove_quad_bits_par(
    mut w: Vec<BinExt>,
    words: &[u64],
    label: &[u8],
    t: &mut BinTranscript,
) -> (Vec<[BinExt; 2]>, Vec<BinExt>, BinExt) {
    let size = w.len();
    assert!(size >= 64 && size.is_power_of_two() && words.len() == (size >> 6));
    let vars = size.trailing_zeros() as usize;
    let half = size / 2;
    let mut rounds = Vec::with_capacity(vars);
    let mut point = Vec::with_capacity(vars);

    // Round 0 directly over packed `u64` words in parallel.
    let [c0, c2] = par::fold_range(
        words.len(),
        1 << 10,
        || [BinExt::ZERO; 2],
        |mut acc, w_idx| {
            let word = words[w_idx];
            if word != 0 {
                let base_pair = w_idx << 5;
                for p in 0..32usize {
                    let bits = (word >> (p << 1)) & 3;
                    if bits == 0 {
                        continue;
                    }
                    let k = base_pair | p;
                    let (w0, w1) = (w[2 * k], w[2 * k + 1]);
                    if (bits & 1) != 0 {
                        acc[0] ^= w0;
                    }
                    if bits == 1 || bits == 2 {
                        acc[1] ^= w0 ^ w1;
                    }
                }
            }
            acc
        },
        |[a0, a2], [b0, b2]| [a0 ^ b0, a2 ^ b2],
    );
    let msg0 = [c0, c2];
    t.absorb_ext(label, &msg0);
    let r0 = t.challenge_ext();
    rounds.push(msg0);
    point.push(r0);

    // Fold `w` in-place to save peak RAM!
    for k in 0..half {
        let w0 = w[2 * k];
        let w1 = w[2 * k + 1];
        w[k] = w0 ^ (r0 * (w0 ^ w1));
    }
    w.truncate(half);
    w.shrink_to_fit();

    let fold_bit = [BinExt::ZERO, BinExt::ONE ^ r0, r0, BinExt::ONE];
    let mut m: Vec<BinExt> = par::map_range(half, 1 << 13, |k| {
        let word = words[k >> 5];
        let p = k & 31;
        fold_bit[((word >> (p << 1)) & 3) as usize]
    });

    for _ in 1..vars {
        let msg = if w.len() >= 1 << 12 {
            dsig_field::sumcheck::quadratic_message(&w, &m)
        } else {
            pair_products_c02(&w, &m)
        };
        t.absorb_ext(label, &msg);
        let r = t.challenge_ext();
        rounds.push(msg);
        point.push(r);
        w = fold(&w, r);
        m = fold(&m, r);
    }
    (rounds, point, m[0])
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
        let layout = table.layout;
        self.bind_header(layout, t)?;

        let x2 = BinExt::domain_node(2);
        let x3 = BinExt::domain_node(3);

        // 1. Merged ragged degree-3 outer sumcheck covering ALL word_regions and binext_regions!
        let k_w = self.spec.word_regions.len();
        let k_be = self.spec.binext_regions.len();
        let k_total = k_w + k_be;
        let w_max = self.spec.max_outer_vars();

        let (outer, r_outer, word_finals, be_finals) = if k_total > 0 {
            let tau = t.challenge_exts(w_max);
            let alpha = t.challenge_ext();
            let mut alpha_pow = Vec::with_capacity(k_total);
            let mut cur = BinExt::ONE;
            for _ in 0..k_total {
                alpha_pow.push(cur);
                cur *= alpha;
            }
            let mut suf_tau0 = vec![BinExt::ONE; w_max + 1];
            for q in (0..w_max).rev() {
                suf_tau0[q] = suf_tau0[q + 1] * (BinExt::ONE ^ tau[q]);
            }

            // Prepare bit-packed word regions (`wm >= 6`) and BinExt regions (`wm >= 0`).
            let mut packed_w: Vec<(usize, Vec<u64>, Vec<u64>, Vec<u64>)> = Vec::with_capacity(k_w);
            for reg in &self.spec.word_regions {
                let rv = reg.row_vars();
                let lv = reg.lane_vars;
                let wm = BIT_VARS + rv + lv;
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
                packed_w.push((wm, aw, bw, cw));
            }

            let mut active_be: Vec<(usize, Vec<BinExt>, Vec<BinExt>, Vec<BinExt>)> = Vec::with_capacity(k_be);
            for reg in &self.spec.binext_regions {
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
                active_be.push((wm, a, b, c));
            }

            let mut word_finals = vec![[BinExt::ZERO; 3]; k_w];
            let mut be_finals = vec![[BinExt::ZERO; 3]; k_be];

            if w_max == 0 {
                for mb in 0..k_be {
                    be_finals[mb] = [active_be[mb].1[0], active_be[mb].2[0], active_be[mb].3[0]];
                }
                for fin in &be_finals {
                    t.absorb_ext(LABEL_UNI_BE_FINALS, fin);
                }
                (Vec::new(), Vec::new(), word_finals, be_finals)
            } else {
                let fold_in_place = |v: &mut Vec<BinExt>, r: BinExt| {
                    let h = v.len() / 2;
                    for k in 0..h {
                        let a = v[2 * k];
                        let b = v[2 * k + 1];
                        v[k] = a ^ (r * (a ^ b));
                    }
                    v.truncate(h);
                    v.shrink_to_fit();
                };

                let mut finished_pref = BinExt::ZERO;
                for mb in 0..k_be {
                    if active_be[mb].0 == 0 {
                        let (va, vb, vc) = (active_be[mb].1[0], active_be[mb].2[0], active_be[mb].3[0]);
                        be_finals[mb] = [va, vb, vc];
                        finished_pref ^= alpha_pow[k_w + mb] * ((va * vb) ^ vc);
                        active_be[mb].1 = Vec::new();
                        active_be[mb].2 = Vec::new();
                        active_be[mb].3 = Vec::new();
                    }
                }

                // Factored round-0 `eq_lo0 x eq_hi0` (`40 MiB` at `w_max = 26` instead of `2.68 GiB`!).
                let lo_bits = w_max.min(BIT_VARS);
                let lo_mask = (1usize << lo_bits) - 1;
                let eq_lo0 = eq_table(&tau[..lo_bits]);
                let eq_hi0 = eq_table(&tau[lo_bits..]);

                let (mut s0, mut s1, mut s2, mut s3) = if finished_pref == BinExt::ZERO {
                    (BinExt::ZERO, BinExt::ZERO, BinExt::ZERO, BinExt::ZERO)
                } else {
                    let scale = finished_pref * suf_tau0[1];
                    let one_plus_tau = BinExt::ONE ^ tau[0];
                    (
                        scale * one_plus_tau,
                        BinExt::ZERO,
                        scale * (one_plus_tau ^ x2) * (BinExt::ONE ^ x2),
                        scale * (one_plus_tau ^ x3) * (BinExt::ONE ^ x3),
                    )
                };

                if k_w > 0 {
                    debug_assert_eq!(lo_bits, BIT_VARS);
                    let lin_bit = |b0: usize, b1: usize, x: BinExt| -> BinExt {
                        match (b0, b1) {
                            (0, 0) => BinExt::ZERO,
                            (1, 1) => BinExt::ONE,
                            (0, 1) => x,
                            _ => BinExt::ONE ^ x,
                        }
                    };
                    let mut lut2 = [BinExt::ZERO; 64];
                    let mut lut3 = [BinExt::ZERO; 64];
                    for mask in 0..64usize {
                        let (a0, a1) = (mask & 1, (mask >> 1) & 1);
                        let (b0, b1) = ((mask >> 2) & 1, (mask >> 3) & 1);
                        let (c0, c1) = ((mask >> 4) & 1, (mask >> 5) & 1);
                        lut2[mask] = (lin_bit(a0, a1, x2) * lin_bit(b0, b1, x2)) ^ lin_bit(c0, c1, x2);
                        lut3[mask] = (lin_bit(a0, a1, x3) * lin_bit(b0, b1, x3)) ^ lin_bit(c0, c1, x3);
                    }
                    for (m, (_, aw, bw, cw)) in packed_w.iter().enumerate() {
                        let [m0, m1, m2, m3] = par::fold_range(
                            aw.len(),
                            512,
                            || [BinExt::ZERO; 4],
                            |mut acc, w_idx| {
                                let (a, b, c) = (aw[w_idx], bw[w_idx], cw[w_idx]);
                                if (a | b | c) != 0 {
                                    let eh = eq_hi0[w_idx];
                                    if eh != BinExt::ZERO {
                                        let (mut w0, mut w1, mut w2, mut w3) =
                                            (BinExt::ZERO, BinExt::ZERO, BinExt::ZERO, BinExt::ZERO);
                                        for p in 0..32usize {
                                            let sh = p << 1;
                                            let ap = ((a >> sh) & 3) as usize;
                                            let bp = ((b >> sh) & 3) as usize;
                                            let cp = ((c >> sh) & 3) as usize;
                                            let idx = ap | (bp << 2) | (cp << 4);
                                            if idx == 0 {
                                                continue;
                                            }
                                            let (e0, e1) = (eq_lo0[2 * p], eq_lo0[2 * p + 1]);
                                            if ((ap & bp ^ cp) & 1) != 0 {
                                                w0 ^= e0;
                                            }
                                            if ((ap & bp ^ cp) & 2) != 0 {
                                                w1 ^= e1;
                                            }
                                            let de = e0 ^ e1;
                                            w2 ^= (e0 ^ (x2 * de)) * lut2[idx];
                                            w3 ^= (e0 ^ (x3 * de)) * lut3[idx];
                                        }
                                        acc[0] ^= eh * w0;
                                        acc[1] ^= eh * w1;
                                        acc[2] ^= eh * w2;
                                        acc[3] ^= eh * w3;
                                    }
                                }
                                acc
                            },
                            |[a0, a1, a2, a3], [b0, b1, b2, b3]| [a0 ^ b0, a1 ^ b1, a2 ^ b2, a3 ^ b3],
                        );
                        let am = alpha_pow[m];
                        s0 ^= am * m0;
                        s1 ^= am * m1;
                        s2 ^= am * m2;
                        s3 ^= am * m3;
                    }
                }

                for (mb, (_, a, b, c)) in active_be.iter().enumerate() {
                    if a.is_empty() {
                        continue;
                    }
                    let half = a.len() / 2;
                    let [m0, m1, m2, m3] = par::fold_range(
                        half,
                        1024,
                        || [BinExt::ZERO; 4],
                        |mut acc, k| {
                            let idx0 = 2 * k;
                            let eh = eq_hi0[idx0 >> lo_bits];
                            let lo = idx0 & lo_mask;
                            let e0 = eh * eq_lo0[lo];
                            let e1 = eh * eq_lo0[lo | 1];
                            let (a0, a1) = (a[idx0], a[idx0 + 1]);
                            let (b0, b1) = (b[idx0], b[idx0 + 1]);
                            let (c0, c1) = (c[idx0], c[idx0 + 1]);
                            acc[0] ^= e0 * ((a0 * b0) ^ c0);
                            acc[1] ^= e1 * ((a1 * b1) ^ c1);
                            let (de, da, db, dc) = (e0 ^ e1, a0 ^ a1, b0 ^ b1, c0 ^ c1);
                            acc[2] ^= (e0 ^ (x2 * de)) * (((a0 ^ (x2 * da)) * (b0 ^ (x2 * db))) ^ (c0 ^ (x2 * dc)));
                            acc[3] ^= (e0 ^ (x3 * de)) * (((a0 ^ (x3 * da)) * (b0 ^ (x3 * db))) ^ (c0 ^ (x3 * dc)));
                            acc
                        },
                        |[x0, x1, y2, y3], [z0, z1, w2, w3]| [x0 ^ z0, x1 ^ z1, y2 ^ w2, y3 ^ w3],
                    );
                    let am = alpha_pow[k_w + mb];
                    s0 ^= am * m0;
                    s1 ^= am * m1;
                    s2 ^= am * m2;
                    s3 ^= am * m3;
                }

                let mut outer = Vec::with_capacity(w_max);
                let mut r_outer = Vec::with_capacity(w_max);
                let msg0 = encode_round_evals(&[s0, s1, s2, s3]);
                t.absorb_ext(LABEL_UNI_OUTER, &msg0);
                let r0 = t.challenge_ext();
                outer.push(msg0);
                r_outer.push(r0);

                let mut eq_pref = BinExt::ONE ^ tau[0] ^ r0;
                finished_pref *= eq_pref * (BinExt::ONE ^ r0);

                let eq_lo1 = fold(&eq_lo0, r0);
                let half_lo = eq_lo1.len();
                let mut e_tbl = vec![BinExt::ZERO; eq_hi0.len() * half_lo];
                for (wi, &eh) in eq_hi0.iter().enumerate() {
                    if eh != BinExt::ZERO {
                        let base = wi * half_lo;
                        for p in 0..half_lo {
                            e_tbl[base + p] = eh * eq_lo1[p];
                        }
                    }
                }
                drop(eq_hi0);

                let fold_pair = [BinExt::ZERO, BinExt::ONE ^ r0, r0, BinExt::ONE];
                let mut active_w: Vec<(usize, Vec<BinExt>, Vec<BinExt>, Vec<BinExt>)> = Vec::with_capacity(k_w);
                for (wm, aw, bw, cw) in packed_w {
                    let half = 1usize << (wm - 1);
                    let mut a = vec![BinExt::ZERO; half];
                    let mut b = vec![BinExt::ZERO; half];
                    let mut c = vec![BinExt::ZERO; half];
                    for w_idx in 0..aw.len() {
                        let (av, bv, cv) = (aw[w_idx], bw[w_idx], cw[w_idx]);
                        if (av | bv | cv) == 0 {
                            continue;
                        }
                        let base = w_idx << 5;
                        for p in 0..32usize {
                            let sh = p << 1;
                            a[base | p] = fold_pair[((av >> sh) & 3) as usize];
                            b[base | p] = fold_pair[((bv >> sh) & 3) as usize];
                            c[base | p] = fold_pair[((cv >> sh) & 3) as usize];
                        }
                    }
                    active_w.push((wm, a, b, c));
                }

                for (mb, (wm, a, b, c)) in active_be.iter_mut().enumerate() {
                    if a.is_empty() {
                        continue;
                    }
                    fold_in_place(a, r0);
                    fold_in_place(b, r0);
                    fold_in_place(c, r0);
                    if *wm == 1 {
                        let (va, vb, vc) = (a[0], b[0], c[0]);
                        be_finals[mb] = [va, vb, vc];
                        finished_pref ^= alpha_pow[k_w + mb] * eq_pref * ((va * vb) ^ vc);
                        *a = Vec::new();
                        *b = Vec::new();
                        *c = Vec::new();
                    }
                }

                for round_idx in 1..w_max {
                    let (mut rs0, mut rs1, mut rs2, mut rs3) = if finished_pref == BinExt::ZERO {
                        (BinExt::ZERO, BinExt::ZERO, BinExt::ZERO, BinExt::ZERO)
                    } else {
                        let scale = finished_pref * suf_tau0[round_idx + 1];
                        let one_plus_tau = BinExt::ONE ^ tau[round_idx];
                        (
                            scale * one_plus_tau,
                            BinExt::ZERO,
                            scale * (one_plus_tau ^ x2) * (BinExt::ONE ^ x2),
                            scale * (one_plus_tau ^ x3) * (BinExt::ONE ^ x3),
                        )
                    };

                    for (idx, (_, a, b, c)) in active_w.iter().chain(&active_be).enumerate() {
                        if a.is_empty() {
                            continue;
                        }
                        let half = a.len() / 2;
                        let [m0, m1, m2, m3] = par::fold_range(
                            half,
                            1024,
                            || [BinExt::ZERO; 4],
                            |mut acc, k| {
                                let (e0, e1) = (e_tbl[2 * k], e_tbl[2 * k + 1]);
                                let (a0, a1) = (a[2 * k], a[2 * k + 1]);
                                let (b0, b1) = (b[2 * k], b[2 * k + 1]);
                                let (c0, c1) = (c[2 * k], c[2 * k + 1]);
                                acc[0] ^= e0 * ((a0 * b0) ^ c0);
                                acc[1] ^= e1 * ((a1 * b1) ^ c1);
                                let (de, da, db, dc) = (e0 ^ e1, a0 ^ a1, b0 ^ b1, c0 ^ c1);
                                acc[2] ^= (e0 ^ (x2 * de)) * (((a0 ^ (x2 * da)) * (b0 ^ (x2 * db))) ^ (c0 ^ (x2 * dc)));
                                acc[3] ^= (e0 ^ (x3 * de)) * (((a0 ^ (x3 * da)) * (b0 ^ (x3 * db))) ^ (c0 ^ (x3 * dc)));
                                acc
                            },
                            |[x0, x1, y2, y3], [z0, z1, w2, w3]| [x0 ^ z0, x1 ^ z1, y2 ^ w2, y3 ^ w3],
                        );
                        let am = alpha_pow[idx];
                        rs0 ^= am * m0;
                        rs1 ^= am * m1;
                        rs2 ^= am * m2;
                        rs3 ^= am * m3;
                    }

                    let msg = encode_round_evals(&[rs0, rs1, rs2, rs3]);
                    t.absorb_ext(LABEL_UNI_OUTER, &msg);
                    let r = t.challenge_ext();
                    outer.push(msg);
                    r_outer.push(r);

                    let eq_step = BinExt::ONE ^ tau[round_idx] ^ r;
                    finished_pref *= eq_step * (BinExt::ONE ^ r);
                    eq_pref *= eq_step;
                    fold_in_place(&mut e_tbl, r);

                    for (m, (wm, a, b, c)) in active_w.iter_mut().enumerate() {
                        if a.is_empty() {
                            continue;
                        }
                        fold_in_place(a, r);
                        fold_in_place(b, r);
                        fold_in_place(c, r);
                        if *wm == round_idx + 1 {
                            let (va, vb, vc) = (a[0], b[0], c[0]);
                            word_finals[m] = [va, vb, vc];
                            finished_pref ^= alpha_pow[m] * eq_pref * ((va * vb) ^ vc);
                            *a = Vec::new();
                            *b = Vec::new();
                            *c = Vec::new();
                        }
                    }
                    for (mb, (wm, a, b, c)) in active_be.iter_mut().enumerate() {
                        if a.is_empty() {
                            continue;
                        }
                        fold_in_place(a, r);
                        fold_in_place(b, r);
                        fold_in_place(c, r);
                        if *wm == round_idx + 1 {
                            let (va, vb, vc) = (a[0], b[0], c[0]);
                            be_finals[mb] = [va, vb, vc];
                            finished_pref ^= alpha_pow[k_w + mb] * eq_pref * ((va * vb) ^ vc);
                            *a = Vec::new();
                            *b = Vec::new();
                            *c = Vec::new();
                        }
                    }
                }
                for fin in &word_finals {
                    t.absorb_ext(LABEL_UNI_W_FINALS, fin);
                }
                for fin in &be_finals {
                    t.absorb_ext(LABEL_UNI_BE_FINALS, fin);
                }
                (outer, r_outer, word_finals, be_finals)
            }
        } else {
            (Vec::new(), Vec::new(), Vec::new(), Vec::new())
        };

        // 2b. Optional BinExt-native SelfShout sumchecks (folded into single inner sumcheck below!).
        let bshout_res = self.spec.bshout.as_ref().map(|bs| bs.prove(layout, table.words, t));
        // 2c. Optional RingFrob 5-layer binary-tree GKR (folded into single inner sumcheck below!).
        let rf_res = self.spec.ring_frob.as_ref().map(|rf| rf.prove(layout, table.words, t));
        // 2d. Optional Radix-4 Additive FFT GKR (folded into single inner sumcheck below!).
        let fft_res = self.spec.fft_gkr.as_ref().map(|fg| fg.prove(layout, table.words, t));
        // 2e. Optional RefillEval linear fold (folded into single inner sumcheck below!).
        let re_res = self.spec.refill_eval.as_ref().map(|re| re.prove(layout, table.words, t));

        // 3. Draw inner batching & sub-protocol challenges.
        let alpha_in = t.challenge_ext();
        let mut a_cur = BinExt::ONE;
        let mut next_a = || {
            let v = a_cur;
            a_cur *= alpha_in;
            v
        };

        let n_bits = 1usize << layout.bit_vars();
        let mut w_table = vec![BinExt::ZERO; n_bits];

        // 3a. Prior claims folded directly into `w_table`.
        for (z, _) in self.prior_claims {
            let sc = next_a();
            let eq_z = eq_table(z);
            par::for_each_chunk_mut(&mut w_table, 1 << 13, |off, chunk| {
                for (i, slot) in chunk.iter_mut().enumerate() {
                    *slot ^= sc * eq_z[off + i];
                }
            });
        }

        // 3b. Word regions inner weights (shared `gamma_w` across disjoint word regions!).
        if k_w > 0 {
            let gamma = t.challenge_ext();
            let g2 = gamma.square();
            let eq_r_j = eq_table(&r_outer[..BIT_VARS]);
            for reg in &self.spec.word_regions {
                let sc = next_a();
                let rv = reg.row_vars();
                let eq_r_i = eq_table(&r_outer[BIT_VARS..BIT_VARS + rv]);
                let r_lane = &r_outer[BIT_VARS + rv..BIT_VARS + rv + reg.lane_vars];
                let eq_r_lane = eq_table(r_lane);
                let seg_bit_start = layout.segment(reg.seg).offset;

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
                                    let coeff = eg * eq_range_sum(r_lane, row.active_start, row.active_count);
                                    let base = seg_bit_start + ((((fl as usize) << reg.word_vars) | (term.word_idx as usize)) << BIT_VARS);
                                    for dst_bit in 0..64 {
                                        if let Some(src_bit) = term.op.src_bit(dst_bit) {
                                            w_table[base | src_bit] ^= coeff * eq_r_j[dst_bit];
                                        }
                                    }
                                }
                                _ => {
                                    for l in row.active_start..row.active_start + row.active_count {
                                        let coeff = eg * eq_r_lane[l];
                                        let dst_l = term.lane_ref.resolve(l);
                                        let base = seg_bit_start + (((dst_l << reg.word_vars) | (term.word_idx as usize)) << BIT_VARS);
                                        for dst_bit in 0..64 {
                                            if let Some(src_bit) = term.op.src_bit(dst_bit) {
                                                w_table[base | src_bit] ^= coeff * eq_r_j[dst_bit];
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                    if let Some(bc) = row.b_cross {
                        let eg = ei * gamma;
                        let bc_bit_start = layout.segment(bc.seg).offset;
                        for l in row.active_start..row.active_start + row.active_count {
                            let coeff = eg * eq_r_lane[l];
                            let bl = bc.lane_base + (l - row.active_start);
                            let base = bc_bit_start + (((bl << bc.word_vars) | (bc.word_idx as usize)) << BIT_VARS);
                            for dst_bit in 0..64 {
                                if let Some(src_bit) = bc.op.src_bit(dst_bit) {
                                    w_table[base | src_bit] ^= coeff * eq_r_j[dst_bit];
                                }
                            }
                        }
                    }
                }
            }
        }

        // 3c. BinExt regions inner weights (shared `gamma_be` & shared canonical tail point!).
        if k_be > 0 {
            let gamma = t.challenge_ext();
            let g2 = gamma.square();
            let g3 = g2 * gamma;
            let max_sv = self.spec.binext_regions.iter().map(|r| r.slot_vars).max().unwrap_or(0);
            let max_lv = self.spec.binext_regions.iter().map(|r| r.lane_vars).max().unwrap_or(0);
            let tau_tail_bit = t.challenge_exts(SLOT_BIT_VARS);
            let tau_tail_slot_all = t.challenge_exts(max_sv);
            let tau_tail_lane_all = t.challenge_exts(max_lv);
            let eq_tb = eq_table(&tau_tail_bit);

            for reg in &self.spec.binext_regions {
                let sc = next_a();
                let tau_tail_slot = &tau_tail_slot_all[..reg.slot_vars];
                let tau_tail_lane = &tau_tail_lane_all[..reg.lane_vars];

                let rv = reg.row_vars();
                let r_i = &r_outer[..rv];
                let r_lane = &r_outer[rv..rv + reg.lane_vars];
                let eq_r_i = eq_table(r_i);
                let eq_r_lane = eq_table(r_lane);
                let seg_bit_start = layout.segment(reg.seg).offset;

                let n_lanes = reg.num_lanes();
                let n_slots = reg.num_slots();

                let mut slot_id = vec![BinExt::ZERO; n_lanes * n_slots];
                let mut frob_acc: Vec<(usize, u16, BinExt)> = Vec::new();
                let mut gf64_acc: Vec<(usize, u8, u16, BinExt)> = Vec::new();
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
                                    let coeff = eg * eq_range_sum(r_lane, row.active_start, row.active_count);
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
                for (dst, &coeff) in slot_id.iter().enumerate() {
                    if coeff != BinExt::ZERO {
                        let off = seg_bit_start + (dst << SLOT_BIT_VARS);
                        expand_binext_frob_weights(&mut w_table[off..off + BINEXT_BITS], 0, coeff);
                    }
                }
                if !frob_acc.is_empty() {
                    frob_acc.sort_unstable_by_key(|&(d, f, _)| (d, f));
                    let mut idx = 0;
                    while idx < frob_acc.len() {
                        let (dst, f, mut coeff) = frob_acc[idx];
                        idx += 1;
                        while idx < frob_acc.len() && frob_acc[idx].0 == dst && frob_acc[idx].1 == f {
                            coeff ^= frob_acc[idx].2;
                            idx += 1;
                        }
                        if coeff != BinExt::ZERO {
                            let off = seg_bit_start + (dst << SLOT_BIT_VARS);
                            expand_binext_frob_weights(&mut w_table[off..off + BINEXT_BITS], f, coeff);
                        }
                    }
                }
                if !gf64_acc.is_empty() {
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
                            let off = seg_bit_start + (dst << SLOT_BIT_VARS) + ((w as usize) << BIT_VARS);
                            expand_gf64_frob_weights(&mut w_table[off..off + 64], f, coeff);
                        }
                    }
                }

                let eq_ts = eq_table(tau_tail_slot);
                let eq_tl = eq_table(tau_tail_lane);
                let (t_start, t_end) = reg.tail_lane_range();
                for l in t_start..t_end {
                    let gl = sc * g3 * eq_tl[l];
                    for s in 0..n_slots {
                        if reg.is_packed_gf64_slot(s) {
                            continue;
                        }
                        let es = gl * eq_ts[s];
                        if es == BinExt::ZERO {
                            continue;
                        }
                        let off = seg_bit_start + (((l << reg.slot_vars) | s) << SLOT_BIT_VARS);
                        for b in BINEXT_BITS..(1usize << SLOT_BIT_VARS) {
                            w_table[off | b] ^= es * eq_tb[b];
                        }
                    }
                }
            }
        }

        // 3d. Link ranges, link triples, and dynamic public statement word pins (shared `tau_r, tau_l, tau_p`!).
        let sc_link = next_a();
        let (r_vars, l_vars, p_vars) = self.spec.link_dims();
        let tau_b = t.challenge_exts(BIT_VARS);
        let tau_r = t.challenge_exts(r_vars);
        let tau_l = t.challenge_exts(l_vars);
        let tau_p = t.challenge_exts(p_vars);
        let beta_t = t.challenge_ext();
        let beta_f = t.challenge_ext();

        let eq_tb = eq_table(&tau_b);
        let eq_tr = eq_table(&tau_r);
        let eq_tl = eq_table(&tau_l);
        let eq_tp = eq_table(&tau_p);

        let mut w_word = vec![BinExt::ZERO; layout.words()];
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
                    w_word[s_off + sw] ^= wt;
                    w_word[d_off + dw] ^= wt;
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
                    w_word[a_off + aw] ^= wt;
                    w_word[b_off + bw] ^= wt;
                    w_word[c_off + cw] ^= wt;
                }
            }
        }
        for (wi, &ww) in w_word.iter().enumerate() {
            if ww != BinExt::ZERO {
                let base = wi << BIT_VARS;
                for b in 0..64 {
                    w_table[base | b] ^= ww * eq_tb[b];
                }
            }
        }
        drop(w_word);
        for (fi, &wp) in self.spec.dynamic_positions.iter().enumerate() {
            let coeff = sc_link * beta_f * eq_tr[fi];
            if coeff != BinExt::ZERO {
                let base = wp << BIT_VARS;
                expand_gf64_frob_weights(&mut w_table[base..base + 64], 0, coeff);
            }
        }

        // 3e. Optional BinExtShout linear obligations.
        let bshout_proof = if let (Some(bs), Some((bs_proof, bs_ob))) = (&self.spec.bshout, bshout_res) {
            let sc_arena = next_a();
            let sc_val = next_a();
            let sc_ind = next_a();
            bs.accumulate_weights(layout, &bs_ob, sc_arena, sc_val, sc_ind, &mut w_table);
            Some(bs_proof)
        } else {
            None
        };

        // 3e'. Optional RingFrobGkr linear obligations.
        let ring_frob_proof = if let (Some(rf), Some((rf_proof, rf_ob))) = (&self.spec.ring_frob, rf_res) {
            let sc_rf = next_a();
            rf.accumulate_weights(layout, &rf_ob, sc_rf, &mut w_table);
            Some(rf_proof)
        } else {
            None
        };

        // 3e''. Optional Radix4FftGkr linear obligations.
        let fft_gkr_proof = if let (Some(fg), Some((fg_proof, fg_ob))) = (&self.spec.fft_gkr, fft_res) {
            let sc_cw = next_a();
            let sc_coeffs = next_a();
            fg.accumulate_weights(layout, &fg_ob, sc_cw, sc_coeffs, &mut w_table);
            Some(fg_proof)
        } else {
            None
        };

        // 3e'''. Optional RefillEval linear obligations.
        let refill_eval_proof = if let (Some(re), Some((re_proof, re_ob))) = (&self.spec.refill_eval, re_res) {
            let sc_re = next_a();
            re.accumulate_weights(layout, &re_ob, sc_re, &mut w_table);
            Some(re_proof)
        } else {
            None
        };

        // 3f. Optional BinTranscript byte-stream & refill-squeeze identity.
        if let Some(ts) = &self.spec.transcript {
            let sc_tr = next_a();
            let zeta = t.challenge_ext();
            let eta = t.challenge_ext();
            let refill_scale = t.challenge_ext();
            ts.accumulate_weights(layout, sc_tr, zeta, eta, refill_scale, &mut w_table);
        }

        // 3g. Optional SqueezeCheckSpec polynomial squeeze-stream binding (homogeneous, target += 0).
        if let Some(sq) = &self.spec.squeeze {
            let sc_sq = next_a();
            let zeta_sqz = t.challenge_ext();
            sq.accumulate_weights(layout, sc_sq, zeta_sqz, &mut w_table);
        }

        // 4. Single whole-table degree-2 inner sumcheck!
        let (inner, rho, table_val) = prove_quad_bits_par(w_table, table.words, LABEL_UNI_INNER, t);
        t.absorb_ext(LABEL_UNI_VAL, &[table_val]);

        Ok((
            UnifiedStepProof {
                outer,
                word_finals,
                be_finals,
                bshout: bshout_proof,
                ring_frob: ring_frob_proof,
                fft_gkr: fft_gkr_proof,
                refill_eval: refill_eval_proof,
                inner,
                table_val,
            },
            vec![(rho, table_val)],
        ))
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
        self.bind_header(layout, t)?;
        let k_w = self.spec.word_regions.len();
        let k_be = self.spec.binext_regions.len();
        let k_total = k_w + k_be;
        if proof.word_finals.len() != k_w || proof.be_finals.len() != k_be {
            return Err(UnifiedError::Shape);
        }

        // 1. Merged ragged outer sumcheck verification.
        let r_outer = if k_total > 0 {
            let w_max = self.spec.max_outer_vars();
            let tau = t.challenge_exts(w_max);
            let alpha = t.challenge_ext();
            let (r_outer, f_outer) =
                verify_rounds(t.inner_mut(), LABEL_UNI_OUTER, BinExt::ZERO, &proof.outer, w_max, 3)
                    .ok_or(UnifiedError::Shape)?;
            for fin in &proof.word_finals {
                t.absorb_ext(LABEL_UNI_W_FINALS, fin);
            }
            for fin in &proof.be_finals {
                t.absorb_ext(LABEL_UNI_BE_FINALS, fin);
            }
            let eq_all = eq_eval(&tau, &r_outer);
            let mut suf_1_r = vec![BinExt::ONE; w_max + 1];
            for q in (0..w_max).rev() {
                suf_1_r[q] = suf_1_r[q + 1] * (BinExt::ONE ^ r_outer[q]);
            }
            let mut expected = BinExt::ZERO;
            let mut ap = BinExt::ONE;
            for (m, reg) in self.spec.word_regions.iter().enumerate() {
                let [va, vb, vc] = proof.word_finals[m];
                expected ^= ap * eq_all * suf_1_r[reg.outer_vars()] * ((va * vb) ^ vc);
                ap *= alpha;
            }
            for (mb, reg) in self.spec.binext_regions.iter().enumerate() {
                let [va, vb, vc] = proof.be_finals[mb];
                expected ^= ap * eq_all * suf_1_r[reg.outer_vars()] * ((va * vb) ^ vc);
                ap *= alpha;
            }
            if f_outer != expected {
                return Err(UnifiedError::OuterFinal);
            }
            r_outer
        } else {
            if !proof.outer.is_empty() {
                return Err(UnifiedError::Shape);
            }
            Vec::new()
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
            (Some(fg), Some(fg_proof)) => Some(fg.verify(fg_proof, t).ok_or(UnifiedError::Shape)?),
            (None, None) => None,
            _ => return Err(UnifiedError::Shape),
        };
        // 2e. Optional RefillEval verification.
        let re_ob = match (&self.spec.refill_eval, &proof.refill_eval) {
            (Some(re), Some(re_proof)) => Some(re.verify(re_proof, t).ok_or(UnifiedError::Shape)?),
            (None, None) => None,
            _ => return Err(UnifiedError::Shape),
        };

        // 3. Draw inner challenges & accumulate scalar target.
        let alpha_in = t.challenge_ext();
        let mut a_cur = BinExt::ONE;
        let mut next_a = || {
            let v = a_cur;
            a_cur *= alpha_in;
            v
        };

        let mut target = BinExt::ZERO;

        let mut prior_scales = Vec::with_capacity(self.prior_claims.len());
        for (_, v) in self.prior_claims {
            let sc = next_a();
            target ^= sc * *v;
            prior_scales.push(sc);
        }

        let (word_gamma, word_scales, eq_r_j) = if k_w > 0 {
            let gamma = t.challenge_ext();
            let g2 = gamma.square();
            let eq_r_j = eq_table(&r_outer[..BIT_VARS]);
            let mut scales = Vec::with_capacity(k_w);
            for (m, reg) in self.spec.word_regions.iter().enumerate() {
                let sc = next_a();
                let rv = reg.row_vars();
                let r_i = &r_outer[BIT_VARS..BIT_VARS + rv];
                let r_lane = &r_outer[BIT_VARS + rv..BIT_VARS + rv + reg.lane_vars];
                let const_sum = StructuredWordCo::eval_region_const_sum(reg, &eq_r_j, r_i, r_lane, gamma);
                let [va, vb, vc] = proof.word_finals[m];
                target ^= sc * (va ^ (gamma * vb) ^ (g2 * vc) ^ const_sum);
                scales.push(sc);
            }
            (Some(gamma), scales, eq_r_j)
        } else {
            (None, Vec::new(), Vec::new())
        };

        let (be_gamma, shared_tail, be_scales) = if k_be > 0 {
            let gamma = t.challenge_ext();
            let g2 = gamma.square();
            let max_sv = self.spec.binext_regions.iter().map(|r| r.slot_vars).max().unwrap_or(0);
            let max_lv = self.spec.binext_regions.iter().map(|r| r.lane_vars).max().unwrap_or(0);
            let tail = (t.challenge_exts(SLOT_BIT_VARS), t.challenge_exts(max_sv), t.challenge_exts(max_lv));
            let mut scales = Vec::with_capacity(k_be);
            for (m, reg) in self.spec.binext_regions.iter().enumerate() {
                let sc = next_a();
                let rv = reg.row_vars();
                let r_i = &r_outer[..rv];
                let r_lane = &r_outer[rv..rv + reg.lane_vars];
                let const_sum = RowSimdBinExtCo::eval_region_const_sum(reg, r_i, r_lane, gamma);
                let [va, vb, vc] = proof.be_finals[m];
                target ^= sc * (va ^ (gamma * vb) ^ (g2 * vc) ^ const_sum);
                scales.push(sc);
            }
            (Some(gamma), Some(tail), scales)
        } else {
            (None, None, Vec::new())
        };

        let sc_link = next_a();
        let (r_vars, l_vars, p_vars) = self.spec.link_dims();
        let tau_b = t.challenge_exts(BIT_VARS);
        let tau_r = t.challenge_exts(r_vars);
        let tau_l = t.challenge_exts(l_vars);
        let tau_p = t.challenge_exts(p_vars);
        let beta_t = t.challenge_ext();
        let beta_f = t.challenge_ext();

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
            target ^= (sc_cw * ob.cw_val) ^ (sc_coeffs * ob.coeffs_val);
            Some((sc_cw, sc_coeffs))
        } else {
            None
        };

        let re_scale = if let Some(ob) = &re_ob {
            let sc_re = next_a();
            target ^= sc_re * ob.linear_target;
            Some(sc_re)
        } else {
            None
        };

        let tr_params = if let Some(ts) = &self.spec.transcript {
            let sc_tr = next_a();
            let zeta = t.challenge_ext();
            let eta = t.challenge_ext();
            let refill_scale = t.challenge_ext();
            target ^= sc_tr * ts.eval_public_target(zeta, eta, refill_scale);
            Some((sc_tr, zeta, eta, refill_scale))
        } else {
            None
        };

        let sq_params = if self.spec.squeeze.is_some() {
            let sc_sq = next_a();
            let zeta_sqz = t.challenge_ext();
            Some((sc_sq, zeta_sqz))
        } else {
            None
        };

        // 4. Verify single whole-table inner sumcheck.
        let (rho, f_inner) =
            verify_quad_inner(target, &proof.inner, layout.bit_vars(), LABEL_UNI_INNER, t)
                .ok_or(UnifiedError::Shape)?;
        t.absorb_ext(LABEL_UNI_VAL, &[proof.table_val]);

        // 5. Evaluate total analytical weight `W_total(rho)`.
        let mut w_total = BinExt::ZERO;

        for ((z, _), &sc) in self.prior_claims.iter().zip(&prior_scales) {
            w_total ^= sc * eq_eval(z, &rho);
        }

        if let Some(gamma) = word_gamma {
            for (reg, &sc) in self.spec.word_regions.iter().zip(&word_scales) {
                let rv = reg.row_vars();
                let r_i = &r_outer[BIT_VARS..BIT_VARS + rv];
                let r_lane = &r_outer[BIT_VARS + rv..BIT_VARS + rv + reg.lane_vars];
                let seg_w = StructuredWordCo::eval_region_weight(reg, &eq_r_j, r_i, r_lane, &rho[..reg.segment_vars()], gamma);
                w_total ^= sc * seg_selector_eq(layout, reg.seg, &rho) * seg_w;
                if reg.rows.iter().any(|r| r.b_cross.is_some()) {
                    let eq_r_i = eq_table(r_i);
                    let eq_rho_j = eq_table(&rho[..BIT_VARS]);
                    for (i, row) in reg.rows.iter().enumerate() {
                        if let Some(bc) = row.b_cross {
                            if row.active_count == 0 {
                                continue;
                            }
                            let bc_sel = seg_selector_eq(layout, bc.seg, &rho);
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
                w_total ^= sc * seg_selector_eq(layout, reg.seg, &rho) * seg_w;
            }
        }

        {
            let rho_lo = &rho[..BIT_VARS];
            let rho_hi = &rho[BIT_VARS..];
            let eq_lo = eq_eval(&tau_b, rho_lo);
            let eq_tp = eq_table(&tau_p);
            let mut w_link = BinExt::ZERO;

            for (ri, r) in self.spec.link_ranges.iter().enumerate() {
                let er = eq_tr[ri];
                if er == BinExt::ZERO || r.count == 0 {
                    continue;
                }
                let s_start = layout.word_range(r.src_seg).start + r.src_word_base;
                let d_start = layout.word_range(r.dst_seg).start + r.dst_word_base;
                for (pi, &(sw, dw)) in r.word_pairs.iter().enumerate() {
                    let s_w = eval_strided_word_sum(&tau_l, rho_hi, s_start + sw, r.src_stride_log, r.count);
                    let d_w = eval_strided_word_sum(&tau_l, rho_hi, d_start + dw, r.dst_stride_log, r.count);
                    w_link ^= (er * eq_tp[pi]) * (s_w ^ d_w);
                }
            }
            for (ti, r) in self.spec.link_triples.iter().enumerate() {
                let et = beta_t * eq_tr[ti];
                if et == BinExt::ZERO || r.count == 0 {
                    continue;
                }
                let a_start = layout.word_range(r.a_seg).start + r.a_word_base;
                let b_start = layout.word_range(r.b_seg).start + r.b_word_base;
                let c_start = layout.word_range(r.c_seg).start + r.c_word_base;
                for (pi, &(aw, bw, cw)) in r.word_triples.iter().enumerate() {
                    let aw_s = eval_strided_word_sum(&tau_l, rho_hi, a_start + aw, r.a_stride_log, r.count);
                    let bw_s = eval_strided_word_sum(&tau_l, rho_hi, b_start + bw, r.b_stride_log, r.count);
                    let cw_s = eval_strided_word_sum(&tau_l, rho_hi, c_start + cw, r.c_stride_log, r.count);
                    w_link ^= (et * eq_tp[pi]) * (aw_s ^ bw_s ^ cw_s);
                }
            }
            let mut w_dyn = BinExt::ZERO;
            for (fi, &wp) in self.spec.dynamic_positions.iter().enumerate() {
                w_dyn ^= eq_tr[fi] * eq_at_index(rho_hi, wp);
            }
            w_total ^= sc_link * ((eq_lo * w_link) ^ (beta_f * tilde_beta_gf64(0, rho_lo) * w_dyn));
        }

        if let (Some(bs), Some(ob), Some((sc_a, sc_v, sc_i))) = (&self.spec.bshout, &bshout_ob, bshout_scales) {
            w_total ^= bs.eval_weight(layout, ob, sc_a, sc_v, sc_i, &rho);
        }

        if let (Some(rf), Some(ob), Some(sc_rf)) = (&self.spec.ring_frob, &rf_ob, rf_scale) {
            w_total ^= rf.eval_weight(layout, ob, sc_rf, &rho);
        }

        if let (Some(fg), Some(ob), Some((sc_cw, sc_coeffs))) = (&self.spec.fft_gkr, &fft_ob, fft_scales) {
            w_total ^= fg.eval_weight(layout, ob, sc_cw, sc_coeffs, &rho);
        }

        if let (Some(re), Some(ob), Some(sc_re)) = (&self.spec.refill_eval, &re_ob, re_scale) {
            w_total ^= re.eval_weight(layout, ob, sc_re, &rho);
        }

        if let (Some(ts), Some((sc_tr, zeta, eta, refill_scale))) = (&self.spec.transcript, tr_params) {
            w_total ^= ts.eval_weight(layout, sc_tr, zeta, eta, refill_scale, &rho);
        }

        if let (Some(sq), Some((sc_sq, zeta_sqz))) = (&self.spec.squeeze, sq_params) {
            w_total ^= sq.eval_weight(layout, sc_sq, zeta_sqz, &rho);
        }

        if f_inner != w_total * proof.table_val {
            return Err(UnifiedError::InnerFinal);
        }
        Ok(vec![(rho, proof.table_val)])
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::structured::{RowBinExtLin, RowBinExtTerm, StructWordLin, StructWordTerm};
    use crate::transcript_tape::{HK_WORDS, RATE_WORDS, TranscriptRecorder};
    use dsig_binfield::BinTarget;
    use dsig_field::rng::SplitMix64;
    use dsig_spine::word_ops::ShiftOp;
    use dsig_spine::{KeccakCo, SpineProver, SpineVerifier, keccak::Variant};

    #[test]
    fn unified_step_co_combines_word_binext_links_transcript_and_prior_claims() {
        let mut rng = SplitMix64::new(0x1234_5678);
        let mut rand_ext = || BinExt([(); 5].map(|_| GF2_64(rng.next_u64())));

        // Layout: keccak (128 perms -> 19), alg (16 lanes x 4 slots -> 15), hk (64 lanes x 32 words -> 17), tail (32w -> 11)
        let layout = Layout::new(&[("keccak", 19), ("alg", 15), ("hk", 17), ("tail", 11)]).unwrap();
        let k_seg = layout.id("keccak").unwrap();
        let alg_seg = layout.id("alg").unwrap();
        let hk_seg = layout.id("hk").unwrap();
        let tail_seg = layout.id("tail").unwrap();

        let mut words = vec![0u64; layout.words()];

        // Fill alg: lanes 0..8 compute slot1 = slot0 * fixed(0, slot3) and slot2 = slot0 ^ slot1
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
            rec.absorb_witness_exts(b"r", alg_seg, l * 32, &[x]);
            let _ = rec.challenge_ext();
        }
        let trace = rec.finish();
        let t_abs = trace.absorb_inputs.len();
        let t_refill = trace.squeeze_inputs.len();
        assert!(t_abs + t_refill <= 128);

        let mut zero_out = [0u64; 25];
        dsig_field::keccak::keccak_p(&mut zero_out, 12);
        let mut k_in = vec![[0u64; 25]; 128];
        let mut k_out = vec![zero_out; 128];
        for a in 0..t_abs {
            k_in[a] = trace.absorb_inputs[a];
            k_out[a] = trace.absorb_outputs[a];
        }
        for k in 0..t_refill {
            k_in[t_abs + k] = trace.squeeze_inputs[k];
            k_out[t_abs + k] = trace.squeeze_outputs[k];
        }
        words[layout.word_range(k_seg)].copy_from_slice(&dsig_keccak_gkr::stacked_boundary_words(&k_in, &k_out));

        let hk_start = layout.word_range(hk_seg).start;
        for (k, hk) in trace.hk_words.iter().enumerate() {
            words[hk_start + k * 32..hk_start + k * 32 + HK_WORDS].copy_from_slice(hk);
        }
        let tail_start = layout.word_range(tail_seg).start;
        words[tail_start..tail_start + RATE_WORDS].copy_from_slice(&trace.tail_block);

        // Co-resident StructuredWordRegion on S_KECCAK checking absorb capacity chaining!
        let mut k_wreg = StructWordRegion::new(k_seg, 8, 5); // 256 half-states x 32 words
        for w in 17..25u32 {
            k_wreg.push_xor(0, 1, StructWordLin::same(w));
            if t_abs > 1 {
                k_wreg.push_xor(
                    1,
                    t_abs - 1,
                    StructWordLin::same(w).with_term(StructWordTerm::shifted(w, ShiftOp::Id, 128 - 1)),
                );
            }
        }

        // Put a 3-way XOR check: tail[20] = alg[0].limb0 ^ alg[1].limb0
        words[tail_start + 20] = words[alg_start] ^ words[alg_start + 32];
        let pub_word_pos = tail_start + 21;
        let pub_word_val = 0xCAFE_BABE_1337_0042u64;
        words[pub_word_pos] = pub_word_val;

        let ts_spec = TranscriptCheckSpec {
            keccak_seg: k_seg,
            hk_seg,
            hk_base_word: 0,
            hk_stride_words: 32,
            tail_seg,
            tail_base_word: 0,
            t_abs,
            t_refill,
            tail_len: trace.tail_len,
            refills: trace.refills,
            const_runs: trace.const_runs,
            const_bytes_table: None,
            witness_spans: TranscriptCheckSpec::coalesce_spans(&trace.witness_spans),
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
                c_seg: tail_seg,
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
            refill_eval: None,
            transcript: Some(ts_spec),
            squeeze: None,
        };
        assert!(spec.check_witness(&Bits { layout: &layout, words: &words }, &[pub_word_val]).is_ok());

        let keccak_co = KeccakCo { variant: Variant::TurboShake12, seg: k_seg, instances: 128 };
        let vk_digest = [0x5Au8; 50];

        let run = |tbl: Vec<u64>, dyn_val: u64| -> Result<(), ()> {
            let mut xrng = XofRng::from_seed([77; 32]);
            let mut tp = BinTranscript::new(b"uni-test");
            let mut sp = SpineProver::commit(layout.clone(), tbl, BinTarget::Classical128, b"u", &mut tp).unwrap();
            let k_proof = sp.run(&keccak_co, &mut xrng, &mut tp).unwrap();
            let prior = sp.take_claims();
            assert_eq!(prior.len(), 2);
            let uni = UnifiedStepCo { spec: &spec, vk_digest, dynamic_values: &[dyn_val], prior_claims: &prior };
            let u_proof = sp.run(&uni, &mut xrng, &mut tp).unwrap();
            assert_eq!(sp.claims(), 1, "unified coprocessor collapses prior + internal checks to 1 claim!");
            let op = sp.open(&mut tp).unwrap();

            assert_eq!(UnifiedStepProof::from_bytes(&u_proof.to_bytes()).unwrap(), u_proof);

            let mut tv = BinTranscript::new(b"uni-test");
            let mut sv = SpineVerifier::new(layout.clone(), &op.commitment, BinTarget::Classical128, b"u", &mut tv).unwrap();
            sv.run(&keccak_co, &k_proof, &mut tv).map_err(|_| ())?;
            let v_prior = sv.take_claims();
            let v_uni = UnifiedStepCo { spec: &spec, vk_digest, dynamic_values: &[dyn_val], prior_claims: &v_prior };
            sv.run(&v_uni, &u_proof, &mut tv).map_err(|_| ())?;
            sv.finish(&op.pcs, &mut tv).map_err(|_| ())
        };

        assert!(run(words.clone(), pub_word_val).is_ok());
        // Tamper dynamic public statement value -> rejected!
        assert!(run(words.clone(), pub_word_val ^ 1).is_err());
        // Tamper 3-way XOR word -> rejected!
        let mut bad_xor = words.clone();
        bad_xor[tail_start + 20] ^= 1;
        assert!(run(bad_xor, pub_word_val).is_err());
        // Tamper H_k transcript tail -> rejected!
        let mut bad_hk = words;
        bad_hk[hk_start + 1] ^= 1;
        assert!(run(bad_hk, pub_word_val).is_err());
    }
}
