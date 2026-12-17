//! Transcript and chained sumchecks of the one-table SFR2 and SFQ1 unified arguments.
//! The caller links the four prior claims, binds the initial and final
//! evaluations and supplies the outer, lookup and FFT terminal equations.
use crate::bshout::BinExtShoutProof;
use crate::fft_gkr::{Radix4FftGkrProof, Radix4FftLayerProof};
use crate::gadgets::{
    SumcheckHighDegLayout, emit_sumcheck_deg2_rows, emit_sumcheck_deg3_rows,
    emit_sumcheck_deg4_monomial_rows, fill_sumcheck_deg2, fill_sumcheck_deg3,
    fill_sumcheck_deg4_monomial,
};
use crate::structured::{RowBinExtLin as L, RowBinExtRegion as Region, RowBinExtTerm as T};
use crate::transcript_tape::{SqueezeDstSpan, TranscriptRecorder};
use crate::unified::{UnifiedStepProof, UnifiedStepSpec};
use dsig_binfield::{BinExt as E, GF2_64};
use dsig_slab::{Claim, Layout, SegId};

pub const SEGMENT_VARS: usize = 22;
pub const PRIOR_WORD: usize = 0;
pub const PIN_WORD: usize = 128 * 8;

/// Segment-relative raw pin address for the SFQ1 child statement.
/// Slots 0..128 contain the four prior claims in both shapes.
pub fn compact_pin_word(i: usize) -> usize {
    PIN_WORD + (i / 5) * 8 + i % 5
}

const DIM: usize = 29;
/// Table variables of a compact child: 27, or 28 in a registration whose
/// keys verify two children.
const COMPACT_DIMS: std::ops::RangeInclusive<usize> = 27..=28;
const PRODUCT: SumcheckHighDegLayout = SumcheckHighDegLayout {
    base_lane: 64,
    count: 10,
    deg: 8,
};
const OUTER: usize = 256;
const K: usize = 288;
const OH: usize = 304;
const FFT: usize = 320;
const SCRATCH: usize = 384;
pub(super) const INNER: usize = 448;
const FREE: usize = 480 * 8;

/// Segment-relative BinExt slot numbers, with eight u64 words per slot.
#[derive(Default)]
pub struct Slots {
    pub alpha_outer: usize,
    pub outer_final: usize,
    pub bs_read: usize,
    pub bs_k_final: usize,
    pub bs_t_val: usize,
    pub bs_e_val: usize,
    pub bs_prod_final: usize,
    pub bs_beta: usize,
    pub bs_oh_final: usize,
    pub bs_gamma_ind: usize,
    pub fft_cw_val: usize,
    pub fft_coeffs_val: usize,
    pub alpha_in: usize,
    pub gamma_w: usize,
    pub gamma_be: usize,
    pub beta_t: usize,
    pub beta_f: usize,
    pub tr_zeta: usize,
    pub tr_eta: usize,
    pub sq_zeta: usize,
    pub inner_init: usize,
    pub inner_final: usize,
    pub table_val: usize,
    pub tau_outer: Vec<usize>,
    pub r_outer: Vec<usize>,
    pub bs_tau_i: Vec<usize>,
    pub bs_r_k: Vec<usize>,
    pub bs_r_i: Vec<usize>,
    pub bs_tau_m: Vec<usize>,
    pub bs_tau_i2: Vec<usize>,
    pub bs_zp: Vec<usize>,
    pub fft_r0: Vec<usize>,
    /// The block coordinate of a child whose FFT covers several codewords.
    pub fft_batch: Vec<usize>,
    pub fft_initial: Vec<usize>,
    pub fft_final: Vec<usize>,
    pub tail_bit: Vec<usize>,
    pub tail_slot: Vec<usize>,
    pub tail_lane: Vec<usize>,
    pub tau_b: Vec<usize>,
    pub tau_r: Vec<usize>,
    pub tau_l: Vec<usize>,
    pub tau_p: Vec<usize>,
    pub rho: Vec<usize>,
    pub bs_prod_finals: [usize; 7],
    pub bs_oh_finals: [usize; 6],
    pub fft_rho: Vec<Vec<usize>>,
    pub fft_finals: Vec<[usize; 4]>,
    pub fft_betas: Vec<[usize; 2]>,
    pub word_finals: Vec<[usize; 3]>,
    pub be_finals: Vec<[usize; 3]>,
}
pub struct Ports {
    pub slots: Slots,
    pub point: Vec<E>,
    pub value: E,
    pub point_word: usize,
    pub value_word: usize,
}

// Width and the optional lookup are both fixed by the registered child,
// whose table has `dim` variables. No witness field can select a shorter
// branch or change the pin packing.
fn shape(child_spec: &UnifiedStepSpec, dim: usize) -> Result<(usize, usize), String> {
    match (child_spec.bshout.is_some(), dim) {
        (true, DIM) => Ok((6, 15)),
        (false, d) if COMPACT_DIMS.contains(&d) => Ok((5, 13)),
        _ => Err("unsupported unified child width".into()),
    }
}

/// Zero messages of the shape a child with a `dim`-variable table sends.
pub fn dummy(child_spec: &UnifiedStepSpec, dim: usize) -> Result<UnifiedStepProof, String> {
    let (layers, d_final) = shape(child_spec, dim)?;
    let z = E::ZERO;
    Ok(UnifiedStepProof {
        outer: vec![vec![z; 3]; child_spec.max_outer_vars()],
        word_finals: vec![[z; 3]; child_spec.word_regions.len()],
        be_finals: vec![[z; 3]; child_spec.binext_regions.len()],
        bshout: child_spec.bshout.as_ref().map(|_| BinExtShoutProof {
            read: z,
            k_rounds: vec![[z; 2]; 14],
            t_val: z,
            e_val: z,
            prod_rounds: vec![vec![z; 8]; 10],
            prod_finals: vec![z; 7],
            oh_rounds: vec![vec![z; 3]; 13],
            oh_finals: [z; 6],
        }),
        ring_frob: None,
        fft_gkr: Some(Radix4FftGkrProof {
            cw_val: z,
            layers: (0..layers)
                .map(|i| Radix4FftLayerProof {
                    rounds: vec![[z; 4]; d_final - 2 * (i + 1)],
                    finals: [z; 4],
                })
                .collect(),
        }),
        inner: vec![[z; 2]; dim],
        table_val: z,
    })
}

struct Writer<'a> {
    seg: SegId,
    rec: &'a mut TranscriptRecorder,
    dst: &'a mut Vec<SqueezeDstSpan>,
    words: &'a mut [u64],
    next: usize,
}
impl Writer<'_> {
    fn put(&mut self, slot: usize, v: E) {
        Region::write_slot(self.words, 0, slot, 0, v)
    }
    fn value(&self, slot: usize) -> E {
        Region::read_slot(self.words, 0, slot, 0)
    }
    fn values(&self, slots: &[usize]) -> Vec<E> {
        slots.iter().map(|&s| self.value(s)).collect()
    }
    fn absorb(&mut self, slot: usize, msg: &[E]) {
        for (j, &v) in msg.iter().enumerate() {
            self.put(slot + j, v);
        }
        self.rec.absorb_witness_exts(self.seg, slot * 8, msg);
    }
    fn message<const N: usize>(&mut self, msg: &[E; N]) -> [usize; N] {
        let start = self.next;
        self.next += N;
        self.absorb(start, msg);
        std::array::from_fn(|i| start + i)
    }
    fn draw(&mut self, slot: usize) -> usize {
        self.dst.push(SqueezeDstSpan {
            sqz_word_offset: self.rec.squeezed_words(),
            sqz_word_stride: 0,
            seg: self.seg,
            base_word: slot * 8,
            stride_words: 0,
            count: 1,
            elem_words: 5,
        });
        let value = self.rec.challenge_ext().0;
        self.put(slot, value);
        slot
    }
    fn scalar(&mut self) -> usize {
        let slot = self.next;
        self.next += 1;
        self.draw(slot)
    }
    fn draws(&mut self, count: usize) -> Vec<usize> {
        (0..count).map(|_| self.scalar()).collect()
    }
    fn rounds<M: AsRef<[E]>>(&mut self, start: usize, msgs: &[M]) -> Vec<usize> {
        msgs.iter()
            .enumerate()
            .map(|(i, msg)| {
                let loc = (start + i) * 8 + 1;
                self.absorb(loc, msg.as_ref());
                self.draw(loc + msg.as_ref().len())
            })
            .collect()
    }
}

fn segment<'a>(layout: &Layout, seg: SegId, words: &'a mut [u64]) -> Result<&'a mut [u64], String> {
    if words.len() != layout.words()
        || layout
            .segments()
            .get(seg.0)
            .is_none_or(|s| s.vars != SEGMENT_VARS)
    {
        return Err("bad unified arena".into());
    }
    Ok(&mut words[layout.word_range(seg)])
}

/// Supply the initial target from the outer arithmetic. This only fills
/// witness cells. The target and terminal product must be linked independently.
pub fn fill_inner(
    layout: &Layout,
    main: SegId,
    proof: &UnifiedStepProof,
    target: E,
    words: &mut [u64],
) -> Result<E, String> {
    // The recorder checks this count against the key. This shared
    // witness helper never emits or selects verifier constraints.
    if proof.inner.len() != DIM && !COMPACT_DIMS.contains(&proof.inner.len()) {
        return Err("wrong inner rounds".into());
    }
    let w = segment(layout, main, words)?;
    let rho: Vec<E> = (0..proof.inner.len())
        .map(|i| Region::read_slot(w, 3, INNER + i, 3))
        .collect();
    Ok(fill_sumcheck_deg2(w, INNER, target, &proof.inner, &rho))
}

/// Caller supplies the Slab run counter. The prior claims must already be
/// constrained against their source reductions in the four PRIOR_WORD lanes.
#[allow(clippy::too_many_arguments)]
pub fn record(
    layout: &Layout,
    main: SegId,
    child_spec: &UnifiedStepSpec,
    pins: &[u64],
    prior: &[Claim],
    proof: &UnifiedStepProof,
    rec: &mut TranscriptRecorder,
    dst: &mut Vec<SqueezeDstSpan>,
    words: &mut [u64],
    spec: &mut UnifiedStepSpec,
) -> Result<Ports, String> {
    record_with_key(
        layout, main, child_spec, pins, prior, proof, rec, dst, words, spec, None,
    )
}

/// Use the counter-selected digest for both the spec and verifier key:
/// the seven words at `chosen` of the counter segment. Actual
/// verification must bind the counter's public Step digest.
#[allow(clippy::too_many_arguments)]
pub fn record_dynamic(
    layout: &Layout,
    main: SegId,
    child_spec: &UnifiedStepSpec,
    pins: &[u64],
    prior: &[Claim],
    proof: &UnifiedStepProof,
    rec: &mut TranscriptRecorder,
    dst: &mut Vec<SqueezeDstSpan>,
    words: &mut [u64],
    spec: &mut UnifiedStepSpec,
    digest: &[u8; 50],
    chosen: usize,
) -> Result<Ports, String> {
    record_with_key(
        layout,
        main,
        child_spec,
        pins,
        prior,
        proof,
        rec,
        dst,
        words,
        spec,
        Some((digest, chosen)),
    )
}

#[allow(clippy::too_many_arguments)]
fn record_with_key(
    layout: &Layout,
    main: SegId,
    child_spec: &UnifiedStepSpec,
    pins: &[u64],
    prior: &[Claim],
    proof: &UnifiedStepProof,
    rec: &mut TranscriptRecorder,
    dst: &mut Vec<SqueezeDstSpan>,
    words: &mut [u64],
    spec: &mut UnifiedStepSpec,
    selected: Option<(&[u8; 50], usize)>,
) -> Result<Ports, String> {
    let s = record_core(
        layout, main, child_spec, pins, prior, proof, rec, dst, words, spec, selected, false,
    )?;
    let w = &words[layout.word_range(main)];
    Ok(Ports {
        point: s
            .rho
            .iter()
            .map(|&slot| Region::read_slot(w, 0, slot, 0))
            .collect(),
        value: proof.table_val,
        point_word: s.rho[0] * 8,
        value_word: s.table_val * 8,
        slots: s,
    })
}

#[allow(clippy::too_many_arguments)]
fn record_core(
    layout: &Layout,
    main: SegId,
    child_spec: &UnifiedStepSpec,
    pins: &[u64],
    prior: &[Claim],
    proof: &UnifiedStepProof,
    rec: &mut TranscriptRecorder,
    dst: &mut Vec<SqueezeDstSpan>,
    words: &mut [u64],
    spec: &mut UnifiedStepSpec,
    selected: Option<(&[u8; 50], usize)>,
    forest: bool,
) -> Result<Slots, String> {
    let w = segment(layout, main, words)?;
    // Every prior claim is lifted to the child's table.
    let dim = prior.first().map_or(0, |x| x.0.len());
    let (layers, d_final) = shape(child_spec, dim)?;
    let fft = proof.fft_gkr.as_ref().ok_or("missing unified FFT")?;
    let f = child_spec.fft_gkr.as_ref().ok_or("SFR2 missing fft spec")?;
    let n = child_spec.max_outer_vars();
    let valid = |r: &[Vec<E>], n, d| r.len() == n && r.iter().all(|v| v.len() == d);
    let lookup = match (&child_spec.bshout, &proof.bshout) {
        (Some(b), Some(bs))
            if b.log_k == 14
                && b.log_n == 10
                && bs.k_rounds.len() == 14
                && valid(&bs.prod_rounds, 10, 8)
                && bs.prod_finals.len() == 7
                && valid(&bs.oh_rounds, 13, 3) =>
        {
            Some((b, bs))
        }
        (None, None) => None,
        _ => return Err("inconsistent unified lookup shape".into()),
    };
    let pin_limit = if lookup.is_some() {
        PRODUCT.base_lane * 8 - PIN_WORD / 8
    } else {
        (OUTER * 8 - PIN_WORD / 8) * 5
    };
    if child_spec.ring_frob.is_some()
        || proof.ring_frob.is_some()
        || pins.len() != child_spec.dynamic_positions.len()
        || pins.len() > pin_limit
        || prior.len() != if forest { 2 } else { 4 }
        || (forest && dim != 27)
        || prior.iter().any(|x| x.0.len() != dim)
        || child_spec.word_regions.is_empty()
        || child_spec.binext_regions.is_empty()
        || proof.word_finals.len() != child_spec.word_regions.len()
        || proof.be_finals.len() != child_spec.binext_regions.len()
        || proof.word_finals.len() + proof.be_finals.len() > 128
        || n == 0
        || n >= K - OUTER
        || !valid(&proof.outer, n, 3)
        || f.num_layers() != layers
        || f.d_final() != d_final
        || fft.layers.len() != layers
        || fft
            .layers
            .iter()
            .enumerate()
            .any(|(i, l)| l.rounds.len() != d_final - 2 * (i + 1))
        || (!forest && proof.inner.len() != dim)
        || child_spec.transcript.is_none()
        || child_spec.squeeze.is_none()
    {
        return Err("unsupported unified shape".into());
    }

    // Eight slots per lane; all extension values carry their canonical
    // three-word tails, including scratch used by the final checks.
    let mut reg = Region::new(main, SEGMENT_VARS - 12, 3);
    if let Some((bytes, chosen)) = selected {
        if lookup.is_some() {
            return Err("dynamic digest requires compact child".into());
        }
        let counter = super::dynamic_header::counter(layout)?;
        let mut digest = [0u64; 7];
        for (word, chunk) in digest.iter_mut().zip(bytes.chunks(8)) {
            let mut buf = [0; 8];
            buf[..chunk.len()].copy_from_slice(chunk);
            *word = u64::from_le_bytes(buf);
        }
        for _ in 0..2 {
            rec.absorb_witness_words(counter, chosen, &digest);
        }
    } else {
        let digest = child_spec.spec_digest();
        rec.absorb_const_app_digest(&digest);
        rec.absorb_const_app_digest(&digest);
    }
    if lookup.is_none() {
        // SFQ1 has no product chain. Reuse its space for 9,600 public
        // words. They enter this tape as raw words, never as scalars.
        // Skip each slot's canonical three-word zero tail.
        for (i, chunk) in pins.chunks(5).enumerate() {
            let at = compact_pin_word(i * 5);
            w[at..at + chunk.len()].copy_from_slice(chunk);
            let start = layout.word_range(main).start + at;
            spec.dynamic_positions.extend(start..start + chunk.len());
            rec.absorb_witness_words(main, at, chunk);
        }
    } else {
        for (i, &pin) in pins.iter().enumerate() {
            let at = PIN_WORD + 8 * i;
            Region::write_slot(w, 0, at / 8, 0, E::from_gf64(GF2_64(pin)));
            spec.dynamic_positions
                .push(layout.word_range(main).start + at);
            rec.absorb_witness_words(main, at, &[pin]);
        }
        for j in 0..pins.len().min(8) {
            reg.push_lin(
                PIN_WORD / 64,
                (pins.len() - j).div_ceil(8),
                L::same(j as u32).with_term(T::same_gf64(j as u32, 0)),
            );
        }
    }
    rec.absorb_const_count(prior.len());
    let mut wr = Writer {
        seg: main,
        rec,
        dst,
        words: w,
        next: FREE,
    };
    for (i, (z, v)) in prior.iter().enumerate() {
        let start = (PRIOR_WORD + 256 * i) / 8;
        wr.absorb(start, z);
        wr.absorb(start + dim, &[*v]);
    }
    let mut s = Slots::default();
    s.tau_outer = wr.draws(n);
    s.alpha_outer = wr.scalar();
    s.r_outer = wr.rounds(OUTER, &proof.outer);
    s.outer_final = (OUTER + n) * 8;
    reg.push_lin(OUTER, 1, L::same(0));
    emit_sumcheck_deg3_rows(&mut reg, OUTER, n);
    let r = wr.values(&s.r_outer);
    fill_sumcheck_deg3(wr.words, OUTER, E::ZERO, &proof.outer, &r);
    s.word_finals = proof
        .word_finals
        .iter()
        .map(|row| wr.message(row))
        .collect();
    s.be_finals = proof.be_finals.iter().map(|row| wr.message(row)).collect();

    // Read, product and one-hot chains exist only for SFR2.
    if let Some((b, bs)) = lookup {
        s.bs_tau_i = wr.draws(b.log_n);
        s.bs_read = wr.message(&[bs.read])[0];
        s.bs_r_k = wr.rounds(K, &bs.k_rounds);
        s.bs_k_final = (K + b.log_k) * 8;
        let equal = |reg: &mut Region, lane, slot: usize| {
            reg.push_lin(
                lane,
                1,
                L::same(0).with_term(T::fixed((slot % 8) as u32, 0, (slot / 8) as u32)),
            )
        };
        equal(&mut reg, K, s.bs_read);
        emit_sumcheck_deg2_rows(&mut reg, K, b.log_k);
        let r = wr.values(&s.bs_r_k);
        fill_sumcheck_deg2(wr.words, K, bs.read, &bs.k_rounds, &r);
        [s.bs_t_val, s.bs_e_val] = wr.message(&[bs.t_val, bs.e_val]);
        for (i, row) in bs.prod_rounds.iter().enumerate() {
            let lane = PRODUCT.base_lane + i;
            wr.absorb(8 * lane + 2, &row[..6]);
            wr.absorb(8 * (lane + SumcheckHighDegLayout::STRIDE), &row[6..]);
            s.bs_r_i.push(wr.draw(8 * lane + 1));
        }
        equal(&mut reg, PRODUCT.base_lane, s.bs_e_val);
        PRODUCT.emit_rows(&mut reg);
        let r = wr.values(&s.bs_r_i);
        PRODUCT.fill(wr.words, bs.e_val, &bs.prod_rounds, &r);
        s.bs_prod_final = (PRODUCT.base_lane + PRODUCT.count) * 8;
        s.bs_prod_finals = wr.message(bs.prod_finals.as_slice().try_into().unwrap());
        s.bs_tau_m = wr.draws(b.digit_vars());
        s.bs_tau_i2 = wr.draws(b.log_n);
        s.bs_beta = wr.scalar();
        s.bs_zp = wr.rounds(OH, &bs.oh_rounds);
        s.bs_oh_final = (OH + bs.oh_rounds.len()) * 8;
        reg.push_lin(OH, 1, L::same(0));
        emit_sumcheck_deg3_rows(&mut reg, OH, bs.oh_rounds.len());
        let r = wr.values(&s.bs_zp);
        fill_sumcheck_deg3(wr.words, OH, E::ZERO, &bs.oh_rounds, &r);
        s.bs_oh_finals = wr.message(&bs.oh_finals);
        s.bs_gamma_ind = wr.scalar();
    }

    s.fft_r0 = wr.draws(f.d_final());
    s.fft_batch = wr.draws(f.batch_vars);
    s.fft_cw_val = wr.message(&[fft.cw_val])[0];
    let mut v = fft.cw_val;
    let mut start = FFT;
    for layer in &fft.layers {
        let count = layer.rounds.len();
        let scratch = SCRATCH + start - FFT;
        s.fft_initial.push(start * 8);
        s.fft_final.push((start + count) * 8);
        let slots = wr.rounds(start, &layer.rounds);
        let r = wr.values(&slots);
        s.fft_rho.push(slots);
        emit_sumcheck_deg4_monomial_rows(&mut reg, start, count, scratch);
        fill_sumcheck_deg4_monomial(wr.words, start, scratch, v, &layer.rounds, &r);
        s.fft_finals.push(wr.message(&layer.finals));
        let betas = [wr.scalar(), wr.scalar()];
        let [x, y] = betas.map(|i| wr.value(i));
        s.fft_betas.push(betas);
        let [a, b, c, d] = layer.finals;
        let lo = a ^ x * (a ^ b);
        let hi = c ^ x * (c ^ d);
        v = lo ^ y * (lo ^ hi);
        start += count + 1;
    }
    s.fft_coeffs_val = wr.next;
    wr.put(wr.next, v);
    wr.next += 1;

    let (tr, tl, tp) = child_spec.link_dims();
    s.alpha_in = wr.scalar();
    s.gamma_w = wr.scalar();
    s.gamma_be = wr.scalar();
    s.tail_bit = wr.draws(9);
    s.tail_slot = wr.draws(
        child_spec
            .binext_regions
            .iter()
            .map(|r| r.slot_vars)
            .max()
            .unwrap(),
    );
    s.tail_lane = wr.draws(
        child_spec
            .binext_regions
            .iter()
            .map(|r| r.lane_vars)
            .max()
            .unwrap(),
    );
    s.tau_b = wr.draws(6);
    s.tau_r = wr.draws(tr);
    s.tau_l = wr.draws(tl);
    s.tau_p = wr.draws(tp);
    s.beta_t = wr.scalar();
    s.beta_f = wr.scalar();
    s.tr_zeta = wr.scalar();
    s.tr_eta = wr.scalar();
    s.sq_zeta = wr.scalar();

    if forest {
        if wr.next > 6000 {
            return Err("forest unified slots overflow".into());
        }
        spec.binext_regions.push(reg);
        return Ok(s);
    }
    s.inner_init = 8 * INNER;
    s.inner_final = 8 * (INNER + dim);
    s.rho = wr.rounds(INNER, &proof.inner);
    let point = wr.values(&s.rho);
    s.table_val = wr.message(&[proof.table_val])[0];
    if wr.next > 6000 {
        return Err("unified slots overflow".into());
    }
    emit_sumcheck_deg2_rows(&mut reg, INNER, dim);
    // The caller replaces this zero by the independently assembled target.
    // Challenges, messages and verification equations do not depend on it.
    fill_sumcheck_deg2(wr.words, INNER, E::ZERO, &proof.inner, &point);
    spec.binext_regions.push(reg);
    Ok(s)
}

#[test]
fn compact_unified_transcript_matches_native() {
    use crate::fft_gkr::{CodewordOrder, Radix4FftGkrSpec};
    use crate::structured::{StructWordRegion, verify_quad_inner};
    use crate::transcript_tape::{SqueezeCheckSpec, TranscriptCheckSpec};
    use crate::transition::join::wrap::opening::empty;
    use crate::unified::UnifiedStepCo;
    use dsig_binfield::BinTranscript;

    // Use the native prefix verifier as an independent transcript scheduler.
    // Zero outer and FFT polynomials permit a nonzero inner target without
    // requiring a full child prover. This checks recording, not admission.
    let child_layout = Layout::new(&[("data", 26), ("tuples", 22)]).unwrap();
    let data = child_layout.id("data").unwrap();
    let tuples = child_layout.id("tuples").unwrap();
    let mut child = empty();
    child
        .word_regions
        .push(StructWordRegion::new(tuples, 11, 5));
    child.binext_regions.push(Region::new(tuples, 10, 3));
    child.fft_gkr = Some(Radix4FftGkrSpec {
        d0: 27,
        total_folds: 14,
        final_vars: 10,
        log_inv_rate: 3,
        cw_seg: tuples,
        order: CodewordOrder::Tuple,
        coeffs_seg: data,
        coeffs_sub: 0,
        batch_vars: 0,
    });
    child.transcript = Some(TranscriptCheckSpec {
        keccak_seg: data,
        t_calls: 0,
        pad_runs: vec![],
        const_runs: vec![],
        const_words_table: None,
        witness_spans: vec![],
        restarts: vec![],
    });
    child.squeeze = Some(SqueezeCheckSpec {
        keccak_seg: data,
        call_runs: vec![],
        dst_spans: vec![],
    });

    let layout = Layout::new(&[("main", SEGMENT_VARS)]).unwrap();
    let main = layout.id("main").unwrap();
    let mut rng = BinTranscript::new(b"sfq1/compact-priors");
    let prior: Vec<_> = (0..4)
        .map(|_| (rng.challenge_exts(27), rng.challenge_ext()))
        .collect();
    let mut proof = dummy(&child, 27).unwrap();
    for msg in &mut proof.inner {
        *msg = [rng.challenge_ext(), rng.challenge_ext()];
    }
    proof.table_val = rng.challenge_ext();
    const DOMAIN: &[u8] = b"sfq1/compact-unified";
    for n in [1337, 9600, 9601] {
        let pins: Vec<_> = (0..n).map(|_| rng.draw_word()).collect();
        child.dynamic_positions = (0..n).collect();
        let mut rec = TranscriptRecorder::new(DOMAIN);
        let mut spec = empty();
        let mut words = vec![0; layout.words()];
        let mut dst = vec![];
        let result = record(
            &layout, main, &child, &pins, &prior, &proof, &mut rec, &mut dst, &mut words, &mut spec,
        );
        if n > 9600 {
            assert!(result.is_err());
            continue;
        }
        let ports = result.unwrap();
        assert!(ports.slots.bs_r_k.is_empty());
        assert_eq!(ports.slots.fft_rho.len(), 5);
        for (i, &v) in pins.iter().enumerate() {
            assert_eq!(spec.dynamic_positions[i], compact_pin_word(i));
            assert_eq!(words[compact_pin_word(i)], v);
        }
        let co = UnifiedStepCo {
            spec: &child,
            vk_digest: child.spec_digest(),
            dynamic_values: &pins,
            prior_claims: &prior,
        };
        let mut native = BinTranscript::new(DOMAIN);
        let (target, _) = co
            .verify_prefix(&child_layout, &proof, &mut native)
            .unwrap();
        let (point, terminal) =
            verify_quad_inner(target, &proof.inner, 27, b"inner", &mut native).unwrap();
        native.absorb_ext(b"value", &[proof.table_val]);
        native.align();
        assert_eq!(*native.state(), rec.checkpoint().0);
        if n == 1337 {
            // Dynamic absorption must use exactly the same 14 words
            // and draw schedule, even when the recorder has no constant
            // knowledge of which digest is selected.
            let dynamic =
                Layout::new(&[("main", SEGMENT_VARS), ("counter", 12)]).unwrap();
            let mut assignment = vec![0; dynamic.words()];
            let mut equations = empty();
            let mut tape = TranscriptRecorder::new(DOMAIN);
            let mut draws = vec![];
            let dyn_ports = record_dynamic(
                &dynamic,
                dynamic.id("main").unwrap(),
                &child,
                &pins,
                &prior,
                &proof,
                &mut tape,
                &mut draws,
                &mut assignment,
                &mut equations,
                &co.vk_digest,
                20,
            )
            .unwrap();
            assert_eq!(tape.checkpoint().0, *native.state());
            assert_eq!(dyn_ports.point, point);
            let tape = tape.finish();
            let digest_calls: Vec<_> = tape
                .witness_spans
                .iter()
                .filter(|w| w.seg == dynamic.id("counter").unwrap())
                .collect();
            assert_eq!(digest_calls.len(), 2);
            for sp in digest_calls {
                assert_eq!(sp.base_word, 20);
                assert_eq!(sp.words_per_lane(), 7);
            }
        }
        assert_eq!(point, ports.point);
        assert_eq!(
            terminal,
            fill_inner(&layout, main, &proof, target, &mut words).unwrap()
        );
        let table = |words: &[u64]| {
            spec.check_witness(
                &dsig_slab::Bits {
                    layout: &layout,
                    words,
                },
                &pins,
            )
        };
        table(&words).unwrap();
        for i in [
            compact_pin_word(4),
            compact_pin_word(5),
            compact_pin_word(n - 1),
            PIN_WORD + 7,
            ports.point_word,
        ] {
            words[i] ^= 1;
            assert!(table(&words).is_err());
            words[i] ^= 1;
        }
    }
}
