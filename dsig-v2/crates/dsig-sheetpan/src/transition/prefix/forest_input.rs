//! Canonical SFF1 input and joint equation of a projected forest.
//!
//! The local prefixes produce one target and weight per *live* view.
//! Padding has zero local weight. The shared Keccak boundary sees the
//! entire padded cube, including every high selector coordinate.
use super::*;
use crate::gadgets::{emit_sumcheck_deg2_rows, fill_sumcheck_deg2};
use crate::structured::{RowBinExtLin as L, RowBinExtRegion as Region};
use crate::transcript_tape::{SqueezeDstSpan, TranscriptRecorder};
use crate::unified::UnifiedStepSpec;
use dsig_binfield::BinExt as E;
use dsig_slab::SegId;

pub struct Reduction {
    pub hash: GkrProof,
    pub reads: Vec<SelfShoutProof>,
    pub proofs: Vec<UnifiedStepProof>,
}

pub(super) fn shape(proofs: &[UnifiedStepProof], n: usize) -> Result<(), String> {
    if proofs.first().is_none_or(|p| p.inner.len() != n)
        || proofs
            .iter()
            .skip(1)
            .any(|p| !p.inner.is_empty() || p.table_val != E::ZERO)
    {
        return Err("expected exactly one forest inner proof in view zero".into());
    }
    Ok(())
}

impl Reduction {
    /// The registered tree supplies the arity. There is no arity field
    /// in SFF1 and no interpretation in which unused sections are legal.
    pub fn decode(k: usize, packet: &[u8]) -> Result<(Self, SlabOpening), String> {
        if k == 0 || k > packet.len() / 16 {
            return Err(BAD.into());
        }
        let mut r = Reader::new(packet);
        r.tag(b"SFF1").ok_or(BAD)?;
        let mut next = || part(&mut r).map_err(|_| BAD);
        let hash = GkrProof::from_bytes(next()?).ok_or(BAD)?;
        let reads = (0..k)
            .map(|_| SelfShoutProof::from_bytes(next()?).ok_or(BAD))
            .collect::<Result<_, _>>()?;
        let proofs = (0..k)
            .map(|_| UnifiedStepProof::from_bytes(next()?).ok_or(BAD))
            .collect::<Result<Vec<_>, _>>()?;
        shape(&proofs, WIDTH + k.next_power_of_two().ilog2() as usize)?;
        let opening = SlabOpening::from_bytes(next()?).ok_or(BAD)?;
        r.finish().ok_or(BAD)?;
        Ok((
            Self {
                hash,
                reads,
                proofs,
            },
            opening,
        ))
    }
}

#[derive(Clone, Copy)]
struct Slots {
    k: usize,
    n: usize,
    value: usize,
    mix: usize,
    boundary: usize,
    target: usize,
    weight: usize,
    scratch: usize,
    vars: usize,
}

impl Slots {
    fn new(k: usize) -> Result<Self, String> {
        if k == 0 {
            return Err(BAD.into());
        }
        let size = k.checked_next_power_of_two().ok_or(BAD)?;
        let n = WIDTH + size.ilog2() as usize;
        // One lane of eight slots per quadratic round, including its
        // successor. First local multiplier is the constant one.
        let value = 8 * (n + 1);
        let mix = value + 1;
        let boundary = mix.checked_add(k + 1).ok_or(BAD)?;
        let target = boundary + 2 * (n + 1);
        let weight = target.checked_add(k).ok_or(BAD)?;
        let scratch = weight.checked_add(k).ok_or(BAD)?;
        // Two products per scaled local, one per selector-tree node,
        // and one per equality factor plus one target per boundary.
        let capacity = scratch
            .checked_add(2 * (k - 1))
            .and_then(|x| x.checked_add(size - 1 + 2 * (n + 1)))
            .and_then(usize::checked_next_power_of_two)
            .ok_or(BAD)?;
        if capacity > u32::MAX as usize {
            return Err(BAD.into());
        }
        let vars = 9 + capacity.ilog2() as usize;
        Ok(Self {
            k,
            n,
            value,
            mix,
            boundary,
            target,
            weight,
            scratch,
            vars,
        })
    }
    fn data<'a>(
        &self,
        layout: &Layout,
        seg: SegId,
        words: &'a mut [u64],
    ) -> Result<&'a mut [u64], String> {
        if layout
            .segments()
            .get(seg.0)
            .is_none_or(|s| s.vars != self.vars)
            || words.len() != layout.words()
        {
            return Err("forest inner segment".into());
        }
        Ok(&mut words[layout.word_range(seg)])
    }
}

pub(super) fn boundary(k: usize) -> Result<usize, String> {
    Ok(Slots::new(k)?.boundary)
}

/// Width of the dedicated segment in address bits.
pub fn vars(k: usize) -> Result<usize, String> {
    Ok(Slots::new(k)?.vars)
}

/// Segment-relative word offsets. The caller must connect both lifted
/// boundary claims, each local target and its weight at point[..27],
/// the common recorder and the final PCS claim.
pub struct Ports {
    slots: Slots,
    pub seg: SegId,
    pub point: Vec<E>,
    pub value: E,
    /// Opening coordinates at stride 64.
    pub point_word: usize,
    pub value_word: usize,
    /// k-1 local multipliers and two boundary coefficients at stride 8.
    pub mix_word: usize,
    /// Two points followed by their respective values. Element stride
    /// eight words, claim stride (point.len()+1)*8 words.
    pub boundary_word: usize,
    /// Local targets and weights in receiver order at stride 8.
    pub target_word: usize,
    pub weight_word: usize,
}

fn put(w: &mut [u64], s: usize, v: E) {
    Region::write_slot(w, 0, s, 0, v)
}
fn get(w: &[u64], s: usize) -> E {
    Region::read_slot(w, 0, s, 0)
}
fn at(s: usize) -> L {
    L::same(s as u32)
}

/// Continue immediately after the last local prefix. The opening value
/// remains pending until the surrounding tape aligns for the PCS.
pub fn record(
    layout: &Layout,
    seg: SegId,
    claims: &[Claim],
    proofs: &[UnifiedStepProof],
    rec: &mut TranscriptRecorder,
    dst: &mut Vec<SqueezeDstSpan>,
    words: &mut [u64],
) -> Result<Ports, String> {
    let s = Slots::new(proofs.len())?;
    let w = s.data(layout, seg, words)?;
    shape(proofs, s.n)?;
    if claims.len() != 2 || claims.iter().any(|(z, _)| z.len() != s.n) {
        return Err(BAD.into());
    }
    rec.absorb_const_count(2);
    for (i, (z, v)) in claims.iter().enumerate() {
        let start = s.boundary + i * (s.n + 1);
        for (j, &x) in z.iter().chain([v]).enumerate() {
            put(w, start + j, x);
        }
        rec.absorb_witness_exts(seg, start * 8, z);
        rec.absorb_witness_exts(seg, (start + s.n) * 8, &[*v]);
    }
    let mut span = |sqz_word_offset, base_word, stride_words, count| {
        dst.push(SqueezeDstSpan {
            sqz_word_offset,
            sqz_word_stride: 5,
            seg,
            base_word,
            stride_words,
            count,
            elem_words: 5,
        })
    };
    span(rec.squeezed_words(), s.mix * 8, 8, s.k + 1);
    for i in 0..s.k + 1 {
        put(w, s.mix + i, rec.challenge_ext().0);
    }
    span(rec.squeezed_words(), 24, 64, s.n);
    let mut point = Vec::with_capacity(s.n);
    for (i, msg) in proofs[0].inner.iter().enumerate() {
        put(w, 8 * i + 1, msg[0]);
        put(w, 8 * i + 2, msg[1]);
        rec.absorb_witness_exts(seg, 64 * i + 8, msg);
        let r = rec.challenge_ext().0;
        put(w, 8 * i + 3, r);
        point.push(r);
    }
    let value = proofs[0].table_val;
    put(w, s.value, value);
    rec.absorb_witness_exts(seg, s.value * 8, &[value]);
    Ok(Ports {
        slots: s,
        seg,
        point,
        value,
        point_word: 24,
        value_word: s.value * 8,
        mix_word: s.mix * 8,
        boundary_word: s.boundary * 8,
        target_word: s.target * 8,
        weight_word: s.weight * 8,
    })
}

/// Emit equations with no witness-dependent branching. A false opening
/// produces unsatisfied rows, independent of the native verifier.
pub fn compile_into(
    layout: &Layout,
    ports: &Ports,
    targets: &[E],
    weights: &[E],
    words: &mut [u64],
    spec: &mut UnifiedStepSpec,
) -> Result<(), String> {
    let s = ports.slots;
    if targets.len() != s.k || weights.len() != s.k {
        return Err(BAD.into());
    }
    let w = s.data(layout, ports.seg, words)?;
    for i in 0..s.k {
        put(w, s.target + i, targets[i]);
        put(w, s.weight + i, weights[i]);
    }
    // One wide lane avoids replicating all fixed products over the
    // round dimension. The chain region checks every slot's zero tail.
    let mut reg = Region::new(ports.seg, 0, s.vars - 9);
    reg.tail_lane_end = 0;
    let mut cursor = s.scratch;
    let mut mul = |a: L, b: L| {
        let v = Region::eval_lin_words(&a, w, s.vars - 9, 0)
            * Region::eval_lin_words(&b, w, s.vars - 9, 0);
        put(w, cursor, v);
        let result = at(cursor);
        cursor += 1;
        reg.push_mul(0, 1, a, b, result.clone());
        result
    };
    let mut target = at(s.target);
    let mut local = vec![at(s.weight)];
    for i in 1..s.k {
        let scale = at(s.mix + i - 1);
        target = target.xor_with(&mul(scale.clone(), at(s.target + i)));
        local.push(mul(scale, at(s.weight + i)));
    }
    // Little-endian selector bits collapse adjacent pairs first.
    // An odd last child always has zero as its missing right sibling.
    for j in WIDTH..s.n {
        let selector = at(8 * j + 3);
        local = local
            .chunks(2)
            .map(|pair| {
                let mut delta = pair[0].clone();
                if let Some(right) = pair.get(1) {
                    delta = delta.xor_with(right);
                }
                pair[0].clone().xor_with(&mul(selector.clone(), delta))
            })
            .collect();
    }
    let mut weight = local.pop().unwrap();
    for i in 0..2 {
        let start = s.boundary + i * (s.n + 1);
        let mut term = at(s.mix + s.k - 1 + i);
        target = target.xor_with(&mul(term.clone(), at(start + s.n)));
        for j in 0..s.n {
            term = mul(
                term,
                at(start + j)
                    .with_same((8 * j + 3) as u32)
                    .with_const(E::ONE),
            );
        }
        weight = weight.xor_with(&term);
    }
    let initial = Region::eval_lin_words(&target, w, s.vars - 9, 0);
    reg.push_lin(0, 1, target.xor_with(&at(0)));
    reg.push_mul(0, 1, weight, at(s.value), at(s.n * 8));
    let mut chain = Region::new(ports.seg, s.vars - 12, 3);
    emit_sumcheck_deg2_rows(&mut chain, 0, s.n);
    let messages: Vec<_> = (0..s.n)
        .map(|i| [get(w, i * 8 + 1), get(w, i * 8 + 2)])
        .collect();
    let rho: Vec<_> = (0..s.n).map(|i| get(w, i * 8 + 3)).collect();
    fill_sumcheck_deg2(w, 0, initial, &messages, &rho);
    spec.binext_regions.extend([chain, reg]);
    Ok(())
}

#[cfg(test)]
pub(super) struct Audit {
    start: BinTranscript,
    targets: Vec<E>,
    weights: Vec<E>,
}
#[cfg(test)]
impl Audit {
    pub(super) fn new(t: &BinTranscript, k: usize) -> Self {
        Self {
            start: t.clone(),
            targets: Vec::with_capacity(k),
            weights: Vec::with_capacity(k),
        }
    }
    pub(super) fn push(&mut self, x: E, w: E) {
        self.targets.push(x);
        self.weights.push(w);
    }
    pub(super) fn check(
        mut self,
        claims: &[Claim],
        proofs: &[UnifiedStepProof],
        rho: &[E],
        end: &BinTranscript,
    ) -> Result<String, String> {
        let k = proofs.len();
        let bits = vars(k)?;
        let layout = Layout::new(&[("joint", bits)]).map_err(reason)?;
        let seg = layout.id("joint").ok_or(BAD)?;
        let mut words = vec![0; layout.words()];
        if self.start.pending_len() != 0 {
            return Err("forest prefix left a pending absorb".into());
        }
        self.start.align();
        let mut rec = TranscriptRecorder::from_aligned_state(*self.start.state());
        let mut dst = Vec::new();
        let ports = record(&layout, seg, claims, proofs, &mut rec, &mut dst, &mut words)?;
        let mut spec = super::super::wrap::opening::empty();
        compile_into(
            &layout,
            &ports,
            &self.targets,
            &self.weights,
            &mut words,
            &mut spec,
        )?;
        spec.validate(&layout).map_err(reason)?;
        spec.check_witness(
            &Bits {
                layout: &layout,
                words: &words,
            },
            &[],
        )?;
        let (state, calls) = rec.checkpoint();
        let mut terminal = end.clone();
        terminal.align();
        if &state != terminal.state() || ports.point != rho {
            return Err("forest circuit and native transcript differ".into());
        }
        let rows: usize = spec
            .binext_regions
            .iter()
            .flat_map(|r| &r.rows)
            .map(|r| r.active_count)
            .sum();
        Ok(format!(
            "views={k} joint_rounds={} joint_vars={bits} active_rows={rows} joint_keccak_calls={calls} opening_claims=1 native=prefixes,pcs",
            rho.len()
        ))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // Test the actual argument, including the transcript permutation,
    // with the same registered relation for both candidate witnesses.
    fn accepted(layout: &Layout, spec: &UnifiedStepSpec, words: Vec<u64>) -> bool {
        let hash = dsig_slab::KeccakCo {
            variant: Variant::TurboShake12,
            seg: layout.id("keccak").unwrap(),
            instances: 128,
        };
        let mut rng = XofRng::from_seed([97; 32]);
        let mut prover = BinTranscript::new(LABEL);
        let mut sp = SlabProver::commit(
            layout.clone(),
            words,
            BinTarget::Classical128,
            b"forest-joint",
            &mut prover,
        )
        .unwrap();
        let gkr = sp.run(&hash, &mut rng, &mut prover).unwrap();
        let prior = sp.take_claims();
        let uni = UnifiedStepCo {
            spec,
            vk_digest: spec.spec_digest(),
            dynamic_values: &[],
            prior_claims: &prior,
        };
        let proof = sp.run(&uni, &mut rng, &mut prover).unwrap();
        let opening = sp.open(&mut prover).unwrap();
        let mut t = BinTranscript::new(LABEL);
        let mut sv = SlabVerifier::new(
            layout.clone(),
            &opening.commitment,
            BinTarget::Classical128,
            b"forest-joint",
            &mut t,
        )
        .unwrap();
        sv.run(&hash, &gkr, &mut t).unwrap();
        let prior = sv.take_claims();
        let verifier = UnifiedStepCo {
            prior_claims: &prior,
            ..uni
        };
        sv.run(&verifier, &proof, &mut t).is_ok() && sv.finish(&opening, &mut t).is_ok()
    }

    #[test]
    fn forest_joint_rows_and_tape_match_index_sum() {
        let mut src = BinTranscript::new(b"forest-rows-input");
        assert!(vars(0).is_err());
        assert!(vars(usize::MAX).is_err());
        assert!(Reduction::decode(0, b"SFF1").is_err());
        for k in [1usize, 2, 3, 4, 5, 9] {
            let n = WIDTH + k.next_power_of_two().ilog2() as usize;
            let targets = src.challenge_exts(k);
            let weights = src.challenge_exts(k);
            let claims = [(); 2].map(|_| (src.challenge_exts(n), src.challenge_ext()));
            let mut proofs = vec![
                UnifiedStepProof {
                    outer: vec![],
                    word_finals: vec![],
                    be_finals: vec![],
                    bshout: None,
                    ring_frob: None,
                    fft_gkr: None,
                    inner: vec![],
                    table_val: E::ZERO
                };
                k
            ];
            proofs[0].inner = (0..n)
                .map(|_| [src.challenge_ext(), src.challenge_ext()])
                .collect();
            let mut t = BinTranscript::new(LABEL);
            let mut rec = TranscriptRecorder::new(LABEL);
            // Cross an absorb block and leave the recorder partway through a draw.
            t.absorb_words(b"prefix", &[37; 19]);
            rec.absorb_const_words(&[37; 19]);
            assert_eq!(t.challenge_ext(), rec.challenge_ext().0);
            let mut audit = Audit::new(&t, k);
            for i in 0..k {
                audit.push(targets[i], weights[i]);
            }

            let (scales, coeffs) = mix(&mut t, &claims, k);
            let mut target = E::ZERO;
            for i in 0..k {
                target ^= targets[i] * scales[i];
            }
            for j in 0..2 {
                target ^= claims[j].1 * coeffs[j];
            }
            let (rho, last) =
                verify_quad_inner(target, &proofs[0].inner, n, LABEL_UNI_INNER, &mut t).unwrap();
            let mut weight = E::ZERO;
            for i in 0..k {
                weight ^=
                    dsig_binfield::poly::eq_at_index(&rho[WIDTH..], i) * scales[i] * weights[i];
            }
            for j in 0..2 {
                weight ^= coeffs[j] * eq_eval(&claims[j].0, &rho);
            }
            proofs[0].table_val = last * weight.inverse();
            t.absorb_ext(LABEL_UNI_VAL, &[proofs[0].table_val]);
            audit.check(&claims, &proofs, &rho, &t).unwrap();
            t.align();

            let layout = Layout::new(&[("keccak", 19), ("joint", vars(k).unwrap())]).unwrap();
            let seg = layout.id("joint").unwrap();
            let mut words = vec![0; layout.words()];
            let mut dst = vec![];
            let ports = record(
                &layout, seg, &claims, &proofs, &mut rec, &mut dst, &mut words,
            )
            .unwrap();
            assert_eq!(ports.point, rho);
            // The prefix draw has its own squeeze destination.
            let mut spec = super::super::super::wrap::opening::empty();
            let prior_word = 5 * 8;
            let mut prior = BinTranscript::new(LABEL);
            prior.absorb_words(b"prefix", &[37; 19]);
            put(
                &mut words[layout.word_range(seg)],
                prior_word / 8,
                prior.challenge_ext(),
            );
            dst.insert(
                0,
                SqueezeDstSpan {
                    sqz_word_offset: 0,
                    sqz_word_stride: 5,
                    seg,
                    base_word: prior_word,
                    stride_words: 8,
                    count: 1,
                    elem_words: 5,
                },
            );
            let tape = super::super::super::tape::compile_into(
                &layout,
                layout.id("keccak").unwrap(),
                rec,
                &dst,
                &mut words,
                &mut spec,
            )
            .unwrap();
            assert_eq!(&tape.state, t.state());
            assert_eq!(tape.squeezed_words, 5 * (k + 2 + n));
            let mut base_spec = spec.clone();
            compile_into(&layout, &ports, &targets, &weights, &mut words, &mut spec).unwrap();
            spec.validate(&layout).unwrap();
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
            let base = layout.word_range(seg).start;
            for offset in [
                8,
                16,
                prior_word,
                ports.mix_word,
                ports.mix_word + 8 * k,
                ports.value_word,
                ports.point_word + 64 * (n - 1),
                ports.boundary_word + 8 * (n - 1),
                ports.boundary_word + 8 * (2 * n + 1),
                ports.target_word + 8 * (k - 1),
                ports.weight_word + 8 * (k - 1),
                ports.slots.scratch * 8,
            ] {
                words[base + offset] ^= 1;
                assert!(check(&words).is_err(), "unchecked word {offset} at k={k}");
                words[base + offset] ^= 1;
            }
            if k == 3 {
                assert!(accepted(&layout, &spec, words.clone()));
                // Refill the entire arithmetic trace for a changed final
                // local weight so no stale intermediate can explain rejection.
                let mut wrong = weights.clone();
                wrong[k - 1] ^= E::ONE;
                compile_into(
                    &layout,
                    &ports,
                    &targets,
                    &wrong,
                    &mut words,
                    &mut base_spec,
                )
                .unwrap();
                assert_eq!(spec.spec_digest(), base_spec.spec_digest());
                assert!(!accepted(&layout, &spec, words));
            }
            if k > 1 {
                proofs[1].table_val = E::ONE;
                assert!(shape(&proofs, n).is_err());
                proofs[1].table_val = E::ZERO;
                proofs[1].inner.push([E::ZERO; 2]);
                assert!(shape(&proofs, n).is_err());
            }
        }
    }
}
