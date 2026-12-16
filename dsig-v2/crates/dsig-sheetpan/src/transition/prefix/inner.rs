//! SDW1 binary inner equation, from the two outer reductions to the
//! opening claim. The caller links the inputs and outputs described by
//! [Ports] and checks the common absorb and squeeze tapes.
use crate::gadgets::{emit_sumcheck_deg2_rows, fill_sumcheck_deg2};
use crate::structured::{RowBinExtLin as L, RowBinExtRegion as Region, RowBinExtTerm as T};
use crate::transcript_tape::{SqueezeDstSpan, TranscriptRecorder};
use crate::unified::{UnifiedStepProof, UnifiedStepSpec};
use dsig_binfield::BinExt as E;
use dsig_slab::{Claim, Layout, SegId};

pub const VARS: usize = 18;
const N: usize = 29;
const MIX: usize = 30 * 64;
const TARGET: usize = MIX + 5 * 8;
const WEIGHT: usize = 31 * 64;
const VALUE: usize = WEIGHT + 16;
pub(super) const BOUNDARY: usize = 32 * 64;
const EQUALITY: usize = 48 * 64;
const POINT: usize = 3 * 8;

/// All offsets are words relative to the dedicated segment. A field
/// element occupies the first five words of an eight-word slot.
pub struct Ports {
    pub seg: SegId,
    pub point: Vec<E>,
    pub value: E,
    pub mix: E,
    pub coeffs: [E; 4],
    /// 29 outgoing coordinates at stride 64, selector last.
    pub point_word: usize,
    pub value_word: usize,
    /// Right multiplier followed by four coefficients at stride 8.
    pub mix_word: usize,
    /// Two incoming outer targets at stride 8.
    pub target_word: usize,
    /// Two incoming weights at stride 8, evaluated on point[..28].
    pub weight_word: usize,
    /// Four incoming claims at stride 256. Each has 29 coordinates
    /// followed by the value, all at stride 8.
    pub boundary_word: usize,
}

fn data<'a>(layout: &Layout, seg: SegId, words: &'a mut [u64]) -> Result<&'a mut [u64], String> {
    if layout.segments().get(seg.0).is_none_or(|s| s.vars != VARS) || words.len() != layout.words()
    {
        return Err("SDW1 binary inner layout".into());
    }
    Ok(&mut words[layout.word_range(seg)])
}

fn put(w: &mut [u64], word: usize, v: E) {
    Region::write_slot(w, 0, word / 8, 0, v);
}

fn get(w: &[u64], word: usize) -> E {
    Region::read_slot(w, 0, word / 8, 0)
}

/// Continue the same recorder immediately after both outer prefixes.
/// Leave the final absorbed value pending for the caller's next operation.
pub fn record(
    layout: &Layout,
    seg: SegId,
    boundary: &[Claim],
    proofs: &[UnifiedStepProof],
    rec: &mut TranscriptRecorder,
    dst: &mut Vec<SqueezeDstSpan>,
    words: &mut [u64],
) -> Result<Ports, String> {
    let w = data(layout, seg, words)?;
    let [left, right] = proofs else {
        return Err("expected two SDW1 reductions".into());
    };
    if boundary.len() != 4
        || boundary.iter().any(|(z, _)| z.len() != N)
        || left.inner.len() != N
        || !right.inner.is_empty()
        || right.table_val != E::ZERO
    {
        return Err("SDW1 binary inner shape".into());
    }
    rec.absorb_const_count(boundary.len());
    for (i, (z, v)) in boundary.iter().enumerate() {
        let at = BOUNDARY + i * 256;
        for (j, &x) in z.iter().chain([v]).enumerate() {
            put(w, at + 8 * j, x);
        }
        rec.absorb_witness_exts(seg, at, z);
        rec.absorb_witness_exts(seg, at + N * 8, &[*v]);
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
        });
    };
    span(rec.squeezed_words(), MIX, 8, 5);
    let mix = rec.challenge_ext().0;
    put(w, MIX, mix);
    let coeffs = std::array::from_fn(|i| {
        let c = rec.challenge_ext().0;
        put(w, MIX + (i + 1) * 8, c);
        c
    });
    span(rec.squeezed_words(), POINT, 64, N);
    let mut point = Vec::with_capacity(N);
    for (i, msg) in left.inner.iter().enumerate() {
        let at = i * 64;
        put(w, at + 8, msg[0]);
        put(w, at + 16, msg[1]);
        rec.absorb_witness_exts(seg, at + 8, msg);
        let r = rec.challenge_ext().0;
        put(w, at + POINT, r);
        point.push(r);
    }
    put(w, VALUE, left.table_val);
    rec.absorb_witness_exts(seg, VALUE, &[left.table_val]);
    Ok(Ports {
        seg,
        point,
        value: left.table_val,
        mix,
        coeffs,
        point_word: POINT,
        value_word: VALUE,
        mix_word: MIX,
        target_word: TARGET,
        weight_word: WEIGHT,
        boundary_word: BOUNDARY,
    })
}

// The equality region sees sixteen lanes of 32 slots each. This keeps
// each boundary contiguous for the tape and shares all 29 rows across it.
fn at(word: usize) -> L {
    L::zero().with_term(T::fixed((word / 8 % 32) as u32, 0, (word / 256) as u32))
}

fn product(reg: &mut Region, w: &mut [u64], lane: usize, a: L, b: L) -> L {
    // Slot 5 is free in each quadratic round lane.
    let word = lane * 64 + 5 * 8;
    let v = Region::eval_lin_words(&a, w, 5, 0) * Region::eval_lin_words(&b, w, 5, 0);
    put(w, word, v);
    reg.push_mul(0, 1, a, b, at(word));
    at(word)
}

/// Append constant-shape constraints and fill the witness. The caller
/// must link both targets, both weights and all four claims to their
/// producers. The circuit enforces the final equation even for a false
/// witness, so compilation itself is not a verification decision.
pub fn compile_into(
    layout: &Layout,
    ports: &Ports,
    targets: [E; 2],
    weights: [E; 2],
    words: &mut [u64],
    spec: &mut UnifiedStepSpec,
) -> Result<(), String> {
    let seg = ports.seg;
    let w = data(layout, seg, words)?;
    for i in 0..2 {
        put(w, TARGET + i * 8, targets[i]);
        put(w, WEIGHT + i * 8, weights[i]);
    }
    let mut reg = Region::new(seg, 4, 5);
    // The quadratic region already checks every canonical slot tail.
    reg.tail_lane_end = 0;
    for j in 0..N {
        // In characteristic two each equality factor is 1 + z_j + rho_j.
        let factor = at(POINT + 64 * j).with_same(j as u32).with_const(E::ONE);
        let prev = if j == 0 {
            L::constant(E::ONE)
        } else {
            L::zero().with_term(T::shifted((j - 1) as u32, 0, 4))
        };
        for i in 0..4 {
            let v = Region::eval_lin_words(&prev, w, 5, 8 + i)
                * Region::eval_lin_words(&factor, w, 5, 8 + i);
            put(w, EQUALITY + 256 * i + 8 * j, v);
        }
        reg.push_mul(
            8,
            4,
            prev,
            factor,
            L::zero().with_term(T::shifted(j as u32, 0, 4)),
        );
    }
    let mut target = at(TARGET).xor_with(&product(&mut reg, w, 0, at(MIX), at(TARGET + 8)));
    let right = product(&mut reg, w, 1, at(MIX), at(WEIGHT + 8));
    let delta = at(WEIGHT).xor_with(&right);
    let selector = at(POINT + (N - 1) * 64);
    let mut weight = at(WEIGHT).xor_with(&product(&mut reg, w, 2, selector, delta));
    for i in 0..4 {
        let c = at(MIX + 8 * (i + 1));
        let v = at(BOUNDARY + 256 * i + N * 8);
        let eq = at(EQUALITY + 256 * i + (N - 1) * 8);
        target = target.xor_with(&product(&mut reg, w, 3 + i, c.clone(), v));
        weight = weight.xor_with(&product(&mut reg, w, 7 + i, c, eq));
    }
    let init = Region::eval_lin_words(&target, w, 5, 0);
    reg.push_lin(0, 1, target.xor_with(&at(0)));
    reg.push_mul(0, 1, weight, at(VALUE), at(N * 64));
    let mut chain = Region::new(seg, 6, 3);
    emit_sumcheck_deg2_rows(&mut chain, 0, N);
    let messages: [_; N] = std::array::from_fn(|i| [get(w, i * 64 + 8), get(w, i * 64 + 16)]);
    let rho: [_; N] = std::array::from_fn(|i| get(w, i * 64 + POINT));
    fill_sumcheck_deg2(w, 0, init, &messages, &rho);
    spec.binext_regions.extend([chain, reg]);
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::structured::verify_quad_inner;
    use crate::unified::{LABEL_UNI_INNER, LABEL_UNI_VAL, UnifiedStepCo};
    use dsig_binfield::{BinTarget, BinTranscript, poly::eq_eval};
    use dsig_field::rng::XofRng;
    use dsig_slab::{Bits, KeccakCo, SlabProver, SlabVerifier, keccak::Variant};

    #[test]
    fn joint_inner_binds_tape_and_selector() {
        let mut src = BinTranscript::new(b"fixture");
        let targets = [(); 2].map(|_| src.challenge_ext());
        let weights = [(); 2].map(|_| src.challenge_ext());
        let mut claims = [(); 4].map(|_| (src.challenge_exts(N), src.challenge_ext()));
        claims[0].0[N - 1] = E::ZERO;
        claims[1].0[N - 1] = E::ONE;
        let empty = UnifiedStepProof {
            outer: vec![],
            word_finals: vec![],
            be_finals: vec![],
            bshout: None,
            ring_frob: None,
            fft_gkr: None,
            inner: vec![],
            table_val: E::ZERO,
        };
        let mut proofs = [empty.clone(), empty];
        proofs[0].inner = (0..N)
            .map(|_| [src.challenge_ext(), src.challenge_ext()])
            .collect();

        // Construct a satisfying terminal equation independently. The
        // previous prefix leaves a partial absorb block in this example.
        let mut t = BinTranscript::new(b"inner-fixture");
        let mut rec = TranscriptRecorder::new(b"inner-fixture");
        t.absorb_words(b"previous", &[42; 7]);
        rec.absorb_const_words(&[42; 7]);
        t.absorb_count(b"sheetpan/fan-in", claims.len());
        for (z, v) in &claims {
            t.absorb_ext(b"sheetpan/boundary-point", z);
            t.absorb_ext(b"sheetpan/boundary-value", &[*v]);
        }
        let m = t.challenge_ext();
        let c = t.challenge_exts(4);
        let mut target = targets[0] ^ m * targets[1];
        for ((_, v), a) in claims.iter().zip(&c) {
            target ^= *v * *a;
        }
        let (rho, last) =
            verify_quad_inner(target, &proofs[0].inner, N, LABEL_UNI_INNER, &mut t).unwrap();
        let s = rho[N - 1];
        let mut weight = (E::ONE ^ s) * weights[0] ^ m * s * weights[1];
        for ((z, _), a) in claims.iter().zip(&c) {
            weight ^= eq_eval(z, &rho) * *a;
        }
        proofs[0].table_val = last * weight.inverse();
        t.absorb_ext(LABEL_UNI_VAL, &[proofs[0].table_val]);
        t.align();

        let layout = Layout::new(&[("keccak", 19), ("inner", VARS)]).unwrap();
        let seg = layout.id("inner").unwrap();
        let k = layout.id("keccak").unwrap();
        let mut words = vec![0; layout.words()];
        let mut dst = vec![];
        let ports = record(
            &layout, seg, &claims, &proofs, &mut rec, &mut dst, &mut words,
        )
        .unwrap();
        assert_eq!(ports.mix, m);
        assert_eq!(ports.coeffs.as_slice(), c);
        assert_eq!(ports.point, rho);

        let mut base = UnifiedStepSpec {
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
        let tape =
            super::super::tape::compile_into(&layout, k, rec, &dst, &mut words, &mut base).unwrap();
        assert_eq!(&tape.state, t.state());
        assert_eq!(tape.squeezed_words, 5 * (5 + N));

        let mut spec = base.clone();
        compile_into(&layout, &ports, targets, weights, &mut words, &mut spec).unwrap();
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
        for off in [
            8,
            16,
            POINT + 64 * 28,
            TARGET,
            TARGET + 8,
            MIX,
            MIX + 32,
            WEIGHT,
            WEIGHT + 8,
            VALUE,
            BOUNDARY + 256 * 3 + 8 * 28,
            BOUNDARY + 256 * 2 + 8 * 29,
            EQUALITY + 8 * 28,
        ] {
            let i = layout.word_range(seg).start + off;
            words[i] ^= 1;
            assert!(check(&words).is_err(), "unchecked word {off}");
            words[i] ^= 1;
        }

        // Issue complete candidates under the same key, including the bad witness.
        let run = |table| {
            let hash = KeccakCo {
                variant: Variant::TurboShake12,
                seg: k,
                instances: 128,
            };
            let mut rng = XofRng::from_seed([19; 32]);
            let mut tp = BinTranscript::new(b"joint-inner");
            let mut sp = SlabProver::commit(
                layout.clone(),
                table,
                BinTarget::Classical128,
                b"joint",
                &mut tp,
            )
            .unwrap();
            let gkr = sp.run(&hash, &mut rng, &mut tp).unwrap();
            let prior = sp.take_claims();
            let uni = UnifiedStepCo {
                spec: &spec,
                vk_digest: spec.spec_digest(),
                dynamic_values: &[],
                prior_claims: &prior,
            };
            let proof = sp.run(&uni, &mut rng, &mut tp).unwrap();
            let opening = sp.open(&mut tp).unwrap();
            let mut tv = BinTranscript::new(b"joint-inner");
            let mut sv = SlabVerifier::new(
                layout.clone(),
                &opening.commitment,
                BinTarget::Classical128,
                b"joint",
                &mut tv,
            )
            .unwrap();
            sv.run(&hash, &gkr, &mut tv).unwrap();
            let prior = sv.take_claims();
            let verifier = UnifiedStepCo {
                prior_claims: &prior,
                ..uni
            };
            sv.run(&verifier, &proof, &mut tv).is_ok() && sv.finish(&opening, &mut tv).is_ok()
        };
        assert!(run(words.clone()));
        compile_into(
            &layout,
            &ports,
            targets,
            [weights[0], weights[1] ^ E::ONE],
            &mut words,
            &mut base,
        )
        .unwrap();
        assert_eq!(spec.spec_digest(), base.spec_digest());
        assert!(!run(words));
    }
}
