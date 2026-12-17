//! Radix-four FFT-GKR finals for SFR2 and projected proofs. The recorder
//! supplies the round chains and their challenges. These rows bind the
//! chains to one another and to the two outgoing linear obligations.
//!
//! The rows are `Dsig.Sheetpan.Fft.template`, loaded from
//! `descriptors/fft.spg`: one region per supported profile, written out in
//! Lean layer by layer with the twiddles of `Subspaces::coset` computed
//! there. `Dsig.Sheetpan.FftSound.accepts` states that on every satisfying
//! table each layer's final claim is the check of
//! `Radix4FftGkrSpec::verify`, the claims chain from the codeword claim to
//! the coefficient claim, and the outputs hold the claims, `r0` and the
//! coefficient point.
use super::standard_unified::{SEGMENT_VARS, Slots};
use crate::fft_gkr::{CodewordOrder, Radix4FftGkrSpec};
use crate::lean_piece::{FFT, Template, consts};
use crate::unified::UnifiedStepSpec;
use dsig_slab::{Layout, SegId};
use std::sync::OnceLock;

// Fixed output starts for every profile, in segment-relative words.
// Active extents are d_final and final_vars, respectively. Inactive
// suffixes never enter the lookup or query. Each slot is eight words.
pub const CW_WORD: usize = 8 * consts::FFT_CW_SLOT;
pub const COEFFS_WORD: usize = 8 * consts::FFT_COEFFS_SLOT;
#[cfg(test)]
const R0_WORD: usize = 8 * consts::FFT_R0_SLOT;
pub const R_COEFFS_WORD: usize = 8 * consts::FFT_R_COEFFS_SLOT;

/// The parameter words of `Dsig.Sheetpan.Fft.template`: the profile, the
/// codeword and coefficient claims, `r0`, then per layer its initial and
/// final claims, its four finals, its two betas and its round challenges.
fn params(fg: &Radix4FftGkrSpec, slots: &Slots) -> Vec<u64> {
    let order = match fg.order {
        CodewordOrder::Planar => 0,
        CodewordOrder::Tuple => 1,
    };
    let mut ps = vec![
        order,
        fg.d0 as u64,
        fg.total_folds as u64,
        fg.final_vars as u64,
        fg.log_inv_rate as u64,
        slots.fft_cw_val as u64,
        slots.fft_coeffs_val as u64,
    ];
    ps.extend(slots.fft_r0.iter().map(|&x| x as u64));
    for layer in 0..slots.fft_rho.len() {
        ps.extend([slots.fft_initial[layer], slots.fft_final[layer]].map(|x| x as u64));
        ps.extend(slots.fft_finals[layer].map(|x| x as u64));
        ps.extend(slots.fft_betas[layer].map(|x| x as u64));
        ps.extend(slots.fft_rho[layer].iter().map(|&x| x as u64));
    }
    ps
}

pub fn finish(
    layout: &Layout,
    main: SegId,
    slots: &Slots,
    fg: &Radix4FftGkrSpec,
    words: &mut [u64],
    spec: &mut UnifiedStepSpec,
) -> Result<(), String> {
    let d = fg.d_final();
    let layers = fg.num_layers();
    if words.len() != layout.words()
        || layout
            .segments()
            .get(main.0)
            .is_none_or(|s| s.vars != SEGMENT_VARS)
        || slots.fft_r0.len() != d
        || slots.fft_initial.len() != layers
        || slots.fft_final.len() != layers
        || slots.fft_rho.len() != layers
        || slots.fft_finals.len() != layers
        || slots.fft_betas.len() != layers
        || (0..layers).any(|l| slots.fft_rho[l].len() + 2 * l + 2 != d)
    {
        return Err("FFT finals layout".into());
    }
    static TEMPLATE: OnceLock<Result<Template, String>> = OnceLock::new();
    let regions = spec.binext_regions.len();
    TEMPLATE
        .get_or_init(|| Template::decode(FFT))
        .as_ref()
        .map_err(Clone::clone)?
        .piece(&params(fg, slots))?
        .install(layout, &[main], words, spec)?;
    // The template has a region only for the profiles Lean writes out:
    // the first projection's planar 26-bit FFT, the second projection's
    // 27-bit tuple FFT, and later projected children's tuple FFT at d0 = 25.
    if spec.binext_regions.len() != regions + 1 {
        return Err("unsupported FFT profile".into());
    }
    Ok(())
}

/// The rows as this file wrote them by hand before they came from Lean,
/// kept only to compare the two registrations. Removed once compared.
#[cfg(test)]
mod hand {
    use super::super::standard_bs::{Gates, at};
    use super::*;
    use crate::structured::RowBinExtLin as L;
    use dsig_binfield::{BinExt as E, pcs::Subspaces};
    const SCRATCH: usize = R_COEFFS_WORD / 8 + 12;

    pub(super) fn finish(
        layout: &Layout,
        main: SegId,
        slots: &Slots,
        fg: &Radix4FftGkrSpec,
        words: &mut [u64],
        spec: &mut UnifiedStepSpec,
    ) -> Result<(), String> {
    let d = fg.d_final();
    let layers = fg.num_layers();
    let mut chain = Gates::new(main, &mut words[layout.word_range(main)], SCRATCH);
    let subs = Subspaces::coset(fg.d0, fg.total_folds + fg.final_vars);
    let mut r = slots.fft_r0.clone();
    let mut carried = at(slots.fft_cw_val);
    for layer in 0..layers {
        let q = d - 2 * layer - 2;
        let rho = &slots.fft_rho[layer];
        if rho.len() != q {
            return Err("FFT sumcheck width".into());
        }
        chain
            .row
            .push_lin(0, 1, carried.xor_with(&at(slots.fft_initial[layer])));

        // Interpolate both coset twiddles at the layer's random point.
        // In characteristic two the equality factor for a pair is 1+x+y.
        let s = fg.total_folds + 2 * layer;
        let (basis0, basis1) = (subs.step_basis(s), subs.step_basis(s + 1));
        let mut a = at(r[0]).with_const(E::from_gf64(subs.twiddle(s, 0)));
        let mut b = L::constant(E::from_gf64(subs.twiddle(s + 1, 0)));
        let eq = chain.eq(&r[2..2 + q], rho);
        let scalar = |v| L::constant(E::from_gf64(v));
        for (j, &x) in rho.iter().enumerate() {
            a = chain.fma(at(x), scalar(basis0[j + 1]), a);
            b = chain.fma(at(x), scalar(basis1[j]), b);
        }
        let k = chain.mul(at(r[1]), scalar(basis0[0]));
        let b1 = b.xor_with(&at(r[1]));
        let a1 = a.xor_with(&k);
        let c11 = chain.mul(a, b1.clone());
        let c11 = chain.fma(k, b.with_const(E::ONE), c11);
        let [v00, v01, v10, v11] = slots.fft_finals[layer].map(at);
        let rhs = chain.fma(b1, v01.clone(), v00.clone());
        let rhs = chain.fma(a1, v10.clone(), rhs);
        let rhs = chain.fma(c11, v11.clone(), rhs);
        chain
            .row
            .push_mul(0, 1, eq, rhs, at(slots.fft_final[layer]));
        // Two fresh challenges reduce the four final scalars to the
        // next layer's initial claim. Preserve all higher coordinates.
        let [beta0, beta1] = slots.fft_betas[layer];
        let lo = chain.fma(at(beta0), v00.xor_with(&v01), v00);
        let hi = chain.fma(at(beta0), v10.xor_with(&v11), v10);
        carried = chain.fma(at(beta1), lo.xor_with(&hi), lo);
        r[..q].copy_from_slice(rho);
        r[q..q + 2].copy_from_slice(&[beta0, beta1]);
    }
    chain
        .row
        .push_lin(0, 1, carried.xor_with(&at(slots.fft_coeffs_val)));
    let mut output = |dst, src| {
        chain.assign(dst, L::zero(), L::zero(), at(src));
    };
    output(CW_WORD / 8, slots.fft_cw_val);
    output(COEFFS_WORD / 8, slots.fft_coeffs_val);
    for (i, &x) in slots.fft_r0.iter().enumerate() {
        output(R0_WORD / 8 + i, x);
    }
    for (i, &x) in r.iter().rev().take(fg.final_vars).enumerate() {
        output(R_COEFFS_WORD / 8 + i, x);
    }
    spec.binext_regions.push(chain.row);
    Ok(())
    }
}

/// The Lean template registers the hand rows: same spec digest, same
/// filled table, for every profile and two slot assignments each.
#[test]
fn lean_fft_rows_equal_the_hand_rows() {
    use crate::transition::join::wrap::opening::empty;
    use dsig_binfield::BinTranscript;
    let layout = Layout::new(&[("main", SEGMENT_VARS)]).unwrap();
    let main = layout.id("main").unwrap();
    let mut tx = BinTranscript::new(b"fft-lean-hand");
    let mut compared = 0;
    for (order, d0, total_folds, final_vars) in [
        (CodewordOrder::Planar, 26, 11, 12),
        (CodewordOrder::Tuple, 27, 14, 10),
        (CodewordOrder::Tuple, 25, 12, 10),
        (CodewordOrder::Tuple, 26, 13, 10),
    ] {
        let fg = Radix4FftGkrSpec {
            d0,
            total_folds,
            final_vars,
            log_inv_rate: 3,
            order,
            cw_seg: main,
            coeffs_seg: main,
            coeffs_sub: 0,
            batch_vars: 0,
        };
        let d = fg.d_final();
        for spread in [1, 37] {
            let mut next = 0;
            let mut fresh = || {
                next += spread;
                next % 6900
            };
            let mut s = Slots::default();
            s.fft_cw_val = fresh();
            s.fft_coeffs_val = fresh();
            s.fft_r0 = (0..d).map(|_| fresh()).collect();
            for l in 0..fg.num_layers() {
                s.fft_initial.push(fresh());
                s.fft_final.push(fresh());
                s.fft_finals.push([(); 4].map(|_| fresh()));
                s.fft_betas.push([(); 2].map(|_| fresh()));
                s.fft_rho.push((0..d - 2 * l - 2).map(|_| fresh()).collect());
            }
            let mut words = vec![0; layout.words()];
            let w = &mut words[layout.word_range(main)];
            for i in 0..6900 {
                crate::structured::RowBinExtRegion::write_slot(w, 0, i, 0, tx.challenge_ext());
            }
            let mut other = words.clone();
            let (mut a, mut b) = (empty(), empty());
            finish(&layout, main, &s, &fg, &mut words, &mut a).unwrap();
            hand::finish(&layout, main, &s, &fg, &mut other, &mut b).unwrap();
            assert_eq!(a.spec_digest(), b.spec_digest(), "{order:?} d0={d0} spread={spread}");
            assert!(words == other, "{order:?} d0={d0} spread={spread}");
            compared += 1;
            // The same slots under a profile Lean does not write out.
            let unsupported = Radix4FftGkrSpec {
                d0: d0 + 10,
                total_folds: total_folds + 10,
                ..fg
            };
            let mut c = empty();
            assert!(finish(&layout, main, &s, &unsupported, &mut words, &mut c).is_err());
        }
    }
    println!("compared {compared} registrations");
}

#[test]
fn sfr2_fft_layer_finals_match_native() {
    compare_fft(CodewordOrder::Planar, 26, 11, 12);
}

#[test]
fn projected_fft_layer_finals_match_native() {
    compare_fft(CodewordOrder::Tuple, 27, 14, 10);
    compare_fft(CodewordOrder::Tuple, 25, 12, 10);
}

#[cfg(test)]
fn compare_fft(order: CodewordOrder, d0: usize, total_folds: usize, final_vars: usize) {
    use crate::fft_gkr::{deg4_monomial_next_claim, eval_additive_fft_layers, write_planar_cw};
    use crate::structured::RowBinExtRegion as Region;
    use dsig_binfield::{BinExt as E, BinTranscript, GF2_64};
    use dsig_field::rng::SplitMix64;
    use dsig_slab::Bits;
    let d = final_vars + 3;
    let layout = Layout::new(&[
        ("cw", d + 9),
        ("coeffs", final_vars + 9),
        ("main", super::standard_unified::SEGMENT_VARS),
    ])
    .unwrap();
    let main = layout.id("main").unwrap();
    let fg = Radix4FftGkrSpec {
        d0,
        total_folds,
        final_vars,
        log_inv_rate: 3,
        order,
        cw_seg: layout.id("cw").unwrap(),
        coeffs_seg: layout.id("coeffs").unwrap(),
        coeffs_sub: 0,
        batch_vars: 0,
    };
    assert!(fg.validate(&layout));
    let mut words = vec![0; layout.words()];
    let mut rng = SplitMix64::new(0x4f50454e);
    let coeffs: Vec<_> = (0..1usize << final_vars)
        .map(|_| E([(); 5].map(|_| GF2_64(rng.next_u64()))))
        .collect();
    for (i, &c) in coeffs.iter().enumerate() {
        Region::write_slot(&mut words[layout.word_range(fg.coeffs_seg)], 0, i, 0, c);
    }
    let code = eval_additive_fft_layers(&coeffs, d0, total_folds, final_vars, 3);
    let cw = &mut words[layout.word_range(fg.cw_seg)];
    match order {
        CodewordOrder::Planar => write_planar_cw(cw, d, &code[0]),
        CodewordOrder::Tuple => {
            for (i, &x) in code[0].iter().enumerate() {
                Region::write_slot(cw, 0, i, 0, x);
            }
        }
    }
    let mut tx = BinTranscript::new(b"three-stage-fft-finals");
    let (proof, _) = fg.prove(&layout, &words, &mut tx.clone());
    let native = fg.verify(&proof, &mut tx.clone()).unwrap();

    // Replay the precise transcript on the same messages. Native final
    // values are only used as the comparison oracle, never as inputs.
    let mut n = 0;
    let mut slots = Slots::default();
    {
        let w = &mut words[layout.word_range(main)];
        let mut put = |x: E| {
            let i = n;
            Region::write_slot(w, 0, i, 0, x);
            n += 1;
            i
        };
        slots.fft_r0 = tx.challenge_exts(d).into_iter().map(&mut put).collect();
        tx.absorb_ext(b"cw", &[proof.cw_val]);
        slots.fft_cw_val = put(proof.cw_val);
        let mut current = proof.cw_val;
        for layer in &proof.layers {
            slots.fft_initial.push(put(current));
            let mut rho = vec![];
            for &msg in &layer.rounds {
                tx.absorb_ext(b"round", &msg);
                let r = tx.challenge_ext();
                rho.push(put(r));
                current = deg4_monomial_next_claim(current, msg, r);
            }
            slots.fft_final.push(put(current));
            slots.fft_rho.push(rho);
            tx.absorb_ext(b"final", &layer.finals);
            slots.fft_finals.push(layer.finals.map(&mut put));
            let (a, b) = (tx.challenge_ext(), tx.challenge_ext());
            slots.fft_betas.push([put(a), put(b)]);
            let [x, y, z, w] = layer.finals;
            let l = x ^ a * (x ^ y);
            let h = z ^ a * (z ^ w);
            current = l ^ b * (l ^ h);
        }
        slots.fft_coeffs_val = put(current);
    }
    let mut spec = crate::transition::join::wrap::opening::empty();
    finish(&layout, main, &slots, &fg, &mut words, &mut spec).unwrap();
    spec.validate(&layout).unwrap();
    let check = |words: &[u64]| {
        spec.check_witness(
            &Bits {
                layout: &layout,
                words,
            },
            &[],
        )
    };
    check(&words).unwrap();
    let out = &words[layout.word_range(main)];
    let expected = [
        (CW_WORD / 8, native.cw_val),
        (COEFFS_WORD / 8, native.coeffs_val),
    ]
    .into_iter()
    .chain((R0_WORD / 8..).zip(native.r0))
    .chain((R_COEFFS_WORD / 8..).zip(native.r_coeffs));
    for (i, target) in expected {
        assert_eq!(Region::read_slot(out, 0, i, 0), target);
    }
    for i in (0..n)
        .chain(CW_WORD / 8..R0_WORD / 8 + d)
        .chain(R_COEFFS_WORD / 8..R_COEFFS_WORD / 8 + final_vars)
    {
        let at = layout.word_range(main).start + 8 * i;
        words[at] ^= 1;
        assert!(check(&words).is_err(), "unbound FFT scalar {i}");
        words[at] ^= 1;
    }
}
