//! The mask-binding check of the in-process spline layers ([`dark_nonlin::mask_bind`]): `W = omega^{-r_top}` is
//! computed inside the MPC from the key dealer's authenticated mask, through bits it inputs, square checks and a
//! linear tie, and every gate's key must satisfy `sum_i omega^i u_i = W` (vector payloads: `= r_low^m W`).
//!
//! Each tooth runs an attack twice: with the relevant check switched off it is accepted (layer and SPDZ MAC check)
//! and changes that gate's output; with the check on it is rejected, in the layer and in the MAC check.

use dark_nonlin::field61::fp61_add;
use dark_nonlin::spline3pc::{eval_quad_spline_layer_3pc, eval_spline_layer_3pc, FaultInjection, SpdzLayerContext, SplineError};
use dark_nonlin::spline64::{eval_cubic64_spline_layer_3pc, share_u18_3pc, SplineTable64Cubic};
use dark_nonlin::tables::{share_u22_3pc, share_u32_3pc, SplineTable256Quad, SplineTable4096};
use dark_nonlin::vec_spline3pc::{eval_vec_spline_layer_3pc, VecSplineTable};

fn silu(x: f64) -> f64 {
    x / (1.0 + (-x).exp())
}

const N: usize = 40;

fn xs() -> Vec<f64> {
    (0..N).map(|i| -7.0 + 14.0 * i as f64 / N as f64).collect()
}

/// FNV-1a over every output share word.
fn digest(ys: &[[u64; 3]]) -> u64 {
    let mut h = 0xcbf2_9ce4_8422_2325u64;
    for y in ys {
        for &w in y {
            for b in w.to_le_bytes() {
                h = (h ^ b as u64).wrapping_mul(0x0100_0000_01b3);
            }
        }
    }
    h
}

struct Layers {
    lin: SplineTable4096,
    sh_lin: Vec<[u32; 3]>,
    quad: SplineTable256Quad,
    sh_quad: Vec<[u32; 3]>,
    cubic: SplineTable64Cubic,
    sh_cubic: Vec<[u32; 3]>,
    vq: VecSplineTable,
    sh_vq: Vec<[u32; 3]>,
    vc: VecSplineTable,
    sh_vc: Vec<[u32; 3]>,
}

fn layers() -> Layers {
    let x = xs();
    let lin = SplineTable4096::silu();
    let sh_lin = x.iter().enumerate().map(|(i, &v)| share_u32_3pc(lin.encode_ring_u32(v), b"mb", i as u64)).collect();
    let quad = SplineTable256Quad::silu();
    let sh_quad = x.iter().enumerate().map(|(i, &v)| share_u22_3pc(quad.encode_ring_u22(v), b"mb", i as u64)).collect();
    let cubic = SplineTable64Cubic::silu();
    let sh_cubic = x.iter().enumerate().map(|(i, &v)| share_u18_3pc(cubic.encode_ring(v), b"mb", i as u64)).collect();
    let vq = VecSplineTable::quad256(-8.0, 16.0, silu);
    let sh_vq = x.iter().enumerate().map(|(i, &v)| share_u22_3pc(vq.encode_ring(v), b"mb", i as u64)).collect();
    let vc = VecSplineTable::cubic64(-8.0, 16.0, silu);
    let sh_vc = x.iter().enumerate().map(|(i, &v)| share_u18_3pc(vc.encode_ring(v), b"mb", i as u64)).collect();
    Layers { lin, sh_lin, quad, sh_quad, cubic, sh_cubic, vq, sh_vq, vc, sh_vc }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Kind {
    Linear,
    Quad,
    Cubic,
    VecQuad,
    VecCubic,
}

const KINDS: [Kind; 5] = [Kind::Linear, Kind::Quad, Kind::Cubic, Kind::VecQuad, Kind::VecCubic];

impl Kind {
    fn buckets(self) -> usize {
        match self {
            Kind::Linear => 4096,
            Kind::Quad | Kind::VecQuad => 256,
            Kind::Cubic | Kind::VecCubic => 64,
        }
    }

    /// `(frac_bits, ring_bits)`.
    fn ring(self) -> (usize, usize) {
        match self {
            Kind::Linear => (20, 32),
            Kind::Quad | Kind::VecQuad => (14, 22),
            Kind::Cubic | Kind::VecCubic => (12, 18),
        }
    }

    fn shares(self, l: &Layers) -> Vec<[u32; 3]> {
        match self {
            Kind::Linear => l.sh_lin.clone(),
            Kind::Quad => l.sh_quad.clone(),
            Kind::Cubic => l.sh_cubic.clone(),
            Kind::VecQuad => l.sh_vq.clone(),
            Kind::VecCubic => l.sh_vc.clone(),
        }
    }
}

/// Run one layer on `sh`. `Ok`: the layer accepted and so did the SPDZ MAC check; returns the output shares and
/// their reconstructions. `Err`: the layer's error, after asserting that the MAC check over the recorded zero checks
/// rejects as well.
fn run_on(l: &Layers, kind: Kind, sh: &[[u32; 3]], seed: u8, f: &FaultInjection) -> Result<(Vec<[u64; 3]>, Vec<u64>), SplineError> {
    let mut ctx = SpdzLayerContext::new([seed; 16]);
    let r = match kind {
        Kind::Linear => eval_spline_layer_3pc(&l.lin, sh, &mut ctx, f).map(|r| r.0),
        Kind::Quad => eval_quad_spline_layer_3pc(&l.quad, sh, &mut ctx, f).map(|r| r.0),
        Kind::Cubic => eval_cubic64_spline_layer_3pc(&l.cubic, sh, &mut ctx, f).map(|r| r.0),
        Kind::VecQuad => eval_vec_spline_layer_3pc(&l.vq, sh, &mut ctx, f).map(|r| r.0 .0),
        Kind::VecCubic => eval_vec_spline_layer_3pc(&l.vc, sh, &mut ctx, f).map(|r| r.0 .0),
    };
    let mac = ctx.verify_layer_batch(b"mask-binding-test");
    match r {
        Ok(ys) => {
            mac.unwrap_or_else(|e| panic!("{kind:?}: layer accepted but the MAC check rejected: {e:?}"));
            let sums = ys.iter().map(|y| fp61_add(fp61_add(y[0], y[1]), y[2])).collect();
            Ok((ys, sums))
        }
        Err(e) => {
            if !matches!(e, SplineError::OneHotCheckFailed { .. }) {
                assert!(mac.is_err(), "{kind:?}: layer rejected ({e:?}) but the MAC check over its zero checks accepted");
            }
            Err(e)
        }
    }
}

fn run(l: &Layers, kind: Kind, seed: u8, f: &FaultInjection) -> Result<(Vec<[u64; 3]>, Vec<u64>), SplineError> {
    run_on(l, kind, &kind.shares(l), seed, f)
}

/// The weakened run is accepted and changes exactly gate `g`'s output; the strict run fails with `want`.
fn tooth(l: &Layers, kind: Kind, g: usize, weak: FaultInjection, strict: FaultInjection, want: fn(&SplineError) -> bool, what: &str) {
    let (_, honest) = run(l, kind, 0x71, &FaultInjection::default()).unwrap();
    let (_, got) = run(l, kind, 0x71, &weak).unwrap_or_else(|e| panic!("{kind:?} {what}: weakened checker must accept, got {e:?}"));
    for i in 0..N {
        assert_eq!(got[i] != honest[i], i == g, "{kind:?} {what}: gate {i} (attacked gate {g})");
    }
    match run(l, kind, 0x71, &strict) {
        Err(e) if want(&e) => {}
        other => panic!("{kind:?} {what}: expected rejection, got {:?}", other.map(|_| ())),
    }
}

fn is_tie(e: &SplineError) -> bool {
    matches!(e, SplineError::MaskTieFailed { .. })
}
fn is_bind(e: &SplineError) -> bool {
    matches!(e, SplineError::MaskBindingFailed { .. })
}
fn is_bit(e: &SplineError) -> bool {
    matches!(e, SplineError::BitCheckFailed { .. })
}

/// Honest layers pass every check. Their reconstructed outputs are bit-identical to those of the tree at 8edb8ad,
/// whose outputs were themselves share-for-share identical to the tree before any mask-binding check (`sums`,
/// recorded by running these inputs and context seeds at 8edb8ad). The vector gates' output shares are bit-identical
/// to the pre-mask-binding tree (`shares[3..]`, recorded there before 302a43b). The scalar gates' output shares
/// changed deliberately: they are now evaluator shares re-shared from an authenticated `[y]` with the MAC
/// preprocessor's randomness, not 2-of-2 shares built from the key dealer's `r_low` shares and triples;
/// `shares[..3]` holds the new digests.
#[test]
fn honest_outputs_unchanged_by_mask_binding() {
    let l = layers();
    let sums = [0xd04641ee8b0567d1u64, 0xf7a8ce524381f2da, 0x21c779b78e4e2500, 0xdac864b7baa07ff0, 0x5e981dda54cd83c6];
    let shares = [0xa351a38d2bf34b30u64, 0x4e763e98cefcaed9, 0x706f33b65ff6e670, 0x67b5db305afc59bb, 0xdaf36ce1b50a335d];
    for (i, kind) in KINDS.into_iter().enumerate() {
        let (ys, y) = run(&l, kind, 0x61 + i as u8, &FaultInjection::default()).unwrap();
        assert_eq!(digest(&y.iter().map(|&v| [v, 0, 0]).collect::<Vec<_>>()), sums[i], "{kind:?} reconstructed outputs");
        assert_eq!(digest(&ys), shares[i], "{kind:?} output shares");
    }
}

/// (a) The attack the earlier design missed: the key dealer shifts the key by `j` and inputs the bits of the mask
/// that shifted key belongs to. With `W` supplied by the dealer to match its key (the design of 302a43b) every
/// check passes and the gate output is wrong. With `W` computed from the bits, the bits no longer reconstruct the
/// authenticated `r_a + r_b + r_c`, and the linear tie rejects.
#[test]
fn a_shifted_key_with_matching_bits_passes_dealer_w_fails_tie() {
    let l = layers();
    for kind in KINDS {
        let k = kind.buckets();
        for (g, j) in [(0usize, 1usize), (13, 5), (N - 1, k - 1)] {
            let legacy = FaultInjection { shift_alpha: Some((g, j)), legacy_dealer_w: true, ..Default::default() };
            let real = FaultInjection { shift_alpha: Some((g, j)), bits_follow_key: true, ..Default::default() };
            tooth(&l, kind, g, legacy, real, is_tie, &format!("dealer-W vs computed-W, shift {j}"));
        }
    }
}

/// (b) Key shifted by `j`, bits honest: the computed `W` is that of the true mask and the binding zero check rejects.
#[test]
fn b_shifted_key_honest_bits_fails_binding() {
    let l = layers();
    for kind in KINDS {
        let k = kind.buckets();
        for (g, j) in [(0usize, 1usize), (13, 5), (N - 1, k - 1)] {
            let weak = FaultInjection { shift_alpha: Some((g, j)), skip_mask_binding: true, ..Default::default() };
            let strict = FaultInjection { shift_alpha: Some((g, j)), ..Default::default() };
            tooth(&l, kind, g, weak, strict, is_bind, &format!("shift {j}"));
        }
    }
}

/// (c) Non-bit values: the dealer shifts the key by `j`, moves `b_F` off `{0, 1}` so the computed `W` equals
/// `omega^{alpha + j}`, and restores the tie through `b_0`. Tie and binding pass; only the square check rejects.
#[test]
fn c_non_bit_values_fail_square_check() {
    let l = layers();
    for kind in KINDS {
        for (g, j) in [(4usize, 1usize), (22, 3)] {
            let weak = FaultInjection { nonbit_shift: Some((g, j)), shift_alpha: Some((g, j)), skip_square_check: true, ..Default::default() };
            let strict = FaultInjection { nonbit_shift: Some((g, j)), shift_alpha: Some((g, j)), ..Default::default() };
            tooth(&l, kind, g, weak, strict, is_bit, &format!("non-bit shift {j}"));
        }
    }
}

/// (d) Bits that do not reconstruct `r_a + r_b + r_c`: those of the shifted key's mask (binding then passes, so only
/// the tie stands between the attack and a wrong output), and a single flipped bit with the key honest.
#[test]
fn d_bits_not_of_the_mask_fail_tie() {
    let l = layers();
    for kind in KINDS {
        let k = kind.buckets();
        for (g, j) in [(2usize, 1usize), (31, k / 2)] {
            let weak = FaultInjection { shift_alpha: Some((g, j)), bits_follow_key: true, skip_mask_tie: true, ..Default::default() };
            let strict = FaultInjection { shift_alpha: Some((g, j)), bits_follow_key: true, ..Default::default() };
            tooth(&l, kind, g, weak, strict, is_tie, &format!("bits of shifted mask, shift {j}"));
        }
        // A single flipped bit, key honest: the tie rejects. With the tie off, a top bit or (vector gates) a low
        // bit also moves `W` or `W_m` and the binding check rejects; a low bit of a scalar gate moves `[r_low]` in
        // the output polynomial and is accepted with that gate's output wrong; a wrap bit feeds nothing.
        let (frac, ring) = kind.ring();
        let (_, honest) = run(&l, kind, 0x74, &FaultInjection::default()).unwrap();
        for i in [0, frac - 1, frac, ring - 1, ring] {
            let r = run(&l, kind, 0x74, &FaultInjection { flip_bit: Some((9, i)), ..Default::default() });
            assert!(matches!(r, Err(SplineError::MaskTieFailed { gate: 9 })), "{kind:?} flip bit {i}: {:?}", r.map(|_| ()));
            let off = run(&l, kind, 0x74, &FaultInjection { flip_bit: Some((9, i)), skip_mask_tie: true, ..Default::default() });
            let vector = matches!(kind, Kind::VecQuad | Kind::VecCubic);
            if (frac..ring).contains(&i) || (vector && i < frac) {
                assert!(matches!(off, Err(SplineError::MaskBindingFailed { gate: 9 })), "{kind:?} flip {i}, tie off: {:?}", off.map(|_| ()));
            } else {
                let got = off.unwrap_or_else(|e| panic!("{kind:?} flip {i}, tie off: {e:?}")).1;
                for g in 0..N {
                    assert_eq!(got[g] != honest[g], g == 9 && i < frac, "{kind:?} flip {i}, tie off: gate {g}");
                }
            }
        }
    }
}

/// (e) Vector gates: right index, payload built from `r_low + delta`, bits honest: the binding zero checks of
/// components `m >= 1` reject.
#[test]
fn e_vector_payload_wrong_r_low_fails_binding() {
    let l = layers();
    for kind in [Kind::VecQuad, Kind::VecCubic] {
        for (g, delta) in [(2usize, 1u64), (21, 700)] {
            let weak = FaultInjection { payload_r_low_delta: Some((g, delta)), skip_mask_binding: true, ..Default::default() };
            let strict = FaultInjection { payload_r_low_delta: Some((g, delta)), ..Default::default() };
            tooth(&l, kind, g, weak, strict, is_bind, &format!("payload r_low + {delta}"));
        }
    }
}

/// One thing a corrupt key dealer can still do: change its own input share. `x_c' = x_c + j 2^F` with
/// `r_c' = r_c - j 2^F` keeps `u_c`, and an honest deal for that mask passes every check. The gate then outputs
/// exactly what an honest run on the substituted shares outputs: an input substitution of `c`'s own share, which this
/// layer cannot rule out because `x_c` is a fresh input here (see `mask_bind` module docs). One instance; it does not
/// show that nothing else remains (the scalar teeth `scalar_r_low_old_accepts_new_rejects` and `output_triple_old_accepts_new_rejects` cover what
/// the scalar output used to leave open).
#[test]
fn own_share_substitution_passes_and_equals_substituted_input() {
    let l = layers();
    for kind in KINDS {
        let (frac, ring) = kind.ring();
        let g = 10usize;
        let j = 3usize;
        let (_, got) = run(&l, kind, 0x75, &FaultInjection { substitute_own_share: Some((g, j)), ..Default::default() }).unwrap();
        let mut sh = kind.shares(&l);
        let c = g % 3;
        let mask = ((1u64 << ring) - 1) as u32;
        sh[g][c] = sh[g][c].wrapping_add(((j as u64) << frac) as u32) & mask;
        let (_, want) = run_on(&l, kind, &sh, 0x75, &FaultInjection::default()).unwrap();
        assert_eq!(got, want, "{kind:?}");
        let (_, honest) = run(&l, kind, 0x75, &FaultInjection::default()).unwrap();
        assert_ne!(got[g], honest[g], "{kind:?}: the substitution must move the evaluation point");
    }
}

/// The one-hot check is still needed: a non-unit key `e_alpha + delta e_alpha - delta omega^{alpha - i} e_i` has
/// `sum_i omega^i u_i = omega^alpha`, so bits, tie and binding all pass. With the one-hot check off the layer and the
/// MAC check accept and the output is wrong; with it on, the one-hot check rejects. Scalar gates.
#[test]
fn binding_preserving_non_unit_key_needs_one_hot() {
    let l = layers();
    for kind in [Kind::Linear, Kind::Quad, Kind::Cubic] {
        for g in [3usize, 17] {
            let weak = FaultInjection { blend_binding_preserving: Some((g, 99)), skip_one_hot: true, ..Default::default() };
            let strict = FaultInjection { blend_binding_preserving: Some((g, 99)), ..Default::default() };
            tooth(&l, kind, g, weak, strict, |e| matches!(e, SplineError::OneHotCheckFailed { .. }), "binding-preserving blend");
        }
    }
}

/// The scalar output polynomial before and after it was moved into the MPC. Old construction
/// ([`FaultInjection::legacy_scalar_output`]): the key dealer deals the evaluators shares of `r_low + delta`; every
/// check passes and that gate's output is wrong. New construction: `[r_low]` is the low part of the tied bits, so
/// the dealer's only handle is to input the bits of `r_a + r_b + r_c + delta`; with the tie off that is accepted and
/// moves the output, with it on the tie rejects.
#[test]
fn scalar_r_low_old_accepts_new_rejects() {
    let l = layers();
    for kind in [Kind::Linear, Kind::Quad, Kind::Cubic] {
        let (_, honest) = run(&l, kind, 0x71, &FaultInjection::default()).unwrap();
        let old = FaultInjection { scalar_r_low_delta: Some((6, 5)), legacy_scalar_output: true, ..Default::default() };
        let (_, got) = run(&l, kind, 0x71, &old).unwrap_or_else(|e| panic!("{kind:?}: old construction must accept, got {e:?}"));
        for i in 0..N {
            assert_eq!(got[i] != honest[i], i == 6, "{kind:?} old construction, gate {i}");
        }
        let weak = FaultInjection { scalar_r_low_delta: Some((6, 5)), skip_mask_tie: true, ..Default::default() };
        let strict = FaultInjection { scalar_r_low_delta: Some((6, 5)), ..Default::default() };
        tooth(&l, kind, 6, weak, strict, is_tie, "r_low + 5");
    }
}

/// Old construction: the key dealer deals a 2PC Beaver triple whose product share is off by `delta`; every check
/// passes and that gate's output is wrong. New construction: the triples are the MAC preprocessor's; the dealer's
/// only handle on the output product is its broadcast share of an opening. Lying there by `delta` also moves the
/// output, the layer returns `Ok` (openings are not flagged in-layer), and the MAC check rejects.
#[test]
fn output_triple_old_accepts_new_rejects() {
    let l = layers();
    for kind in [Kind::Linear, Kind::Quad, Kind::Cubic] {
        let (_, honest) = run(&l, kind, 0x72, &FaultInjection::default()).unwrap();
        let old = FaultInjection { output_triple_delta: Some((6, 5)), legacy_scalar_output: true, ..Default::default() };
        let (_, got) = run(&l, kind, 0x72, &old).unwrap_or_else(|e| panic!("{kind:?}: old construction must accept, got {e:?}"));
        for i in 0..N {
            assert_eq!(got[i] != honest[i], i == 6, "{kind:?} old construction, gate {i}");
        }
        let mut ctx = SpdzLayerContext::new([0x72; 16]);
        let new = FaultInjection { output_triple_delta: Some((6, 5)), ..Default::default() };
        let sh = kind.shares(&l);
        let ys = match kind {
            Kind::Linear => eval_spline_layer_3pc(&l.lin, &sh, &mut ctx, &new).unwrap().0,
            Kind::Quad => eval_quad_spline_layer_3pc(&l.quad, &sh, &mut ctx, &new).unwrap().0,
            _ => eval_cubic64_spline_layer_3pc(&l.cubic, &sh, &mut ctx, &new).unwrap().0,
        };
        let got: Vec<u64> = ys.iter().map(|y| fp61_add(fp61_add(y[0], y[1]), y[2])).collect();
        for i in 0..N {
            assert_eq!(got[i] != honest[i], i == 6, "{kind:?} new construction, gate {i}: the lie reaches gate 6 only");
        }
        assert!(matches!(ctx.verify_layer_batch(b"mask-binding-test"), Err(SplineError::SpdzMacCheckFailed { .. })), "{kind:?}: MAC check must reject");
    }
}

/// The scalar output shares. Old construction (e86b0d7, [`FaultInjection::legacy_output_shares`]): the value shares of
/// `[y]` leave the MPC without MACs, so the key dealer adding `delta` to its own share passes every check and moves
/// that gate's output. New construction: `[y]` is re-shared to the evaluators through a MAC-checked opening of
/// `y - rho` and the dealer's output share is `0`; adding `delta` to its share of that opening moves the output too,
/// the layer returns `Ok`, and the MAC check rejects.
#[test]
fn output_share_old_accepts_new_rejects() {
    let l = layers();
    for kind in [Kind::Linear, Kind::Quad, Kind::Cubic] {
        let (_, honest) = run(&l, kind, 0x78, &FaultInjection::default()).unwrap();
        let old = FaultInjection { output_share_delta: Some((8, 5)), legacy_output_shares: true, ..Default::default() };
        let (_, got) = run(&l, kind, 0x78, &old).unwrap_or_else(|e| panic!("{kind:?}: old construction must accept, got {e:?}"));
        for i in 0..N {
            assert_eq!(got[i] != honest[i], i == 8, "{kind:?} old construction, gate {i}");
        }
        let mut ctx = SpdzLayerContext::new([0x78; 16]);
        let new = FaultInjection { output_share_delta: Some((8, 5)), ..Default::default() };
        let sh = kind.shares(&l);
        let ys = match kind {
            Kind::Linear => eval_spline_layer_3pc(&l.lin, &sh, &mut ctx, &new).unwrap().0,
            Kind::Quad => eval_quad_spline_layer_3pc(&l.quad, &sh, &mut ctx, &new).unwrap().0,
            _ => eval_cubic64_spline_layer_3pc(&l.cubic, &sh, &mut ctx, &new).unwrap().0,
        };
        for (g, y) in ys.iter().enumerate() {
            assert_eq!(y[g % 3], 0, "{kind:?} gate {g}: the key dealer's output share is 0");
        }
        let got: Vec<u64> = ys.iter().map(|y| fp61_add(fp61_add(y[0], y[1]), y[2])).collect();
        for i in 0..N {
            assert_eq!(got[i] != honest[i], i == 8, "{kind:?} new construction, gate {i}");
        }
        assert!(matches!(ctx.verify_layer_batch(b"mask-binding-test"), Err(SplineError::SpdzMacCheckFailed { .. })), "{kind:?}: MAC check must reject");
    }
}

/// The binding checks do not replace the one-hot check: a blended key is still reported as a one-hot failure.
#[test]
fn one_hot_check_still_first() {
    let l = layers();
    for kind in KINDS {
        let r = run(&l, kind, 0x73, &FaultInjection { blend_adjacent_leaf_delta: Some((9, 99)), ..Default::default() });
        assert!(matches!(r, Err(SplineError::OneHotCheckFailed { .. })), "{kind:?}: got {:?}", r.map(|_| ()));
    }
}
