//! The mask-binding check of the in-process spline layers: every gate's reconstructed `DPF` output must sit at
//! `alpha = -r_top (mod K)` for the `r_top` of the mask the SPDZ wire zero-check binds, and vector payloads must
//! carry `r_low^m` for that mask's `r_low`.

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

/// The five layer types (linear 4096, quadratic 256, cubic 64, vector quad 256, vector cubic 64) on one input.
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
}

/// Run one layer; on success also run the SPDZ MAC check of its wires and return the reconstructed outputs.
fn run(l: &Layers, kind: Kind, seed: u8, f: &FaultInjection) -> Result<(Vec<[u64; 3]>, Vec<u64>), SplineError> {
    let mut ctx = SpdzLayerContext::new([seed; 16]);
    let ys = match kind {
        Kind::Linear => eval_spline_layer_3pc(&l.lin, &l.sh_lin, &mut ctx, f)?.0,
        Kind::Quad => eval_quad_spline_layer_3pc(&l.quad, &l.sh_quad, &mut ctx, f)?.0,
        Kind::Cubic => eval_cubic64_spline_layer_3pc(&l.cubic, &l.sh_cubic, &mut ctx, f)?.0,
        Kind::VecQuad => eval_vec_spline_layer_3pc(&l.vq, &l.sh_vq, &mut ctx, f)?.0 .0,
        Kind::VecCubic => eval_vec_spline_layer_3pc(&l.vc, &l.sh_vc, &mut ctx, f)?.0 .0,
    };
    ctx.verify_layer_batch(b"mask-binding-test").expect("the wire MACs never see the key dealer's choice of alpha");
    let sums = ys.iter().map(|y| fp61_add(fp61_add(y[0], y[1]), y[2])).collect();
    Ok((ys, sums))
}

/// Honest layers pass with the binding check on, and their output shares are bit-identical to those of the tree
/// before the check existed (digests recorded there with the same inputs and context seeds).
#[test]
fn honest_outputs_unchanged_by_mask_binding() {
    let l = layers();
    let golden = [0x430831ae04bae6a2u64, 0x66e0abb2923d4eee, 0x75fa7a36319c7199, 0x67b5db305afc59bb, 0xdaf36ce1b50a335d];
    for (i, kind) in KINDS.into_iter().enumerate() {
        let (ys, _) = run(&l, kind, 0x61 + i as u8, &FaultInjection::default()).unwrap();
        assert_eq!(digest(&ys), golden[i], "{kind:?}");
    }
}

/// A key dealer shifts `alpha` by `j` at one gate. The pair still reconstructs a unit vector, so with the binding
/// check off (one-hot check only) the layer is accepted, the SPDZ wire check passes, and that gate's output is
/// wrong while every other gate's is unchanged. With the binding check on, the same layer is rejected.
#[test]
fn shifted_alpha_passes_one_hot_only_and_fails_binding() {
    let l = layers();
    for kind in KINDS {
        let k = kind.buckets();
        let (_, honest) = run(&l, kind, 0x71, &FaultInjection::default()).unwrap();
        for (g, j) in [(0usize, 1usize), (13, 5), (N - 1, k - 1)] {
            let weak = FaultInjection { shift_alpha: Some((g, j)), skip_mask_binding: true, ..Default::default() };
            let (_, got) = run(&l, kind, 0x71, &weak).unwrap_or_else(|e| panic!("{kind:?} g {g} j {j}: one-hot check alone must accept, got {e:?}"));
            for i in 0..N {
                if i == g {
                    assert_ne!(got[i], honest[i], "{kind:?} g {g} j {j}: shifted lookup must read a different row");
                } else {
                    assert_eq!(got[i], honest[i], "{kind:?} g {g} j {j}: gate {i} must be untouched");
                }
            }
            let strict = FaultInjection { shift_alpha: Some((g, j)), ..Default::default() };
            let r = run(&l, kind, 0x71, &strict);
            assert!(matches!(r, Err(SplineError::MaskBindingFailed { gates: N, .. })), "{kind:?} g {g} j {j}: got {:?}", r.map(|_| ()));
        }
        // `j = K` is the identity shift: accepted with the check on, outputs honest.
        let (_, same) = run(&l, kind, 0x71, &FaultInjection { shift_alpha: Some((7, k)), ..Default::default() }).unwrap();
        assert_eq!(same, honest, "{kind:?}");
    }
}

/// A vector-gate key dealer puts the payload `(1, r', r'^2, ...)` for `r' = r_low + delta` at the right `alpha`:
/// every component is supported at `alpha` and component 0 is `e_alpha`, so the one-hot check accepts, and the gate
/// evaluates its polynomial at the wrong offset. The binding check rejects it.
#[test]
fn vector_payload_wrong_r_low_passes_one_hot_only_and_fails_binding() {
    let l = layers();
    for kind in [Kind::VecQuad, Kind::VecCubic] {
        let (_, honest) = run(&l, kind, 0x72, &FaultInjection::default()).unwrap();
        for (g, delta) in [(2usize, 1u64), (21, 700)] {
            let weak = FaultInjection { payload_r_low_delta: Some((g, delta)), skip_mask_binding: true, ..Default::default() };
            let (_, got) = run(&l, kind, 0x72, &weak).unwrap_or_else(|e| panic!("{kind:?} g {g}: one-hot check alone must accept, got {e:?}"));
            for i in 0..N {
                assert_eq!(got[i] != honest[i], i == g, "{kind:?} g {g} delta {delta}: gate {i}");
            }
            let strict = FaultInjection { payload_r_low_delta: Some((g, delta)), ..Default::default() };
            let r = run(&l, kind, 0x72, &strict);
            assert!(matches!(r, Err(SplineError::MaskBindingFailed { gates: N, .. })), "{kind:?} g {g}: got {:?}", r.map(|_| ()));
        }
    }
}

/// The binding check does not replace the one-hot check: a blended key (unit sum, two non-zero entries) is still
/// reported as a one-hot failure with the binding check on or off.
#[test]
fn one_hot_check_still_first() {
    let l = layers();
    for kind in KINDS {
        for skip in [false, true] {
            let f = FaultInjection { blend_adjacent_leaf_delta: Some((9, 99)), skip_mask_binding: skip, ..Default::default() };
            let r = run(&l, kind, 0x73, &f);
            assert!(matches!(r, Err(SplineError::OneHotCheckFailed { .. })), "{kind:?} skip {skip}: got {:?}", r.map(|_| ()));
        }
    }
}
