//! The one-hot-checked vector-payload `quad256` SiLU spline is a drop-in for the scalar `SplineTable256Quad`
//! SiLU of the qwen35 e2e path: the same 22-bit ring shares decode to the same function at the same `Q46` scale.

use dark_nonlin::field61::fp61_add;
use dark_nonlin::spline3pc::{eval_quad_spline_layer_3pc, FaultInjection, SpdzLayerContext};
use dark_nonlin::tables::{share_u22_3pc, SplineTable256Quad};
use dark_nonlin::vec_spline3pc::{eval_vec_spline_layer_3pc, VecSplineTable};

fn silu(x: f64) -> f64 {
    x / (1.0 + (-x).exp())
}

#[test]
fn vec_quad256_silu_matches_scalar_quad_layout() {
    let q = SplineTable256Quad::silu();
    let v = VecSplineTable::quad256(-8.0, 16.0, silu);
    // Inside `[x_min + h, x_min + (K - 1) h]`, where `encode_ring_u22` does not clamp (the e2e conversion
    // `x 2^18 + 2^21` never clamps).
    let xs: Vec<f64> = (0..600).map(|i| -7.9 + 15.8 * i as f64 / 599.0).collect();
    // Shares built from the scalar table's encoding, fed to both layers.
    let sh: Vec<[u32; 3]> = xs.iter().enumerate().map(|(i, &x)| share_u22_3pc(q.encode_ring_u22(x), b"layout", i as u64)).collect();
    for (i, &x) in xs.iter().enumerate() {
        assert_eq!(q.encode_ring_u22(x), v.encode_ring(x), "ring encodings differ at x = {x} (gate {i})");
    }
    let mut c1 = SpdzLayerContext::new([5; 16]);
    let (ys, _, _) = eval_quad_spline_layer_3pc(&q, &sh, &mut c1, &FaultInjection::default()).unwrap();
    let mut c2 = SpdzLayerContext::new([6; 16]);
    let ((yv, _, _), _) = eval_vec_spline_layer_3pc(&v, &sh, &mut c2, &FaultInjection::default()).unwrap();
    let sum = |y: &[u64; 3]| fp61_add(fp61_add(y[0], y[1]), y[2]);
    let mut worst = 0f64;
    for i in 0..xs.len() {
        let (a, b) = (SplineTable256Quad::decode_fp61_f64(sum(&ys[i])), v.decode(sum(&yv[i])));
        assert!((a - silu(xs[i])).abs() < 1e-4 && (b - silu(xs[i])).abs() < 1e-4, "x = {}: scalar {a}, vector {b}", xs[i]);
        worst = worst.max((a - b).abs());
    }
    assert!(worst < 2e-5, "scalar and vector SiLU differ by {worst}");
}
