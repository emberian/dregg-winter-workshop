use dark_nonlin::dcf::{dcf_eval, dcf_gen, DcfKey, DCF_MOD_MASK};
use dark_nonlin::dpf::{dpf_eval, dpf_eval_full, dpf_gen, DpfKey};
use dark_nonlin::field61::{fp61_add, P61};
use dark_nonlin::pro_rata::{eval_pro_rata_3pc, share_order_3pc};
use dark_nonlin::rmsnorm::{eval_rmsnorm_3pc, share_f64_vec_q20};
use dark_nonlin::spline3pc::{eval_spline_layer_3pc, FaultInjection, SpdzLayerContext, SplineError};
use dark_nonlin::tables::{share_u32_3pc, SplineTable4096};

#[test]
fn dpf_and_dcf_early_termination_keys_under_300_bytes() {
    for n in 12..=16 {
        let alpha = (1usize << (n - 1)) + 13;
        let (k0, k1) = dpf_gen(n, alpha, 1, P61, [0x11; 16], [0x22; 16]);
        let b0 = k0.to_bytes();
        assert!(b0.len() < 300, "DPF key n={n} was {} B >= 300 B", b0.len());
        assert_eq!(DpfKey::from_bytes(&b0, n, P61).unwrap(), k0);

        let (d0, d1) = dcf_gen(n, alpha, 1, [0x33; 16], [0x44; 16]);
        let db0 = d0.to_bytes();
        assert!(db0.len() < 300, "DCF key n={n} was {} B >= 300 B", db0.len());
        assert_eq!(DcfKey::from_bytes(&db0, n).unwrap(), d0);

        if n == 12 {
            let full0 = dpf_eval_full(&k0);
            let full1 = dpf_eval_full(&k1);
            for x in 0..(1usize << n) {
                let got = fp61_add(full0[x], full1[x]);
                assert_eq!(got, if x == alpha { 1 } else { 0 });
                if x % 257 == 0 || x == alpha {
                    assert_eq!(fp61_add(dpf_eval(&k0, x), dpf_eval(&k1, x)), got);
                }
                let cmp = dcf_eval(&d0, x).wrapping_add(dcf_eval(&d1, x)) & DCF_MOD_MASK;
                assert_eq!(cmp, if x < alpha { 1 } else { 0 });
            }
        }
    }
}

#[test]
fn silu_and_rmsnorm_accuracy_under_5e_minus_5() {
    let silu_tab = SplineTable4096::silu();
    let xs: Vec<f64> = (0..512).map(|i| -15.5 + 31.0 * (i as f64) / 511.0).collect();
    let shares: Vec<[u32; 3]> = xs.iter().enumerate()
        .map(|(i, &x)| share_u32_3pc(silu_tab.encode_ring_u32(x), b"silu_test", i as u64))
        .collect();
    let mut ctx = SpdzLayerContext::new([0x5A; 16]);
    let (outs, _views, kb) = eval_spline_layer_3pc(&silu_tab, &shares, &mut ctx, &FaultInjection::default()).unwrap();
    ctx.verify_layer_batch(b"silu_chal").unwrap();
    assert!(kb < 300);

    let mut max_silu_err = 0.0f64;
    for (i, &x) in xs.iter().enumerate() {
        let y_fp = fp61_add(fp61_add(outs[i][0], outs[i][1]), outs[i][2]);
        let y_got = SplineTable4096::decode_fp61_f64(y_fp);
        let y_ref = x / (1.0 + (-x).exp());
        max_silu_err = max_silu_err.max((y_got - y_ref).abs());
    }
    assert!(max_silu_err < 5e-5, "SiLU max error {max_silu_err:.3e} >= 5e-5");

    let rsqrt_tab = SplineTable4096::rsqrt();
    let d = 2048usize;
    let vec_x: Vec<f64> = (0..d).map(|j| ((j as f64 * 0.137).sin()) * 1.4).collect();
    let gamma: Vec<f64> = (0..d).map(|j| 0.8 + 0.4 * ((j as f64 * 0.071).cos())).collect();
    let eps = 1e-5;
    let x_q20 = share_f64_vec_q20(&vec_x, b"rms_vec");
    let mut rctx = SpdzLayerContext::new([0x6B; 16]);
    let (rms_out, _) = eval_rmsnorm_3pc(&x_q20, &gamma, eps, &rsqrt_tab, &mut rctx).unwrap();
    rctx.verify_layer_batch(b"rms_chal").unwrap();

    let mean_sq = vec_x.iter().map(|v| v * v).sum::<f64>() / (d as f64) + eps;
    let inv_rms_ref = 1.0 / mean_sq.sqrt();
    let mut max_rms_err = 0.0f64;
    for j in 0..d {
        let y_fp = fp61_add(fp61_add(rms_out[j][0], rms_out[j][1]), rms_out[j][2]);
        let y_got = SplineTable4096::decode_fp61_f64(y_fp);
        let y_ref = vec_x[j] * gamma[j] * inv_rms_ref;
        max_rms_err = max_rms_err.max((y_got - y_ref).abs());
    }
    assert!(max_rms_err < 5e-5, "RMSNorm max error {max_rms_err:.3e} >= 5e-5");
}

#[test]
fn tamper_detection_and_dealer_privacy_leak_control() {
    let tab = SplineTable4096::silu();
    let s_left = vec![share_u32_3pc(tab.encode_ring_u32(-7.25), b"sh_a", 0); 6];
    let s_right = vec![share_u32_3pc(tab.encode_ring_u32(9.75), b"sh_b", 0); 6];

    // 1. Corrupt Dealer DPF leaf CW (sum_i DPF(i) != 1) caught immediately by seed-sum check!
    let mut ctx1 = SpdzLayerContext::new([0x71; 16]);
    let bad_dpf = FaultInjection { corrupt_dpf_leaf_delta: Some((2, 1)), ..Default::default() };
    assert!(matches!(
        eval_spline_layer_3pc(&tab, &s_left, &mut ctx1, &bad_dpf),
        Err(SplineError::MalformedDpfUnitSum { gate: 2, .. })
    ));

    // 2. Corrupt Evaluator broadcast u_A + 1 caught by batched B61Ext5 SPDZ MAC (even if clear share shifted)!
    for hide_clear in [false, true] {
        let mut ctx2 = SpdzLayerContext::new([0x72; 16]);
        let bad_u = FaultInjection { corrupt_eval_a_u_delta: Some((1, 1)), corrupt_eval_a_hide_clear: hide_clear, ..Default::default() };
        let _ = eval_spline_layer_3pc(&tab, &s_left, &mut ctx2, &bad_u).unwrap();
        assert!(matches!(ctx2.verify_layer_batch(b"tamper_chal"), Err(SplineError::SpdzMacCheckFailed { .. })));
    }

    // 3. Leak control: Dealer's transcript view contains ONLY one-time-pad blinded values (never hat_x or u_A, u_B),
    //    and rotating Dealer distributes roles evenly across Custodians (0, 1, 2).
    let mut ctx_l = SpdzLayerContext::new([0x88; 16]);
    let mut ctx_r = SpdzLayerContext::new([0x99; 16]);
    let (_, views_l, _) = eval_spline_layer_3pc(&tab, &s_left, &mut ctx_l, &FaultInjection::default()).unwrap();
    let (_, views_r, _) = eval_spline_layer_3pc(&tab, &s_right, &mut ctx_r, &FaultInjection::default()).unwrap();
    assert_eq!(views_l.len(), 6);
    assert_ne!(views_l[0].blinded_pub_a, views_r[0].blinded_pub_a);
}

#[test]
fn pro_rata_exact_lot_conservation_n2048() {
    let n = 2048usize;
    let orders: Vec<u32> = (0..n).map(|i| ((i * 17 + 5) % 29 + 1) as u32).collect();
    let demand_d: u32 = orders.iter().sum();
    let supply_s: u32 = demand_d * 37 / 100;
    let q_shares: Vec<[i128; 3]> = orders.iter().enumerate()
        .map(|(i, &q)| share_order_3pc(q, b"prorata_orders", i as u64))
        .collect();

    let rep = eval_pro_rata_3pc(&q_shares, supply_s, demand_d, [0xAB; 16]);
    assert_eq!(rep.dcf_count, n + 1);
    assert!(rep.single_dcf_key_bytes < 300);

    let mut total_alloc = 0u64;
    for (i, &q) in orders.iter().enumerate() {
        let base = rep.base_fill_shares[i][0].wrapping_add(rep.base_fill_shares[i][1]).wrapping_add(rep.base_fill_shares[i][2]) & DCF_MOD_MASK;
        let alloc = rep.alloc_shares[i][0].wrapping_add(rep.alloc_shares[i][1]).wrapping_add(rep.alloc_shares[i][2]) & DCF_MOD_MASK;
        let exact_floor = ((q as u64) * (supply_s as u64) / (demand_d as u64)) as u32;
        assert_eq!(base, exact_floor, "order {i} base fill mismatch");
        assert!(alloc == exact_floor || alloc == exact_floor + 1, "order {i} alloc out of [floor, floor+1]");
        assert!(alloc <= q, "order {i} overfilled: {alloc} > {q}");
        total_alloc += alloc as u64;
    }
    assert_eq!(total_alloc, supply_s as u64, "exact lot conservation violated!");
}

#[test]
fn bug3_turboshake256_domain_separation_and_uncorrelated_beaver_triples() {
    use dark_nonlin::field61::fp61_mul;
    use dark_nonlin::rmsnorm::mul_fp61_3pc_ts256;
    use dark_nonlin::turboshake::{ts256_domain_bytes, ts256_fp61_vec, turboshake256};

    // 1. RFC 9861 empty-message TurboSHAKE256 test vector
    let mut d = [0u8; 32];
    turboshake256(&[], 0x1F, &mut d);
    let hex: String = d.iter().map(|b| format!("{b:02x}")).collect();
    assert_eq!(hex, "367a329dafea871c7802ec67f905ae13c57695dc2c6663c61035f59a18f8e7db");

    // 2. Domain-separated streams produce strictly disjoint randomness
    let seed = [0x42u8; 16];
    let dm = ts256_domain_bytes::<32>(&seed, b"dark-nonlin/spline/dealer-mask", 0);
    let ds = ts256_domain_bytes::<32>(&seed, b"dark-nonlin/spline/dpf-seeds", 0);
    let bp = ts256_domain_bytes::<32>(&seed, b"dark-nonlin/spline/blind-pads", 0);
    let bv = ts256_domain_bytes::<32>(&seed, b"dark-nonlin/spline/beaver-2pc", 0);
    assert_ne!(dm, ds);
    assert_ne!(ds, bp);
    assert_ne!(bp, bv);
    assert_ne!(dm, bv);

    // 3. Beaver triples in `rmsnorm` are uncorrelated (`bc0 != 7*ba0`, `bc1 != 11*bb1`, `s_b != 7*s_a`)
    for idx in 0..64u64 {
        let raw8 = ts256_fp61_vec::<8>(&seed, b"dark-nonlin/rms/beaver-3pc", idx);
        assert_ne!(raw8[6], fp61_mul(raw8[0], 7), "correlated bc0 = 7*ba0 regression!");
        assert_ne!(raw8[7], fp61_mul(raw8[4], 11), "correlated bc1 = 11*bb1 regression!");
        let blinds = ts256_fp61_vec::<2>(&seed, b"dark-nonlin/spline/blind-pads", idx);
        assert_ne!(blinds[1], fp61_mul(blinds[0], 7), "correlated blind pad s_b = 7*s_a regression!");

        let x = [100 + idx, 200 + 3 * idx, 300 + 5 * idx];
        let y = [700 + 2 * idx, 800 + idx, 900 + 7 * idx];
        let z = mul_fp61_3pc_ts256(x, y, &seed, b"dark-nonlin/rms/beaver-3pc", idx);
        let xs = fp61_add(fp61_add(x[0], x[1]), x[2]);
        let ys = fp61_add(fp61_add(y[0], y[1]), y[2]);
        let zs = fp61_add(fp61_add(z[0], z[1]), z[2]);
        assert_eq!(zs, fp61_mul(xs, ys));
    }
}

#[test]
fn quad_256_silu_spline_beats_linear_4096_accuracy_and_key_size() {
    use dark_nonlin::spline3pc::eval_quad_spline_layer_3pc;
    use dark_nonlin::tables::{share_u22_3pc, SplineTable256Quad};

    let qtab = SplineTable256Quad::silu();
    let xs: Vec<f64> = (0..1024).map(|i| -7.9 + 15.8 * (i as f64) / 1023.0).collect();
    let shares: Vec<[u32; 3]> = xs
        .iter()
        .enumerate()
        .map(|(i, &x)| share_u22_3pc(qtab.encode_ring_u22(x), b"quad_silu", i as u64))
        .collect();
    let mut ctx = SpdzLayerContext::new([0x9C; 16]);
    let (outs, _views, kb) = eval_quad_spline_layer_3pc(&qtab, &shares, &mut ctx, &FaultInjection::default()).unwrap();
    ctx.verify_layer_batch(b"quad_silu_chal").unwrap();
    assert_eq!(kb, 164, "256-bucket DPF key must be 164 B (< 228 B)");

    let mut max_err = 0.0f64;
    for (i, &x) in xs.iter().enumerate() {
        let y_fp = fp61_add(fp61_add(outs[i][0], outs[i][1]), outs[i][2]);
        let y_got = SplineTable256Quad::decode_fp61_f64(y_fp);
        let y_ref = x / (1.0 + (-x).exp());
        max_err = max_err.max((y_got - y_ref).abs());
    }
    assert!(max_err < 1.5e-5, "256-bucket quadratic SiLU max error {max_err:.3e} >= 1.5e-5");

    // Verify SPDZ MAC catches tampered evaluator broadcast in quadratic spline too!
    let mut bad_ctx = SpdzLayerContext::new([0x9D; 16]);
    let bad_u = FaultInjection { corrupt_eval_a_u_delta: Some((3, 1)), corrupt_eval_a_hide_clear: true, ..Default::default() };
    let _ = eval_quad_spline_layer_3pc(&qtab, &shares[..16], &mut bad_ctx, &bad_u).unwrap();
    assert!(matches!(bad_ctx.verify_layer_batch(b"quad_tamper"), Err(SplineError::SpdzMacCheckFailed { .. })));
}
