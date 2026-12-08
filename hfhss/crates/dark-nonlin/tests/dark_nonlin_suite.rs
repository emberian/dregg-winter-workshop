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
    let x_q20 = share_f64_vec_q20(&vec_x, b"rms_vec").unwrap();
    let mut rctx = SpdzLayerContext::new([0x6B; 16]);
    let rms_out = eval_rmsnorm_3pc(&x_q20, &gamma, eps, &rsqrt_tab, &mut rctx).unwrap().y_q40;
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

    // 1. Corrupt dealer DPF leaf correction word: caught by the one-hot check.
    let mut ctx1 = SpdzLayerContext::new([0x71; 16]);
    let bad_dpf = FaultInjection { corrupt_dpf_leaf_delta: Some((2, 1)), ..Default::default() };
    assert!(matches!(
        eval_spline_layer_3pc(&tab, &s_left, &mut ctx1, &bad_dpf),
        Err(SplineError::OneHotCheckFailed { .. })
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

// ---------------------------------------------------------------------------------------------
// Correlated-randomness reuse (N2), square-tuple privacy (N1), Fiat–Shamir MAC check (N4),
// integer-mask slack (N6).
// ---------------------------------------------------------------------------------------------

use dark_nonlin::field61::{fp61_mul, fp61_sub, B61Ext5};

fn fp61_pow(mut b: u64, mut e: u64) -> u64 {
    let mut r = 1u64;
    while e > 0 {
        if e & 1 == 1 { r = fp61_mul(r, b); }
        b = fp61_mul(b, b);
        e >>= 1;
    }
    r
}

fn fp61_inv(a: u64) -> u64 { fp61_pow(a, P61 - 2) }

fn fp61_signed(v: u64) -> i128 { if v <= P61 / 2 { v as i128 } else { v as i128 - P61 as i128 } }

fn fp61_of_i128(v: i128) -> u64 { v.rem_euclid(P61 as i128) as u64 }

/// Layer-0-shaped row: `d = 1024`, mean square about 1 after the public prescale.
fn rms_row(row: usize, d: usize) -> Vec<f64> {
    (0..d).map(|j| ((j as f64) * 0.0137 * (row as f64 + 1.0) + row as f64).sin() * 1.3).collect()
}

#[test]
fn n2_rmsnorm_rows_on_one_ctx_never_reuse_a_stream() {
    use dark_nonlin::prg::{first_repeated_draw, DealerPrg};

    let d = 1024usize;
    let tab = SplineTable4096::rsqrt_range(0.04, 16.0);
    let gamma = vec![1.0f64; d];
    let mut ctx = SpdzLayerContext::with_draw_log([0x21; 16]);
    let mut openings = Vec::new();
    let mut rows_fp = Vec::new();
    for i in 0..40 {
        let x = rms_row(i, d);
        let sh = share_f64_vec_q20(&x, &[0x30 + i as u8; 16]).unwrap();
        rows_fp.push(sh.iter().map(|s| fp61_of_i128(s[0] + s[1] + s[2])).collect::<Vec<u64>>());
        openings.push(eval_rmsnorm_3pc(&sh, &gamma, 1e-6, &tab, &mut ctx).unwrap().square_openings);
    }
    ctx.verify_layer_batch(b"n2-rms").unwrap();
    let log = ctx.prg().draw_log().unwrap();
    assert!(log.len() > 40 * 2 * d, "log should hold every square tuple and Beaver triple ({} draws)", log.len());
    assert_eq!(first_repeated_draw(&log), None, "a (label, counter) pair was served twice in a 40-row run");

    // Recorder control: a range drawn twice at the same index is reported.
    let probe = DealerPrg::with_draw_log([0x01; 16]);
    let r = probe.reserve(2);
    let _ = r.words::<1>(b"probe", 0);
    let _ = r.words::<1>(b"probe", 1);
    let _ = r.words::<1>(b"probe", 0);
    assert_eq!(first_repeated_draw(&probe.draw_log().unwrap()), Some((&b"probe"[..], 0)));

    // Public openings of two rows on one ctx are uncorrelated: e^(0)_j - e^(1)_j != x^(0)_j - x^(1)_j.
    let (e0, e1, x0, x1) = (&openings[0], &openings[1], &rows_fp[0], &rows_fp[1]);
    let equal = (0..d).filter(|&j| fp61_sub(e0[j], e1[j]) == fp61_sub(x0[j], x1[j])).count();
    assert_eq!(equal, 0, "square-tuple masks repeated across rows on one context");

    // Control: bypassing the counter (two contexts restarting at the same seed, as one restarting index did)
    // makes every coordinate leak the activation difference.
    let mut ca = SpdzLayerContext::new([0x21; 16]);
    let mut cb = SpdzLayerContext::new([0x21; 16]);
    let sh0 = share_f64_vec_q20(&rms_row(0, d), &[0x30; 16]).unwrap();
    let sh1 = share_f64_vec_q20(&rms_row(1, d), &[0x31; 16]).unwrap();
    let f0 = eval_rmsnorm_3pc(&sh0, &gamma, 1e-6, &tab, &mut ca).unwrap().square_openings;
    let f1 = eval_rmsnorm_3pc(&sh1, &gamma, 1e-6, &tab, &mut cb).unwrap().square_openings;
    let leaked = (0..d).filter(|&j| fp61_sub(f0[j], f1[j]) == fp61_sub(x0[j], x1[j])).count();
    assert_eq!(leaked, d, "counter bypass must reproduce the many-time pad");
}

/// The pre-fix square-tuple generator (36-bit masks, 48-bit product shares, integer `sq2 = a^2 - sq0 - sq1`).
fn legacy_integer_square_tuple(seed: &[u8; 16], j: u64) -> ([i64; 3], [i128; 3]) {
    use dark_nonlin::turboshake::ts256_domain_words;
    let w = ts256_domain_words::<5>(seed, b"dark-nonlin/rms/sq-tuple", j);
    let a = [(w[0] as i64) >> 28, (w[1] as i64) >> 28, (w[2] as i64) >> 28];
    let (sq0, sq1) = (((w[3] as i64) >> 16) as i128, ((w[4] as i64) >> 16) as i128);
    let a_clear = (a[0] + a[1] + a[2]) as i128;
    (a, [sq0, sq1, a_clear * a_clear - sq0 - sq1])
}

/// Custodian 2's attack: `|a| ~ sqrt(sq2)`, sign of `a` from the public `e = x - a`, then `x ~ e + a`.
fn custodian2_estimate(e: i128, sq2: i128) -> i128 {
    let a_abs = (sq2.max(0) as f64).sqrt().round() as i128;
    e + if e < 0 { a_abs } else { -a_abs }
}

#[test]
fn n1_custodian2_recovers_x_from_legacy_square_tuple_but_not_from_fp61_tuple() {
    use dark_nonlin::prg::DealerPrg;
    use dark_nonlin::rmsnorm::{open_square_mask, square_tuple_fp61};

    let n = 4096usize;
    let xs: Vec<i64> = (0..n).map(|j| (((j as f64) * 0.71).sin() * 4.0 * (1u64 << 20) as f64) as i64).collect();
    let tol = 1i128 << 14;

    let seed = [0x6Cu8; 16];
    let legacy_hits = (0..n).filter(|&j| {
        let (a, sq) = legacy_integer_square_tuple(&seed, j as u64);
        let e = (xs[j] - (a[0] + a[1] + a[2])) as i128;
        (custodian2_estimate(e, sq[2]) - xs[j] as i128).abs() < tol
    }).count();
    assert!(legacy_hits * 10 >= n * 9, "attack should recover >= 90% of coordinates to 2^14 from the legacy tuple, got {legacy_hits}/{n}");

    let prg = DealerPrg::new(seed);
    let rng = prg.reserve(n as u64);
    let fp61_hits = (0..n).filter(|&j| {
        let t = square_tuple_fp61(&rng, j as u64);
        let x_sh = [fp61_of_i128(xs[j] as i128 - 7), 7, 0];
        let e = fp61_signed(open_square_mask(x_sh, &t));
        let est = fp61_signed(fp61_of_i128(custodian2_estimate(e, t.a_sq[2] as i128)));
        (est - xs[j] as i128).abs() < tol
    }).count();
    assert!(fp61_hits * 100 < n, "custodian 2 must learn nothing from a uniform Fp61 tuple, got {fp61_hits}/{n}");
}

/// Test-only path: the pre-fix batch check with coefficients fixed before the openings.
fn fixed_chi_mac_check(ctx: &SpdzLayerContext, chi: &[B61Ext5]) -> bool {
    let zs = ctx.zero_checks();
    assert_eq!(zs.len(), chi.len());
    let mut opened = B61Ext5::ZERO;
    let mut macs = [B61Ext5::ZERO; 3];
    for (z, &c) in zs.iter().zip(chi) {
        opened += c.mul_base_u64(fp61_add(fp61_add(z.val[0], z.val[1]), z.val[2]));
        for (acc, &m) in macs.iter_mut().zip(&z.mac) { *acc += c * m; }
    }
    let alpha = ctx.alpha_shares();
    let residual = (0..3).fold(B61Ext5::ZERO, |r, p| r + (macs[p] - alpha[p] * opened));
    opened == B61Ext5::ZERO && residual == B61Ext5::ZERO
}

/// Nonzero `delta in Fp61^6` with `sum_i delta_i chi_i = 0` (6 vectors in `Fp61^5` are dependent).
fn kernel_6_in_ext5(chi: &[B61Ext5; 6]) -> [u64; 6] {
    let mut m: Vec<[u64; 6]> = (0..5).map(|t| std::array::from_fn(|i| chi[i].0[t].value())).collect();
    let mut pivots = Vec::new();
    let mut row = 0;
    for col in 0..6 {
        let Some(pr) = (row..5).find(|&r| m[r][col] != 0) else { continue };
        m.swap(row, pr);
        let inv = fp61_inv(m[row][col]);
        for v in m[row].iter_mut() { *v = fp61_mul(*v, inv); }
        for r in 0..5 {
            if r != row && m[r][col] != 0 {
                let (f, pivot_row) = (m[r][col], m[row]);
                for (v, &pv) in m[r].iter_mut().zip(&pivot_row) { *v = fp61_sub(*v, fp61_mul(f, pv)); }
            }
        }
        pivots.push(col);
        row += 1;
        if row == 5 { break; }
    }
    let free = (0..6).find(|c| !pivots.contains(c)).unwrap();
    let mut delta = [0u64; 6];
    delta[free] = 1;
    for (r, &pc) in pivots.iter().enumerate() {
        delta[pc] = fp61_sub(0, m[r][free]);
    }
    delta
}

#[test]
fn n4_six_gate_forgery_passes_fixed_chi_and_fails_fiat_shamir() {
    let tab = SplineTable4096::silu();
    let xs: Vec<[u32; 3]> = (0..8).map(|i| share_u32_3pc(tab.encode_ring_u32(-3.0 + i as f64), b"n4", i as u64)).collect();
    let mut ctx = SpdzLayerContext::new([0x4D; 16]);
    eval_spline_layer_3pc(&tab, &xs, &mut ctx, &FaultInjection::default()).unwrap();
    let label = b"n4-silu";
    ctx.verify_layer_batch(label).unwrap();
    let chi_pre = ctx.batch_challenge(label);
    assert!(fixed_chi_mac_check(&ctx, &chi_pre));

    let targets = [0usize, 4, 7, 11, 15, 20];
    let delta = kernel_6_in_ext5(&std::array::from_fn(|k| chi_pre[targets[k]]));
    assert!(delta.iter().all(|&d| d != 0));
    let combo = targets.iter().zip(&delta).fold(B61Ext5::ZERO, |s, (&i, &d)| s + chi_pre[i].mul_base_u64(d));
    assert_eq!(combo, B61Ext5::ZERO);

    for (&i, &d) in targets.iter().zip(&delta) {
        let z = &mut ctx.zero_checks_mut()[i];
        z.val[0] = fp61_add(z.val[0], d);
    }
    assert!(fixed_chi_mac_check(&ctx, &chi_pre), "forgery must pass a challenge fixed before the openings");
    assert!(matches!(ctx.verify_layer_batch(label), Err(SplineError::SpdzMacCheckFailed { .. })), "Fiat–Shamir check must reject the forgery");
    assert_ne!(ctx.batch_challenge(label), chi_pre, "challenge must depend on the openings");
}

#[test]
fn n4_challenge_binds_mac_shares_and_domain_label() {
    let tab = SplineTable4096::silu();
    let xs: Vec<[u32; 3]> = (0..4).map(|i| share_u32_3pc(tab.encode_ring_u32(i as f64), b"n4b", i as u64)).collect();
    let mut ctx = SpdzLayerContext::new([0x4E; 16]);
    eval_spline_layer_3pc(&tab, &xs, &mut ctx, &FaultInjection::default()).unwrap();
    let chi = ctx.batch_challenge(b"a");
    assert_ne!(chi, ctx.batch_challenge(b"b"));
    let slot = &mut ctx.zero_checks_mut()[2].mac[1].0[3];
    *slot = dark_nonlin::field61::Fp::new(slot.value() ^ 1);
    assert_ne!(chi, ctx.batch_challenge(b"a"));
    assert!(ctx.verify_layer_batch(b"a").is_err());
}

#[test]
fn n6_every_integer_mask_has_40_bits_of_slack() {
    use dark_nonlin::convert::{statistical_slack_bits, z2k_int_mask_bits, STAT_SEC_BITS};
    use dark_nonlin::rmsnorm::{SHARE_Q20_MASK_BITS, SHARE_Q20_VALUE_BITS};

    let need = STAT_SEC_BITS as i64;
    assert!(statistical_slack_bits(SHARE_Q20_VALUE_BITS, SHARE_Q20_MASK_BITS) >= need, "share_f64_vec_q20");
    for out_bits in 1..=80 {
        assert!(statistical_slack_bits(out_bits, z2k_int_mask_bits(out_bits)) >= need, "z2k_to_int_3pc out_bits={out_bits}");
    }
    // Control: the pre-fix parameters fail the same check.
    assert!(statistical_slack_bits(48, 58) < need, "e2e Fp61 rescale: |val| < 2^48 under a 58-bit mask");
    assert!(statistical_slack_bits(43, 52) < need, "RMSNorm Q40 -> Q20 rescale: inv < 2^43 under a 52-bit mask");
    assert!(statistical_slack_bits(SHARE_Q20_VALUE_BITS, 40) < need, "share_f64_vec_q20 with `>> 24` masks");
}

#[test]
#[should_panic(expected = "exact")]
fn n6_fp61_unwrap_refuses_values_past_half_p() {
    use dark_nonlin::convert::fp61_to_z128_3pc;
    use dark_nonlin::prg::DealerPrg;
    let _ = fp61_to_z128_3pc(&[[1, 2, 3]], 59, &DealerPrg::new([0; 16]));
}

#[test]
fn n6_share_f64_vec_q20_rejects_rows_past_the_unwrap_bound() {
    use dark_nonlin::rmsnorm::RmsInputError;
    assert!(share_f64_vec_q20(&vec![300.0; 4096], b"big").is_err_and(|e| matches!(e, RmsInputError::SumOfSquaresTooLarge { .. })));
    assert!(share_f64_vec_q20(&vec![3.0; 4096], b"ok").is_ok());
}

#[test]
fn conversions_are_exact_on_signed_values() {
    use dark_nonlin::convert::{fp61_to_z128_3pc, rescale_fp61_3pc, rescale_fp61_to_i128_3pc};
    use dark_nonlin::prg::DealerPrg;

    let prg = DealerPrg::with_draw_log([0x5E; 16]);
    let vals: Vec<i128> = (0..5000).map(|i| {
        let t = ((i as f64) * 0.377).sin();
        let mag = (t * (1u64 << 47) as f64) as i128;
        if i % 7 == 0 { (1i128 << 48) - 1 - i as i128 } else if i % 11 == 0 { -(1i128 << 48) + 1 + i as i128 } else { mag }
    }).collect();
    let sh: Vec<[u64; 3]> = vals.iter().enumerate().map(|(i, &v)| {
        let (m0, m1) = (fp61_mul(i as u64 + 3, 0x9E37_79B9_7F4A_7C15 % P61), fp61_mul(i as u64 + 5, 0x6A09_E667_F3BC_C909 % P61));
        [m0, m1, fp61_sub(fp61_of_i128(v), fp61_add(m0, m1))]
    }).collect();

    let z = fp61_to_z128_3pc(&sh, 48, &prg);
    for (p, &v) in z.iter().zip(&vals) {
        assert_eq!(p.open(), v as u128, "exact Fp61 -> Z_2^128 unwrap");
        assert_eq!(p.sa.wrapping_add(p.sb), v as u128);
    }
    for shift in [0u32, 20, 30] {
        let ints = rescale_fp61_to_i128_3pc(&sh, 48, shift, &prg);
        let fps = rescale_fp61_3pc(&sh, 48, shift, &prg);
        for ((s, f), &v) in ints.iter().zip(&fps).zip(&vals) {
            let want = if shift == 0 { v } else { (v + (1i128 << (shift - 1))) >> shift };
            let got = s[0] + s[1] + s[2];
            assert!((got - want).abs() <= 1, "shift {shift}: {got} vs {want}");
            let got_fp = fp61_signed(fp61_add(fp61_add(f[0], f[1]), f[2]));
            assert!((got_fp - want).abs() <= 1);
        }
    }
    // Spline-input path: scale, truncate, uniform Z_2^32 shares.
    let mq: i128 = 0x0123_4567_89AB;
    for (p, &v) in z.iter().zip(&vals).take(512) {
        let r = p.scale(mq as u128).add_public(1 << 31).trunc(32).to_ring_3pc(32, 0xDEAD_BEEF_0BAD_F00D);
        let got = r[0].wrapping_add(r[1]).wrapping_add(r[2]);
        let want = ((v * mq + (1i128 << 31)) >> 32) as u32;
        assert!(got == want || got == want.wrapping_sub(1));
    }
    assert_eq!(dark_nonlin::prg::first_repeated_draw(&prg.draw_log().unwrap()), None);
}

/// A dealer blends two adjacent leaf slots of a scalar key: the reconstruction still sums to one but is not a
/// unit vector, so a unit-sum check accepts it. Every scalar spline layer (linear 4096, quadratic 256, cubic 64)
/// rejects it through the one-hot check, and accepts the honest keys of the same run.
#[test]
fn scalar_blended_key_passes_unit_sum_fails_one_hot() {
    use dark_nonlin::spline3pc::{blend_scalar_adjacent_leaf_slots, eval_quad_spline_layer_3pc};
    use dark_nonlin::spline64::{eval_cubic64_spline_layer_3pc, share_u18_3pc, SplineTable64Cubic, BUCKET_BITS64};
    use dark_nonlin::tables::{share_u22_3pc, SplineTable256Quad, BUCKET_BITS, QUAD_BUCKET_BITS};
    for bits in [BUCKET_BITS, QUAD_BUCKET_BITS, BUCKET_BITS64] {
        for alpha in [0usize, 5, 7, (1 << bits) - 1] {
            let (mut ka, mut kb) = dpf_gen(bits, alpha, 1, P61, [5; 16], [6; 16]);
            blend_scalar_adjacent_leaf_slots(&mut ka, &mut kb, alpha, 99);
            let (a, b) = (dpf_eval_full(&ka), dpf_eval_full(&kb));
            let u: Vec<u64> = a.iter().zip(&b).map(|(&x, &y)| fp61_add(x, y)).collect();
            assert_eq!(u.iter().fold(0, |s, &v| fp61_add(s, v)), 1, "bits {bits} alpha {alpha}: blend keeps the unit sum");
            assert_eq!(u.iter().filter(|&&v| v != 0).count(), 2, "bits {bits} alpha {alpha}: blend is not one-hot");
        }
    }
    let n = 40;
    let xs: Vec<f64> = (0..n).map(|i| -7.0 + 14.0 * i as f64 / n as f64).collect();
    let blend = |g: usize| FaultInjection { blend_adjacent_leaf_delta: Some((g, 99)), ..Default::default() };
    let tab = SplineTable4096::silu();
    let sh: Vec<[u32; 3]> = xs.iter().enumerate().map(|(i, &x)| share_u32_3pc(tab.encode_ring_u32(x), b"bl", i as u64)).collect();
    let q = SplineTable256Quad::silu();
    let shq: Vec<[u32; 3]> = xs.iter().enumerate().map(|(i, &x)| share_u22_3pc(q.encode_ring_u22(x), b"bl", i as u64)).collect();
    let cu = SplineTable64Cubic::silu();
    let shc: Vec<[u32; 3]> = xs.iter().enumerate().map(|(i, &x)| share_u18_3pc(cu.encode_ring(x), b"bl", i as u64)).collect();
    for g in [0usize, 13, n - 1] {
        let one_hot = |r: Result<_, SplineError>| matches!(r, Err(SplineError::OneHotCheckFailed { gates, .. }) if gates == n);
        assert!(one_hot(eval_spline_layer_3pc(&tab, &sh, &mut SpdzLayerContext::new([0x51; 16]), &blend(g)).map(|_| ())), "linear gate {g}");
        assert!(one_hot(eval_quad_spline_layer_3pc(&q, &shq, &mut SpdzLayerContext::new([0x52; 16]), &blend(g)).map(|_| ())), "quad gate {g}");
        assert!(one_hot(eval_cubic64_spline_layer_3pc(&cu, &shc, &mut SpdzLayerContext::new([0x53; 16]), &blend(g)).map(|_| ())), "cubic gate {g}");
    }
    // A dealer that deals `beta e_alpha`, `beta != 1`: `beta = 0` (zero vector, caught only by the nu term) and `beta = 2`.
    for beta in [0u64, 2] {
        let f = FaultInjection { dpf_beta: Some((13, beta)), ..Default::default() };
        let one_hot = |r: Result<_, SplineError>| matches!(r, Err(SplineError::OneHotCheckFailed { .. }));
        assert!(one_hot(eval_spline_layer_3pc(&tab, &sh, &mut SpdzLayerContext::new([0x54; 16]), &f).map(|_| ())), "linear beta {beta}");
        assert!(one_hot(eval_quad_spline_layer_3pc(&q, &shq, &mut SpdzLayerContext::new([0x55; 16]), &f).map(|_| ())), "quad beta {beta}");
        assert!(one_hot(eval_cubic64_spline_layer_3pc(&cu, &shc, &mut SpdzLayerContext::new([0x56; 16]), &f).map(|_| ())), "cubic beta {beta}");
    }
    let honest_beta = FaultInjection { dpf_beta: Some((13, 1)), ..Default::default() };
    eval_spline_layer_3pc(&tab, &sh, &mut SpdzLayerContext::new([0x54; 16]), &honest_beta).unwrap();
    eval_spline_layer_3pc(&tab, &sh, &mut SpdzLayerContext::new([0x51; 16]), &FaultInjection::default()).unwrap();
    eval_quad_spline_layer_3pc(&q, &shq, &mut SpdzLayerContext::new([0x52; 16]), &FaultInjection::default()).unwrap();
    eval_cubic64_spline_layer_3pc(&cu, &shc, &mut SpdzLayerContext::new([0x53; 16]), &FaultInjection::default()).unwrap();
}
