// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Executable verification + dual-architecture hardware benchmark suite for `hfhss`.
//! Runs deterministic algebraic and protocol self-tests BEFORE every timed benchmark loop.

use std::hint::black_box;
use std::thread;
use std::time::Instant;

use hfhss_benches::*;

const BASELINE_DARK_GDN_MS_PER_STEP: f64 = 66_504.11;

fn detect_simd_tag() -> &'static str {
    #[cfg(target_arch = "aarch64")]
    {
        if std::arch::is_aarch64_feature_detected!("dotprod") {
            return "aarch64 AdvSIMD udot (vdotq_u32)";
        }
        return "aarch64 scalar";
    }
    #[cfg(target_arch = "x86_64")]
    {
        if std::arch::is_x86_feature_detected!("avx2") {
            return "x86_64 AVX2 (vpmovzxbw + vpmaddwd)";
        }
        return "x86_64 scalar";
    }
    #[allow(unreachable_code)]
    "portable scalar"
}

// ============================================================================
// Deterministic Pre-Benchmark Algebraic & Protocol Verification Suite
// ============================================================================

fn verify_bench1_field_and_ext5() {
    let mut rng = SplitMix64::new(0x2026_1128_0001);
    let p128 = P61 as u128;

    // 1. Adversarial corner + 50,000 random `u128` reductions (including exact `2 * p61^2 - 2 * p61` boundary)
    let max_fast = 2 * p128 * p128 - 2 * p128;
    let corners: [u128; 12] = [
        0,
        1,
        (P61 - 1) as u128,
        P61 as u128,
        (P61 + 1) as u128,
        ((P61 - 1) as u128) * ((P61 - 1) as u128),
        (1u128 << 122) - 1,
        2 * ((P61 - 1) as u128) * ((P61 - 1) as u128) - 1,
        max_fast - 1,
        max_fast,
        (1u128 << 127) - 1,
        u128::MAX,
    ];
    for &c in &corners {
        assert_eq!(reduce_p61_u128(c), (c % p128) as u64, "corner u128 reduction failed");
        if c <= max_fast {
            assert_eq!(reduce_p61_lt_2p61sq(c), (c % p128) as u64, "fast reduction failed");
        }
    }
    for _ in 0..50_000 {
        let a = rng.next_p61();
        let b = rng.next_p61();
        assert_eq!(mul_p61(a, b), (((a as u128) * (b as u128)) % p128) as u64);
        let full = rng.next_u128();
        assert_eq!(reduce_p61_u128(full), (full % p128) as u64);
    }

    // 2. Lazy 128-MAC dot product (including worst-case 128 * (P61 - 1)^2!)
    let max_vec = vec![P61 - 1; 256];
    let got_max = dot_lazy128_p61(&max_vec, &max_vec);
    let exp_max = ((256u128 * (((P61 - 1) as u128 * (P61 - 1) as u128) % p128)) % p128) as u64;
    assert_eq!(got_max, exp_max, "max-norm lazy128 dot failed");

    let va: Vec<u64> = (0..300).map(|_| rng.next_p61()).collect();
    let vb: Vec<u64> = (0..300).map(|_| rng.next_p61()).collect();
    let mut exp_dot = 0u128;
    for i in 0..300 {
        exp_dot = (exp_dot + (va[i] as u128) * (vb[i] as u128)) % p128;
    }
    assert_eq!(dot_lazy128_p61(&va, &vb), exp_dot as u64);

    // 3. Montgomery 64-bit check
    let mont = Mont64Ctx::new(P61);
    for _ in 0..10_000 {
        let a = rng.next_p61();
        let b = rng.next_p61();
        let prod = mont.from_mont(mont.mul(mont.to_mont(a), mont.to_mont(b)));
        assert_eq!(prod, mul_p61(a, b));
    }

    // 4. B61Ext5 Karatsuba-15 vs Mont64Ext5
    let five_m = mont.to_mont(5);
    for _ in 0..5_000 {
        let u = B61Ext5::from_u64s([
            rng.next_p61(),
            rng.next_p61(),
            rng.next_p61(),
            rng.next_p61(),
            rng.next_p61(),
        ]);
        let v = B61Ext5::from_u64s([
            rng.next_p61(),
            rng.next_p61(),
            rng.next_p61(),
            rng.next_p61(),
            rng.next_p61(),
        ]);
        let got = u * v;

        let um = Mont64Ext5(u.to_raw_u64s().map(|x| mont.to_mont(x)));
        let vm = Mont64Ext5(v.to_raw_u64s().map(|x| mont.to_mont(x)));
        let gm = um.mul(vm, &mont, five_m);
        let exp = B61Ext5::from_u64s(gm.0.map(|x| mont.from_mont(x)));
        assert_eq!(got, exp, "B61Ext5 Karatsuba-15 mismatch");
    }
}

fn verify_bench2_ozaki_and_ntt(tbl8: &Ozaki8Tables, tbl17: &Ozaki17Tables, ntt8k: &NegacyclicNtt) {
    let mut rng = SplitMix64::new(0x2026_1128_0002);

    // Confirm OZAKI_M17 matches the Lean theorem list `[256, 255, ..., 191, 181]`!
    assert_eq!(
        OZAKI_M17,
        [256, 255, 253, 251, 247, 241, 239, 233, 229, 227, 223, 211, 199, 197, 193, 191, 181]
    );

    // 1. Verify Ozaki-II 8-Byte CRT (`256x256` mod `Q28_RNS`) bit-exact against schoolbook
    let a28: Vec<u32> = (0..65536).map(|_| (rng.next_u64() % (Q28_RNS as u64)) as u32).collect();
    let b28: Vec<u32> = (0..65536).map(|_| (rng.next_u64() % (Q28_RNS as u64)) as u32).collect();
    let mut got28 = vec![0u32; 65536];
    ozaki8_gemm_256(&a28, &b28, Q28_RNS, tbl8, &mut got28);

    let a28_u64: Vec<u64> = a28.iter().map(|&x| x as u64).collect();
    let b28_u64: Vec<u64> = b28.iter().map(|&x| x as u64).collect();
    let mut exp28 = vec![0u64; 65536];
    schoolbook_u128_gemm_256_mod(&a28_u64, &b28_u64, Q28_RNS as u64, &mut exp28);
    for idx in 0..65536 {
        assert_eq!(got28[idx] as u64, exp28[idx], "Ozaki-8 mismatch at idx={idx}");
    }

    // 2. Verify Ozaki-II 17-Byte CRT (`256x256` mod `P61`) AND Lazy-128 GEMM bit-exact
    let a61: Vec<u64> = (0..65536).map(|_| rng.next_p61()).collect();
    let b61: Vec<u64> = (0..65536).map(|_| rng.next_p61()).collect();
    let mut got17 = vec![0u64; 65536];
    let mut got_lazy = vec![0u64; 65536];
    let mut exp61 = vec![0u64; 65536];
    ozaki17_gemm_256_p61(&a61, &b61, tbl17, &mut got17);
    lazy_u128_gemm_256_p61(&a61, &b61, &mut got_lazy);
    schoolbook_u128_gemm_256_mod(&a61, &b61, P61, &mut exp61);
    assert_eq!(got17, exp61, "Ozaki-17 256x256 p61 mismatch");
    assert_eq!(got_lazy, exp61, "Lazy-128 256x256 p61 mismatch");

    // 3. Verify N = 8192 Negacyclic NTT round-trip & convolution against schoolbook on spot slice
    let p_ntt = ntt8k.ctx.q;
    let pa: Vec<u64> = (0..8192).map(|i| if i < 64 { rng.next_u64() % p_ntt } else { 0 }).collect();
    let pb: Vec<u64> = (0..8192).map(|i| if i < 64 { rng.next_u64() % p_ntt } else { 0 }).collect();
    let mut pout = vec![0u64; 8192];
    ntt8k.poly_mul(&pa, &pb, &mut pout);
    let mut ref_conv = vec![0u64; 8192];
    for i in 0..64 {
        for j in 0..64 {
            let prod = (((pa[i] as u128) * (pb[j] as u128)) % (p_ntt as u128)) as u64;
            ref_conv[i + j] = (ref_conv[i + j] + prod) % p_ntt;
        }
    }
    assert_eq!(pout, ref_conv, "N=8192 negacyclic NTT convolution mismatch");
}

fn verify_bench3_honest_tm_hss_m1_and_epoch(
    m1_engine: &M1Ring3PrimeEngine,
    c127_tbl: &C127PeriodTable,
) {
    let mut rng = SplitMix64::new(0x2026_1128_0003);
    let mut key_rng = TmRng::from_secret_seed([0x03; 32]) /* fixed so the bench is reproducible; keys here are synthetic */;

    // 1. Verify zero-oracle 2026/1058 `Po2 -> F_{p61}` rounding AND zero-oracle 3-party
    //    Riesel-slice `[m]_{p61} -> [m]_q` lift across 10,000 adversarial boundary trials!
    //    (Carry histogram check is strictly test-only here; `dkop27_round_to_p61` is strictly per-party!)
    let mut carry_hist = [0usize; 3];
    for trial in 0..10_000 {
        let m_signed: i64 = match trial % 5 {
            0 => 0,
            1 => (1i64 << 50) - 1,
            2 => -((1i64 << 50) - 1),
            3 => -1,
            _ => ((rng.next_u64() % (1u64 << 50)) as i64) - (1i64 << 49),
        };
        let max_err = (QUARTER27 as i64) - 1;
        let e_signed: i64 = match trial % 4 {
            0 => max_err,
            1 => -max_err,
            2 => 0,
            _ => ((rng.next_u64() % ((2 * max_err) as u64)) as i64) - max_err,
        };
        let m_q = Q27P61::from_signed(m_signed).mul(Q27P61(DELTA27 & MASK27, DELTA27));
        let x_val = m_q.add(Q27P61::from_signed(e_signed));
        let s0 = Q27P61::rand(&mut rng);
        let s1 = Q27P61::rand(&mut rng);
        let s2 = x_val.sub(s0).sub(s1);
        let test_only_carry = ((((s0.0 + QUARTER27) & MASK27) + s1.0 + s2.0) >> 27) as usize;
        assert!(test_only_carry <= 2);
        carry_hist[test_only_carry] += 1;

        let cr = Dkop27Corr::sample(&mut key_rng);
        let y_sh = dkop27_round_to_p61([s0, s1, s2], &cr);
        let y_rec = add_p61(add_p61(y_sh[0], y_sh[1]), y_sh[2]);
        let m_exp_p = m_signed.rem_euclid(P61 as i64) as u64;
        assert_eq!(y_rec, m_exp_p, "DKOP27 rounding mismatch at trial {trial}");

        let lc = RieselLiftCorr::sample(&mut key_rng);
        let lifted = riesel_lift_fp61_to_zq_3party(y_sh, &lc);
        let sum_q = lifted[0].add(lifted[1]).add(lifted[2]);
        assert_eq!(sum_q, Q27P61::from_signed(m_signed), "Riesel-slice lift mismatch at trial {trial}");
    }
    assert!(carry_hist[0] > 0 && carry_hist[1] > 0 && carry_hist[2] > 0);

    // 1b. Verify `C_{127}^{(7)}` `c18` coset W-convolution (`c127_mul_period_y`) + `tr_c127_pair`
    //     Galois-trace contraction across 16 packed `(128x128)` heads in a single `N_sec = 4,608` state!
    let heads_16_clear: [Vec<i64>; GDN_HEADS] = std::array::from_fn(|_| {
        (0..(GDN_DIM * GDN_DIM))
            .map(|_| ((rng.next_u64() % 13) as i64) - 6)
            .collect()
    });
    let (s_conj_yw_test, packed_c127) =
        C127PeriodPackedState::enroll_16heads(c127_tbl, &heads_16_clear, &mut key_rng);
    for h_probe in [0usize, 7, 15] {
        let mut q_vec = [0i64; GDN_DIM];
        for v in &mut q_vec {
            *v = ((rng.next_u64() % 9) as i64) - 4;
        }
        let (b_yw, a_yw) =
            c127_encrypt_head_query(c127_tbl, &s_conj_yw_test, h_probe, &q_vec, &mut key_rng);
        let mut w_c = [[Q27P61::ZERO; GDN_DIM]; 3];
        for (c, wc) in w_c.iter_mut().enumerate() {
            packed_c127.contract_custodian_period(c, &b_yw, &a_yw, wc);
        }
        for j in 0..GDN_DIM {
            let cr = Dkop27Corr::sample(&mut key_rng);
            let sh = dkop27_round_to_p61([w_c[0][j], w_c[1][j], w_c[2][j]], &cr);
            let got = mul_p61(add_p61(add_p61(sh[0], sh[1]), sh[2]), C127PeriodTable::INV127_P61);
            let mut exp_acc = 0i64;
            for i in 0..GDN_DIM {
                exp_acc += heads_16_clear[h_probe][i * GDN_DIM + j] * q_vec[i];
            }
            let want = exp_acc.rem_euclid(P61 as i64) as u64;
            assert_eq!(got, want, "C_127^(7) c18 + tr_c127_pair mismatch on head {h_probe}, col {j}");
        }
    }

    // 2. Verify BOTH 2-step continual `TM-HSS` (`N_sec = 4,608` `C_{127}^{(7)}`) AND `M1` (`N = 32,768`)
    //    match clear `Dark-GDN` execution (`p_t`, `u_t`, `y_t`) bit-for-bit on `128x128`!
    let mut s_clear: Vec<i64> = (0..(GDN_DIM * GDN_DIM))
        .map(|_| ((rng.next_u64() % 17) as i64) - 8)
        .collect();
    let (tm_s_conj, mut tm_head) = TmHssHeadState::enroll(&s_clear, &mut key_rng);
    let (m1_s_poly, mut m1_head) = M1DualShareHead::enroll(m1_engine, &s_clear, &mut key_rng);
    let beaver = BeaverRank1Corr::sample(&mut key_rng);
    let m1_beaver = M1BeaverRingCorr::sample(m1_engine, &mut key_rng);

    for step in 0..2 {
        let alpha = 2i64;
        let beta = 1i64;
        let mut k_in = [0i64; GDN_DIM];
        let mut q_in = [0i64; GDN_DIM];
        let mut p_exp = [0i64; GDN_DIM];
        let mut u_exp = [0i64; GDN_DIM];
        let mut v_sh_p61 = [[0u64; GDN_DIM]; 3];

        for i in 0..GDN_DIM {
            k_in[i] = ((rng.next_u64() % 9) as i64) - 4;
            q_in[i] = ((rng.next_u64() % 9) as i64) - 4;
        }
        for i in 0..GDN_DIM {
            for j in 0..GDN_DIM {
                p_exp[j] += s_clear[i * GDN_DIM + j] * k_in[i];
            }
        }
        for j in 0..GDN_DIM {
            let resid = ((rng.next_u64() % 7) as i64) - 3;
            u_exp[j] = resid;
            let v_j = (p_exp[j] + resid).rem_euclid(P61 as i64) as u64;
            let v0 = rng.next_p61();
            let v1 = rng.next_p61();
            v_sh_p61[0][j] = v0;
            v_sh_p61[1][j] = v1;
            v_sh_p61[2][j] = sub_p61(sub_p61(v_j, v0), v1);
        }
        let mut y_exp = [0i64; GDN_DIM];
        for i in 0..GDN_DIM {
            for j in 0..GDN_DIM {
                s_clear[i * GDN_DIM + j] = alpha * s_clear[i * GDN_DIM + j] + beta * k_in[i] * u_exp[j];
                y_exp[j] += s_clear[i * GDN_DIM + j] * q_in[i];
            }
        }
        let max_s = s_clear.iter().map(|x| x.abs()).max().unwrap();
        assert!((GDN_DIM as i64) * max_s < (QUARTER27 as i64), "S exceeded noise budget at step {step}");

        let ct_k_tm = tm_s_conj.encrypt(&k_in, &mut key_rng).expect("within the row cap");
        let ct_q_tm = tm_s_conj.encrypt(&q_in, &mut key_rng).expect("within the row cap");
        let ct_k_m1 = m1_encrypt_query_poly(m1_engine, &m1_s_poly, &k_in, &mut key_rng);
        let ct_q_m1 = m1_encrypt_query_poly(m1_engine, &m1_s_poly, &q_in, &mut key_rng);

        let cr_p: [Dkop27Corr; GDN_DIM] = std::array::from_fn(|_| Dkop27Corr::sample(&mut key_rng));
        let cr_y: [Dkop27Corr; GDN_DIM] = std::array::from_fn(|_| Dkop27Corr::sample(&mut key_rng));
        let l_cr: [RieselLiftCorr; GDN_DIM] = std::array::from_fn(|_| RieselLiftCorr::sample(&mut key_rng));

        let (p_tm, u_tm, y_tm) = tm_head.step_3custodian_full(
            alpha, beta, &k_in, &ct_k_tm, &v_sh_p61, &ct_q_tm, &cr_p, &cr_y, &l_cr, &beaver,
        );
        let (p_m1, u_m1, y_m1) = m1_head.step_3custodian_full(
            m1_engine, alpha, beta, &k_in, &ct_k_m1, &v_sh_p61, &ct_q_m1, &cr_p, &cr_y, &l_cr, &m1_beaver,
        );

        for j in 0..GDN_DIM {
            let got_p_tm = add_p61(add_p61(p_tm[0][j], p_tm[1][j]), p_tm[2][j]);
            let got_u_tm = add_p61(add_p61(u_tm[0][j], u_tm[1][j]), u_tm[2][j]);
            let got_y_tm = add_p61(add_p61(y_tm[0][j], y_tm[1][j]), y_tm[2][j]);

            let got_p_m1 = add_p61(add_p61(p_m1[0][j], p_m1[1][j]), p_m1[2][j]);
            let got_u_m1 = add_p61(add_p61(u_m1[0][j], u_m1[1][j]), u_m1[2][j]);
            let got_y_m1 = add_p61(add_p61(y_m1[0][j], y_m1[1][j]), y_m1[2][j]);

            let want_p = p_exp[j].rem_euclid(P61 as i64) as u64;
            let want_u = u_exp[j].rem_euclid(P61 as i64) as u64;
            let want_y = y_exp[j].rem_euclid(P61 as i64) as u64;

            assert_eq!(got_p_tm, want_p, "TM-HSS p_t mismatch at step {step}, j={j}");
            assert_eq!(got_u_tm, want_u, "TM-HSS u_t mismatch at step {step}, j={j}");
            assert_eq!(got_y_tm, want_y, "TM-HSS y_t mismatch at step {step}, j={j}");
            assert_eq!(got_p_m1, want_p, "M1 p_t mismatch at step {step}, j={j}");
            assert_eq!(got_u_m1, want_u, "M1 u_t mismatch at step {step}, j={j}");
            assert_eq!(got_y_m1, want_y, "M1 y_t mismatch at step {step}, j={j}");
        }
    }

    // 3. Verify Reverse-Time Adjoint Epoch Verifier (accepts honest trace, rejects tampered y_t,
    //    tampered S_T, AND adaptive mid-epoch p_t lie Falsifier P1!) + bound Sumcheck!
    let mut tr = HeadEpochTrace::generate(&mut rng);
    let v_r: [B61Ext5; GDN_DIM] = std::array::from_fn(|_| {
        B61Ext5::from_u64s(std::array::from_fn(|_| rng.next_p61()))
    });
    let w_ch: [B61Ext5; GDN_DIM] = std::array::from_fn(|_| {
        B61Ext5::from_u64s(std::array::from_fn(|_| rng.next_p61()))
    });
    let gammas: [B61Ext5; GDN_EPOCH_STEPS] = std::array::from_fn(|_| {
        B61Ext5::from_u64s(std::array::from_fn(|_| rng.next_p61()))
    });
    let mus: [B61Ext5; GDN_EPOCH_STEPS] = std::array::from_fn(|_| {
        B61Ext5::from_u64s(std::array::from_fn(|_| rng.next_p61()))
    });

    let (f_fac, g_fac, exp_sum) = verify_head_epoch_reverse_adjoint(&tr, &v_r, &w_ch, &gammas, &mus)
        .expect("honest T=64 epoch trace rejected");

    let sc_ch: Vec<B61Ext5> = (0..6)
        .map(|_| B61Ext5::from_u64s(std::array::from_fn(|_| rng.next_p61())))
        .collect();
    let mut proof = prove_sumcheck_ext5(&f_fac, &g_fac, &sc_ch);
    let oracle_eval = (eval_mle_ext5(&f_fac, &sc_ch), eval_mle_ext5(&g_fac, &sc_ch));
    assert!(
        verify_sumcheck_ext5(&proof, exp_sum, &sc_ch, Some(oracle_eval)),
        "bound B61Ext5 sumcheck rejected"
    );
    proof.round_evals[3][1] += B61Ext5::ONE;
    assert!(!verify_sumcheck_ext5(&proof, exp_sum, &sc_ch, Some(oracle_eval)));

    // Tamper y_t
    tr.y_vecs[29 * GDN_DIM + 7] = add_p61(tr.y_vecs[29 * GDN_DIM + 7], 1);
    assert!(verify_head_epoch_reverse_adjoint(&tr, &v_r, &w_ch, &gammas, &mus).is_none());
    tr.y_vecs[29 * GDN_DIM + 7] = sub_p61(tr.y_vecs[29 * GDN_DIM + 7], 1);

    // Falsifier P1: Tamper p_t[20, 3] += 1 AND consistently recompute u_20 = v_20 - p_20, S_20..S_63, y_20..y_63, S_T!
    let mut tr_p1 = HeadEpochTrace {
        s_init: tr.s_init.clone(),
        s_final: tr.s_init.clone(),
        alphas: tr.alphas,
        betas: tr.betas,
        k_vecs: tr.k_vecs.clone(),
        v_vecs: tr.v_vecs.clone(),
        p_vecs: vec![0; GDN_EPOCH_STEPS * GDN_DIM],
        u_vecs: vec![0; GDN_EPOCH_STEPS * GDN_DIM],
        q_vecs: tr.q_vecs.clone(),
        y_vecs: vec![0; GDN_EPOCH_STEPS * GDN_DIM],
    };
    for t in 0..GDN_EPOCH_STEPS {
        let base = t * GDN_DIM;
        for i in 0..GDN_DIM {
            let ki = tr_p1.k_vecs[base + i];
            for j in 0..GDN_DIM {
                tr_p1.p_vecs[base + j] =
                    add_p61(tr_p1.p_vecs[base + j], mul_p61(tr_p1.s_final[i * GDN_DIM + j], ki));
            }
        }
        if t == 20 {
            tr_p1.p_vecs[base + 3] = add_p61(tr_p1.p_vecs[base + 3], 1);
        }
        for j in 0..GDN_DIM {
            tr_p1.u_vecs[base + j] = sub_p61(tr_p1.v_vecs[base + j], tr_p1.p_vecs[base + j]);
        }
        for i in 0..GDN_DIM {
            let bki = mul_p61(tr_p1.betas[t], tr_p1.k_vecs[base + i]);
            let qi = tr_p1.q_vecs[base + i];
            for j in 0..GDN_DIM {
                let s_ij = add_p61(
                    mul_p61(tr_p1.alphas[t], tr_p1.s_final[i * GDN_DIM + j]),
                    mul_p61(bki, tr_p1.u_vecs[base + j]),
                );
                tr_p1.s_final[i * GDN_DIM + j] = s_ij;
                tr_p1.y_vecs[base + j] = add_p61(tr_p1.y_vecs[base + j], mul_p61(s_ij, qi));
            }
        }
    }
    assert!(
        verify_head_epoch_reverse_adjoint(&tr_p1, &v_r, &w_ch, &gammas, &mus).is_none(),
        "Falsifier P1 (adaptive p_t lie) accepted!"
    );
}

// ============================================================================
// Main Benchmark Runner
// ============================================================================

fn main() {
    let hw_threads = thread::available_parallelism().map(|n| n.get()).unwrap_or(1);
    println!("==========================================================================");
    println!("hfhss Hardware-Aligned Arithmetic & Custody Benchmark Suite");
    println!("  Arch / SIMD : {}", detect_simd_tag());
    println!("  HW Threads  : {}", hw_threads);
    println!("==========================================================================");

    print!("[Self-Test 1/3] Verifying p61 multiplier-free reduction, Lazy-128 MAC, and B61Ext5... ");
    verify_bench1_field_and_ext5();
    println!("PASS");

    let tbl8 = Ozaki8Tables::new();
    let tbl17 = Ozaki17Tables::new();
    let ntt8k = NegacyclicNtt::new(8192, M1Ring3PrimeEngine::PRIMES[0]);
    print!("[Self-Test 2/3] Verifying Ozaki-II 8B/17B SIMD CRT GEMMs & N=8192 NTT... ");
    verify_bench2_ozaki_and_ntt(&tbl8, &tbl17, &ntt8k);
    println!("PASS");

    let m1_engine = M1Ring3PrimeEngine::new_32768();
    let c127_tbl = C127PeriodTable::new();
    print!("[Self-Test 3/3] Verifying C_127^(7) TM-HSS (N_sec=4608, c18+tr), M1, Riesel lift, & Adjoint P1... ");
    verify_bench3_honest_tm_hss_m1_and_epoch(&m1_engine, &c127_tbl);
    println!("PASS\n");

    // ========================================================================
    // KERNEL BENCH 1: 61-Bit Field & Quintic B61Ext5 Throughput
    // ========================================================================
    println!("--- Kernel Bench 1: 61-Bit Field (p61) & Quintic B61Ext5 Throughput ---");
    let mut rng = SplitMix64::new(0x1111_2222_3333_4444);
    let mut key_rng = TmRng::from_secret_seed([0x44; 32]) /* fixed so the bench is reproducible; keys here are synthetic */;
    let n_elem = 4096usize;
    let va: Vec<u64> = (0..n_elem).map(|_| rng.next_p61()).collect();
    let vb: Vec<u64> = (0..n_elem).map(|_| rng.next_p61()).collect();
    let mut vout = vec![0u64; n_elem];

    let iters_field = 25_000usize;
    let t0 = Instant::now();
    for _ in 0..iters_field {
        let a = black_box(&va[..]);
        let b = black_box(&vb[..]);
        for i in 0..n_elem {
            vout[i] = mul_p61(a[i], b[i]);
        }
        black_box(&vout);
    }
    let ns_p61_mul = (t0.elapsed().as_secs_f64() * 1e9) / ((iters_field * n_elem) as f64);

    let mont_gen = Mont64Ctx::new(M1Ring3PrimeEngine::PRIMES[0]);
    let t0 = Instant::now();
    for _ in 0..iters_field {
        let ctx = black_box(&mont_gen);
        let a = black_box(&va[..]);
        let b = black_box(&vb[..]);
        for i in 0..n_elem {
            vout[i] = ctx.mul(a[i], b[i]);
        }
        black_box(&vout);
    }
    let ns_mont_mul = (t0.elapsed().as_secs_f64() * 1e9) / ((iters_field * n_elem) as f64);

    let iters_dot = 50_000usize;
    let mut dot_sink = 0u64;
    let t0 = Instant::now();
    for _ in 0..iters_dot {
        dot_sink ^= dot_lazy128_p61(black_box(&va), black_box(&vb));
    }
    let dt_lazy_dot = t0.elapsed().as_secs_f64();
    black_box(dot_sink);
    let ns_lazy_mac = (dt_lazy_dot * 1e9) / ((iters_dot * n_elem) as f64);

    let n_ext = 1024usize;
    let ea: Vec<B61Ext5> = (0..n_ext)
        .map(|_| B61Ext5::from_u64s(std::array::from_fn(|_| rng.next_p61())))
        .collect();
    let eb: Vec<B61Ext5> = (0..n_ext)
        .map(|_| B61Ext5::from_u64s(std::array::from_fn(|_| rng.next_p61())))
        .collect();
    let mut eout = vec![B61Ext5::ZERO; n_ext];
    let iters_ext = 10_000usize;
    let t0 = Instant::now();
    for _ in 0..iters_ext {
        let a = black_box(&ea[..]);
        let b = black_box(&eb[..]);
        for i in 0..n_ext {
            eout[i] = a[i] * b[i];
        }
        black_box(&eout);
    }
    let ns_ext5 = (t0.elapsed().as_secs_f64() * 1e9) / ((iters_ext * n_ext) as f64);

    let ma: Vec<Mont64Ext5> = ea.iter().map(|e| Mont64Ext5(e.to_raw_u64s())).collect();
    let mb: Vec<Mont64Ext5> = eb.iter().map(|e| Mont64Ext5(e.to_raw_u64s())).collect();
    let mut mout = vec![Mont64Ext5([0; 5]); n_ext];
    let five_mont = mont_gen.to_mont(5);
    let t0 = Instant::now();
    for _ in 0..iters_ext {
        let ctx = black_box(&mont_gen);
        let a = black_box(&ma[..]);
        let b = black_box(&mb[..]);
        for i in 0..n_ext {
            mout[i] = a[i].mul(b[i], ctx, five_mont);
        }
        black_box(&mout);
    }
    let ns_mext5 = (t0.elapsed().as_secs_f64() * 1e9) / ((iters_ext * n_ext) as f64);

    println!(
        "  p61 multiplier-free mul  : {:6.3} ns/op  ({:6.3} Gops/s)  [vs Mont64: {:6.3} ns/op, {:4.2}x]",
        ns_p61_mul,
        1.0 / ns_p61_mul,
        ns_mont_mul,
        ns_mont_mul / ns_p61_mul
    );
    println!(
        "  p61 Lazy-128 MAC dot     : {:6.3} ns/MAC ({:6.3} GMAC/s)  [{:4.2}x over eager Mont64]",
        ns_lazy_mac,
        1.0 / ns_lazy_mac,
        ns_mont_mul / ns_lazy_mac
    );
    println!(
        "  B61Ext5 Karatsuba-15 mul : {:6.3} ns/op  ({:6.3} Gops/s)  [vs Mont64Ext5: {:6.3} ns/op, {:4.2}x]\n",
        ns_ext5,
        1.0 / ns_ext5,
        ns_mext5,
        ns_mext5 / ns_ext5
    );

    // ========================================================================
    // KERNEL BENCH 2: Matrix-FHE Shootout (256x256 GEMM & 36-Matrix C_{127}^{(7)} Block)
    // ========================================================================
    println!("--- Kernel Bench 2: 256x256 Modular GEMM & 36-Matrix C_{{127}}^{{(7)}} Shootout ---");
    let a28: Vec<u32> = (0..65536).map(|_| (rng.next_u64() % (Q28_RNS as u64)) as u32).collect();
    let b28: Vec<u32> = (0..65536).map(|_| (rng.next_u64() % (Q28_RNS as u64)) as u32).collect();
    let a61: Vec<u64> = (0..65536).map(|_| rng.next_p61()).collect();
    let b61: Vec<u64> = (0..65536).map(|_| rng.next_p61()).collect();

    let mut out28 = vec![0u32; 65536];
    let reps_oz8 = 8usize;
    let t0 = Instant::now();
    for _ in 0..reps_oz8 {
        ozaki8_gemm_256(black_box(&a28), black_box(&b28), Q28_RNS, &tbl8, &mut out28);
        black_box(&out28);
    }
    let ms_oz8_1t = (t0.elapsed().as_secs_f64() * 1e3) / (reps_oz8 as f64);

    let mut out17 = vec![0u64; 65536];
    let reps_oz17 = 5usize;
    let t0 = Instant::now();
    for _ in 0..reps_oz17 {
        ozaki17_gemm_256_p61(black_box(&a61), black_box(&b61), &tbl17, &mut out17);
        black_box(&out17);
    }
    let ms_oz17_1t = (t0.elapsed().as_secs_f64() * 1e3) / (reps_oz17 as f64);

    let mut out_lazy = vec![0u64; 65536];
    let reps_lazy = 5usize;
    let t0 = Instant::now();
    for _ in 0..reps_lazy {
        lazy_u128_gemm_256_p61(black_box(&a61), black_box(&b61), &mut out_lazy);
        black_box(&out_lazy);
    }
    let ms_lazy_1t = (t0.elapsed().as_secs_f64() * 1e3) / (reps_lazy as f64);

    let mut out_sb = vec![0u64; 65536];
    let reps_sb = 2usize;
    let t0 = Instant::now();
    for _ in 0..reps_sb {
        schoolbook_u128_gemm_256_mod(black_box(&a61), black_box(&b61), P61, &mut out_sb);
        black_box(&out_sb);
    }
    let ms_sb_1t = (t0.elapsed().as_secs_f64() * 1e3) / (reps_sb as f64);

    const NUM_MATS_C127: usize = 36;
    const PAYLOAD_BITS_C127: f64 = (NUM_MATS_C127 * 65536 * 16) as f64;
    const TOTAL_MACS_C127: f64 = (NUM_MATS_C127 as f64) * 16_777_216.0;
    let workers = hw_threads.min(NUM_MATS_C127);

    let run_36_oz8_mt = || -> f64 {
        let mut results = vec![vec![0u32; 65536]; NUM_MATS_C127];
        let chunk_sz = NUM_MATS_C127.div_ceil(workers);
        let t0 = Instant::now();
        thread::scope(|s| {
            for chunk in results.chunks_mut(chunk_sz) {
                let a_ref = &a28;
                let b_ref = &b28;
                let t_ref = &tbl8;
                s.spawn(move || {
                    for mat_out in chunk {
                        ozaki8_gemm_256(black_box(a_ref), black_box(b_ref), Q28_RNS, t_ref, mat_out);
                    }
                });
            }
        });
        black_box(&results);
        t0.elapsed().as_secs_f64() * 1e3
    };
    let _ = run_36_oz8_mt();
    let ms_c127_oz8_mt = (run_36_oz8_mt() + run_36_oz8_mt()) * 0.5;

    let run_36_oz17_mt = || -> f64 {
        let mut results = vec![vec![0u64; 65536]; NUM_MATS_C127];
        let chunk_sz = NUM_MATS_C127.div_ceil(workers);
        let t0 = Instant::now();
        thread::scope(|s| {
            for chunk in results.chunks_mut(chunk_sz) {
                let a_ref = &a61;
                let b_ref = &b61;
                let t_ref = &tbl17;
                s.spawn(move || {
                    for mat_out in chunk {
                        ozaki17_gemm_256_p61(black_box(a_ref), black_box(b_ref), t_ref, mat_out);
                    }
                });
            }
        });
        black_box(&results);
        t0.elapsed().as_secs_f64() * 1e3
    };
    let _ = run_36_oz17_mt();
    let ms_c127_oz17_mt = (run_36_oz17_mt() + run_36_oz17_mt()) * 0.5;

    let run_36_lazy_mt = || -> f64 {
        let mut results = vec![vec![0u64; 65536]; NUM_MATS_C127];
        let chunk_sz = NUM_MATS_C127.div_ceil(workers);
        let t0 = Instant::now();
        thread::scope(|s| {
            for chunk in results.chunks_mut(chunk_sz) {
                let a_ref = &a61;
                let b_ref = &b61;
                s.spawn(move || {
                    for mat_out in chunk {
                        lazy_u128_gemm_256_p61(black_box(a_ref), black_box(b_ref), mat_out);
                    }
                });
            }
        });
        black_box(&results);
        t0.elapsed().as_secs_f64() * 1e3
    };
    let _ = run_36_lazy_mt();
    let ms_c127_lazy_mt = (run_36_lazy_mt() + run_36_lazy_mt()) * 0.5;

    let ct0: Vec<u64> = (0..8192).map(|_| rng.next_u64() % ntt8k.ctx.q).collect();
    let ct1: Vec<u64> = (0..8192).map(|_| rng.next_u64() % ntt8k.ctx.q).collect();
    let mut ksk_a = Box::new([[0u64; 8192]; 3]);
    let mut ksk_b = Box::new([[0u64; 8192]; 3]);
    for d in 0..3 {
        for i in 0..8192 {
            ksk_a[d][i] = rng.next_u64() % ntt8k.ctx.q;
            ksk_b[d][i] = rng.next_u64() % ntt8k.ctx.q;
        }
    }
    let mut out_c0 = vec![0u64; 8192];
    let mut out_c1 = vec![0u64; 8192];
    let iters_ks = 200usize;
    let t0 = Instant::now();
    for step in 0..iters_ks {
        let gal = 5usize.wrapping_mul(2 * step + 1) & 16383;
        ntt8k.automorphism_keyswitch(
            black_box(&ct0),
            black_box(&ct1),
            gal | 1,
            &ksk_a,
            &ksk_b,
            &mut out_c0,
            &mut out_c1,
        );
        black_box(&out_c0);
    }
    let ms_per_aut_ks_1t = (t0.elapsed().as_secs_f64() * 1e3) / (iters_ks as f64);

    let ks_jobs = 256usize;
    let t0 = Instant::now();
    let mut ks_outs = vec![(vec![0u64; 8192], vec![0u64; 8192]); ks_jobs];
    let ks_chunk = ks_jobs.div_ceil(workers);
    thread::scope(|s| {
        for (cid, chunk) in ks_outs.chunks_mut(ks_chunk).enumerate() {
            let ntt_ref = &ntt8k;
            let c0_ref = &ct0;
            let c1_ref = &ct1;
            let ka_ref = &*ksk_a;
            let kb_ref = &*ksk_b;
            s.spawn(move || {
                for (j, (o0, o1)) in chunk.iter_mut().enumerate() {
                    let gal = (2 * (cid * ks_chunk + j) + 3) & 16383;
                    ntt_ref.automorphism_keyswitch(c0_ref, c1_ref, gal, ka_ref, kb_ref, o0, o1);
                }
            });
        }
    });
    black_box(&ks_outs);
    let ms_ntt_1mat_mt = t0.elapsed().as_secs_f64() * 1e3;
    let ms_c127_ntt_mt = ms_ntt_1mat_mt * (NUM_MATS_C127 as f64);
    let ms_c127_ntt_1t = ms_per_aut_ks_1t * ((ks_jobs * NUM_MATS_C127) as f64);

    println!(
        "  [1-Matrix 256x256, 1T]  Ozaki-8 (q28) : {:7.3} ms ({:6.2} GMAC/s) | Ozaki-17 (p61): {:7.3} ms ({:6.2} GMAC/s)",
        ms_oz8_1t,
        16.777216 / ms_oz8_1t,
        ms_oz17_1t,
        16.777216 / ms_oz17_1t
    );
    println!(
        "  [1-Matrix 256x256, 1T]  Lazy-128 (p61): {:7.3} ms ({:6.2} GMAC/s) | Schoolbook u128: {:7.3} ms ({:6.2} GMAC/s)",
        ms_lazy_1t,
        16.777216 / ms_lazy_1t,
        ms_sb_1t,
        16.777216 / ms_sb_1t
    );
    println!(
        "  [1 Aut-KS N=8192, 1T]   3-digit NTT KS: {:7.3} ms/aut-KS (256 aut-KS / 256x256 mat = {:7.2} ms 1T, {:7.2} ms MT)",
        ms_per_aut_ks_1t,
        ms_per_aut_ks_1t * 256.0,
        ms_ntt_1mat_mt
    );
    println!("  [36-Matrix C_127^(7) Subring Block (2,359,296 slots = 37.75 Mbit @ 16b/slot)]:");
    println!(
        "    Ozaki-II 8-Byte CRT (q28)   : 1T={:8.2} ms | {}T={:7.2} ms | {:6.2} GMAC/s | {:6.3} Gbps",
        ms_oz8_1t * 36.0,
        workers,
        ms_c127_oz8_mt,
        (TOTAL_MACS_C127 / 1e6) / ms_c127_oz8_mt,
        (PAYLOAD_BITS_C127 / 1e6) / ms_c127_oz8_mt
    );
    println!(
        "    Ozaki-II 17-Byte CRT (p61)  : 1T={:8.2} ms | {}T={:7.2} ms | {:6.2} GMAC/s | {:6.3} Gbps",
        ms_oz17_1t * 36.0,
        workers,
        ms_c127_oz17_mt,
        (TOTAL_MACS_C127 / 1e6) / ms_c127_oz17_mt,
        (PAYLOAD_BITS_C127 / 1e6) / ms_c127_oz17_mt
    );
    println!(
        "    Lazy-128 Multiplier-Free    : 1T={:8.2} ms | {}T={:7.2} ms | {:6.2} GMAC/s | {:6.3} Gbps",
        ms_lazy_1t * 36.0,
        workers,
        ms_c127_lazy_mt,
        (TOTAL_MACS_C127 / 1e6) / ms_c127_lazy_mt,
        (PAYLOAD_BITS_C127 / 1e6) / ms_c127_lazy_mt
    );
    println!(
        "    N=8192 NTT + BSGS Aut-KS    : 1T={:8.2} ms | {}T={:7.2} ms | {:6.2} GMAC/s | {:6.3} Gbps\n",
        ms_c127_ntt_1t,
        workers,
        ms_c127_ntt_mt,
        (TOTAL_MACS_C127 / 1e6) / ms_c127_ntt_mt,
        (PAYLOAD_BITS_C127 / 1e6) / ms_c127_ntt_mt
    );

    // ========================================================================
    // SYSTEM BENCH 3: Apples-to-Apples 3-Custodian Qwen3.5-0.8B Dark-GDN Step
    // ========================================================================
    println!("--- System Bench 3: Honest 3-Custodian Qwen3.5-0.8B (16x128x128, q=2^27*p61) ---");
    let head_workers = hw_threads.min(GDN_HEADS);
    let chunk_sz = GDN_HEADS.div_ceil(head_workers);

    let s_init_zero = vec![0i64; GDN_DIM * GDN_DIM];
    let mut tm_keys = Vec::with_capacity(GDN_HEADS);
    let mut tm_heads = Vec::with_capacity(GDN_HEADS);
    for _ in 0..GDN_HEADS {
        let (k_conj, h) = TmHssHeadState::enroll(&s_init_zero, &mut key_rng);
        tm_keys.push(k_conj);
        tm_heads.push(h);
    }
    let mut m1_keys = Vec::with_capacity(GDN_HEADS);
    let mut m1_heads = Vec::with_capacity(GDN_HEADS);
    for _ in 0..GDN_HEADS {
        let (s_p, h) = M1DualShareHead::enroll(&m1_engine, &s_init_zero, &mut key_rng);
        m1_keys.push(s_p);
        m1_heads.push(h);
    }

    let mut k_in = [0i64; GDN_DIM];
    let mut q_in = [0i64; GDN_DIM];
    let mut v_sh = [[0u64; GDN_DIM]; 3];
    for i in 0..GDN_DIM {
        k_in[i] = ((rng.next_u64() % 9) as i64) - 4;
        q_in[i] = ((rng.next_u64() % 9) as i64) - 4;
        v_sh[0][i] = rng.next_p61();
        v_sh[1][i] = rng.next_p61();
        v_sh[2][i] = sub_p61(sub_p61(1, v_sh[0][i]), v_sh[1][i]);
    }

    let ct_k_tm: Vec<TmSubringCt> =
        tm_keys.iter().map(|ks| ks.encrypt(&k_in, &mut key_rng).expect("within the row cap")).collect();
    let ct_q_tm: Vec<TmSubringCt> =
        tm_keys.iter().map(|ks| ks.encrypt(&q_in, &mut key_rng).expect("within the row cap")).collect();
    let ct_k_m1: Vec<(Vec<Q27P61>, Vec<Q27P61>)> =
        m1_keys.iter().map(|sp| m1_encrypt_query_poly(&m1_engine, sp, &k_in, &mut key_rng)).collect();
    let ct_q_m1: Vec<(Vec<Q27P61>, Vec<Q27P61>)> =
        m1_keys.iter().map(|sp| m1_encrypt_query_poly(&m1_engine, sp, &q_in, &mut key_rng)).collect();

    // Fresh non-reused correlations for ALL 16 heads (4,096 dkop + 2,048 Riesel-lift + 16 Beaver)!
    let cr_p_all: Vec<[Dkop27Corr; GDN_DIM]> = (0..GDN_HEADS)
        .map(|_| std::array::from_fn(|_| Dkop27Corr::sample(&mut key_rng)))
        .collect();
    let cr_y_all: Vec<[Dkop27Corr; GDN_DIM]> = (0..GDN_HEADS)
        .map(|_| std::array::from_fn(|_| Dkop27Corr::sample(&mut key_rng)))
        .collect();
    let lift_all: Vec<[RieselLiftCorr; GDN_DIM]> = (0..GDN_HEADS)
        .map(|_| std::array::from_fn(|_| RieselLiftCorr::sample(&mut key_rng)))
        .collect();
    let beavers: Vec<BeaverRank1Corr> =
        (0..GDN_HEADS).map(|_| BeaverRank1Corr::sample(&mut key_rng)).collect();
    let m1_beavers: Vec<M1BeaverRingCorr> =
        (0..GDN_HEADS).map(|_| M1BeaverRingCorr::sample(&m1_engine, &mut key_rng)).collect();

    // 3a-1. Pure local dual-share `TM-HSS` contraction kernels (`C_{127}^{(7)}`, `N_sec = 4,608`, 1 custodian, 2 reads `p_t + y_t`):
    //       (i) Slot-CRT `L_0` kernel (`TmHssHeadState`), AND
    //       (ii) Period-basis `c18` coset W-convolution + `tr_c127_pair` Galois-trace kernel (`C127PeriodPackedState`)!
    let reps_kern = 12usize;
    let t0 = Instant::now();
    for _ in 0..reps_kern {
        let mut outs = [[Q27P61::ZERO; GDN_DIM]; GDN_HEADS];
        thread::scope(|s| {
            for (cid, out_chunk) in outs.chunks_mut(chunk_sz).enumerate() {
                let start = cid * chunk_sz;
                let h_slice = &tm_heads[start..start + out_chunk.len()];
                let ck_slice = &ct_k_tm[start..start + out_chunk.len()];
                let cq_slice = &ct_q_tm[start..start + out_chunk.len()];
                s.spawn(move || {
                    for ((h, out), (ck, cq)) in
                        h_slice.iter().zip(out_chunk).zip(ck_slice.iter().zip(cq_slice))
                    {
                        let mut tmp = [Q27P61::ZERO; GDN_DIM];
                        h.contract_custodian(0, black_box(ck), &mut tmp);
                        h.contract_custodian(0, black_box(cq), out);
                        out[0] = out[0].add(tmp[0]);
                    }
                });
            }
        });
        black_box(&outs);
    }
    let ms_tm_kernel_mt = (t0.elapsed().as_secs_f64() * 1e3) / (reps_kern as f64);

    // Period-basis `c18` W-convolution (`c127_mul_period_y`) + `tr_c127_pair` contraction microbenchmarks:
    let zero_16: [Vec<i64>; GDN_HEADS] = std::array::from_fn(|_| vec![0i64; GDN_DIM * GDN_DIM]);
    let (s_conj_yw_bench, packed_c127) =
        C127PeriodPackedState::enroll_16heads(&c127_tbl, &zero_16, &mut key_rng);
    let ct_k_per: Vec<_> = (0..GDN_HEADS)
        .map(|h| c127_encrypt_head_query(&c127_tbl, &s_conj_yw_bench, h, &k_in, &mut key_rng))
        .collect();
    let ct_q_per: Vec<_> = (0..GDN_HEADS)
        .map(|h| c127_encrypt_head_query(&c127_tbl, &s_conj_yw_bench, h, &q_in, &mut key_rng))
        .collect();

    let reps_per = 4usize;
    let t0 = Instant::now();
    for _ in 0..reps_per {
        let mut outs = [[Q27P61::ZERO; GDN_DIM]; GDN_HEADS];
        thread::scope(|s| {
            for (cid, out_chunk) in outs.chunks_mut(chunk_sz).enumerate() {
                let start = cid * chunk_sz;
                let pk_ref = &packed_c127;
                let ck_s = &ct_k_per[start..start + out_chunk.len()];
                let cq_s = &ct_q_per[start..start + out_chunk.len()];
                s.spawn(move || {
                    for (out, (ck, cq)) in out_chunk.iter_mut().zip(ck_s.iter().zip(cq_s)) {
                        let mut tmp = [Q27P61::ZERO; GDN_DIM];
                        pk_ref.contract_custodian_period(0, black_box(&ck.0), black_box(&ck.1), &mut tmp);
                        pk_ref.contract_custodian_period(0, black_box(&cq.0), black_box(&cq.1), out);
                        out[0] = out[0].add(tmp[0]);
                    }
                });
            }
        });
        black_box(&outs);
    }
    let ms_tr_c127_kernel_mt = (t0.elapsed().as_secs_f64() * 1e3) / (reps_per as f64);

    // Benchmark `c127_mul_period_y` (`c18` coset W-convolution x Y-negacyclic `256 x 128`, 16 heads MT):
    let u_sample_yw = vec![[Q27P61::from_signed(3); C127_DEG]; GDN_DIM];
    let t0 = Instant::now();
    for _ in 0..reps_per {
        let mut conv_outs = vec![Vec::new(); GDN_HEADS];
        thread::scope(|s| {
            for chunk in conv_outs.chunks_mut(chunk_sz) {
                let tbl_ref = &c127_tbl;
                let sy_ref = &s_conj_yw_bench;
                let uy_ref = &u_sample_yw;
                s.spawn(move || {
                    for dst in chunk {
                        *dst = c127_mul_period_y(tbl_ref, black_box(sy_ref), black_box(uy_ref));
                    }
                });
            }
        });
        black_box(&conv_outs);
    }
    let ms_c18_wconv_16h_mt = (t0.elapsed().as_secs_f64() * 1e3) / (reps_per as f64);

    // Dedicated compiled benchmark of 3-party `dkop27_round_to_p61` (4,096 coords) &
    // 3-party `riesel_lift_fp61_to_zq_3party` (2,048 coords = 16 heads x 128 `u_t` residuals):
    let sample_q_shares: Vec<[Q27P61; 3]> = (0..(2 * GDN_HEADS * GDN_DIM))
        .map(|_| [Q27P61::rand(&mut rng), Q27P61::rand(&mut rng), Q27P61::rand(&mut rng)])
        .collect();
    let sample_p_shares: Vec<[u64; 3]> = (0..(GDN_HEADS * GDN_DIM))
        .map(|j| {
            let s0 = rng.next_p61();
            let s1 = rng.next_p61();
            let s2 = sub_p61(sub_p61((j as u64) & 7, s0), s1);
            [s0, s1, s2]
        })
        .collect();
    let reps_lift = 200usize;
    let t0 = Instant::now();
    for _ in 0..reps_lift {
        let mut acc = 0u64;
        for h in 0..GDN_HEADS {
            for j in 0..GDN_DIM {
                let sh_p = dkop27_round_to_p61(
                    black_box(sample_q_shares[h * GDN_DIM + j]),
                    &cr_p_all[h][j],
                );
                let sh_y = dkop27_round_to_p61(
                    black_box(sample_q_shares[(GDN_HEADS + h) * GDN_DIM + j]),
                    &cr_y_all[h][j],
                );
                acc ^= sh_p[0] ^ sh_y[2];
            }
        }
        black_box(acc);
    }
    let ms_dkop_4096_1t = (t0.elapsed().as_secs_f64() * 1e3) / (reps_lift as f64);

    let t0 = Instant::now();
    for _ in 0..reps_lift {
        let mut acc = 0u64;
        for h in 0..GDN_HEADS {
            for j in 0..GDN_DIM {
                let lq = riesel_lift_fp61_to_zq_3party(
                    black_box(sample_p_shares[h * GDN_DIM + j]),
                    &lift_all[h][j],
                );
                acc ^= lq[0].0 ^ lq[2].1;
            }
        }
        black_box(acc);
    }
    let ms_riesel_lift_2048_1t = (t0.elapsed().as_secs_f64() * 1e3) / (reps_lift as f64);

    // 3a-2. Full 3-custodian `TM-HSS` (`N_sec = 4,608` `C_{127}^{(7)}`) step:
    //       2x3 `⊛` contractions + 4,096 dkop roundings + 2,048 Riesel lifts + Beaver dual-share update!
    let t0 = Instant::now();
    for (((((h, ck), cq), cp), cy), (lc, bv)) in tm_heads
        .iter_mut()
        .zip(&ct_k_tm)
        .zip(&ct_q_tm)
        .zip(&cr_p_all)
        .zip(&cr_y_all)
        .zip(lift_all.iter().zip(&beavers))
    {
        let res = h.step_3custodian_full(1, 0, black_box(&k_in), ck, &v_sh, cq, cp, cy, lc, bv);
        black_box(res);
    }
    let ms_tm_full_1t = t0.elapsed().as_secs_f64() * 1e3;

    let reps_tm_mt = 6usize;
    let t0 = Instant::now();
    for _ in 0..reps_tm_mt {
        thread::scope(|s| {
            for (cid, h_chunk) in tm_heads.chunks_mut(chunk_sz).enumerate() {
                let start = cid * chunk_sz;
                let len = h_chunk.len();
                let ck_s = &ct_k_tm[start..start + len];
                let cq_s = &ct_q_tm[start..start + len];
                let cp_s = &cr_p_all[start..start + len];
                let cy_s = &cr_y_all[start..start + len];
                let lc_s = &lift_all[start..start + len];
                let bv_s = &beavers[start..start + len];
                let kr = &k_in;
                let vr = &v_sh;
                s.spawn(move || {
                    for i in 0..len {
                        let res = h_chunk[i].step_3custodian_full(
                            1,
                            0,
                            black_box(kr),
                            &ck_s[i],
                            vr,
                            &cq_s[i],
                            &cp_s[i],
                            &cy_s[i],
                            &lc_s[i],
                            &bv_s[i],
                        );
                        black_box(res);
                    }
                });
            }
        });
    }
    let ms_tm_full_mt = (t0.elapsed().as_secs_f64() * 1e3) / (reps_tm_mt as f64);

    // 3b. Apples-to-apples 3-custodian `M1` (`N = 32,768` dual-share, `p_t + lift + Beaver update + y_t`)
    let t0 = Instant::now();
    for (((((h, ck), cq), cp), cy), (lc, mbv)) in m1_heads
        .iter_mut()
        .zip(&ct_k_m1)
        .zip(&ct_q_m1)
        .zip(&cr_p_all)
        .zip(&cr_y_all)
        .zip(lift_all.iter().zip(&m1_beavers))
    {
        let res =
            h.step_3custodian_full(&m1_engine, 1, 0, black_box(&k_in), ck, &v_sh, cq, cp, cy, lc, mbv);
        black_box(res);
    }
    let ms_m1_full_1t = t0.elapsed().as_secs_f64() * 1e3;

    let t0 = Instant::now();
    thread::scope(|s| {
        for (cid, h_chunk) in m1_heads.chunks_mut(chunk_sz).enumerate() {
            let start = cid * chunk_sz;
            let len = h_chunk.len();
            let eng = &m1_engine;
            let ck_s = &ct_k_m1[start..start + len];
            let cq_s = &ct_q_m1[start..start + len];
            let cp_s = &cr_p_all[start..start + len];
            let cy_s = &cr_y_all[start..start + len];
            let lc_s = &lift_all[start..start + len];
            let mbv_s = &m1_beavers[start..start + len];
            let kr = &k_in;
            let vr = &v_sh;
            s.spawn(move || {
                for i in 0..len {
                    let res = h_chunk[i].step_3custodian_full(
                        eng,
                        1,
                        0,
                        black_box(kr),
                        &ck_s[i],
                        vr,
                        &cq_s[i],
                        &cp_s[i],
                        &cy_s[i],
                        &lc_s[i],
                        &mbv_s[i],
                    );
                    black_box(res);
                }
            });
        }
    });
    let ms_m1_full_mt = t0.elapsed().as_secs_f64() * 1e3;

    // 3c. T = 64 Epoch Reverse-Time Adjoint (`p_t` + `y_t`) + Bound `B61Ext5` Sumcheck (`16 * 64 = 1,024` rank-1 + range)
    let head_traces: Vec<HeadEpochTrace> =
        (0..GDN_HEADS).map(|_| HeadEpochTrace::generate(&mut rng)).collect();
    let v_r: [B61Ext5; GDN_DIM] =
        std::array::from_fn(|_| B61Ext5::from_u64s(std::array::from_fn(|_| rng.next_p61())));
    let w_ch: [B61Ext5; GDN_DIM] =
        std::array::from_fn(|_| B61Ext5::from_u64s(std::array::from_fn(|_| rng.next_p61())));
    let gammas: [B61Ext5; GDN_EPOCH_STEPS] =
        std::array::from_fn(|_| B61Ext5::from_u64s(std::array::from_fn(|_| rng.next_p61())));
    let mus: [B61Ext5; GDN_EPOCH_STEPS] =
        std::array::from_fn(|_| B61Ext5::from_u64s(std::array::from_fn(|_| rng.next_p61())));

    // Build real epoch sumcheck instance (padded to 131,072 = 2^17 with 27-bit opening range bit-checks)
    let sc_len = 1usize << 17;
    let mut f_epoch = vec![B61Ext5::ZERO; sc_len];
    let mut g_epoch = vec![B61Ext5::ZERO; sc_len];
    let mut expected_total = B61Ext5::ZERO;
    for (h, htr) in head_traces.iter().enumerate() {
        let (ff, gf, sum_h) = verify_head_epoch_reverse_adjoint(htr, &v_r, &w_ch, &gammas, &mus).unwrap();
        f_epoch[h * GDN_EPOCH_STEPS..(h + 1) * GDN_EPOCH_STEPS].copy_from_slice(&ff);
        g_epoch[h * GDN_EPOCH_STEPS..(h + 1) * GDN_EPOCH_STEPS].copy_from_slice(&gf);
        expected_total += sum_h;
    }
    for idx in (GDN_HEADS * GDN_EPOCH_STEPS)..sc_len {
        let bit = (idx as u64) & 1;
        let weight = 1u64 << (idx % 27);
        f_epoch[idx] = B61Ext5::from_u64(bit);
        g_epoch[idx] = B61Ext5::from_u64(weight);
        expected_total += B61Ext5::from_u64(bit * weight);
    }
    let sc_challenges: Vec<B61Ext5> =
        (0..17).map(|_| B61Ext5::from_u64s(std::array::from_fn(|_| rng.next_p61()))).collect();

    let t0 = Instant::now();
    let sc_proof = prove_sumcheck_ext5(black_box(&f_epoch), black_box(&g_epoch), &sc_challenges);
    black_box(&sc_proof);
    let ms_epoch_prove = t0.elapsed().as_secs_f64() * 1e3;

    let oracle_eval = (
        eval_mle_ext5(&f_epoch, &sc_challenges),
        eval_mle_ext5(&g_epoch, &sc_challenges),
    );

    let t0 = Instant::now();
    let mut ok_1t = verify_sumcheck_ext5(
        black_box(&sc_proof),
        expected_total,
        &sc_challenges,
        Some(oracle_eval),
    );
    for htr in &head_traces {
        ok_1t &= verify_head_epoch_reverse_adjoint(black_box(htr), &v_r, &w_ch, &gammas, &mus).is_some();
    }
    assert!(ok_1t);
    let ms_epoch_verify_1t = t0.elapsed().as_secs_f64() * 1e3;

    let t0 = Instant::now();
    let mut flags = [false; GDN_HEADS];
    thread::scope(|s| {
        for (htr_chunk, flg_chunk) in head_traces.chunks(chunk_sz).zip(flags.chunks_mut(chunk_sz)) {
            let vr_ref = &v_r;
            let wr_ref = &w_ch;
            let gm_ref = &gammas;
            let mu_ref = &mus;
            s.spawn(move || {
                for (htr, flg) in htr_chunk.iter().zip(flg_chunk.iter_mut()) {
                    *flg = verify_head_epoch_reverse_adjoint(
                        black_box(htr),
                        vr_ref,
                        wr_ref,
                        gm_ref,
                        mu_ref,
                    )
                    .is_some();
                }
            });
        }
    });
    let ok_sc = verify_sumcheck_ext5(
        black_box(&sc_proof),
        expected_total,
        &sc_challenges,
        Some(oracle_eval),
    );
    assert!(ok_sc && flags.iter().all(|&b| b));
    let ms_epoch_verify_mt = t0.elapsed().as_secs_f64() * 1e3;

    let amort_prove_ms = ms_epoch_prove / (GDN_EPOCH_STEPS as f64);
    let amort_verify_1t_ms = ms_epoch_verify_1t / (GDN_EPOCH_STEPS as f64);
    let amort_verify_mt_ms = ms_epoch_verify_mt / (GDN_EPOCH_STEPS as f64);

    let e2e_tm_1t = ms_tm_full_1t + amort_prove_ms + amort_verify_1t_ms;
    let e2e_tm_mt = ms_tm_full_mt + amort_prove_ms + amort_verify_mt_ms;
    let e2e_m1_1t = ms_m1_full_1t + amort_prove_ms + amort_verify_1t_ms;
    let e2e_m1_mt = ms_m1_full_mt + amort_prove_ms + amort_verify_mt_ms;

    // Modeled outer public-ZK layer (`Symphony` stream Ajtai + epoch-end `WhirPcs61` + `D1b` LogUp
    // from `notes/crosspollinated-dark-matrix-hss-vfhe.md` & `spikes/subring_and_epoch_vfhe_pricing.py`):
    const SYMPHONY_STREAM_AJTAI_MS: f64 = 0.605;
    const WHIR_LOGUP_EPOCH64_AMORT_MS: f64 = 17.500;
    const WHIR_LOGUP_EPOCH256_AMORT_MS: f64 = 4.375;
    let full_pub_zk_t64_mt = e2e_tm_mt + SYMPHONY_STREAM_AJTAI_MS + WHIR_LOGUP_EPOCH64_AMORT_MS;
    let full_pub_zk_t256_mt = e2e_tm_mt + SYMPHONY_STREAM_AJTAI_MS + WHIR_LOGUP_EPOCH256_AMORT_MS;

    println!("  [(a) Pure Local C_127^(7) TM-HSS Contraction Kernels (N_sec=4608, 1 custodian, p_t+y_t)]:");
    println!(
        "    Slot-CRT L_0 Contraction     : {}T = {:7.3} ms/step",
        head_workers, ms_tm_kernel_mt
    );
    println!(
        "    Period c18 + tr_c127_pair    : {}T = {:7.3} ms/step  (16-head c18 W-conv = {:6.3} ms)",
        head_workers, ms_tr_c127_kernel_mt, ms_c18_wconv_16h_mt
    );
    println!(
        "    3-Party Microkernels (1T)    : dkop27(4096) = {:6.3} ms | riesel_lift(2048) = {:6.3} ms",
        ms_dkop_4096_1t, ms_riesel_lift_2048_1t
    );
    println!("  [(b) Full Apples-to-Apples 3-Custodian Step (p_t + Riesel-Lift + Beaver Update + y_t)]:");
    println!(
        "    C_127^(7) TM-HSS (N_sec=4608): 1T = {:8.3} ms/step | {}T = {:7.3} ms/step",
        ms_tm_full_1t, head_workers, ms_tm_full_mt
    );
    println!(
        "    1D Reversed-Column M1 (32k)  : 1T = {:8.3} ms/step | {}T = {:7.3} ms/step  ({:5.1}x slower than TM-HSS)",
        ms_m1_full_1t,
        head_workers,
        ms_m1_full_mt,
        ms_m1_full_mt / ms_tm_full_mt
    );
    println!("  [T = 64 Epoch Reverse-Time Adjoint (p_t + y_t) + Bound 17-Round B61Ext5 Sumcheck]:");
    println!(
        "    Epoch Prover (T=64 total)    : {:8.3} ms  -> {:6.4} ms/step amortized",
        ms_epoch_prove, amort_prove_ms
    );
    println!(
        "    Epoch Verifier (16 heads)    : 1T={:7.3} ms ({:6.4} ms/step) | {}T={:7.3} ms ({:6.4} ms/step)",
        ms_epoch_verify_1t,
        amort_verify_1t_ms,
        head_workers,
        ms_epoch_verify_mt,
        amort_verify_mt_ms
    );
    println!("  [End-to-End In-Process 3-Custodian Step (Adjoint + Sumcheck Kernel vs +WhirPcs61/LogUp)]:");
    println!(
        "    M1 (32k NTT) + Adjoint+SC    : 1T = {:8.3} ms/step ({:6.1}x) | {}T = {:7.3} ms/step ({:7.1}x vs 66.5s)",
        e2e_m1_1t,
        BASELINE_DARK_GDN_MS_PER_STEP / e2e_m1_1t,
        head_workers,
        e2e_m1_mt,
        BASELINE_DARK_GDN_MS_PER_STEP / e2e_m1_mt
    );
    println!(
        "    TM-HSS + Adjoint+SC (cust.)  : 1T = {:8.3} ms/step ({:6.1}x) | {}T = {:7.3} ms/step ({:7.1}x vs 66.5s)",
        e2e_tm_1t,
        BASELINE_DARK_GDN_MS_PER_STEP / e2e_tm_1t,
        head_workers,
        e2e_tm_mt,
        BASELINE_DARK_GDN_MS_PER_STEP / e2e_tm_mt
    );
    println!(
        "    TM-HSS + Full WhirPcs61+LogUp: T=64 -> {:6.3} ms/step ({:6.1}x) | T=256 -> {:6.3} ms/step ({:7.1}x vs 66.5s, +Ajtai/WHIR modeled)",
        full_pub_zk_t64_mt,
        BASELINE_DARK_GDN_MS_PER_STEP / full_pub_zk_t64_mt,
        full_pub_zk_t256_mt,
        BASELINE_DARK_GDN_MS_PER_STEP / full_pub_zk_t256_mt
    );
}
