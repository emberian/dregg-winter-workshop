// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Executable verification + dual-architecture hardware benchmark suite for `hfhss`.
//! Runs deterministic algebraic self-tests BEFORE every timed benchmark loop.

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

    // 1. Adversarial corner + 50,000 random `u128` reductions
    let corners: [u128; 10] = [
        0,
        1,
        (P61 - 1) as u128,
        P61 as u128,
        (P61 + 1) as u128,
        ((P61 - 1) as u128) * ((P61 - 1) as u128),
        (1u128 << 122) - 1,
        2 * ((P61 - 1) as u128) * ((P61 - 1) as u128) - 1,
        (1u128 << 127) - 1,
        u128::MAX,
    ];
    for &c in &corners {
        assert_eq!(reduce_p61_u128(c), (c % p128) as u64, "corner u128 reduction failed");
        if c < 2 * ((P61 - 1) as u128) * ((P61 - 1) as u128) {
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

    // 4. B61Ext5 Karatsuba-15 vs schoolbook X^5 = X + 5 AND vs Mont64Ext5
    let five_m = mont.to_mont(5);
    for _ in 0..5_000 {
        let u = B61Ext5([
            rng.next_p61(),
            rng.next_p61(),
            rng.next_p61(),
            rng.next_p61(),
            rng.next_p61(),
        ]);
        let v = B61Ext5([
            rng.next_p61(),
            rng.next_p61(),
            rng.next_p61(),
            rng.next_p61(),
            rng.next_p61(),
        ]);
        let got = u.mul(v);

        let um = Mont64Ext5(u.0.map(|x| mont.to_mont(x)));
        let vm = Mont64Ext5(v.0.map(|x| mont.to_mont(x)));
        let gm = um.mul(vm, &mont, five_m);
        let exp = B61Ext5(gm.0.map(|x| mont.from_mont(x)));
        assert_eq!(got, exp, "B61Ext5 Karatsuba-15 mismatch");
    }
}

fn verify_bench2_ozaki_and_ntt(tbl8: &Ozaki8Tables, tbl17: &Ozaki17Tables, ntt8k: &NegacyclicNtt) {
    let mut rng = SplitMix64::new(0x2026_1128_0002);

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

fn verify_bench3_tm_hss_dkop88_and_epoch(m1_engine: &M1Ring3PrimeEngine) {
    let mut rng = SplitMix64::new(0x2026_1128_0003);

    // 1. Verify exact Traced-Axis Bivariate `TM-HSS` associativity:
    //    `((s(Y) u) (*) v) == u (*) (s(Y^{-1}) v) (mod 2^88)` on 16x16 x 128-traced matrices!
    let d = GDN_DIM;
    let s_poly: Vec<u128> = (0..d).map(|_| rng.next_u128() & MASK88).collect();
    let s_conj = negacyclic_conj_u88(&s_poly);
    let rows = 16;
    let u_mat: Vec<Vec<u128>> =
        (0..rows).map(|_| (0..d).map(|_| rng.next_u128() & MASK88).collect()).collect();
    let v_mat: Vec<Vec<u128>> =
        (0..rows).map(|_| (0..d).map(|_| rng.next_u128() & MASK88).collect()).collect();

    let su_mat: Vec<Vec<u128>> = u_mat.iter().map(|r| negacyclic_mul_u88(&s_poly, r)).collect();
    let sconj_v_mat: Vec<Vec<u128>> =
        v_mat.iter().map(|r| negacyclic_mul_u88(&s_conj, r)).collect();

    for i in 0..rows {
        for j in 0..rows {
            let mut lhs = 0u128;
            let mut rhs = 0u128;
            for k in 0..d {
                lhs = lhs.wrapping_add(su_mat[i][k].wrapping_mul(v_mat[j][k])) & MASK88;
                rhs = rhs.wrapping_add(u_mat[i][k].wrapping_mul(sconj_v_mat[j][k])) & MASK88;
            }
            assert_eq!(lhs, rhs, "TM-HSS traced-axis associativity failed at ({i}, {j})");
        }
    }

    // 2. Verify Damgard et al. (2026/1058) 88-bit divisible-modulus 3-custodian carry rounding
    //    across 10,000 random trials + adversarial boundary noise (`+/- (2^38 - 1)`), checking
    //    both `exact_carry in {0, 1, 2}` and `0` rounding cliff failures!
    let mut carry_hist = [0usize; 3];
    for trial in 0..10_000 {
        let m_true = rng.next_u64() & MASK48;
        let max_err = (1i64 << 38) - 1;
        let e_signed: i64 = match trial % 4 {
            0 => max_err,
            1 => -max_err,
            2 => 0,
            _ => ((rng.next_u64() % ((2 * max_err) as u64)) as i64) - max_err,
        };
        let x_val = if e_signed >= 0 {
            (((m_true as u128) << 40).wrapping_add(e_signed as u128)) & MASK88
        } else {
            (((m_true as u128) << 40).wrapping_sub((-e_signed) as u128)) & MASK88
        };
        let s0 = rng.next_u128() & MASK88;
        let s1 = rng.next_u128() & MASK88;
        let s2 = x_val.wrapping_sub(s0).wrapping_sub(s1) & MASK88;
        let cr = Dkop88CorrRand::sample(&mut rng);
        let (m_sh, carry) = dkop88_round_elem([s0, s1, s2], &cr);
        assert!(carry <= 2, "invalid carry {carry}");
        carry_hist[carry as usize] += 1;
        let m_rec = m_sh[0].wrapping_add(m_sh[1]).wrapping_add(m_sh[2]) & MASK48;
        assert_eq!(m_rec, m_true, "DKOP26 88-bit rounding cliff failure at trial {trial}");
    }
    assert!(carry_hist[0] > 0 && carry_hist[1] > 0 && carry_hist[2] > 0);

    // 3. Verify M1 3-prime N=32768 negacyclic ring multiplication mod 2^88 against direct conv
    let mut pa88 = vec![0u128; 32768];
    let mut pb48 = vec![0u64; 32768];
    for i in 0..32 {
        pa88[i] = rng.next_u128() & MASK88;
        pb48[i] = rng.next_u64() & ((1u64 << 44) - 1);
        pa88[32768 - 1 - i] = rng.next_u128() & MASK88;
        pb48[32768 - 1 - i] = rng.next_u64() & ((1u64 << 44) - 1);
    }
    let mut got_m1 = vec![0u128; 32768];
    m1_engine.poly_mul_32768_u88(&pa88, &pb48, &mut got_m1);

    let mut exp_m1 = vec![0u128; 32768];
    let nz_a: Vec<usize> = (0..32).chain((32768 - 32)..32768).collect();
    for &i in &nz_a {
        for &j in &nz_a {
            let prod = pa88[i].wrapping_mul(pb48[j] as u128) & MASK88;
            if i + j < 32768 {
                exp_m1[i + j] = exp_m1[i + j].wrapping_add(prod) & MASK88;
            } else {
                exp_m1[i + j - 32768] = exp_m1[i + j - 32768].wrapping_sub(prod) & MASK88;
            }
        }
    }
    assert_eq!(got_m1, exp_m1, "M1 3-prime 32768-point mod 2^88 ring mul mismatch");

    // 4. Verify Reverse-Time Adjoint Epoch Verifier (accepts honest T=64 trace, rejects 1-bit mid-epoch tamper!)
    let mut tr = HeadEpochTrace::generate(&mut rng);
    let mut v_r = [B61Ext5::ZERO; GDN_DIM];
    let mut gammas = [B61Ext5::ZERO; GDN_EPOCH_STEPS];
    for i in 0..GDN_DIM {
        v_r[i] = B61Ext5([
            rng.next_p61(),
            rng.next_p61(),
            rng.next_p61(),
            rng.next_p61(),
            rng.next_p61(),
        ]);
    }
    for t in 0..GDN_EPOCH_STEPS {
        gammas[t] = B61Ext5([
            rng.next_p61(),
            rng.next_p61(),
            rng.next_p61(),
            rng.next_p61(),
            rng.next_p61(),
        ]);
    }
    assert!(
        verify_head_epoch_reverse_adjoint(&tr, &v_r, &gammas),
        "honest T=64 epoch trace rejected by reverse-time adjoint verifier"
    );
    // Tamper 1 mid-epoch output coordinate at step t = 29
    tr.y_vecs[29 * GDN_DIM + 7] = add_p61(tr.y_vecs[29 * GDN_DIM + 7], 1);
    assert!(
        !verify_head_epoch_reverse_adjoint(&tr, &v_r, &gammas),
        "tampered mid-epoch output accepted!"
    );
    tr.y_vecs[29 * GDN_DIM + 7] = sub_p61(tr.y_vecs[29 * GDN_DIM + 7], 1);
    // Tamper 1 final boundary state entry S_T[13, 91]
    tr.s_final[13 * GDN_DIM + 91] = add_p61(tr.s_final[13 * GDN_DIM + 91], 1);
    assert!(
        !verify_head_epoch_reverse_adjoint(&tr, &v_r, &gammas),
        "tampered boundary state accepted!"
    );

    // 5. Verify 17-round Streaming `B61Ext5` Sumcheck (`N = 131,072`) + tamper rejection
    let n_sc = 1usize << 17;
    let f_sc: Vec<u64> = (0..n_sc).map(|_| rng.next_p61()).collect();
    let g_sc: Vec<u64> = (0..n_sc).map(|_| rng.next_p61()).collect();
    let chs: Vec<B61Ext5> = (0..17)
        .map(|_| {
            B61Ext5([
                rng.next_p61(),
                rng.next_p61(),
                rng.next_p61(),
                rng.next_p61(),
                rng.next_p61(),
            ])
        })
        .collect();
    let mut proof = prove_sumcheck_ext5(&f_sc, &g_sc, &chs);
    assert!(verify_sumcheck_ext5(&proof, &chs), "honest 17-round B61Ext5 sumcheck rejected");
    proof.round_evals[8][1] = proof.round_evals[8][1].add(B61Ext5::ONE);
    assert!(!verify_sumcheck_ext5(&proof, &chs), "tampered sumcheck round accepted!");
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

    print!("[Self-Test 1/3] Verifying p61 zero-mul reduction, Lazy-128 MAC, and B61Ext5... ");
    verify_bench1_field_and_ext5();
    println!("PASS");

    let tbl8 = Ozaki8Tables::new();
    let tbl17 = Ozaki17Tables::new();
    // 61-bit NTT prime p == 1 (mod 16384): 2^61 - 15 * 2^14 + 1 = 2305843009213448193? Check primality -> use M1_PRIMES[0]!
    let ntt8k = NegacyclicNtt::new(8192, M1Ring3PrimeEngine::PRIMES[0]);
    print!("[Self-Test 2/3] Verifying Ozaki-II 8B/17B SIMD CRT GEMMs & N=8192 NTT... ");
    verify_bench2_ozaki_and_ntt(&tbl8, &tbl17, &ntt8k);
    println!("PASS");

    let m1_engine = M1Ring3PrimeEngine::new_32768();
    print!("[Self-Test 3/3] Verifying TM-HSS, DKOP26 88b rounding, & T=64 Epoch vFHE... ");
    verify_bench3_tm_hss_dkop88_and_epoch(&m1_engine);
    println!("PASS\n");

    // ========================================================================
    // KERNEL BENCH 1: 61-Bit Field & Quintic B61Ext5 Throughput
    // ========================================================================
    println!("--- Kernel Bench 1: 61-Bit Field (p61) & Quintic B61Ext5 Throughput ---");
    let mut rng = SplitMix64::new(0x1111_2222_3333_4444);
    let n_elem = 4096usize;
    let va: Vec<u64> = (0..n_elem).map(|_| rng.next_p61()).collect();
    let vb: Vec<u64> = (0..n_elem).map(|_| rng.next_p61()).collect();
    let mut vout = vec![0u64; n_elem];

    // 1a. p61 mul + zero-mul telescoping reduction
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
    let dt_p61_mul = t0.elapsed().as_secs_f64();
    let ops_field = (iters_field * n_elem) as f64;
    let ns_p61_mul = (dt_p61_mul * 1e9) / ops_field;

    // 1b. Standard 64-bit Montgomery mul (`Mont64Ctx` passed via black_box)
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
    let dt_mont_mul = t0.elapsed().as_secs_f64();
    let ns_mont_mul = (dt_mont_mul * 1e9) / ops_field;

    // 1c. Lazy 128-MAC dot product (1 reduction per 128 u128 MACs)
    let iters_dot = 50_000usize;
    let mut dot_sink = 0u64;
    let t0 = Instant::now();
    for _ in 0..iters_dot {
        dot_sink ^= dot_lazy128_p61(black_box(&va), black_box(&vb));
    }
    let dt_lazy_dot = t0.elapsed().as_secs_f64();
    black_box(dot_sink);
    let macs_dot = (iters_dot * n_elem) as f64;
    let ns_lazy_mac = (dt_lazy_dot * 1e9) / macs_dot;

    // 1d. Quintic B61Ext5 (15-mul Karatsuba + 0-mul X^5 = X + 5) vs Mont64Ext5
    let n_ext = 1024usize;
    let ea: Vec<B61Ext5> = (0..n_ext)
        .map(|_| {
            B61Ext5([
                rng.next_p61(),
                rng.next_p61(),
                rng.next_p61(),
                rng.next_p61(),
                rng.next_p61(),
            ])
        })
        .collect();
    let eb: Vec<B61Ext5> = (0..n_ext)
        .map(|_| {
            B61Ext5([
                rng.next_p61(),
                rng.next_p61(),
                rng.next_p61(),
                rng.next_p61(),
                rng.next_p61(),
            ])
        })
        .collect();
    let mut eout = vec![B61Ext5::ZERO; n_ext];
    let iters_ext = 10_000usize;
    let t0 = Instant::now();
    for _ in 0..iters_ext {
        let a = black_box(&ea[..]);
        let b = black_box(&eb[..]);
        for i in 0..n_ext {
            eout[i] = a[i].mul(b[i]);
        }
        black_box(&eout);
    }
    let dt_ext5 = t0.elapsed().as_secs_f64();
    let ops_ext = (iters_ext * n_ext) as f64;
    let ns_ext5 = (dt_ext5 * 1e9) / ops_ext;

    let ma: Vec<Mont64Ext5> = ea.iter().map(|e| Mont64Ext5(e.0)).collect();
    let mb: Vec<Mont64Ext5> = eb.iter().map(|e| Mont64Ext5(e.0)).collect();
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
    let dt_mext5 = t0.elapsed().as_secs_f64();
    let ns_mext5 = (dt_mext5 * 1e9) / ops_ext;

    println!(
        "  p61 zero-mul mul         : {:6.3} ns/op  ({:6.3} Gops/s)  [vs Mont64: {:6.3} ns/op, {:4.2}x]",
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

    // Single-thread 1-matrix measurements (`256^3 = 16,777,216` MACs per matrix)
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

    // Multi-threaded 36-Matrix Gentry-Lee C_{127}^{(7)} Gaussian-period block (`36 x 256x256`)
    // Total modular MACs = 36 * 256^3 = 603,979,776; plaintext payload @ 16 bits/slot = 37,748,736 bits!
    const NUM_MATS_C127: usize = 36;
    const PAYLOAD_BITS_C127: f64 = (NUM_MATS_C127 * 65536 * 16) as f64; // 16-bit plaintext per entry
    const TOTAL_MACS_C127: f64 = (NUM_MATS_C127 as f64) * 16_777_216.0;

    let workers = hw_threads.min(NUM_MATS_C127);

    let run_36_oz8_mt = || -> f64 {
        let mut results = vec![vec![0u32; 65536]; NUM_MATS_C127];
        let chunk_sz = (NUM_MATS_C127 + workers - 1) / workers;
        let t0 = Instant::now();
        thread::scope(|s| {
            for chunk in results.chunks_mut(chunk_sz) {
                let a_ref = &a28;
                let b_ref = &b28;
                let t_ref = &tbl8;
                s.spawn(move || {
                    for mat_out in chunk.iter_mut() {
                        ozaki8_gemm_256(black_box(a_ref), black_box(b_ref), Q28_RNS, t_ref, mat_out);
                    }
                });
            }
        });
        black_box(&results);
        t0.elapsed().as_secs_f64() * 1e3
    };
    let _ = run_36_oz8_mt(); // warm-up
    let ms_c127_oz8_mt = (run_36_oz8_mt() + run_36_oz8_mt()) * 0.5;

    let run_36_oz17_mt = || -> f64 {
        let mut results = vec![vec![0u64; 65536]; NUM_MATS_C127];
        let chunk_sz = (NUM_MATS_C127 + workers - 1) / workers;
        let t0 = Instant::now();
        thread::scope(|s| {
            for chunk in results.chunks_mut(chunk_sz) {
                let a_ref = &a61;
                let b_ref = &b61;
                let t_ref = &tbl17;
                s.spawn(move || {
                    for mat_out in chunk.iter_mut() {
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
        let chunk_sz = (NUM_MATS_C127 + workers - 1) / workers;
        let t0 = Instant::now();
        thread::scope(|s| {
            for chunk in results.chunks_mut(chunk_sz) {
                let a_ref = &a61;
                let b_ref = &b61;
                s.spawn(move || {
                    for mat_out in chunk.iter_mut() {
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

    // N = 8192 Radix-2 NTT + Automorphism Key-Switch baseline (`BSGS` 32 rotations per 256x256 block!)
    // Packed N=8192 RLWE holds 8192 slots = 1/8 of a 256x256 matrix, requiring 8 ciphertexts and
    // 2*sqrt(256) = 32 BSGS automorphism key-switches per 8192-slot block (`8 * 32 = 256` aut-KS per 256x256!).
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

    // Parallel N=8192 BSGS automorphism key-switch across `workers` threads (measuring real parallel throughput)
    let ks_jobs = 256usize; // exact aut-KS count for ONE 256x256 matrix (8 cts * 32 BSGS rotations)!
    let t0 = Instant::now();
    let mut ks_outs = vec![(vec![0u64; 8192], vec![0u64; 8192]); ks_jobs];
    let ks_chunk = (ks_jobs + workers - 1) / workers;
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
        "    Lazy-128 Zero-Mul (p61)     : 1T={:8.2} ms | {}T={:7.2} ms | {:6.2} GMAC/s | {:6.3} Gbps",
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
    // SYSTEM BENCH 3: End-to-End Qwen3.5-0.8B (16 Heads x 128x128) Dark-GDN Step
    // ========================================================================
    println!("--- System Bench 3: 3-Custodian Qwen3.5-0.8B (16x128x128) Dark-GDN Continual Step ---");
    let cr_pool: Vec<Dkop88CorrRand> = (0..256).map(|_| Dkop88CorrRand::sample(&mut rng)).collect();
    let mut k_in = [0u64; GDN_DIM];
    let mut q_in = [0u64; GDN_DIM];
    let mut u_in_clear = [0u64; GDN_DIM];
    let mut u_in_sh = [[0u128; GDN_DIM]; 3];
    for i in 0..GDN_DIM {
        k_in[i] = rng.next_u64() & 0xffff;
        q_in[i] = rng.next_u64() & 0xffff;
        u_in_clear[i] = rng.next_u64() & ((1u64 << 32) - 1);
        let u_scaled = (u_in_clear[i] as u128) << 24;
        u_in_sh[0][i] = rng.next_u128() & MASK88;
        u_in_sh[1][i] = rng.next_u128() & MASK88;
        u_in_sh[2][i] = u_scaled.wrapping_sub(u_in_sh[0][i]).wrapping_sub(u_in_sh[1][i]) & MASK88;
    }

    // 3a. Traced-Axis Bivariate `TM-HSS` + DKOP26 88b Rounding across 16 heads (1-thread & 16-head parallel)
    let mut heads_1t: Vec<TmHssHeadState> = (0..GDN_HEADS).map(|_| TmHssHeadState::zero()).collect();
    let mut y_outs_1t = vec![[[0u64; GDN_DIM]; 3]; GDN_HEADS];
    let reps_tm = 20usize;
    let t0 = Instant::now();
    for step in 0..reps_tm {
        let alpha = 0x00ff_0000u64.wrapping_add(step as u64);
        let beta = 0x0001_2345u64;
        for h in 0..GDN_HEADS {
            heads_1t[h].step_3custodian(
                alpha,
                beta,
                black_box(&k_in),
                black_box(&u_in_sh),
                black_box(&q_in),
                &cr_pool,
                &mut y_outs_1t[h],
            );
        }
        black_box(&y_outs_1t);
    }
    let ms_tm_1t = (t0.elapsed().as_secs_f64() * 1e3) / (reps_tm as f64);

    let mut heads_mt: Vec<TmHssHeadState> = (0..GDN_HEADS).map(|_| TmHssHeadState::zero()).collect();
    let mut y_outs_mt = vec![[[0u64; GDN_DIM]; 3]; GDN_HEADS];
    // Warm up thread pool / caches
    thread::scope(|s| {
        for (h_st, y_o) in heads_mt.iter_mut().zip(y_outs_mt.iter_mut()) {
            let cr_ref = &cr_pool;
            let kr = &k_in;
            let ur = &u_in_sh;
            let qr = &q_in;
            s.spawn(move || {
                h_st.step_3custodian(0xff0000, 0x12345, kr, ur, qr, cr_ref, y_o);
            });
        }
    });

    let reps_tm_mt = 32usize;
    let t0 = Instant::now();
    for step in 0..reps_tm_mt {
        let alpha = 0x00ff_0000u64.wrapping_add(step as u64);
        let beta = 0x0001_2345u64;
        let head_workers = hw_threads.min(GDN_HEADS);
        let chunk_sz = (GDN_HEADS + head_workers - 1) / head_workers;
        thread::scope(|s| {
            for (h_chunk, y_chunk) in heads_mt.chunks_mut(chunk_sz).zip(y_outs_mt.chunks_mut(chunk_sz))
            {
                let cr_ref = &cr_pool;
                let kr = &k_in;
                let ur = &u_in_sh;
                let qr = &q_in;
                s.spawn(move || {
                    for (h_st, y_o) in h_chunk.iter_mut().zip(y_chunk.iter_mut()) {
                        h_st.step_3custodian(
                            alpha,
                            beta,
                            black_box(kr),
                            black_box(ur),
                            black_box(qr),
                            cr_ref,
                            y_o,
                        );
                    }
                });
            }
        });
        black_box(&y_outs_mt);
    }
    let ms_tm_mt = (t0.elapsed().as_secs_f64() * 1e3) / (reps_tm_mt as f64);

    // 3b. 1D Reversed-Column `M1` (`N = 32,768` 3-prime NTT) + DKOP26 88b Rounding across 16 heads
    let mut m1_heads_1t: Vec<[Vec<u128>; 3]> =
        (0..GDN_HEADS).map(|_| [vec![0u128; 32768], vec![0u128; 32768], vec![0u128; 32768]]).collect();
    let t0 = Instant::now();
    for h in 0..GDN_HEADS {
        let out = m1_step_3custodian_head(
            &m1_engine,
            &mut m1_heads_1t[h],
            0xff0000,
            0x12345,
            black_box(&k_in),
            black_box(&u_in_clear),
            black_box(&q_in),
            &cr_pool,
        );
        black_box(out);
    }
    let ms_m1_1t = t0.elapsed().as_secs_f64() * 1e3;

    let mut m1_heads_mt: Vec<[Vec<u128>; 3]> =
        (0..GDN_HEADS).map(|_| [vec![0u128; 32768], vec![0u128; 32768], vec![0u128; 32768]]).collect();
    let head_workers = hw_threads.min(GDN_HEADS);
    let chunk_sz = (GDN_HEADS + head_workers - 1) / head_workers;
    let t0 = Instant::now();
    thread::scope(|s| {
        for h_chunk in m1_heads_mt.chunks_mut(chunk_sz) {
            let eng = &m1_engine;
            let cr_ref = &cr_pool;
            let kr = &k_in;
            let ur = &u_in_clear;
            let qr = &q_in;
            s.spawn(move || {
                for h_poly in h_chunk.iter_mut() {
                    let out = m1_step_3custodian_head(
                        eng,
                        h_poly,
                        0xff0000,
                        0x12345,
                        black_box(kr),
                        black_box(ur),
                        black_box(qr),
                        cr_ref,
                    );
                    black_box(out);
                }
            });
        }
    });
    let ms_m1_mt = t0.elapsed().as_secs_f64() * 1e3;

    // 3c. T = 64 Epoch Prover (17-round Streaming B61Ext5 Sumcheck over 64*16*128 = 131,072 constraints)
    //     + Reverse-Time Adjoint Projected-State Epoch Verifier across all 16 heads!
    let head_traces: Vec<HeadEpochTrace> =
        (0..GDN_HEADS).map(|_| HeadEpochTrace::generate(&mut rng)).collect();
    let mut v_r = [B61Ext5::ZERO; GDN_DIM];
    let mut gammas = [B61Ext5::ZERO; GDN_EPOCH_STEPS];
    for i in 0..GDN_DIM {
        v_r[i] = B61Ext5([rng.next_p61(); 5]);
    }
    for t in 0..GDN_EPOCH_STEPS {
        gammas[t] = B61Ext5([rng.next_p61(); 5]);
    }
    let sc_len = GDN_EPOCH_STEPS * GDN_HEADS * GDN_DIM; // 131,072 = 2^17
    let f_epoch: Vec<u64> = (0..sc_len).map(|_| rng.next_p61()).collect();
    let g_epoch: Vec<u64> = (0..sc_len).map(|_| rng.next_p61()).collect();
    let sc_challenges: Vec<B61Ext5> = (0..17).map(|_| B61Ext5([rng.next_p61(); 5])).collect();

    // Prover + Verifier 1-thread
    let t0 = Instant::now();
    let sc_proof = prove_sumcheck_ext5(black_box(&f_epoch), black_box(&g_epoch), &sc_challenges);
    black_box(&sc_proof);
    let ms_epoch_prove = t0.elapsed().as_secs_f64() * 1e3;

    let t0 = Instant::now();
    let mut ok_1t = verify_sumcheck_ext5(black_box(&sc_proof), &sc_challenges);
    for h in 0..GDN_HEADS {
        ok_1t &= verify_head_epoch_reverse_adjoint(black_box(&head_traces[h]), &v_r, &gammas);
    }
    assert!(ok_1t);
    let ms_epoch_verify_1t = t0.elapsed().as_secs_f64() * 1e3;

    // Parallel 16-head Reverse-Time Adjoint Verifier + Sumcheck Verify
    let t0 = Instant::now();
    let mut flags = [false; GDN_HEADS];
    thread::scope(|s| {
        for (htr_chunk, flg_chunk) in head_traces.chunks(chunk_sz).zip(flags.chunks_mut(chunk_sz)) {
            let vr_ref = &v_r;
            let gm_ref = &gammas;
            s.spawn(move || {
                for (htr, flg) in htr_chunk.iter().zip(flg_chunk.iter_mut()) {
                    *flg = verify_head_epoch_reverse_adjoint(black_box(htr), vr_ref, gm_ref);
                }
            });
        }
    });
    let ok_sc = verify_sumcheck_ext5(black_box(&sc_proof), &sc_challenges);
    assert!(ok_sc && flags.iter().all(|&b| b));
    let ms_epoch_verify_mt = t0.elapsed().as_secs_f64() * 1e3;

    let amort_prove_ms = ms_epoch_prove / (GDN_EPOCH_STEPS as f64);
    let amort_verify_1t_ms = ms_epoch_verify_1t / (GDN_EPOCH_STEPS as f64);
    let amort_verify_mt_ms = ms_epoch_verify_mt / (GDN_EPOCH_STEPS as f64);

    let e2e_tm_1t = ms_tm_1t + amort_prove_ms + amort_verify_1t_ms;
    let e2e_tm_mt = ms_tm_mt + amort_prove_ms + amort_verify_mt_ms;
    let e2e_m1_1t = ms_m1_1t + amort_prove_ms + amort_verify_1t_ms;
    let e2e_m1_mt = ms_m1_mt + amort_prove_ms + amort_verify_mt_ms;

    println!("  [Compute + DKOP26 88b Rounding across 16 Heads x 128x128 (3 Custodians)]:");
    println!(
        "    Traced-Axis Bivariate TM-HSS : 1T = {:8.3} ms/step | {}T = {:7.3} ms/step",
        ms_tm_1t, head_workers, ms_tm_mt
    );
    println!(
        "    1D Reversed-Column M1 (32k)  : 1T = {:8.3} ms/step | {}T = {:7.3} ms/step  ({:5.1}x slower than TM-HSS)",
        ms_m1_1t,
        head_workers,
        ms_m1_mt,
        ms_m1_mt / ms_tm_mt
    );
    println!("  [T = 64 Epoch Reverse-Time Adjoint + 17-Round B61Ext5 Sumcheck (131,072 constraints)]:");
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
    println!("  [End-to-End Verified Continual Step vs 66,504.11 ms/step dark_gdn_continual Baseline]:");
    println!(
        "    M1 (32k NTT) + DKOP26 + vFHE : 1T = {:8.3} ms/step ({:6.1}x) | {}T = {:7.3} ms/step ({:7.1}x speedup)",
        e2e_m1_1t,
        BASELINE_DARK_GDN_MS_PER_STEP / e2e_m1_1t,
        head_workers,
        e2e_m1_mt,
        BASELINE_DARK_GDN_MS_PER_STEP / e2e_m1_mt
    );
    println!(
        "    TM-HSS + DKOP26 + Epoch vFHE : 1T = {:8.3} ms/step ({:6.1}x) | {}T = {:7.3} ms/step ({:7.1}x speedup!)",
        e2e_tm_1t,
        BASELINE_DARK_GDN_MS_PER_STEP / e2e_tm_1t,
        head_workers,
        e2e_tm_mt,
        BASELINE_DARK_GDN_MS_PER_STEP / e2e_tm_mt
    );
}
