//! Differential bit-exactness & live GPU benchmarks for:
//! 1. `turboshake_pow_grind.comp` (TurboSHAKE256 Duplex Fiat-Shamir PoW grinding, `bits = 0..=22`),
//! 2. `gf64_panel_elim.comp` (`GF(2^64)` blocked carryless row-XOR panel elimination & `UniformPlan`),
//! 3. `pointer_link_row.comp` (`PointerLinkCo` Gruen row sumcheck + multi-table folding).
//!
//! Without a GPU every test fails; with `DSIG_VULKAN_ALLOW_SKIP` set it says so and returns.

use std::rc::Rc;
use std::time::Instant;

use dsig_binfield::ext::weighted_pair_products_01inf;
use dsig_binfield::pcs::uniform::UniformPlan;
use dsig_binfield::pcs::{BinTarget, with_binpcs_accelerator};
use dsig_binfield::poly::eq_table;
use dsig_binfield::{BinExt, BinTranscript, GF2_64};
use dsig_field::duplex::{Duplex, with_pow_accelerator};
use dsig_field::poly::fold;
use dsig_field::rng::SplitMix64;
use dsig_field::Field;
use dsig_vulkan::binpcs::GpuBinPcsAccelerator;
use dsig_vulkan::pointer_link::GpuPointerLinkRowSumcheck;
use dsig_vulkan::Device;

fn gpu(test: &str) -> Option<Rc<Device>> {
    match Device::open() {
        Ok(d) => {
            assert!(d.info().has_subgroup_size_control_32, "{test}: requires subgroup size 32");
            eprintln!("{test}: running on {} (Vulkan {:?})", d.info().name, d.info().api_version);
            Some(Rc::new(d))
        }
        Err(e) => {
            assert!(
                std::env::var_os("DSIG_VULKAN_ALLOW_SKIP").is_some(),
                "{test}: no Vulkan GPU (DSIG_VULKAN_ALLOW_SKIP=1 passes over it): {e}"
            );
            eprintln!("{test}: skipped: no Vulkan device ({e})");
            None
        }
    }
}

fn rand_ext(rng: &mut SplitMix64) -> BinExt {
    BinExt(core::array::from_fn(|_| GF2_64(rng.next_u64())))
}

fn cpu_gf64_rank(data: &[GF2_64], rows: usize, cols: usize, n: usize) -> usize {
    let mut mat = data.to_vec();
    let mut r = 0usize;
    for c in 0..n {
        if r == rows {
            break;
        }
        let Some(p) = (r..rows).find(|&i| mat[i * cols + c] != GF2_64::ZERO) else {
            continue;
        };
        if p != r {
            for j in c..cols {
                mat.swap(r * cols + j, p * cols + j);
            }
        }
        let inv = mat[r * cols + c].inverse();
        for j in c..cols {
            mat[r * cols + j] = mat[r * cols + j] * inv;
        }
        for i in r + 1..rows {
            let f = mat[i * cols + c];
            if f != GF2_64::ZERO {
                for j in c..cols {
                    let pv = mat[r * cols + j];
                    mat[i * cols + j] ^= f * pv;
                }
            }
        }
        r += 1;
    }
    r
}

#[test]
fn turboshake_pow_grind_matches_cpu_exact_lowest_nonce_and_benchmarks() {
    let Some(dev) = gpu("turboshake_pow_grind") else { return };
    let accel = Rc::new(GpuBinPcsAccelerator::new(dev.clone()).unwrap());

    // 1. Exact canonical lowest nonce across all duplex pending alignments (0..=16) and squeezing.
    let mut rng = SplitMix64::new(0x504F_5731);
    for (idx, pending_words) in [0usize, 1, 5, 15, 16, 17, 31].into_iter().enumerate() {
        let mut d = Duplex::new();
        for _ in 0..pending_words {
            d.absorb(rng.next_u64());
        }
        if idx % 2 == 1 {
            let _ = d.draw();
        }
        for bits in [0u32, 1, 8, 12, 16, 18] {
            let cpu = d.find_pow_nonce(bits, Some(1));
            let (base, k) = d.pow_base();
            let (gpu_n, _ms) = dev.keccak_pow_grind(&base, k, 12, bits).expect("gpu pow");
            assert_eq!(gpu_n, cpu, "PoW mismatch at pending={pending_words} bits={bits}");
            if bits > 0 {
                let mut check = d.clone();
                assert!(check.check_pow(gpu_n, bits), "GPU nonce failed check_pow");
            }
        }
    }

    // The Keccak-256 chain's grind at every position of the nonce in a rate block, the last of which
    // is followed by a block of padding: the CPU's nonce, on the device.
    for pending in 0..19usize {
        let mut t = BinTranscript::new_evm(b"pow");
        t.absorb_words(b"m", &(0..pending).map(|_| rng.next_u64()).collect::<Vec<_>>());
        if pending % 5 == 4 {
            let _ = t.draw_word();
        }
        for bits in [1u32, 9, 17] {
            let cpu = t.find_pow_nonce(b"nonce", bits, Some(1));
            let before = accel.stats().pow_grinds;
            let gpu_n = with_pow_accelerator(accel.clone(), || t.find_pow_nonce(b"nonce", bits, None));
            assert_eq!(accel.stats().pow_grinds, before + 1, "the grind ran on the device");
            assert_eq!(gpu_n, cpu, "chain grind at {pending} pending words, {bits} bits");
        }
    }

    // 2. Benchmark high-difficulty grinding (bits = 18, 20, 21, 22) via PowGrindAccelerator hook.
    for bits in [18u32, 20, 21, 22] {
        let mut d = Duplex::new();
        d.absorb(0xDEAD_BEEF_0000_0000 | u64::from(bits));
        d.absorb(0xCAFE_BABE_1234_5678);

        let t_cpu = Instant::now();
        let cpu = d.find_pow_nonce(bits, None);
        let cpu_ms = t_cpu.elapsed().as_secs_f64() * 1e3;

        let before = accel.stats();
        let t_gpu = Instant::now();
        let gpu_n = with_pow_accelerator(accel.clone(), || d.find_pow_nonce(bits, None));
        let gpu_ms = t_gpu.elapsed().as_secs_f64() * 1e3;
        let after = accel.stats();

        assert_eq!(gpu_n, cpu, "exact lowest nonce mismatch at pow_bits={bits}");
        assert_eq!(after.pow_grinds, before.pow_grinds + 1);
        let kern_ms = after.pow_gpu_kernel_ms - before.pow_gpu_kernel_ms;
        eprintln!(
            "[PoW grind bits={bits}] nonce={gpu_n} parity=EXACT | CPU={cpu_ms:.2} ms | GPU={gpu_ms:.2} ms (kern={kern_ms:.2} ms) | speedup={:.2}x",
            cpu_ms / gpu_ms.max(1e-6),
        );
    }
}

#[test]
fn gf64_panel_elim_matches_cpu_rank_and_uniform_plan_e2e() {
    let Some(dev) = gpu("gf64_panel_elim") else { return };
    let mut rng = SplitMix64::new(0x4746_3634);

    // 1. Edge cases: zero matrix, rank-1, zero columns, partial n < cols, rectangular.
    for &(rows, cols, n, target_rank) in &[
        (32usize, 32usize, 32usize, 0usize),
        (40, 40, 40, 1),
        (64, 96, 64, 59),
        (100, 80, 70, 65),
        (451, 420, 420, 415),
    ] {
        let mut data = vec![GF2_64::ZERO; rows * cols];
        if target_rank > 0 {
            let mut basis = vec![vec![GF2_64::ZERO; cols]; target_rank];
            for b in &mut basis {
                for x in b.iter_mut() {
                    *x = GF2_64(rng.next_u64());
                }
            }
            for r in 0..rows {
                for b in &basis {
                    let c = GF2_64(rng.next_u64());
                    for j in 0..cols {
                        data[r * cols + j] ^= c * b[j];
                    }
                }
            }
        }
        let cpu_rk = cpu_gf64_rank(&data, rows, cols, n);
        let (gpu_rk, kern_ms) = dev.gf64_forward_rank(&data, rows, cols, n).expect("gpu rank");
        assert_eq!(gpu_rk, cpu_rk, "rank mismatch on {rows}x{cols} (n={n})");
        eprintln!("[GF64 rank {rows}x{cols} n={n}] rank={gpu_rk} parity=EXACT | gpu_kern={kern_ms:.2} ms");
    }

    // 2. Benchmark multi-claim UniformPlan elimination sizes (451x420, 770x740, 1430x1400).
    for &(rows, cols) in &[(451usize, 420usize), (770, 740), (1430, 1400)] {
        let data: Vec<GF2_64> = (0..rows * cols).map(|_| GF2_64(rng.next_u64())).collect();
        let t_gpu = Instant::now();
        let (gpu_rk, kern_ms) = dev.gf64_forward_rank(&data, rows, cols, cols).expect("gpu rank");
        let gpu_ms = t_gpu.elapsed().as_secs_f64() * 1e3;
        assert_eq!(gpu_rk, cols);
        eprintln!("[GF64 elim bench {rows}x{cols}] rank={gpu_rk} | GPU={gpu_ms:.2} ms (kern={kern_ms:.2} ms)");
    }

    // 3. End-to-end UniformPlan with pow_bits=21 (bv=18 Classical128) & Qrom148 (bv=19)!
    let accel = Rc::new(GpuBinPcsAccelerator::new(dev.clone()).unwrap());
    for (label, bv, target) in [
        ("bv=18 Classical128 (pow_bits=21)", 18usize, BinTarget::Classical128),
        ("bv=19 Qrom148 (pow_bits=8)", 19usize, BinTarget::Qrom148),
        ("bv=24 Qrom148", 24usize, BinTarget::Qrom148),
    ] {
        let plan = UniformPlan::for_slab_128(bv, target).expect("uniform plan");
        let n_words = 1usize << plan.params.word_vars;
        let table: Vec<u64> = (0..n_words).map(|_| rng.next_u64()).collect();
        let z: Vec<BinExt> = (0..bv).map(|_| rand_ext(&mut rng)).collect();

        let mut u_cpu = SplitMix64::new(0xABCD_0001 ^ bv as u64);
        let t_cpu = Instant::now();
        let (cpu_com, cpu_st) = plan.commit(&table, || u_cpu.next_u64());
        let val = {
            let mut full = table.clone();
            let mut u_chk = SplitMix64::new(0xABCD_0001 ^ bv as u64);
            for (i, w) in full.iter_mut().enumerate() {
                if plan.is_uniform(i) {
                    *w = u_chk.next_u64();
                }
            }
            dsig_binfield::poly::mle_eval_bits(&full, &z)
        };
        let mut t_c = BinTranscript::new(b"gpu/uniform/parity");
        let cpu_pf = plan.open(&cpu_st, &[(z.clone(), val)], None, &mut t_c).expect("cpu open");
        let cpu_ms = t_cpu.elapsed().as_secs_f64() * 1e3;

        let mut u_gpu = SplitMix64::new(0xABCD_0001 ^ bv as u64);
        let before = accel.stats();
        let t_gpu = Instant::now();
        let (gpu_com, gpu_pf) = with_binpcs_accelerator(accel.clone(), || {
            let (c, st) = plan.commit(&table, || u_gpu.next_u64());
            let mut t_g = BinTranscript::new(b"gpu/uniform/parity");
            let pf = plan.open(&st, &[(z.clone(), val)], None, &mut t_g).expect("gpu open");
            (c, pf)
        });
        let gpu_ms = t_gpu.elapsed().as_secs_f64() * 1e3;
        let after = accel.stats();

        assert_eq!(gpu_com, cpu_com, "{label}: commitment root mismatch");
        assert_eq!(gpu_pf.to_bytes(), cpu_pf.to_bytes(), "{label}: proof bytes mismatch");
        assert!(after.gf64_rank_calls > before.gf64_rank_calls, "{label}: gf64 rank must run on GPU");
        if plan.params.pow_bits > 0 {
            assert!(after.pow_grinds > before.pow_grinds, "{label}: PoW must run on GPU");
        }
        eprintln!(
            "[UniformPlan {label}, pow_bits={}] parity=EXACT | CPU={cpu_ms:.2} ms | GPU={gpu_ms:.2} ms (pow_kern={:.2} ms, rank_kern={:.2} ms)",
            plan.params.pow_bits,
            after.pow_gpu_kernel_ms - before.pow_gpu_kernel_ms,
            after.gf64_rank_gpu_kernel_ms - before.gf64_rank_gpu_kernel_ms,
        );
    }
}

#[test]
fn pointer_link_row_sumcheck_matches_cpu_bit_for_bit() {
    let Some(dev) = gpu("pointer_link_row_sumcheck") else { return };
    let mut rng = SplitMix64::new(0x504C_524F);

    for &(vars, d, en_all_one, zero_tau_round) in &[
        (12usize, 1usize, true, false),
        (12, 1, false, true),
        (13, 2, true, false),
        (13, 2, false, false),
        (14, 3, false, true),
        (15, 3, false, false),
    ] {
        let rows = 1usize << vars;
        let mut tau: Vec<BinExt> = (0..vars).map(|_| rand_ext(&mut rng)).collect();
        if zero_tau_round {
            tau[1] = BinExt::ZERO;
        }
        let rs: Vec<BinExt> = (0..vars).map(|_| rand_ext(&mut rng)).collect();
        let v_scaled: Vec<BinExt> = (0..rows).map(|_| rand_ext(&mut rng)).collect();
        let chunks: Vec<Vec<BinExt>> = (0..d).map(|_| (0..rows).map(|_| rand_ext(&mut rng)).collect()).collect();
        let mirrors: Vec<Vec<BinExt>> = (0..d).map(|_| (0..rows).map(|_| rand_ext(&mut rng)).collect()).collect();
        let en: Vec<BinExt> = if en_all_one {
            vec![BinExt::ONE; rows]
        } else {
            (0..rows).map(|i| if i % 3 == 0 { BinExt::ZERO } else { rand_ext(&mut rng) }).collect()
        };

        // Reference CPU round evaluations across GPU-active rounds.
        let mut c_v = v_scaled.clone();
        let mut c_ch = chunks.clone();
        let mut c_mi = mirrors.clone();
        let mut c_en = en.clone();

        let t_gpu = Instant::now();
        let mut sess = GpuPointerLinkRowSumcheck::start_with_threshold(
            dev.as_ref(),
            &v_scaled,
            &chunks,
            &mirrors,
            if en_all_one { None } else { Some(&en) },
            &tau[1..],
            512,
        )
        .expect("start pointer_link_row");

        let mut round = 0usize;
        let tail = loop {
            let need_u1 = round == 0 || tau[round] == BinExt::ZERO;
            let (gpu_e, gpu_m) = sess.take_round_eval();

            // Exact CPU reference for this round.
            let pairs = c_v.len() / 2;
            let eq = eq_table(&tau[round + 1..]);
            let mut cpu_m = vec![[BinExt::ZERO; 3]; d];
            for i in 0..d {
                cpu_m[i] = weighted_pair_products_01inf(&eq, &c_ch[i], &c_mi[i]);
            }
            let q_deg = d + 1;
            let mut cpu_e = vec![BinExt::ZERO; q_deg + 1];
            for j in 0..pairs {
                let wj = eq[j];
                let (en0, en1) = if en_all_one { (BinExt::ONE, BinExt::ONE) } else { (c_en[2 * j], c_en[2 * j + 1]) };
                let (v0, v1) = (c_v[2 * j], c_v[2 * j + 1]);
                for u in 0..=q_deg {
                    if u == 1 && !need_u1 {
                        continue;
                    }
                    let nu = u as u64;
                    let eu = if u == 0 { en0 } else if u == 1 { en1 } else { en0 ^ (en0 ^ en1).mul_node(nu) };
                    let vu = if u == 0 { v0 } else if u == 1 { v1 } else { v0 ^ (v0 ^ v1).mul_node(nu) };
                    let mut prod = BinExt::ONE;
                    for i in 0..d {
                        let (c0, c1) = (c_ch[i][2 * j], c_ch[i][2 * j + 1]);
                        let cu = if u == 0 { c0 } else if u == 1 { c1 } else { c0 ^ (c0 ^ c1).mul_node(nu) };
                        prod *= cu;
                    }
                    cpu_e[u] ^= wj * (eu * (prod ^ vu));
                }
            }
            assert_eq!(gpu_m, cpu_m, "m_acc mismatch at vars={vars} d={d} round={round}");
            for u in 0..=q_deg {
                if u == 1 && !need_u1 {
                    continue;
                }
                assert_eq!(gpu_e[u], cpu_e[u], "e_acc[{u}] mismatch at vars={vars} d={d} round={round}");
            }

            let r = rs[round];
            c_v = fold(&c_v, r);
            if !en_all_one {
                c_en = fold(&c_en, r);
            }
            for ch in &mut c_ch {
                *ch = fold(ch, r);
            }
            for mi in &mut c_mi {
                *mi = fold(mi, r);
            }
            let next_tau_rest = if round + 2 <= vars { &tau[round + 2..] } else { &[] };
            let next_need_u1 = round + 1 < vars && tau[round + 1] == BinExt::ZERO;
            if let Some(tail) = sess.bind_and_advance(r, next_tau_rest, next_need_u1).expect("bind") {
                break tail;
            }
            round += 1;
        };
        let gpu_ms = t_gpu.elapsed().as_secs_f64() * 1e3;
        assert_eq!(tail.v_scaled, c_v, "tail v_scaled mismatch");
        assert_eq!(tail.chunks, c_ch, "tail chunks mismatch");
        assert_eq!(tail.mirrors, c_mi, "tail mirrors mismatch");
        if !en_all_one {
            assert_eq!(tail.en.as_ref().unwrap(), &c_en, "tail en mismatch");
        }
        let st = sess.stats();
        eprintln!(
            "[PointerLinkRow 2^{vars} d={d} en_all_one={en_all_one}] parity=EXACT | gpu_rounds={} | GPU={gpu_ms:.2} ms (kern={:.2} ms)",
            st.gpu_rounds,
            st.gpu_kernel_ms,
        );
    }
}
