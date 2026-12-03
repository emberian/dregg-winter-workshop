//! GPU vs CPU differential tests across small and multi-stage sizes. Without a Vulkan GPU every
//! test prints "skipped: no Vulkan device" and returns; with `DSIG_VULKAN_REQUIRE_GPU=1` it fails instead.

use dsig_binfield::BinTranscript;
use dsig_field::ext5::Ext5;
use dsig_field::fp::{Fp, P};
use dsig_field::keccak::State;
use dsig_field::merkle::{root_from_opening, salted_root_from_opening};
use dsig_field::poly::horner;
use dsig_field::rng::SplitMix64;
use dsig_keccak_gkr::Variant;
use dsig_lattice_pcs::params::{AkitaParams, GENERAL_LIMBS};
use dsig_lattice_pcs::ring71::{CRT71_LEN, DEG71, Ring71Acc, Ring71Coeff};
use dsig_vulkan::keccak::TraceOutputs;
use dsig_vulkan::{Device, Error, cpu, gkr};

fn gpu(test: &str) -> Option<Device> {
    match Device::open() {
        Ok(d) => {
            eprintln!("{test}: running on {} (Vulkan {:?})", d.info().name, d.info().api_version);
            Some(d)
        }
        Err(e) => {
            assert!(std::env::var_os("DSIG_VULKAN_REQUIRE_GPU").is_none(), "{test}: GPU required but unavailable: {e}");
            eprintln!("{test}: skipped: no Vulkan device ({e})");
            None
        }
    }
}

fn states(n: usize, seed: u64) -> Vec<State> {
    let mut rng = SplitMix64::new(seed);
    (0..n).map(|_| core::array::from_fn(|_| rng.next_u64())).collect()
}

#[test]
fn keccak_trace_matches_cpu_and_prover() {
    let Some(dev) = gpu("keccak_trace") else { return };
    for variant in [Variant::TurboShake12, Variant::Keccak24] {
        for n in [1usize, 2, 64, 128, 256] {
            let inp = states(n, 100 + n as u64);
            let g_both = dev.keccak_trace(variant, &inp, TraceOutputs { states: true, bitsliced: true }).unwrap();
            let g_bits = dev.keccak_trace(variant, &inp, TraceOutputs { states: false, bitsliced: true }).unwrap();
            let cpu_st = cpu::keccak_states(variant, &inp).unwrap();
            let cpu_bs = cpu::keccak_trace_bitsliced(variant, &inp).unwrap();
            assert_eq!(g_both.states, cpu_st, "{variant:?} n={n} states");
            assert_eq!(g_both.bitsliced, cpu_bs, "{variant:?} n={n} bitsliced (both)");
            assert_eq!(g_bits.bitsliced, cpu_bs, "{variant:?} n={n} bitsliced (fast z=t)");
            let mut t = BinTranscript::new(b"dsig-vulkan/diff");
            let (b, _) = dsig_keccak_gkr::prove(variant, b"stmt", &inp, &mut t);
            for i in 0..n {
                assert_eq!(b.outputs[i], g_both.states[i * (g_both.rounds + 1) + g_both.rounds]);
            }
        }
    }
    assert!(matches!(dev.keccak_trace(Variant::Keccak24, &states(3, 1), TraceOutputs { states: true, bitsliced: false }), Err(Error::Shape(_))));
    assert!(matches!(dev.keccak_trace(Variant::Keccak24Checkpointed, &states(4, 1), TraceOutputs { states: true, bitsliced: false }), Err(Error::Unsupported(_))));
}

#[test]
fn gkr_chi_round_matches_cpu_and_the_prover_message() {
    let Some(dev) = gpu("gkr_chi_round") else { return };
    for (variant, log) in [(Variant::Keccak24, 7usize), (Variant::TurboShake12, 8), (Variant::Keccak24, 6)] {
        let n = 1usize << log;
        let rounds = variant.gkr_rounds();
        let inp = states(n, 7 + log as u64);
        let t0 = BinTranscript::new(b"dsig-vulkan/gkr-diff");
        let mut tp = t0.clone();
        let (_, proof) = dsig_keccak_gkr::prove(variant, b"boundary", &inp, &mut tp);
        let mut tv = t0.clone();
        let point = gkr::initial_point(variant, log, b"boundary", &mut tv);
        let (rx, rb) = point.split_at(11);

        let resident = dev.keccak_trace_resident(variant, &inp).unwrap();
        let gpu_sums = dev.gkr_chi_round(&resident, rounds - 1, rx, rb).unwrap();
        let cpu_trace = cpu::keccak_trace_bitsliced(variant, &inp).unwrap();
        assert_eq!(dev.download_trace(&resident).unwrap(), cpu_trace);
        let cpu_sums = cpu::gkr_chi_round(&cpu_trace, n, rounds + 1, rounds - 1, rx, rb).unwrap();
        assert_eq!(gpu_sums, cpu_sums, "{variant:?} log={log}");
        assert!(gkr::check_first_round(&proof, &gpu_sums), "{variant:?} log={log}: GPU round disagrees with the prover");
        for layer in [0, rounds / 2] {
            assert_eq!(dev.gkr_chi_round(&resident, layer, rx, rb).unwrap(), cpu::gkr_chi_round(&cpu_trace, n, rounds + 1, layer, rx, rb).unwrap());
        }

        let mut bad = inp.clone();
        bad[n / 3][4] ^= 1 << 17;
        let bad_trace = dev.keccak_trace_resident(variant, &bad).unwrap();
        let bad_sums = dev.gkr_chi_round(&bad_trace, rounds - 1, rx, rb).unwrap();
        assert!(!gkr::check_first_round(&proof, &bad_sums), "{variant:?} log={log}: tampered trace accepted");
    }
    let small = dev.keccak_trace_resident(Variant::Keccak24, &states(32, 1)).unwrap();
    let pt = vec![dsig_binfield::BinExt::ONE; 16];
    assert!(matches!(dev.gkr_chi_round(&small, 0, &pt[..11], &pt[11..]), Err(Error::Shape(_))));
}

#[test]
fn merkle_tree_matches_cpu_and_openings_verify() {
    let Some(dev) = gpu("merkle") else { return };
    let mut rng = SplitMix64::new(11);
    for leaf_words in [1usize, 6, 16, 17, 20, 34, 40] {
        for leaves in [1usize, 2, 64, 1024] {
            let rows: Vec<Fp> = (0..leaves * leaf_words).map(|_| rng.fp()).collect();
            let g = dev.merkle_tree_fp(&rows, leaf_words).unwrap();
            let g_res = dev.merkle_tree_resident_fp(&rows, leaf_words).unwrap();
            let words: Vec<u64> = rows.iter().map(|f| f.value()).collect();
            let c = cpu::merkle_tree_words(&words, leaf_words).unwrap();
            assert_eq!(g.root(), c.root(), "leaf_words={leaf_words} leaves={leaves}");
            assert_eq!(g_res.root(), c.root(), "resident leaf_words={leaf_words} leaves={leaves}");
            for j in 0..leaves {
                assert_eq!(g.nodes[leaves + j], dsig_field::merkle::hash_field_leaf(&rows[j * leaf_words..(j + 1) * leaf_words]));
            }
            let height = leaves.trailing_zeros() as usize;
            let set: Vec<usize> = (0..leaves).filter(|i| i % 7 == 3 || *i == 0).collect();
            let sib = g.open(&set);
            let sib_res = g_res.open(&dev, &set).unwrap();
            assert_eq!(sib, c.open(&set));
            assert_eq!(sib_res, sib);
            let opened: Vec<_> = set.iter().map(|&i| (i, g.nodes[leaves + i])).collect();
            assert_eq!(root_from_opening(height, &opened, &sib_res), Some(c.root()));
            if !sib_res.is_empty() {
                let mut bad = sib_res.clone();
                bad[0][13] ^= 0x40;
                assert_ne!(root_from_opening(height, &opened, &bad), Some(c.root()));
            }
        }
    }
    // Exercise > CAP_NODES (4096 leaves -> 8192 nodes > 2048 cap) so DownloadGather runs on lower levels.
    let big_leaves = 4096usize;
    let big_words: Vec<u64> = (0..big_leaves * 16).map(|_| rng.next_u64() % P).collect();
    let res_big = dev.merkle_tree_resident_words(&big_words, 16).unwrap();
    let cpu_big = cpu::merkle_tree_words(&big_words, 16).unwrap();
    assert_eq!(res_big.root(), cpu_big.root());
    let q_big = vec![0usize, 1, 7, 511, 2048, 4095];
    let sib_big = res_big.open(&dev, &q_big).unwrap();
    assert_eq!(sib_big, cpu_big.open(&q_big));
    assert!(res_big.leaf_digests(&dev, &[usize::MAX, 0]).is_err());
    let leaf_digs = res_big.leaf_digests(&dev, &q_big).unwrap();
    let opened_big: Vec<_> = q_big.iter().copied().zip(leaf_digs).collect();
    assert_eq!(root_from_opening(12, &opened_big, &sib_big), Some(cpu_big.root()));
    assert!(dev.pool_stats().0 > 0, "VRAM buffer pool should retain freed buffers");

    // Raw u64 leaves (e.g. packed bit words) use every 64-bit pattern.
    let words: Vec<u64> = (0..256 * 5).map(|_| rng.next_u64()).collect();
    assert_eq!(dev.merkle_tree_words(&words, 5).unwrap().root(), cpu::merkle_tree_words(&words, 5).unwrap().root());
    let mut tampered = words.clone();
    tampered[999] ^= 1;
    assert_ne!(dev.merkle_tree_words(&tampered, 5).unwrap().root(), cpu::merkle_tree_words(&words, 5).unwrap().root());
    assert!(matches!(dev.merkle_tree_words(&words[..15], 5), Err(Error::Shape(_))));
    // The standalone 32-byte tree-salted API must agree with the field implementation.
    let tree_salt = [0x3Cu8; 32];
    for leaf_words in [1usize, 8, 16, 20] {
        for leaves in [2usize, 64, 4096] {
            let rows: Vec<Fp> = (0..leaves * leaf_words).map(|_| rng.fp()).collect();
            let words: Vec<u64> = rows.iter().map(|f| f.value()).collect();
            let g_salted = dev.merkle_tree_salted_resident_fp(&rows, leaf_words, tree_salt).unwrap();
            let c_salted = cpu::salted_merkle_tree_words(&words, leaf_words, tree_salt).unwrap();
            assert_eq!(g_salted.root(), c_salted.root(), "salted leaf_words={leaf_words} leaves={leaves}");
            let mut q = vec![0usize, leaves / 2, leaves - 1];
            q.sort_unstable();
            q.dedup();
            let sib_s = g_salted.open(&dev, &q).unwrap();
            assert_eq!(sib_s, c_salted.open(&q));
            assert!(g_salted.leaf_digests(&dev, &[leaves, 0]).is_err());
            let ldig = g_salted.leaf_digests(&dev, &q).unwrap();
            let opened_s: Vec<_> = q.iter().copied().zip(ldig).collect();
            assert_eq!(
                salted_root_from_opening(&tree_salt, leaves.trailing_zeros() as usize, &opened_s, &sib_s),
                Some(c_salted.root())
            );
            let mut wrong_salt = tree_salt;
            wrong_salt[0] ^= 1;
            assert_ne!(
                salted_root_from_opening(&wrong_salt, leaves.trailing_zeros() as usize, &opened_s, &sib_s),
                Some(c_salted.root())
            );
        }
    }
}

#[test]
fn ring_ntt_matches_cpu_and_rejects_non_canonical() {
    let Some(dev) = gpu("ring_ntt") else { return };
    let mut rng = SplitMix64::new(21);
    for rings in [1usize, 2, 3, 64, 1000] {
        let mut words: Vec<u64> = (0..rings * DEG71).map(|_| rng.next_u64() % P).collect();
        words[0] = P - 1;
        if words.len() > 5 {
            words[5] = 0;
        }
        assert_eq!(dev.ring_ntt_words(&words).unwrap(), cpu::ring_ntt_words(&words).unwrap(), "rings={rings}");
    }
    let words: Vec<u64> = (0..8 * DEG71).map(|_| rng.next_u64() % P).collect();
    let mut bad = words.clone();
    bad[130] = P;
    bad[400] = u64::MAX;
    let expect = Err(Error::NonCanonical { index: 130, count: 2 });
    assert_eq!(dev.ring_ntt_words(&bad), expect);
    assert_eq!(dev.ring_ntt_resident(&bad).err(), expect.clone().err());
    assert_eq!(cpu::ring_ntt_words(&bad), expect);
}

fn upload_akita_crs_helper(dev: &Device, params: &AkitaParams) -> dsig_vulkan::ring::GpuCrs {
    let s = params.shape;
    let cols = GENERAL_LIMBS * s.n_col;
    let mut mat = Vec::with_capacity(s.kappa_1 * cols * CRT71_LEN);
    for r in 0..s.kappa_1 {
        for c in 0..cols {
            mat.extend_from_slice(&params.a_ntt[r][c].0.map(Fp::value));
        }
    }
    dev.upload_akita_crs_raw(s.m_rows, s.n_col, s.kappa_1, &mat).unwrap()
}

fn reduce_tier1_crt(words: &[u64], m_rows: usize, kappa_1: usize) -> Vec<Vec<Ring71Coeff>> {
    (0..m_rows)
        .map(|row| {
            (0..kappa_1)
                .map(|r| {
                    let base = (row * kappa_1 + r) * CRT71_LEN;
                    let acc = Ring71Acc(core::array::from_fn(|k| {
                        Fp::from_canonical(words[base + k]).expect("canonical")
                    }));
                    acc.reduce()
                })
                .collect()
        })
        .collect()
}

#[test]
fn akita_tier1_matches_commit_fp_and_rejects_bad_witness() {
    let Some(dev) = gpu("akita_tier1") else { return };
    let mut rng = SplitMix64::new(31);
    for num_vars in [12usize, 13, 16] {
        let params = AkitaParams::setup(num_vars, [num_vars as u8; 32]).unwrap();
        let crs = upload_akita_crs_helper(&dev, &params);
        let mut evals: Vec<Fp> = (0..1usize << num_vars).map(|_| rng.fp()).collect();
        for (i, v) in [P - 1, (P - 1) / 2, P.div_ceil(2), 0, 1, 1023, 1024, 1025, P - 1024].into_iter().enumerate() {
            evals[i] = Fp::from_canonical(v).unwrap();
        }
        let state = dsig_lattice_pcs::commit::commit_fp(&params, &evals, [9; 32]);
        let crt_words = dev.akita_tier1_crt_fp(&crs, &evals).unwrap();
        let tier1 = reduce_tier1_crt(&crt_words, params.shape.m_rows, params.shape.kappa_1);
        let gpu_state = dsig_lattice_pcs::commit::commit_fp_with_tier1(&params, &evals, tier1, [9; 32]);
        assert_eq!(gpu_state.tier1, state.tier1, "num_vars={num_vars}");
        assert_eq!(gpu_state.root, state.root, "GPU commit_fp root matches CPU");
        if num_vars == 12 {
            let z: Vec<Ext5> = (0..num_vars).map(|_| Ext5::from_base(rng.fp())).collect();
            let (val, proof) = dsig_lattice_pcs::prover::prove_open(&params, &gpu_state, &z, &mut dsig_field::Transcript::new(b"gpu-pcs")).unwrap();
            dsig_lattice_pcs::verifier::verify_open(
                &params,
                &gpu_state.root,
                &z,
                val,
                dsig_lattice_pcs::params::ColumnKind::GeneralFp,
                None,
                &proof,
                &mut dsig_field::Transcript::new(b"gpu-pcs"),
            )
            .expect("GPU-committed Ring71 PCS opening verifies");
        }

        let mut tampered = evals.clone();
        tampered[77] += Fp::ONE;
        let bad_t1 = reduce_tier1_crt(&dev.akita_tier1_crt_fp(&crs, &tampered).unwrap(), params.shape.m_rows, params.shape.kappa_1);
        assert_ne!(bad_t1, state.tier1);

        let mut raw: Vec<u64> = evals.iter().map(|f| f.value()).collect();
        raw[300] = P + 5;
        assert_eq!(dev.akita_tier1_crt_words(&crs, &raw), Err(Error::NonCanonical { index: 300, count: 1 }));
        assert!(matches!(dev.akita_tier1_crt_fp(&crs, &evals[..64]), Err(Error::Shape(_))));
    }
}

#[test]
fn whir_lde_commit_and_fold_match_cpu_and_reject_non_canonical() {
    let Some(dev) = gpu("whir_lde_fold") else { return };
    let mut rng = SplitMix64::new(41);
    // Test both shared-memory tail only (log_domain = 8) and multi-stage radix-8/4/2 global + tail (12, 14).
    for (log_coeffs, log_domain, fold_k) in [(6usize, 8usize, 3usize), (10, 12, 4), (11, 14, 4), (10, 11, 1), (10, 12, 6)] {
        let coeffs: Vec<u64> = (0..1usize << log_coeffs).map(|_| rng.next_u64() % P).collect();
        let oracle = dev.whir_lde_commit_words(&coeffs, log_domain, fold_k).unwrap();
        let (cpu_fibers, cpu_tree) = cpu::whir_lde_commit_words(&coeffs, log_domain, fold_k).unwrap();
        assert_eq!(oracle.root(), cpu_tree.root(), "root mismatch at ({log_coeffs}, {log_domain}, {fold_k})");
        assert_eq!(oracle.download_words(&dev).unwrap(), cpu_fibers, "LDE fibers mismatch at ({log_coeffs}, {log_domain}, {fold_k})");

        let leaves = 1usize << (log_domain - fold_k);
        let width = 1usize << fold_k;
        let queries = vec![0usize, (leaves / 3).max(1).min(leaves - 1), leaves - 1];
        let mut dedup_q = queries;
        dedup_q.sort_unstable();
        dedup_q.dedup();
        for invalid in [&[oracle.num_leaves()][..], &[1, 0], &[0, 0]] {
            assert!(matches!(oracle.open_fp(&dev, invalid), Err(Error::Shape(_))));
        }
        let (opened_cells, sibs) = oracle.open_fp(&dev, &dedup_q).unwrap();
        assert_eq!(sibs, cpu_tree.open(&dedup_q));
        let opened_digests: Vec<_> = dedup_q
            .iter()
            .enumerate()
            .map(|(qi, &idx)| (idx, dsig_field::merkle::hash_field_leaf(&opened_cells[qi * width..(qi + 1) * width])))
            .collect();
        assert_eq!(root_from_opening(log_domain - fold_k, &opened_digests, &sibs), Some(cpu_tree.root()));

        let r: Vec<Ext5> = (0..fold_k).map(|_| rng.ext5()).collect();
        let gpu_folded = dev.whir_fold_oracle(&oracle, &r).unwrap();
        let cpu_folded = cpu::whir_fold_fp_words(&cpu_fibers, log_domain, fold_k, &r).unwrap();
        assert_eq!(gpu_folded, cpu_folded, "fold mismatch at ({log_coeffs}, {log_domain}, {fold_k})");

        // Second round fold over Ext5 fibers.
        if log_domain - fold_k >= 3 {
            let k2 = 2usize;
            let r2: Vec<Ext5> = (0..k2).map(|_| rng.ext5()).collect();
            let g2 = dev.whir_fold_ext5(&gpu_folded, log_domain - fold_k, k2, &r2).unwrap();
            let c2 = cpu::whir_fold_ext5(&cpu_folded, log_domain - fold_k, k2, &r2).unwrap();
            assert_eq!(g2, c2, "Ext5 fold mismatch at ({log_coeffs}, {log_domain}, {fold_k})");
        }
    }

    // Algebraic check against direct Horner evaluation on folded polynomial.
    let coeffs_fp: Vec<Fp> = (0..64).map(|_| rng.fp()).collect();
    let oracle = dev.whir_lde_commit_fp(&coeffs_fp, 8, 3).unwrap();
    let r: Vec<Ext5> = (0..3).map(|_| rng.ext5()).collect();
    let gpu_folded = dev.whir_fold_oracle(&oracle, &r).unwrap();
    let mut folded_coeffs: Vec<Ext5> = coeffs_fp.iter().map(|&c| Ext5::from_base(c)).collect();
    for &ri in &r {
        folded_coeffs = folded_coeffs.chunks(2).map(|c| c[0] + ri * c[1]).collect();
    }
    let wy = Fp::two_adic_generator(5);
    for (j, &val) in gpu_folded.iter().enumerate() {
        assert_eq!(val, horner(&folded_coeffs, Ext5::from_base(wy.pow(j as u64))));
    }

    // End-to-end check against shipped `dsig_whir::commit` for BOTH non-ZK and ZK modes.
    for zk in [false, true] {
        let whir_params = dsig_whir::WhirParams::new(12, zk).unwrap();
        let evals12: Vec<Fp> = (0..1usize << 12).map(|_| rng.fp()).collect();
        let (cpu_comm, _) = dsig_whir::commit(&whir_params, &evals12, &mut dsig_field::rng::XofRng::from_seed([0x21; 32]));
        let r0 = whir_params.schedule.rounds[0];
        let mut coeffs12 = evals12.clone();
        dsig_whir::domain::mobius(&mut coeffs12);
        let gpu_root = if zk {
            let b = dsig_whir::zk::Blinding::sample(
                &mut dsig_field::rng::XofRng::from_seed([0x21; 32]),
                whir_params.schedule.blind_cells,
                whir_params.schedule.mask_dim,
                r0.fibers(),
            );
            coeffs12.extend_from_slice(&b.blinders);
            let zk_oracle = dev
                .whir_lde_commit_zk_fp(&coeffs12, &b.mask, r0.log_domain, r0.fold_vars, b.tree_nonce, &b.salts)
                .unwrap();
            zk_oracle.root()
        } else {
            dev.whir_lde_commit_fp(&coeffs12, r0.log_domain, r0.fold_vars).unwrap().root()
        };
        assert_eq!(gpu_root, cpu_comm.root, "GPU WHIR commit matches dsig_whir::commit bit-for-bit (zk={zk})");
    }

    // Non-canonical input rejection.
    let mut bad: Vec<u64> = (0..256).map(|_| rng.next_u64() % P).collect();
    bad[73] = P;
    assert_eq!(dev.whir_lde_commit_words(&bad, 10, 3).err(), Some(Error::NonCanonical { index: 73, count: 1 }));
    assert_eq!(dev.whir_fold_fp_words(&bad, 8, 3, &r).err(), Some(Error::NonCanonical { index: 73, count: 1 }));
}

#[test]
fn radix8_ajtai_matches_cpu_bit_for_bit() {
    use dsig_lattice_pcs::radix8_ajtai::{Radix8AjtaiCrs, Radix8Modulus};
    use dsig_vulkan::radix8::Radix8GpuModulus;

    let Some(dev) = gpu("radix8_ajtai") else { return };
    for (m_cpu, m_gpu) in [
        (Radix8Modulus::Q45, Radix8GpuModulus::Q45),
        (Radix8Modulus::Q49, Radix8GpuModulus::Q49),
    ] {
        let crs = Radix8AjtaiCrs::setup(m_cpu, 2, 2, [0x44; 32]);
        let gpu_crs = dev.upload_radix8_crs(m_gpu, crs.n_sis(), crs.k_dim(), &crs.a_planes).unwrap();
        let n_cols = 64usize;
        let mut rng = SplitMix64::new(8844 + m_cpu as u64);
        let mut w = vec![0i8; crs.k_dim() * n_cols];
        for k in 0..crs.k_dim() {
            for n in 0..n_cols {
                w[k * n_cols + n] = match n % 4 {
                    0 => ((rng.next_u64() % 3) as i8) - 1,
                    1 => (rng.next_u64() & 0xff) as i8,
                    2 => 1,
                    _ => -128,
                };
            }
        }
        let cpu_out = crs.commit_matrix_i8(&w, n_cols);
        let gpu_packed = dev.radix8_ajtai_commit_packed(&gpu_crs, &w, n_cols).unwrap();
        assert_eq!(gpu_packed, cpu_out, "packed GPU != CPU ({m_cpu:?})");
        if dev.info().has_coopmat_int8 {
            let gpu_wmma = dev.radix8_ajtai_commit_wmma(&gpu_crs, &w, n_cols).unwrap();
            assert_eq!(gpu_wmma, cpu_out, "WMMA GPU != CPU ({m_cpu:?})");
        } else {
            assert!(matches!(
                dev.radix8_ajtai_commit_wmma(&gpu_crs, &w, n_cols),
                Err(Error::Unsupported(_))
            ));
        }
    }
}
