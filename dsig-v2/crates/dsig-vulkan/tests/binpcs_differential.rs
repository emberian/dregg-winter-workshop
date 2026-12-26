//! GPU vs CPU differential parity tests for the addressed `BinMerkleTree` at every digest width,
//! `GF(2^64)` Möbius + LCH Additive-RS Coset Encoder, `BinPcs` (code folds, openings and forest
//! openings at both challenge fields, `GF(2^320)` and `GF(2^192)`), `UniformPlan` (`J = 16` coset
//! hiding), and `PrefixBinPcs` (`L = 36`, `L = 45`, `L = 64`, transparent, hiding, and split
//! DA/trace `TREE_SPLIT_TRACE = 0x80`) at both `Classical128` and `Qrom128`; and all of these with
//! codes, trees and coefficients in many buffers of 64 KiB (`dsig_vulkan::tiles`), as a table past the
//! device's largest storage buffer is held, and one code of 4 GiB in the device's own.
//!
//! Without a Vulkan GPU every test fails; with `DSIG_VULKAN_ALLOW_SKIP` set it says so and returns.

use std::rc::Rc;

use dsig_binfield::merkle::{BinMerkleHash, DigestWidth};
use dsig_binfield::pcs::prefix::{
    PrefixBinPcs, TREE_SPLIT_TRACE, commit_prefix, commit_prefix_hiding, commit_prefix_split_da,
    commit_prefix_split_trace, open_prefix_hiding, open_prefix_split, open_prefix_with_words,
    verify_prefix, verify_prefix_split, verify_prefix_with_words, with_prefix_accelerator,
};
use dsig_binfield::pcs::uniform::{MIN_UNIFORM_ROWS_128, UniformPlan};
use dsig_binfield::pcs::{
    self, BinPcsParams, BinTarget, BoundStatement, OpeningEncoding, Subspaces, WordClaim,
    with_binpcs_accelerator,
};
use dsig_binfield::poly::{mle_eval_bits, mobius_gf64};
use dsig_binfield::{BinExt, BinExt192, BinTranscript, ChallengeField, Destination, GF2_64};
use dsig_field::rng::SplitMix64;
use dsig_vulkan::Device;
use dsig_vulkan::binpcs::GpuBinPcsAccelerator;
use dsig_vulkan::service::{GpuService, with_service};
use dsig_vulkan::tiles::{MIN_CHUNK_BYTES, chunk_bytes};

fn gpu(test: &str) -> Option<Rc<Device>> {
    match Device::open() {
        Ok(d) => {
            assert!(
                d.info().has_subgroup_size_control_32,
                "{test}: GPU lacks subgroup size 32 control"
            );
            eprintln!(
                "{test}: running on {} (Vulkan {:?})",
                d.info().name,
                d.info().api_version
            );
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
    rand_e(rng)
}

fn rand_e<E: ChallengeField>(rng: &mut SplitMix64) -> E {
    let words: Vec<GF2_64> = (0..E::WORDS).map(|_| GF2_64(rng.next_u64())).collect();
    E::from_words(&words)
}

/// Both suites at every digest width (32, 40, 48 bytes): roots, merged openings, canopies and paths of the GPU
/// trees are the CPU suite's.
#[test]
fn bin_merkle_addressed_matches_cpu_across_digest_widths_trees_fibers_and_canopies() {
    let Some(dev) = gpu("bin_merkle_addressed") else { return };
    let mut rng = SplitMix64::new(0x4842_0001);
    for suite in DigestWidth::ALL.into_iter().flat_map(|dw| [BinMerkleHash::turboshake(dw), BinMerkleHash::keccak(dw)]) {
        let dw = suite.width;
        for tree_id in [0u64, 1, 7, TREE_SPLIT_TRACE, 255] {
            for width in [1usize, 8, 16, 17, 36, 45, 64] {
                for leaves in [1usize, 2, 64, 256] {
                    let vals: Vec<GF2_64> = (0..leaves * width).map(|_| GF2_64(rng.next_u64())).collect();
                    let cpu_tree = suite.tree_of_gf64_fibers(tree_id, &vals, width);
                    let gpu_tree = dev.bin_merkle_tree_gf64(tree_id, &vals, width, suite).unwrap();
                    let at = format!("{suite:?} tree={tree_id} width={width} leaves={leaves}");
                    assert_eq!(gpu_tree.root(), cpu_tree.root(), "gf64 root, {at}");
                    let height = leaves.trailing_zeros() as usize;
                    let mut q: Vec<usize> = (0..leaves).filter(|i| *i == 0 || i % 11 == 3 || *i == leaves - 1).collect();
                    q.sort_unstable();
                    q.dedup();
                    let cpu_sib = cpu_tree.open(&q);
                    let gpu_sib = gpu_tree.open(&dev, &q).unwrap();
                    assert_eq!(gpu_sib, cpu_sib, "gf64 merged opening, {at}");
                    let leaf = |i: usize| suite.hash_field_leaf(tree_id, i as u64, &vals[i * width..(i + 1) * width]);
                    let opened: Vec<_> = q.iter().map(|&i| (i, leaf(i))).collect();
                    assert_eq!(suite.root_from_opening(tree_id, height, &opened, &gpu_sib), Some(cpu_tree.root()), "{at}");
                    // Canopy and paths at depth min(height, 3).
                    let depth = height.min(3);
                    let canopy = gpu_tree.level(&dev, depth).unwrap();
                    assert_eq!(canopy, cpu_tree.level(depth), "canopy, {at}");
                    assert_eq!(suite.canopy_root(tree_id, height, &canopy), Some(cpu_tree.root()), "{at}");
                    let drawn = vec![0usize, leaves - 1, 0];
                    let gpu_paths = gpu_tree.paths(&dev, &drawn, depth).unwrap();
                    let mut cpu_paths = Vec::new();
                    for &idx in &drawn {
                        cpu_paths.extend(cpu_tree.path(idx, depth));
                    }
                    assert_eq!(gpu_paths, cpu_paths, "paths, {at}");
                    let path_len = height - depth;
                    for (j, &idx) in drawn.iter().enumerate() {
                        let climbed = suite.climb_path(tree_id, idx, leaf(idx), &gpu_paths[j * path_len..(j + 1) * path_len]);
                        assert_eq!(climbed, canopy[idx >> path_len], "{at}");
                    }
                    assert!(canopy.iter().all(|d| dw.holds(d)), "digests are zero past their width, {at}");
                }
            }
        }

        // 4096 leaves (> CAP_NODES = 2048), GF2_64 and BinExt fibers: the gathered openings.
        let big_leaves = 4096usize;
        let gf_vals: Vec<GF2_64> = (0..big_leaves * 45).map(|_| GF2_64(rng.next_u64())).collect();
        let cpu_big = suite.tree_of_gf64_fibers(TREE_SPLIT_TRACE, &gf_vals, 45);
        let gpu_big = dev.bin_merkle_tree_gf64(TREE_SPLIT_TRACE, &gf_vals, 45, suite).unwrap();
        assert_eq!(gpu_big.root(), cpu_big.root(), "{suite:?}");
        let q_big = vec![0usize, 1, 13, 511, 2048, 3333, 4095];
        assert_eq!(gpu_big.open(&dev, &q_big).unwrap(), cpu_big.open(&q_big), "{suite:?}");
        assert_eq!(gpu_big.level(&dev, 11).unwrap(), cpu_big.level(11), "{suite:?}");

        let ext_vals: Vec<BinExt> = (0..big_leaves * 8).map(|_| rand_ext(&mut rng)).collect();
        let cpu_ext = suite.tree_of_ext_fibers(2, &ext_vals, 8);
        let gpu_ext = dev.bin_merkle_tree_ext(2, &ext_vals, 8, suite).unwrap();
        assert_eq!(gpu_ext.root(), cpu_ext.root(), "{suite:?}");
        let ext_sib = gpu_ext.open(&dev, &q_big).unwrap();
        assert_eq!(ext_sib, cpu_ext.open(&q_big), "{suite:?}");
        let opened_ext: Vec<_> = q_big.iter().map(|&i| (i, suite.hash_field_leaf(2, i as u64, &ext_vals[i * 8..(i + 1) * 8]))).collect();
        assert_eq!(suite.root_from_opening(2, 12, &opened_ext, &ext_sib), Some(cpu_ext.root()), "{suite:?}");
        // Trees are separated by their id.
        assert_ne!(suite.root_from_opening(3, 12, &opened_ext, &ext_sib), Some(cpu_ext.root()), "{suite:?}");
    }
}

#[test]
fn mobius_lch_fft_and_code_fold_match_cpu_on_arbitrary_cosets() {
    let Some(dev) = gpu("mobius_lch_fft") else { return };
    let mut rng = SplitMix64::new(0x4C43_4801);

    // 1. Möbius transform across LDS-only (`m <= 11`) and multi-pass global (`m = 13, 16`) sizes.
    for m in [4usize, 7, 11, 13, 16] {
        let words: Vec<u64> = (0..1usize << m).map(|_| rng.next_u64()).collect();
        let gpu_m = dev.binpcs_mobius_gf64(&words).unwrap();
        let mut cpu_m: Vec<GF2_64> = words.iter().map(|&w| GF2_64(w)).collect();
        mobius_gf64(&mut cpu_m);
        assert_eq!(gpu_m, cpu_m, "mobius mismatch at m={m}");
    }

    // 2. LCH Additive-RS Coset Encoder across zero, canonical coset `1<<d`, and arbitrary coset offsets.
    for (m, r) in [(7usize, 2usize), (10, 3), (12, 3), (14, 3)] {
        let d = m + r;
        let coeffs: Vec<GF2_64> = (0..1usize << m).map(|_| GF2_64(rng.next_u64())).collect();
        for offset in [0u64, 1u64 << d, (1u64 << d) | (1u64 << (d + 3)) | (1u64 << 63)] {
            let subs = Subspaces::on_coset(d, m + 1, GF2_64(offset));
            let gpu_cw = dev.binpcs_additive_fft(&coeffs, d, &subs).unwrap();
            // Direct Horner/novel-basis verification via CPU `pcs::final_codeword` or spot-check via
            // CPU `pcs::commit` on canonical coset; here check every single symbol against a direct
            // CPU LCH reference over `GF2_64`!
            let cpu_cw = cpu_lch_reference(&coeffs, d, &subs);
            assert_eq!(gpu_cw, cpu_cw, "LCH FFT mismatch m={m} d={d} offset={offset:#x}");
        }
    }

    // 3. BaseFold codeword folding (`GF2_64 -> E` and `E -> E`) across `k = 1..=6`, at both fields.
    code_folds_match_cpu::<BinExt>(&dev, &mut rng);
    code_folds_match_cpu::<BinExt192>(&dev, &mut rng);
}

fn code_folds_match_cpu<E: ChallengeField>(dev: &Device, rng: &mut SplitMix64) {
    let d = 14usize;
    let subs = Subspaces::coset(d, 10);
    let code0: Vec<GF2_64> = (0..1usize << d).map(|_| GF2_64(rng.next_u64())).collect();
    for k in 1..=6usize {
        let steps: Vec<(E, E)> = (0..k).map(|_| (rand_e(rng), rand_e(rng))).collect();
        let gpu_base = dev.binpcs_fold_code_base(&code0, 0, &steps, &subs).unwrap();
        let cpu_base = cpu_fold_base_reference(&code0, 0, &steps, &subs);
        assert_eq!(gpu_base, cpu_base, "fold_code_base mismatch k={k} at {} bits", E::BITS);

        let gpu_ext = dev.binpcs_fold_code_ext(&gpu_base, k, &steps[..k.min(3)], &subs).unwrap();
        let cpu_ext = cpu_fold_ext_reference(&cpu_base, k, &steps[..k.min(3)], &subs);
        assert_eq!(gpu_ext, cpu_ext, "fold_code_ext mismatch k={k} at {} bits", E::BITS);
    }
}

fn cpu_lch_reference(coeffs: &[GF2_64], d: usize, subs: &Subspaces) -> Vec<GF2_64> {
    let m = coeffs.len().trailing_zeros() as usize;
    let rep = 1usize << (d - m);
    let mut cur = vec![GF2_64::ZERO; 1 << d];
    for blk in 0..1usize << m {
        let rev = if m == 0 { 0 } else { blk.reverse_bits() >> (usize::BITS as usize - m) };
        cur[blk * rep..(blk + 1) * rep].fill(coeffs[rev]);
    }
    let mut next = vec![GF2_64::ZERO; 1 << d];
    for s in (0..m).rev() {
        let half = 1usize << (d - s - 1);
        let block = half << 1;
        for b in 0..1usize << s {
            let base = b * block;
            for j in 0..half {
                let tw = subs.twiddle(s, j);
                let o = cur[base + half + j];
                let lo = cur[base + j] ^ (tw * o);
                next[base + 2 * j] = lo;
                next[base + 2 * j + 1] = lo ^ o;
            }
        }
        core::mem::swap(&mut cur, &mut next);
    }
    cur
}

fn cpu_fold_base_reference<E: ChallengeField>(code0: &[GF2_64], first: usize, steps: &[(E, E)], subs: &Subspaces) -> Vec<E> {
    let mut cur: Vec<E> = code0.iter().map(|&x| E::from_gf64(x)).collect();
    for (t, &(alpha, beta)) in steps.iter().enumerate() {
        let s = first + t;
        cur = (0..cur.len() / 2)
            .map(|j| pcs::fold_pair(cur[2 * j], cur[2 * j + 1], subs.twiddle(s, j), subs.point(s + 1, j), alpha, beta))
            .collect();
    }
    cur
}

fn cpu_fold_ext_reference<E: ChallengeField>(code: &[E], first: usize, steps: &[(E, E)], subs: &Subspaces) -> Vec<E> {
    let mut cur = code.to_vec();
    for (t, &(alpha, beta)) in steps.iter().enumerate() {
        let s = first + t;
        cur = (0..cur.len() / 2)
            .map(|j| pcs::fold_pair(cur[2 * j], cur[2 * j + 1], subs.twiddle(s, j), subs.point(s + 1, j), alpha, beta))
            .collect();
    }
    cur
}

#[test]
fn binpcs_transparent_and_uniform_plan_bit_exact_parity() {
    let Some(dev) = gpu("binpcs_parity") else { return };
    binpcs_and_uniform_plan_match_cpu(&Rc::new(GpuBinPcsAccelerator::new(dev).unwrap()));
}

fn binpcs_and_uniform_plan_match_cpu(accel: &Rc<GpuBinPcsAccelerator>) {
    let mut rng = SplitMix64::new(0xB10C_5001);

    // 1. Transparent `BinPcs` (Merged + CanopyPaths, Classical128 + Qrom128, multi-claim + WordClaim
    //    + BoundStatement), opened at both challenge fields.
    transparent_binpcs_matches_cpu::<BinExt>(accel, &mut rng);
    transparent_binpcs_matches_cpu::<BinExt192>(accel, &mut rng);

    // 2. `UniformPlan` (`J = 16` coset hiding!) at BOTH `Classical128` and `Qrom128`!
    for (bit_vars, target) in [
        (20usize, BinTarget::Classical128),
        (20, BinTarget::Qrom128),
        (22, BinTarget::Classical128),
        (22, BinTarget::Qrom128),
    ] {
        let plan = UniformPlan::default_128(bit_vars, target).unwrap();
        let n_words = 1usize << plan.params.word_vars;
        let table: Vec<u64> = (0..n_words).map(|_| rng.next_u64()).collect();

        // Build exact uniform-filled table with deterministic seed so CPU & GPU commit identical words!
        let mut full = table.clone();
        let mut u_rng_fill = SplitMix64::new(0x55AA_1234 + bit_vars as u64);
        for (i, slot) in full.iter_mut().enumerate() {
            if plan.is_uniform(i) {
                *slot = u_rng_fill.next_u64();
            }
        }
        let z: Vec<BinExt> = (0..bit_vars).map(|_| rand_ext(&mut rng)).collect();
        let claims = vec![(z.clone(), mle_eval_bits(&full, &z))];
        // WordClaim on non-uniform data indices only.
        let data_idx = (0..n_words).find(|&i| !plan.is_uniform(i)).unwrap();
        let wc = WordClaim { terms: vec![(data_idx, rand_ext(&mut rng))], value: BinExt::ZERO };
        let wc = WordClaim {
            value: wc.terms[0].1.mul_gf64(GF2_64(full[data_idx])),
            terms: wc.terms,
        };

        let mut u_rng_cpu = SplitMix64::new(0x55AA_1234 + bit_vars as u64);
        let (cpu_com, cpu_st) = plan.commit(&table, || u_rng_cpu.next_u64());
        let mut t_cpu = BinTranscript::new(b"diff-uniform");
        let cpu_pf = plan.open(&cpu_st, &claims, Some(&wc), &mut t_cpu).unwrap();

        let mut u_rng_gpu = SplitMix64::new(0x55AA_1234 + bit_vars as u64);
        let (gpu_com, gpu_pf, t_gpu_state) = with_binpcs_accelerator(accel.clone(), || {
            let (com, st) = plan.commit(&table, || u_rng_gpu.next_u64());
            let mut t = BinTranscript::new(b"diff-uniform");
            let pf = plan.open(&st, &claims, Some(&wc), &mut t).unwrap();
            (com, pf, *t.state())
        });
        assert_eq!(gpu_com, cpu_com, "UniformPlan root mismatch bv={bit_vars} {target:?}");
        assert_eq!(gpu_pf.to_bytes(), cpu_pf.to_bytes(), "UniformPlan proof bytes mismatch bv={bit_vars} {target:?}");
        assert_eq!(t_gpu_state, *t_cpu.state());
        plan.verify(&gpu_com, &claims, Some(&wc), &gpu_pf, &mut BinTranscript::new(b"diff-uniform"))
            .expect("CPU UniformPlan::verify accepts GPU proof");
    }
}

#[test]
fn prefix_binpcs_l36_l45_l64_transparent_hiding_and_split_bit_exact_parity() {
    let Some(dev) = gpu("prefix_binpcs_parity") else { return };
    let service = GpuService::start().unwrap();
    prefix_binpcs_matches_cpu(&Rc::new(GpuBinPcsAccelerator::new(dev).unwrap()), Some(&service));
}

fn prefix_binpcs_matches_cpu(accel: &Rc<GpuBinPcsAccelerator>, service: Option<&GpuService>) {
    let mut rng = SplitMix64::new(0x5052_4546_9999);

    // 1. Transparent `PrefixBinPcs` across `L = 36`, `L = 45`, `L = 64` (`f0 = 6`, `total_rows = 64`,
    //    multi-stage `folds = [6, 3]`): `bit_vars = 24` for `Classical128` and `bit_vars = 25` for `Qrom128`!
    for (bv, target) in [(24usize, BinTarget::Classical128), (25, BinTarget::Qrom128)] {
        for live_rows in [36usize, 45, 64] {
            let shipped = BinPcsParams::for_target(bv, target).unwrap();
            let params = BinPcsParams::new_with_schedule(
                shipped.bit_vars,
                shipped.log_inv_rate,
                shipped.fold_schedule.clone(),
                shipped.final_vars,
                // A tier admits no digest narrower than its own.
                if live_rows == 64 { shipped.target } else { BinTarget::Everyday80 },
                0,
            )
            .unwrap()
            .with_digest_width(match live_rows {
                36 => DigestWidth::W32,
                45 => DigestWidth::W40,
                _ => DigestWidth::W48,
            });
            let plan = PrefixBinPcs::new(params, live_rows).unwrap();
            let rw = plan.row_words();
            let live_words: Vec<u64> = (0..live_rows * rw).map(|_| rng.next_u64()).collect();
            let mut full_words = vec![0u64; 1usize << plan.params().word_vars];
            full_words[..live_words.len()].copy_from_slice(&live_words);
            let z0: Vec<BinExt> = (0..bv).map(|_| rand_ext(&mut rng)).collect();
            let claims = vec![(z0.clone(), mle_eval_bits(&full_words, &z0))];
            let wc_terms = vec![(0usize, rand_ext(&mut rng)), ((live_rows - 1) * rw + 7, rand_ext(&mut rng))];
            let wc_val = wc_terms.iter().fold(BinExt::ZERO, |acc, &(i, w)| acc ^ w.mul_gf64(GF2_64(full_words[i])));
            let wc = WordClaim { terms: wc_terms, value: wc_val };

            let (cpu_com, cpu_st) = commit_prefix(&plan, &live_words).unwrap();
            let mut t_cpu = BinTranscript::new(b"diff-prefix");
            let (cpu_pf, _) = open_prefix_with_words(&cpu_st, &claims, Some(&wc), &mut t_cpu).unwrap();

            let before = accel.stats();
            let (gpu_com, gpu_pf, t_gpu_state) = with_prefix_accelerator(accel.clone(), || {
                let (com, st) = commit_prefix(&plan, &live_words).unwrap();
                let mut t = BinTranscript::new(b"diff-prefix");
                let (pf, _) = open_prefix_with_words(&st, &claims, Some(&wc), &mut t).unwrap();
                (com, pf, *t.state())
            });
            let after = accel.stats();
            assert_eq!(after.prefix_commits, before.prefix_commits + 1);
            assert_eq!(after.prefix_opens, before.prefix_opens + 1);
            assert_eq!(gpu_com, cpu_com, "PrefixBinPcs root mismatch bv={bv} L={live_rows} {target:?}");
            assert_eq!(gpu_pf, cpu_pf, "PrefixBinPcs proof mismatch bv={bv} L={live_rows} {target:?}");
            assert_eq!(t_gpu_state, *t_cpu.state());
            verify_prefix_with_words(&plan, &gpu_com, &claims, Some(&wc), &gpu_pf, &mut BinTranscript::new(b"diff-prefix"))
                .expect("CPU verify_prefix accepts GPU proof");
            if let Some(service) = service.filter(|_| bv == 24 && live_rows == 36) {
                let client = service.client();
                let ((root, state), stats) = with_service(&client, || {
                    commit_prefix(&plan, &live_words).unwrap()
                }).unwrap();
                assert_eq!(stats.prefix_commits, 1);
                assert_eq!(root, cpu_com);
                let held = client.available_bytes();
                for _ in 0..2 {
                    let mut t = BinTranscript::new(b"diff-prefix");
                    let (proof, _) = open_prefix_with_words(&state, &claims, Some(&wc), &mut t).unwrap();
                    assert_eq!(proof, cpu_pf);
                    assert_eq!(t.state(), t_cpu.state());
                }
                drop(state);
                assert!(client.available_bytes() > held);
            }
        }
    }

    // 2. Hiding `PrefixBinPcs` (`J = 16` uniform rows, active `L = 36`, `L = 45`, `L = 64`) at `Classical128` & `Qrom128`!
    for (bv, target) in [(24usize, BinTarget::Classical128), (25, BinTarget::Qrom128)] {
        for total_active in [36usize, 45, 64] {
            let live_data = total_active - MIN_UNIFORM_ROWS_128;
            let shipped = BinPcsParams::for_target(bv, target).unwrap();
            let params = BinPcsParams::new_with_schedule(
                shipped.bit_vars,
                shipped.log_inv_rate,
                shipped.fold_schedule.clone(),
                shipped.final_vars,
                shipped.target,
                0,
            )
            .unwrap();
            let plan = PrefixBinPcs::new_hiding(params, live_data, MIN_UNIFORM_ROWS_128).unwrap();
            assert_eq!(plan.active_row_count(), total_active);
            let rw = plan.row_words();
            let data_words: Vec<u64> = (0..live_data * rw).map(|_| rng.next_u64()).collect();

            let mut u_cpu = SplitMix64::new(0x9988_7766 + total_active as u64);
            let mut drawn = Vec::new();
            let (cpu_com, cpu_st) = commit_prefix_hiding(&plan, &data_words, || {
                let v = u_cpu.next_u64();
                drawn.push(v);
                v
            })
            .unwrap();

            // Reconstruct honest full table to evaluate claim.
            let mut full = vec![0u64; 1usize << plan.params().word_vars];
            let mut u_pos = 0usize;
            let mut d_cur = 0usize;
            let pad_words = 1usize << plan.pad_bits();
            for &u in plan.active_rows() {
                if plan.uniform_row_indices().binary_search(&u).is_ok() {
                    for slot in &mut full[u * rw..(u + 1) * rw] {
                        *slot = drawn[u_pos];
                        u_pos += 1;
                    }
                } else {
                    full[u * rw..(u + 1) * rw].copy_from_slice(&data_words[d_cur * rw..(d_cur + 1) * rw]);
                    d_cur += 1;
                    for slot in &mut full[u * rw..u * rw + pad_words] {
                        *slot = drawn[u_pos];
                        u_pos += 1;
                    }
                }
            }
            let z: Vec<BinExt> = (0..bv).map(|_| rand_ext(&mut rng)).collect();
            let claims = vec![(z.clone(), mle_eval_bits(&full, &z))];

            let mut t_cpu = BinTranscript::new(b"diff-prefix-hide");
            let (cpu_pf, _) = open_prefix_hiding(&cpu_st, &claims, None, &mut t_cpu).unwrap();

            let mut u_gpu = SplitMix64::new(0x9988_7766 + total_active as u64);
            let (gpu_com, gpu_st) = accel.prefix_commit_hiding(&plan, &data_words, || u_gpu.next_u64()).unwrap();
            let mut t_gpu = BinTranscript::new(b"diff-prefix-hide");
            let before = accel.stats().hiding_coeff_bytes;
            let (gpu_pf, _) = accel.prefix_open_hiding(&gpu_st, &claims, None, &mut t_gpu).unwrap();
            assert_eq!(accel.stats().hiding_coeff_bytes - before, (total_active * rw * 8) as u64);

            assert_eq!(gpu_com, cpu_com, "Hiding Prefix root mismatch bv={bv} L={total_active} {target:?}");
            assert_eq!(gpu_pf, cpu_pf, "Hiding Prefix proof mismatch bv={bv} L={total_active} {target:?}");
            assert_eq!(*t_gpu.state(), *t_cpu.state());
            verify_prefix(&plan, &gpu_com, &claims, &gpu_pf, &mut BinTranscript::new(b"diff-prefix-hide"))
                .expect("CPU verify_prefix accepts GPU hiding proof");
            if let Some(service) = service.filter(|_| bv == 24 && total_active == 36) {
                let client = service.client();
                let ((root, state), stats) = with_service(&client, || {
                    let mut replay = drawn.iter().copied();
                    commit_prefix_hiding(&plan, &data_words, || replay.next().unwrap()).unwrap()
                }).unwrap();
                assert_eq!(stats.prefix_commits, 1);
                assert_eq!(root, cpu_com);
                let held = client.available_bytes();
                for _ in 0..2 {
                    let mut t = BinTranscript::new(b"diff-prefix-hide");
                    let (proof, _) = open_prefix_hiding(&state, &claims, None, &mut t).unwrap();
                    assert_eq!(proof, cpu_pf);
                    assert_eq!(t.state(), t_cpu.state());
                }
                drop(state);
                assert!(client.available_bytes() > held);
            }
        }
    }

    // 3. Split-Commitment Prefix `BinPcs` (`TREE_SPLIT_TRACE = 0x80`) at `Qrom128` (`bv = 25`, `L = 36`: 12 DA + 24 trace)!
    let shipped25 = BinPcsParams::for_target(25, BinTarget::Qrom128).unwrap();
    let split_params = BinPcsParams::new_with_schedule(
        25,
        shipped25.log_inv_rate,
        shipped25.fold_schedule.clone(),
        shipped25.final_vars,
        BinTarget::Qrom128,
        0,
    )
    .unwrap();
    let split_plan = PrefixBinPcs::new(split_params, 36).unwrap();
    let rw = split_plan.row_words();
    let da_rows = 12usize;
    let trace_rows = 24usize;
    let da_words: Vec<u64> = (0..da_rows * rw).map(|_| rng.next_u64()).collect();
    let trace_words: Vec<u64> = (0..trace_rows * rw).map(|_| rng.next_u64()).collect();
    let mut full = vec![0u64; 1usize << split_plan.params().word_vars];
    full[..da_words.len()].copy_from_slice(&da_words);
    full[da_words.len()..da_words.len() + trace_words.len()].copy_from_slice(&trace_words);
    let z: Vec<BinExt> = (0..25).map(|_| rand_ext(&mut rng)).collect();
    let claims = vec![(z.clone(), mle_eval_bits(&full, &z))];

    let (cpu_da_root, cpu_da_st) = commit_prefix_split_da(&split_plan, da_rows, &da_words).unwrap();
    let (cpu_com, cpu_sp_st) = commit_prefix_split_trace(cpu_da_st, &trace_words).unwrap();
    let cpu_sp_pf = open_prefix_split(&cpu_sp_st, &claims, &mut BinTranscript::new(b"diff-split")).unwrap();

    let (gpu_da_root, gpu_da_st) = accel.prefix_commit_split_da(&split_plan, da_rows, &da_words).unwrap();
    let (gpu_com, gpu_sp_st) = accel.prefix_commit_split_trace(gpu_da_st, &trace_words).unwrap();
    let gpu_sp_pf = accel
        .prefix_open_split(&gpu_sp_st, &claims, &mut BinTranscript::new(b"diff-split"))
        .unwrap();

    assert_eq!(gpu_da_root, cpu_da_root);
    assert_eq!(gpu_com, cpu_com);
    assert_eq!(gpu_sp_pf, cpu_sp_pf);
    verify_prefix_split(&split_plan, da_rows, &gpu_com, &claims, &gpu_sp_pf, &mut BinTranscript::new(b"diff-split"))
        .expect("CPU verify_prefix_split accepts GPU split proof");
}

/// A forest opening ([`pcs::forest`]) of two and four tables with one to three claims each: the
/// receiver accepts it, the digest of its bytes is printed (`forest digest`) so a change of the
/// prover can be held to the bytes before it, and with a GPU the same tables committed on the GPU
/// (all of them, and every other one) open to the same bytes.
#[test]
fn forest_opening_bytes() {
    let accel = gpu("forest_opening").map(|dev| Rc::new(GpuBinPcsAccelerator::new(dev).expect("sg32")));
    let mut rng = SplitMix64::new(0xF0_4E57_6D);
    forest_opening_bytes_at::<BinExt>(accel.as_ref(), &mut rng);
    forest_opening_bytes_at::<BinExt192>(accel.as_ref(), &mut rng);
}

/// `target`, or where its openings may not run in `E` ([`BinTarget::field_bits`]) the `Common128` tier.
fn target_at<E: ChallengeField>(target: BinTarget) -> BinTarget {
    if E::BITS as u64 >= target.field_bits() { target } else { BinTarget::Common128 }
}

/// A forest opening at the challenge field `E`, every table or every other one committed on the
/// GPU: the CPU's bytes.
fn forest_opening_bytes_at<E: ChallengeField>(accel: Option<&Rc<GpuBinPcsAccelerator>>, rng: &mut SplitMix64) {
    use dsig_binfield::pcs::forest;
    for (params, counts) in [
        (BinPcsParams::new_with_schedule(19, 2, vec![4, 2], 7, target_at::<E>(BinTarget::Classical128), 0).unwrap(), vec![1usize, 2]),
        (BinPcsParams::new_with_schedule(16, 3, vec![2, 2], 6, target_at::<E>(BinTarget::Classical128), 8).unwrap(), vec![2, 1, 3, 1]),
        (BinPcsParams::new_with_schedule(22, 3, vec![6, 3], 7, target_at::<E>(BinTarget::Classical128), 0).unwrap(), vec![2, 1]),
    ] {
        let words: Vec<Vec<u64>> =
            counts.iter().map(|_| (0..1usize << params.word_vars).map(|_| rng.next_u64()).collect()).collect();
        let claims: Vec<Vec<(Vec<E>, E)>> = words
            .iter()
            .zip(&counts)
            .map(|(w, &c)| {
                (0..c)
                    .map(|_| {
                        let z: Vec<E> = (0..params.bit_vars).map(|_| rand_e(rng)).collect();
                        let v = mle_eval_bits(w, &z);
                        (z, v)
                    })
                    .collect()
            })
            .collect();
        let claim_refs: Vec<&forest::Claims<E>> = claims.iter().map(|c| &c[..]).collect();
        let committed: Vec<_> = words.iter().map(|w| pcs::commit(&params, w)).collect();
        let roots: Vec<_> = committed.iter().map(|(c, _)| c.clone()).collect();
        let states: Vec<_> = committed.iter().map(|(_, s)| s).collect();
        let proof = forest::open(&params, &states, &claim_refs, false, &mut BinTranscript::new(b"forest-diff")).unwrap();
        forest::verify(&params, &roots, &claim_refs, &proof, false, &mut BinTranscript::new(b"forest-diff"))
            .expect("the receiver accepts the forest opening");
        let bytes = proof.to_bytes();
        let digest = bytes.iter().fold(0xcbf2_9ce4_8422_2325u64, |h, &b| (h ^ u64::from(b)).wrapping_mul(0x0100_0000_01b3));
        eprintln!("forest digest {} tables 2^{} bits at {} bits: {} B {digest:016x}", counts.len(), params.bit_vars, E::BITS, bytes.len());
        if let Some(accel) = accel {
            for every in [1usize, 2] {
                let gpu_committed: Vec<_> = words
                    .iter()
                    .enumerate()
                    .map(|(i, w)| if i % every == 0 { accel.commit_binpcs(&params, w).unwrap() } else { pcs::commit(&params, w) })
                    .collect();
                assert_eq!(gpu_committed.iter().map(|(c, _)| c.clone()).collect::<Vec<_>>(), roots, "GPU roots");
                let gpu_states: Vec<_> = gpu_committed.iter().map(|(_, s)| s).collect();
                let gpu_proof =
                    forest::open(&params, &gpu_states, &claim_refs, false, &mut BinTranscript::new(b"forest-diff")).unwrap();
                assert_eq!(gpu_proof.to_bytes(), bytes, "forest of {} tables, every {every} on the GPU at {} bits: the CPU bytes", counts.len(), E::BITS);
            }
        }
    }
}

fn transparent_binpcs_matches_cpu<E: ChallengeField>(accel: &Rc<GpuBinPcsAccelerator>, rng: &mut SplitMix64) {
    for (bit_vars, target, encoding, dw) in [
        (16usize, BinTarget::Everyday80, OpeningEncoding::Merged, DigestWidth::W32),
        (18, BinTarget::Qrom128, OpeningEncoding::CanopyPaths, DigestWidth::W48),
        (20, BinTarget::Everyday80, OpeningEncoding::Merged, DigestWidth::W40),
        (22, BinTarget::Everyday80, OpeningEncoding::Merged, DigestWidth::W32),
        (22, BinTarget::Common128, OpeningEncoding::CanopyPaths, DigestWidth::W32),
        (20, BinTarget::Classical128, OpeningEncoding::CanopyPaths, DigestWidth::W48),
    ] {
        let params = BinPcsParams::for_destination(bit_vars, target_at::<E>(target), Destination::Offchain)
            .unwrap()
            .with_encoding(encoding)
            .with_digest_width(dw);
        let words: Vec<u64> = (0..1usize << params.word_vars).map(|_| rng.next_u64()).collect();
        let z0: Vec<E> = (0..bit_vars).map(|_| rand_e(rng)).collect();
        let z1: Vec<E> = (0..bit_vars).map(|_| rand_e(rng)).collect();
        let claims = vec![
            (z0.clone(), mle_eval_bits(&words, &z0)),
            (z1.clone(), mle_eval_bits(&words, &z1)),
        ];
        let wc_terms: Vec<(usize, E)> = vec![(0usize, rand_e(rng)), (17, rand_e(rng)), ((1 << params.word_vars) - 3, rand_e(rng))];
        let wc_val = wc_terms.iter().fold(E::ZERO, |acc, &(i, w)| acc ^ w.mul_gf64(GF2_64(words[i])));
        let wc = WordClaim { terms: wc_terms, value: wc_val };

        let (cpu_com, cpu_st) = pcs::commit(&params, &words);
        let mut t_cpu = BinTranscript::new(b"diff-binpcs");
        let cpu_pf = pcs::open_with_words(&params, &cpu_st, &claims, &wc, &mut t_cpu).unwrap();

        let before = accel.stats();
        let (gpu_com, gpu_pf, t_gpu_state) = with_binpcs_accelerator(accel.clone(), || {
            let (com, st) = pcs::commit(&params, &words);
            let mut t = BinTranscript::new(b"diff-binpcs");
            let pf = pcs::open_with_words(&params, &st, &claims, &wc, &mut t).unwrap();
            (com, pf, *t.state())
        });
        let after = accel.stats();
        assert_eq!(after.commits, before.commits + 1, "must run commit on GPU");
        assert_eq!(after.opens, before.opens + 1, "must run open on GPU");

        assert_eq!(gpu_com, cpu_com, "commitment root mismatch bv={bit_vars} {target:?} {encoding:?} {dw:?} at {} bits", E::BITS);
        assert_eq!(gpu_pf.to_bytes(), cpu_pf.to_bytes(), "proof bytes mismatch bv={bit_vars} {target:?} {encoding:?} {dw:?} at {} bits", E::BITS);
        assert_eq!(t_gpu_state, *t_cpu.state(), "transcript state mismatch");
        pcs::verify_with_words(&params, &gpu_com, &claims, &wc, &gpu_pf, &mut BinTranscript::new(b"diff-binpcs"))
            .expect("CPU verifier accepts GPU proof");

        // Also test `BoundStatement` (`open_bound` / `verify_bound`) with single claim!
        let mut tb_cpu = BinTranscript::new(b"diff-bound");
        let b_cpu = BoundStatement::bind_with(&params, &cpu_com, &mut tb_cpu, b"p", b"r", |_| {}, |_| {});
        let pfb_cpu = pcs::open_bound(&b_cpu, &cpu_st, &claims[..1], &mut tb_cpu).unwrap();

        let (gpu_com2, gpu_st2) = accel.commit_binpcs(&params, &words).unwrap();
        assert_eq!(gpu_com2, cpu_com);
        let mut tb_gpu = BinTranscript::new(b"diff-bound");
        let b_gpu = BoundStatement::bind_with(&params, &gpu_com2, &mut tb_gpu, b"p", b"r", |_| {}, |_| {});
        let pfb_gpu = pcs::open_bound(&b_gpu, &gpu_st2, &claims[..1], &mut tb_gpu).unwrap();
        assert_eq!(pfb_gpu.to_bytes(), pfb_cpu.to_bytes(), "bound proof bytes mismatch at {} bits", E::BITS);
        let mut tb_v = BinTranscript::new(b"diff-bound");
        let b_v = BoundStatement::bind_with(&params, &gpu_com2, &mut tb_v, b"p", b"r", |_| {}, |_| {});
        pcs::verify_bound(&b_v, &gpu_com2, &claims[..1], &pfb_gpu, &mut tb_v).unwrap();
    }
}

/// Openings in the form a chain checks (Keccak-256 trees and transcript, folds of 5 and then 3 or 4)
/// have the CPU's bytes and leave the CPU's transcript, at both challenge fields; the receiver takes
/// them and refuses one changed bit in any part.
#[test]
fn chain_openings_on_the_gpu_have_the_cpu_bytes() {
    let Some(dev) = gpu("chain_openings") else { return };
    let accel = Rc::new(GpuBinPcsAccelerator::new(dev).expect("sg32"));
    let mut rng = SplitMix64::new(0xC4A1_0001);
    chain_openings_at::<BinExt192>(&accel, &mut rng);
    chain_openings_at::<BinExt>(&accel, &mut rng);
}

fn chain_openings_at<E: ChallengeField>(accel: &Rc<GpuBinPcsAccelerator>, rng: &mut SplitMix64) {
    for (bit_vars, rate, folds, target, grinding) in [
        (19usize, 4usize, vec![5usize, 2], BinTarget::Everyday80, 12u32),
        (24, 4, vec![5, 4, 3], BinTarget::Common128, 20),
        (24, 6, vec![5, 4, 3], BinTarget::Everyday80, 17),
    ] {
        let params = BinPcsParams::new_with_schedule(bit_vars, rate, folds, 6, target, grinding).unwrap().with_keccak_merkle();
        let at = format!("{bit_vars} bits, rate 2^-{rate}, {target:?}, GF(2^{})", E::BITS);
        let words: Vec<u64> = (0..1usize << params.word_vars).map(|_| rng.next_u64()).collect();
        let claims: Vec<(Vec<E>, E)> = (0..2)
            .map(|_| {
                let z: Vec<E> = (0..bit_vars).map(|_| rand_e(rng)).collect();
                let v = mle_eval_bits(&words, &z);
                (z, v)
            })
            .collect();
        let run = || {
            let (com, st) = pcs::commit(&params, &words);
            let mut t = BinTranscript::new_evm(b"chain-diff");
            let proof = pcs::open(&params, &st, &claims, &mut t).unwrap();
            (com, proof, t.challenge_bytes32())
        };
        let cpu = run();
        let before = accel.stats();
        let gpu = with_binpcs_accelerator(accel.clone(), run);
        let after = accel.stats();
        assert_eq!((after.commits, after.opens, after.pow_grinds), (before.commits + 1, before.opens + 1, before.pow_grinds + 1), "{at}: on the device");
        assert_eq!(gpu.0, cpu.0, "{at}: root");
        assert_eq!(gpu.1.to_bytes(), cpu.1.to_bytes(), "{at}: proof bytes");
        assert_eq!(gpu.2, cpu.2, "{at}: transcript");
        let check = |proof: &pcs::BinPcsProof<E>| pcs::verify(&params, &gpu.0, &claims, proof, &mut BinTranscript::new_evm(b"chain-diff"));
        check(&gpu.1).expect("the receiver takes the GPU's opening");
        let mut bad = vec![gpu.1.clone(); 6];
        bad[0].lane_evals[0][0] ^= E::ONE;
        bad[1].fold_terms[0][0] ^= E::ONE;
        bad[2].inner_roots[0][7] ^= 1;
        bad[3].openings[0].base_fibers[0] += GF2_64::ONE;
        bad[4].openings[1].siblings[0][31] ^= 0x80;
        bad[5].pow_nonce ^= 1;
        for (i, p) in bad.iter().enumerate() {
            assert!(check(p).is_err(), "{at}: change {i} is refused");
        }
    }
}

/// An accelerator whose codes, trees and coefficients are in buffers of 64 KiB.
fn tiled(test: &str) -> Option<Rc<GpuBinPcsAccelerator>> {
    let dev = gpu(test)?;
    let most = chunk_bytes(dev.info());
    for bad in [0, MIN_CHUNK_BYTES / 2, 3 * MIN_CHUNK_BYTES, 2 * most] {
        assert!(GpuBinPcsAccelerator::with_max_chunk_bytes(dev.clone(), bad).is_err(), "a chunk of {bad} bytes");
    }
    Some(Rc::new(GpuBinPcsAccelerator::with_max_chunk_bytes(dev, 1 << 16).expect("sg32")))
}

#[test]
fn tiled_binpcs_and_uniform_plan_have_the_cpu_bytes() {
    let Some(accel) = tiled("tiled_binpcs") else { return };
    binpcs_and_uniform_plan_match_cpu(&accel);
    assert!(accel.stats().tiled_commits > 0, "codes in tiles");
}

#[test]
fn tiled_opening_past_one_descriptor_pool_has_the_cpu_bytes() {
    let Some(accel) = tiled("tiled_opening") else { return };
    // 2^17 words in 16 tiles, 65 claims. BANKS alone takes 1,040 sets.
    let params = BinPcsParams::new_with_schedule(23, 2, vec![3, 4, 4], 6, BinTarget::Everyday80, 8).unwrap();
    let mut rng = SplitMix64::new(0x711E_0005);
    let words: Vec<u64> = (0..1usize << params.word_vars).map(|_| rng.next_u64()).collect();
    let claims: Vec<_> = (0..65).map(|_| {
        let z: Vec<_> = (0..params.bit_vars).map(|_| rand_ext(&mut rng)).collect();
        let value = mle_eval_bits(&words, &z);
        (z, value)
    }).collect();
    let run = || {
        let (root, state) = pcs::commit(&params, &words);
        let mut t = BinTranscript::new(b"tiled-banks");
        let proof = pcs::open(&params, &state, &claims, &mut t).unwrap();
        (root, proof.to_bytes(), *t.state())
    };
    let cpu = run();
    let gpu = with_binpcs_accelerator(accel.clone(), run);
    assert_eq!(accel.stats().tiled_commits, 1);
    assert_eq!(accel.stats().opens, 1);
    assert_eq!(gpu.0, cpu.0);
    assert!(gpu.1 == cpu.1, "proof bytes");
    assert_eq!(gpu.2, cpu.2);
}

#[test]
fn tiled_prefix_binpcs_has_the_cpu_bytes() {
    let Some(accel) = tiled("tiled_prefix") else { return };
    prefix_binpcs_matches_cpu(&accel, None);
    let stats = accel.stats();
    assert!(stats.tiled_commits > 0 && stats.tiled_commits == stats.prefix_commits, "every code in tiles: {stats:?}");
}

#[test]
fn tiled_forest_and_chain_openings_have_the_cpu_bytes() {
    let Some(accel) = tiled("tiled_forest_and_chain") else { return };
    let mut rng = SplitMix64::new(0x711E_0002);
    forest_opening_bytes_at::<BinExt>(Some(&accel), &mut rng);
    forest_opening_bytes_at::<BinExt192>(Some(&accel), &mut rng);
    chain_openings_at::<BinExt192>(&accel, &mut rng);
    chain_openings_at::<BinExt>(&accel, &mut rng);
}

/// Codes of 512 KiB to 4 MiB in 8 to 64 buffers of 64 KiB, and in 4 of 1 MiB, have the root and the
/// opening of one buffer and of the CPU, at both fields.
#[test]
fn tiled_codes_have_the_bytes_of_one_buffer() {
    let Some(dev) = gpu("tiled_codes") else { return };
    let mut rng = SplitMix64::new(0x711E_0001);
    tiled_codes_at::<BinExt>(&dev, &mut rng);
    tiled_codes_at::<BinExt192>(&dev, &mut rng);
}

fn tiled_codes_at<E: ChallengeField>(dev: &Rc<Device>, rng: &mut SplitMix64) {
    let whole = Rc::new(GpuBinPcsAccelerator::new(dev.clone()).expect("sg32"));
    // `(bits, rate, folds, encoding, chunk, buffers of (coefficients, code))`.
    for (bit_vars, rate, folds, encoding, chunk, buffers) in [
        // The coefficients in one buffer: every tile of the code is a transform of its own.
        (19usize, 4usize, vec![5usize, 2], OpeningEncoding::Merged, 1u64 << 16, (1usize, 16usize)),
        // The coefficients in several: layers between tiles; a block of the first stage's weights
        // longer than a tile's rows, and shorter ones.
        (20, 2, vec![4, 4], OpeningEncoding::Merged, 1 << 16, (2, 8)),
        (20, 2, vec![2, 6], OpeningEncoding::CanopyPaths, 1 << 16, (2, 8)),
        (23, 2, vec![3, 4, 4], OpeningEncoding::CanopyPaths, 1 << 16, (16, 64)),
        (23, 2, vec![8, 3], OpeningEncoding::Merged, 1 << 16, (16, 64)),
        (23, 2, vec![3, 4, 4], OpeningEncoding::Merged, 1 << 20, (1, 4)),
    ] {
        for (keccak, dw) in [(false, DigestWidth::W48), (true, DigestWidth::W32)] {
            let params = BinPcsParams::new_with_schedule(bit_vars, rate, folds.clone(), 6, BinTarget::Everyday80, 8).unwrap().with_encoding(encoding);
            let params = if keccak { params.with_keccak_merkle() } else { params };
            let params = params.with_digest_width(dw);
            let at = format!("2^{bit_vars} bits, rate 2^-{rate}, folds {folds:?}, chunks of {chunk}, keccak {keccak}, GF(2^{})", E::BITS);
            let words: Vec<u64> = (0..1usize << params.word_vars).map(|_| rng.next_u64()).collect();
            let claims: Vec<(Vec<E>, E)> = (0..3)
                .map(|_| {
                    let z: Vec<E> = (0..bit_vars).map(|_| rand_e(rng)).collect();
                    let v = mle_eval_bits(&words, &z);
                    (z, v)
                })
                .collect();
            let terms: Vec<(usize, E)> = [0usize, 1000, (1 << params.word_vars) - 3].map(|i| (i, rand_e(rng))).to_vec();
            let value = terms.iter().fold(E::ZERO, |acc, &(i, w)| acc ^ w.mul_gf64(GF2_64(words[i])));
            let wc = WordClaim { terms, value };
            let run = || {
                let (com, st) = pcs::commit(&params, &words);
                let mut t = BinTranscript::new(b"tiled");
                let proof = pcs::open_with_words(&params, &st, &claims, &wc, &mut t).unwrap();
                (com, proof.to_bytes(), *t.state())
            };
            let cpu = run();
            let one = with_binpcs_accelerator(whole.clone(), run);
            assert!(one == cpu, "{at}: one buffer against the CPU");
            let accel = Rc::new(GpuBinPcsAccelerator::with_max_chunk_bytes(dev.clone(), chunk).expect("sg32"));
            let (com, state) = accel.commit_checked(&params, &words).unwrap();
            assert_eq!(com, cpu.0, "{at}: root");
            let (coeffs, code, nodes) = state.tiles();
            assert_eq!((coeffs, code), buffers, "{at}: buffers of the coefficients and the code");
            let heap_bytes = 96u64 << (params.word_vars + rate - folds[0]);
            assert!(nodes as u64 >= heap_bytes.div_ceil(chunk), "{at}: {nodes} buffers of the tree");
            let many = with_binpcs_accelerator(accel.clone(), run);
            assert_eq!(accel.stats().tiled_commits, 2, "{at}: codes in tiles");
            assert!(many.0 == cpu.0, "{at}: root");
            assert!(many.1 == cpu.1, "{at}: proof bytes");
            assert!(many.2 == cpu.2, "{at}: transcript");
        }
    }
}

/// A code of 2^29 words, one byte more than a 32-bit binding range, in the device's own chunks: the
/// CPU's root and opening. It takes 8 GiB of the card and about as much of the host.
#[test]
fn gpu_code_of_four_gibibytes_has_the_cpu_bytes() {
    let Some(dev) = gpu("four_gibibytes") else { return };
    if dev.info().device_local_bytes < 10 << 30 {
        eprintln!("skipped: {} has {} bytes of its own", dev.info().name, dev.info().device_local_bytes);
        return;
    }
    let accel = Rc::new(GpuBinPcsAccelerator::new(dev.clone()).expect("sg32"));
    let params = BinPcsParams::new_with_schedule(33, 2, vec![7, 7, 7], 6, BinTarget::Everyday80, 8).unwrap();
    let mut rng = SplitMix64::new(0x711E_0004);
    let words: Vec<u64> = (0..1usize << params.word_vars).map(|_| rng.next_u64()).collect();
    let z: Vec<BinExt> = (0..params.bit_vars).map(|_| rand_ext(&mut rng)).collect();
    let claims = vec![(z.clone(), mle_eval_bits(&words, &z))];
    let (accounted, _) = dsig_vulkan::binpcs::commit_state_bytes(dev.info(), &params).unwrap();
    dev.reset_vram_peak();
    let started = std::time::Instant::now();
    let (com, state) = accel.commit_checked(&params, &words).unwrap();
    eprintln!(
        "four_gibibytes: committed in {:.2} s ({:.0} ms of kernels), buffers {:?} of at most {} bytes, {} bytes of the card at once",
        started.elapsed().as_secs_f64(),
        accel.stats().gpu_kernel_ms,
        state.tiles(),
        chunk_bytes(dev.info()),
        dev.meter().vram_peak
    );
    assert!(state.tiles().1 > 1, "a code in several buffers");
    assert_eq!(dev.meter().vram_peak, accounted, "the commitment's accounted bytes");
    let state = pcs::BinProverState::from_accelerated(params.clone(), com.clone(), Box::new(state));
    let open = |st: &pcs::BinProverState| {
        let mut t = BinTranscript::new(b"four-gibibytes");
        pcs::open(&params, st, &claims, &mut t).unwrap().to_bytes()
    };
    let started = std::time::Instant::now();
    let gpu_proof = open(&state);
    eprintln!("four_gibibytes: opened in {:.2} s", started.elapsed().as_secs_f64());
    drop(state);
    let started = std::time::Instant::now();
    let (cpu_com, cpu_state) = pcs::commit(&params, &words);
    let cpu_proof = open(&cpu_state);
    eprintln!("four_gibibytes: the CPU's commitment and opening in {:.2} s", started.elapsed().as_secs_f64());
    assert_eq!(com, cpu_com, "root");
    assert!(gpu_proof == cpu_proof, "proof bytes");
}
