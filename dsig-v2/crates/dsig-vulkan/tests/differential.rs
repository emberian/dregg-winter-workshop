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
use dsig_lattice_pcs::params::{OuterLab71Params, GENERAL_LIMBS};
use dsig_lattice_pcs::ring71::{CRT71_LEN, DEG71, Ring71Acc, Ring71Coeff, SecurityTier};
use dsig_vulkan::keccak::TraceOutputs;
use dsig_vulkan::{Device, Error, cpu};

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

/// The Keccak GKR with its trace and layer passes on the GPU proves the CPU's bytes: plain proofs
/// of both variants from one group up, and a committed proof; its trace layers are the CPU's.
#[test]
fn keccak_gkr_on_the_gpu_has_the_cpu_proof_bytes() {
    use dsig_binfield::BinTarget;
    use dsig_binfield::BinExt192;
    use dsig_keccak_gkr::{prove, prove_committed, prove_in, with_keccak_gkr_accelerator};
    use dsig_vulkan::keccak_gkr::GpuKeccakGkrAccelerator;
    use std::rc::Rc;

    let Some(dev) = gpu("keccak_gkr") else { return };
    let accel = Rc::new(GpuKeccakGkrAccelerator::new(Rc::new(dev)).unwrap());
    for (variant, log) in [(Variant::Keccak24, 8usize), (Variant::TurboShake12, 9), (Variant::Keccak24, 12)] {
        let inp = states(1 << log, 40 + log as u64);
        let t = || BinTranscript::new(b"dsig-vulkan/keccak-gkr");
        let (cpu_b, cpu_p) = prove(variant, b"stmt", &inp, &mut t());
        let before = accel.stats();
        let (gpu_b, gpu_p) = with_keccak_gkr_accelerator(accel.clone(), || prove(variant, b"stmt", &inp, &mut t()));
        assert_eq!(accel.stats().grid_calls - before.grid_calls, variant.gkr_rounds(), "{variant:?} 2^{log}: every layer on the GPU");
        assert_eq!(gpu_b, cpu_b, "{variant:?} 2^{log}: boundary");
        assert_eq!(gpu_p.to_bytes(), cpu_p.to_bytes(), "{variant:?} 2^{log}: proof bytes");
        // The same over GF(2^192).
        let (cpu_b, cpu_p) = prove_in::<BinExt192>(variant, b"stmt", &inp, &mut t());
        let before = accel.stats();
        let (gpu_b, gpu_p) = with_keccak_gkr_accelerator(accel.clone(), || prove_in::<BinExt192>(variant, b"stmt", &inp, &mut t()));
        assert_eq!(accel.stats().grid_calls - before.grid_calls, variant.gkr_rounds(), "{variant:?} 2^{log} at 192 bits: every layer on the GPU");
        assert_eq!(gpu_b, cpu_b, "{variant:?} 2^{log} at 192 bits: boundary");
        assert_eq!(gpu_p.to_bytes(), cpu_p.to_bytes(), "{variant:?} 2^{log} at 192 bits: proof bytes");
    }
    let inp = states(1 << 10, 3);
    let t = || BinTranscript::new(b"dsig-vulkan/keccak-gkr-committed");
    let (cpu_o, cpu_p) = prove_committed(Variant::Keccak24, &inp, BinTarget::Classical128, dsig_binfield::Destination::Offchain, &mut t()).unwrap();
    let (gpu_o, gpu_p) =
        with_keccak_gkr_accelerator(accel.clone(), || prove_committed(Variant::Keccak24, &inp, BinTarget::Classical128, dsig_binfield::Destination::Offchain, &mut t())).unwrap();
    assert_eq!(gpu_o, cpu_o);
    assert_eq!(gpu_p.to_bytes(), cpu_p.to_bytes(), "committed proof bytes");

    let inp = states(256, 9);
    let trace = accel.trace_checked(Variant::Keccak24, &inp).unwrap();
    let cpu_trace = cpu::keccak_trace_bitsliced(Variant::Keccak24, &inp).unwrap();
    for layer in [0, 7, 24] {
        let got: Vec<u64> = trace.layer_checked(layer).unwrap().concat();
        let want: Vec<u64> = (0..4).flat_map(|b| cpu_trace[(b * 25 + layer) * 1600..(b * 25 + layer + 1) * 1600].to_vec()).collect();
        assert_eq!(got, want, "layer {layer}");
    }
    // The final states and the boundary layers' contractions against their definitions: the
    // top claim's (packs of one, the output layer), the bottom reduction's (packs of sixteen,
    // the input layer, past the eight variables the table takes, so with folds) and a middle
    // layer's.
    {
        use dsig_binfield::BinExt;
        use dsig_field::poly::eq_table;
        let inp = states(1 << 13, 41);
        let trace = accel.trace_checked(Variant::Keccak24, &inp).unwrap();
        let cpu_trace = cpu::keccak_trace_bitsliced(Variant::Keccak24, &inp).unwrap();
        let finals: Vec<State> = cpu::keccak_states(Variant::Keccak24, &inp).unwrap().chunks(25).map(|c| c[24]).collect();
        assert_eq!(trace.outputs_checked().unwrap(), finals);
        let bit = |layer: usize, inst: usize, j: usize| (cpu_trace[((inst / 64) * 25 + layer) * 1600 + j] >> (inst % 64)) & 1 == 1;
        let mut rng = SplitMix64::new(5);
        for (layer, pack) in [(24, 1), (0, 16), (7, 16)] {
            let point: Vec<BinExt> =
                (0..(inp.len() / pack).trailing_zeros()).map(|_| BinExt(core::array::from_fn(|_| dsig_binfield::GF2_64(rng.next_u64())))).collect();
            let eq = eq_table(&point);
            let got = trace.fold_instances_checked(layer, pack, &point).unwrap();
            assert_eq!(got.len(), pack * 1600);
            for i in 0..pack {
                for j in 0..1600 {
                    let want = (0..eq.len()).filter(|&y| bit(layer, pack * y + i, j)).fold(BinExt::ZERO, |a, y| a ^ eq[y]);
                    assert_eq!(got[i * 1600 + j], want, "layer {layer}, pack {pack}, place {i}, position {j}");
                }
            }
        }
        assert!(matches!(trace.fold_instances_checked::<BinExt>(0, 4, &[]), Err(Error::Shape(_))));
    }
    // The table's pack round against its definition, with the q(1) terms the prover asks for
    // when a pack coordinate is zero, and a fold.
    {
        use dsig_binfield::BinExt;
        use dsig_field::keccak::bitsliced::maps;
        let inp = states(1 << 10, 31);
        let trace = accel.trace_checked(Variant::Keccak24, &inp).unwrap();
        let mut rng = SplitMix64::new(4);
        let mut ext = || BinExt(core::array::from_fn(|_| dsig_binfield::GF2_64(rng.next_u64())));
        let coef: Vec<BinExt> = (0..256).map(|_| ext()).collect();
        let w: Vec<BinExt> = (0..1600).map(|_| ext()).collect();
        let lin: Vec<BinExt> = (0..1600).map(|_| ext()).collect();
        trace.table_checked(9, &coef, &w, &lin).unwrap();
        let rows = trace.rows_checked(None).unwrap();
        assert_eq!(rows.len(), 4 * 1600);
        let m = maps();
        let q = |r: &[BinExt]| (0..1600).fold(BinExt::ZERO, |a, j| a ^ w[j] * r[m.next1[j] as usize] * r[m.next2[j] as usize]);
        let dot = |r: &[BinExt]| (0..1600).fold(BinExt::ZERO, |a, j| a ^ lin[j] * r[j]);
        let round = |rows: &[BinExt], got: &[[BinExt; 3]]| {
            assert_eq!(got.len(), rows.len() / 3200);
            for (a, g) in got.iter().enumerate() {
                let (r0, r1) = (&rows[2 * a * 1600..(2 * a + 1) * 1600], &rows[(2 * a + 1) * 1600..(2 * a + 2) * 1600]);
                let d: Vec<BinExt> = r0.iter().zip(r1).map(|(x, y)| *x ^ *y).collect();
                assert_eq!(*g, [q(r0) ^ dot(r0), q(r1) ^ dot(r1), q(&d)], "pair {a}");
            }
        };
        round(&rows, &trace.pack_round_checked(None, true).unwrap());
        // A round after a fold folds first; the rows after it are the folded ones.
        let x = ext();
        let folded: Vec<BinExt> = (0..2 * 1600)
            .map(|k| {
                let (a, j) = (k / 1600, k % 1600);
                let (r0, r1) = (rows[2 * a * 1600 + j], rows[(2 * a + 1) * 1600 + j]);
                r0 ^ x * (r0 ^ r1)
            })
            .collect();
        round(&folded, &trace.pack_round_checked(Some(x), true).unwrap());
        assert_eq!(trace.rows_checked::<BinExt>(None).unwrap(), folded);
        let y = ext();
        let last: Vec<BinExt> = (0..1600).map(|j| folded[j] ^ y * (folded[j] ^ folded[1600 + j])).collect();
        assert_eq!(trace.rows_checked(Some(y)).unwrap(), last);
    }
    assert!(matches!(trace.layer_checked(25), Err(Error::Shape(_))));
    assert!(matches!(accel.trace_checked(Variant::Keccak24, &states(128, 1)), Err(Error::Shape(_))));
    assert!(matches!(accel.trace_checked(Variant::Keccak24Checkpointed, &states(256, 1)), Err(Error::Unsupported(_))));
}

/// The same through the GPU service ([`dsig_vulkan::service::with_service`]): the trace and the
/// layer passes run on the service thread, the proof has the CPU's bytes.
#[test]
fn keccak_gkr_through_the_gpu_service_has_the_cpu_proof_bytes() {
    use dsig_binfield::BinTarget;
    use dsig_keccak_gkr::{prove, prove_committed};
    use dsig_vulkan::service::{GpuService, with_service};

    if gpu("keccak_gkr_service").is_none() {
        return;
    }
    let service = GpuService::start().unwrap();
    let client = service.client();
    let inp = states(1 << 9, 77);
    let t = || BinTranscript::new(b"dsig-vulkan/keccak-gkr-service");
    let cpu = prove(Variant::Keccak24, b"stmt", &inp, &mut t());
    let (gpu, _) = with_service(&client, || prove(Variant::Keccak24, b"stmt", &inp, &mut t())).unwrap();
    assert_eq!(gpu.0, cpu.0);
    assert_eq!(gpu.1.to_bytes(), cpu.1.to_bytes());
    assert_eq!(client.keccak_gkr_stats().grid_calls, 24);
    let (cpu_o, cpu_p) = prove_committed(Variant::TurboShake12, &inp, BinTarget::Classical128, dsig_binfield::Destination::Offchain, &mut t()).unwrap();
    let ((gpu_o, gpu_p), _) =
        with_service(&client, || prove_committed(Variant::TurboShake12, &inp, BinTarget::Classical128, dsig_binfield::Destination::Offchain, &mut t()).unwrap()).unwrap();
    assert_eq!(gpu_o, cpu_o);
    assert_eq!(gpu_p.to_bytes(), cpu_p.to_bytes());
    assert_eq!(client.keccak_gkr_stats().traces, 2);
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

fn upload_outerlab_crs_helper(dev: &Device, params: &OuterLab71Params) -> dsig_vulkan::ring::GpuCrs {
    let s = params.shape;
    let cols = GENERAL_LIMBS * s.n_col;
    let mut mat = Vec::with_capacity(s.kappa_1 * cols * CRT71_LEN);
    for r in 0..s.kappa_1 {
        for c in 0..cols {
            mat.extend_from_slice(&params.a_ntt[r][c].0.map(Fp::value));
        }
    }
    dev.upload_outerlab_crs_raw(s.m_rows, s.n_col, s.kappa_1, GENERAL_LIMBS, &mat).unwrap()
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
fn outerlab_tier1_matches_commit_fp_and_rejects_bad_witness() {
    let Some(dev) = gpu("outerlab_tier1") else { return };
    let mut rng = SplitMix64::new(31);
    for num_vars in [12usize, 13, 16] {
        let params = OuterLab71Params::setup_for_tier(num_vars, SecurityTier::Everyday80, [num_vars as u8; 32]).unwrap();
        let crs = upload_outerlab_crs_helper(&dev, &params);
        let mut evals: Vec<Fp> = (0..1usize << num_vars).map(|_| rng.fp()).collect();
        for (i, v) in [P - 1, (P - 1) / 2, P.div_ceil(2), 0, 1, 1023, 1024, 1025, P - 1024].into_iter().enumerate() {
            evals[i] = Fp::from_canonical(v).unwrap();
        }
        let state = dsig_lattice_pcs::commit::commit_fp(&params, &evals, [9; 32]);
        let crt_words = dev.outerlab_tier1_crt_fp(&crs, &evals).unwrap();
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
        let bad_t1 = reduce_tier1_crt(&dev.outerlab_tier1_crt_fp(&crs, &tampered).unwrap(), params.shape.m_rows, params.shape.kappa_1);
        assert_ne!(bad_t1, state.tier1);

        let mut raw: Vec<u64> = evals.iter().map(|f| f.value()).collect();
        raw[300] = P + 5;
        assert_eq!(dev.outerlab_tier1_crt_words(&crs, &raw), Err(Error::NonCanonical { index: 300, count: 1 }));
        assert!(matches!(dev.outerlab_tier1_crt_fp(&crs, &evals[..64]), Err(Error::Shape(_))));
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

#[test]
fn dense_session_on_words_has_the_cpu_messages() {
    use dsig_binfield::poly::{WordBitMap, fold};
    use dsig_binfield::{BinExt, GF2_64};
    use dsig_vulkan::sumcheck::GpuDenseSumcheck;

    let Some(dev) = gpu("dense_session_on_words") else { return };
    if !dev.info().has_subgroup_size_control_32 {
        eprintln!("dense_session_on_words: skipped (no subgroup size 32 control)");
        return;
    }
    let mut rng = SplitMix64::new(0x3070_5D5E_u64);
    let rand_ext = |rng: &mut SplitMix64| BinExt(core::array::from_fn(|_| GF2_64(rng.next_u64())));
    for (log_n, thresh) in [(6usize, 4usize), (13, 1024), (18, 1024)] {
        let n = 1usize << log_n;
        let eq6: [BinExt; 64] = core::array::from_fn(|_| rand_ext(&mut rng));
        let w: Vec<BinExt> = (0..n).map(|_| rand_ext(&mut rng)).collect();
        // Zero words, single bits, all ones and random words.
        let words: Vec<u64> = (0..n)
            .map(|i| match i % 5 {
                0 => 0,
                1 => 1u64 << (i % 64),
                2 => u64::MAX,
                _ => rng.next_u64(),
            })
            .collect();
        let map = WordBitMap::new(&eq6);
        let mut m_cpu: Vec<BinExt> = words.iter().map(|&x| map.eval(x)).collect();
        let mut w_cpu = w.clone();
        let mut session = GpuDenseSumcheck::start_c02_on_words_with_threshold(&dev, &w, &words, &eq6, thresh).unwrap();
        for round in 0..log_n {
            let [c0, _, c2] = session.round_pair_products().unwrap();
            assert_eq!([c0, c2], dsig_binfield::ext::pair_products_c02(&w_cpu, &m_cpu), "log_n={log_n} round={round}");
            let r = rand_ext(&mut rng);
            session.bind_checked(r).unwrap();
            w_cpu = fold(&w_cpu, r);
            m_cpu = fold(&m_cpu, r);
        }
        assert_eq!(session.final_wm(), Some((w_cpu[0], m_cpu[0])), "final log_n={log_n}");
    }
}

/// A dense session's rounds run on the device in one submission, each challenge drawn there from
/// the transcript (`GpuDenseSumcheck::run_rounds`), have the host loop's messages, challenges,
/// duplex after the last device round and tail tables: transcripts with every pending length, in
/// the middle of a squeeze and at its end, with and without pads, from a plain and a fused start,
/// several table sizes and thresholds; and with given challenges the host's messages and tail.
#[test]
fn device_rounds_have_the_host_transcript() {
    let Some(dev) = gpu("device_rounds") else { return };
    if !dev.info().has_subgroup_size_control_32 {
        eprintln!("device_rounds: skipped (no subgroup size 32 control)");
        return;
    }
    device_rounds_have_the_host_transcript_at::<dsig_binfield::BinExt>(&dev);
    device_rounds_have_the_host_transcript_at::<dsig_binfield::BinExt192>(&dev);
}

fn device_rounds_have_the_host_transcript_at<E: dsig_binfield::ChallengeField>(dev: &Device) {
    use dsig_binfield::ext::pair_products_c02;
    use dsig_binfield::poly::fold;
    use dsig_binfield::GF2_64;
    use dsig_vulkan::sumcheck::{GpuDenseSumcheck, RoundChallenges};

    let mut rng = SplitMix64::new(0xD0_0B1E_u64);
    let rand_ext = |rng: &mut SplitMix64| E::from_words(&(0..E::WORDS).map(|_| GF2_64(rng.next_u64())).collect::<Vec<_>>());
    // (log n, tail threshold, words absorbed before, words drawn before them, pads, fused start)
    let mut cases = Vec::new();
    for pending in 0..=17usize {
        cases.push((11usize, 64usize, pending, 0usize, pending % 2 == 1, pending % 3 == 0));
    }
    for drawn in [1usize, 5, 16, 17, 18, 34] {
        cases.push((10, 16, 0, drawn, drawn % 2 == 0, false));
        cases.push((10, 16, 3, drawn, true, true));
    }
    cases.extend([(4, 2, 2, 0, false, false), (16, 1024, 7, 2, true, false), (20, 1024, 1, 0, false, true), (13, 2, 15, 3, true, true)]);
    for (case, &(log_n, thresh, pending, drawn, padded, fused)) in cases.iter().enumerate() {
        let n = 1usize << log_n;
        let w: Vec<E> = (0..n).map(|_| if rng.next_u64() % 4 == 0 { E::ZERO } else { rand_ext(&mut rng) }).collect();
        let m: Vec<E> = (0..n).map(|_| rand_ext(&mut rng)).collect();
        let mut t = BinTranscript::new(b"dsig-vulkan/device-rounds");
        for _ in 0..drawn {
            t.draw_word();
        }
        for _ in 0..pending {
            t.absorb_word(b"w", rng.next_u64());
        }
        let pads: Vec<E> = if padded { (0..2 * log_n).map(|_| rand_ext(&mut rng)).collect() } else { Vec::new() };
        let start = RoundChallenges::Duplex { duplex: t.device_duplex().unwrap(), pads: pads.clone() };
        // The host loop: message, padded message absorbed, challenge drawn, tables folded.
        let (mut wc, mut mc) = (w.clone(), m.clone());
        let (mut msgs, mut rs, mut duplexes, mut tables) = (Vec::new(), Vec::new(), Vec::new(), Vec::new());
        for round in 0..log_n {
            let msg = pair_products_c02(&wc, &mc);
            let sent = if padded { [msg[0] + pads[2 * round], msg[1] + pads[2 * round + 1]] } else { msg };
            t.absorb_ext(b"round", &sent);
            let r = t.challenge_field::<E>();
            wc = fold(&wc, r);
            mc = fold(&mc, r);
            msgs.push(msg);
            rs.push(r);
            duplexes.push(t.device_duplex().unwrap());
            tables.push((wc.clone(), mc.clone()));
        }
        let mut session = if fused {
            GpuDenseSumcheck::start_fused_round0_with_threshold(dev, &w, &m, thresh).unwrap()
        } else {
            GpuDenseSumcheck::start_c02_with_threshold(dev, &w, &m, thresh).unwrap()
        };
        let ran = session.run_rounds(&start).unwrap();
        let k = ran.messages.len();
        let at = format!("case {case}: log n {log_n}, threshold {thresh}, {pending} pending, {drawn} drawn, pads {padded}, fused {fused}");
        assert_eq!(n >> k, if n <= thresh { n } else { (thresh + 1).next_power_of_two() / 2 }, "{at}: rounds on the device");
        assert_eq!(ran.messages, msgs[..k], "{at}: messages");
        assert_eq!(ran.challenges, rs[..k], "{at}: challenges");
        if k > 0 {
            assert_eq!(ran.duplex, duplexes[k - 1], "{at}: duplex after the last device round");
            assert_eq!(ran.tail, tables[k - 1], "{at}: tail tables");
        } else {
            assert_eq!(ran.tail, (w.clone(), m.clone()), "{at}: host session tables");
        }
        // Given challenges: the same messages and tail, the transcript untouched.
        let mut session = GpuDenseSumcheck::start_c02_with_threshold(dev, &w, &m, thresh).unwrap();
        let given = session.run_rounds(&RoundChallenges::Given(rs.clone())).unwrap();
        assert_eq!(given.messages, msgs[..k], "{at}: messages at given challenges");
        assert_eq!(given.challenges, rs[..k], "{at}: given challenges");
        if k > 0 {
            assert_eq!(given.tail, tables[k - 1], "{at}: tail at given challenges");
        }
    }
}

/// A session whose `w` the device builds from streams (blocks of `2^11` entries, streams over
/// several blocks, partial last rows) and points (repeated indices, a run at one index) has the
/// messages of the same table built on the host.
#[test]
fn dense_session_on_streams_and_points_has_the_cpu_messages() {
    let Some(dev) = gpu("dense_session_on_streams_and_points") else { return };
    if !dev.info().has_subgroup_size_control_32 {
        eprintln!("dense_session_on_streams_and_points: skipped (no subgroup size 32 control)");
        return;
    }
    dense_session_on_streams_and_points_has_the_cpu_messages_at::<dsig_binfield::BinExt>(&dev);
    dense_session_on_streams_and_points_has_the_cpu_messages_at::<dsig_binfield::BinExt192>(&dev);
}

fn dense_session_on_streams_and_points_has_the_cpu_messages_at<E: dsig_binfield::ChallengeField>(dev: &Device) {
    use dsig_binfield::poly::{WordBitMap, fold};
    use dsig_binfield::GF2_64;
    use dsig_vulkan::sumcheck::{GpuDenseSumcheck, WeightStreams};

    let mut rng = SplitMix64::new(0x5EA7_2B01_u64);
    let rand_ext = |rng: &mut SplitMix64| E::from_words(&(0..E::WORDS).map(|_| GF2_64(rng.next_u64())).collect::<Vec<_>>());
    for log_n in [13usize, 18] {
        let n = 1usize << log_n;
        let block = 1usize << 11;
        // (base, count, step_log): one over every block, unaligned and partial ones, a one-entry one.
        let shapes = [(0usize, n, 4u32), (37, 5000, 3), (n - 300, 300, 3), (4096, 1, 0), (100, 2048, 10)];
        let (mut desc, mut tables) = (Vec::new(), Vec::new());
        let mut per_block = vec![Vec::new(); n / block];
        for (id, &(base, count, step_log)) in shapes.iter().enumerate() {
            let lo_at = tables.len();
            tables.extend((0..1usize << step_log).map(|_| rand_ext(&mut rng)));
            let s_at = tables.len();
            tables.extend((0..count.div_ceil(1 << step_log)).map(|_| rand_ext(&mut rng)));
            desc.extend([base, count, step_log as usize, lo_at, s_at, 0].map(|x| x as u32));
            for ids in &mut per_block[base / block..(base + count).div_ceil(block)] {
                ids.push(id as u32);
            }
        }
        let mut routes = Vec::new();
        let mut at = 0u32;
        for ids in &per_block {
            routes.push(at);
            at += ids.len() as u32;
        }
        routes.push(at);
        routes.extend(per_block.into_iter().flatten());
        let mut points: Vec<u32> = (0..3000).map(|_| (rng.next_u64() % n as u64) as u32).collect();
        points.extend([7, 7, 7, (n - 1) as u32, 7]);
        let point_values: Vec<E> = points.iter().map(|_| rand_ext(&mut rng)).collect();
        let streams = WeightStreams { desc, routes, tables, block_log: 11, blocks: (n / block) as u32, points, point_values };
        let eq6: [E; 64] = core::array::from_fn(|_| rand_ext(&mut rng));
        let words: Vec<u64> = (0..n).map(|i| if i % 3 == 0 { 0 } else { rng.next_u64() }).collect();
        let map = WordBitMap::new(&eq6);
        let mut m_cpu: Vec<E> = words.iter().map(|&x| map.eval(x)).collect();
        let mut w_cpu = streams.to_vec(n);
        let mut session = GpuDenseSumcheck::start_c02_streams_with_threshold(dev, &streams, dsig_vulkan::wiring::BlockWords::Host(&words), &eq6, 1024).unwrap();
        for round in 0..log_n {
            let [c0, _, c2] = session.round_pair_products().unwrap();
            assert_eq!([c0, c2], dsig_binfield::ext::pair_products_c02(&w_cpu, &m_cpu), "log_n={log_n} round={round}");
            let r = rand_ext(&mut rng);
            session.bind_checked(r).unwrap();
            w_cpu = fold(&w_cpu, r);
            m_cpu = fold(&m_cpu, r);
        }
        assert_eq!(session.final_wm(), Some((w_cpu[0], m_cpu[0])), "final log_n={log_n}");
    }
}

/// The packed wiring blocks on the device: the blocks the copy lists' runs meet, and the runs
/// counted and placed by the device, are the host's classification of them (in-word runs of
/// packed blocks by key, the rest left to the host), and each block's cross sums and the messages of its sum-check on the weights the
/// device builds at the group scales equal the host's, with host entries in bit groups, in the
/// device's run keys and in groups of their own, and with entries the device writes from affine
/// runs and row terms beside them in shared and new groups; one block finishes on the host; row
/// terms whose ops' counts are not their numbers of terms are reported.
#[test]
fn wiring_blocks_have_the_cpu_entries_sums_and_messages() {
    let Some(dev) = gpu("wiring_blocks") else { return };
    if !dev.info().has_subgroup_size_control_32 {
        eprintln!("wiring_blocks: skipped (no subgroup size 32 control)");
        return;
    }
    wiring_blocks_have_the_cpu_entries_sums_and_messages_at::<dsig_binfield::BinExt>(&dev);
    wiring_blocks_have_the_cpu_entries_sums_and_messages_at::<dsig_binfield::BinExt192>(&dev);
}

fn wiring_blocks_have_the_cpu_entries_sums_and_messages_at<E: dsig_binfield::ChallengeField>(dev: &Device) {
    use dsig_binfield::poly::{WordBitMap, fold};
    use dsig_binfield::GF2_64;
    use dsig_vulkan::wiring::{BlockExpand, BlockPlan, BlockWords, CopyLists, KEYS, Overflow, RAW_OTHER, RowTerms, WiringBlocks};
    use std::collections::{BTreeMap, BTreeSet};

    let mut rng = SplitMix64::new(0x0517_2026_u64);
    let ext = |rng: &mut SplitMix64| E::from_words(&(0..E::WORDS).map(|_| GF2_64(rng.next_u64())).collect::<Vec<_>>());
    // (first bit, vars, packed slot); the table has 20,480 bits.
    let blocks = [(0u32, 14u32, Some(0u32)), (16384, 10, None), (17408, 10, Some(1)), (18432, 11, Some(2))];
    let cover: Vec<(u32, u32, Option<u32>)> = blocks.iter().map(|&(f, v, s)| (f, f + (1 << v) - 1, s)).collect();
    let bits = 20480u64;
    let tables: Vec<E> = (0..400).map(|_| ext(&mut rng)).collect();
    let factors = [(0u32, 100u32, 3u32), (16, 250, 2)];
    let words_list: Vec<u32> = (0..2 * 1000).map(|_| (rng.next_u64() % (bits / 64)) as u32).collect();
    let mut subwords_list = Vec::new();
    for _ in 0..600 {
        let len = 1 + rng.next_u64() % 64;
        subwords_list.extend([(rng.next_u64() % (bits - len)) as u32, (rng.next_u64() % (bits - len)) as u32, len as u32]);
    }
    // The host's classification: per slot, raw group -> entries; and the runs left to the host.
    let mut want_entries: Vec<BTreeMap<u32, Vec<[u32; 3]>>> = vec![BTreeMap::new(); 3];
    let mut want_over = Vec::new();
    for (list, n) in [(0u8, 1000usize), (1, 600)] {
        let (lo_at, hi_at, lv) = factors[list as usize];
        for k in 0..n {
            for side in 0..2u8 {
                let (pos, len) = if list == 0 {
                    (words_list[2 * k + side as usize] << 6, 64)
                } else {
                    (subwords_list[3 * k + side as usize], subwords_list[3 * k + 2])
                };
                let c = cover.iter().rposition(|b| b.0 <= pos).unwrap();
                let (first, last, slot) = cover[c];
                match slot {
                    Some(slot) if pos % 64 + len <= 64 && pos + len - 1 <= last => {
                        let entry = [(pos - first) >> 6, hi_at + ((k as u32) >> lv), lo_at + (k as u32 & ((1 << lv) - 1))];
                        want_entries[slot as usize].entry(64 + 65 * (pos % 64) + len).or_default().push(entry);
                    }
                    _ => want_over.push(Overflow { list, side, k: k as u32 }),
                }
            }
        }
    }
    // The blocks the runs meet, then the counts once the packed blocks have their slots.
    let mut want_touched = vec![false; cover.len()];
    for (list, n) in [(0usize, 1000usize), (1, 600)] {
        for k in 0..n {
            for side in 0..2 {
                let (pos, len) = if list == 0 { (words_list[2 * k + side] << 6, 64) } else { (subwords_list[3 * k + side], subwords_list[3 * k + 2]) };
                for (c, b) in cover.iter().enumerate() {
                    want_touched[c] |= b.0 <= pos + len - 1 && pos <= b.1;
                }
            }
        }
    }
    let lists = CopyLists { words: &words_list, subwords: &subwords_list, factors };
    let ranges: Vec<(u32, u32)> = cover.iter().map(|c| (c.0, c.1)).collect();
    let (mut device, touched) = WiringBlocks::touch(dev, Some(lists), &ranges).unwrap();
    assert_eq!(touched, want_touched, "blocks the runs meet");
    let slots: Vec<Option<u32>> = cover.iter().map(|c| c.2).collect();
    let counts = device.count(&slots, 3).unwrap();
    let mut over = counts.overflow.expect("the overflow fits");
    over.sort_by_key(|o| (o.list, o.k, o.side));
    want_over.sort_by_key(|o| (o.list, o.k, o.side));
    assert_eq!(over, want_over, "runs left to the host");
    for (slot, groups) in want_entries.iter().enumerate() {
        for key in 0..KEYS {
            let want = groups.get(&(64 + key as u32)).map_or(0, |e| e.len() as u32);
            assert_eq!(counts.keys[slot * KEYS + key], want, "slot {slot} key {key}");
        }
    }
    // Host entries: bit groups, some of the device's keys and groups of their own.
    let words: Vec<Vec<u64>> = [256usize, 16, 32].iter().map(|&n| (0..n).map(|i| if i % 7 == 0 { u64::MAX } else { rng.next_u64() }).collect()).collect();
    let mut host: Vec<Vec<(u32, Vec<u32>)>> = Vec::new();
    for (slot, w) in words.iter().enumerate() {
        let mut raws: BTreeSet<u32> = [3u32, 63, 64 + 64, RAW_OTHER, RAW_OTHER + 2].into_iter().collect();
        raws.extend(want_entries[slot].keys().take(2));
        let groups: Vec<(u32, Vec<u32>)> = raws
            .into_iter()
            .map(|raw| {
                let n = 1 + rng.next_u64() % 40;
                let t: Vec<u32> = (0..n).flat_map(|_| [(rng.next_u64() % w.len() as u64) as u32, (rng.next_u64() % 400) as u32, (rng.next_u64() % 400) as u32]).collect();
                (raw, t)
            })
            .collect();
        host.push(groups);
    }
    // Slot 0's compact entries: affine runs (a stride of 0, a run of nothing, a group of the
    // host's) and row terms of three ops (two in groups of the host's), 30 rows of three sides.
    let runs: Vec<[u32; 6]> = vec![[5, 3, 7, 20, 10, 50], [RAW_OTHER + 7, 100, 0, 5, 200, 3], [64 + 64, 0, 1, 256, 100, 399], [9, 4, 1, 0, 0, 0], [5, 200, 2, 28, 300, 7]];
    let ops: [(u32, u32); 3] = [(17, 3), (900, RAW_OTHER + 9), (5000, 63)];
    let (mut terms, mut offsets) = (Vec::new(), vec![0u32]);
    for _ in 0..90 {
        for _ in 0..rng.next_u64() % 4 {
            terms.extend([(rng.next_u64() % 256) as u32, ops[(rng.next_u64() % 3) as usize].0]);
        }
        offsets.push((terms.len() / 2) as u32);
    }
    let op_counts: Vec<(u32, u32, u32)> = ops.iter().map(|&(op, g)| (op, g, terms.chunks_exact(2).filter(|t| t[1] == op).count() as u32)).collect();
    let (a_at, b_at) = (0u32, 390u32);
    let mut want_expanded: BTreeMap<u32, Vec<[u32; 3]>> = BTreeMap::new();
    for r in &runs {
        for i in 0..r[3] {
            want_expanded.entry(r[0]).or_default().push([r[1] + i * r[2], r[4] + i, r[5]]);
        }
    }
    for u in 0..90usize {
        for t in terms[2 * offsets[u] as usize..2 * offsets[u + 1] as usize].chunks_exact(2) {
            let g = ops.iter().find(|o| o.0 == t[1]).unwrap().1;
            want_expanded.entry(g).or_default().push([t[0], a_at + u as u32 / 3, b_at + u as u32 % 3]);
        }
    }
    let expand = || BlockExpand {
        runs: runs.clone(),
        rows: vec![RowTerms { terms: &terms, offsets: &offsets, sides: 3, a_at, b_at, ops: op_counts.clone() }],
    };
    let plans: Vec<BlockPlan<'_>> =
        words.iter().zip(&host).enumerate().map(|(slot, (w, h))| BlockPlan { words: BlockWords::Host(w), host: h.clone(), expand: (slot == 0).then(expand) }).collect();
    let placed = device.place(&plans, &tables).unwrap();
    for (slot, (block, w)) in placed.iter().zip(&words).enumerate() {
        // Every group's entries, host's and device's, in the device's group order.
        let mut groups: BTreeMap<u32, Vec<[u32; 3]>> = (0..64).map(|g| (g, Vec::new())).collect();
        for (raw, t) in &host[slot] {
            groups.entry(*raw).or_default().extend(t.chunks_exact(3).map(|e| [e[0], e[1], e[2]]));
        }
        for (raw, e) in &want_entries[slot] {
            groups.entry(*raw).or_default().extend(e);
        }
        if slot == 0 {
            for (raw, e) in &want_expanded {
                groups.entry(*raw).or_default().extend(e);
            }
        }
        assert_eq!(block.raw, groups.keys().copied().collect::<Vec<_>>(), "slot {slot} raw groups");
        let mut want = vec![E::ZERO; 64 * groups.len()];
        let scales: Vec<E> = groups.keys().map(|_| ext(&mut rng)).collect();
        let mut w_cpu = vec![E::ZERO; w.len()];
        for (g, entries) in groups.values().enumerate() {
            for e in entries {
                let v = tables[e[1] as usize] * tables[e[2] as usize];
                for j in 0..64 {
                    if w[e[0] as usize] >> j & 1 == 1 {
                        want[64 * g + j] += v;
                    }
                }
                w_cpu[e[0] as usize] += v * scales[g];
            }
        }
        assert_eq!(block.sums, want, "slot {slot} cross sums");
        let eq6: [E; 64] = core::array::from_fn(|_| ext(&mut rng));
        let map = WordBitMap::new(&eq6);
        let mut m_cpu: Vec<E> = w.iter().map(|&x| map.eval(x)).collect();
        let tail = if slot == 1 { 1024 } else { 4 };
        let mut session = device.sumcheck(slot, &scales, &eq6, tail).unwrap();
        for round in 0..w.len().trailing_zeros() {
            let [c0, _, c2] = session.round_pair_products().unwrap();
            assert_eq!([c0, c2], dsig_binfield::ext::pair_products_c02(&w_cpu, &m_cpu), "slot {slot} round {round}");
            let r = ext(&mut rng);
            session.bind_checked(r).unwrap();
            w_cpu = fold(&w_cpu, r);
            m_cpu = fold(&m_cpu, r);
        }
        assert_eq!(session.final_wm(), Some((w_cpu[0], m_cpu[0])), "slot {slot} final");
    }
    // An op's count one short of its terms (and the next one over) is reported.
    let mut wrong = op_counts.clone();
    wrong[0].2 -= 1;
    wrong[1].2 += 1;
    let (mut device, _) = WiringBlocks::touch(dev, None, &[(0, 256 * 64 - 1)]).unwrap();
    device.count(&[Some(0)], 1).unwrap();
    let plan = BlockPlan { words: BlockWords::Host(&words[0]), host: Vec::new(), expand: Some(BlockExpand { runs: Vec::new(), rows: vec![RowTerms { terms: &terms, offsets: &offsets, sides: 3, a_at, b_at, ops: wrong }] }) };
    assert!(device.place(&[plan], &tables).is_err(), "ops' counts that are not their terms'");
}

/// A packed zerocheck region's 729 bit sums on the device equal their definition on the host:
/// `sum_row e(row) (A_v B_v + C_v)` at every point of `{0, 1, inf}^6`, with the row weight from
/// its two factors, with and without a live mask and a `C` side.
#[test]
fn zerocheck_bit_sums_have_the_cpu_sums() {
    let Some(dev) = gpu("zerocheck_bit_sums") else { return };
    if !dev.info().has_subgroup_size_control_32 {
        eprintln!("zerocheck_bit_sums: skipped (no subgroup size 32 control)");
        return;
    }
    zerocheck_bit_sums_have_the_cpu_sums_at::<dsig_binfield::BinExt>(&dev);
    zerocheck_bit_sums_have_the_cpu_sums_at::<dsig_binfield::BinExt192>(&dev);
}

fn zerocheck_bit_sums_have_the_cpu_sums_at<E: dsig_binfield::ChallengeField>(dev: &Device) {
    use dsig_binfield::GF2_64;
    use dsig_vulkan::zerocheck::{BIT_SUM_POINTS, ZerocheckWords};

    let mut rng = SplitMix64::new(0xB175_2026_u64);
    let ext = |rng: &mut SplitMix64| E::from_words(&(0..E::WORDS).map(|_| GF2_64(rng.next_u64())).collect::<Vec<_>>());
    // The bit polynomial of `word` at the point `v` (digit 2: the sum of both halves, or zero).
    let at = |word: u64, v: usize, leading: bool| -> bool {
        let (mut base, mut free, mut v) = (0usize, 0usize, v);
        for k in 0..6 {
            match v % 3 {
                1 => base |= 1 << k,
                2 => free |= 1 << k,
                _ => {}
            }
            v /= 3;
        }
        if free != 0 && !leading {
            return false;
        }
        let mut bit = false;
        let mut s = 0usize;
        loop {
            bit ^= (word >> (base | s)) & 1 == 1;
            s = s.wrapping_sub(free) & free;
            if s == 0 {
                break;
            }
        }
        bit
    };
    for (lo_log, hi_len, has_c, live) in [(7u32, 64usize, true, Some(5u32)), (6, 32, false, None), (12, 4, true, Some(12))] {
        let rows = (1usize << lo_log) * hi_len;
        let word = |rng: &mut SplitMix64, i: usize| if i % 9 == 0 { 0 } else { rng.next_u64() };
        let a: Vec<u64> = (0..rows).map(|i| word(&mut rng, i)).collect();
        let b: Vec<u64> = (0..rows).map(|i| word(&mut rng, i + 1)).collect();
        let c: Vec<u64> = if has_c { (0..rows).map(|i| word(&mut rng, i + 2)).collect() } else { Vec::new() };
        let lo: Vec<E> = (0..1usize << lo_log).map(|_| ext(&mut rng)).collect();
        let hi: Vec<E> = (0..hi_len).map(|_| ext(&mut rng)).collect();
        let mask: Vec<u64> = live.map_or(Vec::new(), |p| (0..(1usize << p).div_ceil(64)).map(|_| rng.next_u64()).collect());
        let mut want = vec![E::ZERO; BIT_SUM_POINTS];
        for row in 0..rows {
            if let Some(p) = live {
                let i = row & ((1 << p) - 1);
                if mask[i / 64] >> (i % 64) & 1 == 0 {
                    continue;
                }
            }
            let e = lo[row & ((1 << lo_log) - 1)] * hi[row >> lo_log];
            for (v, w) in want.iter_mut().enumerate() {
                let cv = has_c && at(c[row], v, false);
                if (at(a[row], v, true) && at(b[row], v, true)) ^ cv {
                    *w += e;
                }
            }
        }
        let words = ZerocheckWords::upload(dev, &a, &b, &c).unwrap();
        let got = words.bit_sums(&lo, &hi, live.map(|p| (&mask[..], p))).unwrap();
        assert_eq!(got, want, "lo 2^{lo_log}, {hi_len} high, C {has_c}, live {live:?}");
    }
}

#[test]
fn zerocheck_rounds_on_the_gpu_have_the_cpu_sums() {
    use dsig_binfield::poly::{WordBitMap, eq_table, fold};
    use dsig_binfield::{BinExt, GF2_64};
    use dsig_vulkan::zerocheck::GpuZerocheck;

    let Some(dev) = gpu("zerocheck_rounds") else { return };
    if !dev.info().has_subgroup_size_control_32 {
        eprintln!("zerocheck_rounds: skipped (no subgroup size 32 control)");
        return;
    }
    let mut rng = SplitMix64::new(0x2E40_C4EC_u64);
    let ext = |rng: &mut SplitMix64| BinExt(core::array::from_fn(|_| GF2_64(rng.next_u64())));
    // `[T0, Tinf]` of tables `t` with `e_k = eq(tau, k)` factored as low `2^lo_vars` entries.
    let sums = |t: &[Vec<BinExt>; 3], tau: &[BinExt]| -> ([BinExt; 2], Vec<BinExt>, Vec<BinExt>) {
        let k = tau.len().min(12);
        let (lo, hi) = (eq_table(&tau[..k]), eq_table(&tau[k..]));
        let mut out = [BinExt::ZERO; 2];
        for p in 0..t[0].len() / 2 {
            let e = lo[p % lo.len()] * hi[p / lo.len()];
            let c0 = t[2].get(2 * p).copied().unwrap_or(BinExt::ZERO);
            out[0] += e * (t[0][2 * p] * t[1][2 * p] + c0);
            out[1] += e * ((t[0][2 * p] + t[0][2 * p + 1]) * (t[1][2 * p] + t[1][2 * p + 1]));
        }
        (out, lo, hi)
    };
    // 2^18 rows: the first two rounds' sums go in chunks of pairs sharing a high factor.
    for (vars, with_c) in [(7usize, true), (11, false), (15, true), (18, true)] {
        let n = 1usize << vars;
        let eq6: [BinExt; 64] = core::array::from_fn(|_| ext(&mut rng));
        let mut word = |i: usize| match i % 7 { 0 => 0, 1 => u64::MAX, _ => rng.next_u64() };
        let a: Vec<u64> = (0..n).map(&mut word).collect();
        let b: Vec<u64> = (0..n).map(&mut word).collect();
        let c: Vec<u64> = if with_c { (0..n).map(&mut word).collect() } else { Vec::new() };
        let map = WordBitMap::new(&eq6);
        let mut t: [Vec<BinExt>; 3] = [&a, &b, &c].map(|w| w.iter().map(|&x| map.eval(x)).collect());
        let tau: Vec<BinExt> = (0..vars).map(|_| ext(&mut rng)).collect();
        let mut z = GpuZerocheck::start_words(&dev, &a, &b, &c, &eq6).unwrap();
        let (want, lo, hi) = sums(&t, &tau[1..]);
        assert_eq!(z.sums(&lo, &hi).unwrap(), want, "vars={vars} first sums");
        for round in 0..vars - 2 {
            let r = ext(&mut rng);
            for side in t.iter_mut().filter(|x| !x.is_empty()) {
                *side = fold(side, r);
            }
            let has_next = t[0].len() >= 4;
            let rest = &tau[round + 2..];
            let (want, lo, hi) = sums(&t, rest);
            let got = z.bind(r, has_next.then_some((&lo[..], &hi[..]))).unwrap();
            if has_next {
                assert_eq!(got, Some(want), "vars={vars} round={round}");
            }
            assert_eq!(z.len(), t[0].len());
        }
        assert_eq!(z.download().unwrap(), t, "vars={vars} tables");
    }
}

#[test]
fn weighted_zerocheck_rounds_on_the_gpu_have_the_cpu_messages() {
    let Some(dev) = gpu("weighted_zerocheck_rounds") else { return };
    if !dev.info().has_subgroup_size_control_32 {
        eprintln!("weighted_zerocheck_rounds: skipped (no subgroup size 32 control)");
        return;
    }
    weighted_zerocheck_rounds_on_the_gpu_have_the_cpu_messages_at::<dsig_binfield::BinExt>(&dev);
    weighted_zerocheck_rounds_on_the_gpu_have_the_cpu_messages_at::<dsig_binfield::BinExt192>(&dev);
}

fn weighted_zerocheck_rounds_on_the_gpu_have_the_cpu_messages_at<E: dsig_binfield::ChallengeField>(dev: &Device) {
    use dsig_binfield::poly::{WordBitMap, fold};
    use dsig_binfield::GF2_64;
    use dsig_vulkan::zerocheck::GpuZerocheck;

    let mut rng = SplitMix64::new(0x7AB1_E0E5_u64);
    let ext = |rng: &mut SplitMix64| E::from_words(&(0..E::WORDS).map(|_| GF2_64(rng.next_u64())).collect::<Vec<_>>());
    // `sum_k E(n) (A(n) B(n) + C(n))` at the nodes n = 0..=3, each side evaluated as
    // `x(n) = x_{2k} + n (x_{2k} + x_{2k+1})` with `n` the GF(2^64) element `n`.
    let message = |t: &[Vec<E>; 3], e: &[E]| -> [E; 4] {
        core::array::from_fn(|n| {
            let node = E::from_gf64(GF2_64(n as u64));
            let at = |x: &[E], k: usize| x[2 * k] + node * (x[2 * k] + x[2 * k + 1]);
            (0..e.len() / 2).fold(E::ZERO, |acc, k| {
                let c = if t[2].is_empty() { E::ZERO } else { at(&t[2], k) };
                acc + at(e, k) * (at(&t[0], k) * at(&t[1], k) + c)
            })
        })
    };
    for (vars, with_c) in [(7usize, true), (11, false), (15, true)] {
        let n = 1usize << vars;
        let eq6: [E; 64] = core::array::from_fn(|_| ext(&mut rng));
        let mut word = |i: usize| match i % 7 { 0 => 0, 1 => u64::MAX, _ => rng.next_u64() };
        let a: Vec<u64> = (0..n).map(&mut word).collect();
        let b: Vec<u64> = (0..n).map(&mut word).collect();
        let c: Vec<u64> = if with_c { (0..n).map(&mut word).collect() } else { Vec::new() };
        // A weight that is zero on runs of rows, as on the padding rows of a template layout.
        let mut e: Vec<E> = (0..n).map(|i| if i % 13 < 4 { E::ZERO } else { ext(&mut rng) }).collect();
        let map = WordBitMap::new(&eq6);
        let mut t: [Vec<E>; 3] = [&a, &b, &c].map(|w| w.iter().map(|&x| map.eval(x)).collect());
        let mut z = GpuZerocheck::start_words_weighted(dev, &a, &b, &c, &eq6, &e).unwrap();
        assert!(z.sums(&[E::ONE], &[E::ONE]).is_err(), "a weighted session takes no eq factors");
        assert_eq!(z.sums_weighted().unwrap(), message(&t, &e), "vars={vars} first message");
        for round in 0..vars - 2 {
            let r = ext(&mut rng);
            for side in t.iter_mut().filter(|x| !x.is_empty()) {
                *side = fold(side, r);
            }
            e = fold(&e, r);
            let has_next = t[0].len() >= 4;
            let got = z.bind_weighted(r, has_next).unwrap();
            if has_next {
                assert_eq!(got, Some(message(&t, &e)), "vars={vars} round={round}");
            } else {
                assert_eq!(got, None);
            }
            assert_eq!(z.len(), t[0].len());
        }
        assert_eq!(z.download().unwrap(), t, "vars={vars} tables");
        assert_eq!(z.weight().unwrap(), e, "vars={vars} weight");
    }
}

#[test]
fn live_row_weight_built_on_the_gpu_is_the_masked_eq_table() {
    let Some(dev) = gpu("live_row_weight") else { return };
    if !dev.info().has_subgroup_size_control_32 {
        eprintln!("live_row_weight: skipped (no subgroup size 32 control)");
        return;
    }
    live_row_weight_built_on_the_gpu_is_the_masked_eq_table_at::<dsig_binfield::BinExt>(&dev);
    live_row_weight_built_on_the_gpu_is_the_masked_eq_table_at::<dsig_binfield::BinExt192>(&dev);
}

fn live_row_weight_built_on_the_gpu_is_the_masked_eq_table_at<E: dsig_binfield::ChallengeField>(dev: &Device) {
    use dsig_binfield::poly::{eq_table, fold};
    use dsig_binfield::GF2_64;
    use dsig_vulkan::zerocheck::GpuZerocheck;

    let mut rng = SplitMix64::new(0x11FE_0E16_u64);
    let ext = |rng: &mut SplitMix64| E::from_words(&(0..E::WORDS).map(|_| GF2_64(rng.next_u64())).collect::<Vec<_>>());
    // (rows, low factor variables, mask period): one period, and a mask repeated over lanes.
    for (vars, lo_vars, period_log) in [(9usize, 4usize, 9u32), (14, 12, 14), (13, 5, 10)] {
        let n = 1usize << vars;
        let eq6: [E; 64] = core::array::from_fn(|_| ext(&mut rng));
        let words = |rng: &mut SplitMix64| -> Vec<u64> { (0..n).map(|_| rng.next_u64()).collect() };
        let (a, b, c) = (words(&mut rng), words(&mut rng), words(&mut rng));
        let tau: Vec<E> = (0..vars).map(|_| ext(&mut rng)).collect();
        let period = 1usize << period_log;
        let live: Vec<u64> = (0..period.div_ceil(64)).map(|_| rng.next_u64()).collect();
        let is_live = |i: usize| (live[(i % period) / 64] >> (i % 64)) & 1 == 1;
        let eq = eq_table(&tau);
        let e: Vec<E> = (0..n).map(|i| if is_live(i) { eq[i] } else { E::ZERO }).collect();
        let (lo, hi) = (eq_table(&tau[..lo_vars]), eq_table(&tau[lo_vars..]));
        let mut z = GpuZerocheck::start_words_live(dev, &a, &b, &c, &eq6, (&lo, &hi), &live, period_log).unwrap();
        assert_eq!(z.weight().unwrap(), e, "vars={vars} weight");
        let mut want = GpuZerocheck::start_words_weighted(dev, &a, &b, &c, &eq6, &e).unwrap();
        assert_eq!(z.sums_weighted().unwrap(), want.sums_weighted().unwrap(), "vars={vars} first message");
        let r = ext(&mut rng);
        assert_eq!(z.bind_weighted(r, true).unwrap(), want.bind_weighted(r, true).unwrap(), "vars={vars} second message");
        assert_eq!(z.weight().unwrap(), fold(&e, r), "vars={vars} folded weight");
    }
}

#[test]
fn bitsliced_binext_mul_and_sumcheck_match_cpu_bit_for_bit() {
    use dsig_binfield::{BinExt, GF2_64};
    use dsig_binfield::poly::fold;
    use dsig_vulkan::sumcheck::{GpuBitSumcheck, GpuDenseSumcheck, pair_products_to_round_evals};

    let Some(dev) = gpu("bitsliced_binext_sumcheck") else { return };
    if !dev.info().has_subgroup_size_control_32 {
        eprintln!("bitsliced_binext_sumcheck: skipped (no subgroup size 32 control)");
        return;
    }

    let mut rng = SplitMix64::new(0x5011_C4EC_u64);
    let mut rng_bits = SplitMix64::new(0x5011_B175_u64);
    let mut rand_ext = || BinExt(core::array::from_fn(|_| GF2_64(rng.next_u64())));

    // 1. 131,077 random + edge-case GF(2^320) multiplies (non-multiple of 32) bit-exact vs CPU.
    let edges = [
        BinExt::ZERO,
        BinExt::ONE,
        BinExt::Y,
        BinExt([GF2_64(1u64 << 63), GF2_64::ZERO, GF2_64::ZERO, GF2_64::ZERO, GF2_64::ZERO]),
        BinExt([GF2_64::ZERO, GF2_64::ZERO, GF2_64::ZERO, GF2_64::ZERO, GF2_64(1u64 << 63)]),
        BinExt([GF2_64(u64::MAX); 5]),
        BinExt([GF2_64(0x8000_0000_0000_0001); 5]),
        BinExt([GF2_64(1u64 << 31), GF2_64(1u64 << 32), GF2_64(0x5555_5555_5555_5555), GF2_64(0xAAAA_AAAA_AAAA_AAAA), GF2_64(0x1b)]),
    ];
    let mut a = Vec::with_capacity(131_077);
    let mut b = Vec::with_capacity(131_077);
    for &x in &edges {
        for &y in &edges {
            a.push(x);
            b.push(y);
        }
    }
    while a.len() < 131_077 {
        a.push(rand_ext());
        b.push(rand_ext());
    }
    let gpu_mul = dev.binext_mul_batch(&a, &b).unwrap();
    for i in 0..a.len() {
        let want = a[i] * b[i];
        assert_eq!(gpu_mul[i], want, "binext_mul mismatch at index {i}: {:?} * {:?}", a[i], b[i]);
    }

    // 2. Single-round pair_products and fold across small and large sizes.
    for n in [2usize, 4, 32, 64, 128, 1024, 65_536] {
        let w: Vec<BinExt> = (0..n).map(|_| rand_ext()).collect();
        let m: Vec<BinExt> = (0..n).map(|_| rand_ext()).collect();
        let r = rand_ext();
        assert_eq!(dev.binext_pair_products(&w, &m).unwrap(), cpu::binext_pair_products(&w, &m).unwrap(), "pair_products n={n}");
        let (gw, gm) = dev.binext_fold(&w, &m, r).unwrap();
        assert_eq!(gw, fold(&w, r), "fold w n={n}");
        assert_eq!(gm, fold(&m, r), "fold m n={n}");
    }

    // 3. Multi-round Chimera GPU-resident dense sumcheck (both small tail=4 and default tail=1024).
    for (log_n, thresh) in [(6usize, 4usize), (12, 1024), (16, 1024), (18, 1024)] {
        let n = 1usize << log_n;
        let w: Vec<BinExt> = (0..n).map(|_| rand_ext()).collect();
        let m: Vec<BinExt> = (0..n).map(|_| rand_ext()).collect();
        let mut session = GpuDenseSumcheck::start_with_threshold(&dev, &w, &m, thresh).unwrap();
        let mut w_cpu = w;
        let mut m_cpu = m;
        for round in 0..log_n {
            let gpu_c = session.round_pair_products().unwrap();
            let cpu_c = dsig_field::sumcheck::pair_products(&w_cpu, &m_cpu);
            assert_eq!(gpu_c, cpu_c, "Chimera dense log_n={log_n} round={round}");
            assert_eq!(session.round_evals_checked().unwrap(), pair_products_to_round_evals(cpu_c));
            let r = rand_ext();
            session.bind_checked(r).unwrap();
            w_cpu = fold(&w_cpu, r);
            m_cpu = fold(&m_cpu, r);
        }
        assert_eq!(session.final_wm(), Some((w_cpu[0], m_cpu[0])), "Chimera dense final_wm log_n={log_n}");
        assert!(session.stats().gpu_rounds > 0, "expected GPU rounds for log_n={log_n}");
    }

    // 4. Multi-round SumCATS (BDT-2 -> BDT-1) + Chimera packed-bit sumcheck across n = 10..20.
    for (log_n, sw, thresh) in [(10usize, 3usize, 16usize), (12, 3, 1024), (16, 3, 1024), (20, 3, 1024)] {
        let n = 1usize << log_n;
        let w: Vec<BinExt> = (0..n).map(|_| rand_ext()).collect();
        let m_bits: Vec<u64> = (0..n / 64).map(|_| rng_bits.next_u64()).collect();
        let mut session = GpuBitSumcheck::start_with_params(&dev, &w, &m_bits, sw, thresh).unwrap();
        let mut w_cpu = w;
        let mut m_cpu: Vec<BinExt> = (0..n)
            .map(|i| BinExt::from_bit(((m_bits[i >> 6] >> (i & 63)) & 1) == 1))
            .collect();
        for round in 0..log_n {
            let gpu_c = session.round_pair_products().unwrap();
            let cpu_c = dsig_field::sumcheck::pair_products(&w_cpu, &m_cpu);
            assert_eq!(gpu_c, cpu_c, "SumCATS+Chimera log_n={log_n} round={round}");
            let r = rand_ext();
            session.bind_checked(r).unwrap();
            w_cpu = fold(&w_cpu, r);
            m_cpu = fold(&m_cpu, r);
        }
        assert_eq!(session.final_wm(), Some((w_cpu[0], m_cpu[0])), "SumCATS+Chimera final_wm log_n={log_n}");
        assert_eq!(
            session.stats().gpu_rounds,
            log_n - thresh.trailing_zeros() as usize,
            "unexpected GPU round count for log_n={log_n} thresh={thresh}"
        );
    }
}

#[test]
fn every_binext_product_form_has_the_cpu_products() {
    use dsig_binfield::{BinExt, GF2_64};
    use dsig_vulkan::field_bench::{FORMS, MulRate, binext_mul_rate_reference, form_runs};

    let Some(dev) = gpu("binext_product_forms") else { return };
    let edges = [
        BinExt::ZERO,
        BinExt::ONE,
        BinExt::Y,
        BinExt([GF2_64(1u64 << 63), GF2_64::ZERO, GF2_64::ZERO, GF2_64::ZERO, GF2_64::ZERO]),
        BinExt([GF2_64::ZERO, GF2_64::ZERO, GF2_64::ZERO, GF2_64::ZERO, GF2_64(1u64 << 63)]),
        BinExt([GF2_64(u64::MAX); 5]),
        BinExt([GF2_64(0xE000_0000_0000_0001); 5]),
        BinExt([GF2_64(1u64 << 31), GF2_64(1u64 << 32), GF2_64(0x5555_5555_5555_5555), GF2_64(0xAAAA_AAAA_AAAA_AAAA), GF2_64(0x1b)]),
    ];
    let mut rng = SplitMix64::new(0xF0_4315);
    let (mut a, mut b) = (Vec::new(), Vec::new());
    for &x in &edges {
        for &y in &edges {
            a.push(x);
            b.push(y);
        }
    }
    while a.len() < 4096 {
        a.push(BinExt(core::array::from_fn(|_| GF2_64(rng.next_u64()))));
        b.push(BinExt(core::array::from_fn(|_| GF2_64(rng.next_u64()))));
    }
    for (form, name) in FORMS.iter().enumerate() {
        for mode in [MulRate::Chain, MulRate::Accumulate, MulRate::Shared] {
            if !form_runs(form, mode) {
                continue;
            }
            let (out, _) = match dev.binext_mul_rate(form, mode, &a, &b, 5) {
                Err(Error::Unsupported(why)) => {
                    eprintln!("binext_product_forms: {name} skipped ({why})");
                    continue;
                }
                r => r.unwrap(),
            };
            for e in 0..a.len() {
                let f = if mode == MulRate::Shared { b[0] } else { b[e] };
                assert_eq!(out[e], binext_mul_rate_reference(mode, e, a[e], f, 5), "{name} {mode:?} element {e}");
            }
        }
    }
}

/// ArxCo's sub-slots folded at a point on the device (`slab_fold_slots.comp`) have the host's
/// sums: blocks of 1, 3, 4 and 64 words, block counts around the kernel's 64-block chunks, from
/// host words and from a range of a resident table.
#[test]
fn folded_slots_have_the_cpu_sums() {
    use dsig_binfield::{BinExt, GF2_64};
    use dsig_vulkan::service::{GpuService, ServiceTable, fold_slots};
    use dsig_vulkan::wiring::BlockWords;
    let Some(dev) = gpu("folded_slots") else { return };
    let fold = |words: &[u64], slot_words: usize, eq: &[BinExt]| -> Vec<BinExt> {
        let mut out = vec![BinExt::ZERO; 64 * slot_words];
        for (i, &e) in eq.iter().enumerate() {
            for (p, o) in out.iter_mut().enumerate() {
                if words[i * slot_words + p / 64] >> (p % 64) & 1 == 1 {
                    *o += e;
                }
            }
        }
        out
    };
    let mut rng = SplitMix64::new(0xf01d);
    let rand_ext = |rng: &mut SplitMix64| BinExt(core::array::from_fn(|_| GF2_64(rng.next_u64())));
    let service = GpuService::start().unwrap();
    let client = service.client();
    for (slot_words, n) in [(1usize, 1usize), (1, 64), (3, 65), (4, 63), (4, 200), (64, 129), (5, 1000)] {
        let words: Vec<u64> = (0..slot_words * n + 7).map(|k| if k % 5 == 0 { 0 } else { rng.next_u64() }).collect();
        let eq: Vec<BinExt> = (0..n).map(|_| rand_ext(&mut rng)).collect();
        let want = fold(&words, slot_words, &eq);
        let (got, _) = dsig_vulkan::skip::fold_slots(&dev, BlockWords::Host(&words[..slot_words * n]), slot_words, &eq).unwrap();
        assert_eq!(got, want, "host words, {n} blocks of {slot_words}");
        // The same blocks 7 words into a resident table.
        let table: Vec<u64> = (0..7).map(|_| rng.next_u64()).chain(words[..slot_words * n].iter().copied()).collect();
        let resident = ServiceTable::upload(&client, &table, &[]).unwrap();
        let (got, _) = fold_slots(&client, resident.slice(7, slot_words * n), slot_words, &eq).unwrap();
        assert_eq!(got, want, "resident words, {n} blocks of {slot_words}");
        // Ranges the host left zero are zeroed on the device instead of crossing the bus.
        let mut gapped = table.clone();
        let zero = [(1usize, 2usize), (7 + slot_words * n / 2, slot_words * n / 4)];
        for &(at, len) in &zero {
            gapped[at..at + len].fill(0);
        }
        let resident = ServiceTable::upload(&client, &gapped, &zero).unwrap();
        let mut back = vec![u64::MAX; gapped.len()];
        resident.download_into(0, &mut back).unwrap();
        assert_eq!(back, gapped, "zero ranges, {n} blocks of {slot_words}");
    }
}
