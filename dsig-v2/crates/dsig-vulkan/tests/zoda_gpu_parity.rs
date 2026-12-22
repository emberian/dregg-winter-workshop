//! The GPU Tensor ZODA commitment (`dsig_vulkan::zoda`) against the CPU's `commit_zoda`: the same
//! 144 bytes, the same encoded rows and columns in the prover state, and the same sample and MLE
//! opening proofs from either state, which verify. Shapes: square, both rectangular directions,
//! columns and rows long enough for the encoder's global passes, every rate, the word-table plans
//! (one of them the size of a 27B model's weight tile), the 16-row data-availability layout, and
//! `Z` committed in slices across several submissions.
//!
//! Without a Vulkan GPU every test prints "skipped: no Vulkan device" and returns; with
//! `DSIG_VULKAN_REQUIRE_GPU=1` it fails instead.

use dsig_binfield::zoda::{
    TensorZodaPlan, ZodaCommitment, ZodaProverState, ZodaRadiusMode, ZodaSecurityTarget, commit_zoda, open_zoda_mle,
    sample_zoda_das, verify_zoda_mle, verify_zoda_sample,
};
use dsig_binfield::{BinExt, BinTranscript, ChallengeField, GF2_64};
use dsig_field::rng::SplitMix64;
use dsig_vulkan::Device;
use dsig_vulkan::zoda::{commit_zoda_gpu, commit_zoda_gpu_profiled};

fn gpu(test: &str) -> Option<Device> {
    match Device::open() {
        Ok(d) => {
            eprintln!("{test}: running on {} (Vulkan {:?})", d.info().name, d.info().api_version);
            Some(d)
        }
        Err(e) => {
            assert!(
                std::env::var_os("DSIG_VULKAN_REQUIRE_GPU").is_none(),
                "{test}: GPU required but unavailable: {e}"
            );
            eprintln!("{test}: skipped: no Vulkan device ({e})");
            None
        }
    }
}

fn random_data(plan: &TensorZodaPlan, seed: u64) -> Vec<GF2_64> {
    let mut rng = SplitMix64::new(seed);
    (0..plan.total_data_words()).map(|_| GF2_64(rng.next_u64())).collect()
}

fn random_point(rng: &mut SplitMix64, n: usize) -> Vec<BinExt> {
    (0..n)
        .map(|_| {
            let w: Vec<GF2_64> = (0..BinExt::WORDS).map(|_| GF2_64(rng.next_u64())).collect();
            BinExt::from_words(&w)
        })
        .collect()
}

/// Everything the two states expose agrees, and proofs drawn from them are equal and verify.
fn assert_same_state(at: &str, plan: &TensorZodaPlan, cpu: (&ZodaCommitment, &ZodaProverState), gpu: (&ZodaCommitment, &ZodaProverState), seed: u64) {
    let (c_com, c_st) = cpu;
    let (g_com, g_st) = gpu;
    assert_eq!(g_com.to_bytes(), c_com.to_bytes(), "{at}: commitment bytes");
    assert_eq!(g_st.commitment(), c_st.commitment(), "{at}: state commitment");
    assert_eq!(g_st.data(), c_st.data(), "{at}: data");
    for r in 0..plan.encoded_rows() {
        assert_eq!(g_st.x_row(r), c_st.x_row(r), "{at}: X_enc row {r}");
    }
    for c in 0..plan.encoded_cols() {
        assert_eq!(g_st.y_col(c), c_st.y_col(c), "{at}: Y_enc column {c}");
    }

    let (c_pf, c_ev) = sample_zoda_das(c_st, &mut BinTranscript::new(b"zoda-gpu-parity")).unwrap();
    let (g_pf, g_ev) = sample_zoda_das(g_st, &mut BinTranscript::new(b"zoda-gpu-parity")).unwrap();
    assert_eq!(g_pf, c_pf, "{at}: DAS sample proof");
    assert_eq!(g_ev, c_ev, "{at}: DAS evaluation");
    let v = verify_zoda_sample(plan, g_com, &g_pf, &mut BinTranscript::new(b"zoda-gpu-parity")).unwrap();
    assert_eq!(v, g_ev, "{at}: DAS verifies to the evaluation");

    let mut rng = SplitMix64::new(seed ^ 0x6d6c_6500);
    let r_row = random_point(&mut rng, plan.row_vars);
    let r_col = random_point(&mut rng, plan.col_vars);
    let (c_pf, c_ev) = open_zoda_mle(c_st, &r_row, &r_col, &mut BinTranscript::new(b"zoda-gpu-mle")).unwrap();
    let (g_pf, g_ev) = open_zoda_mle(g_st, &r_row, &r_col, &mut BinTranscript::new(b"zoda-gpu-mle")).unwrap();
    assert_eq!(g_pf, c_pf, "{at}: MLE opening proof");
    assert_eq!(g_ev, c_ev, "{at}: MLE evaluation");
    let v = verify_zoda_mle(plan, g_com, &r_row, &r_col, &g_pf, &mut BinTranscript::new(b"zoda-gpu-mle")).unwrap();
    assert_eq!(v, g_ev, "{at}: MLE opening verifies to the evaluation");
}

fn check_plan(dev: &Device, plan: &TensorZodaPlan, seed: u64) {
    let at = format!(
        "plan {}x{} rates {}/{} {:?} {:?}",
        plan.row_vars, plan.col_vars, plan.log_inv_rate_r, plan.log_inv_rate_c, plan.target, plan.radius_mode
    );
    let data = random_data(plan, seed);
    let (c_com, c_st) = commit_zoda(plan, &data).unwrap();
    let (g_com, g_st) = commit_zoda_gpu(dev, plan, &data).unwrap();
    assert_same_state(&at, plan, (&c_com, &c_st), (&g_com, &g_st), seed);
    eprintln!("{at}: GPU == CPU");
}

#[test]
fn zoda_gpu_commitment_and_proofs_match_cpu_across_shapes_and_rates() {
    let Some(dev) = gpu("zoda_gpu_parity") else { return };
    let mut plans = vec![
        TensorZodaPlan::new(2, 2, 1, 1, ZodaSecurityTarget::Das80).unwrap(),
        TensorZodaPlan::new(3, 5, 2, 1, ZodaSecurityTarget::Das80).unwrap(),
        TensorZodaPlan::new(5, 3, 1, 2, ZodaSecurityTarget::Das128).unwrap(),
        TensorZodaPlan::new(4, 4, 3, 4, ZodaSecurityTarget::Qrom128).unwrap(),
        TensorZodaPlan::new(6, 6, 4, 3, ZodaSecurityTarget::Das80).unwrap(),
        // Columns of 2^11 rows encode to 2^13 symbols: the encoder's global passes on the columns.
        TensorZodaPlan::new(11, 3, 2, 1, ZodaSecurityTarget::Das80).unwrap(),
        // Rows of 2^12 words to 2^13: global passes on the rows, and 4096-word X leaves.
        TensorZodaPlan::new(3, 12, 1, 1, ZodaSecurityTarget::Das80).unwrap(),
        // The 16-row data-availability layout (panzk-zkvm's .zolean dispersal), narrowed.
        TensorZodaPlan::new(4, 10, 1, 1, ZodaSecurityTarget::Das80).unwrap(),
        TensorZodaPlan::with_options(6, 7, 2, 2, ZodaSecurityTarget::Das128, ZodaRadiusMode::ReedSolomonHalf, 0).unwrap(),
    ];
    for (word_vars, rate, target) in [
        (4, 1, ZodaSecurityTarget::Das80),
        (12, 2, ZodaSecurityTarget::Qrom128),
        (15, 1, ZodaSecurityTarget::Das128),
        // A 27B model's 573,440-byte weight tile (bonsai-model's segmented release): 2^8 x 2^9.
        (17, 2, ZodaSecurityTarget::Das80),
    ] {
        plans.push(TensorZodaPlan::for_word_table(word_vars, rate, target).unwrap());
    }
    for (i, plan) in plans.iter().enumerate() {
        check_plan(&dev, plan, 0x7a6f_6461_0000 + i as u64);
    }
}

/// `Z` hashed a slice of rows at a time gives the same trees, at every slice size, including more
/// slices than one submission records.
#[test]
fn zoda_gpu_z_slices_match_cpu() {
    let Some(dev) = gpu("zoda_gpu_z_slices") else { return };
    let plan = TensorZodaPlan::new(8, 5, 1, 2, ZodaSecurityTarget::Das80).unwrap();
    let data = random_data(&plan, 0x5a51_1ce5);
    let (c_com, c_st) = commit_zoda(&plan, &data).unwrap();
    let mr = plan.encoded_rows();
    for slice in [1usize, 4, 64, mr / 2, mr] {
        let (g_com, g_st, prof) = commit_zoda_gpu_profiled(&dev, &plan, &data, Some(slice)).unwrap();
        assert_eq!(prof.z_slice_rows, slice);
        assert_same_state(&format!("Z slices of {slice} rows"), &plan, (&c_com, &c_st), (&g_com, &g_st), slice as u64);
    }
}

#[test]
fn zoda_gpu_refuses_what_the_cpu_refuses_and_bad_slices() {
    let Some(dev) = gpu("zoda_gpu_refusals") else { return };
    let plan = TensorZodaPlan::new(4, 4, 1, 1, ZodaSecurityTarget::Das80).unwrap();
    let data = random_data(&plan, 1);
    assert!(commit_zoda_gpu(&dev, &plan, &data[1..]).is_err(), "short data");
    let mut off = plan.clone();
    off.sample_rows += 1;
    assert!(commit_zoda(&off, &data).is_err() && commit_zoda_gpu(&dev, &off, &data).is_err(), "non-canonical plan");
    for slice in [0usize, 3, 2 * plan.encoded_rows()] {
        assert!(commit_zoda_gpu_profiled(&dev, &plan, &data, Some(slice)).is_err(), "slice of {slice} rows");
    }
}
