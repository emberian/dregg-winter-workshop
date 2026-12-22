//! Tensor ZODA commitment time, multi-core CPU (`commit_zoda`) against the GPU (`commit_zoda_gpu`),
//! with the two commitments compared byte for byte at every shape.
//!
//!   zoda_gpu_bench [shape ...] [--reps N] [--no-cpu]
//!
//! Shapes (all by default):
//!   da8       the 16-row layout panzk-zkvm disperses `.zolean` bytes with, at its 8 MiB cap
//!             (`TensorZodaPlan::new(4, 16, 1, 1, Das80)`)
//!   rollup32  a 32 MiB rollup batch at rate 1/4 each way and `Das128`, the regime of the
//!             SolanaSquared batch header (`for_word_table(22, 2, Das128)`, 2^11 x 2^11)
//!   tile27b   one weight tile of a 27B ternary model as bonsai-model's segmented release commits
//!             it: 2^22 cells of `PTQ1_0` (28 bytes a 128-weight block), 573,440 bytes
//!             (`for_word_table(17, 2, Das80)`)
//!   layer27b  every projection of one decoder layer of the same model (in_proj_qkv 5120x10240,
//!             in_proj_z 5120x6144, out_proj 6144x5120, gate/up 5120x17408, down 17408x5120: 382.7M
//!             weights, 83.7 MB of `PTQ1_0`), padded to 2^24 words (`for_word_table(24, 2, Das80)`)
//!
//! MB/s is data bytes (the padded matrix `X~`) per second of wall time. GPU wall time is the whole
//! call: upload, the three phases, downloads of `X_enc`, `Y_enc` and the leaves, and the host's
//! tree levels.

use std::time::Instant;

use dsig_binfield::GF2_64;
use dsig_binfield::zoda::{TensorZodaPlan, ZodaSecurityTarget, commit_zoda};
use dsig_field::rng::SplitMix64;
use dsig_vulkan::Device;
use dsig_vulkan::zoda::commit_zoda_gpu_profiled;

fn shape(name: &str) -> Option<(TensorZodaPlan, usize)> {
    let layer_weights: usize = 5120 * 10240 + 5120 * 6144 + 6144 * 5120 + 3 * 5120 * 17408;
    Some(match name {
        "da8" => (TensorZodaPlan::new(4, 16, 1, 1, ZodaSecurityTarget::Das80).unwrap(), 8 << 20),
        "rollup32" => (TensorZodaPlan::for_word_table(22, 2, ZodaSecurityTarget::Das128).unwrap(), 32 << 20),
        "tile27b" => (TensorZodaPlan::for_word_table(17, 2, ZodaSecurityTarget::Das80).unwrap(), 573_440),
        "layer27b" => (TensorZodaPlan::for_word_table(24, 2, ZodaSecurityTarget::Das80).unwrap(), layer_weights / 128 * 28),
        _ => return None,
    })
}

fn fill(n: usize, seed: u64) -> Vec<GF2_64> {
    let mut out = vec![GF2_64(0); n];
    dsig_field::par::for_each_chunk_mut(&mut out, 1 << 14, |off, chunk| {
        let mut r = SplitMix64::new(seed ^ (off as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15));
        for slot in chunk {
            *slot = GF2_64(r.next_u64());
        }
    });
    out
}

fn median(mut v: Vec<f64>) -> f64 {
    v.sort_by(f64::total_cmp);
    v[v.len() / 2]
}

fn main() {
    let mut names = Vec::new();
    let mut reps = 3usize;
    let mut cpu = true;
    let mut args = std::env::args().skip(1);
    while let Some(a) = args.next() {
        match a.as_str() {
            "--reps" => reps = args.next().and_then(|s| s.parse().ok()).expect("--reps N"),
            "--no-cpu" => cpu = false,
            s => names.push(s.to_string()),
        }
    }
    if names.is_empty() {
        names = ["da8", "rollup32", "tile27b", "layer27b"].map(String::from).to_vec();
    }
    let dev = Device::open().expect("a Vulkan GPU");
    eprintln!("GPU: {} (storage-buffer range {} B); CPU threads: {}", dev.info().name, dev.info().max_storage_buffer_range, dsig_field::par::threads());

    println!(
        "| shape | X~ | payload | m_r x m_c | CPU ms | GPU ms | GPU kernels X/Y/Z ms | host trees ms | CPU MB/s | GPU MB/s | up B | down B | jobs | Z slice |"
    );
    println!("|---|---|---|---|---|---|---|---|---|---|---|---|---|---|");
    for name in &names {
        let (plan, payload) = shape(name).unwrap_or_else(|| panic!("unknown shape {name}"));
        let data = fill(plan.total_data_words(), 0x2d0d_a000 ^ plan.total_data_words() as u64);
        let bytes = (data.len() * 8) as f64;

        // Warm the pipelines and the buffer pool, and check the bytes.
        let (g_com, _, _) = commit_zoda_gpu_profiled(&dev, &plan, &data, None).expect("GPU commit");
        let mut gpu_ms = Vec::new();
        let mut last = None;
        for _ in 0..reps {
            let t = Instant::now();
            let (com, st, prof) = commit_zoda_gpu_profiled(&dev, &plan, &data, None).expect("GPU commit");
            gpu_ms.push(t.elapsed().as_secs_f64() * 1e3);
            assert_eq!(com, g_com, "{name}: GPU commitment is deterministic");
            drop(st);
            last = Some(prof);
        }
        let prof = last.expect("one repetition");
        let gpu = median(gpu_ms);

        let cpu_ms = if cpu {
            let mut v = Vec::new();
            for _ in 0..reps.min(2) {
                let t = Instant::now();
                let (c_com, st) = commit_zoda(&plan, &data).expect("CPU commit");
                v.push(t.elapsed().as_secs_f64() * 1e3);
                assert_eq!(c_com.to_bytes(), g_com.to_bytes(), "{name}: GPU commitment == CPU");
                drop(st);
            }
            Some(median(v))
        } else {
            None
        };

        let mbs = |ms: f64| bytes / 1e6 / (ms / 1e3);
        println!(
            "| {name} | 2^{} x 2^{} | {payload} B | {} x {} | {} | {gpu:.1} | {:.1}/{:.1}/{:.1} | {:.1} | {} | {:.0} | {} | {} | {} | {} |",
            plan.row_vars,
            plan.col_vars,
            plan.encoded_rows(),
            plan.encoded_cols(),
            cpu_ms.map_or("-".into(), |c| format!("{c:.1}")),
            prof.kernel_ms[0],
            prof.kernel_ms[1],
            prof.kernel_ms[2],
            prof.tree_ms,
            cpu_ms.map_or("-".into(), |c| format!("{:.0}", mbs(c))),
            mbs(gpu),
            prof.upload_bytes,
            prof.download_bytes,
            prof.jobs,
            prof.z_slice_rows,
        );
    }
}
