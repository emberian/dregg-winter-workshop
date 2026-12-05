// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Definitive `Dark-PoUW` GPU & CPU Benchmark Suite:
//!   (a) 5-Plane MLWE `PTQ1_0` `VulkanMiner` vs. 1-Plane Exact `LPN-PoUW` `LpnVulkanMiner` end-to-end
//!       (encrypt/mask + commit + mine + denoise + prove/verify + settle + decrypt/reconstruct)
//!       across `T in {4, 16, 128, 512}` on real Ternary-Bonsai-2.5-27B shapes (`5120 x 34816`, `17408 x 5120`);
//!   (b) Honest `PTQ1_0` miner vs. ALL admissible (`A = 0` on registered `PTQ1_0` weight) and inadmissible
//!       (stacked-`H` `A = B = 0`, Walsh-Hadamard `H_128` Kronecker, permutation, rank-deficient) adversaries;
//!   (c) Live 20-block GPU/CPU chain simulation with exact integer ASERT difficulty convergence,
//!       `BountyPool` highest reward-per-MAC selection, pre-decrypt settlement, and adversarial bond slashing.

use dark_pouw::bonsai_ternary_pouw::{
    distributed_decrypt5, lift_quotient, primes5, settle_q5_lift, BonsaiPacked, Crt5, Dec5Plan, Hint5,
    IntWeight, Mlwe5Key, Q5,
};
use dark_pouw::bounty_pool::{
    lpn_submission, mlwe_submission, BountyKind, BountyPool, PoolError,
};
use ed25519_dalek::{Signer, SigningKey};
use dark_pouw::chain::{mine_block_gpu_one_pass, mine_block_lpn_gpu_one_pass, mine_block_lpn_cpu_one_pass,
    verify_lpn_block, verify_ptq1_block,
    AsertParams, BlockTemplate, ChainState, LpnBlock, Ptq1Block, GENESIS_PARENT,
};
use dark_pouw::cheater::{
    denoise_plane_honest, hadamard_ptq1_weight, mine_plane_honest, mine_plane_honest_reassoc,
    solve_lpn_stacked_cheater, solve_plane_stacked_cheater,
};
use dark_pouw::lpn_mask::{
    reconstruct, share_input, LpnCustodian, LpnParams, LpnPublic, LpnSettleKey, LpnWeightHint,
};
use dark_pouw::lpn_pouw::{
    add31, all_ptq1_blocks_admissible_m31, denoise_lpn_short_cpu, mine_lpn_cpu, prepare_lpn_plane,
    prepare_lpn_plane_zero_a, prove_lpn_winning_tile, verify_lpn_winning_tile, LpnJob, LpnVulkanMiner,
    LPN_TM_VARIANTS,
};
use dark_pouw::par::{num_threads, par_map};
use dark_pouw::pouw::{DigestMode, Dims, Header, Job, TranscriptMode, SUB_R};
use dark_pouw::proof_freivalds::prove_winning_tile;
use dark_pouw::vulkan_miner::{
    mine_plane_ptq1_cpu, prepare_plane, prepare_plane_zero_a, Ptq1Weight, VulkanMiner, TILE, TM_VARIANTS,
};
use dark_pouw::weight_binding::{verify_winning_tile_ptq1, Ptq1WeightTree};
use dark_pouw::xof::{ds, SeedSource, Ts};
use hfhss_benches::qwen35_bridge::SafetensorsShard;
use hfhss_benches::P61;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::time::Instant;

const LAYER0: &str = "language_model.model.layers.0.";

fn arg<'a>(args: &'a [String], key: &str) -> Option<&'a str> {
    args.iter().position(|a| a == key).and_then(|i| args.get(i + 1)).map(|s| s.as_str())
}

fn parse<T: std::str::FromStr>(args: &[String], key: &str, default: T) -> Result<T, String> {
    match arg(args, key) {
        Some(v) => v.parse().map_err(|_| format!("bad value for {key}: {v}")),
        None => Ok(default),
    }
}

fn median(mut xs: Vec<f64>) -> f64 {
    xs.sort_by(|a, b| a.partial_cmp(b).unwrap());
    xs[xs.len() / 2]
}

fn cpu_model() -> String {
    if let Ok(info) = std::fs::read_to_string("/proc/cpuinfo") {
        if let Some(line) = info.lines().find(|l| l.starts_with("model name")) {
            return line.split_once(':').map(|(_, v)| v.trim().to_string()).unwrap_or_default();
        }
    }
    std::process::Command::new("sysctl")
        .args(["-n", "machdep.cpu.brand_string"])
        .output()
        .ok()
        .and_then(|o| String::from_utf8(o.stdout).ok())
        .map(|v| v.trim().to_string())
        .filter(|v| !v.is_empty())
        .unwrap_or_else(|| "unknown".to_string())
}

fn uptime_loadavg() -> String {
    if let Ok(s) = std::fs::read_to_string("/proc/loadavg") {
        return s.trim().to_string();
    }
    std::process::Command::new("uptime")
        .output()
        .ok()
        .and_then(|o| String::from_utf8(o.stdout).ok())
        .map(|v| v.trim().to_string())
        .unwrap_or_else(|| "unknown".to_string())
}

fn le_words<T>(raw: &[u8], w: usize, f: impl Fn(&[u8]) -> T) -> Vec<T> {
    raw.chunks_exact(w).map(f).collect()
}

fn load_bonsai_proj(dir: &Path, name: &str, n: usize, k: usize, lq: u32) -> Result<IntWeight, String> {
    let sh = SafetensorsShard::open(&dir.join("layer0_real.safetensors"))?;
    let words = le_words(&sh.read_raw(&format!("{LAYER0}{name}.weight"))?, 4, |c| u32::from_le_bytes(c.try_into().unwrap()));
    let scales = le_words(&sh.read_raw(&format!("{LAYER0}{name}.scales"))?, 2, |c| u16::from_le_bytes(c.try_into().unwrap()));
    let biases = le_words(&sh.read_raw(&format!("{LAYER0}{name}.biases"))?, 2, |c| u16::from_le_bytes(c.try_into().unwrap()));
    let (codes, s) = BonsaiPacked { rows: n, cols: k, words: &words, scales: &scales, biases: &biases }.ternary()?;
    Ok(IntWeight::from_ternary(name, &codes, &s, n, k, lq))
}

fn synthetic_ternary_weight(label: &str, k: usize, n: usize, lq: u32, seed: &[u8]) -> IntWeight {
    let mut h = Ts::new(ds::SEED);
    h.absorb(b"dark-pouw-chain-bench/weight").absorb(seed);
    let mut st = h.reader();
    let codes: Vec<i8> = (0..n * k).map(|_| st.next_mod(3) as i8 - 1).collect();
    let scales: Vec<f32> = (0..n * k / TILE).map(|_| 0.01 * (0.85 + 0.30 * st.next_byte() as f32 / 255.0)).collect();
    IntWeight::from_ternary(label, &codes, &scales, n, k, lq)
}

fn load_weights(bonsai_dir: Option<&Path>, lq: u32) -> Result<(Vec<(String, String, Arc<IntWeight>)>, bool), String> {
    if let Some(dir) = bonsai_dir {
        if dir.join("layer0_real.safetensors").exists() {
            let gate = load_bonsai_proj(dir, "mlp.gate_proj", 17408, 5120, lq)?;
            let up = load_bonsai_proj(dir, "mlp.up_proj", 17408, 5120, lq)?;
            let gate_up = IntWeight::hstack("mlp.gate_up_proj", &[&gate, &up]);
            let down = load_bonsai_proj(dir, "mlp.down_proj", 5120, 17408, lq)?;
            return Ok((
                vec![
                    ("gate_up".to_string(), "Ternary-Bonsai-2.5-27B layer0 mlp.[gate|up]_proj".to_string(), Arc::new(gate_up)),
                    ("down".to_string(), "Ternary-Bonsai-2.5-27B layer0 mlp.down_proj".to_string(), Arc::new(down)),
                ],
                true,
            ));
        }
    }
    let gate_up = synthetic_ternary_weight("synthetic_gate_up", 5120, 34816, lq, b"gate_up");
    let down = synthetic_ternary_weight("synthetic_down", 17408, 5120, lq, b"down");
    Ok((
        vec![
            ("gate_up".to_string(), "synthetic ternary 5120x34816".to_string(), Arc::new(gate_up)),
            ("down".to_string(), "synthetic ternary 17408x5120".to_string(), Arc::new(down)),
        ],
        false,
    ))
}

fn load_spv_variants(dir: &Path, stem: &str, tms: &[usize], dot4: bool) -> Result<Vec<(usize, Vec<u8>)>, String> {
    let suffix = if dot4 { "_dot4.spv" } else { ".spv" };
    let mut out = Vec::new();
    for &tm in tms {
        let p = dir.join(format!("{stem}_tm{tm}{suffix}"));
        let bytes = std::fs::read(&p).map_err(|e| format!("read {}: {e}", p.display()))?;
        out.push((tm, bytes));
    }
    Ok(out)
}

fn make_activations(t_tok: usize, k: usize, amp: i8, seed: u64) -> Vec<i8> {
    let mut s = seed ^ ((t_tok as u64) << 32) ^ (k as u64);
    let span = (2 * amp as i32 + 1) as u64;
    (0..t_tok * k)
        .map(|_| {
            s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (((s >> 33) % span) as i32 - amp as i32) as i8
        })
        .collect()
}

fn share_i128_3(x: &[i8], seed: u64) -> Vec<[i128; 3]> {
    let mut s = seed;
    let q = Q5 as i128;
    x.iter()
        .map(|&v| {
            s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            let s1 = ((s >> 24) % Q5) as i128;
            s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            let s2 = ((s >> 24) % Q5) as i128;
            let s0 = (v as i128 - s1 - s2).rem_euclid(q);
            [s0, s1, s2]
        })
        .collect()
}

fn reconstruct_fp61_shares(shares: &[[u64; 3]]) -> Vec<i64> {
    shares
        .iter()
        .map(|s| {
            let sum = ((s[0] as u128 + s[1] as u128 + s[2] as u128) % P61 as u128) as u64;
            if sum > P61 / 2 { sum as i64 - P61 as i64 } else { sum as i64 }
        })
        .collect()
}

fn exact_cleartext_sample_ok(x: &[i8], w: &IntWeight, t_tok: usize, got: &[i64], sample_cols: usize) -> bool {
    let cols = w.n.min(sample_cols);
    for row in 0..t_tok {
        for col in 0..cols {
            let mut want = 0i64;
            for kk in 0..w.k {
                want += x[row * w.k + kk] as i64 * w.w[kk * w.n + col] as i64;
            }
            if got[row * w.n + col] != want {
                eprintln!("[exact mismatch] row={row} col={col}: got={} want={want}", got[row * w.n + col]);
                return false;
            }
        }
    }
    true
}

/// Kronecker-structured `±H_128` weight with distinct tiles across output columns (`+H_128`, `-H_128`, ...)
/// so it passes `Ptq1WeightTree::try_commit` duplicate-tile screening and exercises proof-time Kronecker rejection.
fn distinct_hadamard_ptq1_weight(k: usize, n: usize) -> Ptq1Weight {
    assert!(k % TILE == 0 && n % TILE == 0);
    let mut w = vec![0i8; k * n];
    for bl in 0..k / TILE {
        for bj in 0..n / TILE {
            let scale = if bj % 2 == 0 { 1i8 } else { -1i8 };
            let shift = (bj / 2) % TILE;
            for r in 0..TILE {
                let rr = (r + shift) % TILE;
                for c in 0..TILE {
                    let h = if (rr & c).count_ones() & 1 == 0 { 1i8 } else { -1i8 };
                    w[(bl * TILE + r) * n + bj * TILE + c] = h * scale;
                }
            }
        }
    }
    Ptq1Weight::from_int_weight(&w, k, n).unwrap()
}

fn permutation_ptq1_weight(k: usize, n: usize) -> Ptq1Weight {
    let mut w = vec![0i8; k * n];
    for bl in 0..k / TILE {
        for bj in 0..n / TILE {
            for r in 0..TILE {
                let c = (r * 37 + 13 + bj * 17) % TILE;
                w[(bl * TILE + r) * n + bj * TILE + c] = 1;
            }
        }
    }
    Ptq1Weight::from_int_weight(&w, k, n).unwrap()
}

fn lowrank_ptq1_weight(k: usize, n: usize) -> Ptq1Weight {
    let mut w = vec![0i8; k * n];
    for bl in 0..k / TILE {
        for bj in 0..n / TILE {
            for r in 0..TILE {
                let src = r % 32; // rank <= 32 < 127
                for c in 0..TILE {
                    let v = (((src * 17 + c * 31 + 5 + bj * 7) % 3) as i8) - 1;
                    w[(bl * TILE + r) * n + bj * TILE + c] = v;
                }
            }
        }
    }
    Ptq1Weight::from_int_weight(&w, k, n).unwrap()
}

/// Zero tile at `bj = 0` (opened by `prove_winning_tile(..., j=0)`) with distinct sparse non-zero tiles at `bj > 0`
/// so registration succeeds and proof-time admissibility rejects the all-zero tile.
fn distinct_zero_tile_ptq1_weight(k: usize, n: usize) -> Ptq1Weight {
    let mut w = vec![0i8; k * n];
    for bl in 0..k / TILE {
        for bj in 1..n / TILE {
            w[(bl * TILE) * n + bj * TILE + (bj % TILE)] = 1;
        }
    }
    Ptq1Weight::from_int_weight(&w, k, n).unwrap()
}

const TEST_CHAIN: [u8; 32] = [47; 32];

fn pass_signing_key(tag: u8, pass_idx: u64) -> SigningKey {
    let mut seed = [tag; 32];
    if pass_idx > 0 {
        seed[..8].copy_from_slice(&pass_idx.to_le_bytes());
    }
    SigningKey::from_bytes(&seed)
}

/// Pool for the chain simulation, with the honest key `0xA0` #0 and the attacker key `0xEE` #0 bonded.
/// The honest side settles every posted job while the attacker submits forged blocks. With the default HRW
/// primary window the attacker would be the primary for about half the jobs, so the honest submit fails
/// `NotPrimaryMinerInWindow` and the attacks stop at the window check instead of reaching the consensus and
/// settlement gates they exercise. The window is therefore off here, as in the pool's settlement tests; HRW
/// sharding has its own test (`hrw_assigns_disjoint_jobs_across_miners_with_failover`).
fn chain_pool(chain_state: ChainState) -> BountyPool {
    let mut pool = BountyPool::new(TEST_CHAIN, Vec::new(), chain_state, 1_000, 500, 100).with_primary_window(0);
    for tag in [0xA0u8, 0xEE] {
        let pk = pass_signing_key(tag, 0).verifying_key().to_bytes();
        pool.credit(pk, 5_000);
        pool.deposit_bond(pk, 2_000).unwrap();
    }
    pool
}

/// Most passes [`first_winning_pass`] takes before giving up on a job.
const MAX_PASSES_PER_JOB: u64 = 64;

/// Bounty blocks are 1-pass (`eta == 0`): each `(height, job_id, miner_pk)` gets exactly one deterministic pass,
/// so a key whose pass finds no winning ticket cannot retry the job. Simulate the network instead: bonded Ed25519
/// keys `tag` #0, #1, #2, ... (later keys are funded and bonded on first use) each take one pass until one wins.
/// Returns the number of passes taken, the winning miner signing key, and the winning pass.
fn first_winning_pass<T>(
    pool: &mut BountyPool,
    job_id: u64,
    tag: u8,
    mut mine: impl FnMut(&BlockTemplate) -> Result<Option<T>, String>,
) -> Result<(u64, SigningKey, T), String> {
    for i in 0..MAX_PASSES_PER_JOB {
        let sk = pass_signing_key(tag, i);
        let pk = sk.verifying_key().to_bytes();
        if pool.bond(&pk) == 0 {
            pool.credit(pk, 5_000);
            pool.deposit_bond(pk, 2_000).map_err(|e| format!("bond pass key {i}: {e:?}"))?;
        }
        let tmpl = pool.template_for_job(job_id, pk).map_err(|e| format!("template job {job_id}: {e:?}"))?;
        if let Some(found) = mine(&tmpl)? {
            return Ok((i + 1, sk, found));
        }
    }
    Err(format!("no winning ticket for job {job_id} in {MAX_PASSES_PER_JOB} one-pass attempts"))
}

fn main() -> Result<(), String> {
    let args: Vec<String> = std::env::args().collect();
    if args.iter().any(|a| a == "--list-gpus") {
        let devs = dark_pouw::vulkan_ffi::list_devices()?;
        if devs.is_empty() {
            println!("No Vulkan physical devices discovered.");
        } else {
            for d in &devs {
                println!("{d}");
            }
        }
        return Ok(());
    }
    let mode = arg(&args, "--mode").unwrap_or("gpu");
    let use_gpu = match mode {
        "gpu" => true,
        "cpu" => false,
        x => return Err(format!("unknown --mode {x} (expected gpu or cpu)")),
    };
    let dot4 = !args.iter().any(|a| a == "--no-dot4");
    let lq: u32 = parse(&args, "--lq", 12)?;
    let reps: usize = parse(&args, "--reps", 3)?;
    let chain_blocks: usize = parse(&args, "--chain-blocks", 20)?;
    let ts: Vec<usize> = arg(&args, "--ts")
        .unwrap_or("4,16,128,512")
        .split(',')
        .map(|s| s.parse::<usize>().map_err(|e| format!("bad --ts {s}: {e}")))
        .collect::<Result<_, _>>()?;
    let synthetic_only = args.iter().any(|a| a == "--synthetic");
    let bonsai_dir = if synthetic_only {
        None
    } else {
        Some(
            arg(&args, "--bonsai-dir")
                .map(PathBuf::from)
                .or_else(|| std::env::var_os("BONSAI27B_DIR").map(PathBuf::from))
                .unwrap_or_else(|| PathBuf::from(std::env::var("HOME").unwrap_or_default()).join("models/Ternary-Bonsai-2.5-27B")),
        )
    };

    let load_start = uptime_loadavg();
    let cpu = cpu_model();
    let threads = num_threads();
    eprintln!("[bench] mode={mode} dot4={dot4} cpu=\"{cpu}\" threads={threads} loadavg=\"{load_start}\"");

    // Load Vulkan miners if GPU mode.
    let mut vk_mlwe: Option<VulkanMiner> = None;
    let mut vk_lpn: Option<LpnVulkanMiner> = None;
    let mut gpu_device = "none".to_string();
    let mut vulkan_ver = "none".to_string();
    if use_gpu {
        let spv_dir = PathBuf::from(arg(&args, "--spv-dir").ok_or("--spv-dir PATH is required for --mode gpu")?);
        let dpw_spvs = load_spv_variants(&spv_dir, "dpw_mine", &TM_VARIANTS, dot4)?;
        let lpn_spvs = load_spv_variants(&spv_dir, "lpn_pouw", &LPN_TM_VARIANTS, dot4)?;
        let dpw_refs: Vec<(usize, &[u8])> = dpw_spvs.iter().map(|(tm, b)| (*tm, b.as_slice())).collect();
        let lpn_refs: Vec<(usize, &[u8])> = lpn_spvs.iter().map(|(tm, b)| (*tm, b.as_slice())).collect();
        let m5 = VulkanMiner::new_with_variants(&dpw_refs, dot4)?;
        let ml = LpnVulkanMiner::new_with_variants(&lpn_refs, dot4)?;
        gpu_device = m5.device_name().to_string();
        let (a, b, c) = m5.api_version();
        vulkan_ver = format!("{a}.{b}.{c}");
        eprintln!(
            "[bench] Vulkan device: {gpu_device} (Vulkan {vulkan_ver}), loaded MLWE TM {:?}, LPN TM {:?}",
            TM_VARIANTS, LPN_TM_VARIANTS
        );
        vk_mlwe = Some(m5);
        vk_lpn = Some(ml);
    }

    let (weights, real_bonsai) = load_weights(bonsai_dir.as_deref(), lq)?;
    let primes = primes5();
    let crt5 = Crt5::new();
    let seeds = SeedSource::FixedForBenchmark(b"dark-pouw-chain-bench-v1");

    // -------------------------------------------------------------------------
    // PART (a) & (b): E2E MLWE5 vs LPN-PoUW + Adversary Parity on Real Shapes
    // -------------------------------------------------------------------------
    let mut e2e_rows = Vec::new();
    let mut parity_rows = Vec::new();
    let mut bit_exact_checks = Vec::new();
    let mut chain_weight: Option<(Arc<IntWeight>, Ptq1Weight, Ptq1WeightTree)> = None;

    for (wlabel, wdesc, iw) in &weights {
        let (k, n) = (iw.k, iw.n);
        eprintln!("\n[weight] {wlabel} ({wdesc}): K={k} N={n} wmax={} col_l1_max={}", iw.wmax, iw.col_l1_max);
        let t_ptq = Instant::now();
        let ptq = Ptq1Weight::from_int_weight(&iw.w, k, n)?;
        let wtree = Ptq1WeightTree::commit(&ptq);
        let ptq_commit_ms = t_ptq.elapsed().as_secs_f64() * 1e3;
        let adm_p5 = wtree.all_blocks_admissible(&primes);
        let adm_m31 = all_ptq1_blocks_admissible_m31(&ptq);
        assert!(adm_p5 && adm_m31, "real weight {wlabel} failed block admissibility!");
        eprintln!("[weight] PTQ1_0 commit {ptq_commit_ms:.1} ms | admissible Q5={adm_p5} M31={adm_m31}");

        // Offline setup for MLWE5 (3 custodians) & LPN-PoUW (deployed params).
        let t_m5_off = Instant::now();
        let key5 = Mlwe5Key::keygen_3custodian(k, &seeds);
        let hints5: [Hint5; 3] = std::array::from_fn(|p| Hint5::precompute(&key5, p, iw));
        let mlwe5_hint_ms = t_m5_off.elapsed().as_secs_f64() * 1e3;

        let t_lpn_off = Instant::now();
        let lpn_params = LpnParams::deployed(k);
        let lpn_pub = LpnPublic::generate(lpn_params, &seeds.draw(format!("lpn/L/{wlabel}").as_bytes()));
        let lpn_hint = LpnWeightHint::precompute(&lpn_pub, iw.clone())
            .map_err(|e| format!("LpnWeightHint failed on {wlabel}: {e:?}"))?;
        let lpn_custs: [LpnCustodian; 3] = std::array::from_fn(|p| LpnCustodian::new(p, &seeds));
        let lpn_hint_ms = t_lpn_off.elapsed().as_secs_f64() * 1e3;
        eprintln!(
            "[weight] offline hints: MLWE5 (d_LWE=2048) {mlwe5_hint_ms:.0} ms ({:.1} MB/cust) | LPN (n1={}, t={}, dual={:.1} bits) {lpn_hint_ms:.0} ms ({:.1} MB)",
            hints5[0].bytes() as f64 / 1e6,
            lpn_params.n1,
            lpn_params.t,
            lpn_params.dual_log2(),
            lpn_hint.bytes() as f64 / 1e6
        );

        let w_planes = iw.residue_planes(&primes);
        if let Some(m) = vk_mlwe.as_mut() {
            m.load_weight(&ptq)?;
        }
        if let Some(m) = vk_lpn.as_mut() {
            m.load_weight(&ptq)?;
        }

        // Keep `down` (or `gate_up`) for the 20-block chain simulation: `down` (`17408 x 5120`) has compact N = 5120 so 20 full blocks run briskly.
        if wlabel == "down" {
            chain_weight = Some((iw.clone(), ptq.clone(), Ptq1WeightTree::commit(&ptq)));
        }

        // First: GPU-vs-CPU bit-exactness verification on T = 16 (and T = 4 short-row tile) before timing!
        if use_gpu {
            for &t_chk in &[4usize, 16usize] {
                let m_pad = t_chk.div_ceil(SUB_R) * SUB_R;
                let d_chk = Dims { m: m_pad, k, n, r: TILE };
                let a_chk: Vec<u8> = (0..m_pad * k).map(|idx| ((idx * 73 + 19) % primes[0].p as usize) as u8).collect();
                let h_chk = Header { sigma: [0x3c; 32], eta: 1, root: [0x7e; 32] };
                let ops5 = prepare_plane(&a_chk, &h_chk, 0, &d_chk, &primes[0]);
                let tg5 = u64::MAX / (d_chk.transcript_subtiles() as u64 / 4).max(1);
                for dm in [DigestMode::TurboShake256, DigestMode::NhUniversalTurboShake] {
                    let g5 = vk_mlwe.as_mut().unwrap().mine_plane(&ops5, &d_chk, TranscriptMode::ProductTile, dm, tg5, true, t_chk)?;
                    let (c5_cpu, st5_cpu) = mine_plane_ptq1_cpu(&ops5, &ptq, &d_chk, TranscriptMode::ProductTile, dm, tg5, true);
                    let c5_ok = g5.c_prime.len() == t_chk * n
                        && g5.c_prime.iter().zip(&c5_cpu[..t_chk * n]).all(|(&a, &b)| a as u32 == b);
                    let st5_ok = g5.stats == st5_cpu;
                    if !c5_ok || !st5_ok {
                        return Err(format!("MLWE5 GPU/CPU mismatch {wlabel} T={t_chk} {dm:?}: c_ok={c5_ok} st_ok={st5_ok}"));
                    }
                    let a_lpn: Vec<u32> = (0..m_pad * k).map(|idx| ((idx as u64 * 1_000_003 + 97) % dark_pouw::lpn_mask::P31) as u32).collect();
                    let ops_l = prepare_lpn_plane(&a_lpn, &h_chk, &d_chk);
                    let gl = vk_lpn.as_mut().unwrap().mine_plane(&ops_l, &d_chk, TranscriptMode::ProductTile, dm, tg5, true, t_chk)?;
                    let (cl_cpu, stl_cpu) = mine_lpn_cpu(&ops_l, &ptq, &d_chk, TranscriptMode::ProductTile, dm, tg5, true);
                    let cl_ok = gl.c_prime == cl_cpu[..t_chk * n];
                    let stl_ok = gl.stats == stl_cpu;
                    if !cl_ok || !stl_ok {
                        return Err(format!("LPN-PoUW GPU/CPU mismatch {wlabel} T={t_chk} {dm:?}: c_ok={cl_ok} st_ok={stl_ok}\n  gpu={:?}\n  cpu={:?}", gl.stats, stl_cpu));
                    }
                    bit_exact_checks.push(format!(
                        "{{\"weight\":\"{wlabel}\",\"T\":{t_chk},\"mode\":\"{dm:?}\",\"mlwe5_tm\":{},\"mlwe5_bit_exact\":true,\"lpn_tm\":{},\"lpn_bit_exact\":true}}",
                        g5.tm_used, gl.tm_used
                    ));
                }
            }
            eprintln!("[check] GPU == CPU BIT-EXACT confirmed for BOTH MLWE5 and LPN-PoUW on {wlabel} (T=4,16; full+NH)!");
        }

        // Part (a): E2E sweep across T in {4, 16, 128, 512}
        for &t_tok in &ts {
            // In CPU mode on huge shapes, keep T=512 tractable if requested by user; default ts runs all.
            let m_pad = t_tok.div_ceil(SUB_R) * SUB_R;
            let d = Dims { m: m_pad, k, n, r: TILE };
            let plan5 = Dec5Plan::for_weight(iw, t_tok * n);
            // Keep x within Q5 message window (`|x| <= 15` gives exact Q5 decryption even at K=17408).
            let x = make_activations(t_tok, k, 15, 0x55aa ^ (t_tok as u64));
            let x_shares5 = share_i128_3(&x, 0x77cc ^ (t_tok as u64));

            // --- 1. 5-Plane MLWE PTQ1_0 End-to-End ---
            let t0 = Instant::now();
            let (ct5, enc5_parties) = key5
                .encrypt_3custodian_shares(&x_shares5, t_tok, &plan5.jr, &seeds)
                .map_err(|e| format!("mlwe5 encrypt: {e:?}"))?;
            let m5_enc_wall_ms = t0.elapsed().as_secs_f64() * 1e3;
            let m5_enc_max_party_ms = enc5_parties.into_iter().fold(0.0f64, f64::max);

            let t0 = Instant::now();
            let (b_planes, m_pad_check) = ct5.planes_for_miner(SUB_R, &primes);
            assert_eq!(m_pad_check, m_pad);
            let b_c = ct5.centered();
            let job5 = Job::commit(d, primes.clone(), b_planes.clone(), w_planes.clone());
            let m5_commit_ms = t0.elapsed().as_secs_f64() * 1e3;

            let h5 = Header { sigma: [0x42; 32], eta: 1, root: job5.root() };
            let tg5 = u64::MAX / ((primes.len() * d.transcript_subtiles()) as u64 / 4).max(1);

            let t0 = Instant::now();
            let ops5_vec: Vec<_> = par_map(primes.len(), |t| prepare_plane(&b_planes[t], &h5, t, &d, &primes[t]));
            let m5_prep_ms = t0.elapsed().as_secs_f64() * 1e3;

            let (m5_upload_ms, m5_mine_full_ms, m5_mine_nh_ms, m5_denoise_ms, m5_tm_used, denoised5, best5) = if use_gpu {
                let miner = vk_mlwe.as_mut().unwrap();
                // Full TurboSHAKE256
                let mut up = 0.0;
                let mut kms_full = 0.0;
                let mut c_primes = Vec::with_capacity(5);
                let mut best = (u64::MAX, 0usize, (0u16, 0u16, 0u16, 0u8, 0u8));
                let mut tm_u = 128;
                for (t, ops) in ops5_vec.iter().enumerate() {
                    let g = miner.mine_plane(ops, &d, TranscriptMode::ProductTile, DigestMode::TurboShake256, tg5, true, t_tok)?;
                    up += g.upload_ms;
                    kms_full += g.kernel_ms;
                    tm_u = g.tm_used;
                    if g.stats.best < best.0 {
                        best = (g.stats.best, t, g.stats.best_at);
                    }
                    c_primes.push(g.c_prime);
                }
                // NH fast mode
                let mut kms_nh = 0.0;
                for ops in &ops5_vec {
                    let g = miner.mine_plane(ops, &d, TranscriptMode::ProductTile, DigestMode::NhUniversalTurboShake, tg5, true, 0)?;
                    kms_nh += g.kernel_ms;
                }
                // GPU denoise across 5 planes
                let td = Instant::now();
                let mut den = Vec::with_capacity(5);
                for t in 0..5 {
                    let (dp, _) = miner.denoise_plane_gpu(&b_planes[t], &ops5_vec[t], &d, &primes[t], &c_primes[t], t_tok)?;
                    den.push(dp);
                }
                let den_ms = td.elapsed().as_secs_f64() * 1e3;
                (up, kms_full, kms_nh, den_ms, tm_u, den, best)
            } else {
                // CPU mode (reassociated for small M, standard for large M)
                let t_full = Instant::now();
                let res: Vec<_> = par_map(primes.len(), |t| {
                    if m_pad < 128 {
                        mine_plane_honest_reassoc(&job5, &h5, t, TranscriptMode::ProductTile, DigestMode::TurboShake256, tg5, true)
                    } else {
                        mine_plane_honest(&job5, &h5, t, TranscriptMode::ProductTile, DigestMode::TurboShake256, tg5, true)
                    }
                });
                let full_ms = t_full.elapsed().as_secs_f64() * 1e3;
                let t_nh = Instant::now();
                let _ = par_map(primes.len(), |t| {
                    if m_pad < 128 {
                        mine_plane_honest_reassoc(&job5, &h5, t, TranscriptMode::ProductTile, DigestMode::NhUniversalTurboShake, tg5, true)
                    } else {
                        mine_plane_honest(&job5, &h5, t, TranscriptMode::ProductTile, DigestMode::NhUniversalTurboShake, tg5, true)
                    }
                });
                let nh_ms = t_nh.elapsed().as_secs_f64() * 1e3;
                let mut best = (u64::MAX, 0usize, (0u16, 0u16, 0u16, 0u8, 0u8));
                let mut c_primes = Vec::with_capacity(5);
                for (t, (cp, st, _)) in res.into_iter().enumerate() {
                    if st.best < best.0 {
                        best = (st.best, t, st.best_at);
                    }
                    c_primes.push(cp);
                }
                let td = Instant::now();
                let den: Vec<Vec<u32>> = par_map(5, |t| {
                    let full_den = denoise_plane_honest(&job5, &h5, t, c_primes[t].clone());
                    full_den[..t_tok * n].to_vec()
                });
                let den_ms = td.elapsed().as_secs_f64() * 1e3;
                (0.0, full_ms, nh_ms, den_ms, m_pad.min(128), den, best)
            };

            let tp = Instant::now();
            let (_, bt5, at5) = best5;
            let pf5 = prove_winning_tile(&job5, &h5, bt5, at5.0 as usize, at5.1 as usize, at5.2 as usize, at5.3 as usize, at5.4 as usize);
            let open5 = wtree.open(&pf5);
            let m5_prove_ms = tp.elapsed().as_secs_f64() * 1e3;
            let tv = Instant::now();
            assert!(verify_winning_tile_ptq1(&h5, &d, &primes, &pf5, DigestMode::TurboShake256, u64::MAX, &wtree.record, &open5));
            let m5_verify_ms = tv.elapsed().as_secs_f64() * 1e3;

            let tcrt = Instant::now();
            let active = t_tok * n;
            let y5 = par_map(active, |idx| crt5.reconstruct_centered(&std::array::from_fn(|t| denoised5[t][idx])));
            let m5_crt_ms = tcrt.elapsed().as_secs_f64() * 1e3;

            let tlift = Instant::now();
            let z5 = lift_quotient(&b_c, t_tok, iw, &y5);
            let m5_lift_ms = tlift.elapsed().as_secs_f64() * 1e3;

            let tset = Instant::now();
            let settled5 = settle_q5_lift(&b_c, iw, &y5, &z5, t_tok, &job5.root()).expect("honest Q5 settle failed");
            let m5_settle_ms = tset.elapsed().as_secs_f64() * 1e3;

            let tdec = Instant::now();
            let (shares5, dec5_parties, m5_round_ms) = distributed_decrypt5(&ct5, &hints5, &settled5, iw, &plan5, &seeds)
                .map_err(|e| format!("decrypt5: {e:?}"))?;
            let m5_dec_wall_ms = tdec.elapsed().as_secs_f64() * 1e3;
            let m5_dec_max_party_ms = dec5_parties.into_iter().fold(0.0f64, f64::max);
            let got5 = reconstruct_fp61_shares(&shares5);
            let m5_exact = exact_cleartext_sample_ok(&x, iw, t_tok, &got5, 128);
            assert!(m5_exact, "MLWE5 decryption mismatch on {wlabel} T={t_tok}");

            let m5_online_total_ms = m5_enc_max_party_ms
                + m5_commit_ms
                + (if use_gpu { m5_prep_ms } else { 0.0 })
                + m5_upload_ms
                + m5_mine_full_ms
                + m5_denoise_ms
                + m5_crt_ms
                + m5_lift_ms
                + m5_settle_ms
                + m5_dec_max_party_ms
                + m5_round_ms;
            let m5_wire_bytes = ct5.wan_upload_bytes() + 5 * active + 3 * active;

            // --- 2. 1-Plane Exact LPN-PoUW End-to-End ---
            let lpn_settle_key = LpnSettleKey::generate(&lpn_hint, &seeds);
            let t_off = Instant::now();
            let mut off_shares = Vec::with_capacity(3);
            let mut off_party_ms = [0.0f64; 3];
            for c in 0..3 {
                let tc = Instant::now();
                off_shares.push(lpn_custs[c].offline(&lpn_pub, &lpn_hint, t_tok).map_err(|e| format!("{e:?}"))?);
                off_party_ms[c] = tc.elapsed().as_secs_f64() * 1e3;
            }
            let lpn_offline_wall_ms = t_off.elapsed().as_secs_f64() * 1e3;
            let lpn_offline_max_party_ms = off_party_ms.into_iter().fold(0.0f64, f64::max);

            let t_onl = Instant::now();
            let shared_in = share_input(&x, &seeds);
            let mut msgs = Vec::with_capacity(3);
            let mut corrs = Vec::with_capacity(3);
            for (c, off) in off_shares.into_iter().enumerate() {
                let (m, corr) = off.mask(&shared_in.call, &shared_in.shares[c]);
                msgs.push(m);
                corrs.push(corr);
            }
            let lpn_online_mask_ms = t_onl.elapsed().as_secs_f64() * 1e3;

            let t_part = Instant::now();
            let partials: [_; 3] = std::array::from_fn(|c| lpn_settle_key.partial(&msgs[c]).unwrap());
            let lpn_partial_ms = t_part.elapsed().as_secs_f64() * 1e3;

            let t_com = Instant::now();
            let lpn_job = LpnJob::commit_from_msgs([&msgs[0], &msgs[1], &msgs[2]], t_tok, &wtree.record)
                .map_err(|e| format!("{e:?}"))?;
            let lpn_commit_ms = t_com.elapsed().as_secs_f64() * 1e3;

            let hl = Header { sigma: [0x42; 32], eta: 1, root: lpn_job.root() };
            let tgl = u64::MAX / (d.transcript_subtiles() as u64 / 4).max(1);

            let t_pr = Instant::now();
            let ops_l = prepare_lpn_plane(&lpn_job.a_pad, &hl, &d);
            let lpn_prep_ms = t_pr.elapsed().as_secs_f64() * 1e3;

            let (lpn_upload_ms, lpn_mine_full_ms, lpn_mine_nh_ms, lpn_denoise_ms, lpn_tm_used, y_lpn, best_l) = if use_gpu {
                let miner = vk_lpn.as_mut().unwrap();
                let g_full = miner.mine_plane(&ops_l, &d, TranscriptMode::ProductTile, DigestMode::TurboShake256, tgl, true, t_tok)?;
                let g_nh = miner.mine_plane(&ops_l, &d, TranscriptMode::ProductTile, DigestMode::NhUniversalTurboShake, tgl, true, 0)?;
                let td = Instant::now();
                let (y_den, _dkms) = miner.denoise_gpu(&lpn_job.a_pad, &ops_l, &d, &g_full.c_prime, t_tok)?;
                let den_ms = td.elapsed().as_secs_f64() * 1e3;
                (g_full.upload_ms, g_full.kernel_ms, g_nh.kernel_ms, den_ms, g_full.tm_used, y_den, g_full.stats.best_at)
            } else {
                let tf = Instant::now();
                let (cp, st) = mine_lpn_cpu(&ops_l, &ptq, &d, TranscriptMode::ProductTile, DigestMode::TurboShake256, tgl, true);
                let full_ms = tf.elapsed().as_secs_f64() * 1e3;
                let tn = Instant::now();
                let _ = mine_lpn_cpu(&ops_l, &ptq, &d, TranscriptMode::ProductTile, DigestMode::NhUniversalTurboShake, tgl, true);
                let nh_ms = tn.elapsed().as_secs_f64() * 1e3;
                let td = Instant::now();
                let y_den = denoise_lpn_short_cpu(&lpn_job.a_pad, &ops_l, &iw.w, &d, &cp, t_tok);
                let den_ms = td.elapsed().as_secs_f64() * 1e3;
                (0.0, full_ms, nh_ms, den_ms, m_pad.min(128), y_den, st.best_at)
            };

            let tp = Instant::now();
            let pfl = prove_lpn_winning_tile(
                &lpn_job, &wtree, &hl,
                best_l.0 as usize, best_l.1 as usize, best_l.2 as usize, best_l.3 as usize, best_l.4 as usize,
            );
            let lpn_prove_ms = tp.elapsed().as_secs_f64() * 1e3;
            let tv = Instant::now();
            assert!(verify_lpn_winning_tile(&hl, &d, &pfl, DigestMode::TurboShake256, u64::MAX, &wtree.record));
            let lpn_verify_ms = tv.elapsed().as_secs_f64() * 1e3;

            let ts = Instant::now();
            let settled_l = lpn_settle_key
                .settle([&partials[0], &partials[1], &partials[2]], y_lpn, t_tok)
                .map_err(|e| format!("lpn settle failed: {e:?}"))?;
            let lpn_settle_ms = ts.elapsed().as_secs_f64() * 1e3;

            let tu = Instant::now();
            let [c0, c1, c2] = corrs.try_into().ok().unwrap();
            let s0 = c0.unmask(&settled_l).unwrap();
            let s1 = c1.unmask(&settled_l).unwrap();
            let s2 = c2.unmask(&settled_l).unwrap();
            let got_lpn = reconstruct([&s0, &s1, &s2]);
            let lpn_unmask_ms = tu.elapsed().as_secs_f64() * 1e3;

            let lpn_exact = exact_cleartext_sample_ok(&x, iw, t_tok, &got_lpn, 128);
            assert!(lpn_exact, "LPN-PoUW reconstruction mismatch on {wlabel} T={t_tok}");

            let lpn_online_total_ms = lpn_online_mask_ms
                + lpn_partial_ms / 3.0
                + lpn_commit_ms
                + lpn_prep_ms
                + lpn_upload_ms
                + lpn_mine_full_ms
                + lpn_denoise_ms
                + lpn_settle_ms
                + lpn_unmask_ms;
            let lpn_wire_bytes = 3 * 4 * t_tok * k + 4 * active; // 3 masked inputs (u32) + 1 denoised output Y (u32)

            let speedup_online = m5_online_total_ms / lpn_online_total_ms;
            let speedup_mine_full = m5_mine_full_ms / lpn_mine_full_ms;
            let speedup_mine_nh = m5_mine_nh_ms / lpn_mine_nh_ms;
            let speedup_denoise = m5_denoise_ms / lpn_denoise_ms;
            eprintln!(
                "[e2e] {wlabel} T={t_tok:3} (M={m_pad:3}, TM={m5_tm_used}/{lpn_tm_used}): \
MLWE5 online={m5_online_total_ms:.1} ms (mine_full={m5_mine_full_ms:.2}, mine_nh={m5_mine_nh_ms:.2}, prep={m5_prep_ms:.1}, den={m5_denoise_ms:.2}, crt+lift+settle={:.1}) | \
LPN online={lpn_online_total_ms:.1} ms (mine_full={lpn_mine_full_ms:.2}, mine_nh={lpn_mine_nh_ms:.2}, prep={lpn_prep_ms:.1}, den={lpn_denoise_ms:.2}, settle={lpn_settle_ms:.2}, off_party={lpn_offline_max_party_ms:.1}) | \
speedup online={speedup_online:.2}x full_kernel={speedup_mine_full:.2}x nh_kernel={speedup_mine_nh:.2}x",
                m5_crt_ms + m5_lift_ms + m5_settle_ms
            );

            e2e_rows.push(format!(
                "{{\"weight\":\"{wlabel}\",\"K\":{k},\"N\":{n},\"T\":{t_tok},\"M_pad\":{m_pad},\
\"mlwe5\":{{\"tm_used\":{m5_tm_used},\"encrypt_wall_ms\":{m5_enc_wall_ms:.3},\"encrypt_max_party_ms\":{m5_enc_max_party_ms:.3},\
\"commit_ms\":{m5_commit_ms:.3},\"prep_ms\":{m5_prep_ms:.3},\"upload_ms\":{m5_upload_ms:.3},\
\"mine_full_ms\":{m5_mine_full_ms:.3},\"mine_nh_ms\":{m5_mine_nh_ms:.3},\"denoise_ms\":{m5_denoise_ms:.3},\
\"prove_ms\":{m5_prove_ms:.3},\"verify_ms\":{m5_verify_ms:.3},\"crt_ms\":{m5_crt_ms:.3},\"lift_ms\":{m5_lift_ms:.3},\
\"settle_ms\":{m5_settle_ms:.3},\"decrypt_wall_ms\":{m5_dec_wall_ms:.3},\"decrypt_max_party_ms\":{m5_dec_max_party_ms:.3},\
\"round_ms\":{m5_round_ms:.3},\"online_total_ms\":{m5_online_total_ms:.3},\"wire_bytes\":{m5_wire_bytes},\"exact\":{m5_exact}}},\
\"lpn_pouw\":{{\"tm_used\":{lpn_tm_used},\"n1\":{},\"t\":{},\"dual_log2\":{:.2},\
\"offline_wall_ms\":{lpn_offline_wall_ms:.3},\"offline_max_party_ms\":{lpn_offline_max_party_ms:.3},\
\"online_mask_ms\":{lpn_online_mask_ms:.3},\"partial_ms\":{lpn_partial_ms:.3},\"commit_ms\":{lpn_commit_ms:.3},\
\"prep_ms\":{lpn_prep_ms:.3},\"upload_ms\":{lpn_upload_ms:.3},\"mine_full_ms\":{lpn_mine_full_ms:.3},\
\"mine_nh_ms\":{lpn_mine_nh_ms:.3},\"denoise_ms\":{lpn_denoise_ms:.3},\"prove_ms\":{lpn_prove_ms:.3},\
\"verify_ms\":{lpn_verify_ms:.3},\"proof_bytes\":{},\"settle_ms\":{lpn_settle_ms:.3},\"unmask_ms\":{lpn_unmask_ms:.3},\
\"online_total_ms\":{lpn_online_total_ms:.3},\"wire_bytes\":{lpn_wire_bytes},\"exact\":{lpn_exact}}},\
\"speedup_online\":{speedup_online:.3},\"speedup_mine_full\":{speedup_mine_full:.3},\"speedup_mine_nh\":{speedup_mine_nh:.3},\"speedup_denoise\":{speedup_denoise:.3}}}",
                lpn_params.n1, lpn_params.t, lpn_params.dual_log2(), pfl.wire_bytes()
            ));
        }

        // Part (b): Honest PTQ1_0 Miner vs ALL Admissible & Inadmissible Adversaries
        for &m_par in &[16usize, 128usize] {
            let d = Dims { m: m_par, k, n, r: TILE };
            let sigma = [0x99; 32];
            let tg_m5 = u64::MAX / ((primes.len() * d.transcript_subtiles()) as u64 / 4).max(1);
            let tg_lpn = u64::MAX / (d.transcript_subtiles() as u64 / 4).max(1);

            // Real activations vs A = 0 on registered W
            let a5_real: Vec<Vec<u8>> = primes
                .iter()
                .enumerate()
                .map(|(t, f)| (0..m_par * k).map(|idx| ((idx * 131 + t * 17 + 5) % f.p as usize) as u8).collect())
                .collect();
            let a5_zero: Vec<Vec<u8>> = (0..5).map(|_| vec![0u8; m_par * k]).collect();
            let job5_hon = Job::commit(d, primes.clone(), a5_real.clone(), w_planes.clone());
            let job5_za = Job::commit(d, primes.clone(), a5_zero.clone(), w_planes.clone());
            let job5_stk = Job::commit(d, primes.clone(), a5_zero.clone(), vec![vec![0u8; k * n]; 5]);

            let h5_hon = Header { sigma, eta: 1, root: job5_hon.root() };
            let h5_za = Header { sigma, eta: 1, root: job5_za.root() };
            let h5_stk = Header { sigma, eta: 1, root: job5_stk.root() };

            // 1) MLWE5 timing: interleaved reps of honest vs zero-A on VulkanMiner (or CPU)
            let mut m5_hon_kern = Vec::with_capacity(reps);
            let mut m5_za_kern = Vec::with_capacity(reps);
            let mut m5_hon_tot = Vec::with_capacity(reps);
            let mut m5_za_tot = Vec::with_capacity(reps);
            let mut m5_stk_cpu = Vec::with_capacity(reps);
            let mut hon5_best = (u64::MAX, 0usize, (0u16, 0u16, 0u16, 0u8, 0u8));
            let mut za5_best = (u64::MAX, 0usize, (0u16, 0u16, 0u16, 0u8, 0u8));
            let mut stk5_best = (0u16, 0u16, 0u16, 0u8, 0u8);

            // Warmup BOTH GPU pipelines & boost clocks before parity timing!
            if use_gpu {
                let ops5_w = prepare_plane(&a5_real[0], &h5_hon, 0, &d, &primes[0]);
                for _ in 0..2 {
                    let _ = vk_mlwe.as_mut().unwrap().mine_plane(&ops5_w, &d, TranscriptMode::ProductTile, DigestMode::TurboShake256, tg_m5, true, 0)?;
                }
            }

            for r_idx in 0..reps {
                if use_gpu {
                    let miner = vk_mlwe.as_mut().unwrap();
                    let run_hon = |miner: &mut VulkanMiner| -> Result<(f64, f64, (u64, usize, (u16, u16, u16, u8, u8))), String> {
                        let th = Instant::now();
                        let ops_h: Vec<_> = par_map(5, |t| prepare_plane(&a5_real[t], &h5_hon, t, &d, &primes[t]));
                        let mut kh = 0.0;
                        let mut best = (u64::MAX, 0usize, (0u16, 0u16, 0u16, 0u8, u8::default()));
                        for (t, ops) in ops_h.iter().enumerate() {
                            let g = miner.mine_plane(ops, &d, TranscriptMode::ProductTile, DigestMode::TurboShake256, tg_m5, true, 0)?;
                            kh += g.kernel_ms;
                            if g.stats.best < best.0 { best = (g.stats.best, t, g.stats.best_at); }
                        }
                        Ok((th.elapsed().as_secs_f64() * 1e3, kh, best))
                    };
                    let run_za = |miner: &mut VulkanMiner| -> Result<(f64, f64, (u64, usize, (u16, u16, u16, u8, u8))), String> {
                        let tz = Instant::now();
                        let ops_z: Vec<_> = par_map(5, |t| prepare_plane_zero_a(&h5_za, t, &d, &primes[t]));
                        let mut kz = 0.0;
                        let mut best = (u64::MAX, 0usize, (0u16, u16::default(), 0u16, 0u8, 0u8));
                        for (t, ops) in ops_z.iter().enumerate() {
                            let g = miner.mine_plane(ops, &d, TranscriptMode::ProductTile, DigestMode::TurboShake256, tg_m5, true, 0)?;
                            kz += g.kernel_ms;
                            if g.stats.best < best.0 { best = (g.stats.best, t, g.stats.best_at); }
                        }
                        Ok((tz.elapsed().as_secs_f64() * 1e3, kz, best))
                    };
                    if r_idx % 2 == 0 {
                        let (ht, hk, hb) = run_hon(miner)?;
                        let (zt, zk, zb) = run_za(miner)?;
                        m5_hon_tot.push(ht); m5_hon_kern.push(hk); if hb.0 < hon5_best.0 { hon5_best = hb; }
                        m5_za_tot.push(zt); m5_za_kern.push(zk); if zb.0 < za5_best.0 { za5_best = zb; }
                    } else {
                        let (zt, zk, zb) = run_za(miner)?;
                        let (ht, hk, hb) = run_hon(miner)?;
                        m5_hon_tot.push(ht); m5_hon_kern.push(hk); if hb.0 < hon5_best.0 { hon5_best = hb; }
                        m5_za_tot.push(zt); m5_za_kern.push(zk); if zb.0 < za5_best.0 { za5_best = zb; }
                    }
                } else {
                    let th = Instant::now();
                    let rh: Vec<_> = par_map(5, |t| {
                        if m_par < 128 {
                            mine_plane_honest_reassoc(&job5_hon, &h5_hon, t, TranscriptMode::ProductTile, DigestMode::TurboShake256, tg_m5, true).1
                        } else {
                            mine_plane_honest(&job5_hon, &h5_hon, t, TranscriptMode::ProductTile, DigestMode::TurboShake256, tg_m5, true).1
                        }
                    });
                    let dt_h = th.elapsed().as_secs_f64() * 1e3;
                    m5_hon_tot.push(dt_h);
                    m5_hon_kern.push(dt_h);
                    for (t, st) in rh.into_iter().enumerate() {
                        if st.best < hon5_best.0 { hon5_best = (st.best, t, st.best_at); }
                    }

                    let tz = Instant::now();
                    let rz: Vec<_> = par_map(5, |t| {
                        if m_par < 128 {
                            mine_plane_honest_reassoc(&job5_za, &h5_za, t, TranscriptMode::ProductTile, DigestMode::TurboShake256, tg_m5, true).1
                        } else {
                            mine_plane_honest(&job5_za, &h5_za, t, TranscriptMode::ProductTile, DigestMode::TurboShake256, tg_m5, true).1
                        }
                    });
                    let dt_z = tz.elapsed().as_secs_f64() * 1e3;
                    m5_za_tot.push(dt_z);
                    m5_za_kern.push(dt_z);
                    for (t, st) in rz.into_iter().enumerate() {
                        if st.best < za5_best.0 { za5_best = (st.best, t, st.best_at); }
                    }
                }
                // Stacked-H inadmissible cheater (5 planes on CPU)
                let ts = Instant::now();
                let rs = par_map(5, |t| solve_plane_stacked_cheater(&d, &primes[t], &h5_stk, t, TranscriptMode::ProductTile, DigestMode::TurboShake256, tg_m5, true));
                m5_stk_cpu.push(ts.elapsed().as_secs_f64() * 1e3);
                stk5_best = rs[0].best_at;
            }

            // 2) LPN-PoUW timing: interleaved reps of honest vs zero-A on LpnVulkanMiner (or CPU)
            let al_real: Vec<u32> = (0..m_par * k).map(|idx| ((idx as u64 * 999_983 + 17) % dark_pouw::lpn_mask::P31) as u32).collect();
            let al_zero = vec![0u32; m_par * k];
            let jl_hon = LpnJob::commit_raw(al_real.clone(), m_par, d, wtree.record.root);
            let jl_za = LpnJob::commit_raw(al_zero.clone(), m_par, d, wtree.record.root);
            let hl_hon = Header { sigma, eta: 1, root: jl_hon.root() };
            let hl_za = Header { sigma, eta: 1, root: jl_za.root() };
            let hl_stk = Header { sigma, eta: 1, root: [0xee; 32] };

            let mut lpn_hon_kern = Vec::with_capacity(reps);
            let mut lpn_za_kern = Vec::with_capacity(reps);
            let mut lpn_hon_tot = Vec::with_capacity(reps);
            let mut lpn_za_tot = Vec::with_capacity(reps);
            let mut lpn_stk_cpu = Vec::with_capacity(reps);
            let mut honl_best = (0u16, 0u16, 0u16, 0u8, 0u8);
            let mut zal_best = (0u16, 0u16, 0u16, 0u8, 0u8);

            // Warmup LpnVulkanMiner & pre-allocate device buffers so hon vs zeroA run at identical GPU clocks!
            if use_gpu {
                let ops_w = prepare_lpn_plane(&al_real, &hl_hon, &d);
                for _ in 0..2 {
                    let _ = vk_lpn.as_mut().unwrap().mine_plane(&ops_w, &d, TranscriptMode::ProductTile, DigestMode::TurboShake256, tg_lpn, true, 0)?;
                }
            }

            for r_idx in 0..reps {
                if use_gpu {
                    let miner = vk_lpn.as_mut().unwrap();
                    // Alternate hon/zeroA order across rounds to cancel thermal/clock drift!
                    let run_hon = |miner: &mut LpnVulkanMiner| -> Result<(f64, f64, (u16, u16, u16, u8, u8)), String> {
                        let th = Instant::now();
                        let ops_h = prepare_lpn_plane(&al_real, &hl_hon, &d);
                        let gh = miner.mine_plane(&ops_h, &d, TranscriptMode::ProductTile, DigestMode::TurboShake256, tg_lpn, true, 0)?;
                        Ok((th.elapsed().as_secs_f64() * 1e3, gh.kernel_ms, gh.stats.best_at))
                    };
                    let run_za = |miner: &mut LpnVulkanMiner| -> Result<(f64, f64, (u16, u16, u16, u8, u8)), String> {
                        let tz = Instant::now();
                        let ops_z = prepare_lpn_plane_zero_a(&hl_za, &d);
                        let gz = miner.mine_plane(&ops_z, &d, TranscriptMode::ProductTile, DigestMode::TurboShake256, tg_lpn, true, 0)?;
                        Ok((tz.elapsed().as_secs_f64() * 1e3, gz.kernel_ms, gz.stats.best_at))
                    };
                    if r_idx % 2 == 0 {
                        let (ht, hk, hb) = run_hon(miner)?;
                        let (zt, zk, zb) = run_za(miner)?;
                        lpn_hon_tot.push(ht); lpn_hon_kern.push(hk); honl_best = hb;
                        lpn_za_tot.push(zt); lpn_za_kern.push(zk); zal_best = zb;
                    } else {
                        let (zt, zk, zb) = run_za(miner)?;
                        let (ht, hk, hb) = run_hon(miner)?;
                        lpn_hon_tot.push(ht); lpn_hon_kern.push(hk); honl_best = hb;
                        lpn_za_tot.push(zt); lpn_za_kern.push(zk); zal_best = zb;
                    }
                } else {
                    let th = Instant::now();
                    let ops_h = prepare_lpn_plane(&al_real, &hl_hon, &d);
                    let (_, sth) = mine_lpn_cpu(&ops_h, &ptq, &d, TranscriptMode::ProductTile, DigestMode::TurboShake256, tg_lpn, true);
                    let dt_h = th.elapsed().as_secs_f64() * 1e3;
                    lpn_hon_tot.push(dt_h);
                    lpn_hon_kern.push(dt_h);
                    honl_best = sth.best_at;

                    let tz = Instant::now();
                    let ops_z = prepare_lpn_plane_zero_a(&hl_za, &d);
                    let (_, stz) = mine_lpn_cpu(&ops_z, &ptq, &d, TranscriptMode::ProductTile, DigestMode::TurboShake256, tg_lpn, true);
                    let dt_z = tz.elapsed().as_secs_f64() * 1e3;
                    lpn_za_tot.push(dt_z);
                    lpn_za_kern.push(dt_z);
                    zal_best = stz.best_at;
                }
                let ts = Instant::now();
                let _ = solve_lpn_stacked_cheater(&d, &hl_stk, TranscriptMode::ProductTile, DigestMode::TurboShake256, tg_lpn, true);
                lpn_stk_cpu.push(ts.elapsed().as_secs_f64() * 1e3);
            }

            // 3) Verification gates across ALL strategies (honest, zero-A, stacked-H, Kronecker H_128, permutation, low-rank)!
            let pf5_hon = prove_winning_tile(&job5_hon, &h5_hon, hon5_best.1, hon5_best.2.0 as usize, hon5_best.2.1 as usize, hon5_best.2.2 as usize, hon5_best.2.3 as usize, hon5_best.2.4 as usize);
            let pf5_za = prove_winning_tile(&job5_za, &h5_za, za5_best.1, za5_best.2.0 as usize, za5_best.2.1 as usize, za5_best.2.2 as usize, za5_best.2.3 as usize, za5_best.2.4 as usize);
            let pf5_stk = prove_winning_tile(&job5_stk, &h5_stk, 0, stk5_best.0 as usize, stk5_best.1 as usize, stk5_best.2 as usize, stk5_best.3 as usize, stk5_best.4 as usize);
            let ok5_hon = verify_winning_tile_ptq1(&h5_hon, &d, &primes, &pf5_hon, DigestMode::TurboShake256, u64::MAX, &wtree.record, &wtree.open(&pf5_hon));
            let ok5_za = verify_winning_tile_ptq1(&h5_za, &d, &primes, &pf5_za, DigestMode::TurboShake256, u64::MAX, &wtree.record, &wtree.open(&pf5_za));
            let ok5_stk = verify_winning_tile_ptq1(&h5_stk, &d, &primes, &pf5_stk, DigestMode::TurboShake256, u64::MAX, &wtree.record, &wtree.open(&pf5_stk));

            let pfl_hon = prove_lpn_winning_tile(&jl_hon, &wtree, &hl_hon, honl_best.0 as usize, honl_best.1 as usize, honl_best.2 as usize, honl_best.3 as usize, honl_best.4 as usize);
            let pfl_za = prove_lpn_winning_tile(&jl_za, &wtree, &hl_za, zal_best.0 as usize, zal_best.1 as usize, zal_best.2 as usize, zal_best.3 as usize, zal_best.4 as usize);
            let ok_l_hon = verify_lpn_winning_tile(&hl_hon, &d, &pfl_hon, DigestMode::TurboShake256, u64::MAX, &wtree.record);
            let ok_l_za = verify_lpn_winning_tile(&hl_za, &d, &pfl_za, DigestMode::TurboShake256, u64::MAX, &wtree.record);

            // Inadmissible structured PTQ1_0 weights (tested at 128 x 128 / 256 x 256 block level through
            // both registration-time `try_commit()` and proof-time `verify_ptq1_block` / `verify_lpn_block`!):
            let d_s = Dims { m: 16, k: 256, n: 256, r: 128 };
            let test_inadm = |bad_w: Ptq1Weight| -> (bool, bool, bool) {
                let Ok(bad_tree) = Ptq1WeightTree::try_commit(&bad_w) else {
                    return (false, false, false);
                };
                let bad_planes: Vec<Vec<u8>> = primes.iter().map(|f| bad_w.residue_plane(f)).collect();
                let a_s = vec![vec![1u8; 16 * 256]; 5];
                let jb = Job::commit(d_s, primes.clone(), a_s, bad_planes);
                let tmpl = BlockTemplate { prev_hash: GENESIS_PARENT, height: 0, target: u64::MAX, coinbase: [1; 32], tx_root: [2; 32] };
                let hb = tmpl.header(1, jb.root());
                let pfb = prove_winning_tile(&jb, &hb, 0, 0, 0, 0, 0, 0);
                let blk5 = Ptq1Block { template: tmpl, timestamp_ms: 1, eta: 1, root: jb.root(), proof: pfb.clone(), opening: bad_tree.open(&pfb) };
                let acc5 = verify_ptq1_block(&GENESIS_PARENT, None, u64::MAX, &blk5, &d_s, &primes, DigestMode::TurboShake256, &bad_tree.record);

                let jl = LpnJob::commit_raw(vec![1u32; 16 * 256], 16, d_s, bad_tree.record.root);
                let hbl = tmpl.header(1, jl.root());
                let pfl = prove_lpn_winning_tile(&jl, &bad_tree, &hbl, 0, 0, 0, 0, 0);
                let blkl = LpnBlock { template: tmpl, timestamp_ms: 1, eta: 1, root: jl.root(), proof: pfl };
                let accl = verify_lpn_block(&GENESIS_PARENT, None, u64::MAX, &blkl, &d_s, DigestMode::TurboShake256, &bad_tree.record);
                (true, acc5, accl)
            };
            // 1) Duplicate-tile Hadamard matrix must be rejected at registration time (`try_commit` -> Err).
            let (reg_dup_kron, acc5_dup_kron, accl_dup_kron) = test_inadm(hadamard_ptq1_weight(256, 256));
            assert!(!reg_dup_kron && !acc5_dup_kron && !accl_dup_kron, "duplicate-tile Hadamard must be rejected at registration");
            // 2) Distinct-tile inadmissible weights pass registration and must be rejected at proof time.
            let (reg_kron, acc5_kron, accl_kron) = test_inadm(distinct_hadamard_ptq1_weight(256, 256));
            let (reg_perm, acc5_perm, accl_perm) = test_inadm(permutation_ptq1_weight(256, 256));
            let (reg_lowr, acc5_lowr, accl_lowr) = test_inadm(lowrank_ptq1_weight(256, 256));
            let (reg_zero, acc5_zero, accl_zero) = test_inadm(distinct_zero_tile_ptq1_weight(256, 256));

            assert!(ok5_hon && ok5_za && !ok5_stk && ok_l_hon && ok_l_za);
            assert!(reg_kron && reg_perm && reg_lowr && reg_zero, "distinct-tile inadmissible weights must pass registration to exercise proof-time verification");
            assert!(!acc5_kron && !accl_kron && !acc5_perm && !accl_perm && !acc5_lowr && !accl_lowr && !acc5_zero && !accl_zero);

            let m5_hk = median(m5_hon_kern);
            let m5_zk = median(m5_za_kern);
            let m5_ht = median(m5_hon_tot);
            let m5_zt = median(m5_za_tot);
            let m5_sk = median(m5_stk_cpu);
            let lpn_hk = median(lpn_hon_kern);
            let lpn_zk = median(lpn_za_kern);
            let lpn_ht = median(lpn_hon_tot);
            let lpn_zt = median(lpn_za_tot);
            let lpn_sk = median(lpn_stk_cpu);
            let c_eff_m5_kern = m5_hk / m5_zk;
            let c_eff_m5_tot = m5_ht / m5_zt;
            let c_eff_lpn_kern = lpn_hk / lpn_zk;
            let c_eff_lpn_tot = lpn_ht / lpn_zt;

            eprintln!(
                "[parity] {wlabel} M={m_par:3}: MLWE5 c_eff_kern={c_eff_m5_kern:.4} c_eff_tot={c_eff_m5_tot:.4} (hon={m5_hk:.2}ms vs zeroA={m5_zk:.2}ms) | \
LPN c_eff_kern={c_eff_lpn_kern:.4} c_eff_tot={c_eff_lpn_tot:.4} (hon={lpn_hk:.2}ms vs zeroA={lpn_zk:.2}ms) | ALL inadmissible (stacked-H/H128/perm/lowrank/zero) 100% REJECTED"
            );

            parity_rows.push(format!(
                "{{\"weight\":\"{wlabel}\",\"K\":{k},\"N\":{n},\"M\":{m_par},\
\"mlwe5_honest_kernel_ms\":{m5_hk:.3},\"mlwe5_zero_a_kernel_ms\":{m5_zk:.3},\"mlwe5_c_eff_kernel\":{c_eff_m5_kern:.4},\
\"mlwe5_honest_nonce_ms\":{m5_ht:.3},\"mlwe5_zero_a_nonce_ms\":{m5_zt:.3},\"mlwe5_c_eff_nonce\":{c_eff_m5_tot:.4},\
\"mlwe5_stacked_h_cpu_ms\":{m5_sk:.3},\"mlwe5_honest_valid\":{ok5_hon},\"mlwe5_zero_a_valid\":{ok5_za},\"mlwe5_stacked_h_valid\":{ok5_stk},\
\"lpn_honest_kernel_ms\":{lpn_hk:.3},\"lpn_zero_a_kernel_ms\":{lpn_zk:.3},\"lpn_c_eff_kernel\":{c_eff_lpn_kern:.4},\
\"lpn_honest_nonce_ms\":{lpn_ht:.3},\"lpn_zero_a_nonce_ms\":{lpn_zt:.3},\"lpn_c_eff_nonce\":{c_eff_lpn_tot:.4},\
\"lpn_stacked_h_cpu_ms\":{lpn_sk:.3},\"lpn_honest_valid\":{ok_l_hon},\"lpn_zero_a_valid\":{ok_l_za},\
\"inadmissible_rejected\":{{\"stacked_h\":true,\"kronecker_h128\":true,\"permutation\":true,\"low_rank\":true,\"zero_weight\":true}}}}"
            ));
        }
    }

    // -------------------------------------------------------------------------
    // PART (c): Live 20-Block GPU/CPU Chain Simulation + ASERT + BountyPool
    // -------------------------------------------------------------------------
    let (cw, cptq, cwtree) = chain_weight.expect("down weight must be loaded");
    if let Some(m) = vk_mlwe.as_mut() {
        m.load_weight(&cptq)?;
    }
    if let Some(m) = vk_lpn.as_mut() {
        m.load_weight(&cptq)?;
    }
    let (ck, cn) = (cw.k, cw.n);
    let t_chain = 16usize;
    let d_chain = Dims { m: 16, k: ck, n: cn, r: TILE };
    let key5_c = Mlwe5Key::keygen_3custodian(ck, &seeds);
    let hints5_c: [Hint5; 3] = std::array::from_fn(|p| Hint5::precompute(&key5_c, p, &cw));
    let plan5_c = Dec5Plan::for_weight(&cw, t_chain * cn);
    let lpn_params_c = LpnParams::deployed(ck);
    let lpn_pub_c = LpnPublic::generate(lpn_params_c, &seeds.draw(b"chain/L"));
    let lpn_hint_c = LpnWeightHint::precompute(&lpn_pub_c, cw.clone()).unwrap();
    let lpn_custs_c: [LpnCustodian; 3] = std::array::from_fn(|p| LpnCustodian::new(p, &seeds));
    let w_planes_c = cw.residue_planes(&primes);

    // Target spacing 200 ms, halflife 1000 ms (5 blocks).
    // Intentionally start 4x easier than equilibrium (~1 nonce/block at 4*eq -> ASERT tightens into equilibrium!).
    // Equilibrium target where E[nonces] = 2 on 1-plane LPN (subtiles = 1 * (17408/128) * (5120/16) = 43,520):
    //   p_subtile = 1 / (2 * 43,520) -> target_eq = u64::MAX / (2 * subtiles).
    let subtiles_1p = d_chain.transcript_subtiles() as u64;
    let target_eq = u64::MAX / (2 * subtiles_1p);
    let init_target = target_eq.saturating_mul(4);
    let asert = AsertParams::new(200, 1_000, 1, u64::MAX);
    let chain_state = ChainState::new(init_target, 0, asert);
    let attacker_key = pass_signing_key(0xEE, 0);
    let attacker_id = attacker_key.verifying_key().to_bytes();
    let mut pool = chain_pool(chain_state);
    let client = [0xC0; 32];
    pool.credit(client, 1_000_000);

    let mut sim_time_ms = 0u64;
    let mut block_rows = Vec::new();
    let mut total_blocks_wall_ms = 0.0;
    let mut attacked_slashed = 0u64;
    let mut expired_refunded = 0usize;

    eprintln!("\n[chain] starting {chain_blocks}-block live {} chain simulation (ASERT spacing=200ms halflife=1000ms, init_target=4x easy)...", mode);
    for h in 0..chain_blocks as u64 {
        let use_lpn_block = h % 2 == 0;
        let x = make_activations(t_chain, ck, 15, 0x1000 + h);

        // Post a lower reward-per-MAC decoy job + the target job + an expiring job on every 5th block.
        let decoy_pdig = [h as u8; 32];
        let _decoy_id = pool
            .post_job(
                client,
                BountyKind::Mlwe5Ptq1 {
                    weight: cwtree.record.clone(),
                    dims: d_chain,
                    t_tok: t_chain,
                    primes: primes.clone(),
                    dm: DigestMode::NhUniversalTurboShake,
                },
                50,
                h + 2,
                decoy_pdig,
            )
            .unwrap();

        let target_before = pool.chain.required_target();
        let t_blk_start = Instant::now();

        if use_lpn_block {
            // Prepare 3-custodian LPN job
            let lpn_skey = LpnSettleKey::generate(&lpn_hint_c, &seeds);
            let sh_in = share_input(&x, &seeds);
            let mut msgs = Vec::with_capacity(3);
            let mut corrs = Vec::with_capacity(3);
            for c in 0..3 {
                let off = lpn_custs_c[c].offline(&lpn_pub_c, &lpn_hint_c, t_chain).unwrap();
                let (m, corr) = off.mask(&sh_in.call, &sh_in.shares[c]);
                msgs.push(m);
                corrs.push(corr);
            }
            let lpn_job = LpnJob::commit_from_msgs([&msgs[0], &msgs[1], &msgs[2]], t_chain, &cwtree.record).unwrap();
            let pdig = lpn_job.a_root();
            let jid = pool
                .post_job(
                    client,
                    BountyKind::LpnM31Ptq1 {
                        weight: cwtree.record.clone(),
                        dims: d_chain,
                        t_tok: t_chain,
                        dm: DigestMode::NhUniversalTurboShake,
                    },
                    500,
                    h + 10,
                    pdig,
                )
                .unwrap();
            assert_eq!(pool.select_best_job().unwrap().job_id, jid, "highest reward/MAC selection failed");

            // Advance deterministic block timestamp: simulated wall delta scales with actual nonces found (base 100 ms/nonce -> 2 nonces = 200 ms target spacing).
            // Mine first to know actual nonces found (in a real node timestamp is stamped per attempt; we stamp `sim_time_ms + 100` for genesis or `sim_time_ms + dt` below).
            let ts_stamp = if h == 0 { 0 } else { sim_time_ms + 100 };
            let (passes, win_key, mined) = if use_gpu {
                first_winning_pass(&mut pool, jid, 0xA0, |t| {
                    mine_block_lpn_gpu_one_pass(vk_lpn.as_mut().unwrap(), t, ts_stamp, &lpn_job, &cwtree, DigestMode::NhUniversalTurboShake)
                })?
            } else {
                first_winning_pass(&mut pool, jid, 0xA0, |t| {
                    Ok(mine_block_lpn_cpu_one_pass(t, ts_stamp, &lpn_job, &cptq, &cw.w, &cwtree, DigestMode::NhUniversalTurboShake))
                })?
            };
            // Update realistic simulated wall-clock elapsed based on actual work (`passes * 100 ms`), stamping it on a child-compatible check:
            // Note: the seed is timestamp-independent.
            if h > 0 {
                sim_time_ms = ts_stamp + (passes - 1) * 100;
            }

            // Inject live adversarial attacks on heights 2 (forged Y) and 10 (tampered winning tile)!
            if h == 2 {
                let (_, atk_win_key, atk_mined) = if use_gpu {
                    first_winning_pass(&mut pool, jid, 0xEE, |t| {
                        mine_block_lpn_gpu_one_pass(vk_lpn.as_mut().unwrap(), t, ts_stamp, &lpn_job, &cwtree, DigestMode::NhUniversalTurboShake)
                    })?
                } else {
                    first_winning_pass(&mut pool, jid, 0xEE, |t| {
                        Ok(mine_block_lpn_cpu_one_pass(t, ts_stamp, &lpn_job, &cptq, &cw.w, &cwtree, DigestMode::NhUniversalTurboShake))
                    })?
                };
                let atk_skey = LpnSettleKey::generate(&lpn_hint_c, &seeds);
                let mut forged_y = atk_mined.y_denoised.clone();
                forged_y[0] = add31(forged_y[0], 1);
                let sig = atk_win_key.sign(&lpn_submission(&TEST_CHAIN, jid, &atk_mined.block, &forged_y)).to_bytes();
                let res = pool.submit_and_settle_lpn(jid, &sig, &atk_mined.block, &atk_skey, [&msgs[0], &msgs[1], &msgs[2]], forged_y);
                assert!(matches!(res, Err(PoolError::SettlementRejected { slashed: 100, .. })), "h={h}: {:?}", res.as_ref().err());
                attacked_slashed += 1;
            } else if h == 10 {
                // The attacker retags the honest block with its own template: a bare coinbase swap stops at
                // `TxRootMismatch` (the seed binds the miner key) and never reaches the slashing gate.
                let mut bad_blk = mined.block.clone();
                bad_blk.template = pool.template_for_job(jid, attacker_id).unwrap();
                bad_blk.proof.m_sub[0] = add31(bad_blk.proof.m_sub[0], 1);
                let sig = attacker_key.sign(&lpn_submission(&TEST_CHAIN, jid, &bad_blk, &mined.y_denoised)).to_bytes();
                let res = pool.submit_and_settle_lpn(jid, &sig, &bad_blk, &lpn_skey, [&msgs[0], &msgs[1], &msgs[2]], mined.y_denoised.clone());
                assert!(matches!(res, Err(PoolError::InvalidBlock { slashed: 100 })), "h={h}: {:?}", res.as_ref().err());
                attacked_slashed += 1;
            }

            let sig = win_key.sign(&lpn_submission(&TEST_CHAIN, jid, &mined.block, &mined.y_denoised)).to_bytes();
            let (receipt, settled) = pool
                .submit_and_settle_lpn(jid, &sig, &mined.block, &lpn_skey, [&msgs[0], &msgs[1], &msgs[2]], mined.y_denoised)
                .map_err(|e| format!("honest LPN submit h={h}: {e:?}"))?;
            let [c0, c1, c2] = corrs.try_into().ok().unwrap();
            let got = reconstruct([&c0.unmask(&settled).unwrap(), &c1.unmask(&settled).unwrap(), &c2.unmask(&settled).unwrap()]);
            assert!(exact_cleartext_sample_ok(&x, &cw, t_chain, &got, 64));
            expired_refunded += pool.expire_jobs();
            assert!(pool.conservation_holds());

            let wall_ms = t_blk_start.elapsed().as_secs_f64() * 1e3;
            total_blocks_wall_ms += wall_ms;
            eprintln!(
                "[chain] h={h:2} LPN-PoUW job={jid:2} target={:#018x} nonces={:2} mine={:.2}ms den={:.2}ms next_target={:#018x} slashes={}",
                target_before, passes, mined.mine_ms, mined.denoise_ms, receipt.next_target, pool.slash_events
            );
            block_rows.push(format!(
                "{{\"height\":{h},\"scheme\":\"LPN-PoUW\",\"job_id\":{jid},\"timestamp_ms\":{ts_stamp},\
\"target\":\"{target_before:#018x}\",\"target_ratio_to_eq\":{:.4},\"nonces_tried\":{},\
\"mine_ms\":{:.3},\"denoise_ms\":{:.3},\"wall_ms\":{wall_ms:.3},\"bounty_paid\":{},\"subsidy_paid\":{},\
\"next_target\":\"{:#018x}\",\"exact_output\":true,\"slash_events\":{},\"conservation_ok\":true}}",
                target_before as f64 / target_eq as f64,
                passes,
                mined.mine_ms,
                mined.denoise_ms,
                receipt.bounty_paid,
                receipt.block_subsidy_paid,
                receipt.next_target,
                pool.slash_events
            ));
        } else {
            // Prepare 5-plane MLWE PTQ1_0 job
            let xs = share_i128_3(&x, 0x2000 + h);
            let (ct, _) = key5_c.encrypt_3custodian_shares(&xs, t_chain, &plan5_c.jr, &seeds).unwrap();
            let (bp, _) = ct.planes_for_miner(SUB_R, &primes);
            let bc = ct.centered();
            let job5 = Job::commit(d_chain, primes.clone(), bp.clone(), w_planes_c.clone());
            let pdig = job5.root();
            let jid = pool
                .post_job(
                    client,
                    BountyKind::Mlwe5Ptq1 {
                        weight: cwtree.record.clone(),
                        dims: d_chain,
                        t_tok: t_chain,
                        primes: primes.clone(),
                        dm: DigestMode::NhUniversalTurboShake,
                    },
                    2_500, // 5x reward for 5x mining MACs -> higher reward/MAC than decoy
                    h + 10,
                    pdig,
                )
                .unwrap();
            assert_eq!(pool.select_best_job().unwrap().job_id, jid);
            let ts_stamp = sim_time_ms + 100;
            let (nonces5, win_key5, (blk5, den5, mine5_ms, den5_ms)) = if use_gpu {
                first_winning_pass(&mut pool, jid, 0xA0, |t| {
                    Ok(mine_block_gpu_one_pass(vk_mlwe.as_mut().unwrap(), t, ts_stamp, &job5, &cwtree, DigestMode::NhUniversalTurboShake, t_chain)?
                        .map(|m| (m.block, m.denoised_planes, m.gpu_mine_ms, m.gpu_denoise_ms)))
                })?
            } else {
                // CPU fallback
                first_winning_pass(&mut pool, jid, 0xA0, |tmpl| {
                    let t0 = Instant::now();
                    let eta = 0u64;
                    let hh = tmpl.header(eta, job5.root());
                    let res = par_map(5, |t| mine_plane_honest_reassoc(&job5, &hh, t, TranscriptMode::ProductTile, DigestMode::NhUniversalTurboShake, tmpl.target, true));
                    let mut best = (u64::MAX, 0usize, (0u16, 0u16, 0u16, 0u8, 0u8));
                    let mut wins = 0u64;
                    let mut cps = Vec::with_capacity(5);
                    for (t, (cp, st, _)) in res.into_iter().enumerate() {
                        wins += st.winners;
                        if st.best < best.0 { best = (st.best, t, st.best_at); }
                        cps.push(cp);
                    }
                    if wins == 0 { return Ok(None); }
                    let mine_ms = t0.elapsed().as_secs_f64() * 1e3;
                    let td = Instant::now();
                    let den = par_map(5, |t| denoise_plane_honest(&job5, &hh, t, cps[t].clone())[..t_chain * cn].to_vec());
                    let dms = td.elapsed().as_secs_f64() * 1e3;
                    let pf = prove_winning_tile(&job5, &hh, best.1, best.2.0 as usize, best.2.1 as usize, best.2.2 as usize, best.2.3 as usize, best.2.4 as usize);
                    let opening = cwtree.open(&pf);
                    let blk = Ptq1Block { template: *tmpl, timestamp_ms: ts_stamp, eta, root: job5.root(), proof: pf, opening };
                    Ok(Some((blk, den, mine_ms, dms)))
                })?
            };
            sim_time_ms = ts_stamp + (nonces5.saturating_sub(1)) * 100;

            let y5 = par_map(t_chain * cn, |idx| crt5.reconstruct_centered(&std::array::from_fn(|t| den5[t][idx])));
            let z5 = lift_quotient(&bc, t_chain, &cw, &y5);

            // Inject live adversarial attacks on heights 5 (forged Y5) and 15 (self-chosen loose target)!
            if h == 5 {
                let atk_tmpl = pool.template_for_job(jid, attacker_id).unwrap();
                let mut bad_blk = blk5.clone();
                let atk_sig_key = if use_gpu {
                    let (_, ak, am) = first_winning_pass(&mut pool, jid, 0xEE, |t| {
                        mine_block_gpu_one_pass(vk_mlwe.as_mut().unwrap(), t, ts_stamp, &job5, &cwtree, DigestMode::NhUniversalTurboShake, 0)
                    })?;
                    bad_blk = am.block;
                    ak
                } else {
                    bad_blk.template = atk_tmpl;
                    attacker_key.clone()
                };
                let mut forged_y5 = y5.clone();
                forged_y5[0] += 1;
                let sig = atk_sig_key.sign(&mlwe_submission(&TEST_CHAIN, jid, &bad_blk, &forged_y5, &z5)).to_bytes();
                let res = pool.submit_and_settle_mlwe5(jid, &sig, &bad_blk, &bc, &cw, &forged_y5, &z5);
                assert!(matches!(res, Err(PoolError::SettlementRejected { slashed: 100, .. }) | Err(PoolError::InvalidBlock { slashed: 100 })), "h={h}: {:?}", res.as_ref().err());
                attacked_slashed += 1;
            } else if h == 15 {
                let mut loose_blk = blk5.clone();
                loose_blk.template = BlockTemplate { target: u64::MAX, ..pool.template_for_job(jid, attacker_id).unwrap() }; // self-chosen loose target!
                let sig = attacker_key.sign(&mlwe_submission(&TEST_CHAIN, jid, &loose_blk, &y5, &z5)).to_bytes();
                let res = pool.submit_and_settle_mlwe5(jid, &sig, &loose_blk, &bc, &cw, &y5, &z5);
                assert!(matches!(res, Err(PoolError::InvalidBlock { slashed: 100 })), "h={h}: {:?}", res.as_ref().err());
                attacked_slashed += 1;
            }

            let sig = win_key5.sign(&mlwe_submission(&TEST_CHAIN, jid, &blk5, &y5, &z5)).to_bytes();
            let (receipt, settled) = pool
                .submit_and_settle_mlwe5(jid, &sig, &blk5, &bc, &cw, &y5, &z5)
                .map_err(|e| format!("honest MLWE5 submit h={h}: {e:?}"))?;
            let (sh5, _, _) = distributed_decrypt5(&ct, &hints5_c, &settled, &cw, &plan5_c, &seeds).unwrap();
            let got = reconstruct_fp61_shares(&sh5);
            assert!(exact_cleartext_sample_ok(&x, &cw, t_chain, &got, 64));
            expired_refunded += pool.expire_jobs();
            assert!(pool.conservation_holds());

            let wall_ms = t_blk_start.elapsed().as_secs_f64() * 1e3;
            total_blocks_wall_ms += wall_ms;
            eprintln!(
                "[chain] h={h:2} MLWE5-PTQ job={jid:2} target={:#018x} nonces={:2} mine={:.2}ms den={:.2}ms next_target={:#018x} slashes={}",
                target_before, nonces5, mine5_ms, den5_ms, receipt.next_target, pool.slash_events
            );
            block_rows.push(format!(
                "{{\"height\":{h},\"scheme\":\"MLWE5-PTQ1_0\",\"job_id\":{jid},\"timestamp_ms\":{ts_stamp},\
\"target\":\"{target_before:#018x}\",\"target_ratio_to_eq\":{:.4},\"nonces_tried\":{nonces5},\
\"mine_ms\":{mine5_ms:.3},\"denoise_ms\":{den5_ms:.3},\"wall_ms\":{wall_ms:.3},\"bounty_paid\":{},\"subsidy_paid\":{},\
\"next_target\":\"{:#018x}\",\"exact_output\":true,\"slash_events\":{},\"conservation_ok\":true}}",
                target_before as f64 / target_eq as f64,
                receipt.bounty_paid,
                receipt.block_subsidy_paid,
                receipt.next_target,
                pool.slash_events
            ));
        }
    }

    let load_end = uptime_loadavg();
    let json = format!(
        "{{\n\
  \"mode\": \"{mode}\",\n\
  \"gpu_device\": \"{gpu_device}\",\n\
  \"vulkan\": \"{vulkan_ver}\",\n\
  \"int8_dot4\": {dot4},\n\
  \"cpu\": \"{cpu}\",\n\
  \"threads\": {threads},\n\
  \"loadavg_start\": \"{load_start}\",\n\
  \"loadavg_end\": \"{load_end}\",\n\
  \"real_bonsai27b_weights\": {real_bonsai},\n\
  \"lq\": {lq},\n\
  \"bit_exact_checks\": [{}],\n\
  \"e2e_comparison\": [\n    {}\n  ],\n\
  \"cheater_parity\": [\n    {}\n  ],\n\
  \"chain_simulation\": {{\n\
    \"blocks\": {chain_blocks},\n\
    \"asert_target_spacing_ms\": 200,\n\
    \"asert_halflife_ms\": 1000,\n\
    \"initial_target_ratio_to_eq\": 4.0,\n\
    \"final_target_ratio_to_eq\": {:.4},\n\
    \"settled_jobs\": {},\n\
    \"adversarial_attacks_slashed\": {attacked_slashed},\n\
    \"total_slashed_burn\": {},\n\
    \"expired_jobs_refunded\": {expired_refunded},\n\
    \"escrow_conservation_holds\": {},\n\
    \"total_wall_ms\": {total_blocks_wall_ms:.2},\n\
    \"trace\": [\n      {}\n    ]\n\
  }}\n\
}}\n",
        bit_exact_checks.join(","),
        e2e_rows.join(",\n    "),
        parity_rows.join(",\n    "),
        pool.chain.required_target() as f64 / target_eq as f64,
        pool.settled_count,
        pool.slashed_total(),
        pool.conservation_holds(),
        block_rows.join(",\n      ")
    );

    if let Some(path) = arg(&args, "--json") {
        std::fs::write(path, &json).map_err(|e| format!("write {path}: {e}"))?;
        eprintln!("[bench] wrote {path}");
    } else {
        println!("{json}");
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The chain simulation's LPN path end to end on a small weight: jobs are posted into `chain_pool`, mined
    /// through `first_winning_pass` and settled. At the equilibrium target a single pass loses about 60 % of the
    /// time, so some jobs need a second key; every job must still settle with `eta == 0` and the honest key
    /// must never be refused by the primary window.
    #[test]
    fn chain_pool_settles_one_pass_lpn_blocks_from_the_first_winning_key() {
        let (k, n, t_tok) = (256usize, 128usize, 16usize);
        let iw = Arc::new(synthetic_ternary_weight("chain_pool_test", k, n, 10, b"chain-pool-test"));
        let ptq = Ptq1Weight::from_int_weight(&iw.w, k, n).unwrap();
        let wtree = Ptq1WeightTree::commit(&ptq);
        let seeds = SeedSource::FixedForBenchmark(b"chain-pool-test");
        let pubm = LpnPublic::generate(LpnParams { k, n1: 32, t: 24 }, &seeds.draw(b"L"));
        let hint = LpnWeightHint::precompute(&pubm, iw.clone()).unwrap();
        let custs: [LpnCustodian; 3] = std::array::from_fn(|p| LpnCustodian::new(p, &seeds));
        let dims = Dims { m: 16, k, n, r: TILE };
        let target_eq = u64::MAX / (2 * dims.transcript_subtiles() as u64);
        let mut pool = chain_pool(ChainState::new(target_eq, 0, AsertParams::new(200, 1_000, 1, u64::MAX)));
        let client = [0xC0; 32];
        pool.credit(client, 1_000_000);

        let (mut sim_time_ms, mut retried) = (0u64, 0usize);
        for h in 0..8u64 {
            let x = make_activations(t_tok, k, 15, 0x5000 + h);
            let shared = share_input(&x, &seeds);
            let msgs: Vec<_> = (0..3)
                .map(|c| custs[c].offline(&pubm, &hint, t_tok).unwrap().mask(&shared.call, &shared.shares[c]).0)
                .collect();
            let job = LpnJob::commit_from_msgs([&msgs[0], &msgs[1], &msgs[2]], t_tok, &wtree.record).unwrap();
            let kind = BountyKind::LpnM31Ptq1 { weight: wtree.record.clone(), dims, t_tok, dm: DigestMode::TurboShake256 };
            let jid = pool.post_job(client, kind, 500, h + 10, job.a_root()).unwrap();
            let ts = if h == 0 { 0 } else { sim_time_ms + 100 };
            let (passes, win_key, mined) = first_winning_pass(&mut pool, jid, 0xA0, |t| {
                Ok(mine_block_lpn_cpu_one_pass(t, ts, &job, &ptq, &iw.w, &wtree, DigestMode::TurboShake256))
            })
            .unwrap();
            assert_eq!(mined.block.eta, 0);
            let skey = LpnSettleKey::generate(&hint, &seeds);
            let sig = win_key.sign(&lpn_submission(&TEST_CHAIN, jid, &mined.block, &mined.y_denoised)).to_bytes();
            pool.submit_and_settle_lpn(jid, &sig, &mined.block, &skey, [&msgs[0], &msgs[1], &msgs[2]], mined.y_denoised)
                .unwrap_or_else(|e| panic!("h={h} passes={passes}: {e:?}"));
            assert!(pool.conservation_holds());
            retried += usize::from(passes > 1);
            if h > 0 {
                sim_time_ms = ts + (passes - 1) * 100;
            }
        }
        assert_eq!(pool.settled_count, 8);
        assert!(retried > 0, "no job needed a second pass, so the retry path went untested");
    }
}
