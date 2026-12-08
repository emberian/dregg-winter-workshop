// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Vulkan `dpw_mine` on real `Ternary Bonsai 2.5 27B` layer-0 weights, checked against the CPU miner.
//!
//! Per prime plane: header noise and the left operands `A'`, `P` on the host, then one dispatch of the fused
//! K-loop kernel over the whole `M x N` output (PTQ1_0 weight blocks resident on the device), then the canonical
//! CPU miner on the same plane. GPU numbers are reported only for planes whose `C'` and mining statistics (best
//! ticket, its coordinates, winner count, sub-tile count) equal the CPU's; any mismatch exits non-zero.
//!
//! The activation operand `A` is a uniform residue matrix (what the miner sees of a Matrix-LWE ciphertext);
//! the weight is the real projection, factored exactly as `trit * q` with integer group scales.
//!
//! Usage: `vulkan_dark_pouw_bench --spv PATH [--proj gate|up|down|qkv|z|out] [--m 128] [--lq 12] [--planes 5]
//!         [--modes full,nh] [--tm product|runsum] [--reps 3] [--no-check] [--probe-gemm] [--dot4] [--json PATH] [--synthetic K,N]`
//! Model directory: `$BONSAI27B_DIR`, else `$HOME/models/Ternary-Bonsai-2.5-27B`.
//! Compile the shader with `glslangValidator -V --target-env vulkan1.2 dark-pouw/dpw_mine.comp -o dpw_mine.spv`, or the
//! packed int8 dot-product build with `glslangValidator -V --target-env vulkan1.3 -DDPW_DOT4 ... -o dpw_mine_dot4.spv`
//! (pass `--dot4`).

use dark_pouw::bonsai_ternary_pouw::{BonsaiPacked, IntWeight, PRIMES5};
use dark_pouw::field::{Prime, PRIMES9_Q28};
use dark_pouw::pouw::{DigestMode, Dims, Header, Job, TranscriptMode};
use dark_pouw::vulkan_miner::{cpu_reference_plane, prepare_plane, Ptq1Weight, VulkanMiner};
use dark_pouw::xof::{ds, Ts};
use hfhss_benches::qwen35_bridge::SafetensorsShard;
use std::path::PathBuf;
use std::time::Instant;

const LAYER: &str = "language_model.model.layers.0.";

fn arg<'a>(args: &'a [String], key: &str) -> Option<&'a str> {
    args.iter().position(|a| a == key).and_then(|i| args.get(i + 1)).map(|s| s.as_str())
}

fn parse<T: std::str::FromStr>(args: &[String], key: &str, default: T) -> Result<T, String> {
    match arg(args, key) {
        Some(v) => v.parse().map_err(|_| format!("bad value for {key}: {v}")),
        None => Ok(default),
    }
}

fn le_words<T>(raw: &[u8], w: usize, f: impl Fn(&[u8]) -> T) -> Vec<T> {
    raw.chunks_exact(w).map(f).collect()
}

/// `(name, N = rows, K = cols)` of the layer-0 ternary projections.
fn proj_shape(p: &str) -> Result<(&'static str, usize, usize), String> {
    Ok(match p {
        "gate" => ("mlp.gate_proj", 17408, 5120),
        "up" => ("mlp.up_proj", 17408, 5120),
        "down" => ("mlp.down_proj", 5120, 17408),
        "qkv" => ("linear_attn.in_proj_qkv", 10240, 5120),
        "z" => ("linear_attn.in_proj_z", 6144, 5120),
        "out" => ("linear_attn.out_proj", 5120, 6144),
        _ => return Err(format!("unknown projection {p}")),
    })
}

fn load_weight(dir: &PathBuf, proj: &str, lq: u32) -> Result<(String, IntWeight), String> {
    let (name, n, k) = proj_shape(proj)?;
    let sh = SafetensorsShard::open(&dir.join("layer0_real.safetensors"))?;
    let words = le_words(&sh.read_raw(&format!("{LAYER}{name}.weight"))?, 4, |c| u32::from_le_bytes(c.try_into().unwrap()));
    let scales = le_words(&sh.read_raw(&format!("{LAYER}{name}.scales"))?, 2, |c| u16::from_le_bytes(c.try_into().unwrap()));
    let biases = le_words(&sh.read_raw(&format!("{LAYER}{name}.biases"))?, 2, |c| u16::from_le_bytes(c.try_into().unwrap()));
    let (codes, s) = BonsaiPacked { rows: n, cols: k, words: &words, scales: &scales, biases: &biases }.ternary()?;
    Ok((format!("{LAYER}{name}"), IntWeight::from_ternary(proj, &codes, &s, n, k, lq)))
}

fn synthetic_weight(k: usize, n: usize) -> IntWeight {
    let mut h = Ts::new(ds::SEED);
    h.absorb(b"vulkan-bench/synthetic-weight");
    let mut st = h.reader();
    let codes: Vec<i8> = (0..n * k).map(|_| st.next_mod(3) as i8 - 1).collect();
    let scales: Vec<f32> = (0..n * k / 128).map(|_| 0.5 + st.next_byte() as f32 / 255.0).collect();
    IntWeight::from_ternary("synthetic", &codes, &scales, n, k, 12)
}

fn uniform_plane(f: &Prime, len: usize, t: usize) -> Vec<u8> {
    let mut h = Ts::new(ds::SEED);
    h.absorb(b"vulkan-bench/activation-ciphertext-residues").absorb_u32(t as u32);
    let mut st = h.reader();
    (0..len).map(|_| st.next_mod(f.p) as u8).collect()
}

fn median(mut v: Vec<f64>) -> f64 {
    v.sort_by(|a, b| a.partial_cmp(b).unwrap());
    v[v.len() / 2]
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
    let spv_path = arg(&args, "--spv").ok_or("--spv PATH is required (glslangValidator -V --target-env vulkan1.2 dark-pouw/dpw_mine.comp)")?;
    let spv = std::fs::read(spv_path).map_err(|e| format!("{spv_path}: {e}"))?;
    let proj = arg(&args, "--proj").unwrap_or("gate");
    let m: usize = parse(&args, "--m", 128)?;
    let lq: u32 = parse(&args, "--lq", 12)?;
    let n_planes: usize = parse(&args, "--planes", 5)?;
    let reps: usize = parse(&args, "--reps", 3)?;
    let check = !args.iter().any(|a| a == "--no-check");
    let probe_gemm = args.iter().any(|a| a == "--probe-gemm");
    let tm = match arg(&args, "--tm").unwrap_or("product") {
        "product" => TranscriptMode::ProductTile,
        "runsum" => TranscriptMode::RunningSum,
        x => return Err(format!("unknown --tm {x}")),
    };
    let modes: Vec<DigestMode> = arg(&args, "--modes")
        .unwrap_or("full,nh")
        .split(',')
        .map(|s| match s {
            "full" => Ok(DigestMode::TurboShake256),
            "nh" => Ok(DigestMode::NhUniversalTurboShake),
            x => Err(format!("unknown mode {x}")),
        })
        .collect::<Result<_, _>>()?;
    if m % 128 != 0 || n_planes == 0 || reps == 0 {
        return Err("--m must be a multiple of 128; --planes and --reps must be positive".into());
    }

    let t_load = Instant::now();
    let (wname, iw) = if let Some(kn) = arg(&args, "--synthetic") {
        let (k, n) = kn.split_once(',').ok_or("--synthetic K,N")?;
        let (k, n) = (k.parse::<usize>().map_err(|e| e.to_string())?, n.parse::<usize>().map_err(|e| e.to_string())?);
        ("synthetic".to_string(), synthetic_weight(k, n))
    } else {
        let dir = std::env::var_os("BONSAI27B_DIR")
            .map(PathBuf::from)
            .unwrap_or_else(|| PathBuf::from(std::env::var("HOME").unwrap_or_default()).join("models/Ternary-Bonsai-2.5-27B"));
        load_weight(&dir, proj, lq)?
    };
    let (k, n) = (iw.k, iw.n);
    let pw = Ptq1Weight::from_int_weight(&iw.w, k, n)?;
    let load_ms = t_load.elapsed().as_secs_f64() * 1e3;
    let primes: Vec<Prime> = if n_planes <= 5 { PRIMES5[..n_planes].to_vec() } else { PRIMES9_Q28[..n_planes.min(9)].to_vec() }
        .into_iter()
        .map(Prime::new)
        .collect();
    if primes.len() != n_planes {
        return Err(format!("at most 9 planes, asked for {n_planes}"));
    }
    let d = Dims { m, k, n, r: 128 };
    eprintln!("[bench] weight {wname}: K={k} N={n} wmax={} lq={lq}; M={m}; planes={n_planes}; load {load_ms:.0} ms", iw.wmax);

    let t_commit = Instant::now();
    let a_planes: Vec<Vec<u8>> = primes.iter().enumerate().map(|(t, f)| uniform_plane(f, m * k, t)).collect();
    let w_planes: Vec<Vec<u8>> = primes.iter().map(|f| pw.residue_plane(f)).collect();
    let job = Job::commit(d, primes.clone(), a_planes.clone(), w_planes.clone());
    let h = Header { sigma: [0x5au8; 32], eta: 1, root: job.root() };
    let commit_ms = t_commit.elapsed().as_secs_f64() * 1e3;

    let int_dot = args.iter().any(|a| a == "--dot4");
    let mut miner = VulkanMiner::new(&spv, int_dot)?;
    let (va, vb, vc) = miner.api_version();
    eprintln!("[bench] device: {} (Vulkan {va}.{vb}.{vc}); commit {commit_ms:.0} ms", miner.device_name());
    let t_up = Instant::now();
    miner.load_weight(&pw)?;
    let weight_upload_ms = t_up.elapsed().as_secs_f64() * 1e3;

    let subtiles = (m / 16) * (k / 128) * (n / 16);
    let target = u64::MAX / subtiles as u64 * 8; // about 8 winners per plane
    let macs = 2.0 * (m * k * n) as f64; // [A' | P] [W ; F_R]: depth 2r per slab
    let mut rows = Vec::new();
    let mut all_match = true;
    for &dm in &modes {
        for (t, f) in primes.iter().enumerate() {
            let t_prep = Instant::now();
            let ops = prepare_plane(&a_planes[t], &h, t, &d, f);
            let prep_ms = t_prep.elapsed().as_secs_f64() * 1e3;
            let mut times = Vec::with_capacity(reps);
            let mut last = None;
            for _ in 0..reps {
                let g = miner.mine_plane(&ops, &d, tm, dm, target, true, m)?;
                times.push(g.kernel_ms);
                last = Some(g);
            }
            let g = last.unwrap();
            let kernel_ms = median(times.clone());
            // Diagnostic: the same dispatch without tickets (C' only) separates GEMM time from hashing time.
            let gemm_only_ms = if probe_gemm {
                let mut gt = Vec::with_capacity(reps);
                for _ in 0..reps {
                    let gg = miner.mine_plane(&ops, &d, tm, dm, target, false, m)?;
                    if gg.c_prime != g.c_prime {
                        return Err(format!("p={}: C' without hashing differs from C' with hashing", f.p));
                    }
                    gt.push(gg.kernel_ms);
                }
                Some(median(gt))
            } else {
                None
            };
            let (matched, cpu_ms) = if check {
                let (c_ref, st_ref, cpu_ms) = cpu_reference_plane(&ops, &w_planes[t], &h, &d, f, tm, dm, target);
                let c_ok = c_ref.len() == g.c_prime.len() && c_ref.iter().zip(&g.c_prime).all(|(&a, &b)| a == b as u32);
                let st_ok = st_ref == g.stats;
                if !c_ok || !st_ok {
                    let first = c_ref.iter().zip(&g.c_prime).position(|(&a, &b)| a != b as u32);
                    eprintln!("[bench] MISMATCH p={} {dm:?}: C' equal={c_ok} (first diff {first:?}) stats equal={st_ok}\n  gpu {:?}\n  cpu {:?}", f.p, g.stats, st_ref);
                }
                (Some(c_ok && st_ok), Some(cpu_ms))
            } else {
                (None, None)
            };
            all_match &= matched.unwrap_or(true);
            let tmacs = macs / (kernel_ms * 1e-3) / 1e12;
            let mtk = subtiles as f64 / (kernel_ms * 1e-3) / 1e6;
            eprintln!(
                "[bench] {dm:?} p={} kernel {kernel_ms:.2} ms (min {:.2}) = {tmacs:.2} TMAC/s, {mtk:.1} M tickets/s; upload {:.1} ms; gemm-only {}; host prep {prep_ms:.0} ms; cpu {} ; match {}; best {:#018x} at {:?}; winners {}",
                f.p,
                times.iter().cloned().fold(f64::INFINITY, f64::min),
                g.upload_ms,
                gemm_only_ms.map_or("-".to_string(), |x| format!("{x:.2} ms")),
                cpu_ms.map_or("skipped".to_string(), |c| format!("{c:.0} ms ({:.1}x)", c / kernel_ms)),
                matched.map_or("unchecked".to_string(), |b| b.to_string()),
                g.stats.best,
                g.stats.best_at,
                g.stats.winners
            );
            rows.push(format!(
                "{{\"mode\":\"{dm:?}\",\"p\":{},\"kernel_ms_median\":{kernel_ms:.4},\"kernel_ms_all\":{:?},\"tmac_per_s\":{tmacs:.4},\"mtickets_per_s\":{mtk:.3},\"upload_ms\":{:.3},\"host_prep_ms\":{prep_ms:.2},\"gemm_only_ms\":{},\"cpu_mine_ms\":{},\"bit_exact\":{},\"best\":\"{:#018x}\",\"best_at\":[{},{},{},{},{}],\"winners\":{},\"subtiles\":{}}}",
                f.p,
                times,
                g.upload_ms,
                gemm_only_ms.map_or("null".to_string(), |x| format!("{x:.4}")),
                cpu_ms.map_or("null".to_string(), |c| format!("{c:.2}")),
                matched.map_or("null".to_string(), |b| b.to_string()),
                g.stats.best,
                g.stats.best_at.0,
                g.stats.best_at.1,
                g.stats.best_at.2,
                g.stats.best_at.3,
                g.stats.best_at.4,
                g.stats.winners,
                g.stats.subtiles
            ));
        }
    }
    let json = format!(
        "{{\"device\":\"{}\",\"int8_dot\":{int_dot},\"vulkan\":\"{va}.{vb}.{vc}\",\"weight\":\"{wname}\",\"K\":{k},\"N\":{n},\"M\":{m},\"lq\":{lq},\"wmax\":{},\"planes\":{n_planes},\"transcript\":\"{tm:?}\",\"subtiles_per_plane\":{subtiles},\"weight_upload_ms\":{weight_upload_ms:.2},\"commit_ms\":{commit_ms:.1},\"activation\":\"uniform residues\",\"all_bit_exact\":{},\"rows\":[{}]}}",
        miner.device_name(),
        iw.wmax,
        if check { all_match.to_string() } else { "null".to_string() },
        rows.join(",")
    );
    if let Some(path) = arg(&args, "--json") {
        std::fs::write(path, &json).map_err(|e| format!("{path}: {e}"))?;
    }
    println!("{json}");
    if !all_match {
        return Err("GPU transcript differs from the CPU miner".into());
    }
    Ok(())
}
