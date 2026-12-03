// SPDX-License-Identifier: Apache-2.0 OR MIT
//! CPU against Vulkan compute for the server work of `StreamReinsPIRe-PTQ1`, bit-exact comparison included.
//!
//! Usage: `stream_reinspire_gpu_bench [--profile ev80|std128|both] [--k K] [--cols N] [--rows 1,8] [--reps R]
//! [--hardware LABEL] [--out-dir DIR]`. Writes `stream_reinspire_gpu_<profile>.json` into DIR.

use dark_pouw::stream_reinspire::StreamReinsPireProfile;
use dark_pouw::stream_reinspire_gpu::{bench_profile_json, BenchOpts};
use std::path::PathBuf;

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let get = |flag: &str| args.iter().position(|a| a == flag).and_then(|i| args.get(i + 1)).cloned();
    let profile = get("--profile").unwrap_or_else(|| "both".into());
    let profiles: Vec<(StreamReinsPireProfile, &str)> = match profile.as_str() {
        "ev80" => vec![(StreamReinsPireProfile::Everyday80, "everyday80")],
        "std128" => vec![(StreamReinsPireProfile::Standard128, "standard128")],
        _ => vec![(StreamReinsPireProfile::Everyday80, "everyday80"), (StreamReinsPireProfile::Standard128, "standard128")],
    };
    let dir = PathBuf::from(get("--out-dir").unwrap_or_else(|| "validation/results".into()));
    for (prof, tag) in profiles {
        let n = prof.params().n;
        let opts = BenchOpts {
            k: get("--k").and_then(|v| v.parse().ok()).unwrap_or(5120),
            cols: get("--cols").and_then(|v| v.parse().ok()).unwrap_or(n),
            rows: get("--rows").map(|v| v.split(',').filter_map(|x| x.parse().ok()).collect()).unwrap_or_else(|| vec![1, 8]),
            reps: get("--reps").and_then(|v| v.parse().ok()).unwrap_or(3),
            hardware: get("--hardware").unwrap_or_else(|| "unspecified".into()),
        };
        match bench_profile_json(prof, &opts) {
            Ok(json) => {
                std::fs::create_dir_all(&dir).expect("create output dir");
                let path = dir.join(format!("stream_reinspire_gpu_{tag}.json"));
                std::fs::write(&path, &json).expect("write json");
                println!("{json}");
            }
            Err(e) => {
                eprintln!("SKIP {tag}: {e}");
                std::process::exit(2);
            }
        }
    }
}
