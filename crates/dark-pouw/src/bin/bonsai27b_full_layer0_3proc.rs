// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Stage-1 scaffold (reference only); replaced by the full 3-process binary.

#[path = "bonsai27b_full_layer0_3proc/model.rs"]
mod model;

use model::*;
use std::path::PathBuf;
use std::time::Instant;

fn main() -> Result<(), String> {
    let dir = std::env::var("BONSAI27B_DIR").map(PathBuf::from).unwrap_or_else(|_| {
        PathBuf::from(std::env::var("HOME").unwrap_or_default()).join("hfhss/models/Ternary-Bonsai-2.5-27B")
    });
    dark_pouw::par::set_num_threads(4);
    let t = Instant::now();
    let m = Layer0::load(&dir)?;
    println!("load {:.0} ms", t.elapsed().as_secs_f64() * 1e3);
    let tok = hfhss_benches::qwen35_bridge::QwenBpeTokenizer::from_file(&dir.join("tokenizer.json"))?;
    let ids = tok.encode_with_specials(&chat_render(None, PROMPT))?;
    println!("tokens {}", ids.len());
    let x = embed_rows(&dir, &ids)?;
    let t = Instant::now();
    let r = reference_forward(&m, &x, ids.len());
    println!("reference {:.0} ms", t.elapsed().as_secs_f64() * 1e3);
    r.print_stats();
    let mut hist = [0usize; 16];
    for c in r.core.chunks_exact(HD) {
        let ms = c.iter().map(|&x| (x as f64).powi(2)).sum::<f64>() / HD as f64;
        let b = ((ms.max(1e-16).log10() + 16.0).floor() as usize).min(15);
        hist[b] += 1;
    }
    println!("core per-head ms log10 histogram (bin i = [1e(i-16), 1e(i-15))): {hist:?}");
    let t0: Vec<f64> = r.core[..VAL_DIM].chunks_exact(HD).map(|c| c.iter().map(|&x| (x as f64).powi(2)).sum::<f64>() / HD as f64).collect();
    println!("token 0 ms min {:.2e} max {:.2e}", t0.iter().cloned().fold(f64::MAX, f64::min), t0.iter().cloned().fold(0.0, f64::max));
    let rest: Vec<f64> = r.core[VAL_DIM..].chunks_exact(HD).map(|c| c.iter().map(|&x| (x as f64).powi(2)).sum::<f64>() / HD as f64).collect();
    println!("tokens 1.. ms min {:.2e}", rest.iter().cloned().fold(f64::MAX, f64::min));
    let qkms: Vec<f64> = r.conv_act.chunks_exact(QKV).flat_map(|row| row[..2 * KEY_DIM].chunks_exact(HD).map(|c| c.iter().map(|&x| (x as f64).powi(2)).sum::<f64>()).collect::<Vec<_>>()).collect();
    println!("q/k pre-norm sumsq min {:.3e} max {:.3e}", qkms.iter().cloned().fold(f64::MAX, f64::min), qkms.iter().cloned().fold(0.0, f64::max));
    let gm: Vec<f64> = (0..ids.len()).map(|t| r.g[t * NV..(t + 1) * NV].iter().map(|&x| x as f64).fold(0.0, f64::min)).collect();
    println!("g per token min: {:?}", gm.iter().map(|x| format!("{x:.2}")).collect::<Vec<_>>());
    Ok(())
}
