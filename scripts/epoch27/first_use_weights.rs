// SPDX-License-Identifier: AGPL-3.0-or-later
//! Benchmark on an already authenticated PTQ1_0 checkpoint and index.
#![allow(dead_code)]
include!("weights.rs");

fn main() {
    let args: Vec<_> = std::env::args().collect();
    let mut f = File::open(&args[1]).unwrap();
    let idx = std::fs::read_to_string(&args[2]).unwrap();
    let mut hash = blake3::Hasher::new();
    let mut count = 0;
    let mut elapsed = 0.;
    for line in idx.lines() {
        let (w, dt) = timed(|| match args[3].as_str() {
            "reference" => weights(&mut f, line),
            "tiled" => tiled(&mut f, line),
            _ => panic!("expected reference|tiled"),
        });
        elapsed += dt;
        count += w.w.len();
        for x in [
            w.k as u64,
            w.n as u64,
            w.col_l1_max,
            w.col_l2sq_max,
            w.wmax as u64,
            w.lq as u64,
        ] {
            hash.update(&x.to_le_bytes());
        }
        for s in &w.col_scale {
            hash.update(&s.to_le_bytes());
        }
        // SAFETY: u8 accepts all bit patterns and has the same layout as i8.
        hash.update(unsafe { std::slice::from_raw_parts(w.w.as_ptr().cast::<u8>(), w.w.len()) });
    }
    assert_eq!(count, 24_326_963_200);
    println!(
        "{} weights={} elapsed_s={elapsed:.6} blake3={}",
        args[3],
        count,
        hash.finalize()
    );
}

include!("tiled.rs");
