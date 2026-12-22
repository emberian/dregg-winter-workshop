// SPDX-License-Identifier: AGPL-3.0-or-later
//! turn <bundle> <public bundle> <pins: weight root || binding>

use dreggference_qwen_verify::vagent::*;
use std::{env, fs, time::Instant};

fn main() {
    let a: Vec<Vec<u8>> = env::args().skip(1).map(|p| fs::read(p).unwrap()).collect();
    let (root, binding) = a[2].split_at(32);
    let (root, binding): ([u8; 32], [u8; 32]) =
        (root.try_into().unwrap(), binding.try_into().unwrap());
    let t = Instant::now();
    let (_, receipt) = verify_vagent01_bytes_pinned(&a[0], &root, &binding).unwrap();
    println!(
        "bundle: {} B, {:.1} ms",
        a[0].len(),
        t.elapsed().as_secs_f64() * 1e3
    );
    println!(
        "layer {} of 24 audited; {}",
        receipt.audited_layer,
        String::from_utf8_lossy(&receipt.w_clean)
    );
    let t = Instant::now();
    verify_public_redacted_vagent01_bytes(&a[1], Some(&root), Some(&binding)).unwrap();
    println!(
        "public: {} B, {:.1} ms",
        a[1].len(),
        t.elapsed().as_secs_f64() * 1e3
    );
    // One flipped bit in every 1/64th of the public bundle.
    let accepted = (0..64)
        .filter(|i| {
            let mut b = a[1].clone();
            let at = b.len() / 64 * i + 9;
            b[at] ^= 1;
            verify_public_redacted_vagent01_bytes(&b, Some(&root), Some(&binding)).is_ok()
        })
        .count();
    println!("altered bundles accepted: {accepted} of 64");
}
