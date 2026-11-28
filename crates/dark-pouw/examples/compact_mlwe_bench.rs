// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Stage timings for `compact_mlwe` at a Qwen3.5-0.8B `gate` shape (`K = 1024`, `N = 3584`, `T = 40`).
//! `cargo run --release --example compact_mlwe_bench [K N T]`

use dark_pouw::compact_mlwe::{CompactMlweKey, CompactWeightHint, D_LWE};
use dark_pouw::subring_ct_pt::{SubringPt6Ctx, PRIMES6_PT};
use dark_pouw::xof::{SeedSource, Ts};
use std::time::Instant;

fn main() {
    let args: Vec<usize> = std::env::args().skip(1).filter(|a| !a.is_empty()).map(|a| a.parse().unwrap()).collect();
    let (k, n, t_tok) = match args[..] {
        [k, n, t] => (k, n, t),
        _ => (1024, 3584, 40),
    };
    let seeds = SeedSource::FixedForBenchmark(b"compact-mlwe-bench");
    let mut x = 0x9E37_79B9_7F4A_7C15u64;
    let mut next = move || {
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        x
    };
    let w: Vec<i8> = (0..k * n).map(|_| ((next() % 255) as i16 - 127) as i8).collect();
    let m_clear: Vec<i64> = (0..t_tok * k).map(|_| (next() % 255) as i64 - 127).collect();
    let m_sh: Vec<[i64; 3]> = m_clear
        .iter()
        .map(|&v| {
            let (a, b) = ((next() % 4096) as i64 - 2048, (next() % 4096) as i64 - 2048);
            [a, b, v - a - b]
        })
        .collect();

    let t0 = Instant::now();
    let key = CompactMlweKey::keygen_3custodian(k, &seeds);
    let t_keygen = t0.elapsed();
    let t0 = Instant::now();
    let hints = CompactWeightHint::precompute_3custodian(&key, &w, k, n);
    let t_hint = t0.elapsed();
    let t0 = Instant::now();
    let ct = key.encrypt_3custodian_shares(&m_sh, t_tok, &seeds).unwrap();
    let t_enc = t0.elapsed();

    // Honest miner output: the `T` active rows of `B * W` in the 6 residue planes.
    let half = dark_pouw::subring_ct_pt::Q_PT6 / 2;
    let q = dark_pouw::subring_ct_pt::Q_PT6 as i64;
    let bc: Vec<i64> = ct.b_body.iter().map(|&v| if v > half { v as i64 - q } else { v as i64 }).collect();
    let mut y = vec![0i128; t_tok * n];
    for i in 0..t_tok {
        for l in 0..k {
            let b = bc[i * k + l] as i128;
            for (dst, &wv) in y[i * n..(i + 1) * n].iter_mut().zip(&w[l * n..(l + 1) * n]) {
                *dst += b * wv as i128;
            }
        }
    }
    let planes: Vec<Vec<u32>> =
        PRIMES6_PT.iter().map(|&p| y.iter().map(|&v| v.rem_euclid(p as i128) as u32).collect()).collect();
    let ctx = SubringPt6Ctx::new();
    let t0 = Instant::now();
    let dec = ct.distributed_decrypt_active_rows_3pc(&ctx, &hints, &planes, n, &seeds);
    let t_dec = t0.elapsed();

    const P61: u128 = hfhss_benches::P61 as u128;
    let mut bad = 0usize;
    for i in 0..t_tok {
        for j in 0..n {
            let want: i64 = (0..k).map(|l| m_clear[i * k + l] * w[l * n + j] as i64).sum();
            let s = dec[i * n + j].iter().map(|&v| v as u128).sum::<u128>() % P61;
            let got = if s > P61 / 2 { s as i128 - P61 as i128 } else { s as i128 };
            bad += (got != want as i128) as usize;
        }
    }
    let hint_mb = 3.0 * (D_LWE * n * 4) as f64 / 1e6;
    println!(
        "D_LWE={D_LWE} K={k} N={n} T={t_tok}: keygen {:.1} ms, hints {:.1} ms ({hint_mb:.1} MB), encrypt {:.1} ms, decrypt {:.1} ms, mismatches {bad}",
        t_keygen.as_secs_f64() * 1e3,
        t_hint.as_secs_f64() * 1e3,
        t_enc.as_secs_f64() * 1e3,
        t_dec.as_secs_f64() * 1e3
    );
    let mut h = Ts::new(0x55);
    for sh in &key.shares {
        h.absorb(&sh.s_flat.iter().map(|&v| v as u8).collect::<Vec<u8>>());
    }
    for hint in &hints {
        for v in &hint.u_i32 {
            h.absorb(&v.to_le_bytes());
        }
    }
    for v in ct.b_body.iter().chain(dec.iter().flatten()) {
        h.absorb_u64(*v);
    }
    let dg = h.digest();
    println!("output digest {}", dg.iter().map(|b| format!("{b:02x}")).collect::<String>());
    assert_eq!(bad, 0);
}
