//! Wall-clock timings of the `DRGBRTH1` hot paths at a Bonsai projection shape (`K = 5120`,
//! `N = 17408`, `16` strips): strip coding, the worker matmul, the post-commit verify-and-decode,
//! the `M31` sampler, dot products, wire framing, and a row-batch spray/ignite round.
//!
//! `cargo run --release -p dragons-breath-core --example hot_paths [rows...]`
//!
//! The last line is a BLAKE3 digest of every output, so two builds can be checked bit-for-bit.

use dragons_breath_core::column_fountain::{query_context, strip_digest, ColumnFountain, SignedResponse};
use dragons_breath_core::field::{dot, matmul, Mat, Xof};
use dragons_breath_core::raa::WeightHint;
use dragons_breath_core::security::{Params, SecurityTier};
use dragons_breath_core::spray::{catalyze, Droplet, Sprayer};
use dregg_id::ed448::{Ed448SigningKey, SECRET_KEY_LEN};
use std::hint::black_box;
use std::time::Instant;

const K: usize = 5120;
const N: usize = 17408;
const STRIPS: usize = 16;

fn time<T>(label: &str, bytes: usize, reps: usize, mut f: impl FnMut() -> T) -> T {
    let mut out = f();
    let t0 = Instant::now();
    for _ in 0..reps {
        out = black_box(f());
    }
    let ms = t0.elapsed().as_secs_f64() * 1e3 / reps as f64;
    if bytes > 0 {
        println!("{label:<48} {ms:>10.3} ms  {:>9.1} MB/s", bytes as f64 / ms / 1e3);
    } else {
        println!("{label:<48} {ms:>10.3} ms");
    }
    out
}

fn absorb(h: &mut blake3::Hasher, m: &Mat) {
    h.update(&(m.r as u64).to_le_bytes());
    h.update(&(m.c as u64).to_le_bytes());
    for v in &m.d {
        h.update(&v.to_le_bytes());
    }
}

fn main() {
    let mut digest = blake3::Hasher::new();
    let rows: Vec<usize> = {
        let a: Vec<usize> = std::env::args().skip(1).filter_map(|s| s.parse().ok()).collect();
        if a.is_empty() { vec![64, 256] } else { a }
    };
    let fountain = ColumnFountain::new(K, N, STRIPS).unwrap();
    let width = fountain.width();
    let mut x = Xof::new(&[b"hot-paths/w"]);
    let w = time("Mat::rand 5120x17408 (Xof::m31)", 4 * K * N, 1, || Mat::rand(K, N, &mut x));
    absorb(&mut digest, &w);
    let strip = time("strip_for 5120x17408 -> 5120x1088", 4 * K * N, 3, || fountain.strip_for(&w, 3));
    absorb(&mut digest, &strip);
    let at = time("strip_at_point 5120x17408", 4 * K * N, 3, || fountain.strip_at_point(&w, 123_456_789));
    absorb(&mut digest, &at);

    let mut xd = Xof::new(&[b"hot-paths/dot"]);
    let a = Mat::rand(1, K, &mut xd);
    let b = Mat::rand(1, K, &mut xd);
    let d = time("field::dot 5120 x 1000", 4 * K * 1000, 3, || {
        let mut s = 0u32;
        for _ in 0..1000 {
            s ^= dot(black_box(&a.d), black_box(&b.d));
        }
        s
    });
    digest.update(&d.to_le_bytes());

    for &r in &rows {
        let q = Mat::rand(r, K, &mut Xof::new(&[b"hot-paths/q", &(r as u64).to_le_bytes()]));
        let y = time(&format!("respond (matmul) {r}x5120 * 5120x{width}"), 4 * K * width, 3, || {
            ColumnFountain::respond(&strip, &q)
        });
        absorb(&mut digest, &y);
        // Worker answers are linear in `q W`, so all of them come from one full product.
        let full = matmul(&q, &w);
        let ctx = query_context(1, &q);
        let rf = ColumnFountain::new(r, N, STRIPS).unwrap();
        let resps: Vec<SignedResponse> = (0..STRIPS as u32 + 2)
            .map(|t| {
                let key = Ed448SigningKey::from_seed([t as u8 + 1; SECRET_KEY_LEN]);
                let ans = rf.strip_for(&full, t);
                SignedResponse::sign(t, ctx, strip_digest(&ans), &ans, &key)
            })
            .collect();
        let pce = [0xA5u8; 32];
        let dec = time(&format!("fullwidth_freivalds B={r}, {STRIPS} answers"), 4 * r * N, 1, || {
            fountain.decode_postcommit_fullwidth_freivalds(&q, &w, &ctx, &pce, &resps[..STRIPS]).unwrap()
        });
        assert_eq!(dec.product, full);
        let dec = time(&format!("fullwidth_freivalds B={r}, {} answers", STRIPS + 2), 4 * r * N, 1, || {
            fountain.decode_postcommit_fullwidth_freivalds(&q, &w, &ctx, &pce, &resps).unwrap()
        });
        assert_eq!(dec.product, full);

        let d = Droplet { id: 9, query: q.clone() };
        let enc = time(&format!("Droplet::encode {r}x5120"), 4 * r * K, 20, || d.encode());
        let back = time(&format!("Droplet::decode {r}x5120"), 4 * r * K, 20, || Droplet::decode(&enc).unwrap());
        assert_eq!(back, d);
        digest.update(&enc);
    }

    // Row-batch spray/ignite: a 1536 x 2048 weight, 64-row input, k = 8 blocks, T = 2 masks.
    let mut p = Params::new(SecurityTier::Everyday80, 1536, 8, 2).unwrap();
    p.noise_weight = p.noise_weight.min(16);
    let ws = Mat::rand(1536, 2048, &mut Xof::new(&[b"hot-paths/ws"]));
    let hint = time("WeightHint::new 1536x2048", 4 * 1536 * 2048, 1, || WeightHint::new(ws.clone(), &p, &[1u8; 32]));
    let xs = Mat::rand(64, 1536, &mut Xof::new(&[b"hot-paths/xs"]));
    let ids: Vec<u64> = (0..14).collect();
    let mut sp = Sprayer::new(&p, &hint, &[2u8; 32], &xs, b"bench");
    let ds: Vec<Droplet> = time("spray 14 droplets (rb=8)", 0, 3, || ids.iter().map(|&i| sp.droplet(i)).collect());
    for d in &ds {
        digest.update(&d.encode());
    }
    let resp: Vec<(u64, Mat)> = ds.iter().map(|d| (d.id, catalyze(&ws, d))).collect();
    let y = time("ignite 13 of 14 droplets", 0, 3, || sp.ignite(&resp[1..]).unwrap());
    assert_eq!(y, matmul(&xs, &ws));
    absorb(&mut digest, &y);
    println!("output digest {}", digest.finalize().to_hex());
}
