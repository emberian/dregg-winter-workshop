//! Measure native `Circle-P256` standalone and passkey-linked ECDSA proof sizes and latencies
//! across both `Everyday80` (default) and `Standard128` (`QROM-128`).
//!
//! Every iteration re-seeds the prover RNG, so the printed proof digest is a byte-exact
//! reproducibility check across runs, thread counts, and builds. `BENCH_ITERS` (default 9)
//! sets the iteration count; the reported latencies are medians.

use std::time::Instant;

use dsig_circle_p256::{
    CircleEcdsaLinked, CircleP256Profile, prove_ecdsa_with_profile, verify_ecdsa_with_profile,
};
use dsig_field::keccak::keccak256;
use dsig_field::rng::XofRng;

fn hex32(h: &str) -> [u8; 32] {
    let mut out = [0u8; 32];
    for i in 0..32 {
        out[i] = u8::from_str_radix(&h[2 * i..2 * i + 2], 16).unwrap();
    }
    out
}

fn median(mut v: Vec<f64>) -> f64 {
    v.sort_by(f64::total_cmp);
    v[v.len() / 2]
}

fn short_digest(bytes: &[u8]) -> String {
    keccak256(bytes)[..8].iter().map(|b| format!("{b:02x}")).collect()
}

fn main() {
    let qx = hex32("60fed4ba255a9d31c961eb74c6356d68c049b8923b61fa6ce669622e60f29fb6");
    let qy = hex32("7903fe1008b8bc99a41ae9e95628bc64f2f1b20c2d7e9f5177a3c294d4462299");
    let e = hex32("af2bdbe1aa9b6ec1e2ade1d694f41fc71a831d0268e9891562113d8a62add1bf");
    let r = hex32("efd48b2aacb6a8fd1140dd9cd45e81d69d2c877b56aaf991c34d0ea84eaf3716");
    let s = hex32("f7cb1c942d657c41d436c7a1b6e29f65f3e900dbb9aff4064dc4ab2f843acda8");
    let masks = [0x0123_4567_89ab_cdef_fedc_ba98_7654_3210u128, 0xaaaa_bbbb_cccc_dddd_1111_2222_3333_4444, 0x5555_6666_7777_8888_9999_0000_eeee_ffff];
    let ext = b"panzk-passkey-binary-spine-root-bench";
    let iters: usize = std::env::var("BENCH_ITERS").ok().and_then(|s| s.parse().ok()).unwrap_or(9).max(1);
    let seed = [0x42; 32];

    // Warm up domain caches.
    for profile in [CircleP256Profile::Everyday80, CircleP256Profile::Standard128] {
        let mut rng = XofRng::from_seed(seed);
        let _ = prove_ecdsa_with_profile(&qx, &qy, &e, &r, &s, profile, &mut rng).unwrap();
        let _ = CircleEcdsaLinked::prove_linked(&qx, &qy, &e, &r, &s, &masks, ext, profile, &mut rng).unwrap();
    }

    for profile in [CircleP256Profile::Everyday80, CircleP256Profile::Standard128] {
        let (mut pt, mut vt, mut lpt, mut lvt) = (Vec::new(), Vec::new(), Vec::new(), Vec::new());
        let (mut digest, mut ldigest, mut len, mut llen) = (String::new(), String::new(), 0, 0);
        for it in 0..iters {
            let mut rng = XofRng::from_seed(seed);
            let t0 = Instant::now();
            let proof = prove_ecdsa_with_profile(&qx, &qy, &e, &r, &s, profile, &mut rng).unwrap();
            pt.push(t0.elapsed().as_secs_f64() * 1e3);
            let t1 = Instant::now();
            verify_ecdsa_with_profile(&qx, &qy, &e, profile, &proof).unwrap();
            vt.push(t1.elapsed().as_secs_f64() * 1e3);
            let bytes = proof.to_bytes();
            let d = short_digest(&bytes);
            assert!(it == 0 || d == digest, "standalone proof bytes differ across identically seeded runs");
            (digest, len) = (d, bytes.len());

            let mut rng = XofRng::from_seed(seed);
            let t0 = Instant::now();
            let (lproof, macs, ch) = CircleEcdsaLinked::prove_linked(&qx, &qy, &e, &r, &s, &masks, ext, profile, &mut rng).unwrap();
            lpt.push(t0.elapsed().as_secs_f64() * 1e3);
            let t1 = Instant::now();
            let ch_v = CircleEcdsaLinked::verify_linked(ext, &macs, profile, &lproof).unwrap();
            lvt.push(t1.elapsed().as_secs_f64() * 1e3);
            assert_eq!(ch_v, ch);
            let lbytes = lproof.to_bytes();
            let d = short_digest(&lbytes);
            assert!(it == 0 || d == ldigest, "linked proof bytes differ across identically seeded runs");
            (ldigest, llen) = (d, lbytes.len());
        }
        println!(
            "standalone {:12}: {:7} B ({:5.1} KiB) | prove {:7.2} ms | verify {:6.2} ms | keccak256 {digest}",
            profile.name(),
            len,
            len as f64 / 1024.0,
            median(pt),
            median(vt),
        );
        println!(
            "linked     {:12}: {:7} B ({:5.1} KiB) | prove {:7.2} ms | verify {:6.2} ms | keccak256 {ldigest}",
            profile.name(),
            llen,
            llen as f64 / 1024.0,
            median(lpt),
            median(lvt),
        );
    }
}
