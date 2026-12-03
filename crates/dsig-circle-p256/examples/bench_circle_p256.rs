//! Measure native `Circle-P256` standalone and passkey-linked ECDSA proof sizes and latencies
//! across both `Everyday80` (default) and `Standard128` (`QROM-128`).

use std::time::Instant;

use dsig_circle_p256::{
    CircleEcdsaLinked, CircleP256Profile, prove_ecdsa_with_profile, verify_ecdsa_with_profile,
};
use dsig_field::rng::XofRng;

fn hex32(h: &str) -> [u8; 32] {
    let mut out = [0u8; 32];
    for i in 0..32 {
        out[i] = u8::from_str_radix(&h[2 * i..2 * i + 2], 16).unwrap();
    }
    out
}

fn main() {
    let qx = hex32("60fed4ba255a9d31c961eb74c6356d68c049b8923b61fa6ce669622e60f29fb6");
    let qy = hex32("7903fe1008b8bc99a41ae9e95628bc64f2f1b20c2d7e9f5177a3c294d4462299");
    let e = hex32("af2bdbe1aa9b6ec1e2ade1d694f41fc71a831d0268e9891562113d8a62add1bf");
    let r = hex32("efd48b2aacb6a8fd1140dd9cd45e81d69d2c877b56aaf991c34d0ea84eaf3716");
    let s = hex32("f7cb1c942d657c41d436c7a1b6e29f65f3e900dbb9aff4064dc4ab2f843acda8");
    let masks = [0x0123_4567_89ab_cdef_fedc_ba98_7654_3210u128, 0xaaaa_bbbb_cccc_dddd_1111_2222_3333_4444, 0x5555_6666_7777_8888_9999_0000_eeee_ffff];
    let ext = b"panzk-passkey-binary-spine-root-bench";

    let mut rng = XofRng::from_seed([0x42; 32]);

    // Warm up domain caches
    let _ = prove_ecdsa_with_profile(&qx, &qy, &e, &r, &s, CircleP256Profile::Everyday80, &mut rng).unwrap();
    let _ = prove_ecdsa_with_profile(&qx, &qy, &e, &r, &s, CircleP256Profile::Standard128, &mut rng).unwrap();
    let _ = CircleEcdsaLinked::prove_linked(&qx, &qy, &e, &r, &s, &masks, ext, CircleP256Profile::Standard128, &mut rng).unwrap();

    for profile in [CircleP256Profile::Everyday80, CircleP256Profile::Standard128] {
        let t0 = Instant::now();
        let proof = prove_ecdsa_with_profile(&qx, &qy, &e, &r, &s, profile, &mut rng).unwrap();
        let prove_ms = t0.elapsed().as_secs_f64() * 1e3;
        let bytes = proof.to_bytes();
        let t1 = Instant::now();
        verify_ecdsa_with_profile(&qx, &qy, &e, profile, &proof).unwrap();
        let verify_ms = t1.elapsed().as_secs_f64() * 1e3;
        println!(
            "standalone {:12}: {:7} B ({:5.1} KiB) | prove {:6.2} ms | verify {:5.2} ms",
            profile.name(),
            bytes.len(),
            bytes.len() as f64 / 1024.0,
            prove_ms,
            verify_ms,
        );

        let t0 = Instant::now();
        let (lproof, macs, ch) = CircleEcdsaLinked::prove_linked(&qx, &qy, &e, &r, &s, &masks, ext, profile, &mut rng).unwrap();
        let lprove_ms = t0.elapsed().as_secs_f64() * 1e3;
        let lbytes = lproof.to_bytes();
        let t1 = Instant::now();
        let ch_v = CircleEcdsaLinked::verify_linked(ext, &macs, profile, &lproof).unwrap();
        let lverify_ms = t1.elapsed().as_secs_f64() * 1e3;
        assert_eq!(ch_v, ch);
        println!(
            "linked     {:12}: {:7} B ({:5.1} KiB) | prove {:6.2} ms | verify {:5.2} ms",
            profile.name(),
            lbytes.len(),
            lbytes.len() as f64 / 1024.0,
            lprove_ms,
            lverify_ms,
        );
    }
}
