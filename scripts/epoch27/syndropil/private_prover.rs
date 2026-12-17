---
[package]
edition = "2024"
[dependencies]
curve25519-dalek = "=4.1.3"
---
// Synthetic public MSM inputs for timing only. No secret data or proof generation.
use curve25519_dalek::{
    ristretto::RistrettoPoint as R, scalar::Scalar, traits::VartimeMultiscalarMul,
};
use std::time::Instant;
fn main() {
    let n = 537760;
    let mut seed = 12u64;
    let mut block = || {
        let mut out = [0u8; 64];
        for x in out.chunks_mut(8) {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            x.copy_from_slice(&seed.to_le_bytes());
        }
        out
    };
    let p: Vec<_> = (0..n).map(|_| R::from_uniform_bytes(&block())).collect();
    let s: Vec<_> = (0..n)
        .map(|_| Scalar::from_bytes_mod_order_wide(&block()))
        .collect();
    for _ in 0..3 {
        let t = Instant::now();
        let r = R::vartime_multiscalar_mul(&s, &p);
        println!("{:?} {:?}", t.elapsed(), &r.compress().as_bytes()[..4]);
    }
}
