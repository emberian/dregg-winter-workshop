//! Hiding-mode prove, verify and proof bytes of the pinned P-256 ECDSA descriptors on the RFC
//! 6979 A.2.5 signature: `p256_ecdsa` (13-bit limbs committed as bits) and `p256_ecdsa_a` (byte
//! limbs, range pulls, Solinas fold). One line per run and group size `k` (bus terms per
//! committed inverse, `dsig_piop::zk::prove_zk_grouped`; default `dsig_piop::zk::psi_group_size`) with
//! the WHIR opening bytes (batch, psi; batch alone when both share one opening) beside the total,
//! since the openings are most of a proof.
//!
//! Build with `RUSTFLAGS="-C target-cpu=native"`; time on a quiet box.
//!
//! `cargo run --profile measure -p dsig-realcrypto --example p256_bench -- [runs] [a|shared|bits|both] [k,k,..]`

use std::time::Instant;

use dsig_field::Transcript;
use dsig_field::rng::XofRng;
use dsig_piop::zk::{prove_zk_grouped, psi_group_size, verify_zk_closed_grouped};
use dsig_realcrypto::p256_ecdsa::{PublicKey, U256, verify_prehash};
use dsig_realcrypto::p256_ecdsa_circuit::{Choices, EcdsaCircuit, PROTOCOL, PROTOCOL_A, PROTOCOL_A_SHARED, Pt};
use dsig_realcrypto::sha256::sha256;

fn u(h: &str) -> U256 {
    U256::from_be_hex(h)
}

fn run(name: &str, c: &EcdsaCircuit, protocol: &[u8], runs: usize, ks: &[usize]) {
    let qx = u("60fed4ba255a9d31c961eb74c6356d68c049b8923b61fa6ce669622e60f29fb6");
    let qy = u("7903fe1008b8bc99a41ae9e95628bc64f2f1b20c2d7e9f5177a3c294d4462299");
    let e = U256::from_be_bytes(&sha256(b"sample"));
    let r = u("efd48b2aacb6a8fd1140dd9cd45e81d69d2c877b56aaf991c34d0ea84eaf3716");
    let s = u("f7cb1c942d657c41d436c7a1b6e29f65f3e900dbb9aff4064dc4ab2f843acda8");
    assert!(verify_prehash(&PublicKey::from_affine(qx, qy).expect("key"), &e.to_be_bytes(), &r.to_be_bytes(), &s.to_be_bytes()));
    let q = Pt::affine(qx, qy);
    for run in 0..runs {
        let t0 = Instant::now();
        let a = c.assign(&q, &e, &Choices::honest(&q, &e, &r, &s));
        let t_witness = t0.elapsed();
        assert!(a.closes, "honest assignment closes");
        let w = c.witness(&a);
        let public = c.public_inputs(&qx, &qy, &e);
        let auto = psi_group_size(w.descriptor());
        for &k in if ks.is_empty() { core::slice::from_ref(&auto) } else { ks } {
            let mut rng = XofRng::from_seed([run as u8; 32]);
            let t0 = Instant::now();
            let (proof, keccak) = prove_zk_grouped(&w, k, &mut rng, &mut Transcript::new(protocol)).expect("complete witness");
            let t_prove = t0.elapsed();
            assert!(keccak.is_empty());
            let t0 = Instant::now();
            verify_zk_closed_grouped(&public, &proof, k, &mut Transcript::new(protocol)).expect("honest proof verifies");
            let t_verify = t0.elapsed();
            if k == auto {
                c.verify(&qx, &qy, &e, &proof).expect("the default group size is the public verifier's");
            }
            let (wb, wp) = proof.whir_bytes();
            let total = proof.to_bytes().len();
            println!(
                "{name} run {run} k {k}: cells {} rows {} witness {:.3} s prove {:.3} s verify {:.3} s proof {total} B (whir batch {wb} B, psi {wp} B, {:.1}% of proof)",
                c.committed_cells(),
                a.ec.rows(),
                t_witness.as_secs_f64(),
                t_prove.as_secs_f64(),
                t_verify.as_secs_f64(),
                100.0 * (wb + wp) as f64 / total as f64
            );
        }
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let runs = args.get(1).and_then(|r| r.parse().ok()).unwrap_or(3);
    let which = args.get(2).map(String::as_str).unwrap_or("both");
    let ks: Vec<usize> = match args.get(3) {
        Some(list) => list.split(',').map(|k| k.parse().expect("a group size")).collect(),
        None => Vec::new(),
    };
    if which == "both" || which == "bits" {
        run("p256_ecdsa", EcdsaCircuit::get(), PROTOCOL, runs, &ks);
    }
    if which == "both" || which == "a" {
        run("p256_ecdsa_a", EcdsaCircuit::get_a(), PROTOCOL_A, runs, &ks);
    }
    if which == "both" || which == "shared" {
        run("p256_ecdsa_a_shared", EcdsaCircuit::get_a_shared(), PROTOCOL_A_SHARED, runs, &ks);
    }
}
