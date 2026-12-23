//! Hiding-mode prove, verify and proof bytes of a pinned ML-DSA-65 descriptor on the first KAT
//! signature (`tests/kat/mldsa65.kat.txt`), per group size `k` (bus terms per committed inverse,
//! `dsig_piop::zk::prove_zk_grouped`; default `dsig_piop::zk::psi_group_size`), with the WHIR opening
//! bytes (batch, psi; batch alone when both share one opening) beside the total.
//!
//! Build with `RUSTFLAGS="-C target-cpu=native"`; time on a quiet box.
//!
//! `cargo run --profile measure -p dsig-realcrypto --example mldsa65_bench -- [runs] [verify|residue] [k,k,..]`

use std::time::Instant;

use dsig_field::Transcript;
use dsig_field::rng::XofRng;
use dsig_piop::zk::{prove_zk_grouped, psi_group_size, verify_zk_closed_grouped};
use dsig_realcrypto::hex;
use dsig_realcrypto::mldsa65::{format_message, verify_trace};
use dsig_realcrypto::mldsa65_circuit::{Choices, MlDsaCircuit, Statement};

/// The first KAT line as `(pk, M', sig)`.
fn first_kat() -> (Vec<u8>, Vec<u8>, Vec<u8>) {
    let field = |s: &str| if s == "-" { Vec::new() } else { hex(s) };
    let line = include_str!("../tests/kat/mldsa65.kat.txt")
        .lines()
        .find(|l| !l.starts_with('#') && !l.trim().is_empty())
        .expect("a KAT line");
    let f: Vec<&str> = line.split_whitespace().collect();
    let m_prime = match f[0] {
        "pure" => format_message(&field(f[2]), &field(f[3])).expect("context length"),
        "internal" => field(f[2]),
        m => panic!("unknown mode {m}"),
    };
    (field(f[1]), m_prime, field(f[4]))
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let runs = args.get(1).and_then(|r| r.parse().ok()).unwrap_or(1);
    let c = match args.get(2).map(String::as_str).unwrap_or("residue") {
        "verify" => MlDsaCircuit::get(),
        "residue" => MlDsaCircuit::residue(),
        v => panic!("unknown descriptor {v}"),
    };
    let ks: Vec<usize> = match args.get(3) {
        Some(list) => list.split(',').map(|k| k.parse().expect("a group size")).collect(),
        None => Vec::new(),
    };
    let (pk, m_prime, sig) = first_kat();
    let tr = verify_trace(&pk, &m_prime, &sig).expect("decodes");
    let st = Statement::for_message(&pk, &m_prime).expect("public key");
    let protocol = c.variant().protocol();
    for run in 0..runs {
        let t0 = Instant::now();
        let a = c.assign(&st, &Choices::honest(&tr));
        let t_witness = t0.elapsed();
        let w = c.witness(&a);
        let public = c.public_inputs(&st);
        let auto = psi_group_size(w.descriptor());
        for &k in if ks.is_empty() { core::slice::from_ref(&auto) } else { &ks } {
            let t0 = Instant::now();
            let (proof, keccak) =
                prove_zk_grouped(&w, k, &mut XofRng::from_seed([run as u8; 32]), &mut Transcript::new(protocol)).expect("complete witness");
            let t_prove = t0.elapsed();
            assert!(keccak.is_empty());
            let t0 = Instant::now();
            verify_zk_closed_grouped(&public, &proof, k, &mut Transcript::new(protocol)).expect("honest proof verifies");
            let t_verify = t0.elapsed();
            if k == auto {
                c.verify(&st, &proof).expect("the default group size is the public verifier's");
            }
            let (wb, wp) = proof.whir_bytes();
            let total = proof.to_bytes().len();
            println!(
                "{} run {run} k {k}: cells {} witness {:.3} s prove {:.3} s verify {:.3} s proof {total} B (whir batch {wb} B, psi {wp} B)",
                c.variant().pinned().name(),
                c.committed_cells(),
                t_witness.as_secs_f64(),
                t_prove.as_secs_f64(),
                t_verify.as_secs_f64(),
            );
        }
    }
}
