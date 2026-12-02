//! Hiding-mode prove, verify and proof bytes of the passkey's MAC link (`p256_link_r1`,
//! `p256_link_r3`) on the RFC 6979 A.2.5 key and digest, with its committed and second-phase
//! cells. One line per run and repetition count. The WHIR bytes are the batch opening, the psi
//! opening and the second-phase opening.
//!
//! Build with `RUSTFLAGS="-C target-cpu=native"`; time on a quiet box.
//!
//! `cargo run --release -p dsig-realcrypto --example p256_link_bench -- [runs]`

use std::time::Instant;

use dsig_field::rng::XofRng;
use dsig_realcrypto::p256_link::{LinkCircuit, LinkSecret, Reveal};
use dsig_realcrypto::sha256::sha256;

fn be(h: &str) -> [u8; 32] {
    dsig_realcrypto::hex(h).try_into().expect("32 bytes")
}

fn main() {
    let runs: usize = std::env::args().nth(1).and_then(|r| r.parse().ok()).unwrap_or(3);
    let qx = be("60fed4ba255a9d31c961eb74c6356d68c049b8923b61fa6ce669622e60f29fb6");
    let qy = be("7903fe1008b8bc99a41ae9e95628bc64f2f1b20c2d7e9f5177a3c294d4462299");
    let e = sha256(b"sample");
    let masks = [0x0123_4567_89ab_cdef_0011_2233_4455_6677u128, 0xfedc_ba98_7654_3210_0f1e_2d3c_4b5a_6978, 0x5555_aaaa_3333_cccc_0f0f_0f0f_f0f0_f0f0];
    let external: &[u8] = b"binary-half commitment";
    for reps in [1, 3] {
        let c = LinkCircuit::get(reps);
        let s = LinkSecret::new(&qx, &qy, &e, &masks[..reps]);
        for run in 0..runs {
            let mut rng = XofRng::from_seed([run as u8; 32]);
            let t0 = Instant::now();
            let (proof, macs, _) = c.prove(&s, external, Reveal::HONEST, &mut rng);
            let t_prove = t0.elapsed();
            let t0 = Instant::now();
            c.verify(external, &macs, &proof).expect("the honest link verifies");
            let t_verify = t0.elapsed();
            let (wb, wp) = proof.whir_bytes();
            let w2 = proof.phase2.as_ref().and_then(|p| p.proof.as_ref()).map_or(0, |w| w.to_bytes().len());
            let total = proof.to_bytes().len();
            println!(
                "p256_link reps {reps} run {run}: committed cells {} (second phase {}), second-phase public cells {}, prove {:.4} s verify {:.4} s proof {total} B (whir batch {wb} B, psi {wp} B, phase2 {w2} B)",
                c.committed_cells(),
                c.second_phase_committed_cells(),
                c.second_phase_public_cells(),
                t_prove.as_secs_f64(),
                t_verify.as_secs_f64(),
            );
        }
    }
}
