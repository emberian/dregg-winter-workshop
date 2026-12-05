//! Prove and verify the embedded slice and print the measurements quoted in
//! `docs/SEMANTIC_ZKVM.md`.
//!
//!     cargo run --release -p panzk-zkvm --example slice [K] [fp|xorand]
//!
//! `K` is the payload in words (4, 8 or 16: 32, 64 or 128 bytes; default 4). The second
//! argument picks the SHA-256 backend (default `fp`).

use std::time::Instant;

use dsig_realcrypto::sha256::sha256;
use panzk_zkvm::{Backend, Message, Statement, System};

fn main() {
    let k: usize = std::env::args().nth(1).map_or(4, |a| a.parse().expect("K is a number"));
    let backend = match std::env::args().nth(2).as_deref() {
        None | Some("fp") => Backend::Fp,
        Some("xorand") => Backend::XorAnd,
        Some(b) => panic!("unknown backend {b}"),
    };
    let system = System::embedded_with(k, backend).expect("artifacts");
    println!("sha256 backend: {backend:?}");
    let payload: Vec<u8> = (0..8 * k).map(|i| (7 * i + 3) as u8).collect();
    let msg = Message::well_formed(&payload);
    println!("payload: {} bytes, {} SHA-256 blocks", payload.len(), system.shape().blocks());
    let stmt = Statement { base: 4096, digest: sha256(&payload) };
    let layout = system.layout();
    println!("table: 2^{} bits ({} bytes committed)", layout.bit_vars(), layout.words() * 8);
    for s in layout.segments() {
        println!("  segment {:<10} 2^{:<2} bits at {}", s.name, s.vars, s.offset);
    }
    println!("program: {} gates", system.gates());
    let checks = system.checks(&stmt);
    println!("wiring: {} copy and {} constant constraints", checks.wiring.equal.len(), checks.wiring.fixed.len());

    let runs = 5;
    let (mut prove, mut verify, mut witness) = (Vec::new(), Vec::new(), Vec::new());
    let mut proof = None;
    let mut phases = panzk_zkvm::Timings::default();
    for i in 0..runs {
        let start = Instant::now();
        let words = system.table(&stmt, &msg).expect("table");
        witness.push(start.elapsed());
        let cts = dsig_realcrypto::sha256::hash_trace(&msg.payload);
        let (p, times) = system.prove_table_timed(&stmt, words, &cts, &checks, [i as u8; 32]).expect("prove");
        prove.push(start.elapsed());
        phases = times;
        let start = Instant::now();
        system.verify(&stmt, &p).expect("verify");
        verify.push(start.elapsed());
        proof = Some(p);
    }
    prove.sort();
    verify.sort();
    witness.sort();
    let proof = proof.unwrap();
    println!("bridges: {} for sha256; the program is checked over GF(2) with none", proof.sha.iter().map(panzk_zkvm::ShaProof::bridges).sum::<usize>());
    let (total, [opening, prog, sha, ram, wiring]) = proof.byte_len();
    println!("threads: {}, clmul: {:?}", dsig_field::par::threads(), dsig_binfield::clmul::backend());
    println!("prove:  median {:?} (min {:?}, max {:?}) over {runs} runs", prove[runs / 2], prove[0], prove[runs - 1]);
    println!("  witness (generated in Rust, included above): median {:?}", witness[runs / 2]);
    println!("  last run: {phases:?}");
    println!("verify: median {:?} (min {:?}, max {:?})", verify[runs / 2], verify[0], verify[runs - 1]);
    println!("proof:  {total} bytes = opening {opening} + prog {prog} + sha {sha} + ram {ram} + wiring {wiring}");
}
