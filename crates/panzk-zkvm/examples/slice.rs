//! Prove and verify the embedded slice and print the measurements quoted in
//! `docs/SEMANTIC_ZKVM.md`.
//!
//!     cargo run --release -p panzk-zkvm --example slice

use std::time::Instant;

use dsig_realcrypto::sha256::sha256;
use panzk_zkvm::{Message, Statement, System};

fn main() {
    let system = System::embedded().expect("artifacts");
    let payload: [u8; 32] = core::array::from_fn(|i| (7 * i + 3) as u8);
    let msg = Message::well_formed(payload);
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
        let (p, times) = system.prove_table_timed(&stmt, &msg, words, &checks, [i as u8; 32]).expect("prove");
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
    println!("bridges: {} for sha256; the program is checked over GF(2) with none", proof.sha.groups.len());
    let (total, [opening, prog, sha, ram, wiring]) = proof.byte_len();
    println!("threads: {}, clmul: {:?}", dsig_field::par::threads(), dsig_binfield::clmul::backend());
    println!("prove:  median {:?} (min {:?}, max {:?}) over {runs} runs", prove[runs / 2], prove[0], prove[runs - 1]);
    println!("  witness (generated in Rust, included above): median {:?}", witness[runs / 2]);
    println!("  last run: {phases:?}");
    println!("verify: median {:?} (min {:?}, max {:?})", verify[runs / 2], verify[0], verify[runs - 1]);
    println!("proof:  {total} bytes = opening {opening} + prog {prog} + sha {sha} + ram {ram} + wiring {wiring}");
}
