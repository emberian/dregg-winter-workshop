// SPDX-License-Identifier: AGPL-3.0-or-later
//! `register_time <program.wprg> <inputs>`: how long a receiver takes to register a step program of the EVM's plain transfers.
use dsig_sheetpan::transition::prefix::{Cycle, Ports, Program};
use dsig_slab::word_ops::WordCircuitBundle;
use std::time::Instant;

fn main() {
    let mut args = std::env::args().skip(1).map(|p| std::fs::read(&p).unwrap_or_else(|e| panic!("{p}: {e}")));
    let (wprg, input) = (args.next().expect("a program"), args.next().expect("its inputs"));
    let start: Vec<u64> = input.chunks_exact(8).take(4).map(|c| u64::from_le_bytes(c.try_into().unwrap())).collect();
    let ports = Ports { state_in: (0..4).collect(), state_out: (4..8).collect(), public: (8..48).collect(), fixed: vec![] };
    let program = Program::from_bundle(WordCircuitBundle::from_lean_wprg_bytes(&wprg).unwrap(), ports, &[]).unwrap();
    let t = Instant::now();
    let cycle = Cycle::register(program, start).unwrap();
    println!("registered in {:?}: {:02x?}", t.elapsed(), cycle.key_digests().map(|d| d[..4].to_vec()));
}
