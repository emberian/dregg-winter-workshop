// SPDX-License-Identifier: AGPL-3.0-or-later
//! Proofs of random `WPRG` circuits for the EVM verifier's constraint contract, whose term loop and shift weights
//! no fixed circuit covers: every shift kind, with amounts below and above what the kind can move.
//!
//! ```text
//! evm_random_circuits <out_dir> <j106|j128> <seed> <count>
//! ```
//!
//! Each circuit defines one word a row from random forms of the earlier words, so any inputs satisfy it. Written:
//! `random<seed>_<i>.<tier>.env`, `vk length (4 B big-endian) | vk payload | proof`.

use dsig_field::rng::XofRng;
use dsig_solana_wire::pcs::SolanaSecurityTier;
use dsig_solana_wire::prover::{LeanWprgBuilder, encode_vk_payload, os_entropy, prove_solana_slab_with_tier, solve_lean_wprg_trace, verify_solana_slab_host};
use dsig_solana_wire::wprg::{LeanShiftOp, WprgView};

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let [_, dir, tier_name, seed, count] = &args[..] else { panic!("usage: <out_dir> <j106|j128> <seed> <count>") };
    let tier = match tier_name.as_str() {
        "j106" => SolanaSecurityTier::EvmJohnson106,
        "j128" => SolanaSecurityTier::EvmJohnson128,
        t => panic!("no tier {t}"),
    };
    let seed: u8 = seed.parse().unwrap();
    std::fs::create_dir_all(dir).unwrap();
    for i in 0..count.parse::<u8>().unwrap() {
        let mut rng = XofRng::from_seed(std::array::from_fn(|k| if k == 0 { seed } else if k == 1 { i } else { 0 }));
        let mut below = |n: u64| rng.next_u64() % n;
        let (inputs, rows) = (1 + below(12) as usize, 1 + below(40) as usize);
        let mut b = LeanWprgBuilder::new(inputs);
        for row in 0..rows {
            let mut form = |n: u64| -> Vec<(usize, LeanShiftOp)> {
                (0..below(n))
                    .map(|_| {
                        let w = below((inputs + row) as u64) as usize;
                        let wide = below(4) == 0;
                        let s = below(if wide { 256 } else { 64 }) as u8;
                        let op = match below(8) {
                            0 => LeanShiftOp::Id,
                            1 => LeanShiftOp::Sll(s),
                            2 => LeanShiftOp::Srl(s),
                            3 => LeanShiftOp::Sar(s),
                            4 => LeanShiftOp::Rotr32(s),
                            5 => LeanShiftOp::Rotr64(s),
                            6 => LeanShiftOp::Sll32(s),
                            _ => LeanShiftOp::Srl32(s),
                        };
                        (w, op)
                    })
                    .collect()
            };
            let (x, y, mut z) = (form(4), form(4), form(5));
            let target = b.alloc_word();
            z.push((target, LeanShiftOp::Id));
            let c = [below(3), below(3), below(3)].map(|k| [0, u64::MAX, 0x0123_4567_89ab_cdef][k as usize]);
            b.push_row(c[0], x, c[1], y, c[2], z);
        }
        let wprg = b.encode();
        let (vk, _) = encode_vk_payload(&wprg, &[], &[]);
        let circuit = WprgView::parse(&wprg).unwrap();
        let input: Vec<u64> = (0..inputs).map(|_| rng.next_u64()).collect();
        let trace = solve_lean_wprg_trace(&circuit, &input).expect("each row defines its word");
        let publics: Vec<(u16, u64)> = (0..trace.len()).step_by(3).take(20).map(|k| (k as u16, trace[k])).collect();
        let proved = prove_solana_slab_with_tier(&vk, &trace, &publics, tier, &os_entropy().unwrap());
        verify_solana_slab_host(&vk, &proved).expect("the host verifier accepts");
        let mut env = (vk.len() as u32).to_be_bytes().to_vec();
        env.extend_from_slice(&vk);
        env.extend_from_slice(&proved.proof_bytes);
        std::fs::write(format!("{dir}/random{seed}_{i}.{tier_name}.env"), &env).unwrap();
        println!("random{seed}_{i}: {} words, {rows} rows, {} public", trace.len(), publics.len());
    }
}
