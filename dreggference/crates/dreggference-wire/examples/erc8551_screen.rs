// SPDX-License-Identifier: AGPL-3.0-or-later
//! Proves the withdrawal screen's verdicts (`PanZk.Zkvm.WithdrawalScreen.screenCircuit`) for the EVM:
//! one `SolanaKeccakSlab` proof a statement, as the envelope `KeccakSlabVerifier` reads.
//!
//! ```text
//! erc8551_screen <dir> <j106|j128>
//! ```
//!
//! `<dir>` holds what `evm-erc8551 statement <dir>` writes: the circuit `screen.wprg` and, for each
//! statement, `<name>.in` with its ten public input words (the claim's digest, the recipient, amount, balance
//! and flag) as little-endian `u64`s. Written beside them: `<name>.<tier>.env`, which is
//! `vk length (4 B big-endian) | vk payload | proof`. The verdict is the circuit's output, printed here.

use std::time::Instant;

use dsig_solana_wire::pcs::SolanaSecurityTier;
use dsig_solana_wire::prover::{encode_vk_payload, os_entropy, prove_solana_slab_with_tier, solve_lean_wprg_trace, verify_solana_slab_host};
use dsig_solana_wire::wprg::WprgView;

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let [_, dir, tier_name] = &args[..] else { panic!("usage: <dir> <j106|j128>") };
    let tier = match tier_name.as_str() {
        "j106" => SolanaSecurityTier::EvmJohnson106,
        "j128" => SolanaSecurityTier::EvmJohnson128,
        t => panic!("no tier {t}"),
    };
    let dir = std::path::Path::new(dir);
    let wprg = std::fs::read(dir.join("screen.wprg")).expect("the circuit");
    let (vk, vk_digest) = encode_vk_payload(&wprg, &[], &[]);
    let circuit = WprgView::parse(&wprg).expect("a WPRG circuit");
    let mut names: Vec<_> = std::fs::read_dir(dir)
        .expect("the directory")
        .filter_map(|e| Some(e.ok()?.path()))
        .filter(|p| p.extension().is_some_and(|x| x == "in"))
        .collect();
    names.sort();
    for path in names {
        let inputs: Vec<u64> =
            std::fs::read(&path).unwrap().chunks_exact(8).map(|c| u64::from_le_bytes(c.try_into().unwrap())).collect();
        let trace = solve_lean_wprg_trace(&circuit, &inputs).expect("every row defines a word");
        // The verdict is the last word.
        let publics: Vec<(u16, u64)> = (0..inputs.len()).chain([trace.len() - 1]).map(|i| (i as u16, trace[i])).collect();
        let t = Instant::now();
        let proved = prove_solana_slab_with_tier(&vk, &trace, &publics, tier, &os_entropy().expect("entropy"));
        let took = t.elapsed();
        assert_eq!(proved.vk_digest, vk_digest);
        verify_solana_slab_host(&vk, &proved).expect("the host verifier accepts");
        let mut env = (vk.len() as u32).to_be_bytes().to_vec();
        env.extend_from_slice(&vk);
        env.extend_from_slice(&proved.proof_bytes);
        std::fs::write(path.with_extension(format!("{tier_name}.env")), &env).unwrap();
        println!(
            "{}: verdict {}, {} words, {} rows, key {} B, proof {} B in {took:?}",
            path.file_stem().unwrap().to_string_lossy(),
            trace[trace.len() - 1],
            circuit.num_words,
            circuit.num_and_rows,
            vk.len(),
            proved.proof_bytes.len()
        );
    }
}
