// SPDX-License-Identifier: AGPL-3.0-or-later
//! Proves the withdrawal screen's claims for the EVM: one `SolanaKeccakSlab` proof a statement, as the envelope
//! `KeccakSlabVerifier` reads.
//!
//! ```text
//! erc8551_screen <dir> <j106|j128> [tries]
//! ```
//!
//! `<dir>` holds what `evm-erc8551 statement <dir>` writes. `<key>.<name>.in` is a statement of the key `<key>`: the
//! circuit's input words as little-endian `u64`s, one copy after the other for a repeated key. For each key there is
//! `<key>.wprg`, the circuit, and `<key>.pub`, a byte with the `log2` of the number of copies (`0` for a plain key) and
//! then one copy's public words as `u16`s. Written beside them: `<key>.<name>.<tier>.env`, which is
//! `vk length (4 B big-endian) | vk payload | proof`. Proofs of one statement differ in size by the Merkle paths they
//! share; the smallest of `tries` (8) is kept.

use std::path::Path;
use std::time::Instant;

use dsig_solana_wire::pcs::SolanaSecurityTier;
use dsig_solana_wire::prover::{RepeatedKey, encode_vk_payload, os_entropy, prove_solana_slab_with_tier, solve_lean_wprg_trace, verify_solana_slab_host};
use dsig_solana_wire::wprg::WprgView;

fn words(bytes: &[u8]) -> Vec<u64> {
    bytes.chunks_exact(8).map(|c| u64::from_le_bytes(c.try_into().unwrap())).collect()
}

fn prove(dir: &Path, key: &str, input: &Path, tier: SolanaSecurityTier, tier_name: &str, tries: usize) {
    let wprg = std::fs::read(dir.join(format!("{key}.wprg"))).expect("the circuit");
    let public = std::fs::read(dir.join(format!("{key}.pub"))).expect("its public words");
    let log_copies = public[0];
    let public: Vec<u16> = public[1..].chunks_exact(2).map(|c| u16::from_le_bytes([c[0], c[1]])).collect();
    let circuit = WprgView::parse(&wprg).expect("a WPRG circuit");
    let inputs = words(&std::fs::read(input).unwrap());
    assert_eq!(inputs.len(), circuit.input_words << log_copies, "input words");
    let traces: Vec<Vec<u64>> = inputs
        .chunks_exact(circuit.input_words)
        .map(|x| solve_lean_wprg_trace(&circuit, x).expect("every row defines a word"))
        .collect();
    let t = Instant::now();
    let (vk, proved) = if log_copies == 0 {
        let (vk, vk_digest) = encode_vk_payload(&wprg, &[], &[]);
        let publics: Vec<(u16, u64)> = public.iter().map(|&w| (w, traces[0][w as usize])).collect();
        let proved = (0..tries)
            .map(|_| prove_solana_slab_with_tier(&vk, &traces[0], &publics, tier, &os_entropy().expect("entropy")))
            .min_by_key(|p| p.proof_bytes.len())
            .unwrap();
        assert_eq!(proved.vk_digest, vk_digest);
        verify_solana_slab_host(&vk, &proved).expect("the host verifier accepts");
        (vk, proved)
    } else {
        let repeated = RepeatedKey::new(&wprg, log_copies).expect("a circuit to repeat");
        let trace = repeated.join_traces(&traces);
        let publics: Vec<(u16, u64)> = (0..traces.len())
            .flat_map(|c| public.iter().map(move |&w| c * repeated.word_stride + w as usize))
            .map(|w| (w as u16, trace[w]))
            .collect();
        let proved = (0..tries)
            .map(|_| repeated.prove(&trace, &publics, tier, &os_entropy().expect("entropy")))
            .min_by_key(|p| p.proof_bytes.len())
            .unwrap();
        verify_solana_slab_host(&repeated.flat, &proved).expect("the host verifier accepts the flat circuit");
        (repeated.payload, proved)
    };
    let mut env = (vk.len() as u32).to_be_bytes().to_vec();
    env.extend_from_slice(&vk);
    env.extend_from_slice(&proved.proof_bytes);
    std::fs::write(input.with_extension(format!("{tier_name}.env")), &env).unwrap();
    println!(
        "{}: {} x {} words, {} rows, key {} B, proof {} B, {tries} proofs in {:?}",
        input.file_stem().unwrap().to_string_lossy(),
        traces.len(),
        circuit.num_words,
        circuit.num_and_rows,
        vk.len(),
        proved.proof_bytes.len(),
        t.elapsed()
    );
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let (dir, tier_name, tries) = match &args[..] {
        [_, dir, tier] => (Path::new(dir), tier.as_str(), 8),
        [_, dir, tier, tries] => (Path::new(dir), tier.as_str(), tries.parse().expect("a number of tries")),
        _ => panic!("usage: <dir> <j106|j128> [tries]"),
    };
    let tier = match tier_name {
        "j106" => SolanaSecurityTier::EvmJohnson106,
        "j128" => SolanaSecurityTier::EvmJohnson128,
        t => panic!("no tier {t}"),
    };
    let mut inputs: Vec<_> = std::fs::read_dir(dir)
        .expect("the directory")
        .filter_map(|e| Some(e.ok()?.path()))
        .filter(|p| p.extension().is_some_and(|x| x == "in"))
        .collect();
    inputs.sort();
    for input in &inputs {
        let name = input.file_name().unwrap().to_string_lossy().into_owned();
        let (key, _) = name.split_once('.').expect("<key>.<name>.in");
        prove(dir, key, input, tier, tier_name, tries);
    }
}
