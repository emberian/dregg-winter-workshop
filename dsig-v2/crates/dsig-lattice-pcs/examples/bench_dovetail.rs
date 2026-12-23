// SPDX-License-Identifier: AGPL-3.0-or-later
//! Dovetail binary-to-prime lift + top-weight words on one `OuterLab71` bit column: proof bytes and
//! commit / prove / verify milliseconds at `N = 2^14 … 2^22`.
//!
//! `cargo run --profile measure -p dsig-lattice-pcs --example bench_dovetail [log_n ...]`

use std::time::Instant;

use dsig_field::rng::SplitMix64;
use dsig_field::transcript::Transcript;
use dsig_lattice_pcs::commit::commit_bits_packed;
use dsig_lattice_pcs::dovetail_lift::{
    DovetailLayout, DovetailStatement, Gf128, hash_claim, lift_coeffs, lift_poly, lift_wire_bytes, place_words, prove,
    verify, word_balance,
};
use dsig_lattice_pcs::params::OuterLab71Params;
use dsig_lattice_pcs::ring71::SecurityTier;

fn layout_for(log_n: usize) -> DovetailLayout {
    // Hash region `2^(log_n - 1)`: chunks low to high, the lowest at least one 64-bit word.
    let h = log_n - 1;
    let w3 = 7.min(h - 6);
    let w2 = (h - w3) / 2;
    let w1 = h - w3 - w2;
    // Words: the ML-DSA-44 response range `[0, 2 σ_z]`, `σ_z = 2^17 - 78 - 1`, 32-cell words.
    let word_max = 2 * ((1u64 << 17) - 78 - 1);
    DovetailLayout { chunks: [w1, w2, w3], word_max, num_words: (1usize << h) >> 5 }
}

fn main() {
    let args: Vec<usize> = std::env::args().skip(1).filter_map(|a| a.parse().ok()).collect();
    let scales = if args.is_empty() { vec![14, 16, 18, 20, 22] } else { args };
    println!(
        "{:>6} {:>14} {:>7} {:>9} {:>9} {:>12} {:>10} {:>10} {:>10} {:>10} {:>10}",
        "log N", "chunks", "words", "C' B", "proof B", "7623 floor", "setup ms", "commit ms", "lift ms", "prove ms",
        "verify ms"
    );
    for log_n in scales {
        let layout = layout_for(log_n);
        assert!(layout.is_valid::<Gf128>(), "{layout:?}");
        let t = Instant::now();
        let params = OuterLab71Params::setup_norm1_for_tier(log_n, SecurityTier::Everyday80, [0x44; 32]).unwrap();
        let setup_ms = t.elapsed().as_secs_f64() * 1e3;

        let mut rng = SplitMix64::new(log_n as u64);
        let mut bits = vec![0u64; params.shape.num_rings()];
        for w in bits[..(1usize << layout.hash_vars()) / 64].iter_mut() {
            *w = rng.next_u64();
        }
        let values: Vec<u64> = (0..layout.num_words).map(|_| rng.next_u64() % (layout.word_max + 1)).collect();
        place_words(&layout, &mut bits, &values);
        let r_h: Vec<Gf128> =
            (0..layout.hash_vars()).map(|_| Gf128(((rng.next_u64() as u128) << 64) | rng.next_u64() as u128)).collect();
        let st = DovetailStatement {
            layout,
            v_h: hash_claim(&layout, &r_h, &bits),
            r_h,
            balance: word_balance(&layout, &bits),
        };

        let t = Instant::now();
        let state = commit_bits_packed(&params, &bits, [0x45; 32]);
        let commit_ms = t.elapsed().as_secs_f64() * 1e3;

        let t = Instant::now();
        let c = lift_poly(&layout, &st.r_h, &bits);
        let lift_ms = t.elapsed().as_secs_f64() * 1e3;
        assert_eq!(c.len(), lift_coeffs::<Gf128>());

        let t = Instant::now();
        let proof = prove(&params, &state, &bits, &st, &mut Transcript::new(b"bench-dovetail")).unwrap();
        let prove_ms = t.elapsed().as_secs_f64() * 1e3;

        let t = Instant::now();
        verify(&params, &state.root, &st, &proof, &mut Transcript::new(b"bench-dovetail")).unwrap();
        let verify_ms = t.elapsed().as_secs_f64() * 1e3;

        // EIP-7623 floor of a transaction carrying only these bytes: 21,000 + 10 per token,
        // a zero byte one token and any other byte four.
        let bytes = proof.to_bytes();
        let zeros = bytes.iter().filter(|&&b| b == 0).count();
        let floor = 21_000 + 10 * (zeros + 4 * (bytes.len() - zeros));
        println!(
            "{:>6} {:>14} {:>7} {:>9} {:>9} {:>12} {:>10.1} {:>10.1} {:>10.1} {:>10.1} {:>10.2}",
            log_n,
            format!("{:?}", layout.chunks),
            layout.num_words,
            lift_wire_bytes::<Gf128>(),
            bytes.len(),
            floor,
            setup_ms,
            commit_ms,
            lift_ms,
            prove_ms,
            verify_ms
        );
    }
}
