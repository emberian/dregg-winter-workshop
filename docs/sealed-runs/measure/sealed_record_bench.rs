//! Measurement for `docs/sealed-runs/DESIGN.md` section 5: what one TLS 1.3
//! `TLS_CHACHA20_POLY1305_SHA256` record costs to decrypt and tag-check in a proof, on the
//! hiding word spine of `panzk-zktls` (`WordAndZkCo` ChaCha20 and Poly1305 reduction, `IntMulZkCo`
//! for the 130-bit products, `WiringZk`). This is the slab's hiding mode with the Lean-emitted
//! gadgets, not a `sem_vm` program.
//!
//! Copy into `panzk/crates/panzk-zktls/examples/` and run
//! `SEALED_SIZES=1024,4096,16384 SEALED_PROFILE=128 SEALED_RUNS=3 cargo run --release -p panzk-zktls --example sealed_record_bench`.
//! One line per (size, run): plaintext bytes, words, AND rows, IntMul130 instances, table bits,
//! prove ms, verify ms, proof bytes.

use std::time::Instant;

use dsig_field::rng::XofRng;
use panzk_zktls::aead::chacha20_poly1305_encrypt;
use panzk_zktls::{BinZkProfile, prove_tls_record_word_spine, tls13_record_aad, verify_tls_record_word_spine, word_chacha_poly_stats};

fn main() {
    let sizes: Vec<usize> = std::env::var("SEALED_SIZES")
        .unwrap_or_else(|_| "1024".into())
        .split(',')
        .map(|s| s.trim().parse().expect("size"))
        .collect();
    let runs: usize = std::env::var("SEALED_RUNS").ok().and_then(|s| s.parse().ok()).unwrap_or(1);
    let (pname, profile) = match std::env::var("SEALED_PROFILE").as_deref() {
        Ok("80") => ("Everyday80", BinZkProfile::Everyday80),
        _ => ("Standard128", BinZkProfile::Standard128),
    };
    let key = [0x44u8; 32];
    let nonce = *b"sealed-run-0";
    for n in sizes {
        // An inner plaintext of `n` bytes: `n - 1` content bytes and the content-type byte.
        let mut pt: Vec<u8> = (0..n - 1).map(|i| (i as u8).wrapping_mul(31).wrapping_add(7)).collect();
        pt.push(0x17);
        // A real record's additional data up to the TLS limit; past it (a synthetic stream of
        // several records' worth under one key, to see how one table grows) five fixed bytes.
        let aad = tls13_record_aad(pt.len()).unwrap_or([0x17, 0x03, 0x03, 0xff, 0xff]);
        let (ct, tag) = chacha20_poly1305_encrypt(&key, &nonce, &aad, &pt);
        let (words, rows, n_poly, bit_vars) = word_chacha_poly_stats(&aad, &ct).expect("stats");
        println!("SHAPE pt={n} words={words} and_rows={rows} intmul130={n_poly} table_bits=2^{bit_vars} profile={pname}");
        for run in 0..runs {
            let mut rng = XofRng::from_seed([0x5E ^ run as u8; 32]);
            let tp = Instant::now();
            let receipt = prove_tls_record_word_spine(&key, &nonce, &aad, &ct, &tag, &pt, profile, &mut rng).expect("prove");
            let prove_ms = tp.elapsed().as_secs_f64() * 1e3;
            let tv = Instant::now();
            verify_tls_record_word_spine(&nonce, &aad, &ct, &tag, pt.len(), profile, &receipt).expect("verify");
            let verify_ms = tv.elapsed().as_secs_f64() * 1e3;
            // A refusal: the same receipt against a ciphertext with one bit flipped must not verify.
            let mut bad = ct.clone();
            bad[n / 2] ^= 1;
            let refused = verify_tls_record_word_spine(&nonce, &aad, &bad, &tag, pt.len(), profile, &receipt).is_err();
            assert!(refused, "a receipt verified against another ciphertext");
            println!(
                "RUN pt={n} run={run} prove_ms={prove_ms:.1} verify_ms={verify_ms:.1} proof_bytes={} refused_flipped_ct={refused}",
                receipt.to_bytes().len()
            );
        }
    }
}
