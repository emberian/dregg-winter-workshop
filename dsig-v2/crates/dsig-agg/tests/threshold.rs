//! Threshold signatures are byte-identical to single-signer signatures and verify.

use dsig_agg::sphincs;
use dsig_agg::threshold::ThresholdSigner;

#[test]
fn threshold_signature_is_byte_identical() {
    let sk: [u8; 32] = core::array::from_fn(|i| (7 * i + 3) as u8);
    let coins: [u8; 160] = core::array::from_fn(|i| (i as u8).wrapping_mul(29).wrapping_add(11));
    let t0 = std::time::Instant::now();
    let signer = ThresholdSigner::deal(&sk, &coins);
    let deal = t0.elapsed();
    assert_eq!(signer.public_key, sphincs::key_gen(&sk));
    let before = signer.batches();
    for m in [[0u8; 32], [0xA5; 32]] {
        let t1 = std::time::Instant::now();
        let sig = signer.sign(&m);
        let took = t1.elapsed();
        assert_eq!(sig.to_bytes(), sphincs::sign(&sk, &m).to_bytes());
        assert!(sphincs::verify(&signer.public_key, &m, &sig));
        eprintln!("threshold deal {deal:?}, sign {took:?}, {} batches of 64", signer.batches() - before);
    }
}

#[test]
fn shares_alone_do_not_sign_for_another_key() {
    // A signer dealt from a different seed with the same coins yields a different key: the
    // shares carry the secret, the coins do not.
    let coins = [9u8; 160];
    let a = ThresholdSigner::deal(&[1u8; 32], &coins);
    let b = ThresholdSigner::deal(&[2u8; 32], &coins);
    assert_ne!(a.public_key, b.public_key);
    let m = [3u8; 32];
    assert!(!sphincs::verify(&b.public_key, &m, &a.sign(&m)));

    // Persistent epoch-floor advancement avoids correlated-stream nonce reuse on restart while
    // keeping signatures byte-identical.
    let next_epoch = a.next_epoch_floor();
    assert!(next_epoch >= 1);
    let restarted = ThresholdSigner::deal_with_epoch(&[1u8; 32], &coins, next_epoch);
    assert!(restarted.batches() > a.batches());
    assert_eq!(restarted.sign(&m).to_bytes(), sphincs::sign(&[1u8; 32], &m).to_bytes());
}
