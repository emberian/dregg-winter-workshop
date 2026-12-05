//! The SHA-256 statement accepts the honest witness and nothing nearby, checked against `sha2`.
use sha2::{Digest, Sha256};
use witness_enc::sha256::preimage;

fn msg(len: usize, seed: u8) -> Vec<u8> {
    (0..len).map(|i| (i as u8).wrapping_mul(97).wrapping_add(seed)).collect()
}

#[test]
fn honest_witness_satisfies_at_several_lengths() {
    for len in [0usize, 1, 31, 55, 56, 64, 100] {
        let m = msg(len, 3);
        let d: [u8; 32] = Sha256::digest(&m).into();
        let (s, w) = preimage(&d, len, Some(&m));
        s.validate().unwrap();
        s.check(&w.unwrap()).unwrap_or_else(|e| panic!("len {len}: {e}"));
    }
}

#[test]
fn shape_does_not_depend_on_message_or_digest() {
    let m = msg(55, 9);
    let (a, _) = preimage(&Sha256::digest(&m).into(), 55, Some(&m));
    let (b, _) = preimage(&Sha256::digest(b"other").into(), 55, None);
    assert_eq!(a.shape(), b.shape());
    assert_eq!(a.nonzeros(), b.nonzeros());
}

#[test]
fn honest_witness_is_refused_under_a_flipped_digest_bit() {
    let m = msg(55, 1);
    let d: [u8; 32] = Sha256::digest(&m).into();
    for byte in [0usize, 13, 31] {
        let mut dd = d;
        dd[byte] ^= 0x10;
        let (s, w) = preimage(&dd, 55, Some(&m));
        assert!(s.check(&w.unwrap()).is_err(), "byte {byte}");
    }
}

/// No unknown is free: flipping any single bit of the honest witness breaks a constraint.
#[test]
fn every_single_unknown_flip_breaks_a_constraint() {
    let m = msg(55, 5);
    let (s, w) = preimage(&Sha256::digest(&m).into(), 55, Some(&m));
    assert_eq!(s.free_single_flips(&w.unwrap()).unwrap(), Vec::<usize>::new());
}

#[test]
fn one_block_statement_matches_the_probe_count() {
    // The Python probe (aikwua probe/we/sha256_bqs.py) measured 26,525 unknowns and 11,160
    // constraints for a 55-byte message; this encoding is the same one.
    let (s, _) = preimage(&[0u8; 32], 55, None);
    assert_eq!((s.unknowns, s.constraints.len(), s.fmax()), (26_525, 11_160, 1));
}
