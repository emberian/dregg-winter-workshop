//! `sha256_circuit`: HVZK proofs of one SHA-256 compression against the Lean-emitted descriptor.

use std::time::Instant;

use dsig_field::Fp;
use dsig_field::rng::{SplitMix64, XofRng};
use dsig_piop::ZkVerifyError;
use dsig_realcrypto::hex;
use dsig_realcrypto::sha256::{CompressionTrace, H0, K, big_sigma0, big_sigma1, ch, compress_trace, maj, pad, small_sigma0, small_sigma1};
use dsig_realcrypto::sha256_circuit::*;

fn abc_block() -> [u8; 64] {
    pad(b"abc")[0]
}

fn words(bytes: &[u8]) -> [u32; 8] {
    core::array::from_fn(|i| u32::from_be_bytes(bytes[4 * i..4 * i + 4].try_into().unwrap()))
}

fn prove_then_verify(c: &Sha256Circuit, tr: &Sha256Trace, rng: &mut XofRng) -> Result<(), ZkVerifyError> {
    c.verify(&tr.h_in, &tr.h_out, &c.prove_trace(tr, rng))
}

#[test]
fn honest_abc_block_proves_fips_digest() {
    let mut rng = XofRng::from_seed([1; 32]);
    let block = abc_block();
    let t0 = Instant::now();
    let proof = prove(&H0, &block, &mut rng);
    let t_prove = t0.elapsed();
    let h_out = words(&hex("ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"));
    let t1 = Instant::now();
    verify(&H0, &h_out, &proof).expect("honest abc proof verifies");
    let t_verify = t1.elapsed();
    println!(
        "sha256_compress: proof {} bytes, prove {:?}, verify {:?}, rows {}",
        proof.to_bytes().len(),
        t_prove,
        t_verify,
        Sha256Circuit::get().rows()
    );
}

#[test]
fn honest_random_block_and_chaining_value_verify() {
    let mut sm = SplitMix64::new(0x5a256);
    let mut rng = XofRng::from_seed([2; 32]);
    let h_in: [u32; 8] = core::array::from_fn(|_| sm.next_u64() as u32);
    let block: [u8; 64] = core::array::from_fn(|_| sm.next_u64() as u8);
    let h_out = compress_trace(&h_in, &block).h_out;
    verify(&h_in, &h_out, &prove(&h_in, &block, &mut rng)).expect("honest random proof verifies");
}

#[test]
fn padding_rows_are_inert() {
    let c = Sha256Circuit::get();
    let mut rng = XofRng::from_seed([3; 32]);
    let mut tr = c.trace(&H0, &abc_block());
    let junk = tr.rows[17];
    for r in FIN_ROW + 1..c.rows() {
        tr.rows[r] = junk;
        tr.rows[r].anew = Fp::new(r as u64);
    }
    prove_then_verify(c, &tr, &mut rng).expect("padding contents are not constrained");
}

#[test]
fn regression_wrong_public_h_out_rejected() {
    let mut rng = XofRng::from_seed([4; 32]);
    let block = abc_block();
    let proof = prove(&H0, &block, &mut rng);
    let mut h_out = compress_trace(&H0, &block).h_out;
    h_out[5] ^= 1 << 9;
    assert_eq!(verify(&H0, &h_out, &proof), Err(ZkVerifyError::Zerocheck { table: TABLE.into() }));
}

#[test]
fn regression_flipped_round_word_bit_rejected() {
    let c = Sha256Circuit::get();
    let mut rng = XofRng::from_seed([5; 32]);
    let mut tr = c.trace(&H0, &abc_block());
    tr.rows[30].e ^= 1 << 13;
    assert_eq!(prove_then_verify(c, &tr, &mut rng), Err(ZkVerifyError::Zerocheck { table: TABLE.into() }));
}

#[test]
fn regression_wrong_carry_rejected() {
    // `ca + 1` with `anew - 2^32` keeps `round_a` satisfied; `anew` then leaves `[0, 2^32)` and is
    // no longer the packed `a` of the next row, which the state bus catches.
    let c = Sha256Circuit::get();
    let mut rng = XofRng::from_seed([6; 32]);
    let mut tr = c.trace(&H0, &abc_block());
    let row = &mut tr.rows[20];
    assert!(row.ca < 7);
    row.ca += 1;
    row.anew -= Fp::new(1 << 32);
    assert_eq!(prove_then_verify(c, &tr, &mut rng), Err(ZkVerifyError::ChannelBalance));

    // An uncompensated carry flip breaks the gate itself.
    let mut tr = c.trace(&H0, &abc_block());
    tr.rows[41].ce ^= 1;
    assert_eq!(prove_then_verify(c, &tr, &mut rng), Err(ZkVerifyError::Zerocheck { table: TABLE.into() }));
}

/// The trace of 64 rounds driven by an arbitrary schedule `w` (honest rounds, any schedule).
fn rounds_with_schedule(h_in: &[u32; 8], w: [u32; 64]) -> CompressionTrace {
    let mut vars = [[0u32; 8]; 65];
    vars[0] = *h_in;
    for t in 0..64 {
        let [a, b, c, d, e, f, g, hh] = vars[t];
        let t1 = hh.wrapping_add(big_sigma1(e)).wrapping_add(ch(e, f, g)).wrapping_add(K[t]).wrapping_add(w[t]);
        let t2 = big_sigma0(a).wrapping_add(maj(a, b, c));
        vars[t + 1] = [t1.wrapping_add(t2), a, b, c, d.wrapping_add(t1), e, f, g];
    }
    let h_out = core::array::from_fn(|i| h_in[i].wrapping_add(vars[64][i]));
    CompressionTrace { h_in: *h_in, w, vars, h_out }
}

#[test]
fn regression_forged_schedule_word_rejected() {
    // W_20 is replaced, every later word follows the schedule recurrence from the forged value,
    // and the rounds are honest for the forged schedule: only the `sched` gate of row 20 fails.
    let c = Sha256Circuit::get();
    let mut rng = XofRng::from_seed([7; 32]);
    let honest = compress_trace(&H0, &abc_block());
    let mut w = honest.w;
    w[20] ^= 0x8000_0001;
    for t in 21..64 {
        w[t] = small_sigma1(w[t - 2]).wrapping_add(w[t - 7]).wrapping_add(small_sigma0(w[t - 15])).wrapping_add(w[t - 16]);
    }
    let forged = rounds_with_schedule(&H0, w);
    assert_eq!(rounds_with_schedule(&H0, honest.w), honest);
    assert_ne!(forged.h_out, honest.h_out);
    let tr = c.trace_of(&forged);
    assert_eq!(prove_then_verify(c, &tr, &mut rng), Err(ZkVerifyError::Zerocheck { table: TABLE.into() }));
}

#[test]
fn regression_padding_row_acting_as_round_rejected() {
    // A forger skips round 63 (zero row) and supplies its honest contents in padding row 100
    // instead. Row kinds are preprocessed, so row 100 neither satisfies round 63 nor feeds the bus.
    let c = Sha256Circuit::get();
    let mut rng = XofRng::from_seed([8; 32]);
    let mut tr = c.trace(&H0, &abc_block());
    tr.rows[100] = tr.rows[63];
    tr.rows[63] = Row::default();
    assert_eq!(prove_then_verify(c, &tr, &mut rng), Err(ZkVerifyError::Zerocheck { table: TABLE.into() }));
}
