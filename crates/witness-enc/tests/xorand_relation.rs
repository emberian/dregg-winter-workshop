//! panzk's XOR-AND SHA-256 compression circuit as a BQS: the statement "some block compresses,
//! from the IV, to this state" holds for the honest block and nothing nearby.
use panzk_xorand::{sha256, sha256_inputs};
use witness_enc::sha256::IV;
use witness_enc::xorand::{build, Statement};

fn compress(block: &[u8; 64]) -> [u32; 8] {
    let mut st = IV;
    sha2::compress256(&mut st, &[*block].map(Into::into));
    st
}

fn statement(target: &[u32; 8]) -> Statement<'static> {
    let c = sha256();
    let mut inputs = vec![None; c.inputs()];
    for (i, word) in IV.iter().enumerate() {
        for j in 0..32 {
            inputs[32 * i + j] = Some((word >> j) & 1 == 1);
        }
    }
    // The circuit's outputs are the compression's eight words, bit j of word i at 32 i + j.
    assert_eq!(c.outputs().len(), 256);
    let outputs = (0..256).map(|k| Some((target[k / 32] >> (k % 32)) & 1 == 1)).collect();
    Statement { circuit: c, inputs, outputs }
}

fn block(seed: u8) -> [u8; 64] {
    std::array::from_fn(|i| (i as u8).wrapping_mul(31).wrapping_add(seed))
}

fn witness(b: &[u8; 64]) -> Vec<bool> {
    sha256_inputs(&IV, b)[256..].to_vec()
}

#[test]
fn honest_block_satisfies_and_agrees_with_sha2() {
    for seed in [0u8, 77, 200] {
        let b = block(seed);
        let target = compress(&b);
        let (s, w) = build(&statement(&target), Some(&witness(&b))).unwrap();
        s.validate().unwrap();
        s.check(&w.unwrap()).unwrap_or_else(|e| panic!("seed {seed}: {e}"));
    }
}

#[test]
fn honest_block_is_refused_under_a_flipped_output_bit() {
    let b = block(3);
    let mut target = compress(&b);
    target[5] ^= 1 << 17;
    let (s, w) = build(&statement(&target), Some(&witness(&b))).unwrap();
    assert!(s.check(&w.unwrap()).is_err());
}

#[test]
fn every_single_unknown_flip_breaks_a_constraint() {
    let b = block(9);
    let (s, w) = build(&statement(&compress(&b)), Some(&witness(&b))).unwrap();
    let mut w = w.unwrap();
    eprintln!("panzk SHA-256 compression as BQS: N = {}, n_c = {}, F_max = {}", s.unknowns, s.constraints.len(), s.fmax());
    for i in 1..=s.unknowns {
        w[i] ^= 1;
        assert!(s.check(&w).is_err(), "flip of unknown {i} undetected");
        w[i] ^= 1;
    }
}
