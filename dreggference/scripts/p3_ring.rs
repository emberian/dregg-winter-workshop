//! Call the actual Plonky3 deferred ring switch on one verified fixture.
use p3_binary_field::{Poly64 as K, Poly192 as F};
use p3_binary_pcs::whir::{CommitmentParams, preset::keccak64};
use p3_keccak::Keccak256Hash;
use p3_multilinear_util::point::Point;
use p3_sumcheck::ring_switch::bits::{BitRingSwitch, BitRingSwitchClaims};
use std::path::PathBuf;
fn main() {
    for name in std::env::args().skip(1) {
        let dir = PathBuf::from(name);
        let load = |file: &str| std::fs::read(dir.join(format!("{file}.bin"))).unwrap();
        let field = |x: &[u8]| {
            F::new(std::array::from_fn(|i| {
                K::from_le_bytes(x[8 * i..][..8].try_into().unwrap())
            }))
        };
        let proof: keccak64::OpeningProof = postcard::from_bytes(&load("opening")).unwrap();
        let root: keccak64::Commitment = postcard::from_bytes(&load("root")).unwrap();
        let params = CommitmentParams {
            security_bits: 104,
            query_grinding: 0,
            log_inv_rate: 5,
            first_folding: 4,
            first_reduction: 2,
            folding: 4,
            commitment_ood: true,
        };
        let pcs = keccak64::witness_commitment(23, &params, 1).unwrap();
        let mut challenger = keccak64::Challenger::from_hasher(Vec::new(), Keccak256Hash);
        pcs.observe(&root, &mut challenger);
        let high = Point::new(load("point").chunks_exact(24).map(field).collect());
        let low: Vec<F> = (0..64).map(|i| F::from(K::new(1 << i))).collect();
        let claim = BitRingSwitch::with_low_weights(&high, &low).unwrap();
        let batch = BitRingSwitchClaims::new(vec![claim]).unwrap();
        let close = batch
            .verify_deferred(&proof.reduction, &[field(&load("value"))], &mut challenger)
            .unwrap();
        let draws = load("draws");
        let fold = Point::new(
            (11..15)
                .chain(17..21)
                .chain(23..32)
                .rev()
                .map(|i| field(&draws[i * 24..]))
                .collect(),
        );
        let weight = close.weight_at(&fold).unwrap();
        let bytes: Vec<u8> = [close.claimed_sum(), weight]
            .into_iter()
            .flat_map(|x| {
                x.coefficients()
                    .into_iter()
                    .flat_map(|y| y.to_bits().to_le_bytes())
            })
            .collect();
        std::fs::write(dir.join("ring.bin"), &bytes).unwrap();
        for b in bytes {
            print!("{b:02x}");
        }
        println!();
    }
}
