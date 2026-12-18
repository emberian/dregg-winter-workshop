//! With `dsig-field/memstat`, this isolated test binary also checks the peak
//! heap requested while decoding each header.

use dsig_binfield::wire::COUNT_BYTES;
use dsig_binfield::{BIN_EXT_BYTES, BinPcsProof};

#[test]
fn truncated_opening_counts_are_rejected_before_reservation() {
    for field in 0..3 {
        // Five zero top-level counts (`lane_evals`, `sumcheck`, `fold_terms`, `inner_roots`, `final_coeffs`),
        // then `n_open = 1`, then `field` zero sub-counts, then an oversize sub-count `1 << 20`.
        let mut bytes = vec![0u8; 5 * COUNT_BYTES];
        bytes.extend_from_slice(&1u64.to_le_bytes());
        bytes.resize(bytes.len() + COUNT_BYTES * field, 0);
        bytes.extend_from_slice(&(1u64 << 20).to_le_bytes());
        bytes.resize(1024, 0);
        dsig_field::memstat::phase("before");
        assert!(BinPcsProof::<dsig_binfield::BinExt>::from_bytes(&bytes, dsig_binfield::merkle::DigestWidth::W48).is_none());
        dsig_field::memstat::phase("after");
        if dsig_field::memstat::ENABLED {
            let phases = dsig_field::memstat::take();
            assert!(phases[1].peak - phases[0].live <= bytes.len());
        }
    }
}

#[test]
fn hiding_sumcheck_encoding_is_canonical_and_length_bounded() {
    use dsig_binfield::{BinExt, zk_sumcheck::ZkSumcheckProof};
    let proof = ZkSumcheckProof { mask_sum: BinExt::Y, rounds: vec![vec![BinExt::ONE]], mask_evals: vec![BinExt::Y] };
    let mut bytes = proof.to_bytes();
    assert_eq!(bytes.len(), proof.byte_len());
    assert_eq!(ZkSumcheckProof::from_bytes(&bytes), Some(proof));
    bytes.push(0);
    assert!(ZkSumcheckProof::from_bytes(&bytes).is_none());
    bytes[4 + BIN_EXT_BYTES..12 + BIN_EXT_BYTES].fill(0xff);
    assert!(ZkSumcheckProof::from_bytes(&bytes).is_none());
}
