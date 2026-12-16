//! Synthetic host-only bridge probe. Fixed RNG seeds are deliberately NOT wallet entropy.
use p3_binary_field::{Poly64 as K, Poly192 as F};
use p3_binary_pcs::whir::{
    BitCommitment, BooleanWhirDeferredProof, CommitmentParams, WeightedClaim, WeightedOpening,
    preset::keccak64,
};
use p3_commit::Mmcs as _;
use p3_field::PrimeCharacteristicRing;
use p3_keccak::Keccak256Hash;
use p3_matrix::{Matrix, dense::RowMajorMatrix};
use p3_merkle_tree::MerkleTreeHidingMmcs;
use p3_multilinear_util::point::Point;
use p3_whir::QueryOpenings;
use rand::{SeedableRng, rngs::StdRng};
type H = MerkleTreeHidingMmcs<K, u8, keccak64::Hash, keccak64::Compress, StdRng, 2, 32, 4>;
type Pcs = BitCommitment<K, F, H, keccak64::Challenger>;
fn mmcs(seed: u64, cap: usize) -> H {
    H::new(
        keccak64::Hash::new(Keccak256Hash),
        keccak64::Compress::new(Keccak256Hash),
        cap,
        StdRng::seed_from_u64(seed),
    )
}
fn main() {
    let h = mmcs(7, 0);
    let matrix = RowMajorMatrix::new(vec![K::ZERO; 16 * 16], 16);
    let dims = [matrix.dimensions()];
    let (root, data) = h.commit_matrix(matrix.clone());
    let (root2, _) = h.commit_matrix(matrix.clone());
    let (root3, _) = h.clone().commit_matrix(matrix.clone());
    assert_ne!(root, root2);
    assert_ne!(root2, root3);
    let (reused, _) = mmcs(7, 0).commit_matrix(matrix);
    assert_eq!(root, reused, "negative control: reseeding reuses salts");
    let indices = [1, 4, 9, 15];
    let (rows, proof) = h.open_multi_batch(&indices, &data);
    h.verify_multi_batch(&root, &dims, &indices, &rows, &proof)
        .unwrap();
    assert_eq!(proof.0.len(), indices.len());
    assert!(proof.0.iter().all(|q| q.len() == 1 && q[0].len() == 4));
    let mut bad = proof.clone();
    bad.0[0][0][0] += K::ONE;
    assert!(
        h.verify_multi_batch(&root, &dims, &indices, &rows, &bad)
            .is_err()
    );
    let mut bad = proof.clone();
    bad.0[0][0].pop();
    assert!(
        h.verify_multi_batch(&root, &dims, &indices, &rows, &bad)
            .is_err()
    );
    let mut bad_rows = rows.clone();
    bad_rows[0][0][0] += K::ONE;
    assert!(
        h.verify_multi_batch(&root, &dims, &indices, &bad_rows, &proof)
            .is_err()
    );
    println!(
        "salted MMCS: fresh/clone roots, seed-reuse control, pruned opening, salt/value/width tampering passed"
    );
    let params = CommitmentParams {
        security_bits: 104,
        query_grinding: 0,
        log_inv_rate: 5,
        first_folding: 4,
        first_reduction: 2,
        folding: 4,
        commitment_ood: true,
    };
    let pcs = Pcs::new(23, &params, 1, |cap| mmcs(19, cap)).unwrap();
    let mut prover = keccak64::Challenger::from_hasher(Vec::new(), Keccak256Hash);
    let (root, data) = pcs.commit(vec![u64::MAX; 1 << 17], &mut prover).unwrap();
    let claim = WeightedClaim {
        opening: WeightedOpening::at_point(&Point::new(vec![F::from_u64(7); 23]), 6),
        value: F::ONE,
    };
    let proof = pcs
        .open(data, std::slice::from_ref(&claim), &[], &mut prover)
        .unwrap();
    let bytes = postcard::to_allocvec(&proof).unwrap();
    let (proof, rest): (BooleanWhirDeferredProof<K, F, H>, _) =
        postcard::take_from_bytes(&bytes).unwrap();
    assert!(rest.is_empty());
    assert_eq!(postcard::to_allocvec(&proof).unwrap(), bytes);
    let mut verifier = keccak64::Challenger::from_hasher(Vec::new(), Keccak256Hash);
    pcs.observe(&root, &mut verifier);
    pcs.verify(&root, std::slice::from_ref(&claim), &proof, &mut verifier)
        .unwrap();
    let mut bad = proof.clone();
    let QueryOpenings::Extension(batch) = &mut bad.opening.final_openings else {
        panic!("expected extension opening")
    };
    batch.proof.0[0][0][0] += K::ONE;
    let mut verifier = keccak64::Challenger::from_hasher(Vec::new(), Keccak256Hash);
    pcs.observe(&root, &mut verifier);
    assert!(pcs.verify(&root, &[claim], &bad, &mut verifier).is_err());
    println!(
        "salted binary WHIR: 2^23 one bits, non-Boolean point, rate 5 commit/open/verify/codec/tamper passed (synthetic, no privacy theorem)"
    );
}
