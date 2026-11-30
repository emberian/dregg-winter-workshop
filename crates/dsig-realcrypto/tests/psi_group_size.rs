//! The number of bus terms per committed inverse the hiding mode's public entry points use
//! (`dsig_piop::zk::psi_group_size`) on the pinned descriptors whose proof bytes chose the rule
//! (measured with `examples/p256_bench.rs` and `examples/mldsa65_bench.rs`): four where no size
//! keeps the `psi` stack at the batch's variables, the largest size that does otherwise.
//! Loads descriptors only; proves nothing.

use dsig_piop::zk::psi_group_size;
use dsig_realcrypto::pinned::Pinned;

#[test]
fn pinned_descriptors_group_by_the_measured_sizes() {
    for (pinned, k) in [(Pinned::P256EcdsaA, 4), (Pinned::P256Ecdsa, 4), (Pinned::MlDsa65Residue, 2), (Pinned::MlDsa65Verify, 1)] {
        assert_eq!(psi_group_size(&pinned.load()), k, "{}", pinned.name());
    }
}
