//! Default inverse group sizes for the single-tree and joint phase-two opening schedules.

use dsig_piop::zk::psi_group_size;
use dsig_realcrypto::pinned::Pinned;

#[test]
fn pinned_descriptors_use_their_opening_schedule_group_sizes() {
    for (pinned, k) in [
        (Pinned::P256EcdsaA, 4),
        (Pinned::P256Ecdsa, 4),
        (Pinned::MlDsa65Residue, 4),
        (Pinned::MlDsa65Verify, 4),
        (Pinned::P256EcdsaALinked, 13),
    ] {
        assert_eq!(psi_group_size(&pinned.load()), k, "{}", pinned.name());
    }
}
