//! Default inverse group sizes of the pinned descriptors' single-tree opening schedule.

use dsig_piop::zk::psi_group_size;
use dsig_realcrypto::pinned::Pinned;

#[test]
fn pinned_descriptors_use_their_opening_schedule_group_sizes() {
    for (pinned, k) in [
        (Pinned::P256EcdsaA, 4),
        (Pinned::P256Ecdsa, 4),
        (Pinned::MlDsa65Residue, 4),
        (Pinned::MlDsa65Verify, 4),
    ] {
        assert_eq!(psi_group_size(&pinned.load()), k, "{}", pinned.name());
    }
}
