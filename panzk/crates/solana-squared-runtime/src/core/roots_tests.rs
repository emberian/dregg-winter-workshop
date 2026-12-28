// SPDX-License-Identifier: AGPL-3.0-or-later
/// What is copied to a machine that has no checkout ([`fold::files`]) is all that folds need, and a node that has not all of it is told so before a batch waits.
#[test]
fn a_machine_has_what_folds_need_or_is_told() {
    let rooms = super::super::rooms_dir();
    let (from, there) = (rooms.parent().unwrap(), tempfile::tempdir().unwrap());
    use panzk_zkvm::solana_squared::{step::fold, venue_circuit::general::margin_plan};
    let files = fold::files();
    let path = std::path::Path::new("verifier").join(margin_plan::STRIDED_SHAPE).join("verifier.desc");
    assert!(!files.contains(&path));
    assert_eq!(fold::beside(from).iter().filter(|p| **p == path).count(), 1);
    assert_ne!(super::super::installed(margin_plan::STRIDED_SHAPE).unwrap().digest(),
        super::super::installed(margin_plan::SHAPE).unwrap().digest());
    let expected = ["lob-personal", "general_dealer", "general_autopoietic", "general_partition",
        "general_partition_hall", "general_partition_feed"];
    for name in expected {
        let path = std::path::Path::new("verifier").join(name).join("verifier.desc");
        assert_eq!(files.iter().filter(|f| **f == path).count(), 1, "register {name} exactly once");
        super::super::installed(name).unwrap();
    }
    for f in &files {
        std::fs::create_dir_all(there.path().join(f).parent().unwrap()).unwrap();
        std::fs::copy(from.join(f), there.path().join(f)).unwrap();
    }
    assert!(!fold::beside(there.path()).contains(&path));
    super::super::folding_in(there.path()).unwrap();
    use panzk_zkvm::solana_squared::{fission_lob::{personal, shared}, step::closing};
    assert!(super::super::installed("unlisted-order-book").is_err_and(|e| e.contains("step::fold::files")));
    for name in [personal::NAME, shared::NAME] {
        let installed = super::super::installed(name).unwrap();
        assert_eq!(closing::descriptor(&there.path().join("verifier"), name).unwrap().digest(), installed.digest());
    }
    for f in &files {
        let (is, was) = (there.path().join(f), there.path().join("away"));
        std::fs::rename(&is, &was).unwrap();
        let why = super::super::folding_in(there.path()).err().unwrap_or_else(|| panic!("nobody missed {}", f.display()));
        assert!(why.contains(&is.display().to_string()), "{why}");
        std::fs::rename(&was, &is).unwrap();
    }
}
