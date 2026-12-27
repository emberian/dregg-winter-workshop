// SPDX-License-Identifier: AGPL-3.0-or-later
/// What is copied to a machine that has no checkout ([`fold::files`]) is all that folds need, and a node that has not all of it is told so before a batch waits.
#[test]
fn a_machine_has_what_folds_need_or_is_told() {
    let rooms = super::super::rooms_dir();
    let (from, there) = (rooms.parent().unwrap(), tempfile::tempdir().unwrap());
    let files = panzk_zkvm::solana_squared::step::fold::files();
    for f in &files {
        std::fs::create_dir_all(there.path().join(f).parent().unwrap()).unwrap();
        std::fs::copy(from.join(f), there.path().join(f)).unwrap();
    }
    super::super::folding_in(there.path()).unwrap();
    for f in &files {
        let (is, was) = (there.path().join(f), there.path().join("away"));
        std::fs::rename(&is, &was).unwrap();
        let why = super::super::folding_in(there.path()).err().unwrap_or_else(|| panic!("nobody missed {}", f.display()));
        assert!(why.contains(&is.display().to_string()), "{why}");
        std::fs::rename(&was, &is).unwrap();
    }
}
