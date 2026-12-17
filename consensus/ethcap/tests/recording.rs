//! The committed recordings verify offline: header chain and hashes, body roots, the blob fee
//! schedule of the recorded fork, every touched account and slot resolved from the recorded
//! nodes at N-1 and at N, every node reachable, every code present and hashed.

use std::path::PathBuf;

#[test]
fn committed_recordings_verify_offline() {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("mainnet");
    let mut blocks = 0;
    for e in std::fs::read_dir(&root).unwrap() {
        let p = e.unwrap().path();
        if p.file_name().unwrap().to_str().unwrap().bytes().all(|b| b.is_ascii_digit()) {
            let s = ethcap::recording::verify(&p).unwrap_or_else(|e| panic!("{}: {e}", p.display()));
            assert!(s.lines.len() >= 5);
            blocks += 1;
        }
    }
    assert!(blocks >= 1, "no recorded block under {}", root.display());
    assert_eq!(ethcap::capture::verify_contracts(&root.join("contracts")).unwrap(), 6);
}
