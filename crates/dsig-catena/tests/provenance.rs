//! The vendored catena-models files are the bytes recorded in `PROVENANCE.md`.

use dsig_catena::sources::{CATENA_MODELS_REV, VENDORED};
use sha2::{Digest, Sha256};

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

#[test]
fn vendored_sources_match_recorded_digests() {
    let provenance = include_str!("../fixtures/catena-models/PROVENANCE.md");
    assert!(provenance.contains(CATENA_MODELS_REV));
    for (path, text, digest) in VENDORED {
        assert_eq!(&hex(&Sha256::digest(text.as_bytes())), digest, "{path}");
        let row = provenance
            .lines()
            .find(|l| l.contains(path))
            .unwrap_or_else(|| panic!("{path} missing from PROVENANCE.md"));
        assert!(row.contains(digest), "{path}: PROVENANCE.md digest differs");
    }
}
