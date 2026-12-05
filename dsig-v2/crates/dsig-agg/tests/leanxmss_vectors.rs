//! leanXMSS verification against EthLib's vectors (see `vectors/leanxmss/SOURCE.md`): every
//! `verify` case, after checking each file against EthLib's `SHA256SUMS`.

mod common;

use std::path::{Path, PathBuf};

use common::{Value, cases, exact};
use dsig_agg::leanxmss::{self, PUB_KEY_SIZE, PublicKey, Signature, VERIFY_PERMUTATIONS};

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/vectors/leanxmss")
}

#[test]
fn vector_files_match_ethlib_checksums() {
    assert_eq!(common::check_sums(&root()), 40);
}

#[test]
fn verify_matches_ethlib() {
    let (mut accepted, mut rejected) = (0, 0);
    let mut trace = Vec::new();
    for case in cases(&root(), "verify") {
        let out = match (exact::<PUB_KEY_SIZE>(case.bytes("public_key")), exact::<32>(case.bytes("message")), Signature::from_bytes(case.bytes("signature"))) {
            (Some(pk), Some(m), Some(sig)) => {
                assert_eq!(sig.to_bytes(), case.bytes("signature"), "{}", case.name);
                let pk = PublicKey::from_bytes(&pk);
                let ok = leanxmss::verify(&pk, &m, &sig);
                trace.clear();
                assert_eq!(leanxmss::verify_traced(&pk, &m, &sig, &mut trace), ok);
                if ok {
                    assert_eq!(trace.len(), VERIFY_PERMUTATIONS, "{}", case.name);
                    accepted += 1;
                } else {
                    rejected += 1;
                }
                Value::Bool(ok)
            }
            _ => Value::Null,
        };
        assert_eq!(out, case.output, "{}", case.name);
    }
    assert_eq!((accepted, rejected), (4, 32));
}
