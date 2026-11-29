//! leanSPHINCS against EthLib's vectors (see `vectors/leansphincs/SOURCE.md`): every case,
//! byte for byte, after checking each file against EthLib's `SHA256SUMS`.

mod common;

use std::path::{Path, PathBuf};

use common::{Value, cases, exact};
use dsig_agg::sphincs::{self, PUB_KEY_SIZE, PublicKey, Signature};

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/vectors/leansphincs")
}

#[test]
fn vector_files_match_ethlib_checksums() {
    let checked = common::check_sums(&root());
    assert!(checked >= 30, "{checked} cases");
}

#[test]
fn key_gen_matches_ethlib() {
    for case in cases(&root(), "key_gen") {
        let out = match exact::<32>(case.bytes("seed")) {
            Some(seed) => Value::Bytes(sphincs::key_gen(&seed).to_bytes().to_vec()),
            None => Value::Null,
        };
        assert_eq!(out, case.output, "{}", case.name);
    }
}

#[test]
fn sign_matches_ethlib() {
    for case in cases(&root(), "sign") {
        let out = match (exact::<32>(case.bytes("seed")), exact::<32>(case.bytes("message"))) {
            (Some(seed), Some(m)) => Value::Bytes(sphincs::sign(&seed, &m).to_bytes()),
            _ => Value::Null,
        };
        assert_eq!(out, case.output, "{}", case.name);
    }
}

#[test]
fn verify_matches_ethlib() {
    let mut trace = Vec::new();
    for case in cases(&root(), "verify") {
        let out = match (exact::<PUB_KEY_SIZE>(case.bytes("public_key")), exact::<32>(case.bytes("message")), Signature::from_bytes(case.bytes("signature"))) {
            (Some(pk), Some(m), Some(sig)) => {
                let pk = PublicKey::from_bytes(&pk);
                let ok = sphincs::verify(&pk, &m, &sig);
                trace.clear();
                assert_eq!(sphincs::verify_traced(&pk, &m, &sig, &mut trace), ok);
                if ok {
                    assert_eq!(trace.len(), sphincs::VERIFY_PERMUTATIONS, "{}", case.name);
                }
                Value::Bool(ok)
            }
            _ => Value::Null,
        };
        assert_eq!(out, case.output, "{}", case.name);
    }
}
