//! leanXMSS aggregation over EthLib's valid signatures: the honest proof verifies, and every
//! forgery below is rejected. Where a forgery keeps each committed permutation a valid
//! `Keccak-f` pair, the test also shows the unwired `Keccak-GKR` accepting it: the wiring is what
//! rejects.

mod common;

use std::path::{Path, PathBuf};

use common::{Value, cases, exact};
use dsig_agg::leanxmss::{
    AggregateError, AggregateProof, AggregateStatement, Hint, LAYER_HEIGHT, Message, PublicKey, SIG_SIZE, Signature, VERIFY_PERMUTATIONS, codeword, layer_index,
    layer_root, message_digest, prove_aggregate, prove_aggregate_traced, trace_aggregate, verify, verify_aggregate, verify_aggregate_at,
};
use dsig_binfield::{BinTarget, BinTranscript};
use dsig_field::keccak::{State, hash_leaf};
use dsig_keccak_gkr::{Variant, prove_committed, verify_committed};

type Signer = (PublicKey, Message, Signature);

fn vectors() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/vectors/leanxmss")
}

/// EthLib's `verify` cases whose name contains `part`, with the expected output.
fn ethlib(part: &str) -> Vec<(String, Signer, bool)> {
    cases(&vectors(), "verify")
        .into_iter()
        .filter(|c| c.name.contains(part))
        .filter_map(|c| {
            let pk = PublicKey::from_bytes(&exact::<32>(c.bytes("public_key"))?);
            let m = exact::<32>(c.bytes("message"))?;
            let sig = Signature::from_bytes(c.bytes("signature"))?;
            Some((c.name.clone(), (pk, m, sig), c.output == Value::Bool(true)))
        })
        .collect()
}

fn anchor() -> dsig_field::keccak::Digest {
    hash_leaf(b"leanxmss-aggregate-test")
}

/// Five reference signers with distinct keys (`vectors/leanxmss/SOURCE.md`), as a sorted statement.
fn valid() -> (AggregateStatement, Vec<Signature>) {
    let bytes = std::fs::read(vectors().join("aggregate/signers5.bin")).unwrap();
    let mut signers: Vec<Signer> = bytes
        .chunks_exact(64 + SIG_SIZE)
        .map(|r| (PublicKey::from_bytes(r[..32].try_into().unwrap()), r[32..64].try_into().unwrap(), Signature::from_bytes(&r[64..]).unwrap()))
        .collect();
    assert_eq!(signers.len(), 5);
    signers.sort_unstable_by_key(|(pk, m, _)| (pk.to_bytes(), *m));
    let stmt = AggregateStatement::new(anchor(), signers.iter().map(|(pk, m, _)| (*pk, *m)).collect());
    assert_eq!(stmt.claims.len(), 5);
    (stmt, signers.into_iter().map(|(.., sig)| sig).collect())
}

/// The unwired check: the committed table is `Keccak-f` pairs, nothing more.
fn gkr_alone_accepts(inputs: &[State]) -> bool {
    let (_, proof) = prove_committed(Variant::Keccak24, inputs, BinTarget::Qrom128, dsig_binfield::Destination::Offchain, &mut BinTranscript::new(b"unwired")).unwrap();
    verify_committed(Variant::Keccak24, inputs.len(), &proof.commitment, &proof, &mut BinTranscript::new(b"unwired")).is_ok()
}

fn rejected(stmt: &AggregateStatement, proof: &AggregateProof) -> bool {
    verify_aggregate(stmt, proof).is_err()
}

#[test]
fn honest_aggregate_verifies_and_statement_or_hint_changes_are_rejected() {
    let (stmt, sigs) = valid();
    let proof = prove_aggregate(&stmt, &sigs).unwrap();
    verify_aggregate(&stmt, &proof).unwrap();
    assert_eq!(stmt.padded_permutations(), (5 * VERIFY_PERMUTATIONS).next_power_of_two());
    assert_eq!(proof.bytes().hints, 5 * Hint::BYTES);
    assert_eq!(proof.bytes().total(), proof.batch.to_bytes().len() + proof.wiring.byte_len() + 5 * Hint::BYTES);
    assert_eq!(AggregateProof::from_bytes(&proof.to_bytes()).as_ref(), Some(&proof));
    assert_eq!(AggregateProof::from_bytes(&proof.to_bytes()[1..]), None);

    // The statement: another message, root, public parameter or anchor, a dropped claim, and a
    // claim list that is out of order or names a claim twice.
    let change = |f: &dyn Fn(&mut AggregateStatement)| {
        let mut s = stmt.clone();
        f(&mut s);
        s
    };
    assert!(rejected(&change(&|s| s.claims[1].1[31] ^= 1), &proof));
    assert!(rejected(&change(&|s| s.claims[2].0.merkle_root[0] ^= 1), &proof));
    assert!(rejected(&change(&|s| s.claims[0].0.public_param[15] ^= 0x80), &proof));
    assert!(rejected(&change(&|s| s.anchor[0] ^= 1), &proof));
    assert_eq!(verify_aggregate(&change(&|s| s.claims.truncate(4)), &proof), Err(AggregateError::Hint { entry: 4 }));
    assert_eq!(verify_aggregate(&change(&|s| s.claims.swap(0, 1)), &proof), Err(AggregateError::Unsorted { entry: 1 }));
    assert_eq!(verify_aggregate(&change(&|s| s.claims[3] = s.claims[2]), &proof), Err(AggregateError::Unsorted { entry: 3 }));

    // The hints: two signers' hints exchanged, either layer's index, or either layer's digest
    // replaced by another codeword.
    let hinted = |f: &dyn Fn(&mut Vec<Hint>)| {
        let mut p = proof.clone();
        f(&mut p.hints);
        p
    };
    assert!(rejected(&stmt, &hinted(&|h| h.swap(0, 1))));
    assert!(rejected(&stmt, &hinted(&|h| h[0].leaf_index ^= 1)));
    assert!(rejected(&stmt, &hinted(&|h| h[0].leaf_index ^= 1 << LAYER_HEIGHT)));
    for layer in 0..2 {
        let other = proof.hints[1].digests[layer];
        assert!(codeword(&other).is_some() && other != proof.hints[0].digests[layer]);
        assert!(rejected(&stmt, &hinted(&|h| h[0].digests[layer] = other)));
    }
    // A hinted digest that is not a codeword has no layout at all.
    assert_eq!(verify_aggregate(&stmt, &hinted(&|h| h[2].digests[1][15] |= 0x80)), Err(AggregateError::Hint { entry: 2 }));
}

#[test]
fn regression_a_signature_of_another_message_passes_gkr_alone_and_fails_the_wiring() {
    let (stmt, sigs) = valid();
    let (hints, inputs) = trace_aggregate(&stmt, &sigs).unwrap();
    // The aggregator holds signatures of `stmt`'s messages and claims a message nobody signed.
    let mut forged = stmt.clone();
    forged.claims[4].1[0] ^= 1;
    assert_eq!(prove_aggregate(&forged, &sigs), Err(AggregateError::InvalidSignature { entry: 4 }));
    assert!(gkr_alone_accepts(&inputs));
    let proof = prove_aggregate_traced(&forged, hints.clone(), &inputs, BinTarget::Qrom128).unwrap();
    assert!(rejected(&forged, &proof));
    // The same trace under the true statement is accepted: only the claim changed.
    verify_aggregate(&stmt, &prove_aggregate_traced(&stmt, hints, &inputs, BinTarget::Qrom128).unwrap()).unwrap();
}

#[test]
fn regression_miswired_permutations_pass_gkr_alone_and_fail_the_wiring() {
    let (stmt, sigs) = valid();
    let (hints, honest) = trace_aggregate(&stmt, &sigs).unwrap();
    // Each case keeps every state a valid permutation input and breaks one connection.
    let bottom_leaf = 1 + 68;
    let top = VERIFY_PERMUTATIONS / 2;
    let cases: [(&str, &dyn Fn(&mut Vec<State>)); 5] = [
        ("two chain steps swapped", &|s| s.swap(1, 2)),
        ("a chain value replaced", &|s| s[1][4] ^= 1),
        ("a leaf block from another signature", &|s| s[bottom_leaf + 3] = s[VERIFY_PERMUTATIONS + bottom_leaf + 3]),
        ("the top layer signs another root", &|s| s[top][4] ^= 1 << 17),
        ("the last node hashes other children", &|s| s[VERIFY_PERMUTATIONS - 1][5] ^= 1),
    ];
    for (name, forge) in cases {
        let mut inputs = honest.clone();
        forge(&mut inputs);
        assert_ne!(inputs, honest, "{name}");
        assert!(gkr_alone_accepts(&inputs), "{name}");
        let proof = prove_aggregate_traced(&stmt, hints.clone(), &inputs, BinTarget::Qrom128).unwrap();
        assert!(rejected(&stmt, &proof), "{name}");
    }
}

#[test]
fn regression_a_digest_that_is_not_a_codeword_has_no_proof() {
    // EthLib's `digit` cases: one layer of the known answer signed again under a randomizer
    // whose digest is not a codeword, with the chain values at that digest's digits, so the
    // leaf, the path and the root are unchanged and the codeword check alone rejects.
    let (_, (pk, m, honest), _) = ethlib("verify_valid_known_answer").pop().unwrap();
    let stmt = AggregateStatement::new(anchor(), vec![(pk, m)]);
    let pp = &pk.public_param;
    let (honest_hints, inputs) = trace_aggregate(&stmt, std::slice::from_ref(&honest)).unwrap();
    verify_aggregate(&stmt, &prove_aggregate_traced(&stmt, honest_hints.clone(), &inputs, BinTarget::Qrom128).unwrap()).unwrap();
    let (_, bottom_root) = layer_root(pp, 0, honest.leaf_index, &m, &honest.layers[0], &mut ()).unwrap();
    let mut seen = [0; 2];
    for (name, (case_pk, case_m, sig), expected) in ethlib("_digit_") {
        assert_eq!((case_pk, case_m, sig.leaf_index), (pk, m, honest.leaf_index), "{name}");
        assert!(!expected && !verify(&pk, &m, &sig), "{name}");
        let layer = usize::from(name.starts_with("verify_top_"));
        assert_eq!(sig.layers[1 - layer], honest.layers[1 - layer], "{name}: the other layer is the honest one");
        // The digest the re-signed layer really has is not a codeword.
        let signed: &[u8] = if layer == 0 { &m } else { &bottom_root };
        let digest = message_digest(pp, layer, layer_index(sig.leaf_index, layer), signed, &sig.layers[layer].randomizer, &mut ());
        assert!(codeword(&digest).is_none(), "{name}");
        // The prover has no trace for it, and a hint naming it has no layout.
        assert_eq!(Hint::of(&pk, &m, &sig), None, "{name}");
        assert_eq!(prove_aggregate(&stmt, &[sig]), Err(AggregateError::InvalidSignature { entry: 0 }), "{name}");
        let mut hints = honest_hints.clone();
        hints[0].digests[layer] = digest;
        assert_eq!(prove_aggregate_traced(&stmt, hints, &inputs, BinTarget::Qrom128), Err(AggregateError::Hint { entry: 0 }), "{name}");
        seen[layer] += 1;
    }
    assert_eq!(seen, [6, 6]);
}

#[test]
fn a_proof_at_one_target_is_rejected_at_the_other() {
    let (stmt, sigs) = valid();
    let (hints, inputs) = trace_aggregate(&stmt, &sigs).unwrap();
    let classical = prove_aggregate_traced(&stmt, hints.clone(), &inputs, BinTarget::Classical128).unwrap();
    let qrom = prove_aggregate_traced(&stmt, hints, &inputs, BinTarget::Qrom128).unwrap();
    verify_aggregate_at(&stmt, &classical, BinTarget::Classical128).unwrap();
    assert!(verify_aggregate(&stmt, &classical).is_err());
    assert!(verify_aggregate_at(&stmt, &qrom, BinTarget::Classical128).is_err());
    assert!(classical.byte_len() < qrom.byte_len());
    // The same forgery at the classical target.
    let mut forged = stmt.clone();
    forged.claims[0].1[7] ^= 0x10;
    let (hints, inputs) = trace_aggregate(&stmt, &sigs).unwrap();
    let proof = prove_aggregate_traced(&forged, hints, &inputs, BinTarget::Classical128).unwrap();
    assert!(verify_aggregate_at(&forged, &proof, BinTarget::Classical128).is_err());
}
