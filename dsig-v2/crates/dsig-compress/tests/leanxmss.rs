//! The wrapped leanXMSS aggregate on the reference signers, against the `BinPcs` aggregate.

use std::path::Path;

use dsig_agg::leanxmss::{AggregateStatement, PublicKey, SIG_SIZE, Signature, prove_aggregate, trace_aggregate, verify_aggregate};
use dsig_compress::{SecurityTier, WrapError};
use dsig_compress::leanxmss::{
    WrappedAggregate, WrappedAggregateError, checkpointed_params_for, params_for, prove_aggregate_wrapped,
    prove_aggregate_wrapped_traced, verify_aggregate_wrapped,
};
use dsig_field::keccak::hash_leaf;

/// The reference signers of `dsig-agg`'s aggregate tests (`tests/vectors/leanxmss/SOURCE.md`),
/// the first `count` of them, as a sorted statement.
fn signers(count: usize) -> (AggregateStatement, Vec<Signature>) {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("../dsig-agg/tests/vectors/leanxmss/aggregate/signers5.bin");
    let bytes = std::fs::read(path).unwrap();
    let mut all: Vec<(PublicKey, [u8; 32], Signature)> = bytes
        .chunks_exact(64 + SIG_SIZE)
        .take(count)
        .map(|r| (PublicKey::from_bytes(r[..32].try_into().unwrap()), r[32..64].try_into().unwrap(), Signature::from_bytes(&r[64..]).unwrap()))
        .collect();
    assert_eq!(all.len(), count);
    all.sort_unstable_by_key(|(pk, m, _)| (pk.to_bytes(), *m));
    let stmt = AggregateStatement::new(hash_leaf(b"dsig-compress-test"), all.iter().map(|(pk, m, _)| (*pk, *m)).collect());
    (stmt, all.into_iter().map(|(.., sig)| sig).collect())
}

#[test]
fn wrapped_aggregate_verifies_is_smaller_and_rejects_changed_statements() {
    let (stmt, sigs) = signers(2);
    let params = params_for(&stmt, SecurityTier::Everyday80).unwrap();
    assert_eq!(params.bit_vars, 21);
    let proof = prove_aggregate_wrapped(&params, &stmt, &sigs).unwrap();
    verify_aggregate_wrapped(&params, &stmt, &proof).unwrap();

    let bytes = proof.to_bytes(&params);
    let sizes = proof.bytes(&params);
    assert_eq!(bytes.len(), 16 + sizes.total());
    let back = WrappedAggregate::from_bytes(&params, &bytes).unwrap();
    assert_eq!(back, proof);
    verify_aggregate_wrapped(&params, &stmt, &back).unwrap();

    // Same statement, same hints, same inner transcripts' sizes as the `BinPcs` aggregate; the
    // wrap replaces its commitment and opening by something smaller.
    let reference = prove_aggregate(&stmt, &sigs).unwrap();
    verify_aggregate(&stmt, &reference).unwrap();
    let ref_sizes = reference.bytes();
    assert_eq!(ref_sizes.gkr, sizes.gkr);
    assert_eq!(ref_sizes.wiring, sizes.wiring);
    assert_eq!(reference.hints, proof.hints);
    let outer = sizes.root + sizes.batch + sizes.bridge + sizes.opening;
    assert!(outer < ref_sizes.pcs, "wrap {outer} bytes, BinPcs opening {} bytes", ref_sizes.pcs);

    // A different anchor, a different message, a dropped claim.
    let mut other = stmt.clone();
    other.anchor[0] ^= 1;
    assert!(verify_aggregate_wrapped(&params, &other, &proof).is_err());
    let mut other = stmt.clone();
    other.claims[1].1[5] ^= 1;
    assert!(verify_aggregate_wrapped(&params, &other, &proof).is_err());
    let mut other = stmt.clone();
    other.claims.pop();
    assert!(verify_aggregate_wrapped(&params, &other, &proof).is_err());
    // A changed hint.
    let mut bad = proof.clone();
    bad.hints[0].leaf_index ^= 1;
    assert!(verify_aggregate_wrapped(&params, &stmt, &bad).is_err());
}

/// The signature of another message: the traced permutations are valid `Keccak-f` pairs, so the
/// GKR alone accepts them, and the proof is rejected at the wiring or where the wiring's claim
/// meets the committed table. Which of the two is not fixed here; that a claim returned by the
/// extra protocol is really opened is `regression_an_extra_claim_that_is_not_opened_would_let_a_lie_through`
/// in `tests/wrap.rs`.
#[test]
fn regression_a_signature_of_another_message_is_rejected_through_the_wrap() {
    let (stmt, sigs) = signers(2);
    let params = params_for(&stmt, SecurityTier::Everyday80).unwrap();
    // An invalid signature has no trace.
    let mut swapped = sigs.clone();
    swapped.swap(0, 1);
    assert!(matches!(prove_aggregate_wrapped(&params, &stmt, &swapped), Err(WrappedAggregateError::Statement(_))));

    // Trace the true verifications, then present them under a statement whose second claim has
    // another message: the hints still describe valid verifications, of the wrong message.
    let (hints, inputs) = trace_aggregate(&stmt, &sigs).unwrap();
    let mut lying = stmt.clone();
    lying.claims[1].1[0] ^= 1;
    let lying = AggregateStatement::new(lying.anchor, lying.claims);
    match prove_aggregate_wrapped_traced(&params, &lying, hints, &inputs) {
        // The traced prover does not check its inputs, so it does produce a proof.
        Err(e) => panic!("prover refused: {e:?}"),
        Ok(forged) => {
            let r = verify_aggregate_wrapped(&params, &lying, &forged);
            assert!(
                matches!(r, Err(WrappedAggregateError::Wrap(WrapError::Batch(_)) | WrappedAggregateError::Wiring(_))),
                "{r:?}"
            );
        }
    }
}

/// The aggregate over the checkpointed GKR: the same statement and wiring, a GKR half as long,
/// and a proof that does not verify under the 24-layer parameters.
#[test]
fn checkpointed_aggregate_verifies_and_is_smaller() {
    let (stmt, sigs) = signers(2);
    let full = params_for(&stmt, SecurityTier::Everyday80).unwrap();
    let half = checkpointed_params_for(&stmt, SecurityTier::Everyday80).unwrap();
    let a = prove_aggregate_wrapped(&full, &stmt, &sigs).unwrap();
    let b = prove_aggregate_wrapped(&half, &stmt, &sigs).unwrap();
    verify_aggregate_wrapped(&half, &stmt, &b).unwrap();
    let back = WrappedAggregate::from_bytes(&half, &b.to_bytes(&half)).unwrap();
    assert_eq!(back, b);
    assert!(verify_aggregate_wrapped(&full, &stmt, &b).is_err());
    let (sa, sb) = (a.bytes(&full), b.bytes(&half));
    assert_eq!(sa.wiring, sb.wiring);
    assert!(sb.total() < sa.total(), "{} vs {}", sb.total(), sa.total());
    let mut other = stmt.clone();
    other.claims[0].1[3] ^= 1;
    assert!(verify_aggregate_wrapped(&half, &other, &b).is_err());
}
