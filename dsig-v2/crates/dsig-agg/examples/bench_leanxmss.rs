//! Release benchmark of the leanXMSS aggregation prover at a given number of signatures: the
//! committed `Keccak-GKR`, the wiring sum-check and the `BinPcs` opening of
//! [`dsig_agg::leanxmss`], at `Classical128` and `Qrom128`.
//!
//! `cargo run --release -p dsig-agg --example bench_leanxmss -- [signatures] [reps]`
//! (default `700 3`; `DSIG_THREADS` sets the threads).
//!
//! This crate verifies leanXMSS but does not sign, so the batch is the five reference signers of
//! `tests/vectors/leanxmss/aggregate/signers5.bin`, traced once and repeated: copy `c` of claim
//! `i` is the same wired verification (its own 186 permutations, its own calls), so the prover
//! does exactly the work of `signatures` distinct claims. The statement's claim list is not
//! formed (it would repeat claims); the proof is proved and verified with
//! [`prove_wired_calls_at`] / [`verify_wired_calls_at`] on the repeated calls, which is what
//! [`dsig_agg::leanxmss::prove_aggregate_traced`] runs after laying out the statement.

use std::time::Instant;

use dsig_agg::leanxmss::{AggregateProof, AggregateStatement, PublicKey, SIG_SIZE, Signature, VERIFY_PERMUTATIONS, trace_aggregate};
use dsig_agg::symphony_tick::{prove_wired_calls_at, verify_wired_calls_at};
use dsig_agg::wiring::{Call, Seg};
use dsig_binfield::BinTarget;
use dsig_field::keccak::hash_leaf;

fn main() {
    let args: Vec<usize> = std::env::args().skip(1).map(|a| a.parse().expect("integer")).collect();
    let signatures = args.first().copied().unwrap_or(700);
    let reps = args.get(1).copied().unwrap_or(3);
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/vectors/leanxmss/aggregate/signers5.bin");
    let bytes = std::fs::read(path).expect("signers5.bin");
    let mut signers: Vec<(PublicKey, [u8; 32], Signature)> = bytes
        .chunks_exact(64 + SIG_SIZE)
        .map(|r| (PublicKey::from_bytes(r[..32].try_into().unwrap()), r[32..64].try_into().unwrap(), Signature::from_bytes(&r[64..]).unwrap()))
        .collect();
    signers.sort_unstable_by_key(|(pk, m, _)| (pk.to_bytes(), *m));
    let stmt = AggregateStatement::new(hash_leaf(b"bench-leanxmss"), signers.iter().map(|(pk, m, _)| (*pk, *m)).collect());
    let sigs: Vec<Signature> = signers.into_iter().map(|(.., s)| s).collect();
    let (hints5, states5) = trace_aggregate(&stmt, &sigs).expect("the reference signatures verify");
    let calls5 = stmt.calls(&hints5).expect("calls");
    let per_claim = calls5.len() / 5;
    assert_eq!(per_claim * 5, calls5.len());

    // Claim `i % 5` for every `i < signatures`, its call indices shifted to its place.
    let mut calls: Vec<Call> = Vec::with_capacity(signatures * per_claim);
    let mut inputs = Vec::with_capacity((signatures * VERIFY_PERMUTATIONS).next_power_of_two());
    let mut hints = Vec::with_capacity(signatures);
    for i in 0..signatures {
        let (k, base) = (i % 5, calls.len());
        let from = k * per_claim;
        for c in &calls5[from..from + per_claim] {
            let data = c
                .data
                .iter()
                .map(|s| match s {
                    Seg::Digest(d, n) => Seg::Digest(d - from + base, *n),
                    other => other.clone(),
                })
                .collect();
            calls.push(Call { data, expect: c.expect.clone() });
        }
        inputs.extend_from_slice(&states5[k * VERIFY_PERMUTATIONS..(k + 1) * VERIFY_PERMUTATIONS]);
        hints.push(hints5[k]);
    }
    let permutations = inputs.len();
    let instances = permutations.next_power_of_two().max(4);
    inputs.resize(instances, [0u64; 25]);
    println!(
        "leanXMSS aggregate: {signatures} signatures, {permutations} permutations, {instances} instances, threads {}, reps {reps} (min)",
        dsig_field::par::threads()
    );
    for target in [BinTarget::Classical128, BinTarget::Qrom128] {
        let mut best = f64::MAX;
        let mut proof = None;
        for _ in 0..reps {
            let mut t = stmt.transcript(&hints);
            let start = Instant::now();
            let p = prove_wired_calls_at(&calls, &inputs, target, &mut t).expect("prove");
            best = best.min(start.elapsed().as_secs_f64());
            proof = Some(p);
        }
        let (batch, wiring) = proof.unwrap();
        let mut t = stmt.transcript(&hints);
        let start = Instant::now();
        verify_wired_calls_at(&calls, instances, target, &batch, &wiring, &mut t).expect("verifies");
        let verify_ms = start.elapsed().as_secs_f64() * 1e3;
        let sizes = AggregateProof { hints: hints.clone(), batch, wiring }.bytes();
        println!(
            "{target:?}: prove {:9.1} ms ({:8.0} perm/s), verify {verify_ms:6.1} ms, proof {} B (hints {}, gkr {}, pcs {}, wiring {})",
            best * 1e3,
            permutations as f64 / best,
            sizes.total(),
            sizes.hints,
            sizes.gkr,
            sizes.pcs,
            sizes.wiring
        );
    }
}
