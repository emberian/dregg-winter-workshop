// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Resumable `Ed448VerifyCursor` agrees with one-shot `verify_ctx_strict` under every budget
//! split, including adversarial inputs, and its state is restartable from raw bytes.

use dregg_id::ed448::{
    Ed448Signature, Ed448SigningKey, Ed448VerifyCursor, Ed448VerifyStatus, Ed448VerifyingKey,
    ED448_VERIFY_CURSOR_LEN,
};
use dregg_id::node::OperatorId;
use dregg_id::slash::{
    begin_statement_cursor, check_equivocation_pair, resume_statement_cursor,
    verify_signed_statement, FraudKind, FraudStatement,
};
use dregg_id::IdError;

fn splitmix64(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let mut z = *state;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

fn seed57(st: &mut u64) -> [u8; 57] {
    let mut s = [0u8; 57];
    for b in s.iter_mut() {
        *b = splitmix64(st) as u8;
    }
    s
}

/// Drive a cursor to completion with `budget` units per call, copying the raw state buffer
/// between calls (as a program account would), and return `(verdict, calls)`.
fn run_chunked(
    pk: &Ed448VerifyingKey,
    ctx: &[u8],
    msg: &[u8],
    sig: &Ed448Signature,
    budget: u32,
) -> (Result<(), IdError>, u32) {
    let mut st = [0u8; ED448_VERIFY_CURSOR_LEN];
    if let Err(e) = Ed448VerifyCursor::begin(&mut st, pk, ctx, msg, sig) {
        return (Err(e), 0);
    }
    let mut calls = 0u32;
    loop {
        let mut copy = st;
        let mut cur = Ed448VerifyCursor::resume(&mut copy).expect("resumable state");
        let status = cur.step(budget);
        calls += 1;
        st = copy;
        match status {
            Ed448VerifyStatus::Pending { remaining_units } => {
                assert!(remaining_units > 0);
                assert!(calls < 10_000, "no progress");
            }
            Ed448VerifyStatus::Accepted | Ed448VerifyStatus::Rejected(_) => break,
        }
    }
    let mut copy = st;
    let cur = Ed448VerifyCursor::resume_bound(&mut copy, ctx, msg).unwrap();
    let verdict = cur.finalize_bound(pk, ctx, msg);
    (verdict, calls)
}

#[test]
fn cursor_matches_one_shot_for_valid_tampered_and_split_budgets() {
    let mut rng = 0x5eed_c0de_u64;
    let budgets = [1u32, 7, 24, 25, 56, 64, 100, 272, u32::MAX];
    for iter in 0..24 {
        let sk = Ed448SigningKey::from_seed(seed57(&mut rng));
        let pk = sk.verifying_key();
        let msg_len = (splitmix64(&mut rng) % 300) as usize;
        let msg: Vec<u8> = (0..msg_len).map(|_| splitmix64(&mut rng) as u8).collect();
        let ctx: &[u8] = if iter % 2 == 0 { b"" } else { b"DRGSLSH1" };
        let sig = sk.sign_ctx(ctx, &msg).unwrap();

        let budget = budgets[iter % budgets.len()];
        assert_eq!(pk.verify_ctx_strict(ctx, &msg, &sig), Ok(()));
        assert_eq!(run_chunked(&pk, ctx, &msg, &sig, budget).0, Ok(()));

        // Flip a bit in R, in S (staying canonical), in the message, and in the context.
        let mut bad_r = sig;
        bad_r.0[(splitmix64(&mut rng) % 56) as usize] ^= 1 << (splitmix64(&mut rng) % 8);
        let mut bad_s = sig;
        bad_s.0[57] ^= 1;
        let mut bad_msg = msg.clone();
        bad_msg.push(0x5a);
        for (m, s, c) in [
            (&msg, &bad_r, ctx),
            (&msg, &bad_s, ctx),
            (&bad_msg, &sig, ctx),
            (&msg, &sig, &b"other"[..]),
        ] {
            let one = pk.verify_ctx_strict(c, m, s);
            let (chunk, _) = run_chunked(&pk, c, m, s, budget);
            assert!(one.is_err());
            assert_eq!(chunk.is_err(), one.is_err());
        }
    }
}

#[test]
fn cursor_call_counts_and_strict_rejections() {
    let sk = Ed448SigningKey::from_seed([7u8; 57]);
    let pk = sk.verifying_key();
    let sig = sk.sign_ctx(b"ctx", b"hello").unwrap();

    let (v, calls_56) = run_chunked(&pk, b"ctx", b"hello", &sig, 56);
    assert_eq!(v, Ok(()));
    // 2 decodes (24 each) + <= 224 bit-iterations at 56 units per call.
    assert!(calls_56 <= 6, "calls at budget 56: {calls_56}");
    let (_, calls_all) = run_chunked(&pk, b"ctx", b"hello", &sig, u32::MAX);
    assert_eq!(calls_all, 1);

    // Non-canonical S is rejected at begin().
    let mut s_big = sig;
    s_big.0[113] = 1;
    let mut st = [0u8; ED448_VERIFY_CURSOR_LEN];
    assert_eq!(
        Ed448VerifyCursor::begin(&mut st, &pk, b"ctx", b"hello", &s_big).err(),
        Some(IdError::NonCanonicalScalar)
    );
    // Over-long context.
    assert_eq!(
        Ed448VerifyCursor::begin(&mut st, &pk, &[0u8; 256], b"hello", &sig).err(),
        Some(IdError::ContextTooLong)
    );

    // Small-order R (the identity point (0, 1)) is rejected during the decode phase.
    let mut torsion_r = sig;
    torsion_r.0[..57].fill(0);
    torsion_r.0[0] = 1;
    let (v, _) = run_chunked(&pk, b"ctx", b"hello", &torsion_r, 24);
    assert_eq!(v, Err(IdError::SmallOrderPoint));
    assert_eq!(
        pk.verify_ctx_strict(b"ctx", b"hello", &torsion_r),
        Err(IdError::SmallOrderPoint)
    );

    // Non-canonical y >= p in R is rejected as an encoding error.
    let mut noncanon = sig;
    noncanon.0[..56].fill(0xff);
    noncanon.0[56] = 0;
    let (v, _) = run_chunked(&pk, b"ctx", b"hello", &noncanon, 1000);
    assert!(v.is_err());

    // Garbage state is refused by resume().
    let mut junk = [0xffu8; ED448_VERIFY_CURSOR_LEN];
    assert!(Ed448VerifyCursor::resume(&mut junk).is_err());
    let mut empty = [0u8; ED448_VERIFY_CURSOR_LEN];
    assert!(Ed448VerifyCursor::resume(&mut empty).is_err());
}

#[test]
fn statement_cursor_and_equivocation_precheck() {
    let sk = Ed448SigningKey::from_seed([9u8; 57]);
    let pk = sk.verifying_key();
    let pq_root = [3u8; 32];
    let stmt = FraudStatement {
        kind: FraudKind::Equivocation,
        epoch: 11,
        session_id: [1u8; 32],
        round_or_step: 4,
        accused_operator: OperatorId::derive(&pk, &pq_root),
        payload_digest: [0xaa; 32],
    };
    let sig = stmt.sign(&sk);
    let mut st = [0u8; ED448_VERIFY_CURSOR_LEN];
    let mut cur = begin_statement_cursor(&mut st, &pk, &stmt, &sig).unwrap();
    assert_eq!(cur.step(u32::MAX), Ed448VerifyStatus::Accepted);
    assert_eq!(verify_signed_statement(&pk, &stmt, &sig), Ok(()));
    assert_eq!(cur.verifying_key(), pk);

    let mut other = stmt;
    other.payload_digest = [0xbb; 32];
    // Re-attaching a cursor begun on `stmt` for `other` is rejected by `resume_statement_cursor`!
    assert_eq!(
        resume_statement_cursor(&mut st, &other).err(),
        Some(IdError::InvalidSignature)
    );
    assert_eq!(
        resume_statement_cursor(&mut st, &stmt)
            .unwrap()
            .finalize(),
        Ok(())
    );
    assert_eq!(check_equivocation_pair(&stmt, &other), Ok(()));
    assert_eq!(
        check_equivocation_pair(&stmt, &stmt),
        Err(IdError::EquivocationSameDigest)
    );
    let mut other_round = other;
    other_round.round_or_step = 5;
    assert_eq!(
        check_equivocation_pair(&stmt, &other_round),
        Err(IdError::EquivocationContextMismatch)
    );
}
