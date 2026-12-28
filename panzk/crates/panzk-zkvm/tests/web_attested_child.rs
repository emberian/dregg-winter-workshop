// SPDX-License-Identifier: AGPL-3.0-or-later
//! The `WebAttested` directory child (`directory_web_child.semstate`) on a synthesized session:
//! three ML-DSA-87 seats of which two sign the relayed statement of the public profile GET of
//! `(github.com, octocat)`; the response's `bio` is the challenge of the registration statement.
//!
//! The receiver holds the pinned configuration (with the policy in it) and the root it expects,
//! `chain [commitD50 nameKey, commitD50 stmt, identity]`; the child's run is of no place. Each refusal is a defect in what the
//! prover brings, with the run that differs from it only in that defect accepted as its control.

mod web_child;

use panzk_zkvm::sem_vm::{SemExecution, SemTileCounts};
use web_child::{Policy, TIME, World, execute, expected_settled, prove, world};

/// The child's run is of no place: it requires the carried bound to be zero.
const BOUND: [u64; 4] = [0; 4];

/// Whether the book itself refused (its run trapped or settled another root), as against the
/// witness builder.
fn refused(r: Result<SemExecution, String>, what: &str) -> bool {
    let e = r.err().unwrap_or_else(|| panic!("accepted: {what}"));
    let by_book = e.starts_with("web child refused");
    eprintln!("WEB-CHILD refused ({what}) by_book={by_book}: {e}");
    by_book
}

fn accepted(w: &World) -> SemExecution {
    let s = w.github("octocat");
    let sigs = [w.sign(0, &s), w.sign(2, &s)];
    execute(&w.pinned, &w.policy(), BOUND, &w.witness("octocat", &s, &w.pins, &sigs)).unwrap()
}

#[test]
fn web_child_binds_roster_handle_statement_and_window() {
    let w = world();
    let policy = w.policy();
    let s = w.github("octocat");
    let sigs = [w.sign(0, &s), w.sign(2, &s)];
    let honest = w.witness("octocat", &s, &w.pins, &sigs);
    let exec = execute(&w.pinned, &policy, BOUND, &honest).unwrap();
    let counts = SemTileCounts::of(&exec);
    eprintln!("WEB-CHILD activations {:?}", counts.activations);
    eprintln!(
        "WEB-CHILD total_activations {} arena_words {} hash_ops {}",
        counts.activations.iter().sum::<usize>(),
        counts.arena_words,
        counts.hash_ops
    );
    assert_eq!(counts.activations.len(), 31);

    // What the receiver expects is of this handle and this statement only.
    assert_eq!(exec.statement.settled_root, expected_settled("github.com", "octocat", &w.tag, &w.stmt));
    assert_ne!(exec.statement.settled_root, expected_settled("github.com", "mallory", &w.tag, &w.stmt));
    assert_ne!(exec.statement.settled_root, expected_settled("github.com", "octocat", &w.tag, &[0x4e; 50]));
    assert_ne!(exec.statement.settled_root, expected_settled("bsky.network", "octocat", &w.tag, &w.stmt));

    assert!(refused(execute(&w.pinned, &policy, [1; 4], &honest), "nonzero place"));
    let mut duplicate = policy.clone();
    duplicate.pins[2] = duplicate.pins[0];
    assert!(duplicate.validate().is_err());
    let mut oversized = policy.clone();
    oversized.pins.extend([[41; 32], [42; 32]]);
    oversized.threshold = 3;
    assert!(oversized.validate().is_err());
    let mut split = policy.clone();
    split.pins.push([42; 32]);
    assert!(split.validate().is_err());

    // The older two-sided GET has the same endpoint and response but
    // omits the last-request header. Even a quorum cannot substitute it.
    let (host, path, _) = web_child::endpoint("github.com", "octocat");
    let request = web_child::profile_get(&host, &path);
    let old = request.replace("Connection: close\r\n", "");
    assert_ne!(old, request);
    let body = format!(r#"{{"bio":"{}"}}"#, web_child::web_challenge(&w.stmt));
    let old_session = web_child::session(&w.base, &w.pins, &host, old.as_bytes(), &body, TIME);
    let old_sigs = [w.sign(0, &old_session), w.sign(2, &old_session)];
    assert!(refused(
        execute(&w.pinned, &policy, BOUND, &w.witness("octocat", &old_session, &w.pins, &old_sigs)),
        "a template without Connection: close",
    ));

    // (a) One signature where the pinned threshold is two.
    let mut one = w.witness("octocat", &s, &w.pins, &sigs);
    one.withheld = &[2];
    assert!(refused(execute(&w.pinned, &policy, BOUND, &one), "one signature, threshold two"));

    // (b) Another handle's transcript, honestly signed by the same quorum. Its own run is accepted.
    let other = w.github("mallory");
    let other_sigs = [w.sign(0, &other), w.sign(2, &other)];
    execute(&w.pinned, &policy, BOUND, &w.witness("mallory", &other, &w.pins, &other_sigs)).unwrap();
    assert!(refused(
        execute(&w.pinned, &policy, BOUND, &w.witness("octocat", &other, &w.pins, &other_sigs)),
        "another handle's transcript",
    ));

    // (c) A signer outside the pinned roster: the session is whole under a roster with the outsider
    // in seat 1, and accepted when that roster is the pinned one.
    let outsider = panzk_zktls::pqtlsn_receipt::seat_key_pair(&[99; 32]);
    let mut foreign = w.pins.clone();
    foreign[1] = panzk_zktls::pqtlsn_receipt::seat_key_digest(&outsider.0);
    let fs = w.github_under(&foreign, "octocat");
    let fsigs = [
        w.sign(0, &fs),
        panzk_zktls::pqtlsn_receipt::seat_sign(1, &outsider.0, &outsider.1, &fs.statement).unwrap(),
    ];
    let foreign_policy = Policy { pins: foreign.clone(), ..policy.clone() };
    execute(&w.pinned, &foreign_policy, BOUND, &w.witness("octocat", &fs, &foreign, &fsigs)).unwrap();
    assert!(refused(
        execute(&w.pinned, &policy, BOUND, &w.witness("octocat", &fs, &foreign, &fsigs)),
        "a signer outside the pinned roster",
    ));

    // (d) A statement whose time is outside the pinned window, on either side.
    let early = Policy { latest: TIME - 1, ..policy.clone() };
    assert!(refused(execute(&w.pinned, &early, BOUND, &honest), "statement time after the window"));
    let late = Policy { earliest: TIME + 1, ..policy.clone() };
    assert!(refused(execute(&w.pinned, &late, BOUND, &honest), "statement time before the window"));
    let exact = Policy { earliest: TIME, latest: TIME, ..policy.clone() };
    execute(&w.pinned, &exact, BOUND, &honest).unwrap();

    // A response whose field holds another statement's challenge.
    let mut w2 = world();
    w2.stmt = [0x4e; 50];
    let s2 = w2.github("octocat");
    let sigs2 = [w2.sign(0, &s2), w2.sign(2, &s2)];
    assert!(refused(
        execute(&w.pinned, &policy, BOUND, &w.witness("octocat", &s2, &w.pins, &sigs2)),
        "the challenge of another statement",
    ));
}

#[test]
fn web_child_proves_and_verifies() {
    let w = world();
    let exec = accepted(&w);
    let settled = exec.statement.settled_root;
    let counts = SemTileCounts::of(&exec);
    let started = std::time::Instant::now();
    let proof = prove(exec, [7; 32]).unwrap();
    let proved = started.elapsed();
    let started = std::time::Instant::now();
    proof.verify().unwrap();
    let verified = started.elapsed();
    assert_eq!(settled, expected_settled("github.com", "octocat", &w.tag, &w.stmt));
    eprintln!("WEB-CHILD counts {counts:?}");
    eprintln!(
        "WEB-CHILD transparent FOLD_OPENING proof_bytes {} prove_ms {} verify_ms {}",
        proof.proof.to_bytes().len(),
        proved.as_millis(),
        verified.as_millis()
    );
}
