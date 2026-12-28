// SPDX-License-Identifier: AGPL-3.0-or-later
//! Unit and direct raw-arena tamper tests for `AgentFulfilBook` (`PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook`).

use super::*;
use crate::solana_squared::agent::Mind;

fn test_terms() -> Terms {
    Terms {
        least: 5_000,
        reserve: 1_000_000,
        epoch_cap: 500_000,
        epoch_slots: 100,
        bounty: 10_000,
        room: 8,
        words: 16,
        lapse: 100,
        delay: 20,
        asset_caps: vec![],
        soon_vks: vec![],
        asks: None,
        beacon: crate::solana_squared::agent::Beacon { depth: 8, roots: vec![crate::solana_squared::agent::BeaconTree::new([71; 4], 8, 0).root()] },
    }
}

fn setup_leg(http: &[u8], path: Vec<PathSeg>) -> (AgentFulfilLeg, Place) {
    setup_leg_for(http, path, Ask { episode: 2, place: 1 })
}

fn setup_leg_for(http: &[u8], path: Vec<PathSeg>, ask: Ask) -> (AgentFulfilLeg, Place) {
    let me: Root = [0xa9e47, 1, 2, 3];
    let keeper: Root = [0x9ee9e2, 4, 5, 6];
    let inst: Root = [12, 13, 14, 15];
    let salt: Root = [55, 56, 57, 58];
    let (witness, _) = synthetic_public_witness(&me, keeper, ask, http, path, &[32, 64]).unwrap();
    let mut before = Agent::new(Mind::Reflex(vec![]));
    // Good.made requires a prior call. Keep the same episode across the
    // high-byte substitutions so the resulting states still agree.
    before.episode = 1 << 49;
    assert!(ask.episode < before.episode);
    before.treasury = 2_000_000;
    before.dues.push(Due {
        to: wide(&[0x11; 4]),
        lamports: 10_000,
        way: Way::Here,
        last: 200,
    });
    before.dues.push(Due {
        to: witness.call.digest().unwrap(),
        lamports: 50_000,
        way: Way::Call(ask),
        last: 200,
    });
    let tx = chain(&[h(salt, [0; 4]), me, keeper]);
    let place = Place { tx, nonce: 7, slot: 42, key: me, inst };
    let leg = AgentFulfilLeg::new(test_terms(), before, witness, salt);
    (leg, place)
}

#[test]
fn agent_fulfil_book_runs_public_quorum_call_with_zero_cats() {
    let body = br#"{"assets_by_quote_currency":[{"sym":"btc","usd":99999},{"sym":"sol","quote":{"usd":187.42}}]}"#;
    let http = format!(
        "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\n\r\n{}",
        body.len(),
        std::str::from_utf8(body).unwrap()
    );
    let path = vec![
        PathSeg::Key(b"assets_by_quote_currency".to_vec()),
        PathSeg::Idx(1),
        PathSeg::Key(b"quote".to_vec()),
        PathSeg::Key(b"usd".to_vec()),
    ];
    let (leg, place) = setup_leg(http.as_bytes(), path);
    let (exec, after, gain, value) = leg.run(&place).unwrap();
    assert_eq!(value, b"187.42");
    assert_eq!(gain, -45_000);
    assert_eq!(after.dues.len(), 1);
    assert_eq!(after.inbox.len(), 1);
    assert_eq!(after.inbox[0].sender, leg.witness.call.digest().unwrap());
    assert_eq!(after.inbox[0].fee, 5_000);
    assert_eq!(after.inbox[0].words, answer_words(b"187.42"));
    let counts = SemTileCounts::of(&exec);
    assert!(counts.fits(room()), "trace {counts:?} exceeds {:?}", room());
    // Changing the message changes the number of sample bytes rejected.
    // Reserve both signatures' full budget, even for this shorter path.
    assert_eq!(counts.activations[17], 2);
    let mut full = counts.clone();
    full.activations[13] = 2 * 264;
    assert!(full.fits(room()));
    full.activations[13] += 1;
    assert!(!full.fits(room()));

    // Verify `AgentFulfilBook` raw-arena tamper refusals directly on the SemVM interpreter.
    let prog = book();
    let run_raw = |arena: Vec<u64>| {
        prog.execute_with_args(0, 0, 0, &leg.terms.root(), FUEL, leg.before.root(), arena)
            .unwrap()
    };

    // Replay the unmodified arena with exactly the same raw interpreter arguments.
    // A refusal below only counts if the replay itself succeeds.
    let replay = run_raw(exec.arena_words.clone());
    assert_eq!(replay.statement.outcome, SemOutcome::Ok);
    assert_eq!(replay.statement.settled_root, after.root());
    assert_eq!(replay.statement.outs, exec.statement.outs);
    drop(replay);

    // Clearing the committed public-only flag must trap.
    let mut bad_pub = exec.arena_words.clone();
    bad_pub[2 * (C_CALL + 8) + 1] = 0;
    assert_eq!(run_raw(bad_pub).statement.outcome, SemOutcome::Trap);

    // 2. Mutating keeper payout (`cAt` word 3 = gain) must trap.
    let mut bad_gain = exec.arena_words.clone();
    bad_gain[2 * C_AT + 3] = bad_gain[2 * C_AT + 3].wrapping_sub(1);
    assert_eq!(run_raw(bad_gain).statement.outcome, SemOutcome::Trap);

    // 3. Forging `me == keeper` must trap.
    let mut self_keep = exec.arena_words.clone();
    let me_words = [
        self_keep[2 * C_ME],
        self_keep[2 * C_ME + 1],
        self_keep[2 * C_ME + 2],
        self_keep[2 * C_ME + 3],
    ];
    self_keep[2 * C_KEEPER..2 * C_KEEPER + 4].copy_from_slice(&me_words);
    assert_eq!(run_raw(self_keep).statement.outcome, SemOutcome::Trap);

    // 4. Mutating a signed statement byte (`resp_commit`) must trap.
    let mut bad_stmt = exec.arena_words.clone();
    let q_base = bad_stmt[2 * C_FULFIL] as usize;
    bad_stmt[2 * (q_base + 128) + 50] ^= 1;
    assert_eq!(run_raw(bad_stmt).statement.outcome, SemOutcome::Trap);

    // 5. Mutating a response TLS record ciphertext byte must trap.
    let mut bad_ct = exec.arena_words.clone();
    let r_base = bad_ct[2 * C_FULFIL + 1] as usize;
    let resp_adv_local = bad_ct[2 * C_JSON_ARG + 2] as usize;
    let rec_local = bad_ct[2 * (r_base + resp_adv_local + 7)] as usize;
    bad_ct[2 * (r_base + rec_local + 1)] ^= 1;
    assert_eq!(run_raw(bad_ct).statement.outcome, SemOutcome::Trap);

    // 6. Mutating `cWordsDg` (claimed answer words digest) must trap in `json_extract` EOF check.
    let mut bad_words = exec.arena_words.clone();
    bad_words[2 * C_WORDS_DG] ^= 1;
    assert_eq!(run_raw(bad_words).statement.outcome, SemOutcome::Trap);

    // The first key starts at an odd cell. Its last eight bytes lie above
    // byte 16. Changing only that second cell must invalidate the path.
    let mut bad_key = exec.arena_words.clone();
    let path = bad_key[2 * C_JSON_ARG] as usize;
    assert_eq!(path % 2, 0);
    bad_key[2 * (path + 2)] ^= 1;
    assert_eq!(run_raw(bad_key).statement.outcome, SemOutcome::Trap);

    // 7. Mutating `cTx` must trap.
    let mut bad_tx = exec.arena_words.clone();
    bad_tx[2 * C_TX] ^= 1;
    assert_eq!(run_raw(bad_tx).statement.outcome, SemOutcome::Trap);
}

#[test]
fn valid_quorum_for_a_different_response_cannot_authorize_the_same_answer() {
    // Change one unselected digit. Both responses open to the same JSON
    // answer, payout and new state. Only the signed response root changes.
    let fixture = |digit: u8| {
        let body = format!(r#"{{"a":7,"b":{digit}}}"#);
        let http = format!("HTTP/1.1 200 OK\r\nContent-Length: {}\r\n\r\n{body}", body.len());
        setup_leg(http.as_bytes(), vec![PathSeg::Key(b"a".to_vec())])
    };
    let (leg, place) = fixture(1);
    let (other, there) = fixture(2);
    let (exec, after, gain, value) = leg.run(&place).unwrap();
    let (_, other_after, other_gain, other_value) = other.run(&there).unwrap();
    assert_eq!(value, b"7");
    assert_eq!((after.root(), gain, value), (other_after.root(), other_gain, other_value));
    let a = &leg.witness.statement;
    let b = &other.witness.statement;
    assert_eq!(a.len(), 387);
    assert_eq!(b.len(), 387);
    assert_eq!(&a[..355], &b[..355]);
    assert_ne!(&a[355..], &b[355..]);

    assert_quorum_substitution_traps(&leg, &exec, &other.witness);
}

#[test]
fn valid_quorum_for_another_ask_cannot_authorize_the_same_response() {
    let http = b"HTTP/1.1 200 OK\r\nContent-Length: 7\r\n\r\n{\"a\":7}";
    let path = vec![PathSeg::Key(b"a".to_vec())];
    let (leg, place) = setup_leg(http, path.clone());
    let (exec, after, gain, value) = leg.run(&place).unwrap();
    let a = &leg.witness.statement;
    // Exercise the high bytes on both sides of the unaligned context fields.
    let ask = leg.witness.ask;
    for different in [
        Ask { episode: ask.episode ^ (1 << 48), ..ask },
        Ask { place: ask.place ^ (1 << 56), ..ask },
    ] {
        let (other, there) = setup_leg_for(http, path.clone(), different);
        let (_, paid, transfer, answer) = other.run(&there).unwrap();
        assert_eq!(paid.root(), after.root());
        assert_eq!(transfer, gain);
        assert_eq!(answer, value);
        assert_eq!(leg.witness.response_records, other.witness.response_records);
        // The context starts at 50 in the statement and at 71 in the signed message.
        let b = &other.witness.statement;
        assert_eq!(&a[..50], &b[..50]);
        assert_ne!(&a[50..82], &b[50..82]);
        assert_eq!(&a[82..], &b[82..]);
        assert_quorum_substitution_traps(&leg, &exec, &other.witness);
    }
}

#[test]
fn the_length_word_counts_against_the_answer_quota() {
    let http = b"HTTP/1.1 200 OK\r\nContent-Length: 15\r\n\r\n{\"a\":123456789}";
    let (mut leg, place) = setup_leg(http, vec![PathSeg::Key(b"a".to_vec())]);
    let expected = [9, u64::from_le_bytes(*b"12345678"), u64::from(b'9')];
    for quota in 0..=expected.len() {
        leg.terms.words = quota as u64;
        let (exec, after, gain, answer) = leg.run(&place).unwrap();
        assert_eq!(answer, b"123456789");
        assert_eq!(after.inbox[0].words, expected[..quota]);
        assert_eq!(exec.statement.settled_root, after.root());
        assert_eq!(gain, -45_000);
    }
}

fn assert_quorum_substitution_traps(leg: &AgentFulfilLeg, exec: &SemExecution, other: &PublicFulfilWitness) {
    // Run the VM directly so that the host's commitment check cannot
    // cause the refusal. Relocating the original quorum must still work.
    let replay = |w: &PublicFulfilWitness| {
        let mut arena = exec.arena_words.clone();
        arena.resize(arena.len().next_multiple_of(4), 0);
        arena[2 * C_FULFIL] = (arena.len() / 2) as u64;
        arena.extend(quorum::arena(&w.call.notary.pins, &w.statement, &w.signatures).unwrap());
        book()
            .execute_with_args(0, 0, 0, &leg.terms.root(), FUEL, leg.before.root(), arena)
            .unwrap()
            .statement
    };
    let control = replay(&leg.witness);
    assert_eq!(control.outcome, SemOutcome::Ok);
    assert_eq!(control.settled_root, exec.statement.settled_root);
    assert_eq!(control.outs, exec.statement.outs);
    assert_eq!(replay(other).outcome, SemOutcome::Trap);
}

#[test]
fn http_and_json_edge_cases_reject_malformed_responses() {
    let path = vec![PathSeg::Key(b"x".to_vec())];
    // Transfer-Encoding refused
    let te = b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\nContent-Length: 7\r\n\r\n{\"x\":1}";
    assert!(extract_http_json_value(te, &path).is_err());

    // Non-200 status refused
    let s500 = b"HTTP/1.1 500 Internal Server Error\r\nContent-Length: 7\r\n\r\n{\"x\":1}";
    assert!(extract_http_json_value(s500, &path).is_err());

    // Content-Length mismatch refused
    let bad_cl = b"HTTP/1.1 200 OK\r\nContent-Length: 9\r\n\r\n{\"x\":1}";
    assert!(extract_http_json_value(bad_cl, &path).is_err());

    for cl in ["+7", "07", " 7", "7\r\nContent-Length: 7", "7x"] {
        let http = format!("HTTP/1.1 200 OK\r\nContent-Length: {cl}\r\n\r\n{{\"x\":1}}");
        assert!(extract_http_json_value(http.as_bytes(), &path).is_err());
    }

    // The original string token retains its quotation marks.
    let ok_str = b"HTTP/1.1 200 OK\r\nContent-Length: 21\r\n\r\n{ \"x\" : \"hello 42\" } ";
    let (leg, place) = setup_leg(ok_str, path);
    let (_, _, _, val) = leg.run(&place).unwrap();
    assert_eq!(val, br#""hello 42""#);
}

#[test]
fn public_reader_preserves_container_tokens_and_bounds_paths() {
    let path = vec![PathSeg::Key(b"x".to_vec())];
    let response = |body: &str| {
        format!("HTTP/1.1 200 OK\r\nContent-Length: {}\r\n\r\n{body}", body.len())
    };
    for value in [r#"{"nested":[1,true]}"#, "[1, true]", r#""\\u0031""#] {
        let http = response(&format!(r#"{{"x": {value} }}"#));
        assert_eq!(extract_http_json_value(http.as_bytes(), &path).unwrap(), value.as_bytes());
    }
    let http = response(r#"{"x": {"nested":[1,true]} }"#);
    let (leg, place) = setup_leg(http.as_bytes(), path.clone());
    assert_eq!(leg.run(&place).unwrap().3, br#"{"nested":[1,true]}"#);
    let unicode = response(r#"{"x":"\u0031"}"#);
    assert!(extract_http_json_value(unicode.as_bytes(), &path).is_err());
    let long = b"HTTP/1.1 200 OK\r\nContent-Length: 10000000\r\n\r\n";
    assert!(extract_http_json_value(long, &path).unwrap_err().contains("canonical decimal"));
    assert!(encode_path_seg(&PathSeg::Key(vec![b'x'; 32])).is_ok());
    assert!(encode_path_seg(&PathSeg::Key(vec![b'x'; 33])).is_err());
    assert!(encode_path_seg(&PathSeg::Idx(u64::from(u32::MAX))).is_ok());
    assert!(encode_path_seg(&PathSeg::Idx(u64::from(u32::MAX) + 1)).is_err());
}
