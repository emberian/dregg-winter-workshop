//! One direction of a witnessed call's TLS 1.3 records, opened inside a hiding `sem_vm` proof by
//! the Lean book `witnessed_records.sembook` (`PanZk.WitnessedCall.RecordBook`).
//!
//! The session here is built in the test from the reference cipher: a `NewSessionTicket`,
//! application data cut at record boundaries that fall inside 16-byte stream cells, a record with
//! zero padding after its content type, a `KeyUpdate`, more data under the next secret, and the
//! peer's `close_notify`. The proof's statement is checked against the records' chain digest and
//! the secret's commitment, as a verifier holding the records and the notary's statement would.
//! The notary's fixture call is opened in both directions, each against the commitment its signed
//! statement carries.

use std::time::Instant;

use dsig_binfield::BinZkProfile;
use panzk_zktls::aead::chacha20_poly1305_encrypt;
use panzk_zktls::key_schedule::{hkdf_expand_label, record_nonce, traffic_key_and_iv};
use panzk_zktls::pqtlsn_receipt::{open_stream, verify_receipt, witness};
use panzk_zkvm::sem_vm::{SemHidingPolicy, SemOutcome, SemProveOptions};
use panzk_zkvm::witnessed_call::{
    CallReveals, CallSide, Direction, RespShape, ResponseKind, call_program, check_call_statement, check_statement, execute_call,
    execute_direction, records_program, secret_commitment,
};
use panzk_zkvm::witnessed_response::{JsonReveal, JsonRevealSpec, PathSeg, value_commitment};
use panzk_zkvm::witnessed_text::{REQUEST_EXAMPLE_BYTES, REQUEST_EXAMPLE_LAYOUT, REQUEST_EXAMPLE_SALTS, layout_blocks, run_salts};

/// The witnessed-call fixture: a real `pqtlsn-receipt/6` (`panzk_zktls::pqtlsn_receipt`).
const RECEIPT: &[u8] = include_bytes!("../../panzk-zktls/tests/fixtures/pqtlsn/witnessed-call.pqtlsn");
const PINS: &str = include_str!("../../panzk-zktls/tests/fixtures/pqtlsn/witnessed-call.pins.hex");

const PROFILE: BinZkProfile = BinZkProfile::Standard128;

struct Sealer {
    secret: [u8; 32],
    key: [u8; 32],
    iv: [u8; 12],
    seq: u64,
}

impl Sealer {
    fn new(secret: [u8; 32]) -> Self {
        let (key, iv) = traffic_key_and_iv(&secret);
        Sealer { secret, key, iv, seq: 0 }
    }

    /// A protected record of `content` with content type `typ` and `pad` zero bytes after it.
    fn seal(&mut self, content: &[u8], typ: u8, pad: usize) -> Vec<u8> {
        let mut inner = content.to_vec();
        inner.push(typ);
        inner.resize(inner.len() + pad, 0);
        let len = (inner.len() + 16) as u16;
        let hdr = [0x17, 0x03, 0x03, (len >> 8) as u8, len as u8];
        let (ct, tag) = chacha20_poly1305_encrypt(&self.key, &record_nonce(&self.iv, self.seq), &hdr, &inner);
        self.seq += 1;
        [&hdr[..], &ct, &tag].concat()
    }

    fn key_update(&mut self) -> Vec<u8> {
        let rec = self.seal(&[24, 0, 0, 1, 0], 22, 0);
        self.secret = hkdf_expand_label(&self.secret, b"traffic upd", b"", 32);
        (self.key, self.iv) = traffic_key_and_iv(&self.secret);
        self.seq = 0;
        rec
    }
}

/// A chunked `text/event-stream` response, one event a chunk, each with an `event:` and an `id:`
/// line before its data.
fn event_stream(events: &[(&str, &str)]) -> Vec<u8> {
    let mut http = b"HTTP/1.1 200 OK\r\nContent-Type: text/event-stream\r\nTransfer-Encoding: chunked\r\n\r\n".to_vec();
    for (i, (name, data)) in events.iter().enumerate() {
        let ev = format!("event: {name}\nid: {i}\ndata: {data}\n\n");
        http.extend_from_slice(format!("{:x}\r\n{ev}\r\n", ev.len()).as_bytes());
    }
    http.extend_from_slice(b"0\r\n\r\n");
    http
}

/// A server's response direction: ticket, event-stream data in uneven records, a key update,
/// more data, `close_notify`. The events' JSON is written as a provider may write it: a space after
/// a colon, the answer's `é` as `\u00e9` (the book reads it through its lexer, `json_lex`).
fn session() -> ([u8; 32], Vec<Vec<u8>>, Vec<u8>) {
    let secret: [u8; 32] = core::array::from_fn(|i| (7 * i + 3) as u8);
    let mut s = Sealer::new(secret);
    let body = &event_stream(&[
        ("message_start", r#"{"type": "message_start", "message": {"model": "m"}}"#),
        ("content_block_delta", r#"{"delta": {"text": "\u00e9t\u00e9, \"later\""}}"#),
        ("message_delta", r#"{"delta":{"stop_reason":"end_turn"}}"#),
    ]);
    let mut ticket = vec![4u8, 0, 0, 12];
    ticket.extend_from_slice(&[0x42; 12]);
    let mut records = vec![s.seal(&ticket, 22, 0)];
    let cuts = [37, 1, 64, 0, 99];
    let mut at = 0;
    for (i, &n) in cuts.iter().enumerate() {
        records.push(s.seal(&body[at..at + n], 23, if i == 2 { 9 } else { 0 }));
        at += n;
        if i == 3 {
            records.push(s.key_update());
        }
    }
    records.push(s.seal(&body[at..], 23, 0));
    records.push(s.seal(&[1, 0], 21, 0));
    (secret, records, body.to_vec())
}

#[test]
fn one_direction_opens_in_a_hiding_proof_and_verifies() {
    let prog = records_program().unwrap();
    let (secret, records, body) = session();
    let opened = open_stream(&secret, &records).unwrap();
    assert_eq!(opened.plaintext, body);
    assert!(opened.close_notify);

    let t = Instant::now();
    let run = execute_direction(&prog, Direction::Response, &secret, &records).unwrap();
    let exec_time = t.elapsed();
    assert_eq!(run.execution.statement.outcome, SemOutcome::Ok);
    assert_eq!(run.stream, body);
    let commitment = secret_commitment(Direction::Response, &secret);
    check_statement(&run.execution.statement, Direction::Response, &commitment, &records).unwrap();
    println!(
        "records {}, ciphertext bytes {}, lanes per region {:?}, native run {exec_time:?}",
        records.len(),
        records.iter().map(|r| r.len() - 21).sum::<usize>(),
        run.execution.activation_counts
    );

    let t = Instant::now();
    let proof = prog
        .prove(&run.execution, &SemProveOptions::with_fixed_seed_for_testing(SemHidingPolicy::new(PROFILE, dsig_binfield::Destination::Offchain), [0x5e; 32]))
        .unwrap();
    let prove_time = t.elapsed();
    let bytes = proof.to_bytes();
    let t = Instant::now();
    prog.verify(&run.execution.statement, &proof, &SemHidingPolicy::new(PROFILE, dsig_binfield::Destination::Offchain)).unwrap();
    println!("hiding proof {} B, prove {prove_time:?}, verify {:?}", bytes.len(), t.elapsed());
}

#[test]
fn a_statement_for_other_records_or_another_secret_is_not_this_proofs() {
    let prog = records_program().unwrap();
    let (secret, records, _) = session();
    let run = execute_direction(&prog, Direction::Response, &secret, &records).unwrap();
    let stmt = &run.execution.statement;
    let commitment = secret_commitment(Direction::Response, &secret);
    check_statement(stmt, Direction::Response, &commitment, &records).unwrap();

    // One ciphertext byte of one record changed: a different chain digest.
    let mut other = records.clone();
    other[3][9] ^= 1;
    assert!(check_statement(stmt, Direction::Response, &commitment, &other).is_err());
    // Another secret's commitment, and the request direction's prefix.
    let mut s2 = secret;
    s2[0] ^= 1;
    assert!(check_statement(stmt, Direction::Response, &secret_commitment(Direction::Response, &s2), &records).is_err());
    assert!(check_statement(stmt, Direction::Response, &secret_commitment(Direction::Request, &secret), &records).is_err());

    // The book itself refuses records that do not open under the secret: the run traps.
    let bad = execute_direction(&prog, Direction::Response, &s2, &records);
    assert!(bad.is_err() || bad.unwrap().execution.statement.outcome != SemOutcome::Ok);

    // A proof does not verify against a statement whose settled root names other records.
    let proof = prog
        .prove(&run.execution, &SemProveOptions::with_fixed_seed_for_testing(SemHidingPolicy::new(PROFILE, dsig_binfield::Destination::Offchain), [0x5f; 32]))
        .unwrap();
    let mut moved = stmt.clone();
    moved.settled_root[2] ^= 1 << 9;
    assert!(prog.verify(&moved, &proof, &SemHidingPolicy::new(PROFILE, dsig_binfield::Destination::Offchain)).is_err());
}

fn pins() -> Vec<[u8; 32]> {
    PINS.lines()
        .map(|l| {
            let b: Vec<u8> = (0..l.len()).step_by(2).map(|i| u8::from_str_radix(&l[i..i + 2], 16).unwrap()).collect();
            b.try_into().unwrap()
        })
        .collect()
}

#[test]
fn the_notarized_call_opens_in_both_directions_against_its_signed_commitments() {
    let prog = records_program().unwrap();
    let v = verify_receipt(RECEIPT, &pins()).expect("the fixture verifies under its pinned seats");
    let (_, w) = witness(&v).unwrap();
    let core = &v.statement.core;
    let sides = [
        (Direction::Request, w.cats, &w.request_records, core.cats_commit, v.request.as_ref().unwrap()),
        (Direction::Response, w.sats, &w.response_records, core.sats_commit, v.response.as_ref().unwrap()),
    ];
    for (dir, secret, records, signed, opened) in sides {
        assert_eq!(secret_commitment(dir, &secret), signed, "{dir:?}: the statement commits to this secret");
        let t = Instant::now();
        let run = execute_direction(&prog, dir, &secret, records).unwrap();
        let exec_time = t.elapsed();
        assert_eq!(run.execution.statement.outcome, SemOutcome::Ok, "{dir:?}");
        assert_eq!(run.stream, opened.plaintext, "{dir:?}: the book's stream is the opened plaintext");
        check_statement(&run.execution.statement, dir, &signed, records).unwrap();

        let t = Instant::now();
        let proof = prog
            .prove(&run.execution, &SemProveOptions::with_fixed_seed_for_testing(SemHidingPolicy::new(PROFILE, dsig_binfield::Destination::Offchain), [0x61; 32]))
            .unwrap();
        let prove_time = t.elapsed();
        let bytes = proof.to_bytes();
        let t = Instant::now();
        prog.verify(&run.execution.statement, &proof, &SemHidingPolicy::new(PROFILE, dsig_binfield::Destination::Offchain)).unwrap();
        println!(
            "{dir:?}: records {}, ciphertext bytes {}, plaintext bytes {}, lanes per region {:?}, native run {exec_time:?}, \
             hiding proof {} B, prove {prove_time:?}, verify {:?}",
            records.len(),
            records.iter().map(|r| r.len() - 21).sum::<usize>(),
            run.stream.len(),
            run.execution.activation_counts,
            bytes.len(),
            t.elapsed()
        );
    }
}

/// The client's direction of a session: the example request (`RequestRegions.ReqExample`) in two
/// records, no `close_notify`.
fn request_side() -> ([u8; 32], Vec<Vec<u8>>) {
    let secret: [u8; 32] = core::array::from_fn(|i| (11 * i + 5) as u8);
    let mut s = Sealer::new(secret);
    let (a, b) = REQUEST_EXAMPLE_BYTES.split_at(200);
    (secret, vec![s.seal(a, 23, 3), s.seal(b, 23, 0)])
}

#[test]
fn one_call_opens_both_directions_and_checks_the_request_in_one_hiding_proof() {
    let prog = call_program().unwrap();
    let (req_secret, req_records) = request_side();
    let (resp_secret, resp_records, body) = session();
    let blocks = layout_blocks(REQUEST_EXAMPLE_LAYOUT).unwrap();
    let text_salt: [u8; 32] = core::array::from_fn(|i| (13 * i + 1) as u8);
    let t = Instant::now();
    let run = execute_call(
        &prog,
        CallSide { secret: &req_secret, records: &req_records },
        CallSide { secret: &resp_secret, records: &resp_records },
        &blocks,
        &run_salts(REQUEST_EXAMPLE_SALTS).unwrap(),
        ResponseKind::ModelApi { text_salt },
    )
    .unwrap();
    let exec_time = t.elapsed();
    assert_eq!(run.execution.statement.outcome, SemOutcome::Ok);
    assert_eq!(run.request, REQUEST_EXAMPLE_BYTES);
    assert_eq!(run.response, body);
    // The response's reveals: the model and the stop reason shown, the answer's escaped text committed.
    let reveals = run.shape.model_api().expect("a model API's response");
    assert_eq!((reveals.model.as_slice(), reveals.stop.as_slice()), (&b"\"m\""[..], &b"\"end_turn\""[..]));
    assert_eq!(reveals.text_commitment, value_commitment(&text_salt, "été, \\\"later\\\"".as_bytes()));
    let cats = secret_commitment(Direction::Request, &req_secret);
    let sats = secret_commitment(Direction::Response, &resp_secret);
    check_call_statement(&prog, &run.execution.statement, (&cats, &req_records), (&sats, &resp_records), &blocks, &run.shape).unwrap();
    // Another template's layout, the secrets' commitments swapped, another stop reason, the
    // answer's commitment under another salt or another shape is not this statement.
    let mut other = blocks.clone();
    other[0][1] += 1;
    let check = |blocks: &[[u64; 4]], cats: &[u8; 32], sats: &[u8; 32], shape: &RespShape| {
        check_call_statement(&prog, &run.execution.statement, (cats, &req_records), (sats, &resp_records), blocks, shape)
    };
    assert!(check(&other, &cats, &sats, &run.shape).is_err());
    assert!(check(&blocks, &sats, &cats, &run.shape).is_err());
    let stop = CallReveals { stop: b"\"max_tokens\"".to_vec(), ..reveals.clone() };
    assert!(check(&blocks, &cats, &sats, &RespShape::ModelApi(stop)).is_err());
    let salted = CallReveals { text_commitment: value_commitment(&[0; 32], "été, \\\"later\\\"".as_bytes()), ..reveals.clone() };
    assert!(check(&blocks, &cats, &sats, &RespShape::ModelApi(salted)).is_err());
    assert!(check(&blocks, &cats, &sats, &RespShape::Json(vec![])).is_err());

    let t = Instant::now();
    let proof = prog
        .prove(&run.execution, &SemProveOptions::with_fixed_seed_for_testing(SemHidingPolicy::new(PROFILE, dsig_binfield::Destination::Offchain), [0x62; 32]))
        .unwrap();
    let prove_time = t.elapsed();
    let bytes = proof.to_bytes();
    let t = Instant::now();
    prog.verify(&run.execution.statement, &proof, &SemHidingPolicy::new(PROFILE, dsig_binfield::Destination::Offchain)).unwrap();
    println!(
        "one call: request {} B in {} records, response {} B in {} records, lanes per region {:?}, native run {exec_time:?}, \
         hiding proof {} B, prove {prove_time:?}, verify {:?}",
        run.request.len(),
        req_records.len(),
        run.response.len(),
        resp_records.len(),
        run.execution.activation_counts,
        bytes.len(),
        t.elapsed()
    );
}

/// A tool's answer: one JSON document, pretty-printed with the line feeds, carriage returns and
/// tabs RFC 8259 allows between tokens and an escape the lexer rewrites.
const TOOL_DOC: &str = "{\r\n\t\"id\": \"note-7\",\n  \"saved\": true,\n  \"tags\": [ \"a\", \"\\u00e9\" ],\n  \"size\": 1024\n}\n";

/// The salt the JSON-body call's committed reveal is committed under.
const SIZE_SALT: [u8; 32] = [0x3c; 32];

/// The response direction carrying `http` in uneven records, then `close_notify`.
fn sealed_response(http: &[u8]) -> ([u8; 32], Vec<Vec<u8>>) {
    let secret: [u8; 32] = core::array::from_fn(|i| (5 * i + 9) as u8);
    let mut s = Sealer::new(secret);
    let (x, y) = http.split_at(61);
    (secret, vec![s.seal(x, 23, 0), s.seal(y, 23, 3), s.seal(&[1, 0], 21, 0)])
}

/// A tool's answer in a chunked response.
fn json_session() -> ([u8; 32], Vec<Vec<u8>>, Vec<u8>) {
    let (a, b) = TOOL_DOC.split_at(19);
    let mut http = b"HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nTransfer-Encoding: chunked\r\n\r\n".to_vec();
    for part in [a, b] {
        http.extend_from_slice(format!("{:x}\r\n{part}\r\n", part.len()).as_bytes());
    }
    http.extend_from_slice(b"0\r\n\r\n");
    let (secret, records) = sealed_response(&http);
    (secret, records, http)
}

/// A tool's answer framed by a `Content-Length` header line whose value is `length`.
fn json_length_session(length: &str) -> ([u8; 32], Vec<Vec<u8>>, Vec<u8>) {
    let mut http = format!("HTTP/1.1 200 OK\r\ncontent-type: application/json\r\nContent-Length: {length}\r\nX-Id: 7\r\n\r\n").into_bytes();
    http.extend_from_slice(TOOL_DOC.as_bytes());
    let (secret, records) = sealed_response(&http);
    (secret, records, http)
}

#[test]
fn a_json_body_call_is_checked_in_one_hiding_proof_under_its_shape() {
    // Its reveals: the note's id and the second tag shown, its size committed.
    let prog = call_program().unwrap();
    let (req_secret, req_records) = request_side();
    let (resp_secret, resp_records, http) = json_session();
    let blocks = layout_blocks(REQUEST_EXAMPLE_LAYOUT).unwrap();
    let t = Instant::now();
    let run = execute_call(
        &prog,
        CallSide { secret: &req_secret, records: &req_records },
        CallSide { secret: &resp_secret, records: &resp_records },
        &blocks,
        &run_salts(REQUEST_EXAMPLE_SALTS).unwrap(),
        ResponseKind::Json(vec![
            JsonRevealSpec::Shown(vec![PathSeg::Key(b"id".to_vec())]),
            JsonRevealSpec::Shown(vec![PathSeg::Key(b"tags".to_vec()), PathSeg::Idx(1)]),
            JsonRevealSpec::Committed(vec![PathSeg::Key(b"size".to_vec())], SIZE_SALT),
        ]),
    )
    .unwrap();
    let exec_time = t.elapsed();
    assert_eq!(run.execution.statement.outcome, SemOutcome::Ok);
    assert_eq!(run.response, http);
    let shown = |path: Vec<PathSeg>, value: &[u8]| JsonReveal::Shown { path, value: value.to_vec() };
    let told = vec![
        shown(vec![PathSeg::Key(b"id".to_vec())], b"\"note-7\""),
        shown(vec![PathSeg::Key(b"tags".to_vec()), PathSeg::Idx(1)], "\"\u{e9}\"".as_bytes()),
        JsonReveal::Committed { path: vec![PathSeg::Key(b"size".to_vec())], commitment: value_commitment(&SIZE_SALT, b"1024") },
    ];
    assert_eq!(run.shape, RespShape::Json(told.clone()), "the reveals are the document's values at their paths");
    let cats = secret_commitment(Direction::Request, &req_secret);
    let sats = secret_commitment(Direction::Response, &resp_secret);
    let check = |shape: &RespShape| {
        check_call_statement(&prog, &run.execution.statement, (&cats, &req_records), (&sats, &resp_records), &blocks, shape)
    };
    check(&RespShape::Json(told.clone())).unwrap();
    // Another value at a path, another path, or fewer reveals is not this call's statement.
    let mut other = told.clone();
    other[0] = shown(vec![PathSeg::Key(b"id".to_vec())], b"\"note-8\"");
    assert!(check(&RespShape::Json(other)).is_err());
    let mut other = told.clone();
    other[1] = shown(vec![PathSeg::Key(b"tags".to_vec()), PathSeg::Idx(0)], "\"\u{e9}\"".as_bytes());
    assert!(check(&RespShape::Json(other)).is_err());
    assert!(check(&RespShape::Json(told[..2].to_vec())).is_err());
    // A model API's shape, whatever it reveals, is not this call's statement.
    let model = CallReveals { model: b"\"m\"".to_vec(), stop: b"\"end_turn\"".to_vec(), text_commitment: [0; 32] };
    assert!(check(&RespShape::ModelApi(model)).is_err());

    let t = Instant::now();
    let proof = prog
        .prove(&run.execution, &SemProveOptions::with_fixed_seed_for_testing(SemHidingPolicy::new(PROFILE, dsig_binfield::Destination::Offchain), [0x63; 32]))
        .unwrap();
    let prove_time = t.elapsed();
    let bytes = proof.to_bytes();
    let t = Instant::now();
    prog.verify(&run.execution.statement, &proof, &SemHidingPolicy::new(PROFILE, dsig_binfield::Destination::Offchain)).unwrap();
    println!(
        "one JSON-body call: response {} B in {} records, lanes per region {:?}, native run {exec_time:?}, hiding proof {} B, \
         prove {prove_time:?}, verify {:?}",
        run.response.len(),
        resp_records.len(),
        run.execution.activation_counts,
        bytes.len(),
        t.elapsed()
    );
}

/// A JSON body framed by `Content-Length` runs `shape_json_cl`, with the JSON shape's root: the
/// statement checks under `RespShape::Json`, and one hiding proof of it verifies. A length that is
/// not the body's, or not in canonical decimal form, leaves the run without outcome `Ok`.
#[test]
fn a_content_length_body_call_is_checked_under_the_json_shape() {
    let prog = call_program().unwrap();
    let (req_secret, req_records) = request_side();
    let blocks = layout_blocks(REQUEST_EXAMPLE_LAYOUT).unwrap();
    let salts = run_salts(REQUEST_EXAMPLE_SALTS).unwrap();
    let run_with = |length: &str| {
        let (resp_secret, resp_records, http) = json_length_session(length);
        let run = execute_call(
            &prog,
            CallSide { secret: &req_secret, records: &req_records },
            CallSide { secret: &resp_secret, records: &resp_records },
            &blocks,
            &salts,
            ResponseKind::Json(vec![]),
        );
        (resp_secret, resp_records, http, run)
    };
    let n = TOOL_DOC.len();
    for length in [format!("{}", n + 1), format!("{}", n - 1), format!("0{n}"), String::new()] {
        let (.., run) = run_with(&length);
        if let Ok(run) = run {
            assert_ne!(run.execution.statement.outcome, SemOutcome::Ok, "Content-Length: {length:?}");
        }
    }
    let (resp_secret, resp_records, http, run) = run_with(&format!("{n}"));
    let run = run.unwrap();
    assert_eq!(run.execution.statement.outcome, SemOutcome::Ok);
    assert_eq!(run.response, http);
    assert_eq!(run.shape, RespShape::Json(vec![]));
    let cats = secret_commitment(Direction::Request, &req_secret);
    let sats = secret_commitment(Direction::Response, &resp_secret);
    check_call_statement(&prog, &run.execution.statement, (&cats, &req_records), (&sats, &resp_records), &blocks, &RespShape::Json(vec![]))
        .unwrap();
    let proof = prog
        .prove(&run.execution, &SemProveOptions::with_fixed_seed_for_testing(SemHidingPolicy::new(PROFILE, dsig_binfield::Destination::Offchain), [0x64; 32]))
        .unwrap();
    prog.verify(&run.execution.statement, &proof, &SemHidingPolicy::new(PROFILE, dsig_binfield::Destination::Offchain)).unwrap();
    println!(
        "one Content-Length JSON-body call: response {} B, lanes per region {:?}, hiding proof {} B",
        run.response.len(),
        run.execution.activation_counts,
        proof.to_bytes().len()
    );
}

#[test]
fn agent_fulfil_needs_the_quorum_and_the_witnessed_answer() {
    use panzk_zktls::pqtlsn_receipt::{self as tls, pqtlsn_wire::statement::{Statement, Release}};
    use panzk_zkvm::solana_squared::agent::{Agent, Ask, Beacon, Due, Host, Move, Receipt, Terms, Way, call};
    let (me, keeper, ask) = ([3; 50], [7; 50], Ask { episode: 4, place: 1 });
    // Sign with test seats so the statement binds this exact agent, keeper
    // and episode. The unmodified production wire fixtures have separate tests.
    let keys: Vec<_> = (41..44).map(|n| tls::seat_key_pair(&[n; 32])).collect();
    let mut st = verify_receipt(RECEIPT, &pins()).unwrap().statement;
    let notary = call::Notary {
        pins: keys.iter().map(|(k, _)| tls::seat_key_digest(k)).collect(), threshold: 2, server_id: st.core.server_id,
        group: st.core.group, template: st.core.template,
    };
    st.seats = 3;
    st.threshold = 2;
    st.core.seat_keys = tls::seat_pins_digest(&notary.pins);
    let blocks = layout_blocks(REQUEST_EXAMPLE_LAYOUT).unwrap();
    let path = vec![PathSeg::Key(b"size".to_vec())];
    let call = call::Call::new(notary, &blocks, path).unwrap();
    assert_eq!(call::Call::from_bytes(&call.to_bytes()).unwrap(), call);
    let made = call::context(&me, &ask, &call.digest(), &keeper);
    let (q, q_records) = request_side();
    let (r, r_records, _) = json_session();
    let request = || CallSide { secret: &q, records: &q_records };
    let response = || CallSide { secret: &r, records: &r_records };
    st.core.context = made;
    st.core.req_commit = tls::request_commitment(&st.core.sid, &q_records).unwrap();
    st.core.sats_commit = secret_commitment(Direction::Response, &r);
    st.core.cats_commit = secret_commitment(Direction::Request, &q);
    st.release = Release::Relayed { resp_commit: tls::response_commitment(&st.core.sid, &r_records).unwrap() };
    let signed = Statement::Shared(st).to_bytes();
    let signatures = [0, 2].map(|i| tls::seat_sign(i, &keys[i].0, &keys[i].1, signed.as_bytes()).unwrap());
    let salts = run_salts(REQUEST_EXAMPLE_SALTS).unwrap();
    let prove = |s: &[tls::SeatSignature]| call.prove(made, signed.as_bytes(), s, request(), response(), &blocks, &salts, [73; 32]);
    assert!(prove(&signatures[..1]).is_err());
    let proof = prove(&signatures).unwrap();
    println!("pqtlsn and WitnessedCall receipt {} bytes", proof.len());
    let shown = call.with(&ask, &keeper, &proof);
    assert!(!shown.windows(q.len()).any(|s| s == q));
    assert!(!shown.windows(REQUEST_EXAMPLE_BYTES.len()).any(|s| s == REQUEST_EXAMPLE_BYTES));
    let t = Terms {
        least: 5000, reserve: 0, epoch_cap: 500_000, epoch_slots: 100, bounty: 10_000, room: 8, words: 8, lapse: 50, delay: 20,
        asset_caps: vec![], soon_vks: vec![], asks: None, beacon: Beacon { depth: 6, roots: vec![[1, 2, 3, 4]] },
    };
    let due = Due { to: call.digest(), lamports: 50_000, way: Way::Call(ask), last: 90 };
    let before = Agent { episode: 5, dues: vec![due], ..Agent::default() };
    let fulfil = Move::Fulfil { keeper, receipt: Receipt(shown.clone()) };
    let host = Host::default();
    let leg = panzk_zkvm::solana_squared::agent::AgentLeg {
        terms: t.clone(), before: before.clone(), action: fulfil.clone(), number: 7, receiver: None,
    };
    let wire = leg.to_bytes();
    assert!(wire.len() <= 1 << 20);
    let recovered = panzk_zkvm::solana_squared::agent::AgentLeg::from_bytes(&wire).unwrap();
    assert_eq!(leg, recovered);
    let (after, gain) = before.step(&t, &me, 7, &host, &recovered.action).unwrap();
    assert_eq!((gain, after.dues.len()), (-45_000, 0));
    assert_eq!(after.inbox[0].words, call::answer_words(b"1024"));
    assert!(after.step(&t, &me, 7, &host, &fulfil).is_err());
    let stale = Move::Fulfil { keeper, receipt: Receipt(call.with(&ask, &keeper, &proof[..40])) };
    assert!(after.step(&t, &me, 7, &host, &stale).unwrap_err().contains("no payment waits"));
    assert!(call::answered(&[5; 50], &shown).is_err());
    assert!(call::answered(&me, &call.with(&Ask { place: 0, ..ask }, &keeper, &proof)).is_err());
    assert!(call::answered(&me, &call.with(&ask, &[9; 50], &proof)).is_err());
    for pos in [8, 40, 90, 134, 198, 230, 262, 395, 427, 459, 499, proof.len() - 5] {
        let mut changed = proof.clone();
        changed[pos] ^= 1;
        assert!(call.read(&changed).is_err(), "accepted mutation at {pos}");
    }
    assert!(call.read(&proof[..176]).is_err());
    assert!(call.read(RECEIPT).is_err());
    // Non-relayed statement kinds (2 = Deferred, 3 = Resumed, 4 = Sealed) must be refused by Notary::check
    // before any VM execution.
    for kind in [2u8, 3, 4] {
        let mut wrong_kind = signed.as_bytes().to_vec();
        wrong_kind[17] = kind;
        assert!(call.prove(made, &wrong_kind, &signatures, request(), response(), &blocks, &salts, [73; 32]).is_err(),
            "accepted non-relayed statement kind {kind}");
    }
}
