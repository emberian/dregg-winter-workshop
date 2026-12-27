// SPDX-License-Identifier: AGPL-3.0-or-later
//! Exercise the emitted verifier directly with raw (including dishonest) advice.
use panzk_zktls::pqtlsn_receipt::{self as tls, NotarizedFact, SeatSignature, seat_key_digest};
use panzk_zkvm::mldsa_book::quorum::{execute, expected, program};
use panzk_zkvm::sem_vm::SemOutcome;
use panzk_zkvm::witnessed_call::FUEL;

fn fixture() -> (Vec<[u8; 32]>, Vec<u8>, Vec<SeatSignature>) {
    let bytes = include_bytes!("../../panzk-zktls/tests/fixtures/pqtlsn/zktls-oracle-quote.pqtlsn");
    let pins = include_str!("../../panzk-zktls/tests/fixtures/pqtlsn/zktls-oracle-quote.pins.hex")
        .lines().map(|s| core::array::from_fn(|i| u8::from_str_radix(&s[2*i..2*i+2], 16).unwrap())).collect::<Vec<_>>();
    let v = tls::verify_receipt(bytes, &pins).unwrap();
    tls::verify_chain(&v, &[include_bytes!("../../panzk-zktls/tests/fixtures/pqtlsn/zktls-oracle-quote.root.der").to_vec()]).unwrap();
    let fact = NotarizedFact::of(&v);
    (pins, v.statement_bytes, fact.signatures)
}

#[test]
fn relayed_quorum_requires_two_distinct_signatures_on_the_same_response() {
    let (pins, statement, mut sigs) = fixture();
    assert_eq!(pins.len(), 3);
    sigs.truncate(2);
    let valid = execute(&pins, 2, &statement, &sigs).unwrap();
    let s = &valid.statement;
    eprintln!("seats {:?}, activations {:?}", sigs.iter().map(|s| s.seat).collect::<Vec<_>>(), valid.activation_counts);
    assert_eq!(*s, expected(&pins, 2, &statement, s.ret0, s.fuel_out).unwrap());
    assert!(expected(&pins, 1, &statement, 0, 0).is_err());
    for kind in [2, 3, 4] {
        let mut changed = statement.clone();
        changed[17] = kind;
        assert!(expected(&pins, 2, &changed, 0, 0).is_err());
    }
    let mut swapped = pins.clone();
    swapped.swap(0, 1);
    assert!(expected(&swapped, 2, &statement, 0, 0).is_err());

    // Feed dishonest advice directly to the VM. No calls to the native
    // receipt decoder, ML-DSA verifier or the agent's acceptance code.
    let verifier = program().unwrap();
    let raw = &valid.arena_words;
    let refuses = |w: Vec<u64>| {
        let run = verifier.execute(0, 3, 2, FUEL, [0; 4], w).unwrap();
        assert_eq!(run.statement.outcome, SemOutcome::Trap);
    };
    let [a, b] = [sigs[0].seat, sigs[1].seat].map(|seat| 2 * (162 + seat));
    let mut missing = raw.to_vec();
    missing[b] = 0;
    refuses(missing);
    let mut repeated = raw.to_vec();
    repeated[b + 1] = repeated[a + 1];
    refuses(repeated);
    let mut changed = raw.to_vec();
    changed[2 * 128 + 50] ^= 1; // last eight bytes of resp_commit
    refuses(changed);
    let mut forged = sigs;
    forged[0].signature[0] ^= 1;
    assert!(execute(&pins, 2, &statement, &forged).is_err());
}

#[test]
fn one_book_authenticates_records_and_extracts_the_pinned_json_path() {
    use panzk_zkvm::witnessed_call::{CallSide, notarized};
    use panzk_zkvm::witnessed_response::PathSeg;
    let (pins, statement, sigs) = fixture();
    let bytes = include_bytes!("../../panzk-zktls/tests/fixtures/pqtlsn/zktls-oracle-quote.pqtlsn");
    let v = tls::verify_receipt(bytes, &pins).unwrap();
    let (_, w) = tls::witness(&v).unwrap();
    // Only the public pqtlsn template supplies literals. The credential
    // and body value in this fixture occupy two hidden, typed runs.
    let [template] = &v.requests[..] else { panic!("one quote request") };
    let [credential, side] = &template.private[..] else { panic!("two private runs") };
    let mut blocks = vec![[u64::from_le_bytes(*b"wc/req/1"), template.text.len() as u64, 0, 2]];
    for (i, part) in template.text.chunks(16).enumerate() {
        let mut b = [0; 16];
        let mut mask = 0;
        for (j, &x) in part.iter().enumerate() {
            if !template.private.iter().any(|range| range.contains(&(16 * i + j))) {
                b[j] = x;
                mask |= 1 << j;
            }
        }
        if mask != 0 {
            blocks.push([i as u64, u64::from_le_bytes(b[..8].try_into().unwrap()), u64::from_le_bytes(b[8..].try_into().unwrap()), mask]);
        }
    }
    blocks[0][2] = blocks.len() as u64 - 1;
    for (run, class) in [(credential, 14), (side, 0)] {
        blocks.extend([[run.start as u64, run.len() as u64, class, 0], [0; 4]]);
    }
    let path = vec![PathSeg::Key(b"quote".to_vec()), PathSeg::Key(b"price_e6".to_vec())];
    let prog = notarized::program().unwrap();
    let (exec, _, value) = notarized::execute(&prog, &pins, 2, &statement, &sigs[..2],
        CallSide { secret: &w.cats, records: &w.request_records },
        CallSide { secret: &w.sats, records: &w.response_records },
        &blocks, &[], path).unwrap();
    assert_eq!(value, b"187420000");
    // The quorum is still valid. Only the private envelope is changed.
    // Both directions must fail before the call_body is reached.
    for side in [0, 1] {
        let mut raw = exec.arena_words.clone();
        let dir = raw[2 * 8192 + side] as usize;
        let record = raw[2 * (dir + 7)] as usize;
        raw[2 * (record + 1)] ^= 1;
        let result = prog.execute(75, 3, 2, FUEL, [0; 4], raw).unwrap();
        assert_eq!(result.statement.outcome, SemOutcome::Trap);
        assert_eq!(result.activation_counts[73], 2, "the signatures were accepted");
        assert_eq!(result.activation_counts[43], 0, "the Merkle check precedes the AEAD check");
    }
}

#[test]
fn every_supported_quorum_including_two_block_pin_hash() {
    use tls::pqtlsn_wire::statement::Statement;
    let (_, statement, _) = fixture();
    let mut st = tls::read_shared_statement(&statement).unwrap();
    let keys: Vec<_> = (1..=4).map(|b| tls::seat_key_pair(&[b; 32])).collect();
    let all: Vec<_> = keys.iter().map(|(pk, _)| seat_key_digest(pk)).collect();
    for n in 1..=4 {
        let pins = &all[..n];
        st.seats = n as u8;
        st.binding = n as u8;
        st.core.seat_keys = tls::seat_pins_digest(pins);
        for t in 0..=n+1 {
            st.threshold = t as u8;
            let signed = Statement::Shared(st).to_bytes();
            let msg = signed.as_bytes();
            if 2*t <= n || t > n {
                assert!(expected(pins, t as u8, msg, 0, 0).is_err());
                continue;
            }
            // In reverse order and without seat zero for non-unanimous policies.
            let sigs: Vec<_> = (n-t..n).rev().map(|i| tls::seat_sign(i, &keys[i].0, &keys[i].1, msg).unwrap()).collect();
            let valid = execute(pins, t as u8, msg, &sigs).unwrap();
            assert_eq!(valid.activation_counts[16], t);
        }
    }
}

#[test]
fn notarized_book_enforces_tls_wire_length_and_boundary_ct_cells() {
    use panzk_zktls::aead::chacha20_poly1305_encrypt;
    use panzk_zktls::key_schedule::{record_nonce, traffic_key_and_iv};
    use panzk_zktls::pqtlsn_receipt::pqtlsn_wire::statement::{Release, Statement};
    use panzk_zkvm::witnessed_call::{CallSide, Direction, notarized, secret_commitment};
    use panzk_zkvm::witnessed_response::PathSeg;

    let (_, statement, _) = fixture();
    let base_st = tls::read_shared_statement(&statement).unwrap();
    let keys: Vec<_> = (11..14).map(|b| tls::seat_key_pair(&[b; 32])).collect();
    let pins: Vec<_> = keys.iter().map(|(pk, _)| tls::seat_key_digest(pk)).collect();
    let prog = notarized::program().unwrap();

    // Exercise ciphertext lengths 1, 16, 17, 63, 64, 65 across multiple TLS records
    // to check ct_cells four-cell-per-64-byte padding, tag pointers, next pointers, and delimiters.
    let q_secret = [0x31u8; 32];
    let r_secret = [0x52u8; 32];
    let (qk, qiv) = traffic_key_and_iv(&q_secret);
    let (rk, riv) = traffic_key_and_iv(&r_secret);

    let seal_records = |key: &[u8; 32], iv: &[u8; 12], pieces: &[(&[u8], u8)]| -> Vec<Vec<u8>> {
        pieces.iter().enumerate().map(|(seq, (body, content_type))| {
            let mut inner = body.to_vec();
            inner.push(*content_type);
            let total_len = (inner.len() + 16) as u16;
            let hdr = [23u8, 3, 3, (total_len >> 8) as u8, total_len as u8];
            let (ct, tag) = chacha20_poly1305_encrypt(key, &record_nonce(iv, seq as u64), &hdr, &inner);
            [&hdr[..], &ct[..], &tag[..]].concat()
        }).collect()
    };

    // Request plaintext split into records whose ciphertext lengths hit 1, 16, 17, 63, 64, 65
    // (remember inner plaintext adds 1 content-type byte, so body lengths 0, 15, 16, 62, 63, 64 -> 220 bytes + tail).
    let req_text = b"GET /v1/p HTTP/1.1\r\nHost: api.example\r\nX-Pad: aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa\r\n\r\n";
    let mut off = 0usize;
    let mut req_parts: Vec<(&[u8], u8)> = Vec::new();
    for inner_len in [1usize, 16, 17, 63, 64, 65] {
        let body_len = inner_len - 1;
        req_parts.push((&req_text[off..off + body_len], 23));
        off += body_len;
    }
    req_parts.push((&req_text[off..], 23));
    req_parts.push((&[1u8, 0u8], 21)); // close_notify
    let q_records = seal_records(&qk, &qiv, &req_parts);

    // Response plaintext with Content-Length and JSON body {"size":1024}
    let resp_body = br#"{"size":1024}"#;
    let resp_full = format!(
        "HTTP/1.1 200 OK\r\nContent-Length: {}\r\n\r\n{}",
        resp_body.len(),
        std::str::from_utf8(resp_body).unwrap()
    );
    let resp_bytes = resp_full.as_bytes();
    let r_records = seal_records(
        &rk,
        &riv,
        &[
            (&resp_bytes[..15], 23),  // ct_len = 16
            (&resp_bytes[15..31], 23), // ct_len = 17
            (&resp_bytes[31..], 23),
            (&[1u8, 0u8], 21), // close_notify
        ],
    );

    // Public-only layout blocks matching req_text exactly.
    let mut blocks = vec![[u64::from_le_bytes(*b"wc/req/1"), req_text.len() as u64, 0, 0]];
    for (i, part) in req_text.chunks(16).enumerate() {
        let mut b = [0u8; 16];
        b[..part.len()].copy_from_slice(part);
        let mask = (1u64 << part.len()) - 1;
        blocks.push([
            i as u64,
            u64::from_le_bytes(b[..8].try_into().unwrap()),
            u64::from_le_bytes(b[8..].try_into().unwrap()),
            mask,
        ]);
    }
    blocks[0][2] = blocks.len() as u64 - 1;

    let mut st = base_st;
    st.seats = 3;
    st.threshold = 2;
    st.core.seat_keys = tls::seat_pins_digest(&pins);
    st.core.req_commit = tls::request_commitment(&st.core.sid, &q_records).unwrap();
    st.core.cats_commit = secret_commitment(Direction::Request, &q_secret);
    st.core.sats_commit = secret_commitment(Direction::Response, &r_secret);
    st.release = Release::Relayed { resp_commit: tls::response_commitment(&st.core.sid, &r_records).unwrap() };
    let signed = Statement::Shared(st).to_bytes();
    let sigs = [0, 2].map(|i| tls::seat_sign(i, &keys[i].0, &keys[i].1, signed.as_bytes()).unwrap());
    let (exec, _, val) = notarized::execute(
        &prog,
        &pins,
        2,
        signed.as_bytes(),
        &sigs,
        CallSide { secret: &q_secret, records: &q_records },
        CallSide { secret: &r_secret, records: &r_records },
        &blocks,
        &[],
        vec![PathSeg::Key(b"size".to_vec())],
    ).unwrap();
    assert_eq!(val, b"1024");

    // Raw-advice TLS wire-length mismatch: mutate header length byte on first response record
    // while keeping ctLen unchanged; must trap.
    let mut bad_hdr = exec.arena_words.clone();
    let resp_dir = bad_hdr[2 * 8192] as usize;
    let first_rec = bad_hdr[2 * (resp_dir + 7)] as usize;
    bad_hdr[2 * first_rec] ^= 1u64 << 32; // flip LSB of TLS header length field (bits 24..39)
    let res = prog.execute(75, 3, 2, FUEL, [0; 4], bad_hdr).unwrap();
    assert_eq!(res.statement.outcome, SemOutcome::Trap);
}
