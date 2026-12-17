//! The response check of a witnessed call (`witnessed_text::response_stream_program`, Lean
//! `PanZk.WitnessedCall.Resp.Stream.book`) run on the notarized fixture call's response: the
//! plaintext the receipt's records open to (status line, headers, chunks, the event stream inside
//! them), laid out by `panzk_zkvm::witnessed_response`, checked and proved in one hiding proof.
//! Lean `Stream.book_sound` says what an `Ok` run establishes: the plaintext is one HTTP/1.1
//! response `readResponse` reads with status 200, and the reveals hold of its body's events.

use std::time::Instant;

use dsig_binfield::BinZkProfile;
use panzk_zktls::pqtlsn_receipt::verify_receipt;
use panzk_zkvm::sem_vm::{SemHidingPolicy, SemOutcome, SemProveOptions};
use panzk_zkvm::witnessed_response::{ResponseReveal, Revealed, response_arena, value_commitment};
use panzk_zkvm::witnessed_text::response_stream_program;

const RECEIPT: &[u8] = include_bytes!("../../panzk-zktls/tests/fixtures/pqtlsn/witnessed-call.pqtlsn");
const PINS: &str = include_str!("../../panzk-zktls/tests/fixtures/pqtlsn/witnessed-call.pins.hex");

/// The book's table regions: the string automaton's and the second automaton's.
const TABLES: (u64, u64) = (3, 4);
const FUEL: u64 = 1 << 40;

fn pins() -> Vec<[u8; 32]> {
    PINS.lines()
        .map(str::trim)
        .filter(|l| !l.is_empty())
        .map(|l| core::array::from_fn(|i| u8::from_str_radix(&l[2 * i..2 * i + 2], 16).unwrap()))
        .collect()
}

/// The fixture's response plaintext, opened from the receipt's records.
fn plaintext() -> Vec<u8> {
    let v = verify_receipt(RECEIPT, &pins()).expect("the fixture verifies under its pinned seats");
    v.response.expect("the receipt discloses the response").plaintext
}

fn reveals(salt: [u8; 32]) -> Vec<ResponseReveal<'static>> {
    vec![
        ResponseReveal::First(vec![b"message", b"model"]),
        ResponseReveal::First(vec![b"delta", b"stop_reason"]),
        ResponseReveal::Text(vec![b"delta", b"text"], salt),
    ]
}

#[test]
fn the_fixture_response_body_is_checked_and_its_reveals_proved_in_one_hiding_proof() {
    let prog = response_stream_program().unwrap();
    let http = plaintext();
    let salt: [u8; 32] = core::array::from_fn(|i| (13 * i + 1) as u8);
    let ra = response_arena(&prog, TABLES, &http, &reveals(salt)).unwrap();
    assert_eq!(ra.revealed[0], Revealed::Shown(b"\"claude-opus-4-5\"".to_vec()));
    assert_eq!(ra.revealed[1], Revealed::Shown(b"\"end_turn\"".to_vec()));
    let Revealed::Committed { escaped, commitment } = &ra.revealed[2] else { panic!("the third reveal is committed") };
    assert!(escaped.starts_with(b"Summary of the attached report:\\n\\n**Findings**\\n"));
    assert!(std::str::from_utf8(escaped).unwrap().contains("Café sales in Zürich"));
    assert_eq!(*commitment, value_commitment(&salt, escaped));

    let t = Instant::now();
    let e = prog.execute(0, ra.ra, ra.pub_cell, FUEL, [0; 4], ra.arena.clone()).unwrap();
    let exec_time = t.elapsed();
    assert_eq!(e.statement.outcome, SemOutcome::Ok);

    let policy = SemHidingPolicy::new(BinZkProfile::Standard128);
    let t = Instant::now();
    let proof = prog.prove(&e, &SemProveOptions::with_fixed_seed_for_testing(policy, [0x63; 32])).unwrap();
    let prove_time = t.elapsed();
    let t = Instant::now();
    prog.verify(&e.statement, &proof, &SemHidingPolicy::new(BinZkProfile::Standard128)).unwrap();
    println!(
        "response {} B, body {} B, {} events, lanes per region {:?}, native run {exec_time:?}, hiding proof {} B, prove {prove_time:?}, verify {:?}",
        http.len(),
        ra.body.len(),
        e.activation_counts[15],
        e.activation_counts,
        proof.to_bytes().len(),
        t.elapsed()
    );
}

/// A shown value other than the response's, or commitment words under another salt, make the run
/// trap: the public cells are what the response has.
#[test]
fn public_cells_other_than_the_responses_trap() {
    let prog = response_stream_program().unwrap();
    let http = plaintext();
    let salt = [7u8; 32];
    let ra = response_arena(&prog, TABLES, &http, &reveals(salt)).unwrap();
    let run = |arena: Vec<u64>| prog.execute(0, ra.ra, ra.pub_cell, FUEL, [0; 4], arena).unwrap().statement.outcome;
    assert_eq!(run(ra.arena.clone()), SemOutcome::Ok);

    // the model's shown bytes, one byte changed
    let mut a = ra.arena.clone();
    let pv = a[2 * ra.pub_cell as usize] as usize;
    a[2 * pv] ^= 1 << 16;
    assert_eq!(run(a), SemOutcome::Trap);

    // the commitment of the same text under another salt
    let other = response_arena(&prog, TABLES, &http, &reveals([8u8; 32])).unwrap();
    let Revealed::Committed { commitment, .. } = &other.revealed[2] else { unreachable!() };
    let mut a = ra.arena.clone();
    let cw = a[2 * (ra.pub_cell as usize + 2)] as usize;
    a[2 * cw] = u64::from_le_bytes(commitment[..8].try_into().unwrap());
    assert_eq!(run(a), SemOutcome::Trap);

    // a plaintext whose status is not 200: the same bytes with `300` in the status line
    let mut a = ra.arena.clone();
    let pt = a[2 * ra.ra as usize] as usize;
    a[2 * pt + 1] ^= 1 << 8; // byte 9 of the plaintext, the status code's first digit
    assert_eq!(run(a), SemOutcome::Trap);
}
