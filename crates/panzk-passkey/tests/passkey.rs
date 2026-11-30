//! The passkey proof system on the vectors of `vectors/assertions.json` (written by
//! `panzk-passkey-vectors` from a software client and authenticator).
//!
//! Tests marked `#[ignore]` prove; run them on a build box with `--ignored`. The others build the
//! system and check tables against the wiring without proving.
//!
//! Every tooth is a table in which one thing is wrong, rejected by the real checks (the verifier
//! rejects the proof, or the honest prover refuses to write one for the unsatisfied relation) and
//! proved and accepted under checks with exactly that constraint group removed.

use std::collections::HashSet;

use panzk_passkey::artifacts;
use panzk_passkey::statement::{Assertion, Statement};
use dsig_twist::ColumnId;
use panzk_passkey::schedule::Event;
use panzk_passkey::statement::le_words;
use panzk_passkey::system::{CALL_JSON, CALL_P256, Checks, PasskeyError, Run, System};

const BASE: u64 = 1 << 20;

fn unhex(s: &str) -> Vec<u8> {
    (0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i + 2], 16).expect("hex")).collect()
}

fn arr32(s: &str) -> [u8; 32] {
    unhex(s).try_into().expect("32 bytes")
}

/// The statement and assertion of the named vector.
fn vector(name: &str) -> (Statement, Assertion) {
    let all: serde_json::Value = serde_json::from_str(include_str!("../vectors/assertions.json")).expect("json");
    let v = all.as_array().unwrap().iter().find(|v| v["name"] == name).unwrap_or_else(|| panic!("no vector {name}"));
    let (st, a) = (&v["statement"], &v["assertion"]);
    let s = |x: &serde_json::Value| x.as_str().expect("string").to_string();
    let cdj = unhex(&s(&a["client_data_json"]));
    let stmt = Statement {
        base: BASE,
        rp_id: s(&st["rp_id"]).into_bytes(),
        challenge: unhex(&s(&st["challenge"])),
        origin: s(&st["origin"]),
        stored_sign_count: st["stored_sign_count"].as_u64().unwrap() as u32,
        require_uv: st["require_uv"].as_bool().unwrap(),
        key_commitment: arr32(&s(&st["key_commitment"])),
        cdj_len: cdj.len(),
    };
    let assertion = Assertion {
        auth_data: unhex(&s(&a["authenticator_data"])),
        client_data_json: cdj,
        cose_key: unhex(&s(&a["credential_public_key"])),
        blind: arr32(&s(&a["blind"])),
        sig_r: arr32(&s(&a["sig_r"])),
        sig_s: arr32(&s(&a["sig_s"])),
    };
    (stmt, assertion)
}

/// The system for `stmt`, with the SHA-256 backend `PANZK_SHA_BACKEND` names (`fp`, the default,
/// or `xorand`) and the P-256 descriptor `PANZK_P256` names (`13`, the default, or `a`), so the
/// whole suite runs against any of them.
fn system(stmt: &Statement) -> System {
    let backend = match std::env::var("PANZK_SHA_BACKEND").as_deref() {
        Err(_) | Ok("fp") => panzk_passkey::sha::ShaBackend::Fp,
        Ok("xorand") => panzk_passkey::sha::ShaBackend::XorAnd,
        Ok(b) => panic!("unknown PANZK_SHA_BACKEND {b}"),
    };
    let p256 = match std::env::var("PANZK_P256").as_deref() {
        Err(_) | Ok("13") => panzk_passkey::ecdsa::Variant::Bits13,
        Ok("a") => panzk_passkey::ecdsa::Variant::A,
        Ok(v) => panic!("unknown PANZK_P256 {v}"),
    };
    artifacts::system_with_p256(stmt, backend, p256).expect("an emitted program for this shape")
}

fn seed(tag: u8) -> [u8; 32] {
    [tag; 32]
}

/// Prove `run`'s table under `checks` and verify it under `checks`; a prover error counts as a
/// rejection.
fn outcome(sys: &System, stmt: &Statement, run: &Run, checks: &Checks) -> Result<(), PasskeyError> {
    let words = sys.table(run)?;
    let (proof, _) = sys.prove_table(stmt, run, words, checks, seed(7))?;
    sys.verify_with(stmt, &proof, checks)
}

fn coprocessor(r: Result<(), PasskeyError>) -> &'static str {
    match r {
        Ok(()) => "accepted",
        Err(PasskeyError::Rejected { coprocessor, .. }) => coprocessor,
        // The prover may refuse an unsatisfiable witness instead of writing a proof the verifier
        // rejects; its error names the coprocessor.
        Err(PasskeyError::Prove(m)) => ["prog", "sha", "p256", "cdj", "ram", "wiring"]
            .into_iter()
            .find(|c| m.starts_with(&format!("{c}:")))
            .unwrap_or_else(|| panic!("prover error without a coprocessor: {m}")),
        Err(PasskeyError::Opening(_)) => "opening",
        Err(e) => panic!("unexpected {e:?}"),
    }
}

/// The checks without the constants on `positions`.
fn without_constants(mut checks: Checks, positions: &[usize]) -> Checks {
    let set: HashSet<usize> = positions.iter().copied().collect();
    checks.wiring.fixed.retain(|(p, _)| !set.contains(p));
    checks
}

/// The checks without the copies between a position of `a` and a position outside `keep`.
fn without_copies(mut checks: Checks, a: &[usize], keep: &[usize]) -> Checks {
    let a: HashSet<usize> = a.iter().copied().collect();
    let keep: HashSet<usize> = keep.iter().copied().collect();
    checks.wiring.equal.retain(|&(p, q)| !((a.contains(&p) && !keep.contains(&q)) || (a.contains(&q) && !keep.contains(&p))));
    checks
}

/// Positions of the 64 bits of word `word` of the program's input state.
fn input_word(sys: &System, word: usize) -> Vec<usize> {
    (0..64).map(|b| sys.input_bit(word, b)).collect()
}

#[test]
fn the_schedule_fits_the_statement() {
    for name in ["valid", "valid_chrome_member"] {
        let (stmt, _) = vector(name);
        let sys = system(&stmt);
        let sh = sys.schedule().shape;
        assert_eq!(sh.cdj_len, stmt.cdj_len);
        // Rust's §5.8.1.2 prefix has the length Lean's `limitedExpected` gave the program.
        assert_eq!(stmt.prefix().len(), sh.prefix_len);
    }
}

#[test]
fn honest_tables_satisfy_the_wiring() {
    for name in ["valid", "valid_uv_required", "valid_chrome_member"] {
        let (stmt, a) = vector(name);
        let sys = system(&stmt);
        let run = sys.run(&stmt, &a).expect("an honest run");
        assert!(sys.wiring_holds(&sys.checks(&stmt).unwrap(), &sys.table(&run).unwrap()), "{name}");
    }
}

/// Each vector the glue rejects has no table that satisfies the wiring with its own run: the
/// program's result is not 0.
#[test]
fn glue_rejections_violate_the_wiring() {
    for name in ["wrong_challenge", "up_clear", "uv_missing", "bs_without_be", "ed_without_extensions", "counter_replay", "wrong_blind"] {
        let (stmt, a) = vector(name);
        let sys = system(&stmt);
        let run = sys.run(&stmt, &a).expect("a run");
        assert!(!sys.wiring_holds(&sys.checks(&stmt).unwrap(), &sys.table(&run).unwrap()), "{name}");
        assert!(matches!(sys.prove(&stmt, &a, seed(1)), Err(PasskeyError::Witness(_))), "{name}");
    }
}

#[test]
#[ignore = "proves"]
fn honest_assertions_verify() {
    for name in ["valid", "valid_uv_required", "valid_chrome_member"] {
        let (stmt, a) = vector(name);
        let sys = system(&stmt);
        let (proof, t) = sys.prove(&stmt, &a, seed(2)).expect("proves");
        sys.verify(&stmt, &proof).expect("verifies");
        let (total, parts) = proof.byte_len();
        eprintln!("{name}: {total} bytes {parts:?}; {t:?}; gates {}", sys.gates());
    }
}

/// An honest proof does not verify for another statement of the same shape.
#[test]
#[ignore = "proves"]
fn proofs_are_bound_to_the_statement() {
    let (stmt, a) = vector("valid");
    let sys = system(&stmt);
    let (proof, _) = sys.prove(&stmt, &a, seed(3)).expect("proves");
    let mut other = stmt.clone();
    other.stored_sign_count += 1;
    assert!(sys.verify(&other, &proof).is_err());
    let mut other = stmt.clone();
    other.key_commitment[0] ^= 1;
    assert!(sys.verify(&other, &proof).is_err());
}

/// Wrong RP ID: the honest table of `valid` under a statement naming another RP. The 256 constant
/// bits of `SHA-256(rpId)` reject it; without them the glue compares against the table's own words.
#[test]
#[ignore = "proves"]
fn tooth_wrong_rp_id() {
    let (stmt, a) = vector("valid");
    let sys = system(&stmt);
    let run = sys.run(&stmt, &a).unwrap();
    let mut evil = stmt.clone();
    evil.rp_id = b"evil.example".to_vec();
    let checks = sys.checks(&evil).unwrap();
    assert_eq!(coprocessor(outcome(&sys, &evil, &run, &checks)), "wiring");
    let rp = sys.schedule().vars.rp_id_hash;
    let weak = without_constants(checks, &(0..4).flat_map(|i| input_word(&sys, rp + i)).collect::<Vec<_>>());
    assert_eq!(coprocessor(outcome(&sys, &evil, &run, &weak)), "accepted");
}

/// Wrong challenge (of the same length): the prefix words reject it; without them it is accepted.
#[test]
#[ignore = "proves"]
fn tooth_wrong_challenge() {
    let (stmt, a) = vector("valid");
    let sys = system(&stmt);
    let run = sys.run(&stmt, &a).unwrap();
    let mut evil = stmt.clone();
    evil.challenge[0] ^= 0xFF;
    let checks = sys.checks(&evil).unwrap();
    assert_eq!(coprocessor(outcome(&sys, &evil, &run, &checks)), "wiring");
    let (p, pw) = (sys.schedule().vars.prefix, sys.schedule().shape.pw);
    let weak = without_constants(checks, &(0..pw).flat_map(|i| input_word(&sys, p + i)).collect::<Vec<_>>());
    assert_eq!(coprocessor(outcome(&sys, &evil, &run, &weak)), "accepted");
}

/// The run of `name` with the program's output claiming `result = 0`: the gate rows reject it;
/// without them it is accepted.
fn forged_result(name: &str) {
    let (stmt, a) = vector(name);
    let sys = system(&stmt);
    let mut run = sys.run(&stmt, &a).unwrap();
    let first = sys.gates() - 64 * (sys.schedule().shape.nvars + 2);
    let result = sys.schedule().vars.result;
    for b in 0..64 {
        run.wires[first + 64 * result + b] = false;
    }
    let checks = sys.checks(&stmt).unwrap();
    assert_eq!(coprocessor(outcome(&sys, &stmt, &run, &checks)), "prog", "{name}");
    let mut weak = checks.clone();
    weak.prog = false;
    assert_eq!(coprocessor(outcome(&sys, &stmt, &run, &weak)), "accepted", "{name}");
}

#[test]
#[ignore = "proves"]
fn tooth_up_clear() {
    forged_result("up_clear");
}

#[test]
#[ignore = "proves"]
fn tooth_counter_replay() {
    forged_result("counter_replay");
}

/// A wrong ECDSA witness: the honest run of `valid` with one bit of the ladder's slope `lam` (row
/// 3) flipped. No copy or constant names that bit, so the wiring still holds; the ECDSA descriptor
/// rejects, and without it the table is accepted.
#[test]
#[ignore = "proves"]
fn tooth_wrong_ecdsa_witness() {
    let (stmt, a) = vector("valid");
    let sys = system(&stmt);
    let mut run = sys.run(&stmt, &a).unwrap();
    // Flip the bit in the assignment, so the table and the prover's witness agree on it.
    let v = run.p256.ec.get("lam_b5", 3).value();
    run.p256.ec.set("lam_b5", 3, dsig_field::Fp::new(1 - v));
    let words = sys.table(&run).unwrap();
    let checks = sys.checks(&stmt).unwrap();
    assert!(sys.wiring_holds(&checks, &words), "the flipped bit is not wired");
    let outcome_words = |checks: &Checks| -> Result<(), PasskeyError> {
        let (proof, _) = sys.prove_table(&stmt, &run, words.clone(), checks, seed(7))?;
        sys.verify_with(&stmt, &proof, checks)
    };
    assert_eq!(coprocessor(outcome_words(&checks)), "p256");
    let mut weak = checks.clone();
    weak.p256 = false;
    assert_eq!(coprocessor(outcome_words(&weak)), "accepted");
}

/// Swapped key: the memory holds key B's COSE_Key (which the commitment opens), the ECDSA
/// assignment is key A's valid signature. The copies between the descriptor's key limbs and the
/// COSE_Key bytes reject it; without them it is accepted.
#[test]
#[ignore = "proves"]
fn tooth_swapped_key() {
    let (stmt, a) = vector("swapped_key");
    let (vstmt, valid) = vector("valid");
    let sys = system(&stmt);
    let honest = sys.run(&vstmt, &valid).unwrap();
    let run = sys.run_with(&stmt, &a, Some(honest.p256)).unwrap();
    let checks = sys.checks(&stmt).unwrap();
    assert_eq!(coprocessor(outcome(&sys, &stmt, &run, &checks)), "wiring");
    let key: Vec<usize> = (10..42).chain(45..77).flat_map(|d| (0..8).map(move |j| (d, j))).map(|(d, j)| sys.call_input_bit(CALL_P256, d, j)).collect();
    // Keep the read-only ties of the call's own read cycles; drop the copies to the key limbs.
    let keep: Vec<usize> = sys.call_read_cycles(CALL_P256).iter().flat_map(|&c| (0..64).map(move |b| (c, b))).map(|(c, b)| sys.ram_bit(ColumnId::Wv, c, b)).collect();
    let weak = without_copies(checks, &key, &keep);
    assert_eq!(coprocessor(outcome(&sys, &stmt, &run, &weak)), "accepted");
}

/// Malformed JSON a naive verifier accepts: the prefix, a comma, nothing more. The glue's prefix
/// check passes (that is §5.8.1.2's limited verification); the automaton rejects it, and without
/// the automaton the table is accepted.
fn naive_parser_accepts(name: &str) {
    let (stmt, a) = vector(name);
    let sys = system(&stmt);
    let run = sys.run(&stmt, &a).unwrap();
    let checks = sys.checks(&stmt).unwrap();
    assert!(sys.wiring_holds(&checks, &sys.table(&run).unwrap()), "{name}: the glue accepts");
    assert_eq!(coprocessor(outcome(&sys, &stmt, &run, &checks)), "cdj", "{name}");
    let mut weak = checks.clone();
    weak.cdj = false;
    assert_eq!(coprocessor(outcome(&sys, &stmt, &run, &weak)), "accepted", "{name}");
}

#[test]
#[ignore = "proves"]
fn tooth_truncated_json() {
    naive_parser_accepts("truncated_after_prefix");
}

#[test]
#[ignore = "proves"]
fn tooth_duplicate_origin() {
    naive_parser_accepts("duplicate_origin_chrome_length");
}

/// The forgery of `tooth_stale_prefix_reads`.
fn stale_prefix() -> (System, Statement, Run) {
    let (stmt, a) = vector("valid");
    let mut evil = stmt.clone();
    evil.challenge[0] ^= 0xFF;
    let sys = system(&evil);
    let mut run = sys.run(&evil, &a).unwrap();
    let claimed = le_words(&evil.prefix(), sys.schedule().shape.pw);
    let input = sys.schedule().shape.input_cells;
    // Word j of the clientDataJSON is the j-th cell the automaton call reads; the prefix check's
    // load of it is the first load of that cell.
    let cells: Vec<usize> = sys.schedule().reads(CALL_JSON).iter().map(|(_, e)| e.cell()).collect();
    let mut forged = 0;
    let prefix_len = sys.schedule().shape.prefix_len;
    for (j, &claim) in claimed.iter().enumerate() {
        let (i, _) = sys.schedule().events.iter().enumerate().find(|(_, e)| matches!(e, Event::Load { cell, .. } if *cell == cells[j])).expect("a prefix load");
        let c = input + i;
        // Only the prefix's bytes of the word are claimed; the byte after the prefix stays.
        let mask = (0..8).filter(|b| 8 * j + b < prefix_len).fold(0u64, |m, b| m | (0xFF << (8 * b)));
        let want = (run.trace.rv[c] & !mask) | (claim & mask);
        if run.trace.rv[c] != want {
            run.trace.inc[c] = want ^ run.trace.rv[c];
            run.trace.rv[c] = want;
            run.trace.wv[c] = want;
            forged += 1;
        }
    }
    assert!(forged > 0, "the challenge changes some prefix word");
    run.wires = sys.wires(&sys.input_state(&evil, &run.trace));
    (sys, evil, run)
}

/// Memory: the statement names another challenge (of the same length), and the forged trace has
/// the prefix loads return the claimed prefix words where they differ from memory, as read-only
/// cycles with the increments of writing them. Every copy and constant holds; Twist rejects, and
/// the checks without the memory argument accept.
#[test]
#[ignore = "proves"]
fn tooth_stale_prefix_reads() {
    let (sys, evil, run) = stale_prefix();
    let checks = sys.checks(&evil).unwrap();
    assert!(sys.wiring_holds(&checks, &sys.table(&run).unwrap()), "the forgery is in the memory alone");
    assert_eq!(coprocessor(outcome(&sys, &evil, &run, &checks)), "ram");
    let mut weak = checks.clone();
    weak.ram = false;
    assert_eq!(coprocessor(outcome(&sys, &evil, &run, &weak)), "accepted");
}

/// COSE_Key: the memory holds a key whose alg byte is not ES256's (`0x39`, the head of a
/// two-byte negative integer), under a commitment to exactly those bytes, with the coordinates
/// and the signature of `valid`. `es256Key` reads no key from it. The thirteen constant bytes of
/// `es256Template` reject it; without the eight pins of the alg byte it is accepted.
#[test]
#[ignore = "proves"]
fn tooth_cose_alg_byte() {
    let (mut stmt, mut a) = vector("valid");
    a.cose_key[4] = 0x39;
    let mut key = a.cose_key.clone();
    key.extend_from_slice(&a.blind);
    stmt.key_commitment = dsig_realcrypto::sha256::sha256(&key);
    let sys = system(&stmt);
    let run = sys.run(&stmt, &a).unwrap();
    let checks = sys.checks(&stmt).unwrap();
    assert_eq!(coprocessor(outcome(&sys, &stmt, &run, &checks)), "wiring");
    let alg: Vec<usize> = (0..8).map(|j| sys.call_input_bit(CALL_P256, 4, j)).collect();
    let weak = without_constants(checks, &alg);
    assert_eq!(coprocessor(outcome(&sys, &stmt, &run, &weak)), "accepted");
}

/// Padding: the clientDataJSON is the prefix and a comma (`truncated_after_prefix`), and the
/// automaton's word continues it with `"x":1}` in the padding symbols, which makes it JSON. The
/// padding pins reject it; without the pins of those six symbols it is accepted.
#[test]
#[ignore = "proves"]
fn tooth_automaton_padding() {
    let (stmt, a) = vector("truncated_after_prefix");
    let sys = system(&stmt);
    let mut run = sys.run(&stmt, &a).unwrap();
    let tail = b"\"x\":1}";
    run.cdj.extend_from_slice(tail);
    assert!(sys.automaton_accepts(&run.cdj), "the continued word is accepted by the automaton");
    let checks = sys.checks(&stmt).unwrap();
    assert_eq!(coprocessor(outcome(&sys, &stmt, &run, &checks)), "wiring");
    let pins: Vec<usize> = (stmt.cdj_len..stmt.cdj_len + tail.len()).flat_map(|r| (0..8).map(move |j| (r, j))).map(|(r, j)| sys.dfa_symbol_bit(r, j)).collect();
    let weak = without_constants(checks, &pins);
    assert_eq!(coprocessor(outcome(&sys, &stmt, &run, &weak)), "accepted");
}

/// The forgeries of the memory, COSE_Key and padding teeth are what those teeth say, without
/// proving.
#[test]
fn forgeries_are_in_one_place() {
    let (sys, evil, run) = stale_prefix();
    assert!(sys.wiring_holds(&sys.checks(&evil).unwrap(), &sys.table(&run).unwrap()));

    let (stmt, a) = vector("truncated_after_prefix");
    let sys = system(&stmt);
    let mut run = sys.run(&stmt, &a).unwrap();
    let checks = sys.checks(&stmt).unwrap();
    assert!(sys.wiring_holds(&checks, &sys.table(&run).unwrap()), "the glue accepts the truncated text");
    assert!(!sys.automaton_accepts(&run.cdj));
    run.cdj.extend_from_slice(b"\"x\":1}");
    assert!(sys.automaton_accepts(&run.cdj));
    assert!(!sys.wiring_holds(&checks, &sys.table(&run).unwrap()));
}
