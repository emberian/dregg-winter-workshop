//! Checks on the emitted automaton and on the committed table that need no proof: cheap enough
//! for any machine. The proofs are in `tests/prove.rs`.

mod common;

use aikwua_telemetry::batch::{DEMO_PARAMS, Header, Sample, encode, message, within};
use aikwua_telemetry::system::System;
use common::{Meter, Rng, compliant};
use dsig_realcrypto::sha256::sha256;

/// Batches that sit on the envelope's edges: runs of up to seven samples with powers around the
/// cap (195 to 202) and utilisations around the threshold (63 to 66), separated by arbitrary
/// samples. The exact boundaries are in `emitted_automaton_boundaries`.
fn edge_batch(rng: &mut Rng, n: usize) -> Vec<Sample> {
    let mut out = Vec::with_capacity(n);
    while out.len() < n {
        let run = rng.below(8) as usize;
        for _ in 0..run.min(n - out.len()) {
            out.push(Sample { power: 195 + rng.below(8) as u8, link: 63 + rng.below(4) as u8 });
        }
        if out.len() < n {
            out.push(Sample { power: rng.below(256) as u8, link: rng.below(256) as u8 });
        }
    }
    out
}

/// The Lean-emitted transition table, run by the descriptor's own `delta` columns, accepts a
/// padded batch exactly when `within` (the envelope as `Within` states it) holds.
#[test]
fn emitted_automaton_accepts_exactly_the_envelope() {
    let sys = System::new(1).expect("system");
    let mut rng = Rng(0x9e37_79b9_7f4a_7c15);
    let (mut inside, mut outside) = (0, 0);
    for i in 0..20_000 {
        let n = 1 + rng.below(128) as usize;
        let batch = if i % 2 == 0 { edge_batch(&mut rng, n) } else { compliant(&mut rng, n) };
        let expect = within(&DEMO_PARAMS, &batch);
        assert_eq!(sys.envelope_accepts(&encode(&batch)).unwrap(), expect, "batch {batch:?}");
        if expect { inside += 1 } else { outside += 1 }
    }
    // Both sides are exercised.
    assert!(inside > 5_000 && outside > 5_000, "inside {inside}, outside {outside}");
}

/// A run of exactly five high intervals is the shortest violation of the run limit, a power of
/// 201 the smallest violation of the cap; four and 200 are inside.
#[test]
fn emitted_automaton_boundaries() {
    let sys = System::new(1).expect("system");
    let hi = Sample { power: 200, link: 65 };
    let lo = Sample { power: 200, link: 64 };
    assert!(sys.envelope_accepts(&encode(&[hi, hi, hi, hi, lo, hi, hi, hi, hi])).unwrap());
    assert!(!sys.envelope_accepts(&encode(&[lo, hi, hi, hi, hi, hi])).unwrap());
    assert!(!sys.envelope_accepts(&encode(&[lo, Sample { power: 201, link: 0 }])).unwrap());
}

#[test]
fn honest_table_satisfies_the_wiring() {
    let meter = Meter::new(7, 1);
    let samples = compliant(&mut Rng(1), 64);
    let sys = System::new(64).unwrap();
    let stmt = meter.statement(1000, 64);
    let run = sys.run(&stmt, &meter.sign(1000, &samples)).expect("an honest run");
    let words = sys.table(&run).unwrap();
    assert!(sys.wiring_holds(&sys.checks(&stmt).unwrap(), &words));
}

/// The meter signed batch `a`; the prover puts batch `b` (also inside the envelope) on the table
/// with `a`'s signature. Either the digest the table holds is `b`'s, and the ECDSA descriptor's
/// `e` disagrees with it, or it is `a`'s and the SHA-256 output disagrees.
#[test]
fn wiring_refuses_a_signature_over_another_batch() {
    let meter = Meter::new(7, 1);
    let a = compliant(&mut Rng(2), 32);
    let b = compliant(&mut Rng(3), 32);
    assert_ne!(a, b);
    let sys = System::new(32).unwrap();
    let stmt = meter.statement(5, 32);
    let checks = sys.checks(&stmt).unwrap();
    let honest_a = sys.run(&stmt, &meter.sign(5, &a)).unwrap();
    let msg_b = message(&stmt.header, &b);
    for digest in [sha256(&msg_b), honest_a.digest] {
        let mut forged = honest_a.clone();
        forged.message = msg_b.clone();
        forged.sha = dsig_realcrypto::sha256::hash_trace(&msg_b);
        forged.body = encode(&b);
        forged.digest = digest;
        assert!(!sys.wiring_holds(&checks, &sys.table(&forged).unwrap()));
    }
    // The honest run of `b` has no signature to use.
    assert!(sys.run(&stmt, &meter.sign(5, &a)).is_ok());
    let mut stolen = meter.sign(5, &a);
    stolen.samples = b;
    assert!(sys.run(&stmt, &stolen).is_err());
}

/// A batch another meter signed, presented under this meter's key: the ECDSA assignment is valid
/// for the other key, and the key bits are fixed to the statement's.
#[test]
fn wiring_refuses_another_meters_key() {
    let ours = Meter::new(7, 1);
    let theirs = Meter::new(7, 2);
    let samples = compliant(&mut Rng(4), 16);
    let sys = System::new(16).unwrap();
    let stmt = ours.statement(9, 16);
    let signed = theirs.sign(9, &samples);
    assert!(sys.run(&stmt, &signed).is_err(), "their signature does not verify under our key");
    let forged = sys.run(&theirs.statement(9, 16), &signed).unwrap();
    assert!(!sys.wiring_holds(&sys.checks(&stmt).unwrap(), &sys.table(&forged).unwrap()));
}

/// A batch signed for epoch 9, claimed for epoch 10: the header bits are fixed to the statement's.
#[test]
fn wiring_refuses_another_epoch() {
    let meter = Meter::new(7, 1);
    let samples = compliant(&mut Rng(5), 16);
    let sys = System::new(16).unwrap();
    let run9 = sys.run(&meter.statement(9, 16), &meter.sign(9, &samples)).unwrap();
    let stmt10 = meter.statement(10, 16);
    assert!(!sys.wiring_holds(&sys.checks(&stmt10).unwrap(), &sys.table(&run9).unwrap()));
    assert_ne!(Header { meter_id: 7, epoch: 9 }.bytes(), stmt10.header.bytes());
}

/// The automaton reads the body and then zeros (`envDescriptor_sound` speaks about
/// `encode ss ++ replicate n 0`): a table whose automaton run reads a non-zero byte past the body
/// does not satisfy the wiring.
#[test]
fn wiring_refuses_nonzero_automaton_padding() {
    let meter = Meter::new(7, 1);
    let samples = compliant(&mut Rng(6), 16);
    let sys = System::new(16).unwrap();
    let stmt = meter.statement(9, 16);
    let mut forged = sys.run(&stmt, &meter.sign(9, &samples)).unwrap();
    forged.body.extend_from_slice(&[0, 0, 0, 1]);
    assert!(sys.envelope_accepts(&forged.body).unwrap(), "the padding alone does not leave the envelope");
    assert!(!sys.wiring_holds(&sys.checks(&stmt).unwrap(), &sys.table(&forged).unwrap()));
}

/// A batch signed by meter 7, claimed for meter 8 under the same key.
#[test]
fn wiring_refuses_another_meter_id() {
    let meter = Meter::new(7, 1);
    let samples = compliant(&mut Rng(7), 16);
    let sys = System::new(16).unwrap();
    let run = sys.run(&meter.statement(9, 16), &meter.sign(9, &samples)).unwrap();
    let mut stmt8 = meter.statement(9, 16);
    stmt8.header.meter_id = 8;
    assert!(!sys.wiring_holds(&sys.checks(&stmt8).unwrap(), &sys.table(&run).unwrap()));
}

/// A statement whose sample count is not the system's, or whose key is not a curve point, is
/// refused before any proof is looked at.
#[test]
fn statement_with_wrong_count_or_invalid_key_is_refused() {
    let meter = Meter::new(7, 1);
    let sys = System::new(16).unwrap();
    assert!(sys.checks(&meter.statement(9, 17)).is_err());
    let mut bad = meter.statement(9, 16);
    bad.qy[31] ^= 1;
    assert!(sys.checks(&bad).is_err());
    assert!(sys.checks(&meter.statement(9, 16)).is_ok());
}

/// The table hashes and signs batch `a` (its SHA-256 trace, digest and ECDSA assignment are
/// `a`'s), but the message bits in the glue, which the automaton reads, are batch `b`'s. Only the
/// copy from the glue message into the compression's message schedule refuses it.
#[test]
fn wiring_refuses_a_message_other_than_the_one_hashed() {
    let meter = Meter::new(7, 1);
    let a = compliant(&mut Rng(8), 16);
    let b = compliant(&mut Rng(9), 16);
    let sys = System::new(16).unwrap();
    let stmt = meter.statement(9, 16);
    let mut forged = sys.run(&stmt, &meter.sign(9, &a)).unwrap();
    forged.message = message(&stmt.header, &b);
    forged.body = encode(&b);
    assert!(!sys.wiring_holds(&sys.checks(&stmt).unwrap(), &sys.table(&forged).unwrap()));
}

/// The signed, hashed batch is outside the envelope; the automaton is run on a compliant word
/// instead. Everything but the copy from the glue body into the automaton's symbols agrees.
#[test]
fn wiring_refuses_an_automaton_word_other_than_the_signed_body() {
    let meter = Meter::new(7, 1);
    let mut signed = compliant(&mut Rng(10), 16);
    signed[3].power = 255;
    assert!(!within(&DEMO_PARAMS, &signed));
    let decoy = compliant(&mut Rng(11), 16);
    let sys = System::new(16).unwrap();
    let stmt = meter.statement(9, 16);
    let mut forged = sys.run(&stmt, &meter.sign(9, &signed)).unwrap();
    forged.body = encode(&decoy);
    assert!(sys.envelope_accepts(&forged.body).unwrap());
    assert!(!sys.wiring_holds(&sys.checks(&stmt).unwrap(), &sys.table(&forged).unwrap()));
}

/// The committed table's composition, the count the cost model is made of: bits per coprocessor
/// at both ends of the sample range. Run with `--nocapture` to print it.
#[test]
fn table_composition_by_coprocessor() {
    for n in [16, 128] {
        let sys = System::new(n).unwrap();
        let mut by: std::collections::BTreeMap<String, u64> = Default::default();
        for s in sys.layout().segments() {
            let top = s.name.split('/').next().unwrap();
            let key = if top.starts_with("sha") { "sha".to_string() } else { top.to_string() };
            *by.entry(key).or_default() += 1u64 << s.vars;
        }
        let used: u64 = by.values().sum();
        println!("N = {n}: table 2^{} bits, segments {used} bits: {by:?}", sys.layout().bit_vars());
        assert!(used <= 1u64 << sys.layout().bit_vars());
        // One XOR-AND segment per SHA-256 block of the 16 + 2N byte message.
        assert_eq!(by["sha"], ((16 + 2 * n as u64 + 9).div_ceil(64)) << 15);
    }
}
