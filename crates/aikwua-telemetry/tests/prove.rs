//! Proofs end to end. Each proof costs about as much as one P-256 verification on the spine
//! (seconds to tens of seconds of a build box), so every test here is `#[ignore]`d and runs on a
//! build box: `cargo test --release -p aikwua-telemetry --test prove -- --ignored`.

mod common;

use aikwua_telemetry::batch::{DEMO_PARAMS, Sample, within};
use aikwua_telemetry::system::{Checks, System, TelemetryError};
use common::{Meter, Rng, compliant};

const N: usize = 64;

fn rejected_by(r: Result<(), TelemetryError>) -> &'static str {
    match r {
        Err(TelemetryError::Rejected { coprocessor, .. }) => coprocessor,
        Err(e) => panic!("rejected, but not by a coprocessor: {e:?}"),
        Ok(()) => panic!("accepted"),
    }
}

/// Prove a forged table under `checks` and verify under the same `checks`: which part refuses
/// it, the prover failing at that part (its relation does not hold) or the verifier rejecting.
fn refused_at(sys: &System, stmt: &aikwua_telemetry::system::Statement, run: &aikwua_telemetry::system::Run, checks: &Checks, seed: u8) -> String {
    let words = sys.table(run).unwrap();
    match sys.prove_table(stmt, run, words, checks, [seed; 32]) {
        Ok((proof, _)) => rejected_by(sys.verify_with(stmt, &proof, checks)).to_string(),
        Err(TelemetryError::Prove(e)) => e.split(':').next().unwrap().to_string(),
        Err(e) => panic!("{e:?}"),
    }
}

#[test]
#[ignore = "proves: run on a build box with --ignored"]
fn honest_batch_proves_and_verifies() {
    let meter = Meter::new(7, 1);
    let samples = compliant(&mut Rng(11), N);
    let sys = System::new(N).unwrap();
    let stmt = meter.statement(42, N);
    let (proof, t) = sys.prove(&stmt, &meter.sign(42, &samples), [1; 32]).expect("proves");
    sys.verify(&stmt, &proof).expect("verifies");
    let (bytes, parts) = proof.byte_len();
    println!("proof {bytes} bytes {parts:?}, prove {:?}", t.total());
}

/// A batch with a run of five high intervals, honestly signed. The prover has no honest proof;
/// a proof of its table is refused by the envelope automaton, and accepted by a verifier that
/// skips that one check, so the automaton is what refuses it.
#[test]
#[ignore = "proves: run on a build box with --ignored"]
fn batch_with_a_long_high_run_is_refused_by_the_envelope_check() {
    let meter = Meter::new(7, 1);
    let mut samples = compliant(&mut Rng(12), N);
    for s in &mut samples[20..20 + DEMO_PARAMS.max_run + 1] {
        s.link = 200;
    }
    assert!(!within(&DEMO_PARAMS, &samples));
    let sys = System::new(N).unwrap();
    let stmt = meter.statement(43, N);
    let signed = meter.sign(43, &samples);
    assert!(matches!(sys.prove(&stmt, &signed, [2; 32]), Err(TelemetryError::Witness(_))));

    let run = sys.run(&stmt, &signed).unwrap();
    let words = sys.table(&run).unwrap();
    let full = sys.checks(&stmt).unwrap();
    assert!(sys.wiring_holds(&full, &words), "every check but the automaton's holds");
    assert_eq!(refused_at(&sys, &stmt, &run, &full, 3), "envelope");
    let weak = Checks { envelope: false, ..full };
    let (proof, _) = sys.prove_table(&stmt, &run, words, &weak, [4; 32]).unwrap();
    sys.verify_with(&stmt, &proof, &weak).expect("without the automaton the batch passes");
}

/// The same, for one sample's power above the cap.
#[test]
#[ignore = "proves: run on a build box with --ignored"]
fn batch_over_the_power_cap_is_refused_by_the_envelope_check() {
    let meter = Meter::new(7, 1);
    let mut samples = compliant(&mut Rng(13), N);
    samples[N - 1] = Sample { power: DEMO_PARAMS.power_cap + 1, link: 0 };
    assert!(!within(&DEMO_PARAMS, &samples));
    let sys = System::new(N).unwrap();
    let stmt = meter.statement(44, N);
    let run = sys.run(&stmt, &meter.sign(44, &samples)).unwrap();
    let full = sys.checks(&stmt).unwrap();
    assert!(sys.wiring_holds(&full, &sys.table(&run).unwrap()));
    assert_eq!(refused_at(&sys, &stmt, &run, &full, 5), "envelope");
}

/// The meter signed batch `a`; the prover proves about batch `b` with `a`'s signature (the
/// digest on the table is `a`'s, so the ECDSA check passes and SHA-256 of `b` disagrees).
#[test]
#[ignore = "proves: run on a build box with --ignored"]
fn signature_over_another_batch_is_refused_by_the_wiring() {
    let meter = Meter::new(7, 1);
    let a = compliant(&mut Rng(14), N);
    let b = compliant(&mut Rng(15), N);
    let sys = System::new(N).unwrap();
    let stmt = meter.statement(45, N);
    let full = sys.checks(&stmt).unwrap();
    let mut forged = sys.run(&stmt, &meter.sign(45, &a)).unwrap();
    let msg_b = aikwua_telemetry::batch::message(&stmt.header, &b);
    forged.sha = dsig_realcrypto::sha256::hash_trace(&msg_b);
    forged.message = msg_b;
    forged.body = aikwua_telemetry::batch::encode(&b);
    assert_eq!(refused_at(&sys, &stmt, &forged, &full, 6), "wiring");
}

/// A valid proof for epoch 45, presented for epoch 46.
#[test]
#[ignore = "proves: run on a build box with --ignored"]
fn proof_for_another_epoch_is_refused() {
    let meter = Meter::new(7, 1);
    let samples = compliant(&mut Rng(16), N);
    let sys = System::new(N).unwrap();
    let (proof, _) = sys.prove(&meter.statement(45, N), &meter.sign(45, &samples), [7; 32]).unwrap();
    assert!(sys.verify(&meter.statement(46, N), &proof).is_err());
}

/// A batch another meter signed, proved with that meter's (valid) ECDSA assignment, presented
/// under this meter's key.
#[test]
#[ignore = "proves: run on a build box with --ignored"]
fn another_meters_signature_is_refused_by_the_wiring() {
    let ours = Meter::new(7, 1);
    let theirs = Meter::new(7, 2);
    let samples = compliant(&mut Rng(17), N);
    let sys = System::new(N).unwrap();
    let stmt = ours.statement(47, N);
    let full = sys.checks(&stmt).unwrap();
    let forged = sys.run(&theirs.statement(47, N), &theirs.sign(47, &samples)).unwrap();
    assert_eq!(refused_at(&sys, &stmt, &forged, &full, 8), "wiring");
}

/// The strongest forgery the automaton invites: the meter signed a batch outside the envelope, and
/// the prover runs the automaton on a compliant word. Every coprocessor's own relation holds; the
/// copy from the signed body into the automaton's symbols is what refuses it.
#[test]
#[ignore = "proves: run on a build box with --ignored"]
fn compliant_word_beside_a_violating_signed_batch_is_refused_by_the_wiring() {
    let meter = Meter::new(7, 1);
    let mut signed = compliant(&mut Rng(18), N);
    signed[10].power = 255;
    assert!(!within(&DEMO_PARAMS, &signed));
    let sys = System::new(N).unwrap();
    let stmt = meter.statement(48, N);
    let full = sys.checks(&stmt).unwrap();
    let mut forged = sys.run(&stmt, &meter.sign(48, &signed)).unwrap();
    forged.body = aikwua_telemetry::batch::encode(&compliant(&mut Rng(19), N));
    assert_eq!(refused_at(&sys, &stmt, &forged, &full, 9), "wiring");
}
