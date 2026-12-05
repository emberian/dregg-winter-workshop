//! End-to-end loopback demo of the three-hop agentic call tree with in-circuit `Poseidon2`
//! segment binding and deterministic Hop-2 policy verification.
//!
//! Three server threads listen on `127.0.0.1` (payments API, policy server, refunds endpoint)
//! and speak record-framed HTTP/1.1. A [`TranscriptSigner`] commits to every public and private
//! transcript segment (credentials and redacted PII spans under hiding width-16 `Poseidon2`
//! commitments) and signs the 3-hop transcript header with XMSS. The receipt prover checks Hop 2
//! deterministically (zero ZK proof bytes) and emits two HVZK proofs (Hop 1 JSON and Hop 3
//! no-exfiltration), each proving in-circuit that its committed private bytes hash to the signed
//! commitments. A stranger then verifies the receipt from its bytes, the trusted pins, the
//! signer's public key, and the expected action. Two refused attempts follow: a refund of the
//! amount injected into the note, and a refund that copies the e-mail into its body.
//!
//! `cargo run --release -p dsig-zkstripe --example agentic_zkstripe_demo`

use std::time::Instant;

use dsig_field::rng::XofRng;
use dsig_zkstripe::scenario::{self, CREDENTIAL, HarnessError, NOTE};
use dsig_zkstripe::{CallTreeDescriptors, TranscriptSigner, verify_zkstripe_calltree_receipt};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let call_id = *b"demo-call-000001";
    let pins = scenario::trusted_pins();
    let desc = CallTreeDescriptors::load(&pins).map_err(|e| format!("descriptor load: {e:?}"))?;
    let world = scenario::World::spawn()?;
    println!("servers: api {}  policy {}  refunds {}", world.api.addr, world.policy.addr, world.refunds.addr);

    let mut signer = TranscriptSigner::new([42; 32]);
    let mut prover_rng = XofRng::from_seed([170; 32]);

    let fetched = scenario::record_fetch(&mut signer, &desc, &pins, world.api.addr, world.policy.addr, call_id)?;
    println!("hop 1: fetched {} record bytes ({} redacted spans)", fetched.raw_body1.len(), fetched.redacted.len());
    println!("hop 2: policy manifest {} bytes (deterministic, 0 ZK proof bytes)", scenario::manifest_bytes().len());

    let template = scenario::refund_template(&call_id, &scenario::refund_body(1200, b"cus_9xQ", b""));
    let t0 = Instant::now();
    let (receipt, action, _) =
        scenario::execute_and_prove(&mut signer, &desc, &pins, fetched, world.refunds.addr, &template, &mut prover_rng)?;
    let prove_ms = t0.elapsed().as_millis();
    let bytes = receipt.to_bytes();
    println!(
        "hop 3: refund {} to {} sent; 2 HVZK proofs + XMSS signature in {prove_ms} ms",
        action.amount,
        String::from_utf8_lossy(&action.recipient)
    );

    let t0 = Instant::now();
    let verified =
        verify_zkstripe_calltree_receipt(&pins, &signer.public_key(), &scenario::expected_action(1200), &bytes)?;
    println!(
        "stranger: receipt {} bytes (proofs {:?}, Hop 2 deterministic) verified in {} ms: charge {}, cap {}, {} redacted spans, {} guarded bytes",
        bytes.len(),
        verified.proof_bytes,
        t0.elapsed().as_millis(),
        verified.charge_amount,
        verified.manifest.cap,
        verified.redacted_spans,
        verified.guarded_bytes
    );
    let leaks = [CREDENTIAL, scenario::EMAIL, scenario::PHONE, NOTE]
        .iter()
        .any(|s| bytes.windows(s.len()).any(|w| w == *s));
    println!("receipt contains credential or PII bytes: {leaks}");
    world.api.join()?;
    world.policy.join()?;
    let sent = world.refunds.join()?;
    let injected = sent[0].windows(CREDENTIAL.len()).any(|w| w == CREDENTIAL);
    println!("refunds endpoint saw the injected credential: {injected}");

    // Refused: the amount injected inside the note, and a body copying the e-mail.
    for (label, body) in [
        ("refund of the injected 999999", scenario::refund_body(999999, b"cus_9xQ", b"")),
        ("refund copying the e-mail", scenario::refund_body(1200, b"cus_9xQ", br#","contact":"jane.doe@example.com""#)),
    ] {
        let w = scenario::World::spawn()?;
        let call = *b"demo-call-000002";
        let fetched = scenario::record_fetch(&mut signer, &desc, &pins, w.api.addr, w.policy.addr, call)?;
        let t = scenario::refund_template(&call, &body);
        match scenario::execute_and_prove(&mut signer, &desc, &pins, fetched, w.refunds.addr, &t, &mut prover_rng) {
            Err(HarnessError::Refused(why)) => println!("refused ({label}): {why:?}"),
            other => return Err(format!("{label}: expected a refusal, got {:?}", other.map(|r| r.1)).into()),
        }
    }
    Ok(())
}
