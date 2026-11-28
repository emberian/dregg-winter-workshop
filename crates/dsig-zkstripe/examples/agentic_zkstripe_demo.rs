//! End-to-end loopback demo of the three-hop agentic call tree.
//!
//! Three server threads listen on `127.0.0.1` (payments API, policy server, refunds endpoint)
//! and speak record-framed HTTP/1.1. The agent holds two attenuated capability tokens and never
//! the credential. It asks the notary to fetch a dispute record (the notary injects the bearer
//! credential, redacts the customer's e-mail, phone and free-text note), to fetch the policy
//! manifest, and to send a refund it builds from both. The notary proves the three hops,
//! evaluates the authorization program, sends the refund with the credential in place and
//! returns a signed receipt; a stranger then verifies the receipt from its bytes, the trusted
//! pins, the notary's public key and the expected action. Two refused attempts follow: a refund
//! of the amount injected into the note, and a refund that copies the e-mail into its body.
//!
//! `cargo run --release -p dsig-zkstripe --example agentic_zkstripe_demo`

use std::time::Instant;

use dsig_zkstripe::scenario::{self, CREDENTIAL, NOTE, REFUND_HOST};
use dsig_zkstripe::{NotaryError, verify_zkstripe_calltree_receipt};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let call_id = *b"demo-call-000001";
    let world = scenario::World::spawn()?;
    println!("servers: api {}  policy {}  refunds {}", world.api.addr, world.policy.addr, world.refunds.addr);
    let (mut notary, read, refund) = scenario::notary(42);
    println!("agent tokens: read caveats {}, refund caveats {} (no credential held)", read.caveats.len(), refund.caveats.len());

    let (mut session, record) = scenario::fetch(&mut notary, &read, world.api.addr, world.policy.addr, call_id)?;
    println!("hop 1: agent received {} record bytes", record.len());
    println!("hop 2: policy manifest {} bytes, pinned by digest", scenario::manifest_bytes().len());

    let template = scenario::refund_template(&call_id, &scenario::refund_body(1200, b"cus_9xQ", b""));
    let t0 = Instant::now();
    let (receipt, action) = notary.execute(&mut session, &refund, world.refunds.addr, REFUND_HOST, &template)?;
    let prove_ms = t0.elapsed().as_millis();
    let bytes = receipt.to_bytes();
    println!("hop 3: refund {} to {} sent; proofs + signature in {prove_ms} ms", action.amount, String::from_utf8_lossy(&action.recipient));

    let t0 = Instant::now();
    let verified = verify_zkstripe_calltree_receipt(&scenario::trusted_pins(), &notary.public_key(), &scenario::expected_action(1200), &bytes)?;
    println!(
        "stranger: receipt {} bytes (proofs {:?}) verified in {} ms: charge {}, cap {}, {} redacted spans, {} guarded bytes",
        bytes.len(),
        verified.proof_bytes,
        t0.elapsed().as_millis(),
        verified.charge_amount,
        verified.manifest.cap,
        verified.redacted_spans,
        verified.guarded_bytes
    );
    let leaks = [CREDENTIAL, scenario::EMAIL, scenario::PHONE, NOTE].iter().any(|s| bytes.windows(s.len()).any(|w| w == *s));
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
        let (mut s, _) = scenario::fetch(&mut notary, &read, w.api.addr, w.policy.addr, call)?;
        let t = scenario::refund_template(&call, &body);
        match notary.execute(&mut s, &refund, w.refunds.addr, REFUND_HOST, &t) {
            Err(NotaryError::Refused(why)) => println!("refused ({label}): {why:?}"),
            other => return Err(format!("{label}: expected a refusal, got {:?}", other.map(|r| r.1)).into()),
        }
    }
    Ok(())
}
