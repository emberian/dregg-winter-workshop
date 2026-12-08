//! End-to-end loopback demo of the three-hop agentic call tree with in-circuit `Poseidon2`
//! segment binding, deterministic Hop-2 policy verification and a synthesized Hop-3 request.
//!
//! Three server threads listen on `127.0.0.1` (payments API, policy server, refunds endpoint)
//! and speak record-framed HTTP/1.1. A [`TranscriptSigner`] commits to every public and private
//! transcript segment (credentials and redacted PII spans under hiding width-16 `Poseidon2`
//! commitments) and signs the 3-hop transcript header with XMSS. The caller asks for an action
//! kind and supplies no request bytes: the outbound request is computed from a fixed template,
//! the clear `charge`, `amount` and `customer` of the record, the policy manifest and the call
//! id. The receipt prover checks Hop 2 deterministically and emits one HVZK proof (Hop 1 JSON),
//! proving in-circuit that the redacted bytes hash to the signed commitments. A stranger then
//! verifies the receipt from its bytes, the trusted pins, the signer's public key, and the
//! expected action, recomputing the Hop-3 request and comparing it byte for byte. Two refusals
//! follow: the same receipt checked against a refund of the amount injected into the note, and
//! the receipt with one header added to its signed request, carrying the base64 of the e-mail.
//!
//! `cargo run --release -p dsig-zkstripe --example agentic_zkstripe_demo`

use std::time::Instant;

use dsig_field::rng::XofRng;
use dsig_zkstripe::calltree::outbound_template;
use dsig_zkstripe::receipt::Segment;
use dsig_zkstripe::scenario::{self, CREDENTIAL, NOTE};
use dsig_zkstripe::{ActionKind, CallTreeDescriptors, TranscriptSigner, verify_zkstripe_calltree_receipt};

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

    let t0 = Instant::now();
    let (receipt, action, _) = scenario::execute_and_prove(
        &mut signer,
        &desc,
        &pins,
        fetched,
        world.refunds.addr,
        ActionKind::Refund,
        &mut prover_rng,
    )?;
    let prove_ms = t0.elapsed().as_millis();
    let bytes = receipt.to_bytes();
    println!(
        "hop 3: synthesized refund of {} to {} sent (0 ZK proof bytes); 1 HVZK proof + XMSS signature in {prove_ms} ms",
        action.amount,
        String::from_utf8_lossy(&action.recipient)
    );
    println!("hop 3 request as signed:\n{}", String::from_utf8_lossy(&outbound_template(&receipt.hops[2])?));

    let t0 = Instant::now();
    let verified = verify_zkstripe_calltree_receipt(&pins, &signer.public_key(), &action, &bytes)?;
    println!(
        "stranger: receipt {} bytes (Hop-1 proof {} bytes, Hops 2 and 3 deterministic) verified in {} ms: charge {}, cap {}, {} redacted spans",
        bytes.len(),
        verified.proof_bytes,
        t0.elapsed().as_millis(),
        verified.charge_amount,
        verified.manifest.cap,
        verified.redacted_spans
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

    // Refused: the amount injected inside the note is not the action this receipt authorizes.
    match verify_zkstripe_calltree_receipt(&pins, &signer.public_key(), &scenario::expected_action(999999), &bytes) {
        Err(why) => println!("refused (refund of the injected 999999): {why:?}"),
        Ok(_) => return Err("refund of the injected 999999: expected a refusal".into()),
    }

    // Refused: the same transcript with one header added to the signed Hop-3 request and signed
    // again by the signer. The header value is the base64 of the e-mail.
    let mut forged = receipt.clone();
    let Some(Segment::Public { bytes: prefix, .. }) = forged.hops[2].segments.first_mut() else {
        return Err("hop 3 does not start with a public request segment".into());
    };
    let line_end = prefix.windows(2).position(|w| w == b"\r\n").ok_or("hop 3 request line")? + 2;
    *prefix = [&prefix[..line_end], b"X-Trace: amFuZS5kb2VAZXhhbXBsZS5jb20=\r\n".as_slice(), &prefix[line_end..]].concat();
    signer.sign_receipt(&mut forged)?;
    match verify_zkstripe_calltree_receipt(&pins, &signer.public_key(), &action, &forged.to_bytes()) {
        Err(why) => println!("refused (extra header carrying an encoded e-mail): {why:?}"),
        Ok(_) => return Err("extra header: expected a refusal".into()),
    }
    Ok(())
}
