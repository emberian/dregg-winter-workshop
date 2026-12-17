//! Assemble an issuer-attested local record and proposed outbound request.
//! No HTTP request is sent and no credential or remote response is needed.
//! The caller must authenticate the originating purchase and the pending
//! form. This proof alone says nothing about settlement or delivery.
use dsig_calltree::{
    calltree::{hex, prepare_calltree},
    json::{self, DeltaRows},
    policy::manifest_digest,
    prove_calltree_receipt,
    receipt::{HopTranscript, Role},
    CallTreeDescriptors, CallTreeWitness,
};
pub use dsig_calltree::{notice, policy, ActionKind, PublicAction, TranscriptSigner, TrustedPins};
use panzk_zkvm::agent_continuation::{call_tree_id, call_tree_policy_suffix, CallTreeSpec};

fn head(kind: &str, len: usize) -> Vec<u8> {
    format!("HTTP/1.1 200 OK\r\nContent-Type: {kind}\r\nContent-Length: {len}\r\n\r\n").into_bytes()
}

// The transcript format has two hidden request slots and a redacted
// response note. Use independent opaque references with no outside authority.
fn opaque(signer: &mut TranscriptSigner) -> Vec<u8> {
    let mut nonce = [0; 16];
    signer.rng().fill(&mut nonce);
    hex(&nonce)
}

/// Issue the three-hop DSIG receipt for a caller-approved action and manifest.
/// Use an independently authenticated form digest. The signer must never
/// reuse an XMSS leaf, even on retry. Preserve the returned bytes for redelivery
/// or use a fresh signer and a new form for a new issuance.
pub fn issue(
    signer: &mut TranscriptSigner,
    form: &[u8; 50],
    action: &PublicAction,
    manifest: &[u8],
) -> Result<Vec<u8>, String> {
    let mut reference = [0u8; 32];
    signer.rng().fill(&mut reference);
    issue_with_note(signer, form, action, manifest, &reference)
}

/// As [`issue`], using a 32-byte private digest supplied by the issuer.
/// The note is proven to match its blinded commitment. Checking the
/// meaning of that digest remains the responsibility of the issuer.
pub fn issue_with_note(
    signer: &mut TranscriptSigner,
    form: &[u8; 50],
    action: &PublicAction,
    manifest: &[u8],
    note: &[u8],
) -> Result<Vec<u8>, String> {
    if note.len() != 32 {
        return Err("expected a 32-byte private digest".into());
    }
    // The canonical public policy has at most two action kinds and a u24 cap.
    if manifest.len() > 128 {
        return Err("oversized call-tree policy".into());
    }
    let pins = TrustedPins::lean_emitted(manifest_digest(manifest));
    CallTreeSpec::new(pins, signer.public_key(), action.clone())
        .map_err(|e| format!("invalid call-tree specification: {e:?}"))?;
    let desc = CallTreeDescriptors::load(&pins)
        .map_err(|e| format!("loading pinned call-tree descriptors: {e:?}"))?;
    let call_id = call_tree_id(form);
    let id = String::from_utf8(hex(&call_id)).map_err(|e| e.to_string())?;
    let charge = std::str::from_utf8(&action.charge).map_err(|e| e.to_string())?;
    let customer = std::str::from_utf8(&action.recipient).map_err(|e| e.to_string())?;
    // At most 252 of 256 JSON rows even with two 64-character IDs.
    let note = panzk_passkey::statement::base64url(note);
    let body = format!(
        r#"{{"charge":"{charge}","customer":"{customer}","amount":{},"status":"needs_response","note":"{note}"}}"#,
        action.amount,
    );
    let body = body.as_bytes();
    let spans = json::value_spans(&DeltaRows::of(&desc.json), body, &[b"note"])
        .map_err(|e| format!("preparing private call-tree field: {e:?}"))?;
    let [span] = spans.as_slice() else {
        return Err("expected a single redacted note".into());
    };
    let (before, tail) = body
        .split_at_checked(span.start)
        .ok_or("invalid note offset")?;
    let (private, after) = tail
        .split_at_checked(span.len())
        .ok_or("invalid note length")?;
    let (private_note, opening) = signer.private_segment(Role::Body, private);
    let witness = CallTreeWitness {
        redacted: vec![opening],
    };
    let read_slot = opaque(signer);
    let hop1 = HopTranscript {
        segments: vec![
            signer.public_segment(Role::Request, format!(
                "GET /orders/{charge} HTTP/1.1\r\nHost: buyer.local\r\nX-Call-Id: {id}\r\nAuthorization: Bearer "
            ).into_bytes()),
            signer.private_segment(Role::Request, &read_slot).0,
            signer.public_segment(Role::Request, b"\r\n\r\n".to_vec()),
            signer.public_segment(Role::Head, head("application/json", body.len())),
            signer.public_segment(Role::Body, before.to_vec()),
            private_note,
            signer.public_segment(Role::Body, after.to_vec()),
        ],
    };
    let mut policy_request = b"GET /policy.cbor HTTP/1.1\r\nHost: buyer.local".to_vec();
    policy_request.extend(call_tree_policy_suffix(form));
    let hop2 = HopTranscript {
        segments: vec![
            signer.public_segment(Role::Request, policy_request),
            signer.public_segment(Role::Head, head("application/cbor", manifest.len())),
            signer.public_segment(Role::Body, manifest.to_vec()),
        ],
    };
    let outbound = prepare_calltree(&desc, &pins, &call_id, &hop1, &hop2, &witness, action.kind)
        .map_err(|e| e.to_string())?
        .outbound;
    if &outbound.action != action {
        return Err("policy would change the approved action".into());
    }
    let send_slot = opaque(signer);
    let hop3 = HopTranscript {
        segments: vec![
            signer.public_segment(Role::Request, outbound.prefix),
            signer.private_segment(Role::Request, &send_slot).0,
            signer.public_segment(Role::Request, outbound.suffix),
        ],
    };
    let hops = [hop1, hop2, hop3];
    let signature = signer
        .sign_transcript(
            &call_id,
            &[pins.json, pins.policy],
            &pins.policy_manifest,
            &hops,
        )
        .map_err(|e| e.to_string())?;
    let (receipt, approved) = prove_calltree_receipt(
        &desc,
        &pins,
        call_id,
        signer.public_key(),
        hops,
        signature,
        &witness,
        action.kind,
        signer.rng(),
    )
    .map_err(|e| e.to_string())?;
    if &approved != action {
        return Err("signed action differs from the approved action".into());
    }
    Ok(receipt.to_bytes())
}
