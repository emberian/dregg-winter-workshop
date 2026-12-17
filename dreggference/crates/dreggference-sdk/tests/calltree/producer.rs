//! The local issuer attests an order and a proposed outbound request.
//! No request is transmitted. The receipt establishes no remote execution.
use dsig_calltree::{
    calltree::{hex, prepare_calltree},
    json::{self, DeltaRows},
    policy::manifest_digest,
    prove_calltree_receipt,
    receipt::{HopTranscript, Role},
    CallTreeDescriptors, CallTreeWitness, PublicAction, TranscriptSigner, TrustedPins,
};

fn head(kind: &str, len: usize) -> Vec<u8> {
    format!("HTTP/1.1 200 OK\r\nContent-Type: {kind}\r\nContent-Length: {len}\r\n\r\n").into_bytes()
}

// The signed HTTP layout requires one private request slot. Use a fresh
// opaque value with no authority on any service. Only the response's note
// is opened inside the JSON proof.
fn opaque(signer: &mut TranscriptSigner) -> Vec<u8> {
    let mut nonce = [0; 16];
    signer.rng().fill(&mut nonce);
    hex(&nonce)
}

pub(super) fn issue(
    signer: &mut TranscriptSigner,
    form: &[u8; 50],
    action: &PublicAction,
    manifest: &[u8],
) -> Vec<u8> {
    use panzk_zkvm::agent_continuation::{call_tree_id, call_tree_policy_suffix};
    let call_id = call_tree_id(form);
    let pins = TrustedPins::lean_emitted(manifest_digest(manifest));
    let desc = CallTreeDescriptors::load(&pins).unwrap();
    let id = String::from_utf8(hex(&call_id)).unwrap();
    for field in [&action.charge, &action.recipient] {
        assert!((1..=dsig_calltree::synth::MAX_ID_LEN).contains(&field.len()));
        assert!(field
            .iter()
            .all(|b| b.is_ascii_alphanumeric() || *b == b'_'));
    }
    let charge = std::str::from_utf8(&action.charge).unwrap();
    let customer = std::str::from_utf8(&action.recipient).unwrap();
    let note = String::from_utf8(opaque(signer)).unwrap();
    let body = format!(
        r#"{{"charge":"{charge}","customer":"{customer}","amount":{},"status":"needs_response","note":"{note}"}}"#,
        action.amount,
    );
    let body = body.as_bytes();
    let spans = json::value_spans(&DeltaRows::of(&desc.json), body, &[b"note"]).unwrap();
    let [span] = spans.as_slice() else {
        panic!("expected one private field")
    };
    let (private_note, opening) = signer.private_segment(Role::Body, &body[span.clone()]);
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
            signer.public_segment(Role::Body, body[..span.start].to_vec()),
            private_note,
            signer.public_segment(Role::Body, body[span.end..].to_vec()),
        ],
    };
    let hop2 = HopTranscript {
        segments: vec![
            signer.public_segment(
                Role::Request,
                format!(
                    "GET /policy.cbor HTTP/1.1\r\nHost: buyer.local{}",
                    std::str::from_utf8(&call_tree_policy_suffix(form)).unwrap()
                )
                .into_bytes(),
            ),
            signer.public_segment(Role::Head, head("application/cbor", manifest.len())),
            signer.public_segment(Role::Body, manifest.to_vec()),
        ],
    };
    let outbound = prepare_calltree(&desc, &pins, &call_id, &hop1, &hop2, &witness, action.kind)
        .unwrap()
        .outbound;
    assert_eq!(&outbound.action, action);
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
        .unwrap();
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
    .unwrap();
    assert_eq!(&approved, action);
    receipt.to_bytes()
}
