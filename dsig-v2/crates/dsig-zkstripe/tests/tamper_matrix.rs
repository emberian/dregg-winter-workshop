//! The call-tree receipt against an honest run, structural/policy tamper classes, outbound
//! requests that differ from the synthesized one, and in-circuit `Poseidon2` commitment-binding
//! negative controls (T12–T13).
//!
//! Each class is attacked where it can be: pre-send refusal, forged circuit witness against the
//! pinned descriptor, and stranger verification via [`verify_zkstripe_calltree_receipt`]. Where
//! the XMSS signature alone would refuse a doctored transcript, the test also re-signs it with
//! the signer's own key (modeling an honest broker/notary paired with a malicious prover) to show
//! that the proof, in-circuit commitments, deterministic Hop-2 policy check, Hop-3 byte
//! comparison, and statement checks refuse it independently.
//!
//! The prover API takes no outbound bytes, so a non-canonical Hop-3 request can only be modeled
//! by rewriting the signed request segments of a receipt.

use core::ops::Range;

use dsig_field::Fp;
use dsig_field::fp::P as FP_MODULUS;
use dsig_field::rng::XofRng;
use dsig_field::dcbor::{self, Cbor};
use dsig_piop::{ZkVerifyError, prove_zk, verify_zk_closed};
use dsig_zkstripe::calltree::{
    CallTreeWitness, HOP_ACTION, HOP_JSON, HOP_POLICY, ReceiptError, Statement, TranscriptSigner, hop1_transcript,
    outbound_template, prove_calltree_receipt, prove_json, verify_statement,
};
use dsig_zkstripe::commit::{CommitPublicCols, CommitWitnessCols, WordSalt, segment_commit};
use dsig_zkstripe::json::{self, DeltaRows, FieldValue, Hop1Error, JsonRun, RedactedView};
use dsig_zkstripe::net::HttpError;
use dsig_zkstripe::policy::{self, Hop2Error};
use dsig_zkstripe::receipt::{RECEIPT_VERSION, Role, Segment};
use dsig_zkstripe::scenario::{self, CREDENTIAL, EMAIL, HarnessError, NOTE, PHONE};
use dsig_zkstripe::synth::SynthError;
use dsig_zkstripe::{ActionKind, CallTreeDescriptors, PublicAction, Receipt, TrustedPins, verify_zkstripe_calltree_receipt};

const CALL: [u8; 16] = *b"call-0000-000001";
const CALL2: [u8; 16] = *b"call-0000-000002";
/// The synthesized refund on the scenario's record: the full charge, which is under the cap.
const REFUND: u64 = 4200;
const SLOT: &[u8] = b"{{cap}}";

fn contains(hay: &[u8], needle: &[u8]) -> bool {
    hay.windows(needle.len()).any(|w| w == needle)
}

fn pins() -> TrustedPins {
    scenario::trusted_pins()
}

fn desc() -> CallTreeDescriptors {
    CallTreeDescriptors::load(&pins()).unwrap()
}

fn verify(signer: &TranscriptSigner, action: &PublicAction, r: &Receipt) -> Result<dsig_zkstripe::VerifiedCallTree, ReceiptError> {
    verify_zkstripe_calltree_receipt(&pins(), &signer.public_key(), action, &r.to_bytes())
}

/// One full loopback session on an existing signer, against fresh servers serving `body`.
fn session(
    signer: &mut TranscriptSigner,
    call: [u8; 16],
    body: Vec<u8>,
    kind: ActionKind,
) -> Result<(Receipt, PublicAction, CallTreeWitness), HarnessError> {
    let p = pins();
    let d = CallTreeDescriptors::load(&p).unwrap();
    let api = scenario::spawn_api(body, 0).map_err(HarnessError::Transport)?;
    let pol = scenario::spawn_policy(scenario::manifest_bytes()).map_err(HarnessError::Transport)?;
    let rf = scenario::spawn_refunds(1).map_err(HarnessError::Transport)?;
    let fetched = scenario::record_fetch(signer, &d, &p, api.addr, pol.addr, call)?;
    let mut prover_rng = XofRng::from_seed([0xA5; 32]);
    scenario::execute_and_prove(signer, &d, &p, fetched, rf.addr, kind, &mut prover_rng)
}

fn honest(seed: u8) -> (Receipt, TranscriptSigner, CallTreeWitness) {
    let mut signer = TranscriptSigner::new([seed; 32]);
    let (r, _, w) = session(&mut signer, CALL, scenario::dispute_body(NOTE), ActionKind::Refund).expect("honest run");
    (r, signer, w)
}

fn refused(e: HarnessError) -> ReceiptError {
    match e {
        HarnessError::Refused(r) => r,
        other => panic!("expected a refusal, got {other:?}"),
    }
}

/// `body` with its one occurrence of `old` replaced by `new`.
fn replaced(body: &[u8], old: &[u8], new: &[u8]) -> Vec<u8> {
    let at = body.windows(old.len()).position(|w| w == old).expect("occurrence");
    [&body[..at], new, &body[at + old.len()..]].concat()
}

/// `r` with its signed Hop-3 request rewritten by `edit`, which is given and returns the request
/// with `{{cap}}` in the credential's place. The private credential segment is kept.
fn rewrite_outbound(r: &Receipt, edit: impl FnOnce(&[u8]) -> Vec<u8>) -> Receipt {
    let edited = edit(&outbound_template(&r.hops[2]).unwrap());
    let slot = edited.windows(SLOT.len()).position(|w| w == SLOT).expect("slot kept");
    let mut parts = [edited[..slot].to_vec(), edited[slot + SLOT.len()..].to_vec()].into_iter();
    let mut out = r.clone();
    for seg in out.hops[2].segments.iter_mut() {
        if let Segment::Public { role: Role::Request, bytes, .. } = seg {
            *bytes = parts.next().expect("two public request segments");
        }
    }
    assert!(parts.next().is_none(), "two public request segments");
    out
}

/// The request with `header` (a whole line, `\r\n` included) added after the request line.
fn add_header(template: &[u8], header: &[u8]) -> Vec<u8> {
    let at = template.windows(2).position(|w| w == b"\r\n").unwrap() + 2;
    [&template[..at], header, &template[at..]].concat()
}

fn body_of(template: &[u8]) -> &[u8] {
    let at = template.windows(4).position(|w| w == b"\r\n\r\n").unwrap() + 4;
    &template[at..]
}

/// The request with its JSON body replaced and `Content-Length` restated to match.
fn with_body(template: &[u8], body: &[u8]) -> Vec<u8> {
    const KEY: &[u8] = b"Content-Length: ";
    let at = template.windows(KEY.len()).position(|w| w == KEY).unwrap() + KEY.len();
    [&template[..at], body.len().to_string().as_bytes(), b"\r\n\r\n", body].concat()
}

/// The request with `members` (each `,"key":value`) added to its JSON body.
fn add_members(template: &[u8], members: &[u8]) -> Vec<u8> {
    let body = body_of(template);
    with_body(template, &[&body[..body.len() - 1], members, b"}"].concat())
}

fn base64(bytes: &[u8]) -> Vec<u8> {
    const A: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    let mut out = Vec::new();
    for c in bytes.chunks(3) {
        let n = (c[0] as u32) << 16 | (c.get(1).copied().unwrap_or(0) as u32) << 8 | c.get(2).copied().unwrap_or(0) as u32;
        for k in 0..4usize {
            out.push(if k <= c.len() { A[((n >> (18 - 6 * k)) & 63) as usize] } else { b'=' });
        }
    }
    out
}

/// Whether some `n` consecutive bytes of `secret` occur in `hay`.
fn shares_run(hay: &[u8], secret: &[u8], n: usize) -> bool {
    secret.windows(n).any(|w| contains(hay, w))
}

/// A receipt whose signed Hop-3 request is not the synthesized one is refused by the signature;
/// re-signed by the signer, by the stranger's byte comparison; and the prover refuses to build it.
fn assert_not_synthesized(signer: &mut TranscriptSigner, witness: &CallTreeWitness, mut forged: Receipt) {
    let action = scenario::expected_action(REFUND);
    assert_eq!(verify(signer, &action, &forged).unwrap_err(), ReceiptError::BadSignature);
    signer.sign_receipt(&mut forged).unwrap();
    assert_eq!(verify(signer, &action, &forged).unwrap_err(), ReceiptError::NotAuthorized(vec!["synthesized"]));
    let e = prove_calltree_receipt(
        &desc(),
        &pins(),
        forged.call_id,
        signer.public_key(),
        forged.hops.clone(),
        forged.signature.clone(),
        witness,
        ActionKind::Refund,
        &mut XofRng::from_seed([9; 32]),
    )
    .unwrap_err();
    assert_eq!(e, ReceiptError::NotAuthorized(vec!["synthesized"]));
}

/// Prove `w` against the descriptor and verify it against the honest public inputs `pi`.
fn forged_verdict(w: &dsig_piop::Witness, pi: &dsig_piop::PublicInputs) -> Result<(), ZkVerifyError> {
    let mut rng = XofRng::from_seed([7; 32]);
    let (proof, _) = prove_zk(w, &mut rng, &mut dsig_field::Transcript::new(b"forgery")).expect("complete witness");
    verify_zk_closed(pi, &proof, &mut dsig_field::Transcript::new(b"forgery"))
}

/// The attacker's best JSON run: a missing redacted transition is stepped as if clear (its tuple
/// stays unmatched), frames pop whatever is on top, and the run may end anywhere.
fn relaxed_run(delta: &DeltaRows, bytes: &[u8], spans: &[Range<usize>], salts: &[WordSalt]) -> JsonRun {
    let n = json::TOK_ROWS;
    let red_mask = json::redaction_mask(bytes.len(), spans).unwrap();
    let cspans = json::commit_spans(bytes, spans, salts).unwrap();
    let mut ch = vec![0u64; n];
    let mut byte = vec![0u64; n];
    let mut red = vec![0u64; n];
    let mut m_bclass = vec![0u64; json::BCLASS_ROWS];
    for (i, &b) in bytes.iter().enumerate() {
        ch[i] = json::byte_class(b);
        byte[i] = b as u64;
        red[i] = red_mask[i] as u64;
        if red_mask[i] {
            m_bclass[b as usize] += 1;
        }
    }
    let (commit_pub, commit_wit) = CommitWitnessCols::build(n, &byte, &red, &cspans, salts).unwrap();
    let mut run = JsonRun {
        ch,
        byte,
        red,
        st: vec![0; n],
        nxt: vec![0; n],
        depth: vec![0; n],
        call: vec![0; n],
        ret: vec![0; n],
        ssym: vec![0; n],
        mate: vec![0; n],
        m_delta: vec![0; delta.len()],
        m_range: vec![0; json::RANGE_ROWS],
        m_bclass,
        commit_pub,
        commit_wit,
    };
    let (mut st, mut depth, mut stack) = (0u64, 0u64, Vec::new());
    for i in 0..n {
        let row = match delta.find(st, run.ch[i], run.red[i]) {
            Some((k, row)) => {
                run.m_delta[k] += 1;
                row
            }
            None => delta.find(st, run.ch[i], 0).map_or([st, run.ch[i], run.red[i], st, 0, 0, 0], |r| r.1),
        };
        let [_, _, _, nxt, call, ret, ssym] = row;
        (run.st[i], run.depth[i], run.nxt[i], run.call[i], run.ret[i], run.ssym[i]) = (st, depth, nxt, call, ret, ssym);
        if call == 1 {
            stack.push(i as u64);
        }
        if ret == 1 {
            let mate = stack.pop().unwrap_or(0);
            run.mate[i] = mate;
            if (i as u64) > mate {
                run.m_range[i - mate as usize - 1] += 1;
            }
        }
        depth = (depth + call).wrapping_sub(ret);
        st = nxt;
    }
    run
}

/// The honest run of the clear document with `span` then marked redacted: every row keeps its
/// clear transition, and a row whose redacted twin exists in `delta` is counted there instead.
fn redact_run(delta: &DeltaRows, bytes: &[u8], span: Range<usize>, salt: WordSalt) -> (JsonRun, Vec<Range<usize>>) {
    let mut run = JsonRun::honest(delta, bytes, &[], &[]).expect("clear document parses");
    let spans = vec![span.clone()];
    let salts = vec![salt];
    let cspans = json::commit_spans(bytes, &spans, &salts).unwrap();
    for i in span {
        run.red[i] = 1;
        run.m_bclass[bytes[i] as usize] += 1;
        let (k, _) = delta.find(run.st[i], run.ch[i], 0).unwrap();
        run.m_delta[k] -= 1;
        if let Some((k, row)) = delta.find(run.st[i], run.ch[i], 1)
            && row[3] == run.nxt[i]
        {
            run.m_delta[k] += 1;
        }
    }
    let (commit_pub, commit_wit) = CommitWitnessCols::build(json::TOK_ROWS, &run.byte, &run.red, &cspans, &salts).unwrap();
    run.commit_pub = commit_pub;
    run.commit_wit = commit_wit;
    (run, spans)
}

fn json_verdict(bytes: &[u8], spans: &[Range<usize>], salts: &[WordSalt], run: &JsonRun) -> Result<(), ZkVerifyError> {
    let d = desc();
    let w = run.witness(&d.json).unwrap();
    let red = json::redaction_mask(bytes.len(), spans).unwrap();
    let cspans = json::commit_spans(bytes, spans, salts).unwrap();
    let pi = RedactedView::new(bytes, &red).public_inputs(&d.json, &cspans).unwrap();
    forged_verdict(&w, &pi)
}

// ---------------------------------------------------------------------------------------------
// Honest run.

#[test]
fn honest_three_hop_receipt_verifies_and_hides_secrets() {
    let (receipt, action, signer, _witness, world) = scenario::honest_receipt(1, CALL).expect("honest run");
    let bytes = receipt.to_bytes();
    let v = verify_zkstripe_calltree_receipt(&pins(), &signer.public_key(), &scenario::expected_action(REFUND), &bytes)
        .expect("verifies");
    assert_eq!(v.action, action);
    assert_eq!((v.charge_amount, v.manifest.cap, v.redacted_spans), (4200, 5000, 3));
    eprintln!("receipt {} bytes, Hop-1 proof {} bytes (Hops 2 and 3 deterministic, 0 bytes)", bytes.len(), v.proof_bytes);
    assert!(bytes.len() < dsig_zkstripe::receipt::MAX_RECEIPT_BYTES);
    for secret in [CREDENTIAL, b"sk_live_".as_slice(), EMAIL, PHONE, NOTE, b"999999".as_slice()] {
        assert!(!contains(&bytes, secret), "receipt leaks {:?}", String::from_utf8_lossy(secret));
    }
    world.api.join().unwrap();
    world.policy.join().unwrap();
    let got = world.refunds.join().unwrap();
    // The endpoint received the signed template with the credential in its slot, and nothing else.
    assert_eq!(got[0], replaced(&outbound_template(&receipt.hops[2]).unwrap(), SLOT, CREDENTIAL));
    assert!(contains(&got[0], &[b"Authorization: Bearer ".as_slice(), CREDENTIAL].concat()), "credential injected");
    assert!(!contains(&got[0], SLOT));
    for pii in [EMAIL, PHONE, NOTE] {
        assert!(!contains(&got[0], pii), "outbound carries {:?}", String::from_utf8_lossy(pii));
    }
}

// ---------------------------------------------------------------------------------------------
// (1) JSON string-escape quote injection.

#[test]
fn t01_quote_injection_is_read_inside_the_string() {
    let body = scenario::dispute_body(NOTE);
    // A first-match scanner reads the injected amount.
    let at = body.windows(6).position(|w| w == b"amount").unwrap();
    let digits: Vec<u8> = body[at..].iter().skip_while(|b| !b.is_ascii_digit()).take_while(|b| b.is_ascii_digit()).copied().collect();
    assert_eq!(digits, b"999999");
    // The replayed run reads the top-level one, clear or redacted.
    let d = desc();
    let delta = DeltaRows::of(&d.json);
    for red in [
        vec![false; body.len()],
        json::redaction_mask(body.len(), &json::value_spans(&delta, &body, &scenario::REDACT_KEYS).unwrap()).unwrap(),
    ] {
        let fields = json::top_level_fields(&delta, &RedactedView::new(&body, &red)).unwrap();
        let amount = fields.iter().find(|f| f.key == b"amount").unwrap();
        assert_eq!(amount.value, FieldValue::Uint(4200));
    }
    // The synthesized refund is of the top-level amount; the receipt does not verify for the
    // injected one, and a signed request restated to the injected amount is not the synthesis.
    let (r, mut signer, witness) = honest(3);
    assert_eq!(verify(&signer, &scenario::expected_action(REFUND), &r).unwrap().action.amount, 4200);
    assert_eq!(verify(&signer, &scenario::expected_action(999999), &r).unwrap_err(), ReceiptError::ActionMismatch);
    let restated = rewrite_outbound(&r, |t| with_body(t, &replaced(body_of(t), b"4200", b"999999")));
    assert_not_synthesized(&mut signer, &witness, restated);
}

#[test]
fn t01_escape_crossing_a_redaction_edge_has_no_run() {
    let body = br#"{"note":"ab\"cd","amount":5}"#.to_vec();
    let at = body.windows(3).position(|w| w == br#"ab\"#).unwrap();
    let span = at..at + 3;
    let d = desc();
    let delta = DeltaRows::of(&d.json);
    let salt = [Fp::new(7), Fp::new(8), Fp::new(9), Fp::new(10)];
    assert_eq!(JsonRun::honest(&delta, &body, &[span.clone()], &[salt]).unwrap_err(), Hop1Error::NoTransition { at: at + 3 });
    let (forged, spans) = redact_run(&delta, &body, span.clone(), salt);
    assert!(json_verdict(&body, &spans, &[salt], &forged).is_err(), "forged run accepted");
    assert!(json_verdict(&body, &spans, &[salt], &relaxed_run(&delta, &body, &spans, &[salt])).is_err());
    // Staying inside the string body is accepted.
    let (fine, spans3) = redact_run(&delta, &body, at..at + 2, salt);
    assert!(json_verdict(&body, &spans3, &[salt], &fine).is_ok());
    // A redacted closing quote is refused the same way.
    let at = body.windows(4).position(|w| w == br#"cd","#).unwrap();
    let bad_span = vec![at..at + 3];
    assert!(JsonRun::honest(&delta, &body, &bad_span, &[salt]).is_err());
    assert!(json_verdict(&body, &bad_span, &[salt], &relaxed_run(&delta, &body, &bad_span, &[salt])).is_err());
}

// ---------------------------------------------------------------------------------------------
// (2) Sibling subtree value swap (call epochs).

#[test]
fn t02_swapped_sibling_frames_rejected_by_stack_and_mate_order() {
    let d = desc();
    let delta = DeltaRows::of(&d.json);
    let good = br#"{"a":[{"x":1}],"b":{"y":[2]}}"#.to_vec();
    let honest_run = JsonRun::honest(&delta, &good, &[], &[]).unwrap();
    assert!(json_verdict(&good, &[], &[], &honest_run).is_ok());
    // `[{"x":1]}`: closers of two nested frames swapped. Depths balance; sorts do not.
    let swapped = br#"{"a":[{"x":1]},"b":{"y":[2]}}"#.to_vec();
    assert!(JsonRun::honest(&delta, &swapped, &[], &[]).is_err());
    assert!(json_verdict(&swapped, &[], &[], &relaxed_run(&delta, &swapped, &[], &[])).is_err());
    // Same multiset of frames, mates crossed: `]` claims the later `{` of sibling `b`.
    let mut crossed = honest_run.clone();
    let close_a = good.iter().position(|&b| b == b']').unwrap();
    let open_b = good.iter().rposition(|&b| b == b'{').unwrap();
    crossed.m_range[close_a - crossed.mate[close_a] as usize - 1] -= 1;
    crossed.mate[close_a] = open_b as u64;
    assert!(json_verdict(&good, &[], &[], &crossed).is_err());
}

// ---------------------------------------------------------------------------------------------
// (3) Forged signer signature.

#[test]
fn t03_forged_signer_signature_rejected() {
    let (r, signer, _) = honest(4);
    let action = scenario::expected_action(REFUND);
    let mut bad = r.clone();
    bad.signature.wots[5][0] ^= 1;
    assert_eq!(verify(&signer, &action, &bad).unwrap_err(), ReceiptError::BadSignature);
    let mut bad = r.clone();
    bad.signature.leaf ^= 1;
    assert_eq!(verify(&signer, &action, &bad).unwrap_err(), ReceiptError::BadSignature);
    // Signed by another key: under victim's key it is a bad signature, under its own key the
    // caller's pinned signer key refuses it.
    let mut mallory = TranscriptSigner::new([99; 32]);
    let mut forged = r.clone();
    mallory.sign_receipt(&mut forged).unwrap();
    assert_eq!(verify(&signer, &action, &forged).unwrap_err(), ReceiptError::BadSignature);
    forged.signer_pk = mallory.public_key();
    mallory.sign_receipt(&mut forged).unwrap();
    assert_eq!(verify(&signer, &action, &forged).unwrap_err(), ReceiptError::SignerKey);
}

// ---------------------------------------------------------------------------------------------
// (4) Cross-hop call-id replay and mix-and-match.

#[test]
fn t04_cross_call_mix_and_match_rejected() {
    let (a, mut signer, _) = honest(5);
    let (b, _, _) = session(&mut signer, CALL2, scenario::dispute_body(NOTE), ActionKind::Refund).unwrap();
    let action = scenario::expected_action(REFUND);
    assert!(verify(&signer, &action, &b).is_ok());
    // A's Hop-1 transcript and proof in B: unsigned -> BadSignature; re-signed -> call-id header mismatch.
    let mut spliced = b.clone();
    spliced.hops[0] = a.hops[0].clone();
    spliced.proof = a.proof.clone();
    assert_eq!(verify(&signer, &action, &spliced).unwrap_err(), ReceiptError::BadSignature);
    signer.sign_receipt(&mut spliced).unwrap();
    assert_eq!(verify(&signer, &action, &spliced).unwrap_err(), ReceiptError::Shape { hop: HOP_JSON, what: "call id header" });
    // A's Hop-1 proof alone in B (no re-sign needed because signature covers transcript header only):
    // Fiat–Shamir transcript binds call_id and hop root.
    let mut moved = b.clone();
    moved.proof = a.proof.clone();
    assert!(matches!(verify(&signer, &action, &moved).unwrap_err(), ReceiptError::Proof { hop: HOP_JSON, .. }));
    // A's Hop-1 with its call-id header rewritten to B's: public bytes no longer open to A's root.
    let mut rewritten = b.clone();
    rewritten.hops[0] = a.hops[0].clone();
    rewritten.proof = a.proof.clone();
    if let Segment::Public { bytes, .. } = &mut rewritten.hops[0].segments[0] {
        let (ha, hb) = (dsig_zkstripe::calltree::hex(&CALL), dsig_zkstripe::calltree::hex(&CALL2));
        let at = bytes.windows(ha.len()).position(|w| w == ha).unwrap();
        bytes[at..at + hb.len()].copy_from_slice(&hb);
    }
    signer.sign_receipt(&mut rewritten).unwrap();
    assert!(matches!(verify(&signer, &action, &rewritten).unwrap_err(), ReceiptError::Proof { hop: HOP_JSON, .. }));
    // A's Hop-3 request in B names A's call: it is not B's synthesized request.
    let mut replayed = b.clone();
    replayed.hops[2] = a.hops[2].clone();
    signer.sign_receipt(&mut replayed).unwrap();
    assert_eq!(verify(&signer, &action, &replayed).unwrap_err(), ReceiptError::NotAuthorized(vec!["synthesized"]));
}

// ---------------------------------------------------------------------------------------------
// (5) An extra outbound header, carrying a secret verbatim or encoded.

#[test]
fn t05_extra_outbound_header_refused_verbatim_or_base64() {
    let (r, mut signer, witness) = honest(6);
    // Verbatim PII in a header.
    let verbatim = rewrite_outbound(&r, |t| add_header(t, &[b"X-Debug: ".as_slice(), EMAIL, b"\r\n"].concat()));
    assert_not_synthesized(&mut signer, &witness, verbatim);
    // The base64 of a secret shares no 8-byte run with it, so a scan for verbatim 8-byte windows
    // of the secrets finds nothing in these requests.
    for secret in [CREDENTIAL, EMAIL] {
        let header = [b"X-Trace: ".as_slice(), &base64(secret), b"\r\n"].concat();
        let forged = rewrite_outbound(&r, |t| add_header(t, &header));
        let request = outbound_template(&forged.hops[2]).unwrap();
        assert!(contains(&request, &header) && !shares_run(&request, secret, 8));
        assert_not_synthesized(&mut signer, &witness, forged);
    }
}

// ---------------------------------------------------------------------------------------------
// (6) A charge over the policy cap.

#[test]
fn t06_refund_is_capped_and_a_restated_amount_is_refused() {
    let body = replaced(&scenario::dispute_body(NOTE), b"4200", b"9000");
    let mut signer = TranscriptSigner::new([7; 32]);
    // The synthesized refund of a 9000 charge under a 5000 cap is 5000.
    let (r, action, _) = session(&mut signer, CALL2, body, ActionKind::Refund).unwrap();
    assert_eq!(action, scenario::expected_action(5000));
    let v = verify(&signer, &action, &r).unwrap();
    assert_eq!((v.charge_amount, v.manifest.cap, v.action.amount), (9000, 5000, 5000));
    assert!(contains(body_of(&outbound_template(&r.hops[2]).unwrap()), b"\"amount\":5000,"));
    // The signed request restated to 6000 (or to the whole charge) and re-signed: it is not the
    // synthesized request, and no caller's expected action makes it one.
    for over in [b"6000", b"9000"] {
        let mut restated = rewrite_outbound(&r, |t| with_body(t, &replaced(body_of(t), b"5000", over)));
        signer.sign_receipt(&mut restated).unwrap();
        assert_eq!(verify(&signer, &action, &restated).unwrap_err(), ReceiptError::NotAuthorized(vec!["synthesized"]));
        let claimed: u64 = core::str::from_utf8(over).unwrap().parse().unwrap();
        assert_eq!(verify(&signer, &scenario::expected_action(claimed), &restated).unwrap_err(), ReceiptError::ActionMismatch);
    }
    // A private span whose stated length would expand past the receipt limit is refused.
    let mut oversized = r.hops.clone();
    for seg in &mut oversized[0].segments {
        if let Segment::Private { len, .. } = seg {
            *len = usize::MAX;
        }
    }
    assert!(matches!(Statement::of(&oversized[0], &oversized[1], &r.call_id), Err(ReceiptError::Shape { .. })));
}

// ---------------------------------------------------------------------------------------------
// (7) Extra JSON members: a hex-encoded secret, and a secret split into 7-byte pieces. Any other
//     byte of the request changed.

#[test]
fn t07_extra_json_members_refused_hex_encoded_or_split() {
    let (r, mut signer, witness) = honest(8);
    // Verbatim PII in an extra member.
    let verbatim = rewrite_outbound(&r, |t| add_members(t, br#","contact":"jane.doe@example.com""#));
    assert_not_synthesized(&mut signer, &witness, verbatim);
    // A hex-encoded secret in an extra member: no byte run of the secret occurs in the request.
    for secret in [CREDENTIAL, EMAIL] {
        let member = [br#","reason":""#.as_slice(), &dsig_zkstripe::calltree::hex(secret), b"\""].concat();
        let forged = rewrite_outbound(&r, |t| add_members(t, &member));
        let request = outbound_template(&forged.hops[2]).unwrap();
        assert!(contains(&request, &member) && !shares_run(&request, secret, 8));
        assert_not_synthesized(&mut signer, &witness, forged);
    }
    // The whole credential, verbatim, in 7-byte pieces: no 8 consecutive secret bytes occur.
    let mut members = Vec::new();
    for (i, piece) in CREDENTIAL.chunks(7).enumerate() {
        members.extend_from_slice(format!(",\"k{i}\":\"").as_bytes());
        members.extend_from_slice(piece);
        members.push(b'"');
    }
    let split = rewrite_outbound(&r, |t| add_members(t, &members));
    let request = outbound_template(&split.hops[2]).unwrap();
    assert!(CREDENTIAL.chunks(7).all(|piece| contains(&request, piece)) && !shares_run(&request, CREDENTIAL, 8));
    assert_not_synthesized(&mut signer, &witness, split);
}

#[test]
fn t07_any_changed_outbound_byte_is_refused() {
    let (r, _, _) = honest(15);
    let (d, p, action) = (desc(), pins(), scenario::expected_action(REFUND));
    assert!(verify_statement(&d, &p, &r, &action).is_ok());
    let template = outbound_template(&r.hops[2]).unwrap();
    let slot = template.windows(SLOT.len()).position(|w| w == SLOT).unwrap();
    // One bit flipped at sampled positions outside the slot, the last byte included.
    let positions = (0..template.len()).step_by(11).chain([template.len() - 1]).filter(|i| !(slot..slot + SLOT.len()).contains(i));
    for i in positions {
        let forged = rewrite_outbound(&r, |t| {
            let mut t = t.to_vec();
            t[i] ^= 1;
            t
        });
        let e = verify_statement(&d, &p, &forged, &action).unwrap_err();
        assert!(
            matches!(e, ReceiptError::NotAuthorized(ref m) if m.as_slice() == ["synthesized"])
                || matches!(e, ReceiptError::Shape { hop: HOP_ACTION, .. }),
            "byte {i}: {e:?}"
        );
    }
    // Bytes appended, a header renamed in case, two headers swapped, a space added to the body.
    let edits: [&dyn Fn(&[u8]) -> Vec<u8>; 4] = [
        &|t| [t, b"\n".as_slice()].concat(),
        &|t| replaced(t, b"Host: ", b"host: "),
        &|t| {
            let host = b"Host: refunds.payments.local\r\n";
            let rest = replaced(t, host, b"");
            let at = rest.windows(15).position(|w| w == b"Authorization: ").unwrap();
            [&rest[..at], host, &rest[at..]].concat()
        },
        &|t| with_body(t, &replaced(body_of(t), b"\"amount\":", b"\"amount\": ")),
    ];
    for edit in edits {
        let forged = rewrite_outbound(&r, edit);
        assert_eq!(
            verify_statement(&d, &p, &forged, &action).unwrap_err(),
            ReceiptError::NotAuthorized(vec!["synthesized"])
        );
    }
}

// ---------------------------------------------------------------------------------------------
// (8) Mutated `.dsig.cbor` pin.

#[test]
fn t08_mutated_descriptor_or_pin_rejected() {
    use dsig_zkstripe::descriptors::{JSON_CBOR, POLICY_CBOR};
    let p = pins();
    for (i, src) in [JSON_CBOR, POLICY_CBOR].iter().enumerate() {
        let mut bytes = src.to_vec();
        let mid = bytes.len() / 2;
        bytes[mid] ^= 1;
        let mut set = [JSON_CBOR.to_vec(), POLICY_CBOR.to_vec()];
        set[i] = bytes;
        assert!(CallTreeDescriptors::load_bytes(&set[0], &set[1], &p).is_err(), "mutated descriptor {i} loaded");
    }
    let (r, signer, _) = honest(9);
    let action = scenario::expected_action(REFUND);
    let mut bad = r.clone();
    bad.pins[1][0] ^= 1;
    assert_eq!(verify(&signer, &action, &bad).unwrap_err(), ReceiptError::PinMismatch { hop: 1 });
    let other = TrustedPins { policy: [0x55; 32], ..p };
    assert_eq!(
        verify_zkstripe_calltree_receipt(&other, &signer.public_key(), &action, &r.to_bytes()).unwrap_err(),
        ReceiptError::PinMismatch { hop: 1 }
    );
    let swapped = TrustedPins { policy: p.json, ..p };
    let mut r2 = r.clone();
    r2.pins[1] = p.json;
    assert_eq!(verify_zkstripe_calltree_receipt(&swapped, &signer.public_key(), &action, &r2.to_bytes()).unwrap_err(), ReceiptError::Descriptor);
}

// ---------------------------------------------------------------------------------------------
// (9) Non-canonical CBOR integer & schema rejection in deterministic Hop-2 manifest.

#[test]
fn t09_non_canonical_and_invalid_manifest_rejected_deterministically() {
    let canonical = scenario::manifest_bytes();
    // `cap = 5000` is `19 13 88`; the same value in a 4-byte head is `1a 00 00 13 88`.
    let at = canonical.windows(3).position(|w| w == [0x19, 0x13, 0x88]).unwrap();
    let wide = [&canonical[..at], &[0x1a, 0x00, 0x00, 0x13, 0x88], &canonical[at + 3..]].concat();
    assert_eq!(policy::decode_manifest(&wide).unwrap_err(), Hop2Error::NonCanonical);
    assert_eq!(policy::decode_manifest(&canonical).map(|v| policy::read_manifest(&v).unwrap().cap), Ok(5000));
    // Refused at Hop-2 fetch time.
    let mut signer = TranscriptSigner::new([10; 32]);
    let srv = scenario::spawn_policy(wide.clone()).unwrap();
    assert!(matches!(
        scenario::record_hop2(&mut signer, &desc(), &pins(), srv.addr, CALL),
        Err(HarnessError::Hop2(Hop2Error::NonCanonical))
    ));
    // A receipt carrying the non-canonical manifest, re-signed, even under pins trusting its digest.
    let (mut r, mut signer, _) = honest(11);
    for seg in r.hops[1].segments.iter_mut() {
        if let Segment::Public { role: Role::Body, bytes, .. } = seg {
            *bytes = wide.clone();
        }
    }
    let trusting = TrustedPins { policy_manifest: policy::manifest_digest(&wide), ..pins() };
    r.policy_manifest = trusting.policy_manifest;
    signer.sign_receipt(&mut r).unwrap();
    assert_eq!(
        verify_zkstripe_calltree_receipt(&trusting, &signer.public_key(), &scenario::expected_action(REFUND), &r.to_bytes()).unwrap_err(),
        ReceiptError::Hop2(Hop2Error::NonCanonical)
    );
    // A canonical dCBOR manifest with cap >= 2^24 is rejected deterministically by `zkPolicyAut`.
    let huge_cap = policy::encode_manifest(policy::CAP_BOUND, &[dsig_zkstripe::ActionKind::Refund]);
    let mut r_huge = r.clone();
    for seg in r_huge.hops[1].segments.iter_mut() {
        if let Segment::Public { role: Role::Body, bytes, .. } = seg {
            *bytes = huge_cap.clone();
        }
    }
    let trusting_huge = TrustedPins { policy_manifest: policy::manifest_digest(&huge_cap), ..pins() };
    r_huge.policy_manifest = trusting_huge.policy_manifest;
    signer.sign_receipt(&mut r_huge).unwrap();
    assert!(matches!(
        verify_zkstripe_calltree_receipt(&trusting_huge, &signer.public_key(), &scenario::expected_action(REFUND), &r_huge.to_bytes()).unwrap_err(),
        ReceiptError::Hop2(Hop2Error::Rejected { .. })
    ));
    // Hop 2 carries no private segment.
    let mut r_priv = r.clone();
    let (pseg, _) = signer.private_segment(Role::Body, &canonical);
    r_priv.hops[1].segments.push(pseg);
    r_priv.policy_manifest = pins().policy_manifest;
    signer.sign_receipt(&mut r_priv).unwrap();
    assert_eq!(
        verify(&signer, &scenario::expected_action(REFUND), &r_priv).unwrap_err(),
        ReceiptError::Shape { hop: HOP_POLICY, what: "private segment" }
    );
}

// ---------------------------------------------------------------------------------------------
// (10) Truncated response body.

#[test]
fn t10_truncated_response_refused_and_rejected() {
    let mut signer = TranscriptSigner::new([12; 32]);
    let d = desc();
    let delta = DeltaRows::of(&d.json);
    let api = scenario::spawn_api(scenario::dispute_body(NOTE), 10).unwrap();
    let e = scenario::record_hop1(&mut signer, &delta, api.addr, CALL).unwrap_err();
    assert!(matches!(e, HarnessError::Http(HttpError::Length { .. })), "{e:?}");
    let full = scenario::dispute_body(NOTE);
    let cut = &full[..full.len() - 10];
    assert_eq!(JsonRun::honest(&delta, cut, &[], &[]).unwrap_err(), Hop1Error::NoTransition { at: cut.len() });
    let at = full.windows(7).position(|w| w == b",\"phone").unwrap();
    let open = &full[..at];
    assert_eq!(JsonRun::honest(&delta, open, &[], &[]).unwrap_err(), Hop1Error::Unterminated { state: 0, depth: 1 });
    assert!(json_verdict(open, &[], &[], &relaxed_run(&delta, open, &[], &[])).is_err());
    assert!(json_verdict(cut, &[], &[], &relaxed_run(&delta, cut, &[], &[])).is_err());
    // A receipt whose Hop-1 body is cut, re-signed.
    let (mut r, mut signer, _) = honest(13);
    let last = r.hops[0].segments.iter().rposition(|s| s.role() == Role::Body).unwrap();
    if let Segment::Public { bytes, .. } = &mut r.hops[0].segments[last] {
        bytes.truncate(bytes.len() - 2);
    }
    signer.sign_receipt(&mut r).unwrap();
    let e = verify(&signer, &scenario::expected_action(REFUND), &r).unwrap_err();
    assert!(matches!(e, ReceiptError::Proof { hop: HOP_JSON, .. } | ReceiptError::Hop1(Hop1Error::Unterminated { .. })), "{e:?}");
}

// ---------------------------------------------------------------------------------------------
// (12) In-circuit Poseidon2 binding negative control: substituted redacted span in Hop 1 under a
//      GENUINE XMSS transcript signature!

#[test]
fn t12_substituted_redacted_span_in_json_rejected_under_valid_signature() {
    let d = desc();
    let delta = DeltaRows::of(&d.json);
    let p = pins();
    let (base, mut signer, witness) = honest(22);
    let action = scenario::expected_action(REFUND);

    // Build a malicious unescaped quote-injection payload of the EXACT same length as NOTE.
    let unescaped_injection = br#"x","amount":999999,"y":"zzzzzzz"#;
    assert_eq!(unescaped_injection.len(), NOTE.len());
    let bad_body = scenario::dispute_body(unescaped_injection);
    let note_idx = witness.redacted.iter().position(|op| op.bytes == NOTE).expect("note redacted");
    let note_salt = witness.redacted[note_idx].salt;
    let real_bad_commit = segment_commit(unescaped_injection, &note_salt);

    // Broker signs the Hop-1 transcript committing to the REAL unescaped-quote bytes in the note
    // span (Hop 3 is untouched).
    let mut doctored = base.clone();
    let mut red_seen = 0usize;
    for seg in doctored.hops[0].segments.iter_mut() {
        if let Segment::Private { role: Role::Body, commitment, .. } = seg {
            if red_seen == note_idx {
                *commitment = real_bad_commit;
            }
            red_seen += 1;
        }
    }
    signer.sign_receipt(&mut doctored).unwrap();
    assert!(dsig_agg::xmss::verify(&signer.public_key(), &doctored.header_message(), &doctored.signature));

    let st = Statement::of(&doctored.hops[0], &doctored.hops[1], &doctored.call_id).unwrap();
    let spans: Vec<Range<usize>> = st.redacted.iter().map(|s| s.start..s.start + s.len).collect();
    let red_salts: Vec<WordSalt> = witness.redacted.iter().map(|o| o.salt).collect();

    // Sanity: the real unescaped-quote body has NO satisfying JsonRun.
    assert!(JsonRun::honest(&delta, &bad_body, &spans, &red_salts).is_err());

    // Malicious prover substitutes benign `'a'` bytes of the exact same length for the note span
    // so `JsonRun::honest` succeeds!
    let benign_note = vec![b'a'; NOTE.len()];
    let benign_body = scenario::dispute_body(&benign_note);
    let mut forged_run = JsonRun::honest(&delta, &benign_body, &spans, &red_salts).expect("benign body parses");
    let mut rng = XofRng::from_seed([0x22; 32]);

    // Attack (a): prove with benign body's own commitments against the signed real commitment.
    let mut t = hop1_transcript(&doctored.call_id, &doctored.signer_pk, &doctored.hops[0]);
    let mut receipt_a = doctored.clone();
    receipt_a.proof = prove_json(&d.json, &forged_run, &mut t, &mut rng).unwrap();
    assert!(
        matches!(
            verify_zkstripe_calltree_receipt(&p, &signer.public_key(), &action, &receipt_a.to_bytes()),
            Err(ReceiptError::Proof { hop: HOP_JSON, .. })
        ),
        "substituted redacted span accepted in Hop 1 (attack a)"
    );

    // Attack (b): overwrite `forged_run.commit_pub` with the REAL signed commitment of the
    // unescaped-quote payload while keeping the benign `'a'` bytes in `tok.byte`.
    forged_run.commit_pub = CommitPublicCols::build(json::TOK_ROWS, &st.redacted).unwrap();
    let mut t = hop1_transcript(&doctored.call_id, &doctored.signer_pk, &doctored.hops[0]);
    let mut receipt_b = doctored.clone();
    receipt_b.proof = prove_json(&d.json, &forged_run, &mut t, &mut rng).unwrap();
    assert!(
        matches!(
            verify_zkstripe_calltree_receipt(&p, &signer.public_key(), &action, &receipt_b.to_bytes()),
            Err(ReceiptError::Proof { hop: HOP_JSON, .. })
        ),
        "substituted redacted span accepted in Hop 1 (attack b)"
    );
}

// ---------------------------------------------------------------------------------------------
// (13) Mutated private commitments & non-canonical field limb rejection.

#[test]
fn t13_mutated_private_commitments_rejected() {
    let (r, mut signer, _) = honest(23);
    let action = scenario::expected_action(REFUND);

    // (a) Flip 1 limb of a Hop-1 redacted commitment: unsigned -> BadSignature; re-signed -> Proof(HOP_JSON).
    let mut bad1 = r.clone();
    for seg in bad1.hops[0].segments.iter_mut() {
        if let Segment::Private { role: Role::Body, commitment, .. } = seg {
            commitment[0] = commitment[0] + Fp::ONE;
            break;
        }
    }
    assert_eq!(verify(&signer, &action, &bad1).unwrap_err(), ReceiptError::BadSignature);
    signer.sign_receipt(&mut bad1).unwrap();
    assert!(matches!(verify(&signer, &action, &bad1).unwrap_err(), ReceiptError::Proof { hop: HOP_JSON, .. }));

    // (b) Non-canonical `Fp` limb (`>= FP_MODULUS`) inside a private segment fails strict decode.
    let mut cbor = dcbor::decode(&r.to_bytes()).unwrap();
    if let Cbor::Array(ref mut top) = cbor
        && let Cbor::Array(ref mut hops) = top[5]
        && let Cbor::Array(ref mut segs) = hops[0]
        && let Cbor::Array(ref mut seg) = segs[1]
        && let Cbor::Array(ref mut limbs) = seg[3]
    {
        limbs[0] = Cbor::Uint(FP_MODULUS);
    }
    let mut raw = Vec::new();
    dcbor::encode(&cbor, &mut raw);
    assert_eq!(
        verify_zkstripe_calltree_receipt(&pins(), &signer.public_key(), &action, &raw).unwrap_err(),
        ReceiptError::Malformed
    );
}

// ---------------------------------------------------------------------------------------------
// (14) The action kind selects the template and is bound by the policy manifest.

#[test]
fn t14_action_kind_is_bound_by_template_and_policy() {
    let mut signer = TranscriptSigner::new([24; 32]);
    let (r, action, _) = session(&mut signer, CALL, scenario::dispute_body(NOTE), ActionKind::Webhook).unwrap();
    let webhook = PublicAction { kind: ActionKind::Webhook, ..scenario::expected_action(REFUND) };
    assert_eq!(action, webhook);
    assert!(outbound_template(&r.hops[2]).unwrap().starts_with(b"POST /v1/webhooks HTTP/1.1\r\n"));
    assert!(verify(&signer, &webhook, &r).is_ok());
    // The same receipt is not a refund.
    assert_eq!(
        verify(&signer, &scenario::expected_action(REFUND), &r).unwrap_err(),
        ReceiptError::NotAuthorized(vec!["synthesized"])
    );
    // Under a manifest that allows refunds only, a webhook is refused before anything is sent.
    let manifest = policy::encode_manifest(5000, &[ActionKind::Refund]);
    let p = TrustedPins { policy_manifest: policy::manifest_digest(&manifest), ..pins() };
    let d = CallTreeDescriptors::load(&p).unwrap();
    let api = scenario::spawn_api(scenario::dispute_body(NOTE), 0).unwrap();
    let pol = scenario::spawn_policy(manifest).unwrap();
    let rf = scenario::spawn_refunds(1).unwrap();
    let fetched = scenario::record_fetch(&mut signer, &d, &p, api.addr, pol.addr, CALL2).unwrap();
    let e = scenario::execute_and_prove(&mut signer, &d, &p, fetched, rf.addr, ActionKind::Webhook, &mut XofRng::from_seed([1; 32]))
        .unwrap_err();
    assert!(matches!(refused(e), ReceiptError::NotAuthorized(_)));
    assert!(rf.received.lock().unwrap().is_empty(), "a refused action reached the wire");
}

// ---------------------------------------------------------------------------------------------
// (15) A record field outside the template charset has no outbound request.

#[test]
fn t15_record_fields_outside_the_charset_have_no_request() {
    let mut signer = TranscriptSigner::new([25; 32]);
    let base = scenario::dispute_body(NOTE);
    for (old, new, field) in [
        (b"cus_9xQ".as_slice(), b"cus-9xQ".as_slice(), "customer"),
        (b"cus_9xQ".as_slice(), br#"cu\"9xQ"#.as_slice(), "customer"),
        (b"ch_3Qx".as_slice(), b"ch.3Qx".as_slice(), "charge"),
    ] {
        let e = session(&mut signer, CALL, replaced(&base, old, new), ActionKind::Refund).unwrap_err();
        assert_eq!(refused(e), ReceiptError::Hop3(SynthError::FieldRejected(field)));
    }
    // A record whose dispute is closed is refused by the authorization program.
    let closed = replaced(&base, b"needs_response", b"won");
    let e = session(&mut signer, CALL, closed, ActionKind::Refund).unwrap_err();
    assert_eq!(refused(e), ReceiptError::NotAuthorized(vec!["dispute_open"]));
}

// ---------------------------------------------------------------------------------------------
// Receipt codec.

#[test]
fn receipt_codec_is_strict() {
    let (r, signer, _) = honest(14);
    let bytes = r.to_bytes();
    assert_eq!(Receipt::from_bytes(&bytes).as_ref(), Some(&r));
    let action = scenario::expected_action(REFUND);
    assert_eq!(
        verify_zkstripe_calltree_receipt(&pins(), &signer.public_key(), &action, &bytes[..bytes.len() - 1]).unwrap_err(),
        ReceiptError::Malformed
    );
    let mut trailing = bytes.clone();
    trailing.push(0);
    assert_eq!(
        verify_zkstripe_calltree_receipt(&pins(), &signer.public_key(), &action, &trailing).unwrap_err(),
        ReceiptError::Malformed
    );
    // One HVZK proof (Hop 1 JSON), itself strictly encoded.
    let z = dsig_piop::ZkPiopProof::from_bytes(&r.proof).expect("proof decodes");
    assert_eq!(z.to_bytes(), r.proof);
    assert!(dsig_piop::ZkPiopProof::from_bytes(&r.proof[..r.proof.len() - 1]).is_err());
    assert!(dsig_piop::ZkPiopProof::from_bytes(&[r.proof.as_slice(), &[0]].concat()).is_err());
    // A corrupted proof is refused without needing re-signing.
    let mut bad = r.clone();
    let mid = bad.proof.len() / 2;
    bad.proof[mid] ^= 1;
    assert!(matches!(verify(&signer, &action, &bad).unwrap_err(), ReceiptError::Proof { hop: HOP_JSON, .. }));
    // The previous version number, and the previous version's shape (a proof array) under the
    // current number, are both refused.
    let reencode = |edit: &dyn Fn(&mut Vec<Cbor>)| {
        let Some(Cbor::Array(mut top)) = dcbor::decode(&bytes) else { panic!("receipt is an array") };
        edit(&mut top);
        let mut raw = Vec::new();
        dcbor::encode(&Cbor::Array(top), &mut raw);
        raw
    };
    assert_eq!(Receipt::from_bytes(&reencode(&|_| {})).as_ref(), Some(&r));
    let old_version = reencode(&|top| {
        assert_eq!(top[0], Cbor::Uint(RECEIPT_VERSION));
        top[0] = Cbor::Uint(RECEIPT_VERSION - 1);
    });
    let old_shape = reencode(&|top| top[6] = Cbor::Array(vec![top[6].clone(), top[6].clone()]));
    for raw in [old_version, old_shape] {
        assert_eq!(Receipt::from_bytes(&raw), None);
        assert_eq!(
            verify_zkstripe_calltree_receipt(&pins(), &signer.public_key(), &action, &raw).unwrap_err(),
            ReceiptError::Malformed
        );
    }
}
