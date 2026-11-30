//! The call-tree receipt against an honest run and ten tamper classes.
//!
//! Each class is attacked where it can be: the notary refuses to act on it (enforcement), a
//! forged witness is refused by the descriptor (the proof cannot be made), and a stranger's
//! [`verify_zkstripe_calltree_receipt`] refuses a receipt carrying it. Where the signature alone
//! would refuse a doctored receipt, the test also re-signs it with the notary's own key (a
//! notary that signs whatever it is handed) to show that the proofs and the statement checks
//! refuse it as well.

use dsig_field::Fp;
use dsig_field::rng::XofRng;
use dsig_piop::{ZkVerifyError, prove_zk, verify_zk_closed};
use dsig_zkstripe::calltree::{HOP_ACTION, HOP_JSON, HOP_POLICY, ReceiptError, Statement, proof_transcript, prove_exfil, statement_root};
use dsig_zkstripe::exfil::{self, ExfilRun, Hop3Error};
use dsig_zkstripe::json::{self, DeltaRows, FieldValue, Hop1Error, JsonRun, RedactedView};
use dsig_zkstripe::net::HttpError;
use dsig_zkstripe::policy::{self, Hop2Error};
use dsig_zkstripe::receipt::{Role, Segment};
use dsig_zkstripe::scenario::{self, CREDENTIAL, EMAIL, NOTE, PHONE, REFUND_HOST};
use dsig_zkstripe::{
    CallTreeDescriptors, CapToken, KeygateNotary, NotaryError, PublicAction, Receipt, TrustedPins, verify_zkstripe_calltree_receipt,
};

const CALL: [u8; 16] = *b"call-0000-000001";
const CALL2: [u8; 16] = *b"call-0000-000002";

fn contains(hay: &[u8], needle: &[u8]) -> bool {
    hay.windows(needle.len()).any(|w| w == needle)
}

fn pins() -> TrustedPins {
    scenario::trusted_pins()
}

fn desc() -> CallTreeDescriptors {
    CallTreeDescriptors::load(&pins()).unwrap()
}

fn verify(n: &KeygateNotary, action: &PublicAction, r: &Receipt) -> Result<dsig_zkstripe::VerifiedCallTree, ReceiptError> {
    verify_zkstripe_calltree_receipt(&pins(), &n.public_key(), action, &r.to_bytes())
}

/// One full session on an existing notary, against fresh servers serving `body`.
fn session(
    n: &mut KeygateNotary,
    read: &CapToken,
    refund: &CapToken,
    call: [u8; 16],
    body: Vec<u8>,
    template: impl Fn(&[u8; 16]) -> Vec<u8>,
) -> Result<(Receipt, PublicAction), NotaryError> {
    let api = scenario::spawn_api(body, 0).map_err(NotaryError::Transport)?;
    let pol = scenario::spawn_policy(scenario::manifest_bytes()).map_err(NotaryError::Transport)?;
    let rf = scenario::spawn_refunds(1).map_err(NotaryError::Transport)?;
    let (mut s, _) = scenario::fetch(n, read, api.addr, pol.addr, call)?;
    n.execute(&mut s, refund, rf.addr, REFUND_HOST, &template(&call))
}

fn refund_of(amount: u64, extra: &'static [u8]) -> impl Fn(&[u8; 16]) -> Vec<u8> {
    move |call| scenario::refund_template(call, &scenario::refund_body(amount, b"cus_9xQ", extra))
}

fn honest(seed: u8) -> (Receipt, KeygateNotary, CapToken, CapToken) {
    let (mut n, read, refund) = scenario::notary(seed);
    let (r, _) = session(&mut n, &read, &refund, CALL, scenario::dispute_body(NOTE), refund_of(1200, b"")).expect("honest run");
    (r, n, read, refund)
}

fn refused(e: NotaryError) -> ReceiptError {
    match e {
        NotaryError::Refused(r) => r,
        other => panic!("expected a refusal, got {other:?}"),
    }
}

/// Prove `w` against the descriptor and verify it against the honest public inputs `pi`.
fn forged_verdict(w: &dsig_piop::Witness, pi: &dsig_piop::PublicInputs) -> Result<(), ZkVerifyError> {
    let mut rng = XofRng::from_seed([7; 32]);
    let (proof, _) = prove_zk(w, &mut rng, &mut dsig_field::Transcript::new(b"forgery")).expect("complete witness");
    verify_zk_closed(pi, &proof, &mut dsig_field::Transcript::new(b"forgery"))
}

/// The attacker's best run: a missing redacted transition is stepped as if clear (its tuple
/// stays unmatched), frames pop whatever is on top, and the run may end anywhere.
fn relaxed_run(delta: &DeltaRows, bytes: &[u8], red: &[bool]) -> JsonRun {
    let n = json::TOK_ROWS;
    let mut run = JsonRun {
        ch: vec![0; n],
        red: vec![0; n],
        st: vec![0; n],
        nxt: vec![0; n],
        depth: vec![0; n],
        call: vec![0; n],
        ret: vec![0; n],
        ssym: vec![0; n],
        mate: vec![0; n],
        m_delta: vec![0; delta.len()],
        m_range: vec![0; json::RANGE_ROWS],
    };
    for (i, &b) in bytes.iter().enumerate() {
        run.ch[i] = json::byte_class(b);
        run.red[i] = red[i] as u64;
    }
    let (mut st, mut depth, mut stack) = (0u64, 0u64, Vec::new());
    for i in 0..n {
        let row = match delta.find(st, run.ch[i], run.red[i]) {
            Some((k, row)) => {
                run.m_delta[k] += 1;
                row
            }
            // No transition at all: stay put; the tuple is left unmatched.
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
fn redact_run(delta: &DeltaRows, bytes: &[u8], span: core::ops::Range<usize>) -> (JsonRun, Vec<bool>) {
    let clear = vec![false; bytes.len()];
    let mut run = JsonRun::honest(delta, bytes, &clear).expect("clear document parses");
    let mut red = clear;
    for i in span {
        red[i] = true;
        run.red[i] = 1;
        let (k, _) = delta.find(run.st[i], run.ch[i], 0).unwrap();
        run.m_delta[k] -= 1;
        if let Some((k, row)) = delta.find(run.st[i], run.ch[i], 1)
            && row[3] == run.nxt[i]
        {
            run.m_delta[k] += 1;
        }
    }
    (run, red)
}

fn json_verdict(bytes: &[u8], red: &[bool], run: &JsonRun) -> Result<(), ZkVerifyError> {
    let d = desc();
    let w = run.witness(&d.json).unwrap();
    let pi = RedactedView::new(bytes, red).public_inputs(&d.json).unwrap();
    forged_verdict(&w, &pi)
}

fn exfil_verdict(run: &ExfilRun) -> Result<(), ZkVerifyError> {
    let d = desc();
    let w = run.witness(&d.exfil).unwrap();
    let pi = exfil::public_inputs(&d.exfil, &run.outbound, &run.lengths).unwrap();
    forged_verdict(&w, &pi)
}

/// Mismatch witnesses where they exist; a leaking window gets `fill(row, chunk_bytes)`.
fn exfil_run_with(outbound: &[u8], secrets: &[&[u8]], fill: impl Fn(&mut ExfilRun, usize, usize, usize, &[u8])) -> ExfilRun {
    let lengths: Vec<usize> = secrets.iter().map(|s| s.len()).collect();
    let chunks = exfil::chunk_layout(&lengths).unwrap();
    let wins = exfil::windows(&chunks, outbound.len()).unwrap();
    // Start from a harmless template of the same length so every window has a witness, then
    // put the real bytes back and repair the rows the attacker must lie about.
    let harmless: Vec<u8> = outbound.iter().map(|_| b'~').collect();
    let mut run = ExfilRun::honest(&harmless, secrets).expect("no secret is all tildes");
    run.outbound = outbound.to_vec();
    run.out_m = vec![0; exfil::OUT_ROWS];
    run.sec_m = vec![0; exfil::SEC_ROWS];
    let base: Vec<usize> = chunks.iter().scan(0, |a, c| {
        let b = *a;
        *a += c.2;
        Some(b)
    }).collect();
    for (r, &(c, start)) in wins.iter().enumerate() {
        let (s, off, len) = chunks[c];
        let bytes = &secrets[s][off..off + len];
        match (0..len).find(|&k| outbound[start + k] != bytes[k]) {
            Some(k) => {
                let (ov, sv) = (outbound[start + k] as u64, bytes[k] as u64);
                (run.k[r], run.ov[r], run.sv[r]) = (k as u64, ov, sv);
                run.inv[r] = (Fp::new(ov) - Fp::new(sv)).inverse();
                run.out_m[start + k] += 1;
                run.sec_m[base[c] + k] += 1;
            }
            None => fill(&mut run, r, start, base[c], bytes),
        }
    }
    run
}

// ---------------------------------------------------------------------------------------------
// Honest run.

#[test]
fn honest_three_hop_receipt_verifies_and_hides_secrets() {
    let (receipt, action, n, world) = scenario::honest_receipt(1, CALL, 1200).expect("honest run");
    let bytes = receipt.to_bytes();
    let v = verify_zkstripe_calltree_receipt(&pins(), &n.public_key(), &scenario::expected_action(1200), &bytes).expect("verifies");
    assert_eq!(v.action, action);
    assert_eq!((v.charge_amount, v.manifest.cap, v.redacted_spans), (4200, 5000, 3));
    eprintln!("receipt {} bytes, proofs {:?}, guarded bytes {}", bytes.len(), v.proof_bytes, v.guarded_bytes);
    assert!(bytes.len() < dsig_zkstripe::receipt::MAX_RECEIPT_BYTES);
    for secret in [CREDENTIAL, b"sk_live_".as_slice(), EMAIL, PHONE, NOTE, b"999999".as_slice()] {
        assert!(!contains(&bytes, secret), "receipt leaks {:?}", String::from_utf8_lossy(secret));
    }
    world.api.join().unwrap();
    world.policy.join().unwrap();
    let got = world.refunds.join().unwrap();
    assert!(contains(&got[0], &[b"Authorization: Bearer ".as_slice(), CREDENTIAL].concat()), "credential injected");
    assert!(!contains(&got[0], b"{{cap}}"));
}

#[test]
fn capability_caveats_bind_host_method_and_path() {
    let (mut n, read, _) = scenario::notary(2);
    let api = scenario::spawn_api(scenario::dispute_body(NOTE), 0).unwrap();
    let mut s = n.open(CALL);
    // The read token does not reach the refunds endpoint or another path.
    assert!(matches!(n.fetch_record(&mut s, &read, api.addr, REFUND_HOST, scenario::DISPUTE_PATH), Err(NotaryError::Capability)));
    assert!(matches!(n.fetch_record(&mut s, &read, api.addr, scenario::API_HOST, "/v1/balance"), Err(NotaryError::Capability)));
    // A caveat cannot be dropped: the tag no longer verifies.
    let mut widened = read.clone();
    widened.caveats.pop();
    assert!(matches!(n.fetch_record(&mut s, &widened, api.addr, scenario::API_HOST, scenario::DISPUTE_PATH), Err(NotaryError::Capability)));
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
    for red in [vec![false; body.len()], json::redaction_mask(body.len(), &json::value_spans(&delta, &body, &scenario::REDACT_KEYS).unwrap()).unwrap()] {
        let fields = json::top_level_fields(&delta, &RedactedView::new(&body, &red)).unwrap();
        let amount = fields.iter().find(|f| f.key == b"amount").unwrap();
        assert_eq!(amount.value, FieldValue::Uint(4200));
    }
    // The notary refuses a refund of the injected amount; a receipt for 1200 does not verify
    // as a refund of 999999.
    let (r, mut n, read, refund) = honest(3);
    let e = session(&mut n, &read, &refund, CALL2, body, refund_of(999999, b"")).unwrap_err();
    assert!(matches!(refused(e), ReceiptError::NotAuthorized(m) if m.contains(&"within_cap") && m.contains(&"within_charge")));
    assert_eq!(verify(&n, &scenario::expected_action(999999), &r).unwrap_err(), ReceiptError::ActionMismatch);
}

#[test]
fn t01_escape_crossing_a_redaction_edge_has_no_run() {
    // Redact `ab\` of the note `ab\"cd` but leave the escaped quote clear: a stranger replaying
    // the clear bytes would see the quote close the string.
    let body = br#"{"note":"ab\"cd","amount":5}"#.to_vec();
    let at = body.windows(3).position(|w| w == br#"ab\"#).unwrap();
    let red = json::redaction_mask(body.len(), core::slice::from_ref(&(at..at + 3))).unwrap();
    let d = desc();
    let delta = DeltaRows::of(&d.json);
    assert_eq!(JsonRun::honest(&delta, &body, &red).unwrap_err(), Hop1Error::NoTransition { at: at + 3 });
    // The attacker keeps the clear run under the redaction: the backslash's tuple (redacted,
    // entering the clear escape state 2) is in no transition row, and `delta` refuses.
    let (forged, red2) = redact_run(&delta, &body, at..at + 3);
    assert_eq!(red2, red);
    assert!(json_verdict(&body, &red, &forged).is_err(), "forged run accepted");
    assert!(json_verdict(&body, &red, &relaxed_run(&delta, &body, &red)).is_err());
    // The same construction on a span that stays inside the string body is accepted.
    let (fine, red3) = redact_run(&delta, &body, at..at + 2);
    assert!(json_verdict(&body, &red3, &fine).is_ok());
    // A redacted closing quote is refused the same way.
    let at = body.windows(4).position(|w| w == br#"cd","#).unwrap();
    let red = json::redaction_mask(body.len(), core::slice::from_ref(&(at..at + 3))).unwrap();
    assert!(JsonRun::honest(&delta, &body, &red).is_err());
    assert!(json_verdict(&body, &red, &relaxed_run(&delta, &body, &red)).is_err());
}

// ---------------------------------------------------------------------------------------------
// (2) Sibling subtree value swap (call epochs).

#[test]
fn t02_swapped_sibling_frames_rejected_by_stack_and_mate_order() {
    let d = desc();
    let delta = DeltaRows::of(&d.json);
    let good = br#"{"a":[{"x":1}],"b":{"y":[2]}}"#.to_vec();
    let clear = vec![false; good.len()];
    let honest_run = JsonRun::honest(&delta, &good, &clear).unwrap();
    assert!(json_verdict(&good, &clear, &honest_run).is_ok());
    // `[{"x":1]}`: the closers of two nested frames swapped. Depths balance; sorts do not.
    let swapped = br#"{"a":[{"x":1]},"b":{"y":[2]}}"#.to_vec();
    assert!(JsonRun::honest(&delta, &swapped, &clear).is_err());
    assert!(json_verdict(&swapped, &clear, &relaxed_run(&delta, &swapped, &clear)).is_err());
    // Same multiset of frames, mates crossed: the `]` claims the later `{` of the sibling `b`.
    let mut crossed = honest_run.clone();
    let close_a = good.iter().position(|&b| b == b']').unwrap();
    let open_b = good.iter().rposition(|&b| b == b'{').unwrap();
    crossed.m_range[close_a - crossed.mate[close_a] as usize - 1] -= 1;
    crossed.mate[close_a] = open_b as u64;
    assert!(json_verdict(&good, &clear, &crossed).is_err());
}

// ---------------------------------------------------------------------------------------------
// (3) Forged notary signature.

#[test]
fn t03_forged_notary_signature_rejected() {
    let (r, n, _, _) = honest(4);
    let action = scenario::expected_action(1200);
    let mut bad = r.clone();
    bad.signature.wots[5][0] ^= 1;
    assert_eq!(verify(&n, &action, &bad).unwrap_err(), ReceiptError::BadSignature);
    let mut bad = r.clone();
    bad.signature.leaf ^= 1;
    assert_eq!(verify(&n, &action, &bad).unwrap_err(), ReceiptError::BadSignature);
    // Signed by another key: under the victim's key it is a bad signature, under its own key
    // the caller's pinned notary key refuses it.
    let (mut mallory, _, _) = scenario::notary(99);
    let mut forged = r.clone();
    mallory.sign(&mut forged).unwrap();
    assert_eq!(verify(&n, &action, &forged).unwrap_err(), ReceiptError::BadSignature);
    forged.notary_pk = mallory.public_key();
    mallory.sign(&mut forged).unwrap();
    assert_eq!(verify(&n, &action, &forged).unwrap_err(), ReceiptError::NotaryKey);
}

// ---------------------------------------------------------------------------------------------
// (4) Cross-hop call-id replay and mix-and-match.

#[test]
fn t04_cross_call_mix_and_match_rejected() {
    let (a, mut n, read, refund) = honest(5);
    let (b, _) = session(&mut n, &read, &refund, CALL2, scenario::dispute_body(NOTE), refund_of(1200, b"")).unwrap();
    let action = scenario::expected_action(1200);
    assert!(verify(&n, &action, &b).is_ok());
    // A's Hop-1 transcript and proof in B: unsigned it is refused by the signature; re-signed,
    // by the call-id header of the spliced request.
    let mut spliced = b.clone();
    spliced.hops[0] = a.hops[0].clone();
    spliced.proofs[0] = a.proofs[0].clone();
    assert_eq!(verify(&n, &action, &spliced).unwrap_err(), ReceiptError::BadSignature);
    n.sign(&mut spliced).unwrap();
    assert_eq!(verify(&n, &action, &spliced).unwrap_err(), ReceiptError::Shape { hop: HOP_JSON, what: "call id header" });
    // A's Hop-1 proof alone in B (B's own transcript): its Fiat–Shamir transcript names A's
    // call and A's segment root.
    let mut moved = b.clone();
    moved.proofs[0] = a.proofs[0].clone();
    n.sign(&mut moved).unwrap();
    assert!(matches!(verify(&n, &action, &moved).unwrap_err(), ReceiptError::Proof { hop: HOP_JSON, .. }));
    // A's whole Hop-1 with its call-id header rewritten to B's: the public bytes no longer
    // open to the root A's proof is bound to.
    let mut rewritten = b.clone();
    rewritten.hops[0] = a.hops[0].clone();
    rewritten.proofs[0] = a.proofs[0].clone();
    if let Segment::Public { bytes, .. } = &mut rewritten.hops[0].segments[0] {
        let (ha, hb) = (dsig_zkstripe::calltree::hex(&CALL), dsig_zkstripe::calltree::hex(&CALL2));
        let at = bytes.windows(ha.len()).position(|w| w == ha).unwrap();
        bytes[at..at + hb.len()].copy_from_slice(&hb);
    }
    n.sign(&mut rewritten).unwrap();
    assert!(matches!(verify(&n, &action, &rewritten).unwrap_err(), ReceiptError::Proof { hop: HOP_JSON, .. }));
    // Proofs swapped between hops are refused by shape.
    let mut swapped = b.clone();
    swapped.proofs.swap(0, 2);
    n.sign(&mut swapped).unwrap();
    assert!(matches!(verify(&n, &action, &swapped).unwrap_err(), ReceiptError::Proof { hop: HOP_JSON, .. }));
}

// ---------------------------------------------------------------------------------------------
// (5) Omitted outbound header span (`window_degree`).

#[test]
fn t05_omitted_outbound_header_windows_rejected_by_window_degree() {
    // The agent hides the customer's e-mail in a header of the outbound request.
    let template = |call: &[u8; 16]| {
        let t = scenario::refund_template(call, &scenario::refund_body(1200, b"cus_9xQ", b""));
        let at = t.windows(2).position(|w| w == b"\r\n").unwrap() + 2;
        [&t[..at], b"X-Debug: ".as_slice(), EMAIL, b"\r\n", &t[at..]].concat()
    };
    let (_, mut n, read, refund) = honest(6);
    let e = refused(session(&mut n, &read, &refund, CALL2, scenario::dispute_body(NOTE), template).unwrap_err());
    assert!(matches!(e, ReceiptError::Hop3(Hop3Error::Exfiltration { .. })), "{e:?}");
    // A prover that leaves the header's leaking windows out (no check row, multiplicity 0).
    let out = template(&CALL);
    let secrets: [&[u8]; 4] = [CREDENTIAL, CREDENTIAL, EMAIL, PHONE];
    let omitted = exfil_run_with(&out, &secrets, |run, r, _, _, _| {
        run.live[r] = 0;
        run.win_m[r] = 0;
    });
    assert!(exfil_verdict(&omitted).is_err(), "omitted windows accepted");
    // The same run with the pin satisfied (multiplicity 1, still no check row) is refused by the
    // cover pull instead: the window is enumerated and nothing covers it.
    let mut pinned = omitted.clone();
    let enumerated = exfil::windows(&exfil::chunk_layout(&pinned.lengths).unwrap(), out.len()).unwrap().len();
    for r in 0..enumerated {
        if pinned.live[r] == 0 {
            pinned.win_m[r] = 1;
        }
    }
    assert!(exfil_verdict(&pinned).is_err());
    // Honest bytes, honest run: accepted (the forgeries above differ only at leaking windows).
    let clean = scenario::refund_template(&CALL, &scenario::refund_body(1200, b"cus_9xQ", b""));
    assert!(exfil_verdict(&ExfilRun::honest(&clean, &secrets).unwrap()).is_ok());
}

// ---------------------------------------------------------------------------------------------
// (6) Amount over the policy cap.

#[test]
fn t06_amount_over_cap_refused_and_rejected() {
    // A dispute over 9000: refunding 6000 is within the charge, over the 5000 cap.
    let body = scenario::dispute_body(NOTE).windows(4).position(|w| w == b"4200").map(|at| {
        let mut b = scenario::dispute_body(NOTE);
        b[at..at + 4].copy_from_slice(b"9000");
        b
    }).unwrap();
    let (mut n, read, refund) = scenario::notary(7);
    let e = refused(session(&mut n, &read, &refund, CALL, body.clone(), refund_of(6000, b"")).unwrap_err());
    assert_eq!(e, ReceiptError::NotAuthorized(vec!["within_cap"]));
    // A notary that skips its own authorization: take the receipt for 1200 on this record,
    // rewrite the body to 6000, re-prove Hop 3 honestly for the new template and re-sign.
    let (mut r, _) = session(&mut n, &read, &refund, CALL2, body, refund_of(1200, b"")).unwrap();
    for s in r.hops[2].segments.iter_mut() {
        if let Segment::Public { role: Role::Request, bytes, .. } = s
            && let Some(at) = bytes.windows(4).position(|w| w == b"1200")
        {
            bytes[at..at + 4].copy_from_slice(b"6000");
        }
    }
    let d = desc();
    let st = Statement::of(&r.hops, &r.call_id, &DeltaRows::of(&d.json)).unwrap();
    let spans = json::value_spans(&DeltaRows::of(&d.json), &scenario::dispute_body(NOTE), &scenario::REDACT_KEYS).unwrap();
    let body1 = scenario::dispute_body(NOTE);
    let mut secrets: Vec<&[u8]> = vec![CREDENTIAL, CREDENTIAL];
    secrets.extend(spans.iter().map(|s| &body1[s.clone()]));
    let run = ExfilRun::honest(&st.template, &secrets).unwrap();
    let mut t = proof_transcript(&r.call_id, &r.notary_pk, HOP_ACTION, &statement_root(&r.hops, HOP_ACTION));
    r.proofs[2] = prove_exfil(&d.exfil, &run, &mut t, n.rng()).unwrap();
    n.sign(&mut r).unwrap();
    let action = PublicAction { amount: 6000, ..scenario::expected_action(6000) };
    assert_eq!(verify(&n, &action, &r).unwrap_err(), ReceiptError::NotAuthorized(vec!["within_cap"]));
}

// ---------------------------------------------------------------------------------------------
// (7) Credential or PII bytes exfiltrated into the outbound body.

#[test]
fn t07_secret_and_pii_exfiltration_refused_and_unprovable() {
    let (_, mut n, read, refund) = honest(8);
    for extra in [br#","contact":"jane.doe@example.com""#.as_slice(), br#","k":"NzQ8vKt3pW7yR2mX9cB4""#] {
        let tpl = move |call: &[u8; 16]| scenario::refund_template(call, &scenario::refund_body(1200, b"cus_9xQ", extra));
        let e = refused(session(&mut n, &read, &refund, CALL2, scenario::dispute_body(NOTE), tpl).unwrap_err());
        assert!(matches!(e, ReceiptError::Hop3(Hop3Error::Exfiltration { .. })), "{e:?}");
    }
    // Fewer than 15 consecutive credential bytes (here 7) are below the guarantee and pass.
    let short = |call: &[u8; 16]| scenario::refund_template(call, &scenario::refund_body(1200, b"cus_9xQ", br#","k":"NzQ8vKt""#));
    assert!(session(&mut n, &read, &refund, CALL2, scenario::dispute_body(NOTE), short).is_ok());
    // Forged mismatch witnesses at the leaking windows.
    let out = scenario::refund_template(&CALL, &scenario::refund_body(1200, b"cus_9xQ", br#","contact":"jane.doe@example.com""#));
    let secrets: [&[u8]; 3] = [CREDENTIAL, CREDENTIAL, EMAIL];
    // (a) lie about the outbound byte: `out_byte` has no such row.
    let lie_out = exfil_run_with(&out, &secrets, |run, r, start, base, bytes| {
        let (ov, sv) = (bytes[0] as u64 ^ 1, bytes[0] as u64);
        (run.k[r], run.ov[r], run.sv[r], run.inv[r]) = (0, ov, sv, (Fp::new(ov) - Fp::new(sv)).inverse());
        run.out_m[start] += 1;
        run.sec_m[base] += 1;
    });
    assert!(exfil_verdict(&lie_out).is_err());
    // (b) lie about the secret byte: `secret_byte` has no such row.
    let lie_sec = exfil_run_with(&out, &secrets, |run, r, start, base, bytes| {
        let (ov, sv) = (bytes[0] as u64, bytes[0] as u64 ^ 1);
        (run.k[r], run.ov[r], run.sv[r], run.inv[r]) = (0, ov, sv, (Fp::new(ov) - Fp::new(sv)).inverse());
        run.out_m[start] += 1;
        run.sec_m[base] += 1;
    });
    assert!(exfil_verdict(&lie_sec).is_err());
    // (c) tell the truth (equal bytes) with any inverse: `window_differs` has no solution.
    let equal = exfil_run_with(&out, &secrets, |run, r, start, base, bytes| {
        (run.k[r], run.ov[r], run.sv[r], run.inv[r]) = (0, bytes[0] as u64, bytes[0] as u64, Fp::ONE);
        run.out_m[start] += 1;
        run.sec_m[base] += 1;
    });
    assert!(exfil_verdict(&equal).is_err());
}

// ---------------------------------------------------------------------------------------------
// (8) Mutated `.dsig.cbor` pin.

#[test]
fn t08_mutated_descriptor_or_pin_rejected() {
    use dsig_zkstripe::descriptors::{EXFIL_CBOR, JSON_CBOR, POLICY_CBOR};
    let p = pins();
    for (i, src) in [JSON_CBOR, POLICY_CBOR, EXFIL_CBOR].iter().enumerate() {
        let mut bytes = src.to_vec();
        let mid = bytes.len() / 2;
        bytes[mid] ^= 1;
        let mut set = [JSON_CBOR.to_vec(), POLICY_CBOR.to_vec(), EXFIL_CBOR.to_vec()];
        set[i] = bytes;
        assert!(CallTreeDescriptors::load_bytes(&set[0], &set[1], &set[2], &p).is_err(), "mutated descriptor {i} loaded");
    }
    let (r, n, _, _) = honest(9);
    let action = scenario::expected_action(1200);
    let mut bad = r.clone();
    bad.pins[2][0] ^= 1;
    assert_eq!(verify(&n, &action, &bad).unwrap_err(), ReceiptError::PinMismatch { hop: 2 });
    // A caller trusting a different pin refuses the receipt; one trusting a pin of the wrong
    // descriptor cannot load it.
    let other = TrustedPins { exfil: [0x55; 32], ..p };
    assert_eq!(
        verify_zkstripe_calltree_receipt(&other, &n.public_key(), &action, &r.to_bytes()).unwrap_err(),
        ReceiptError::PinMismatch { hop: 2 }
    );
    let swapped = TrustedPins { exfil: p.json, ..p };
    let mut r2 = r.clone();
    r2.pins[2] = p.json;
    assert_eq!(verify_zkstripe_calltree_receipt(&swapped, &n.public_key(), &action, &r2.to_bytes()).unwrap_err(), ReceiptError::Descriptor);
}

// ---------------------------------------------------------------------------------------------
// (9) Non-canonical CBOR integer in the Hop-2 manifest.

#[test]
fn t09_non_canonical_manifest_rejected() {
    let canonical = scenario::manifest_bytes();
    // `cap = 5000` is `19 13 88`; the same value in a 4-byte head is `1a 00 00 13 88`.
    let at = canonical.windows(3).position(|w| w == [0x19, 0x13, 0x88]).unwrap();
    let wide = [&canonical[..at], &[0x1a, 0x00, 0x00, 0x13, 0x88], &canonical[at + 3..]].concat();
    assert_eq!(policy::decode_manifest(&wide).unwrap_err(), Hop2Error::NonCanonical);
    assert_eq!(policy::decode_manifest(&canonical).map(|v| policy::read_manifest(&v).unwrap().cap), Ok(5000));
    // The notary refuses it at fetch time.
    let (mut n, _, _) = scenario::notary(10);
    let srv = scenario::spawn_policy(wide.clone()).unwrap();
    let mut s = n.open(CALL);
    assert!(matches!(n.fetch_policy(&mut s, srv.addr, scenario::POLICY_HOST, scenario::POLICY_PATH), Err(NotaryError::Hop2(Hop2Error::NonCanonical))));
    // A receipt carrying it, re-signed, under pins that even trust its digest.
    let (mut r, mut n, _, _) = honest(11);
    for seg in r.hops[1].segments.iter_mut() {
        if let Segment::Public { role: Role::Body, bytes, .. } = seg {
            *bytes = wide.clone();
        }
    }
    n.sign(&mut r).unwrap();
    let trusting = TrustedPins { policy_manifest: policy::manifest_digest(&wide), ..pins() };
    r.policy_manifest = trusting.policy_manifest;
    n.sign(&mut r).unwrap();
    assert_eq!(
        verify_zkstripe_calltree_receipt(&trusting, &n.public_key(), &scenario::expected_action(1200), &r.to_bytes()).unwrap_err(),
        ReceiptError::Hop2(Hop2Error::NonCanonical)
    );
}

// ---------------------------------------------------------------------------------------------
// (10) Truncated response body.

#[test]
fn t10_truncated_response_refused_and_rejected() {
    // The server cuts the body short of its Content-Length.
    let (mut n, read, _) = scenario::notary(12);
    let api = scenario::spawn_api(scenario::dispute_body(NOTE), 10).unwrap();
    let mut s = n.open(CALL);
    let e = n.fetch_record(&mut s, &read, api.addr, scenario::API_HOST, scenario::DISPUTE_PATH).unwrap_err();
    assert!(matches!(e, NotaryError::Http(HttpError::Length { .. })), "{e:?}");
    // A truncated body has no accepting run, and the attacker's run that just stops is refused
    // by the `run` bus (the end state is pinned to the accepting state with an empty stack).
    let d = desc();
    let delta = DeltaRows::of(&d.json);
    let full = scenario::dispute_body(NOTE);
    let cut = &full[..full.len() - 10];
    let clear = vec![false; cut.len()];
    // Cut inside the last string: the first padding row has no transition from the string state.
    assert_eq!(JsonRun::honest(&delta, cut, &clear).unwrap_err(), Hop1Error::NoTransition { at: cut.len() });
    // Cut after a complete value: the run ends with the object frame open.
    let at = full.windows(7).position(|w| w == b",\"phone").unwrap();
    let open = &full[..at];
    assert_eq!(JsonRun::honest(&delta, open, &vec![false; open.len()]).unwrap_err(), Hop1Error::Unterminated { state: 0, depth: 1 });
    assert!(json_verdict(open, &vec![false; open.len()], &relaxed_run(&delta, open, &vec![false; open.len()])).is_err());
    assert!(json_verdict(cut, &clear, &relaxed_run(&delta, cut, &clear)).is_err());
    // A receipt whose Hop-1 body is cut, re-signed.
    let (mut r, mut n, _, _) = honest(13);
    let last = r.hops[0].segments.iter().rposition(|s| s.role() == Role::Body).unwrap();
    if let Segment::Public { bytes, .. } = &mut r.hops[0].segments[last] {
        bytes.truncate(bytes.len() - 2);
    }
    n.sign(&mut r).unwrap();
    let e = verify(&n, &scenario::expected_action(1200), &r).unwrap_err();
    assert!(matches!(e, ReceiptError::Proof { hop: HOP_JSON, .. } | ReceiptError::Hop1(Hop1Error::Unterminated { .. })), "{e:?}");
}

// ---------------------------------------------------------------------------------------------
// Receipt codec.

#[test]
fn receipt_codec_is_strict() {
    let (r, n, _, _) = honest(14);
    let bytes = r.to_bytes();
    assert_eq!(Receipt::from_bytes(&bytes).as_ref(), Some(&r));
    let action = scenario::expected_action(1200);
    assert_eq!(verify_zkstripe_calltree_receipt(&pins(), &n.public_key(), &action, &bytes[..bytes.len() - 1]).unwrap_err(), ReceiptError::Malformed);
    let mut trailing = bytes.clone();
    trailing.push(0);
    assert_eq!(verify_zkstripe_calltree_receipt(&pins(), &n.public_key(), &action, &trailing).unwrap_err(), ReceiptError::Malformed);
    // `ZkPiopProof::from_bytes` is the exact inverse of `to_bytes` and refuses truncations.
    for p in &r.proofs {
        let z = dsig_piop::ZkPiopProof::from_bytes(p).expect("proof decodes");
        assert_eq!(&z.to_bytes(), p);
        assert!(dsig_piop::ZkPiopProof::from_bytes(&p[..p.len() - 1]).is_err());
        assert!(dsig_piop::ZkPiopProof::from_bytes(&[p.as_slice(), &[0]].concat()).is_err());
    }
    // A corrupted Hop-2 proof, re-signed, is refused by its own hop.
    let (mut bad, mut n) = (r.clone(), n);
    let mid = bad.proofs[1].len() / 2;
    bad.proofs[1][mid] ^= 1;
    n.sign(&mut bad).unwrap();
    assert!(matches!(verify(&n, &action, &bad).unwrap_err(), ReceiptError::Proof { hop: HOP_POLICY, .. }));
}
