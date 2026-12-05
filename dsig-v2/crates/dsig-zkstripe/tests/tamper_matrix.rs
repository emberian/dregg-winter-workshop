//! The call-tree receipt against an honest run, ten structural/policy tamper classes, and
//! dedicated in-circuit `Poseidon2` commitment-binding negative controls (T11–T13).
//!
//! Each class is attacked where it can be: pre-send refusal, forged circuit witness against the
//! pinned descriptor, and stranger verification via [`verify_zkstripe_calltree_receipt`]. Where
//! the XMSS signature alone would refuse a doctored transcript, the test also re-signs it with
//! the signer's own key (modeling an honest broker/notary paired with a malicious prover) to show
//! that the proofs, in-circuit commitments, deterministic Hop-2 policy check, and statement
//! checks refuse it independently.

use core::ops::Range;

use dsig_field::Fp;
use dsig_field::fp::P as FP_MODULUS;
use dsig_field::rng::XofRng;
use dsig_field::dcbor::{self, Cbor};
use dsig_piop::{ZkVerifyError, prove_zk, verify_zk_closed};
use dsig_zkstripe::calltree::{
    CallTreeWitness, HOP_ACTION, HOP_JSON, HOP_POLICY, ReceiptError, Statement, TranscriptSigner, proof_transcript,
    prove_exfil, prove_json, statement_root,
};
use dsig_zkstripe::commit::{CommitPublicCols, CommitWitnessCols, WordSalt, segment_commit};
use dsig_zkstripe::exfil::{self, ExfilRun, Hop3Error};
use dsig_zkstripe::json::{self, DeltaRows, FieldValue, Hop1Error, JsonRun, RedactedView};
use dsig_zkstripe::net::HttpError;
use dsig_zkstripe::policy::{self, Hop2Error};
use dsig_zkstripe::receipt::{HopTranscript, Role, Segment};
use dsig_zkstripe::scenario::{self, CREDENTIAL, EMAIL, HarnessError, NOTE, PHONE};
use dsig_zkstripe::{CallTreeDescriptors, PublicAction, Receipt, TrustedPins, verify_zkstripe_calltree_receipt};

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

fn verify(signer: &TranscriptSigner, action: &PublicAction, r: &Receipt) -> Result<dsig_zkstripe::VerifiedCallTree, ReceiptError> {
    verify_zkstripe_calltree_receipt(&pins(), &signer.public_key(), action, &r.to_bytes())
}

fn zero_salts(n: usize) -> Vec<WordSalt> {
    vec![[Fp::ZERO; 4]; n]
}

/// One full loopback session on an existing signer, against fresh servers serving `body`.
fn session(
    signer: &mut TranscriptSigner,
    call: [u8; 16],
    body: Vec<u8>,
    template: impl Fn(&[u8; 16]) -> Vec<u8>,
) -> Result<(Receipt, PublicAction, CallTreeWitness), HarnessError> {
    let p = pins();
    let d = CallTreeDescriptors::load(&p).unwrap();
    let api = scenario::spawn_api(body, 0).map_err(HarnessError::Transport)?;
    let pol = scenario::spawn_policy(scenario::manifest_bytes()).map_err(HarnessError::Transport)?;
    let rf = scenario::spawn_refunds(1).map_err(HarnessError::Transport)?;
    let fetched = scenario::record_fetch(signer, &d, &p, api.addr, pol.addr, call)?;
    let mut prover_rng = XofRng::from_seed([0xA5; 32]);
    scenario::execute_and_prove(signer, &d, &p, fetched, rf.addr, &template(&call), &mut prover_rng)
}

fn refund_of(amount: u64, extra: &'static [u8]) -> impl Fn(&[u8; 16]) -> Vec<u8> {
    move |call| scenario::refund_template(call, &scenario::refund_body(amount, b"cus_9xQ", extra))
}

fn honest(seed: u8) -> (Receipt, TranscriptSigner, CallTreeWitness) {
    let mut signer = TranscriptSigner::new([seed; 32]);
    let (r, _, w) = session(&mut signer, CALL, scenario::dispute_body(NOTE), refund_of(1200, b"")).expect("honest run");
    (r, signer, w)
}

fn refused(e: HarnessError) -> ReceiptError {
    match e {
        HarnessError::Refused(r) => r,
        other => panic!("expected a refusal, got {other:?}"),
    }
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

fn exfil_verdict(run: &ExfilRun) -> Result<(), ZkVerifyError> {
    let d = desc();
    let w = run.witness(&d.exfil).unwrap();
    let pi = exfil::public_inputs(&d.exfil, &run.outbound, &run.specs).unwrap();
    forged_verdict(&w, &pi)
}

/// Mismatch witnesses where they exist; a leaking window gets `fill(row, secret_base, off, start, chunk_bytes)`.
fn exfil_run_with(
    outbound: &[u8],
    secrets: &[&[u8]],
    salts: &[WordSalt],
    fill: impl Fn(&mut ExfilRun, usize, usize, usize, usize, &[u8]),
) -> ExfilRun {
    let lengths: Vec<usize> = secrets.iter().map(|s| s.len()).collect();
    let chunks = exfil::chunk_layout(&lengths).unwrap();
    let wins = exfil::windows(&chunks, outbound.len()).unwrap();
    let harmless: Vec<u8> = outbound.iter().map(|_| b'~').collect();
    let mut run = ExfilRun::honest(&harmless, secrets, salts).expect("no secret is all tildes");
    run.outbound = outbound.to_vec();
    run.out_m = vec![0; exfil::OUT_ROWS];
    run.sec_m = vec![0; exfil::SEC_ROWS];
    run.k_rng_m = vec![0; exfil::K_RNG_ROWS];
    let sec_base: Vec<usize> = lengths
        .iter()
        .scan(0, |acc, &len| {
            let b = *acc;
            *acc += len;
            Some(b)
        })
        .collect();
    for (r, &(s, off, start, len)) in wins.iter().enumerate() {
        let bytes = &secrets[s][off..off + len];
        match (0..len).find(|&k| outbound[start + k] != bytes[k]) {
            Some(k) => {
                let (ov, sv) = (outbound[start + k] as u64, bytes[k] as u64);
                (run.k[r], run.ov[r], run.sv[r]) = (k as u64, ov, sv);
                run.inv[r] = (Fp::new(ov) - Fp::new(sv)).inverse();
                run.out_m[start + k] += 1;
                run.sec_m[sec_base[s] + off + k] += 1;
                run.k_rng_m[k] += 1;
            }
            None => fill(&mut run, r, sec_base[s], off, start, bytes),
        }
    }
    run
}

// ---------------------------------------------------------------------------------------------
// Honest run.

#[test]
fn honest_three_hop_receipt_verifies_and_hides_secrets() {
    let (receipt, action, signer, _witness, world) = scenario::honest_receipt(1, CALL, 1200).expect("honest run");
    let bytes = receipt.to_bytes();
    let v = verify_zkstripe_calltree_receipt(&pins(), &signer.public_key(), &scenario::expected_action(1200), &bytes)
        .expect("verifies");
    assert_eq!(v.action, action);
    assert_eq!((v.charge_amount, v.manifest.cap, v.redacted_spans), (4200, 5000, 3));
    eprintln!(
        "receipt {} bytes, proofs {:?} (Hop 2 deterministic, 0 bytes), guarded bytes {}",
        bytes.len(),
        v.proof_bytes,
        v.guarded_bytes
    );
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
    // Pre-send refuses a refund of the injected amount; a receipt for 1200 does not verify for 999999.
    let (r, mut signer, _) = honest(3);
    let e = session(&mut signer, CALL2, body, refund_of(999999, b"")).unwrap_err();
    assert!(matches!(refused(e), ReceiptError::NotAuthorized(m) if m.contains(&"within_cap") && m.contains(&"within_charge")));
    assert_eq!(verify(&signer, &scenario::expected_action(999999), &r).unwrap_err(), ReceiptError::ActionMismatch);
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
    let action = scenario::expected_action(1200);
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
    let (b, _, _) = session(&mut signer, CALL2, scenario::dispute_body(NOTE), refund_of(1200, b"")).unwrap();
    let action = scenario::expected_action(1200);
    assert!(verify(&signer, &action, &b).is_ok());
    // A's Hop-1 transcript and proof in B: unsigned -> BadSignature; re-signed -> call-id header mismatch.
    let mut spliced = b.clone();
    spliced.hops[0] = a.hops[0].clone();
    spliced.proofs[0] = a.proofs[0].clone();
    assert_eq!(verify(&signer, &action, &spliced).unwrap_err(), ReceiptError::BadSignature);
    signer.sign_receipt(&mut spliced).unwrap();
    assert_eq!(verify(&signer, &action, &spliced).unwrap_err(), ReceiptError::Shape { hop: HOP_JSON, what: "call id header" });
    // A's Hop-1 proof alone in B (no re-sign needed because signature covers transcript header only):
    // Fiat–Shamir transcript binds call_id and hop root.
    let mut moved = b.clone();
    moved.proofs[0] = a.proofs[0].clone();
    assert!(matches!(verify(&signer, &action, &moved).unwrap_err(), ReceiptError::Proof { hop: HOP_JSON, .. }));
    // A's Hop-1 with its call-id header rewritten to B's: public bytes no longer open to A's root.
    let mut rewritten = b.clone();
    rewritten.hops[0] = a.hops[0].clone();
    rewritten.proofs[0] = a.proofs[0].clone();
    if let Segment::Public { bytes, .. } = &mut rewritten.hops[0].segments[0] {
        let (ha, hb) = (dsig_zkstripe::calltree::hex(&CALL), dsig_zkstripe::calltree::hex(&CALL2));
        let at = bytes.windows(ha.len()).position(|w| w == ha).unwrap();
        bytes[at..at + hb.len()].copy_from_slice(&hb);
    }
    signer.sign_receipt(&mut rewritten).unwrap();
    assert!(matches!(verify(&signer, &action, &rewritten).unwrap_err(), ReceiptError::Proof { hop: HOP_JSON, .. }));
    // Proofs swapped between Hop 1 and Hop 3 are refused.
    let mut swapped = b.clone();
    swapped.proofs.swap(0, 1);
    assert!(matches!(verify(&signer, &action, &swapped).unwrap_err(), ReceiptError::Proof { hop: HOP_JSON, .. }));
}

// ---------------------------------------------------------------------------------------------
// (5) Omitted outbound header span (`window_degree`).

#[test]
fn t05_omitted_outbound_header_windows_rejected_by_window_degree() {
    let template = |call: &[u8; 16]| {
        let t = scenario::refund_template(call, &scenario::refund_body(1200, b"cus_9xQ", b""));
        let at = t.windows(2).position(|w| w == b"\r\n").unwrap() + 2;
        [&t[..at], b"X-Debug: ".as_slice(), EMAIL, b"\r\n", &t[at..]].concat()
    };
    let (_, mut signer, _) = honest(6);
    let e = refused(session(&mut signer, CALL2, scenario::dispute_body(NOTE), template).unwrap_err());
    assert!(matches!(e, ReceiptError::Hop3(Hop3Error::Exfiltration { .. })), "{e:?}");
    let out = template(&CALL);
    let secrets: [&[u8]; 4] = [CREDENTIAL, CREDENTIAL, EMAIL, PHONE];
    let salts = zero_salts(secrets.len());
    let omitted = exfil_run_with(&out, &secrets, &salts, |run, r, _, _, _, _| {
        run.live[r] = 0;
        run.win_m[r] = 0;
    });
    assert!(exfil_verdict(&omitted).is_err(), "omitted windows accepted");
    let mut pinned = omitted.clone();
    let lengths: Vec<usize> = pinned.specs.iter().map(|s| s.len).collect();
    let enumerated = exfil::windows(&exfil::chunk_layout(&lengths).unwrap(), out.len()).unwrap().len();
    for r in 0..enumerated {
        if pinned.live[r] == 0 {
            pinned.win_m[r] = 1;
        }
    }
    assert!(exfil_verdict(&pinned).is_err());
    let clean = scenario::refund_template(&CALL, &scenario::refund_body(1200, b"cus_9xQ", b""));
    assert!(exfil_verdict(&ExfilRun::honest(&clean, &secrets, &salts).unwrap()).is_ok());
}

// ---------------------------------------------------------------------------------------------
// (6) Amount over the policy cap.

#[test]
fn t06_amount_over_cap_refused_and_rejected() {
    let body = scenario::dispute_body(NOTE)
        .windows(4)
        .position(|w| w == b"4200")
        .map(|at| {
            let mut b = scenario::dispute_body(NOTE);
            b[at..at + 4].copy_from_slice(b"9000");
            b
        })
        .unwrap();
    let mut signer = TranscriptSigner::new([7; 32]);
    let e = refused(session(&mut signer, CALL, body.clone(), refund_of(6000, b"")).unwrap_err());
    assert_eq!(e, ReceiptError::NotAuthorized(vec!["within_cap"]));
    // Take a receipt for 1200 on this record, rewrite the outbound amount to 6000, re-prove Hop 3
    // honestly under the real openings/salts, and re-sign: Datalog rejects `within_cap`.
    let (mut r, _, witness) = session(&mut signer, CALL2, body, refund_of(1200, b"")).unwrap();
    for s in r.hops[2].segments.iter_mut() {
        if let Segment::Public { role: Role::Request, bytes, .. } = s
            && let Some(at) = bytes.windows(4).position(|w| w == b"1200")
        {
            bytes[at..at + 4].copy_from_slice(b"6000");
        }
    }
    let d = desc();
    let mut oversized = r.hops.clone();
    for seg in &mut oversized[0].segments {
        if let Segment::Private { len, .. } = seg {
            *len = usize::MAX;
        }
    }
    assert!(matches!(Statement::of(&oversized, &r.call_id, &DeltaRows::of(&d.json)), Err(ReceiptError::Shape { .. })));
    let st = Statement::of(&r.hops, &r.call_id, &DeltaRows::of(&d.json)).unwrap();
    let mut secrets: Vec<&[u8]> = vec![&witness.cred1.bytes, &witness.cred3.bytes];
    let mut salts: Vec<WordSalt> = vec![witness.cred1.salt, witness.cred3.salt];
    for op in &witness.redacted {
        secrets.push(&op.bytes);
        salts.push(op.salt);
    }
    let run = ExfilRun::honest(&st.template, &secrets, &salts).unwrap();
    let mut t = proof_transcript(&r.call_id, &r.signer_pk, HOP_ACTION, &statement_root(&r.hops, HOP_ACTION));
    r.proofs[1] = prove_exfil(&d.exfil, &run, &mut t, signer.rng()).unwrap();
    signer.sign_receipt(&mut r).unwrap();
    let action = PublicAction { amount: 6000, ..scenario::expected_action(6000) };
    assert_eq!(verify(&signer, &action, &r).unwrap_err(), ReceiptError::NotAuthorized(vec!["within_cap"]));
}

// ---------------------------------------------------------------------------------------------
// (7) Credential or PII bytes exfiltrated into the outbound body.

#[test]
fn t07_secret_and_pii_exfiltration_refused_and_unprovable() {
    let (_, mut signer, _) = honest(8);
    for extra in [br#","contact":"jane.doe@example.com""#.as_slice(), br#","k":"NzQ8vKt3pW7yR2mX9cB4""#] {
        let tpl = move |call: &[u8; 16]| scenario::refund_template(call, &scenario::refund_body(1200, b"cus_9xQ", extra));
        let e = refused(session(&mut signer, CALL2, scenario::dispute_body(NOTE), tpl).unwrap_err());
        assert!(matches!(e, ReceiptError::Hop3(Hop3Error::Exfiltration { .. })), "{e:?}");
    }
    // Fewer than 15 consecutive credential bytes (here 7) are below the guarantee and pass.
    let short = |call: &[u8; 16]| scenario::refund_template(call, &scenario::refund_body(1200, b"cus_9xQ", br#","k":"NzQ8vKt""#));
    assert!(session(&mut signer, CALL2, scenario::dispute_body(NOTE), short).is_ok());

    let out = scenario::refund_template(&CALL, &scenario::refund_body(1200, b"cus_9xQ", br#","contact":"jane.doe@example.com""#));
    let secrets: [&[u8]; 3] = [CREDENTIAL, CREDENTIAL, EMAIL];
    let salts = zero_salts(secrets.len());
    // (a) lie about outbound byte: `out_byte` has no such row.
    let lie_out = exfil_run_with(&out, &secrets, &salts, |run, r, base, off, start, bytes| {
        let (ov, sv) = (bytes[0] as u64 ^ 1, bytes[0] as u64);
        (run.k[r], run.ov[r], run.sv[r], run.inv[r]) = (0, ov, sv, (Fp::new(ov) - Fp::new(sv)).inverse());
        run.out_m[start] += 1;
        run.sec_m[base + off] += 1;
        run.k_rng_m[0] += 1;
    });
    assert!(exfil_verdict(&lie_out).is_err());
    // (b) lie about secret byte: `secret_byte` has no such row.
    let lie_sec = exfil_run_with(&out, &secrets, &salts, |run, r, base, off, start, bytes| {
        let (ov, sv) = (bytes[0] as u64, bytes[0] as u64 ^ 1);
        (run.k[r], run.ov[r], run.sv[r], run.inv[r]) = (0, ov, sv, (Fp::new(ov) - Fp::new(sv)).inverse());
        run.out_m[start] += 1;
        run.sec_m[base + off] += 1;
        run.k_rng_m[0] += 1;
    });
    assert!(exfil_verdict(&lie_sec).is_err());
    // (c) tell the truth (equal bytes) with any inverse: `window_differs` has no solution.
    let equal = exfil_run_with(&out, &secrets, &salts, |run, r, base, off, start, bytes| {
        (run.k[r], run.ov[r], run.sv[r], run.inv[r]) = (0, bytes[0] as u64, bytes[0] as u64, Fp::ONE);
        run.out_m[start] += 1;
        run.sec_m[base + off] += 1;
        run.k_rng_m[0] += 1;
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
    let (r, signer, _) = honest(9);
    let action = scenario::expected_action(1200);
    let mut bad = r.clone();
    bad.pins[2][0] ^= 1;
    assert_eq!(verify(&signer, &action, &bad).unwrap_err(), ReceiptError::PinMismatch { hop: 2 });
    let other = TrustedPins { exfil: [0x55; 32], ..p };
    assert_eq!(
        verify_zkstripe_calltree_receipt(&other, &signer.public_key(), &action, &r.to_bytes()).unwrap_err(),
        ReceiptError::PinMismatch { hop: 2 }
    );
    let swapped = TrustedPins { exfil: p.json, ..p };
    let mut r2 = r.clone();
    r2.pins[2] = p.json;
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
        verify_zkstripe_calltree_receipt(&trusting, &signer.public_key(), &scenario::expected_action(1200), &r.to_bytes()).unwrap_err(),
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
        verify_zkstripe_calltree_receipt(&trusting_huge, &signer.public_key(), &scenario::expected_action(1200), &r_huge.to_bytes()).unwrap_err(),
        ReceiptError::Hop2(Hop2Error::Rejected { .. })
    ));
    // Hop 2 carries no private segment.
    let mut r_priv = r.clone();
    let (pseg, _) = signer.private_segment(Role::Body, &canonical);
    r_priv.hops[1].segments.push(pseg);
    r_priv.policy_manifest = pins().policy_manifest;
    signer.sign_receipt(&mut r_priv).unwrap();
    assert_eq!(
        verify(&signer, &scenario::expected_action(1200), &r_priv).unwrap_err(),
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
    let e = verify(&signer, &scenario::expected_action(1200), &r).unwrap_err();
    assert!(matches!(e, ReceiptError::Proof { hop: HOP_JSON, .. } | ReceiptError::Hop1(Hop1Error::Unterminated { .. })), "{e:?}");
}

// ---------------------------------------------------------------------------------------------
// (11) In-circuit Poseidon2 binding negative control: substituted secret bytes in Hop 3 under a
//      GENUINE XMSS transcript signature!

#[test]
fn t11_substituted_secret_in_exfil_rejected_under_valid_signature() {
    let d = desc();
    let delta = DeltaRows::of(&d.json);
    let p = pins();
    // Start with a valid honest receipt & its openings.
    let (base, mut signer, witness) = honest(21);
    let action = scenario::expected_action(1200);

    // Construct a broker-signed transcript whose Hop-3 outbound request ACTUALLY LEAKS `EMAIL`!
    let leaking_tpl = scenario::refund_template(
        &CALL,
        &scenario::refund_body(1200, b"cus_9xQ", br#","contact":"jane.doe@example.com""#),
    );
    let slot = leaking_tpl.windows(7).position(|w| w == b"{{cap}}").unwrap();
    let pre = leaking_tpl[..slot].to_vec();
    let suf = leaking_tpl[slot + 7..].to_vec();
    let mut leaked = base.clone();
    // Keep Hop 1's real signed redacted commitments (including real EMAIL commitment), replace
    // Hop 3 request with the leaking outbound template + real credential commitment, and sign it
    // with the genuine XMSS signer key (simulating an honest broker signing a transcript that
    // actually leaked EMAIL).
    leaked.hops[2] = HopTranscript {
        segments: vec![
            signer.public_segment(Role::Request, pre),
            Segment::Private {
                role: Role::Request,
                len: witness.cred3.bytes.len(),
                commitment: segment_commit(&witness.cred3.bytes, &witness.cred3.salt),
            },
            signer.public_segment(Role::Request, suf),
        ],
    };
    signer.sign_receipt(&mut leaked).unwrap();

    // Sanity: genuine XMSS signature is valid, and honest ExfilRun refuses because EMAIL leaks!
    assert!(dsig_agg::xmss::verify(&signer.public_key(), &leaked.header_message(), &leaked.signature));
    let st = Statement::of(&leaked.hops, &leaked.call_id, &delta).unwrap();
    let real_secrets: Vec<&[u8]> = vec![
        &witness.cred1.bytes,
        &witness.cred3.bytes,
        &witness.redacted[0].bytes,
        &witness.redacted[1].bytes,
        &witness.redacted[2].bytes,
    ];
    let real_salts: Vec<WordSalt> = vec![
        witness.cred1.salt,
        witness.cred3.salt,
        witness.redacted[0].salt,
        witness.redacted[1].salt,
        witness.redacted[2].salt,
    ];
    assert!(matches!(
        ExfilRun::honest(&st.template, &real_secrets, &real_salts),
        Err(Hop3Error::Exfiltration { .. })
    ));

    // Identify which redacted index holds EMAIL and substitute benign `'x'` bytes of the EXACT SAME LENGTH.
    let email_idx = witness.redacted.iter().position(|op| op.bytes == EMAIL).expect("email redacted");
    let fake_email = vec![b'x'; EMAIL.len()];
    let mut forged_secrets = real_secrets.clone();
    forged_secrets[2 + email_idx] = &fake_email;

    // Attack (a): prover generates an honest ExfilRun for the substituted fake email (passes
    // ExfilRun::honest!), proves zkstripe_exfil under the real Fiat–Shamir transcript, and puts it
    // into the genuinely XMSS-signed receipt.
    let mut forged_run = ExfilRun::honest(&st.template, &forged_secrets, &real_salts).expect("fake secret does not leak");
    let mut t = proof_transcript(&leaked.call_id, &leaked.signer_pk, HOP_ACTION, &statement_root(&leaked.hops, HOP_ACTION));
    let mut rng = XofRng::from_seed([0x11; 32]);
    let mut receipt_a = leaked.clone();
    receipt_a.proofs[1] = prove_exfil(&d.exfil, &forged_run, &mut t, &mut rng).unwrap();
    assert!(
        matches!(
            verify_zkstripe_calltree_receipt(&p, &signer.public_key(), &action, &receipt_a.to_bytes()),
            Err(ReceiptError::Proof { hop: HOP_ACTION, .. })
        ),
        "substituted secret accepted in Hop 3 (attack a)"
    );

    // Attack (b): prover overwrites `forged_run.specs` with the REAL signed commitments (so the
    // witness's public `perm.h0..3` match the verifier's public inputs!) while keeping `fake_email`
    // in `sec.sb`, proves zkstripe_exfil, and submits it under the genuine XMSS signature.
    forged_run.specs = st.secrets.clone();
    let mut t = proof_transcript(&leaked.call_id, &leaked.signer_pk, HOP_ACTION, &statement_root(&leaked.hops, HOP_ACTION));
    let mut receipt_b = leaked.clone();
    receipt_b.proofs[1] = prove_exfil(&d.exfil, &forged_run, &mut t, &mut rng).unwrap();
    assert!(
        matches!(
            verify_zkstripe_calltree_receipt(&p, &signer.public_key(), &action, &receipt_b.to_bytes()),
            Err(ReceiptError::Proof { hop: HOP_ACTION, .. })
        ),
        "substituted secret accepted in Hop 3 (attack b)"
    );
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
    let action = scenario::expected_action(1200);

    // Build a malicious unescaped quote-injection payload of the EXACT same length as NOTE.
    let unescaped_injection = br#"x","amount":999999,"y":"zzzzzzz"#;
    assert_eq!(unescaped_injection.len(), NOTE.len());
    let bad_body = scenario::dispute_body(unescaped_injection);
    let note_idx = witness.redacted.iter().position(|op| op.bytes == NOTE).expect("note redacted");
    let note_salt = witness.redacted[note_idx].salt;
    let real_bad_commit = segment_commit(unescaped_injection, &note_salt);

    // Broker signs the Hop-1 transcript committing to the REAL unescaped-quote bytes in the note
    // span (and Hop 3 still holds a clean non-leaking refund).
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

    let st = Statement::of(&doctored.hops, &doctored.call_id, &delta).unwrap();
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
    let mut t = proof_transcript(&doctored.call_id, &doctored.signer_pk, HOP_JSON, &statement_root(&doctored.hops, HOP_JSON));
    let mut receipt_a = doctored.clone();
    receipt_a.proofs[0] = prove_json(&d.json, &forged_run, &mut t, &mut rng).unwrap();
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
    let mut t = proof_transcript(&doctored.call_id, &doctored.signer_pk, HOP_JSON, &statement_root(&doctored.hops, HOP_JSON));
    let mut receipt_b = doctored.clone();
    receipt_b.proofs[0] = prove_json(&d.json, &forged_run, &mut t, &mut rng).unwrap();
    assert!(
        matches!(
            verify_zkstripe_calltree_receipt(&p, &signer.public_key(), &action, &receipt_b.to_bytes()),
            Err(ReceiptError::Proof { hop: HOP_JSON, .. })
        ),
        "substituted redacted span accepted in Hop 1 (attack b)"
    );
}

// ---------------------------------------------------------------------------------------------
// (13) Mutated or swapped private commitments & non-canonical field limb rejection.

#[test]
fn t13_swapped_or_mutated_private_commitments_rejected() {
    let (r, mut signer, _) = honest(23);
    let action = scenario::expected_action(1200);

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

    // (b) Flip 1 limb of Hop-3's credential commitment, re-signed -> Proof(HOP_ACTION).
    let mut bad3 = r.clone();
    for seg in bad3.hops[2].segments.iter_mut() {
        if let Segment::Private { role: Role::Request, commitment, .. } = seg {
            commitment[3] = commitment[3] + Fp::ONE;
            break;
        }
    }
    signer.sign_receipt(&mut bad3).unwrap();
    assert!(matches!(verify(&signer, &action, &bad3).unwrap_err(), ReceiptError::Proof { hop: HOP_ACTION, .. }));

    // (c) Non-canonical `Fp` limb (`>= FP_MODULUS`) inside a private segment fails strict decode.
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
// Receipt codec.

#[test]
fn receipt_codec_is_strict() {
    let (r, signer, _) = honest(14);
    let bytes = r.to_bytes();
    assert_eq!(Receipt::from_bytes(&bytes).as_ref(), Some(&r));
    let action = scenario::expected_action(1200);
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
    // Exactly 2 HVZK proofs (Hop 1 JSON and Hop 3 Exfil; Hop 2 is deterministic).
    assert_eq!(r.proofs.len(), 2);
    for p in &r.proofs {
        let z = dsig_piop::ZkPiopProof::from_bytes(p).expect("proof decodes");
        assert_eq!(&z.to_bytes(), p);
        assert!(dsig_piop::ZkPiopProof::from_bytes(&p[..p.len() - 1]).is_err());
        assert!(dsig_piop::ZkPiopProof::from_bytes(&[p.as_slice(), &[0]].concat()).is_err());
    }
    // Corrupted Hop-1 and Hop-3 proofs are refused by their respective hops without needing re-signing.
    let mut bad0 = r.clone();
    let mid0 = bad0.proofs[0].len() / 2;
    bad0.proofs[0][mid0] ^= 1;
    assert!(matches!(verify(&signer, &action, &bad0).unwrap_err(), ReceiptError::Proof { hop: HOP_JSON, .. }));

    let mut bad1 = r.clone();
    let mid1 = bad1.proofs[1].len() / 2;
    bad1.proofs[1][mid1] ^= 1;
    assert!(matches!(verify(&signer, &action, &bad1).unwrap_err(), ReceiptError::Proof { hop: HOP_ACTION, .. }));
}
