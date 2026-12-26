//! Known answers computed by the Lean definitions (`PanZk.ToolCall.Shapes.Kat`, whose `#guard`s
//! pin the same values), and the clauses of `callClause` on one capability.

use dregg_authmesh::{AuthGrant, DischargeToken, GrantScope, ThirdPartyCaveat};
use zeroize::Zeroizing;

use crate::*;

#[test]
fn token_text_uses_decimal_words_and_single_spaces() {
    assert_eq!(token_text(&[]), b"");
    assert_eq!(token_text(&[7]), b"7");
    assert_eq!(token_text(&[0, 0]), b"0 0");
    assert_eq!(token_text(&[0, 17, u32::MAX]), b"0 17 4294967295");
}

fn unhex(s: &str) -> Vec<u8> {
    (0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap()).collect()
}

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

use crate::shapes::NOTES_APPEND;

fn notes() -> Capability {
    Capability::from_bytes(&unhex(NOTES_APPEND)).expect("Lean's encoding reads")
}

/// `Kat.auth`.
fn auth(cap: &Capability) -> CallAuth {
    CallAuth {
        agent: 9,
        root: 7,
        grant: AuthGrant {
            root: 7,
            holder: 9,
            scope: GrantScope::Bushel(Capability::host_bushel(&cap.server)),
            ops_mask: 4,
            offset: 100,
            cap: 50,
            expiry_era: 1000,
            caveats: vec![],
        },
        discharges: vec![],
        capability: cap.digest(),
        args: vec![(b"title".to_vec(), HoleView::Shown(b"groceries".to_vec())), (b"text".to_vec(), HoleView::Committed(vec![1; 32]))],
        spent: 5,
        era: 999,
    }
}

#[test]
fn capability_bytes_digest_and_object_are_leans() {
    let cap = notes();
    assert_eq!(hex(&cap.bytes()), NOTES_APPEND);
    assert_eq!(hex(&cap.digest()), "2814bced0de50fe02cadf836777a951e9e224c8a16cdcb3d3f013e933b6bbb55");
    assert_eq!(cap.object().bushel, 18392347506161314862);
    assert_eq!(
        hex(cap.object().instance.as_bytes()),
        "2814bced0de50fe02cadf836777a951e9e224c8a16cdcb3d3f013e933b6bbb55000000000000000000000000000000000000"
    );
    assert_eq!(cap.op(), Some(2));
    let mut longer = unhex(NOTES_APPEND);
    longer.push(0);
    assert_eq!(Capability::from_bytes(&longer), Err(WireError::Trailing));
}

#[test]
fn record_digests_and_context_are_leans() {
    let cap = notes();
    let a = auth(&cap);
    assert_eq!(hex(&a.digest()), "75a849f0dffbd3501d3236c7698d6b2738621bad43c010f103f3c4e96a596f43");
    let refused = CallRecord { auth: a.clone(), outcome: Outcome::Refused(Clause::MissingSlot(b"text".to_vec())) };
    assert_eq!(hex(&refused.digest()), "f6ceeb2d84fc97d1d1dbe5737519ebc79dfd0e01491e62a8ea9b2ee1a51e6b03");
    let w = refused.words();
    assert_eq!(w[0].to_le_bytes(), refused.digest()[..8]);
    assert_eq!(
        hex(&witnessed_context(&[3; 32], 2, &[4; 32], &a.digest())),
        "2d50c6420c152327b600621384835e41c54cb06d7ea832b4d9f4c90fac3e872d"
    );
}

#[test]
fn request_is_leans_request_bytes() {
    let cap = notes();
    let slots = [
        SlotFill { name: b"title".to_vec(), value: b"a\"b".to_vec(), view: HoleView::Shown(b"a\"b".to_vec()) },
        SlotFill { name: b"text".to_vec(), value: b"line\nnext\x01".to_vec(), view: HoleView::Hidden },
    ];
    let filled = render(&cap, &slots, &|_| None, &|_| Some(Zeroizing::new(b"Bearer sk-test".to_vec()))).unwrap();
    assert_eq!(
        hex(&filled.text),
        "504f5354202f76312f6e6f74657320485454502f312e310d0a486f73743a206e6f7465732e6578616d706c652e746573740d0a617574686f72697a6174696f6e3a2042656172657220736b2d746573740d0a636f6e74656e742d747970653a206170706c69636174696f6e2f6a736f6e0d0a636f6e6e656374696f6e3a20636c6f73650d0a436f6e74656e742d4c656e6774683a2034320d0a0d0a7b227469746c65223a22615c2262222c2274657874223a226c696e655c6e6e6578745c7530303031227d"
    );
    // The credential and the hidden text are the private ranges; the shown title is public.
    let private: Vec<&[u8]> = filled.private.iter().map(|r| &filled.text[r.clone()]).collect();
    assert_eq!(private, [&b"Bearer sk-test"[..], &b"line\\nnext\\u0001"[..]]);
}

/// The layout blocks of the request above are Lean's `layoutBlocks` of `requestPieces` of
/// `notesAppend.template` with these views and run lengths (`#eval` in Lean), and a receiver
/// reads the run lengths back from the notarized form of the request (the private bytes zero).
#[test]
fn layout_blocks_are_leans_and_a_receiver_reads_the_lengths_back() {
    let cap = notes();
    let slots = [
        SlotFill { name: b"title".to_vec(), value: b"a\"b".to_vec(), view: HoleView::Shown(b"a\"b".to_vec()) },
        SlotFill { name: b"text".to_vec(), value: b"line\nnext\x01".to_vec(), view: HoleView::Hidden },
    ];
    let args: Vec<(Vec<u8>, HoleView)> = slots.iter().map(|s| (s.name.clone(), s.view.clone())).collect();
    let filled = render(&cap, &slots, &|_| None, &|_| Some(Zeroizing::new(b"Bearer sk-test".to_vec()))).unwrap();
    let text_hole = cap.slot_hole(b"text").unwrap();
    assert_eq!(filled.lengths.holes.iter().collect::<Vec<_>>(), [(&text_hole, &16)]);
    assert_eq!(filled.lengths.credentials.iter().collect::<Vec<_>>(), [(&0, &14)]);
    let words: String = layout_blocks(&cap, &args, &filled.lengths).iter().flatten().map(|w| format!("{w:016x}")).collect();
    assert_eq!(
        words,
        "312f7165722f637700000000000000c5000000000000000d0000000000000002000000000000000031762f2054534f5048207365746f6e2f000000000000ffff00000000000000010d312e312f5054546e203a74736f480a000000000000ffff00000000000000026178652e7365746f7365742e656c706d000000000000ffff00000000000000036f687475610a0d746e6f6974617a6972000000000000ffff0000000000000004000000000000203a0000000000000000000000000000000300000000000000056e65746e6f630a0d203a657079742d74000000000000ffff0000000000000006746163696c7070616e6f736a2f6e6f69000000000000ffff000000000000000763656e6e6f630a0d6c63203a6e6f6974000000000000ffff00000000000000086e6f430a0d65736f6e654c2d746e6574000000000000ffff00000000000000090d3234203a687467746974227b0a0d0a000000000000ffff000000000000000a225c61223a22656c74786574222c2262000000000000ffff000000000000000b0000000000223a2200000000000000000000000000000007000000000000000c0000007d22000000000000000000000000000000000000180000000000000042000000000000000e000000000000000e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b30000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000"
    );
    let mut redacted = filled.text.to_vec();
    for r in &filled.private {
        redacted[r.clone()].fill(0);
    }
    assert_eq!(check_template(&cap, &args, &redacted, &filled.private), Ok(filled.lengths.clone()));
    let mut other = redacted.clone();
    other[0] ^= 1;
    assert_eq!(check_template(&cap, &args, &other, &filled.private), Err(TemplateMismatch::Public(0)));
    let mut shown = redacted.clone();
    let at = filled.private[0].start;
    shown[at] = b'x';
    assert_eq!(check_template(&cap, &args, &shown, &filled.private), Err(TemplateMismatch::NotRedacted(at)));
    let mut more = vec![0..4];
    more.extend(filled.private.iter().cloned());
    assert_eq!(check_template(&cap, &args, &redacted, &more), Err(TemplateMismatch::Range(0)));
    assert!(check_template(&cap, &args, &redacted, &filled.private[..1]).is_err());
}

/// `Kat.token`, `Kat.discharged` (`PanZk.ToolCall.Shapes`): a grant waiting on verifier 11's caveat
/// 12 and the token verifier 11 issued agent 9 for the notes host. The token's bytes and the
/// authorization's digest are Lean's; the third-party clause admits the call with the token and
/// refuses it without it, with it twice, expired, or issued to another agent.
#[test]
fn a_discharged_caveat_is_leans() {
    let cap = notes();
    let token = DischargeToken {
        verifier: 11,
        caveat_id: 12,
        subject: 9,
        target_scope: GrantScope::Bushel(Capability::host_bushel(&cap.server)),
        discharge_nonce: 13,
        call_bind: None,
        expiry_era: 1000,
    };
    assert_eq!(
        hex(&token.bytes()),
        "0b000000000000000c0000000000000009000000000000000d00000000000000e803000000000000012e6c492a9cbe3eff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000"
    );
    let mut a = auth(&cap);
    a.grant.caveats = vec![ThirdPartyCaveat { verifier: 11, caveat_id: 12 }];
    a.discharges = vec![token];
    assert_eq!(hex(&a.digest()), "03db0c1832ee9b5bc80dbfd26d7959bb3d10c658637928c815fe78037af45077");
    let registered = PreparedCapability::new(cap.clone());
    assert_eq!(registered.call_clause(&a), Ok(()));
    assert_eq!(call_clause(&cap, &a), Ok(()));
    let with = |ds: Vec<DischargeToken>| {
        let mut b = a.clone();
        b.discharges = ds;
        let result = registered.call_clause(&b);
        assert_eq!(result, call_clause(&cap, &b));
        result
    };
    assert_eq!(with(vec![]), Err(Clause::Caveat));
    assert_eq!(with(vec![token, token]), Err(Clause::Caveat));
    assert_eq!(with(vec![DischargeToken { expiry_era: 998, ..token }]), Err(Clause::Caveat));
    assert_eq!(with(vec![DischargeToken { subject: 8, ..token }]), Err(Clause::Caveat));
}

#[test]
fn each_clause_is_named() {
    let cap = notes();
    let ok = auth(&cap);
    let registered = PreparedCapability::new(cap.clone());
    assert_eq!(registered.digest(), cap.digest());
    assert_eq!(registered.object(), cap.object());
    assert_eq!(registered.capability(), &cap);
    assert_eq!(registered.call_clause(&ok), Ok(()));
    assert_eq!(call_clause(&cap, &ok), Ok(()));
    let with = |f: &dyn Fn(&mut CallAuth)| {
        let mut a = ok.clone();
        f(&mut a);
        let result = registered.call_clause(&a);
        assert_eq!(result, call_clause(&cap, &a));
        result
    };
    assert_eq!(with(&|a| a.capability[0] ^= 1), Err(Clause::Capability));
    assert_eq!(with(&|a| a.agent = 8), Err(Clause::Presentation));
    assert_eq!(with(&|a| a.era = 1001), Err(Clause::Expired));
    assert_eq!(with(&|a| a.grant.scope = GrantScope::Bushel(Capability::host_bushel(b"api.github.com"))), Err(Clause::Scope));
    let other = {
        let mut name = cap.name();
        name.0[0] ^= 1;
        GrantScope::Object(cap.object().bushel, name)
    };
    assert_eq!(with(&|a| a.grant.scope = other), Err(Clause::Scope));
    assert_eq!(with(&|a| a.grant.scope = GrantScope::on(cap.object())), Ok(()));
    assert_eq!(with(&|a| a.grant.ops_mask = 1), Err(Clause::Operation));
    assert_eq!(with(&|a| a.spent = 45), Ok(()));
    assert_eq!(with(&|a| a.spent = 46), Err(Clause::Budget));
    assert_eq!(with(&|a| a.grant.caveats.push(ThirdPartyCaveat { verifier: 1, caveat_id: 2 })), Err(Clause::Caveat));
    assert_eq!(with(&|a| a.args.push((b"tags".to_vec(), HoleView::Hidden))), Err(Clause::UnknownSlot(b"tags".to_vec())));
    assert_eq!(with(&|a| a.args.push((b"title".to_vec(), HoleView::Hidden))), Err(Clause::DuplicateSlot(b"title".to_vec())));
    assert_eq!(with(&|a| { a.args.pop(); }), Err(Clause::MissingSlot(b"text".to_vec())));
    // Expiry is checked before scope, scope before the slots.
    assert_eq!(
        with(&|a| {
            a.era = 1001;
            a.grant.ops_mask = 1;
            a.args.clear();
        }),
        Err(Clause::Expired)
    );
}

/// `PanZk.ToolCall.Episode.Kat`: the plan, the episode's run, and the thought `0 2 7 1 0` calling a
/// note, the git comment (another host), nothing, a note and a note over the slice.
#[test]
fn episode_plan_run_and_calls_are_leans() {
    use crate::shapes::GIT_ISSUE_COMMENT;
    let notes = notes();
    let git = Capability::from_bytes(&unhex(GIT_ISSUE_COMMENT)).unwrap();
    let plan = ToolPlan {
        intents: vec![
            Intent { capability: notes.clone(), slots: vec![(b"title".to_vec(), Source::Lit(b"episode".to_vec())), (b"text".to_vec(), Source::Thought)] },
            Intent { capability: notes.clone(), slots: vec![(b"title".to_vec(), Source::Mail(0)), (b"text".to_vec(), Source::Lit(b"from mail".to_vec()))] },
            Intent { capability: git, slots: vec![(b"comment".to_vec(), Source::Thought)] },
        ],
        scope: GrantScope::Bushel(Capability::host_bushel(&notes.server)),
        ops: 4,
        cap: 12,
    };
    assert_eq!(hex(&plan.digest()), "4543879f32142aa8996300bf28b8fcb0697be0ac1f06a1ccf8af470fa18e31e9");
    assert_eq!(ToolPlan::from_bytes(&plan.bytes()), Ok(plan.clone()));
    let episode = Episode {
        agent: 1,
        canonical: [0x11; 50],
        seed: [0x22; 50],
        thought: vec![0, 2, 7, 1, 0],
        mail: vec![vec![9, 10]],
        epoch: 3,
        start: 0,
        era: 3,
    };
    assert_eq!(token_text(&episode.thought), b"0 2 7 1 0");
    assert_eq!(hex(&episode.run()), "a1a95d2d487464a08bbc323e567af5fcc59fedf7da11c22696c67beb9567bc94");
    let planned = episode.planned(&plan);
    let outcomes: Vec<(u64, Result<(), Clause>)> = planned.iter().map(|p| (p.auth.spent, p.clause.clone())).collect();
    assert_eq!(outcomes, [(0, Ok(())), (5, Err(Clause::Scope)), (5, Ok(())), (10, Err(Clause::Budget))]);
    assert_eq!(episode.spent(&plan), 10);
    let digests: Vec<String> = planned.iter().map(|p| hex(&p.auth.digest())).collect();
    assert_eq!(
        digests,
        [
            "e33cbae78c8d1337a25a18243814b996f11e058cf0b35d13a9f5379943eaebe2",
            "89720709396c3d65b6bd9bd3bd0f71a2d48266ede0db52d9722f84e5c517ddc2",
            "41b619e6f1655ef366bd34c2ce0e13f8e5106b87c1cbb2e1a80c1ee2e1267d01",
            "fe870b86352f23d9b438e2775de76fbcbe47bd76bf0d08813304942d4346f878",
        ]
    );
}
