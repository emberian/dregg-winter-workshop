//! Known answers computed by the Lean definitions (`PanZk.ToolCall.Shapes.Kat`, whose `#guard`s
//! pin the same values), and the clauses of `callClause` on one capability.

use dregg_authmesh::{AuthGrant, GrantScope, ThirdPartyCaveat};
use zeroize::Zeroizing;

use crate::*;

fn unhex(s: &str) -> Vec<u8> {
    (0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap()).collect()
}

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

/// `Capability.bytes notesAppend`.
const NOTES_APPEND: &str = "12000000000000006e6f7465732e6578616d706c652e746573740400000000000000504f535409000000000000002f76312f6e6f74657303000000000000000d00000000000000617574686f72697a6174696f6e0100000000000000000c00000000000000636f6e74656e742d747970650010000000000000006170706c69636174696f6e2f6a736f6e0a00000000000000636f6e6e656374696f6e000500000000000000636c6f736509000000000000000009000000000000007b227469746c65223a00010000000000000022010000000000000000000100000000000000220008000000000000002c2274657874223a00010000000000000022010100000000000000000100000000000000220001000000000000007d0000000000000000020000000000000005000000000000007469746c6500000000000000000400000000000000746578740100000000000000000500000000000000";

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
    assert_eq!(cap.object(), (18392347506161314862, 16145375037132379176));
    assert_eq!(cap.op(), Some(2));
    let mut longer = unhex(NOTES_APPEND);
    longer.push(0);
    assert_eq!(Capability::from_bytes(&longer), Err(WireError::Trailing));
}

#[test]
fn record_digests_and_context_are_leans() {
    let cap = notes();
    let a = auth(&cap);
    assert_eq!(hex(&a.digest()), "b1942476413d88849ae9820cb737c07d64accb57b30513c06a5bc5c7bcebe2d2");
    let refused = CallRecord { auth: a.clone(), outcome: Outcome::Refused(Clause::MissingSlot(b"text".to_vec())) };
    assert_eq!(hex(&refused.digest()), "e38748468b22d75aafd7e63043cdb52c133ebd57c17609e34acd3da07e8d0e41");
    let w = refused.words();
    assert_eq!(w[0].to_le_bytes(), refused.digest()[..8]);
    assert_eq!(
        hex(&witnessed_context(&[3; 32], 2, &[4; 32], &a.digest())),
        "a146adfdc5a42dabc46f630fe237ca46570d90eeaf1461f65831239842e6d296"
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

#[test]
fn each_clause_is_named() {
    let cap = notes();
    let ok = auth(&cap);
    assert_eq!(call_clause(&cap, &ok), Ok(()));
    let with = |f: &dyn Fn(&mut CallAuth)| {
        let mut a = ok.clone();
        f(&mut a);
        call_clause(&cap, &a)
    };
    assert_eq!(with(&|a| a.capability[0] ^= 1), Err(Clause::Capability));
    assert_eq!(with(&|a| a.agent = 8), Err(Clause::Presentation));
    assert_eq!(with(&|a| a.era = 1001), Err(Clause::Expired));
    assert_eq!(with(&|a| a.grant.scope = GrantScope::Bushel(Capability::host_bushel(b"api.github.com"))), Err(Clause::Scope));
    assert_eq!(with(&|a| a.grant.scope = GrantScope::Object(cap.object().0, cap.object().1 ^ 1)), Err(Clause::Scope));
    assert_eq!(with(&|a| a.grant.scope = GrantScope::Object(cap.object().0, cap.object().1)), Ok(()));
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
