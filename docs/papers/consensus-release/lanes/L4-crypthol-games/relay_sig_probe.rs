// NOT RUN. Proposed regression test for pqtr/crates/pqtr-mpc (add to src/tests.rs, which has the
// helpers `adversary`, `random32`, `Params`). Written against commit 7f1dcab's API.
//
// Claim to test (found by reading, while modelling resolve_dispute in Isabelle): on a relayed link,
// `inbox_map` (protocol.rs, l.623-641 at 7f1dcab) takes the first `PostBody::Relay` of the sender
// without checking its signature or session, while `resolve_dispute` (l.879-888) replays the
// recipient only on a relay that passes `pki.verify`. A corrupt sender that posts a relay with a bad
// signature therefore makes the honest recipient's replay differ from what it did, and the honest
// recipient is blamed (rule "chain post differs from its replay").
//
// Attempt 1: corrupt 3 withholds its Deal message to honest 0 but presents a signed copy in the
// dispute -> disputed pair (0, 3), no blame. Attempt 2 (link relayed): corrupt 3 posts its Deal
// message to 0 as a relay with a zero signature, then raises a complaint to force a dispute.
// Expected if the claim holds: attempts[1].dispute.blamed contains 0 (an honest party).
#[test]
fn probe_unverified_relay_blames_honest_recipient() {
    use crate::protocol::Msg;
    let p = Params::new(7).unwrap();
    let corrupt = BTreeSet::from([3usize]);
    let mut withheld: Option<Vec<F>> = None;
    let mut adv = adversary(&[3], |ctx, me, mut out| {
        let relayed = ctx.plan.relayed(0, me);
        match ctx.round {
            Round::Deal => {
                let pos = out.p2p.iter().position(|(to, _)| *to == 0);
                if let Some(i) = pos {
                    let (_, body) = out.p2p.remove(i);
                    if relayed {
                        // the honest body, but an invalid signature, posted as the relay
                        out.post = Some(PostBody::Relay(Msg {
                            session: ctx.plan.session,
                            round: Round::Deal,
                            from: me,
                            to: 0,
                            body,
                            sig: [0u8; 32],
                        }));
                    } else {
                        withheld = Some(body);
                    }
                }
            }
            Round::Check if relayed => {
                if let Some(PostBody::Check { complaint, .. }) = out.post.as_mut() {
                    *complaint = true; // force a dispute
                }
            }
            Round::Dispute if !relayed => {
                if let (Some(PostBody::Dispute(d)), Some(body)) = (out.post.as_mut(), withheld.clone()) {
                    d.outbox.push(ctx.sign(Round::Deal, me, 0, body).unwrap());
                }
            }
            _ => {}
        }
        out
    });
    let out = p.generate_keys(&[random32()], &mut adv);
    let report = match &out {
        Ok(o) => &o.report,
        Err(_) => panic!("inspect the error's report instead"),
    };
    assert_eq!(report.attempts[0].dispute.pairs, BTreeSet::from([(0, 3)]));
    // The soundness property: an honest party is never blamed.
    for a in &report.attempts {
        assert!(a.dispute.blamed.is_subset(&corrupt), "honest party blamed: {:?}", a.dispute.blamed);
    }
}
