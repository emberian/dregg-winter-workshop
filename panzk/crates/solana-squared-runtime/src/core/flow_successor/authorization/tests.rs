// SPDX-License-Identifier: AGPL-3.0-or-later
//! Reuse the five-owner ceremony and the actual first two headers in the
//! caller. All the refusals below keep the successful ceremony evidence.
use super::*;

#[allow(clippy::too_many_arguments)]
pub(in crate::core::flow::successor) fn exercise(
    m: &NetworkManifest, history: &History, parent: &Public, next: &Public,
    checked: &CheckedReshare, env: &mut Env, start: &DeskState,
    headers: &[Header], scripts: &[Script],
) -> Result<(), String> {
    assert_eq!(headers.len(), 2);
    let prefix = CheckedGrantCandidate::stage(m, history, parent, next, checked, env, start)?;
    let mut verify = |begin: &DeskState, hs: &[Header], ss: &[Script]| {
        CheckedGrantCandidate::check(m, history, parent, next, checked, env, begin, hs, ss)
    };
    let original = verify(start, headers, scripts)?;
    assert_eq!(original.headers(), headers);
    assert_eq!(original.staged(), prefix);
    assert_ne!(prefix, original.commitment());
    assert_eq!(original.claim().boundary.next, headers[1].seq + 1);
    assert!(verify(start, &headers[1..], &scripts[1..]).is_err());
    assert!(verify(start, headers, &scripts[..1]).is_err());
    assert!(verify(start, &[headers[1], headers[0]], scripts).is_err());
    let mut changed = scripts.to_vec();
    changed[0].checks.push(true);
    assert!(verify(start, headers, &changed).is_err());
    let mut changed = scripts.to_vec();
    changed[0].public = scripts[1].public.clone();
    assert!(verify(start, headers, &changed).is_err());
    let mut changed = headers.to_vec();
    changed[1].post_state[0] ^= 1;
    assert!(verify(start, &changed, scripts).is_err());
    let mut wrong_start = start.clone();
    wrong_start.made[0] ^= 1;
    assert!(verify(&wrong_start, headers, scripts).is_err());
    let reopened = verify(start, headers, scripts)?;
    assert_eq!(original.commitment(), reopened.commitment());
    assert!(CheckedGrantCandidate::check(m, history, next, parent, checked, env, start, headers, scripts).is_err());

    // Changing exact stakes while preserving the same seat allocation
    // cannot preserve the public input to the grant proof.
    let claim = original.claim();
    let ceremony = checked.check(m, parent, next)?;
    let prefix = |policy: &Policy, event| statement(policy, &claim.parent, &claim.successor, event).finalize();
    let mut other = claim.policy.clone();
    other.stakes[0] -= 1;
    other.stakes[1] += 1;
    assert_ne!(prefix(&claim.policy, ceremony), prefix(&other, ceremony));
    let mut another = ceremony;
    another[0] ^= 1;
    assert_ne!(prefix(&claim.policy, ceremony), prefix(&claim.policy, another));
    Ok(())
}
