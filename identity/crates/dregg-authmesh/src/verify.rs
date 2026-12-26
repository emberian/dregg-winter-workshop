//! The one verifier of a presented grant.
//!
//! [`Verifier::authorize`] is the entry point every consumer uses: a Bushel host deciding a
//! call, a broker releasing a secret, a custodian opening a gated envelope, a directory taking
//! a name operation. It checks who tagged what and asks [`crate::decide`] everything else.

#[allow(unused_imports)]
use crate::prelude::*;
use alloc::collections::BTreeSet;

use crate::ctx::{AuthCtx, AuthFailure};
use crate::word;
use crate::word::Meter;
use crate::grant::{
    AuthGrant, CallEvidence, DelegationLink, Digest50, GrantScope, HostId, IdCommit, NoTranscript, PrincipalId, SignedDischarge, Target, digest50,
    discharge_message, host_bound_message, link_message, rule_message, words_bytes,
};

/// Checks a principal's tag on a message, and the folded authority proofs it understands.
pub trait CallAuthenticator {
    /// A proof that a root granted a caller some grant through hops it does not show
    /// ([`CallAuthority::Folded`]). An authenticator without one uses
    /// [`core::convert::Infallible`], so no folded presentation can be built for it.
    type Folded;

    fn verify(&self, principal: PrincipalId, message: &[u8], tag: &[u8]) -> bool;

    /// The grant `root` gave `caller`, if `proof` proves it for the message `message` the
    /// caller tagged; `None` if it does not.
    fn verify_folded(&self, root: PrincipalId, caller: PrincipalId, message: &Digest50, proof: &Self::Folded) -> Option<AuthGrant>;

    /// The commitment ([`PrincipalGenesis::commit`]) of the public verifying key this
    /// authenticator holds for `principal`, if it holds one.
    ///
    /// A 64-bit principal index is too short to pin a long-lived policy by, so a consumer that
    /// pins a principal by its key (a gated envelope's root) asks which key stands at the index.
    /// An authenticator of symmetric keys holds no public key and answers `None`.
    ///
    /// [`PrincipalGenesis::commit`]: crate::PrincipalGenesis::commit
    fn key_commit(&self, _principal: PrincipalId) -> Option<IdCommit> {
        None
    }
}

/// How a call shows the authority it acts under.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CallAuthority<P> {
    /// A delegation chain in the clear, each link tagged by the holder of the grant before it.
    /// Empty: the caller acts on its own authority.
    Chain(Vec<DelegationLink>),
    /// A proof, checked by [`CallAuthenticator::verify_folded`], that the root granted the caller
    /// a grant through hops it does not show. It proves over the message the caller tags, which
    /// commits to the mode but not to the proof.
    Folded(P),
    /// The capability in this slot of the caller's node in the verifier's own table
    /// ([`Standing::slot`]). The verifier put it there on a turn it checked, so the call shows
    /// no chain.
    Slot(u32),
}

impl<P> CallAuthority<P> {
    /// The bytes of the authority in the message a caller tags: the mode, and for a chain its
    /// grants.
    pub fn bytes(&self) -> Vec<u8> {
        match self {
            CallAuthority::Chain(links) => {
                let mut bytes = vec![0u8];
                for l in links {
                    bytes.extend_from_slice(&l.grant.bytes());
                }
                bytes
            }
            CallAuthority::Folded(_) => vec![1u8],
            CallAuthority::Slot(slot) => [&[2u8][..], &slot.to_le_bytes()].concat(),
        }
    }
}

/// What a verifier's embedder holds that a presentation refers to.
pub trait Standing<X = NoTranscript> {
    /// The grant in `slot` of `caller`'s node of the embedder's capability table. An embedder
    /// without a table has none.
    fn slot(&self, _caller: PrincipalId, _slot: u32) -> Option<AuthGrant> {
        None
    }

    /// Whether an earlier call consumed the one-shot discharge `(verifier, discharge_nonce)`.
    fn discharge_consumed(&self, key: (PrincipalId, u64)) -> bool;

    /// Whether `discharge` was issued by its verifier. `tag_ok` checks a principal's tag on a
    /// 50-byte message under the verifier's deployment. The default is a discharge with no
    /// transcript whose tag covers [`discharge_message`]; an embedder whose caveats are answered
    /// by evidence checks that evidence here.
    fn discharge_issued(&self, discharge: &SignedDischarge<X>, tag_ok: &dyn Fn(PrincipalId, &Digest50, &[u8]) -> bool) -> Result<(), AuthFailure> {
        if discharge.transcript.is_some() {
            return Err(AuthFailure::BadOracleTranscript);
        }
        if !tag_ok(discharge.token.verifier, &discharge_message(&discharge.token), &discharge.tag) {
            return Err(AuthFailure::BadDischargeTag);
        }
        Ok(())
    }
}

/// What a caller presents to act on `target` for `root`.
#[derive(Clone, Debug)]
pub struct Presentation<'a, P, X = NoTranscript> {
    pub caller: PrincipalId,
    /// The root authority the grant comes from. With an empty chain this is the caller.
    pub root: PrincipalId,
    pub target: Target,
    /// The digest of what the caller is doing. A call-bound discharge names it.
    pub action: Digest50,
    pub authority: &'a CallAuthority<P>,
    pub evidence: &'a CallEvidence<X>,
}

impl<P, X> Presentation<'_, P, X> {
    /// The message the caller tags, for a consumer with no message format of its own.
    pub fn message(&self) -> Digest50 {
        digest50(
            b"authmesh.presentation.v1",
            &[&words_bytes(&[self.caller, self.root]), &self.target.bytes(), &self.authority.bytes(), &self.evidence.bytes(), &self.action],
        )
    }
}

/// The verifier of one deployment: an authenticator and the deployment its tags are bound to.
pub struct Verifier<'a, A> {
    pub auth: &'a A,
    pub host_id: &'a HostId,
}

impl<A: CallAuthenticator> Verifier<'_, A> {
    /// Whether `tag` is `principal`'s on `message` under this deployment.
    pub fn tag_ok(&self, principal: PrincipalId, message: &Digest50, tag: &[u8]) -> bool {
        self.auth.verify(principal, &host_bound_message(self.host_id, message), tag)
    }

    /// The grant a delegation chain from `root` ends in: each link is tagged by the holder of
    /// the grant before it and attenuates that grant. These are the facts `LinksChecked` names,
    /// and `links_checked_sound` says what follows from them.
    pub fn walk_chain(&self, root: PrincipalId, links: &[DelegationLink]) -> Result<AuthGrant, AuthFailure> {
        let initial = AuthGrant::own(root);
        let mut grant = &initial;
        for link in links {
            if !self.tag_ok(grant.holder, &link_message(grant, &link.grant), &link.tag) {
                return Err(AuthFailure::BadLinkTag);
            }
            if !link.grant.attenuates(grant) {
                return Err(AuthFailure::NotAnAttenuation);
            }
            grant = &link.grant;
        }
        Ok(grant.clone())
    }

    /// The verified context of a presentation whose caller tag over `message` has been checked,
    /// at era `era`, or why there is none.
    ///
    /// The grant comes from the chain, the folded proof or the embedder's slot; in each case it
    /// attenuates the root's own grant. It must be the caller's and unexpired. A presented rule
    /// must be the root's and tagged by it, with a companion chain to the caller. Every
    /// presented discharge must be issued by its verifier, unexpired, unconsumed and presented
    /// once.
    pub fn context<X, S: Standing<X>>(&self, standing: &S, p: &Presentation<'_, A::Folded, X>, message: &Digest50, era: u64) -> Result<AuthCtx, AuthFailure> {
        let own = AuthGrant::own(p.root);
        let grant = match p.authority {
            CallAuthority::Chain(links) => self.walk_chain(p.root, links)?,
            CallAuthority::Folded(proof) => {
                let grant =
                    self.auth.verify_folded(p.root, p.caller, &host_bound_message(self.host_id, message), proof).ok_or(AuthFailure::BadAuthorityProof)?;
                if !grant.attenuates(&own) {
                    return Err(AuthFailure::BadAuthorityProof);
                }
                grant
            }
            CallAuthority::Slot(slot) => {
                let grant = standing.slot(p.caller, *slot).ok_or(AuthFailure::NoCapability)?;
                if grant.root != p.root {
                    return Err(AuthFailure::NoCapability);
                }
                if !grant.attenuates(&own) {
                    return Err(AuthFailure::NotAnAttenuation);
                }
                grant
            }
        };
        if grant.holder != p.caller {
            return Err(AuthFailure::BadLinkTag);
        }
        if !grant.live(era) {
            return Err(AuthFailure::GrantExpired);
        }
        let amplifier = match &p.evidence.amplifier {
            None => None,
            Some(a) => {
                if a.rule.root != p.root || !self.tag_ok(a.rule.root, &rule_message(&a.rule), &a.rule_tag) {
                    return Err(AuthFailure::BadRuleTag);
                }
                let companion = self.walk_chain(p.root, &a.companion)?;
                if companion.holder != p.caller {
                    return Err(AuthFailure::BadLinkTag);
                }
                if !companion.live(era) {
                    return Err(AuthFailure::GrantExpired);
                }
                Some((a.rule, companion))
            }
        };
        let mut discharges = Vec::with_capacity(p.evidence.discharges.len());
        let mut seen = BTreeSet::new();
        for d in &p.evidence.discharges {
            standing.discharge_issued(d, &|principal, m, tag| self.tag_ok(principal, m, tag))?;
            if !word::live(era, d.token.expiry_era) {
                return Err(AuthFailure::DischargeExpired);
            }
            let key = d.token.key();
            if standing.discharge_consumed(key) || !seen.insert(key) {
                return Err(AuthFailure::DischargeReplayed);
            }
            discharges.push(d.token);
        }
        Ok(AuthCtx { caller: p.caller, grant, target: p.target, verified_era: era, amplifier, discharges, call_digest: Some(p.action) })
    }

    /// **The entry point.** The verified context of a presentation the caller tagged with `tag`
    /// over `message` ([`Presentation::message`], or the consumer's own message format), at era
    /// `era`.
    pub fn authorize<X, S: Standing<X>>(
        &self,
        standing: &S,
        p: &Presentation<'_, A::Folded, X>,
        message: &Digest50,
        tag: &[u8],
        era: u64,
    ) -> Result<AuthCtx, AuthFailure> {
        if !self.tag_ok(p.caller, message, tag) {
            return Err(AuthFailure::BadCallTag);
        }
        self.context(standing, p, message, era)
    }
}

/// A policy a consumer pins (`PanZk.Bushel.AuthmeshPolicyGate`): the caller must act for `root`
/// on every operation of `required_ops_mask`, on an object `scope` covers, in a context
/// verified no later than `max_era`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PolicyGate {
    pub root: PrincipalId,
    pub scope: GrantScope,
    pub required_ops_mask: u64,
    pub max_era: u64,
}

impl PolicyGate {
    /// The bytes a policy id commits to (`policyBindingFields`, injective by
    /// `policyBindingFields_injective`), without a region tag.
    pub fn bytes(&self) -> Vec<u8> {
        let mut v = words_bytes(&[self.root, self.required_ops_mask, self.max_era]);
        v.extend_from_slice(&self.scope.bytes());
        v
    }

    /// Whether the gate requires an operation ([`word::gate_requires_ops`]). A gate that
    /// requires none is satisfied by a context whatever its root (`satisfiedBy_root_irrelevant`);
    /// a consumer refuses to pin one.
    pub fn requires_ops(&self) -> bool {
        word::gate_requires_ops(self.required_ops_mask)
    }

    /// `AuthmeshPolicyGate.satisfiedBy` without its consumption clause (`satisfiedBy_iff`): the
    /// context is on `target`, the gate's scope covers it, the context is no later than
    /// `max_era`, each of the 64 operation bits the gate requires is done for the gate's root,
    /// and every presented discharge is one the call uses. [`ConsumedDischarges::admit`] adds
    /// the consumption.
    pub fn admits(&self, ctx: &AuthCtx, target: Target) -> bool {
        word::gate_frame(&self.scope, target, ctx.target(), ctx.verified_era(), self.max_era)
            && (0..64u32).all(|bit| !word::permits(self.required_ops_mask, bit as u64) || ctx.acts_for_on(target, bit) == self.root)
            && ctx.all_discharges_used(target)
    }
}

/// The one-shot discharges a consumer has consumed (`consumed` of `consumeDischarges`).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ConsumedDischarges {
    keys: BTreeSet<(PrincipalId, u64)>,
}

impl ConsumedDischarges {
    pub fn contains(&self, key: (PrincipalId, u64)) -> bool {
        self.keys.contains(&key)
    }

    /// The consumed keys in ascending order, for a consumer to write down and collect again.
    pub fn iter(&self) -> impl ExactSizeIterator<Item = (PrincipalId, u64)> + '_ {
        self.keys.iter().copied()
    }

    /// `AuthmeshPolicyGate.stepTransition`: when `gate` admits `ctx` on `target` and none of the
    /// discharges the call uses was consumed, consume them and say yes. Otherwise nothing
    /// changes. A second admission of the same context is refused when it carried a discharge
    /// (`stepTransition_prevents_replay`).
    pub fn admit(&mut self, gate: &PolicyGate, ctx: &AuthCtx, target: Target) -> bool {
        let used = ctx.used_discharge_keys(target);
        if !gate.admits(ctx, target) || used.iter().any(|k| self.keys.contains(k)) {
            return false;
        }
        self.keys.extend(used);
        true
    }
}

impl FromIterator<(PrincipalId, u64)> for ConsumedDischarges {
    fn from_iter<I: IntoIterator<Item = (PrincipalId, u64)>>(keys: I) -> Self {
        Self { keys: keys.into_iter().collect() }
    }
}

impl<X> Standing<X> for ConsumedDischarges {
    fn discharge_consumed(&self, key: (PrincipalId, u64)) -> bool {
        self.contains(key)
    }
}

/// Metering a grant's slice: the [`Meter`] of [`crate::word`], measured against the grant.
impl Meter {
    /// Debit `amount` units of `grant`'s slice ([`Meter::debit_within`] its `cap`).
    pub fn debit(&mut self, grant: &AuthGrant, amount: u64) -> bool {
        self.debit_within(grant.cap, amount)
    }

    /// Charge `amount` units, possibly none, of `grant`'s slice ([`Meter::charge_within`] its
    /// `cap`).
    pub fn charge(&mut self, grant: &AuthGrant, amount: u64) -> bool {
        self.charge_within(grant.cap, amount)
    }
}
