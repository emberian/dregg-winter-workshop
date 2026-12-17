//! The verified context of a call (`PanZk.Bushel.AuthCtx`) and why one was not built.

#[allow(unused_imports)]
use crate::prelude::*;
use crate::word::{self, AmpWords};
use crate::grant::{AmplifyRule, AuthGrant, Digest50, DischargeToken, PrincipalId, Target, ThirdPartyCaveat};

/// A verified call context (`PanZk.Bushel.AuthCtx`): the caller, the object the call is on, the
/// grant the caller holds, what it presented with it, and the era all of it was checked
/// against.
///
/// The fields are private so that every context satisfies what the kernel's `AuthCtx` carries
/// proofs of: the grant is the caller's, it and everything presented with it had not expired at
/// the verified era, and its slice ends within a word. [`crate::Verifier`] builds one from a
/// presentation it checked; [`AuthCtx::of_grant`] builds one from a grant whose issuance the
/// embedder answers for.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AuthCtx {
    pub(crate) caller: PrincipalId,
    pub(crate) grant: AuthGrant,
    pub(crate) target: Target,
    pub(crate) verified_era: u64,
    pub(crate) amplifier: Option<(AmplifyRule, AuthGrant)>,
    pub(crate) discharges: Vec<DischargeToken>,
    pub(crate) call_digest: Option<Digest50>,
}

impl AuthCtx {
    /// The context of the holder of `grant` on `target` at `era`, presenting nothing else, or
    /// `None` if the grant had expired at `era` or its slice does not fit a word.
    ///
    /// This checks what a context's fields promise and nothing about where the grant came
    /// from: the embedder that calls it answers for the grant having been issued by its root
    /// (a capability it holds in its own table, a bearer payment it verified).
    pub fn of_grant(grant: AuthGrant, target: Target, era: u64) -> Option<Self> {
        (grant.live(era) && grant.slice_end().is_some()).then(|| Self {
            caller: grant.holder,
            grant,
            target,
            verified_era: era,
            amplifier: None,
            discharges: Vec::new(),
            call_digest: None,
        })
    }

    pub fn caller(&self) -> PrincipalId {
        self.caller
    }

    pub fn grant(&self) -> &AuthGrant {
        &self.grant
    }

    pub fn target(&self) -> Target {
        self.target
    }

    pub fn verified_era(&self) -> u64 {
        self.verified_era
    }

    pub fn call_digest(&self) -> Option<Digest50> {
        self.call_digest
    }

    /// The discharges the caller presented, each checked to be issued, unexpired and unconsumed.
    pub fn discharges(&self) -> &[DischargeToken] {
        &self.discharges
    }

    /// The rule and companion grant the caller presented, if any.
    pub fn amplifier(&self) -> Option<&(AmplifyRule, AuthGrant)> {
        self.amplifier.as_ref()
    }

    /// Make the grant wait on one more caveat. A grant with an added caveat attenuates the
    /// grant without it (`Attenuates.caveats`), so this never widens what the context confers.
    pub fn require_caveat(&mut self, caveat: ThirdPartyCaveat) {
        if !self.grant.caveats.contains(&caveat) {
            self.grant.caveats.push(caveat);
        }
    }

    /// The word one past the last unit of the grant's slice (`AuthCtx.sliceEnd`). The slice of
    /// a context's grant fits a word.
    pub fn slice_end(&self) -> u64 {
        self.grant.offset.wrapping_add(self.grant.cap)
    }

    /// `AuthCtx.applies` (`applies_eq`): the scope of `grant` covers `target` and each of its
    /// caveats is discharged for the caller on `target`.
    fn applies(&self, grant: &AuthGrant, target: Target) -> bool {
        grant.scope.covers(target) && grant.discharged(self.caller, target, self.call_digest.as_ref(), &self.discharges)
    }

    fn amp_words(&self, target: Target) -> AmpWords {
        match &self.amplifier {
            None => AmpWords::default(),
            Some((rule, companion)) => AmpWords {
                amp: true,
                rule_root: rule.root,
                sealer: rule.sealer as u64,
                unsealer: rule.unsealer as u64,
                yields: rule.yields as u64,
                comp_root: companion.root,
                comp_mask: companion.ops_mask,
                comp_applies: self.applies(companion, target),
            },
        }
    }

    /// The principal operation `bit` on `target` is done for (`AuthCtx.actsForOn`,
    /// `actsFor64_eq_of_none`, `actsFor64_eq_of_some`): the root of the grant when the grant
    /// confers the operation on that target, directly or by amplification; the caller
    /// otherwise.
    pub fn acts_for_on(&self, target: Target, bit: u32) -> PrincipalId {
        word::acts_for(
            self.caller,
            self.grant.root,
            self.grant.ops_mask,
            bit as u64,
            self.applies(&self.grant, target),
            self.amp_words(target),
        )
    }

    /// The principal operation `bit` is done for on the object the call is on
    /// (`AuthCtx.actsFor`).
    pub fn acts_for(&self, bit: u32) -> PrincipalId {
        self.acts_for_on(self.target, bit)
    }

    /// `AuthCtx.actsForSelf` (`actsForSelf64_eq_of_none`, `actsForSelf64_eq_of_some`): the
    /// principal operation `bit` is done for on `self_target`, which is the caller unless this
    /// context is on `self_target`.
    pub fn acts_for_self(&self, self_target: Target, bit: u32) -> PrincipalId {
        word::acts_for_self(
            self.target,
            self_target,
            self.caller,
            self.grant.root,
            self.grant.ops_mask,
            bit as u64,
            self.applies(&self.grant, self_target),
            self.amp_words(self_target),
        )
    }

    /// `AuthCtx.usedByCall` (`usedByCall_eq`): the presented token `d` answers a caveat of the
    /// grant or of the companion grant, for the caller, on `target`.
    pub fn discharge_used_by_call(&self, target: Target, d: &DischargeToken) -> bool {
        let cd = self.call_digest.as_ref();
        let answers = |g: &AuthGrant| g.caveats.iter().any(|c| d.discharges(c, self.caller, target, cd));
        answers(&self.grant) || self.amplifier.as_ref().is_some_and(|(_, companion)| answers(companion))
    }

    /// The `(verifier, discharge_nonce)` keys of the presented discharges this call uses on
    /// `target` (`AuthCtx.usedDischarges`).
    pub fn used_discharge_keys(&self, target: Target) -> Vec<(PrincipalId, u64)> {
        self.discharges.iter().filter(|d| self.discharge_used_by_call(target, d)).map(DischargeToken::key).collect()
    }

    /// `AuthCtx.allDischargesUsed`: every presented discharge answers a caveat of this call. A
    /// call that carries another subject's token, or a token for no caveat, is refused instead
    /// of consuming it (`consumeUsedDischarges_refuses_other_subject`).
    pub fn all_discharges_used(&self, target: Target) -> bool {
        self.discharges.iter().all(|d| self.discharge_used_by_call(target, d))
    }
}

/// Why a presentation gave no context.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AuthFailure {
    BadCallTag,
    BadLinkTag,
    NotAnAttenuation,
    GrantExpired,
    /// The sequence number of the call is not the target's current one.
    WrongSequence,
    /// The host holds no usable anchor root for the target's ordering domain.
    AnchorExpired,
    UnknownTarget,
    /// A folded authority proof the authenticator does not accept.
    BadAuthorityProof,
    /// An amplification rule that is not the call's root's, or not tagged by it.
    BadRuleTag,
    /// A discharge its verifier did not tag.
    BadDischargeTag,
    /// A discharge of an oracle caveat without a transcript whose proof verifies for the
    /// caveat's terms, or a transcript on a discharge of a caveat that asks for none.
    BadOracleTranscript,
    /// Oracle caveat terms their notary did not tag, or that differ from the registered ones.
    BadOracleCaveat,
    DischargeExpired,
    /// A one-shot discharge `(verifier, discharge_nonce)` was already consumed or duplicated.
    DischargeReplayed,
    /// Context target did not match the invoked object's own target identity.
    TargetMismatch,
    /// The caller's slot is empty, or holds no capability to the call's root.
    NoCapability,
    /// On a content-addressed host: the caller, the root or the target has no bound identity.
    UnboundIdentity,
    /// On a content-addressed host: the object being created is not the one its identity's
    /// genesis commits to (another class key or another initial state).
    GenesisMismatch,
    /// A presented one-shot discharge token belonged to another subject or answered no caveat of
    /// the call: refused instead of consumed.
    UnusedOrForeignDischarge,
}
