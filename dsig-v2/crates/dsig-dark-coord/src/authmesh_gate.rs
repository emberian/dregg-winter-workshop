//! What a custodian seat checks of a claim on an Authmesh gate.
//!
//! A sender encrypts to an [`AuthmeshGate`]: a root principal's verifying-key commitment, the
//! deployment that principal's tags are made for, and a policy (`PanZk.Bushel.AuthmeshPolicyGate`:
//! a scope, the operations required, a last era). A claimant presents a grant from that root: the
//! authority ([`CallAuthority`]: a chain of tagged links, or a folded proof the seat's
//! authenticator understands), the discharges of its caveats, and its own tag over a message that
//! names what it is asking the seat for ([`ReleaseRequest`]). The seat calls
//! [`AuthmeshGate::check`], which is [`Verifier::authorize`] followed by [`PolicyGate::admits`],
//! at the seat's own era, and consumes the one-shot discharges the claim used with
//! [`Admitted::consume`] ([`ConsumedDischarges::admit`]) when it releases.
//!
//! No rule of Authmesh is written here. Every decision is the compiled
//! `PanZk.Authmesh.Decision`, reached through `dregg-authmesh`; `satisfiedBy_iff` and
//! `links_checked_sound` (`PanZk.Authmesh.DecisionSound`) say what an admitted claim is, under
//! `TagsBind`. This module adds the bytes a claimant tags for a release and the pin of the root
//! principal's key.

use core::hash::{Hash, Hasher};

use dregg_authmesh::{Presentation, Verifier, compact_index, digest50, host_bound_message};
/// What a gate, a claim and a seat's decision are made of, for consumers that build, decode or
/// read them.
pub use dregg_authmesh::{
    AmplifyRule, Amplification, AuthCtx, AuthFailure, AuthGrant, CallAuthenticator, CallAuthority,
    CallEvidence, ConsumedDischarges, DelegationLink, Digest50, DischargeToken, GrantScope, HostId,
    IdCommit, MLDSA44_AUTH_CONTEXT, Mldsa44Keyring, PolicyGate, PrincipalGenesis, PrincipalId,
    SignedDischarge, Target, ThirdPartyCaveat, discharge_message, link_message, rule_message,
};
pub use dreggference_wire::mldsa44::MLDSA44_PK_LEN;

/// What an `Authmesh` condition pins.
///
/// The root is pinned by the `50 B` commitment of its verifying key
/// ([`PrincipalGenesis::commit`]). Its principal index is the index of that commitment
/// ([`AuthmeshGate::policy`]), so a gate names one key, and a condition cannot name an index
/// and a key that disagree.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AuthmeshGate {
    /// The deployment the principals' tags are bound to ([`host_bound_message`]).
    pub host_id: HostId,
    /// The commitment of the root principal's verifying key.
    pub root_commit: IdCommit,
    /// The objects a claim may be on.
    pub scope: GrantScope,
    /// The operations the claimant must be acting for the root on.
    pub required_ops_mask: u64,
    /// The last era of a seat at which a claim is admitted.
    pub max_era: u64,
}

impl Hash for AuthmeshGate {
    fn hash<H: Hasher>(&self, state: &mut H) {
        state.write(&self.bytes());
    }
}

impl AuthmeshGate {
    /// The gate whose root is the principal of the verifying key `root_key`.
    pub fn of_root_key(
        host_id: HostId,
        root_key: &[u8],
        scope: GrantScope,
        required_ops_mask: u64,
        max_era: u64,
    ) -> Self {
        Self {
            host_id,
            root_commit: PrincipalGenesis::of_key(root_key).commit(),
            scope,
            required_ops_mask,
            max_era,
        }
    }

    /// The root principal: the index of its key commitment.
    pub fn root(&self) -> PrincipalId {
        compact_index(&self.root_commit)
    }

    /// The policy a claim must satisfy (`PanZk.Bushel.AuthmeshPolicyGate`).
    pub fn policy(&self) -> PolicyGate {
        PolicyGate {
            root: self.root(),
            scope: self.scope,
            required_ops_mask: self.required_ops_mask,
            max_era: self.max_era,
        }
    }

    /// The bytes a gate identity commits to: the deployment, the root's key commitment, and
    /// the policy's binding fields ([`PolicyGate::bytes`]).
    pub fn bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(32 + 50 + 41);
        out.extend_from_slice(&self.host_id);
        out.extend_from_slice(&self.root_commit);
        out.extend_from_slice(&self.policy().bytes());
        out
    }

    /// The bytes a claimant signs to make `claim` for `request` on the gate with identity
    /// `gate_id`: the claim's message under the gate's deployment.
    pub fn signing_message<P>(
        &self,
        gate_id: &[u8; 32],
        claim: &AuthmeshClaim<P>,
        request: ReleaseRequest<'_>,
    ) -> Digest50 {
        let action = claim_action(gate_id, request);
        host_bound_message(&self.host_id, &claim.presentation(self.root(), action).message())
    }

    /// Check `claim` for `action` at a seat whose era is `era`, whose authenticator is `auth`,
    /// and which has consumed the one-shot discharges `consumed`.
    ///
    /// The root principal of `auth` must be the key this gate pins. The claim is then verified
    /// by [`Verifier::authorize`] under the gate's deployment and decided by
    /// [`PolicyGate::admits`] on the object the claim names. Nothing is consumed:
    /// [`Admitted::consume`] does that when the seat releases.
    pub fn check<A: PinnedAuthenticator>(
        &self,
        auth: &A,
        claim: &AuthmeshClaim<A::Folded>,
        action: Digest50,
        era: u64,
        consumed: &ConsumedDischarges,
    ) -> Result<Admitted, AuthmeshRefusal> {
        let policy = self.policy();
        if auth.commit_of(policy.root) != Some(self.root_commit) {
            return Err(AuthmeshRefusal::RootKeyNotPinned);
        }
        let presentation = claim.presentation(policy.root, action);
        let ctx = Verifier { auth, host_id: &self.host_id }
            .authorize(consumed, &presentation, &presentation.message(), &claim.tag, era)
            .map_err(AuthmeshRefusal::Auth)?;
        if !policy.admits(&ctx, claim.target) {
            return Err(AuthmeshRefusal::PolicyNotSatisfied);
        }
        Ok(Admitted { policy, ctx })
    }
}

/// What a claim asks a seat for. The claimant's tag covers it, so a presentation made for one
/// request is not a presentation for another.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReleaseRequest<'a> {
    /// The condition key of the gate (`SecGatedRelease`). Once a quorum releases it, it opens
    /// every payload under the gate for everyone.
    ConditionKey,
    /// A share of one ciphertext, sealed to the one-time keys committed in `eph_root`
    /// (`DRGWIBE1`). `ciphertext` is the digest of the whole ciphertext
    /// (`WitnessKemCiphertext::wibe_memo_hash`).
    BlindedShare {
        eph_root: &'a [u8; 32],
        ciphertext: &'a [u8; 32],
    },
}

/// The action digest of a claim ([`Presentation::action`]): the gate and what is asked of it.
pub fn claim_action(gate_id: &[u8; 32], request: ReleaseRequest<'_>) -> Digest50 {
    match request {
        ReleaseRequest::ConditionKey => digest50(b"DRG/GATE/AUTHMESH-CLAIM/v1/key", &[gate_id]),
        ReleaseRequest::BlindedShare { eph_root, ciphertext } => {
            digest50(b"DRG/GATE/AUTHMESH-CLAIM/v1/share", &[gate_id, eph_root, ciphertext])
        }
    }
}

/// A claim on an Authmesh gate as a seat receives it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AuthmeshClaim<P> {
    /// The claimant: the holder of the presented grant.
    pub caller: PrincipalId,
    /// The object the claimant acts on. The gate's scope must cover it.
    pub target: Target,
    pub authority: CallAuthority<P>,
    pub evidence: CallEvidence,
    /// The claimant's tag over [`AuthmeshGate::signing_message`].
    pub tag: Vec<u8>,
}

impl<P> AuthmeshClaim<P> {
    fn presentation(&self, root: PrincipalId, action: Digest50) -> Presentation<'_, P> {
        Presentation {
            caller: self.caller,
            root,
            target: self.target,
            action,
            authority: &self.authority,
            evidence: &self.evidence,
        }
    }

    /// The bytes of the claim that its tag covers besides the request: who claims, on what,
    /// under which authority, with which evidence.
    pub(crate) fn nullifier_bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        for word in [self.caller, self.target.0, self.target.1] {
            out.extend_from_slice(&word.to_le_bytes());
        }
        for part in [self.authority.bytes(), self.evidence.bytes()] {
            out.extend_from_slice(&(part.len() as u64).to_le_bytes());
            out.extend_from_slice(&part);
        }
        out
    }
}

/// An authenticator that can say which key a principal index stands for.
///
/// A gate pins its root by key commitment, and a 64-bit principal index is too short to pin a
/// long-lived gate by. A seat's authenticator therefore answers for the commitment of the key
/// it holds at the root's index.
pub trait PinnedAuthenticator: CallAuthenticator {
    /// The commitment ([`PrincipalGenesis::commit`]) of the verifying key enrolled for
    /// `principal`, if there is one.
    fn commit_of(&self, principal: PrincipalId) -> Option<IdCommit>;
}

impl PinnedAuthenticator for Mldsa44Keyring {
    fn commit_of(&self, principal: PrincipalId) -> Option<IdCommit> {
        self.key(principal).map(|key| PrincipalGenesis::of_key(key).commit())
    }
}

/// The keyring of the verifying keys a claim shows, each enrolled as the principal its bytes
/// name. `None` if two different keys name one index.
pub fn keyring_of(keys: &[[u8; MLDSA44_PK_LEN]]) -> Option<Mldsa44Keyring> {
    let mut ring = Mldsa44Keyring::new();
    for key in keys {
        ring.enroll_key(*key)?;
    }
    Some(ring)
}

/// A claim a seat verified and its policy admits, with nothing consumed yet.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Admitted {
    policy: PolicyGate,
    ctx: AuthCtx,
}

impl Admitted {
    /// The verified context of the claim.
    pub fn ctx(&self) -> &AuthCtx {
        &self.ctx
    }

    /// Consume the one-shot discharges the claim used ([`ConsumedDischarges::admit`],
    /// `AuthmeshPolicyGate.stepTransition`). `false`, and nothing consumed, if one of them was
    /// consumed since the claim was checked.
    pub fn consume(&self, consumed: &mut ConsumedDischarges) -> bool {
        consumed.admit(&self.policy, &self.ctx, self.ctx.target())
    }
}

/// Why a seat did not admit a claim on an Authmesh gate.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AuthmeshRefusal {
    /// The seat has no era to check the claim at.
    NoEra,
    /// Two of the keys the claim shows name one principal index.
    KeyIndexShared,
    /// The claim shows no key for the gate's root, or a key other than the pinned one.
    RootKeyNotPinned,
    /// The presentation did not verify.
    Auth(AuthFailure),
    /// The presentation verified and the gate's policy does not admit it: the claimant does not
    /// act for the root on a required operation, the object is outside the gate's scope, the
    /// seat's era is past the gate's last era, or a discharge was presented that the claim does
    /// not use.
    PolicyNotSatisfied,
    /// A discharge the claim uses was consumed between the check and the release.
    DischargeConsumed,
    /// The seat has a predicate hook that this path cannot consult.
    HookNotConsulted,
}
