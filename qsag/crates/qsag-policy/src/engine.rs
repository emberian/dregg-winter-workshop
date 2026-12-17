use super::*;

use dregg_authmesh::{
    digest50, AuthGrant, Digest50, GrantRecord, HostId, Meter, ObjectName, PrincipalPin, Target,
};
use dregg_mldsa44::MLDSA44_PK_LEN;

impl core::fmt::Display for PolicyViolation {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "{self:?}")
    }
}
impl core::error::Error for PolicyViolation {}

/// What a signing request binds an intent to: the key, the payload and context, the session,
/// the policy revision, the approving quorum, and the enrolled guard authority.
#[derive(Clone, Copy, Debug)]
pub struct SigningPayloadBinding<'b> {
    pub key_id: [u8; 32],
    pub payload: &'b [u8],
    pub ctx: &'b [u8],
    pub session_id: [u8; 32],
    pub policy_revision: u64,
    pub quorum: &'b [u16],
    pub authority_pk: [u8; 32],
}

/// Builds a canonical signed intent and returns the exact bytes to sign.
pub struct TransactionIntentBuilder(pub(crate) TransactionIntent);
impl TransactionIntentBuilder {
    pub fn rolling_window(mut self, spent: u128, accumulator: [u8; 32]) -> Self {
        self.0.rolling_window_spent = spent;
        self.0.rolling_window_accumulator = accumulator;
        self
    }
    pub fn window_id(mut self, window_id: u64) -> Self {
        self.0.window_id = window_id;
        self
    }
    pub fn nonce(mut self, nonce: [u8; 32]) -> Self {
        self.0.nonce = nonce;
        self
    }
    pub fn initiator_macs(mut self, macs: Vec<InitiatorPeerMac>) -> Self {
        self.0.initiator_macs = macs;
        self
    }
    pub fn timestamp_secs(mut self, timestamp: u64) -> Self {
        self.0.timestamp_secs = timestamp;
        self
    }
    pub fn initiator_and_approvers(mut self, initiator: u16, approvers: &[u16]) -> Self {
        self.0.initiator_party = initiator;
        self.0.approver_parties = approvers.to_vec();
        self
    }
    /// Bind the signing request, evaluate `policy` on the completed intent, and return the
    /// intent together with the exact bytes its approvers authorize for signing.
    pub fn bind_signing_payload(
        mut self,
        binding: &SigningPayloadBinding<'_>,
        policy: &TransactionPolicy,
    ) -> Result<(TransactionIntent, Vec<u8>), PolicyViolation> {
        let SigningPayloadBinding {
            key_id,
            payload,
            ctx,
            session_id,
            policy_revision,
            quorum,
            authority_pk,
        } = *binding;
        self.0.signing_key_id = key_id;
        self.0.payload_digest = cshake256_framed_32(b"QSAG.POLICY.PAYLOAD.V2", &[payload]);
        self.0.signing_context_digest = cshake256_framed_32(b"QSAG.POLICY.CTX.V1", &[ctx]);
        self.0.session_id = session_id;
        self.0.policy_revision = policy_revision;
        self.0.guard_authority_pk = authority_pk;
        self.0.quorum_ids = quorum.to_vec();
        self.0.quorum_ids.sort_unstable();
        self.0.quorum_ids.dedup();
        self.0.approver_parties.sort_unstable();
        self.0.approver_parties.dedup();
        if self.0.nonce == [0; 32] {
            self.0.nonce = cshake256_framed_32(
                b"QSAG.POLICY.AUTO_NONCE.V1",
                &[
                    &session_id,
                    &self.0.payload_digest,
                    &key_id,
                    &self.0.window_id.to_be_bytes(),
                ],
            );
        }
        policy.evaluate(&self.0)?;
        let bytes = self
            .0
            .to_canonical_signing_bytes(&policy.canonical_digest());
        self.0.message_digest = cshake256_framed_32(b"QSAG.POLICY.MSG.V1", &[&bytes]);
        Ok((self.0, bytes))
    }
}
impl AuthorizedSignReleaseToken {
    pub fn matches_signing_for_policy(
        &self,
        key_id: &[u8; 32],
        msg: &[u8],
        ctx: &[u8],
        quorum: &[u16],
        expected_policy: &[u8; 32],
        expected_authority: &[u8; 32],
    ) -> bool {
        ct_eq_bytes(expected_policy, &self.policy_digest)
            && ct_eq_bytes(expected_authority, &self.intent.guard_authority_pk)
            && self.matches_signing(key_id, msg, ctx, quorum)
    }
}

/// An Authmesh capability presented to the threshold signer: a delegation chain from the
/// custody root the signer pins to the requester, and the requester's ML-DSA-44 signature on
/// its presentation for one intent. It is decided by `dregg_authmesh`
/// ([`GrantRecord::authorize_ops`]), whose rules are compiled from `PanZk.Bushel.Authmesh`;
/// this crate holds none of them.
///
/// The presentation names the object [`capability_target`] and the action
/// [`capability_action`], so a signature for one intent authorizes no other. The release
/// spends the intent's amount from the grant's slice through [`Meter`]: the embedder keeps
/// one meter per grant across releases, so the grant's budget bounds the sum of what it
/// releases. A refusal comes strictly before any BDOZ preprocessing slot is latched.
pub struct AuthmeshCapability<'a> {
    /// The deployment the presentation is bound to.
    pub host_id: &'a HostId,
    /// The custody root the signer pins: the pin of its ML-DSA-44 verifying key.
    pub root: &'a PrincipalPin,
    /// The delegation chain from the root, each link with the key that signed it.
    pub record: &'a GrantRecord,
    /// The requester's verifying key; the chain must end in its principal.
    pub holder_key: &'a [u8; MLDSA44_PK_LEN],
    /// The requester's signature on [`GrantRecord::presentation_message`] for
    /// [`capability_target`] and [`capability_action`] of this intent.
    pub tag: &'a [u8],
    /// The units of the grant's slice already spent by earlier releases.
    pub meter: &'a mut Meter,
}

/// The Authmesh object an intent acts on: the recipient, named by its whole 32-byte commitment,
/// among the recipients of the policy, whose bushel word is the first eight bytes of the
/// policy's canonical digest (little-endian). A grant scoped to `Object(policy, recipient)`
/// names one recipient under one policy; `Bushel(policy)` names every recipient the policy
/// allows. Two recipients share an object only when their commitments are equal; the policy
/// word is chosen by the custody root that pins the policy.
pub fn capability_target(policy: &TransactionPolicy, intent: &TransactionIntent) -> Target {
    let digest = policy.canonical_digest();
    let bushel = u64::from_le_bytes(digest[..8].try_into().expect("eight bytes"));
    Target::new(bushel, ObjectName::from_bytes(&intent.recipient.commitment_256).expect("32 of 50 bytes"))
}

/// The action an intent's presentation names: its whole canonical digest.
pub fn capability_action(intent: &TransactionIntent) -> Digest50 {
    digest50(b"QSAG.POLICY.CAPABILITY.INTENT.V1", &[&intent.canonical_digest()])
}

/// Unified custody policy engine combining [`TransactionPolicy`], an optional Authmesh
/// capability ([`AuthmeshCapability`]), and the 4-round Eurocrypt-2011 BDOZ barrier.
pub struct PolicyEngine<'a> {
    pub policy: &'a TransactionPolicy,
    /// The operation bits a capability must confer on the intent's target.
    pub required_actions: u64,
}

impl<'a> PolicyEngine<'a> {
    pub const fn new(policy: &'a TransactionPolicy, required_actions: u64) -> Self {
        Self {
            policy,
            required_actions,
        }
    }

    /// Verify `capability` for `intent` at `current_timestamp` (the Authmesh era) and return
    /// the grant it presents and the amount the release would spend from its slice; nothing
    /// is spent.
    pub fn verify_capability(
        &self,
        intent: &TransactionIntent,
        current_timestamp: u64,
        capability: &AuthmeshCapability<'_>,
    ) -> Result<(AuthGrant, u64), PolicyViolation> {
        let ctx = capability
            .record
            .authorize_ops(
                capability.host_id,
                capability.root,
                capability.holder_key,
                capability_target(self.policy, intent),
                self.required_actions,
                capability_action(intent),
                capability.tag,
                current_timestamp,
            )
            .map_err(PolicyViolation::CapabilityDenied)?;
        let amount = u64::try_from(intent.amount_units)
            .map_err(|_| PolicyViolation::CapabilityBudgetExceeded)?;
        if !capability.meter.clone().charge(ctx.grant(), amount) {
            return Err(PolicyViolation::CapabilityBudgetExceeded);
        }
        Ok((ctx.grant().clone(), amount))
    }

    /// Verify `capability` (if required/present) and then evaluate `policy` across `quorum_guards`
    /// inside the committed 2-lane BDOZ GF($2^{128}$) MAC barrier. Capability refusals occur
    /// strictly *before* latching any BDOZ preprocessing slot.
    pub fn authorize_committed_barrier<B: AcceleratorBackend>(
        &self,
        intent: &TransactionIntent,
        session_id: [u8; 32],
        current_timestamp: u64,
        capability: Option<&mut AuthmeshCapability<'_>>,
        quorum_guards: &mut [PolicySignerGuardShare],
        accel: &B,
    ) -> Result<AuthorizedSignReleaseToken, PolicyViolation> {
        let spend = match &capability {
            Some(c) => Some(self.verify_capability(intent, current_timestamp, c)?),
            None => None,
        };
        let token = evaluate_policy_committed_barrier(
            self.policy,
            intent,
            session_id,
            current_timestamp,
            quorum_guards,
            accel,
        )?;
        if let (Some(c), Some((grant, amount))) = (capability, spend) {
            // `verify_capability` found this charge admitted by an unchanged meter.
            if !c.meter.charge(&grant, amount) {
                return Err(PolicyViolation::CapabilityBudgetExceeded);
            }
        }
        Ok(token)
    }
}
