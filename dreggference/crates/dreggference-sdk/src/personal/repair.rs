//! Obtain a response for one checked pending latch, then use its original gate.
//!
//! This object holds no new grant and performs no funding. Its readers and
//! controller configuration must come from the receiver. The optional Lean
//! planner can select a next operation from these observations, but cannot
//! replace the checks in `finish`.
use super::{
    coverage::{Pending, PendingHeads},
    finish::{FinishGate, FinishRight},
};
use dreggference_wire::mldsa44::{mldsa44_verify, MLDSA44_SIG_LEN};
use panzk_zkvm::{
    bushel_host::{BushelHost, CallAuthenticator, Digest50, FloorChecker},
    captp_vat::WormholeSigner,
    lair::{continuation::Policy, Lair},
    spined::{Mldsa44Keyring, MLDSA44_AUTH_CONTEXT},
};
use std::path::Path;

type Id = [u8; 32];
type Signature = [u8; MLDSA44_SIG_LEN];

/// Bound to a receiver's policy, directory, executor and live grant reader.
/// Rebuild from independently retained heads after losing this object.
/// Repeating `finish` retains FinishGate's exact-retry semantics.
pub struct Prepared<'a> {
    pending: Pending,
    gate: FinishGate<'a>,
    right: FinishRight,
    mandate: Signature,
}

impl<'a> Prepared<'a> {
    #[allow(clippy::too_many_arguments)]
    pub fn new<A: CallAuthenticator, F: FloorChecker, G: FloorChecker>(
        pending: Pending,
        policy: &'a Policy,
        dir: &'a Path,
        executor: &'a dyn WormholeSigner,
        authority: &'a dyn Fn() -> Result<(u64, Digest50), String>,
        home: impl Fn() -> Lair<A, F>,
        grants: &BushelHost<Mldsa44Keyring, G>,
        right: &FinishRight,
        mandate: &Signature,
    ) -> Result<Self, String> {
        let heads = pending.heads();
        if heads.finish_grants != grants.caps().table_root() {
            return Err("repair grant table mismatch".into());
        }
        let (approved, draft) = policy
            .finish_binding(dir, heads.payment)
            .map_err(|e| e.to_string())?;
        if draft != heads.draft || FinishRight::approval_id(&approved) != pending.approval() {
            return Err("repair selected latch mismatch".into());
        }
        if policy
            .find(dir, home(), &approved)
            .map_err(|e| e.to_string())?
            != heads.payment
            || policy
                .opening(home(), &approved)
                .map_err(|e| e.to_string())?
                .0
                .intent_id()
                != pending.intent()
        {
            return Err("repair funding mismatch".into());
        }
        let challenge = right.challenge(
            grants,
            heads.grant_era,
            pending.approval(),
            heads.payment,
            heads.draft,
            &policy.owner,
            mandate,
        )?;
        if challenge != pending.challenge() {
            return Err("repair challenge mismatch".into());
        }
        Ok(Self {
            pending,
            gate: FinishGate::new(policy, dir, executor, authority),
            right: right.clone(),
            mandate: *mandate,
        })
    }

    pub fn challenge(&self) -> Id {
        self.pending.challenge()
    }
    pub fn premise_id(&self) -> Id {
        self.pending.premise_id()
    }
    pub fn heads(&self) -> PendingHeads {
        self.pending.heads()
    }
    pub fn intent(&self) -> Id {
        self.pending.intent()
    }

    /// Cryptographic possession for this exact request. This observation
    /// alone cannot establish that the live grant still permits finishing.
    pub fn reply_valid(&self, reply: &Signature) -> bool {
        mldsa44_verify(
            &self.right.holder_key,
            &self.challenge(),
            MLDSA44_AUTH_CONTEXT,
            reply,
        )
    }

    /// Check all captured premises immediately before requesting the original
    /// action. FinishGate then serializes its own grant/head/clock checks with
    /// publication and checks the original request and response again.
    ///
    /// The service-head read is not locked through payment publication. No
    /// service effects or claims are issued here. A caller requiring atomic
    /// multi-child execution must provide a stronger transaction boundary.
    pub fn finish<A: CallAuthenticator, F: FloorChecker, G: FloorChecker>(
        &self,
        mut current: impl FnMut() -> Result<PendingHeads, String>,
        home: impl Fn() -> Lair<A, F>,
        grants: &mut BushelHost<Mldsa44Keyring, G>,
        reply: &Signature,
    ) -> Result<Id, String> {
        self.pending.ensure_current(current()?)?;
        if !self.reply_valid(reply) {
            return Err("repair response mismatch".into());
        }
        self.gate.finish(
            home,
            grants,
            &self.right,
            self.heads().payment,
            &self.mandate,
            reply,
        )
    }
}
