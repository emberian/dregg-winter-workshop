//! Finish exactly the selected outbound latch for an approved order.
//!
//! The controller owns the policy, directory, executor, live grant table and
//! clock. A remote holder receives a challenge and returns a signature only.
//! No recipient, replacement evidence or new order is accepted at this gate.
//! Reading a local archive is a separate permission.
use dreggference_wire::{
    mldsa44::{mldsa44_verify, MLDSA44_PK_LEN, MLDSA44_SIG_LEN},
    receipt::sha256,
};
use panzk_zkvm::{
    bushel_host::{
        cap_digest, AuthCtx, BushelHost, CallAuthenticator, Digest50, FloorChecker, HostId,
        PrincipalId, Target,
    },
    captp_vat::WormholeSigner,
    lair::{
        continuation::{Pin, Policy},
        Lair,
    },
    spined::{Mldsa44Keyring, MLDSA44_AUTH_CONTEXT},
};
use dregg_authmesh::PrincipalGenesis;
use std::{fs::File, path::Path};

type Id = [u8; 32];
type PublicKey = [u8; MLDSA44_PK_LEN];
type Signature = [u8; MLDSA44_SIG_LEN];

/// Use a dedicated nonfinancial object for each admission.
pub const FINISH: u32 = 63;
const OWNER_DOMAIN: &[u8] = b"personal/finish-mandate/v2";

/// The holder key must be authenticated before the owner signs. Slot
/// identity, including all ancestors, is captured by the owner signature.
/// The holder is the Authmesh principal of `holder_key`
/// ([`PrincipalGenesis::of_key`]), so the right names no index of its own.
#[derive(Clone)]
pub struct FinishRight {
    pub host_id: HostId,
    pub owner: PrincipalId,
    pub holder_key: PublicKey,
    pub slot: u32,
    pub target: Target,
}

impl FinishRight {
    /// The principal that holds this right: the one `holder_key` names.
    pub fn holder(&self) -> PrincipalId {
        PrincipalGenesis::of_key(&self.holder_key).id()
    }

    fn mandate<F: FloorChecker>(
        &self,
        grants: &BushelHost<Mldsa44Keyring, F>,
        now: u64,
        approval: Id,
    ) -> Result<Id, String> {
        let holder = self.holder();
        if grants.host_id() != &self.host_id || self.owner == holder {
            return Err("wrong finish host or principal".into());
        }
        let caps = grants.caps();
        let slot = caps.slot(holder, self.slot).ok_or("finish right missing")?;
        // A nonfinancial right: no budget slice. Whether it lets the holder
        // finish on the target for the owner now is Authmesh's decision.
        if slot.grant.holder != holder || slot.grant.offset != 0 || slot.grant.cap != 0 {
            return Err("invalid finish right".into());
        }
        let acts_for = AuthCtx::of_grant(slot.grant.clone(), self.target, now)
            .map(|ctx| ctx.acts_for(FINISH));
        if acts_for != Some(self.owner) {
            return Err("invalid or expired finish right".into());
        }
        Ok(sha256(&[
            OWNER_DOMAIN,
            &self.host_id,
            &self.owner.to_le_bytes(),
            &sha256(&[&self.holder_key]),
            &self.slot.to_le_bytes(),
            &self.target.0.to_le_bytes(),
            &self.target.1.to_le_bytes(),
            &cap_digest(slot),
            &approval,
        ]))
    }

    pub fn approval_id(approved: &[u8]) -> Id {
        sha256(&[approved])
    }

    /// The funding reply and the terminal draft need not exist yet.
    pub fn authorize<F: FloorChecker>(
        &self,
        grants: &BushelHost<Mldsa44Keyring, F>,
        now: u64,
        approval: Id,
        owner: &dyn WormholeSigner,
    ) -> Result<Signature, String> {
        owner
            .sign(&self.mandate(grants, now, approval)?, OWNER_DOMAIN)
            .map_err(|_| "mandate signature failed".into())
    }

    /// The holder can check the owner signature using only the saved
    /// approval ID and public authority metadata, without seeing the order.
    /// Sign this digest in the spined host context. The live grant is
    /// checked again when the signature arrives, even after restart.
    #[allow(clippy::too_many_arguments)]
    pub fn challenge<F: FloorChecker>(
        &self,
        grants: &BushelHost<Mldsa44Keyring, F>,
        now: u64,
        approval: Id,
        pin: Pin,
        draft: Id,
        owner_key: &PublicKey,
        owner_signature: &Signature,
    ) -> Result<Id, String> {
        let mandate = self.mandate(grants, now, approval)?;
        if !mldsa44_verify(owner_key, &mandate, OWNER_DOMAIN, owner_signature) {
            return Err("owner did not authorize this grant and order".into());
        }
        Ok(sha256(&[
            b"personal/finish-selected/v1",
            &mandate,
            &pin.funding,
            &pin.admission,
            &draft,
        ]))
    }
}

/// Keep this value inside the trusted controller. The caller cannot choose
/// which live host, deployment, approval or executor checks its request.
pub struct FinishGate<'a> {
    policy: &'a Policy,
    dir: &'a Path,
    executor: &'a dyn WormholeSigner,
    authority: &'a dyn Fn() -> Result<(u64, Digest50), String>,
}

impl<'a> FinishGate<'a> {
    pub fn new(
        policy: &'a Policy,
        dir: &'a Path,
        executor: &'a dyn WormholeSigner,
        authority: &'a dyn Fn() -> Result<(u64, Digest50), String>,
    ) -> Self {
        Self {
            policy,
            dir,
            executor,
            authority,
        }
    }

    /// Local grant writers and finishers must share the trusted directory.
    /// Read, validate and publish the new protected root inside this closure.
    /// A remote store must supply equivalent serialization at its boundary.
    pub fn update_authority<T>(
        &self,
        publish: impl FnOnce() -> Result<T, String>,
    ) -> Result<T, String> {
        let lock = File::open(self.dir).map_err(|e| e.to_string())?;
        lock.try_lock()
            .map_err(|e| format!("authority update not committed: {e}"))?;
        publish()
    }

    /// Hold the current grants exclusively through the decision. A stale
    /// grant backup cannot be used as an authoritative revocation source.
    #[allow(clippy::too_many_arguments)]
    pub fn finish<A: CallAuthenticator, F: FloorChecker, G: FloorChecker>(
        &self,
        home: impl Fn() -> Lair<A, F>,
        grants: &mut BushelHost<Mldsa44Keyring, G>,
        right: &FinishRight,
        pin: Pin,
        mandate: &Signature,
        reply: &Signature,
    ) -> Result<Id, String> {
        let lease = File::open(self.dir).map_err(|e| e.to_string())?;
        lease
            .try_lock_shared()
            .map_err(|e| format!("grant authority unavailable: {e}"))?;
        let (approved, draft) = self
            .policy
            .finish_binding(self.dir, pin)
            .map_err(|e| e.to_string())?;
        // The holder neither supplies the clock nor chooses the table
        // revision. Keep a shared lease until immutable publication.

        let (now, head) = (self.authority)()?;
        if head != grants.caps().table_root() {
            return Err("stale grant table".into());
        }
        let message = right.challenge(
            grants,
            now,
            FinishRight::approval_id(&approved),
            pin,
            draft,
            &self.policy.owner,
            mandate,
        )?;
        if !mldsa44_verify(&right.holder_key, &message, MLDSA44_AUTH_CONTEXT, reply) {
            return Err("unauthorized finish request".into());
        }
        if self
            .policy
            .find(self.dir, home(), &approved)
            .map_err(|e| e.to_string())?
            != pin
        {
            return Err("wrong funding decision".into());
        }
        self.policy
            .resume(self.dir, pin, home(), self.executor)
            .map_err(|e| e.to_string())
    }
}
