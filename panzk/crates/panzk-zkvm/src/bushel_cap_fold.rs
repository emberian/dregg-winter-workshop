//! Folded capability presentations as the authority of [`BushelHost`](crate::bushel_host::BushelHost) calls.
//!
//! [`ZkCapFoldAuthenticator`] is a [`CallAuthenticator`] with post-quantum tags and
//! [`CapPresentation`]s ([`qsag_cred::cap_fold`]) as its folded proofs. A call under
//! [`CallAuthority::Folded`](crate::bushel_host::CallAuthority::Folded) shows the host no
//! delegation chain: the presentation proves in zero knowledge that the root's pinned capability
//! reaches, through at most `CAP_FOLD_DEPTH` registered, unrevoked, attenuating grants, a leaf
//! held by the caller, and the leaf holder signs the call message. The host learns the root, the
//! caller and the leaf's caveats; it does not learn the intermediate holders, their caveats, the
//! registry slots or the number of hops.
//!
//! **Principals.** Each principal is enrolled with an `ML-DSA-44` verifying key
//! ([`ZkCapFoldAuthenticator::enroll`]). A call tag is that key's signature over the call message
//! ([`ZkCapFoldAuthenticator::tag`]).
//!
//! **Roots.** A principal's root capability is pinned by its digest, together with the objects
//! its grants are about ([`ZkCapFoldAuthenticator::pin_root`]); its holder must be the
//! principal's key. A capability record names no object, so the scope of every grant folded from
//! a root is the scope the root was pinned with.
//!
//! **Registry.** The authenticator holds only the registry's 7-word root
//! ([`ZkCapFoldAuthenticator::set_registry_root`]); the embedder updates it when the registrar
//! admits or revokes a grant. A presentation proved against any other root is refused.
//!
//! **Caveats.** The leaf's operations mask, budget interval and expiry era become the call's
//! [`AuthGrant`]: a capability's budget is the sub-interval `[offset, offset + budget)` of its
//! parent's, which is the grant's slice. A folded grant has no third-party caveat.

use std::collections::BTreeMap;

use dsig_field::keccak::turboshake256;
use qsag_cred::cap_fold::{CapFoldCircuit, CapFoldError, CapPresentation, CapRecord, RegDigest};
use qsag_cred::tab::{PqSignature, PqVerifierKey, TabSigner};

use crate::bushel_host::{AuthGrant, CallAuthenticator, Digest50, GrantScope, PrincipalId};

const DOM_CALL_TAG: &[u8] = b"bushel.authmesh.pq-call/v1";

/// Why the authenticator refused to enroll, pin or tag.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ZkAuthError {
    Circuit(CapFoldError),
    /// Only `ML-DSA-44` principals: a call tag is one signature in the call's `tag` bytes.
    NotMlDsa44,
    UnknownPrincipal,
    /// The root capability is not held by the principal pinning it.
    RootHolderMismatch,
    SigningFailed,
}

fn party_words(id: &[u8; 32]) -> [u64; 4] {
    core::array::from_fn(|j| u64::from_le_bytes(id[8 * j..8 * j + 8].try_into().unwrap()))
}

fn call_digest(message: &[u8]) -> [u8; 32] {
    let mut out = [0u8; 32];
    turboshake256(message, 0x1F, &mut out);
    out
}

/// Post-quantum call tags and zero-knowledge folded capability presentations.
pub struct ZkCapFoldAuthenticator {
    circuit: CapFoldCircuit,
    principals: BTreeMap<PrincipalId, PqVerifierKey>,
    roots: BTreeMap<PrincipalId, ([u8; 50], GrantScope)>,
    registry_root: RegDigest,
}

impl ZkCapFoldAuthenticator {
    /// Load the pinned circuit; presentations are checked against `registry_root`.
    pub fn new(registry_root: RegDigest) -> Result<Self, ZkAuthError> {
        let circuit = CapFoldCircuit::load().map_err(ZkAuthError::Circuit)?;
        Ok(Self { circuit, principals: BTreeMap::new(), roots: BTreeMap::new(), registry_root })
    }

    pub fn enroll(&mut self, principal: PrincipalId, vk: PqVerifierKey) -> Result<(), ZkAuthError> {
        if !matches!(vk, PqVerifierKey::MlDsa44 { .. }) {
            return Err(ZkAuthError::NotMlDsa44);
        }
        self.principals.insert(principal, vk);
        Ok(())
    }

    /// Pin `root` as the capability `principal` grants from, about the objects of `scope`.
    pub fn pin_root(&mut self, principal: PrincipalId, root: &CapRecord, scope: GrantScope) -> Result<(), ZkAuthError> {
        let vk = self.principals.get(&principal).ok_or(ZkAuthError::UnknownPrincipal)?;
        if party_words(&vk.party_id()) != root.holder {
            return Err(ZkAuthError::RootHolderMismatch);
        }
        self.roots.insert(principal, (root.digest50(), scope));
        Ok(())
    }

    /// The registry root presentations must be proved against from now on.
    pub fn set_registry_root(&mut self, registry_root: RegDigest) {
        self.registry_root = registry_root;
    }

    /// The tag `signer` puts on a call message.
    pub fn tag(signer: &mut TabSigner, message: &Digest50) -> Result<Vec<u8>, ZkAuthError> {
        match signer.sign(DOM_CALL_TAG, &call_digest(message)) {
            Ok(PqSignature::MlDsa44(sig)) => Ok(sig),
            Ok(PqSignature::WotsFanout64(_)) => Err(ZkAuthError::NotMlDsa44),
            Err(_) => Err(ZkAuthError::SigningFailed),
        }
    }
}

impl CallAuthenticator for ZkCapFoldAuthenticator {
    type Folded = CapPresentation;

    fn verify(&self, principal: PrincipalId, message: &[u8], tag: &[u8]) -> bool {
        self.principals
            .get(&principal)
            .is_some_and(|vk| vk.verify(DOM_CALL_TAG, &call_digest(message), &PqSignature::MlDsa44(tag.to_vec())))
    }

    fn verify_folded(&self, root: PrincipalId, caller: PrincipalId, message: &Digest50, proof: &CapPresentation)
    -> Option<AuthGrant> {
        let (root_digest, scope) = self.roots.get(&root)?;
        let vk = self.principals.get(&caller)?;
        if proof.holder_vk != *vk {
            return None;
        }
        let (offset, cap, expiry_era, ops_mask) =
            self.circuit.verify(proof, root_digest, &self.registry_root, message).ok()?;
        Some(AuthGrant { root, holder: caller, scope: *scope, ops_mask, offset, cap, expiry_era, caveats: Vec::new() })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bushel_host::{
        AnchorView, AuthFailure, BushelHost, BushelId, CallAuthority, CallEvidence, FloorChecker, HostOp, InstanceId,
        META_BUSHEL_ID, MetaState, OrderingDomain, Refusal, SignedCall, TAB_SETTLE_BIT, TabOp, TabParams, TabRefusal,
        table_digest,
    };
    use qsag_cred::cap_fold::{CapChain, CapRegistry};

    struct AnyFloor;
    impl FloorChecker for AnyFloor {
        fn check(&self, _vk: &Digest50, floor: &Digest50, cert: &[u8]) -> bool {
            cert == floor
        }
    }

    const ADMIN: PrincipalId = 10;
    const PAYER: PrincipalId = 1;
    const MID: PrincipalId = 3;
    const PAYEE: PrincipalId = 2;
    const TAB_BUSHEL: BushelId = 7;
    const SETTLE: u64 = 1 << TAB_SETTLE_BIT;

    struct World {
        host: BushelHost<ZkCapFoldAuthenticator, AnyFloor>,
        signers: BTreeMap<PrincipalId, TabSigner>,
        registry: CapRegistry,
        root: CapRecord,
        /// Payer to an intermediate holder (budget 800), then to the payee (settle only, 500).
        chain: Vec<CapRecord>,
        circuit: CapFoldCircuit,
    }

    fn class() -> MetaState {
        MetaState {
            vk: table_digest(&[]),
            floor_spec: [3u8; 50],
            controller: ADMIN,
            anchor_domain: OrderingDomain::LocalPeer,
            method_table: Vec::new(),
            layout: [1u8; 50],
            layout_epoch: 0,
        }
    }

    fn own_call(w: &mut World, caller: PrincipalId, target: (BushelId, InstanceId), seq: u64, op: HostOp)
    -> SignedCall<CapPresentation> {
        let mut c = SignedCall {
            caller,
            root: caller,
            authority: CallAuthority::Chain(Vec::new()),
            evidence: CallEvidence::default(),
            bushel_id: target.0,
            instance_id: target.1,
            seq,
            op,
            tag: Vec::new(),
        };
        let message = w.host.signing_message(&c.message());
        c.tag = ZkCapFoldAuthenticator::tag(w.signers.get_mut(&caller).unwrap(), &message).unwrap();
        c
    }

    /// A folded call by the payee under the payer's root, presenting `hops` of the chain.
    fn folded_call(w: &mut World, hops: usize, seq: u64, tick: u64) -> SignedCall<CapPresentation> {
        let draft = SignedCall {
            caller: PAYEE,
            root: PAYER,
            authority: CallAuthority::<()>::Folded(()),
            evidence: CallEvidence::default(),
            bushel_id: TAB_BUSHEL,
            instance_id: 1,
            seq,
            op: HostOp::Tab(TabOp::Settle { tick }),
            tag: Vec::new(),
        };
        let message = w.host.signing_message(&draft.message());
        let chain = CapChain { root: w.root, hops: w.chain[..hops].to_vec() };
        let holder = w.signers.get_mut(&PAYEE).unwrap();
        let p = w.circuit.present(&chain, &w.registry, holder, &message, [seq as u8; 32]).unwrap();
        let mut c = draft.with_authority(CallAuthority::Folded(p));
        c.tag = ZkCapFoldAuthenticator::tag(w.signers.get_mut(&PAYEE).unwrap(), &message).unwrap();
        c
    }

    fn world() -> World {
        let mut signers: BTreeMap<PrincipalId, TabSigner> =
            [ADMIN, PAYER, MID, PAYEE].into_iter().map(|p| (p, TabSigner::mldsa44([p as u8; 32]))).collect();
        let root = CapRecord::root(&signers[&PAYER].party_id(), 0, 1_000, 1_000, u64::MAX, [1, 2]);
        let mut registry = CapRegistry::new();
        registry.add_root(root);
        let mid = CapRecord::child_of(&root, &signers[&MID].party_id(), 0, 800, 900, SETTLE | 0b110, [3, 4]);
        let leaf = CapRecord::child_of(&mid, &signers[&PAYEE].party_id(), 0, 500, 900, SETTLE, [5, 6]);
        for (grantor, parent, child) in [(PAYER, root, mid), (MID, mid, leaf)] {
            let s = signers.get_mut(&grantor).unwrap();
            let sig = CapRegistry::sign_grant(s, &child).unwrap();
            registry.admit(&parent, &child, &s.verifier_key(), &sig).unwrap();
        }
        let mut auth = ZkCapFoldAuthenticator::new(registry.root()).unwrap();
        for (p, s) in &signers {
            auth.enroll(*p, s.verifier_key()).unwrap();
        }
        auth.pin_root(PAYER, &root, GrantScope::Object(TAB_BUSHEL, 1)).unwrap();
        let host = BushelHost::new(auth, AnyFloor, class(), AnchorView { root_era: 0, now_era: 0 });
        let mut w = World { host, signers, registry, root, chain: vec![mid, leaf], circuit: CapFoldCircuit::load().unwrap() };
        let reg = own_call(&mut w, ADMIN, (META_BUSHEL_ID, TAB_BUSHEL), 0, HostOp::Register { genesis: class(), cert: vec![3u8; 50] });
        assert!(w.host.register_bushel(&reg).unwrap().accepted().is_some());
        let params = TabParams { asset: TAB_BUSHEL, budget: 1000, grace: 10, expiry: 100, payer: PAYER, payee: PAYEE };
        let open = own_call(&mut w, PAYER, (TAB_BUSHEL, 1), 0, HostOp::OpenTab(params));
        assert!(w.host.submit(&open).unwrap().accepted().is_some());
        w
    }

    #[test]
    fn a_folded_presentation_authorizes_the_payee_within_its_leaf_caveats() {
        let mut w = world();
        let c = folded_call(&mut w, 2, 1, 300);
        assert!(w.host.submit(&c).unwrap().accepted().is_some());
        assert_eq!(w.host.tab(TAB_BUSHEL, 1).unwrap().settled, 300);
        // The leaf's budget is 500: the host applies it without having seen the chain.
        let c = folded_call(&mut w, 2, 2, 501);
        assert_eq!(w.host.submit(&c).unwrap().refusal(), Some(Refusal::Tab(TabRefusal::BudgetExceeded)));
        assert!(w.host.verify_log());
    }

    #[test]
    fn a_presentation_is_bound_to_its_call_its_caller_and_the_registry_root() {
        let mut w = world();
        // Proved for sequence number 1, replayed at 2 with a fresh caller tag.
        let c1 = folded_call(&mut w, 2, 1, 300);
        assert!(w.host.submit(&c1).unwrap().accepted().is_some());
        let mut replay = c1.clone();
        replay.seq = 2;
        let replay_message = w.host.signing_message(&replay.message());
        replay.tag = ZkCapFoldAuthenticator::tag(w.signers.get_mut(&PAYEE).unwrap(), &replay_message).unwrap();
        assert_eq!(w.host.submit(&replay).unwrap().refusal(), Some(Refusal::Auth(AuthFailure::BadAuthorityProof)));
        // The intermediate holder's leaf is not the caller's.
        let mut not_leaf = folded_call(&mut w, 2, 2, 350);
        not_leaf.caller = MID;
        let not_leaf_message = w.host.signing_message(&not_leaf.message());
        not_leaf.tag = ZkCapFoldAuthenticator::tag(w.signers.get_mut(&MID).unwrap(), &not_leaf_message).unwrap();
        assert_eq!(w.host.submit(&not_leaf).unwrap().refusal(), Some(Refusal::Auth(AuthFailure::BadAuthorityProof)));
        // Revoking the payee's grant moves the registry root; a presentation against the old
        // root is refused, and no new one can be made.
        let stale = folded_call(&mut w, 2, 2, 350);
        let slot = w.registry.slot_of(&w.chain[1]).unwrap();
        let mid = w.signers.get_mut(&MID).unwrap();
        let sig = w.registry.sign_revoke(mid, slot).unwrap();
        w.registry.revoke(slot, &mid.verifier_key(), &sig).unwrap();
        let root = w.registry.root();
        w.host.authenticator_mut().set_registry_root(root);
        assert_eq!(w.host.submit(&stale).unwrap().refusal(), Some(Refusal::Auth(AuthFailure::BadAuthorityProof)));
        let chain = CapChain { root: w.root, hops: w.chain.clone() };
        assert!(w.circuit.witness(&chain, &w.registry).is_err());
        assert_eq!(w.host.tab(TAB_BUSHEL, 1).unwrap().settled, 300);
    }

    #[test]
    fn enrollment_and_root_pinning_refuse_wrong_keys() {
        let w = world();
        let mut auth = ZkCapFoldAuthenticator::new(w.registry.root()).unwrap();
        assert_eq!(auth.pin_root(PAYER, &w.root, GrantScope::Any), Err(ZkAuthError::UnknownPrincipal));
        auth.enroll(PAYEE, w.signers[&PAYEE].verifier_key()).unwrap();
        assert_eq!(auth.pin_root(PAYEE, &w.root, GrantScope::Any), Err(ZkAuthError::RootHolderMismatch));
    }
}
