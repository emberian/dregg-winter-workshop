//! Folded capability presentations as the authority of [`BushelHost`](crate::bushel_host::BushelHost) calls.
//!
//! [`ZkCapFoldAuthenticator`] is a [`CallAuthenticator`] with post-quantum tags and
//! [`CapPresentation`]s ([`crate::cap_fold`]) as its folded proofs. A call under
//! [`CallAuthority::Folded`](crate::bushel_host::CallAuthority::Folded) shows the host no
//! delegation chain: the presentation proves in zero knowledge that the root's pinned capability
//! reaches, through at most `CAP_FOLD_DEPTH` registered, unrevoked, attenuating grants, a leaf
//! held by the caller, and the leaf holder signs the call message. The host learns the root, the
//! caller and the leaf's caveats; it does not learn the intermediate holders, their caveats, the
//! registry slots or the number of hops.
//!
//! **Principals.** Each principal is an `ML-DSA-44` verifying key, enrolled as the index its
//! bytes name ([`ZkCapFoldAuthenticator::enroll`], [`dregg_authmesh::PrincipalGenesis::of_key`]); the
//! authenticator answers for the key's commitment at that index
//! ([`CallAuthenticator::key_commit`]), so a consumer can pin a principal by its key. The keys
//! and their tags are an [`Mldsa44Keyring`]'s: a call tag is the key's `ML-DSA-44` signature,
//! under [`MLDSA44_AUTH_CONTEXT`], over the host-bound call message
//! ([`ZkCapFoldAuthenticator::tag`]), the tag every Authmesh verifier checks.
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
//! parent's, which is the grant's slice. The hidden hops encode no third-party caveats.
//! The host can independently require oracle evidence for a delegated action with
//! [`BushelHost::require_delegated_oracle`](crate::bushel_host::BushelHost::require_delegated_oracle).

use std::collections::BTreeMap;

use dreggference_wire::mldsa44::MLDSA44_PK_LEN;
use crate::cap_fold::{CapFoldCircuit, CapFoldError, CapPresentation, CapRecord, RegDigest};
use crate::tab::{PqVerifierKey, TabSigner};

use dregg_authmesh::{IdCommit, MLDSA44_AUTH_CONTEXT, Mldsa44Keyring};

use crate::bushel_host::{AuthGrant, CallAuthenticator, Digest50, GrantScope, PrincipalId};

/// Why the authenticator refused to enroll, pin or tag.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ZkAuthError {
    Circuit(CapFoldError),
    /// Only `ML-DSA-44` principals: a call tag is one signature in the call's `tag` bytes.
    NotMlDsa44,
    UnknownPrincipal,
    /// Another key is enrolled at the index this key's bytes name.
    IndexHeld,
    /// The root capability is not held by the principal pinning it.
    RootHolderMismatch,
    SigningFailed,
}

fn party_words(id: &[u8; 32]) -> [u64; 4] {
    core::array::from_fn(|j| u64::from_le_bytes(id[8 * j..8 * j + 8].try_into().unwrap()))
}

/// Enroll the `ML-DSA-44` key of `vk` in `keys` as the principal its bytes name
/// ([`Mldsa44Keyring::enroll_key`]), and say which that is.
fn enroll_vk(keys: &mut Mldsa44Keyring, vk: &PqVerifierKey) -> Result<PrincipalId, ZkAuthError> {
    let PqVerifierKey::MlDsa44 { public_key } = vk else {
        return Err(ZkAuthError::NotMlDsa44);
    };
    let key = <[u8; MLDSA44_PK_LEN]>::try_from(public_key.as_slice()).map_err(|_| ZkAuthError::NotMlDsa44)?;
    keys.enroll_key(key).ok_or(ZkAuthError::IndexHeld)
}

/// The verifying key enrolled as `principal`, in the form a presentation names its holder by.
fn enrolled_vk(keys: &Mldsa44Keyring, principal: PrincipalId) -> Option<PqVerifierKey> {
    keys.key(principal).map(|key| PqVerifierKey::MlDsa44 { public_key: key.to_vec() })
}

/// Post-quantum call tags and zero-knowledge folded capability presentations.
pub struct ZkCapFoldAuthenticator {
    circuit: CapFoldCircuit,
    keys: Mldsa44Keyring,
    roots: BTreeMap<PrincipalId, ([u8; 50], GrantScope)>,
    registry_root: RegDigest,
}

impl ZkCapFoldAuthenticator {
    /// Load the pinned circuit; presentations are checked against `registry_root`.
    pub fn new(registry_root: RegDigest) -> Result<Self, ZkAuthError> {
        let circuit = CapFoldCircuit::load().map_err(ZkAuthError::Circuit)?;
        Ok(Self { circuit, keys: Mldsa44Keyring::new(), roots: BTreeMap::new(), registry_root })
    }

    /// Enroll `vk` as the principal its bytes name ([`Mldsa44Keyring::enroll_key`]), and say
    /// which that is. Enrolling a key again is a no-op; a key whose index another key holds is
    /// refused.
    pub fn enroll(&mut self, vk: PqVerifierKey) -> Result<PrincipalId, ZkAuthError> {
        enroll_vk(&mut self.keys, &vk)
    }

    /// Pin `root` as the capability `principal` grants from, about the objects of `scope`.
    pub fn pin_root(&mut self, principal: PrincipalId, root: &CapRecord, scope: GrantScope) -> Result<(), ZkAuthError> {
        let vk = enrolled_vk(&self.keys, principal).ok_or(ZkAuthError::UnknownPrincipal)?;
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

    /// The tag `signer` puts on `message`, a host-bound message
    /// ([`host_bound_message`](crate::bushel_host::host_bound_message)): its `ML-DSA-44`
    /// signature under [`MLDSA44_AUTH_CONTEXT`], which [`Mldsa44Keyring`] checks.
    pub fn tag(signer: &TabSigner, message: &Digest50) -> Result<Vec<u8>, ZkAuthError> {
        match signer {
            TabSigner::MlDsa44(key) => key.sign_message(MLDSA44_AUTH_CONTEXT, message).map_err(|_| ZkAuthError::SigningFailed),
            TabSigner::WotsFanout64(_) => Err(ZkAuthError::NotMlDsa44),
        }
    }
}

impl CallAuthenticator for ZkCapFoldAuthenticator {
    type Folded = CapPresentation;

    fn verify(&self, principal: PrincipalId, message: &[u8], tag: &[u8]) -> bool {
        self.keys.verify(principal, message, tag)
    }

    fn verify_folded(&self, root: PrincipalId, caller: PrincipalId, message: &Digest50, proof: &CapPresentation)
    -> Option<AuthGrant> {
        let (root_digest, scope) = self.roots.get(&root)?;
        if Some(&proof.holder_vk) != enrolled_vk(&self.keys, caller).as_ref() {
            return None;
        }
        let (offset, cap, expiry_era, ops_mask) =
            self.circuit.verify(proof, root_digest, &self.registry_root, message).ok()?;
        Some(AuthGrant { root, holder: caller, scope: *scope, ops_mask, offset, cap, expiry_era, caveats: Vec::new() })
    }

    fn key_commit(&self, principal: PrincipalId) -> Option<IdCommit> {
        self.keys.key_commit(principal)
    }
}

/// Zero-knowledge `UniformPlan` pure-Keccak `BlindVC` + zero-hop-leak `CapFold` authenticator for
/// [`BushelHost`](crate::bushel_host::BushelHost) calls (`< 280 KB`, `< 10 ms` verify, direct
/// `DRGLINK/BUS/v1` multi-ZKP bus port composability).
#[derive(Clone)]
pub struct ZkUniformBlindVcAuthenticator {
    circuit: crate::uniform_blind_vc::UniformBlindVcCircuit,
    issuer_vk: PqVerifierKey,
    issuer_freshness: Option<crate::uniform_blind_vc::IssuerFreshnessPolicy>,
    current_slot: u64,
    profile: dsig_binfield::BinZkProfile,
    keys: Mldsa44Keyring,
    roots: BTreeMap<PrincipalId, ([u8; 32], GrantScope)>,
    registry_root: [u8; 32],
}

impl ZkUniformBlindVcAuthenticator {
    pub fn new(
        issuer_vk: PqVerifierKey,
        registry_root: [u8; 32],
        profile: dsig_binfield::BinZkProfile,
    ) -> Result<Self, crate::uniform_blind_vc::UniformBlindVcError> {
        let circuit = crate::uniform_blind_vc::UniformBlindVcCircuit::load()?;
        Ok(Self {
            circuit,
            issuer_vk,
            issuer_freshness: None,
            current_slot: 0,
            profile,
            keys: Mldsa44Keyring::new(),
            roots: BTreeMap::new(),
            registry_root,
        })
    }

    /// Pin the verifier's expected issuer credential accumulator root and minimum accepted epoch (`H1`).
    pub fn pin_issuer_snapshot(&mut self, expected_cred_root: [u8; 32], min_issuer_epoch: u64) {
        self.issuer_freshness = Some(crate::uniform_blind_vc::IssuerFreshnessPolicy::ExactCredRoot {
            expected_cred_root,
            min_issuer_epoch,
        });
    }

    /// Advance the verifier's current slot/era clock enforced against `eff_expiry` (`H2`).
    pub fn set_current_slot(&mut self, current_slot: u64) {
        self.current_slot = current_slot;
    }

    /// Enroll `vk` as the principal its bytes name ([`Mldsa44Keyring::enroll_key`]), and say
    /// which that is. Enrolling a key again is a no-op; a key whose index another key holds is
    /// refused.
    pub fn enroll(&mut self, vk: PqVerifierKey) -> Result<PrincipalId, ZkAuthError> {
        enroll_vk(&mut self.keys, &vk)
    }

    pub fn pin_root(
        &mut self,
        principal: PrincipalId,
        root: &crate::uniform_blind_vc::UniformCapRecord,
        scope: GrantScope,
    ) -> Result<(), ZkAuthError> {
        let vk = enrolled_vk(&self.keys, principal).ok_or(ZkAuthError::UnknownPrincipal)?;
        if vk.party_id() != root.holder {
            return Err(ZkAuthError::RootHolderMismatch);
        }
        self.roots.insert(principal, (root.cap_id(), scope));
        Ok(())
    }

    pub fn set_registry_root(&mut self, registry_root: [u8; 32]) {
        self.registry_root = registry_root;
    }
}

impl CallAuthenticator for ZkUniformBlindVcAuthenticator {
    type Folded = crate::uniform_blind_vc::UniformBlindVcPresentation;

    fn verify(&self, principal: PrincipalId, message: &[u8], tag: &[u8]) -> bool {
        self.keys.verify(principal, message, tag)
    }

    fn key_commit(&self, principal: PrincipalId) -> Option<IdCommit> {
        self.keys.key_commit(principal)
    }

    fn verify_folded(
        &self,
        root: PrincipalId,
        caller: PrincipalId,
        message: &Digest50,
        proof: &Self::Folded,
    ) -> Option<AuthGrant> {
        let (root_digest, scope) = self.roots.get(&root)?;
        if Some(&proof.holder_vk) != enrolled_vk(&self.keys, caller).as_ref() {
            return None;
        }
        let freshness = self.issuer_freshness?;
        let st = self
            .circuit
            .verify_at_context(
                proof,
                &crate::uniform_blind_vc::VerificationPolicy {
                    expected_issuer_vk: &self.issuer_vk,
                    freshness,
                    expected_cap_root_digest: root_digest,
                    expected_reg_root: &self.registry_root,
                    current_slot: self.current_slot,
                    context: message,
                    expected_profile: self.profile,
                },
            )
            .ok()?;
        Some(AuthGrant {
            root,
            holder: caller,
            scope: *scope,
            ops_mask: st.eff_ops,
            offset: st.eff_offset,
            cap: st.eff_budget,
            expiry_era: st.eff_expiry,
            caveats: Vec::new(),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use dregg_authmesh::PrincipalGenesis;
    use crate::bushel_host::{
        AnchorView, AuthFailure, BushelHost, BushelId, CallAuthority, CallEvidence, FloorChecker, HostOp, InstanceId,
        META_BUSHEL_ID, MetaState, OrderingDomain, Refusal, SignedCall, TAB_SETTLE_BIT, TabOp, TabParams, TabRefusal,
        table_digest,
    };
    use crate::cap_fold::{CapChain, CapRegistry};

    #[derive(Clone)]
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

    /// The principals of a [`World`]: the index each one's key names.
    #[derive(Clone, Copy)]
    struct Ids {
        admin: PrincipalId,
        payer: PrincipalId,
        mid: PrincipalId,
        payee: PrincipalId,
    }

    struct World {
        host: BushelHost<ZkCapFoldAuthenticator, AnyFloor>,
        /// Each principal's signer, by its index.
        signers: BTreeMap<PrincipalId, TabSigner>,
        ids: Ids,
        registry: CapRegistry,
        root: CapRecord,
        /// Payer to an intermediate holder (budget 800), then to the payee (settle only, 500).
        chain: Vec<CapRecord>,
        circuit: CapFoldCircuit,
    }

    /// The signer the uniform-credential tests give the party labelled `label`.
    fn uniform_signer(label: PrincipalId) -> TabSigner {
        TabSigner::mldsa44([label as u8 + 10; 32])
    }

    /// The principal a signer's key names.
    fn key_id(signer: &TabSigner) -> PrincipalId {
        let PqVerifierKey::MlDsa44 { public_key } = signer.verifier_key() else {
            unreachable!("an ML-DSA-44 signer")
        };
        PrincipalGenesis::of_key(&public_key).id()
    }

    /// The principal of `uniform_signer(label)`.
    fn uid(label: PrincipalId) -> PrincipalId {
        key_id(&uniform_signer(label))
    }

    fn class_of(controller: PrincipalId) -> MetaState {
        MetaState {
            vk: table_digest(&[]),
            floor_spec: [3u8; 50],
            controller,
            default_domain: Some(OrderingDomain::LocalPeer),
            min_conservation_grade: crate::bushel_host::CertGrade::ImmediateZk,
            transfer_hook: None,
            method_table: Vec::new(),
            layout: [1u8; 50],
            layout_epoch: 0,
            ratchet_min_drop: None,
            current_measure: 0,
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
        let Ids { payer, payee, .. } = w.ids;
        let draft = SignedCall {
            caller: payee,
            root: payer,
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
        let holder = w.signers.get_mut(&payee).unwrap();
        let p = w.circuit.present(&chain, &w.registry, holder, &message, [seq as u8; 32]).unwrap();
        let mut c = draft.with_authority(CallAuthority::Folded(p));
        c.tag = ZkCapFoldAuthenticator::tag(w.signers.get_mut(&payee).unwrap(), &message).unwrap();
        c
    }

    fn world() -> World {
        let signer = |label: PrincipalId| TabSigner::mldsa44([label as u8; 32]);
        let (mut payer_s, mut mid_s) = (signer(PAYER), signer(MID));
        let root = CapRecord::root(&payer_s.party_id(), 0, 1_000, 1_000, u64::MAX, [1, 2]);
        let mut registry = CapRegistry::new();
        registry.add_root(root);
        let mid = CapRecord::child_of(&root, &mid_s.party_id(), 0, 800, 900, SETTLE | 0b110, [3, 4]);
        let leaf = CapRecord::child_of(&mid, &signer(PAYEE).party_id(), 0, 500, 900, SETTLE, [5, 6]);
        for (s, parent, child) in [(&mut payer_s, root, mid), (&mut mid_s, mid, leaf)] {
            let sig = CapRegistry::sign_grant(s, &child).unwrap();
            registry.admit(&parent, &child, &s.verifier_key(), &sig).unwrap();
        }
        let mut auth = ZkCapFoldAuthenticator::new(registry.root()).unwrap();
        let mut signers = BTreeMap::new();
        let mut enroll = |s: TabSigner| {
            let id = auth.enroll(s.verifier_key()).unwrap();
            signers.insert(id, s);
            id
        };
        let ids = Ids { admin: enroll(signer(ADMIN)), payer: enroll(payer_s), mid: enroll(mid_s), payee: enroll(signer(PAYEE)) };
        auth.pin_root(ids.payer, &root, GrantScope::Object(TAB_BUSHEL, dregg_authmesh::ObjectName::index(1))).unwrap();
        let host = BushelHost::new(auth, AnyFloor, class_of(ids.admin), AnchorView { root_era: 0, now_era: 0 });
        let mut w = World { host, signers, ids, registry, root, chain: vec![mid, leaf], circuit: CapFoldCircuit::load().unwrap() };
        let register = HostOp::Register { genesis: class_of(ids.admin), cert: vec![3u8; 50] };
        let reg = own_call(&mut w, ids.admin, (META_BUSHEL_ID, TAB_BUSHEL), 0, register);
        assert!(w.host.register_bushel(&reg).unwrap().accepted().is_some());
        let params = TabParams { asset: TAB_BUSHEL, budget: 1000, grace: 10, expiry: 100, payer: ids.payer, payee: ids.payee };
        let open = own_call(&mut w, ids.payer, (TAB_BUSHEL, 1), 0, HostOp::OpenTab(params));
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
        replay.tag = ZkCapFoldAuthenticator::tag(w.signers.get_mut(&w.ids.payee).unwrap(), &replay_message).unwrap();
        assert_eq!(w.host.submit(&replay).unwrap().refusal(), Some(Refusal::Auth(AuthFailure::BadAuthorityProof)));
        // The intermediate holder's leaf is not the caller's.
        let mut not_leaf = folded_call(&mut w, 2, 2, 350);
        not_leaf.caller = w.ids.mid;
        let not_leaf_message = w.host.signing_message(&not_leaf.message());
        not_leaf.tag = ZkCapFoldAuthenticator::tag(w.signers.get_mut(&w.ids.mid).unwrap(), &not_leaf_message).unwrap();
        assert_eq!(w.host.submit(&not_leaf).unwrap().refusal(), Some(Refusal::Auth(AuthFailure::BadAuthorityProof)));
        // Revoking the payee's grant moves the registry root; a presentation against the old
        // root is refused, and no new one can be made.
        let stale = folded_call(&mut w, 2, 2, 350);
        let slot = w.registry.slot_of(&w.chain[1]).unwrap();
        let mid = w.signers.get_mut(&w.ids.mid).unwrap();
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
    fn enrollment_names_each_key_by_its_bytes_and_root_pinning_refuses_wrong_keys() {
        let w = world();
        let mut auth = ZkCapFoldAuthenticator::new(w.registry.root()).unwrap();
        assert_eq!(auth.pin_root(w.ids.payer, &w.root, GrantScope::Any), Err(ZkAuthError::UnknownPrincipal));
        let payee_vk = w.signers[&w.ids.payee].verifier_key();
        assert_eq!(auth.enroll(payee_vk.clone()), Ok(w.ids.payee));
        assert_eq!(auth.enroll(payee_vk.clone()), Ok(w.ids.payee));
        let PqVerifierKey::MlDsa44 { public_key } = &payee_vk else { unreachable!() };
        assert_eq!(auth.key_commit(w.ids.payee), Some(PrincipalGenesis::of_key(public_key).commit()));
        assert_eq!(auth.key_commit(w.ids.payer), None);
        assert_eq!(auth.enroll(PqVerifierKey::WotsFanout64 { authority_pk: [7; 32] }), Err(ZkAuthError::NotMlDsa44));
        assert_eq!(auth.pin_root(w.ids.payee, &w.root, GrantScope::Any), Err(ZkAuthError::RootHolderMismatch));
    }

    #[test]
    fn uniform_blind_vc_authorizes_bushel_host_call_under_280kb() {
        uniform_tab(dsig_binfield::BinZkProfile::Standard128, false);
    }

    #[test]
    fn everyday80_folded_delegation_and_private_api_evidence_settle_one_tab_action() {
        uniform_tab(dsig_binfield::BinZkProfile::Everyday80, true);
    }

    mod cold;

    fn uniform_tab(profile: dsig_binfield::BinZkProfile, require_quote: bool) {
        use crate::bushel_host::{DischargeToken, SignedDischarge, ThirdPartyCaveat};
        use crate::zktls_oracle::{pqtlsn_discharge_message, tests::pqtlsn::discharge_pqtlsn};
        use crate::uniform_blind_vc::{
            IssuerRootAttestation, QuadMerkleTree, UNIFORM_CRED_DEPTH, UniformBlindVcCircuit,
            UniformBlindVcPresentation, UniformBlindVcWitness, UniformBusLink, UniformCapRecord,
            UniformCapRegistry, issuer_pk_digest, vc_held_leaf, vc_hold,
        };
        let mut signers: BTreeMap<PrincipalId, TabSigner> =
            [ADMIN, PAYER, MID, PAYEE].into_iter().map(|p| (uid(p), uniform_signer(p))).collect();
        let (admin, payer, mid_p, payee) = (uid(ADMIN), uid(PAYER), uid(MID), uid(PAYEE));
        let mut issuer = TabSigner::mldsa44([0x77; 32]);
        let attrs = [25u64, 9001, 100, 777, 1337, 99];
        let holder_blind = [11u64, 22, 33];
        let pk_dig = issuer_pk_digest(&issuer.verifier_key());
        let attr_leaf = vc_held_leaf(42, 7, &pk_dig, &attrs, &vc_hold(&holder_blind));
        let mut cred_tree = QuadMerkleTree::new(UNIFORM_CRED_DEPTH);
        cred_tree.set_leaf(5, attr_leaf).unwrap();
        let att = IssuerRootAttestation::sign(&mut issuer, 7, cred_tree.root()).unwrap();

        let root = UniformCapRecord::root(signers[&payer].party_id(), 0, 1_000, 1_000, u64::MAX, [1, 2]);
        let mut registry = UniformCapRegistry::new();
        registry.add_root(root);
        let mid = UniformCapRecord::child_of(&root, signers[&mid_p].party_id(), 0, 800, 900, SETTLE | 0b110, [3, 4]);
        let leaf = UniformCapRecord::child_of(&mid, signers[&payee].party_id(), 0, 500, 900, SETTLE, [5, 6]);
        for (grantor, parent, child) in [(payer, root, mid), (mid_p, mid, leaf)] {
            let s = signers.get_mut(&grantor).unwrap();
            let sig = UniformCapRegistry::sign_grant(s, &child).unwrap();
            registry.admit(&parent, &child, &s.verifier_key(), &sig).unwrap();
        }

        let mut auth = ZkUniformBlindVcAuthenticator::new(issuer.verifier_key(), registry.root(), profile).unwrap();
        auth.pin_issuer_snapshot(cred_tree.root(), 7);
        for s in signers.values() {
            auth.enroll(s.verifier_key()).unwrap();
        }
        auth.pin_root(payer, &root, GrantScope::Object(TAB_BUSHEL, dregg_authmesh::ObjectName::index(1))).unwrap();
        let mut host = BushelHost::new(auth, AnyFloor, class_of(admin), AnchorView { root_era: 0, now_era: 0 })
            .with_zk_profile(profile);

        let mut deployment = crate::wire::WireWriter::new();
        if require_quote {
            assert!(host.bind_pay_vaults(*host.host_id()));
            // Only deployment pins. In particular, the hidden intermediate never enrolls on the new host.
            for key in [issuer.verifier_key(), signers[&admin].verifier_key(),
                        signers[&payer].verifier_key(), signers[&payee].verifier_key()] {
                let PqVerifierKey::MlDsa44 { public_key } = key else { unreachable!() };
                deployment.blob(&public_key);
            }
            deployment.raw(&registry.root());
            deployment.raw(&cred_tree.root());
        }

        let make_own = |host: &BushelHost<ZkUniformBlindVcAuthenticator, AnyFloor>,
                        signers: &mut BTreeMap<PrincipalId, TabSigner>,
                        caller: PrincipalId,
                        target: (BushelId, InstanceId),
                        seq: u64,
                        op: HostOp| {
            let mut c = SignedCall::<UniformBlindVcPresentation> {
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
            let msg = host.signing_message(&c.message());
            c.tag = ZkCapFoldAuthenticator::tag(signers.get_mut(&caller).unwrap(), &msg).unwrap();
            c
        };

        let reg = make_own(&host, &mut signers, admin, (META_BUSHEL_ID, TAB_BUSHEL), 0, HostOp::Register { genesis: class_of(admin), cert: vec![3u8; 50] });
        assert!(host.register_bushel(&reg).unwrap().accepted().is_some());
        let params = TabParams { asset: TAB_BUSHEL, budget: 1000, grace: 10, expiry: 100, payer, payee };
        let open = make_own(&host, &mut signers, payer, (TAB_BUSHEL, 1), 0, HostOp::OpenTab(params));
        assert!(host.submit(&open).unwrap().accepted().is_some());

        let draft = SignedCall {
            caller: payee,
            root: payer,
            authority: CallAuthority::<()>::Folded(()),
            evidence: CallEvidence::default(),
            bushel_id: TAB_BUSHEL,
            instance_id: 1,
            seq: 1,
            op: HostOp::Tab(TabOp::Settle { tick: 350 }),
            tag: Vec::new(),
        };
        let wit = UniformBlindVcWitness {
            schema_id: 42,
            issuer_epoch: 7,
            issuer_pk_digest: pk_dig,
            attrs,
            holder_blind,
            cred_leaf_idx: 5,
            cred_path: cred_tree.path(5).unwrap(),
            cred_root: cred_tree.root(),
            disclose_mask: 0b000001,
            range_lo: 18,
            range_hi: 65,
            scope: Some([0x55; 32]),
            root_cap: root,
            cap_hops: vec![mid, leaf],
            bus_link: Some(UniformBusLink { bus_schema: 0xB005, bus_salt: [0xAB; 32] }),
        };
        let circuit = UniformBlindVcCircuit::load().unwrap();
        let mut prove = |host: &BushelHost<ZkUniformBlindVcAuthenticator, AnyFloor>, draft: SignedCall<()>, seed| {
            let msg = host.signing_message(&draft.message());
            let holder = signers.get_mut(&payee).unwrap();
            let pres = circuit.present(&wit, &registry, att.clone(), holder, &msg, profile, [seed; 32]).unwrap();
            assert!(pres.zk_proof_bytes() < 280 * 1024);
            let mut call = draft.with_authority(CallAuthority::Folded(pres));
            call.tag = ZkCapFoldAuthenticator::tag(holder, &msg).unwrap();
            call
        };
        let mut call = prove(&host, draft.clone(), 0x42);
        if require_quote {
            let condition = ThirdPartyCaveat { verifier: admin, caveat_id: 191 };
            let target = dregg_authmesh::Target::index(TAB_BUSHEL, 1);
            let (terms, transcript) = discharge_pqtlsn(admin, condition.caveat_id);
            let digest = terms.digest();
            assert!(terms.request_template.is_some());
            assert_eq!(host.require_delegated_oracle(payer, target, condition, &digest), Err(AuthFailure::BadOracleCaveat));
            let mut notary = uniform_signer(ADMIN);
            let tag = ZkCapFoldAuthenticator::tag(&mut notary, &host.signing_message(&digest)).unwrap();
            deployment.u8(terms.seat_pins.len() as u8);
            for pin in &terms.seat_pins {
                deployment.raw(pin);
            }
            deployment.blob(&tag);
            let deployment = deployment.finish();
            let unconfigured = host.clone();
            // Even an authentic registration of the same identifiers and graph
            // with different terms must not stand in for the saved policy.
            let mut changed_terms = host.clone();
            let mut alternative = terms.clone();
            alternative.expected_value = b"187420001".to_vec();
            let alternate_digest = alternative.digest();
            let alternate_tag = ZkCapFoldAuthenticator::tag(&mut notary, &host.signing_message(&alternate_digest)).unwrap();
            changed_terms.register_pqtlsn_oracle_caveat(alternative, &alternate_tag).unwrap();
            changed_terms.require_delegated_oracle(payer, target, condition, &alternate_digest).unwrap();
            host.register_pqtlsn_oracle_caveat(terms, &tag).unwrap();
            let mut wrong_object = host.clone();
            wrong_object.require_delegated_oracle(payer, dregg_authmesh::Target::index(TAB_BUSHEL, 2), condition, &digest).unwrap();
            let no_gate = host.clone();
            assert_eq!(host.require_delegated_oracle(payer, target, condition, &[0; 50]), Err(AuthFailure::BadOracleCaveat));
            host.require_delegated_oracle(payer, target, condition, &digest).unwrap();
            let refused = Some(Refusal::Auth(AuthFailure::BadOracleTranscript));
            assert_eq!(host.submit(&call).unwrap().refusal(), refused);
            let mut authorize = |host: &BushelHost<ZkUniformBlindVcAuthenticator, AnyFloor>, mut d: SignedCall<()>, bind, seed| {
                let token = DischargeToken {
                    verifier: admin, caveat_id: condition.caveat_id, subject: payee,
                    target_scope: GrantScope::Object(TAB_BUSHEL, dregg_authmesh::ObjectName::index(1)), discharge_nonce: 73,
                    call_bind: bind, expiry_era: 9,
                };
                let m = pqtlsn_discharge_message(&token, &transcript.wire_commitment());
                let tag = ZkCapFoldAuthenticator::tag(&mut notary, &host.signing_message(&m)).unwrap();
                d.evidence.discharges.push(SignedDischarge { token, tag, transcript: Some(Box::new(transcript.clone().into())) });
                prove(host, d, seed)
            };
            // All controls have fresh, valid holder proofs for their own messages.
            let bind = Some(draft.action_digest());
            let unbound = authorize(&host, draft.clone(), None, 0x43);
            assert_eq!(host.submit(&unbound).unwrap().refusal(), refused);
            let mut other = draft.clone();
            other.op = HostOp::Tab(TabOp::Settle { tick: 351 });
            let changed = authorize(&host, other, bind, 0x44);
            assert_eq!(host.submit(&changed).unwrap().refusal(), refused);
            assert_eq!(host.tab(TAB_BUSHEL, 1).unwrap().settled, 0);
            assert!(!host.discharge_consumed(admin, 73));
            call = authorize(&host, draft.clone(), bind, 0x45);
            if let CallAuthority::Folded(p) = &call.authority {
                eprintln!("Everyday80 proof payloads in bytes, delegation + credential {}, pqtlsn receipt {}",
                    p.zk_proof_bytes(), transcript.receipt.len());
            }
            host.set_anchor(AnchorView { root_era: 1, now_era: 1 });
            let before = host.export_checkpoint().unwrap();
            assert!(BushelHost::restore_checkpoint(&unconfigured, &before.0, &before.1).is_err());
            assert!(BushelHost::restore_checkpoint(&no_gate, &before.0, &before.1).is_err());
            assert!(BushelHost::restore_checkpoint(&wrong_object, &before.0, &before.1).is_err());
            assert!(BushelHost::restore_checkpoint(&changed_terms, &before.0, &before.1).is_err());
            assert!(BushelHost::from_snapshot_bytes(&host, &unconfigured.snapshot_bytes().unwrap()).is_err());
            assert!(host.submit(&call).unwrap().accepted().is_some());
            assert!(host.discharge_consumed(admin, 73));
            let after = host.export_checkpoint().unwrap();
            assert!(BushelHost::restore_checkpoint(&host, &before.0, &after.1).is_err());
            cold::check(&deployment, &before, &call, &after, false);
            let mut next = draft;
            next.seq = 2;
            next.op = HostOp::Tab(TabOp::Settle { tick: 351 });
            let new_bind = Some(next.action_digest());
            let replay = authorize(&host, next, new_bind, 0x46);
            assert_eq!(host.submit(&replay).unwrap().refusal(), Some(Refusal::Auth(AuthFailure::DischargeReplayed)));
            cold::durable(&deployment, &before, &call, &replay);
            cold::check(&deployment, &after, &replay, &host.export_checkpoint().unwrap(), true);
        } else {
            assert!(host.submit(&call).unwrap().accepted().is_some());
        }
        assert_eq!(host.tab(TAB_BUSHEL, 1).unwrap().settled, 350);
        assert!(host.verify_log());
    }
}
