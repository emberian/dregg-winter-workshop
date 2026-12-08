//! Content-addressed identities of principals, bushels and instances.
//!
//! A [`PrincipalId`], [`BushelId`] or [`InstanceId`] is a compact `u64` index. On a host with
//! [`BushelHost::with_content_addressed_ids`](super::BushelHost::with_content_addressed_ids) an
//! index is not chosen: it is the first eight bytes of the `50 B` commitment of the object's
//! genesis ([`compact_index`]), and the host keeps that genesis in an [`IdentityRegistry`].
//!
//! * A principal's genesis is the hash of its verifying key ([`PrincipalGenesis`]).
//! * A bushel's is `(spec_vk_digest, genesis_nonce, init_state_commit)` ([`BushelGenesis`]).
//! * An instance's is `(bushel commitment, genesis_nonce, init_state_commit)`
//!   ([`InstanceGenesis`]): an instance belongs to one bushel by construction.
//!
//! **What this gives.** The registry binds each index to at most one commitment and a
//! commitment has one index, so on one host indices and bound commitments are in bijection.
//! Every call tag covers the full commitments of its caller, its root and its target
//! ([`call_binding`]), so what a principal signed names `50 B` identities, never bare indices:
//! two hosts that bound different objects at one index accept no tag of each other's, and an
//! object has the same index on every host. Registration and opening check the object against
//! its genesis (`spec_vk_digest`, `init_state_commit`), so an index cannot be taken first for
//! another class or another initial state: that would be another commitment, hence (up to a
//! 64-bit prefix collision) another index.
//!
//! **What a 64-bit index does not give.** A second commitment with the same eight-byte prefix
//! costs about `2^64` hash evaluations for a chosen target and `2^32` for an arbitrary pair. Such
//! a collision is refused at binding ([`IdRefusal::IndexTaken`]), so it never makes two objects
//! share an index, and no tag made for one object verifies for the other; what it costs the
//! second registrant is that its object must be re-keyed (another `genesis_nonce`) on that host.

use std::collections::BTreeMap;

use super::{BushelId, Digest50, InstanceId, META_BUSHEL_ID, MetaState, PrincipalId, TabParams, digest50, words_bytes};

/// The `50 B` commitment of a genesis: the identity itself.
pub type IdCommit = Digest50;

/// The index of a commitment: its first eight bytes, little-endian.
pub fn compact_index(commit: &IdCommit) -> u64 {
    u64::from_le_bytes(commit[..8].try_into().expect("eight bytes"))
}

/// A principal: the hash of its verifying key.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PrincipalGenesis {
    pub key_hash: Digest50,
}

impl PrincipalGenesis {
    /// The principal of the verifying key with canonical bytes `key`.
    pub fn of_key(key: &[u8]) -> Self {
        Self { key_hash: digest50(b"bushel.id.principal.key.v1", &[key]) }
    }

    pub fn commit(&self) -> IdCommit {
        digest50(b"bushel.id.principal.v1", &[&self.key_hash])
    }

    pub fn id(&self) -> PrincipalId {
        compact_index(&self.commit())
    }
}

/// A bushel: the digest of its class's verifying key at genesis, a nonce, and the commitment of
/// its genesis class state ([`class_init_commit`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BushelGenesis {
    pub spec_vk_digest: Digest50,
    pub genesis_nonce: [u8; 32],
    pub init_state_commit: Digest50,
}

impl BushelGenesis {
    /// The genesis of the bushel registered with class state `genesis` under `genesis_nonce`.
    pub fn of_class(genesis: &MetaState, genesis_nonce: [u8; 32]) -> Self {
        Self { spec_vk_digest: genesis.vk, genesis_nonce, init_state_commit: class_init_commit(genesis) }
    }

    pub fn commit(&self) -> IdCommit {
        digest50(b"bushel.id.bushel.v1", &[&self.spec_vk_digest, &self.genesis_nonce, &self.init_state_commit])
    }

    pub fn id(&self) -> BushelId {
        compact_index(&self.commit())
    }
}

/// An instance: the bushel it is an instance of, a nonce, and the commitment of its first state.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct InstanceGenesis {
    pub bushel: IdCommit,
    pub genesis_nonce: [u8; 32],
    pub init_state_commit: Digest50,
}

impl InstanceGenesis {
    pub fn commit(&self) -> IdCommit {
        digest50(b"bushel.id.instance.v1", &[&self.bushel, &self.genesis_nonce, &self.init_state_commit])
    }

    pub fn id(&self) -> InstanceId {
        compact_index(&self.commit())
    }
}

/// The commitment of a genesis class state. It names no index.
pub fn class_init_commit(genesis: &MetaState) -> Digest50 {
    digest50(b"bushel.id.init.class.v1", &[&genesis.bytes()])
}

/// The commitment of the first state of the tab escrow `params` opens. It names no instance
/// index; `payer`, `payee` and `asset` are the indices of their own commitments.
pub fn tab_init_commit(params: &TabParams) -> Digest50 {
    let p = params;
    digest50(b"bushel.id.init.tab.v1", &[&words_bytes(&[p.asset, p.budget, p.grace, p.expiry, p.payer, p.payee])])
}

/// The commitment of `MetaBushel` itself and of its own class object: fixed, not registered.
pub fn meta_commit() -> IdCommit {
    digest50(b"bushel.id.meta.v1", &[])
}

/// Why an identity was not bound. Nothing changed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum IdRefusal {
    /// The index is held by another commitment (an eight-byte prefix collision).
    IndexTaken { held: IdCommit },
    /// The commitment's index is `MetaBushel`'s.
    Reserved,
    /// The instance's bushel is not bound at that index.
    UnknownBushel,
}

/// The genesis bound to each index on one host.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct IdentityRegistry {
    principals: BTreeMap<PrincipalId, PrincipalGenesis>,
    bushels: BTreeMap<BushelId, BushelGenesis>,
    instances: BTreeMap<(BushelId, InstanceId), InstanceGenesis>,
}

fn bind<K: Ord, G: Copy + PartialEq>(map: &mut BTreeMap<K, G>, key: K, genesis: G, commit: impl Fn(&G) -> IdCommit) -> Result<(), IdRefusal> {
    match map.get(&key) {
        Some(held) if *held == genesis => Ok(()),
        Some(held) => Err(IdRefusal::IndexTaken { held: commit(held) }),
        None => {
            map.insert(key, genesis);
            Ok(())
        }
    }
}

impl IdentityRegistry {
    /// Bind a principal at the index of its commitment. Binding the same genesis again is a
    /// no-op. Anyone may bind: the index is the commitment's.
    pub fn bind_principal(&mut self, genesis: PrincipalGenesis) -> Result<PrincipalId, IdRefusal> {
        let id = genesis.id();
        bind(&mut self.principals, id, genesis, PrincipalGenesis::commit).map(|()| id)
    }

    pub fn bind_bushel(&mut self, genesis: BushelGenesis) -> Result<BushelId, IdRefusal> {
        let id = genesis.id();
        if id == META_BUSHEL_ID {
            return Err(IdRefusal::Reserved);
        }
        bind(&mut self.bushels, id, genesis, BushelGenesis::commit).map(|()| id)
    }

    /// Bind an instance of the bushel bound at `bushel_id`, whose commitment the genesis names.
    pub fn bind_instance(&mut self, bushel_id: BushelId, genesis: InstanceGenesis) -> Result<InstanceId, IdRefusal> {
        if self.bushel_commit(bushel_id) != Some(genesis.bushel) {
            return Err(IdRefusal::UnknownBushel);
        }
        let id = genesis.id();
        bind(&mut self.instances, (bushel_id, id), genesis, InstanceGenesis::commit).map(|()| id)
    }

    pub fn principal(&self, id: PrincipalId) -> Option<&PrincipalGenesis> {
        self.principals.get(&id)
    }

    pub fn bushel(&self, id: BushelId) -> Option<&BushelGenesis> {
        self.bushels.get(&id)
    }

    pub fn instance(&self, bushel_id: BushelId, id: InstanceId) -> Option<&InstanceGenesis> {
        self.instances.get(&(bushel_id, id))
    }

    pub fn principal_commit(&self, id: PrincipalId) -> Option<IdCommit> {
        self.principals.get(&id).map(PrincipalGenesis::commit)
    }

    /// The commitment of bushel `id`; `MetaBushel`'s is [`meta_commit`].
    pub fn bushel_commit(&self, id: BushelId) -> Option<IdCommit> {
        if id == META_BUSHEL_ID { Some(meta_commit()) } else { self.bushels.get(&id).map(BushelGenesis::commit) }
    }

    /// The commitment of the object `(bushel_id, instance_id)`. An instance of `MetaBushel` is a
    /// class object: its commitment is its bushel's.
    pub fn target_commit(&self, bushel_id: BushelId, instance_id: InstanceId) -> Option<IdCommit> {
        if bushel_id == META_BUSHEL_ID {
            self.bushel_commit(instance_id)
        } else {
            self.instances.get(&(bushel_id, instance_id)).map(InstanceGenesis::commit)
        }
    }

    /// The identities a call by `caller` for `root` on `(bushel_id, instance_id)` is bound to,
    /// or `None` if one of them is not bound here.
    pub fn call_binding(&self, caller: PrincipalId, root: PrincipalId, bushel_id: BushelId, instance_id: InstanceId) -> Option<[IdCommit; 4]> {
        Some([
            self.principal_commit(caller)?,
            self.principal_commit(root)?,
            self.bushel_commit(bushel_id)?,
            self.target_commit(bushel_id, instance_id)?,
        ])
    }
}

/// The message a call's tag covers on a content-addressed host: the call and the commitments
/// of its caller, its root, its bushel and its target.
pub fn call_binding(message: &Digest50, ids: &[IdCommit; 4]) -> Digest50 {
    digest50(b"bushel.id.bound-call.v1", &[message, &ids[0], &ids[1], &ids[2], &ids[3]])
}
