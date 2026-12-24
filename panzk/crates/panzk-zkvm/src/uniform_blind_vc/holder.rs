//! What a credential and a capability are made of: the hashes of the circuit's leaves and nodes, the two trees, and the records.
//!
//! It needs hashes and the ML-DSA signers of `crate::tab`, and no prover. The browser wallet (`dreggference/web/wallet-ext`) includes
//! this file, so the leaf, the path and the tag it computes are those that a receiver's circuit does. The file that includes it
//! names the errors of what it leaves out ([`UniformBlindVcError`]).

use std::collections::{BTreeMap, BTreeSet};

use dsig_field::keccak::turboshake256;

use super::{ClockWheelError, SlabCircuitError, StatelessGapError};
use crate::tab::{PartyId, PqSignature, PqVerifierKey, TabError, TabSigner};

/// Number of 64-bit attributes per 1-block `UniformBlindVC` leaf.
pub const UNIFORM_VC_ATTRS: usize = 6;
/// 4-ary credential accumulator depth (`4^5 = 1,024` credentials/epoch).
pub const UNIFORM_CRED_DEPTH: usize = 5;
/// 4-ary grant registry depth (`4^5 = 1,024` unrevoked grant slots).
pub const UNIFORM_REG_DEPTH: usize = 5;
/// Maximum hidden `CapFold` delegation hops (`0..=2` hops, zero hop-count leakage).
pub const UNIFORM_CAP_HOPS: usize = 2;

pub(super) const HASH_DOMAIN: u8 = 0x1F;
const VC_ATTR_TAG: &[u8] = b"DRGVC/ATTR/v1";
pub(super) const VC_HOLD_TAG: &[u8] = b"DRGVC/HOLD/v1";
pub(super) const VC_HELD_TAG: &[u8] = b"VCHL1";
pub(super) const VC_SCOPE_TAG: &[u8] = b"DRGVC/SCOPE/v1";
pub(super) const VC_CAP_TAG: &[u8] = b"DRGVC/CAP/v1";
pub(super) const VC_REG_LEAF_TAG: &[u8] = b"DRGVC/RGLF/v1";
pub(super) const QUAD_NODE_TAG: &[u8] = b"DRGPQN1";
pub(super) const BUS_PORT_TAG: &[u8] = b"DRGLINK/BUS/v1";

const DOM_ISSUER_PK: &[u8] = b"DRGVC/ISSUER_PK/v1";
const DOM_ISSUER_ROOT: &[u8] = b"DRGVC/ISSUER_ROOT/v1";
const DOM_CAP_GRANT: &[u8] = b"DRGVC/CAP_GRANT/v1";
const DOM_CAP_REVOKE: &[u8] = b"DRGVC/CAP_REVOKE/v1";

/// Errors of `UniformBlindVC` + `CapFold` enrollment, attenuation, proving, and verification.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum UniformBlindVcError {
    Descriptor(&'static str),
    TreeDepthOutOfRange,
    InvalidLeafIndex,
    AccumulatorFull,
    RangeViolated,
    IntervalOverflow,
    ChainTooLong,
    BrokenLink(usize),
    NotAttenuation(usize),
    DuplicateCapId,
    NotRegistered(usize),
    Revoked(usize),
    UnknownParent,
    HolderMismatch,
    IssuerMismatch,
    StaleIssuerEpoch { got: u64, min_expected: u64 },
    CredRootMismatch,
    CapabilityExpired { current_slot: u64, eff_expiry: u64 },
    BadIssuerSignature,
    BadHolderSignature,
    BadGrantSignature,
    BadHeartbeatSignature,
    BadEmergencyRevocationSignature,
    HeartbeatDigestMismatch,
    LeaseNotYetActive { current_era: u64, lease_era: u64 },
    LeaseExpired { current_era: u64, lease_expiry_era: u64 },
    InvalidLeaseWindow { era: u64, lease_expiry_era: u64 },
    EmergencyRevoked { era: u64 },
    RevocationWheelEraMismatch { wheel_era: u64, current_era: u64 },
    RevocationWheel(ClockWheelError),
    RevocationWitness(StatelessGapError),
    SnapshotMismatch,
    Signing(TabError),
    Circuit(SlabCircuitError),
}

pub(super) fn bytes32_to_words(b: &[u8; 32]) -> [u64; 4] {
    core::array::from_fn(|i| u64::from_le_bytes(b[8 * i..8 * i + 8].try_into().unwrap()))
}

pub(super) fn words_to_bytes32(w: &[u64; 4]) -> [u8; 32] {
    let mut out = [0u8; 32];
    for i in 0..4 {
        out[8 * i..8 * i + 8].copy_from_slice(&w[i].to_le_bytes());
    }
    out
}

fn hash32_tagged_words(tag: &[u8], words: &[u64]) -> [u8; 32] {
    let mut msg = Vec::with_capacity(tag.len() + 8 * words.len());
    msg.extend_from_slice(tag);
    for &w in words {
        msg.extend_from_slice(&w.to_le_bytes());
    }
    debug_assert!(msg.len() <= 135, "1-block TurboSHAKE256 preimage exceeded 135 B");
    let mut out = [0u8; 32];
    turboshake256(&msg, HASH_DOMAIN, &mut out);
    out
}

/// Canonical 32-byte `TurboSHAKE256` digest of an issuer's `ML-DSA-44` verifying key.
pub fn issuer_pk_digest(vk: &PqVerifierKey) -> [u8; 32] {
    let party = vk.party_id();
    let mut msg = Vec::with_capacity(DOM_ISSUER_PK.len() + 32);
    msg.extend_from_slice(DOM_ISSUER_PK);
    msg.extend_from_slice(&party);
    let mut out = [0u8; 32];
    turboshake256(&msg, HASH_DOMAIN, &mut out);
    out
}

/// What a holder gives an issuer of the blinding factor (Lean `vcHold`, `37 B`). The issuer cannot make a tag of it.
pub fn vc_hold(holder_blind: &[u64; 3]) -> [u8; 32] {
    hash32_tagged_words(VC_HOLD_TAG, holder_blind)
}

/// The leaf of a credential of an issuer that was given `hold` ([`vc_hold`]), one block (Lean `vcHeldLeaf`, `133 B`).
pub fn vc_held_leaf(schema_id: u64, issuer_epoch: u64, issuer_pk_digest: &[u8; 32], attrs: &[u64; UNIFORM_VC_ATTRS], hold: &[u8; 32]) -> [u8; 32] {
    hash32_tagged_words(VC_HELD_TAG, &held_words(schema_id, issuer_epoch, issuer_pk_digest, attrs, hold))
}

pub(super) fn held_words(schema_id: u64, issuer_epoch: u64, issuer_pk_digest: &[u8; 32], attrs: &[u64; UNIFORM_VC_ATTRS], hold: &[u8; 32]) -> [u64; 16] {
    let mut words = [0u64; 16];
    (words[0], words[1]) = (schema_id, issuer_epoch);
    words[2..6].copy_from_slice(&bytes32_to_words(issuer_pk_digest));
    words[6..12].copy_from_slice(attrs);
    words[12..].copy_from_slice(&bytes32_to_words(hold));
    words
}

/// The attribute leaf of a credential of a standard format, one block (Lean `vcAttrLeaf`, `133 B`).
pub fn vc_attr_leaf(
    schema_id: u64,
    issuer_epoch: u64,
    issuer_pk_digest: &[u8; 32],
    attrs: &[u64; UNIFORM_VC_ATTRS],
    holder_blind: &[u64; 3],
) -> [u8; 32] {
    let pk_w = bytes32_to_words(issuer_pk_digest);
    let mut words = [0u64; 15];
    words[0] = schema_id;
    words[1] = issuer_epoch;
    words[2..6].copy_from_slice(&pk_w);
    words[6..12].copy_from_slice(attrs);
    words[12..15].copy_from_slice(holder_blind);
    hash32_tagged_words(VC_ATTR_TAG, &words)
}

/// 1-block (`78 B`) `TurboSHAKE256` scope-bound pseudonym matching Lean `vcScopeNullifier`.
pub fn vc_scope_nullifier(schema_id: u64, holder_blind: &[u64; 3], scope: &[u8; 32]) -> [u8; 32] {
    let sc_w = bytes32_to_words(scope);
    let mut words = [0u64; 8];
    words[0] = schema_id;
    words[1..4].copy_from_slice(holder_blind);
    words[4..8].copy_from_slice(&sc_w);
    hash32_tagged_words(VC_SCOPE_TAG, &words)
}

/// 1-block (`61 B`) `TurboSHAKE256` capability grant registry leaf matching Lean `vcRegLeaf`.
pub fn vc_reg_leaf(slot: u64, cap_id: &[u8; 32], flag: u64) -> [u8; 32] {
    let cw = bytes32_to_words(cap_id);
    hash32_tagged_words(VC_REG_LEAF_TAG, &[slot, cw[0], cw[1], cw[2], cw[3], flag])
}

/// 1-block (`135 B`) 4-ary Merkle node hash matching `PanZk.Pool.PoolSpend.quadNode`.
pub fn quad_node_hash(c0: &[u8; 32], c1: &[u8; 32], c2: &[u8; 32], c3: &[u8; 32]) -> [u8; 32] {
    let mut words = [0u64; 16];
    words[0..4].copy_from_slice(&bytes32_to_words(c0));
    words[4..8].copy_from_slice(&bytes32_to_words(c1));
    words[8..12].copy_from_slice(&bytes32_to_words(c2));
    words[12..16].copy_from_slice(&bytes32_to_words(c3));
    hash32_tagged_words(QUAD_NODE_TAG, &words)
}

/// Salted 1-block (`134 B`) `DRGLINK/BUS/v1` multi-ZKP bus-port commitment matching Lean
/// `vcBusCommit` and byte-identical to `dreggference_wire::coreceipt_flash::bus_port_commitment`.
pub fn vc_bus_port_commit(
    bus_schema: u64,
    attr_leaf: &[u8; 32],
    leaf_holder: &PartyId,
    eff_budget: u64,
    eff_ops: u64,
    bus_salt: &[u8; 32],
) -> [u8; 32] {
    let mut words = [0u64; 15];
    words[0] = bus_schema;
    words[1..5].copy_from_slice(&bytes32_to_words(attr_leaf));
    words[5..9].copy_from_slice(&bytes32_to_words(leaf_holder));
    words[9] = eff_budget;
    words[10] = eff_ops;
    words[11..15].copy_from_slice(&bytes32_to_words(bus_salt));
    hash32_tagged_words(BUS_PORT_TAG, &words)
}

/// One 4-ary Merkle authentication step: `(pos in 0..4, 4 children [c0, c1, c2, c3])`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct QuadAuthStep {
    pub pos: u8,
    pub children: [[u8; 32]; 4],
}

/// Sparse 4-ary `TurboSHAKE256` Merkle tree (`depth` levels, `4^depth` leaves), shared by both the
/// issuer credential accumulator and the unrevoked capability grant registry.
#[derive(Clone, Debug)]
pub struct QuadMerkleTree {
    depth: usize,
    nodes: BTreeMap<(usize, usize), [u8; 32]>,
    empty: Vec<[u8; 32]>,
}

impl QuadMerkleTree {
    /// Maximum supported 4-ary tree depth (`4^15 = 2^30` leaves, safe on both 32-bit and 64-bit targets).
    pub const MAX_DEPTH: usize = 15;

    pub fn try_new(depth: usize) -> Result<Self, UniformBlindVcError> {
        if depth > Self::MAX_DEPTH || 2 * depth >= usize::BITS as usize {
            return Err(UniformBlindVcError::TreeDepthOutOfRange);
        }
        let mut empty = vec![[0u8; 32]; depth + 1];
        for k in 0..depth {
            let e = empty[k];
            empty[k + 1] = quad_node_hash(&e, &e, &e, &e);
        }
        Ok(Self { depth, nodes: BTreeMap::new(), empty })
    }

    pub fn new(depth: usize) -> Self {
        Self::try_new(depth).expect("QuadMerkleTree depth out of range")
    }

    pub fn capacity(&self) -> usize {
        1usize.checked_shl((2 * self.depth) as u32).unwrap_or(0)
    }

    pub fn root(&self) -> [u8; 32] {
        self.node(self.depth, 0)
    }

    fn node(&self, level: usize, idx: usize) -> [u8; 32] {
        self.nodes.get(&(level, idx)).copied().unwrap_or(self.empty[level])
    }

    pub fn set_leaf(&mut self, slot: usize, leaf: [u8; 32]) -> Result<(), UniformBlindVcError> {
        if slot >= self.capacity() {
            return Err(UniformBlindVcError::InvalidLeafIndex);
        }
        self.nodes.insert((0, slot), leaf);
        let mut idx = slot;
        for lvl in 0..self.depth {
            let parent = idx >> 2;
            let base = parent << 2;
            let h = quad_node_hash(
                &self.node(lvl, base),
                &self.node(lvl, base + 1),
                &self.node(lvl, base + 2),
                &self.node(lvl, base + 3),
            );
            self.nodes.insert((lvl + 1, parent), h);
            idx = parent;
        }
        Ok(())
    }

    pub fn path(&self, slot: usize) -> Result<Vec<QuadAuthStep>, UniformBlindVcError> {
        if slot >= self.capacity() {
            return Err(UniformBlindVcError::InvalidLeafIndex);
        }
        let mut steps = Vec::with_capacity(self.depth);
        let mut idx = slot;
        for lvl in 0..self.depth {
            let pos = (idx & 3) as u8;
            let base = idx & !3;
            let children = [
                self.node(lvl, base),
                self.node(lvl, base + 1),
                self.node(lvl, base + 2),
                self.node(lvl, base + 3),
            ];
            steps.push(QuadAuthStep { pos, children });
            idx >>= 2;
        }
        Ok(steps)
    }
}

/// Issuer `ML-DSA-44` attestation over `(issuer_pk_digest, issuer_epoch, cred_root)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IssuerRootAttestation {
    pub issuer_vk: PqVerifierKey,
    pub issuer_epoch: u64,
    pub cred_root: [u8; 32],
    pub signature: PqSignature,
}

impl IssuerRootAttestation {
    fn signing_digest(issuer_pk_dig: &[u8; 32], issuer_epoch: u64, cred_root: &[u8; 32]) -> [u8; 32] {
        let mut msg = Vec::with_capacity(DOM_ISSUER_ROOT.len() + 72);
        msg.extend_from_slice(DOM_ISSUER_ROOT);
        msg.extend_from_slice(issuer_pk_dig);
        msg.extend_from_slice(&issuer_epoch.to_le_bytes());
        msg.extend_from_slice(cred_root);
        let mut out = [0u8; 32];
        turboshake256(&msg, HASH_DOMAIN, &mut out);
        out
    }

    pub fn sign(issuer: &mut TabSigner, issuer_epoch: u64, cred_root: [u8; 32]) -> Result<Self, UniformBlindVcError> {
        let issuer_vk = issuer.verifier_key();
        let pk_dig = issuer_pk_digest(&issuer_vk);
        let dig = Self::signing_digest(&pk_dig, issuer_epoch, &cred_root);
        let signature = issuer.sign(DOM_ISSUER_ROOT, &dig).map_err(UniformBlindVcError::Signing)?;
        Ok(Self { issuer_vk, issuer_epoch, cred_root, signature })
    }

    pub fn verify(&self, expected_issuer_vk: &PqVerifierKey) -> Result<(), UniformBlindVcError> {
        if self.issuer_vk != *expected_issuer_vk {
            return Err(UniformBlindVcError::IssuerMismatch);
        }
        let pk_dig = issuer_pk_digest(&self.issuer_vk);
        let dig = Self::signing_digest(&pk_dig, self.issuer_epoch, &self.cred_root);
        if !self.issuer_vk.verify(DOM_ISSUER_ROOT, &dig, &self.signature) {
            return Err(UniformBlindVcError::BadIssuerSignature);
        }
        Ok(())
    }
}

/// 14-word capability record matching Lean `PanZk.Authmesh.UniformBlindVc.CapRecVal`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct UniformCapRecord {
    pub parent: [u8; 32],
    pub holder: PartyId,
    pub offset: u64,
    pub budget: u64,
    pub expiry: u64,
    pub ops: u64,
    pub salt: [u64; 2],
}

impl UniformCapRecord {
    pub fn root(holder: PartyId, offset: u64, budget: u64, expiry: u64, ops: u64, salt: [u64; 2]) -> Self {
        Self { parent: [0u8; 32], holder, offset, budget, expiry, ops, salt }
    }

    pub fn child_of(
        parent: &Self,
        holder: PartyId,
        offset: u64,
        budget: u64,
        expiry: u64,
        ops: u64,
        salt: [u64; 2],
    ) -> Self {
        Self { parent: parent.cap_id(), holder, offset, budget, expiry, ops, salt }
    }

    pub fn words(&self) -> [u64; 14] {
        let mut w = [0u64; 14];
        w[0..4].copy_from_slice(&bytes32_to_words(&self.parent));
        w[4..8].copy_from_slice(&bytes32_to_words(&self.holder));
        w[8] = self.offset;
        w[9] = self.budget;
        w[10] = self.expiry;
        w[11] = self.ops;
        w[12..14].copy_from_slice(&self.salt);
        w
    }

    /// 1-block (`124 B`) `TurboSHAKE256` capability digest matching Lean `vcCapDigest`.
    pub fn cap_id(&self) -> [u8; 32] {
        hash32_tagged_words(VC_CAP_TAG, &self.words())
    }

    /// Checked 64-bit interval end `offset + budget < 2^64` matching Lean `addNoOverflowW`.
    #[inline]
    pub fn interval_end(&self) -> Option<u64> {
        self.offset.checked_add(self.budget)
    }

    /// Whether `offset + budget < 2^64` holds without 64-bit wraparound.
    #[inline]
    pub fn is_valid_interval(&self) -> bool {
        self.interval_end().is_some()
    }

    /// Exact 64-bit overflow-free attenuation check matching Lean `assertAttenuatesW` (`CapAttenuates`
    /// with `offset + budget < 2^64` on both parent and child).
    pub fn attenuates(&self, parent: &Self) -> bool {
        let (Some(c_end), Some(p_end)) = (self.interval_end(), parent.interval_end()) else {
            return false;
        };
        self.budget <= parent.budget
            && parent.offset <= self.offset
            && c_end <= p_end
            && self.expiry <= parent.expiry
            && (self.ops & !parent.ops) == 0
    }
}

/// 4-ary `TurboSHAKE256` capability grant registry (`UNIFORM_REG_DEPTH = 5`, `1,024` slots).
#[derive(Clone, Debug)]
pub struct UniformCapRegistry {
    roots: Vec<UniformCapRecord>,
    root_ids: BTreeSet<[u8; 32]>,
    entries: Vec<(UniformCapRecord, PartyId, bool)>,
    cap_index: BTreeMap<[u8; 32], usize>,
    tree: QuadMerkleTree,
}

impl Default for UniformCapRegistry {
    fn default() -> Self {
        Self::new()
    }
}

impl UniformCapRegistry {
    pub fn new() -> Self {
        Self {
            roots: Vec::new(),
            root_ids: BTreeSet::new(),
            entries: Vec::new(),
            cap_index: BTreeMap::new(),
            tree: QuadMerkleTree::new(UNIFORM_REG_DEPTH),
        }
    }

    pub fn try_add_root(&mut self, root: UniformCapRecord) -> Result<(), UniformBlindVcError> {
        if !root.is_valid_interval() {
            return Err(UniformBlindVcError::IntervalOverflow);
        }
        let id = root.cap_id();
        if self.cap_index.contains_key(&id) {
            return Err(UniformBlindVcError::DuplicateCapId);
        }
        if self.root_ids.insert(id) {
            self.roots.push(root);
        }
        Ok(())
    }

    pub fn add_root(&mut self, root: UniformCapRecord) {
        self.try_add_root(root).expect("root capability interval must satisfy offset + budget < 2^64");
    }

    pub fn root(&self) -> [u8; 32] {
        self.tree.root()
    }

    pub fn sign_grant(grantor: &mut TabSigner, child: &UniformCapRecord) -> Result<PqSignature, UniformBlindVcError> {
        if !child.is_valid_interval() {
            return Err(UniformBlindVcError::IntervalOverflow);
        }
        grantor.sign(DOM_CAP_GRANT, &child.cap_id()).map_err(UniformBlindVcError::Signing)
    }

    pub fn admit(
        &mut self,
        parent: &UniformCapRecord,
        child: &UniformCapRecord,
        grantor_vk: &PqVerifierKey,
        sig: &PqSignature,
    ) -> Result<usize, UniformBlindVcError> {
        if !parent.is_valid_interval() || !child.is_valid_interval() {
            return Err(UniformBlindVcError::IntervalOverflow);
        }
        let parent_ok = self.roots.contains(parent)
            || self.entries.iter().any(|(r, _, revoked)| r == parent && !revoked);
        if !parent_ok {
            return Err(UniformBlindVcError::UnknownParent);
        }
        if grantor_vk.party_id() != parent.holder {
            return Err(UniformBlindVcError::HolderMismatch);
        }
        let parent_id = parent.cap_id();
        if child.parent != parent_id {
            return Err(UniformBlindVcError::BrokenLink(0));
        }
        if !child.attenuates(parent) {
            return Err(UniformBlindVcError::NotAttenuation(0));
        }
        let child_id = child.cap_id();
        if self.cap_index.contains_key(&child_id) || self.root_ids.contains(&child_id) {
            return Err(UniformBlindVcError::DuplicateCapId);
        }
        if !grantor_vk.verify(DOM_CAP_GRANT, &child_id, sig) {
            return Err(UniformBlindVcError::BadGrantSignature);
        }
        let slot = self.entries.len();
        if slot >= self.tree.capacity() {
            return Err(UniformBlindVcError::AccumulatorFull);
        }
        let leaf = vc_reg_leaf(slot as u64, &child_id, 0);
        self.tree.set_leaf(slot, leaf)?;
        self.entries.push((*child, parent.holder, false));
        self.cap_index.insert(child_id, slot);
        Ok(slot)
    }

    fn revoke_signing_digest(
        registry_pre_root: &[u8; 32],
        slot: u64,
        cap_id: &[u8; 32],
        grantor_party_id: &PartyId,
    ) -> [u8; 32] {
        let mut msg = [0u8; 32];
        let mut buf = [0u8; 20 + 32 + 8 + 32 + 32];
        let mut off = 0usize;
        buf[off..off + DOM_CAP_REVOKE.len()].copy_from_slice(DOM_CAP_REVOKE);
        off += DOM_CAP_REVOKE.len();
        buf[off..off + 32].copy_from_slice(registry_pre_root);
        off += 32;
        buf[off..off + 8].copy_from_slice(&slot.to_le_bytes());
        off += 8;
        buf[off..off + 32].copy_from_slice(cap_id);
        off += 32;
        buf[off..off + 32].copy_from_slice(grantor_party_id);
        off += 32;
        turboshake256(&buf[..off], HASH_DOMAIN, &mut msg);
        msg
    }

    /// Sign a state-bound revocation authorization committing to
    /// `(DOM_CAP_REVOKE, registry_pre_root, slot, cap_id, grantor_party_id)`.
    pub fn sign_revoke(&self, grantor: &mut TabSigner, slot: usize) -> Result<PqSignature, UniformBlindVcError> {
        let (rec, expected_grantor, revoked) =
            self.entries.get(slot).ok_or(UniformBlindVcError::InvalidLeafIndex)?;
        if *revoked {
            return Err(UniformBlindVcError::Revoked(slot));
        }
        if grantor.party_id() != *expected_grantor {
            return Err(UniformBlindVcError::HolderMismatch);
        }
        let pre_root = self.root();
        let cap_id = rec.cap_id();
        let dig = Self::revoke_signing_digest(&pre_root, slot as u64, &cap_id, expected_grantor);
        grantor.sign(DOM_CAP_REVOKE, &dig).map_err(UniformBlindVcError::Signing)
    }

    pub fn revoke(&mut self, slot: usize, grantor_vk: &PqVerifierKey, sig: &PqSignature) -> Result<(), UniformBlindVcError> {
        let pre_root = self.root();
        let (rec, grantor, revoked) = self.entries.get_mut(slot).ok_or(UniformBlindVcError::InvalidLeafIndex)?;
        if *revoked {
            return Err(UniformBlindVcError::Revoked(slot));
        }
        let grantor_party = grantor_vk.party_id();
        if grantor_party != *grantor {
            return Err(UniformBlindVcError::HolderMismatch);
        }
        let cap_id = rec.cap_id();
        let dig = Self::revoke_signing_digest(&pre_root, slot as u64, &cap_id, grantor);
        if !grantor_vk.verify(DOM_CAP_REVOKE, &dig, sig) {
            return Err(UniformBlindVcError::BadGrantSignature);
        }
        *revoked = true;
        let leaf = vc_reg_leaf(slot as u64, &cap_id, 1);
        self.tree.set_leaf(slot, leaf)?;
        Ok(())
    }

    pub fn slot_of(&self, rec: &UniformCapRecord) -> Option<(usize, bool)> {
        let &slot = self.cap_index.get(&rec.cap_id())?;
        Some((slot, self.entries[slot].2))
    }

    pub fn path(&self, slot: usize) -> Result<Vec<QuadAuthStep>, UniformBlindVcError> {
        self.tree.path(slot)
    }
}
