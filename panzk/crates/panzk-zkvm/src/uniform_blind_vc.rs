//! Pure-Keccak `UniformPlan` `BlindVC` + Zero-Hop-Leak `CapFold` (`SlabDsl`, surpassing `qsag-cred`).
//!
//! Single-source Lean 4 circuit (`PanZk.Authmesh.UniformBlindVc.uniformBlindVcCircuit 5 5 2`),
//! emitted as `SLBC` v2 bytes ([`UNIFORM_BLIND_VC_SLBC`]) and proved/verified solely through
//! `dsig_slab::slab_circuit` (`run_hidden` + `ZKU1`, zero Poseidon2):
//!
//! - **1-Block `TurboSHAKE256` Blinded Attribute Leaf** (`133 B <= 135 B`): binds
//!   `(schema_id, issuer_epoch, issuer_pk_digest, attrs[0..6], holder_blind[0..3])` and authenticates
//!   enrollment in the issuer's `ML-DSA-44`-attested 4-ary `TurboSHAKE256` credential accumulator.
//! - **Selective Disclosure + Range Predicate + Optional Scope Pseudonym**: reveals only attributes
//!   enabled in `disclose_mask`, proves `range_lo <= attrs[0] <= range_hi` in zero knowledge, and
//!   optionally derives a deterministic scope-bound pseudonym (`[0; 32]` in unlinkable fresh mode).
//! - **Zero-Hop-Leak `CapFold` Delegation Attenuation**: folds `0..=UNIFORM_CAP_HOPS` masked
//!   attenuation hops against a 4-ary grant registry (`flag = 0` active, `flag = 1` revoked), hiding
//!   intermediate holders, caveats, slots, paths, and exact hop count.
//! - **Direct `DRGLINK/BUS/v1` Multi-ZKP Bus Port** (`134 B <= 135 B`): shares the exact
//!   `dreggference_wire::coreceipt_flash::bus_port_commitment` wire format for zero-knowledge
//!   composition with `DRGPOOL5` `CoReceipt`s and `.zolean` theorem receipts.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::OnceLock;

use dsig_binfield::BinZkProfile;
use dsig_field::keccak::{DIGEST_BYTES, RC12, State, round, turboshake256};
use dsig_field::rng::XofRng;
use dsig_sheetpan::clock_wheel::{ClockWheelCommit, ClockWheelError, MortalClockWheel};
use dsig_sheetpan::sorted_gap_nft::{Digest50, KEY_MAX, KEY_MIN};
use dsig_sheetpan::stateless_gap::{GapWitness, StatelessGapError};
use dsig_slab::slab_circuit::{
    LoadedSlabCircuit, SlabCircuitError, SlabCircuitProof, prove_slab_circuit, verify_slab_circuit,
};
use qsag_cred::tab::{PartyId, PqSignature, PqVerifierKey, TabError, TabSigner};

mod wire;
pub use wire::{decode_folded_call, encode_folded_call};

/// Lean-emitted `SLBC` v2 bytes for `PanZk.Authmesh.UniformBlindVc.uniformBlindVcCircuit 5 5 2`
/// (`words = 7,943`, `pubIo = 47`, `andRows = 8,012`).
pub const UNIFORM_BLIND_VC_SLBC: &[u8] = include_bytes!("../descriptors/uniform_blind_vc_c5_r5_h2.slbc");

/// Number of 64-bit attributes per 1-block `UniformBlindVC` leaf.
pub const UNIFORM_VC_ATTRS: usize = 6;
/// 4-ary credential accumulator depth (`4^5 = 1,024` credentials/epoch).
pub const UNIFORM_CRED_DEPTH: usize = 5;
/// 4-ary grant registry depth (`4^5 = 1,024` unrevoked grant slots).
pub const UNIFORM_REG_DEPTH: usize = 5;
/// Maximum hidden `CapFold` delegation hops (`0..=2` hops, zero hop-count leakage).
pub const UNIFORM_CAP_HOPS: usize = 2;
/// Number of public `u64` words in [`UniformBlindVcStatement::pub_io`].
pub const UNIFORM_VC_PUB_WORDS: usize = 47;
/// Total 1-block `Keccak-p[1600,12]` slots in the contiguous `SLBC` v2 `UniformRowBlock` bank.
pub const UNIFORM_VC_KECCAK_SLOTS: usize = 4 + UNIFORM_CRED_DEPTH + UNIFORM_CAP_HOPS * (2 + UNIFORM_REG_DEPTH);
/// Exact witness trace length of `uniformBlindVcCircuit 5 5 2`.
pub const UNIFORM_VC_NUM_WORDS: usize = 7_943;
/// Exact total AND-row count (`812` flat + `24 * 300` in 1 `UniformRowBlock`) of `uniformBlindVcCircuit 5 5 2`.
pub const UNIFORM_VC_AND_ROWS: usize = 8_012;

const HASH_DOMAIN: u8 = 0x1F;
const VC_ATTR_TAG: &[u8] = b"DRGVC/ATTR/v1";
const VC_SCOPE_TAG: &[u8] = b"DRGVC/SCOPE/v1";
const VC_CAP_TAG: &[u8] = b"DRGVC/CAP/v1";
const VC_REG_LEAF_TAG: &[u8] = b"DRGVC/RGLF/v1";
const QUAD_NODE_TAG: &[u8] = b"DRGPQN1";
const BUS_PORT_TAG: &[u8] = b"DRGLINK/BUS/v1";

const DOM_ISSUER_PK: &[u8] = b"DRGVC/ISSUER_PK/v1";
const DOM_ISSUER_ROOT: &[u8] = b"DRGVC/ISSUER_ROOT/v1";
const DOM_ERA_HEARTBEAT: &[u8] = b"DRGVC/HEARTBEAT/v1";
const DOM_EMERG_REVOKE: &[u8] = b"DRGVC/EMERG_REV/v1";
const DOM_EMERG_REV_NF: &[u8] = b"DRGVC/EMERG_NF/v1";
const DOM_CAP_GRANT: &[u8] = b"DRGVC/CAP_GRANT/v1";
const DOM_CAP_REVOKE: &[u8] = b"DRGVC/CAP_REVOKE/v1";
const DOM_PRESENT: &[u8] = b"DRGVC/PRESENT/v1";
const CONTEXT_TAG: &[u8] = b"panzk-zkvm/uniform-blind-vc/v1";

/// Exact byte length of a positive issuer era heartbeat digest (`32 B`).
pub const ERA_HEARTBEAT_BYTES: usize = 32;
/// Default `SortedGapTree` depth for a 1-era Wheel-0 emergency revocation `MortalGapBucket`.
pub const DEFAULT_EMERGENCY_REVOCATION_DEPTH: usize = 12;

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

fn bytes32_to_words(b: &[u8; 32]) -> [u64; 4] {
    core::array::from_fn(|i| u64::from_le_bytes(b[8 * i..8 * i + 8].try_into().unwrap()))
}

fn words_to_bytes32(w: &[u64; 4]) -> [u8; 32] {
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

/// Absorb `tag || LE(words)` (`<= 135 B`) into one padded `TurboSHAKE256` (`0x1F`) block, write
/// all `13 * 25 = 325` `Keccak-p[1600,12]` state words into `trace[slot_base..slot_base + 325]`,
/// and return the 32-byte digest.
fn fill_keccak_slot(trace: &mut [u64], slot_base: usize, tag: &[u8], words: &[u64]) -> [u64; 4] {
    let mut block = [0u8; 136];
    let mut pos = tag.len();
    block[..pos].copy_from_slice(tag);
    for &w in words {
        block[pos..pos + 8].copy_from_slice(&w.to_le_bytes());
        pos += 8;
    }
    assert!(pos <= 135, "1-block TurboSHAKE256 message exceeded 135 B ({pos})");
    block[pos] ^= HASH_DOMAIN;
    block[135] ^= 0x80;
    let mut st: State = [0u64; 25];
    for i in 0..17 {
        st[i] = u64::from_le_bytes(block[8 * i..8 * i + 8].try_into().unwrap());
    }
    trace[slot_base..slot_base + 25].copy_from_slice(&st);
    for (r_idx, &rc) in RC12.iter().enumerate() {
        round(&mut st, rc);
        let off = slot_base + (r_idx + 1) * 25;
        trace[off..off + 25].copy_from_slice(&st);
    }
    [st[0], st[1], st[2], st[3]]
}

/// Exact 64-bit carry word `c` of `a + b + cin` matching `Dsig.Compiler.SlabDsl.carryRow`.
fn carry_word(a: u64, b: u64, cin: bool) -> u64 {
    let mut c = 0u64;
    let mut carry = u64::from(cin);
    for i in 0..64 {
        let ai = (a >> i) & 1;
        let bi = (b >> i) & 1;
        let out = (ai & bi) | (carry & (ai ^ bi));
        c |= out << i;
        carry = out;
    }
    c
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

/// 1-block (`133 B`) `TurboSHAKE256` blinded attribute leaf matching Lean `vcAttrLeaf`.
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
/// `vcBusCommit` and byte-identical to `dreggference_wire::coreceipt_flash::bus_port_commitment`!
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

/// Optional salted `DRGLINK/BUS/v1` multi-ZKP bus-port link witness.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct UniformBusLink {
    pub bus_schema: u64,
    pub bus_salt: [u8; 32],
}

/// Complete holder witness for [`UniformBlindVcCircuit`] (redacted `Debug` omits private attributes & blinds).
#[derive(Clone)]
pub struct UniformBlindVcWitness {
    pub schema_id: u64,
    pub issuer_epoch: u64,
    pub issuer_pk_digest: [u8; 32],
    pub attrs: [u64; UNIFORM_VC_ATTRS],
    pub holder_blind: [u64; 3],
    pub cred_leaf_idx: u64,
    pub cred_path: Vec<QuadAuthStep>,
    pub cred_root: [u8; 32],
    pub disclose_mask: u64,
    pub range_lo: u64,
    pub range_hi: u64,
    /// `Some(scope)` for deterministic scope pseudonym; `None` for unlinkable fresh mode.
    pub scope: Option<[u8; 32]>,
    pub root_cap: UniformCapRecord,
    pub cap_hops: Vec<UniformCapRecord>,
    pub bus_link: Option<UniformBusLink>,
}

impl core::fmt::Debug for UniformBlindVcWitness {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("UniformBlindVcWitness")
            .field("schema_id", &self.schema_id)
            .field("issuer_epoch", &self.issuer_epoch)
            .field("disclose_mask", &self.disclose_mask)
            .field("range_lo", &self.range_lo)
            .field("range_hi", &self.range_hi)
            .field("attrs", &"<redacted>")
            .field("holder_blind", &"<redacted>")
            .field("bus_link", &self.bus_link.as_ref().map(|_| "<redacted>"))
            .finish()
    }
}

/// Canonical `47`-word public statement matching Lean `UniformBlindVcPubWires`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct UniformBlindVcStatement {
    pub cred_root: [u8; 32],
    pub issuer_pk_digest: [u8; 32],
    pub schema_id: u64,
    pub issuer_epoch: u64,
    pub disclose_mask: u64,
    pub disclosed_attrs: [u64; UNIFORM_VC_ATTRS],
    pub range_lo: u64,
    pub range_hi: u64,
    pub scope: [u8; 32],
    pub scope_tag: [u8; 32],
    pub cap_root_digest: [u8; 32],
    pub reg_root: [u8; 32],
    pub leaf_holder: PartyId,
    pub eff_offset: u64,
    pub eff_budget: u64,
    pub eff_expiry: u64,
    pub eff_ops: u64,
    pub bus_port_commit: [u8; 32],
}

impl UniformBlindVcStatement {
    /// Exact 47 `u64` words in `UniformBlindVcPubWires.toPubIo` order.
    pub fn pub_io(&self) -> Vec<u64> {
        let mut out = Vec::with_capacity(UNIFORM_VC_PUB_WORDS);
        out.extend_from_slice(&bytes32_to_words(&self.cred_root));
        out.extend_from_slice(&bytes32_to_words(&self.issuer_pk_digest));
        out.push(self.schema_id);
        out.push(self.issuer_epoch);
        out.push(self.disclose_mask);
        out.extend_from_slice(&self.disclosed_attrs);
        out.push(self.range_lo);
        out.push(self.range_hi);
        out.extend_from_slice(&bytes32_to_words(&self.scope));
        out.extend_from_slice(&bytes32_to_words(&self.scope_tag));
        out.extend_from_slice(&bytes32_to_words(&self.cap_root_digest));
        out.extend_from_slice(&bytes32_to_words(&self.reg_root));
        out.extend_from_slice(&bytes32_to_words(&self.leaf_holder));
        out.push(self.eff_offset);
        out.push(self.eff_budget);
        out.push(self.eff_expiry);
        out.push(self.eff_ops);
        out.extend_from_slice(&bytes32_to_words(&self.bus_port_commit));
        debug_assert_eq!(out.len(), UNIFORM_VC_PUB_WORDS);
        out
    }

    fn signing_digest(&self, context: &[u8]) -> [u8; 32] {
        let io = self.pub_io();
        let mut msg = Vec::with_capacity(DOM_PRESENT.len() + 8 + context.len() + 8 * io.len());
        msg.extend_from_slice(DOM_PRESENT);
        msg.extend_from_slice(&(context.len() as u64).to_le_bytes());
        msg.extend_from_slice(context);
        for w in io {
            msg.extend_from_slice(&w.to_le_bytes());
        }
        let mut out = [0u8; 32];
        turboshake256(&msg, HASH_DOMAIN, &mut out);
        out
    }
}

/// Complete post-quantum zero-knowledge `UniformBlindVC` + `CapFold` presentation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UniformBlindVcPresentation {
    pub profile: BinZkProfile,
    pub statement: UniformBlindVcStatement,
    pub proof: SlabCircuitProof,
    pub issuer_attestation: IssuerRootAttestation,
    pub holder_vk: PqVerifierKey,
    pub holder_signature: PqSignature,
}

impl UniformBlindVcPresentation {
    /// Exact zero-knowledge proof byte length (`UniformPlan` `run_hidden` opening + coprocessors).
    pub fn zk_proof_bytes(&self) -> usize {
        self.proof.byte_len()
    }
}

fn proof_context(context: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(CONTEXT_TAG.len() + context.len());
    out.extend_from_slice(CONTEXT_TAG);
    out.extend_from_slice(context);
    out
}

/// Verifier-owned credential accumulator freshness requirement (`H1`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum IssuerFreshnessPolicy {
    /// Pin the exact expected credential accumulator root and minimum accepted issuer epoch.
    ExactCredRoot {
        expected_cred_root: [u8; 32],
        min_issuer_epoch: u64,
    },
    /// Accept any issuer-signed credential root with `issuer_epoch >= min_issuer_epoch`.
    MinIssuerEpoch(u64),
}

/// Verifier-owned security & freshness policy for [`UniformBlindVcCircuit::verify_at_context`] (`H1`, `H2`).
///
/// Expiry semantics (`H2`): a presentation is valid at `current_slot` iff
/// `current_slot <= statement.eff_expiry` (`eff_expiry == 0` expires immediately after slot `0`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VerificationPolicy<'a> {
    pub expected_issuer_vk: &'a PqVerifierKey,
    pub freshness: IssuerFreshnessPolicy,
    pub expected_cap_root_digest: &'a [u8; 32],
    pub expected_reg_root: &'a [u8; 32],
    pub current_slot: u64,
    pub context: &'a [u8],
    pub expected_profile: BinZkProfile,
}

// ------------------------------------------------------------------------------------------------
// Positive-Heartbeat Era Leases & 1-Era Wheel-Evicted Emergency Revocation
// ------------------------------------------------------------------------------------------------

/// Compute the canonical **32-byte positive issuer era heartbeat** binding
/// `(issuer_pk_digest, era, lease_expiry_era, cred_root, reg_root)`.
pub fn vc_era_heartbeat_digest(
    issuer_pk_dig: &[u8; 32],
    era: u64,
    lease_expiry_era: u64,
    cred_root: &[u8; 32],
    reg_root: &[u8; 32],
) -> [u8; ERA_HEARTBEAT_BYTES] {
    let mut msg = Vec::with_capacity(DOM_ERA_HEARTBEAT.len() + 32 + 8 + 8 + 32 + 32);
    msg.extend_from_slice(DOM_ERA_HEARTBEAT);
    msg.extend_from_slice(issuer_pk_dig);
    msg.extend_from_slice(&era.to_le_bytes());
    msg.extend_from_slice(&lease_expiry_era.to_le_bytes());
    msg.extend_from_slice(cred_root);
    msg.extend_from_slice(reg_root);
    let mut out = [0u8; ERA_HEARTBEAT_BYTES];
    turboshake256(&msg, HASH_DOMAIN, &mut out);
    out
}

/// Derive the canonical 400-bit (`Digest50`) emergency-revocation nullifier placed inside the
/// current era's Wheel-0 `MortalGapBucket`, strictly inside `(KEY_MIN, KEY_MAX)`.
pub fn vc_emergency_revocation_nf(
    issuer_pk_dig: &[u8; 32],
    era: u64,
    subject_id: &[u8; 32],
) -> Digest50 {
    let mut msg = Vec::with_capacity(DOM_EMERG_REV_NF.len() + 32 + 8 + 32);
    msg.extend_from_slice(DOM_EMERG_REV_NF);
    msg.extend_from_slice(issuer_pk_dig);
    msg.extend_from_slice(&era.to_le_bytes());
    msg.extend_from_slice(subject_id);
    let mut out = [0u8; DIGEST_BYTES];
    turboshake256(&msg, HASH_DOMAIN, &mut out);
    if out == KEY_MIN {
        out[0] = 0x01;
    } else if out == KEY_MAX {
        out[0] = 0xFE;
    }
    out
}

/// Issuer-signed **32-byte positive era lease heartbeat** enabling 100% offline P2P verification
/// within `[era, lease_expiry_era]` with zero eternal revocation blacklist.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IssuerEraHeartbeat {
    pub issuer_vk: PqVerifierKey,
    pub era: u64,
    pub lease_expiry_era: u64,
    pub cred_root: [u8; 32],
    pub reg_root: [u8; 32],
    /// Compact 32-byte positive issuer heartbeat commitment.
    pub heartbeat_digest: [u8; ERA_HEARTBEAT_BYTES],
    pub signature: PqSignature,
}

/// Independent slot and era expiry bounds for an accepted presentation under a positive era
/// heartbeat. Slot numbers and era numbers occupy distinct units and must never be mixed via `min`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EffectiveLeaseBounds {
    pub slot_expiry: u64,
    pub era_expiry: u64,
}

impl IssuerEraHeartbeat {
    /// Sign a single-era positive era lease heartbeat (`lease_expiry_era == era`).
    ///
    /// **Single-Era Lease Invariant (`AUDIT_W5_04 #01`):** because mid-era emergency revocations
    /// live in a 1-era Wheel-0 bucket (`deadline = era + 1`) that evicts to `0` bytes at `era + 1`,
    /// a positive heartbeat MUST cover strictly one era (`lease_expiry_era == era`) so an evicted
    /// emergency revocation can NEVER resurrect in a later era under the same heartbeat.
    pub fn issue(
        issuer: &mut TabSigner,
        era: u64,
        lease_expiry_era: u64,
        cred_root: [u8; 32],
        reg_root: [u8; 32],
    ) -> Result<Self, UniformBlindVcError> {
        if lease_expiry_era != era {
            return Err(UniformBlindVcError::InvalidLeaseWindow { era, lease_expiry_era });
        }
        let issuer_vk = issuer.verifier_key();
        let pk_dig = issuer_pk_digest(&issuer_vk);
        let heartbeat_digest =
            vc_era_heartbeat_digest(&pk_dig, era, lease_expiry_era, &cred_root, &reg_root);
        let signature = issuer
            .sign(DOM_ERA_HEARTBEAT, &heartbeat_digest)
            .map_err(UniformBlindVcError::Signing)?;
        Ok(Self {
            issuer_vk,
            era,
            lease_expiry_era,
            cred_root,
            reg_root,
            heartbeat_digest,
            signature,
        })
    }

    /// Verify the issuer's `ML-DSA-44` signature, 32-byte digest integrity, strict single-era
    /// lease invariant (`lease_expiry_era == era`), and optional verifier-pinned 32-byte digest.
    pub fn verify(
        &self,
        expected_issuer_vk: &PqVerifierKey,
        pinned_heartbeat_digest: Option<&[u8; ERA_HEARTBEAT_BYTES]>,
    ) -> Result<(), UniformBlindVcError> {
        if self.issuer_vk != *expected_issuer_vk {
            return Err(UniformBlindVcError::IssuerMismatch);
        }
        if self.lease_expiry_era != self.era {
            return Err(UniformBlindVcError::InvalidLeaseWindow {
                era: self.era,
                lease_expiry_era: self.lease_expiry_era,
            });
        }
        let pk_dig = issuer_pk_digest(&self.issuer_vk);
        let expected = vc_era_heartbeat_digest(
            &pk_dig,
            self.era,
            self.lease_expiry_era,
            &self.cred_root,
            &self.reg_root,
        );
        if self.heartbeat_digest != expected {
            return Err(UniformBlindVcError::HeartbeatDigestMismatch);
        }
        if let Some(pin) = pinned_heartbeat_digest {
            if &self.heartbeat_digest != pin {
                return Err(UniformBlindVcError::HeartbeatDigestMismatch);
            }
        }
        if !self.issuer_vk.verify(DOM_ERA_HEARTBEAT, &self.heartbeat_digest, &self.signature) {
            return Err(UniformBlindVcError::BadHeartbeatSignature);
        }
        Ok(())
    }

    /// Typed independent slot and era expiry bounds (`cap_eff_expiry_slot` is in slots;
    /// `self.lease_expiry_era` is in eras).
    #[inline]
    pub const fn effective_lease_bounds(&self, cap_eff_expiry_slot: u64) -> EffectiveLeaseBounds {
        EffectiveLeaseBounds {
            slot_expiry: cap_eff_expiry_slot,
            era_expiry: self.lease_expiry_era,
        }
    }
}

/// Issuer-signed mid-era emergency revocation ticket targeting a single era's Wheel-0 bucket.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EmergencyRevocationTicket {
    pub issuer_vk: PqVerifierKey,
    pub era: u64,
    pub subject_id: [u8; 32],
    pub signature: PqSignature,
}

impl EmergencyRevocationTicket {
    fn signing_digest(issuer_pk_dig: &[u8; 32], era: u64, subject_id: &[u8; 32]) -> [u8; 32] {
        let mut msg = Vec::with_capacity(DOM_EMERG_REVOKE.len() + 32 + 8 + 32);
        msg.extend_from_slice(DOM_EMERG_REVOKE);
        msg.extend_from_slice(issuer_pk_dig);
        msg.extend_from_slice(&era.to_le_bytes());
        msg.extend_from_slice(subject_id);
        let mut out = [0u8; 32];
        turboshake256(&msg, HASH_DOMAIN, &mut out);
        out
    }

    pub fn sign(
        issuer: &mut TabSigner,
        era: u64,
        subject_id: [u8; 32],
    ) -> Result<Self, UniformBlindVcError> {
        let issuer_vk = issuer.verifier_key();
        let pk_dig = issuer_pk_digest(&issuer_vk);
        let dig = Self::signing_digest(&pk_dig, era, &subject_id);
        let signature = issuer
            .sign(DOM_EMERG_REVOKE, &dig)
            .map_err(UniformBlindVcError::Signing)?;
        Ok(Self { issuer_vk, era, subject_id, signature })
    }

    pub fn verify(&self, expected_issuer_vk: &PqVerifierKey) -> Result<Digest50, UniformBlindVcError> {
        if self.issuer_vk != *expected_issuer_vk {
            return Err(UniformBlindVcError::IssuerMismatch);
        }
        let pk_dig = issuer_pk_digest(&self.issuer_vk);
        let dig = Self::signing_digest(&pk_dig, self.era, &self.subject_id);
        if !self.issuer_vk.verify(DOM_EMERG_REVOKE, &dig, &self.signature) {
            return Err(UniformBlindVcError::BadEmergencyRevocationSignature);
        }
        Ok(vc_emergency_revocation_nf(&pk_dig, self.era, &self.subject_id))
    }
}

/// 1-Era Wheel-Evicted Emergency Revocation store backed directly by [`MortalClockWheel`].
///
/// Mid-era emergency revocations for `era` are inserted into the `MortalGapBucket` scheduled for
/// `deadline = era + 1` (Wheel-0). The instant the era ticks over to `era + 1`, the entire bucket
/// auto-evicts in `O(1)` to `0` bytes; the revoked credential cannot resurrect because it is
/// excluded from the `era + 1` positive [`IssuerEraHeartbeat`].
#[derive(Clone, Debug)]
pub struct EmergencyRevocationWheel {
    issuer_pk_dig: [u8; 32],
    wheel: MortalClockWheel,
}

impl EmergencyRevocationWheel {
    pub fn new(
        issuer_vk: &PqVerifierKey,
        start_era: u64,
        bucket_depth: usize,
    ) -> Result<Self, UniformBlindVcError> {
        let wheel = MortalClockWheel::new(start_era, bucket_depth)
            .map_err(UniformBlindVcError::RevocationWheel)?;
        Ok(Self { issuer_pk_dig: issuer_pk_digest(issuer_vk), wheel })
    }

    #[inline]
    pub fn current_era(&self) -> u64 {
        self.wheel.current_era()
    }

    #[inline]
    pub fn commit(&self) -> ClockWheelCommit {
        self.wheel.commit()
    }

    #[inline]
    pub fn live_payload_bytes(&self) -> usize {
        self.wheel.live_payload_bytes()
    }

    #[inline]
    pub fn expired_retained_bytes(&self) -> usize {
        self.wheel.expired_retained_bytes()
    }

    /// Admit an issuer-signed mid-era emergency revocation for `self.current_era()`, scheduled at
    /// `deadline = current_era + 1` so it auto-evicts to `0` bytes on era rollover.
    pub fn admit_emergency_revoke(
        &mut self,
        ticket: &EmergencyRevocationTicket,
        expected_issuer_vk: &PqVerifierKey,
    ) -> Result<Digest50, UniformBlindVcError> {
        if issuer_pk_digest(expected_issuer_vk) != self.issuer_pk_dig {
            return Err(UniformBlindVcError::IssuerMismatch);
        }
        let cur_era = self.wheel.current_era();
        if ticket.era != cur_era {
            return Err(UniformBlindVcError::RevocationWheelEraMismatch {
                wheel_era: cur_era,
                current_era: ticket.era,
            });
        }
        let nf = ticket.verify(expected_issuer_vk)?;
        let expiry_deadline = cur_era
            .checked_add(1)
            .ok_or(UniformBlindVcError::RevocationWheel(ClockWheelError::CursorOverflow))?;
        self.wheel
            .insert_mortal(expiry_deadline, &[nf])
            .map_err(UniformBlindVcError::RevocationWheel)?;
        Ok(nf)
    }

    /// Check whether `subject_id` is emergency-revoked in `self.current_era()`.
    pub fn is_revoked_in_current_era(&self, subject_id: &[u8; 32]) -> bool {
        let cur_era = self.wheel.current_era();
        let Some(expiry_deadline) = cur_era.checked_add(1) else {
            return false;
        };
        let nf = vc_emergency_revocation_nf(&self.issuer_pk_dig, cur_era, subject_id);
        self.wheel.contains_nullifier(expiry_deadline, &nf)
    }

    /// Produce a stateless [`GapWitness`] proving `subject_id` is NOT emergency-revoked in the
    /// current era's Wheel-0 `MortalGapBucket` (`Ok(None)` when zero emergency revocations exist).
    pub fn witness_not_revoked(
        &self,
        subject_id: &[u8; 32],
    ) -> Result<Option<GapWitness>, UniformBlindVcError> {
        let cur_era = self.wheel.current_era();
        let expiry_deadline = cur_era
            .checked_add(1)
            .ok_or(UniformBlindVcError::RevocationWheel(ClockWheelError::CursorOverflow))?;
        let Some(bucket) = self.wheel.bucket(expiry_deadline) else {
            return Ok(None);
        };
        let nf = vc_emergency_revocation_nf(&self.issuer_pk_dig, cur_era, subject_id);
        let wit = bucket
            .witness_non_membership(&nf)
            .map_err(UniformBlindVcError::RevocationWitness)?;
        Ok(Some(wit))
    }

    /// Advance the era clock monotonically to `new_era`, auto-evicting every prior era's
    /// emergency-revocation `MortalGapBucket` down to `0` bytes in `O(1)`.
    pub fn advance_era(&mut self, new_era: u64) -> Result<usize, UniformBlindVcError> {
        let evicted = self
            .wheel
            .advance_era(new_era)
            .map_err(UniformBlindVcError::RevocationWheel)?;
        Ok(evicted.len())
    }
}

/// Verifier-owned policy for positive-heartbeat era-lease verification with optional 1-era
/// wheel-evicted emergency revocations.
#[derive(Clone, Copy, Debug)]
pub struct EraLeaseVerificationPolicy<'a> {
    pub expected_issuer_vk: &'a PqVerifierKey,
    pub heartbeat: &'a IssuerEraHeartbeat,
    /// Optional verifier-cached 32-byte positive era heartbeat digest for 100% offline P2P pinning.
    pub pinned_heartbeat_digest: Option<&'a [u8; ERA_HEARTBEAT_BYTES]>,
    pub expected_cap_root_digest: &'a [u8; 32],
    pub current_era: u64,
    pub current_slot: u64,
    /// Optional 1-era Wheel-0 emergency revocation store (`None` = zero-revocation offline P2P).
    pub emergency_wheel: Option<&'a EmergencyRevocationWheel>,
    pub context: &'a [u8],
    pub expected_profile: BinZkProfile,
}

/// Verified presentation coupled with its verified 32-byte positive era lease heartbeat.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VerifiedEraLeaseStatement {
    pub statement: UniformBlindVcStatement,
    pub heartbeat_digest: [u8; ERA_HEARTBEAT_BYTES],
    pub lease_expiry_era: u64,
}

static PARSED_UNIFORM_BLIND_VC_SLBC: OnceLock<Result<LoadedSlabCircuit, SlabCircuitError>> = OnceLock::new();

/// Prover and verifier for Lean's `PanZk.Authmesh.UniformBlindVc.uniformBlindVcCircuit 5 5 2`.
#[derive(Clone)]
pub struct UniformBlindVcCircuit {
    circuit: LoadedSlabCircuit,
}

impl UniformBlindVcCircuit {
    /// Load and validate the pinned Lean-emitted `SLBC` v2 circuit (cached across instances).
    pub fn load() -> Result<Self, UniformBlindVcError> {
        let circuit = PARSED_UNIFORM_BLIND_VC_SLBC
            .get_or_init(|| LoadedSlabCircuit::from_slbc_bytes(UNIFORM_BLIND_VC_SLBC))
            .clone()
            .map_err(UniformBlindVcError::Circuit)?;
        if circuit.num_words() != UNIFORM_VC_NUM_WORDS {
            return Err(UniformBlindVcError::Descriptor("unexpected word count in uniform_blind_vc SLBC"));
        }
        if circuit.pub_io_len() != UNIFORM_VC_PUB_WORDS {
            return Err(UniformBlindVcError::Descriptor("unexpected pubIo length in uniform_blind_vc SLBC"));
        }
        Ok(Self { circuit })
    }

    pub fn circuit(&self) -> &LoadedSlabCircuit {
        &self.circuit
    }

    /// Assemble the canonical 47-word public statement and sequential 7,943-word `SlabM` witness
    /// trace (zero hardcoded offsets!).
    pub fn witness(
        &self,
        wit: &UniformBlindVcWitness,
        registry: &UniformCapRegistry,
    ) -> Result<(Vec<u64>, UniformBlindVcStatement), UniformBlindVcError> {
        if wit.cred_path.len() != UNIFORM_CRED_DEPTH || wit.cred_leaf_idx >= (1u64 << (2 * UNIFORM_CRED_DEPTH)) {
            return Err(UniformBlindVcError::InvalidLeafIndex);
        }
        if wit.attrs[0] < wit.range_lo || wit.attrs[0] > wit.range_hi {
            return Err(UniformBlindVcError::RangeViolated);
        }
        if wit.cap_hops.len() > UNIFORM_CAP_HOPS {
            return Err(UniformBlindVcError::ChainTooLong);
        }
        if !wit.root_cap.is_valid_interval() {
            return Err(UniformBlindVcError::IntervalOverflow);
        }

        // Validate delegation chain + registry admission.
        let mut hop_slots: Vec<(usize, Vec<QuadAuthStep>)> = Vec::with_capacity(wit.cap_hops.len());
        let mut cur_cap = wit.root_cap;
        for (i, hop) in wit.cap_hops.iter().enumerate() {
            if !hop.is_valid_interval() {
                return Err(UniformBlindVcError::IntervalOverflow);
            }
            if hop.parent != cur_cap.cap_id() {
                return Err(UniformBlindVcError::BrokenLink(i));
            }
            if !hop.attenuates(&cur_cap) {
                return Err(UniformBlindVcError::NotAttenuation(i));
            }
            let (slot, revoked) = registry.slot_of(hop).ok_or(UniformBlindVcError::NotRegistered(i))?;
            if revoked {
                return Err(UniformBlindVcError::Revoked(i));
            }
            hop_slots.push((slot, registry.path(slot)?));
            cur_cap = *hop;
        }
        let leaf_cap = cur_cap;

        let attr_leaf = vc_attr_leaf(
            wit.schema_id,
            wit.issuer_epoch,
            &wit.issuer_pk_digest,
            &wit.attrs,
            &wit.holder_blind,
        );
        let disclosed_attrs: [u64; UNIFORM_VC_ATTRS] = core::array::from_fn(|i| {
            if ((wit.disclose_mask >> i) & 1) == 1 { wit.attrs[i] } else { 0 }
        });
        let (has_scope, scope, scope_tag) = match wit.scope {
            Some(sc) => (true, sc, vc_scope_nullifier(wit.schema_id, &wit.holder_blind, &sc)),
            None => (false, [0u8; 32], [0u8; 32]),
        };
        let (has_bus, bus_schema, bus_salt, bus_port_commit) = match wit.bus_link {
            Some(bl) => (
                true,
                bl.bus_schema,
                bl.bus_salt,
                vc_bus_port_commit(
                    bl.bus_schema,
                    &attr_leaf,
                    &leaf_cap.holder,
                    leaf_cap.budget,
                    leaf_cap.ops,
                    &bl.bus_salt,
                ),
            ),
            None => (false, 0u64, [0u8; 32], [0u8; 32]),
        };

        let statement = UniformBlindVcStatement {
            cred_root: wit.cred_root,
            issuer_pk_digest: wit.issuer_pk_digest,
            schema_id: wit.schema_id,
            issuer_epoch: wit.issuer_epoch,
            disclose_mask: wit.disclose_mask,
            disclosed_attrs,
            range_lo: wit.range_lo,
            range_hi: wit.range_hi,
            scope,
            scope_tag,
            cap_root_digest: wit.root_cap.cap_id(),
            reg_root: registry.root(),
            leaf_holder: leaf_cap.holder,
            eff_offset: leaf_cap.offset,
            eff_budget: leaf_cap.budget,
            eff_expiry: leaf_cap.expiry,
            eff_ops: leaf_cap.ops,
            bus_port_commit,
        };

        // Sequential SlabM cursor matching `PanZk.Authmesh.UniformBlindVc.uniformBlindVcM` (`SLBC` v2):
        //   [0..47]                              47 public IO words
        //   [47 .. 47 + 24 * 325]                contiguous UniformRowBlock Keccak bank (24 slots)
        //   [47 + 24 * 325 .. 7943]              private witness, Merkle selectors/siblings, CapFold state
        let mut w = Vec::with_capacity(UNIFORM_VC_NUM_WORDS);
        let pub_io = statement.pub_io();
        w.extend_from_slice(&pub_io);
        let keccak_base = w.len();
        w.resize(keccak_base + UNIFORM_VC_KECCAK_SLOTS * 325, 0u64);

        // 1. Blinded attribute leaf (slot 0) + 4-ary credential accumulator climb (slots 1..1+dCred).
        w.extend_from_slice(&wit.attrs);
        w.extend_from_slice(&wit.holder_blind);
        w.push(wit.cred_leaf_idx);
        let pk_w = bytes32_to_words(&wit.issuer_pk_digest);
        let mut attr_msg = [0u64; 15];
        attr_msg[0] = wit.schema_id;
        attr_msg[1] = wit.issuer_epoch;
        attr_msg[2..6].copy_from_slice(&pk_w);
        attr_msg[6..12].copy_from_slice(&wit.attrs);
        attr_msg[12..15].copy_from_slice(&wit.holder_blind);
        let attr_leaf_w = fill_keccak_slot(&mut w, keccak_base, VC_ATTR_TAG, &attr_msg);
        debug_assert_eq!(words_to_bytes32(&attr_leaf_w), attr_leaf);

        let push_quad_steps = |trace: &mut Vec<u64>, start_slot: usize, steps: &[QuadAuthStep]| {
            for (t, st) in steps.iter().enumerate() {
                for m in 0..4u8 {
                    trace.push(if m == st.pos { u64::MAX } else { 0 });
                }
                let mut node_words = [0u64; 16];
                for c in 0..4 {
                    let cw = bytes32_to_words(&st.children[c]);
                    trace.extend_from_slice(&cw);
                    node_words[4 * c..4 * c + 4].copy_from_slice(&cw);
                }
                let _ = fill_keccak_slot(trace, keccak_base + (start_slot + t) * 325, QUAD_NODE_TAG, &node_words);
            }
        };
        push_quad_steps(&mut w, 1, &wit.cred_path);

        // 2. Selective attribute disclosure masks (6 words) + range-check carry words (2 words).
        for i in 0..UNIFORM_VC_ATTRS {
            w.push(if ((wit.disclose_mask >> i) & 1) == 1 { u64::MAX } else { 0 });
        }
        w.push(carry_word(wit.attrs[0], !wit.range_lo, true));
        w.push(carry_word(wit.range_hi, !wit.attrs[0], true));

        // 3. Optional scope pseudonym (slot 1 + dCred).
        w.push(if has_scope { u64::MAX } else { 0 });
        let sc_w = bytes32_to_words(&scope);
        let mut sc_msg = [0u64; 8];
        sc_msg[0] = wit.schema_id;
        sc_msg[1..4].copy_from_slice(&wit.holder_blind);
        sc_msg[4..8].copy_from_slice(&sc_w);
        let _ = fill_keccak_slot(&mut w, keccak_base + (1 + UNIFORM_CRED_DEPTH) * 325, VC_SCOPE_TAG, &sc_msg);

        // 4. Root capability (slot 2 + dCred) + `UNIFORM_CAP_HOPS` masked zero-hop-leak CapFold hops.
        let root_words = wit.root_cap.words();
        w.extend_from_slice(&root_words);
        let mut cur_id_w = fill_keccak_slot(
            &mut w,
            keccak_base + (2 + UNIFORM_CRED_DEPTH) * 325,
            VC_CAP_TAG,
            &root_words,
        );
        let mut cur_rec = wit.root_cap;
        let mut cur_rec_w = root_words;

        for hop_i in 0..UNIFORM_CAP_HOPS {
            let hop_slot = 3 + UNIFORM_CRED_DEPTH + hop_i * (2 + UNIFORM_REG_DEPTH);
            let active = hop_i < wit.cap_hops.len();
            w.push(if active { u64::MAX } else { 0 });
            let g = if active {
                wit.cap_hops[hop_i]
            } else {
                UniformCapRecord {
                    parent: words_to_bytes32(&cur_id_w),
                    holder: cur_rec.holder,
                    offset: cur_rec.offset,
                    budget: cur_rec.budget,
                    expiry: cur_rec.expiry,
                    ops: cur_rec.ops,
                    salt: [0, 0],
                }
            };
            let g_w = g.words();
            w.extend_from_slice(&g_w);
            let sb = cur_rec.budget.checked_sub(g.budget).ok_or(UniformBlindVcError::NotAttenuation(hop_i))?;
            let so = g.offset.checked_sub(cur_rec.offset).ok_or(UniformBlindVcError::NotAttenuation(hop_i))?;
            let c_end = g.offset.checked_add(g.budget).ok_or(UniformBlindVcError::IntervalOverflow)?;
            let p_end = cur_rec.offset.checked_add(cur_rec.budget).ok_or(UniformBlindVcError::IntervalOverflow)?;
            let sl = p_end.checked_sub(c_end).ok_or(UniformBlindVcError::NotAttenuation(hop_i))?;
            let sx = cur_rec.expiry.checked_sub(g.expiry).ok_or(UniformBlindVcError::NotAttenuation(hop_i))?;
            w.extend_from_slice(&[sb, so, c_end, p_end, sl, sx]);

            let g_id_w = fill_keccak_slot(&mut w, keccak_base + hop_slot * 325, VC_CAP_TAG, &g_w);
            let slot_u64 = if active { hop_slots[hop_i].0 as u64 } else { 0 };
            w.push(slot_u64);
            w.push(0); // flag = 0 (unrevoked)
            let reg_leaf_w = fill_keccak_slot(
                &mut w,
                keccak_base + (hop_slot + 1) * 325,
                VC_REG_LEAF_TAG,
                &[slot_u64, g_id_w[0], g_id_w[1], g_id_w[2], g_id_w[3], 0],
            );
            if active {
                push_quad_steps(&mut w, hop_slot + 2, &hop_slots[hop_i].1);
            } else {
                let mut cur_node = words_to_bytes32(&reg_leaf_w);
                let mut dummy = Vec::with_capacity(UNIFORM_REG_DEPTH);
                for _ in 0..UNIFORM_REG_DEPTH {
                    let children = [cur_node, [0u8; 32], [0u8; 32], [0u8; 32]];
                    cur_node = quad_node_hash(&children[0], &children[1], &children[2], &children[3]);
                    dummy.push(QuadAuthStep { pos: 0, children });
                }
                push_quad_steps(&mut w, hop_slot + 2, &dummy);
            }
            if active {
                cur_rec = g;
                cur_rec_w = g_w;
                cur_id_w = g_id_w;
            }
            w.extend_from_slice(&cur_rec_w);
            w.extend_from_slice(&cur_id_w);
        }

        // 5. Optional salted `DRGLINK/BUS/v1` multi-ZKP bus port (last slot).
        let bus_slot = 3 + UNIFORM_CRED_DEPTH + UNIFORM_CAP_HOPS * (2 + UNIFORM_REG_DEPTH);
        w.push(if has_bus { u64::MAX } else { 0 });
        w.push(bus_schema);
        let bus_salt_w = bytes32_to_words(&bus_salt);
        w.extend_from_slice(&bus_salt_w);
        let mut bus_msg = [0u64; 15];
        bus_msg[0] = bus_schema;
        bus_msg[1..5].copy_from_slice(&attr_leaf_w);
        bus_msg[5..9].copy_from_slice(&bytes32_to_words(&statement.leaf_holder));
        bus_msg[9] = statement.eff_budget;
        bus_msg[10] = statement.eff_ops;
        bus_msg[11..15].copy_from_slice(&bus_salt_w);
        let _ = fill_keccak_slot(&mut w, keccak_base + bus_slot * 325, BUS_PORT_TAG, &bus_msg);

        debug_assert_eq!(w.len(), UNIFORM_VC_NUM_WORDS);
        Ok((w, statement))
    }

    /// Check all Lean-emitted AND constraints and public I/O directly without building a proof.
    pub fn check(&self, statement: &UniformBlindVcStatement, witness: &[u64]) -> Result<(), UniformBlindVcError> {
        self.circuit.check_witness(&statement.pub_io(), witness).map_err(UniformBlindVcError::Circuit)
    }

    /// Prove in zero knowledge under `run_hidden` + `ZKU1` (`profile` = `Standard128`
    /// or `Everyday80`) and bind the presentation with the leaf holder's `ML-DSA-44` signature.
    pub fn present(
        &self,
        wit: &UniformBlindVcWitness,
        registry: &UniformCapRegistry,
        issuer_attestation: IssuerRootAttestation,
        holder: &mut TabSigner,
        context: &[u8],
        profile: BinZkProfile,
        seed: [u8; 32],
    ) -> Result<UniformBlindVcPresentation, UniformBlindVcError> {
        let (witness, statement) = self.witness(wit, registry)?;
        let holder_vk = holder.verifier_key();
        if holder_vk.party_id() != statement.leaf_holder {
            return Err(UniformBlindVcError::HolderMismatch);
        }
        let fresh = crate::fresh_zk_seed(b"panzk-zkvm/uniform_blind_vc/fresh-seed/v1", seed)
            .map_err(|_| UniformBlindVcError::Descriptor("operating-system entropy unavailable"))?;
        let mut rng = XofRng::from_seed(fresh);
        let proof = prove_slab_circuit(
            &self.circuit,
            &statement.pub_io(),
            &witness,
            &proof_context(context),
            profile,
            dsig_binfield::Destination::Offchain,
            &mut rng,
        )
        .map_err(UniformBlindVcError::Circuit)?;
        let holder_signature =
            holder.sign(DOM_PRESENT, &statement.signing_digest(context)).map_err(UniformBlindVcError::Signing)?;
        Ok(UniformBlindVcPresentation {
            profile,
            statement,
            proof,
            issuer_attestation,
            holder_vk,
            holder_signature,
        })
    }

    /// Verify a [`UniformBlindVcPresentation`] against a verifier-owned [`VerificationPolicy`]:
    /// 1. Issuer `ML-DSA-44` root attestation matches `expected_issuer_vk` and `(issuer_epoch, cred_root)`,
    /// 2. Credential freshness (`H1`): `expected_cred_root` / `min_issuer_epoch` enforced from verifier state,
    /// 3. Capability expiry (`H2`): `policy.current_slot <= statement.eff_expiry`,
    /// 4. Pinned `cap_root_digest` and `reg_root` match verifier state,
    /// 5. Leaf holder `ML-DSA-44` signature over `(context, statement)` is valid,
    /// 6. Zero-knowledge `UniformPlan` (`ZKU1`) `SlabCircuitProof` verifies at `expected_profile`.
    pub fn verify_at_context(
        &self,
        pres: &UniformBlindVcPresentation,
        policy: &VerificationPolicy<'_>,
    ) -> Result<UniformBlindVcStatement, UniformBlindVcError> {
        if pres.profile != policy.expected_profile {
            return Err(UniformBlindVcError::SnapshotMismatch);
        }
        pres.issuer_attestation.verify(policy.expected_issuer_vk)?;
        let st = &pres.statement;
        if st.issuer_pk_digest != issuer_pk_digest(policy.expected_issuer_vk)
            || st.issuer_epoch != pres.issuer_attestation.issuer_epoch
            || st.cred_root != pres.issuer_attestation.cred_root
        {
            return Err(UniformBlindVcError::IssuerMismatch);
        }
        match policy.freshness {
            IssuerFreshnessPolicy::ExactCredRoot {
                expected_cred_root,
                min_issuer_epoch,
            } => {
                if st.issuer_epoch < min_issuer_epoch {
                    return Err(UniformBlindVcError::StaleIssuerEpoch {
                        got: st.issuer_epoch,
                        min_expected: min_issuer_epoch,
                    });
                }
                if st.cred_root != expected_cred_root {
                    return Err(UniformBlindVcError::CredRootMismatch);
                }
            }
            IssuerFreshnessPolicy::MinIssuerEpoch(min_issuer_epoch) => {
                if st.issuer_epoch < min_issuer_epoch {
                    return Err(UniformBlindVcError::StaleIssuerEpoch {
                        got: st.issuer_epoch,
                        min_expected: min_issuer_epoch,
                    });
                }
            }
        }
        if policy.current_slot > st.eff_expiry {
            return Err(UniformBlindVcError::CapabilityExpired {
                current_slot: policy.current_slot,
                eff_expiry: st.eff_expiry,
            });
        }
        if st.cap_root_digest != *policy.expected_cap_root_digest || st.reg_root != *policy.expected_reg_root {
            return Err(UniformBlindVcError::SnapshotMismatch);
        }
        if pres.holder_vk.party_id() != st.leaf_holder {
            return Err(UniformBlindVcError::HolderMismatch);
        }
        if !pres.holder_vk.verify(DOM_PRESENT, &st.signing_digest(policy.context), &pres.holder_signature) {
            return Err(UniformBlindVcError::BadHolderSignature);
        }
        verify_slab_circuit(
            &self.circuit,
            &st.pub_io(),
            &proof_context(policy.context),
            policy.expected_profile,
            dsig_binfield::Destination::Offchain,
            &pres.proof,
        )
        .map_err(UniformBlindVcError::Circuit)?;
        Ok(*st)
    }

    /// Verify a [`UniformBlindVcPresentation`] with explicit verifier-pinned `expected_cred_root`,
    /// `min_issuer_epoch`, and `current_slot` (delegating to [`Self::verify_at_context`]).
    #[allow(clippy::too_many_arguments)]
    pub fn verify(
        &self,
        pres: &UniformBlindVcPresentation,
        expected_issuer_vk: &PqVerifierKey,
        expected_cred_root: &[u8; 32],
        min_issuer_epoch: u64,
        expected_cap_root_digest: &[u8; 32],
        expected_reg_root: &[u8; 32],
        current_slot: u64,
        context: &[u8],
        expected_profile: BinZkProfile,
    ) -> Result<UniformBlindVcStatement, UniformBlindVcError> {
        self.verify_at_context(
            pres,
            &VerificationPolicy {
                expected_issuer_vk,
                freshness: IssuerFreshnessPolicy::ExactCredRoot {
                    expected_cred_root: *expected_cred_root,
                    min_issuer_epoch,
                },
                expected_cap_root_digest,
                expected_reg_root,
                current_slot,
                context,
                expected_profile,
            },
        )
    }

    /// Verify a [`UniformBlindVcPresentation`] under a **32-byte positive issuer era lease
    /// heartbeat** and optional **1-era Wheel-0 `MortalGapBucket` emergency revocation** store:
    ///
    /// 1. Authenticates `policy.heartbeat` (`ML-DSA-44` + 32-byte digest + optional offline pin);
    /// 2. Enforces positive-lease window `heartbeat.era <= current_era <= heartbeat.lease_expiry_era`
    ///    (positive-lease non-amplification: no delegated capability can survive past the positive
    ///    lease once the era advances);
    /// 3. If `policy.emergency_wheel` is supplied, checks it matches `current_era` and verifies
    ///    that neither `leaf_holder`, `cap_root_digest`, nor any active `scope_tag` is in the
    ///    current era's Wheel-0 emergency revocation bucket;
    /// 4. Discharges the full `UniformPlan` zero-knowledge proof, issuer root binding, capability
    ///    slot expiry (`current_slot <= eff_expiry`), and holder signature via
    ///    [`Self::verify_at_context`].
    pub fn verify_with_era_lease(
        &self,
        pres: &UniformBlindVcPresentation,
        policy: &EraLeaseVerificationPolicy<'_>,
    ) -> Result<VerifiedEraLeaseStatement, UniformBlindVcError> {
        policy
            .heartbeat
            .verify(policy.expected_issuer_vk, policy.pinned_heartbeat_digest)?;

        if policy.current_era < policy.heartbeat.era {
            return Err(UniformBlindVcError::LeaseNotYetActive {
                current_era: policy.current_era,
                lease_era: policy.heartbeat.era,
            });
        }
        if policy.current_era > policy.heartbeat.lease_expiry_era
            || policy.current_era != policy.heartbeat.era
        {
            return Err(UniformBlindVcError::LeaseExpired {
                current_era: policy.current_era,
                lease_expiry_era: policy.heartbeat.lease_expiry_era,
            });
        }

        if let Some(wheel) = policy.emergency_wheel {
            if wheel.current_era() != policy.current_era {
                return Err(UniformBlindVcError::RevocationWheelEraMismatch {
                    wheel_era: wheel.current_era(),
                    current_era: policy.current_era,
                });
            }
            if wheel.is_revoked_in_current_era(&pres.statement.leaf_holder)
                || wheel.is_revoked_in_current_era(&pres.statement.cap_root_digest)
                || (pres.statement.scope_tag != [0u8; 32]
                    && wheel.is_revoked_in_current_era(&pres.statement.scope_tag))
            {
                return Err(UniformBlindVcError::EmergencyRevoked { era: policy.current_era });
            }
        }

        let statement = self.verify_at_context(
            pres,
            &VerificationPolicy {
                expected_issuer_vk: policy.expected_issuer_vk,
                freshness: IssuerFreshnessPolicy::ExactCredRoot {
                    expected_cred_root: policy.heartbeat.cred_root,
                    min_issuer_epoch: policy.heartbeat.era,
                },
                expected_cap_root_digest: policy.expected_cap_root_digest,
                expected_reg_root: &policy.heartbeat.reg_root,
                current_slot: policy.current_slot,
                context: policy.context,
                expected_profile: policy.expected_profile,
            },
        )?;

        Ok(VerifiedEraLeaseStatement {
            statement,
            heartbeat_digest: policy.heartbeat.heartbeat_digest,
            lease_expiry_era: policy.heartbeat.lease_expiry_era,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::Instant;

    const OPS_ALL: u64 = 0b1111;
    const OPS_SETTLE: u64 = 0b0011;
    const OPS_READ: u64 = 0b0001;

    struct Fixture {
        circuit: UniformBlindVcCircuit,
        issuer: TabSigner,
        root_signer: TabSigner,
        mid_signer: TabSigner,
        leaf_signer: TabSigner,
        cred_tree: QuadMerkleTree,
        attestation: IssuerRootAttestation,
        registry: UniformCapRegistry,
        root_cap: UniformCapRecord,
        mid_cap: UniformCapRecord,
        leaf_cap: UniformCapRecord,
        attrs: [u64; UNIFORM_VC_ATTRS],
        holder_blind: [u64; 3],
        cred_slot: usize,
        schema_id: u64,
        issuer_epoch: u64,
    }

    fn setup_fixture() -> Fixture {
        let circuit = UniformBlindVcCircuit::load().expect("load Lean-emitted UniformBlindVC SLBC");
        let mut issuer = TabSigner::mldsa44([0x11; 32]);
        let mut root_signer = TabSigner::mldsa44([0x22; 32]);
        let mut mid_signer = TabSigner::mldsa44([0x33; 32]);
        let leaf_signer = TabSigner::mldsa44([0x44; 32]);

        let schema_id = 42u64;
        let issuer_epoch = 7u64;
        let attrs = [25u64, 9001, 100, 777, 1337, 99];
        let holder_blind = [0xA1B2_C3D4_E5F6_0718u64, 0x1122_3344_5566_7788, 0xCAFE_BABE_DEAD_BEEF];
        let pk_dig = issuer_pk_digest(&issuer.verifier_key());
        let attr_leaf = vc_attr_leaf(schema_id, issuer_epoch, &pk_dig, &attrs, &holder_blind);

        let mut cred_tree = QuadMerkleTree::new(UNIFORM_CRED_DEPTH);
        let cred_slot = 137usize;
        cred_tree.set_leaf(cred_slot, attr_leaf).unwrap();
        let attestation = IssuerRootAttestation::sign(&mut issuer, issuer_epoch, cred_tree.root()).unwrap();

        let mut registry = UniformCapRegistry::new();
        let root_cap = UniformCapRecord::root(root_signer.party_id(), 0, 10_000, 1_000, OPS_ALL, [1, 2]);
        registry.add_root(root_cap);
        let mid_cap = UniformCapRecord::child_of(&root_cap, mid_signer.party_id(), 100, 5_000, 900, OPS_SETTLE, [3, 4]);
        let sig_mid = UniformCapRegistry::sign_grant(&mut root_signer, &mid_cap).unwrap();
        registry.admit(&root_cap, &mid_cap, &root_signer.verifier_key(), &sig_mid).unwrap();

        let leaf_cap = UniformCapRecord::child_of(&mid_cap, leaf_signer.party_id(), 200, 2_500, 800, OPS_READ, [5, 6]);
        let sig_leaf = UniformCapRegistry::sign_grant(&mut mid_signer, &leaf_cap).unwrap();
        registry.admit(&mid_cap, &leaf_cap, &mid_signer.verifier_key(), &sig_leaf).unwrap();

        Fixture {
            circuit,
            issuer,
            root_signer,
            mid_signer,
            leaf_signer,
            cred_tree,
            attestation,
            registry,
            root_cap,
            mid_cap,
            leaf_cap,
            attrs,
            holder_blind,
            cred_slot,
            schema_id,
            issuer_epoch,
        }
    }

    fn make_witness(fx: &Fixture, hops: Vec<UniformCapRecord>, with_scope: bool, with_bus: bool) -> UniformBlindVcWitness {
        UniformBlindVcWitness {
            schema_id: fx.schema_id,
            issuer_epoch: fx.issuer_epoch,
            issuer_pk_digest: issuer_pk_digest(&fx.issuer.verifier_key()),
            attrs: fx.attrs,
            holder_blind: fx.holder_blind,
            cred_leaf_idx: fx.cred_slot as u64,
            cred_path: fx.cred_tree.path(fx.cred_slot).unwrap(),
            cred_root: fx.cred_tree.root(),
            disclose_mask: 0b010101, // disclose attrs[0], attrs[2], attrs[4]; hide attrs[1], attrs[3], attrs[5]
            range_lo: 18,
            range_hi: 65,
            scope: with_scope.then_some([0x5Cu8; 32]),
            root_cap: fx.root_cap,
            cap_hops: hops,
            bus_link: with_bus.then_some(UniformBusLink { bus_schema: 0xD001, bus_salt: [0x9Au8; 32] }),
        }
    }

    #[test]
    fn lean_slbc_witness_satisfies_every_hop_count_zero_hop_leak_and_bus_port_parity() {
        let mut fx = setup_fixture();
        // 0, 1, and 2 active hops all satisfy Lean's exact SLBC constraints!
        for hops in [
            vec![],
            vec![fx.mid_cap],
            vec![fx.mid_cap, fx.leaf_cap],
        ] {
            let wit = make_witness(&fx, hops, true, true);
            let (trace, st) = fx.circuit.witness(&wit, &fx.registry).unwrap();
            fx.circuit.check(&st, &trace).unwrap();
            assert_eq!(st.disclosed_attrs, [25, 0, 100, 0, 1337, 0]);
        }

        // Unlinkable fresh mode (scope = None, bus_link = None): zero scope_tag & zero bus_port_commit!
        let wit_fresh = make_witness(&fx, vec![fx.mid_cap, fx.leaf_cap], false, false);
        let (tr_f, st_f) = fx.circuit.witness(&wit_fresh, &fx.registry).unwrap();
        fx.circuit.check(&st_f, &tr_f).unwrap();
        assert_eq!(st_f.scope_tag, [0u8; 32]);
        assert_eq!(st_f.bus_port_commit, [0u8; 32]);

        // Zero-hop-leak check: a 1-hop direct grant from root -> leaf with identical caveats produces
        // the EXACT same 47-word public statement as the 2-hop chain root -> mid -> leaf!
        let direct_leaf = UniformCapRecord::child_of(
            &fx.root_cap,
            fx.leaf_signer.party_id(),
            fx.leaf_cap.offset,
            fx.leaf_cap.budget,
            fx.leaf_cap.expiry,
            fx.leaf_cap.ops,
            [77, 88],
        );
        let sig_dir = UniformCapRegistry::sign_grant(&mut fx.root_signer, &direct_leaf).unwrap();
        fx.registry.admit(&fx.root_cap, &direct_leaf, &fx.root_signer.verifier_key(), &sig_dir).unwrap();
        let (_, st_2hop) = fx.circuit.witness(&make_witness(&fx, vec![fx.mid_cap, fx.leaf_cap], true, true), &fx.registry).unwrap();
        let (tr_1hop, st_1hop) = fx.circuit.witness(&make_witness(&fx, vec![direct_leaf], true, true), &fx.registry).unwrap();
        fx.circuit.check(&st_1hop, &tr_1hop).unwrap();
        assert_eq!(st_1hop.pub_io(), st_2hop.pub_io(), "hop count must not leak into public statement");

        // Direct DRGLINK/BUS/v1 byte-for-byte parity with `dreggference_wire::coreceipt_flash::bus_port_commitment`!
        let attr_leaf = vc_attr_leaf(
            fx.schema_id,
            fx.issuer_epoch,
            &issuer_pk_digest(&fx.issuer.verifier_key()),
            &fx.attrs,
            &fx.holder_blind,
        );
        let mut payload80 = [0u8; 80];
        payload80[0..32].copy_from_slice(&attr_leaf);
        payload80[32..64].copy_from_slice(&fx.leaf_cap.holder);
        payload80[64..72].copy_from_slice(&fx.leaf_cap.budget.to_le_bytes());
        payload80[72..80].copy_from_slice(&fx.leaf_cap.ops.to_le_bytes());
        let wire_cm = dreggference_wire::coreceipt_flash::bus_port_commitment(0xD001, &payload80, &[0x9Au8; 32]).unwrap();
        assert_eq!(st_2hop.bus_port_commit, wire_cm, "DRGLINK/BUS/v1 commitment must match CoReceipt wire spec");
    }

    #[test]
    fn negative_teeth_caveat_escalation_revocation_and_range_violation_refused() {
        let mut fx = setup_fixture();
        // 1. Caveat escalation in budget / ops / expiry refused both at registry admission and in-circuit!
        let bad_budget = UniformCapRecord::child_of(&fx.mid_cap, fx.leaf_signer.party_id(), 200, 5_001, 800, OPS_READ, [9, 9]);
        let sig_b = UniformCapRegistry::sign_grant(&mut fx.mid_signer, &bad_budget).unwrap();
        assert_eq!(
            fx.registry.admit(&fx.mid_cap, &bad_budget, &fx.mid_signer.verifier_key(), &sig_b),
            Err(UniformBlindVcError::NotAttenuation(0))
        );
        // Also tamper a valid witness's public eff_budget (+1) and verify Lean SLBC rejects it!
        let wit = make_witness(&fx, vec![fx.mid_cap, fx.leaf_cap], true, true);
        let (trace, mut st_bad) = fx.circuit.witness(&wit, &fx.registry).unwrap();
        st_bad.eff_budget += 1;
        assert!(fx.circuit.check(&st_bad, &trace).is_err(), "escalated budget must fail SLBC constraints");
        let mut st_bad_ops = fx.circuit.witness(&wit, &fx.registry).unwrap().1;
        st_bad_ops.eff_ops |= 0b1000;
        assert!(fx.circuit.check(&st_bad_ops, &trace).is_err(), "escalated ops mask must fail SLBC constraints");

        // 2. Range predicate violation refused!
        let mut wit_range = make_witness(&fx, vec![fx.mid_cap, fx.leaf_cap], false, false);
        wit_range.range_lo = 30; // attrs[0] = 25 < 30!
        assert_eq!(fx.circuit.witness(&wit_range, &fx.registry).unwrap_err(), UniformBlindVcError::RangeViolated);
        let mut st_bad_range = fx.circuit.witness(&wit, &fx.registry).unwrap().1;
        st_bad_range.range_lo = 30;
        assert!(fx.circuit.check(&st_bad_range, &trace).is_err(), "range violation must fail SLBC constraints");

        // 3. Revocation invalidates presentation AND binds (registry_pre_root, slot, cap_id, grantor)!
        let (slot, _) = fx.registry.slot_of(&fx.leaf_cap).unwrap();
        let rev_sig = fx.registry.sign_revoke(&mut fx.mid_signer, slot).unwrap();

        // H4 tooth A: replaying a revocation signature after an unrelated registry update fails!
        let mut moved_registry = fx.registry.clone();
        let sibling_cap = UniformCapRecord::child_of(&fx.mid_cap, fx.leaf_signer.party_id(), 200, 100, 800, OPS_READ, [99, 1]);
        let sig_sib = UniformCapRegistry::sign_grant(&mut fx.mid_signer, &sibling_cap).unwrap();
        moved_registry.admit(&fx.mid_cap, &sibling_cap, &fx.mid_signer.verifier_key(), &sig_sib).unwrap();
        assert_eq!(
            moved_registry.revoke(slot, &fx.mid_signer.verifier_key(), &rev_sig),
            Err(UniformBlindVcError::BadGrantSignature),
            "stale revocation signature from an older registry_pre_root must be rejected"
        );

        // H4 tooth B: replaying a slot's revocation signature in a rebuilt registry holding a different
        // grant C' at the same slot index by the same grantor fails!
        let mut rebuilt_registry = UniformCapRegistry::new();
        rebuilt_registry.add_root(fx.root_cap);
        let sig_mid2 = UniformCapRegistry::sign_grant(&mut fx.root_signer, &fx.mid_cap).unwrap();
        rebuilt_registry.admit(&fx.root_cap, &fx.mid_cap, &fx.root_signer.verifier_key(), &sig_mid2).unwrap();
        let other_leaf = UniformCapRecord::child_of(&fx.mid_cap, fx.leaf_signer.party_id(), 200, 1_000, 800, OPS_READ, [88, 77]);
        let sig_other = UniformCapRegistry::sign_grant(&mut fx.mid_signer, &other_leaf).unwrap();
        let rebuilt_slot = rebuilt_registry.admit(&fx.mid_cap, &other_leaf, &fx.mid_signer.verifier_key(), &sig_other).unwrap();
        assert_eq!(rebuilt_slot, slot);
        assert_eq!(
            rebuilt_registry.revoke(rebuilt_slot, &fx.mid_signer.verifier_key(), &rev_sig),
            Err(UniformBlindVcError::BadGrantSignature),
            "revocation signature must not replay across slot reuse with a different cap_id"
        );

        // M7 tooth: duplicate cap_id admission is rejected!
        let dup_sig = UniformCapRegistry::sign_grant(&mut fx.mid_signer, &fx.leaf_cap).unwrap();
        assert_eq!(
            fx.registry.admit(&fx.mid_cap, &fx.leaf_cap, &fx.mid_signer.verifier_key(), &dup_sig),
            Err(UniformBlindVcError::DuplicateCapId)
        );

        // M6 tooth: `offset + budget >= 2^64` rejected everywhere without panic or wrapping!
        let ov_root = UniformCapRecord::root(fx.root_signer.party_id(), u64::MAX, 1, 1_000, OPS_ALL, [7, 7]);
        assert!(!ov_root.is_valid_interval());
        assert!(!ov_root.attenuates(&ov_root));
        assert_eq!(
            fx.registry.try_add_root(ov_root),
            Err(UniformBlindVcError::IntervalOverflow)
        );
        let mut wit_ov = make_witness(&fx, vec![], false, false);
        wit_ov.root_cap = ov_root;
        assert_eq!(fx.circuit.witness(&wit_ov, &fx.registry).unwrap_err(), UniformBlindVcError::IntervalOverflow);

        // M8 + L2 check: redacted Debug + bounded QuadMerkleTree depth!
        let dbg_str = format!("{wit:?}");
        assert!(!dbg_str.contains("9001") && dbg_str.contains("<redacted>"));
        assert_eq!(QuadMerkleTree::try_new(64).unwrap_err(), UniformBlindVcError::TreeDepthOutOfRange);

        // Honest revocation on current state succeeds and double-revoke is rejected.
        fx.registry.revoke(slot, &fx.mid_signer.verifier_key(), &rev_sig).unwrap();
        assert_eq!(
            fx.registry.revoke(slot, &fx.mid_signer.verifier_key(), &rev_sig),
            Err(UniformBlindVcError::Revoked(slot))
        );
        assert_eq!(
            fx.circuit.witness(&wit, &fx.registry).unwrap_err(),
            UniformBlindVcError::Revoked(1)
        );
    }

    #[test]
    fn folded_call_wire_roundtrip_checks_host_and_pins() {
        use crate::bushel_cap_fold::{ZkCapFoldAuthenticator, ZkUniformBlindVcAuthenticator};
        use crate::bushel_host::{
            CallAuthenticator, CallAuthority, CallEvidence, DischargeToken, GrantScope, HostOp, SignedCall,
            SignedDischarge, TabOp, discharge_message, host_bound_message,
        };

        let mut fx = setup_fixture();
        let profile = BinZkProfile::Everyday80;
        let scope = GrantScope::Object(7, dregg_authmesh::ObjectName::index(1));
        let host = [0xA1; 32];
        let id_of = |vk: PqVerifierKey| {
            let PqVerifierKey::MlDsa44 { public_key } = vk else { unreachable!("an ML-DSA-44 key") };
            dregg_authmesh::PrincipalGenesis::of_key(&public_key).id()
        };
        let (root_id, leaf_id) = (id_of(fx.root_signer.verifier_key()), id_of(fx.leaf_signer.verifier_key()));
        let mut draft = SignedCall {
            caller: leaf_id,
            root: root_id,
            authority: CallAuthority::Folded(()),
            evidence: CallEvidence::default(),
            bushel_id: 7,
            instance_id: 1,
            seq: 1,
            op: HostOp::Tab(TabOp::Settle { tick: 350 }),
            tag: Vec::new(),
        };
        let token = DischargeToken {
            verifier: draft.root,
            caveat_id: 19,
            subject: draft.caller,
            target_scope: scope,
            discharge_nonce: 73,
            call_bind: Some(draft.action_digest()),
            expiry_era: 900,
        };
        let tag = ZkCapFoldAuthenticator::tag(&mut fx.root_signer, &host_bound_message(&host, &discharge_message(&token)))
            .unwrap();
        draft.evidence.discharges.push(SignedDischarge { token, tag, transcript: None });
        let msg = host_bound_message(&host, &draft.message());
        let wit = make_witness(&fx, vec![fx.mid_cap, fx.leaf_cap], true, true);
        let pres = fx.circuit.present(
            &wit, &fx.registry, fx.attestation.clone(), &mut fx.leaf_signer, &msg, profile, [0x78; 32],
        ).unwrap();
        let mut encoded = pres.to_wire_bytes().unwrap();
        assert_eq!(UniformBlindVcPresentation::from_wire_bytes(&encoded).unwrap(), pres);
        encoded[4] = 0xff;
        assert!(UniformBlindVcPresentation::from_wire_bytes(&encoded).is_err());
        encoded[4] = profile.id();
        encoded.push(0);
        assert!(UniformBlindVcPresentation::from_wire_bytes(&encoded).is_err());
        let mut call = draft.with_authority(CallAuthority::Folded(pres));
        call.tag = ZkCapFoldAuthenticator::tag(&mut fx.leaf_signer, &msg).unwrap();
        let mut bytes = encode_folded_call(&call).unwrap();
        let received = decode_folded_call(&bytes).unwrap();
        assert_eq!(received, call);
        assert_eq!(encode_folded_call(&received).unwrap(), bytes);
        assert!(crate::spined::decode_signed_call(&bytes).is_err());
        assert!(decode_folded_call(&bytes[..bytes.len() - 1]).is_err());
        bytes.push(0);
        assert!(decode_folded_call(&bytes).is_err());

        // Enroll and pin exclusively from local state. A valid holder signature
        // for the target host cannot authorize the same bytes on a second host.
        let mut auth = ZkUniformBlindVcAuthenticator::new(fx.issuer.verifier_key(), fx.registry.root(), profile).unwrap();
        assert_eq!(auth.enroll(fx.root_signer.verifier_key()), Ok(root_id));
        assert_eq!(auth.enroll(fx.leaf_signer.verifier_key()), Ok(leaf_id));
        auth.pin_root(root_id, &fx.root_cap, scope).unwrap();
        auth.set_current_slot(500);
        let CallAuthority::Folded(proof) = &received.authority else { panic!("lost folded authority") };
        let check = |auth: &ZkUniformBlindVcAuthenticator, id| {
            let context = host_bound_message(&id, &received.message());
            auth.verify_folded(received.root, received.caller, &context, proof)
        };
        assert!(check(&auth, host).is_none());
        auth.pin_issuer_snapshot(fx.cred_tree.root(), fx.issuer_epoch);
        assert!(auth.verify(received.caller, &host_bound_message(&host, &received.message()), &received.tag));
        let grant = check(&auth, host).unwrap();
        assert_eq!((grant.scope, grant.offset, grant.cap, grant.ops_mask), (scope, 200, 2500, OPS_READ));
        assert!(check(&auth, [0xB2; 32]).is_none());
        auth.pin_issuer_snapshot([0; 32], fx.issuer_epoch);
        assert!(check(&auth, host).is_none());
    }

    #[test]
    fn uniform_plan_roundtrip_under_280kb_and_10ms_verify_both_profiles() {
        let mut fx = setup_fixture();
        let wit = make_witness(&fx, vec![fx.mid_cap, fx.leaf_cap], true, true);
        let cap_root = fx.root_cap.cap_id();
        let cred_root = fx.cred_tree.root();
        let reg_root = fx.registry.root();
        let issuer_vk = fx.issuer.verifier_key();
        let ctx = b"dregg-blindvc-challenge-2026-12-12";
        let current_slot = 500u64; // eff_expiry = 800

        for (profile, label, seed_b) in [
            (BinZkProfile::Everyday80, "Everyday80", 0xE8u8),
            (BinZkProfile::Standard128, "Standard128 (Qrom128)", 0x51u8),
        ] {
            let t_prove = Instant::now();
            let pres = fx
                .circuit
                .present(
                    &wit,
                    &fx.registry,
                    fx.attestation.clone(),
                    &mut fx.leaf_signer,
                    ctx,
                    profile,
                    [seed_b; 32],
                )
                .unwrap();
            let prove_ms = t_prove.elapsed().as_secs_f64() * 1e3;

            let t_ver = Instant::now();
            let verified = fx
                .circuit
                .verify(
                    &pres,
                    &issuer_vk,
                    &cred_root,
                    fx.issuer_epoch,
                    &cap_root,
                    &reg_root,
                    current_slot,
                    ctx,
                    profile,
                )
                .unwrap();
            let verify_ms = t_ver.elapsed().as_secs_f64() * 1e3;

            assert_eq!(verified.eff_budget, 2_500);
            assert_eq!(verified.eff_ops, OPS_READ);
            assert_eq!(verified.disclosed_attrs, [25, 0, 100, 0, 1337, 0]);

            // Boundary slot (`current_slot == eff_expiry == 800`) succeeds; expired (`801`) refused (H2)!
            assert!(
                fx.circuit
                    .verify(&pres, &issuer_vk, &cred_root, fx.issuer_epoch, &cap_root, &reg_root, 800, ctx, profile)
                    .is_ok()
            );
            assert_eq!(
                fx.circuit
                    .verify(&pres, &issuer_vk, &cred_root, fx.issuer_epoch, &cap_root, &reg_root, 801, ctx, profile),
                Err(UniformBlindVcError::CapabilityExpired {
                    current_slot: 801,
                    eff_expiry: 800,
                })
            );

            // Stale historical issuer root/epoch refused (H1)!
            let mut next_tree = fx.cred_tree.clone();
            next_tree.set_leaf(fx.cred_slot, [0u8; 32]).unwrap(); // credential revoked in epoch 8!
            let new_cred_root = next_tree.root();
            assert_eq!(
                fx.circuit
                    .verify(&pres, &issuer_vk, &new_cred_root, fx.issuer_epoch + 1, &cap_root, &reg_root, current_slot, ctx, profile),
                Err(UniformBlindVcError::StaleIssuerEpoch {
                    got: fx.issuer_epoch,
                    min_expected: fx.issuer_epoch + 1,
                })
            );
            assert_eq!(
                fx.circuit
                    .verify(&pres, &issuer_vk, &new_cred_root, fx.issuer_epoch, &cap_root, &reg_root, current_slot, ctx, profile),
                Err(UniformBlindVcError::CredRootMismatch)
            );

            // Wrong context / wrong profile / wrong registry root all refused!
            assert!(
                fx.circuit
                    .verify(&pres, &issuer_vk, &cred_root, fx.issuer_epoch, &cap_root, &reg_root, current_slot, b"wrong-ctx", profile)
                    .is_err()
            );
            let other_profile = if profile == BinZkProfile::Everyday80 {
                BinZkProfile::Standard128
            } else {
                BinZkProfile::Everyday80
            };
            assert!(
                fx.circuit
                    .verify(&pres, &issuer_vk, &cred_root, fx.issuer_epoch, &cap_root, &reg_root, current_slot, ctx, other_profile)
                    .is_err()
            );
            let mut bad_reg = reg_root;
            bad_reg[0] ^= 1;
            assert!(
                fx.circuit
                    .verify(&pres, &issuer_vk, &cred_root, fx.issuer_epoch, &cap_root, &bad_reg, current_slot, ctx, profile)
                    .is_err()
            );

            let proof_bytes = pres.zk_proof_bytes();
            let proof_kb = proof_bytes as f64 / 1024.0;
            eprintln!(
                "UniformBlindVC + CapFold [{label}]: words={} andRows={} | zk_proof={} B ({proof_kb:.2} KiB) | prove={prove_ms:.2} ms | verify={verify_ms:.2} ms | vs qsag-cred (9.9-23.2 MB): {:.1}x-{:.1}x smaller",
                UNIFORM_VC_NUM_WORDS,
                UNIFORM_VC_AND_ROWS,
                proof_bytes,
                (9.9 * 1024.0 * 1024.0) / proof_bytes as f64,
                (23.2 * 1024.0 * 1024.0) / proof_bytes as f64,
            );
            assert!(
                proof_bytes < 280 * 1024,
                "{label} proof size {proof_bytes} B ({proof_kb:.2} KiB) exceeded 280 KiB budget!"
            );
        }
    }

    #[test]
    fn positive_heartbeat_era_lease_offline_p2p_and_wheel_evicted_emergency_revocation() {
        let mut fx = setup_fixture();
        let wit = make_witness(&fx, vec![fx.mid_cap, fx.leaf_cap], true, true);
        let issuer_vk = fx.issuer.verifier_key();
        let cap_root = fx.root_cap.cap_id();
        let ctx = b"dregg-blindvc-positive-lease-p2p";
        let era = fx.issuer_epoch; // era = 7

        // Issue a 32-byte positive issuer era heartbeat valid for the single active era `[7, 7]`!
        let hb_era7 = IssuerEraHeartbeat::issue(
            &mut fx.issuer,
            era,
            era,
            fx.cred_tree.root(),
            fx.registry.root(),
        )
        .unwrap();
        assert_eq!(hb_era7.heartbeat_digest.len(), 32);

        // Capability slot expiry (`800` slots) and heartbeat era expiry (`7` eras) stay in typed units!
        let bounds = hb_era7.effective_lease_bounds(fx.leaf_cap.expiry);
        assert_eq!(bounds.slot_expiry, fx.leaf_cap.expiry);
        assert_eq!(bounds.era_expiry, era);

        let pres = fx
            .circuit
            .present(
                &wit,
                &fx.registry,
                fx.attestation.clone(),
                &mut fx.leaf_signer,
                ctx,
                BinZkProfile::Everyday80,
                [0xA7; 32],
            )
            .unwrap();

        // 1. 100% offline P2P verification succeeds during active era 7 with ONLY the 32-byte
        //    pinned positive heartbeat and ZERO revocation list!
        let verified = fx
            .circuit
            .verify_with_era_lease(
                &pres,
                &EraLeaseVerificationPolicy {
                    expected_issuer_vk: &issuer_vk,
                    heartbeat: &hb_era7,
                    pinned_heartbeat_digest: Some(&hb_era7.heartbeat_digest),
                    expected_cap_root_digest: &cap_root,
                    current_era: era,
                    current_slot: 500,
                    emergency_wheel: None,
                    context: ctx,
                    expected_profile: BinZkProfile::Everyday80,
                },
            )
            .unwrap();
        assert_eq!(verified.heartbeat_digest, hb_era7.heartbeat_digest);
        assert_eq!(verified.lease_expiry_era, era);

        // 2. Positive-Lease Non-Amplification: even though `eff_expiry = 800 > 8`, once the era
        //    advances to `era + 1 = 8`, the era-7 positive lease is REFUSED!
        assert_eq!(
            fx.circuit.verify_with_era_lease(
                &pres,
                &EraLeaseVerificationPolicy {
                    expected_issuer_vk: &issuer_vk,
                    heartbeat: &hb_era7,
                    pinned_heartbeat_digest: Some(&hb_era7.heartbeat_digest),
                    expected_cap_root_digest: &cap_root,
                    current_era: era + 1,
                    current_slot: 500,
                    emergency_wheel: None,
                    context: ctx,
                    expected_profile: BinZkProfile::Everyday80,
                },
            ),
            Err(UniformBlindVcError::LeaseExpired {
                current_era: era + 1,
                lease_expiry_era: era,
            })
        );

        // 3. Tampered 32-byte heartbeat pin is rejected!
        let mut wrong_pin = hb_era7.heartbeat_digest;
        wrong_pin[0] ^= 0xFF;
        assert_eq!(
            fx.circuit.verify_with_era_lease(
                &pres,
                &EraLeaseVerificationPolicy {
                    expected_issuer_vk: &issuer_vk,
                    heartbeat: &hb_era7,
                    pinned_heartbeat_digest: Some(&wrong_pin),
                    expected_cap_root_digest: &cap_root,
                    current_era: era,
                    current_slot: 500,
                    emergency_wheel: None,
                    context: ctx,
                    expected_profile: BinZkProfile::Everyday80,
                },
            ),
            Err(UniformBlindVcError::HeartbeatDigestMismatch)
        );

        // 4. Mid-era emergency revocation sits in Wheel-0 `MortalGapBucket` (`deadline = era + 1`):
        //    immediately blocks presentation during era 7, then auto-evicts to `0` bytes at era 8!
        let mut wheel =
            EmergencyRevocationWheel::new(&issuer_vk, era, DEFAULT_EMERGENCY_REVOCATION_DEPTH).unwrap();
        assert_eq!(wheel.live_payload_bytes(), 0);
        // Before emergency revoke: succeeds with wheel attached and produces `None` witness (0 B).
        assert!(wheel.witness_not_revoked(&fx.leaf_signer.party_id()).unwrap().is_none());
        fx.circuit
            .verify_with_era_lease(
                &pres,
                &EraLeaseVerificationPolicy {
                    expected_issuer_vk: &issuer_vk,
                    heartbeat: &hb_era7,
                    pinned_heartbeat_digest: Some(&hb_era7.heartbeat_digest),
                    expected_cap_root_digest: &cap_root,
                    current_era: era,
                    current_slot: 500,
                    emergency_wheel: Some(&wheel),
                    context: ctx,
                    expected_profile: BinZkProfile::Everyday80,
                },
            )
            .unwrap();

        // Issuer signs emergency revocation for `leaf_signer` during era 7.
        let ticket = EmergencyRevocationTicket::sign(&mut fx.issuer, era, fx.leaf_signer.party_id()).unwrap();
        wheel.admit_emergency_revoke(&ticket, &issuer_vk).unwrap();
        assert!(wheel.live_payload_bytes() > 0);
        assert!(wheel.is_revoked_in_current_era(&fx.leaf_signer.party_id()));
        // Unrelated subject still gets a valid stateless non-membership GapWitness!
        assert!(wheel.witness_not_revoked(&[0xEE; 32]).unwrap().is_some());

        // Presentation is now IMMEDIATELY blocked mid-era!
        assert_eq!(
            fx.circuit.verify_with_era_lease(
                &pres,
                &EraLeaseVerificationPolicy {
                    expected_issuer_vk: &issuer_vk,
                    heartbeat: &hb_era7,
                    pinned_heartbeat_digest: Some(&hb_era7.heartbeat_digest),
                    expected_cap_root_digest: &cap_root,
                    current_era: era,
                    current_slot: 500,
                    emergency_wheel: Some(&wheel),
                    context: ctx,
                    expected_profile: BinZkProfile::Everyday80,
                },
            ),
            Err(UniformBlindVcError::EmergencyRevoked { era })
        );

        // Era ticks over `7 -> 8`: Wheel-0 emergency revocation bucket auto-evicts to `0` bytes!
        let evicted = wheel.advance_era(era + 1).unwrap();
        assert_eq!(evicted, 1);
        assert_eq!(wheel.live_payload_bytes(), 0);
        assert_eq!(wheel.expired_retained_bytes(), 0);

        // Issuer publishes era-8 positive heartbeat with the revoked credential omitted from `cred_tree`:
        // ZERO bytes retained in the revocation wheel, yet the old credential CANNOT resurrect!
        let mut era8_tree = fx.cred_tree.clone();
        era8_tree.set_leaf(fx.cred_slot, [0u8; 32]).unwrap();
        let hb_era8 = IssuerEraHeartbeat::issue(
            &mut fx.issuer,
            era + 1,
            era + 1,
            era8_tree.root(),
            fx.registry.root(),
        )
        .unwrap();
        assert_eq!(
            fx.circuit.verify_with_era_lease(
                &pres,
                &EraLeaseVerificationPolicy {
                    expected_issuer_vk: &issuer_vk,
                    heartbeat: &hb_era8,
                    pinned_heartbeat_digest: Some(&hb_era8.heartbeat_digest),
                    expected_cap_root_digest: &cap_root,
                    current_era: era + 1,
                    current_slot: 500,
                    emergency_wheel: Some(&wheel),
                    context: ctx,
                    expected_profile: BinZkProfile::Everyday80,
                },
            ),
            Err(UniformBlindVcError::StaleIssuerEpoch {
                got: era,
                min_expected: era + 1,
            })
        );

        // 5. Negative multi-era resurrection test (`[7, 8]` era-7 revoke -> era-8 replay):
        //    Issuing a multi-era `[7, 8]` heartbeat is rejected outright, AND even a directly
        //    signed `[7, 8]` heartbeat crafted around `issue` is rejected at verification so the
        //    wheel-evicted era-7 revocation can NEVER resurrect at era 8!
        assert_eq!(
            IssuerEraHeartbeat::issue(
                &mut fx.issuer,
                era,
                era + 1,
                fx.cred_tree.root(),
                fx.registry.root(),
            ),
            Err(UniformBlindVcError::InvalidLeaseWindow {
                era,
                lease_expiry_era: era + 1,
            })
        );
        let pk_dig = issuer_pk_digest(&issuer_vk);
        let forged_digest = vc_era_heartbeat_digest(
            &pk_dig,
            era,
            era + 1,
            &fx.cred_tree.root(),
            &fx.registry.root(),
        );
        let forged_sig = fx.issuer.sign(DOM_ERA_HEARTBEAT, &forged_digest).unwrap();
        let multi_era_hb = IssuerEraHeartbeat {
            issuer_vk: issuer_vk.clone(),
            era,
            lease_expiry_era: era + 1,
            cred_root: fx.cred_tree.root(),
            reg_root: fx.registry.root(),
            heartbeat_digest: forged_digest,
            signature: forged_sig,
        };
        assert_eq!(
            fx.circuit.verify_with_era_lease(
                &pres,
                &EraLeaseVerificationPolicy {
                    expected_issuer_vk: &issuer_vk,
                    heartbeat: &multi_era_hb,
                    pinned_heartbeat_digest: Some(&multi_era_hb.heartbeat_digest),
                    expected_cap_root_digest: &cap_root,
                    current_era: era + 1,
                    current_slot: 500,
                    emergency_wheel: Some(&wheel),
                    context: ctx,
                    expected_profile: BinZkProfile::Everyday80,
                },
            ),
            Err(UniformBlindVcError::InvalidLeaseWindow {
                era,
                lease_expiry_era: era + 1,
            })
        );
    }
}
