//! Folded capability attenuation: one zero-knowledge proof that a leaf capability descends from
//! a public root through at most [`CAP_FOLD_DEPTH`] registered, unrevoked, attenuating grants.
//!
//! **Circuit.** `PanZk.Authmesh.CapFold.capFoldSlabCircuit` (Lean) folds a root capability and
//! [`CAP_FOLD_DEPTH`] masked hops; `capFoldSlabCircuit_sat_implies_validUnrevokedAttenuation`
//! proves that every satisfying trace carries a root whose digest is public, a chain of
//! `n <= CAP_FOLD_DEPTH` grants each naming its parent's id, attenuating it in budget interval,
//! expiry and operations, and each with a [`CAP_REGISTRY_DEPTH`]-level `TurboSHAKE256` Merkle path
//! from its unrevoked leaf to the public registry root, and a leaf whose holder and caveats are
//! public. `capFoldSlabCircuit_sat_implies_hopAttenuation` states that chain on the trace's own
//! words: hop `i`'s mask word, grant record and the capability records before and after it
//! (`ChainAt`, `HopStepAt`). `capFold_registry_sound` turns that, for a root built as
//! [`CapRegistry`] builds it, into "every active hop's grant record is admitted and unrevoked in
//! the registry, or some hop's own membership check
//! exhibits a `TurboSHAKE256` collision between two of its hash calls (the path's node messages,
//! the tree's beside them, the hop's leaf and the registry's leaf at that slot) or the hop's leaf
//! hashing to the empty leaf". Its `SLBC` v1 bytes are emitted by Lean and
//! checked in as [`CAP_ATTENUATION_D4_SLBC`]; [`dsig_slab::slab_circuit`] proves and verifies them.
//! This file builds no constraint: it fills the witness and assembles the public statement.
//!
//! **What is public:** the root's 50-byte digest, the leaf holder's party id, the effective
//! offset, budget, expiry era and operations mask, and the 7-word registry root. Hidden: every
//! intermediate holder, budget, digest, registry slot and authentication path, every grant id, and
//! the number of hops (passthrough hops pad the chain to the circuit depth).
//!
//! **Where authority comes from.** A capability id enters the registry only through
//! [`CapRegistry::admit`], which checks the parent holder's PQ signature over the child's id
//! and that the child attenuates the parent. Slot `s` of the registry tree holds
//! `leafHash(s, id, flag)` with `flag = 0` while the grant stands and `1` after
//! [`CapRegistry::revoke`]; an empty slot holds the zero digest. A verifier needs only the root
//! ([`CapRegistry::root`]), not the registry. A presentation is bound to its holder by a PQ
//! signature of the leaf holder over the verifier's context ([`CapPresentation`]).

use std::collections::{BTreeMap, HashMap, HashSet};
use std::fmt;

use dsig_binfield::BinZkProfile;
use dsig_compress::{
    SecurityTier, SlabCircuitSlbzError, SlabCircuitSlbzProof, prove_slab_circuit_slbz_v2,
    verify_slab_circuit_slbz_v2,
};
use dsig_field::keccak::{DIGEST_BYTES, turboshake256};
use dsig_field::rng::XofRng;
use dsig_slab::blinded_port::{digest50_pub_words, turboshake12_commit_trace};
use dsig_slab::slab_circuit::{
    LoadedSlabCircuit, SlabCircuitError, SlabCircuitProof, prove_slab_circuit, verify_slab_circuit,
};

use crate::tab::{
    Digest32, PartyId, PqSignature, PqVerifierKey, TabError, TabSigner, WireReader, decode_signature, decode_verifier_key,
    encode_signature, encode_verifier_key,
};

/// `SLBC` v1 bytes Lean emits for `capFoldSlabCircuit 4`
/// (SHA-256 `644f4aa3ecf48e6028060f1dac024bee880995858817c639893050edf4a81da5`).
pub const CAP_ATTENUATION_D4_SLBC: &[u8] = include_bytes!("../../panzk-zkvm/descriptors/cap_attenuation_d4.slbc");

/// Hops folded by [`CAP_ATTENUATION_D4_SLBC`].
pub const CAP_FOLD_DEPTH: usize = 4;
/// Levels of the registry tree (Lean `regDepth`).
pub const CAP_REGISTRY_DEPTH: usize = 16;
/// Registry slots.
pub const CAP_REGISTRY_SLOTS: usize = 1 << CAP_REGISTRY_DEPTH;

/// A 50-byte digest as its 7 circuit words (6 little-endian words and the 16-bit tail).
pub type RegDigest = [u64; 7];

/// Prefix of every capability digest preimage (`capTag`).
const CAP_TAG: &[u8] = b"QSAG.CAPFOLD/v1";
/// Prefix of registry leaf preimages (`leafTag`).
const LEAF_TAG: &[u8] = b"QSAG.CAPREG.LEAF/v1";
/// Prefix of registry node preimages (`nodeTag`).
const NODE_TAG: &[u8] = b"QSAG.CAPREG.NODE/v1";
/// `TurboSHAKE256` domain byte of every circuit digest (`capDomain`).
const CAP_DOMAIN: u8 = 0x1F;
const DOM_CAP_GRANT: &[u8] = b"QSAG.CAPFOLD.GRANT/v1";
const DOM_CAP_REVOKE: &[u8] = b"QSAG.CAPFOLD.REVOKE/v1";
const DOM_CAP_PRESENT: &[u8] = b"QSAG.CAPFOLD.PRESENT/v1";
const CONTEXT_TAG: &[u8] = b"panzk-zkvm/cap-fold/v1";
const PROFILE: BinZkProfile = BinZkProfile::Standard128;

// Word layout of `capFoldSlabCircuit` (Lean `rootC`, `stRec`, `stDg`, `hb`, `lvB` and the
// per-hop offsets).
const REC_LEN: usize = 14;
const ROOT_REC: usize = 7;
const ROOT_C: usize = 21;
const COMMIT_WORDS: usize = 326;
const HOP_BASE: usize = 347;
const LVL_W: usize = 348;
const HOP_LEVELS: usize = 693;
const HOP_W: usize = HOP_LEVELS + LVL_W * CAP_REGISTRY_DEPTH;
const NUM_WORDS: usize = HOP_BASE + HOP_W * CAP_FOLD_DEPTH;
const PUB_IO_LEN: usize = 7 + 4 + 4 + 7;
// Offsets inside a hop block.
const H_GRANT: usize = 1;
const H_GRANT_C: usize = 15;
const H_SLOT: usize = 341;
const H_FLAG: usize = 342;
const H_LEAF_C: usize = 343;
const H_ATT: usize = 669;
const H_REC: usize = 675;
const H_DG: usize = 689;

/// Errors of registry admission, witness assembly, proving and verification.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CapFoldError {
    /// The pinned descriptor does not have the layout this file fills.
    Descriptor(&'static str),
    /// More hops than [`CAP_FOLD_DEPTH`].
    ChainTooLong,
    /// Hop `i` does not name its parent's id.
    BrokenLink(usize),
    /// Hop `i` widens its parent's budget interval, expiry or operations.
    NotAttenuation(usize),
    /// Hop `i`'s id is not in its registry slot.
    NotRegistered(usize),
    /// Hop `i`'s registry slot is revoked.
    Revoked(usize),
    /// The parent of an admitted grant is neither a root nor a registered, unrevoked grant.
    UnknownParent,
    /// The signer is not the parent's holder.
    HolderMismatch,
    BadSignature,
    RegistryFull,
    DuplicateGrant,
    UnknownSlot,
    Signing(TabError),
    Circuit(SlabCircuitError),
    Slbz(SlabCircuitSlbzError),
}

impl fmt::Display for CapFoldError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

fn party_words(id: &PartyId) -> [u64; 4] {
    core::array::from_fn(|j| u64::from_le_bytes(id[8 * j..8 * j + 8].try_into().unwrap()))
}

fn words_bytes32(words: &[u64; 4]) -> Digest32 {
    let mut out = [0u8; 32];
    for (chunk, w) in out.chunks_exact_mut(8).zip(words) {
        chunk.copy_from_slice(&w.to_le_bytes());
    }
    out
}

fn tagged_preimage(tag: &[u8], words: &[u64]) -> Vec<u8> {
    let mut msg = Vec::with_capacity(tag.len() + 8 * words.len());
    msg.extend_from_slice(tag);
    for w in words {
        msg.extend_from_slice(&w.to_le_bytes());
    }
    msg
}

/// Lean `wordHash tag words`.
fn word_hash(tag: &[u8], words: &[u64]) -> RegDigest {
    let mut out = [0u8; DIGEST_BYTES];
    turboshake256(&tagged_preimage(tag, words), CAP_DOMAIN, &mut out);
    digest50_pub_words(&out)
}

/// The words of a registry leaf message: slot, id, revocation flag.
fn leaf_words(slot: usize, id: &[u64; 4], flag: u64) -> [u64; 6] {
    [slot as u64, id[0], id[1], id[2], id[3], flag]
}

/// Lean `leafHash`.
fn leaf_hash(slot: usize, id: &[u64; 4], flag: u64) -> RegDigest {
    word_hash(LEAF_TAG, &leaf_words(slot, id, flag))
}

/// Lean `nodeHash`.
fn node_hash(l: &RegDigest, r: &RegDigest) -> RegDigest {
    let mut words = [0u64; 14];
    words[..7].copy_from_slice(l);
    words[7..].copy_from_slice(r);
    word_hash(NODE_TAG, &words)
}

/// One level of an authentication path, bottom level first: whether the current digest is the
/// right child, and its sibling.
pub type PathStep = (bool, RegDigest);

/// A capability record (Lean: the 14 words of a record).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct CapRecord {
    /// The parent's id (first 4 words of its digest); a root names whatever its authority chose.
    pub parent: [u64; 4],
    /// The holder's 256-bit party id ([`PqVerifierKey::party_id`]).
    pub holder: [u64; 4],
    pub offset: u64,
    pub budget: u64,
    pub expiry_era: u64,
    pub ops_mask: u64,
    pub salt: [u64; 2],
}

impl CapRecord {
    /// A root capability over `[offset, offset + budget)` held by `holder`.
    pub fn root(holder: &PartyId, offset: u64, budget: u64, expiry_era: u64, ops_mask: u64, salt: [u64; 2]) -> Self {
        Self { parent: [0; 4], holder: party_words(holder), offset, budget, expiry_era, ops_mask, salt }
    }

    /// A child of `parent` held by `holder`; [`Self::attenuates`] decides whether it is admissible.
    pub fn child_of(
        parent: &CapRecord,
        holder: &PartyId,
        offset: u64,
        budget: u64,
        expiry_era: u64,
        ops_mask: u64,
        salt: [u64; 2],
    ) -> Self {
        Self { parent: parent.cap_id(), holder: party_words(holder), offset, budget, expiry_era, ops_mask, salt }
    }

    /// The 14 record words, in circuit order.
    pub fn words(&self) -> [u64; REC_LEN] {
        let mut w = [0u64; REC_LEN];
        w[..4].copy_from_slice(&self.parent);
        w[4..8].copy_from_slice(&self.holder);
        w[8] = self.offset;
        w[9] = self.budget;
        w[10] = self.expiry_era;
        w[11] = self.ops_mask;
        w[12..].copy_from_slice(&self.salt);
        w
    }

    fn preimage(&self) -> Vec<u8> {
        tagged_preimage(CAP_TAG, &self.words())
    }

    /// `capDigest`: the 50-byte one-block `TurboSHAKE256` digest of the record.
    pub fn digest50(&self) -> [u8; DIGEST_BYTES] {
        let mut out = [0u8; DIGEST_BYTES];
        turboshake256(&self.preimage(), CAP_DOMAIN, &mut out);
        out
    }

    /// `capId`: the first 4 words of [`Self::digest50`].
    pub fn cap_id(&self) -> [u64; 4] {
        let d = digest50_pub_words(&self.digest50());
        [d[0], d[1], d[2], d[3]]
    }

    /// Lean `Attenuates parent self`, over the naturals.
    pub fn attenuates(&self, parent: &CapRecord) -> bool {
        let end = |r: &CapRecord| u128::from(r.offset) + u128::from(r.budget);
        self.budget <= parent.budget
            && parent.offset <= self.offset
            && end(self) <= end(parent)
            && self.expiry_era <= parent.expiry_era
            && self.ops_mask & !parent.ops_mask == 0
    }
}

#[derive(Clone, Debug)]
struct RegistryEntry {
    record: CapRecord,
    grantor: PartyId,
    revoked: bool,
}

/// The grant registry: admitted grants in slot order and the Merkle tree over their leaves.
///
/// Grow-only: a slot, once filled, keeps its id, and a revocation, once made, stays. The tree is
/// sparse: only subtrees holding an admitted slot are stored; every other node is the digest of
/// an empty subtree of its height.
#[derive(Clone, Debug)]
pub struct CapRegistry {
    roots: HashSet<CapRecord>,
    /// Revocation changes the leaf flag but never frees its id.
    slots: HashMap<[u64; 4], usize>,
    entries: Vec<RegistryEntry>,
    /// Node `(level, index)` of every non-empty subtree; level `0` is the leaves.
    nodes: BTreeMap<(usize, usize), RegDigest>,
    /// The digest of an empty subtree of each height (Lean `emptyLeaf` at height `0`).
    empty: [RegDigest; CAP_REGISTRY_DEPTH + 1],
}

impl Default for CapRegistry {
    fn default() -> Self {
        Self::new()
    }
}

impl CapRegistry {
    pub fn new() -> Self {
        let mut empty = [[0u64; 7]; CAP_REGISTRY_DEPTH + 1];
        for k in 0..CAP_REGISTRY_DEPTH {
            empty[k + 1] = node_hash(&empty[k], &empty[k]);
        }
        Self { roots: HashSet::new(), slots: HashMap::new(), entries: Vec::new(), nodes: BTreeMap::new(), empty }
    }

    /// Trust `root` as a parent for admissions (its digest is what verifiers pin).
    pub fn add_root(&mut self, root: CapRecord) {
        self.roots.insert(root);
    }

    fn node(&self, level: usize, index: usize) -> RegDigest {
        self.nodes.get(&(level, index)).copied().unwrap_or(self.empty[level])
    }

    /// Set leaf `slot` and recompute the nodes above it.
    fn set_leaf(&mut self, slot: usize, leaf: RegDigest) {
        self.nodes.insert((0, slot), leaf);
        let mut index = slot;
        for level in 1..=CAP_REGISTRY_DEPTH {
            index >>= 1;
            let h = node_hash(&self.node(level - 1, 2 * index), &self.node(level - 1, 2 * index + 1));
            self.nodes.insert((level, index), h);
        }
    }

    /// The 7-word registry root, the only part of the registry a verifier needs (Lean
    /// `regRootOf`).
    pub fn root(&self) -> RegDigest {
        self.node(CAP_REGISTRY_DEPTH, 0)
    }

    /// The authentication path of `slot`, bottom level first.
    pub fn path(&self, slot: usize) -> [PathStep; CAP_REGISTRY_DEPTH] {
        core::array::from_fn(|t| {
            let index = slot >> t;
            (index & 1 == 1, self.node(t, index ^ 1))
        })
    }

    fn known_parent(&self, parent: &CapRecord, id: &[u64; 4]) -> bool {
        self.roots.contains(parent) || self.slots.get(id).is_some_and(|&i| {
            let entry = &self.entries[i];
            entry.record == *parent && !entry.revoked
        })
    }

    /// The digest the parent holder signs to admit `child`.
    pub fn grant_digest(child: &CapRecord) -> Digest32 {
        words_bytes32(&child.cap_id())
    }

    /// Sign the admission of `child` with the parent holder's key.
    pub fn sign_grant(parent_signer: &mut TabSigner, child: &CapRecord) -> Result<PqSignature, CapFoldError> {
        parent_signer.sign(DOM_CAP_GRANT, &Self::grant_digest(child)).map_err(CapFoldError::Signing)
    }

    /// Admit `child` of `parent` on the parent holder's signature; returns the registry slot.
    pub fn admit(
        &mut self,
        parent: &CapRecord,
        child: &CapRecord,
        parent_vk: &PqVerifierKey,
        signature: &PqSignature,
    ) -> Result<usize, CapFoldError> {
        let parent_id = parent.cap_id();
        if !self.known_parent(parent, &parent_id) {
            return Err(CapFoldError::UnknownParent);
        }
        let grantor = parent_vk.party_id();
        if party_words(&grantor) != parent.holder {
            return Err(CapFoldError::HolderMismatch);
        }
        if child.parent != parent_id {
            return Err(CapFoldError::BrokenLink(0));
        }
        if !child.attenuates(parent) {
            return Err(CapFoldError::NotAttenuation(0));
        }
        let id = child.cap_id();
        if !parent_vk.verify(DOM_CAP_GRANT, &words_bytes32(&id), signature) {
            return Err(CapFoldError::BadSignature);
        }
        if self.slots.contains_key(&id) {
            return Err(CapFoldError::DuplicateGrant);
        }
        if self.entries.len() == CAP_REGISTRY_SLOTS {
            return Err(CapFoldError::RegistryFull);
        }
        let slot = self.entries.len();
        self.entries.push(RegistryEntry { record: *child, grantor, revoked: false });
        self.slots.insert(id, slot);
        self.set_leaf(slot, leaf_hash(slot, &id, 0));
        Ok(slot)
    }

    /// The digest a grantor signs to revoke `slot`.
    pub fn revoke_digest(&self, slot: usize) -> Result<Digest32, CapFoldError> {
        let e = self.entries.get(slot).ok_or(CapFoldError::UnknownSlot)?;
        Ok(words_bytes32(&e.record.cap_id()))
    }

    /// Revoke `slot` on its grantor's signature: its leaf's flag becomes `1`.
    pub fn revoke(&mut self, slot: usize, grantor_vk: &PqVerifierKey, signature: &PqSignature) -> Result<(), CapFoldError> {
        let digest = self.revoke_digest(slot)?;
        if grantor_vk.party_id() != self.entries[slot].grantor {
            return Err(CapFoldError::HolderMismatch);
        }
        if !grantor_vk.verify(DOM_CAP_REVOKE, &digest, signature) {
            return Err(CapFoldError::BadSignature);
        }
        self.entries[slot].revoked = true;
        let id = self.entries[slot].record.cap_id();
        self.set_leaf(slot, leaf_hash(slot, &id, 1));
        Ok(())
    }

    /// Sign the revocation of `slot` with its grantor's key.
    pub fn sign_revoke(&self, grantor: &mut TabSigner, slot: usize) -> Result<PqSignature, CapFoldError> {
        grantor.sign(DOM_CAP_REVOKE, &self.revoke_digest(slot)?).map_err(CapFoldError::Signing)
    }

    pub fn is_revoked(&self, slot: usize) -> bool {
        self.entries.get(slot).is_some_and(|e| e.revoked)
    }

    /// The slot holding `record`, if admitted.
    pub fn slot_of(&self, record: &CapRecord) -> Option<usize> {
        self.slots.get(&record.cap_id()).copied().filter(|&i| self.entries[i].record == *record)
    }
}

/// The public statement of a folded attenuation proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CapFoldStatement {
    pub root_digest: [u8; DIGEST_BYTES],
    pub leaf_holder: PartyId,
    pub offset: u64,
    pub budget: u64,
    pub expiry_era: u64,
    pub ops_mask: u64,
    /// [`CapRegistry::root`] of the registry proved against.
    pub registry_root: RegDigest,
}

impl CapFoldStatement {
    /// `root ++ leaf ++ eff ++ registryRoot`, the circuit's public words in order.
    pub fn pub_io(&self) -> Vec<u64> {
        let mut io = Vec::with_capacity(PUB_IO_LEN);
        io.extend_from_slice(&digest50_pub_words(&self.root_digest));
        io.extend_from_slice(&party_words(&self.leaf_holder));
        io.extend_from_slice(&[self.offset, self.budget, self.expiry_era, self.ops_mask]);
        io.extend_from_slice(&self.registry_root);
        io
    }
}

/// A chain from a root through `hops.len() <= CAP_FOLD_DEPTH` admitted grants.
#[derive(Clone, Debug)]
pub struct CapChain {
    pub root: CapRecord,
    pub hops: Vec<CapRecord>,
}

impl CapChain {
    pub fn leaf(&self) -> &CapRecord {
        self.hops.last().unwrap_or(&self.root)
    }
}

/// A folded attenuation proof plus the leaf holder's signature over the verifier's context.
#[derive(Clone, Debug)]
pub struct CapPresentation {
    pub statement: CapFoldStatement,
    pub proof: SlabCircuitProof,
    pub holder_vk: PqVerifierKey,
    pub holder_signature: PqSignature,
}

/// Leading bytes of [`CapPresentation::to_wire_bytes`].
const PRESENTATION_MAGIC: &[u8; 8] = b"QCAPPRS1";

impl CapPresentation {
    /// `QCAPPRS1`; the statement (the root's 50-byte digest, the leaf holder's 32-byte party id,
    /// offset, budget, expiry era, operations mask and the 7 registry-root words, each word
    /// little-endian); the holder's verifying key and signature in the encodings of
    /// [`crate::tab`]; then the proof ([`SlabCircuitProof::to_wire_bytes`]) behind its 4-byte
    /// little-endian length.
    pub fn to_wire_bytes(&self) -> Vec<u8> {
        let st = &self.statement;
        let proof = self.proof.to_wire_bytes();
        let mut out = Vec::with_capacity(8 + DIGEST_BYTES + 32 + 8 * 11 + 4 + proof.len() + 4096);
        out.extend_from_slice(PRESENTATION_MAGIC);
        out.extend_from_slice(&st.root_digest);
        out.extend_from_slice(&st.leaf_holder);
        for w in [st.offset, st.budget, st.expiry_era, st.ops_mask].iter().chain(&st.registry_root) {
            out.extend_from_slice(&w.to_le_bytes());
        }
        encode_verifier_key(&self.holder_vk, &mut out);
        encode_signature(&self.holder_signature, &mut out);
        out.extend_from_slice(&(proof.len() as u32).to_le_bytes());
        out.extend_from_slice(&proof);
        out
    }

    /// The presentation whose [`Self::to_wire_bytes`] is exactly `bytes`; `None` for anything
    /// else (a short or long input, a key or signature of the wrong length, a proof that is not
    /// one canonical `SLP1` proof of at most [`SlabCircuitProof::MAX_WIRE_BYTES`]). Decoding
    /// checks none of what [`CapFoldCircuit::verify`] checks.
    pub fn from_wire_bytes(bytes: &[u8]) -> Option<Self> {
        let mut r = WireReader::new(bytes);
        r.expect_magic(PRESENTATION_MAGIC).ok()?;
        let root_digest: [u8; DIGEST_BYTES] = r.read_slice(DIGEST_BYTES).ok()?.try_into().ok()?;
        let leaf_holder = r.read_array32().ok()?;
        let mut words = [0u64; 11];
        for w in &mut words {
            *w = r.read_u64().ok()?;
        }
        let holder_vk = decode_verifier_key(&mut r).ok()?;
        let holder_signature = decode_signature(&mut r).ok()?;
        let len = r.read_u32().ok()? as usize;
        let proof = SlabCircuitProof::from_wire_bytes(r.read_slice(len).ok()?).ok()?;
        r.finish().ok()?;
        let [offset, budget, expiry_era, ops_mask, registry_root @ ..] = words;
        let statement = CapFoldStatement { root_digest, leaf_holder, offset, budget, expiry_era, ops_mask, registry_root };
        Some(Self { statement, proof, holder_vk, holder_signature })
    }
}

/// Folded attenuation presentation compressed under end-to-end zero-knowledge `SLBZ` v2
/// (`Ring243` Tier-0 + `Ring71` `LNP-Lite` + `OuterLab`).
#[derive(Clone, Debug)]
pub struct CapSlbzPresentation {
    pub statement: CapFoldStatement,
    pub proof: SlabCircuitSlbzProof,
    pub holder_vk: PqVerifierKey,
    pub holder_signature: PqSignature,
}

/// The pinned circuit.
pub struct CapFoldCircuit {
    circuit: LoadedSlabCircuit,
}

fn presentation_digest(context: &[u8], statement: &CapFoldStatement) -> Digest32 {
    let mut msg = Vec::with_capacity(8 + context.len() + 8 * PUB_IO_LEN);
    msg.extend_from_slice(&(context.len() as u64).to_le_bytes());
    msg.extend_from_slice(context);
    for w in statement.pub_io() {
        msg.extend_from_slice(&w.to_le_bytes());
    }
    let mut out = [0u8; 32];
    turboshake256(&msg, CAP_DOMAIN, &mut out);
    out
}

fn proof_context(context: &[u8]) -> Vec<u8> {
    [CONTEXT_TAG, context].concat()
}

/// Write the commitment gadget trace of the one-block message `msg` at `base`; returns its digest.
fn put_commit(w: &mut [u64], base: usize, msg: &[u8], what: &'static str) -> Result<RegDigest, CapFoldError> {
    let trace = turboshake12_commit_trace(msg, CAP_DOMAIN).ok_or(CapFoldError::Descriptor(what))?;
    w[base..base + COMMIT_WORDS].copy_from_slice(&trace);
    Ok(core::array::from_fn(|k| if k < 6 { trace[300 + k] } else { trace[325] }))
}

/// Fill hop `hb`'s leaf (`slot`, `id`, `flag`) and its authentication path; returns the top.
fn put_membership(
    w: &mut [u64],
    hb: usize,
    slot: usize,
    id: &[u64; 4],
    flag: u64,
    path: &[PathStep; CAP_REGISTRY_DEPTH],
) -> Result<RegDigest, CapFoldError> {
    w[hb + H_SLOT] = slot as u64;
    w[hb + H_FLAG] = flag;
    let mut cur = put_commit(w, hb + H_LEAF_C, &tagged_preimage(LEAF_TAG, &leaf_words(slot, id, flag)), "leaf preimage")?;
    for (t, (right, sib)) in path.iter().enumerate() {
        let lv = hb + HOP_LEVELS + LVL_W * t;
        let (l, r) = if *right { (sib, &cur) } else { (&cur, sib) };
        let mut msg = [0u64; 14];
        msg[..7].copy_from_slice(l);
        msg[7..].copy_from_slice(r);
        w[lv] = if *right { u64::MAX } else { 0 };
        w[lv + 1..lv + 8].copy_from_slice(sib);
        w[lv + 8..lv + 22].copy_from_slice(&msg);
        cur = put_commit(w, lv + 22, &tagged_preimage(NODE_TAG, &msg), "node preimage")?;
    }
    Ok(cur)
}

impl CapFoldCircuit {
    /// Load [`CAP_ATTENUATION_D4_SLBC`] and check its shape against this file's layout.
    pub fn load() -> Result<Self, CapFoldError> {
        let circuit = LoadedSlabCircuit::from_slbc_bytes(CAP_ATTENUATION_D4_SLBC).map_err(CapFoldError::Circuit)?;
        if circuit.num_words() != NUM_WORDS {
            return Err(CapFoldError::Descriptor("word count"));
        }
        if circuit.pub_io_len() != PUB_IO_LEN {
            return Err(CapFoldError::Descriptor("public word count"));
        }
        Ok(Self { circuit })
    }

    /// The witness and public statement of `chain` against `registry`. Active hops come first;
    /// the remaining hops pass the leaf through unchanged.
    pub fn witness(&self, chain: &CapChain, registry: &CapRegistry) -> Result<(Vec<u64>, CapFoldStatement), CapFoldError> {
        if chain.hops.len() > CAP_FOLD_DEPTH {
            return Err(CapFoldError::ChainTooLong);
        }
        let registry_root = registry.root();
        let mut w = vec![0u64; NUM_WORDS];
        w[..7].copy_from_slice(&registry_root);
        w[ROOT_REC..ROOT_REC + REC_LEN].copy_from_slice(&chain.root.words());
        put_commit(&mut w, ROOT_C, &chain.root.preimage(), "root preimage")?;

        let mut cur = chain.root;
        let mut cur_id = cur.cap_id();
        for i in 0..CAP_FOLD_DEPTH {
            let hb = HOP_BASE + HOP_W * i;
            let (active, g, slot) = match chain.hops.get(i) {
                Some(g) => {
                    if g.parent != cur_id {
                        return Err(CapFoldError::BrokenLink(i));
                    }
                    let slot = registry.slot_of(g).ok_or(CapFoldError::NotRegistered(i))?;
                    if registry.is_revoked(slot) {
                        return Err(CapFoldError::Revoked(i));
                    }
                    (true, *g, slot)
                }
                None => (false, CapRecord { parent: cur_id, ..cur }, 0),
            };
            if !g.attenuates(&cur) {
                return Err(CapFoldError::NotAttenuation(i));
            }
            w[hb] = if active { u64::MAX } else { 0 };
            w[hb + H_GRANT..hb + H_GRANT + REC_LEN].copy_from_slice(&g.words());
            put_commit(&mut w, hb + H_GRANT_C, &g.preimage(), "grant preimage")?;
            let top = put_membership(&mut w, hb, slot, &g.cap_id(), 0, &registry.path(slot))?;
            if active && top != registry_root {
                return Err(CapFoldError::NotRegistered(i));
            }
            let g_end = g.offset.checked_add(g.budget).ok_or(CapFoldError::NotAttenuation(i))?;
            let p_end = cur.offset.checked_add(cur.budget).ok_or(CapFoldError::NotAttenuation(i))?;
            let att = hb + H_ATT;
            w[att] = cur.budget - g.budget;
            w[att + 1] = g.offset - cur.offset;
            w[att + 2] = g_end;
            w[att + 3] = p_end;
            w[att + 4] = p_end - g_end;
            w[att + 5] = cur.expiry_era - g.expiry_era;
            if active {
                cur = g;
                cur_id = g.cap_id();
            }
            w[hb + H_REC..hb + H_REC + REC_LEN].copy_from_slice(&cur.words());
            w[hb + H_DG..hb + H_DG + 4].copy_from_slice(&cur_id);
        }

        let leaf = cur;
        let statement = CapFoldStatement {
            root_digest: chain.root.digest50(),
            leaf_holder: words_bytes32(&leaf.holder),
            offset: leaf.offset,
            budget: leaf.budget,
            expiry_era: leaf.expiry_era,
            ops_mask: leaf.ops_mask,
            registry_root,
        };
        Ok((w, statement))
    }

    /// Check a witness directly against the circuit's constraints.
    pub fn check(&self, statement: &CapFoldStatement, witness: &[u64]) -> Result<(), CapFoldError> {
        self.circuit.check_witness(&statement.pub_io(), witness).map_err(CapFoldError::Circuit)
    }

    /// Prove `chain` against `registry` and sign the presentation with the leaf holder's key.
    pub fn present(
        &self,
        chain: &CapChain,
        registry: &CapRegistry,
        holder: &mut TabSigner,
        context: &[u8],
        seed: [u8; 32],
    ) -> Result<CapPresentation, CapFoldError> {
        let (witness, statement) = self.witness(chain, registry)?;
        let holder_vk = holder.verifier_key();
        if holder_vk.party_id() != statement.leaf_holder {
            return Err(CapFoldError::HolderMismatch);
        }
        let mut rng = XofRng::from_seed(seed);
        let proof = prove_slab_circuit(
            &self.circuit,
            &statement.pub_io(),
            &witness,
            &proof_context(context),
            PROFILE,
            dsig_binfield::Destination::Offchain,
            &mut rng,
        )
        .map_err(CapFoldError::Circuit)?;
        let holder_signature =
            holder.sign(DOM_CAP_PRESENT, &presentation_digest(context, &statement)).map_err(CapFoldError::Signing)?;
        Ok(CapPresentation { statement, proof, holder_vk, holder_signature })
    }

    /// Verify a presentation against the verifier's pinned root digest, the registry root it
    /// currently accepts and its `context`. Returns the effective
    /// `(offset, budget, expiry_era, ops_mask)`.
    pub fn verify(
        &self,
        presentation: &CapPresentation,
        root_digest: &[u8; DIGEST_BYTES],
        registry_root: &RegDigest,
        context: &[u8],
    ) -> Result<(u64, u64, u64, u64), CapFoldError> {
        let st = &presentation.statement;
        if st.root_digest != *root_digest || st.registry_root != *registry_root {
            return Err(CapFoldError::Descriptor("statement is not the verifier's snapshot"));
        }
        if presentation.holder_vk.party_id() != st.leaf_holder {
            return Err(CapFoldError::HolderMismatch);
        }
        if !presentation.holder_vk.verify(
            DOM_CAP_PRESENT,
            &presentation_digest(context, st),
            &presentation.holder_signature,
        ) {
            return Err(CapFoldError::BadSignature);
        }
        verify_slab_circuit(&self.circuit, &st.pub_io(), &proof_context(context), PROFILE, dsig_binfield::Destination::Offchain, &presentation.proof)
            .map_err(CapFoldError::Circuit)?;
        Ok((st.offset, st.budget, st.expiry_era, st.ops_mask))
    }

    /// Prove `chain` against `registry` under `SLBZ` v2 (`Ring71`) at `tier` and sign the
    /// presentation with the leaf holder's key.
    pub fn present_slbz_v2(
        &self,
        chain: &CapChain,
        registry: &CapRegistry,
        holder: &mut TabSigner,
        context: &[u8],
        tier: SecurityTier,
        seed: [u8; 32],
    ) -> Result<CapSlbzPresentation, CapFoldError> {
        let (witness, statement) = self.witness(chain, registry)?;
        let holder_vk = holder.verifier_key();
        if holder_vk.party_id() != statement.leaf_holder {
            return Err(CapFoldError::HolderMismatch);
        }
        let mut rng = XofRng::from_seed(seed);
        let proof = prove_slab_circuit_slbz_v2(
            &self.circuit,
            &statement.pub_io(),
            &witness,
            &proof_context(context),
            tier,
            &mut rng,
        )
        .map_err(CapFoldError::Slbz)?;
        let holder_signature =
            holder.sign(DOM_CAP_PRESENT, &presentation_digest(context, &statement)).map_err(CapFoldError::Signing)?;
        Ok(CapSlbzPresentation { statement, proof, holder_vk, holder_signature })
    }

    /// Verify an `SLBZ` v2 capability presentation at `tier` against `root_digest`, `registry_root`,
    /// and `context`. Returns the effective `(offset, budget, expiry_era, ops_mask)`.
    pub fn verify_slbz_v2(
        &self,
        presentation: &CapSlbzPresentation,
        root_digest: &[u8; DIGEST_BYTES],
        registry_root: &RegDigest,
        context: &[u8],
        tier: SecurityTier,
    ) -> Result<(u64, u64, u64, u64), CapFoldError> {
        let st = &presentation.statement;
        if st.root_digest != *root_digest || st.registry_root != *registry_root {
            return Err(CapFoldError::Descriptor("statement is not the verifier's snapshot"));
        }
        if presentation.holder_vk.party_id() != st.leaf_holder {
            return Err(CapFoldError::HolderMismatch);
        }
        if !presentation.holder_vk.verify(
            DOM_CAP_PRESENT,
            &presentation_digest(context, st),
            &presentation.holder_signature,
        ) {
            return Err(CapFoldError::BadSignature);
        }
        verify_slab_circuit_slbz_v2(&self.circuit, &st.pub_io(), &proof_context(context), tier, &presentation.proof)
            .map_err(CapFoldError::Slbz)?;
        Ok((st.offset, st.budget, st.expiry_era, st.ops_mask))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const OPS_ALL: u64 = 0b1111;

    struct World {
        registry: CapRegistry,
        signers: Vec<TabSigner>,
        root: CapRecord,
        chain: Vec<CapRecord>,
    }

    /// Root held by signer 0; grant `i` is held by signer `i + 1`, each narrower than the last.
    fn world(hops: usize) -> World {
        let mut signers: Vec<TabSigner> = (0..=hops as u8).map(|i| TabSigner::mldsa44([i + 1; 32])).collect();
        let mut registry = CapRegistry::new();
        let root = CapRecord::root(&signers[0].party_id(), 0, 1_000_000, 500, OPS_ALL, [7, 8]);
        registry.add_root(root);
        let mut parent = root;
        let mut chain = Vec::new();
        for i in 0..hops {
            let child = CapRecord::child_of(
                &parent,
                &signers[i + 1].party_id(),
                parent.offset + 10,
                parent.budget / 2,
                parent.expiry_era - 1,
                parent.ops_mask & !(1 << i),
                [i as u64, 99],
            );
            let sig = CapRegistry::sign_grant(&mut signers[i], &child).unwrap();
            registry.admit(&parent, &child, &signers[i].verifier_key(), &sig).unwrap();
            chain.push(child);
            parent = child;
        }
        World { registry, signers, root, chain }
    }

    #[test]
    fn descriptor_loads_with_layout_shape() {
        CapFoldCircuit::load().unwrap();
    }

    #[test]
    fn revoked_grant_keeps_its_slot_and_id() {
        let mut wd = world(1);
        let vk = wd.signers[0].verifier_key();
        let sig = wd.registry.sign_revoke(&mut wd.signers[0], 0).unwrap();
        wd.registry.revoke(0, &vk, &sig).unwrap();
        let child = &wd.chain[0];
        assert_eq!(wd.registry.slot_of(child), Some(0));
        let grant = CapRegistry::sign_grant(&mut wd.signers[0], child).unwrap();
        assert_eq!(wd.registry.admit(&wd.root, child, &vk, &grant), Err(CapFoldError::DuplicateGrant));
    }

    #[test]
    fn registry_paths_reach_the_root_and_empty_subtrees_chain() {
        let wd = world(3);
        let reg = &wd.registry;
        assert_eq!(CapRegistry::new().root(), reg.empty[CAP_REGISTRY_DEPTH]);
        for (slot, g) in wd.chain.iter().enumerate() {
            let mut cur = leaf_hash(slot, &g.cap_id(), 0);
            for (right, sib) in reg.path(slot) {
                cur = if right { node_hash(&sib, &cur) } else { node_hash(&cur, &sib) };
            }
            assert_eq!(cur, reg.root());
        }
    }

    #[test]
    fn witnesses_satisfy_the_circuit_at_every_length() {
        let c = CapFoldCircuit::load().unwrap();
        let wd = world(CAP_FOLD_DEPTH);
        for k in 0..=CAP_FOLD_DEPTH {
            let chain = CapChain { root: wd.root, hops: wd.chain[..k].to_vec() };
            let (w, st) = c.witness(&chain, &wd.registry).unwrap();
            c.check(&st, &w).unwrap();
        }
    }

    #[test]
    fn hop_count_is_not_in_the_statement() {
        let c = CapFoldCircuit::load().unwrap();
        let mut wd = world(1);
        // A second route to a leaf with the same holder and caveats, three grants long.
        let leaf1 = wd.chain[0];
        let mut parent = wd.root;
        let mut long = Vec::new();
        let mids: Vec<TabSigner> = (40..42u8).map(|i| TabSigner::mldsa44([i; 32])).collect();
        let holders = [mids[0].party_id(), mids[1].party_id(), words_bytes32(&leaf1.holder)];
        let mut grantors = vec![core::mem::replace(&mut wd.signers[0], TabSigner::mldsa44([0; 32]))];
        grantors.extend(mids);
        for (h, holder) in holders.iter().enumerate() {
            let child =
                CapRecord::child_of(&parent, holder, leaf1.offset, leaf1.budget, leaf1.expiry_era, leaf1.ops_mask, [h as u64, 5]);
            let sig = CapRegistry::sign_grant(&mut grantors[h], &child).unwrap();
            wd.registry.admit(&parent, &child, &grantors[h].verifier_key(), &sig).unwrap();
            long.push(child);
            parent = child;
        }
        let (_, short_st) = c.witness(&CapChain { root: wd.root, hops: vec![leaf1] }, &wd.registry).unwrap();
        let (w, long_st) = c.witness(&CapChain { root: wd.root, hops: long }, &wd.registry).unwrap();
        c.check(&long_st, &w).unwrap();
        assert_eq!(short_st.pub_io(), long_st.pub_io());
    }

    #[test]
    fn revoked_or_unregistered_or_widened_hops_are_refused() {
        let c = CapFoldCircuit::load().unwrap();
        let mut wd = world(2);
        let slot = wd.registry.slot_of(&wd.chain[1]).unwrap();
        let sig = wd.registry.sign_revoke(&mut wd.signers[1], slot).unwrap();
        wd.registry.revoke(slot, &wd.signers[1].verifier_key(), &sig).unwrap();
        let chain = CapChain { root: wd.root, hops: wd.chain.clone() };
        assert_eq!(c.witness(&chain, &wd.registry).unwrap_err(), CapFoldError::Revoked(1));

        let wd = world(1);
        let mut wide = wd.chain[0];
        wide.budget += 1;
        let chain = CapChain { root: wd.root, hops: vec![wide] };
        assert_eq!(c.witness(&chain, &wd.registry).unwrap_err(), CapFoldError::NotRegistered(0));

        let mut wd = world(0);
        let wide = CapRecord::child_of(&wd.root, &wd.signers[0].party_id(), 0, 2_000_000, 500, OPS_ALL, [0, 0]);
        let sig = CapRegistry::sign_grant(&mut wd.signers[0], &wide).unwrap();
        assert_eq!(
            wd.registry.admit(&wd.root, &wide, &wd.signers[0].verifier_key(), &sig).unwrap_err(),
            CapFoldError::NotAttenuation(0)
        );
    }

    #[test]
    fn a_revoked_leaf_under_an_active_hop_fails_the_constraints() {
        let c = CapFoldCircuit::load().unwrap();
        let mut wd = world(1);
        let chain = CapChain { root: wd.root, hops: wd.chain.clone() };
        let (stale_w, _) = c.witness(&chain, &wd.registry).unwrap();
        let sig = wd.registry.sign_revoke(&mut wd.signers[0], 0).unwrap();
        wd.registry.revoke(0, &wd.signers[0].verifier_key(), &sig).unwrap();
        // The pre-revocation path no longer reaches the current root.
        let st = CapFoldStatement {
            root_digest: wd.root.digest50(),
            leaf_holder: words_bytes32(&wd.chain[0].holder),
            offset: wd.chain[0].offset,
            budget: wd.chain[0].budget,
            expiry_era: wd.chain[0].expiry_era,
            ops_mask: wd.chain[0].ops_mask,
            registry_root: wd.registry.root(),
        };
        let mut w = stale_w;
        w[..7].copy_from_slice(&st.registry_root);
        assert!(c.check(&st, &w).is_err());
        // The revoked leaf (flag 1) with its current path reaches the root, so only the
        // revocation flag row can fail.
        let top = put_membership(&mut w, HOP_BASE, 0, &wd.chain[0].cap_id(), 1, &wd.registry.path(0)).unwrap();
        assert_eq!(top, st.registry_root);
        assert!(c.check(&st, &w).is_err());
        // The same trace with the flag row's word forced to 0 but the revoked leaf kept fails the
        // leaf commitment instead.
        w[HOP_BASE + H_FLAG] = 0;
        assert!(c.check(&st, &w).is_err());
    }

    /// Two chains under one seed rekey the prover RNG differently (`slab_circuit::fill_table_words`),
    /// one chain repeats the same draws; and one seed with one chain gives one proof.
    #[test]
    fn presentation_blinds_are_bound_to_the_chain() {
        let c = CapFoldCircuit::load().unwrap();
        let blinds = |hops: usize| {
            let wd = world(hops);
            let chain = CapChain { root: wd.root, hops: wd.chain.clone() };
            let (w, st) = c.witness(&chain, &wd.registry).unwrap();
            let plan = c.circuit.build_plan(&st.pub_io()).unwrap();
            let stb = c.circuit.statement_bytes(&st.pub_io(), &proof_context(b"ctx"));
            let mut rng = XofRng::from_seed([0x54; 32]);
            let _ = c.circuit.fill_table_words(&plan, &w, &stb, &mut rng);
            (0..8).map(|_| rng.next_u64()).collect::<Vec<_>>()
        };
        assert_eq!(blinds(2), blinds(2));
        assert!(blinds(2).iter().zip(blinds(1)).all(|(a, b)| *a != b), "blinds shared across chains");
        let mut wd = world(2);
        let chain = CapChain { root: wd.root, hops: wd.chain.clone() };
        let p1 = c.present(&chain, &wd.registry, &mut wd.signers[2], b"ctx", [0x54; 32]).unwrap();
        let p2 = c.present(&chain, &wd.registry, &mut wd.signers[2], b"ctx", [0x54; 32]).unwrap();
        assert_eq!(p1.proof, p2.proof, "one seed, one chain: one proof");
    }

    #[test]
    fn presentation_round_trip_and_context_binding() {
        let c = CapFoldCircuit::load().unwrap();
        let mut wd = world(2);
        let chain = CapChain { root: wd.root, hops: wd.chain.clone() };
        let p = c.present(&chain, &wd.registry, &mut wd.signers[2], b"challenge-1", [3; 32]).unwrap();
        let root = wd.registry.root();
        let eff = c.verify(&p, &wd.root.digest50(), &root, b"challenge-1").unwrap();
        let leaf = wd.chain[1];
        assert_eq!(eff, (leaf.offset, leaf.budget, leaf.expiry_era, leaf.ops_mask));
        assert!(c.verify(&p, &wd.root.digest50(), &root, b"challenge-2").is_err());
        let mut other_root = wd.root.digest50();
        other_root[0] ^= 1;
        assert!(c.verify(&p, &other_root, &root, b"challenge-1").is_err());
        let mut other_reg = root;
        other_reg[0] ^= 1;
        assert!(c.verify(&p, &wd.root.digest50(), &other_reg, b"challenge-1").is_err());

        let wire = p.to_wire_bytes();
        let q = CapPresentation::from_wire_bytes(&wire).unwrap();
        assert_eq!(q.to_wire_bytes(), wire);
        assert_eq!(c.verify(&q, &wd.root.digest50(), &root, b"challenge-1").unwrap(), eff);
        assert!(CapPresentation::from_wire_bytes(&wire[..wire.len() - 1]).is_none());
        assert!(CapPresentation::from_wire_bytes(&[&wire[..], &[0]].concat()).is_none());
        let mut other_magic = wire.clone();
        other_magic[7] ^= 1;
        assert!(CapPresentation::from_wire_bytes(&other_magic).is_none());
    }

    #[test]
    fn presentation_slbz_v2_round_trip_and_measure() {
        let c = CapFoldCircuit::load().unwrap();
        let mut wd = world(2);
        let chain = CapChain { root: wd.root, hops: wd.chain.clone() };
        let tier = SecurityTier::Everyday80;
        let (_, st) = c.witness(&chain, &wd.registry).unwrap();
        let params = dsig_compress::slab_circuit_slbz_params(&c.circuit, &st.pub_io(), tier).unwrap();

        let t0 = std::time::Instant::now();
        let p = c.present_slbz_v2(&chain, &wd.registry, &mut wd.signers[2], b"challenge-slbz", tier, [9; 32]).unwrap();
        let prove_ms = t0.elapsed().as_secs_f64() * 1e3;

        let root = wd.registry.root();
        let t1 = std::time::Instant::now();
        let eff = c.verify_slbz_v2(&p, &wd.root.digest50(), &root, b"challenge-slbz", tier).unwrap();
        let verify_ms = t1.elapsed().as_secs_f64() * 1e3;

        let leaf = wd.chain[1];
        assert_eq!(eff, (leaf.offset, leaf.budget, leaf.expiry_era, leaf.ops_mask));
        assert!(c.verify_slbz_v2(&p, &wd.root.digest50(), &root, b"challenge-other", tier).is_err());
        assert!(c.verify_slbz_v2(&p, &wd.root.digest50(), &root, b"challenge-slbz", SecurityTier::Standard128).is_err());

        let sizes = p.proof.bytes(&params);
        std::eprintln!(
            "cap_fold SLBZ v2 [Everyday80]: bit_vars={} cop_bits={} | total={} B ({:.2} KiB) | \
             wire={} B ({:.2} KiB) | slbz_opening={} B ({:.2} KiB) | prove={:.1} ms verify={:.1} ms",
            params.bit_vars,
            params.shape.cop_bits_len,
            sizes.total(),
            sizes.total() as f64 / 1024.0,
            sizes.wire_total,
            sizes.wire_total as f64 / 1024.0,
            sizes.slbz_opening,
            sizes.slbz_opening as f64 / 1024.0,
            prove_ms,
            verify_ms,
        );
    }
}
