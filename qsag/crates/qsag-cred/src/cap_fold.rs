//! Folded capability attenuation: one zero-knowledge proof that a leaf capability descends from
//! a public root through at most [`CAP_FOLD_DEPTH`] registered, unrevoked, attenuating grants.
//!
//! **Circuit.** `PanZk.Authmesh.CapFold.capFoldSlabCircuit` (Lean) folds a root capability and
//! [`CAP_FOLD_DEPTH`] masked hops; `capFoldSlabCircuit_sat_implies_validUnrevokedAttenuation`
//! proves that every satisfying trace carries a root whose digest is public, a chain of
//! `n <= CAP_FOLD_DEPTH` grants each naming its parent's id, attenuating it in budget interval,
//! expiry and operations, registered in the public [`CapRegistry`] snapshot and not revoked in
//! its bitmap, and a leaf whose holder and caveats are public. Its `SLBC` v1 bytes are emitted
//! by Lean and checked in as [`CAP_ATTENUATION_D4_SLBC`]; [`dsig_slab::slab_circuit`] proves
//! and verifies them. This file builds no constraint: it fills the witness and assembles the
//! public statement.
//!
//! **What is public:** the root's 50-byte digest, the leaf holder's party id, the effective
//! offset, budget, expiry era and operations mask, the 256-bit revocation bitmap and the
//! registry of 256 capability ids. Hidden: every intermediate holder, budget, digest and
//! registry slot, and the number of hops (passthrough hops pad the chain to the circuit depth).
//!
//! **Where authority comes from.** A capability id enters the registry only through
//! [`CapRegistry::admit`], which checks the parent holder's PQ signature over the child's id
//! and that the child attenuates the parent. Registry slot `s` is bit `s` of the revocation
//! bitmap. A presentation is bound to its holder by a PQ signature of the leaf holder over the
//! verifier's context ([`CapPresentation`]).

use alloc::vec;
use alloc::vec::Vec;
use core::fmt;

use dsig_binfield::BinZkProfile;
use dsig_field::keccak::{DIGEST_BYTES, turboshake256};
use dsig_field::rng::XofRng;
use dsig_slab::blinded_port::{digest50_pub_words, turboshake12_commit_trace};
use dsig_slab::slab_circuit::{
    LoadedSlabCircuit, SlabCircuitError, SlabCircuitProof, prove_slab_circuit, verify_slab_circuit,
};
use dsig_slab::zk::ZkPcsMode;

use crate::tab::{Digest32, PartyId, PqSignature, PqVerifierKey, TabError, TabSigner};

/// `SLBC` v1 bytes Lean emits for `capFoldSlabCircuit 4`
/// (SHA-256 `7a2cef3e6d7fe905f01d06aee5d1db1408f41767d70a6d74ff43a196ceafef41`).
pub const CAP_ATTENUATION_D4_SLBC: &[u8] = include_bytes!("../descriptors/cap_attenuation_d4.slbc");

/// Hops folded by [`CAP_ATTENUATION_D4_SLBC`].
pub const CAP_FOLD_DEPTH: usize = 4;
/// Registry slots, one per revocation bit.
pub const CAP_REGISTRY_SLOTS: usize = 256;

/// Prefix of every capability digest preimage (`capTag`).
const CAP_TAG: &[u8] = b"QSAG.CAPFOLD/v1";
/// `TurboSHAKE256` domain byte of capability digests (`capDomain`).
const CAP_DOMAIN: u8 = 0x1F;
const DOM_CAP_GRANT: &[u8] = b"QSAG.CAPFOLD.GRANT/v1";
const DOM_CAP_REVOKE: &[u8] = b"QSAG.CAPFOLD.REVOKE/v1";
const DOM_CAP_PRESENT: &[u8] = b"QSAG.CAPFOLD.PRESENT/v1";
const CONTEXT_TAG: &[u8] = b"qsag-cred/cap-fold/v1";
const PROFILE: BinZkProfile = BinZkProfile::Standard128;
const PCS_MODE: ZkPcsMode = ZkPcsMode::CosetBaseFold;

// Word layout of `capFoldSlabCircuit` (Lean `stRec`, `stDg`, `hb` and the per-hop offsets).
const REC_LEN: usize = 14;
const REG_WORDS: usize = 4 * CAP_REGISTRY_SLOTS;
const REV_BASE: usize = 1024;
const ROOT_REC: usize = 1028;
const ROOT_C: usize = 1042;
const COMMIT_WORDS: usize = 326;
const HOP_BASE: usize = 1368;
const HOP_W: usize = 378;
const NUM_WORDS: usize = HOP_BASE + HOP_W * CAP_FOLD_DEPTH;
const PUB_IO_LEN: usize = 7 + 4 + 4 + 4 + REG_WORDS;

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

/// Word `j` of the one-hot mask of slot `s` (Lean `slotMask`).
fn slot_mask(slot: usize, j: usize) -> u64 {
    if j == slot / 64 { 1u64 << (slot % 64) } else { 0 }
}

/// A capability record (Lean: the 14 words of a record).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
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
        let mut msg = Vec::with_capacity(CAP_TAG.len() + 8 * REC_LEN);
        msg.extend_from_slice(CAP_TAG);
        for w in self.words() {
            msg.extend_from_slice(&w.to_le_bytes());
        }
        msg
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
}

/// The public grant registry and revocation bitmap a presentation is checked against.
///
/// Grow-only: a slot, once filled, keeps its id, and a revocation bit, once set, stays set.
#[derive(Clone, Debug, Default)]
pub struct CapRegistry {
    roots: Vec<CapRecord>,
    entries: Vec<RegistryEntry>,
    revoked: [u64; 4],
}

impl CapRegistry {
    pub fn new() -> Self {
        Self::default()
    }

    /// Trust `root` as a parent for admissions (its digest is what verifiers pin).
    pub fn add_root(&mut self, root: CapRecord) {
        if !self.roots.contains(&root) {
            self.roots.push(root);
        }
    }

    fn known_parent(&self, parent: &CapRecord) -> bool {
        self.roots.contains(parent)
            || self.entries.iter().enumerate().any(|(s, e)| e.record == *parent && !self.is_revoked(s))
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
        if !self.known_parent(parent) {
            return Err(CapFoldError::UnknownParent);
        }
        let grantor = parent_vk.party_id();
        if party_words(&grantor) != parent.holder {
            return Err(CapFoldError::HolderMismatch);
        }
        if child.parent != parent.cap_id() {
            return Err(CapFoldError::BrokenLink(0));
        }
        if !child.attenuates(parent) {
            return Err(CapFoldError::NotAttenuation(0));
        }
        if !parent_vk.verify(DOM_CAP_GRANT, &Self::grant_digest(child), signature) {
            return Err(CapFoldError::BadSignature);
        }
        let id = child.cap_id();
        if self.entries.iter().any(|e| e.record.cap_id() == id) {
            return Err(CapFoldError::DuplicateGrant);
        }
        if self.entries.len() == CAP_REGISTRY_SLOTS {
            return Err(CapFoldError::RegistryFull);
        }
        self.entries.push(RegistryEntry { record: *child, grantor });
        Ok(self.entries.len() - 1)
    }

    /// The digest a grantor signs to revoke `slot`.
    pub fn revoke_digest(&self, slot: usize) -> Result<Digest32, CapFoldError> {
        let e = self.entries.get(slot).ok_or(CapFoldError::UnknownSlot)?;
        Ok(words_bytes32(&e.record.cap_id()))
    }

    /// Revoke `slot` on its grantor's signature.
    pub fn revoke(&mut self, slot: usize, grantor_vk: &PqVerifierKey, signature: &PqSignature) -> Result<(), CapFoldError> {
        let digest = self.revoke_digest(slot)?;
        if grantor_vk.party_id() != self.entries[slot].grantor {
            return Err(CapFoldError::HolderMismatch);
        }
        if !grantor_vk.verify(DOM_CAP_REVOKE, &digest, signature) {
            return Err(CapFoldError::BadSignature);
        }
        self.revoked[slot / 64] |= 1u64 << (slot % 64);
        Ok(())
    }

    /// Sign the revocation of `slot` with its grantor's key.
    pub fn sign_revoke(&self, grantor: &mut TabSigner, slot: usize) -> Result<PqSignature, CapFoldError> {
        grantor.sign(DOM_CAP_REVOKE, &self.revoke_digest(slot)?).map_err(CapFoldError::Signing)
    }

    pub fn is_revoked(&self, slot: usize) -> bool {
        slot < CAP_REGISTRY_SLOTS && (self.revoked[slot / 64] >> (slot % 64)) & 1 == 1
    }

    /// The slot holding `record`, if admitted.
    pub fn slot_of(&self, record: &CapRecord) -> Option<usize> {
        self.entries.iter().position(|e| e.record == *record)
    }

    /// The 1024 public registry words (unfilled slots are zero).
    pub fn registry_words(&self) -> Vec<u64> {
        let mut out = vec![0u64; REG_WORDS];
        for (s, e) in self.entries.iter().enumerate() {
            out[4 * s..4 * s + 4].copy_from_slice(&e.record.cap_id());
        }
        out
    }

    /// The 256-bit revocation bitmap (bit `s` of word `s / 64` revokes slot `s`).
    pub fn revocation_words(&self) -> [u64; 4] {
        self.revoked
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
    pub revocation: [u64; 4],
    /// [`CapRegistry::registry_words`] of the snapshot proved against.
    pub registry: Vec<u64>,
}

impl CapFoldStatement {
    /// `root ++ leaf ++ eff ++ rev ++ reg`, the circuit's public words in order.
    pub fn pub_io(&self) -> Vec<u64> {
        let mut io = Vec::with_capacity(PUB_IO_LEN);
        io.extend_from_slice(&digest50_pub_words(&self.root_digest));
        io.extend_from_slice(&party_words(&self.leaf_holder));
        io.extend_from_slice(&[self.offset, self.budget, self.expiry_era, self.ops_mask]);
        io.extend_from_slice(&self.revocation);
        io.extend_from_slice(&self.registry);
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
        let reg = registry.registry_words();
        let rev = registry.revocation_words();
        let mut w = vec![0u64; NUM_WORDS];
        w[..REG_WORDS].copy_from_slice(&reg);
        w[REV_BASE..REV_BASE + 4].copy_from_slice(&rev);
        w[ROOT_REC..ROOT_REC + REC_LEN].copy_from_slice(&chain.root.words());
        let trace = turboshake12_commit_trace(&chain.root.preimage(), CAP_DOMAIN)
            .ok_or(CapFoldError::Descriptor("root preimage"))?;
        w[ROOT_C..ROOT_C + COMMIT_WORDS].copy_from_slice(&trace);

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
            w[hb + 1..hb + 1 + REC_LEN].copy_from_slice(&g.words());
            let trace =
                turboshake12_commit_trace(&g.preimage(), CAP_DOMAIN).ok_or(CapFoldError::Descriptor("grant preimage"))?;
            w[hb + 15..hb + 15 + COMMIT_WORDS].copy_from_slice(&trace);
            w[hb + 341] = slot as u64;
            for j in 0..4 {
                w[hb + 342 + j] = reg[4 * slot + j];
                w[hb + 346 + j] = slot_mask(slot, j);
                w[hb + 350 + j] = rev[j] & slot_mask(slot, j);
            }
            let g_end = g.offset.checked_add(g.budget).ok_or(CapFoldError::NotAttenuation(i))?;
            let p_end = cur.offset.checked_add(cur.budget).ok_or(CapFoldError::NotAttenuation(i))?;
            w[hb + 354] = cur.budget - g.budget;
            w[hb + 355] = g.offset - cur.offset;
            w[hb + 356] = g_end;
            w[hb + 357] = p_end;
            w[hb + 358] = p_end - g_end;
            w[hb + 359] = cur.expiry_era - g.expiry_era;
            if active {
                cur = g;
                cur_id = g.cap_id();
            }
            w[hb + 360..hb + 360 + REC_LEN].copy_from_slice(&cur.words());
            w[hb + 374..hb + 378].copy_from_slice(&cur_id);
        }

        let leaf = cur;
        let statement = CapFoldStatement {
            root_digest: chain.root.digest50(),
            leaf_holder: words_bytes32(&leaf.holder),
            offset: leaf.offset,
            budget: leaf.budget,
            expiry_era: leaf.expiry_era,
            ops_mask: leaf.ops_mask,
            revocation: rev,
            registry: reg,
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
            PCS_MODE,
            &mut rng,
        )
        .map_err(CapFoldError::Circuit)?;
        let holder_signature =
            holder.sign(DOM_CAP_PRESENT, &presentation_digest(context, &statement)).map_err(CapFoldError::Signing)?;
        Ok(CapPresentation { statement, proof, holder_vk, holder_signature })
    }

    /// Verify a presentation against the verifier's pinned root digest, its current registry
    /// snapshot and its `context`. Returns the effective `(offset, budget, expiry_era, ops_mask)`.
    pub fn verify(
        &self,
        presentation: &CapPresentation,
        root_digest: &[u8; DIGEST_BYTES],
        registry: &CapRegistry,
        context: &[u8],
    ) -> Result<(u64, u64, u64, u64), CapFoldError> {
        let st = &presentation.statement;
        if st.root_digest != *root_digest
            || st.registry != registry.registry_words()
            || st.revocation != registry.revocation_words()
        {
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
        verify_slab_circuit(&self.circuit, &st.pub_io(), &proof_context(context), PROFILE, PCS_MODE, &presentation.proof)
            .map_err(CapFoldError::Circuit)?;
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
    fn witnesses_satisfy_the_circuit_at_every_length() {
        let c = CapFoldCircuit::load().unwrap();
        for k in 0..=CAP_FOLD_DEPTH {
            let wd = world(CAP_FOLD_DEPTH);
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
    fn a_revoked_bit_under_an_active_hop_fails_the_constraints() {
        let c = CapFoldCircuit::load().unwrap();
        let wd = world(1);
        let chain = CapChain { root: wd.root, hops: wd.chain.clone() };
        let (mut w, mut st) = c.witness(&chain, &wd.registry).unwrap();
        // Revoke slot 0 (hop 0's slot) in the statement and in the trace, keeping `t = rev & mask`
        // consistent, so only the gated non-revocation row can fail.
        st.revocation[0] |= 1;
        w[REV_BASE] |= 1;
        w[HOP_BASE + 350] = st.revocation[0] & slot_mask(0, 0);
        assert!(c.check(&st, &w).is_err());
    }

    #[test]
    fn presentation_round_trip_and_context_binding() {
        let c = CapFoldCircuit::load().unwrap();
        let mut wd = world(2);
        let chain = CapChain { root: wd.root, hops: wd.chain.clone() };
        let p = c.present(&chain, &wd.registry, &mut wd.signers[2], b"challenge-1", [3; 32]).unwrap();
        let eff = c.verify(&p, &wd.root.digest50(), &wd.registry, b"challenge-1").unwrap();
        let leaf = wd.chain[1];
        assert_eq!(eff, (leaf.offset, leaf.budget, leaf.expiry_era, leaf.ops_mask));
        assert!(c.verify(&p, &wd.root.digest50(), &wd.registry, b"challenge-2").is_err());
        let mut other_root = wd.root.digest50();
        other_root[0] ^= 1;
        assert!(c.verify(&p, &other_root, &wd.registry, b"challenge-1").is_err());
    }
}
