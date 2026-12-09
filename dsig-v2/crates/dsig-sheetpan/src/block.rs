//! Spine blocks: one verifier for a step of the recursive receipt chain together with the
//! nullifier-tree insertion and the object proofs of the receipts it folds.
//!
//! A block is the [`BATCH_LANES`] receipts of one [`crate::step`] step, laid out as
//!
//! * lanes `0..SEAL_LANE`: **object receipts** and **fillers**, in any mix;
//! * lane [`SEAL_LANE`]: the block's **seal**.
//!
//! An object receipt is discharged by a member of the block's [`SlabBatchProof`]: the member's
//! circuit is the admitted circuit whose `SLBC` digest is the receipt's `vk_digest`, its public
//! words start with the receipt's own words ([`receipt_obligation_words`]), and the receipt's
//! `step_proof_tag` is [`obligation_tag`] of that statement. A filler ([`FILLER_BUSHEL_ID`])
//! moves no value, names no object and needs no proof. The seal ([`SEAL_BUSHEL_ID`]) carries the
//! `SortedGapNft` state before and after the block's [`BATCH_LANES`] nullifiers are inserted
//! (`prev_commit`, `post_commit`), the digest of every object statement of the block
//! (`vk_digest`, [`inner_statements_digest`]), the block height (`instance_id`) and the tree
//! depth (`step_proof_tag`). Fillers and the seal take the nullifier one above the receipt
//! before them.
//!
//! The seal is the last receipt a step absorbs, so the 40-word opening of the step's
//! `current_state` is the seal's absorbed message: the root a [`SheetpanStepProof`] is about
//! commits to the nullifier-tree state and to the object statements of its block, and through
//! the chain to those of every block before it. The genesis tip ([`spine_genesis_tip`]) carries
//! the genesis tree state the same way.
//!
//! [`verify_sheetpan_block`] accepts a block after a [`SpineTip`] when all of these hold:
//!
//! 1. the step proof verifies and its statement is the next height of this chain;
//! 2. the block's receipts take the previous root to the step's `current_state` (so they are
//!    the receipts the step folded);
//! 3. the seal starts from the previous tip's tree state, and the block's
//!    [`SheetpanNftBlockProof`] inserts exactly the block's nullifiers from that state to the
//!    seal's `post_commit`, with the chain's balance before and after;
//! 4. every object receipt has its verified batch member, and the seal names their statements.
//!
//! What is recursive and what is not. A [`SheetpanStepProof`] alone proves the receipt chain
//! from genesis: order, deadlines, asset, balance, and that its root binds every word of every
//! receipt, the seals included. It does not prove that an earlier block's tree insertion or
//! object proofs verify; items 3 and 4 are checked for the block in hand. A verifier that holds
//! the [`VerifiedBlockBundle`] returned for block `h - 1` needs only block `h`; one that starts
//! from nothing replays every block ([`verify_sheetpan_chain`]). The bundle is the only way to
//! hold a verified tip: it is made by the verifiers alone, the next step is sealed only over the
//! parent step it verified ([`prove_sheetpan_block`]), and a tip is exported only from it
//! ([`VerifiedBlockBundle::header`], [`export_sheetpan_akita_tip`]).

use dsig_binfield::BinTarget;
use dsig_binfield::zk_ligero::BinZkProfile;
use dsig_field::keccak::{DIGEST_BYTES, Digest, digest50_framed};
use dsig_field::rng::XofRng;
use dsig_slab::slab_circuit::{
    LoadedSlabCircuit, SlabBatchItem, SlabBatchProof, SlabCircuitError, prove_slab_circuit_batch,
    verify_slab_circuit_batch,
};
use dsig_slab::zk::ZkPcsMode;

use crate::circuit::{StepError, StepVk};
use crate::nft_step::{SheetpanNftBlockProof, prove_sheetpan_nft_block, verify_sheetpan_nft_block};
use crate::receipt_step::{
    ABSORB_WORDS, BushelReceipt, ReceiptChainParams, ReceiptChainState, ReceiptChainTip, absorb_message,
    absorb_permutations, execute_receipt_batch,
};
use crate::sorted_gap_nft::{Digest50, NftStateDigest, SortedGapTree};
use crate::step::{
    SheetpanAkitaTipProof, SheetpanStepProof, prove_sheetpan_akita_tip, prove_sheetpan_step, verify_sheetpan_akita_tip,
    verify_sheetpan_step,
};
use crate::stmt::{BATCH_LANES, StepStmt, digest_to_words, words_to_digest};

/// `bushel_id` of a block's seal receipt.
pub const SEAL_BUSHEL_ID: u64 = u64::MAX;
/// `bushel_id` of a filler receipt.
pub const FILLER_BUSHEL_ID: u64 = u64::MAX - 1;
/// Lane of the seal: the last receipt of the step.
pub const SEAL_LANE: usize = BATCH_LANES - 1;
/// Most object receipts one block holds.
pub const MAX_BLOCK_OBJECTS: usize = SEAL_LANE;

/// Leading public words every object circuit shares: the receipt it is the proof of.
pub const OBLIGATION_WORDS: usize = 27;

const OBLIGATION_CONTEXT_LABEL: &[u8] = b"dsig-sheetpan/receipt-obligation/context/v1";
const OBLIGATION_TAG_LABEL: &[u8] = b"dsig-sheetpan/receipt-obligation/tag/v1";
const INNER_STATEMENTS_LABEL: &[u8] = b"dsig-sheetpan/block-inner-statements/v1";
const ADMITTED_VK_ROOT_LABEL: &[u8] = b"dsig-sheetpan/admitted-vk-root/v1";
const STEP_PROOF_DIGEST_LABEL: &[u8] = b"dsig-sheetpan/step-proof-digest/v1";
const BUNDLE_GENESIS_LABEL: &[u8] = b"dsig-sheetpan/verified-block-bundle/genesis/v1";
const BUNDLE_BLOCK_LABEL: &[u8] = b"dsig-sheetpan/verified-block-bundle/block/v1";

// The object proofs of a block carry the objects' private witnesses: they are hiding proofs.
const _: () = dsig_slab::zk::assert_hiding::<SlabBatchProof>();

/// Words `32..39` of an absorbed message: the receipt's `post_commit`.
const OPENING_POST_COMMIT: usize = 32;
/// Word `39` of an absorbed message: the receipt's `step_proof_tag`.
const OPENING_TAG: usize = ABSORB_WORDS - 1;

/// Why a block is refused.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BlockError {
    /// The genesis or previous tip is not the opening of its root, or is not this chain's.
    Tip(&'static str),
    /// The step statement or the block's shape is wrong.
    Statement(&'static str),
    /// This lane's receipt breaks the block layout or has no verified object statement.
    Lane(usize, &'static str),
    /// The seal does not carry what the block proves.
    Seal(&'static str),
    /// The nullifier-tree block proof is for another statement.
    Nft(&'static str),
    /// The receipts, the step proof or the nullifier-tree block proof were refused.
    Step(StepError),
    /// The object batch proof was refused.
    Inner(SlabCircuitError),
    /// The prover could not build the block.
    Prover(String),
}

/// What a block verifier pins besides the step verification key.
#[derive(Clone, Copy)]
pub struct SpineParams<'a> {
    /// The chain's genesis tip ([`spine_genesis_tip`]).
    pub genesis: ReceiptChainTip,
    /// Security target of the nullifier-tree block proofs.
    pub nft_target: BinTarget,
    /// Profile and commitment mode of the object batch proofs.
    pub inner_profile: BinZkProfile,
    pub inner_mode: ZkPcsMode,
    /// The object circuits the chain admits. A receipt whose `vk_digest` is none of their
    /// digests cannot be in a block.
    pub circuits: &'a [&'a LoadedSlabCircuit],
}

impl SpineParams<'_> {
    /// The admitted VK root: the digest of the sorted, distinct `SLBC` digests of the admitted
    /// object circuits. A [`VerifiedBlockBundle`] is bound to it.
    pub fn admitted_vk_root(&self) -> Digest {
        let mut digests: Vec<Digest50> = self.circuits.iter().map(|c| *c.digest50()).collect();
        digests.sort_unstable();
        digests.dedup();
        let count = (digests.len() as u64).to_le_bytes();
        let mut parts: Vec<&[u8]> = Vec::with_capacity(digests.len() + 1);
        parts.push(&count);
        parts.extend(digests.iter().map(|d| d.as_slice()));
        digest50_framed(ADMITTED_VK_ROOT_LABEL, &parts)
    }
}

/// The digest of a step proof's canonical bytes: what a [`VerifiedBlockBundle`] records of the
/// step it verified, and what the next step's parent must match.
pub fn step_proof_digest(proof: &SheetpanStepProof) -> Digest {
    digest50_framed(STEP_PROOF_DIGEST_LABEL, &[&proof.to_bytes()])
}

/// The chain as [`verify_sheetpan_block`] verified it: the token that the step proof of every
/// block up to here verified, every object receipt of every block had its verified hiding batch
/// member under an admitted circuit, every block's nullifier-tree insertion verified from the
/// previous seal's state to its own, and every seal named the block's object statements.
///
/// It is made only by [`VerifiedBlockBundle::genesis`] and by the block verifiers
/// ([`verify_sheetpan_block`], [`export_sheetpan_akita_tip`]): its fields are private, so no
/// caller can assert a [`SheetpanStepProof`] header chain whose constituent object proofs were
/// not verified. The next block is proved over a bundle ([`prove_sheetpan_block`]: its parent
/// step must be the one the bundle verified) and a chain tip is exported from one
/// ([`Self::header`], [`export_sheetpan_akita_tip`]). [`Self::binding`] is a hash chain over
/// every verified block: the genesis, admitted VK root, step statement and proof, object
/// statements and tree state of each.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedBlockBundle {
    tip: SpineTip,
    genesis_state: [u8; 32],
    admitted_vk_root: Digest,
    /// `None` at genesis.
    step: Option<(StepStmt, Digest)>,
    inner_statements: Digest,
    binding: Digest,
}

/// The exportable header of a verified Spine tip ([`VerifiedBlockBundle::header`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SpineHeader {
    /// The verified step statement; `None` at genesis.
    pub stmt: Option<StepStmt>,
    pub blocks: u64,
    pub tip_root: [u8; 32],
    pub nft_state: NftStateDigest,
    pub admitted_vk_root: Digest,
    pub inner_statements: Digest,
    pub binding: Digest,
}

impl SpineHeader {
    /// `blocks || tip_root || nft_state || admitted_vk_root || inner_statements || binding ||
    /// (0 | 1 || stmt)`.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(&self.blocks.to_le_bytes());
        out.extend_from_slice(&self.tip_root);
        out.extend_from_slice(&self.nft_state);
        out.extend_from_slice(&self.admitted_vk_root);
        out.extend_from_slice(&self.inner_statements);
        out.extend_from_slice(&self.binding);
        match &self.stmt {
            None => out.push(0),
            Some(s) => {
                out.push(1);
                out.extend_from_slice(&s.to_bytes());
            }
        }
        out
    }
}

impl VerifiedBlockBundle {
    /// The chain before any block: the genesis tip of `params`, bound to its admitted VK root.
    pub fn genesis(params: &SpineParams<'_>) -> Result<Self, BlockError> {
        if !params.genesis.is_consistent() {
            return Err(BlockError::Tip("a tip's opening is not the preimage of its root"));
        }
        let tip = SpineTip::genesis(&params.genesis);
        let genesis_state = params.genesis.state.root_bytes();
        let admitted_vk_root = params.admitted_vk_root();
        let nft = tip.nft_state();
        let binding = digest50_framed(BUNDLE_GENESIS_LABEL, &[&genesis_state, &admitted_vk_root, &nft]);
        Ok(Self { tip, genesis_state, admitted_vk_root, step: None, inner_statements: [0u8; DIGEST_BYTES], binding })
    }

    /// The block after `prev`, all of whose parts were verified.
    fn sealed(prev: &Self, tip: SpineTip, stmt: StepStmt, step_digest: Digest, inner_statements: Digest) -> Self {
        let (nft, root) = (tip.nft_state(), tip.tip.state.root_bytes());
        let binding = digest50_framed(
            BUNDLE_BLOCK_LABEL,
            &[&prev.binding, &stmt.to_bytes(), &step_digest, &prev.admitted_vk_root, &inner_statements, &nft, &root],
        );
        Self {
            tip,
            genesis_state: prev.genesis_state,
            admitted_vk_root: prev.admitted_vk_root,
            step: Some((stmt, step_digest)),
            inner_statements,
            binding,
        }
    }

    /// Refuse a bundle of another chain, another admitted circuit set or another step key.
    fn check_chain(&self, vk: &StepVk, params: &SpineParams<'_>) -> Result<(), BlockError> {
        if self.genesis_state != params.genesis.state.root_bytes() {
            return Err(BlockError::Tip("the verified tip is of another chain"));
        }
        if self.admitted_vk_root != params.admitted_vk_root() {
            return Err(BlockError::Tip("the verified tip is under another admitted VK root"));
        }
        if self.step.as_ref().is_some_and(|(s, _)| s.step_vk_digest != vk.step_vk_digest) {
            return Err(BlockError::Tip("the verified tip is under another step key"));
        }
        Ok(())
    }

    /// The parent the next step must recurse over: `None` at genesis, else the proof whose digest
    /// this bundle verified.
    fn check_parent(&self, parent: Option<&SheetpanStepProof>) -> Result<(), BlockError> {
        match (&self.step, parent) {
            (None, None) => Ok(()),
            (Some((_, digest)), Some(p)) if step_proof_digest(p) == *digest => Ok(()),
            (None, Some(_)) => Err(BlockError::Statement("a parent step at genesis")),
            (Some(_), None) => Err(BlockError::Statement("no parent step after genesis")),
            (Some(_), Some(_)) => Err(BlockError::Statement("the parent step is not the one the verified tip verified")),
        }
    }

    pub fn tip(&self) -> &SpineTip {
        &self.tip
    }

    pub fn blocks(&self) -> u64 {
        self.tip.blocks
    }

    pub fn admitted_vk_root(&self) -> &Digest {
        &self.admitted_vk_root
    }

    /// The verified step statement of the last block; `None` at genesis.
    pub fn step_stmt(&self) -> Option<&StepStmt> {
        self.step.as_ref().map(|(s, _)| s)
    }

    /// The digest of the last block's object statements (its seal's `vk_digest`); zero at genesis.
    pub fn inner_statements(&self) -> &Digest {
        &self.inner_statements
    }

    /// The hash chain over every verified block.
    pub fn binding(&self) -> &Digest {
        &self.binding
    }

    /// The tip as it may be exported: only a verified chain has one.
    pub fn header(&self) -> SpineHeader {
        SpineHeader {
            stmt: self.step_stmt().cloned(),
            blocks: self.tip.blocks,
            tip_root: self.tip.tip.state.root_bytes(),
            nft_state: self.tip.nft_state(),
            admitted_vk_root: self.admitted_vk_root,
            inner_statements: self.inner_statements,
            binding: self.binding,
        }
    }
}

/// The chain as far as it has been verified: the tip after `blocks` blocks.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SpineTip {
    pub tip: ReceiptChainTip,
    /// Blocks absorbed so far; the height of the next block.
    pub blocks: u64,
}

impl SpineTip {
    /// The tip before any block.
    pub fn genesis(genesis: &ReceiptChainTip) -> Self {
        Self { tip: *genesis, blocks: 0 }
    }

    /// The nullifier-tree state the tip's seal (or the genesis receipt) carries.
    pub fn nft_state(&self) -> NftStateDigest {
        sealed_nft_state(&self.tip.opening)
    }

    /// The nullifier-tree depth the tip's seal (or the genesis receipt) carries.
    pub fn nft_depth(&self) -> u64 {
        self.tip.opening[OPENING_TAG]
    }
}

/// The `post_commit` words of an absorbed message. For the opening of a seal or of the genesis
/// receipt this is the nullifier-tree state after it.
pub fn sealed_nft_state(opening: &[u64; ABSORB_WORDS]) -> NftStateDigest {
    let words: [u64; 7] = core::array::from_fn(|j| opening[OPENING_POST_COMMIT + j]);
    words_to_digest(&words)
}

/// The genesis tip of a Spine chain: the genesis receipt of `params` carrying the empty tree's
/// state and depth where a seal would.
pub fn spine_genesis_tip(params: &ReceiptChainParams, genesis_nft_state: &NftStateDigest, nft_depth: usize) -> ReceiptChainTip {
    let receipt = BushelReceipt {
        bushel_id: SEAL_BUSHEL_ID,
        post_commit: *genesis_nft_state,
        step_proof_tag: nft_depth as u64,
        ..params.genesis_receipt()
    };
    let opening = absorb_message(&[0; 4], &receipt, 0);
    let out = absorb_permutations(&opening)[2].1;
    let state = ReceiptChainState {
        root: [out[0], out[1], out[2], out[3]],
        last_nullifier: params.nullifier_floor,
        net: 0,
    };
    ReceiptChainTip { state, opening }
}

/// The receipt as the first [`OBLIGATION_WORDS`] public words of its object circuit:
/// `bushel_id, instance_id, prev_commit (7), post_commit (7), nullifier (7), asset_id, amt_in,
/// amt_out, era`.
pub fn receipt_obligation_words(receipt: &BushelReceipt) -> [u64; OBLIGATION_WORDS] {
    let mut w = [0u64; OBLIGATION_WORDS];
    w[0] = receipt.bushel_id;
    w[1] = receipt.instance_id;
    w[2..9].copy_from_slice(&digest_to_words(&receipt.prev_commit));
    w[9..16].copy_from_slice(&digest_to_words(&receipt.post_commit));
    w[16..23].copy_from_slice(&digest_to_words(&receipt.nullifier));
    w[23] = receipt.asset_id;
    w[24] = receipt.amt_in;
    w[25] = receipt.amt_out;
    w[26] = receipt.era;
    w
}

/// Transcript context of every object proof of the chain with genesis root `genesis_state`.
pub fn obligation_context(genesis_state: &[u8; 32]) -> Vec<u8> {
    let mut out = Vec::with_capacity(OBLIGATION_CONTEXT_LABEL.len() + genesis_state.len());
    out.extend_from_slice(OBLIGATION_CONTEXT_LABEL);
    out.extend_from_slice(genesis_state);
    out
}

/// The `step_proof_tag` of a receipt discharged by `circuit` on `pub_io` under `context`: the
/// first 8 bytes of the digest of that statement. It names the words of `pub_io` after the
/// receipt's own; 64 bits of it are all a receipt holds, and the seal's `vk_digest` binds the
/// same statement in full.
pub fn obligation_tag(circuit: &LoadedSlabCircuit, pub_io: &[u64], context: &[u8]) -> u64 {
    let digest = digest50_framed(OBLIGATION_TAG_LABEL, &[&circuit.statement_bytes(pub_io, context)]);
    u64::from_le_bytes(core::array::from_fn(|i| digest[i]))
}

/// The seal's `vk_digest`: the digest of the block's object statements, in lane order.
pub fn inner_statements_digest(statements: &[Vec<u8>]) -> Digest {
    let count = (statements.len() as u64).to_le_bytes();
    let mut parts: Vec<&[u8]> = Vec::with_capacity(statements.len() + 1);
    parts.push(&count);
    parts.extend(statements.iter().map(Vec::as_slice));
    digest50_framed(INNER_STATEMENTS_LABEL, &parts)
}

/// `d + 1` as a 400-bit little-endian integer; `None` at the top of the range.
fn digest50_succ(d: &Digest50) -> Option<Digest50> {
    let mut out = *d;
    for byte in out.iter_mut() {
        let (next, carry) = byte.overflowing_add(1);
        *byte = next;
        if !carry {
            return Some(out);
        }
    }
    None
}

/// Everything of a block but its step proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SpineBlockBody {
    /// The [`BATCH_LANES`] receipts of the step, in lane order.
    pub receipts: Vec<BushelReceipt>,
    /// For each object receipt, in lane order: its circuit's public words after the first
    /// [`OBLIGATION_WORDS`].
    pub extra_pub_io: Vec<Vec<u64>>,
    /// Insertion of the receipts' nullifiers into the nullifier tree.
    pub nft: SheetpanNftBlockProof,
    /// The object proofs, one member per object receipt; `None` when the block has none.
    pub inner: Option<SlabBatchProof>,
}

/// One block of a Spine chain: the recursive step over its receipts and everything those
/// receipts owe.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SheetpanSpineBlock {
    pub step: SheetpanStepProof,
    pub body: SpineBlockBody,
}

/// The object statements of a block: for each object receipt its circuit and public words.
struct Obligations<'a> {
    circuits: Vec<&'a LoadedSlabCircuit>,
    pub_ios: Vec<Vec<u64>>,
    context: Vec<u8>,
}

impl<'a> Obligations<'a> {
    fn new(genesis: &ReceiptChainTip) -> Self {
        Self { circuits: Vec::new(), pub_ios: Vec::new(), context: obligation_context(&genesis.state.root_bytes()) }
    }

    /// Add the statement of `receipt` under `circuit` and return its tag.
    fn push(&mut self, circuit: &'a LoadedSlabCircuit, receipt: &BushelReceipt, extra_pub_io: &[u64]) -> u64 {
        let mut pub_io = receipt_obligation_words(receipt).to_vec();
        pub_io.extend_from_slice(extra_pub_io);
        let tag = obligation_tag(circuit, &pub_io, &self.context);
        self.circuits.push(circuit);
        self.pub_ios.push(pub_io);
        tag
    }

    fn items(&self) -> Vec<SlabBatchItem<'_>> {
        self.circuits
            .iter()
            .zip(&self.pub_ios)
            .map(|(circuit, pub_io)| SlabBatchItem { circuit, pub_io, context: &self.context })
            .collect()
    }

    fn digest(&self) -> Digest {
        let statements: Vec<Vec<u8>> =
            self.items().iter().map(|item| item.circuit.statement_bytes(item.pub_io, item.context)).collect();
        inner_statements_digest(&statements)
    }
}

fn is_zero_digest(d: &Digest) -> bool {
    *d == [0u8; DIGEST_BYTES]
}

/// Verify everything of a block that does not need the step verification key, and return the
/// tip its receipts reach from `prev`. On its own this says nothing about the chain before
/// `prev`; [`verify_sheetpan_block`] is the block verifier.
pub fn verify_block_body(
    params: &SpineParams<'_>,
    prev: &SpineTip,
    body: &SpineBlockBody,
) -> Result<ReceiptChainTip, BlockError> {
    let genesis = &params.genesis;
    if !genesis.is_consistent() || !prev.tip.is_consistent() {
        return Err(BlockError::Tip("a tip's opening is not the preimage of its root"));
    }
    let receipts: &[BushelReceipt; BATCH_LANES] =
        body.receipts.as_slice().try_into().map_err(|_| BlockError::Statement("a block has BATCH_LANES receipts"))?;
    let chain = genesis.params();
    let height = prev.blocks;

    // The receipts extend the chain: order, deadlines, asset, balance.
    let absorbed =
        execute_receipt_batch(&chain, &prev.tip.state, receipts).map_err(|e| BlockError::Step(StepError::Receipt(e)))?;
    let tip = absorbed[BATCH_LANES - 1].tip;

    // Lane layout, and the statement each object receipt owes.
    let mut obligations = Obligations::new(genesis);
    let mut last_nullifier = prev.tip.state.last_nullifier;
    for (lane, r) in receipts.iter().enumerate() {
        let structural = match (lane == SEAL_LANE, r.bushel_id) {
            (true, SEAL_BUSHEL_ID) => true,
            (true, _) => return Err(BlockError::Lane(lane, "the last lane is not a seal")),
            (false, SEAL_BUSHEL_ID) => return Err(BlockError::Lane(lane, "a seal outside the last lane")),
            (false, FILLER_BUSHEL_ID) => {
                let empty = is_zero_digest(&r.vk_digest)
                    && is_zero_digest(&r.prev_commit)
                    && is_zero_digest(&r.post_commit)
                    && r.instance_id == 0
                    && r.step_proof_tag == 0;
                if !empty {
                    return Err(BlockError::Lane(lane, "a filler names an object"));
                }
                true
            }
            (false, _) => false,
        };
        if structural {
            if r.amt_in != 0 || r.amt_out != 0 || r.era != chain.anchor_era {
                return Err(BlockError::Lane(lane, "a filler or seal moves value or sets a deadline"));
            }
            if digest50_succ(&last_nullifier) != Some(r.nullifier) {
                return Err(BlockError::Lane(lane, "a filler or seal nullifier is not one above the previous"));
            }
        } else {
            let k = obligations.circuits.len();
            let extra = body.extra_pub_io.get(k).ok_or(BlockError::Statement("one extra_pub_io entry per object receipt"))?;
            let circuit = params
                .circuits
                .iter()
                .copied()
                .find(|c| *c.digest50() == r.vk_digest)
                .ok_or(BlockError::Lane(lane, "vk_digest is not the digest of an admitted circuit"))?;
            if obligations.push(circuit, r, extra) != r.step_proof_tag {
                return Err(BlockError::Lane(lane, "step_proof_tag is not the tag of the object statement"));
            }
        }
        last_nullifier = r.nullifier;
    }
    if body.extra_pub_io.len() != obligations.circuits.len() {
        return Err(BlockError::Statement("one extra_pub_io entry per object receipt"));
    }

    // The seal continues the previous tip's tree state and names the object statements.
    let seal = &receipts[SEAL_LANE];
    if seal.instance_id != height {
        return Err(BlockError::Seal("instance_id is not the block height"));
    }
    if seal.prev_commit != prev.nft_state() {
        return Err(BlockError::Seal("prev_commit is not the previous tip's nullifier-tree state"));
    }
    if seal.step_proof_tag != prev.nft_depth() {
        return Err(BlockError::Seal("step_proof_tag is not the chain's nullifier-tree depth"));
    }
    if seal.vk_digest != obligations.digest() {
        return Err(BlockError::Seal("vk_digest is not the digest of the block's object statements"));
    }

    // The tree proof inserts exactly the block's nullifiers between the seal's two states.
    let n = &body.nft.stmt;
    if n.height != height || n.depth as u64 != seal.step_proof_tag {
        return Err(BlockError::Nft("height or depth"));
    }
    if n.asset_id != chain.asset_id || n.anchor_era != chain.anchor_era {
        return Err(BlockError::Nft("asset or anchor era"));
    }
    if n.pre_net != prev.tip.state.net || n.post_net != tip.state.net {
        return Err(BlockError::Nft("balance before or after the block"));
    }
    if n.pre_nft_state != seal.prev_commit || n.post_nft_state != seal.post_commit {
        return Err(BlockError::Nft("tree state before or after the block"));
    }
    if n.nullifiers.len() != BATCH_LANES || n.nullifiers.iter().zip(receipts).any(|(nf, r)| *nf != r.nullifier) {
        return Err(BlockError::Nft("nullifiers are not the block's receipts' nullifiers"));
    }
    verify_sheetpan_nft_block(&body.nft, params.nft_target).map_err(BlockError::Step)?;

    // Every object receipt has its verified member.
    let items = obligations.items();
    match (&body.inner, items.is_empty()) {
        (None, true) => {}
        (Some(inner), false) => {
            verify_slab_circuit_batch(&items, params.inner_profile, params.inner_mode, inner).map_err(BlockError::Inner)?;
        }
        _ => return Err(BlockError::Statement("an object batch proof exactly when the block has object receipts")),
    }
    Ok(tip)
}

/// Verify the block after `prev` and return the verified chain it reaches. See the module
/// documentation for what this establishes; the returned [`VerifiedBlockBundle`] records it.
pub fn verify_sheetpan_block(
    vk: &StepVk,
    params: &SpineParams<'_>,
    prev: &VerifiedBlockBundle,
    block: &SheetpanSpineBlock,
) -> Result<VerifiedBlockBundle, BlockError> {
    prev.check_chain(vk, params)?;
    let stmt = &block.step.stmt;
    if stmt.step_vk_digest != vk.step_vk_digest {
        return Err(BlockError::Statement("step_vk_digest"));
    }
    if stmt.genesis_state != params.genesis.state.root_bytes() {
        return Err(BlockError::Statement("genesis_state is not this chain's"));
    }
    let blocks = prev.tip.blocks.checked_add(1).ok_or(BlockError::Statement("height overflow"))?;
    if stmt.height != prev.tip.blocks || Some(stmt.total_txs) != blocks.checked_mul(BATCH_LANES as u64) {
        return Err(BlockError::Statement("height or total_txs is not the next block's"));
    }
    let tip = verify_block_body(params, &prev.tip, &block.body)?;
    if stmt.current_state != tip.state.root_bytes() {
        return Err(BlockError::Statement("the step proof is not about the block's receipts"));
    }
    verify_sheetpan_step(vk, &block.step).map_err(BlockError::Step)?;
    let inner = block.body.receipts[SEAL_LANE].vk_digest;
    Ok(VerifiedBlockBundle::sealed(prev, SpineTip { tip, blocks }, stmt.clone(), step_proof_digest(&block.step), inner))
}

/// Verify every block from genesis and return the verified chain.
pub fn verify_sheetpan_chain(
    vk: &StepVk,
    params: &SpineParams<'_>,
    blocks: &[SheetpanSpineBlock],
) -> Result<VerifiedBlockBundle, BlockError> {
    let mut bundle = VerifiedBlockBundle::genesis(params)?;
    for block in blocks {
        bundle = verify_sheetpan_block(vk, params, &bundle, block)?;
    }
    Ok(bundle)
}

/// One object transition offered to a block.
#[derive(Clone, Copy)]
pub struct ObjectTransition<'a> {
    /// The receipt. Its `vk_digest` and `step_proof_tag` are set by the block prover.
    pub receipt: BushelReceipt,
    /// The object circuit; its first [`OBLIGATION_WORDS`] public words are the receipt's.
    pub circuit: &'a LoadedSlabCircuit,
    /// The circuit's remaining public words.
    pub extra_pub_io: &'a [u64],
    /// A satisfying witness of the circuit.
    pub witness: &'a [u64],
}

/// Build and prove everything of the block after `prev` but its step proof: `objects` in
/// ascending nullifier order, then fillers, then the seal. `tree` is the nullifier tree at
/// `prev` and is advanced only on success. Returns the body and the tip it reaches.
pub fn prove_block_body(
    params: &SpineParams<'_>,
    prev: &SpineTip,
    tree: &mut SortedGapTree,
    objects: &[ObjectTransition<'_>],
    nft_seed: [u8; 32],
    rng: &mut XofRng,
) -> Result<(SpineBlockBody, ReceiptChainTip), BlockError> {
    let genesis = &params.genesis;
    if !genesis.is_consistent() || !prev.tip.is_consistent() {
        return Err(BlockError::Tip("a tip's opening is not the preimage of its root"));
    }
    if tree.state_digest() != prev.nft_state() || tree.depth() as u64 != prev.nft_depth() {
        return Err(BlockError::Tip("the nullifier tree is not the previous tip's"));
    }
    if objects.len() > MAX_BLOCK_OBJECTS {
        return Err(BlockError::Statement("more object receipts than a block holds"));
    }
    let chain = genesis.params();
    let height = prev.blocks;

    let mut obligations = Obligations::new(genesis);
    let mut receipts: Vec<BushelReceipt> = Vec::with_capacity(BATCH_LANES);
    for (lane, object) in objects.iter().enumerate() {
        if object.receipt.bushel_id == SEAL_BUSHEL_ID || object.receipt.bushel_id == FILLER_BUSHEL_ID {
            return Err(BlockError::Lane(lane, "an object receipt with a reserved bushel_id"));
        }
        let mut receipt = BushelReceipt { vk_digest: *object.circuit.digest50(), ..object.receipt };
        receipt.step_proof_tag = obligations.push(object.circuit, &receipt, object.extra_pub_io);
        receipts.push(receipt);
    }
    let mut last_nullifier = receipts.last().map_or(prev.tip.state.last_nullifier, |r| r.nullifier);
    let mut structural = |receipt: BushelReceipt| -> Result<BushelReceipt, BlockError> {
        let nullifier =
            digest50_succ(&last_nullifier).ok_or(BlockError::Statement("the nullifier range is exhausted"))?;
        last_nullifier = nullifier;
        Ok(BushelReceipt { nullifier, asset_id: chain.asset_id, era: chain.anchor_era, ..receipt })
    };
    while receipts.len() < SEAL_LANE {
        receipts.push(structural(BushelReceipt { bushel_id: FILLER_BUSHEL_ID, ..BushelReceipt::default() })?);
    }
    let seal = structural(BushelReceipt {
        bushel_id: SEAL_BUSHEL_ID,
        instance_id: height,
        vk_digest: obligations.digest(),
        prev_commit: prev.nft_state(),
        step_proof_tag: prev.nft_depth(),
        ..BushelReceipt::default()
    })?;

    let mut nullifiers: Vec<Digest50> = receipts.iter().map(|r| r.nullifier).collect();
    nullifiers.push(seal.nullifier);
    let mut next_tree = tree.clone();
    let nft_witness = next_tree
        .apply_batch(&nullifiers)
        .map_err(|e| BlockError::Prover(format!("nullifier-tree insertion: {e:?}")))?;
    receipts.push(BushelReceipt { post_commit: next_tree.state_digest(), ..seal });

    let absorbed =
        execute_receipt_batch(&chain, &prev.tip.state, &receipts).map_err(|e| BlockError::Step(StepError::Receipt(e)))?;
    let tip = absorbed[BATCH_LANES - 1].tip;

    let inner = if objects.is_empty() {
        None
    } else {
        let witnesses: Vec<&[u64]> = objects.iter().map(|o| o.witness).collect();
        Some(
            prove_slab_circuit_batch(&obligations.items(), &witnesses, params.inner_profile, params.inner_mode, rng)
                .map_err(BlockError::Inner)?,
        )
    };

    let nft = prove_sheetpan_nft_block(
        height,
        &chain,
        prev.tip.state.net,
        &receipts,
        &nft_witness,
        params.nft_target,
        nft_seed,
    )
    .map_err(BlockError::Step)?;

    *tree = next_tree;
    let extra_pub_io = objects.iter().map(|o| o.extra_pub_io.to_vec()).collect();
    Ok((SpineBlockBody { receipts, extra_pub_io, nft, inner }, tip))
}

/// Prove the block after the verified chain `prev`: its body ([`prove_block_body`]) and the
/// recursive step over its receipts, verifying `parent` in-circuit. Step sealing happens only
/// over a verified chain: `parent` must be `None` at genesis and otherwise the step proof `prev`
/// verified ([`step_proof_digest`]), so no step recurses over a parent whose blocks' object
/// proofs, tree insertions or seals were not verified. Returns the block and the tip it
/// reaches; that tip is the prover's and is not a [`VerifiedBlockBundle`] until the block is
/// verified ([`verify_sheetpan_block`]).
#[allow(clippy::too_many_arguments)]
pub fn prove_sheetpan_block(
    vk: &StepVk,
    params: &SpineParams<'_>,
    prev: &VerifiedBlockBundle,
    parent: Option<&SheetpanStepProof>,
    tree: &mut SortedGapTree,
    objects: &[ObjectTransition<'_>],
    seed: [u8; 32],
    rng: &mut XofRng,
) -> Result<(SheetpanSpineBlock, SpineTip), BlockError> {
    prev.check_chain(vk, params)?;
    prev.check_parent(parent)?;
    let mut next_tree = tree.clone();
    let (body, _) = prove_block_body(params, &prev.tip, &mut next_tree, objects, seed, rng)?;
    let receipts: &[BushelReceipt; BATCH_LANES] =
        body.receipts.as_slice().try_into().map_err(|_| BlockError::Statement("a block has BATCH_LANES receipts"))?;
    let (step, tip) =
        prove_sheetpan_step(vk, &params.genesis, &prev.tip.tip, receipts, parent, seed).map_err(BlockError::Step)?;
    let blocks = prev.tip.blocks.checked_add(1).ok_or(BlockError::Statement("height overflow"))?;
    *tree = next_tree;
    Ok((SheetpanSpineBlock { step, body }, SpineTip { tip, blocks }))
}

/// Export the chain tip after the verified chain `prev` as a compressed `Ring71`
/// [`SheetpanAkitaTipProof`] over the block whose body is `body`: the body is verified first
/// ([`verify_block_body`]: every object receipt's hiding batch member under an admitted circuit,
/// the tree insertion, the seal), `parent` must be the step `prev` verified, and the tip proof
/// is verified after it is made. Returns the tip proof and the verified chain it reaches. That
/// chain is terminal: it records the digest of the tip proof's `SSA1` bytes, which no
/// [`SheetpanStepProof`] has, so [`prove_sheetpan_block`] refuses every parent over it and the
/// chain continues from the bundle [`verify_sheetpan_block`] returns for the same block.
pub fn export_sheetpan_akita_tip(
    vk: &StepVk,
    params: &SpineParams<'_>,
    prev: &VerifiedBlockBundle,
    parent: Option<&SheetpanStepProof>,
    body: &SpineBlockBody,
    seed: [u8; 32],
) -> Result<(SheetpanAkitaTipProof, VerifiedBlockBundle), BlockError> {
    prev.check_chain(vk, params)?;
    prev.check_parent(parent)?;
    let tip = verify_block_body(params, &prev.tip, body)?;
    let receipts: &[BushelReceipt; BATCH_LANES] =
        body.receipts.as_slice().try_into().map_err(|_| BlockError::Statement("a block has BATCH_LANES receipts"))?;
    let (proof, akita_tip) =
        prove_sheetpan_akita_tip(vk, &params.genesis, &prev.tip.tip, receipts, parent, seed).map_err(BlockError::Step)?;
    if akita_tip != tip || proof.stmt.current_state != tip.state.root_bytes() {
        return Err(BlockError::Statement("the tip proof is not about the block's receipts"));
    }
    verify_sheetpan_akita_tip(vk, &proof).map_err(BlockError::Step)?;
    let blocks = prev.tip.blocks.checked_add(1).ok_or(BlockError::Statement("height overflow"))?;
    let encoded = proof.to_bytes(vk).ok_or_else(|| BlockError::Prover("SSA1 encoding".into()))?;
    let digest = digest50_framed(STEP_PROOF_DIGEST_LABEL, &[&encoded]);
    let inner = body.receipts[SEAL_LANE].vk_digest;
    let bundle = VerifiedBlockBundle::sealed(prev, SpineTip { tip, blocks }, proof.stmt.clone(), digest, inner);
    Ok((proof, bundle))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::receipt_step::digest50_from_u64;

    const NFT_DEPTH: usize = 8;
    const CHAIN: ReceiptChainParams =
        ReceiptChainParams { asset_id: 9, anchor_era: 40, nullifier_floor: [0u8; DIGEST_BYTES] };

    /// The Lean-emitted deposit circuit (`Dsig.Spine.SheetpanObligationDemo.depositDemoCircuit`):
    /// 64 words, the receipt words and word `27` public, `amt_out = 0`, and `w28 & w29 = w30`.
    const DEPOSIT_DEMO_SLBC: &[u8] = include_bytes!("../tests/descriptors/sheetpan_obligation_deposit_demo.slbc");

    fn deposit_circuit() -> LoadedSlabCircuit {
        let circuit = LoadedSlabCircuit::from_slbc_bytes(DEPOSIT_DEMO_SLBC).expect("deposit circuit decodes");
        assert_eq!((circuit.num_words(), circuit.pub_io_len()), (64, OBLIGATION_WORDS + 1));
        circuit
    }

    fn deposit_witness(receipt: &BushelReceipt, memo: u64) -> Vec<u64> {
        let mut w = vec![0u64; 64];
        w[..OBLIGATION_WORDS].copy_from_slice(&receipt_obligation_words(receipt));
        w[OBLIGATION_WORDS] = memo;
        (w[28], w[29]) = (0xF0F0, 0x3C3C);
        w[30] = w[28] & w[29];
        w
    }

    fn deposit(nullifier: u64, amount: u64) -> BushelReceipt {
        BushelReceipt {
            bushel_id: 5,
            instance_id: nullifier,
            prev_commit: digest50_from_u64(nullifier ^ 0x1111),
            post_commit: digest50_from_u64(nullifier ^ 0x2222),
            nullifier: digest50_from_u64(nullifier),
            asset_id: CHAIN.asset_id,
            amt_in: amount,
            era: CHAIN.anchor_era + 3,
            ..BushelReceipt::default()
        }
    }

    #[test]
    fn digest50_succ_carries_and_stops_at_the_top() {
        let mut d = [0u8; DIGEST_BYTES];
        d[0] = 0xFF;
        d[1] = 0xFF;
        let next = digest50_succ(&d).unwrap();
        assert_eq!((next[0], next[1], next[2]), (0, 0, 1));
        assert_eq!(digest50_succ(&[0xFF; DIGEST_BYTES]), None);
    }

    #[test]
    fn genesis_tip_carries_the_empty_tree_and_the_chain_parameters() {
        let tree = SortedGapTree::new(NFT_DEPTH).unwrap();
        let genesis = spine_genesis_tip(&CHAIN, &tree.state_digest(), NFT_DEPTH);
        assert!(genesis.is_consistent());
        assert_eq!(genesis.params(), CHAIN);
        let tip = SpineTip::genesis(&genesis);
        assert_eq!((tip.nft_state(), tip.nft_depth(), tip.blocks), (tree.state_digest(), NFT_DEPTH as u64, 0));
        assert_ne!(genesis.state.root, CHAIN.genesis_tip().state.root);
    }

    #[test]
    fn block_bodies_chain_and_every_binding_is_checked() {
        let circuit = deposit_circuit();
        let circuits = [&circuit];
        let mut tree = SortedGapTree::new(NFT_DEPTH).unwrap();
        let params = SpineParams {
            genesis: spine_genesis_tip(&CHAIN, &tree.state_digest(), NFT_DEPTH),
            nft_target: BinTarget::Classical128,
            inner_profile: BinZkProfile::default(),
            inner_mode: ZkPcsMode::default(),
            circuits: &circuits,
        };
        let mut rng = XofRng::from_seed([0x42; 32]);
        let tip0 = SpineTip::genesis(&params.genesis);

        // Block 0: two deposits, then fillers and the seal.
        let (r0, r1) = (deposit(100, 70), deposit(200, 5));
        let digest = *circuit.digest50();
        let with_vk = |r: &BushelReceipt| BushelReceipt { vk_digest: digest, ..*r };
        let (w0, w1) = (deposit_witness(&with_vk(&r0), 0xAAAA), deposit_witness(&with_vk(&r1), 0xBBBB));
        let objects = [
            ObjectTransition { receipt: r0, circuit: &circuit, extra_pub_io: &[0xAAAA], witness: &w0 },
            ObjectTransition { receipt: r1, circuit: &circuit, extra_pub_io: &[0xBBBB], witness: &w1 },
        ];
        let (b0, t0) = prove_block_body(&params, &tip0, &mut tree, &objects, [1; 32], &mut rng).expect("block 0");
        assert_eq!(verify_block_body(&params, &tip0, &b0), Ok(t0));
        let tip1 = SpineTip { tip: t0, blocks: 1 };
        assert_eq!((tip1.nft_state(), t0.state.net), (tree.state_digest(), 75));
        assert_eq!(b0.receipts[SEAL_LANE].bushel_id, SEAL_BUSHEL_ID);
        assert_eq!(b0.receipts[2].bushel_id, FILLER_BUSHEL_ID);

        // Block 1: no objects.
        let (b1, t1) = prove_block_body(&params, &tip1, &mut tree, &[], [2; 32], &mut rng).expect("block 1");
        assert_eq!(verify_block_body(&params, &tip1, &b1), Ok(t1));
        assert_eq!(b1.inner, None);
        assert_eq!(sealed_nft_state(&t1.opening), tree.state_digest());

        // A block does not verify after another tip.
        assert!(verify_block_body(&params, &tip0, &b1).is_err());
        assert!(verify_block_body(&params, &tip1, &b0).is_err());

        let refused = |edit: &dyn Fn(&mut SpineBlockBody)| {
            let mut body = b0.clone();
            edit(&mut body);
            verify_block_body(&params, &tip0, &body).expect_err("an edited block is refused")
        };
        // The object statement: tag, extra public words, circuit, proof.
        assert!(matches!(refused(&|b| b.receipts[0].step_proof_tag ^= 1), BlockError::Lane(0, _)));
        assert!(matches!(refused(&|b| b.extra_pub_io[1][0] ^= 1), BlockError::Lane(1, _)));
        assert!(matches!(refused(&|b| b.receipts[1].vk_digest[0] ^= 1), BlockError::Lane(1, _)));
        assert!(matches!(refused(&|b| b.inner = None), BlockError::Statement(_)));
        assert!(matches!(refused(&|b| b.receipts[0].post_commit[3] ^= 1), BlockError::Lane(0, _)));
        // The seal: object statements, tree states, height, depth.
        assert!(matches!(refused(&|b| b.receipts[SEAL_LANE].vk_digest[7] ^= 1), BlockError::Seal(_)));
        assert!(matches!(refused(&|b| b.receipts[SEAL_LANE].prev_commit[0] ^= 1), BlockError::Seal(_)));
        assert!(matches!(refused(&|b| b.receipts[SEAL_LANE].post_commit[0] ^= 1), BlockError::Nft(_)));
        assert!(matches!(refused(&|b| b.receipts[SEAL_LANE].instance_id = 1), BlockError::Seal(_)));
        assert!(matches!(refused(&|b| b.receipts[SEAL_LANE].step_proof_tag += 1), BlockError::Seal(_)));
        // The layout: fillers move nothing and take the next nullifier; the seal is last.
        assert!(matches!(refused(&|b| b.receipts[5].amt_in = 1), BlockError::Lane(5, _)));
        assert!(matches!(refused(&|b| b.receipts[5].prev_commit[0] = 1), BlockError::Lane(5, _)));
        assert!(matches!(refused(&|b| b.receipts[SEAL_LANE].bushel_id = FILLER_BUSHEL_ID), BlockError::Lane(SEAL_LANE, _)));
        assert!(matches!(refused(&|b| b.receipts[4].bushel_id = SEAL_BUSHEL_ID), BlockError::Lane(4, _)));
        // The tree proof of another block.
        assert!(matches!(refused(&|b| b.nft = b1.nft.clone()), BlockError::Nft(_)));

        // A receipt whose object statement is false cannot be put in a block.
        let payout = BushelReceipt { amt_out: 1, ..deposit(40_000, 9) };
        let w = deposit_witness(&with_vk(&payout), 0);
        let bad = [ObjectTransition { receipt: payout, circuit: &circuit, extra_pub_io: &[0], witness: &w }];
        let tip2 = SpineTip { tip: t1, blocks: 2 };
        let before = tree.state_digest();
        assert!(matches!(
            prove_block_body(&params, &tip2, &mut tree, &bad, [3; 32], &mut rng),
            Err(BlockError::Inner(_))
        ));
        assert_eq!(tree.state_digest(), before);
        // A circuit the chain does not admit is refused by the verifier.
        let none: [&LoadedSlabCircuit; 0] = [];
        let closed = SpineParams { circuits: &none, ..params };
        assert!(matches!(verify_block_body(&closed, &tip0, &b0), Err(BlockError::Lane(0, _))));
    }
}
