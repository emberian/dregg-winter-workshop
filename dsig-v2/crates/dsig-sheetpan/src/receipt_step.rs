//! Conservation receipts and the chain they extend: the one step relation of this crate.
//!
//! A [`BushelReceipt`] is the full 400-bit `Digest50` record of one object transition:
//! `vk_digest`, `prev_commit`, `post_commit`, and `nullifier` are each full 50-byte (`400`-bit)
//! digests packed into 7 canonical `u64` limbs (limb 6 `< 2^16`). A receipt chain absorbs receipts
//! one at a time; its state ([`ReceiptChainState`]) is a 256-bit rolling digest, the last 400-bit
//! nullifier absorbed, and the running balance `net` (value taken in minus value paid out so far,
//! which is the fee the chain has burned).
//!
//! The constraints are not written here. They are Lean circuits in
//! `Dsig.Spine.SheetpanReceiptSlabEmit`, pinned as `SLBC` bytes:
//!
//! * [`RECEIPT_SLOT_SLBC`], the 64-word, 22-row circuit of one receipt against the chain state it
//!   extends: both `nullifier_prev[6]` and `nullifier[6]` have zero top 48 bits (`< 2^16`), the
//!   400-bit nullifier is strictly above the chain's last 400-bit nullifier via a 7-limb
//!   ripple-carry chain, the receipt's deadline `era` is not before the chain's anchor era, and
//!   `net + amt_in = net_next + amt_out` over the integers (so the balance never goes negative
//!   and never wraps);
//! * [`RECEIPT_STEP_SLBC`], [`RECEIPT_BATCH`] of those blocks with canonical limb-6 checks on
//!   `vk_digest`, `prev_commit`, and `post_commit` plus the 3-block `TurboSHAKE256` chain digest
//!   between them, as one standalone circuit run by `dsig_slab::slab_circuit`.
//!
//! Every receipt of a chain has the chain's asset. The next digest is the first 32 bytes of
//! `TurboSHAKE256(msg_320_bytes, DOMAIN_RECEIPT_CHAIN)` across three 136-byte rate blocks (`40`
//! aligned `u64` words = `320` bytes), binding every scalar field and all four 400-bit digests.
//!
//! Not checked: that the object step proof named by `step_proof_tag` verifies under `vk_digest`.
//! That is the object circuit's own proof; a receipt binds its commitment and nothing more.
//! Nullifier freshness here is strict 400-bit ascent along one chain, not sorted-gap tree
//! insertion (that is [`crate::nft_step`]).
//!
//! The recursive proof of [`crate::step`] folds [`crate::stmt::BATCH_LANES`] receipts per step
//! with [`RECEIPT_SLOT_SLBC`] as its SIMD word system and the 3-block sponge on its Keccak
//! coprocessor; [`execute_receipt_batch`] fills that witness. [`prove_bushel_receipt_step`] proves
//! a small batch on its own, hiding the receipts.

use core::cmp::Ordering;

use dsig_binfield::zk_ligero::BinZkProfile;
use dsig_field::keccak::{
    DIGEST_BYTES, DOMAIN_RECEIPT_CHAIN, Digest, RC, keccak_p, round,
};

const TURBOSHAKE_ROUNDS: usize = 12;
use dsig_field::rng::XofRng;
use dsig_slab::slab_circuit::{
    LoadedSlabCircuit, SlabCircuitError, SlabCircuitProof, prove_slab_circuit, verify_slab_circuit,
};
use dsig_slab::word_ops::WordSystem;
use dsig_slab::zk::ZkPcsMode;

use crate::stmt::{BATCH_LANE_WORDS, digest_to_words, words_to_digest};

/// The Lean-emitted circuit of one 400-bit receipt (`SLBC`): 64 words, 22 rows, nothing public.
pub const RECEIPT_SLOT_SLBC: &[u8] = include_bytes!("../descriptors/sheetpan_receipt_slot.slbc");

/// The Lean-emitted standalone circuit (`SLBC`) for [`RECEIPT_BATCH`] 400-bit receipts.
pub const RECEIPT_STEP_SLBC: &[u8] = include_bytes!("../descriptors/sheetpan_bushel_receipt_step.slbc");

/// Receipts per standalone step in the pinned circuit (`pinnedBatchSize`).
pub const RECEIPT_BATCH: usize = 4;

/// Words of a 400-bit receipt (`7` scalar words + `4 * 7 = 28` canonical `Digest50` limbs).
pub const RECEIPT_WORDS: usize = 35;
/// Words hashed by one 3-block absorb (`4` root words + `35` receipt words + `1` `net_next` = `40` words = `320` bytes).
pub const ABSORB_WORDS: usize = 4 + RECEIPT_WORDS + 1;
/// Words of one 3-block `TurboSHAKE256` sponge trace (`3 * 13 * 25 = 975` words).
pub const SPONGE_3BLOCK_WORDS: usize = 3 * (TURBOSHAKE_ROUNDS + 1) * 25;

/// Words of one receipt block of the slot circuit (`64`).
pub const SLOT_WORDS: usize = BATCH_LANE_WORDS;
/// 7 canonical limbs (`0..7`) of the previous 400-bit nullifier.
pub const SLOT_NULLIFIER_PREV: usize = 0;
/// 7 canonical limbs (`7..14`) of this receipt's 400-bit nullifier.
pub const SLOT_NULLIFIER: usize = 7;
pub const SLOT_ANCHOR_ERA: usize = 14;
pub const SLOT_ERA: usize = 15;
pub const SLOT_NET: usize = 16;
pub const SLOT_AMT_IN: usize = 17;
pub const SLOT_AMT_OUT: usize = 18;
pub const SLOT_NET_NEXT: usize = 19;
pub const SLOT_ASSET: usize = 20;
/// 7-limb gap `nullifier - nullifier_prev - 1` (`21..28`).
pub const SLOT_NULLIFIER_GAP: usize = 21;
/// 6 intermediate ripple-carry bits `carry[0..6]` (`28..34`).
pub const SLOT_NULLIFIER_CARRY: usize = 28;
/// `era - anchor_era`.
pub const SLOT_ERA_GAP: usize = 34;
/// `net + amt_in`.
pub const SLOT_GROSS: usize = 35;

/// Indices of slot-linked words inside Block 0 (`0..17`) of the 40-word absorbed message.
/// Block 0: `[root(4), nullifier(7), asset, amt_in, amt_out, era, net_next, bushel_id]`.
/// Block 1: `[vk_digest(7), instance_id, prev_commit(7), post_commit[0..2]]`.
/// Block 2: `[post_commit[2..7], step_proof_tag]`.
pub const ABSORB_NULLIFIER: usize = 4;
pub const ABSORB_ASSET: usize = 11;
pub const ABSORB_AMT_IN: usize = 12;
pub const ABSORB_AMT_OUT: usize = 13;
pub const ABSORB_ERA: usize = 14;
pub const ABSORB_NET_NEXT: usize = 15;
pub const ABSORB_BUSHEL_ID: usize = 16;

// Standalone circuit layout (`Dsig.Spine.SheetpanReceiptSlabEmit`):
// 4 header words (previous root), `RECEIPT_BATCH` blocks of `1063` words each (`64` slot + `24`
// opaque receipt words + `975` 3-block sponge trace), and a closing `64`-word slot block.
const STEP_HEADER_WORDS: usize = 4;
/// Offset of the 24 opaque receipt words (`bushel_id, vk_digest(7), instance_id, prev_commit(7), post_commit(7), step_proof_tag`).
const BLOCK_OPAQUE_OFF: usize = SLOT_WORDS;
const BLOCK_OPAQUE_WORDS: usize = 24;
/// Offset of the 975-word 3-block `TurboSHAKE256` trace inside a block (`88`).
const BLOCK_COMMIT_OFF: usize = BLOCK_OPAQUE_OFF + BLOCK_OPAQUE_WORDS;
const BLOCK_WORDS: usize = BLOCK_COMMIT_OFF + SPONGE_3BLOCK_WORDS;
/// Offset of the four output root limbs inside the 975-word 3-block trace (`650 + 300 = 950`).
const COMMIT_ROOT_OFF: usize = 950;

/// Little-endian 400-bit unsigned comparison of two 50-byte digests (matches Lean `Digest50.toNat`
/// and `panzk_zkvm::sorted_gap_nft::cmp_digest50`).
#[inline]
pub fn cmp_digest50(a: &Digest, b: &Digest) -> Ordering {
    for i in (0..DIGEST_BYTES).rev() {
        match a[i].cmp(&b[i]) {
            Ordering::Equal => continue,
            ord => return ord,
        }
    }
    Ordering::Equal
}

/// Embed a `u64` into the low 8 little-endian bytes of a 50-byte [`Digest`].
#[inline]
pub fn digest50_from_u64(v: u64) -> Digest {
    let mut out = [0u8; DIGEST_BYTES];
    out[..8].copy_from_slice(&v.to_le_bytes());
    out
}

/// Compute the 7-limb gap and 6 intermediate ripple-carry bits for `next + !prev = gap + 2^448`.
/// When `prev < next` as 400-bit little-endian unsigned integers, the top carry-out is `1`.
#[inline]
pub fn fill_ascent400_aux(prev: &[u64; 7], next: &[u64; 7]) -> ([u64; 7], [u64; 6]) {
    let mut carry = 0u128;
    let mut gap = [0u64; 7];
    let mut carries = [0u64; 6];
    for j in 0..7 {
        let sum = (next[j] as u128) + ((!prev[j]) as u128) + carry;
        gap[j] = sum as u64;
        carry = sum >> 64;
        if j < 6 {
            carries[j] = carry as u64;
        }
    }
    (gap, carries)
}

/// One conservation receipt of an object transition or settlement with full 400-bit digests.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BushelReceipt {
    /// The object class the transition belongs to.
    pub bushel_id: u64,
    /// Full 400-bit digest of the verification key the object step was proved under.
    pub vk_digest: Digest,
    /// The object instance.
    pub instance_id: u64,
    /// Full 400-bit commitment to the object's state before the transition.
    pub prev_commit: Digest,
    /// Full 400-bit commitment to the object's state after the transition.
    pub post_commit: Digest,
    /// Full 400-bit nullifier of the consumed state. Strictly above every earlier nullifier of the chain.
    pub nullifier: Digest,
    pub asset_id: u64,
    /// Value the transition takes in.
    pub amt_in: u64,
    /// Value the transition pays out.
    pub amt_out: u64,
    /// Last era at which the receipt may be ordered.
    pub era: u64,
    /// Commitment to the object step proof this receipt is the receipt of.
    pub step_proof_tag: u64,
}

impl Default for BushelReceipt {
    fn default() -> Self {
        Self {
            bushel_id: 0,
            vk_digest: [0u8; DIGEST_BYTES],
            instance_id: 0,
            prev_commit: [0u8; DIGEST_BYTES],
            post_commit: [0u8; DIGEST_BYTES],
            nullifier: [0u8; DIGEST_BYTES],
            asset_id: 0,
            amt_in: 0,
            amt_out: 0,
            era: 0,
            step_proof_tag: 0,
        }
    }
}

/// State of a receipt chain: its rolling digest, the last 400-bit nullifier absorbed, and the balance.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ReceiptChainState {
    pub root: [u64; 4],
    pub last_nullifier: Digest,
    /// Value taken in minus value paid out so far: the fee burned by the chain.
    pub net: u64,
}

impl Default for ReceiptChainState {
    fn default() -> Self {
        Self { root: [0u64; 4], last_nullifier: [0u8; DIGEST_BYTES], net: 0 }
    }
}

impl ReceiptChainState {
    /// The root as the 32 bytes of a [`crate::stmt::StepStmt`] state.
    pub fn root_bytes(&self) -> [u8; 32] {
        crate::stmt::words_to_state(&self.root)
    }
}

/// What a chain is for: fixed at genesis and bound into the genesis root.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ReceiptChainParams {
    pub asset_id: u64,
    /// Era the chain is ordered at; every receipt's `era` is at least this.
    pub anchor_era: u64,
    /// Every 400-bit nullifier of the chain is strictly above this.
    pub nullifier_floor: Digest,
}

impl Default for ReceiptChainParams {
    fn default() -> Self {
        Self { asset_id: 0, anchor_era: 0, nullifier_floor: [0u8; DIGEST_BYTES] }
    }
}

/// A chain state together with the 40-word absorbed message its root is the 3-block digest of.
///
/// The root alone does not show the last nullifier, the balance, the asset or the anchor era;
/// the absorbed message does. The recursive step re-hashes the 3-block message of the state it
/// starts from, and of the genesis state, to read them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ReceiptChainTip {
    pub state: ReceiptChainState,
    /// 40 aligned `u64` words (`320` bytes) whose 3-block `TurboSHAKE256` digest is `state.root`.
    pub opening: [u64; ABSORB_WORDS],
}

impl ReceiptChainParams {
    /// The genesis receipt: the chain's asset, its anchor era as `era`, the floor as nullifier.
    pub fn genesis_receipt(&self) -> BushelReceipt {
        BushelReceipt {
            asset_id: self.asset_id,
            era: self.anchor_era,
            nullifier: self.nullifier_floor,
            ..BushelReceipt::default()
        }
    }

    /// The genesis tip: the genesis receipt absorbed onto the zero root with zero balance.
    pub fn genesis_tip(&self) -> ReceiptChainTip {
        let opening = absorb_message(&[0; 4], &self.genesis_receipt(), 0);
        let state = ReceiptChainState {
            root: digest_of(&opening),
            last_nullifier: self.nullifier_floor,
            net: 0,
        };
        ReceiptChainTip { state, opening }
    }
}

impl ReceiptChainTip {
    /// The parameters a genesis tip was made from.
    pub fn params(&self) -> ReceiptChainParams {
        let nf_words: [u64; 7] = self.opening[ABSORB_NULLIFIER..ABSORB_NULLIFIER + 7].try_into().unwrap();
        ReceiptChainParams {
            asset_id: self.opening[ABSORB_ASSET],
            anchor_era: self.opening[ABSORB_ERA],
            nullifier_floor: words_to_digest(&nf_words),
        }
    }

    /// Whether `opening` hashes to `state.root` and carries `state`'s 400-bit nullifier and balance.
    pub fn is_consistent(&self) -> bool {
        let nf_words = digest_to_words(&self.state.last_nullifier);
        digest_of(&self.opening) == self.state.root
            && self.opening[ABSORB_NULLIFIER..ABSORB_NULLIFIER + 7] == nf_words
            && self.opening[ABSORB_NET_NEXT] == self.state.net
    }
}

/// Why a receipt does not extend a chain, or a proof does not verify.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ReceiptStepError {
    /// The 400-bit nullifier of this receipt is not strictly above the chain's last nullifier.
    NullifierNotAscending(usize),
    /// This receipt's asset differs from the chain's.
    AssetMismatch(usize),
    /// This receipt's deadline is before the anchor era.
    DeadlinePassed(usize),
    /// This receipt pays out more than the chain's balance plus what it takes in.
    Overdrawn(usize),
    /// The balance after this receipt does not fit 64 bits.
    BalanceOverflow(usize),
    /// A step does not start where the previous one ended.
    BrokenChain(usize),
    /// A tip's opening does not hash to its root.
    BadOpening,
    /// The circuit rejected the witness, the proof, or the descriptor bytes.
    Circuit(SlabCircuitError),
}

/// The 40 aligned `u64` words (`320` bytes) hashed across 3 `TurboSHAKE256` blocks when `receipt`
/// is absorbed onto `root`, leaving balance `net_next`. Matches `Dsig.Spine.SheetpanReceiptSlabEmit`
/// `receiptBlock0 ++ receiptBlock1 ++ receiptBlock2` word-for-word.
pub fn absorb_message(root: &[u64; 4], receipt: &BushelReceipt, net_next: u64) -> [u64; ABSORB_WORDS] {
    let nf = digest_to_words(&receipt.nullifier);
    let vk = digest_to_words(&receipt.vk_digest);
    let pre = digest_to_words(&receipt.prev_commit);
    let post = digest_to_words(&receipt.post_commit);

    let mut msg = [0u64; ABSORB_WORDS];
    // Block 0 (17 words): root(4), nullifier(7), asset, amt_in, amt_out, era, net_next, bushel_id.
    msg[0..4].copy_from_slice(root);
    msg[4..11].copy_from_slice(&nf);
    msg[ABSORB_ASSET] = receipt.asset_id;
    msg[ABSORB_AMT_IN] = receipt.amt_in;
    msg[ABSORB_AMT_OUT] = receipt.amt_out;
    msg[ABSORB_ERA] = receipt.era;
    msg[ABSORB_NET_NEXT] = net_next;
    msg[ABSORB_BUSHEL_ID] = receipt.bushel_id;
    // Block 1 (17 words): vk_digest(7), instance_id, prev_commit(7), post_commit[0..2].
    msg[17..24].copy_from_slice(&vk);
    msg[24] = receipt.instance_id;
    msg[25..32].copy_from_slice(&pre);
    msg[32..34].copy_from_slice(&post[0..2]);
    // Block 2 (6 words): post_commit[2..7], step_proof_tag.
    msg[34..39].copy_from_slice(&post[2..7]);
    msg[39] = receipt.step_proof_tag;
    msg
}

/// The three sequential `Keccak-p[1600, 12]` `(input, output)` pairs of a 3-block
/// `TurboSHAKE256(msg_320_bytes, DOMAIN_RECEIPT_CHAIN)` absorb.
pub fn absorb_permutations(msg: &[u64; ABSORB_WORDS]) -> [([u64; 25], [u64; 25]); 3] {
    let mut st = [0u64; 25];
    st[..17].copy_from_slice(&msg[0..17]);
    let in0 = st;
    keccak_p(&mut st, 12);
    let out0 = st;

    for j in 0..17 {
        st[j] ^= msg[17 + j];
    }
    let in1 = st;
    keccak_p(&mut st, 12);
    let out1 = st;

    for j in 0..6 {
        st[j] ^= msg[34 + j];
    }
    st[6] ^= DOMAIN_RECEIPT_CHAIN as u64;
    st[16] ^= 0x80u64 << 56;
    let in2 = st;
    keccak_p(&mut st, 12);
    let out2 = st;

    [(in0, out0), (in1, out1), (in2, out2)]
}

/// Build the exact 975-word (`3 * 13 * 25`) 3-block `TurboSHAKE256` witness trace matching
/// `Dsig.Spine.SheetpanReceiptSlabEmit.emitTurboShake12ThreeBlock`.
pub fn turboshake12_3block_trace(msg: &[u64; ABSORB_WORDS]) -> [u64; SPONGE_3BLOCK_WORDS] {
    let mut words = [0u64; SPONGE_3BLOCK_WORDS];
    let mut st = [0u64; 25];

    // Block 0: words[0..325]
    st[..17].copy_from_slice(&msg[0..17]);
    words[0..25].copy_from_slice(&st);
    for (r, &rc) in RC[RC.len() - TURBOSHAKE_ROUNDS..].iter().enumerate() {
        round(&mut st, rc);
        words[25 * (r + 1)..25 * (r + 2)].copy_from_slice(&st);
    }

    // Block 1: words[325..650]
    for j in 0..17 {
        st[j] ^= msg[17 + j];
    }
    words[325..350].copy_from_slice(&st);
    for (r, &rc) in RC[RC.len() - TURBOSHAKE_ROUNDS..].iter().enumerate() {
        round(&mut st, rc);
        words[325 + 25 * (r + 1)..325 + 25 * (r + 2)].copy_from_slice(&st);
    }

    // Block 2: words[650..975]
    for j in 0..6 {
        st[j] ^= msg[34 + j];
    }
    st[6] ^= DOMAIN_RECEIPT_CHAIN as u64;
    st[16] ^= 0x80u64 << 56;
    words[650..675].copy_from_slice(&st);
    for (r, &rc) in RC[RC.len() - TURBOSHAKE_ROUNDS..].iter().enumerate() {
        round(&mut st, rc);
        words[650 + 25 * (r + 1)..650 + 25 * (r + 2)].copy_from_slice(&st);
    }
    words
}

fn digest_of(msg: &[u64; ABSORB_WORDS]) -> [u64; 4] {
    let perms = absorb_permutations(msg);
    let out = perms[2].1;
    [out[0], out[1], out[2], out[3]]
}

/// One receipt checked against the chain it extends: the next tip and the 64 words of its block
/// of the slot circuit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AbsorbedReceipt {
    pub tip: ReceiptChainTip,
    pub slot: [u64; SLOT_WORDS],
}

/// Check receipt number `index` against `state` and absorb it (the Lean `ReceiptOk` and
/// `chainAbsorb`).
pub fn absorb_receipt(
    params: &ReceiptChainParams,
    state: &ReceiptChainState,
    receipt: &BushelReceipt,
    index: usize,
) -> Result<AbsorbedReceipt, ReceiptStepError> {
    if cmp_digest50(&receipt.nullifier, &state.last_nullifier) != Ordering::Greater {
        return Err(ReceiptStepError::NullifierNotAscending(index));
    }
    if receipt.asset_id != params.asset_id {
        return Err(ReceiptStepError::AssetMismatch(index));
    }
    if receipt.era < params.anchor_era {
        return Err(ReceiptStepError::DeadlinePassed(index));
    }
    let gross = state.net.checked_add(receipt.amt_in).ok_or(ReceiptStepError::BalanceOverflow(index))?;
    let net_next = gross.checked_sub(receipt.amt_out).ok_or(ReceiptStepError::Overdrawn(index))?;

    let prev_nf = digest_to_words(&state.last_nullifier);
    let next_nf = digest_to_words(&receipt.nullifier);
    let (gap, carries) = fill_ascent400_aux(&prev_nf, &next_nf);

    let mut slot = [0u64; SLOT_WORDS];
    slot[SLOT_NULLIFIER_PREV..SLOT_NULLIFIER_PREV + 7].copy_from_slice(&prev_nf);
    slot[SLOT_NULLIFIER..SLOT_NULLIFIER + 7].copy_from_slice(&next_nf);
    slot[SLOT_ANCHOR_ERA] = params.anchor_era;
    slot[SLOT_ERA] = receipt.era;
    slot[SLOT_NET] = state.net;
    slot[SLOT_AMT_IN] = receipt.amt_in;
    slot[SLOT_AMT_OUT] = receipt.amt_out;
    slot[SLOT_NET_NEXT] = net_next;
    slot[SLOT_ASSET] = receipt.asset_id;
    slot[SLOT_NULLIFIER_GAP..SLOT_NULLIFIER_GAP + 7].copy_from_slice(&gap);
    slot[SLOT_NULLIFIER_CARRY..SLOT_NULLIFIER_CARRY + 6].copy_from_slice(&carries);
    slot[SLOT_ERA_GAP] = receipt.era - params.anchor_era;
    slot[SLOT_GROSS] = gross;

    let opening = absorb_message(&state.root, receipt, net_next);
    let next = ReceiptChainState {
        root: digest_of(&opening),
        last_nullifier: receipt.nullifier,
        net: net_next,
    };
    Ok(AbsorbedReceipt { tip: ReceiptChainTip { state: next, opening }, slot })
}

/// Absorb `receipts` in order from `prev`, returning every intermediate result.
pub fn execute_receipt_batch(
    params: &ReceiptChainParams,
    prev: &ReceiptChainState,
    receipts: &[BushelReceipt],
) -> Result<Vec<AbsorbedReceipt>, ReceiptStepError> {
    let mut state = *prev;
    let mut out = Vec::with_capacity(receipts.len());
    for (k, r) in receipts.iter().enumerate() {
        let absorbed = absorb_receipt(params, &state, r, k)?;
        state = absorbed.tip.state;
        out.push(absorbed);
    }
    Ok(out)
}

/// Load the pinned 400-bit slot circuit.
pub fn receipt_slot_circuit() -> Result<LoadedSlabCircuit, ReceiptStepError> {
    LoadedSlabCircuit::from_slbc_bytes(RECEIPT_SLOT_SLBC).map_err(ReceiptStepError::Circuit)
}

/// The slot circuit as the word system each receipt of a SIMD segment is proved under.
///
/// # Panics
/// If the pinned bytes are not a 64-word circuit of at most 32 AND rows and nothing else: the
/// recursive verifier circuit is laid out for exactly that shape (`word_vars = 6, row_vars = 5`).
pub fn receipt_slot_word_system() -> WordSystem {
    let circuit = receipt_slot_circuit().expect("pinned slot circuit decodes");
    let system = circuit.pure_and_system().expect("slot circuit is AND rows only");
    assert_eq!(system.word_count, SLOT_WORDS, "slot circuit word count");
    assert!(system.num_rows() <= 32, "slot circuit row count");
    system
}

/// Load the pinned standalone step circuit.
pub fn receipt_step_circuit() -> Result<LoadedSlabCircuit, ReceiptStepError> {
    LoadedSlabCircuit::from_slbc_bytes(RECEIPT_STEP_SLBC).map_err(ReceiptStepError::Circuit)
}

/// Public statement of one standalone 400-bit receipt step.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ReceiptStepStmt {
    pub prev: ReceiptChainState,
    pub post: ReceiptChainState,
    pub params_asset_id: u64,
    pub params_anchor_era: u64,
}

impl ReceiptStepStmt {
    /// The 26 public words, in the exact order of Lean's `stmtWords`.
    pub fn pub_io(&self) -> [u64; 26] {
        let (p, q) = (&self.prev, &self.post);
        let p_nf = digest_to_words(&p.last_nullifier);
        let q_nf = digest_to_words(&q.last_nullifier);
        let mut out = [0u64; 26];
        out[0..4].copy_from_slice(&p.root);
        out[4..11].copy_from_slice(&p_nf);
        out[11] = p.net;
        out[12..16].copy_from_slice(&q.root);
        out[16..23].copy_from_slice(&q_nf);
        out[23] = q.net;
        out[24] = self.params_asset_id;
        out[25] = self.params_anchor_era;
        out
    }

    /// Value burned by the step: what its receipts took in minus what they paid out.
    pub fn burned(&self) -> u64 {
        self.post.net - self.prev.net
    }
}

/// Proving parameters of the standalone receipt step.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ReceiptStepParams {
    pub profile: BinZkProfile,
    pub mode: ZkPcsMode,
}

/// Check a batch against `prev` and fill the witness of the standalone 400-bit step circuit.
pub fn synthesize_receipt_step_witness(
    params: &ReceiptChainParams,
    prev: &ReceiptChainState,
    receipts: &[BushelReceipt; RECEIPT_BATCH],
) -> Result<(ReceiptStepStmt, Vec<u64>), ReceiptStepError> {
    let absorbed = execute_receipt_batch(params, prev, receipts)?;
    let mut w = vec![0u64; STEP_HEADER_WORDS + BLOCK_WORDS * RECEIPT_BATCH + SLOT_WORDS];
    w[..4].copy_from_slice(&prev.root);
    for (k, (a, r)) in absorbed.iter().zip(receipts).enumerate() {
        let b = STEP_HEADER_WORDS + BLOCK_WORDS * k;
        w[b..b + SLOT_WORDS].copy_from_slice(&a.slot);
        let vk_w = digest_to_words(&r.vk_digest);
        let pre_w = digest_to_words(&r.prev_commit);
        let post_w = digest_to_words(&r.post_commit);
        w[b + BLOCK_OPAQUE_OFF] = r.bushel_id;
        w[b + BLOCK_OPAQUE_OFF + 1..b + BLOCK_OPAQUE_OFF + 8].copy_from_slice(&vk_w);
        w[b + BLOCK_OPAQUE_OFF + 8] = r.instance_id;
        w[b + BLOCK_OPAQUE_OFF + 9..b + BLOCK_OPAQUE_OFF + 16].copy_from_slice(&pre_w);
        w[b + BLOCK_OPAQUE_OFF + 16..b + BLOCK_OPAQUE_OFF + 23].copy_from_slice(&post_w);
        w[b + BLOCK_OPAQUE_OFF + 23] = r.step_proof_tag;
        let trace = turboshake12_3block_trace(&a.tip.opening);
        debug_assert_eq!(trace[COMMIT_ROOT_OFF..COMMIT_ROOT_OFF + 4], a.tip.state.root);
        w[b + BLOCK_COMMIT_OFF..b + BLOCK_WORDS].copy_from_slice(&trace);
    }
    let post = absorbed.last().map_or(*prev, |a| a.tip.state);
    let closing = STEP_HEADER_WORDS + BLOCK_WORDS * RECEIPT_BATCH;
    w[closing + SLOT_NULLIFIER_PREV..closing + SLOT_NULLIFIER_PREV + 7]
        .copy_from_slice(&digest_to_words(&post.last_nullifier));
    w[closing + SLOT_NET] = post.net;
    w[closing + SLOT_ASSET] = params.asset_id;
    w[closing + SLOT_ANCHOR_ERA] = params.anchor_era;
    let stmt = ReceiptStepStmt {
        prev: *prev,
        post,
        params_asset_id: params.asset_id,
        params_anchor_era: params.anchor_era,
    };
    Ok((stmt, w))
}

/// A proof that some batch of [`RECEIPT_BATCH`] receipts takes `stmt.prev` to `stmt.post`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReceiptStepProof {
    pub stmt: ReceiptStepStmt,
    pub proof: SlabCircuitProof,
}

/// Prove one standalone step. `context` is bound into the proof's statement.
pub fn prove_bushel_receipt_step(
    circuit: &LoadedSlabCircuit,
    proving: ReceiptStepParams,
    params: &ReceiptChainParams,
    prev: &ReceiptChainState,
    receipts: &[BushelReceipt; RECEIPT_BATCH],
    context: &[u8],
    rng: &mut XofRng,
) -> Result<ReceiptStepProof, ReceiptStepError> {
    let (stmt, witness) = synthesize_receipt_step_witness(params, prev, receipts)?;
    let proof = prove_slab_circuit(circuit, &stmt.pub_io(), &witness, context, proving.profile, proving.mode, rng)
        .map_err(ReceiptStepError::Circuit)?;
    Ok(ReceiptStepProof { stmt, proof })
}

/// Verify one standalone step against its own statement.
pub fn verify_bushel_receipt_step(
    circuit: &LoadedSlabCircuit,
    proving: ReceiptStepParams,
    step: &ReceiptStepProof,
    context: &[u8],
) -> Result<(), ReceiptStepError> {
    verify_slab_circuit(circuit, &step.stmt.pub_io(), context, proving.profile, proving.mode, &step.proof)
        .map_err(ReceiptStepError::Circuit)
}

/// Verify a chain of standalone steps from the genesis of `params`: each step verifies, is for
/// the chain's asset and anchor era, and starts where the previous one ended. Returns the tip
/// state. Cost is one full verification per step; the recursive proof of [`crate::step`] is the
/// constant-size alternative.
pub fn verify_bushel_receipt_chain(
    circuit: &LoadedSlabCircuit,
    proving: ReceiptStepParams,
    params: &ReceiptChainParams,
    steps: &[ReceiptStepProof],
    context: &[u8],
) -> Result<ReceiptChainState, ReceiptStepError> {
    let mut state = params.genesis_tip().state;
    for (i, step) in steps.iter().enumerate() {
        if step.stmt.prev != state {
            return Err(ReceiptStepError::BrokenChain(i));
        }
        if step.stmt.params_asset_id != params.asset_id || step.stmt.params_anchor_era != params.anchor_era {
            return Err(ReceiptStepError::AssetMismatch(i));
        }
        verify_bushel_receipt_step(circuit, proving, step, context)?;
        state = step.stmt.post;
    }
    Ok(state)
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_field::keccak::turboshake256;

    fn test_params() -> ReceiptChainParams {
        ReceiptChainParams {
            asset_id: 7,
            anchor_era: 100,
            nullifier_floor: digest50_from_u64(5),
        }
    }

    fn tagged_digest(tag: u8, hi_byte: u8) -> Digest {
        let mut d = [0u8; DIGEST_BYTES];
        for (i, b) in d.iter_mut().enumerate() {
            *b = tag.wrapping_add((i as u8).wrapping_mul(17));
        }
        d[49] = hi_byte;
        d
    }

    fn batch(first_nullifier: u64, hi_byte: u8) -> [BushelReceipt; RECEIPT_BATCH] {
        let params = test_params();
        core::array::from_fn(|k| {
            let mut nf = digest50_from_u64(first_nullifier + 3 * k as u64);
            nf[49] = hi_byte;
            nf[24] = (k as u8).wrapping_add(1);
            BushelReceipt {
                bushel_id: 0xB0 + k as u64,
                vk_digest: tagged_digest(0x70 + k as u8, 0xA0 + k as u8),
                instance_id: 0x100 + k as u64,
                prev_commit: tagged_digest(0x10 + k as u8, 0xB0 + k as u8),
                post_commit: tagged_digest(0x20 + k as u8, 0xC0 + k as u8),
                nullifier: nf,
                asset_id: params.asset_id,
                amt_in: if k % 2 == 0 { 50 } else { 0 },
                amt_out: if k % 2 == 0 { 0 } else { 45 },
                era: params.anchor_era + k as u64,
                step_proof_tag: 0xA000 + k as u64,
            }
        })
    }

    #[test]
    fn three_block_absorb_matches_standard_turboshake256_rfc9861() {
        let params = test_params();
        let genesis = params.genesis_tip();
        let r = batch(6, 0x33)[0];
        let opening = absorb_message(&genesis.state.root, &r, 50);
        let msg_bytes: Vec<u8> = opening.iter().flat_map(|w| w.to_le_bytes()).collect();
        assert_eq!(msg_bytes.len(), 320);

        let mut expected = [0u8; 32];
        turboshake256(&msg_bytes, DOMAIN_RECEIPT_CHAIN, &mut expected);
        let expected_words = crate::stmt::state_to_words(&expected);
        assert_eq!(digest_of(&opening), expected_words);

        let trace = turboshake12_3block_trace(&opening);
        assert_eq!(&trace[COMMIT_ROOT_OFF..COMMIT_ROOT_OFF + 4], &expected_words);
    }

    #[test]
    fn receipt_slot_circuit_has_the_shape_the_recursion_is_laid_out_for() {
        let system = receipt_slot_word_system();
        assert_eq!((system.word_count, system.num_rows()), (SLOT_WORDS, 22));
        assert_eq!((system.transparent_word_vars(), system.transparent_row_vars()), (6, 5));
    }

    #[test]
    fn receipt_slot_circuit_accepts_exactly_the_valid_400bit_receipts() {
        let params = test_params();
        let system = receipt_slot_word_system();
        let genesis = params.genesis_tip();
        assert!(genesis.is_consistent());
        assert_eq!(genesis.params(), params);

        // Exercise carry across limb boundaries: low words decrease while byte 49 ascends!
        let mut r_hi = batch(6, 0x01);
        r_hi[0].nullifier = [0xFFu8; DIGEST_BYTES];
        r_hi[0].nullifier[49] = 0x01;
        r_hi[1].nullifier = [0x00u8; DIGEST_BYTES];
        r_hi[1].nullifier[49] = 0x02;
        r_hi[2].nullifier = [0x00u8; DIGEST_BYTES];
        r_hi[2].nullifier[49] = 0x02;
        r_hi[2].nullifier[8] = 0x01;
        r_hi[3].nullifier = [0xAAu8; DIGEST_BYTES];
        r_hi[3].nullifier[49] = 0xFE;

        let absorbed = execute_receipt_batch(&params, &genesis.state, &r_hi).unwrap();
        for (k, a) in absorbed.iter().enumerate() {
            assert!(system.eval_check(&a.slot), "receipt {k}");
            assert!(a.tip.is_consistent());
        }
        assert_eq!(absorbed.last().unwrap().tip.state.net, 10);

        let good = absorbed[1].slot;
        let reject = |edit: &dyn Fn(&mut [u64; SLOT_WORDS])| {
            let mut s = good;
            edit(&mut s);
            assert!(!system.eval_check(&s));
        };
        // Equal 400-bit nullifier rejected.
        reject(&|s| {
            for j in 0..7 {
                s[SLOT_NULLIFIER + j] = s[SLOT_NULLIFIER_PREV + j];
            }
        });
        // Non-canonical top-48 bits in limb 6 (`>= 2^16`) rejected on both prev and next!
        reject(&|s| s[SLOT_NULLIFIER_PREV + 6] |= 1u64 << 16);
        reject(&|s| s[SLOT_NULLIFIER + 6] |= 1u64 << 40);
        // Deadline and balance violations rejected.
        reject(&|s| s[SLOT_ERA] = s[SLOT_ANCHOR_ERA] - 1);
        reject(&|s| s[SLOT_NET_NEXT] += 1);
        reject(&|s| s[SLOT_AMT_OUT] += 1);
        reject(&|s| s[SLOT_AMT_IN] ^= 1 << 40);
    }

    #[test]
    fn invalid_receipts_are_refused() {
        let params = test_params();
        let genesis = params.genesis_tip().state;
        let good = batch(6, 0x00);
        let refuse = |edit: &dyn Fn(&mut [BushelReceipt; RECEIPT_BATCH])| {
            let mut r = good;
            edit(&mut r);
            execute_receipt_batch(&params, &genesis, &r).unwrap_err()
        };
        assert_eq!(refuse(&|r| r[0].nullifier = digest50_from_u64(5)), ReceiptStepError::NullifierNotAscending(0));
        assert_eq!(refuse(&|r| r[2].nullifier = r[1].nullifier), ReceiptStepError::NullifierNotAscending(2));
        assert_eq!(refuse(&|r| r[3].asset_id += 1), ReceiptStepError::AssetMismatch(3));
        assert_eq!(refuse(&|r| r[0].era = params.anchor_era - 1), ReceiptStepError::DeadlinePassed(0));
        assert_eq!(refuse(&|r| r[1].amt_out = 51), ReceiptStepError::Overdrawn(1));
        assert_eq!(refuse(&|r| r[2].amt_in = u64::MAX), ReceiptStepError::BalanceOverflow(2));
    }

    #[test]
    fn the_digest_binds_every_400bit_receipt_field_including_byte_49() {
        let params = test_params();
        let genesis = params.genesis_tip().state;
        let base_r = batch(6, 0x11)[0];
        let base = absorb_receipt(&params, &genesis, &base_r, 0).unwrap().tip.state.root;
        let edits: [fn(&mut BushelReceipt); 10] = [
            |r| r.bushel_id ^= 1,
            |r| r.vk_digest[0] ^= 1,
            |r| r.vk_digest[49] ^= 1,
            |r| r.instance_id ^= 1,
            |r| r.prev_commit[0] ^= 1,
            |r| r.prev_commit[49] ^= 1,
            |r| r.post_commit[0] ^= 1,
            |r| r.post_commit[49] ^= 1,
            |r| r.nullifier[49] ^= 0x80,
            |r| r.step_proof_tag ^= 1,
        ];
        for edit in edits {
            let mut r = base_r;
            edit(&mut r);
            assert_ne!(absorb_receipt(&params, &genesis, &r, 0).unwrap().tip.state.root, base);
        }
    }

    #[test]
    fn honest_witness_satisfies_the_standalone_400bit_circuit() {
        let params = test_params();
        let circuit = receipt_step_circuit().unwrap();
        assert_eq!(circuit.num_words(), STEP_HEADER_WORDS + BLOCK_WORDS * RECEIPT_BATCH + SLOT_WORDS);
        assert_eq!(circuit.pub_io_len(), 26);

        let genesis = params.genesis_tip().state;
        let (stmt, w) = synthesize_receipt_step_witness(&params, &genesis, &batch(6, 0x10)).unwrap();
        circuit.check_witness(&stmt.pub_io(), &w).unwrap();
        assert_eq!(stmt.burned(), 10);

        // Tampering opaque high-byte digest words, canonical limb-6 upper bits, or any public word fails!
        let b = STEP_HEADER_WORDS + BLOCK_WORDS;
        for idx in [
            b + BLOCK_OPAQUE_OFF,
            b + BLOCK_OPAQUE_OFF + 7,  // vk_digest[6]
            b + BLOCK_OPAQUE_OFF + 15, // prev_commit[6]
            b + BLOCK_OPAQUE_OFF + 22, // post_commit[6]
            b + BLOCK_OPAQUE_OFF + 23, // step_proof_tag
            b + SLOT_AMT_IN,
            b + SLOT_NULLIFIER_PREV + 6,
            b + SLOT_ASSET,
        ] {
            let mut bad = w.clone();
            bad[idx] ^= 1;
            assert!(circuit.check_witness(&stmt.pub_io(), &bad).is_err(), "word {idx}");
        }
        // Non-canonical top bit on vk_digest[6] rejected even if sponge were updated!
        {
            let mut bad = w.clone();
            bad[b + BLOCK_OPAQUE_OFF + 7] |= 1u64 << 20;
            assert!(circuit.check_witness(&stmt.pub_io(), &bad).is_err());
        }
        for p in 0..26 {
            let mut io = stmt.pub_io();
            io[p] ^= 1;
            assert!(circuit.check_witness(&io, &w).is_err(), "public word {p}");
        }
    }

    #[test]
    fn two_step_400bit_chain_proves_and_verifies() {
        let params = test_params();
        let circuit = receipt_step_circuit().unwrap();
        let proving = ReceiptStepParams::default();
        let genesis = params.genesis_tip().state;
        let mut rng = XofRng::from_seed([0x5E; 32]);
        let ctx = b"receipt-chain-400bit-test";

        let s0 = prove_bushel_receipt_step(&circuit, proving, &params, &genesis, &batch(6, 0x10), ctx, &mut rng).unwrap();
        let s1 = prove_bushel_receipt_step(&circuit, proving, &params, &s0.stmt.post, &batch(1, 0x20), ctx, &mut rng)
            .unwrap();
        let steps = [s0, s1];
        assert_eq!(verify_bushel_receipt_chain(&circuit, proving, &params, &steps, ctx), Ok(steps[1].stmt.post));
        assert_eq!(steps[1].stmt.post.net, 20);

        assert!(verify_bushel_receipt_chain(&circuit, proving, &params, &steps, b"other").is_err());
        let swapped = [steps[1].clone(), steps[0].clone()];
        assert_eq!(
            verify_bushel_receipt_chain(&circuit, proving, &params, &swapped, ctx),
            Err(ReceiptStepError::BrokenChain(0))
        );
        let mut lied = steps[0].clone();
        lied.stmt.post.net += 1;
        assert!(verify_bushel_receipt_step(&circuit, proving, &lied, ctx).is_err());
        let mut lied_nf = steps[0].clone();
        lied_nf.stmt.post.last_nullifier[49] ^= 1;
        assert!(verify_bushel_receipt_step(&circuit, proving, &lied_nf, ctx).is_err());
    }
}
