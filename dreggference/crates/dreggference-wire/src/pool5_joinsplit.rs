// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Single-source `#![no_std]` `DRGPOOL5` `2-in / 2-out` gasless `JoinSplit` (in-circuit
//! `relayer_fee` + `relayer_recipient_binding` + zero-value random-nullifier dummy inputs +
//! optional typed `out_note0` `app_tag` + `DRGLINK/BUS/v1` Proof-of-Innocence links),
//! Association-Set Proof-of-Innocence hash helpers, and scoped read-only `vk_audit` helpers
//! matching `PanZk.Pool.Pool5JoinSplitAndPoi` bit-for-bit.

pub mod rfq;

#[cfg(feature = "alloc")]
use alloc::vec::Vec;

use dsig_field::keccak::keccak_p12;
#[cfg(feature = "alloc")]
use dsig_field::keccak::{round, RC12};

use crate::anon_pool::keccak256_hash;
/// Tree hash family selector shared with the EVM-vault JoinSplit (`pool5_joinsplit_evm`).
pub use crate::pool5_joinsplit_evm::Pool5HashMode;
#[cfg(feature = "alloc")]
use crate::coreceipt_flash::ShieldedCoReceiptTerms;
use crate::pool5::{absorb_one_block, pool5_owner_root, DrgPool5Note};
#[cfg(feature = "alloc")]
use crate::pool5::{
    pool5_input_index, pool5_nullifier, pool5_pk_prf, Pool5Error, POOL5_NOTE_TAG, POOL5_NULLIFIER_TAG,
    POOL5_OWNER_TAG, POOL5_PK_TAG,
};
#[cfg(feature = "alloc")]
use crate::pool_spend::{QuadStep, POOL_NODE_TAG};

/// `15 B` domain tag of intermediate gasless routing hash (`15 + 96 = 111 B <= 135 B`).
pub const POOL5_JS_ROUTE_TAG: &[u8; 15] = b"DRGJS5/ROUTE/v1";
/// `14 B` domain tag of in-circuit `relayer_recipient_binding` (`14 + 80 = 94 B <= 135 B`).
pub const POOL5_JS_BIND_TAG: &[u8; 14] = b"DRGJS5/BIND/v1";
/// `14 B` domain tag of `DRGLINK/BUS/v1` multi-ZKP port commitment (`14 + 120 = 134 B <= 135 B`).
pub const POOL5_POI_BUS_TAG: &[u8; 14] = b"DRGLINK/BUS/v1";
/// `13 B` domain tag of clean association-set 4-ary Merkle leaves (`13 + 40 = 53 B <= 135 B`).
pub const POOL5_POI_CLEAN_LEAF_TAG: &[u8; 13] = b"DRGPOI/CLN/v1";
/// `13 B` domain tag of sorted-gap bad-deposits tree leaves (`13 + 16 = 29 B <= 135 B`).
pub const POOL5_POI_GAP_LEAF_TAG: &[u8; 13] = b"DRGPOI/GAP/v1";
/// `22 B` domain tag for read-only audit viewing key root (`"DRGPOOL5/VIEW-AUDIT/v1"`).
pub const POOL5_VIEW_AUDIT_TAG: &[u8; 22] = b"DRGPOOL5/VIEW-AUDIT/v1";
/// `21 B` domain tag for domain-separated spend key derivation (`"DRGPOOL5/SPEND-KEY/v1"`).
pub const POOL5_SPEND_KEY_TAG: &[u8; 21] = b"DRGPOOL5/SPEND-KEY/v1";
/// `22 B` domain tag for deriving a scoped auditor/tax `vk_audit` from `vk_audit_root`.
pub const POOL5_VIEW_SCOPE_TAG: &[u8; 22] = b"DRGPOOL5/VIEW-SCOPE/v1";

/// Canonical `DRGLINK/BUS/v1` schema identifier linking `Pool5JoinSplit` to `Pool5AssociationProof`.
pub const POOL5_POI_BUS_SCHEMA_V1: u64 = 0x504F_4935_0000_0001;

/// Number of public `u64` words in `pool5JoinSplitCircuit` (`42` words):
/// `pool_root(4) || pool_scope(4) || nf0(4) || nf1(4) || cm_out0(4) || cm_out1(4) ||
///  pub_asset(4) || public_withdraw_amount(1) || relayer_fee(1) ||
///  relayer_recipient_binding(4) || poi_link_commit0(4) || poi_link_commit1(4)`.
pub const POOL5_JOINSPLIT_PUB_WORDS: usize = 42;
/// Canonical verifier public-I/O byte length for `POOL5_JOINSPLIT_PUB_WORDS` (`422 B`).
pub const POOL5_JOINSPLIT_PUB_IO_BYTES: usize = 2 + 10 * POOL5_JOINSPLIT_PUB_WORDS;
/// Number of public `u64` words in `pool5AssociationProofCircuit` (`18` words).
pub const POOL5_POI_PUB_WORDS: usize = 18;

/// Largest 4-ary depth with an emitted `pool5JoinSplitCircuit` (`d = 16`: `4^16 = 2^32` leaves,
/// `15,752` words, still the `2^14`-word table of `d = 12`). The deployed `DRGPOOL5` tree is
/// [`crate::pool5::POOL5_QUAD_DEPTH`] deep; a JoinSplit witness may be built for any emitted depth.
pub const POOL5_JOINSPLIT_MAX_DEPTH: usize = 16;

/// Exact witness trace length of `PanZk.Pool.Pool5JoinSplitAndPoi.pool5JoinSplitCircuit(depth)`.
pub const fn pool5_joinsplit_words(depth: usize) -> usize {
    4_712 + 690 * depth
}

/// One-block `TurboSHAKE256` calls of a depth-`depth` JoinSplit (Lean `jsKeccakSlots`): per input
/// `pkPrf, ownerRoot, cmIn, nf, poiLink` and `depth` Merkle steps, then `cmOut0, cmOut1, routeHash,
/// binding`. Call `k` (in this order) is bank slot `k` of the banked circuit.
pub const fn pool5_joinsplit_keccak_slots(depth: usize) -> usize {
    2 * (5 + depth) + 4
}

/// Slot stride of `pool5JoinSplitBankedStd` (Lean `jsBankStride`, `16 * 21`): slot `k` holds its
/// 13 Keccak states at words `bank + 336 k ..< bank + 336 k + 325`.
pub const POOL5_JOINSPLIT_BANK_STRIDE: usize = 336;

/// Words of one Keccak call's 13 states.
const KECCAK_SLOT_WORDS: usize = 325;

/// Exact witness trace length of `PanZk.Pool.Pool5JoinSplitAndPoi.pool5JoinSplitBankedStd(depth)`:
/// the public words, the bank, and the `120 + 40 depth` words of the body outside Keccak calls.
pub const fn pool5_joinsplit_banked_words(depth: usize) -> usize {
    POOL5_JOINSPLIT_PUB_WORDS
        + pool5_joinsplit_keccak_slots(depth) * POOL5_JOINSPLIT_BANK_STRIDE
        + 120
        + 40 * depth
}

/// Which compiled form of `Pool5JoinSplit` a witness, VK and proof belong to. Both forms constrain
/// the same statement (`ValidPool5JoinSplit`, one Lean body `pool5JoinSplitBody`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Pool5JoinSplitForm {
    /// `pool5JoinSplitCircuit d`: every Keccak call inline, `WPRG` v1 (the devnet circuit).
    Flat,
    /// `pool5JoinSplitBankedStd d`: Keccak calls in a chunked `UniformRowBlock` bank, `SLBC` v2,
    /// lowered by the `SLIR` verifier.
    Banked,
}

/// The form a Solana pool registers for its JoinSplit key and every wallet proves for it. The
/// banked form verifies on SBF in 39.1M compute units against the flat form's 90.5M (depth 12,
/// Everyday80, LiteSVM, the same opening) and its key is 0.64 MB against 2.82 MB.
pub const POOL5_JOINSPLIT_SOLANA_FORM: Pool5JoinSplitForm = Pool5JoinSplitForm::Banked;

impl Pool5JoinSplitForm {
    /// Lean witness trace length at `depth`.
    pub const fn words(self, depth: usize) -> usize {
        match self {
            Self::Flat => pool5_joinsplit_words(depth),
            Self::Banked => pool5_joinsplit_banked_words(depth),
        }
    }
}

/// Exact witness trace length of `PanZk.Pool.Pool5JoinSplitAndPoi.pool5AssociationProofCircuit(depth)`.
pub const fn pool5_poi_words(depth: usize) -> usize {
    1_017 + 690 * depth
}

const _: () = {
    assert!(pool5_joinsplit_words(2) == 6_092);
    assert!(pool5_joinsplit_words(12) == 12_992);
    assert!(pool5_joinsplit_words(16) == 15_752);
    assert!(pool5_joinsplit_words(POOL5_JOINSPLIT_MAX_DEPTH) <= 1 << 14);
    assert!(KECCAK_SLOT_WORDS <= POOL5_JOINSPLIT_BANK_STRIDE);
    assert!(pool5_joinsplit_banked_words(2) == 6_290);
    assert!(pool5_joinsplit_banked_words(12) == 13_410);
    assert!(pool5_joinsplit_banked_words(16) == 16_258);
    assert!(pool5_joinsplit_banked_words(POOL5_JOINSPLIT_MAX_DEPTH) <= 1 << 14);
    assert!(pool5_poi_words(2) == 2_397);
    assert!(pool5_poi_words(6) == 5_157);
    assert!(pool5_poi_words(12) == 9_297);
};

#[inline]
fn ct_eq_32(a: &[u8; 32], b: &[u8; 32]) -> bool {
    let mut diff = 0u8;
    for i in 0..32 {
        diff |= a[i] ^ b[i];
    }
    diff == 0
}

#[cfg(feature = "std")]
#[inline]
fn is_zero_32(a: &[u8; 32]) -> bool {
    ct_eq_32(a, &[0u8; 32])
}

#[inline]
fn limbs_to_32(st: &[u64; 25], first: usize) -> [u8; 32] {
    let mut out = [0u8; 32];
    for i in 0..4 {
        out[8 * i..8 * i + 8].copy_from_slice(&st[first + i].to_le_bytes());
    }
    out
}

#[inline]
fn tshake_one_block_32(tag: &[u8], body: &[u8]) -> [u8; 32] {
    let mut st = absorb_one_block(tag, body);
    keccak_p12(&mut st);
    limbs_to_32(&st, 0)
}

#[cfg(feature = "alloc")]
#[inline]
fn bytes32_to_words(b: &[u8; 32]) -> [u64; 4] {
    core::array::from_fn(|i| u64::from_le_bytes(b[8 * i..8 * i + 8].try_into().unwrap()))
}

#[cfg(feature = "alloc")]
#[inline]
pub(crate) fn carry_word(a: u64, b: u64, cin: bool) -> u64 {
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

/// Intermediate `111 B` single-block `TurboSHAKE256` routing hash matching Lean `joinSplitRouteHash`:
/// `TurboSHAKE256("DRGJS5/ROUTE/v1" || recipient || relayer || target_chain_scope)[0..32]`.
pub fn pool5_joinsplit_route_hash(
    recipient: &[u8; 32],
    relayer: &[u8; 32],
    target_chain_scope: &[u8; 32],
) -> [u8; 32] {
    let mut body = [0u8; 96];
    body[0..32].copy_from_slice(recipient);
    body[32..64].copy_from_slice(relayer);
    body[64..96].copy_from_slice(target_chain_scope);
    tshake_one_block_32(POOL5_JS_ROUTE_TAG, &body)
}

/// Deterministic in-circuit gasless relayer + recipient + chain-scope + memo binding matching
/// Lean `joinSplitBinding` bit-for-bit:
/// `TurboSHAKE256("DRGJS5/BIND/v1" || route_hash || relayer_fee_le8 || public_withdraw_amount_le8 || memo_hash)[0..32]`.
pub fn pool5_joinsplit_binding(
    recipient: &[u8; 32],
    relayer: &[u8; 32],
    relayer_fee: u64,
    public_withdraw_amount: u64,
    target_chain_scope: &[u8; 32],
    memo_hash: &[u8; 32],
) -> [u8; 32] {
    let route = pool5_joinsplit_route_hash(recipient, relayer, target_chain_scope);
    let mut body = [0u8; 80];
    body[0..32].copy_from_slice(&route);
    body[32..40].copy_from_slice(&relayer_fee.to_le_bytes());
    body[40..48].copy_from_slice(&public_withdraw_amount.to_le_bytes());
    body[48..80].copy_from_slice(memo_hash);
    tshake_one_block_32(POOL5_JS_BIND_TAG, &body)
}

/// Salted `134 B` single-block `DRGLINK/BUS/v1` Proof-of-Innocence link commitment matching Lean
/// `poiBusCommit` bit-for-bit:
/// `TurboSHAKE256("DRGLINK/BUS/v1" || bus_schema || note_cm || deposit_leaf_idx || pool_scope || dummy_flag || bus_salt)[0..32]`.
pub fn pool5_poi_bus_commit(
    bus_schema: u64,
    note_cm: &[u8; 32],
    deposit_leaf_idx: u64,
    pool_scope: &[u8; 32],
    is_dummy: bool,
    bus_salt: &[u8; 32],
) -> [u8; 32] {
    let mut body = [0u8; 120];
    body[0..8].copy_from_slice(&bus_schema.to_le_bytes());
    body[8..40].copy_from_slice(note_cm);
    body[40..48].copy_from_slice(&deposit_leaf_idx.to_le_bytes());
    body[48..80].copy_from_slice(pool_scope);
    body[80..88].copy_from_slice(&u64::from(is_dummy).to_le_bytes());
    body[88..120].copy_from_slice(bus_salt);
    tshake_one_block_32(POOL5_POI_BUS_TAG, &body)
}

/// Clean association-set leaf (`53 B`, 1 block) matching Lean `assocCleanLeaf`.
pub fn pool5_assoc_clean_leaf(deposit_leaf_idx: u64, note_cm: &[u8; 32]) -> [u8; 32] {
    let mut body = [0u8; 40];
    body[0..8].copy_from_slice(&deposit_leaf_idx.to_le_bytes());
    body[8..40].copy_from_slice(note_cm);
    tshake_one_block_32(POOL5_POI_CLEAN_LEAF_TAG, &body)
}

/// Sorted-gap bad-deposits tree leaf (`29 B`, 1 block) matching Lean `assocGapLeaf`.
pub fn pool5_assoc_gap_leaf(bad_gap_lo: u64, bad_gap_hi: u64) -> [u8; 32] {
    let mut body = [0u8; 16];
    body[0..8].copy_from_slice(&bad_gap_lo.to_le_bytes());
    body[8..16].copy_from_slice(&bad_gap_hi.to_le_bytes());
    tshake_one_block_32(POOL5_POI_GAP_LEAF_TAG, &body)
}

/// Read-only audit viewing key root `vk_audit_root = TurboSHAKE256("DRGPOOL5/VIEW-AUDIT/v1" || prf)[0..32]`
/// (`54 B`, 1 block), bit-identical to `panzk_passkey::prf_custody::derive_vk_audit_root` and
/// Lean `PanZk.Pool.Pool5JoinSplitAndPoi.vkAuditFromPrf`.
pub fn pool5_vk_audit_root(prf_secret: &[u8; 32]) -> [u8; 32] {
    tshake_one_block_32(POOL5_VIEW_AUDIT_TAG, prf_secret)
}

/// Domain-separated spend key `TurboSHAKE256("DRGPOOL5/SPEND-KEY/v1" || prf)[0..32]` (`53 B`, 1 block),
/// bit-identical to `panzk_passkey::prf_custody::derive_spend_key_domain_separated` and Lean
/// `PanZk.Pool.Pool5JoinSplitAndPoi.skSpendFromPrf`.
pub fn pool5_sk_spend_domain(prf_secret: &[u8; 32]) -> [u8; 32] {
    tshake_one_block_32(POOL5_SPEND_KEY_TAG, prf_secret)
}

/// Derive a scoped read-only `vk_audit` bound to `(scope_id, epoch_start, epoch_end, allow_incoming,
/// allow_outgoing)` (`104 B`, 1 block), bit-identical to `FaceIdPrfCustody::derive_scoped_viewing_key`.
pub fn pool5_scoped_vk_audit(
    vk_audit_root: &[u8; 32],
    scope_id: &[u8; 32],
    epoch_start: u64,
    epoch_end: u64,
    allow_incoming: bool,
    allow_outgoing: bool,
) -> [u8; 32] {
    let mut body = [0u8; 82];
    body[0..32].copy_from_slice(vk_audit_root);
    body[32..64].copy_from_slice(scope_id);
    body[64..72].copy_from_slice(&epoch_start.to_le_bytes());
    body[72..80].copy_from_slice(&epoch_end.to_le_bytes());
    body[80] = u8::from(allow_incoming);
    body[81] = u8::from(allow_outgoing);
    tshake_one_block_32(POOL5_VIEW_SCOPE_TAG, &body)
}

/// Read-only auditor provenance record for a disclosed `DRGPOOL5` note (`#![no_std]`-compatible).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Pool5AuditNoteProvenance {
    pub is_outgoing: bool,
    pub epoch: u64,
    pub leaf_idx: u64,
    pub pool_scope: [u8; 32],
    pub note: DrgPool5Note,
    pub guardian_policy_root: [u8; 32],
    pub poi_link_commit: [u8; 32],
}

impl Pool5AuditNoteProvenance {
    /// Verify note commitment & two-branch ownership using ONLY the public `pk_prf` (no `sk_spend`).
    pub fn verify_with_pk_prf(&self, pk_prf: &[u8; 32], expected_cm: &[u8; 32]) -> bool {
        let cm = self.note.commitment();
        let owner = pool5_owner_root(pk_prf, &self.guardian_policy_root);
        ct_eq_32(&cm, expected_cm) && ct_eq_32(&owner, &self.note.owner_root)
    }
}

/// Gasless relayer + recipient + chain-scope + memo binding terms committed in-circuit inside
/// `Pool5JoinSplitPublic::relayer_recipient_binding`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Pool5JoinSplitRelayerTerms {
    /// Public withdraw recipient (Solana pubkey or left-padded EVM address; `[0; 32]` if purely shielded).
    pub recipient: [u8; 32],
    /// Authorized gas relayer earning `relayer_fee` (prevents MEV fee hijacking).
    pub relayer: [u8; 32],
    /// In-circuit fee paid to `relayer` out of the shielded inputs (`u64` atomic units).
    pub relayer_fee: u64,
    /// Public withdrawal paid to `recipient` (`u64` atomic units; `0` for shielded transfers).
    pub public_withdraw_amount: u64,
    /// Target chain / deployment scope (e.g. Solana `pool_scope` or EVM `(chainId, vault)` digest).
    pub target_chain_scope: [u8; 32],
    /// Hash of attached encrypted note-discovery memos / compliance tags.
    pub memo_hash: [u8; 32],
}

impl Pool5JoinSplitRelayerTerms {
    /// Deterministic `32 B` `relayer_recipient_binding` verified in-circuit and on-chain.
    pub fn binding(&self) -> [u8; 32] {
        pool5_joinsplit_binding(
            &self.recipient,
            &self.relayer,
            self.relayer_fee,
            self.public_withdraw_amount,
            &self.target_chain_scope,
            &self.memo_hash,
        )
    }
}

/// Public statement (`42` `u64` words) of `PanZk.Pool.Pool5JoinSplitAndPoi.pool5JoinSplitCircuit`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Pool5JoinSplitPublic {
    pub pool_root: [u8; 32],
    pub pool_scope: [u8; 32],
    pub nf0: [u8; 32],
    pub nf1: [u8; 32],
    pub cm_out0: [u8; 32],
    pub cm_out1: [u8; 32],
    pub pub_asset: [u8; 32],
    pub public_withdraw_amount: u64,
    pub relayer_fee: u64,
    pub relayer_recipient_binding: [u8; 32],
    pub poi_link_commit0: [u8; 32],
    pub poi_link_commit1: [u8; 32],
}

impl Pool5JoinSplitPublic {
    /// Canonical `42` public `u64` words matching `Pool5JoinSplitPubWires.toPubIo`.
    pub fn public_words(&self) -> [u64; POOL5_JOINSPLIT_PUB_WORDS] {
        fn push32(out: &mut [u64; POOL5_JOINSPLIT_PUB_WORDS], cur: &mut usize, src: &[u8; 32]) {
            for i in 0..4 {
                out[*cur] = u64::from_le_bytes(src[8 * i..8 * i + 8].try_into().unwrap());
                *cur += 1;
            }
        }
        let mut out = [0u64; POOL5_JOINSPLIT_PUB_WORDS];
        let mut cur = 0usize;
        push32(&mut out, &mut cur, &self.pool_root);
        push32(&mut out, &mut cur, &self.pool_scope);
        push32(&mut out, &mut cur, &self.nf0);
        push32(&mut out, &mut cur, &self.nf1);
        push32(&mut out, &mut cur, &self.cm_out0);
        push32(&mut out, &mut cur, &self.cm_out1);
        push32(&mut out, &mut cur, &self.pub_asset);
        out[cur] = self.public_withdraw_amount;
        cur += 1;
        out[cur] = self.relayer_fee;
        cur += 1;
        push32(&mut out, &mut cur, &self.relayer_recipient_binding);
        push32(&mut out, &mut cur, &self.poi_link_commit0);
        push32(&mut out, &mut cur, &self.poi_link_commit1);
        debug_assert_eq!(cur, POOL5_JOINSPLIT_PUB_WORDS);
        out
    }

    /// Canonical verifier public-I/O encoding: `count_le16 || (idx_le16 || val_le64) * 42`.
    pub fn public_io(&self) -> [u8; POOL5_JOINSPLIT_PUB_IO_BYTES] {
        let words = self.public_words();
        let mut out = [0u8; POOL5_JOINSPLIT_PUB_IO_BYTES];
        out[0..2].copy_from_slice(&(POOL5_JOINSPLIT_PUB_WORDS as u16).to_le_bytes());
        for (i, w) in words.iter().enumerate() {
            let at = 2 + 10 * i;
            out[at..at + 2].copy_from_slice(&(i as u16).to_le_bytes());
            out[at + 2..at + 10].copy_from_slice(&w.to_le_bytes());
        }
        out
    }

    /// Verifier `PQVERF02` statements root (`keccak256(1_le16 || keccak256(public_io))`).
    pub fn statements_root(&self) -> [u8; 32] {
        let mut buf = [0u8; 2 + 32];
        buf[0..2].copy_from_slice(&1u16.to_le_bytes());
        buf[2..34].copy_from_slice(&keccak256_hash(&self.public_io()));
        keccak256_hash(&buf)
    }

    /// The order is the execution order, with both independently
    /// recomputed relayer and recipient bindings.
    pub fn pair_root(&self, second: &Self) -> [u8; 32] {
        let mut buf = [0u8; 66];
        buf[..2].copy_from_slice(&2u16.to_le_bytes());
        buf[2..34].copy_from_slice(&keccak256_hash(&self.public_io()));
        buf[34..].copy_from_slice(&keccak256_hash(&second.public_io()));
        keccak256_hash(&buf)
    }

    /// On-chain relayer/contract check ensuring `(recipient, relayer, relayer_fee,
    /// public_withdraw_amount, target_chain_scope, memo_hash)` were not altered by the relayer.
    pub fn verify_relayer_terms(&self, terms: &Pool5JoinSplitRelayerTerms) -> bool {
        self.relayer_fee == terms.relayer_fee
            && self.public_withdraw_amount == terms.public_withdraw_amount
            && ct_eq_32(&self.relayer_recipient_binding, &terms.binding())
    }
}

/// `8 B` tag of the `EXECUTE_POOL5_JOINSPLIT` discovery event emitted with `sol_log_data`:
/// `["DRGDISC2", memo_hash, cm_out0, cm_out1, leaf_idx0_le4, nf0, nf1, poi_link_commit0,
/// poi_link_commit1]`. `cm_out1` lands at `leaf_idx0 + 1`. The padded `ML-KEM-1024` envelopes
/// (`2,126 B` each) exceed the `1,232 B` transaction packet, so they travel off-chain and are
/// authenticated against the proof-bound `memo_hash` ([`pool5_joinsplit_memo_hash`]).
pub const POOL5_JS_DISCOVERY_EVENT_TAG: &[u8; 8] = b"DRGDISC2";
/// `14 B` domain tag of [`pool5_joinsplit_memo_hash`].
pub const POOL5_JS_MEMO_TAG: &[u8; 14] = b"DRGJS5/MEMO/v1";

/// Proof-bound hash of the `DRGDISC2` envelopes attached to a `Pool5JoinSplit` (one per output
/// note, in output order): `keccak256("DRGJS5/MEMO/v1" || count_le4 || (len_le4 || envelope)*)`.
/// No envelopes hash to `[0; 32]` (no memo).
#[cfg(feature = "alloc")]
pub fn pool5_joinsplit_memo_hash(envelopes: &[&[u8]]) -> [u8; 32] {
    if envelopes.is_empty() {
        return [0u8; 32];
    }
    let total: usize = envelopes.iter().map(|e| 4 + e.len()).sum();
    let mut buf = Vec::with_capacity(POOL5_JS_MEMO_TAG.len() + 4 + total);
    buf.extend_from_slice(POOL5_JS_MEMO_TAG);
    buf.extend_from_slice(&(envelopes.len() as u32).to_le_bytes());
    for e in envelopes {
        buf.extend_from_slice(&(e.len() as u32).to_le_bytes());
        buf.extend_from_slice(e);
    }
    keccak256_hash(&buf)
}

/// `EXECUTE_POOL5_JOINSPLIT` (opcode `103`, `305 B` body): the `Pool5JoinSplitPublic` fields a
/// relayer submits, plus `memo_hash` and SPL `decimals`.
///
/// `pool_scope` and `relayer_recipient_binding` are NOT transmitted: the program recomputes the
/// scope from its own pool account and the binding from the actual `(recipient, relayer)` accounts,
/// `relayer_fee`, `public_withdraw_amount`, `target_chain_scope = pool_scope` and `memo_hash`, so a
/// relayer that redirects either payout or inflates its fee fails the receipt check.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ExecutePool5JoinSplitArgs {
    pub pool_root: [u8; 32],
    pub nf0: [u8; 32],
    pub nf1: [u8; 32],
    pub cm_out0: [u8; 32],
    pub cm_out1: [u8; 32],
    pub pub_asset: [u8; 32],
    pub public_withdraw_amount: u64,
    pub relayer_fee: u64,
    pub poi_link_commit0: [u8; 32],
    pub poi_link_commit1: [u8; 32],
    pub memo_hash: [u8; 32],
    pub decimals: u8,
}

impl ExecutePool5JoinSplitArgs {
    pub const BODY_LEN: usize = 32 * 9 + 8 + 8 + 1;

    /// Relayer-side constructor from a proven statement.
    pub fn from_public(stmt: &Pool5JoinSplitPublic, memo_hash: [u8; 32], decimals: u8) -> Self {
        Self {
            pool_root: stmt.pool_root,
            nf0: stmt.nf0,
            nf1: stmt.nf1,
            cm_out0: stmt.cm_out0,
            cm_out1: stmt.cm_out1,
            pub_asset: stmt.pub_asset,
            public_withdraw_amount: stmt.public_withdraw_amount,
            relayer_fee: stmt.relayer_fee,
            poi_link_commit0: stmt.poi_link_commit0,
            poi_link_commit1: stmt.poi_link_commit1,
            memo_hash,
            decimals,
        }
    }

    /// Rebuild the exact public statement the receipt must prove, given the on-chain scope and
    /// the on-chain recomputed binding.
    pub fn to_public(&self, pool_scope: [u8; 32], binding: [u8; 32]) -> Pool5JoinSplitPublic {
        Pool5JoinSplitPublic {
            pool_root: self.pool_root,
            pool_scope,
            nf0: self.nf0,
            nf1: self.nf1,
            cm_out0: self.cm_out0,
            cm_out1: self.cm_out1,
            pub_asset: self.pub_asset,
            public_withdraw_amount: self.public_withdraw_amount,
            relayer_fee: self.relayer_fee,
            relayer_recipient_binding: binding,
            poi_link_commit0: self.poi_link_commit0,
            poi_link_commit1: self.poi_link_commit1,
        }
    }

    /// Total public outflow from the asset vault (`public_withdraw_amount + relayer_fee`).
    pub fn public_outflow(&self) -> Option<u64> {
        self.public_withdraw_amount.checked_add(self.relayer_fee)
    }

    pub fn encode_bytes(&self) -> [u8; 1 + Self::BODY_LEN] {
        let mut out = [0u8; 1 + Self::BODY_LEN];
        out[0] = crate::coreceipt_flash::ix::EXECUTE_POOL5_JOINSPLIT;
        let mut at = 1usize;
        for f in [&self.pool_root, &self.nf0, &self.nf1, &self.cm_out0, &self.cm_out1, &self.pub_asset] {
            out[at..at + 32].copy_from_slice(f);
            at += 32;
        }
        out[at..at + 8].copy_from_slice(&self.public_withdraw_amount.to_le_bytes());
        at += 8;
        out[at..at + 8].copy_from_slice(&self.relayer_fee.to_le_bytes());
        at += 8;
        for f in [&self.poi_link_commit0, &self.poi_link_commit1, &self.memo_hash] {
            out[at..at + 32].copy_from_slice(f);
            at += 32;
        }
        out[at] = self.decimals;
        out
    }

    pub fn decode(body: &[u8]) -> Option<Self> {
        if body.len() != Self::BODY_LEN {
            return None;
        }
        let a32 = |at: usize| -> [u8; 32] { body[at..at + 32].try_into().unwrap() };
        let u64_at = |at: usize| -> u64 { u64::from_le_bytes(body[at..at + 8].try_into().unwrap()) };
        Some(Self {
            pool_root: a32(0),
            nf0: a32(32),
            nf1: a32(64),
            cm_out0: a32(96),
            cm_out1: a32(128),
            pub_asset: a32(160),
            public_withdraw_amount: u64_at(192),
            relayer_fee: u64_at(200),
            poi_link_commit0: a32(208),
            poi_link_commit1: a32(240),
            memo_hash: a32(272),
            decimals: body[304],
        })
    }
}

/// One input slot of a `2-in / 2-out` `Pool5JoinSplit`.
///
/// Holds a copy of the spend key: `Debug` redacts it and `Drop` zeroizes it.
#[cfg(feature = "alloc")]
#[derive(Clone, PartialEq, Eq)]
pub struct Pool5JoinSplitInput {
    /// `true` for a zero-value dummy note (still derives a fresh random `note5Nullifier` on the
    /// wire so 1-note and 2-note spends are indistinguishable, while skipping Merkle verification).
    pub is_dummy: bool,
    pub sk_spend: [u8; 32],
    pub guardian_policy_root: [u8; 32],
    pub note: DrgPool5Note,
    /// Tree position (`< 4^depth`), whose base-4 digits are the path positions. The trace's
    /// leaf-index word, the nullifier and the PoI link use
    /// [`pool5_input_index`](crate::pool5::pool5_input_index) of it.
    pub leaf_idx: u64,
    pub path: Vec<QuadStep>,
    /// `32 B` CSPRNG salt blinding this input's `DRGLINK/BUS/v1` Proof-of-Innocence link.
    pub bus_salt: [u8; 32],
}

#[cfg(feature = "alloc")]
impl core::fmt::Debug for Pool5JoinSplitInput {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Pool5JoinSplitInput")
            .field("is_dummy", &self.is_dummy)
            .field("sk_spend", &"<redacted>")
            .field("guardian_policy_root", &self.guardian_policy_root)
            .field("note", &self.note)
            .field("leaf_idx", &self.leaf_idx)
            .field("path_len", &self.path.len())
            .finish_non_exhaustive()
    }
}

#[cfg(feature = "alloc")]
impl Drop for Pool5JoinSplitInput {
    fn drop(&mut self) {
        zeroize::Zeroize::zeroize(&mut self.sk_spend);
        zeroize::Zeroize::zeroize(&mut self.bus_salt);
    }
}

#[cfg(feature = "alloc")]
impl Pool5JoinSplitInput {
    /// Construct a zero-value dummy input with explicit CSPRNG `note_salt` and `bus_salt`.
    pub fn dummy_with_salts(
        depth: usize,
        sk_spend: [u8; 32],
        guardian_policy_root: [u8; 32],
        asset_id: [u8; 32],
        note_salt: [u8; 24],
        bus_salt: [u8; 32],
    ) -> Self {
        let pk_prf = pool5_pk_prf(&sk_spend);
        let owner_root = pool5_owner_root(&pk_prf, &guardian_policy_root);
        Self {
            is_dummy: true,
            sk_spend,
            guardian_policy_root,
            note: DrgPool5Note::standard(asset_id, 0, owner_root, note_salt),
            leaf_idx: 0,
            path: alloc::vec![
                QuadStep {
                    position: 0,
                    siblings: [[0u8; 32]; 3],
                };
                depth
            ],
            bus_salt,
        }
    }

    /// Construct a zero-value dummy input drawing fresh OS `/dev/urandom` CSPRNG `note_salt` and
    /// `bus_salt` so the emitted dummy nullifier and PoI link are indistinguishable from real notes.
    #[cfg(feature = "std")]
    pub fn dummy_from_os(
        depth: usize,
        sk_spend: [u8; 32],
        guardian_policy_root: [u8; 32],
        asset_id: [u8; 32],
    ) -> Result<Self, Pool5Error> {
        let mut rng = dsig_field::rng::XofRng::from_os().map_err(|_| Pool5Error::InvalidSpendGate)?;
        let mut note_salt = [0u8; 24];
        let mut bus_salt = [0u8; 32];
        rng.fill(&mut note_salt);
        rng.fill(&mut bus_salt);
        Ok(Self::dummy_with_salts(
            depth,
            sk_spend,
            guardian_policy_root,
            asset_id,
            note_salt,
            bus_salt,
        ))
    }
}

/// `(statement, [out_note0, out_note1], Lean witness trace)`; the trace holds both inputs'
/// `sk_spend` and is zeroized when dropped.
#[cfg(feature = "alloc")]
pub type Pool5JoinSplitStatementAndTrace =
    (Pool5JoinSplitPublic, [DrgPool5Note; 2], zeroize::Zeroizing<Vec<u64>>);

/// Sequential `SlabM` word cursor of `pool5JoinSplitM` / `pool5JoinSplitBankedM`. A Keccak call
/// appends its 325 words (flat) or fills the next bank slot (banked).
#[cfg(feature = "alloc")]
struct JsTrace {
    w: zeroize::Zeroizing<Vec<u64>>,
    /// First bank word (banked form only).
    bank: Option<usize>,
    calls: usize,
}

#[cfg(feature = "alloc")]
impl JsTrace {
    fn push(&mut self, x: u64) {
        self.w.push(x);
    }
    fn push_words(&mut self, xs: &[u64]) {
        self.w.extend_from_slice(xs);
    }
    fn push32(&mut self, v: &[u8; 32]) {
        self.push_words(&bytes32_to_words(v));
    }
    fn push24(&mut self, v: &[u8; 24]) {
        for i in 0..3 {
            self.w.push(u64::from_le_bytes(v[8 * i..8 * i + 8].try_into().unwrap()));
        }
    }
    /// One-block `TurboSHAKE256(tag || body)`: the 13 states of `Keccak-p[1600, 12]`.
    fn hash(&mut self, tag: &[u8], body: &[u8]) -> [u8; 32] {
        let at = match self.bank {
            None => {
                let at = self.w.len();
                self.w.resize(at + KECCAK_SLOT_WORDS, 0);
                at
            }
            Some(bank) => bank + self.calls * POOL5_JOINSPLIT_BANK_STRIDE,
        };
        self.calls += 1;
        let mut st = absorb_one_block(tag, body);
        self.w[at..at + 25].copy_from_slice(&st);
        for (k, &rc) in RC12.iter().enumerate() {
            round(&mut st, rc);
            self.w[at + 25 * (k + 1)..at + 25 * (k + 2)].copy_from_slice(&st);
        }
        limbs_to_32(&st, 0)
    }
}

/// Complete witness of a `2-in / 2-out` gasless `Pool5JoinSplit` matching
/// `PanZk.Pool.Pool5JoinSplitAndPoi.pool5JoinSplitBody` (`SlabM`).
#[cfg(feature = "alloc")]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Pool5JoinSplitWitness {
    pub depth: usize,
    pub pool_root: [u8; 32],
    pub pool_scope: [u8; 32],
    pub tx_asset_id: [u8; 32],
    pub inputs: [Pool5JoinSplitInput; 2],
    /// Output 0 (`out_note0`): standard note (`app_tag == [0; 32]`) OR typed `ShieldedCoReceipt` /
    /// `PayWord` intent note minted atomically alongside shielded change and gasless relayer fee!
    pub out_note0: DrgPool5Note,
    /// Output 1 (`out_note1`): standard shielded change / recipient note (`app_tag == [0; 32]`).
    pub out_note1: DrgPool5Note,
    /// Gasless relayer + recipient + chain-scope + memo binding terms.
    pub relayer_terms: Pool5JoinSplitRelayerTerms,
}

#[cfg(feature = "alloc")]
impl Pool5JoinSplitWitness {
    /// Convenience constructor merging 2 notes, paying `relayer_fee` gaslessly, keeping shielded
    /// change in `out_note1`, AND minting a cross-chain `ShieldedCoReceipt` intent note in
    /// `out_note0` in **1 single atomic proof**.
    #[allow(clippy::too_many_arguments)]
    pub fn atomic_coreceipt_with_relayer(
        depth: usize,
        pool_root: [u8; 32],
        pool_scope: [u8; 32],
        inputs: [Pool5JoinSplitInput; 2],
        terms: &ShieldedCoReceiptTerms,
        fill_secret: &[u8; 32],
        order_salt: [u8; 24],
        change_note: DrgPool5Note,
        relayer_terms: Pool5JoinSplitRelayerTerms,
    ) -> Result<Self, Pool5Error> {
        terms.validate().map_err(|_| Pool5Error::InvalidSpendGate)?;
        let out_note0 = terms.initial_note(fill_secret, order_salt);
        Ok(Self {
            depth,
            pool_root,
            pool_scope,
            tx_asset_id: terms.sell_mint,
            inputs,
            out_note0,
            out_note1: change_note,
            relayer_terms,
        })
    }

    /// Validate all `DRGPOOL5` JoinSplit invariants (dummy zero-value, standard real inputs,
    /// distinct nullifiers, overflow-free conservation with `relayer_fee`, output asset uniformity,
    /// standard `out_note1`, and in-circuit `relayer_recipient_binding`), materializing
    /// `(Pool5JoinSplitPublic, [out_note0, out_note1], witness_trace)` matching the flat
    /// `pool5JoinSplitM`. The trace embeds both inputs' `sk_spend` and is zeroized when dropped.
    pub fn build_statement_and_trace(
        &self,
    ) -> Result<Pool5JoinSplitStatementAndTrace, Pool5Error> {
        self.build_statement_and_trace_in(Pool5JoinSplitForm::Flat)
    }

    /// [`Self::build_statement_and_trace`] for either circuit form: the same checks and statement,
    /// and the Lean trace of `pool5JoinSplitM` (flat) or `pool5JoinSplitBankedM` (banked).
    pub fn build_statement_and_trace_in(
        &self,
        form: Pool5JoinSplitForm,
    ) -> Result<Pool5JoinSplitStatementAndTrace, Pool5Error> {
        if self.depth == 0 || self.depth > POOL5_JOINSPLIT_MAX_DEPTH {
            return Err(Pool5Error::InvalidDepth);
        }
        let max_idx = 1u64 << (2 * self.depth);

        if !ct_eq_32(&self.out_note0.asset_id, &self.tx_asset_id)
            || !ct_eq_32(&self.out_note1.asset_id, &self.tx_asset_id)
        {
            return Err(Pool5Error::AssetMismatch);
        }
        if !self.out_note1.is_standard() {
            return Err(Pool5Error::NonStandardNoteInSpend);
        }

        let mut in_vals = [0u64; 2];
        let mut nfs = [[0u8; 32]; 2];
        let mut poi_links = [[0u8; 32]; 2];
        let mut pks = [[0u8; 32]; 2];
        let mut owners = [[0u8; 32]; 2];
        let mut cms_in = [[0u8; 32]; 2];

        for (i, inp) in self.inputs.iter().enumerate() {
            if inp.path.len() != self.depth {
                return Err(Pool5Error::MerklePathMismatch);
            }
            if inp.leaf_idx >= max_idx {
                return Err(Pool5Error::LeafIndexOutOfRange);
            }
            let pk_prf = pool5_pk_prf(&inp.sk_spend);
            let owner_root = pool5_owner_root(&pk_prf, &inp.guardian_policy_root);
            if inp.is_dummy {
                if inp.note.amount != 0 {
                    return Err(Pool5Error::ConservationViolation);
                }
            } else {
                if !ct_eq_32(&inp.note.asset_id, &self.tx_asset_id) {
                    return Err(Pool5Error::AssetMismatch);
                }
                if !inp.note.is_standard() {
                    return Err(Pool5Error::NonStandardNoteInSpend);
                }
                if !ct_eq_32(&inp.note.owner_root, &owner_root) {
                    return Err(Pool5Error::OwnerRootMismatch);
                }
            }
            let circuit_note = DrgPool5Note {
                owner_root,
                ..inp.note
            };
            let cm_in = circuit_note.commitment();
            let index_word = pool5_input_index(inp.leaf_idx, inp.is_dummy);
            let nf = pool5_nullifier(&inp.sk_spend, &cm_in, index_word, &self.pool_scope);
            let poi = pool5_poi_bus_commit(
                POOL5_POI_BUS_SCHEMA_V1,
                &cm_in,
                index_word,
                &self.pool_scope,
                inp.is_dummy,
                &inp.bus_salt,
            );
            in_vals[i] = inp.note.amount;
            nfs[i] = nf;
            poi_links[i] = poi;
            pks[i] = pk_prf;
            owners[i] = owner_root;
            cms_in[i] = cm_in;
        }

        if ct_eq_32(&nfs[0], &nfs[1]) {
            return Err(Pool5Error::DuplicateNullifier);
        }

        let in_sum = in_vals[0].checked_add(in_vals[1]).ok_or(Pool5Error::Overflow)?;
        let out_notes_sum = self
            .out_note0
            .amount
            .checked_add(self.out_note1.amount)
            .ok_or(Pool5Error::Overflow)?;
        let pub_and_fee_sum = self
            .relayer_terms
            .public_withdraw_amount
            .checked_add(self.relayer_terms.relayer_fee)
            .ok_or(Pool5Error::Overflow)?;
        let total_out = out_notes_sum
            .checked_add(pub_and_fee_sum)
            .ok_or(Pool5Error::Overflow)?;
        if in_sum != total_out {
            return Err(Pool5Error::ConservationViolation);
        }

        let pub_asset = if pub_and_fee_sum != 0 {
            self.tx_asset_id
        } else {
            [0u8; 32]
        };

        let cm_out0 = self.out_note0.commitment();
        let cm_out1 = self.out_note1.commitment();
        let relayer_recipient_binding = self.relayer_terms.binding();

        let stmt = Pool5JoinSplitPublic {
            pool_root: self.pool_root,
            pool_scope: self.pool_scope,
            nf0: nfs[0],
            nf1: nfs[1],
            cm_out0,
            cm_out1,
            pub_asset,
            public_withdraw_amount: self.relayer_terms.public_withdraw_amount,
            relayer_fee: self.relayer_terms.relayer_fee,
            relayer_recipient_binding,
            poi_link_commit0: poi_links[0],
            poi_link_commit1: poi_links[1],
        };

        // Sequential `SlabM` cursor matching `pool5JoinSplitM` / `pool5JoinSplitBankedM`:
        let words = form.words(self.depth);
        let mut tr = JsTrace {
            w: zeroize::Zeroizing::new(Vec::with_capacity(words)),
            bank: None,
            calls: 0,
        };

        // 1. Public statement (`42` words), then (banked) the Keccak bank:
        tr.push_words(&stmt.public_words());
        if form == Pool5JoinSplitForm::Banked {
            let bank = tr.w.len();
            let bank_words = pool5_joinsplit_keccak_slots(self.depth) * POOL5_JOINSPLIT_BANK_STRIDE;
            tr.w.resize(bank + bank_words, 0);
            tr.bank = Some(bank);
        }
        // 2. Shared `txAsset` (`4`) + `poiSchemaW` (`1`):
        tr.push32(&self.tx_asset_id);
        tr.push(POOL5_POI_BUS_SCHEMA_V1);

        // 3. Input slots 0 & 1 (`joinSplitInputW`):
        for (i, inp) in self.inputs.iter().enumerate() {
            let is_dummy_mask = if inp.is_dummy { u64::MAX } else { 0 };
            let dummy_flag = u64::from(inp.is_dummy);
            let is_real_mask = !is_dummy_mask;
            tr.push(is_dummy_mask);
            tr.push(dummy_flag);
            tr.push(is_real_mask);
            tr.push32(&inp.sk_spend);
            tr.push32(&inp.guardian_policy_root);
            tr.push32(&inp.note.asset_id);
            tr.push(inp.note.amount);
            tr.push32(&inp.note.app_tag);
            tr.push24(&inp.note.salt);
            let index_word = pool5_input_index(inp.leaf_idx, inp.is_dummy);
            tr.push(index_word);
            tr.push32(&inp.bus_salt);

            let pk_out = tr.hash(POOL5_PK_TAG, &inp.sk_spend);
            debug_assert_eq!(pk_out, pks[i]);
            let mut own_body = [0u8; 64];
            own_body[0..32].copy_from_slice(&pks[i]);
            own_body[32..64].copy_from_slice(&inp.guardian_policy_root);
            let own_out = tr.hash(POOL5_OWNER_TAG, &own_body);
            debug_assert_eq!(own_out, owners[i]);

            let circuit_note = DrgPool5Note {
                owner_root: owners[i],
                ..inp.note
            };
            let cm_out = tr.hash(POOL5_NOTE_TAG, &circuit_note.body_bytes());
            debug_assert_eq!(cm_out, cms_in[i]);

            let mut nf_body = [0u8; 104];
            nf_body[0..32].copy_from_slice(&inp.sk_spend);
            nf_body[32..64].copy_from_slice(&cm_out);
            nf_body[64..72].copy_from_slice(&index_word.to_le_bytes());
            nf_body[72..104].copy_from_slice(&self.pool_scope);
            let nf_out = tr.hash(POOL5_NULLIFIER_TAG, &nf_body);
            debug_assert_eq!(nf_out, nfs[i]);

            let mut poi_body = [0u8; 120];
            poi_body[0..8].copy_from_slice(&POOL5_POI_BUS_SCHEMA_V1.to_le_bytes());
            poi_body[8..40].copy_from_slice(&cm_out);
            poi_body[40..48].copy_from_slice(&index_word.to_le_bytes());
            poi_body[48..80].copy_from_slice(&self.pool_scope);
            poi_body[80..88].copy_from_slice(&dummy_flag.to_le_bytes());
            poi_body[88..120].copy_from_slice(&inp.bus_salt);
            let poi_out = tr.hash(POOL5_POI_BUS_TAG, &poi_body);
            debug_assert_eq!(poi_out, poi_links[i]);

            let mut cur = cm_out;
            for (t, step) in inp.path.iter().enumerate() {
                let expected_pos = ((inp.leaf_idx >> (2 * t)) & 3) as u8;
                if step.position != expected_pos {
                    return Err(Pool5Error::MerklePathMismatch);
                }
                for p in 0..4u8 {
                    tr.push(if p == expected_pos { u64::MAX } else { 0 });
                }
                let children = step.children(&cur);
                let mut nd_body = [0u8; 128];
                for (p, child) in children.iter().enumerate() {
                    tr.push32(child);
                    nd_body[32 * p..32 * (p + 1)].copy_from_slice(child);
                }
                cur = tr.hash(POOL_NODE_TAG, &nd_body);
            }
            if !inp.is_dummy && !ct_eq_32(&cur, &self.pool_root) {
                return Err(Pool5Error::MerklePathMismatch);
            }
        }

        // 4. `assertNeqVec4 pub.nf0 pub.nf1` (`diff(4) + 4 * (carry, mask) + z01 + z23`):
        let nf0_w = bytes32_to_words(&nfs[0]);
        let nf1_w = bytes32_to_words(&nfs[1]);
        let mut diffs = [0u64; 4];
        for k in 0..4 {
            diffs[k] = nf0_w[k] ^ nf1_w[k];
            tr.push(diffs[k]);
        }
        let mut masks = [0u64; 4];
        for k in 0..4 {
            let c = carry_word(diffs[k], u64::MAX, false);
            let m = ((c as i64) >> 63) as u64;
            tr.push(c);
            tr.push(m);
            masks[k] = m;
        }
        tr.push((!masks[0]) & (!masks[1]));
        tr.push((!masks[2]) & (!masks[3]));

        // 5. Output 0 (arbitrary `out_app_tag0`):
        tr.push(self.out_note0.amount);
        tr.push32(&self.out_note0.owner_root);
        tr.push32(&self.out_note0.app_tag);
        tr.push24(&self.out_note0.salt);
        let cm0_calc = tr.hash(POOL5_NOTE_TAG, &self.out_note0.body_bytes());
        debug_assert_eq!(cm0_calc, cm_out0);

        // 6. Output 1 (standard change/recipient note, `out_app_tag1 = 0`):
        tr.push(self.out_note1.amount);
        tr.push32(&self.out_note1.owner_root);
        tr.push_words(&[0u64; 4]);
        tr.push24(&self.out_note1.salt);
        let cm1_calc = tr.hash(POOL5_NOTE_TAG, &self.out_note1.body_bytes());
        debug_assert_eq!(cm1_calc, cm_out1);

        // 7. Conservation & `isNonZeroMaskW pubAndFeeSum`:
        tr.push(in_sum);
        tr.push(out_notes_sum);
        tr.push(pub_and_fee_sum);
        let c_pf = carry_word(pub_and_fee_sum, u64::MAX, false);
        let has_pub_flow = ((c_pf as i64) >> 63) as u64;
        tr.push(c_pf);
        tr.push(has_pub_flow);

        // 8. In-circuit gasless relayer + recipient + chain-scope + memo binding:
        tr.push32(&self.relayer_terms.recipient);
        tr.push32(&self.relayer_terms.relayer);
        tr.push32(&self.relayer_terms.target_chain_scope);
        tr.push32(&self.relayer_terms.memo_hash);
        let mut route_body = [0u8; 96];
        route_body[0..32].copy_from_slice(&self.relayer_terms.recipient);
        route_body[32..64].copy_from_slice(&self.relayer_terms.relayer);
        route_body[64..96].copy_from_slice(&self.relayer_terms.target_chain_scope);
        let route_hash = tr.hash(POOL5_JS_ROUTE_TAG, &route_body);
        let mut bind_body = [0u8; 80];
        bind_body[0..32].copy_from_slice(&route_hash);
        bind_body[32..40].copy_from_slice(&self.relayer_terms.relayer_fee.to_le_bytes());
        bind_body[40..48].copy_from_slice(&self.relayer_terms.public_withdraw_amount.to_le_bytes());
        bind_body[48..80].copy_from_slice(&self.relayer_terms.memo_hash);
        let bind_calc = tr.hash(POOL5_JS_BIND_TAG, &bind_body);
        debug_assert_eq!(bind_calc, relayer_recipient_binding);

        debug_assert_eq!(tr.w.len(), words);
        debug_assert_eq!(tr.calls, pool5_joinsplit_keccak_slots(self.depth));
        Ok((stmt, [self.out_note0, self.out_note1], tr.w))
    }
}

/// Synthesize the single-source `PanZk.Pool.Pool5JoinSplitAndPoi.pool5JoinSplitCircuit`
/// public statement, output notes, and exact witness trace.
#[cfg(feature = "alloc")]
pub fn synthesize_pool5_joinsplit_witness(
    wit: &Pool5JoinSplitWitness,
) -> Result<Pool5JoinSplitStatementAndTrace, Pool5Error> {
    wit.build_statement_and_trace()
}

/// Single-source Lean-emitted depth-2 `2-in / 2-out` gasless `Pool5JoinSplit` `WPRG` v1 circuit
/// (`6,092` words, `6,054` AND rows, `42` public words), gzip-compressed (`191 KiB`).
#[cfg(feature = "std")]
pub static POOL5_JOINSPLIT_D2_WPRG_GZ: &[u8] =
    include_bytes!("../artifacts/pool5_joinsplit_d2.wprg.gz");

/// Single-source Lean-emitted depth-12 `2-in / 2-out` gasless `Pool5JoinSplit` `WPRG` v1 circuit
/// (`12,992` words, `13,074` AND rows, `42` public words), gzip-compressed (`404 KiB`).
#[cfg(feature = "std")]
pub static POOL5_JOINSPLIT_D12_WPRG_GZ: &[u8] =
    include_bytes!("../artifacts/pool5_joinsplit_d12.wprg.gz");

/// Single-source Lean-emitted depth-16 (`4^16 = 2^32` leaves) `2-in / 2-out` gasless
/// `Pool5JoinSplit` `WPRG` v1 circuit (`15,752` words, `15,882` AND rows, `42` public words),
/// gzip-compressed (`489 KiB`).
#[cfg(feature = "std")]
pub static POOL5_JOINSPLIT_D16_WPRG_GZ: &[u8] =
    include_bytes!("../artifacts/pool5_joinsplit_d16.wprg.gz");

#[cfg(feature = "std")]
static POOL5_JOINSPLIT_D2_VK: std::sync::OnceLock<(Vec<u8>, [u8; 32])> =
    std::sync::OnceLock::new();

#[cfg(feature = "std")]
static POOL5_JOINSPLIT_D12_VK: std::sync::OnceLock<(Vec<u8>, [u8; 32])> =
    std::sync::OnceLock::new();

#[cfg(feature = "std")]
static POOL5_JOINSPLIT_D16_VK: std::sync::OnceLock<(Vec<u8>, [u8; 32])> =
    std::sync::OnceLock::new();

#[cfg(feature = "std")]
pub(crate) fn inflate_gz(gz_bytes: &[u8], expected_raw: usize) -> Vec<u8> {
    use std::io::Read;
    let mut dec = flate2::read::GzDecoder::new(gz_bytes);
    let mut raw = Vec::with_capacity(expected_raw);
    dec.read_to_end(&mut raw)
        .expect("embedded Lean pool5_joinsplit artifact must decompress");
    raw
}

#[cfg(feature = "std")]
fn inflate_joinsplit_vk(gz_bytes: &[u8], expected_raw: usize) -> (Vec<u8>, [u8; 32]) {
    dsig_solana_wire::prover::encode_vk_payload(&inflate_gz(gz_bytes, expected_raw), &[], &[])
}

/// Single-source Lean-emitted banked `SLBC` v2 `pool5JoinSplitBankedStd 2` (`18` Keccak slots in
/// sub-banks `16 + 2`, `6,290` words, `582` flat AND rows, `20` blocks), gzip-compressed.
#[cfg(feature = "std")]
pub static POOL5_JOINSPLIT_BANKED_D2_SLBC_GZ: &[u8] =
    include_bytes!("../artifacts/pool5_joinsplit_banked_d2.slbc.gz");

/// Banked `pool5JoinSplitBankedStd 12` (`38 = 32 + 4 + 2` slots, `13,410` words, `1,522` flat
/// AND rows, `30` blocks), gzip-compressed.
#[cfg(feature = "std")]
pub static POOL5_JOINSPLIT_BANKED_D12_SLBC_GZ: &[u8] =
    include_bytes!("../artifacts/pool5_joinsplit_banked_d12.slbc.gz");

/// Banked `pool5JoinSplitBankedStd 16` (`46 = 32 + 8 + 4 + 2` slots, `16,258` words, `1,898` flat
/// AND rows, `40` blocks), gzip-compressed.
#[cfg(feature = "std")]
pub static POOL5_JOINSPLIT_BANKED_D16_SLBC_GZ: &[u8] =
    include_bytes!("../artifacts/pool5_joinsplit_banked_d16.slbc.gz");

/// SHA-256 of the raw banked `SLBC` bytes at depth 2, 12 and 16, as emitted by Lean
/// `emitPool5JoinSplitBankedSlbc`.
pub const POOL5_JOINSPLIT_BANKED_SLBC_SHA256: [(usize, &str); 3] = [
    (2, "4466fa9c0135151770826381e4b85f0d168ca14b4be15a8d7399ec834112e44b"),
    (12, "f3eca4beead574faaceaf94519ad4c2e223758c94b15e0b113a595731f5b0386"),
    (16, "e59ece3bbe2325c87aec1bca0891fd133c4d47209a28c5a550f51cc42edbe631"),
];

#[cfg(feature = "std")]
type CachedVk = std::sync::OnceLock<(Vec<u8>, [u8; 32])>;

#[cfg(feature = "std")]
static POOL5_JOINSPLIT_BANKED_VK: [CachedVk; 3] =
    [CachedVk::new(), CachedVk::new(), CachedVk::new()];

#[cfg(feature = "std")]
fn lower_banked_vk(gz_bytes: &[u8]) -> (Vec<u8>, [u8; 32]) {
    dsig_solana_wire::prover::encode_slbc_vk_payload(&inflate_gz(gz_bytes, 420_000))
        .expect("the banked Lean JoinSplit lowers to the SLIR verifier")
}

/// Lazily decompress and return the cached `(vk_payload, vk_digest)` of `pool5JoinSplitCircuit(depth)`.
#[cfg(feature = "std")]
pub fn pool5_joinsplit_vk(depth: usize) -> Option<&'static (Vec<u8>, [u8; 32])> {
    pool5_joinsplit_vk_in(depth, Pool5JoinSplitForm::Flat)
}

/// Cached `(vk_payload, vk_digest)` of the `form` circuit at `depth` (2, 12 or 16). The banked
/// payload is `[slbc_len u32][SLBC][SLIR]` (`encode_slbc_vk_payload`).
#[cfg(feature = "std")]
pub fn pool5_joinsplit_vk_in(
    depth: usize,
    form: Pool5JoinSplitForm,
) -> Option<&'static (Vec<u8>, [u8; 32])> {
    match (form, depth) {
        (Pool5JoinSplitForm::Flat, 2) => Some(
            POOL5_JOINSPLIT_D2_VK
                .get_or_init(|| inflate_joinsplit_vk(POOL5_JOINSPLIT_D2_WPRG_GZ, 1_330_000)),
        ),
        (Pool5JoinSplitForm::Flat, 12) => Some(
            POOL5_JOINSPLIT_D12_VK
                .get_or_init(|| inflate_joinsplit_vk(POOL5_JOINSPLIT_D12_WPRG_GZ, 2_825_000)),
        ),
        (Pool5JoinSplitForm::Flat, 16) => Some(
            POOL5_JOINSPLIT_D16_VK
                .get_or_init(|| inflate_joinsplit_vk(POOL5_JOINSPLIT_D16_WPRG_GZ, 3_418_000)),
        ),
        (Pool5JoinSplitForm::Banked, 2) => Some(
            POOL5_JOINSPLIT_BANKED_VK[0].get_or_init(|| lower_banked_vk(POOL5_JOINSPLIT_BANKED_D2_SLBC_GZ)),
        ),
        (Pool5JoinSplitForm::Banked, 12) => Some(
            POOL5_JOINSPLIT_BANKED_VK[1].get_or_init(|| lower_banked_vk(POOL5_JOINSPLIT_BANKED_D12_SLBC_GZ)),
        ),
        (Pool5JoinSplitForm::Banked, 16) => Some(
            POOL5_JOINSPLIT_BANKED_VK[2].get_or_init(|| lower_banked_vk(POOL5_JOINSPLIT_BANKED_D16_SLBC_GZ)),
        ),
        _ => None,
    }
}

/// The raw `SLBC` bytes inside a banked VK payload.
#[cfg(feature = "std")]
pub fn pool5_joinsplit_banked_slbc(depth: usize) -> Option<&'static [u8]> {
    let (vk, _) = pool5_joinsplit_vk_in(depth, Pool5JoinSplitForm::Banked)?;
    let len = u32::from_le_bytes(vk[0..4].try_into().ok()?) as usize;
    vk.get(4..4 + len)
}

/// Synthesize a `2-in / 2-out` gasless `Pool5JoinSplit` witness, prove it using fresh OS
/// `/dev/urandom` CSPRNG entropy, and locally self-verify against the pinned Lean VK.
#[cfg(feature = "std")]
pub fn prove_pool5_joinsplit(
    wit: &Pool5JoinSplitWitness,
    tier: dsig_solana_wire::pcs::SolanaSecurityTier,
) -> Result<(Pool5JoinSplitPublic, [DrgPool5Note; 2], dsig_solana_wire::prover::ProvedSlab), Pool5Error>
{
    let mut rng = dsig_field::rng::XofRng::from_os().map_err(|_| Pool5Error::InvalidSpendGate)?;
    let mut entropy = [0u8; 32];
    rng.fill(&mut entropy);
    prove_pool5_joinsplit_with_entropy(wit, tier, &entropy)
}

/// Prove and self-verify a flat `2-in / 2-out` gasless `Pool5JoinSplit` with explicit non-zero entropy.
#[cfg(feature = "std")]
pub fn prove_pool5_joinsplit_with_entropy(
    wit: &Pool5JoinSplitWitness,
    tier: dsig_solana_wire::pcs::SolanaSecurityTier,
    entropy: &[u8; 32],
) -> Result<(Pool5JoinSplitPublic, [DrgPool5Note; 2], dsig_solana_wire::prover::ProvedSlab), Pool5Error>
{
    prove_pool5_joinsplit_in(wit, Pool5JoinSplitForm::Flat, tier, entropy)
}

/// Prove and self-verify a `2-in / 2-out` gasless `Pool5JoinSplit` in circuit form `form`.
#[cfg(feature = "std")]
pub fn prove_pool5_joinsplit_in(
    wit: &Pool5JoinSplitWitness,
    form: Pool5JoinSplitForm,
    tier: dsig_solana_wire::pcs::SolanaSecurityTier,
    entropy: &[u8; 32],
) -> Result<(Pool5JoinSplitPublic, [DrgPool5Note; 2], dsig_solana_wire::prover::ProvedSlab), Pool5Error>
{
    prove_joinsplit_with_policy(wit, form, tier, entropy, false)
}

/// Payload and native Solana digest. For oversized VKs, OP_FREEZE_VK
/// binds two ordered halves instead of attempting one over-budget syscall.
#[cfg(feature = "std")]
pub fn pool5_joinsplit_sbf_vk(
    depth: usize,
    form: Pool5JoinSplitForm,
) -> Option<(&'static [u8], [u8; 32])> {
    use dsig_solana_wire::keccak::{HostKeccak256, SBF_VK_SINGLE_HASH_LIMIT, sbf_vk_digest};
    let (payload, pinned) = pool5_joinsplit_vk_in(depth, form)?;
    let digest = if payload.len() > SBF_VK_SINGLE_HASH_LIMIT {
        sbf_vk_digest(&HostKeccak256, payload)
    } else {
        *pinned
    };
    Some((payload, digest))
}

/// Prove and self-verify for a Solana pool pinned to [`pool5_joinsplit_sbf_vk`].
#[cfg(feature = "std")]
pub fn prove_pool5_joinsplit_sbf(
    wit: &Pool5JoinSplitWitness,
    form: Pool5JoinSplitForm,
    tier: dsig_solana_wire::pcs::SolanaSecurityTier,
    entropy: &[u8; 32],
) -> Result<(Pool5JoinSplitPublic, [DrgPool5Note; 2], dsig_solana_wire::prover::ProvedSlab), Pool5Error>
{
    use dsig_solana_wire::pcs::SolanaSecurityTier::{Everyday80, Standard128};
    if !matches!(tier, Everyday80 | Standard128) {
        return Err(Pool5Error::InvalidSpendGate);
    }
    prove_joinsplit_with_policy(wit, form, tier, entropy, true)
}

#[cfg(feature = "std")]
fn prove_joinsplit_with_policy(
    wit: &Pool5JoinSplitWitness,
    form: Pool5JoinSplitForm,
    tier: dsig_solana_wire::pcs::SolanaSecurityTier,
    entropy: &[u8; 32],
    sbf: bool,
) -> Result<(Pool5JoinSplitPublic, [DrgPool5Note; 2], dsig_solana_wire::prover::ProvedSlab), Pool5Error>
{
    let (vk_payload, vk_digest) = if sbf {
        pool5_joinsplit_sbf_vk(wit.depth, form)
    } else {
        pool5_joinsplit_vk_in(wit.depth, form).map(|(p, d)| (p.as_slice(), *d))
    }.ok_or(Pool5Error::InvalidDepth)?;
    if is_zero_32(entropy) {
        return Err(Pool5Error::InvalidSpendGate);
    }
    let (stmt, out_notes, lean_trace) = wit.build_statement_and_trace_in(form)?;
    let trace = match form {
        Pool5JoinSplitForm::Flat => lean_trace,
        Pool5JoinSplitForm::Banked => {
            let slbc = pool5_joinsplit_banked_slbc(wit.depth).ok_or(Pool5Error::InvalidDepth)?;
            zeroize::Zeroizing::new(
                dsig_solana_wire::prover::extend_slbc_witness(slbc, &lean_trace)
                    .map_err(|_| Pool5Error::InvalidSpendGate)?,
            )
        }
    };
    let pub_raw = stmt.public_words();
    let mut pub_words = [(0u16, 0u64); POOL5_JOINSPLIT_PUB_WORDS];
    for (i, &word) in pub_raw.iter().enumerate() {
        pub_words[i] = (i as u16, word);
    }
    let prove = if sbf {
        dsig_solana_wire::prover::prove_solana_slab_batch_for_sbf
    } else {
        dsig_solana_wire::prover::prove_solana_slab_batch_with_tier
    };
    let proved = prove(vk_payload, &[&trace], &[&pub_words], tier, entropy);
    verify_joinsplit_with_key(
        vk_payload, &vk_digest, &stmt, &wit.relayer_terms, tier, &proved,
    )?;
    Ok((stmt, out_notes, proved))
}

/// Verify a flat `Pool5JoinSplit` proof against the pinned Lean VK, minimum security tier, and
/// expected on-chain [`Pool5JoinSplitRelayerTerms`] (refusing any relayer redirect or `relayer_fee`
/// inflation!).
#[cfg(feature = "std")]
pub fn verify_pool5_joinsplit(
    depth: usize,
    stmt: &Pool5JoinSplitPublic,
    expected_terms: &Pool5JoinSplitRelayerTerms,
    min_tier: dsig_solana_wire::pcs::SolanaSecurityTier,
    proved: &dsig_solana_wire::prover::ProvedSlab,
) -> Result<(), Pool5Error> {
    verify_pool5_joinsplit_in(depth, Pool5JoinSplitForm::Flat, stmt, expected_terms, min_tier, proved)
}

/// [`verify_pool5_joinsplit`] for either circuit form.
#[cfg(feature = "std")]
pub fn verify_pool5_joinsplit_in(
    depth: usize,
    form: Pool5JoinSplitForm,
    stmt: &Pool5JoinSplitPublic,
    expected_terms: &Pool5JoinSplitRelayerTerms,
    min_tier: dsig_solana_wire::pcs::SolanaSecurityTier,
    proved: &dsig_solana_wire::prover::ProvedSlab,
) -> Result<(), Pool5Error> {
    let (vk_payload, vk_digest) = pool5_joinsplit_vk_in(depth, form).ok_or(Pool5Error::InvalidDepth)?;
    verify_joinsplit_with_key(vk_payload, vk_digest, stmt, expected_terms, min_tier, proved)
}

/// Verify a Solana proof with the same segmented-key policy as the frozen
/// account. The submitter cannot choose which key digest the host accepts.
#[cfg(feature = "std")]
pub fn verify_pool5_joinsplit_sbf(
    depth: usize,
    form: Pool5JoinSplitForm,
    stmt: &Pool5JoinSplitPublic,
    expected_terms: &Pool5JoinSplitRelayerTerms,
    min_tier: dsig_solana_wire::pcs::SolanaSecurityTier,
    proved: &dsig_solana_wire::prover::ProvedSlab,
) -> Result<(), Pool5Error> {
    use dsig_solana_wire::pcs::SolanaSecurityTier;
    use SolanaSecurityTier::{Everyday80, Standard128};
    if !matches!(min_tier, Everyday80 | Standard128)
        || !matches!(SolanaSecurityTier::from_tag(proved.security_tier), Some(Everyday80 | Standard128))
    {
        return Err(Pool5Error::InvalidSpendGate);
    }
    let (vk, pin) = pool5_joinsplit_sbf_vk(depth, form).ok_or(Pool5Error::InvalidDepth)?;
    verify_joinsplit_with_key(vk, &pin, stmt, expected_terms, min_tier, proved)
}

#[cfg(feature = "std")]
fn verify_joinsplit_with_key(
    vk_payload: &[u8],
    vk_digest: &[u8; 32],
    stmt: &Pool5JoinSplitPublic,
    expected_terms: &Pool5JoinSplitRelayerTerms,
    min_tier: dsig_solana_wire::pcs::SolanaSecurityTier,
    proved: &dsig_solana_wire::prover::ProvedSlab,
) -> Result<(), Pool5Error> {
    if proved.batch_count != 1 {
        return Err(Pool5Error::InvalidSpendGate);
    }
    if !stmt.verify_relayer_terms(expected_terms) {
        return Err(Pool5Error::InvalidSpendGate);
    }
    if ct_eq_32(&stmt.nf0, &stmt.nf1) {
        return Err(Pool5Error::DuplicateNullifier);
    }
    if proved.vk_digest != *vk_digest || proved.statements_root != stmt.statements_root() {
        return Err(Pool5Error::InvalidSpendGate);
    }
    dsig_solana_wire::prover::verify_solana_slab_host_min_tier(vk_payload, proved, min_tier)
        .map(|_| ())
        .map_err(|_| Pool5Error::ConservationViolation)
}

#[cfg(all(test, feature = "std"))]
mod tests {
    use super::*;
    use crate::coreceipt_flash::ShieldedCoReceiptTerms;
    use crate::pool5::SparsePool5Tree;
    use dsig_solana_wire::pcs::SolanaSecurityTier;

    /// Two real notes in a fresh depth-`depth` tree, `20` relayer fee, `80` public withdrawal.
    fn two_real_witness(depth: usize) -> (Pool5JoinSplitWitness, Pool5JoinSplitRelayerTerms) {
        let (sk, guard, usdc, scope) = ([0x41u8; 32], [0x52u8; 32], [0x07u8; 32], [0xAAu8; 32]);
        let owner = pool5_owner_root(&pool5_pk_prf(&sk), &guard);
        let mut tree = SparsePool5Tree::new(depth).unwrap();
        let n0 = DrgPool5Note::standard(usdc, 700, owner, [0x11; 24]);
        let n1 = DrgPool5Note::standard(usdc, 500, owner, [0x22; 24]);
        let idx0 = tree.insert(n0.commitment()).unwrap().0;
        let idx1 = tree.insert(n1.commitment()).unwrap().0;
        let input = |note: DrgPool5Note, idx: u32, salt: u8| Pool5JoinSplitInput {
            is_dummy: false,
            sk_spend: sk,
            guardian_policy_root: guard,
            note,
            leaf_idx: u64::from(idx),
            path: tree.opening(idx).unwrap().0,
            bus_salt: [salt; 32],
        };
        let terms = Pool5JoinSplitRelayerTerms {
            recipient: [0xDD; 32],
            relayer: [0xCC; 32],
            relayer_fee: 20,
            public_withdraw_amount: 80,
            target_chain_scope: [0xBB; 32],
            memo_hash: [0xEE; 32],
        };
        let wit = Pool5JoinSplitWitness {
            depth,
            pool_root: tree.root(),
            pool_scope: scope,
            tx_asset_id: usdc,
            inputs: [input(n0, idx0, 0xA1), input(n1, idx1, 0xA2)],
            out_note0: DrgPool5Note::standard(usdc, 1_000, owner, [0x55; 24]),
            out_note1: DrgPool5Note::standard(usdc, 100, owner, [0x56; 24]),
            relayer_terms: terms,
        };
        (wit, terms)
    }

    #[test]
    fn market_pool_joinsplit_requires_canonical_position_bytes() {
        for depth in [2, 12] {
            let (mut wit, _) = two_real_witness(depth);
            assert!(wit.build_statement_and_trace().is_ok());
            for i in 0..2 {
                wit.inputs[i].path[depth - 1].position |= 4;
                assert!(matches!(
                    wit.build_statement_and_trace(),
                    Err(Pool5Error::MerklePathMismatch)
                ));
                wit.inputs[i].path[depth - 1].position &= 3;
            }
        }
    }

    #[test]
    fn oversized_solana_joinsplit_uses_only_the_frozen_digest() {
        let (wit, terms) = two_real_witness(12);
        let form = Pool5JoinSplitForm::Flat;
        let tier = SolanaSecurityTier::Everyday80;
        let (stmt, _, proof) = prove_pool5_joinsplit_sbf(&wit, form, tier, &[9; 32]).unwrap();
        verify_pool5_joinsplit_sbf(12, form, &stmt, &terms, tier, &proof).unwrap();
        assert!(verify_pool5_joinsplit_in(12, form, &stmt, &terms, tier, &proof).is_err());
        let mut wrong = terms;
        wrong.relayer_fee += 1;
        assert!(verify_pool5_joinsplit_sbf(12, form, &stmt, &wrong, tier, &proof).is_err());
    }

    #[test]
    fn banked_joinsplit_pins_lowers_and_proves_the_flat_statement() {
        use sha2::{Digest, Sha256};
        for (depth, want) in POOL5_JOINSPLIT_BANKED_SLBC_SHA256 {
            let slbc = pool5_joinsplit_banked_slbc(depth).expect("banked VK lowers");
            let got: String = Sha256::digest(slbc).iter().map(|b| format!("{b:02x}")).collect();
            assert_eq!(got, want, "depth {depth} SLBC pin");
            let num_words = u32::from_le_bytes(slbc[8..12].try_into().unwrap()) as usize;
            assert_eq!(num_words, pool5_joinsplit_banked_words(depth));
        }

        let depth = 2;
        let (wit, terms) = two_real_witness(depth);
        let (stmt_f, _, trace_f) = wit.build_statement_and_trace_in(Pool5JoinSplitForm::Flat).unwrap();
        let (stmt_b, _, trace_b) = wit.build_statement_and_trace_in(Pool5JoinSplitForm::Banked).unwrap();
        assert_eq!(stmt_f, stmt_b, "both forms prove one statement");
        assert_eq!(trace_f.len(), pool5_joinsplit_words(depth));
        assert_eq!(trace_b.len(), pool5_joinsplit_banked_words(depth));

        // The lowered rows hold on the honest trace and refuse a changed chi state, a capacity
        // limb (pinned by the bank template) and an absorbed limb (pinned by a flat row).
        let slbc = pool5_joinsplit_banked_slbc(depth).unwrap();
        let (vk_payload, _) = pool5_joinsplit_vk_in(depth, Pool5JoinSplitForm::Banked).unwrap();
        let vk = dsig_solana_wire::wprg::VkView::parse(vk_payload).unwrap();
        let rows = dsig_solana_wire::prover::host_rows(&vk);
        let ext = dsig_solana_wire::prover::extend_slbc_witness(slbc, &trace_b).unwrap();
        assert!(dsig_solana_wire::prover::host_rows_hold(&rows, &ext));
        let bank = POOL5_JOINSPLIT_PUB_WORDS;
        let slot = |k: usize| bank + k * POOL5_JOINSPLIT_BANK_STRIDE;
        for (what, word) in [
            ("round-7 state of the last slot", slot(pool5_joinsplit_keccak_slots(depth) - 1) + 25 * 7 + 3),
            ("capacity limb 22 of slot 5", slot(5) + 22),
            ("absorbed limb 2 of slot 0", slot(0) + 2),
            ("digest limb of the binding slot", slot(pool5_joinsplit_keccak_slots(depth) - 1) + 300),
        ] {
            let mut bad = ext.clone();
            bad[word] ^= 1 << 17;
            assert!(!dsig_solana_wire::prover::host_rows_hold(&rows, &bad), "{what} must be constrained");
        }
        // Words past 325 in a slot are padding: no row reads them.
        let mut pad = ext.clone();
        pad[slot(3) + KECCAK_SLOT_WORDS + 4] = 0xDEAD;
        assert!(dsig_solana_wire::prover::host_rows_hold(&rows, &pad));

        let (stmt, _, proved) = prove_pool5_joinsplit_in(
            &wit,
            Pool5JoinSplitForm::Banked,
            SolanaSecurityTier::Everyday80,
            &[0x5A; 32],
        )
        .unwrap();
        assert_eq!(stmt, stmt_f);
        verify_pool5_joinsplit_in(
            depth,
            Pool5JoinSplitForm::Banked,
            &stmt,
            &terms,
            SolanaSecurityTier::Everyday80,
            &proved,
        )
        .unwrap();
        assert_eq!(
            verify_pool5_joinsplit_in(
                depth,
                Pool5JoinSplitForm::Flat,
                &stmt,
                &terms,
                SolanaSecurityTier::Everyday80,
                &proved,
            ),
            Err(Pool5Error::InvalidSpendGate),
            "a banked proof is not a proof for the flat VK"
        );
    }

    #[test]
    fn joinsplit_2x2_gasless_atomic_coreceipt_and_dummy_indistinguishability() {
        let depth = 2usize;
        let sk = [0x41u8; 32];
        let guard = [0x52u8; 32];
        let pk = pool5_pk_prf(&sk);
        let owner = pool5_owner_root(&pk, &guard);
        let usdc = [0x07u8; 32];
        let sol_buy = [0x09u8; 32];
        let scope = [0xAAu8; 32];
        let target_chain = [0xBBu8; 32];
        let relayer = [0xCCu8; 32];
        let recipient = [0xDDu8; 32];
        let memo_hash = [0xEEu8; 32];

        let mut tree = SparsePool5Tree::new(depth).unwrap();
        let n0 = DrgPool5Note::standard(usdc, 700, owner, [0x11; 24]);
        let n1 = DrgPool5Note::standard(usdc, 500, owner, [0x22; 24]);
        let idx0 = tree.insert(n0.commitment()).unwrap().0;
        let idx1 = tree.insert(n1.commitment()).unwrap().0;
        let root = tree.root();

        // Case 1: 2-real merge + gasless relayerFee (20) + publicWithdraw (80) + shielded change
        // (100) + atomic cross-chain ShieldedCoReceipt intent note in out_note0 (1_000)!
        let terms = ShieldedCoReceiptTerms {
            sell_mint: usdc,
            buy_mint: sol_buy,
            total_sell: 1_000,
            start_min_buy: 300,
            end_min_buy: 250,
            auction_start_slot: 100,
            auction_end_slot: 500,
            expiry_slot: 99_999,
            min_lot: 100,
            receive_precommit: [0x66; 32],
            owner_root: owner,
            predicate_vk_digest: [0u8; 32],
            linked_context_digest: [0u8; 32],
            nonce: [0x77; 32],
        };
        let fill_secret = [0x88; 32];
        let change_note = DrgPool5Note::standard(usdc, 100, owner, [0x33; 24]);
        let relayer_terms = Pool5JoinSplitRelayerTerms {
            recipient,
            relayer,
            relayer_fee: 20,
            public_withdraw_amount: 80,
            target_chain_scope: target_chain,
            memo_hash,
        };
        let inp0 = Pool5JoinSplitInput {
            is_dummy: false,
            sk_spend: sk,
            guardian_policy_root: guard,
            note: n0,
            leaf_idx: u64::from(idx0),
            path: tree.opening(idx0).unwrap().0,
            bus_salt: [0xA1; 32],
        };
        let inp1 = Pool5JoinSplitInput {
            is_dummy: false,
            sk_spend: sk,
            guardian_policy_root: guard,
            note: n1,
            leaf_idx: u64::from(idx1),
            path: tree.opening(idx1).unwrap().0,
            bus_salt: [0xA2; 32],
        };
        let wit2 = Pool5JoinSplitWitness::atomic_coreceipt_with_relayer(
            depth,
            root,
            scope,
            [inp0.clone(), inp1],
            &terms,
            &fill_secret,
            [0x44; 24],
            change_note,
            relayer_terms,
        )
        .unwrap();

        let (stmt2, out_notes2, proved2) =
            prove_pool5_joinsplit(&wit2, SolanaSecurityTier::Everyday80).unwrap();
        assert!(!out_notes2[0].is_standard(), "out_note0 carries typed ShieldedCoReceipt app_tag");
        assert!(out_notes2[1].is_standard(), "out_note1 is standard shielded change");
        assert_eq!(stmt2.pub_asset, usdc);
        assert_eq!(stmt2.relayer_fee, 20);
        assert_eq!(stmt2.public_withdraw_amount, 80);
        verify_pool5_joinsplit(
            depth,
            &stmt2,
            &relayer_terms,
            SolanaSecurityTier::Everyday80,
            &proved2,
        )
        .unwrap();

        // Negative tamper 1: Relayer tries to inflate relayer_fee (20 -> 25).
        let mut inflated_fee = relayer_terms;
        inflated_fee.relayer_fee = 25;
        assert!(verify_pool5_joinsplit(
            depth,
            &stmt2,
            &inflated_fee,
            SolanaSecurityTier::Everyday80,
            &proved2,
        )
        .is_err());

        // Negative tamper 2: Relayer tries to redirect recipient address.
        let mut stolen_rcpt = relayer_terms;
        stolen_rcpt.recipient[0] ^= 0xFF;
        assert!(verify_pool5_joinsplit(
            depth,
            &stmt2,
            &stolen_rcpt,
            SolanaSecurityTier::Everyday80,
            &proved2,
        )
        .is_err());

        // Negative tamper 3: Cross-chain replay onto a different targetChainScope.
        let mut wrong_chain = relayer_terms;
        wrong_chain.target_chain_scope[0] ^= 0x01;
        assert!(verify_pool5_joinsplit(
            depth,
            &stmt2,
            &wrong_chain,
            SolanaSecurityTier::Everyday80,
            &proved2,
        )
        .is_err());

        // Case 2: 1-real + 1-dummy (zero-value dummy with fresh OS random nullifier) — fully
        // shielded (publicWithdraw = 0, relayerFee = 0 -> pubAsset = [0; 32])!
        let dummy = Pool5JoinSplitInput::dummy_from_os(depth, sk, guard, usdc).unwrap();
        let zero_terms = Pool5JoinSplitRelayerTerms {
            recipient: [0u8; 32],
            relayer: [0u8; 32],
            relayer_fee: 0,
            public_withdraw_amount: 0,
            target_chain_scope: target_chain,
            memo_hash: [0u8; 32],
        };
        let wit1 = Pool5JoinSplitWitness {
            depth,
            pool_root: root,
            pool_scope: scope,
            tx_asset_id: usdc,
            inputs: [inp0.clone(), dummy],
            out_note0: DrgPool5Note::standard(usdc, 450, owner, [0x55; 24]),
            out_note1: DrgPool5Note::standard(usdc, 250, owner, [0x56; 24]),
            relayer_terms: zero_terms,
        };
        let (stmt1, _, proved1) =
            prove_pool5_joinsplit(&wit1, SolanaSecurityTier::Everyday80).unwrap();
        assert_eq!(stmt1.pub_asset, [0u8; 32], "fully shielded spend must hide asset");
        assert_ne!(stmt1.nf1, [0u8; 32], "dummy nullifier must be non-zero pseudorandom");
        assert_ne!(stmt1.nf0, stmt1.nf1);
        verify_pool5_joinsplit(
            depth,
            &stmt1,
            &zero_terms,
            SolanaSecurityTier::Everyday80,
            &proved1,
        )
        .unwrap();

        // Negative tamper 4: Duplicate input note (nf0 == nf1) must fail.
        let mut dup_wit = wit1.clone();
        dup_wit.inputs = [inp0.clone(), inp0.clone()];
        dup_wit.out_note0.amount = 1_400;
        dup_wit.out_note1.amount = 0;
        assert_eq!(dup_wit.build_statement_and_trace().unwrap_err(), Pool5Error::DuplicateNullifier);

        // Negative tamper 5: Typed non-standard input note refused (1-Note-1-Nullifier Law).
        let mut typed_inp = inp0;
        typed_inp.note.app_tag[0] = 0xAA;
        let mut typed_wit = wit1;
        typed_wit.inputs[0] = typed_inp;
        assert_eq!(
            typed_wit.build_statement_and_trace().unwrap_err(),
            Pool5Error::NonStandardNoteInSpend
        );
    }

    #[test]
    fn vk_audit_root_domain_separated_and_provenance_verifies_without_sk_spend() {
        let prf = [0x9Cu8; 32];
        let vk_root = pool5_vk_audit_root(&prf);
        let sk_dom = pool5_sk_spend_domain(&prf);
        assert_ne!(vk_root, sk_dom);
        let pk = pool5_pk_prf(&sk_dom);
        let guard = [0x7Du8; 32];
        let owner = pool5_owner_root(&pk, &guard);
        let note = DrgPool5Note::standard([0x07u8; 32], 123_456, owner, [0xAB; 24]);
        let cm = note.commitment();
        let prov = Pool5AuditNoteProvenance {
            is_outgoing: false,
            epoch: 42,
            leaf_idx: 3,
            pool_scope: [0x11; 32],
            note,
            guardian_policy_root: guard,
            poi_link_commit: [0x22; 32],
        };
        assert!(prov.verify_with_pk_prf(&pk, &cm));
        // Wrong pk (e.g. derived from vk_audit instead of sk_spend) fails provenance check!
        let fake_pk = pool5_pk_prf(&vk_root);
        assert!(!prov.verify_with_pk_prf(&fake_pk, &cm));
    }

    #[test]
    fn execute_joinsplit_args_roundtrip_and_onchain_binding_recompute() {
        let scope = [0x5Au8; 32];
        let recipient = [0x11u8; 32];
        let relayer = [0x22u8; 32];
        let env0 = [0xA0u8; 2_126];
        let env1 = [0xA1u8; 2_126];
        let memo_hash = pool5_joinsplit_memo_hash(&[&env0, &env1]);
        assert_ne!(memo_hash, [0u8; 32]);
        assert_eq!(pool5_joinsplit_memo_hash(&[]), [0u8; 32]);
        assert_ne!(memo_hash, pool5_joinsplit_memo_hash(&[&env1, &env0]), "order-bound");
        let terms = Pool5JoinSplitRelayerTerms {
            recipient,
            relayer,
            relayer_fee: 7,
            public_withdraw_amount: 93,
            target_chain_scope: scope,
            memo_hash,
        };
        let stmt = Pool5JoinSplitPublic {
            pool_root: [1; 32],
            pool_scope: scope,
            nf0: [2; 32],
            nf1: [3; 32],
            cm_out0: [4; 32],
            cm_out1: [5; 32],
            pub_asset: [6; 32],
            public_withdraw_amount: 93,
            relayer_fee: 7,
            relayer_recipient_binding: terms.binding(),
            poi_link_commit0: [8; 32],
            poi_link_commit1: [9; 32],
        };
        let args = ExecutePool5JoinSplitArgs::from_public(&stmt, memo_hash, 6);
        let bytes = args.encode_bytes();
        assert_eq!(bytes[0], crate::coreceipt_flash::ix::EXECUTE_POOL5_JOINSPLIT);
        let back = ExecutePool5JoinSplitArgs::decode(&bytes[1..]).unwrap();
        assert_eq!(back, args);
        assert!(ExecutePool5JoinSplitArgs::decode(&bytes[2..]).is_none());
        // What the program recomputes from its accounts must reproduce the proven statement root.
        let onchain_binding =
            pool5_joinsplit_binding(&recipient, &relayer, 7, 93, &scope, &back.memo_hash);
        assert_eq!(back.to_public(scope, onchain_binding).statements_root(), stmt.statements_root());
        // A relayer substituting itself as recipient changes the root.
        let hijack = pool5_joinsplit_binding(&relayer, &relayer, 7, 93, &scope, &back.memo_hash);
        assert_ne!(back.to_public(scope, hijack).statements_root(), stmt.statements_root());
        assert_eq!(back.public_outflow(), Some(100));
    }
}
