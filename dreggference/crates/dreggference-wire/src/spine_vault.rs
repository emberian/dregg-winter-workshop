// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Keyless `ZkSpineVault` treasury and the optimistic `SpineTip` bridge that feeds it: a spine
//! (a `dsig-sheetpan` receipt chain run by an operatorless agent) holds lamports on Solana and
//! pays its outbox out, with no private key anywhere able to move them.
//!
//! **Vault.** `[SEED_ZK_SPINE_VAULT, spine_id, agent_bushel_id_le8, agent_instance_id_le8,
//! rules_digest]` holds the spine's lamports and pins, for its whole life, the proof verifier
//! program, the digest of the outbox circuit's verifying key, the challenge window and the two
//! bond sizes ([`SpineVaultRules`]). `rules_digest` puts those rules in the address, so nobody can
//! create the vault of someone else's spine under other rules first. Anyone funds the vault with
//! a plain lamport transfer. The only way lamports leave it is a proven outbox payout.
//!
//! **Tips.** A tip extends the finalized chain by one block ([`SpineTipFields`]). An asserter
//! escrows [`SpineVaultRules::asserter_bond_lamports`] with it; after
//! [`SpineVaultRules::challenge_window_slots`] with no open challenge anyone finalizes it, the
//! bond goes back, and the block's declared `payouts_total` becomes vault liability. The tip
//! root is the hash of its fields ([`spine_tip_root`]); the program checks that when the tip is
//! posted, so a dispute is only ever about what the posted commitments open to.
//!
//! **Block layout.** A block is [`SPINE_LANES`] lanes ([`SpineLane`]), the last one
//! ([`SPINE_SEAL_LANE`]) the seal, mirroring `dsig_sheetpan::block::SEAL_LANE`. Each lane names
//! the verifying key and statements root of its object proof (both zero for a filler), the
//! nullifier it inserts into the spine's sorted-gap nullifier tree, the tree state after that
//! insertion, and the lamports it adds to the outbox. The seal names the outbox root and its
//! state is the block's `nft_root`. Two commitments cover the lanes: `lane_vk_commitment`, a
//! depth-[`SPINE_LANE_DEPTH`] binary Merkle root (one lane opens in `192 B`), and
//! `receipts_commitment`, the sequential fold of the lane leaves from the previous tip root.
//!
//! **Faults** ([`FaultKind`]). A bonded challenger names one; the asserter (or anyone) answers in
//! one transaction before the deadline, or the tip is slashed and cancelled:
//! 1. [`FaultKind::ReceiptHeaderFold`]: the 64 lanes, staged in a `DRGSCN01` evidence account,
//!    must reproduce both commitments, satisfy the filler and seal rules, and sum to
//!    `payouts_total` ([`verify_header_fold`]).
//! 2. [`FaultKind::NullifierGapInsertion`]: one step of the nullifier chain. Lane `i`'s nullifier
//!    lies strictly inside a live gap of the tree state before it, and splitting that gap and
//!    appending the upper half yields lane `i`'s state ([`verify_nft_gap_step`]).
//! 3. [`FaultKind::ObjectLaneProof`]: the lane's object proof. The answer opens the lane and
//!    consumes a verified proof stage of the pinned verifier for exactly the lane's key and
//!    statements root (a filler lane answers with its opening alone).
//!
//! An unanswered fault pays [`SPINE_FINDER_BPS`] of the asserter's bond to the challenger and the
//! rest into the vault, so challenging one's own bad tip loses 90% of the bond. An answered
//! fault pays the challenger's bond to the asserter.
//!
//! **Nullifier tree.** A binary `keccak256` Merkle tree of depth [`SPINE_NFT_DEPTH`] over gap
//! leaves `(lo, hi)` (32-byte keys, compared big-endian) that partition `(0, 2^256 - 1)`: genesis
//! holds `(0, 2^256 - 1)` in slot `0` and empty `(0, 0)` slots after it; the state is
//! `keccak(root || next_free)`. This is the gap discipline of
//! `dsig_sheetpan::sorted_gap_nft` with Solana-native 32-byte `sol_keccak256` hashing, so one
//! insertion step is checked on-chain in about `4 * 33` hashes.
//!
//! **Outbox payouts** ([`OutboxPayoutClaim`]). The outbox is append-only across blocks, a 4-ary
//! `TurboSHAKE256` tree in the [`crate::pool_spend`] layout whose leaf for a payout is
//! `pool_note(payout_seed, 0).leaf`, where `payout_seed` hashes the vault, recipient, amount and
//! payout nonce. A payout's statement is the pool-spend statement layout: the outbox root, the
//! note's nullifier and a binding of every claim field, so the pinned outbox circuit may be the
//! Lean-emitted pool-spend circuit itself. The nullifier is determined by the payout, and by the
//! collision resistance of the note hash a proof for it opens exactly that payout's leaf.
//! `[SEED_SPINE_PAYOUT_NF, vault, payout_nonce]` marks the payout paid.

#[cfg(feature = "alloc")]
use alloc::{collections::BTreeMap, vec::Vec};

use crate::anon_pool::{keccak256_hash, zk_statements_root};
use crate::pool_spend::{pool_note, PoolNote};

// =================================================================================================
// Seeds, discriminators, opcodes, sizes
// =================================================================================================

pub const SEED_ZK_SPINE_VAULT: &[u8] = b"zk_spine_vault";
pub const SEED_SPINE_TIP: &[u8] = b"spine_tip";
pub const SEED_SPINE_CHALLENGE: &[u8] = b"spine_challenge";
pub const SEED_SPINE_PAYOUT_NF: &[u8] = b"spine_payout_nf";
pub const SEED_SPINE_DOMAIN_CAP: &[u8] = b"spine_domain_cap";
pub const SEED_POWERCALL_PORT: &[u8] = b"powercall_port";
pub const SEED_POWERCALL_ASYNC: &[u8] = b"powercall_async";

pub const SPINE_VAULT_DISC: [u8; 8] = *b"DRGSPV02";
pub const SPINE_TIP_DISC: [u8; 8] = *b"DRGSPT04";
pub const SPINE_CHALLENGE_DISC: [u8; 8] = *b"DRGSPC01";
pub const SPINE_PAYOUT_DISC: [u8; 8] = *b"DRGSPN01";
pub const SPINE_DOMAIN_CAP_DISC: [u8; 8] = *b"DRGDOM01";
pub const POWERCALL_PORT_DISC: [u8; 8] = *b"DRGPCP01";
pub const POWERCALL_ASYNC_DISC: [u8; 8] = *b"DRGPCA01";

/// Lanes of a block (`dsig_sheetpan::stmt::BATCH_LANES`).
pub const SPINE_LANES: usize = 64;
/// The seal lane (`dsig_sheetpan::block::SEAL_LANE`).
pub const SPINE_SEAL_LANE: usize = SPINE_LANES - 1;
/// Depth of the lane Merkle tree.
pub const SPINE_LANE_DEPTH: usize = 6;
/// Depth of the nullifier tree (`2^32` slots).
pub const SPINE_NFT_DEPTH: usize = 32;
/// Finalized outbox roots a payout may name.
pub const SPINE_OUTBOX_RING: usize = 8;
/// Share of a slashed asserter bond paid to the challenger (`10%`).
pub const SPINE_FINDER_BPS: u64 = 1_000;
/// Fewest slots a vault's challenge (and answer) window may be
/// (`crate::protocol::MIN_DISPUTE_WINDOW_SLOTS`).
pub const MIN_SPINE_WINDOW_SLOTS: u64 = crate::protocol::MIN_DISPUTE_WINDOW_SLOTS;
/// Windows past `asserted_slot` that answers may push a tip's `challenge_deadline_slot`: a
/// challenge opens by `asserted_slot + 4 * window` and is answered or slashable by
/// `asserted_slot + 5 * window`, whatever sequence of challenges and answers came first.
pub const SPINE_MAX_DEADLINE_WINDOWS: u64 = 4;
/// Distinct fault codes one tip can be challenged on: `1 + 64 + 63 + 64`, one bit each in
/// [`SpineTipAssertion::answered_faults`].
pub const SPINE_FAULT_CODES: usize = 192;

/// Depth of the admitted lane verifying-key tree ([`SpineVaultRules::admitted_lane_vk_root`]):
/// up to `256` admitted lane circuits.
pub const ADMITTED_VK_DEPTH: usize = 8;
/// Fewest lamports a vault's base asserter bond may be. The bond a tip escrows is the larger of
/// the base and the tip's `payouts_total` ([`SpineVaultRules::tip_bond`]), so a fabricated tip
/// always risks at least the value it tries to move.
pub const MIN_ASSERTER_BOND_LAMPORTS: u64 = 100_000_000;
/// Fewest lamports a challenger bond may be: above what one answer costs the asserter (staging
/// the largest evidence, `HEADER_FOLD_EVIDENCE_LEN` bytes in about fifteen transactions, plus the
/// answer and a proof stage), so that the up to `192` faults one tip can be challenged on cost
/// the challengers at least what they cost the asserter.
pub const MIN_CHALLENGER_RESPONSE_BOND: u64 = 10_000_000;

/// Which outbox circuit and tree a vault pays through, pinned in [`SpineVaultRules::outbox_rail`].
pub mod outbox_rail {
    /// The pool-spend circuit over a depth-`POOL_QUAD_DEPTH` 4-ary note tree
    /// ([`super::OutboxPayoutClaim`]).
    pub const POOL_QUAD: u8 = 1;
    /// The Lean prefix-spine `SLBC` circuit over a depth-`SPINE_OUTBOX_DEPTH` binary tree
    /// ([`crate::spine_outbox::SpineOutboxClaim`]).
    pub const PREFIX_SPINE_SLBC: u8 = 2;
}

/// Largest key of the nullifier tree.
pub const NFT_KEY_MAX: [u8; 32] = [0xFF; 32];

/// Instruction opcodes (`80..=92`).
pub mod ix {
    pub const INIT_ZK_SPINE_VAULT: u8 = 80;
    pub const ASSERT_SPINE_TIP: u8 = 81;
    pub const CHALLENGE_SPINE_TIP: u8 = 82;
    pub const RESPOND_SPINE_HEADER_FOLD: u8 = 83;
    pub const RESPOND_SPINE_NFT_GAP: u8 = 84;
    pub const RESPOND_SPINE_OBJECT_ZK: u8 = 85;
    /// Answer to [`super::FaultKind::OutboxAppend`]; the evidence-account form of `83`/`84`.
    pub const RESPOND_SPINE_OUTBOX_APPEND: u8 = 90;
    pub const SLASH_UNANSWERED_SPINE_TIP: u8 = 86;
    pub const FINALIZE_SPINE_TIP: u8 = 87;
    pub const CLAIM_ZK_SPINE_OUTBOX: u8 = 88;
    pub const CLOSE_SPINE_CHALLENGE: u8 = 89;
    /// Upfront post-quantum validity settlement (`PikkuFold` / `DagPcd` `PQVERF02` receipt verified
    /// in the same instruction: `0` challenge window, `0` asserter bond, `0` watcher-censorship risk,
    /// enforcing non-zero sentinels and pessimistic per-domain balance caps).
    pub const SETTLE_SPINE_TIP_VERIFIED: u8 = 91;
    /// Deposit native SOL into a `ZkSpineVault` credited to an external domain's pessimistic
    /// [`super::DomainBalanceSheet`] (`[SEED_SPINE_DOMAIN_CAP, vault, domain_id_le8, asset]`).
    pub const DEPOSIT_DOMAIN_INFLOW: u8 = 92;
    /// Synchronous `Powercall` CPI upcall: atomically consume a verified `.zolean`, `pqtlsn`,
    /// `UniformBlindVC`, or `IssuerHook` port and return its `48 B` `Digest48` via return data!
    pub const POWERCALL_CONSUME_PORT: u8 = 104;
    /// Asynchronous `Powercall` CPI upcall: escrow attached SOL, mint outbound `DRGLINK/BUS/v1`
    /// request port + `SoonId`, and return `soon_id_le8 || req_port_digest48` via return data!
    pub const POWERCALL_SEND_ASYNC: u8 = 105;
    /// Zoe-offer-safe asynchronous `Powercall` fulfillment (`return_lamports >= min_return_lamports`).
    pub const FULFILL_POWERCALL: u8 = 106;
    /// Permissionless timeout refund of an expired unfulfilled asynchronous `Powercall`.
    pub const REFUND_EXPIRED_POWERCALL: u8 = 107;
    /// Canonical 4-verb Lair -> Solana `Anchorcall` downcall (`read_roots`, `burn_nullifiers`,
    /// `emit_commits`, `host_io`) verified against an admitted `vk_kernel`.
    pub const EXECUTE_ANCHORCALL: u8 = 108;
}

/// Top-level opcode alias for upfront validity settlement (`91`).
pub const OP_SETTLE_SPINE_TIP_VERIFIED: u8 = ix::SETTLE_SPINE_TIP_VERIFIED;
/// Top-level opcode alias for pessimistic per-domain inflow recording (`92`).
pub const OP_DEPOSIT_DOMAIN_INFLOW: u8 = ix::DEPOSIT_DOMAIN_INFLOW;
pub const OP_POWERCALL_CONSUME_PORT: u8 = ix::POWERCALL_CONSUME_PORT;
pub const OP_POWERCALL_SEND_ASYNC: u8 = ix::POWERCALL_SEND_ASYNC;
pub const OP_FULFILL_POWERCALL: u8 = ix::FULFILL_POWERCALL;
pub const OP_REFUND_EXPIRED_POWERCALL: u8 = ix::REFUND_EXPIRED_POWERCALL;
pub const OP_EXECUTE_ANCHORCALL: u8 = ix::EXECUTE_ANCHORCALL;

/// Account lists.
pub mod accounts {
    /// `INIT_ZK_SPINE_VAULT`: `[creator (signer, w), vault (w), system]`.
    pub const INIT_LEN: usize = 3;
    pub const INIT_SYSTEM: usize = 2;
    /// `ASSERT_SPINE_TIP`: `[asserter (signer, w), vault (w), tip (w), system]`.
    pub const ASSERT_LEN: usize = 4;
    pub const ASSERT_SYSTEM: usize = 3;
    /// `CHALLENGE_SPINE_TIP`: `[challenger (signer, w), vault, tip (w), challenge (w), system]`.
    pub const CHALLENGE_LEN: usize = 5;
    pub const CHALLENGE_SYSTEM: usize = 4;
    /// `RESPOND_SPINE_HEADER_FOLD` / `RESPOND_SPINE_NFT_GAP`:
    /// `[responder (signer), vault, tip (w), challenge (w), asserter (w), challenger (w), evidence]`.
    pub const RESPOND_EVIDENCE_LEN: usize = 7;
    /// `RESPOND_SPINE_OBJECT_ZK`: `[responder (signer, w), vault, tip (w), challenge (w),
    /// asserter (w), challenger (w), zk_stage (w), zk_verifier]`; the responder wrote the stage.
    pub const RESPOND_OBJECT_LEN: usize = 8;
    pub const RESPONDER: usize = 0;
    pub const VAULT: usize = 1;
    pub const TIP: usize = 2;
    pub const CHALLENGE: usize = 3;
    pub const ASSERTER: usize = 4;
    pub const CHALLENGER: usize = 5;
    pub const EVIDENCE: usize = 6;
    pub const ZK_STAGE: usize = 6;
    pub const ZK_VERIFIER: usize = 7;
    /// `SLASH_UNANSWERED_SPINE_TIP` (anyone, after the deadline):
    /// `[vault (w), tip (w), challenge (w), asserter (w), challenger (w)]`.
    pub const SLASH_LEN: usize = 5;
    pub const SLASH_VAULT: usize = 0;
    pub const SLASH_TIP: usize = 1;
    pub const SLASH_CHALLENGE: usize = 2;
    pub const SLASH_ASSERTER: usize = 3;
    pub const SLASH_CHALLENGER: usize = 4;
    /// `CLOSE_SPINE_CHALLENGE` (anyone, once the tip is cancelled):
    /// `[vault (w), tip (w), challenge (w), asserter (w), challenger (w)]`. The bond goes to the
    /// vault, the account's rent to the challenger.
    pub const CLOSE_CHALLENGE_LEN: usize = 5;
    /// `FINALIZE_SPINE_TIP` (anyone, after the window):
    /// - Zero-payout tip (`3`): `[vault (w), tip (w), asserter (w)]`.
    /// - Paying tip (`4`): `[vault (w), tip (w), asserter (w), domain_cap (w)]` (`H3` domain containment).
    pub const FINALIZE_LEN: usize = 3;
    pub const FINALIZE_CAP_LEN: usize = 4;
    pub const FINALIZE_DOMAIN_CAP: usize = 3;
    /// `CLAIM_ZK_SPINE_OUTBOX`: `[fee_payer (signer, w), zk_stage (w), vault (w),
    /// payout_nf (w), recipient (w), zk_verifier, system]`; the fee payer wrote the stage.
    pub const CLAIM_LEN: usize = 7;
    pub const CLAIM_FEE_PAYER: usize = 0;
    pub const CLAIM_ZK_STAGE: usize = 1;
    pub const CLAIM_VAULT: usize = 2;
    pub const CLAIM_PAYOUT_NF: usize = 3;
    pub const CLAIM_RECIPIENT: usize = 4;
    pub const CLAIM_ZK_VERIFIER: usize = 5;
    pub const CLAIM_SYSTEM: usize = 6;
    /// `SETTLE_SPINE_TIP_VERIFIED`:
    /// - `DirectValidity` zero-payout (`4`): `[settler (signer, w), zk_stage (w), vault (w), zk_verifier]`.
    /// - `DirectValidity` paying (`5`): `[settler (signer, w), zk_stage (w), vault (w), zk_verifier, domain_cap (w)]`.
    /// - `PikkuFoldAccum` paired with a verified whole-tip `VerifiedTipCircuit` stage (`C3` guard):
    ///   - Zero-payout (`5`): `[settler (signer, w), pkf_stage (w), vault (w), zk_verifier, tip_validity_stage (w)]`.
    ///   - Paying (`6`): `[settler (signer, w), pkf_stage (w), vault (w), zk_verifier, domain_cap (w), tip_validity_stage (w)]`.
    pub const SETTLE_VERIFIED_BASE_LEN: usize = 4;
    pub const SETTLE_VERIFIED_CAP_LEN: usize = 5;
    pub const SETTLE_VERIFIED_PAIRED_BASE_LEN: usize = 5;
    pub const SETTLE_VERIFIED_PAIRED_CAP_LEN: usize = 6;
    pub const SETTLE_SETTLER: usize = 0;
    pub const SETTLE_ZK_STAGE: usize = 1;
    pub const SETTLE_VAULT: usize = 2;
    pub const SETTLE_ZK_VERIFIER: usize = 3;
    pub const SETTLE_DOMAIN_CAP: usize = 4;
    pub const SETTLE_PAIRED_TIP_STAGE_NOPAY: usize = 4;
    pub const SETTLE_PAIRED_TIP_STAGE_PAY: usize = 5;
    /// `DEPOSIT_DOMAIN_INFLOW`: `[depositor (signer, w), vault (w), domain_cap (w), system]`.
    pub const DEPOSIT_DOMAIN_LEN: usize = 4;
    pub const DEPOSIT_DOMAIN_DEPOSITOR: usize = 0;
    pub const DEPOSIT_DOMAIN_VAULT: usize = 1;
    pub const DEPOSIT_DOMAIN_CAP: usize = 2;
    pub const DEPOSIT_DOMAIN_SYSTEM: usize = 3;
    /// `POWERCALL_CONSUME_PORT` (`104`): `[caller (signer, w), zk_stage (w), vault, port_nf (w), zk_verifier, system]`.
    pub const PC_CONSUME_LEN: usize = 6;
    pub const PC_CONSUME_CALLER: usize = 0;
    pub const PC_CONSUME_ZK_STAGE: usize = 1;
    pub const PC_CONSUME_VAULT: usize = 2;
    pub const PC_CONSUME_PORT_NF: usize = 3;
    pub const PC_CONSUME_ZK_VERIFIER: usize = 4;
    pub const PC_CONSUME_SYSTEM: usize = 5;
    /// `POWERCALL_SEND_ASYNC` (`105`): `[caller (signer, w), vault, powercall_escrow (w), system]`.
    pub const PC_SEND_LEN: usize = 4;
    pub const PC_SEND_CALLER: usize = 0;
    pub const PC_SEND_VAULT: usize = 1;
    pub const PC_SEND_ESCROW: usize = 2;
    pub const PC_SEND_SYSTEM: usize = 3;
    /// `FULFILL_POWERCALL` (`106`): `[fulfiller (signer, w), zk_stage (w), vault, powercall_escrow (w), callback_recipient (w), zk_verifier, system]`.
    pub const PC_FULFILL_LEN: usize = 7;
    pub const PC_FULFILL_FULFILLER: usize = 0;
    pub const PC_FULFILL_ZK_STAGE: usize = 1;
    pub const PC_FULFILL_VAULT: usize = 2;
    pub const PC_FULFILL_ESCROW: usize = 3;
    pub const PC_FULFILL_CALLBACK: usize = 4;
    pub const PC_FULFILL_ZK_VERIFIER: usize = 5;
    pub const PC_FULFILL_SYSTEM: usize = 6;
    /// `REFUND_EXPIRED_POWERCALL` (`107`): `[vault, powercall_escrow (w), caller (w)]`.
    pub const PC_REFUND_LEN: usize = 3;
    pub const PC_REFUND_VAULT: usize = 0;
    pub const PC_REFUND_ESCROW: usize = 1;
    pub const PC_REFUND_CALLER: usize = 2;
    /// `EXECUTE_ANCHORCALL` (`108`): `[relayer (signer, w), zk_stage (w), vault (w), nf_marker (w), recipient (w), zk_verifier, system]`.
    pub const ANCHORCALL_LEN: usize = 7;
    pub const ANCHORCALL_RELAYER: usize = 0;
    pub const ANCHORCALL_ZK_STAGE: usize = 1;
    pub const ANCHORCALL_VAULT: usize = 2;
    pub const ANCHORCALL_NF_MARKER: usize = 3;
    pub const ANCHORCALL_RECIPIENT: usize = 4;
    pub const ANCHORCALL_ZK_VERIFIER: usize = 5;
    pub const ANCHORCALL_SYSTEM: usize = 6;
}

/// Why a spine instruction is refused.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SpineError {
    /// Rules degenerate, or a vault, tip, challenge or payout account malformed.
    InvalidAccount,
    /// A tip at the wrong height, with a tip root that is not its fields' hash, while another tip
    /// is pending, or whose payouts the vault cannot cover.
    InvalidTip,
    /// Outside the window the instruction is allowed in.
    Window,
    /// The fault is out of range or of another kind than the answer.
    InvalidFault,
    /// The answer does not prove the fault absent.
    InvalidResponse,
    /// The payout carries no verified receipt for its statement.
    UnprovenPayout,
    /// The payout exceeds the vault's finalized liability or its spendable lamports.
    LiabilityExceeded,
    /// External domain attempted to authorize outflows exceeding its cumulative verified inflows.
    DomainCapExceeded,
    /// Rejected zero sentinel (`tip_root == 0`, `statements_root == 0`, etc.; Nomad regression guard).
    ZeroSentinel,
    Overflow,
}

// =================================================================================================
// Hashing
// =================================================================================================

const RULES_DOMAIN: &[u8] = b"DRGSPV02/RULES/v2";
const TIP_DOMAIN: &[u8] = b"DRGSPT04/TIP/v4";
const SEAL_NF_DOMAIN: &[u8] = b"DRGSPT04/SEAL_NF/v1";
const FOLD_DOMAIN: &[u8] = b"DRGSPT01/FOLD/v1";
const LANE_DOMAIN: &[u8] = b"DRGSPT03/LANE/v3";
const ADMIT_LEAF_DOMAIN: &[u8] = b"DRGSPV02/ADMIT/LEAF/v1";
const ADMIT_NODE_DOMAIN: &[u8] = b"DRGSPV02/ADMIT/NODE/v1";
const LANE_BIND_DOMAIN: &[u8] = b"DRGSPT03/LANEBIND/v1";
const PAYOUT_COMMIT_DOMAIN: &[u8] = b"DRGSPV02/PAYCOMMIT/v1";
const OUTBOX_STATE_DOMAIN: &[u8] = b"DRGSPV02/OUTBOX/STATE/v1";
const LANE_NODE_DOMAIN: &[u8] = b"DRGSPT01/NODE/v1";
const NFT_LEAF_DOMAIN: &[u8] = b"DRGSPNFT/LEAF/v1";
const NFT_NODE_DOMAIN: &[u8] = b"DRGSPNFT/NODE/v1";
const NFT_STATE_DOMAIN: &[u8] = b"DRGSPNFT/STATE/v1";
const PAYOUT_SEED_DOMAIN: &[u8] = b"DRGSPV01/PAYOUT/v1";
const PAYOUT_BINDING_DOMAIN: &[u8] = b"DRGSPV01/PAYBIND/v1";
const VALIDITY_STMT_DOMAIN: &[u8] = b"DRGSPT05/VALIDITY/STMT/v1";
const PKF_STMT_DOMAIN: &[u8] = b"PQPKF1/STMT/v1";
const PC_PORT_DOMAIN: &[u8] = b"DRG/POWERCALL/SOL/PORT/v1";
const PC_REQ_LO_DOMAIN: &[u8] = b"DRG/POWERCALL/SOL/REQ/LO/v1";
const PC_REQ_HI_DOMAIN: &[u8] = b"DRG/POWERCALL/SOL/REQ/HI/v1";
const PC_FULFILL_DOMAIN: &[u8] = b"DRG/POWERCALL/SOL/FULFILL/v1";
const ANCHORCALL_SOL_DOMAIN: &[u8] = b"DRG/ANCHORCALL/SOL/v2";

/// `keccak256(parts[0] || parts[1] || ...)` over at most `512` bytes, `sol_keccak256` on-chain.
fn keccak_cat(parts: &[&[u8]]) -> [u8; 32] {
    let mut buf = [0u8; 512];
    let mut at = 0usize;
    for p in parts {
        buf[at..at + p.len()].copy_from_slice(p);
        at += p.len();
    }
    keccak256_hash(&buf[..at])
}

/// Canonical deterministic seal nullifier derived strictly from `(prev_tip_root, height)` (`H4`).
/// Neither zero nor this deterministic value can be selected to squat a victim's future nullifier.
pub fn deterministic_seal_nullifier(prev_tip_root: &[u8; 32], height: u64) -> [u8; 32] {
    keccak_cat(&[SEAL_NF_DOMAIN, prev_tip_root, &height.to_le_bytes()])
}

/// Whether `nf` is an un-squattable seal nullifier for a block at `(prev_tip_root, height)`:
/// strictly `[0u8; 32]` OR [`deterministic_seal_nullifier`]`(prev_tip_root, height)`.
pub fn seal_nullifier_ok(nf: &[u8; 32], prev_tip_root: &[u8; 32], height: u64) -> bool {
    is_zero(nf) || ct_eq(nf, &deterministic_seal_nullifier(prev_tip_root, height))
}

#[inline]
fn ct_eq(a: &[u8; 32], b: &[u8; 32]) -> bool {
    let mut d = 0u8;
    for i in 0..32 {
        d |= a[i] ^ b[i];
    }
    d == 0
}

#[inline]
fn is_zero(a: &[u8; 32]) -> bool {
    ct_eq(a, &[0u8; 32])
}

fn rd32(b: &[u8], at: usize) -> [u8; 32] {
    b[at..at + 32].try_into().expect("32")
}

fn rd64(b: &[u8], at: usize) -> u64 {
    u64::from_le_bytes(b[at..at + 8].try_into().expect("8"))
}

fn rd32u(b: &[u8], at: usize) -> u32 {
    u32::from_le_bytes(b[at..at + 4].try_into().expect("4"))
}

// =================================================================================================
// Admitted lane keys, lane statements, payout commitments, outbox states
// =================================================================================================

/// Leaf of the admitted-key tree for `vk_digest`.
pub fn admitted_vk_leaf(vk_digest: &[u8; 32]) -> [u8; 32] {
    keccak_cat(&[ADMIT_LEAF_DOMAIN, vk_digest])
}

pub fn admitted_vk_node(l: &[u8; 32], r: &[u8; 32]) -> [u8; 32] {
    keccak_cat(&[ADMIT_NODE_DOMAIN, l, r])
}

/// The admitted-key root a leaf at `index` reaches along `path` (leaf to root).
pub fn admitted_vk_root_from_path(leaf: &[u8; 32], index: u8, path: &[[u8; 32]; ADMITTED_VK_DEPTH]) -> [u8; 32] {
    let mut cur = *leaf;
    let mut idx = index as usize;
    for sib in path {
        cur = if idx & 1 == 0 { admitted_vk_node(&cur, sib) } else { admitted_vk_node(sib, &cur) };
        idx >>= 1;
    }
    cur
}

/// The statements root a lane's object proof must carry: the verifier's three-value statement
/// layout ([`zk_statements_root`]) over `(prev_agent_state, post_agent_state, binding)`, where
/// `binding = keccak(LANE_BIND_DOMAIN || vault || agent_bushel_id || agent_instance_id ||
/// payout_lamports || payout_commitment || nullifier)`.
///
/// Every value the vault acts on is in it: the agent-state step the lane makes, the lamports it
/// adds to the outbox and the payout they go to, and the nullifier it inserts, for this vault and
/// this agent only. An admitted lane circuit publishes exactly this statement, so a proof for one
/// lane, vault or agent is no answer for another.
pub fn lane_statements_root(vault: &[u8; 32], rules: &SpineVaultRules, lane: &SpineLane) -> [u8; 32] {
    zk_statements_root(&lane.prev_agent_state, &lane.post_agent_state, &lane_binding(vault, rules, lane))
}

/// The third public value of a lane's statement ([`lane_statements_root`]).
pub fn lane_binding(vault: &[u8; 32], rules: &SpineVaultRules, lane: &SpineLane) -> [u8; 32] {
    keccak_cat(&[
        LANE_BIND_DOMAIN,
        vault,
        &rules.agent_bushel_id.to_le_bytes(),
        &rules.agent_instance_id.to_le_bytes(),
        &lane.payout_lamports.to_le_bytes(),
        &lane.payout_commitment,
        &lane.nullifier,
    ])
}

/// `keccak(PAYOUT_COMMIT_DOMAIN || vault || recipient || amount || payout_nonce)`: what a paying
/// lane carries for its payout, independent of the rail. The outbox leaf is derived from the same
/// four values ([`outbox_leaf_append`]), so the leaf a lane appends pays exactly its lamports.
pub fn payout_commitment(vault: &[u8; 32], recipient: &[u8; 32], amount_lamports: u64, payout_nonce: &[u8; 32]) -> [u8; 32] {
    keccak_cat(&[PAYOUT_COMMIT_DOMAIN, vault, recipient, &amount_lamports.to_le_bytes(), payout_nonce])
}

/// `keccak(OUTBOX_STATE_DOMAIN || outbox_root || count_le8)`: an outbox tree and how many payouts
/// it holds. Leaves `0..count` are payouts and every later slot is empty.
pub fn outbox_state_digest(outbox_root: &[u8; 32], count: u64) -> [u8; 32] {
    keccak_cat(&[OUTBOX_STATE_DOMAIN, outbox_root, &count.to_le_bytes()])
}

/// Payouts an outbox of `rail` holds, `None` for an unknown rail.
pub fn outbox_capacity(rail: u8) -> Option<u64> {
    match rail {
        outbox_rail::POOL_QUAD => Some(1u64 << (2 * crate::pool_spend::POOL_QUAD_DEPTH)),
        outbox_rail::PREFIX_SPINE_SLBC => Some(crate::spine_outbox::SPINE_OUTBOX_LEAVES as u64),
        _ => None,
    }
}

/// The `32 B` root of the empty outbox of `rail` (what a `SpineTip` carries as `outbox_root`).
pub fn empty_outbox_root(rail: u8) -> Option<[u8; 32]> {
    use crate::spine_outbox::{node_digest, outbox_root32, EMPTY_LEAF, SPINE_OUTBOX_DEPTH};
    match rail {
        outbox_rail::POOL_QUAD => {
            Some(crate::pool_spend::POOL_QUAD_ZERO_HASHES[crate::pool_spend::POOL_QUAD_DEPTH])
        }
        outbox_rail::PREFIX_SPINE_SLBC => {
            let mut cur = EMPTY_LEAF;
            for _ in 0..SPINE_OUTBOX_DEPTH {
                cur = node_digest(&cur, &cur);
            }
            Some(outbox_root32(&cur))
        }
        _ => None,
    }
}

// =================================================================================================
// Rules and vault
// =================================================================================================

/// Everything a vault pins at creation, immutable afterwards.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SpineVaultRules {
    pub spine_id: [u8; 32],
    pub agent_bushel_id: u64,
    pub agent_instance_id: u64,
    /// The proof verifier program (`dsig-solana-sbf`) whose receipts the vault accepts.
    pub verifier_program: [u8; 32],
    /// The verifier's digest of the outbox circuit's verifying key.
    pub outbox_vk_digest: [u8; 32],
    /// Slots a tip stays open to challenge, and slots an asserter has to answer one.
    pub challenge_window_slots: u64,
    pub asserter_bond_lamports: u64,
    pub challenger_bond_lamports: u64,
    /// The tip root of height `0`.
    pub genesis_tip_root: [u8; 32],
    /// Root of the binary `keccak256` Merkle tree (depth [`ADMITTED_VK_DEPTH`], leaves
    /// [`admitted_vk_leaf`]) of the verifier key digests a lane's object proof may be under. The
    /// verifier's key registration is permissionless, so a key is only meaningful here: a lane
    /// under any other key has no answer to [`FaultKind::ObjectLaneProof`].
    pub admitted_lane_vk_root: [u8; 32],
    /// The agent state the spine starts from; every lane's statement names the state it moves
    /// from and to ([`lane_statements_root`]), chained from here.
    pub genesis_agent_state_root: [u8; 32],
    /// The vault's [`outbox_rail`]: which outbox tree its payouts are appended to and claimed from.
    pub outbox_rail: u8,
}

impl SpineVaultRules {
    pub const LEN: usize = 32 + 8 + 8 + 32 + 32 + 8 + 8 + 8 + 32 + 32 + 32 + 1;

    pub fn validate(&self) -> Result<(), SpineError> {
        if is_zero(&self.spine_id)
            || is_zero(&self.verifier_program)
            || is_zero(&self.outbox_vk_digest)
            || is_zero(&self.genesis_tip_root)
            || is_zero(&self.admitted_lane_vk_root)
            || is_zero(&self.genesis_agent_state_root)
            || !matches!(self.outbox_rail, outbox_rail::POOL_QUAD | outbox_rail::PREFIX_SPINE_SLBC)
            || self.challenge_window_slots < MIN_SPINE_WINDOW_SLOTS
            || self.asserter_bond_lamports < MIN_ASSERTER_BOND_LAMPORTS
            || self.challenger_bond_lamports < MIN_CHALLENGER_RESPONSE_BOND
        {
            return Err(SpineError::InvalidAccount);
        }
        Ok(())
    }

    /// The bond a tip moving `payouts_total` escrows: the larger of the base bond and the value
    /// at risk.
    pub fn tip_bond(&self, payouts_total: u64) -> u64 {
        self.asserter_bond_lamports.max(payouts_total)
    }

    /// Whether `vk_digest` is a leaf of [`Self::admitted_lane_vk_root`] at `index` along `path`.
    pub fn admits_lane_vk(&self, vk_digest: &[u8; 32], index: u8, path: &[[u8; 32]; ADMITTED_VK_DEPTH]) -> bool {
        !is_zero(vk_digest)
            && ct_eq(&admitted_vk_root_from_path(&admitted_vk_leaf(vk_digest), index, path), &self.admitted_lane_vk_root)
    }

    pub fn to_bytes(&self) -> [u8; Self::LEN] {
        let mut o = [0u8; Self::LEN];
        o[0..32].copy_from_slice(&self.spine_id);
        o[32..40].copy_from_slice(&self.agent_bushel_id.to_le_bytes());
        o[40..48].copy_from_slice(&self.agent_instance_id.to_le_bytes());
        o[48..80].copy_from_slice(&self.verifier_program);
        o[80..112].copy_from_slice(&self.outbox_vk_digest);
        o[112..120].copy_from_slice(&self.challenge_window_slots.to_le_bytes());
        o[120..128].copy_from_slice(&self.asserter_bond_lamports.to_le_bytes());
        o[128..136].copy_from_slice(&self.challenger_bond_lamports.to_le_bytes());
        o[136..168].copy_from_slice(&self.genesis_tip_root);
        o[168..200].copy_from_slice(&self.admitted_lane_vk_root);
        o[200..232].copy_from_slice(&self.genesis_agent_state_root);
        o[232] = self.outbox_rail;
        o
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        if b.len() != Self::LEN {
            return None;
        }
        Some(Self {
            spine_id: rd32(b, 0),
            agent_bushel_id: rd64(b, 32),
            agent_instance_id: rd64(b, 40),
            verifier_program: rd32(b, 48),
            outbox_vk_digest: rd32(b, 80),
            challenge_window_slots: rd64(b, 112),
            asserter_bond_lamports: rd64(b, 120),
            challenger_bond_lamports: rd64(b, 128),
            genesis_tip_root: rd32(b, 136),
            admitted_lane_vk_root: rd32(b, 168),
            genesis_agent_state_root: rd32(b, 200),
            outbox_rail: b[232],
        })
    }

    /// The vault address's last seed: `keccak(RULES_DOMAIN || rules)`.
    pub fn digest(&self) -> [u8; 32] {
        keccak_cat(&[RULES_DOMAIN, &self.to_bytes()])
    }
}

/// `INIT_ZK_SPINE_VAULT` body: the rules, then lamports the creator deposits.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct InitSpineVaultArgs {
    pub rules: SpineVaultRules,
    pub initial_deposit: u64,
}

impl InitSpineVaultArgs {
    pub const BODY_LEN: usize = SpineVaultRules::LEN + 8;

    pub fn encode(&self) -> [u8; 1 + Self::BODY_LEN] {
        let mut o = [0u8; 1 + Self::BODY_LEN];
        o[0] = ix::INIT_ZK_SPINE_VAULT;
        o[1..1 + SpineVaultRules::LEN].copy_from_slice(&self.rules.to_bytes());
        o[1 + SpineVaultRules::LEN..].copy_from_slice(&self.initial_deposit.to_le_bytes());
        o
    }

    pub fn decode(body: &[u8]) -> Option<Self> {
        if body.len() != Self::BODY_LEN {
            return None;
        }
        Some(Self {
            rules: SpineVaultRules::from_bytes(&body[..SpineVaultRules::LEN])?,
            initial_deposit: rd64(body, SpineVaultRules::LEN),
        })
    }
}

/// The `DRGSPV01` vault account.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ZkSpineVault {
    pub rules: SpineVaultRules,
    pub finalized_height: u64,
    pub finalized_tip_root: [u8; 32],
    pub finalized_outbox_root: [u8; 32],
    /// The nullifier-tree state ([`nft_state_digest`]) after the finalized block.
    pub finalized_nft_root: [u8; 32],
    /// The agent state after the finalized block (the rules' genesis state at height `0`).
    pub finalized_agent_state_root: [u8; 32],
    /// Payouts in the finalized outbox (`finalized_outbox_root` holds leaves `0..count`).
    pub finalized_outbox_count: u64,
    /// The last [`SPINE_OUTBOX_RING`] finalized outbox roots, newest at
    /// `finalized_height % SPINE_OUTBOX_RING`.
    pub outbox_ring: [[u8; 32]; SPINE_OUTBOX_RING],
    /// Sequence number of the next tip; tips are numbered from `1`.
    pub next_tip_seq: u64,
    /// Sequence number of the pending tip, `0` if none.
    pub pending_tip_seq: u64,
    /// Finalized payouts not yet paid.
    pub outbox_liability: u64,
    pub total_paid_out: u64,
    pub total_slashed_in: u64,
    pub bump: u8,
}

impl ZkSpineVault {
    pub const LEN: usize =
        8 + SpineVaultRules::LEN + 8 + 32 * 4 + 8 + 32 * SPINE_OUTBOX_RING + 8 * 5 + 1;

    /// A fresh vault at height `0`: the genesis tip and agent state, the empty outbox of its
    /// rail, the genesis nullifier tree. `None` for an unknown rail.
    pub fn genesis(rules: SpineVaultRules, bump: u8) -> Option<Self> {
        Some(Self {
            rules,
            finalized_height: 0,
            finalized_tip_root: rules.genesis_tip_root,
            finalized_outbox_root: empty_outbox_root(rules.outbox_rail)?,
            finalized_nft_root: nft_genesis_state(),
            finalized_agent_state_root: rules.genesis_agent_state_root,
            finalized_outbox_count: 0,
            outbox_ring: [[0u8; 32]; SPINE_OUTBOX_RING],
            next_tip_seq: 1,
            pending_tip_seq: 0,
            outbox_liability: 0,
            total_paid_out: 0,
            total_slashed_in: 0,
            bump,
        })
    }

    /// The outbox state ([`outbox_state_digest`]) after the finalized block.
    pub fn finalized_outbox_state(&self) -> [u8; 32] {
        outbox_state_digest(&self.finalized_outbox_root, self.finalized_outbox_count)
    }

    pub fn pack(&self, dst: &mut [u8]) -> Option<()> {
        let d = dst.get_mut(..Self::LEN)?;
        d[..8].copy_from_slice(&SPINE_VAULT_DISC);
        let mut at = 8;
        d[at..at + SpineVaultRules::LEN].copy_from_slice(&self.rules.to_bytes());
        at += SpineVaultRules::LEN;
        d[at..at + 8].copy_from_slice(&self.finalized_height.to_le_bytes());
        at += 8;
        for r in [
            &self.finalized_tip_root,
            &self.finalized_outbox_root,
            &self.finalized_nft_root,
            &self.finalized_agent_state_root,
        ] {
            d[at..at + 32].copy_from_slice(r);
            at += 32;
        }
        d[at..at + 8].copy_from_slice(&self.finalized_outbox_count.to_le_bytes());
        at += 8;
        for r in &self.outbox_ring {
            d[at..at + 32].copy_from_slice(r);
            at += 32;
        }
        for v in [
            self.next_tip_seq,
            self.pending_tip_seq,
            self.outbox_liability,
            self.total_paid_out,
            self.total_slashed_in,
        ] {
            d[at..at + 8].copy_from_slice(&v.to_le_bytes());
            at += 8;
        }
        d[at] = self.bump;
        Some(())
    }

    pub fn unpack(src: &[u8]) -> Option<Self> {
        if src.len() != Self::LEN || src[..8] != SPINE_VAULT_DISC {
            return None;
        }
        let rules = SpineVaultRules::from_bytes(&src[8..8 + SpineVaultRules::LEN])?;
        let mut at = 8 + SpineVaultRules::LEN;
        let finalized_height = rd64(src, at);
        at += 8;
        let finalized_tip_root = rd32(src, at);
        let finalized_outbox_root = rd32(src, at + 32);
        let finalized_nft_root = rd32(src, at + 64);
        let finalized_agent_state_root = rd32(src, at + 96);
        let finalized_outbox_count = rd64(src, at + 128);
        at += 136;
        let mut outbox_ring = [[0u8; 32]; SPINE_OUTBOX_RING];
        for r in outbox_ring.iter_mut() {
            *r = rd32(src, at);
            at += 32;
        }
        let v = |k: usize| rd64(src, at + 8 * k);
        Some(Self {
            rules,
            finalized_height,
            finalized_tip_root,
            finalized_outbox_root,
            finalized_nft_root,
            finalized_agent_state_root,
            finalized_outbox_count,
            outbox_ring,
            next_tip_seq: v(0),
            pending_tip_seq: v(1),
            outbox_liability: v(2),
            total_paid_out: v(3),
            total_slashed_in: v(4),
            bump: src[at + 40],
        })
    }

    /// Whether `root` is one of the finalized outbox roots a payout may name.
    pub fn knows_outbox_root(&self, root: &[u8; 32]) -> bool {
        !is_zero(root) && self.outbox_ring.iter().any(|r| ct_eq(r, root))
    }

    /// Admit a tip at the next height: no tip is pending, it continues the finalized tip and
    /// agent state and moves the agent state, its outbox holds no fewer payouts than the
    /// finalized one and no more than the rail's tree, and the vault's spendable lamports cover
    /// its payouts on top of the liability already finalized.
    ///
    /// A tip must move the agent state, so it carries at least one keyed lane, and that lane's
    /// answer to fault 3 is a proof under an admitted key of the agent's own step: the agent
    /// authenticates every tip. Without this, anyone could hold the single pending slot forever
    /// with empty tips that finalize unslashed and return their bond.
    ///
    /// Everything else a tip claims (that its lanes chain the agent state, that each lane's proof
    /// is under an admitted key for the lane's own statement, that its outbox is the finalized one
    /// with exactly its lanes' payouts appended) is checked by the faults it can be challenged on.
    pub fn admit_tip(&self, fields: &SpineTipFields, spendable: u64) -> Result<(), SpineError> {
        let next = self.finalized_height.checked_add(1).ok_or(SpineError::Overflow)?;
        let capacity = outbox_capacity(self.rules.outbox_rail).ok_or(SpineError::InvalidAccount)?;
        if is_zero(&fields.tip_root)
            || is_zero(&fields.prev_tip_root)
            || is_zero(&fields.outbox_root)
            || is_zero(&fields.nft_root)
            || is_zero(&fields.agent_state_root)
        {
            return Err(SpineError::ZeroSentinel);
        }
        if self.pending_tip_seq != 0
            || fields.height != next
            || !ct_eq(&fields.prev_tip_root, &self.finalized_tip_root)
            || !ct_eq(&fields.prev_agent_state_root, &self.finalized_agent_state_root)
            || ct_eq(&fields.agent_state_root, &fields.prev_agent_state_root)
            || fields.outbox_count < self.finalized_outbox_count
            || fields.outbox_count > capacity
        {
            return Err(SpineError::InvalidTip);
        }
        let owed = self
            .outbox_liability
            .checked_add(fields.payouts_total)
            .ok_or(SpineError::Overflow)?;
        if owed > spendable {
            return Err(SpineError::InvalidTip);
        }
        // Per-domain containment (`H3`): every paying tip (optimistic OR verified) MUST name a
        // non-zero `source_domain_id` whose `DomainBalanceSheet` is debited at finalization.
        if fields.payouts_total > 0 && fields.source_domain_id == 0 {
            return Err(SpineError::DomainCapExceeded);
        }
        Ok(())
    }

    /// Immediately finalize a cryptographically validity-proven tip (`OP_SETTLE_SPINE_TIP_VERIFIED`)
    /// with `0` challenge window, `0` asserter bond, and `0` pending tip PDA.
    pub fn finalize_verified(&mut self, fields: &SpineTipFields, spendable: u64) -> Result<(), SpineError> {
        self.admit_tip(fields, spendable)?;
        if !fields.root_matches() {
            return Err(SpineError::InvalidTip);
        }
        self.finalized_height = fields.height;
        self.finalized_tip_root = fields.tip_root;
        self.finalized_outbox_root = fields.outbox_root;
        self.finalized_nft_root = fields.nft_root;
        self.finalized_agent_state_root = fields.agent_state_root;
        self.finalized_outbox_count = fields.outbox_count;
        self.outbox_ring[(fields.height % SPINE_OUTBOX_RING as u64) as usize] = fields.outbox_root;
        self.outbox_liability = self
            .outbox_liability
            .checked_add(fields.payouts_total)
            .ok_or(SpineError::Overflow)?;
        self.next_tip_seq = self.next_tip_seq.checked_add(1).ok_or(SpineError::Overflow)?;
        Ok(())
    }

    /// Promote the pending tip `tip`.
    pub fn finalize(&mut self, tip: &SpineTipAssertion) -> Result<(), SpineError> {
        if self.pending_tip_seq != tip.seq || tip.height != self.finalized_height + 1 {
            return Err(SpineError::InvalidTip);
        }
        self.finalized_height = tip.height;
        self.finalized_tip_root = tip.fields.tip_root;
        self.finalized_outbox_root = tip.fields.outbox_root;
        self.finalized_nft_root = tip.fields.nft_root;
        self.finalized_agent_state_root = tip.fields.agent_state_root;
        self.finalized_outbox_count = tip.fields.outbox_count;
        self.outbox_ring[(tip.height % SPINE_OUTBOX_RING as u64) as usize] = tip.fields.outbox_root;
        self.outbox_liability = self
            .outbox_liability
            .checked_add(tip.fields.payouts_total)
            .ok_or(SpineError::Overflow)?;
        self.pending_tip_seq = 0;
        Ok(())
    }

    /// Book a payout of `amount` against the finalized liability.
    pub fn book_payout(&mut self, amount: u64) -> Result<(), SpineError> {
        self.outbox_liability =
            self.outbox_liability.checked_sub(amount).ok_or(SpineError::LiabilityExceeded)?;
        self.total_paid_out = self.total_paid_out.checked_add(amount).ok_or(SpineError::Overflow)?;
        Ok(())
    }
}

// =================================================================================================
// Tips
// =================================================================================================

/// What an asserter posts. `prev_tip_root` is the vault's finalized tip root and `height` the
/// next height; `tip_root` must be [`spine_tip_root`] of the rest.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SpineTipFields {
    pub height: u64,
    pub prev_tip_root: [u8; 32],
    pub tip_root: [u8; 32],
    pub outbox_root: [u8; 32],
    pub nft_root: [u8; 32],
    pub receipts_commitment: [u8; 32],
    pub lane_vk_commitment: [u8; 32],
    /// The vault's finalized agent state, which lane `0` moves from.
    pub prev_agent_state_root: [u8; 32],
    /// The agent state after the block: the seal's.
    pub agent_state_root: [u8; 32],
    pub payouts_total: u64,
    /// Payouts `outbox_root` holds: the finalized count plus one per paying lane.
    pub outbox_count: u64,
    /// Originating external domain whose [`DomainBalanceSheet`] backs `payouts_total` (`H3`).
    /// Must be non-zero whenever `payouts_total > 0`.
    pub source_domain_id: u64,
}

impl SpineTipFields {
    pub const LEN: usize = 8 + 32 * 8 + 8 + 8 + 8;

    pub fn to_bytes(&self) -> [u8; Self::LEN] {
        let mut o = [0u8; Self::LEN];
        o[0..8].copy_from_slice(&self.height.to_le_bytes());
        for (k, r) in [
            &self.prev_tip_root,
            &self.tip_root,
            &self.outbox_root,
            &self.nft_root,
            &self.receipts_commitment,
            &self.lane_vk_commitment,
            &self.prev_agent_state_root,
            &self.agent_state_root,
        ]
        .into_iter()
        .enumerate()
        {
            o[8 + 32 * k..40 + 32 * k].copy_from_slice(r);
        }
        o[264..272].copy_from_slice(&self.payouts_total.to_le_bytes());
        o[272..280].copy_from_slice(&self.outbox_count.to_le_bytes());
        o[280..288].copy_from_slice(&self.source_domain_id.to_le_bytes());
        o
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        if b.len() != Self::LEN {
            return None;
        }
        Some(Self {
            height: rd64(b, 0),
            prev_tip_root: rd32(b, 8),
            tip_root: rd32(b, 40),
            outbox_root: rd32(b, 72),
            nft_root: rd32(b, 104),
            receipts_commitment: rd32(b, 136),
            lane_vk_commitment: rd32(b, 168),
            prev_agent_state_root: rd32(b, 200),
            agent_state_root: rd32(b, 232),
            payouts_total: rd64(b, 264),
            outbox_count: rd64(b, 272),
            source_domain_id: rd64(b, 280),
        })
    }

    /// Whether `tip_root` is the hash of the other fields.
    pub fn root_matches(&self) -> bool {
        ct_eq(
            &self.tip_root,
            &spine_tip_root(self),
        )
    }

    /// The outbox state ([`outbox_state_digest`]) the seal must end on.
    pub fn outbox_state(&self) -> [u8; 32] {
        outbox_state_digest(&self.outbox_root, self.outbox_count)
    }
}

/// `keccak(TIP_DOMAIN || height || every field but tip_root, in encoding order)`.
pub fn spine_tip_root(f: &SpineTipFields) -> [u8; 32] {
    keccak_cat(&[
        TIP_DOMAIN,
        &f.prev_tip_root,
        &f.height.to_le_bytes(),
        &f.receipts_commitment,
        &f.lane_vk_commitment,
        &f.outbox_root,
        &f.nft_root,
        &f.prev_agent_state_root,
        &f.agent_state_root,
        &f.payouts_total.to_le_bytes(),
        &f.outbox_count.to_le_bytes(),
        &f.source_domain_id.to_le_bytes(),
    ])
}

/// `ASSERT_SPINE_TIP` body: the tip's fields (`prev_tip_root` is taken from the vault and the
/// encoded one must equal it).
pub fn encode_assert_tip(fields: &SpineTipFields) -> [u8; 1 + SpineTipFields::LEN] {
    let mut o = [0u8; 1 + SpineTipFields::LEN];
    o[0] = ix::ASSERT_SPINE_TIP;
    o[1..].copy_from_slice(&fields.to_bytes());
    o
}

/// Tip lifecycle.
pub mod tip_status {
    pub const PENDING: u8 = 0;
    /// Slashed: never finalizes; a remaining challenge closes with its rent refunded and its
    /// bond forfeited to the vault, so a mass challenge on the last slot is not a free bet.
    pub const CANCELLED: u8 = 1;
}

/// The `DRGSPT04` pending tip `[SEED_SPINE_TIP, vault, seq_le8]`.
///
/// Challenges of distinct faults are distinct accounts and each is counted in `open_challenges`;
/// answering, slashing or closing one settles that one alone, and the tip finalizes only once
/// none is open. Every answer moves `challenge_deadline_slot` to at least a full window after
/// the answer ([`Self::extend_after_answer`]), so what an answer reveals (a staged lane, a gap
/// witness, a consumed proof) can itself be challenged before the tip finalizes. Each extension
/// costs the challenger whose fault was answered its bond, paid to the asserter.
///
/// An answered fault stays answered: its bit in `answered_faults` refuses a second challenge of
/// it, so each fault costs the asserter at most one answer (all of which it can stage before it
/// asserts) and no pair of accounts can pin a tip by re-opening a filler. Extensions stop at
/// `asserted_slot + SPINE_MAX_DEADLINE_WINDOWS * window`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SpineTipAssertion {
    pub vault: [u8; 32],
    pub seq: u64,
    pub asserter: [u8; 32],
    pub height: u64,
    pub fields: SpineTipFields,
    pub asserted_slot: u64,
    /// The last slot a challenge may be opened in: `asserted_slot + challenge_window_slots`,
    /// raised by every answer.
    pub challenge_deadline_slot: u64,
    /// Lamports of asserter bond the account holds above its rent.
    pub bond_lamports: u64,
    pub open_challenges: u32,
    /// Bit [`FaultKind::bit`] is set once that fault was answered.
    pub answered_faults: [u8; SPINE_FAULT_CODES / 8],
    pub status: u8,
    pub bump: u8,
}

impl SpineTipAssertion {
    pub const LEN: usize =
        8 + 32 + 8 + 32 + 8 + SpineTipFields::LEN + 8 + 8 + 8 + 4 + SPINE_FAULT_CODES / 8 + 1 + 1;

    pub fn pack(&self, dst: &mut [u8]) -> Option<()> {
        let d = dst.get_mut(..Self::LEN)?;
        d[..8].copy_from_slice(&SPINE_TIP_DISC);
        d[8..40].copy_from_slice(&self.vault);
        d[40..48].copy_from_slice(&self.seq.to_le_bytes());
        d[48..80].copy_from_slice(&self.asserter);
        d[80..88].copy_from_slice(&self.height.to_le_bytes());
        let f = 88 + SpineTipFields::LEN;
        d[88..f].copy_from_slice(&self.fields.to_bytes());
        d[f..f + 8].copy_from_slice(&self.asserted_slot.to_le_bytes());
        d[f + 8..f + 16].copy_from_slice(&self.challenge_deadline_slot.to_le_bytes());
        d[f + 16..f + 24].copy_from_slice(&self.bond_lamports.to_le_bytes());
        d[f + 24..f + 28].copy_from_slice(&self.open_challenges.to_le_bytes());
        d[f + 28..f + 52].copy_from_slice(&self.answered_faults);
        d[f + 52] = self.status;
        d[f + 53] = self.bump;
        Some(())
    }

    pub fn unpack(src: &[u8]) -> Option<Self> {
        if src.len() != Self::LEN || src[..8] != SPINE_TIP_DISC {
            return None;
        }
        let f = 88 + SpineTipFields::LEN;
        let t = Self {
            vault: rd32(src, 8),
            seq: rd64(src, 40),
            asserter: rd32(src, 48),
            height: rd64(src, 80),
            fields: SpineTipFields::from_bytes(&src[88..f])?,
            asserted_slot: rd64(src, f),
            challenge_deadline_slot: rd64(src, f + 8),
            bond_lamports: rd64(src, f + 16),
            open_challenges: rd32u(src, f + 24),
            answered_faults: src[f + 28..f + 52].try_into().ok()?,
            status: src[f + 52],
            bump: src[f + 53],
        };
        (t.status <= tip_status::CANCELLED && t.fields.height == t.height).then_some(t)
    }

    /// The `challenge_deadline_slot` of a tip asserted at `asserted_slot`.
    pub fn first_deadline(rules: &SpineVaultRules, asserted_slot: u64) -> Option<u64> {
        asserted_slot.checked_add(rules.challenge_window_slots)
    }

    /// The latest `challenge_deadline_slot` answers may reach:
    /// `asserted_slot + SPINE_MAX_DEADLINE_WINDOWS * window`.
    pub fn deadline_cap(&self, rules: &SpineVaultRules) -> Result<u64, SpineError> {
        rules
            .challenge_window_slots
            .checked_mul(SPINE_MAX_DEADLINE_WINDOWS)
            .and_then(|w| self.asserted_slot.checked_add(w))
            .ok_or(SpineError::Overflow)
    }

    /// An answer landed at `now`: a challenge may be opened for a full window after it, up to
    /// [`Self::deadline_cap`].
    pub fn extend_after_answer(&mut self, rules: &SpineVaultRules, now: u64) -> Result<(), SpineError> {
        let reopen_until = now.checked_add(rules.challenge_window_slots).ok_or(SpineError::Overflow)?;
        let cap = self.deadline_cap(rules)?;
        self.challenge_deadline_slot = self.challenge_deadline_slot.max(reopen_until.min(cap));
        Ok(())
    }

    /// Whether `fault` was already answered on this tip.
    pub fn fault_answered(&self, fault: FaultKind) -> bool {
        let b = fault.bit();
        self.answered_faults[b / 8] & (1 << (b % 8)) != 0
    }

    /// Record that `fault` was answered.
    pub fn mark_answered(&mut self, fault: FaultKind) {
        let b = fault.bit();
        self.answered_faults[b / 8] |= 1 << (b % 8);
    }

    /// Whether a challenge of `fault` may be opened at `now`: the tip pending, inside its
    /// challenge deadline, and the fault not answered before.
    pub fn challengeable(&self, fault: FaultKind, now: u64) -> Result<(), SpineError> {
        if self.status != tip_status::PENDING {
            return Err(SpineError::InvalidTip);
        }
        if now > self.challenge_deadline_slot {
            return Err(SpineError::Window);
        }
        if self.fault_answered(fault) {
            return Err(SpineError::InvalidFault);
        }
        Ok(())
    }

    /// Whether the tip may be finalized at `now`: pending, no challenge open, and its challenge
    /// deadline passed.
    pub fn finalizable(&self, now: u64) -> Result<(), SpineError> {
        if self.status != tip_status::PENDING {
            return Err(SpineError::InvalidTip);
        }
        if self.open_challenges != 0 || now <= self.challenge_deadline_slot {
            return Err(SpineError::Window);
        }
        Ok(())
    }
}

/// The finder and vault shares of a slashed bond: `10%` and the rest.
pub fn spine_slash_split(bond: u64) -> (u64, u64) {
    let finder = ((bond as u128 * SPINE_FINDER_BPS as u128) / crate::protocol::BPS_DENOM as u128) as u64;
    (finder, bond - finder)
}

// =================================================================================================
// Faults and challenges
// =================================================================================================

/// The fault a challenge names.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FaultKind {
    /// The lanes do not reproduce `receipts_commitment`, `lane_vk_commitment` and
    /// `payouts_total`, do not chain the agent state from `prev_agent_state_root`, or break the
    /// filler or seal rules.
    ReceiptHeaderFold,
    /// Step `step_idx` (`0..64`) of the nullifier chain is not a sorted-gap insertion.
    NullifierGapInsertion { step_idx: u8 },
    /// Lane `lane_idx` (`0..63`) has no verified object proof under an admitted key for its
    /// own statement ([`lane_statements_root`]).
    ObjectLaneProof { lane_idx: u8 },
    /// Step `step_idx` (`0..64`) of the outbox chain is not the append of lane `step_idx`'s
    /// payout to the previous lane's outbox (or, for a lane that pays nothing, a no-op).
    OutboxAppend { step_idx: u8 },
}

impl FaultKind {
    pub const HEADER_FOLD: u8 = 1;
    pub const NFT_GAP: u8 = 2;
    pub const OBJECT_LANE: u8 = 3;
    pub const OUTBOX_APPEND: u8 = 4;

    /// The fault's bit in [`SpineTipAssertion::answered_faults`] (`0..SPINE_FAULT_CODES`).
    pub fn bit(&self) -> usize {
        match *self {
            Self::ReceiptHeaderFold => 0,
            Self::NullifierGapInsertion { step_idx } => 1 + step_idx as usize,
            Self::ObjectLaneProof { lane_idx } => 1 + SPINE_LANES + lane_idx as usize,
            Self::OutboxAppend { step_idx } => SPINE_LANES + SPINE_SEAL_LANE + 1 + step_idx as usize,
        }
    }

    /// `(kind, index)`, the challenge account's last seed.
    pub fn code(&self) -> [u8; 2] {
        match *self {
            Self::ReceiptHeaderFold => [Self::HEADER_FOLD, 0],
            Self::NullifierGapInsertion { step_idx } => [Self::NFT_GAP, step_idx],
            Self::ObjectLaneProof { lane_idx } => [Self::OBJECT_LANE, lane_idx],
            Self::OutboxAppend { step_idx } => [Self::OUTBOX_APPEND, step_idx],
        }
    }

    pub fn from_code(code: [u8; 2]) -> Option<Self> {
        match code {
            [Self::HEADER_FOLD, 0] => Some(Self::ReceiptHeaderFold),
            [Self::NFT_GAP, i] if (i as usize) < SPINE_LANES => {
                Some(Self::NullifierGapInsertion { step_idx: i })
            }
            [Self::OBJECT_LANE, i] if (i as usize) < SPINE_SEAL_LANE => {
                Some(Self::ObjectLaneProof { lane_idx: i })
            }
            [Self::OUTBOX_APPEND, i] if (i as usize) < SPINE_LANES => Some(Self::OutboxAppend { step_idx: i }),
            _ => None,
        }
    }
}

/// The `DRGSPC01` challenge `[SEED_SPINE_CHALLENGE, tip, fault.code()]`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SpineChallenge {
    pub tip: [u8; 32],
    pub challenger: [u8; 32],
    pub fault: FaultKind,
    pub opened_slot: u64,
    pub respond_deadline_slot: u64,
    /// Lamports of challenger bond the account holds above its rent.
    pub bond_lamports: u64,
    pub bump: u8,
}

impl SpineChallenge {
    pub const LEN: usize = 8 + 32 + 32 + 2 + 8 + 8 + 8 + 1;

    pub fn pack(&self, dst: &mut [u8]) -> Option<()> {
        let d = dst.get_mut(..Self::LEN)?;
        d[..8].copy_from_slice(&SPINE_CHALLENGE_DISC);
        d[8..40].copy_from_slice(&self.tip);
        d[40..72].copy_from_slice(&self.challenger);
        d[72..74].copy_from_slice(&self.fault.code());
        d[74..82].copy_from_slice(&self.opened_slot.to_le_bytes());
        d[82..90].copy_from_slice(&self.respond_deadline_slot.to_le_bytes());
        d[90..98].copy_from_slice(&self.bond_lamports.to_le_bytes());
        d[98] = self.bump;
        Some(())
    }

    pub fn unpack(src: &[u8]) -> Option<Self> {
        if src.len() != Self::LEN || src[..8] != SPINE_CHALLENGE_DISC {
            return None;
        }
        Some(Self {
            tip: rd32(src, 8),
            challenger: rd32(src, 40),
            fault: FaultKind::from_code([src[72], src[73]])?,
            opened_slot: rd64(src, 74),
            respond_deadline_slot: rd64(src, 82),
            bond_lamports: rd64(src, 90),
            bump: src[98],
        })
    }
}

/// `CHALLENGE_SPINE_TIP` body: `fault.code()`.
pub fn encode_challenge(fault: FaultKind) -> [u8; 3] {
    let c = fault.code();
    [ix::CHALLENGE_SPINE_TIP, c[0], c[1]]
}

// =================================================================================================
// Lanes
// =================================================================================================

/// One lane of a block.
///
/// Three chains run through the lanes, each from the vault's finalized value to the seal's: the
/// agent state (`prev_agent_state` to `post_agent_state`, checked by fault 1), the nullifier tree
/// (`post_nft_state`, fault 2) and the outbox (`post_outbox_state`, fault 4). A keyed lane's
/// object proof (fault 3) is for [`lane_statements_root`] of the lane itself, so the agent step,
/// the payout and its commitment, and the nullifier are what the agent's admitted circuit proved.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct SpineLane {
    /// Verifying-key digest of the lane's object proof; zero for a filler and for the seal.
    pub vk_digest: [u8; 32],
    /// Nullifier the lane inserts, zero for none.
    pub nullifier: [u8; 32],
    /// Nullifier-tree state after this lane; the seal's is the block's `nft_root`.
    pub post_nft_state: [u8; 32],
    /// Agent state before this lane: the previous lane's `post_agent_state` (the tip's
    /// `prev_agent_state_root` for lane `0`).
    pub prev_agent_state: [u8; 32],
    /// Agent state after this lane; equal to `prev_agent_state` for a filler and the seal, and
    /// the seal's is the tip's `agent_state_root`.
    pub post_agent_state: [u8; 32],
    /// [`payout_commitment`] of the lane's payout; zero exactly when `payout_lamports` is zero.
    pub payout_commitment: [u8; 32],
    /// Outbox state ([`outbox_state_digest`]) after this lane; the seal's is the tip's.
    pub post_outbox_state: [u8; 32],
    /// Lamports the lane adds to the outbox; zero for a filler and for the seal.
    pub payout_lamports: u64,
}

impl SpineLane {
    pub const LEN: usize = 32 * 7 + 8;
    /// A lane and its Merkle path.
    pub const OPENING_LEN: usize = Self::LEN + 32 * SPINE_LANE_DEPTH;

    pub fn to_bytes(&self) -> [u8; Self::LEN] {
        let mut o = [0u8; Self::LEN];
        for (k, r) in [
            &self.vk_digest,
            &self.nullifier,
            &self.post_nft_state,
            &self.prev_agent_state,
            &self.post_agent_state,
            &self.payout_commitment,
            &self.post_outbox_state,
        ]
        .into_iter()
        .enumerate()
        {
            o[32 * k..32 * (k + 1)].copy_from_slice(r);
        }
        o[224..232].copy_from_slice(&self.payout_lamports.to_le_bytes());
        o
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        if b.len() != Self::LEN {
            return None;
        }
        Some(Self {
            vk_digest: rd32(b, 0),
            nullifier: rd32(b, 32),
            post_nft_state: rd32(b, 64),
            prev_agent_state: rd32(b, 96),
            post_agent_state: rd32(b, 128),
            payout_commitment: rd32(b, 160),
            post_outbox_state: rd32(b, 192),
            payout_lamports: rd64(b, 224),
        })
    }

    /// `keccak(LANE_DOMAIN || lane_idx || lane)`.
    pub fn leaf(&self, lane_idx: u8) -> [u8; 32] {
        keccak_cat(&[LANE_DOMAIN, &[lane_idx], &self.to_bytes()])
    }

    /// A payout and its commitment come together: both zero or both set.
    fn payout_shape_ok(&self) -> bool {
        (self.payout_lamports == 0) == is_zero(&self.payout_commitment)
    }

    /// The object-lane rule: a lane without a key (a filler) pays nothing, inserts no nullifier
    /// and leaves the agent state alone; a lane with a key has a payout exactly when it has a
    /// commitment. A filler's nullifier would be inserted with no proof behind it, so a tip could
    /// squat nullifiers that real payouts later need.
    pub fn filler_ok(&self) -> bool {
        self.payout_shape_ok()
            && (!is_zero(&self.vk_digest)
                || (self.payout_lamports == 0
                    && is_zero(&self.nullifier)
                    && ct_eq(&self.prev_agent_state, &self.post_agent_state)))
    }

    /// The seal rule: no key, no payout, no agent step, un-squattable seal nullifier (strictly
    /// zero OR [`deterministic_seal_nullifier`]`(&tip.prev_tip_root, tip.height)` — forbidding
    /// arbitrary unproved nullifier squatting, `H4`), and it ends all three chains where the tip
    /// says they end.
    pub fn seal_ok(&self, tip: &SpineTipFields) -> bool {
        is_zero(&self.vk_digest)
            && seal_nullifier_ok(&self.nullifier, &tip.prev_tip_root, tip.height)
            && self.payout_lamports == 0
            && is_zero(&self.payout_commitment)
            && ct_eq(&self.prev_agent_state, &self.post_agent_state)
            && ct_eq(&self.post_agent_state, &tip.agent_state_root)
            && ct_eq(&self.post_nft_state, &tip.nft_root)
            && ct_eq(&self.post_outbox_state, &tip.outbox_state())
    }
}

fn lane_node(l: &[u8; 32], r: &[u8; 32]) -> [u8; 32] {
    keccak_cat(&[LANE_NODE_DOMAIN, l, r])
}

/// The lane Merkle root a leaf at `lane_idx` reaches along `path` (leaf to root).
pub fn lane_root_from_path(leaf: &[u8; 32], lane_idx: u8, path: &[[u8; 32]; SPINE_LANE_DEPTH]) -> [u8; 32] {
    let mut cur = *leaf;
    let mut idx = lane_idx as usize;
    for sib in path {
        cur = if idx & 1 == 0 { lane_node(&cur, sib) } else { lane_node(sib, &cur) };
        idx >>= 1;
    }
    cur
}

/// A lane with its Merkle path under `lane_vk_commitment`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LaneOpening {
    pub lane: SpineLane,
    pub path: [[u8; 32]; SPINE_LANE_DEPTH],
}

impl LaneOpening {
    pub fn to_bytes(&self) -> [u8; SpineLane::OPENING_LEN] {
        let mut o = [0u8; SpineLane::OPENING_LEN];
        o[..SpineLane::LEN].copy_from_slice(&self.lane.to_bytes());
        for (k, s) in self.path.iter().enumerate() {
            o[SpineLane::LEN + 32 * k..SpineLane::LEN + 32 * (k + 1)].copy_from_slice(s);
        }
        o
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        if b.len() != SpineLane::OPENING_LEN {
            return None;
        }
        let mut path = [[0u8; 32]; SPINE_LANE_DEPTH];
        for (k, s) in path.iter_mut().enumerate() {
            *s = rd32(b, SpineLane::LEN + 32 * k);
        }
        Some(Self { lane: SpineLane::from_bytes(&b[..SpineLane::LEN])?, path })
    }

    /// Whether this opens lane `lane_idx` under `commitment`.
    pub fn opens(&self, lane_idx: u8, commitment: &[u8; 32]) -> bool {
        ct_eq(&lane_root_from_path(&self.lane.leaf(lane_idx), lane_idx, &self.path), commitment)
    }
}

/// The answer to [`FaultKind::ObjectLaneProof`]: the lane's opening and, for a keyed lane, the
/// path of its key in the vault's admitted-key tree (ignored for a filler).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ObjectLaneAnswer {
    pub opening: LaneOpening,
    pub admit_index: u8,
    pub admit_path: [[u8; 32]; ADMITTED_VK_DEPTH],
}

impl ObjectLaneAnswer {
    pub const LEN: usize = SpineLane::OPENING_LEN + 1 + 32 * ADMITTED_VK_DEPTH;

    pub fn to_bytes(&self) -> [u8; Self::LEN] {
        let mut o = [0u8; Self::LEN];
        o[..SpineLane::OPENING_LEN].copy_from_slice(&self.opening.to_bytes());
        o[SpineLane::OPENING_LEN] = self.admit_index;
        for (k, s) in self.admit_path.iter().enumerate() {
            let at = SpineLane::OPENING_LEN + 1 + 32 * k;
            o[at..at + 32].copy_from_slice(s);
        }
        o
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        if b.len() != Self::LEN {
            return None;
        }
        let mut admit_path = [[0u8; 32]; ADMITTED_VK_DEPTH];
        for (k, s) in admit_path.iter_mut().enumerate() {
            *s = rd32(b, SpineLane::OPENING_LEN + 1 + 32 * k);
        }
        Some(Self {
            opening: LaneOpening::from_bytes(&b[..SpineLane::OPENING_LEN])?,
            admit_index: b[SpineLane::OPENING_LEN],
            admit_path,
        })
    }
}

/// `RESPOND_SPINE_OBJECT_ZK` body: the [`ObjectLaneAnswer`].
pub fn encode_respond_object(answer: &ObjectLaneAnswer) -> [u8; 1 + ObjectLaneAnswer::LEN] {
    let mut o = [0u8; 1 + ObjectLaneAnswer::LEN];
    o[0] = ix::RESPOND_SPINE_OBJECT_ZK;
    o[1..].copy_from_slice(&answer.to_bytes());
    o
}

/// Streams lane leaves into both lane commitments with `O(depth)` state: the fold of
/// `receipts_commitment` and a binary Merkle stack for `lane_vk_commitment`.
#[derive(Clone, Copy, Debug)]
pub struct LaneAccumulator {
    fold: [u8; 32],
    /// `stack[l]` holds a pending left subtree of `2^l` leaves when bit `l` of `count` is set.
    stack: [[u8; 32]; SPINE_LANE_DEPTH],
    count: usize,
}

impl LaneAccumulator {
    pub fn new(prev_tip_root: &[u8; 32]) -> Self {
        Self { fold: *prev_tip_root, stack: [[0u8; 32]; SPINE_LANE_DEPTH], count: 0 }
    }

    /// Absorb the next lane's leaf; `None` past [`SPINE_LANES`].
    pub fn push(&mut self, leaf: &[u8; 32]) -> Option<()> {
        if self.count >= SPINE_LANES {
            return None;
        }
        self.fold = keccak_cat(&[FOLD_DOMAIN, &self.fold, leaf]);
        let mut cur = *leaf;
        let mut level = 0;
        while self.count >> level & 1 == 1 {
            cur = lane_node(&self.stack[level], &cur);
            level += 1;
        }
        if level < SPINE_LANE_DEPTH {
            self.stack[level] = cur;
        } else {
            self.stack[0] = cur; // the root, read by `finish`
        }
        self.count += 1;
        Some(())
    }

    /// `(receipts_commitment, lane_vk_commitment)` once all [`SPINE_LANES`] lanes are in.
    pub fn finish(&self) -> Option<([u8; 32], [u8; 32])> {
        (self.count == SPINE_LANES).then_some((self.fold, self.stack[0]))
    }
}

/// The two lane commitments of `leaves` (lane leaf hashes in lane order) after `prev_tip_root`:
/// `(receipts_commitment, lane_vk_commitment)`.
pub fn lane_commitments(
    prev_tip_root: &[u8; 32],
    leaves: &[[u8; 32]; SPINE_LANES],
) -> ([u8; 32], [u8; 32]) {
    let mut acc = LaneAccumulator::new(prev_tip_root);
    for leaf in leaves {
        acc.push(leaf).expect("64 lanes");
    }
    acc.finish().expect("64 lanes")
}

/// Fault 1 evidence: the [`SPINE_LANES`] lanes in order.
pub const HEADER_FOLD_EVIDENCE_LEN: usize = SPINE_LANES * SpineLane::LEN;

/// Fault 1: `evidence` (the lanes in order) reproduces both lane commitments of `tip`, its
/// lanes obey the filler and seal rules, chain the agent state from `prev_agent_state_root`, and
/// their payouts sum to `payouts_total`.
pub fn verify_header_fold(tip: &SpineTipFields, evidence: &[u8]) -> Result<(), SpineError> {
    if evidence.len() != HEADER_FOLD_EVIDENCE_LEN {
        return Err(SpineError::InvalidResponse);
    }
    let mut acc = LaneAccumulator::new(&tip.prev_tip_root);
    let mut total = 0u64;
    let mut agent = tip.prev_agent_state_root;
    for i in 0..SPINE_LANES {
        let lane = SpineLane::from_bytes(&evidence[i * SpineLane::LEN..(i + 1) * SpineLane::LEN])
            .ok_or(SpineError::InvalidResponse)?;
        let ok = if i == SPINE_SEAL_LANE { lane.seal_ok(tip) } else { lane.filler_ok() };
        if !ok || !ct_eq(&lane.prev_agent_state, &agent) {
            return Err(SpineError::InvalidResponse);
        }
        agent = lane.post_agent_state;
        total = total.checked_add(lane.payout_lamports).ok_or(SpineError::InvalidResponse)?;
        acc.push(&lane.leaf(i as u8)).ok_or(SpineError::InvalidResponse)?;
    }
    let (receipts, lanes) = acc.finish().ok_or(SpineError::InvalidResponse)?;
    if total != tip.payouts_total
        || !ct_eq(&receipts, &tip.receipts_commitment)
        || !ct_eq(&lanes, &tip.lane_vk_commitment)
    {
        return Err(SpineError::InvalidResponse);
    }
    Ok(())
}

/// Fault 3 without a proof: lane `lane_idx` opens under the tip and is a filler, or its key is
/// admitted by the vault's rules. A lane with a key returns `(vk_digest, statements_root)` with
/// the statement derived from the lane itself ([`lane_statements_root`]), which a verified
/// receipt must then match. A key the asserter registered for itself is not admitted, and a
/// proof of any statement but the lane's (another payout, agent step, vault or agent) does not
/// match, so a fabricated lane has no answer.
pub fn object_lane_obligation(
    vault: &[u8; 32],
    rules: &SpineVaultRules,
    tip: &SpineTipFields,
    lane_idx: u8,
    answer: &ObjectLaneAnswer,
) -> Result<Option<([u8; 32], [u8; 32])>, SpineError> {
    let lane = &answer.opening.lane;
    if lane_idx as usize >= SPINE_SEAL_LANE
        || !answer.opening.opens(lane_idx, &tip.lane_vk_commitment)
        || !lane.filler_ok()
    {
        return Err(SpineError::InvalidResponse);
    }
    if is_zero(&lane.vk_digest) {
        return Ok(None);
    }
    if !rules.admits_lane_vk(&lane.vk_digest, answer.admit_index, &answer.admit_path) {
        return Err(SpineError::InvalidResponse);
    }
    Ok(Some((lane.vk_digest, lane_statements_root(vault, rules, lane))))
}

// =================================================================================================
// Outbox chain
// =================================================================================================

/// Fault 4 evidence for a lane that pays nothing: lane `step_idx`'s opening, then lane
/// `step_idx - 1`'s (zeros for step `0`).
pub const OUTBOX_APPEND_EVIDENCE_NOOP_LEN: usize = 2 * SpineLane::OPENING_LEN;
/// The payout fields of a paying lane's fault 4 evidence: `recipient || payout_nonce`.
pub const OUTBOX_PAYOUT_FIELDS_LEN: usize = 64;
/// Fault 4 append witness on [`outbox_rail::POOL_QUAD`]: `pre_root || pre_count_le8 ||` the three
/// siblings of each of the `POOL_QUAD_DEPTH` levels of slot `pre_count`, leaf to root.
pub const POOL_APPEND_WITNESS_LEN: usize = 32 + 8 + crate::pool_spend::POOL_QUAD_DEPTH * 3 * 32;
/// Fault 4 append witness on [`outbox_rail::PREFIX_SPINE_SLBC`]: `pre_root50 || pre_count_le8 ||`
/// the `SPINE_OUTBOX_DEPTH` sibling digests of slot `pre_count`, leaf to root.
pub const SLBC_APPEND_WITNESS_LEN: usize =
    50 + 8 + crate::spine_outbox::SPINE_OUTBOX_DEPTH * 50;

/// Fault 4 evidence length for a paying lane on `rail`.
pub fn outbox_append_evidence_len(rail: u8) -> Option<usize> {
    let w = match rail {
        outbox_rail::POOL_QUAD => POOL_APPEND_WITNESS_LEN,
        outbox_rail::PREFIX_SPINE_SLBC => SLBC_APPEND_WITNESS_LEN,
        _ => return None,
    };
    Some(OUTBOX_APPEND_EVIDENCE_NOOP_LEN + OUTBOX_PAYOUT_FIELDS_LEN + w)
}

/// The pool-rail outbox leaf of a payout ([`OutboxPayoutClaim::note`]'s leaf).
pub fn pool_rail_leaf(vault: &[u8; 32], recipient: &[u8; 32], amount: u64, payout_nonce: &[u8; 32]) -> [u8; 32] {
    OutboxPayoutClaim { vault: *vault, outbox_root: [0u8; 32], recipient: *recipient, amount_lamports: amount, payout_nonce: *payout_nonce }
        .note()
        .leaf
}

/// The quad-tree root a leaf at `index` reaches along `siblings` (three per level, in child
/// order), the position at each level taken from `index` itself.
fn pool_climb(leaf: &[u8; 32], index: u64, siblings: &[u8]) -> [u8; 32] {
    use crate::pool_spend::{quad_node_hash, QuadStep};
    let mut cur = *leaf;
    let mut idx = index;
    for level in siblings.chunks_exact(96) {
        let step = QuadStep {
            position: (idx & 3) as u8,
            siblings: [rd32(level, 0), rd32(level, 32), rd32(level, 64)],
        };
        cur = quad_node_hash(&step.children(&cur));
        idx >>= 2;
    }
    cur
}

/// The binary prefix-spine root a `50 B` leaf at `index` reaches along `siblings`.
fn slbc_climb(leaf: &[u8; 50], index: u64, siblings: &[u8]) -> [u8; 50] {
    use crate::spine_outbox::node_digest;
    let mut cur = *leaf;
    let mut idx = index;
    for sib in siblings.chunks_exact(50) {
        let sib: &[u8; 50] = sib.try_into().expect("50");
        cur = if idx & 1 == 0 { node_digest(&cur, sib) } else { node_digest(sib, &cur) };
        idx >>= 1;
    }
    cur
}

/// The outbox state after appending a payout of `amount` to `(recipient, payout_nonce)` to the
/// outbox in `pre_state`, if `witness` shows slot `pre_count` of that outbox empty. Leaves
/// `0..pre_count` keep their values (only the path of slot `pre_count` changes) and slots after
/// it stay empty, so the outbox only ever grows by appends.
pub fn outbox_leaf_append(
    rail: u8,
    vault: &[u8; 32],
    recipient: &[u8; 32],
    amount: u64,
    payout_nonce: &[u8; 32],
    pre_state: &[u8; 32],
    witness: &[u8],
) -> Option<[u8; 32]> {
    use crate::spine_outbox::{outbox_root32, payout_leaf, EMPTY_LEAF};
    let capacity = outbox_capacity(rail)?;
    match rail {
        outbox_rail::POOL_QUAD => {
            if witness.len() != POOL_APPEND_WITNESS_LEN {
                return None;
            }
            let (pre_root, pre_count, sibs) = (rd32(witness, 0), rd64(witness, 32), &witness[40..]);
            if pre_count >= capacity
                || !ct_eq(&outbox_state_digest(&pre_root, pre_count), pre_state)
                || !ct_eq(&pool_climb(&crate::pool_spend::POOL_QUAD_ZERO_HASHES[0], pre_count, sibs), &pre_root)
            {
                return None;
            }
            let leaf = pool_rail_leaf(vault, recipient, amount, payout_nonce);
            Some(outbox_state_digest(&pool_climb(&leaf, pre_count, sibs), pre_count + 1))
        }
        outbox_rail::PREFIX_SPINE_SLBC => {
            if witness.len() != SLBC_APPEND_WITNESS_LEN {
                return None;
            }
            let pre_root: [u8; 50] = witness[..50].try_into().ok()?;
            let (pre_count, sibs) = (rd64(witness, 50), &witness[58..]);
            if pre_count >= capacity
                || !ct_eq(&outbox_state_digest(&outbox_root32(&pre_root), pre_count), pre_state)
                || slbc_climb(&EMPTY_LEAF, pre_count, sibs) != pre_root
            {
                return None;
            }
            let leaf = payout_leaf(vault, recipient, amount, payout_nonce);
            Some(outbox_state_digest(&outbox_root32(&slbc_climb(&leaf, pre_count, sibs)), pre_count + 1))
        }
        _ => None,
    }
}

/// Fault 4: step `step_idx` of `tip`'s outbox chain, from the previous lane's outbox state (the
/// vault's finalized one for step `0`). A lane that pays nothing leaves the state unchanged. A
/// paying lane names the payout its commitment opens to, and its state is the previous one with
/// exactly that payout (vault, recipient, the lane's own `payout_lamports`, nonce) appended.
/// The seal's state is the tip's.
///
/// With fault 1 (payouts sum to `payouts_total`, the seal ends on the tip's outbox) this makes
/// the tip's outbox the finalized one plus exactly the block's payouts, so `payouts_total` is
/// claimable in full and only by the payouts' recipients.
pub fn verify_outbox_append_step(
    vault: &[u8; 32],
    rules: &SpineVaultRules,
    tip: &SpineTipFields,
    finalized_outbox_state: &[u8; 32],
    step_idx: u8,
    evidence: &[u8],
) -> Result<(), SpineError> {
    let bad = SpineError::InvalidResponse;
    if step_idx as usize >= SPINE_LANES || evidence.len() < OUTBOX_APPEND_EVIDENCE_NOOP_LEN {
        return Err(bad);
    }
    let cur = LaneOpening::from_bytes(&evidence[..SpineLane::OPENING_LEN]).ok_or(bad)?;
    if !cur.opens(step_idx, &tip.lane_vk_commitment) || !cur.lane.payout_shape_ok() {
        return Err(bad);
    }
    let pre_state = if step_idx == 0 {
        *finalized_outbox_state
    } else {
        let prev = LaneOpening::from_bytes(&evidence[SpineLane::OPENING_LEN..OUTBOX_APPEND_EVIDENCE_NOOP_LEN])
            .ok_or(bad)?;
        if !prev.opens(step_idx - 1, &tip.lane_vk_commitment) {
            return Err(bad);
        }
        prev.lane.post_outbox_state
    };
    if step_idx as usize == SPINE_SEAL_LANE && !ct_eq(&cur.lane.post_outbox_state, &tip.outbox_state()) {
        return Err(bad);
    }
    let post = if cur.lane.payout_lamports == 0 {
        if evidence.len() != OUTBOX_APPEND_EVIDENCE_NOOP_LEN {
            return Err(bad);
        }
        pre_state
    } else {
        if Some(evidence.len()) != outbox_append_evidence_len(rules.outbox_rail) {
            return Err(bad);
        }
        let at = OUTBOX_APPEND_EVIDENCE_NOOP_LEN;
        let (recipient, nonce) = (rd32(evidence, at), rd32(evidence, at + 32));
        let amount = cur.lane.payout_lamports;
        if !ct_eq(&payout_commitment(vault, &recipient, amount, &nonce), &cur.lane.payout_commitment) {
            return Err(bad);
        }
        outbox_leaf_append(
            rules.outbox_rail,
            vault,
            &recipient,
            amount,
            &nonce,
            &pre_state,
            &evidence[at + OUTBOX_PAYOUT_FIELDS_LEN..],
        )
        .ok_or(bad)?
    };
    if !ct_eq(&post, &cur.lane.post_outbox_state) {
        return Err(bad);
    }
    Ok(())
}

// =================================================================================================
// Nullifier tree
// =================================================================================================

/// A gap leaf `(lo, hi)`; `(0, 0)` is an empty slot.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct GapLeaf {
    pub lo: [u8; 32],
    pub hi: [u8; 32],
}

impl GapLeaf {
    pub const EMPTY: Self = Self { lo: [0u8; 32], hi: [0u8; 32] };
    pub const GENESIS: Self = Self { lo: [0u8; 32], hi: NFT_KEY_MAX };

    pub fn hash(&self) -> [u8; 32] {
        keccak_cat(&[NFT_LEAF_DOMAIN, &self.lo, &self.hi])
    }
}

pub fn nft_node(l: &[u8; 32], r: &[u8; 32]) -> [u8; 32] {
    keccak_cat(&[NFT_NODE_DOMAIN, l, r])
}

/// `keccak(NFT_STATE_DOMAIN || root || next_free_le8)`.
pub fn nft_state_digest(root: &[u8; 32], next_free: u64) -> [u8; 32] {
    keccak_cat(&[NFT_STATE_DOMAIN, root, &next_free.to_le_bytes()])
}

/// State of the genesis tree: [`GapLeaf::GENESIS`] in slot `0`, empty slots after it.
pub fn nft_genesis_state() -> [u8; 32] {
    let mut zero = GapLeaf::EMPTY.hash();
    let mut cur = GapLeaf::GENESIS.hash();
    for _ in 0..SPINE_NFT_DEPTH {
        cur = nft_node(&cur, &zero);
        zero = nft_node(&zero, &zero);
    }
    nft_state_digest(&cur, 1)
}

/// `a < b` as big-endian integers.
fn key_lt(a: &[u8; 32], b: &[u8; 32]) -> bool {
    a < b
}

/// One insertion: the tree before it, the live gap the nullifier falls in and its path, and the
/// path of the first free slot in the tree after the gap is split.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NftGapWitness {
    pub pre_root: [u8; 32],
    pub pre_next_free: u64,
    pub low_slot: u64,
    pub low: GapLeaf,
    pub low_path: [[u8; 32]; SPINE_NFT_DEPTH],
    pub append_path: [[u8; 32]; SPINE_NFT_DEPTH],
}

impl NftGapWitness {
    pub const LEN: usize = 32 + 8 + 8 + 64 + 2 * 32 * SPINE_NFT_DEPTH;

    #[cfg(feature = "alloc")]
    pub fn to_bytes(&self) -> [u8; Self::LEN] {
        let mut o = [0u8; Self::LEN];
        o[0..32].copy_from_slice(&self.pre_root);
        o[32..40].copy_from_slice(&self.pre_next_free.to_le_bytes());
        o[40..48].copy_from_slice(&self.low_slot.to_le_bytes());
        o[48..80].copy_from_slice(&self.low.lo);
        o[80..112].copy_from_slice(&self.low.hi);
        for (k, s) in self.low_path.iter().chain(self.append_path.iter()).enumerate() {
            o[112 + 32 * k..144 + 32 * k].copy_from_slice(s);
        }
        o
    }

    #[cfg(feature = "alloc")]
    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        if b.len() != Self::LEN {
            return None;
        }
        let mut low_path = [[0u8; 32]; SPINE_NFT_DEPTH];
        let mut append_path = [[0u8; 32]; SPINE_NFT_DEPTH];
        for k in 0..SPINE_NFT_DEPTH {
            low_path[k] = rd32(b, 112 + 32 * k);
            append_path[k] = rd32(b, 112 + 32 * (SPINE_NFT_DEPTH + k));
        }
        Some(Self {
            pre_root: rd32(b, 0),
            pre_next_free: rd64(b, 32),
            low_slot: rd64(b, 40),
            low: GapLeaf { lo: rd32(b, 48), hi: rd32(b, 80) },
            low_path,
            append_path,
        })
    }

    /// The tree state after inserting `nf`, if this witnesses a valid insertion from `pre_state`.
    #[cfg(feature = "alloc")]
    pub fn apply(&self, pre_state: &[u8; 32], nf: &[u8; 32]) -> Option<[u8; 32]> {
        nft_gap_apply(&self.to_bytes(), pre_state, nf)
    }
}

/// The root a leaf hash at `slot` reaches along the path packed in `path` (`32 B` siblings, leaf
/// to root).
fn nft_root_from_packed(leaf: &[u8; 32], slot: u64, path: &[u8]) -> [u8; 32] {
    let mut cur = *leaf;
    let mut idx = slot;
    for sib in path.chunks_exact(32) {
        let sib: &[u8; 32] = sib.try_into().expect("32");
        cur = if idx & 1 == 0 { nft_node(&cur, sib) } else { nft_node(sib, &cur) };
        idx >>= 1;
    }
    cur
}

/// [`NftGapWitness::apply`] over the witness's encoding, reading its paths in place.
pub fn nft_gap_apply(w: &[u8], pre_state: &[u8; 32], nf: &[u8; 32]) -> Option<[u8; 32]> {
    if w.len() != NftGapWitness::LEN {
        return None;
    }
    let (pre_root, pre_next_free, low_slot) = (rd32(w, 0), rd64(w, 32), rd64(w, 40));
    let (lo, hi) = (rd32(w, 48), rd32(w, 80));
    let low_path = &w[112..112 + 32 * SPINE_NFT_DEPTH];
    let append_path = &w[112 + 32 * SPINE_NFT_DEPTH..];
    if !ct_eq(&nft_state_digest(&pre_root, pre_next_free), pre_state)
        || low_slot >= pre_next_free
        || pre_next_free >= 1u64 << SPINE_NFT_DEPTH
        || !key_lt(&lo, nf)
        || !key_lt(nf, &hi)
        || !ct_eq(&nft_root_from_packed(&GapLeaf { lo, hi }.hash(), low_slot, low_path), &pre_root)
    {
        return None;
    }
    let split = GapLeaf { lo, hi: *nf }.hash();
    let mid_root = nft_root_from_packed(&split, low_slot, low_path);
    if !ct_eq(&nft_root_from_packed(&GapLeaf::EMPTY.hash(), pre_next_free, append_path), &mid_root) {
        return None;
    }
    let upper = GapLeaf { lo: *nf, hi }.hash();
    let post_root = nft_root_from_packed(&upper, pre_next_free, append_path);
    Some(nft_state_digest(&post_root, pre_next_free + 1))
}

/// Fault 2 evidence: lane `step_idx`'s opening, lane `step_idx - 1`'s (zeros for step `0`), and
/// for a nonzero nullifier the [`NftGapWitness`].
pub const NFT_GAP_EVIDENCE_LEN: usize = 2 * SpineLane::OPENING_LEN + NftGapWitness::LEN;
/// Fault 2 evidence for a lane that inserts nothing.
pub const NFT_GAP_EVIDENCE_NOOP_LEN: usize = 2 * SpineLane::OPENING_LEN;

/// Fault 2: step `step_idx` of `tip`'s nullifier chain is an insertion of lane `step_idx`'s
/// nullifier (or, for a zero nullifier, leaves the state unchanged), from the previous lane's
/// state (the vault's `finalized_nft_root` for step `0`); the seal's state is `nft_root`.
pub fn verify_nft_gap_step(
    tip: &SpineTipFields,
    finalized_nft_root: &[u8; 32],
    step_idx: u8,
    evidence: &[u8],
) -> Result<(), SpineError> {
    let bad = SpineError::InvalidResponse;
    if step_idx as usize >= SPINE_LANES || evidence.len() < NFT_GAP_EVIDENCE_NOOP_LEN {
        return Err(bad);
    }
    let cur = LaneOpening::from_bytes(&evidence[..SpineLane::OPENING_LEN]).ok_or(bad)?;
    if !cur.opens(step_idx, &tip.lane_vk_commitment) {
        return Err(bad);
    }
    let pre_state = if step_idx == 0 {
        *finalized_nft_root
    } else {
        let prev =
            LaneOpening::from_bytes(&evidence[SpineLane::OPENING_LEN..NFT_GAP_EVIDENCE_NOOP_LEN])
                .ok_or(bad)?;
        if !prev.opens(step_idx - 1, &tip.lane_vk_commitment) {
            return Err(bad);
        }
        prev.lane.post_nft_state
    };
    if step_idx as usize == SPINE_SEAL_LANE && !ct_eq(&cur.lane.post_nft_state, &tip.nft_root) {
        return Err(bad);
    }
    let post = if is_zero(&cur.lane.nullifier) {
        if evidence.len() != NFT_GAP_EVIDENCE_NOOP_LEN {
            return Err(bad);
        }
        pre_state
    } else {
        if evidence.len() != NFT_GAP_EVIDENCE_LEN {
            return Err(bad);
        }
        nft_gap_apply(&evidence[NFT_GAP_EVIDENCE_NOOP_LEN..], &pre_state, &cur.lane.nullifier)
            .ok_or(bad)?
    };
    if !ct_eq(&post, &cur.lane.post_nft_state) {
        return Err(bad);
    }
    Ok(())
}

// =================================================================================================
// Outbox payouts
// =================================================================================================

/// One outbox payout, as claimed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OutboxPayoutClaim {
    /// The vault address.
    pub vault: [u8; 32],
    /// A finalized outbox root of the vault.
    pub outbox_root: [u8; 32],
    pub recipient: [u8; 32],
    pub amount_lamports: u64,
    pub payout_nonce: [u8; 32],
}

impl OutboxPayoutClaim {
    pub const LEN: usize = 32 * 4 + 8;

    pub fn to_bytes(&self) -> [u8; Self::LEN] {
        let mut o = [0u8; Self::LEN];
        o[0..32].copy_from_slice(&self.vault);
        o[32..64].copy_from_slice(&self.outbox_root);
        o[64..96].copy_from_slice(&self.recipient);
        o[96..104].copy_from_slice(&self.amount_lamports.to_le_bytes());
        o[104..136].copy_from_slice(&self.payout_nonce);
        o
    }

    /// `keccak(PAYOUT_SEED_DOMAIN || vault || recipient || amount || payout_nonce)`: the note seed
    /// of the payout's outbox leaf. It does not depend on the outbox root, so a payout keeps its
    /// leaf in every later root of the append-only outbox.
    pub fn payout_seed(&self) -> [u8; 32] {
        keccak_cat(&[
            PAYOUT_SEED_DOMAIN,
            &self.vault,
            &self.recipient,
            &self.amount_lamports.to_le_bytes(),
            &self.payout_nonce,
        ])
    }

    /// The payout's outbox note: `leaf` goes in the outbox, `nullifier` is public in its proof.
    pub fn note(&self) -> PoolNote {
        pool_note(&self.payout_seed(), &[0u8; 32])
    }

    /// `keccak(PAYOUT_BINDING_DOMAIN || program_id || self)`.
    pub fn binding(&self, program_id: &[u8; 32]) -> [u8; 32] {
        keccak_cat(&[PAYOUT_BINDING_DOMAIN, program_id, &self.to_bytes()])
    }

    /// The statements root a verified outbox proof for this payout carries: the pool-spend
    /// statement layout over `(outbox_root, note nullifier, binding)`.
    pub fn statements_root(&self, program_id: &[u8; 32]) -> [u8; 32] {
        zk_statements_root(&self.outbox_root, &self.note().nullifier, &self.binding(program_id))
    }
}

/// `CLAIM_ZK_SPINE_OUTBOX` body: `outbox_root || amount_le8 || payout_nonce` (vault and recipient
/// are accounts).
pub fn encode_claim_outbox(claim: &OutboxPayoutClaim) -> [u8; 1 + 72] {
    let mut o = [0u8; 73];
    o[0] = ix::CLAIM_ZK_SPINE_OUTBOX;
    o[1..33].copy_from_slice(&claim.outbox_root);
    o[33..41].copy_from_slice(&claim.amount_lamports.to_le_bytes());
    o[41..73].copy_from_slice(&claim.payout_nonce);
    o
}

/// Inverse of [`encode_claim_outbox`]'s body: `(outbox_root, amount, payout_nonce)`.
pub fn decode_claim_outbox(body: &[u8]) -> Option<([u8; 32], u64, [u8; 32])> {
    (body.len() == 72).then(|| (rd32(body, 0), rd64(body, 32), rd32(body, 40)))
}

/// The `DRGSPN01` paid-payout marker `[SEED_SPINE_PAYOUT_NF, vault, payout_nonce]`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SpinePayoutRecord {
    pub vault: [u8; 32],
    pub payout_nonce: [u8; 32],
    pub recipient: [u8; 32],
    pub amount_lamports: u64,
    pub paid_slot: u64,
    pub bump: u8,
}

impl SpinePayoutRecord {
    pub const LEN: usize = 8 + 32 * 3 + 8 + 8 + 1;

    pub fn pack(&self, dst: &mut [u8]) -> Option<()> {
        let d = dst.get_mut(..Self::LEN)?;
        d[..8].copy_from_slice(&SPINE_PAYOUT_DISC);
        d[8..40].copy_from_slice(&self.vault);
        d[40..72].copy_from_slice(&self.payout_nonce);
        d[72..104].copy_from_slice(&self.recipient);
        d[104..112].copy_from_slice(&self.amount_lamports.to_le_bytes());
        d[112..120].copy_from_slice(&self.paid_slot.to_le_bytes());
        d[120] = self.bump;
        Some(())
    }

    pub fn unpack(src: &[u8]) -> Option<Self> {
        if src.len() != Self::LEN || src[..8] != SPINE_PAYOUT_DISC {
            return None;
        }
        Some(Self {
            vault: rd32(src, 8),
            payout_nonce: rd32(src, 40),
            recipient: rd32(src, 72),
            amount_lamports: rd64(src, 104),
            paid_slot: rd64(src, 112),
            bump: src[120],
        })
    }
}

// =================================================================================================
// Host: building blocks, nullifier trees and fault evidence
// =================================================================================================

/// Sparse mirror of the spine's nullifier tree.
#[cfg(feature = "alloc")]
#[derive(Clone, Debug)]
pub struct SpineNftTree {
    /// Live leaves by slot.
    leaves: Vec<GapLeaf>,
    /// Nonempty nodes by `(level, index)`; level `0` holds leaf hashes.
    nodes: BTreeMap<(usize, u64), [u8; 32]>,
    zeros: [[u8; 32]; SPINE_NFT_DEPTH + 1],
}

#[cfg(feature = "alloc")]
impl Default for SpineNftTree {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(feature = "alloc")]
impl SpineNftTree {
    /// The genesis tree.
    pub fn new() -> Self {
        let mut zeros = [[0u8; 32]; SPINE_NFT_DEPTH + 1];
        zeros[0] = GapLeaf::EMPTY.hash();
        for l in 0..SPINE_NFT_DEPTH {
            zeros[l + 1] = nft_node(&zeros[l], &zeros[l]);
        }
        let mut t = Self { leaves: Vec::new(), nodes: BTreeMap::new(), zeros };
        t.leaves.push(GapLeaf::GENESIS);
        t.set(0, GapLeaf::GENESIS);
        t
    }

    fn node(&self, level: usize, idx: u64) -> [u8; 32] {
        self.nodes.get(&(level, idx)).copied().unwrap_or(self.zeros[level])
    }

    fn set(&mut self, slot: u64, leaf: GapLeaf) {
        let mut cur = leaf.hash();
        let mut idx = slot;
        self.nodes.insert((0, idx), cur);
        for level in 0..SPINE_NFT_DEPTH {
            let sib = self.node(level, idx ^ 1);
            cur = if idx & 1 == 0 { nft_node(&cur, &sib) } else { nft_node(&sib, &cur) };
            idx >>= 1;
            self.nodes.insert((level + 1, idx), cur);
        }
    }

    pub fn root(&self) -> [u8; 32] {
        self.node(SPINE_NFT_DEPTH, 0)
    }

    pub fn next_free(&self) -> u64 {
        self.leaves.len() as u64
    }

    pub fn state(&self) -> [u8; 32] {
        nft_state_digest(&self.root(), self.next_free())
    }

    pub fn path(&self, slot: u64) -> [[u8; 32]; SPINE_NFT_DEPTH] {
        core::array::from_fn(|level| self.node(level, (slot >> level) ^ 1))
    }

    pub fn contains(&self, nf: &[u8; 32]) -> bool {
        self.leaves.iter().skip(1).any(|l| l.lo == *nf)
    }

    /// Insert `nf`, returning the witness of the step; `None` if it is zero, the maximum key, or
    /// already present.
    pub fn insert(&mut self, nf: &[u8; 32]) -> Option<NftGapWitness> {
        let (slot, low) = self
            .leaves
            .iter()
            .enumerate()
            .find(|(_, l)| key_lt(&l.lo, nf) && key_lt(nf, &l.hi))
            .map(|(s, l)| (s as u64, *l))?;
        let pre_root = self.root();
        let pre_next_free = self.next_free();
        let low_path = self.path(slot);
        self.leaves[slot as usize] = GapLeaf { lo: low.lo, hi: *nf };
        self.set(slot, GapLeaf { lo: low.lo, hi: *nf });
        let append_path = self.path(pre_next_free);
        self.leaves.push(GapLeaf { lo: *nf, hi: low.hi });
        self.set(pre_next_free, GapLeaf { lo: *nf, hi: low.hi });
        Some(NftGapWitness { pre_root, pre_next_free, low_slot: slot, low, low_path, append_path })
    }
}

/// One payout a lane appends to the outbox.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct OutboxPayout {
    pub recipient: [u8; 32],
    pub amount_lamports: u64,
    pub payout_nonce: [u8; 32],
}

/// A host mirror of a vault's append-only outbox that can append a payout and witness the append
/// for fault 4 ([`outbox_leaf_append`]).
#[cfg(feature = "alloc")]
pub trait SpineOutboxAppend {
    /// The [`outbox_rail`] the mirror is a tree of.
    fn rail(&self) -> u8;
    /// The `32 B` root a `SpineTip` carries for the tree as it is.
    fn root32(&self) -> [u8; 32];
    /// Payouts appended so far.
    fn count(&self) -> u64;
    /// Append `payout` of vault `vault`, returning the rail's append witness (the tree before the
    /// append, its count, and the siblings of the slot written); `None` when the tree is full.
    fn append_payout(&mut self, vault: &[u8; 32], payout: &OutboxPayout) -> Option<Vec<u8>>;
}

#[cfg(feature = "alloc")]
impl SpineOutboxAppend for crate::pool_spend::SparseQuadPoolTree {
    fn rail(&self) -> u8 {
        outbox_rail::POOL_QUAD
    }

    fn root32(&self) -> [u8; 32] {
        self.root()
    }

    fn count(&self) -> u64 {
        u64::from(self.len())
    }

    fn append_payout(&mut self, vault: &[u8; 32], p: &OutboxPayout) -> Option<Vec<u8>> {
        if self.depth() != crate::pool_spend::POOL_QUAD_DEPTH {
            return None;
        }
        let (pre_root, pre_count) = (self.root(), self.len());
        let (index, _) = self.insert(pool_rail_leaf(vault, &p.recipient, p.amount_lamports, &p.payout_nonce))?;
        // The slot's siblings do not depend on the slot, so the path after the append is the
        // path of the empty slot before it.
        let (path, _) = self.opening(index)?;
        let mut w = Vec::with_capacity(POOL_APPEND_WITNESS_LEN);
        w.extend_from_slice(&pre_root);
        w.extend_from_slice(&u64::from(pre_count).to_le_bytes());
        for step in &path {
            for sib in &step.siblings {
                w.extend_from_slice(sib);
            }
        }
        Some(w)
    }
}

#[cfg(feature = "alloc")]
impl SpineOutboxAppend for crate::spine_outbox::SpineOutboxTree {
    fn rail(&self) -> u8 {
        outbox_rail::PREFIX_SPINE_SLBC
    }

    fn root32(&self) -> [u8; 32] {
        crate::spine_outbox::outbox_root32(&self.root())
    }

    fn count(&self) -> u64 {
        self.len() as u64
    }

    fn append_payout(&mut self, vault: &[u8; 32], p: &OutboxPayout) -> Option<Vec<u8>> {
        let (pre_root, pre_count) = (self.root(), self.len());
        let leaf = crate::spine_outbox::payout_leaf(vault, &p.recipient, p.amount_lamports, &p.payout_nonce);
        let slot = self.push(leaf)?;
        let sibs = self.siblings(slot)?;
        let mut w = Vec::with_capacity(SLBC_APPEND_WITNESS_LEN);
        w.extend_from_slice(&pre_root);
        w.extend_from_slice(&(pre_count as u64).to_le_bytes());
        for sib in &sibs {
            w.extend_from_slice(sib);
        }
        Some(w)
    }
}

/// The host side of [`SpineVaultRules::admitted_lane_vk_root`]: the admitted lane keys in slot
/// order, empty slots zero.
#[cfg(feature = "alloc")]
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct AdmittedLaneVks {
    pub keys: Vec<[u8; 32]>,
}

#[cfg(feature = "alloc")]
impl AdmittedLaneVks {
    /// `None` for more than `2^ADMITTED_VK_DEPTH` keys or a zero key.
    pub fn new(keys: &[[u8; 32]]) -> Option<Self> {
        (keys.len() <= 1 << ADMITTED_VK_DEPTH && keys.iter().all(|k| !is_zero(k)))
            .then(|| Self { keys: keys.to_vec() })
    }

    fn level0(&self) -> Vec<[u8; 32]> {
        let mut row = alloc::vec![[0u8; 32]; 1 << ADMITTED_VK_DEPTH];
        for (slot, k) in row.iter_mut().zip(&self.keys) {
            *slot = admitted_vk_leaf(k);
        }
        row
    }

    pub fn root(&self) -> [u8; 32] {
        let mut row = self.level0();
        while row.len() > 1 {
            row = row.chunks_exact(2).map(|p| admitted_vk_node(&p[0], &p[1])).collect();
        }
        row[0]
    }

    /// `(index, path)` of `vk_digest`, `None` if it is not admitted.
    pub fn path(&self, vk_digest: &[u8; 32]) -> Option<(u8, [[u8; 32]; ADMITTED_VK_DEPTH])> {
        let index = self.keys.iter().position(|k| k == vk_digest)?;
        let mut row = self.level0();
        let mut idx = index;
        let mut path = [[0u8; 32]; ADMITTED_VK_DEPTH];
        for p in path.iter_mut() {
            *p = row[idx ^ 1];
            row = row.chunks_exact(2).map(|q| admitted_vk_node(&q[0], &q[1])).collect();
            idx >>= 1;
        }
        Some((index as u8, path))
    }
}

/// An object lane as the spine produced it.
#[cfg(feature = "alloc")]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct SpineObject {
    /// The lane's admitted key; zero for a filler.
    pub vk_digest: [u8; 32],
    pub nullifier: [u8; 32],
    /// The agent state after the lane; zero keeps the state (a filler always keeps it).
    pub post_agent_state: [u8; 32],
    /// The payout the lane appends, if any.
    pub payout: Option<OutboxPayout>,
}

/// A whole block, built against the vault's finalized state, with everything a defender needs
/// to answer any fault.
#[cfg(feature = "alloc")]
#[derive(Clone, Debug)]
pub struct SpineBlock {
    pub vault: [u8; 32],
    pub fields: SpineTipFields,
    pub lanes: [SpineLane; SPINE_LANES],
    /// The gap witness of every lane that inserts a nullifier.
    pub gap_witnesses: [Option<NftGapWitness>; SPINE_LANES],
    /// For every paying lane, `recipient || payout_nonce || append witness` (fault 4's tail).
    pub outbox_witnesses: [Option<Vec<u8>>; SPINE_LANES],
    leaves: [[u8; 32]; SPINE_LANES],
}

#[cfg(feature = "alloc")]
impl SpineBlock {
    /// Build the block after `finalized` (defaulting `source_domain_id = 1` when paying, `0` when
    /// zero-payout). Delegates to [`Self::build_for_domain`].
    pub fn build(
        vault: &[u8; 32],
        finalized: &ZkSpineVault,
        objects: &[SpineObject],
        seal_nullifier: &[u8; 32],
        nft: &mut SpineNftTree,
        outbox: &mut dyn SpineOutboxAppend,
    ) -> Option<Self> {
        let has_payouts = objects
            .iter()
            .any(|o| o.payout.is_some_and(|p| p.amount_lamports > 0));
        let source_domain_id = if has_payouts { 1 } else { 0 };
        Self::build_for_domain(vault, finalized, source_domain_id, objects, seal_nullifier, nft, outbox)
    }

    /// **Transactional** block builder attributed to `source_domain_id`:
    /// - Enforces un-squattable `seal_nullifier` (`[0; 32]` or [`deterministic_seal_nullifier`], `H4`);
    /// - Enforces `source_domain_id != 0` whenever any lane pays out (`H3`);
    /// - Validates every lane, nullifier insertion, and outbox capacity on staged state BEFORE
    ///   mutating `nft` or `outbox` (`M13` zero partial mutation on error).
    pub fn build_for_domain(
        vault: &[u8; 32],
        finalized: &ZkSpineVault,
        source_domain_id: u64,
        objects: &[SpineObject],
        seal_nullifier: &[u8; 32],
        nft: &mut SpineNftTree,
        outbox: &mut dyn SpineOutboxAppend,
    ) -> Option<Self> {
        let next_height = finalized.finalized_height.checked_add(1)?;
        let capacity = outbox_capacity(finalized.rules.outbox_rail)?;
        if objects.len() > SPINE_SEAL_LANE
            || outbox.rail() != finalized.rules.outbox_rail
            || outbox.root32() != finalized.finalized_outbox_root
            || outbox.count() != finalized.finalized_outbox_count
            || nft.state() != finalized.finalized_nft_root
            || !seal_nullifier_ok(seal_nullifier, &finalized.finalized_tip_root, next_height)
        {
            return None;
        }
        // Upfront validation & staging before touching caller's `nft` or `outbox` mirrors (`M13`).
        let mut staged_nft = nft.clone();
        let mut staged_gaps = [None; SPINE_LANES];
        let mut staged_nft_states = [[0u8; 32]; SPINE_LANES];
        let mut paying_count = 0u64;
        let mut payouts_total = 0u64;
        for i in 0..SPINE_LANES {
            let o = if i == SPINE_SEAL_LANE {
                SpineObject { nullifier: *seal_nullifier, ..SpineObject::default() }
            } else {
                objects.get(i).copied().unwrap_or_default()
            };
            let keyed = !is_zero(&o.vk_digest);
            if !keyed && (o.payout.is_some() || (i != SPINE_SEAL_LANE && !is_zero(&o.nullifier))) {
                return None;
            }
            if let Some(p) = o.payout.filter(|p| p.amount_lamports > 0) {
                paying_count = paying_count.checked_add(1)?;
                payouts_total = payouts_total.checked_add(p.amount_lamports)?;
            }
            if !is_zero(&o.nullifier) {
                staged_gaps[i] = Some(staged_nft.insert(&o.nullifier)?);
            }
            staged_nft_states[i] = staged_nft.state();
        }
        if outbox.count().checked_add(paying_count)? > capacity {
            return None;
        }
        if payouts_total > 0 && source_domain_id == 0 {
            return None;
        }

        // All fallible preconditions validated; apply outbox appends and commit staged NFT mirror.
        let prev_tip_root = finalized.finalized_tip_root;
        let mut agent = finalized.finalized_agent_state_root;
        let mut lanes = [SpineLane::default(); SPINE_LANES];
        let mut outbox_witnesses: [Option<Vec<u8>>; SPINE_LANES] = core::array::from_fn(|_| None);
        for i in 0..SPINE_LANES {
            let o = if i == SPINE_SEAL_LANE {
                SpineObject { nullifier: *seal_nullifier, ..SpineObject::default() }
            } else {
                objects.get(i).copied().unwrap_or_default()
            };
            let keyed = !is_zero(&o.vk_digest);
            let mut lane = SpineLane {
                vk_digest: o.vk_digest,
                nullifier: o.nullifier,
                prev_agent_state: agent,
                post_agent_state: if keyed && !is_zero(&o.post_agent_state) { o.post_agent_state } else { agent },
                ..SpineLane::default()
            };
            if let Some(p) = o.payout.filter(|p| p.amount_lamports > 0) {
                let mut tail = Vec::new();
                tail.extend_from_slice(&p.recipient);
                tail.extend_from_slice(&p.payout_nonce);
                tail.extend_from_slice(&outbox.append_payout(vault, &p)?);
                outbox_witnesses[i] = Some(tail);
                lane.payout_lamports = p.amount_lamports;
                lane.payout_commitment = payout_commitment(vault, &p.recipient, p.amount_lamports, &p.payout_nonce);
            }
            lane.post_nft_state = staged_nft_states[i];
            lane.post_outbox_state = outbox_state_digest(&outbox.root32(), outbox.count());
            agent = lane.post_agent_state;
            lanes[i] = lane;
        }
        *nft = staged_nft;
        let leaves: [[u8; 32]; SPINE_LANES] = core::array::from_fn(|i| lanes[i].leaf(i as u8));
        let (receipts_commitment, lane_vk_commitment) = lane_commitments(&prev_tip_root, &leaves);
        let mut fields = SpineTipFields {
            height: next_height,
            prev_tip_root,
            tip_root: [0u8; 32],
            outbox_root: outbox.root32(),
            nft_root: lanes[SPINE_SEAL_LANE].post_nft_state,
            receipts_commitment,
            lane_vk_commitment,
            prev_agent_state_root: finalized.finalized_agent_state_root,
            agent_state_root: agent,
            payouts_total,
            outbox_count: outbox.count(),
            source_domain_id,
        };
        fields.tip_root = spine_tip_root(&fields);
        Some(Self { vault: *vault, fields, lanes, gap_witnesses: staged_gaps, outbox_witnesses, leaves })
    }

    /// Lane `i` with its Merkle path.
    pub fn opening(&self, i: usize) -> LaneOpening {
        let mut level = self.leaves;
        let mut n = SPINE_LANES;
        let mut idx = i;
        let mut path = [[0u8; 32]; SPINE_LANE_DEPTH];
        for p in path.iter_mut() {
            *p = level[idx ^ 1];
            for j in 0..n / 2 {
                level[j] = lane_node(&level[2 * j], &level[2 * j + 1]);
            }
            n /= 2;
            idx >>= 1;
        }
        LaneOpening { lane: self.lanes[i], path }
    }

    /// The fault 3 answer for lane `i`: its opening and its key's admission path (zeros for a
    /// filler or a key `admitted` does not hold, which then has no answer).
    pub fn object_answer(&self, i: usize, admitted: &AdmittedLaneVks) -> ObjectLaneAnswer {
        let (admit_index, admit_path) =
            admitted.path(&self.lanes[i].vk_digest).unwrap_or((0, [[0u8; 32]; ADMITTED_VK_DEPTH]));
        ObjectLaneAnswer { opening: self.opening(i), admit_index, admit_path }
    }

    /// The statements root lane `i`'s object proof must carry under `rules`.
    pub fn lane_statement(&self, rules: &SpineVaultRules, i: usize) -> [u8; 32] {
        lane_statements_root(&self.vault, rules, &self.lanes[i])
    }

    /// Fault 1 evidence.
    pub fn header_fold_evidence(&self) -> Vec<u8> {
        self.lanes.iter().flat_map(|l| l.to_bytes()).collect()
    }

    fn step_openings(&self, i: usize) -> Vec<u8> {
        let mut out = Vec::with_capacity(2 * SpineLane::OPENING_LEN);
        out.extend_from_slice(&self.opening(i).to_bytes());
        if i == 0 {
            out.extend_from_slice(&[0u8; SpineLane::OPENING_LEN]);
        } else {
            out.extend_from_slice(&self.opening(i - 1).to_bytes());
        }
        out
    }

    /// Fault 2 evidence for step `i`.
    pub fn nft_gap_evidence(&self, i: usize) -> Vec<u8> {
        let mut out = self.step_openings(i);
        if let Some(w) = &self.gap_witnesses[i] {
            out.extend_from_slice(&w.to_bytes());
        }
        out
    }

    /// Fault 4 evidence for step `i`.
    pub fn outbox_append_evidence(&self, i: usize) -> Vec<u8> {
        let mut out = self.step_openings(i);
        if let Some(w) = &self.outbox_witnesses[i] {
            out.extend_from_slice(w);
        }
        out
    }
}

// =================================================================================================
// Upfront PQ Validity Settlement (`OP_SETTLE_SPINE_TIP_VERIFIED`) & Pessimistic Per-Domain Caps
// =================================================================================================

/// Pessimistic per-domain balance sheet PDA (`DRGDOM01`), addressed at
/// `[SEED_SPINE_DOMAIN_CAP, vault, domain_id_le8, asset]`.
///
/// Guarantees blast-radius containment: no external domain/chain (`domain_id`) can ever authorize
/// outflows exceeding its own cumulative verified inflows (`cumulative_outflows + net_deposited ==
/// cumulative_inflows`, `cumulative_outflows <= cumulative_inflows`), even if another domain holds
/// large reserves in the same vault.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DomainBalanceSheet {
    pub vault: [u8; 32],
    pub domain_id: u64,
    pub asset: [u8; 32],
    pub cumulative_inflows: u64,
    pub cumulative_outflows: u64,
    pub net_deposited: u64,
    pub bump: u8,
}

impl DomainBalanceSheet {
    pub const LEN: usize = 8 + 32 + 8 + 32 + 8 + 8 + 8 + 1;

    pub const fn new(vault: [u8; 32], domain_id: u64, asset: [u8; 32], bump: u8) -> Self {
        Self {
            vault,
            domain_id,
            asset,
            cumulative_inflows: 0,
            cumulative_outflows: 0,
            net_deposited: 0,
            bump,
        }
    }

    pub fn credit_inflow(&mut self, amount: u64) -> Result<(), SpineError> {
        if self.domain_id == 0 || amount == 0 {
            return Err(SpineError::InvalidAccount);
        }
        self.cumulative_inflows = self
            .cumulative_inflows
            .checked_add(amount)
            .ok_or(SpineError::Overflow)?;
        self.net_deposited = self
            .net_deposited
            .checked_add(amount)
            .ok_or(SpineError::Overflow)?;
        Ok(())
    }

    pub fn debit_outflow(&mut self, amount: u64) -> Result<(), SpineError> {
        if self.domain_id == 0 {
            return Err(SpineError::InvalidAccount);
        }
        if amount > self.net_deposited {
            return Err(SpineError::DomainCapExceeded);
        }
        self.net_deposited -= amount;
        self.cumulative_outflows = self
            .cumulative_outflows
            .checked_add(amount)
            .ok_or(SpineError::Overflow)?;
        Ok(())
    }

    pub fn pack(&self, dst: &mut [u8]) -> Option<()> {
        let d = dst.get_mut(..Self::LEN)?;
        d[..8].copy_from_slice(&SPINE_DOMAIN_CAP_DISC);
        d[8..40].copy_from_slice(&self.vault);
        d[40..48].copy_from_slice(&self.domain_id.to_le_bytes());
        d[48..80].copy_from_slice(&self.asset);
        d[80..88].copy_from_slice(&self.cumulative_inflows.to_le_bytes());
        d[88..96].copy_from_slice(&self.cumulative_outflows.to_le_bytes());
        d[96..104].copy_from_slice(&self.net_deposited.to_le_bytes());
        d[104] = self.bump;
        Some(())
    }

    pub fn unpack(src: &[u8]) -> Option<Self> {
        if src.len() != Self::LEN || src[..8] != SPINE_DOMAIN_CAP_DISC {
            return None;
        }
        let s = Self {
            vault: rd32(src, 8),
            domain_id: rd64(src, 40),
            asset: rd32(src, 48),
            cumulative_inflows: rd64(src, 80),
            cumulative_outflows: rd64(src, 88),
            net_deposited: rd64(src, 96),
            bump: src[104],
        };
        (s.domain_id != 0 && s.cumulative_outflows.checked_add(s.net_deposited) == Some(s.cumulative_inflows))
            .then_some(s)
    }
}

/// `DEPOSIT_DOMAIN_INFLOW` (`92`) arguments.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DepositDomainInflowArgs {
    pub domain_id: u64,
    pub amount_lamports: u64,
}

impl DepositDomainInflowArgs {
    pub const BODY_LEN: usize = 16;

    pub fn encode(&self) -> [u8; 1 + Self::BODY_LEN] {
        let mut o = [0u8; 1 + Self::BODY_LEN];
        o[0] = ix::DEPOSIT_DOMAIN_INFLOW;
        o[1..9].copy_from_slice(&self.domain_id.to_le_bytes());
        o[9..17].copy_from_slice(&self.amount_lamports.to_le_bytes());
        o
    }

    pub fn decode(body: &[u8]) -> Option<Self> {
        if body.len() != Self::BODY_LEN {
            return None;
        }
        Some(Self {
            domain_id: rd64(body, 0),
            amount_lamports: rd64(body, 8),
        })
    }
}

/// How the upfront `PQVERF02` receipt commits to the settled [`SpineTipFields`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum ValidityReceiptMode {
    /// Direct `DagPcd` / `SLBZ` validity receipt whose `statements_root` is
    /// [`spine_tip_validity_statements_root`].
    DirectValidity = 0,
    /// `PikkuFold` `PKA1` accumulator receipt from `dsig-solana-sbf` (`PQPKF1/STMT/v1`) binding
    /// `bps2_bind_digest = spine_tip_validity_statements_root(...)`.
    PikkuFoldAccum = 1,
}

impl ValidityReceiptMode {
    pub const fn from_u8(v: u8) -> Option<Self> {
        match v {
            0 => Some(Self::DirectValidity),
            1 => Some(Self::PikkuFoldAccum),
            _ => None,
        }
    }
}

/// Canonical domain-separated validity binding digest for a `SpineTipFields` transition:
/// `keccak256("DRGSPT05/VALIDITY/STMT/v1" || vault || spine_id || fields || source_domain_id_le8)`.
pub fn spine_tip_validity_statements_root(
    vault: &[u8; 32],
    spine_id: &[u8; 32],
    fields: &SpineTipFields,
    source_domain_id: u64,
) -> [u8; 32] {
    let fb = fields.to_bytes();
    keccak_cat(&[
        VALIDITY_STMT_DOMAIN,
        vault,
        spine_id,
        &fb,
        &source_domain_id.to_le_bytes(),
    ])
}

/// Canonical `PQVERF02` `statements_root` emitted by `dsig-solana-sbf` after a verified
/// `PikkuFold` crank whose `bps2_bind_digest` is [`spine_tip_validity_statements_root`].
pub fn spine_tip_pikkufold_statements_root(
    vault: &[u8; 32],
    spine_id: &[u8; 32],
    fields: &SpineTipFields,
    source_domain_id: u64,
    epoch_after: u32,
    b_acc_after: u64,
    cm_acc_digest: &[u8; 32],
    u_acc_digest: &[u8; 32],
) -> [u8; 32] {
    let bps2_bind = spine_tip_validity_statements_root(vault, spine_id, fields, source_domain_id);
    keccak_cat(&[
        PKF_STMT_DOMAIN,
        &epoch_after.to_le_bytes(),
        &b_acc_after.to_le_bytes(),
        cm_acc_digest,
        u_acc_digest,
        &bps2_bind,
    ])
}

/// `SETTLE_SPINE_TIP_VERIFIED` (`91`) instruction payload.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SettleSpineTipVerifiedArgs {
    pub fields: SpineTipFields,
    pub validity_vk_digest: [u8; 32],
    pub vk_index: u8,
    pub vk_path: [[u8; 32]; ADMITTED_VK_DEPTH],
    pub source_domain_id: u64,
    pub receipt_mode: ValidityReceiptMode,
    /// Minimum accepted `PQVERF02` security tier (`1` = `Everyday80`, `2` = `Standard128`).
    pub min_tier: u8,
    /// Only used when `receipt_mode == PikkuFoldAccum` (must be zero in `DirectValidity`).
    pub pkf_epoch_after: u32,
    pub pkf_b_acc_after: u64,
    pub pkf_cm_acc_digest: [u8; 32],
    pub pkf_u_acc_digest: [u8; 32],
    /// Paired whole-tip validity circuit VK (`VerifiedTipCircuit`), required whenever
    /// `receipt_mode == PikkuFoldAccum` (must be zero in `DirectValidity`, `C3` guard).
    /// Prevents an unconstrained generic `PikkuFold` accumulator from settling arbitrary tips!
    pub tip_validity_vk_digest: [u8; 32],
    pub tip_vk_index: u8,
    pub tip_vk_path: [[u8; 32]; ADMITTED_VK_DEPTH],
}

impl SettleSpineTipVerifiedArgs {
    pub const BODY_LEN: usize =
        SpineTipFields::LEN
            + 32
            + 1
            + 32 * ADMITTED_VK_DEPTH
            + 8
            + 1
            + 1
            + 4
            + 8
            + 32
            + 32
            + 32
            + 1
            + 32 * ADMITTED_VK_DEPTH;

    pub fn encode(&self) -> [u8; 1 + Self::BODY_LEN] {
        let mut o = [0u8; 1 + Self::BODY_LEN];
        o[0] = ix::SETTLE_SPINE_TIP_VERIFIED;
        let mut at = 1;
        o[at..at + SpineTipFields::LEN].copy_from_slice(&self.fields.to_bytes());
        at += SpineTipFields::LEN;
        o[at..at + 32].copy_from_slice(&self.validity_vk_digest);
        at += 32;
        o[at] = self.vk_index;
        at += 1;
        for sib in &self.vk_path {
            o[at..at + 32].copy_from_slice(sib);
            at += 32;
        }
        o[at..at + 8].copy_from_slice(&self.source_domain_id.to_le_bytes());
        at += 8;
        o[at] = self.receipt_mode as u8;
        o[at + 1] = self.min_tier;
        at += 2;
        o[at..at + 4].copy_from_slice(&self.pkf_epoch_after.to_le_bytes());
        at += 4;
        o[at..at + 8].copy_from_slice(&self.pkf_b_acc_after.to_le_bytes());
        at += 8;
        o[at..at + 32].copy_from_slice(&self.pkf_cm_acc_digest);
        at += 32;
        o[at..at + 32].copy_from_slice(&self.pkf_u_acc_digest);
        at += 32;
        o[at..at + 32].copy_from_slice(&self.tip_validity_vk_digest);
        at += 32;
        o[at] = self.tip_vk_index;
        at += 1;
        for sib in &self.tip_vk_path {
            o[at..at + 32].copy_from_slice(sib);
            at += 32;
        }
        o
    }

    pub fn decode(body: &[u8]) -> Option<Self> {
        if body.len() != Self::BODY_LEN {
            return None;
        }
        let mut at = 0;
        let fields = SpineTipFields::from_bytes(&body[at..at + SpineTipFields::LEN])?;
        at += SpineTipFields::LEN;
        let validity_vk_digest = rd32(body, at);
        at += 32;
        let vk_index = body[at];
        at += 1;
        let mut vk_path = [[0u8; 32]; ADMITTED_VK_DEPTH];
        for sib in vk_path.iter_mut() {
            *sib = rd32(body, at);
            at += 32;
        }
        let source_domain_id = rd64(body, at);
        at += 8;
        let receipt_mode = ValidityReceiptMode::from_u8(body[at])?;
        let min_tier = body[at + 1];
        at += 2;
        let pkf_epoch_after = rd32u(body, at);
        at += 4;
        let pkf_b_acc_after = rd64(body, at);
        at += 8;
        let pkf_cm_acc_digest = rd32(body, at);
        at += 32;
        let pkf_u_acc_digest = rd32(body, at);
        at += 32;
        let tip_validity_vk_digest = rd32(body, at);
        at += 32;
        let tip_vk_index = body[at];
        at += 1;
        let mut tip_vk_path = [[0u8; 32]; ADMITTED_VK_DEPTH];
        for sib in tip_vk_path.iter_mut() {
            *sib = rd32(body, at);
            at += 32;
        }
        Some(Self {
            fields,
            validity_vk_digest,
            vk_index,
            vk_path,
            source_domain_id,
            receipt_mode,
            min_tier,
            pkf_epoch_after,
            pkf_b_acc_after,
            pkf_cm_acc_digest,
            pkf_u_acc_digest,
            tip_validity_vk_digest,
            tip_vk_index,
            tip_vk_path,
        })
    }

    /// Derive the deterministic expected `PQVERF02` `statements_root` for standalone
    /// `DirectValidity` whole-tip settlement. Unconditionally rejects raw standalone
    /// `PikkuFoldAccum` (`C3` guard — use [`Self::expected_paired_statements_roots`] when pairing
    /// a `PikkuFold` accumulator with a verified whole-tip `VerifiedTipCircuit` stage!).
    pub fn expected_statements_root(
        &self,
        vault: &[u8; 32],
        spine_id: &[u8; 32],
    ) -> Result<[u8; 32], SpineError> {
        if self.source_domain_id != self.fields.source_domain_id {
            return Err(SpineError::InvalidTip);
        }
        if is_zero(&self.validity_vk_digest)
            || is_zero(&self.fields.tip_root)
            || is_zero(&self.fields.outbox_root)
            || is_zero(&self.fields.nft_root)
            || is_zero(&self.fields.agent_state_root)
        {
            return Err(SpineError::ZeroSentinel);
        }
        match self.receipt_mode {
            ValidityReceiptMode::DirectValidity => {
                if self.pkf_epoch_after != 0
                    || self.pkf_b_acc_after != 0
                    || !is_zero(&self.pkf_cm_acc_digest)
                    || !is_zero(&self.pkf_u_acc_digest)
                    || !is_zero(&self.tip_validity_vk_digest)
                {
                    return Err(SpineError::InvalidResponse);
                }
                let stmts = spine_tip_validity_statements_root(
                    vault,
                    spine_id,
                    &self.fields,
                    self.source_domain_id,
                );
                if is_zero(&stmts) {
                    return Err(SpineError::ZeroSentinel);
                }
                Ok(stmts)
            }
            ValidityReceiptMode::PikkuFoldAccum => {
                // Standalone unconstrained `PikkuFoldAccum` CANNOT settle `SpineTipFields` (`C3`).
                Err(SpineError::InvalidResponse)
            }
        }
    }

    /// Derive BOTH expected `PQVERF02` `statements_root`s `(pkf_stmt, direct_tip_stmt)` for
    /// paired `PikkuFoldAccum + VerifiedTipCircuit` settlement (`C3`):
    /// requires a distinct non-zero admitted `tip_validity_vk_digest != validity_vk_digest` so a
    /// generic PKA fold can never stand in for the whole-tip transition proof!
    pub fn expected_paired_statements_roots(
        &self,
        vault: &[u8; 32],
        spine_id: &[u8; 32],
    ) -> Result<([u8; 32], [u8; 32]), SpineError> {
        if self.receipt_mode != ValidityReceiptMode::PikkuFoldAccum {
            return Err(SpineError::InvalidResponse);
        }
        if self.source_domain_id != self.fields.source_domain_id {
            return Err(SpineError::InvalidTip);
        }
        if is_zero(&self.validity_vk_digest)
            || is_zero(&self.tip_validity_vk_digest)
            || is_zero(&self.fields.tip_root)
            || is_zero(&self.fields.outbox_root)
            || is_zero(&self.fields.nft_root)
            || is_zero(&self.fields.agent_state_root)
            || self.pkf_epoch_after == 0
            || self.pkf_b_acc_after == 0
            || is_zero(&self.pkf_cm_acc_digest)
            || is_zero(&self.pkf_u_acc_digest)
        {
            return Err(SpineError::ZeroSentinel);
        }
        if ct_eq(&self.validity_vk_digest, &self.tip_validity_vk_digest) {
            return Err(SpineError::InvalidResponse);
        }
        let tip_stmt = spine_tip_validity_statements_root(
            vault,
            spine_id,
            &self.fields,
            self.source_domain_id,
        );
        let pkf_stmt = spine_tip_pikkufold_statements_root(
            vault,
            spine_id,
            &self.fields,
            self.source_domain_id,
            self.pkf_epoch_after,
            self.pkf_b_acc_after,
            &self.pkf_cm_acc_digest,
            &self.pkf_u_acc_digest,
        );
        if is_zero(&tip_stmt) || is_zero(&pkf_stmt) {
            return Err(SpineError::ZeroSentinel);
        }
        Ok((pkf_stmt, tip_stmt))
    }
}

// =================================================================================================
// Universal `Anchorcall` & `Powercall` Solana SBF Wire Codecs & Accounts (`104..=108`)
// =================================================================================================

/// Single-use replay marker PDA `[SEED_POWERCALL_PORT, vault, port_key]` (`DRGPCP01`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PowercallPortRecord {
    pub vault: [u8; 32],
    pub port_key: [u8; 32],
    pub port_digest48: [u8; 48],
    pub bump: u8,
}

impl PowercallPortRecord {
    pub const LEN: usize = 8 + 32 + 32 + 48 + 1;

    pub fn pack(&self, dst: &mut [u8]) -> Option<()> {
        let d = dst.get_mut(..Self::LEN)?;
        d[..8].copy_from_slice(&POWERCALL_PORT_DISC);
        d[8..40].copy_from_slice(&self.vault);
        d[40..72].copy_from_slice(&self.port_key);
        d[72..120].copy_from_slice(&self.port_digest48);
        d[120] = self.bump;
        Some(())
    }

    pub fn unpack(src: &[u8]) -> Option<Self> {
        if src.len() != Self::LEN || src[..8] != POWERCALL_PORT_DISC {
            return None;
        }
        let mut port_digest48 = [0u8; 48];
        port_digest48.copy_from_slice(&src[72..120]);
        Some(Self {
            vault: rd32(src, 8),
            port_key: rd32(src, 40),
            port_digest48,
            bump: src[120],
        })
    }
}

/// `POWERCALL_CONSUME_PORT` (`104`) body: synchronous atomic port consumption via CPI.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PowercallConsumePortArgs {
    pub class_or_book_id: [u8; 32],
    pub expected_public_ctx_hash: [u8; 32],
    pub port_digest48: [u8; 48],
    pub vk_index: u8,
    pub vk_path: [[u8; 32]; ADMITTED_VK_DEPTH],
}

impl PowercallConsumePortArgs {
    pub const BODY_LEN: usize = 32 + 32 + 48 + 1 + 32 * ADMITTED_VK_DEPTH;

    pub fn encode(&self) -> [u8; 1 + Self::BODY_LEN] {
        let mut o = [0u8; 1 + Self::BODY_LEN];
        o[0] = ix::POWERCALL_CONSUME_PORT;
        o[1..33].copy_from_slice(&self.class_or_book_id);
        o[33..65].copy_from_slice(&self.expected_public_ctx_hash);
        o[65..113].copy_from_slice(&self.port_digest48);
        o[113] = self.vk_index;
        let mut at = 114;
        for sib in &self.vk_path {
            o[at..at + 32].copy_from_slice(sib);
            at += 32;
        }
        o
    }

    pub fn decode(body: &[u8]) -> Option<Self> {
        if body.len() != Self::BODY_LEN {
            return None;
        }
        let mut port_digest48 = [0u8; 48];
        port_digest48.copy_from_slice(&body[64..112]);
        let mut vk_path = [[0u8; 32]; ADMITTED_VK_DEPTH];
        let mut at = 113;
        for sib in vk_path.iter_mut() {
            *sib = rd32(body, at);
            at += 32;
        }
        Some(Self {
            class_or_book_id: rd32(body, 0),
            expected_public_ctx_hash: rd32(body, 32),
            port_digest48,
            vk_index: body[112],
            vk_path,
        })
    }

    pub fn port_key(&self, vault: &[u8; 32]) -> Result<[u8; 32], SpineError> {
        if is_zero(&self.class_or_book_id)
            || is_zero(&self.expected_public_ctx_hash)
            || self.port_digest48.iter().all(|&b| b == 0)
        {
            return Err(SpineError::ZeroSentinel);
        }
        Ok(keccak_cat(&[
            PC_PORT_DOMAIN,
            vault,
            &self.class_or_book_id,
            &self.expected_public_ctx_hash,
            &self.port_digest48,
        ]))
    }
}

/// Asynchronous `Powercall` escrow PDA `[SEED_POWERCALL_ASYNC, vault, soon_id_le8]` (`DRGPCA01`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PowercallAsyncEscrow {
    pub vault: [u8; 32],
    pub soon_id: u64,
    pub caller: [u8; 32],
    pub target_cell_or_class: [u8; 32],
    pub callback_recipient: [u8; 32],
    pub attached_lamports: u64,
    pub min_return_lamports: u64,
    pub expiry_slot: u64,
    pub req_port_digest48: [u8; 48],
    pub bump: u8,
}

impl PowercallAsyncEscrow {
    pub const LEN: usize = 8 + 32 + 8 + 32 + 32 + 32 + 8 + 8 + 8 + 48 + 1;

    pub fn pack(&self, dst: &mut [u8]) -> Option<()> {
        let d = dst.get_mut(..Self::LEN)?;
        d[..8].copy_from_slice(&POWERCALL_ASYNC_DISC);
        d[8..40].copy_from_slice(&self.vault);
        d[40..48].copy_from_slice(&self.soon_id.to_le_bytes());
        d[48..80].copy_from_slice(&self.caller);
        d[80..112].copy_from_slice(&self.target_cell_or_class);
        d[112..144].copy_from_slice(&self.callback_recipient);
        d[144..152].copy_from_slice(&self.attached_lamports.to_le_bytes());
        d[152..160].copy_from_slice(&self.min_return_lamports.to_le_bytes());
        d[160..168].copy_from_slice(&self.expiry_slot.to_le_bytes());
        d[168..216].copy_from_slice(&self.req_port_digest48);
        d[216] = self.bump;
        Some(())
    }

    pub fn unpack(src: &[u8]) -> Option<Self> {
        if src.len() != Self::LEN || src[..8] != POWERCALL_ASYNC_DISC {
            return None;
        }
        let mut req_port_digest48 = [0u8; 48];
        req_port_digest48.copy_from_slice(&src[168..216]);
        Some(Self {
            vault: rd32(src, 8),
            soon_id: rd64(src, 40),
            caller: rd32(src, 48),
            target_cell_or_class: rd32(src, 80),
            callback_recipient: rd32(src, 112),
            attached_lamports: rd64(src, 144),
            min_return_lamports: rd64(src, 152),
            expiry_slot: rd64(src, 160),
            req_port_digest48,
            bump: src[216],
        })
    }
}

/// `POWERCALL_SEND_ASYNC` (`105`) body.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PowercallSendAsyncArgs {
    pub soon_id: u64,
    pub target_cell_or_class: [u8; 32],
    pub method_tag: [u8; 32],
    pub payload_hash: [u8; 32],
    pub attached_lamports: u64,
    pub min_return_lamports: u64,
    pub expiry_slot: u64,
    pub callback_recipient: [u8; 32],
}

impl PowercallSendAsyncArgs {
    pub const BODY_LEN: usize = 8 + 32 + 32 + 32 + 8 + 8 + 8 + 32;

    pub fn encode(&self) -> [u8; 1 + Self::BODY_LEN] {
        let mut o = [0u8; 1 + Self::BODY_LEN];
        o[0] = ix::POWERCALL_SEND_ASYNC;
        o[1..9].copy_from_slice(&self.soon_id.to_le_bytes());
        o[9..41].copy_from_slice(&self.target_cell_or_class);
        o[41..73].copy_from_slice(&self.method_tag);
        o[73..105].copy_from_slice(&self.payload_hash);
        o[105..113].copy_from_slice(&self.attached_lamports.to_le_bytes());
        o[113..121].copy_from_slice(&self.min_return_lamports.to_le_bytes());
        o[121..129].copy_from_slice(&self.expiry_slot.to_le_bytes());
        o[129..161].copy_from_slice(&self.callback_recipient);
        o
    }

    pub fn decode(body: &[u8]) -> Option<Self> {
        if body.len() != Self::BODY_LEN {
            return None;
        }
        Some(Self {
            soon_id: rd64(body, 0),
            target_cell_or_class: rd32(body, 8),
            method_tag: rd32(body, 40),
            payload_hash: rd32(body, 72),
            attached_lamports: rd64(body, 104),
            min_return_lamports: rd64(body, 112),
            expiry_slot: rd64(body, 120),
            callback_recipient: rd32(body, 128),
        })
    }

    pub fn request_port_digest48(&self, vault: &[u8; 32], caller: &[u8; 32]) -> Result<[u8; 48], SpineError> {
        if self.soon_id == 0
            || is_zero(&self.target_cell_or_class)
            || is_zero(&self.method_tag)
            || is_zero(&self.callback_recipient)
        {
            return Err(SpineError::ZeroSentinel);
        }
        let lo = keccak_cat(&[
            PC_REQ_LO_DOMAIN,
            vault,
            &self.soon_id.to_le_bytes(),
            caller,
            &self.target_cell_or_class,
            &self.method_tag,
            &self.payload_hash,
            &self.attached_lamports.to_le_bytes(),
            &self.min_return_lamports.to_le_bytes(),
            &self.expiry_slot.to_le_bytes(),
            &self.callback_recipient,
        ]);
        let hi_full = keccak_cat(&[PC_REQ_HI_DOMAIN, &lo, &self.soon_id.to_le_bytes()]);
        let mut out = [0u8; 48];
        out[..32].copy_from_slice(&lo);
        out[32..48].copy_from_slice(&hi_full[..16]);
        Ok(out)
    }
}

/// `FULFILL_POWERCALL` (`106`) body: Zoe-offer-safe async callback fulfillment.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FulfillPowercallArgs {
    pub soon_id: u64,
    pub return_lamports: u64,
    pub response_port_digest48: [u8; 48],
    pub vk_digest: [u8; 32],
    pub vk_index: u8,
    pub vk_path: [[u8; 32]; ADMITTED_VK_DEPTH],
}

impl FulfillPowercallArgs {
    pub const BODY_LEN: usize = 8 + 8 + 48 + 32 + 1 + 32 * ADMITTED_VK_DEPTH;

    pub fn encode(&self) -> [u8; 1 + Self::BODY_LEN] {
        let mut o = [0u8; 1 + Self::BODY_LEN];
        o[0] = ix::FULFILL_POWERCALL;
        o[1..9].copy_from_slice(&self.soon_id.to_le_bytes());
        o[9..17].copy_from_slice(&self.return_lamports.to_le_bytes());
        o[17..65].copy_from_slice(&self.response_port_digest48);
        o[65..97].copy_from_slice(&self.vk_digest);
        o[97] = self.vk_index;
        let mut at = 98;
        for sib in &self.vk_path {
            o[at..at + 32].copy_from_slice(sib);
            at += 32;
        }
        o
    }

    pub fn decode(body: &[u8]) -> Option<Self> {
        if body.len() != Self::BODY_LEN {
            return None;
        }
        let mut response_port_digest48 = [0u8; 48];
        response_port_digest48.copy_from_slice(&body[16..64]);
        let mut vk_path = [[0u8; 32]; ADMITTED_VK_DEPTH];
        let mut at = 97;
        for sib in vk_path.iter_mut() {
            *sib = rd32(body, at);
            at += 32;
        }
        Some(Self {
            soon_id: rd64(body, 0),
            return_lamports: rd64(body, 8),
            response_port_digest48,
            vk_digest: rd32(body, 64),
            vk_index: body[96],
            vk_path,
        })
    }

    pub fn statements_root(&self, vault: &[u8; 32], req_port_digest48: &[u8; 48]) -> Result<[u8; 32], SpineError> {
        if self.soon_id == 0
            || is_zero(&self.vk_digest)
            || self.response_port_digest48.iter().all(|&b| b == 0)
        {
            return Err(SpineError::ZeroSentinel);
        }
        Ok(keccak_cat(&[
            PC_FULFILL_DOMAIN,
            vault,
            &self.soon_id.to_le_bytes(),
            req_port_digest48,
            &self.response_port_digest48,
            &self.return_lamports.to_le_bytes(),
        ]))
    }
}

/// `EXECUTE_ANCHORCALL` (`108`) body: canonical 4-verb Lair -> Solana Anchorcall downcall.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ExecuteAnchorcallSolArgs {
    pub state_root: [u8; 32],
    pub era: u64,
    pub eternal_gap_root: [u8; 32],
    pub mortal_wheel_root: [u8; 32],
    pub nullifier: [u8; 32],
    pub nullifier_expiry_era: u64,
    pub emit_commit: [u8; 32],
    pub da_payload_root: [u8; 32],
    pub ptlc_signal_digest: [u8; 32],
    pub lamports_out: u64,
    pub vk_kernel: [u8; 32],
    pub vk_index: u8,
    pub vk_path: [[u8; 32]; ADMITTED_VK_DEPTH],
}

impl ExecuteAnchorcallSolArgs {
    pub const BODY_LEN: usize = 32 * 8 + 8 * 3 + 1 + 32 * ADMITTED_VK_DEPTH;

    pub fn encode(&self) -> [u8; 1 + Self::BODY_LEN] {
        let mut o = [0u8; 1 + Self::BODY_LEN];
        o[0] = ix::EXECUTE_ANCHORCALL;
        let mut at = 1;
        for f in [
            &self.state_root,
            &self.eternal_gap_root,
            &self.mortal_wheel_root,
            &self.nullifier,
            &self.emit_commit,
            &self.da_payload_root,
            &self.ptlc_signal_digest,
            &self.vk_kernel,
        ] {
            o[at..at + 32].copy_from_slice(f);
            at += 32;
        }
        o[at..at + 8].copy_from_slice(&self.era.to_le_bytes());
        o[at + 8..at + 16].copy_from_slice(&self.nullifier_expiry_era.to_le_bytes());
        o[at + 16..at + 24].copy_from_slice(&self.lamports_out.to_le_bytes());
        at += 24;
        o[at] = self.vk_index;
        at += 1;
        for sib in &self.vk_path {
            o[at..at + 32].copy_from_slice(sib);
            at += 32;
        }
        o
    }

    pub fn decode(body: &[u8]) -> Option<Self> {
        if body.len() != Self::BODY_LEN {
            return None;
        }
        let mut at = 256;
        let era = rd64(body, at);
        let nullifier_expiry_era = rd64(body, at + 8);
        let lamports_out = rd64(body, at + 16);
        at += 24;
        let vk_index = body[at];
        at += 1;
        let mut vk_path = [[0u8; 32]; ADMITTED_VK_DEPTH];
        for sib in vk_path.iter_mut() {
            *sib = rd32(body, at);
            at += 32;
        }
        Some(Self {
            state_root: rd32(body, 0),
            eternal_gap_root: rd32(body, 32),
            mortal_wheel_root: rd32(body, 64),
            nullifier: rd32(body, 96),
            emit_commit: rd32(body, 128),
            da_payload_root: rd32(body, 160),
            ptlc_signal_digest: rd32(body, 192),
            vk_kernel: rd32(body, 224),
            era,
            nullifier_expiry_era,
            lamports_out,
            vk_index,
            vk_path,
        })
    }

    /// The statement the kernel proof of this anchorcall must verify, against the vault's
    /// finalized tip `pinned`. The anchorcall reads the roots the vault has pinned: its `era` must
    /// be the finalized height, and the finalized tip root, taken from the vault and never from
    /// the caller, is packed into the statement, so a proof made against any other tip does not
    /// verify. An anchorcall moves no tip; tips move only by `ASSERT_SPINE_TIP` and its
    /// finalization, or by `SETTLE_SPINE_TIP_VERIFIED`, each of which checks `prev_tip_root`
    /// against the finalized one (`ZkSpineVault::admit_tip`).
    pub fn statements_root(
        &self,
        vault: &[u8; 32],
        recipient: &[u8; 32],
        pinned: &ZkSpineVault,
    ) -> Result<[u8; 32], SpineError> {
        if is_zero(&self.state_root) || is_zero(&self.nullifier) || is_zero(&self.vk_kernel) {
            return Err(SpineError::ZeroSentinel);
        }
        if self.nullifier_expiry_era != 0 && self.nullifier_expiry_era < self.era {
            return Err(SpineError::Window);
        }
        if self.era != pinned.finalized_height {
            return Err(SpineError::InvalidTip);
        }
        Ok(keccak_cat(&[
            ANCHORCALL_SOL_DOMAIN,
            vault,
            &pinned.finalized_tip_root,
            &self.vk_kernel,
            &self.state_root,
            &self.era.to_le_bytes(),
            &self.eternal_gap_root,
            &self.mortal_wheel_root,
            &self.nullifier,
            &self.nullifier_expiry_era.to_le_bytes(),
            &self.emit_commit,
            &self.da_payload_root,
            &self.ptlc_signal_digest,
            recipient,
            &self.lamports_out.to_le_bytes(),
        ]))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::pool_spend::{SparseQuadPoolTree, POOL_QUAD_DEPTH};
    use crate::spine_outbox::SpineOutboxTree;

    const VAULT: [u8; 32] = [0x7A; 32];

    fn admitted() -> AdmittedLaneVks {
        AdmittedLaneVks::new(&[[0xA0; 32], [0xA1; 32], [0xA3; 32], [0xA4; 32]]).unwrap()
    }

    fn rules_on(rail: u8) -> SpineVaultRules {
        SpineVaultRules {
            spine_id: [0x51; 32],
            agent_bushel_id: 7,
            agent_instance_id: 9,
            verifier_program: [0xE7; 32],
            outbox_vk_digest: [0x5C; 32],
            challenge_window_slots: MIN_SPINE_WINDOW_SLOTS,
            asserter_bond_lamports: 1_000_000_000,
            challenger_bond_lamports: 100_000_000,
            genesis_tip_root: [0x60; 32],
            admitted_lane_vk_root: admitted().root(),
            genesis_agent_state_root: [0x61; 32],
            outbox_rail: rail,
        }
    }

    fn rules() -> SpineVaultRules {
        rules_on(outbox_rail::POOL_QUAD)
    }

    fn pay(i: u8, amount: u64) -> Option<OutboxPayout> {
        Some(OutboxPayout { recipient: [0xC0 + i; 32], amount_lamports: amount, payout_nonce: [0xD0 + i; 32] })
    }

    fn objects() -> Vec<SpineObject> {
        (0..5u8)
            .map(|i| SpineObject {
                vk_digest: if i == 2 { [0; 32] } else { [0xA0 + i; 32] },
                nullifier: if i == 2 { [0; 32] } else { [0x30 + i * 7; 32] },
                post_agent_state: if i == 2 { [0; 32] } else { [0x70 + i; 32] },
                payout: if i == 2 { None } else { pay(i, 1_000 * (i as u64 + 1)) },
            })
            .collect()
    }

    fn pool() -> SparseQuadPoolTree {
        SparseQuadPoolTree::new(POOL_QUAD_DEPTH).unwrap()
    }

    fn seal_nf_for(v: &ZkSpineVault) -> [u8; 32] {
        deterministic_seal_nullifier(&v.finalized_tip_root, v.finalized_height + 1)
    }

    fn block() -> (SpineBlock, ZkSpineVault) {
        let v = ZkSpineVault::genesis(rules(), 1).unwrap();
        let mut nft = SpineNftTree::new();
        let b = SpineBlock::build(&VAULT, &v, &objects(), &seal_nf_for(&v), &mut nft, &mut pool()).unwrap();
        (b, v)
    }

    #[test]
    fn codecs_round_trip_at_their_lengths() {
        let r = rules();
        assert_eq!(SpineVaultRules::from_bytes(&r.to_bytes()), Some(r));
        let args = InitSpineVaultArgs { rules: r, initial_deposit: 5 };
        assert_eq!(InitSpineVaultArgs::decode(&args.encode()[1..]), Some(args));

        let mut v = ZkSpineVault::genesis(r, 254).unwrap();
        v.outbox_ring[3] = [7; 32];
        v.total_slashed_in = 11;
        v.finalized_outbox_count = 13;
        let mut buf = [0u8; ZkSpineVault::LEN];
        v.pack(&mut buf).unwrap();
        assert_eq!(ZkSpineVault::unpack(&buf), Some(v));

        let (b, _) = block();
        assert_eq!(SpineTipFields::from_bytes(&b.fields.to_bytes()), Some(b.fields));
        let t = SpineTipAssertion {
            vault: [1; 32],
            seq: 3,
            asserter: [2; 32],
            height: 1,
            fields: b.fields,
            asserted_slot: 77,
            challenge_deadline_slot: 99,
            bond_lamports: 1_000,
            open_challenges: 2,
            answered_faults: [0x5A; SPINE_FAULT_CODES / 8],
            status: tip_status::PENDING,
            bump: 251,
        };
        let mut buf = [0u8; SpineTipAssertion::LEN];
        t.pack(&mut buf).unwrap();
        assert_eq!(SpineTipAssertion::unpack(&buf), Some(t));

        let c = SpineChallenge {
            tip: [3; 32],
            challenger: [4; 32],
            fault: FaultKind::OutboxAppend { step_idx: 63 },
            opened_slot: 1,
            respond_deadline_slot: 2,
            bond_lamports: 3,
            bump: 4,
        };
        let mut buf = [0u8; SpineChallenge::LEN];
        c.pack(&mut buf).unwrap();
        assert_eq!(SpineChallenge::unpack(&buf), Some(c));

        let w = b.gap_witnesses[0].unwrap();
        assert_eq!(NftGapWitness::from_bytes(&w.to_bytes()), Some(w));
        assert_eq!(LaneOpening::from_bytes(&b.opening(5).to_bytes()), Some(b.opening(5)));
        let ans = b.object_answer(3, &admitted());
        assert_eq!(ObjectLaneAnswer::from_bytes(&ans.to_bytes()), Some(ans));
        // The object answer fits one transaction next to its eight accounts.
        assert!(1 + ObjectLaneAnswer::LEN + 9 * 32 + 64 + 3 + 32 + 16 <= 1232);
    }

    #[test]
    fn fault_codes_cover_exactly_the_lanes_each_fault_can_name() {
        assert_eq!(FaultKind::from_code([1, 0]), Some(FaultKind::ReceiptHeaderFold));
        assert_eq!(FaultKind::from_code([1, 1]), None);
        assert!(FaultKind::from_code([2, 63]).is_some());
        assert_eq!(FaultKind::from_code([2, 64]), None);
        assert!(FaultKind::from_code([3, 62]).is_some());
        assert_eq!(FaultKind::from_code([3, 63]), None, "the seal has no object proof");
        assert_eq!(FaultKind::from_code([4, 63]), Some(FaultKind::OutboxAppend { step_idx: 63 }));
        assert_eq!(FaultKind::from_code([4, 64]), None);
        assert_eq!(FaultKind::from_code([0, 0]), None);
    }

    #[test]
    fn rules_refuse_degenerate_values_and_move_the_address_seed() {
        let r = rules();
        assert_eq!(r.validate(), Ok(()));
        assert_eq!(rules_on(outbox_rail::PREFIX_SPINE_SLBC).validate(), Ok(()));
        for bad in [
            SpineVaultRules { verifier_program: [0; 32], ..r },
            SpineVaultRules { outbox_vk_digest: [0; 32], ..r },
            SpineVaultRules { genesis_tip_root: [0; 32], ..r },
            SpineVaultRules { admitted_lane_vk_root: [0; 32], ..r },
            SpineVaultRules { genesis_agent_state_root: [0; 32], ..r },
            SpineVaultRules { outbox_rail: 0, ..r },
            SpineVaultRules { outbox_rail: 3, ..r },
            SpineVaultRules { challenge_window_slots: MIN_SPINE_WINDOW_SLOTS - 1, ..r },
            SpineVaultRules { asserter_bond_lamports: MIN_ASSERTER_BOND_LAMPORTS - 1, ..r },
            SpineVaultRules { challenger_bond_lamports: MIN_CHALLENGER_RESPONSE_BOND - 1, ..r },
        ] {
            assert_eq!(bad.validate(), Err(SpineError::InvalidAccount));
            assert_ne!(bad.digest(), r.digest());
        }
    }

    #[test]
    fn a_tip_bond_covers_the_value_it_moves() {
        let r = rules();
        assert_eq!(r.tip_bond(0), r.asserter_bond_lamports);
        assert_eq!(r.tip_bond(r.asserter_bond_lamports - 1), r.asserter_bond_lamports);
        assert_eq!(r.tip_bond(50 * r.asserter_bond_lamports), 50 * r.asserter_bond_lamports);
        assert!(r.tip_bond(u64::MAX) >= MIN_ASSERTER_BOND_LAMPORTS.max(u64::MAX));
    }

    #[test]
    fn an_honest_block_answers_every_fault_on_both_rails() {
        let (b, v) = block();
        assert!(b.fields.root_matches());
        assert_eq!(b.fields.payouts_total, 1_000 + 2_000 + 4_000 + 5_000);
        assert_eq!(b.fields.outbox_count, 4);
        assert_eq!(b.fields.agent_state_root, [0x74; 32]);
        assert_eq!(verify_header_fold(&b.fields, &b.header_fold_evidence()), Ok(()));
        for i in 0..SPINE_LANES {
            assert_eq!(
                verify_nft_gap_step(&b.fields, &v.finalized_nft_root, i as u8, &b.nft_gap_evidence(i)),
                Ok(()),
                "step {i}"
            );
            assert_eq!(
                verify_outbox_append_step(
                    &VAULT,
                    &v.rules,
                    &b.fields,
                    &v.finalized_outbox_state(),
                    i as u8,
                    &b.outbox_append_evidence(i)
                ),
                Ok(()),
                "outbox step {i}"
            );
        }
        for i in 0..SPINE_SEAL_LANE {
            let ob = object_lane_obligation(&VAULT, &v.rules, &b.fields, i as u8, &b.object_answer(i, &admitted())).unwrap();
            let lane = b.lanes[i];
            assert_eq!(ob.is_some(), lane.vk_digest != [0; 32], "lane {i}");
            if let Some((vk, stmt)) = ob {
                assert_eq!((vk, stmt), (lane.vk_digest, b.lane_statement(&v.rules, i)));
            }
        }

        // The prefix-spine rail: the same block appended to a binary 50 B tree.
        let v = ZkSpineVault::genesis(rules_on(outbox_rail::PREFIX_SPINE_SLBC), 1).unwrap();
        let mut tree = SpineOutboxTree::new();
        assert_eq!(tree.root32(), v.finalized_outbox_root);
        let b = SpineBlock::build(&VAULT, &v, &objects(), &seal_nf_for(&v), &mut SpineNftTree::new(), &mut tree).unwrap();
        for i in 0..SPINE_LANES {
            assert_eq!(
                verify_outbox_append_step(&VAULT, &v.rules, &b.fields, &v.finalized_outbox_state(), i as u8, &b.outbox_append_evidence(i)),
                Ok(()),
                "slbc outbox step {i}"
            );
        }
        assert_eq!(b.fields.outbox_root, tree.root32());
    }

    /// Review 2026-12-08 section 1.1: one lane under a key the asserter registered itself, an
    /// outbox holding a note to the asserter, and `payouts_total` the vault's whole balance. Each
    /// of the four bindings leaves that tip a fault it cannot answer.
    #[test]
    fn a_self_made_lane_key_and_self_paying_outbox_have_no_answer() {
        let v = ZkSpineVault::genesis(rules(), 1).unwrap();
        let thief = [0xEE; 32];
        let self_made = [0x5E; 32];
        let fake = [SpineObject {
            vk_digest: self_made,
            nullifier: [0x31; 32],
            post_agent_state: [0x99; 32],
            payout: Some(OutboxPayout { recipient: thief, amount_lamports: 900_000_000_000, payout_nonce: [1; 32] }),
        }];
        let b = SpineBlock::build(&VAULT, &v, &fake, &seal_nf_for(&v), &mut SpineNftTree::new(), &mut pool()).unwrap();
        // Internally consistent: faults 1, 2 and 4 all answer...
        assert_eq!(verify_header_fold(&b.fields, &b.header_fold_evidence()), Ok(()));
        // ...but the lane's key is not admitted, so fault 3 has no answer, whatever path is given.
        let mut ans = b.object_answer(0, &admitted());
        assert_eq!(object_lane_obligation(&VAULT, &v.rules, &b.fields, 0, &ans), Err(SpineError::InvalidResponse));
        let (idx, path) = admitted().path(&[0xA0; 32]).unwrap();
        ans.admit_index = idx;
        ans.admit_path = path;
        assert_eq!(object_lane_obligation(&VAULT, &v.rules, &b.fields, 0, &ans), Err(SpineError::InvalidResponse));
        // A self-made tree that does admit it is another vault's rules.
        let own = AdmittedLaneVks::new(&[self_made]).unwrap();
        assert_ne!(own.root(), v.rules.admitted_lane_vk_root);

        // Under an admitted key, the receipt must be for the lane's own statement: the same proof
        // does not carry another vault's, agent's, payout's or agent step's statement.
        let honest = SpineObject { vk_digest: [0xA0; 32], ..fake[0] };
        let b = SpineBlock::build(&VAULT, &v, &[honest], &seal_nf_for(&v), &mut SpineNftTree::new(), &mut pool()).unwrap();
        let (_, stmt) = object_lane_obligation(&VAULT, &v.rules, &b.fields, 0, &b.object_answer(0, &admitted())).unwrap().unwrap();
        let lane = b.lanes[0];
        let other_agent = SpineVaultRules { agent_instance_id: 10, ..v.rules };
        for (other, what) in [
            (lane_statements_root(&[0x7B; 32], &v.rules, &lane), "vault"),
            (lane_statements_root(&VAULT, &other_agent, &lane), "agent"),
            (lane_statements_root(&VAULT, &v.rules, &SpineLane { payout_lamports: 1, ..lane }), "amount"),
            (lane_statements_root(&VAULT, &v.rules, &SpineLane { payout_commitment: [3; 32], ..lane }), "payout"),
            (lane_statements_root(&VAULT, &v.rules, &SpineLane { post_agent_state: [3; 32], ..lane }), "agent step"),
            (lane_statements_root(&VAULT, &v.rules, &SpineLane { prev_agent_state: [3; 32], ..lane }), "lineage"),
            (lane_statements_root(&VAULT, &v.rules, &SpineLane { nullifier: [3; 32], ..lane }), "nullifier"),
        ] {
            assert_ne!(other, stmt, "{what}");
        }

        // The maximal-liability pin: the lanes claim the payout but the outbox stays empty, every
        // lane (and the seal, and the tip) naming the empty outbox. Fault 1 answers; the paying
        // lane's fault 4 step has no answer, whatever witness is staged.
        let mut pinned = b.clone();
        let empty_state = v.finalized_outbox_state();
        for lane in pinned.lanes.iter_mut() {
            lane.post_outbox_state = empty_state;
        }
        pinned.leaves = core::array::from_fn(|i| pinned.lanes[i].leaf(i as u8));
        let (rc, lc) = lane_commitments(&pinned.fields.prev_tip_root, &pinned.leaves);
        pinned.fields = SpineTipFields {
            outbox_root: v.finalized_outbox_root,
            outbox_count: 0,
            receipts_commitment: rc,
            lane_vk_commitment: lc,
            ..b.fields
        };
        pinned.fields.tip_root = spine_tip_root(&pinned.fields);
        assert_eq!(verify_header_fold(&pinned.fields, &pinned.header_fold_evidence()), Ok(()));
        assert_eq!(v.admit_tip(&pinned.fields, pinned.fields.payouts_total), Ok(()));
        let tail = OUTBOX_APPEND_EVIDENCE_NOOP_LEN;
        let mut ev = pinned.outbox_append_evidence(0);
        assert_eq!(ev.len(), outbox_append_evidence_len(outbox_rail::POOL_QUAD).unwrap());
        assert!(verify_outbox_append_step(&VAULT, &v.rules, &pinned.fields, &empty_state, 0, &ev).is_err());
        assert!(verify_outbox_append_step(&VAULT, &v.rules, &pinned.fields, &empty_state, 0, &ev[..tail]).is_err());
        for i in 1..SPINE_LANES {
            assert_eq!(verify_outbox_append_step(&VAULT, &v.rules, &pinned.fields, &empty_state, i as u8, &pinned.outbox_append_evidence(i)), Ok(()));
        }
        // A note to someone else than the lane's commitment names.
        let mut empty_ev = b.outbox_append_evidence(0);
        empty_ev[tail..tail + 32].copy_from_slice(&[0xAB; 32]);
        assert!(verify_outbox_append_step(&VAULT, &v.rules, &b.fields, &v.finalized_outbox_state(), 0, &empty_ev).is_err());
        ev = b.outbox_append_evidence(0);
        assert_eq!(verify_outbox_append_step(&VAULT, &v.rules, &b.fields, &empty_state, 0, &ev), Ok(()));
        // A paying lane answered as a no-op.
        assert!(verify_outbox_append_step(&VAULT, &v.rules, &b.fields, &v.finalized_outbox_state(), 0, &b.outbox_append_evidence(0)[..tail]).is_err());

        // Admission: a tip that starts from another agent state than the vault's is refused.
        let spend = b.fields.payouts_total;
        assert_eq!(v.admit_tip(&b.fields, spend), Ok(()));
        let forked = SpineTipFields { prev_agent_state_root: [0x62; 32], ..b.fields };
        assert_eq!(v.admit_tip(&forked, spend), Err(SpineError::InvalidTip));
    }

    #[test]
    fn a_fraudulent_block_cannot_answer_the_fault_it_commits() {
        let (b, v) = block();
        let genesis = v.finalized_nft_root;
        // Payouts above what the lanes add up to.
        let inflated = SpineTipFields { payouts_total: b.fields.payouts_total + 1, ..b.fields };
        assert_eq!(verify_header_fold(&inflated, &b.header_fold_evidence()), Err(SpineError::InvalidResponse));
        // Another outbox than the seal ends on.
        let other_outbox = SpineTipFields { outbox_root: [0x0C; 32], ..b.fields };
        assert!(verify_header_fold(&other_outbox, &b.header_fold_evidence()).is_err());
        let other_count = SpineTipFields { outbox_count: 5, ..b.fields };
        assert!(verify_header_fold(&other_count, &b.header_fold_evidence()).is_err());
        // Another agent state than the lanes end on, or start from.
        let other_agent = SpineTipFields { agent_state_root: [0x0D; 32], ..b.fields };
        assert!(verify_header_fold(&other_agent, &b.header_fold_evidence()).is_err());
        let other_start = SpineTipFields { prev_agent_state_root: [0x0D; 32], ..b.fields };
        assert!(verify_header_fold(&other_start, &b.header_fold_evidence()).is_err());
        // A tampered lane breaks both commitments.
        let mut ev = b.header_fold_evidence();
        ev[3 * SpineLane::LEN + 224] ^= 1;
        assert!(verify_header_fold(&b.fields, &ev).is_err());

        // A lineage break: lane 1 starting from another state than lane 0 ended on, with the
        // commitments recomputed so only the chain is wrong.
        let mut lanes = b.lanes;
        lanes[1].prev_agent_state = [0x0E; 32];
        let leaves: [[u8; 32]; SPINE_LANES] = core::array::from_fn(|i| lanes[i].leaf(i as u8));
        let (rc, lc) = lane_commitments(&b.fields.prev_tip_root, &leaves);
        let broken = SpineTipFields { receipts_commitment: rc, lane_vk_commitment: lc, ..b.fields };
        let ev: Vec<u8> = lanes.iter().flat_map(|l| l.to_bytes()).collect();
        assert!(verify_header_fold(&broken, &ev).is_err());

        // Step 1 re-inserting step 0's nullifier: no live gap holds it.
        let dup = [SpineObject { nullifier: [0x44; 32], ..objects()[0] }, SpineObject { nullifier: [0x44; 32], payout: pay(9, 1), ..objects()[1] }];
        assert!(SpineBlock::build(&VAULT, &v, &dup, &seal_nf_for(&v), &mut SpineNftTree::new(), &mut pool()).is_none());
        let mut t = SpineNftTree::new();
        t.insert(&[0x44; 32]).unwrap();
        assert!(t.contains(&[0x44; 32]));
        assert!(t.clone().insert(&[0x44; 32]).is_none());
        let state = t.state();
        let w = t.insert(&[0x45; 32]).unwrap();
        assert_eq!(w.low.lo, [0x44; 32]);
        assert!(w.apply(&state, &[0x45; 32]).is_some());
        assert_eq!(w.apply(&state, &[0x44; 32]), None, "a key already present lies in no gap");

        // A step whose witness starts from another state than the previous lane's.
        let mut ev = b.nft_gap_evidence(1);
        ev[SpineLane::OPENING_LEN + 64] ^= 1;
        assert!(verify_nft_gap_step(&b.fields, &genesis, 1, &ev).is_err());
        assert!(verify_nft_gap_step(&b.fields, &[0x77; 32], 0, &b.nft_gap_evidence(0)).is_err());
        // An outbox step from another outbox state than the vault's.
        assert!(verify_outbox_append_step(&VAULT, &v.rules, &b.fields, &[0x77; 32], 0, &b.outbox_append_evidence(0)).is_err());
        // An outbox step of another vault: the commitment names this one.
        assert!(verify_outbox_append_step(&[0x7B; 32], &v.rules, &b.fields, &v.finalized_outbox_state(), 0, &b.outbox_append_evidence(0)).is_err());

        // A filler that pays out or moves the agent state has no answer.
        let fill = b.object_answer(2, &admitted());
        let mut fake = fill;
        fake.opening.lane.payout_lamports = 1;
        assert!(object_lane_obligation(&VAULT, &v.rules, &b.fields, 2, &fake).is_err());
        let mut fake = fill;
        fake.opening.lane.post_agent_state = [1; 32];
        assert!(object_lane_obligation(&VAULT, &v.rules, &b.fields, 2, &fake).is_err());
        // A filler may not carry a payout either when built.
        let filler_pays = [SpineObject { payout: pay(0, 5), ..SpineObject::default() }];
        assert!(SpineBlock::build(&VAULT, &v, &filler_pays, &seal_nf_for(&v), &mut SpineNftTree::new(), &mut pool()).is_none());
        // An opening of another lane.
        assert!(object_lane_obligation(&VAULT, &v.rules, &b.fields, 1, &b.object_answer(0, &admitted())).is_err());
    }

    /// `f` under its own tip root, as `ASSERT_SPINE_TIP` requires.
    fn rooted(f: SpineTipFields) -> SpineTipFields {
        SpineTipFields { tip_root: spine_tip_root(&f), ..f }
    }

    /// `b` edited, with its leaves, both lane commitments and its tip root made again.
    fn recommitted(b: &SpineBlock, edit: impl FnOnce(&mut SpineBlock)) -> SpineBlock {
        let mut b = b.clone();
        edit(&mut b);
        b.leaves = core::array::from_fn(|i| b.lanes[i].leaf(i as u8));
        (b.fields.receipts_commitment, b.fields.lane_vk_commitment) =
            lane_commitments(&b.fields.prev_tip_root, &b.leaves);
        b.fields = rooted(b.fields);
        b
    }

    /// The witness for inserting `nf` into `t` by splitting `low` at `slot`, with both paths made
    /// for that claim, whether or not `t` holds `low` there.
    fn claim_gap(t: &SpineNftTree, slot: u64, low: GapLeaf, nf: [u8; 32]) -> NftGapWitness {
        let mut split = t.clone();
        split.set(slot, GapLeaf { lo: low.lo, hi: nf });
        let n = t.next_free();
        NftGapWitness { pre_root: t.root(), pre_next_free: n, low_slot: slot, low, low_path: t.path(slot), append_path: split.path(n) }
    }

    #[test]
    fn a_gap_witness_neither_reinserts_a_spent_nullifier_nor_drops_one() {
        let spent = [0x44; 32];
        let mut t = SpineNftTree::new();
        t.insert(&spent).unwrap();
        let (below, above) = (GapLeaf { lo: [0; 32], hi: spent }, GapLeaf { lo: spent, hi: NFT_KEY_MAX });
        // The same construction is an insertion for a key that is in the gap.
        let fresh = [0x60; 32];
        let honest = claim_gap(&t, 1, above, fresh);
        assert_eq!(t.clone().insert(&fresh), Some(honest));
        assert!(honest.apply(&t.state(), &fresh).is_some());
        // The two live gaps the spent key ends, and a gap over it that the tree does not hold.
        for (slot, low) in [(1, above), (0, below), (0, GapLeaf::GENESIS)] {
            assert_eq!(claim_gap(&t, slot, low, spent).apply(&t.state(), &spent), None, "{low:?}");
        }
        // Siblings of a tree without the spent key would drop it from the state after the step.
        let erased = NftGapWitness { append_path: SpineNftTree::new().path(t.next_free()), ..honest };
        assert_eq!(erased.apply(&t.state(), &fresh), None);
    }

    #[test]
    fn a_nullifier_step_is_answered_only_from_the_tips_own_lanes() {
        let (b, v) = block();
        let genesis = v.finalized_nft_root;
        // A tip whose lane ends on another state than its insertion reaches.
        let moved = recommitted(&b, |b| b.lanes[0].post_nft_state = [0x5A; 32]);
        assert!(verify_nft_gap_step(&moved.fields, &genesis, 0, &moved.nft_gap_evidence(0)).is_err());
        // `skipped` leaves out lane 0's nullifier. It answers steps 0 and 1 of its own tip, not of
        // `b`'s.
        let skipped = recommitted(&b, |b| {
            let mut t = SpineNftTree::new();
            b.lanes[0].nullifier = [0; 32];
            b.lanes[0].post_nft_state = t.state();
            b.gap_witnesses[0] = None;
            b.gap_witnesses[1] = t.insert(&b.lanes[1].nullifier);
            b.lanes[1].post_nft_state = t.state();
        });
        for i in 0..2 {
            assert_eq!(verify_nft_gap_step(&skipped.fields, &genesis, i, &skipped.nft_gap_evidence(i as usize)), Ok(()));
        }
        assert!(verify_nft_gap_step(&b.fields, &genesis, 0, &skipped.nft_gap_evidence(0)).is_err());
        // A tip that does insert lane 0's nullifier, with a lane 1 that steps from before it: the
        // previous lane that would explain lane 1 is not the tip's.
        let forgets = recommitted(&skipped, |s| s.lanes[0] = b.lanes[0]);
        let mut ev = skipped.nft_gap_evidence(1);
        ev[..SpineLane::OPENING_LEN].copy_from_slice(&forgets.opening(1).to_bytes());
        assert!(verify_nft_gap_step(&forgets.fields, &genesis, 1, &ev).is_err());
        // The seal's state is the tip's.
        let seal = SPINE_SEAL_LANE as u8;
        let other_root = rooted(SpineTipFields { nft_root: [0x0F; 32], ..b.fields });
        assert!(verify_nft_gap_step(&other_root, &genesis, seal, &b.nft_gap_evidence(SPINE_SEAL_LANE)).is_err());
    }

    #[test]
    fn an_outbox_step_is_answered_only_by_the_payout_its_own_lane_commits_to() {
        for rail in [outbox_rail::POOL_QUAD, outbox_rail::PREFIX_SPINE_SLBC] {
            let v = ZkSpineVault::genesis(rules_on(rail), 1).unwrap();
            let build = |objects: &[SpineObject]| {
                let (mut quad, mut slbc) = (pool(), SpineOutboxTree::new());
                let tree: &mut dyn SpineOutboxAppend = if rail == outbox_rail::POOL_QUAD { &mut quad } else { &mut slbc };
                SpineBlock::build(&VAULT, &v, objects, &seal_nf_for(&v), &mut SpineNftTree::new(), tree).unwrap()
            };
            let state = v.finalized_outbox_state();
            let step = |tip: &SpineTipFields, i: usize, ev: &[u8]| {
                verify_outbox_append_step(&VAULT, &v.rules, tip, &state, i as u8, ev)
            };
            let b = build(&objects());
            // The outbox leaf differs from the payout the lane commits to in its recipient only.
            let mut to_other = objects();
            to_other[0].payout.as_mut().unwrap().recipient = [0xC9; 32];
            let other = build(&to_other);
            assert_eq!(step(&other.fields, 0, &other.outbox_append_evidence(0)), Ok(()));
            let diverted = recommitted(&other, |o| o.lanes[0].payout_commitment = b.lanes[0].payout_commitment);
            assert!(step(&diverted.fields, 0, &diverted.outbox_append_evidence(0)).is_err());
            // A lane that commits to a payout but names no amount, so the outbox skips it.
            let unpaid = recommitted(&b, |b| {
                b.lanes[0].payout_lamports = 0;
                b.lanes[0].post_outbox_state = state;
                b.fields.payouts_total -= 1_000;
            });
            assert!(verify_header_fold(&unpaid.fields, &unpaid.header_fold_evidence()).is_err());
            let ev = [&unpaid.opening(0).to_bytes()[..], &[0; SpineLane::OPENING_LEN]].concat();
            assert!(step(&unpaid.fields, 0, &ev).is_err());
            // A lane of another tip, as the step's lane and as the one before it.
            assert!(step(&b.fields, 0, &other.outbox_append_evidence(0)).is_err());
            let forgets = recommitted(&other, |o| o.lanes[0] = b.lanes[0]);
            let mut ev = other.outbox_append_evidence(1);
            assert_eq!(step(&other.fields, 1, &ev), Ok(()));
            ev[..SpineLane::OPENING_LEN].copy_from_slice(&forgets.opening(1).to_bytes());
            assert!(step(&forgets.fields, 1, &ev).is_err());
            // The seal's state is the tip's.
            let other_count = rooted(SpineTipFields { outbox_count: 5, ..b.fields });
            assert!(step(&other_count, SPINE_SEAL_LANE, &b.outbox_append_evidence(SPINE_SEAL_LANE)).is_err());

            // Siblings of another outbox would drop the payouts already made.
            let q = pay(1, 2_000).unwrap();
            let append = |w: &[u8], pre: &[u8; 32]| {
                outbox_leaf_append(rail, &VAULT, &q.recipient, q.amount_lamports, &q.payout_nonce, pre, w)
            };
            let first = &b.outbox_witnesses[0].as_ref().unwrap()[OUTBOX_PAYOUT_FIELDS_LEN..];
            let second = &b.outbox_witnesses[1].as_ref().unwrap()[OUTBOX_PAYOUT_FIELDS_LEN..];
            let paid = b.lanes[0].post_outbox_state;
            assert_eq!(append(second, &paid), Some(b.lanes[1].post_outbox_state));
            assert_eq!(append(first, &paid), None, "the witness of another outbox state");
            // A witness is the root, the count, then the siblings.
            let siblings = if rail == outbox_rail::POOL_QUAD { 32 + 8 } else { 50 + 8 };
            let mut dropped = second.to_vec();
            dropped[siblings..].copy_from_slice(&first[siblings..]);
            assert_eq!(append(&dropped, &paid), None);
        }
    }

    #[test]
    fn a_header_fold_binds_both_lane_commitments_and_five_seal_rules() {
        let (b, _) = block();
        let fold = |b: &SpineBlock| verify_header_fold(&b.fields, &b.header_fold_evidence());
        // Other lanes that pass the header fold for their own tip, with the same payouts.
        let other = recommitted(&b, |b| b.lanes[0].payout_commitment = [0x5A; 32]);
        assert_eq!(fold(&other), Ok(()));
        let ev = other.header_fold_evidence();
        let receipts = rooted(SpineTipFields { receipts_commitment: b.fields.receipts_commitment, ..other.fields });
        assert!(verify_header_fold(&receipts, &ev).is_err());
        let lanes = rooted(SpineTipFields { lane_vk_commitment: b.fields.lane_vk_commitment, ..other.fields });
        assert!(verify_header_fold(&lanes, &ev).is_err());
        // No object proof covers the seal, so it may not carry a key, pay, or move the agent, and
        // it ends where the tip says.
        let edits: [fn(&mut SpineBlock); 5] = [
            |b| b.lanes[SPINE_SEAL_LANE].vk_digest = [0xA0; 32],
            |b| {
                b.lanes[SPINE_SEAL_LANE].payout_lamports = 1;
                b.fields.payouts_total += 1;
            },
            |b| b.lanes[SPINE_SEAL_LANE].payout_commitment = [0x5A; 32],
            |b| {
                b.lanes[SPINE_SEAL_LANE].post_agent_state = [0x5A; 32];
                b.fields.agent_state_root = [0x5A; 32];
            },
            |b| b.fields.nft_root = [0x5A; 32],
        ];
        for (k, edit) in edits.into_iter().enumerate() {
            assert!(fold(&recommitted(&b, edit)).is_err(), "seal edit {k}");
        }
    }

    #[test]
    fn tip_admission_and_finalization_track_height_lineage_outbox_and_liability() {
        let (b, mut v) = block();
        assert_eq!(v.finalized_nft_root, nft_genesis_state());
        assert_eq!(v.finalized_outbox_root, empty_outbox_root(outbox_rail::POOL_QUAD).unwrap());
        assert_eq!(v.finalized_agent_state_root, [0x61; 32]);
        let total = b.fields.payouts_total;
        assert_eq!(v.admit_tip(&b.fields, total - 1), Err(SpineError::InvalidTip));
        assert_eq!(v.admit_tip(&b.fields, total), Ok(()));
        assert!(v.admit_tip(&SpineTipFields { height: 2, ..b.fields }, total).is_err());
        assert!(v.admit_tip(&SpineTipFields { prev_tip_root: [1; 32], ..b.fields }, total).is_err());
        assert!(v.admit_tip(&SpineTipFields { agent_state_root: [0; 32], ..b.fields }, total).is_err());
        // An empty tip (no agent step) is refused: only the agent's proven steps hold the slot.
        assert_eq!(
            v.admit_tip(&SpineTipFields { agent_state_root: b.fields.prev_agent_state_root, ..b.fields }, total),
            Err(SpineError::InvalidTip)
        );
        let fillers = SpineBlock::build(&VAULT, &v, &[SpineObject::default()], &[0u8; 32], &mut SpineNftTree::new(), &mut pool()).unwrap();
        assert_eq!(verify_header_fold(&fillers.fields, &fillers.header_fold_evidence()), Ok(()));
        assert_eq!(v.admit_tip(&fillers.fields, 0), Err(SpineError::InvalidTip));
        let cap = outbox_capacity(outbox_rail::POOL_QUAD).unwrap();
        assert!(v.admit_tip(&SpineTipFields { outbox_count: cap + 1, ..b.fields }, total).is_err());

        let tip = SpineTipAssertion {
            vault: [1; 32],
            seq: 1,
            asserter: [2; 32],
            height: 1,
            fields: b.fields,
            asserted_slot: 100,
            challenge_deadline_slot: SpineTipAssertion::first_deadline(&rules(), 100).unwrap(),
            bond_lamports: 1,
            open_challenges: 0,
            answered_faults: [0; SPINE_FAULT_CODES / 8],
            status: tip_status::PENDING,
            bump: 0,
        };
        v.pending_tip_seq = 1;
        assert_eq!(v.admit_tip(&b.fields, total), Err(SpineError::InvalidTip));
        let r = rules();
        assert_eq!(tip.finalizable(100 + r.challenge_window_slots), Err(SpineError::Window));
        assert_eq!(tip.finalizable(101 + r.challenge_window_slots), Ok(()));
        assert_eq!(SpineTipAssertion { open_challenges: 1, ..tip }.finalizable(u64::MAX), Err(SpineError::Window));
        v.finalize(&tip).unwrap();
        assert_eq!((v.finalized_height, v.pending_tip_seq, v.outbox_liability), (1, 0, total));
        assert_eq!((v.finalized_agent_state_root, v.finalized_outbox_count), ([0x74; 32], 4));
        assert!(v.knows_outbox_root(&b.fields.outbox_root));
        assert!(!v.knows_outbox_root(&[0; 32]));
        // The next tip may not shrink the outbox.
        let shrink = SpineTipFields { height: 2, prev_tip_root: b.fields.tip_root, prev_agent_state_root: [0x74; 32], agent_state_root: [0x75; 32], outbox_count: 3, payouts_total: 0, ..b.fields };
        assert_eq!(v.admit_tip(&shrink, total), Err(SpineError::InvalidTip));
        assert_eq!(v.admit_tip(&SpineTipFields { outbox_count: 4, ..shrink }, total), Ok(()));
        assert_eq!(v.book_payout(total + 1), Err(SpineError::LiabilityExceeded));
        v.book_payout(total).unwrap();
        assert_eq!((v.outbox_liability, v.total_paid_out), (0, total));
    }

    #[test]
    fn a_second_block_appends_after_the_first_and_cannot_rewrite_it() {
        let v0 = ZkSpineVault::genesis(rules(), 1).unwrap();
        let mut nft = SpineNftTree::new();
        let mut tree = pool();
        let b1 = SpineBlock::build(&VAULT, &v0, &objects(), &seal_nf_for(&v0), &mut nft, &mut tree).unwrap();
        let mut v1 = v0;
        let tip = SpineTipAssertion {
            vault: VAULT, seq: 1, asserter: [2; 32], height: 1, fields: b1.fields, asserted_slot: 0,
            challenge_deadline_slot: 0, bond_lamports: 0, open_challenges: 0, answered_faults: [0; SPINE_FAULT_CODES / 8], status: tip_status::PENDING, bump: 0,
        };
        v1.pending_tip_seq = 1;
        v1.finalize(&tip).unwrap();
        let more = [SpineObject { vk_digest: [0xA1; 32], nullifier: [0x90; 32], post_agent_state: [0x91; 32], payout: pay(7, 77) }];
        let b2 = SpineBlock::build(&VAULT, &v1, &more, &seal_nf_for(&v1), &mut nft, &mut tree).unwrap();
        assert_eq!(b2.fields.outbox_count, 5);
        assert_eq!(b2.fields.prev_agent_state_root, [0x74; 32]);
        for i in [0usize, 1, 63] {
            assert_eq!(
                verify_outbox_append_step(&VAULT, &v1.rules, &b2.fields, &v1.finalized_outbox_state(), i as u8, &b2.outbox_append_evidence(i)),
                Ok(())
            );
        }
        // Block 2 built on a fresh (rewritten) outbox instead of block 1's: refused at build, and
        // its step 0 does not start from the finalized outbox state.
        assert!(SpineBlock::build(&VAULT, &v1, &more, &seal_nf_for(&v1), &mut SpineNftTree::new(), &mut pool()).is_none());
        let mut fresh_v = v1;
        fresh_v.finalized_outbox_root = v0.finalized_outbox_root;
        fresh_v.finalized_outbox_count = 0;
        fresh_v.finalized_nft_root = nft.state();
        let mut nft2 = nft.clone();
        let rewritten = SpineBlock::build(&VAULT, &fresh_v, &[SpineObject { nullifier: [0x93; 32], ..more[0] }], &[0u8; 32], &mut nft2, &mut pool()).unwrap();
        assert!(verify_outbox_append_step(&VAULT, &v1.rules, &rewritten.fields, &v1.finalized_outbox_state(), 0, &rewritten.outbox_append_evidence(0)).is_err());
    }

    #[test]
    fn an_answer_near_the_deadline_reopens_a_full_challenge_window() {
        let r = rules();
        let w = r.challenge_window_slots;
        let (b, _) = block();
        let mut tip = SpineTipAssertion {
            vault: [1; 32],
            seq: 1,
            asserter: [2; 32],
            height: 1,
            fields: b.fields,
            asserted_slot: 100,
            challenge_deadline_slot: SpineTipAssertion::first_deadline(&r, 100).unwrap(),
            bond_lamports: 1,
            open_challenges: 1,
            answered_faults: [0; SPINE_FAULT_CODES / 8],
            status: tip_status::PENDING,
            bump: 0,
        };
        let answered_at = 100 + w;
        tip.extend_after_answer(&r, answered_at).unwrap();
        tip.open_challenges -= 1;
        assert_eq!(tip.challenge_deadline_slot, answered_at + w);
        assert_eq!(tip.finalizable(100 + w + 1), Err(SpineError::Window), "the old window no longer finalizes it");
        assert_eq!(tip.finalizable(answered_at + w), Err(SpineError::Window));
        assert_eq!(tip.finalizable(answered_at + w + 1), Ok(()));
        tip.extend_after_answer(&r, 101).unwrap();
        assert_eq!(tip.challenge_deadline_slot, answered_at + w);
        assert_eq!(tip.extend_after_answer(&r, u64::MAX), Err(SpineError::Overflow));
    }

    fn pending_tip(r: &SpineVaultRules, fields: SpineTipFields, asserted_slot: u64) -> SpineTipAssertion {
        SpineTipAssertion {
            vault: [1; 32],
            seq: 1,
            asserter: [2; 32],
            height: fields.height,
            fields,
            asserted_slot,
            challenge_deadline_slot: SpineTipAssertion::first_deadline(r, asserted_slot).unwrap(),
            bond_lamports: 1,
            open_challenges: 0,
            answered_faults: [0; SPINE_FAULT_CODES / 8],
            status: tip_status::PENDING,
            bump: 0,
        }
    }

    #[test]
    fn fault_bits_are_distinct_and_cover_exactly_the_192_codes() {
        let mut seen = [false; SPINE_FAULT_CODES];
        for kind in 0u8..=255 {
            for idx in 0u8..=255 {
                if let Some(f) = FaultKind::from_code([kind, idx]) {
                    assert!(!seen[f.bit()], "{f:?} shares a bit");
                    seen[f.bit()] = true;
                }
            }
        }
        assert!(seen.iter().all(|&b| b), "every bit names a fault");
    }

    /// GLM V-2 (a): an answered `(OBJECT_LANE, i)` can never be challenged again, so a pair of
    /// accounts cannot pin a tip (or drain fresh proof stages) by re-opening it.
    #[test]
    fn an_answered_fault_cannot_be_challenged_again() {
        let r = rules();
        let (b, _) = block();
        let mut tip = pending_tip(&r, b.fields, 100);
        let lane = FaultKind::ObjectLaneProof { lane_idx: 2 };
        assert_eq!(tip.challengeable(lane, 101), Ok(()));
        // Answered (the program marks the bit in `defended`).
        tip.mark_answered(lane);
        tip.extend_after_answer(&r, 101).unwrap();
        assert!(tip.fault_answered(lane));
        assert_eq!(tip.challengeable(lane, 102), Err(SpineError::InvalidFault));
        assert_eq!(tip.challengeable(lane, tip.challenge_deadline_slot), Err(SpineError::InvalidFault));
        // Other faults, including the neighbouring lane and other kinds at the same index, stay open.
        for other in [
            FaultKind::ObjectLaneProof { lane_idx: 1 },
            FaultKind::ObjectLaneProof { lane_idx: 3 },
            FaultKind::NullifierGapInsertion { step_idx: 2 },
            FaultKind::OutboxAppend { step_idx: 2 },
            FaultKind::ReceiptHeaderFold,
        ] {
            assert_eq!(tip.challengeable(other, 102), Ok(()), "{other:?}");
        }
        // The bitmap survives the account codec.
        let mut buf = [0u8; SpineTipAssertion::LEN];
        tip.pack(&mut buf).unwrap();
        assert!(SpineTipAssertion::unpack(&buf).unwrap().fault_answered(lane));
    }

    /// GLM V-2 (b): whatever sequence of challenges and answers, the challenge deadline never
    /// passes `asserted_slot + 4 * window`, so a challenge is answered or slashable by
    /// `asserted_slot + 5 * window`.
    #[test]
    fn alternating_answers_never_push_the_deadline_past_four_windows() {
        let r = rules();
        let w = r.challenge_window_slots;
        let (b, _) = block();
        let asserted = 1_000;
        let mut tip = pending_tip(&r, b.fields, asserted);
        let cap = asserted + SPINE_MAX_DEADLINE_WINDOWS * w;
        assert_eq!(tip.deadline_cap(&r), Ok(cap));
        // Every fault code, each challenged on the last open slot and answered on its last slot.
        let mut faults = [FaultKind::ReceiptHeaderFold; SPINE_FAULT_CODES];
        let mut n = 0;
        for kind in 1u8..=4 {
            for idx in 0u8..64 {
                if let Some(f) = FaultKind::from_code([kind, idx]) {
                    faults[n] = f;
                    n += 1;
                }
            }
        }
        assert_eq!(n, SPINE_FAULT_CODES);
        let mut now = asserted;
        let mut opened = 0;
        for f in faults {
            let open_at = tip.challenge_deadline_slot;
            if tip.challengeable(f, open_at).is_err() {
                continue;
            }
            opened += 1;
            now = now.max(open_at);
            let answer_at = open_at + w;
            tip.mark_answered(f);
            tip.extend_after_answer(&r, answer_at).unwrap();
            assert!(tip.challenge_deadline_slot <= cap, "deadline {} past cap {cap}", tip.challenge_deadline_slot);
            assert!(answer_at <= cap + w);
            assert_eq!(tip.challengeable(f, now), Err(SpineError::InvalidFault));
        }
        assert_eq!(opened, SPINE_FAULT_CODES, "every distinct fault could still be raised once");
        assert_eq!(tip.challenge_deadline_slot, cap);
        assert_eq!(tip.challengeable(FaultKind::ReceiptHeaderFold, cap + 1), Err(SpineError::Window));
        assert_eq!(tip.finalizable(cap + 1), Ok(()));
    }

    /// GLM V-2 / 3.5 item 2 (c): a filler lane carrying a nullifier fails the object-lane rule,
    /// so it is a fault (1 and 3) instead of a nullifier squatted with no proof behind it.
    #[test]
    fn a_filler_with_a_nullifier_is_a_fault() {
        let (b, v) = block();
        let fill = b.object_answer(2, &admitted());
        assert!(is_zero(&fill.opening.lane.vk_digest) && is_zero(&fill.opening.lane.nullifier));
        assert!(fill.opening.lane.filler_ok());
        assert!(object_lane_obligation(&VAULT, &v.rules, &b.fields, 2, &fill).is_ok());
        let mut squat = fill;
        squat.opening.lane.nullifier = [0x42; 32];
        assert!(!squat.opening.lane.filler_ok());
        assert!(object_lane_obligation(&VAULT, &v.rules, &b.fields, 2, &squat).is_err());
        // A keyed lane may carry one (its proof binds it).
        let keyed = b.object_answer(0, &admitted()).opening.lane;
        assert!(!is_zero(&keyed.nullifier) && keyed.filler_ok());
        // The builder refuses to make such a block, and fault 1 catches a hand-made one.
        let squatting = [SpineObject { nullifier: [0x42; 32], ..SpineObject::default() }];
        assert!(SpineBlock::build(&VAULT, &v, &squatting, &seal_nf_for(&v), &mut SpineNftTree::new(), &mut pool()).is_none());
        // H4: Arbitrary unproved `seal_nullifier` squatting is refused by BOTH SpineBlock::build
        // AND SpineLane::seal_ok / verify_header_fold!
        let victim_nf = [0x99; 32];
        assert!(
            SpineBlock::build(&VAULT, &v, &objects(), &victim_nf, &mut SpineNftTree::new(), &mut pool()).is_none(),
            "arbitrary victim seal_nullifier must be refused at build time"
        );
        let mut squat_seal_lanes = b.lanes;
        squat_seal_lanes[SPINE_SEAL_LANE].nullifier = victim_nf;
        assert!(!squat_seal_lanes[SPINE_SEAL_LANE].seal_ok(&b.fields));
        let squat_leaves: [[u8; 32]; SPINE_LANES] =
            core::array::from_fn(|i| squat_seal_lanes[i].leaf(i as u8));
        let (src, slvk) = lane_commitments(&b.fields.prev_tip_root, &squat_leaves);
        let mut sf = SpineTipFields { receipts_commitment: src, lane_vk_commitment: slvk, ..b.fields };
        sf.tip_root = spine_tip_root(&sf);
        let mut sev = Vec::new();
        for l in &squat_seal_lanes {
            sev.extend_from_slice(&l.to_bytes());
        }
        assert!(
            verify_header_fold(&sf, &sev).is_err(),
            "fault 1 header fold must reject arbitrary squatting seal_nullifier"
        );
        let mut lanes = b.lanes;
        lanes[2].nullifier = [0x42; 32];
        let leaves: [[u8; 32]; SPINE_LANES] = core::array::from_fn(|i| lanes[i].leaf(i as u8));
        let (rc, lvk) = lane_commitments(&b.fields.prev_tip_root, &leaves);
        let mut f = SpineTipFields { receipts_commitment: rc, lane_vk_commitment: lvk, ..b.fields };
        f.tip_root = spine_tip_root(&f);
        let mut ev = Vec::new();
        for l in &lanes {
            ev.extend_from_slice(&l.to_bytes());
        }
        assert!(verify_header_fold(&f, &ev).is_err());
    }

    #[test]
    fn slash_split_is_ten_ninety_and_conserves_the_bond() {
        assert_eq!(spine_slash_split(1_000_000_000), (100_000_000, 900_000_000));
        assert_eq!(spine_slash_split(19), (1, 18));
        assert_eq!(spine_slash_split(u64::MAX).0 + spine_slash_split(u64::MAX).1, u64::MAX);
    }

    #[test]
    fn a_payout_statement_is_the_pool_spend_layout_over_its_note() {
        use crate::anon_pool::PoolOpenClaim;
        let claim = OutboxPayoutClaim {
            vault: [1; 32],
            outbox_root: [2; 32],
            recipient: [3; 32],
            amount_lamports: 4,
            payout_nonce: [5; 32],
        };
        let program = [9u8; 32];
        let note = claim.note();
        assert_eq!(note, pool_note(&claim.payout_seed(), &[0; 32]));
        assert_eq!(note.leaf, pool_rail_leaf(&[1; 32], &[3; 32], 4, &[5; 32]));
        let pool_claim = PoolOpenClaim {
            pool_id: [0; 32],
            depth: 10,
            pool_root: claim.outbox_root,
            ticket_nonce: [0; 32],
            nullifier: note.nullifier,
            chan_nym: [0; 32],
            channel_pda: [0; 32],
            amount: 0,
        };
        assert_eq!(
            zk_statements_root(&pool_claim.pool_root, &pool_claim.nullifier, &claim.binding(&program)),
            claim.statements_root(&program)
        );
        let base = claim.statements_root(&program);
        for other in [
            OutboxPayoutClaim { vault: [0x11; 32], ..claim },
            OutboxPayoutClaim { outbox_root: [0x12; 32], ..claim },
            OutboxPayoutClaim { recipient: [0x13; 32], ..claim },
            OutboxPayoutClaim { amount_lamports: 5, ..claim },
            OutboxPayoutClaim { payout_nonce: [0x15; 32], ..claim },
        ] {
            assert_ne!(other.statements_root(&program), base);
        }
        assert_ne!(claim.statements_root(&[8; 32]), base);
        assert_eq!(OutboxPayoutClaim { outbox_root: [0x12; 32], ..claim }.note(), note);
        let enc = encode_claim_outbox(&claim);
        assert_eq!(decode_claim_outbox(&enc[1..]), Some((claim.outbox_root, claim.amount_lamports, claim.payout_nonce)));
    }

    #[test]
    fn upfront_verified_settlement_rejects_zero_sentinels_and_domain_overwithdrawal() {
        let rules = SpineVaultRules {
            spine_id: [1; 32],
            agent_bushel_id: 7,
            agent_instance_id: 1,
            verifier_program: [2; 32],
            outbox_vk_digest: [3; 32],
            challenge_window_slots: MIN_SPINE_WINDOW_SLOTS,
            asserter_bond_lamports: MIN_ASSERTER_BOND_LAMPORTS,
            challenger_bond_lamports: MIN_CHALLENGER_RESPONSE_BOND,
            genesis_tip_root: [4; 32],
            admitted_lane_vk_root: [5; 32],
            genesis_agent_state_root: [6; 32],
            outbox_rail: outbox_rail::POOL_QUAD,
        };
        let mut vault = ZkSpineVault::genesis(rules, 255).unwrap();
        let mut fields = SpineTipFields {
            height: 1,
            prev_tip_root: rules.genesis_tip_root,
            tip_root: [0u8; 32],
            outbox_root: [0xAA; 32],
            nft_root: [0xBB; 32],
            receipts_commitment: [0xCC; 32],
            lane_vk_commitment: [0xDD; 32],
            prev_agent_state_root: rules.genesis_agent_state_root,
            agent_state_root: [0xEE; 32],
            payouts_total: 500,
            outbox_count: 1,
            source_domain_id: 1,
        };
        // Nomad confirmAt[0x00..00] regression: tip_root == 0 MUST be rejected with ZeroSentinel!
        assert_eq!(vault.finalize_verified(&fields, 10_000), Err(SpineError::ZeroSentinel));
        // H3: Paying tip with source_domain_id == 0 MUST be rejected with DomainCapExceeded!
        let mut dom0 = SpineTipFields { source_domain_id: 0, ..fields };
        dom0.tip_root = spine_tip_root(&dom0);
        assert_eq!(vault.admit_tip(&dom0, 10_000), Err(SpineError::DomainCapExceeded));

        // Valid non-zero tip settles immediately with 0 challenge window!
        fields.tip_root = spine_tip_root(&fields);
        let mut dom1 = DomainBalanceSheet::new(VAULT, 1, [0u8; 32], 254);
        dom1.credit_inflow(400).unwrap();
        // Domain 1 only deposited 400 -> trying to settle 500 MUST fail with DomainCapExceeded!
        assert_eq!(dom1.debit_outflow(500), Err(SpineError::DomainCapExceeded));
        assert_eq!(dom1.net_deposited, 400);
        // Topping up +200 -> 600 net -> debit 500 succeeds cleanly, leaving 100 net!
        dom1.credit_inflow(200).unwrap();
        dom1.debit_outflow(500).unwrap();
        assert_eq!((dom1.cumulative_inflows, dom1.cumulative_outflows, dom1.net_deposited), (600, 500, 100));

        // Pack/unpack roundtrip of DomainBalanceSheet
        let mut buf = [0u8; DomainBalanceSheet::LEN];
        dom1.pack(&mut buf).unwrap();
        assert_eq!(DomainBalanceSheet::unpack(&buf), Some(dom1));

        // Upfront finalize promotes height immediately with pending_tip_seq == 0!
        vault.finalize_verified(&fields, 10_000).unwrap();
        assert_eq!(vault.finalized_height, 1);
        assert_eq!(vault.finalized_tip_root, fields.tip_root);
        assert_eq!(vault.outbox_liability, 500);
        assert_eq!(vault.pending_tip_seq, 0);
        assert!(vault.knows_outbox_root(&fields.outbox_root));

        // C3: Standalone raw PikkuFoldAccum MUST be rejected by `expected_statements_root`!
        let paired_args = SettleSpineTipVerifiedArgs {
            fields,
            validity_vk_digest: [0x99; 32],
            vk_index: 0,
            vk_path: [[0x11; 32]; ADMITTED_VK_DEPTH],
            source_domain_id: 1,
            receipt_mode: ValidityReceiptMode::PikkuFoldAccum,
            min_tier: 2,
            pkf_epoch_after: 1,
            pkf_b_acc_after: 18 * 64,
            pkf_cm_acc_digest: [0x22; 32],
            pkf_u_acc_digest: [0x33; 32],
            tip_validity_vk_digest: [0x88; 32],
            tip_vk_index: 1,
            tip_vk_path: [[0x44; 32]; ADMITTED_VK_DEPTH],
        };
        let enc_args = paired_args.encode();
        assert_eq!(enc_args[0], OP_SETTLE_SPINE_TIP_VERIFIED);
        assert_eq!(SettleSpineTipVerifiedArgs::decode(&enc_args[1..]), Some(paired_args));
        assert_eq!(
            paired_args.expected_statements_root(&VAULT, &rules.spine_id),
            Err(SpineError::InvalidResponse),
            "standalone unconstrained PikkuFoldAccum must never settle SpineTipFields"
        );
        // Paired PikkuFoldAccum + distinct whole-tip VerifiedTipCircuit VK derives BOTH statements!
        let (pkf_stmt, tip_stmt) = paired_args
            .expected_paired_statements_roots(&VAULT, &rules.spine_id)
            .unwrap();
        assert_ne!(pkf_stmt, [0u8; 32]);
        assert_ne!(tip_stmt, [0u8; 32]);
        assert_ne!(pkf_stmt, tip_stmt);
        // Substituting the PKA VK as the tip-validity VK MUST be rejected!
        let same_vk = SettleSpineTipVerifiedArgs {
            tip_validity_vk_digest: paired_args.validity_vk_digest,
            ..paired_args
        };
        assert_eq!(
            same_vk.expected_paired_statements_roots(&VAULT, &rules.spine_id),
            Err(SpineError::InvalidResponse)
        );
        // DirectValidity standalone settlement derives tip statement cleanly & rejects zero VK!
        let direct_args = SettleSpineTipVerifiedArgs {
            fields,
            validity_vk_digest: [0x88; 32],
            vk_index: 1,
            vk_path: [[0x44; 32]; ADMITTED_VK_DEPTH],
            source_domain_id: 1,
            receipt_mode: ValidityReceiptMode::DirectValidity,
            min_tier: 2,
            pkf_epoch_after: 0,
            pkf_b_acc_after: 0,
            pkf_cm_acc_digest: [0u8; 32],
            pkf_u_acc_digest: [0u8; 32],
            tip_validity_vk_digest: [0u8; 32],
            tip_vk_index: 0,
            tip_vk_path: [[0u8; 32]; ADMITTED_VK_DEPTH],
        };
        assert_eq!(
            direct_args.expected_statements_root(&VAULT, &rules.spine_id).unwrap(),
            tip_stmt
        );
        let mut zero_vk = direct_args;
        zero_vk.validity_vk_digest = [0u8; 32];
        assert_eq!(zero_vk.expected_statements_root(&VAULT, &rules.spine_id), Err(SpineError::ZeroSentinel));
    }

    #[test]
    fn anchorcall_and_powercall_solana_wire_codecs_round_trip_and_reject_zero_sentinels() {
        let consume = PowercallConsumePortArgs {
            class_or_book_id: [0x11; 32],
            expected_public_ctx_hash: [0x22; 32],
            port_digest48: [0x33; 48],
            vk_index: 2,
            vk_path: [[0x44; 32]; ADMITTED_VK_DEPTH],
        };
        let enc_c = consume.encode();
        assert_eq!(enc_c[0], OP_POWERCALL_CONSUME_PORT);
        assert_eq!(PowercallConsumePortArgs::decode(&enc_c[1..]), Some(consume));
        assert!(consume.port_key(&VAULT).is_ok());
        assert_eq!(
            PowercallConsumePortArgs { port_digest48: [0; 48], ..consume }.port_key(&VAULT),
            Err(SpineError::ZeroSentinel)
        );

        let send = PowercallSendAsyncArgs {
            soon_id: 7,
            target_cell_or_class: [0x55; 32],
            method_tag: [0x66; 32],
            payload_hash: [0x77; 32],
            attached_lamports: 100_000,
            min_return_lamports: 250_000,
            expiry_slot: 9_000,
            callback_recipient: [0x88; 32],
        };
        let enc_s = send.encode();
        assert_eq!(enc_s[0], OP_POWERCALL_SEND_ASYNC);
        assert_eq!(PowercallSendAsyncArgs::decode(&enc_s[1..]), Some(send));
        let req_port = send.request_port_digest48(&VAULT, &[0x99; 32]).unwrap();
        assert!(req_port.iter().any(|&b| b != 0));

        let esc = PowercallAsyncEscrow {
            vault: VAULT,
            soon_id: 7,
            caller: [0x99; 32],
            target_cell_or_class: [0x55; 32],
            callback_recipient: [0x88; 32],
            attached_lamports: 100_000,
            min_return_lamports: 250_000,
            expiry_slot: 9_000,
            req_port_digest48: req_port,
            bump: 250,
        };
        let mut esc_buf = [0u8; PowercallAsyncEscrow::LEN];
        esc.pack(&mut esc_buf).unwrap();
        assert_eq!(PowercallAsyncEscrow::unpack(&esc_buf), Some(esc));

        let ful = FulfillPowercallArgs {
            soon_id: 7,
            return_lamports: 250_000,
            response_port_digest48: [0xAA; 48],
            vk_digest: [0xBB; 32],
            vk_index: 1,
            vk_path: [[0xCC; 32]; ADMITTED_VK_DEPTH],
        };
        let enc_f = ful.encode();
        assert_eq!(enc_f[0], OP_FULFILL_POWERCALL);
        assert_eq!(FulfillPowercallArgs::decode(&enc_f[1..]), Some(ful));
        assert!(ful.statements_root(&VAULT, &req_port).is_ok());

        let pinned = ZkSpineVault { finalized_height: 10, ..ZkSpineVault::genesis(rules(), 1).unwrap() };
        let anc = ExecuteAnchorcallSolArgs {
            state_root: [0xD1; 32],
            era: 10,
            eternal_gap_root: [0xD2; 32],
            mortal_wheel_root: [0xD3; 32],
            nullifier: [0xD4; 32],
            nullifier_expiry_era: 16,
            emit_commit: [0xD5; 32],
            da_payload_root: [0xD6; 32],
            ptlc_signal_digest: [0xD7; 32],
            lamports_out: 50_000,
            vk_kernel: [0xD8; 32],
            vk_index: 0,
            vk_path: [[0xD9; 32]; ADMITTED_VK_DEPTH],
        };
        let enc_a = anc.encode();
        assert_eq!(enc_a[0], OP_EXECUTE_ANCHORCALL);
        assert_eq!(ExecuteAnchorcallSolArgs::decode(&enc_a[1..]), Some(anc));
        let stmt = anc.statements_root(&VAULT, &[0xEE; 32], &pinned).unwrap();
        // Expired mortal nullifier rejected!
        assert_eq!(
            ExecuteAnchorcallSolArgs { nullifier_expiry_era: 9, ..anc }.statements_root(&VAULT, &[0xEE; 32], &pinned),
            Err(SpineError::Window)
        );
        // An anchorcall reads the finalized tip: an era other than the finalized height is refused,
        // and a proof made against another tip is a proof of another statement.
        assert_eq!(
            ExecuteAnchorcallSolArgs { era: 11, ..anc }.statements_root(&VAULT, &[0xEE; 32], &pinned),
            Err(SpineError::InvalidTip)
        );
        let moved = ZkSpineVault { finalized_tip_root: [0x77; 32], ..pinned };
        assert_ne!(anc.statements_root(&VAULT, &[0xEE; 32], &moved).unwrap(), stmt);
    }
}
