// SPDX-License-Identifier: AGPL-3.0-or-later
//! Zero-alloc `#![no_std]` account layouts, instruction payloads, payout conservation,
//! Sybil-capped reputation weight, and stack-only `PTQ1_0` admissibility checks shared
//! between `dreggference-program` (SBF, `0 B` heap) and host clients.

use hfhss_wire::col_dispute::dispute58::{
    MAX_CASE_SLOTS, ROUND_TIMEOUT_SLOTS, WORKER_ROUND_TIMEOUT_SLOTS,
};
use hfhss_wire::col_dispute::{PTQ1_BLOCK_BYTES, TILE};
use hfhss_wire::fp61::Prime;

/// Default `$DREGG` Token-2022 mint: `XkeTXo1125vz5H9svJpGiw4JvLbN8VmMu9cmMvspump`.
pub const DREGG_MINT: [u8; 32] = [
    7, 224, 198, 86, 99, 248, 162, 101, 28, 210, 73, 223, 73, 52, 44, 141, 213, 255, 157, 148, 111,
    27, 33, 47, 61, 196, 132, 152, 10, 247, 152, 15,
];

/// Token-2022 Program ID: `TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb`.
pub const TOKEN_2022_PROGRAM_ID: [u8; 32] = [
    6, 221, 246, 225, 238, 117, 143, 222, 24, 66, 93, 188, 228, 108, 205, 218, 182, 26, 252, 77,
    131, 185, 13, 39, 254, 189, 249, 40, 216, 161, 139, 252,
];

/// Legacy SPL Token Program ID: `TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA`.
pub const TOKEN_PROGRAM_ID: [u8; 32] = [
    6, 221, 246, 225, 215, 101, 161, 147, 217, 203, 225, 70, 206, 235, 121, 172, 28, 180, 133, 237,
    95, 91, 55, 145, 58, 140, 245, 133, 126, 255, 0, 169,
];

/// Native SOL sentinel payment mint (`[0u8; 32]`).
pub const NATIVE_SOL_MINT: [u8; 32] = [0u8; 32];

/// Associated Token Account Program ID: `ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL`.
pub const ASSOCIATED_TOKEN_PROGRAM_ID: [u8; 32] = [
    140, 151, 37, 143, 78, 36, 137, 241, 187, 61, 16, 41, 20, 142, 13, 131, 11, 90, 19, 153, 218,
    255, 16, 132, 4, 142, 123, 216, 219, 233, 248, 89,
];

/// Solana native Ed25519 precompile ID: `Ed25519SigVerify111111111111111111111111111`.
pub const ED25519_PROGRAM_ID: [u8; 32] = [
    3, 125, 70, 214, 124, 147, 251, 190, 18, 249, 66, 143, 131, 141, 64, 255, 5, 112, 116, 73, 39,
    244, 138, 100, 252, 202, 112, 68, 128, 0, 0, 0,
];

/// Solana Instructions sysvar ID: `Sysvar1nstructions1111111111111111111111111`.
pub const INSTRUCTIONS_SYSVAR_ID: [u8; 32] = [
    6, 167, 213, 23, 24, 123, 209, 102, 53, 218, 212, 4, 85, 253, 194, 192, 193, 36, 198, 143, 33,
    86, 117, 165, 219, 186, 203, 95, 8, 0, 0, 0,
];

/// Upgradeable BPF Loader ID: `BPFLoaderUpgradeab1e11111111111111111111111`.
pub const LOADER_ID: [u8; 32] = [
    2, 168, 246, 145, 78, 136, 161, 176, 226, 16, 21, 62, 247, 99, 174, 43, 0, 194, 185, 61, 22,
    193, 36, 210, 192, 83, 122, 16, 4, 128, 0, 0,
];

/// Default protocol treasury fee on SOL/SPL `DRGTAB01` claims (`15%`). `$DREGG` claims pay `0%`.
pub const DEFAULT_TREASURY_BPS: u16 = 1_500;
/// Default bond slash percentage (`50%`, split `10/90` between challenger bounty and treasury/burn).
pub const DEFAULT_SLASH_BPS: u16 = 5_000;
/// Finder bounty share in basis points across all bond slashing paths (`10%` finder / `90%`
/// treasury/burn), ensuring a worker disputing itself from a second sybil wallet still loses
/// `90%` of its slashed stake.
pub const SLASH_FINDER_BPS: u16 = 1_000;
pub const BPS_DENOM: u64 = 10_000;
pub const MAX_ROYALTY_BPS: u16 = 2_500;
pub const MAX_CLEAN_EPOCHS: u64 = 15;
pub const MAX_MANIFEST_MATRICES: u32 = 512;
pub const MAX_MANIFEST_DEPTH: usize = 9;

pub const COLUMN_BOND_LAMPORTS: u64 = 10_000_000;
pub const COLUMN_REVIEW_SLOTS: u64 = 1_500;

/// Below this many already-active disputes, opening another costs exactly the base bond.
pub const DISPUTE_ESCALATION_THRESHOLD: u32 = 4;

/// Largest multiple of the base bond the escalator charges (GLM-PE-A-1).
///
/// `active_disputes` counts every open case against the operator, including cases the operator
/// opens against itself from its own tabs (a self-dispute costs it only locked capital: an
/// exonerated or expired challenger bond is forfeited to the worker, that is, back to itself).
/// Without a cap a guilty operator could open `N` such cases and price the honest victim's
/// challenge at `base * (1 + N)`. With it the victim's bond never exceeds `16 * base`
/// (`0.16 SOL`), while a griefer opening fake cases against an honest worker still pays the
/// capped rate on every case past the twentieth.
pub const DISPUTE_ESCALATION_MAX_MULTIPLIER: u64 = 16;

/// Anti-grief bond for the next `OPEN_BOND_DISPUTE`. From four active disputes onward the linear
/// escalator charges `base * (1 + active_disputes)`, capped at
/// [`DISPUTE_ESCALATION_MAX_MULTIPLIER`]` * base`, so fifty concurrent fake cases no longer cost a
/// flat cent-scale fee each and no count of cases the operator opens itself can price an honest
/// challenger out. The Dispute58 PDA escrows this full amount: a winning challenger gets it all
/// back plus the slash bounty; an exonerated/expired challenger forfeits it to the worker.
pub fn required_challenger_bond_lamports(active_disputes: u32) -> Option<u64> {
    let multiplier = if active_disputes >= DISPUTE_ESCALATION_THRESHOLD {
        1u64.checked_add(u64::from(active_disputes))?.min(DISPUTE_ESCALATION_MAX_MULTIPLIER)
    } else {
        1
    };
    COLUMN_BOND_LAMPORTS.checked_mul(multiplier)
}

/// The bond `OPEN_BOND_DISPUTE` escrows from `challenger` against an operator with
/// `active_disputes` open cases, on a receipt whose `QAUTH` the tab client `client` signed.
///
/// The client the receipt was served to is the first party to a fraud on it, and its challenge
/// always costs the base bond: `active_disputes` is the operator's to inflate (cases from its own
/// Sybil tabs), so escalating on it would let a guilty operator price its own victims out
/// (GLM-PE-A-1). Third-party finders pay the escalated bond, capped at
/// [`DISPUTE_ESCALATION_MAX_MULTIPLIER`]` * base`.
pub fn challenger_bond_for(active_disputes: u32, challenger: &[u8; 32], client: &[u8; 32]) -> Option<u64> {
    if challenger == client {
        Some(COLUMN_BOND_LAMPORTS)
    } else {
        required_challenger_bond_lamports(active_disputes)
    }
}

/// Default bond-direct receipt challenge window (`~1.6 h` at `400 ms/slot`).
pub const DEFAULT_DISPUTE_OPEN_SLOTS: u64 = 14_400;
/// Shortest challenge window an operator-facing `init-config` accepts (`1,500` slots = `10 min`).
/// The fastest bond-direct open is seven sequential transactions (ML-DSA-44 job open, four
/// writes, one step, `OPEN_BOND_DISPUTE`); a window below this cannot fit them under congestion.
pub const MIN_DISPUTE_WINDOW_SLOTS: u64 = 1_500;
/// Shortest `ProtocolConfig::challenge_window_slots` the program itself accepts in `INIT_CONFIG`
/// and `UPDATE_CONFIG` (GLM-PE-A-2b). A `0`/`1`-slot window makes every receipt unchallengeable
/// in practice (the open is seven sequential transactions). The operator tooling holds the
/// production floor [`MIN_DISPUTE_WINDOW_SLOTS`]; this on-chain floor stays low enough for the
/// LiteSVM harnesses (`16`-slot windows) and still fits the seven transactions at one per slot.
pub const MIN_ONCHAIN_CHALLENGE_WINDOW_SLOTS: u64 = 16;
/// Settlement cushion after a `Dispute58` verdict (`150` slots).
pub const COURT_SETTLE_CUSHION_SLOTS: u64 = 150;
/// Longest `Dispute58` case (up to four worker turns and five challenger turns for 3-round
/// production `Everyday80`/`Standard128` BSGS Case A narrowing) plus the settlement cushion.
pub const COURT_WINDOW_SLOTS: u64 = MAX_CASE_SLOTS + COURT_SETTLE_CUSHION_SLOTS;
/// Finality and clock-skew safety margin (`6,000` slots).
pub const UNBOND_SAFETY_SLOTS: u64 = 6_000;
/// Strict protocol floor on `unbond_slots`.
pub const MIN_UNBOND_SLOTS: u64 =
    DEFAULT_DISPUTE_OPEN_SLOTS + COURT_WINDOW_SLOTS + UNBOND_SAFETY_SLOTS;

// A receipt disputed on the last slot of its challenge window still reaches a verdict, however
// long every worker and challenger turn runs, before the bond that backs it can be withdrawn.
const _: () = {
    assert!(
        MIN_UNBOND_SLOTS
            >= DEFAULT_DISPUTE_OPEN_SLOTS
                + 4 * WORKER_ROUND_TIMEOUT_SLOTS
                + 5 * ROUND_TIMEOUT_SLOTS
                + UNBOND_SAFETY_SLOTS
    );
    assert!(COURT_WINDOW_SLOTS >= MAX_CASE_SLOTS);
};
/// Maximum allowed future slot skew on a signed `StreamReceipt` (`10` slots).
pub const MAX_RECEIPT_FUTURE_SKEW_SLOTS: u64 = 10;

/// PDA seeds.
pub mod seeds {
    pub const CONFIG: &[u8] = b"config";
    pub const MODEL: &[u8] = b"model";
    pub const OPERATOR: &[u8] = b"operator";
    pub const OPERATOR_VAULT: &[u8] = b"operator_vault";
    pub const ANON_POOL: &[u8] = crate::anon_pool::SEED_ANON_POOL;
    pub const ANON_POOL_VAULT: &[u8] = crate::anon_pool::SEED_ANON_POOL_VAULT;
    pub const POOL_NULLIFIER: &[u8] = crate::anon_pool::SEED_POOL_NULLIFIER;
}

/// Account discriminators (8-byte magic headers).
pub mod disc {
    pub const CONFIG: [u8; 8] = *b"DRGCONF5";
    pub const MODEL: [u8; 8] = *b"DRGMODL2";
    pub const OPERATOR: [u8; 8] = *b"DRGOPBD4";
    pub const ANON_POOL: [u8; 8] = crate::anon_pool::POOL_DISC;
    pub const ANON_POOL_VAULT: [u8; 8] = crate::anon_pool::POOL_VAULT_DISC;
    pub const POOL_NULLIFIER: [u8; 8] = crate::anon_pool::POOL_NULLIFIER_DISC;
}

/// Instruction opcodes for `dreggference-program` (`0..=6`, bond-direct disputes `14..=16` in
/// [`crate::receipt::ix`], anon pool `17..=21`, `Ed448` identity and fraud slashing `22..=25` in
/// [`crate::ed448_slash::ix`], `DRGTAB01` escrows `26..=29` in [`crate::tab_escrow::ix`],
/// `ZkSpineVault` and spine tips `80..=90` in [`crate::spine_vault::ix`]), and the authority's
/// parameter updates `7..=8`, `DISPUTE_UNDECODABLE_SCALE` `9`, `CLOSE_OPERATOR` `10` and
/// `PUBLISH_OPERATOR_ENDPOINT` `11` in [`crate::operator_endpoint`]. Opcodes `12..=13` are unassigned.
pub mod ix {
    pub const INIT_CONFIG: u8 = 0;
    pub const REGISTER_MODEL: u8 = 1;
    pub const BOND_OPERATOR: u8 = 2;
    pub const REQUEST_UNBOND: u8 = 3;
    pub const WITHDRAW_UNBOND: u8 = 4;
    pub const ADVANCE_OPERATOR_EPOCH: u8 = 5;
    pub const DISPUTE_WINNING_TILE: u8 = 6;
    /// [`super::UpdateConfigArgs`]; accounts `[authority (signer), config (w)]`.
    pub const UPDATE_CONFIG: u8 = 7;
    /// [`super::UpdateModelRecordArgs`]; accounts `[signer, config, model (w)]`.
    pub const UPDATE_MODEL_RECORD: u8 = 8;
    /// Permissionless: one `F16Scaled` weight block whose scale does not decode, proven in the
    /// model's committed matrix, stops new tabs on the model (FPASS-2-03); accounts
    /// `[model (w)]`, body `matrix_idx u32 | col_j u32 | g u32 | w_block[28] |
    /// (num_layers > 1: ManifestEntry | manifest path) | wcol path | wmat path`.
    pub const DISPUTE_UNDECODABLE_SCALE: u8 = 9;
    /// The operator closes its fully drained bond and reclaims every lamport of rent its
    /// operator accounts hold, once [`super::OperatorBond::close_block`] is `None`. Accounts
    /// [`super::close_operator_accounts`]; empty body.
    pub const CLOSE_OPERATOR: u8 = 10;
    pub const INIT_ANON_POOL: u8 = 17;
    pub const DEPOSIT_ANON_POOL_LEAF: u8 = 18;
    pub const OPEN_ANON_POOL_TAB: u8 = 19;
}

/// Custom Solana program error codes (`ProgramError::Custom(code)`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u32)]
pub enum DreggError {
    InvalidInstruction = 1,
    InvalidAccountData = 2,
    InvalidPda = 3,
    Unauthorized = 4,
    AlreadyInitialized = 5,
    InvalidBpsConfig = 6,
    InsufficientBond = 7,
    OperatorNotActive = 8,
    UnbondAlreadyPending = 10,
    NoPendingUnbond = 11,
    UnbondCooldownActive = 12,
    ChallengeWindowActive = 13,
    TileDisputeFailed = 14,
    ArithmeticOverflow = 15,
    MintMismatch = 16,
    /// `OPEN_BOND_DISPUTE` receipt, model, or manifest opening is not disputable.
    StreamDisputeInvalid = 19,
    OperatorUnbonding = 20,
    ReceiptExpiredOrSkewed = 21,
    ReceiptAlreadySlashed = 22,
    AnonPoolInvalidConfig = 23,
    AnonPoolIdMismatch = 24,
    AnonPoolDepthMismatch = 25,
    AnonPoolInvalidSpendNonce = 26,
    AnonPoolZeroLeaf = 27,
    AnonPoolFull = 28,
    AnonPoolUnknownRoot = 29,
    NullifierAlreadySpent = 30,
    AnonPoolDenominationMismatch = 31,
    AnonPoolInvalidFunding = 32,
    AnonPoolInsufficientVaultFunds = 33,
    /// The pool vault's verifier program or spend verifying-key digest is zero.
    AnonPoolInvalidSpendGate = 34,
    /// The open carries no verified pool-spend proof receipt for its claim.
    AnonPoolUnprovenOpen = 35,
    /// `OperatorNodeIdentity` missing, malformed, already registered, or bound to another operator.
    NodeIdentityInvalid = 37,
    /// `OperatorNodeIdentity` proof of possession has not been verified yet.
    NodeIdentityUnverified = 38,
    /// `Ed448Job` PDA missing, malformed, or bound to a different owner / purpose.
    Ed448JobInvalid = 39,
    /// `Ed448Job` cursor has not finished verifying.
    Ed448VerifyPending = 40,
    /// Fraud statement(s) malformed, not about the bound `OperatorId`, or not an equivocation.
    Ed448FraudInvalid = 41,
    /// Accused operator cannot self-challenge its own fraud slash job.
    OffenderCannotSelfChallenge = 42,
    /// `DRGTAB01` escrow missing, malformed, wrong PDA, or opened with degenerate terms.
    PqTabInvalid = 43,
    /// `CLAIM_PQ_TAB_TICKS` tick stale, out of range, over the step cap, or preimage mismatch.
    PqTabClaimInvalid = 44,
    /// `INITIATE_TAB_EXPIRY` / `FINALIZE_TAB_EXPIRY` outside its window.
    PqTabExpiryWindow = 45,
    /// `ML-DSA-44` receipt job missing, malformed, in the wrong state, or for another receipt.
    MldsaJobInvalid = 46,
    /// The operator has no pinned `ML-DSA-44` receipt key, or the staged key is not the pinned one.
    MldsaKeyNotPinned = 47,
    /// Column-scan evidence missing, malformed, not owned by the challenger, too young, or its
    /// openings do not authenticate against the receipt and the model.
    ScanEvidenceInvalid = 51,
    /// The evidence authenticates, and the worker's claimed output is the correct one.
    ScanMatchesHonest = 52,
    /// `UserVault` or `PayChannel` missing, malformed, at the wrong address, opened with
    /// degenerate terms, or closed while channels are open.
    VaultInvalid = 53,
    /// The amount is more than the vault's free balance.
    VaultInsufficientFree = 54,
    /// `SETTLE_PAY_CHANNEL` tick stale, out of range, or not proven by its preimage and path, or
    /// its release preimage is not the committed one.
    ChannelSettleInvalid = 55,
    /// Channel close already requested, not requested, or still inside its grace.
    ChannelCloseWindow = 56,
    /// `OPEN_PAY_CHANNEL` with a channel id not above every id the vault has already opened.
    ChannelIdNotFresh = 57,
    /// `ROTATE_OPERATOR_NODE_ID` before the previous rotation's cooldown and slashing window
    /// both elapsed.
    NodeRotationCooldown = 58,
    /// `CLOSE_OPERATOR` on a bond that still holds or owes stake, has open disputes, is inside
    /// a tab or dispute withdraw lock, or whose replaced node keys are still slashable
    /// ([`OperatorBond::close_block`]); or an operator job account that is not the operator's own.
    OperatorNotClosable = 59,
    /// `ZkSpineVault`, spine tip, challenge or payout record missing, malformed, at the wrong
    /// address, or created with degenerate rules.
    SpineVaultInvalid = 80,
    /// Spine tip at the wrong height, with a tip root that is not its fields' hash, while another
    /// tip is pending, already cancelled, or with payouts the vault cannot cover.
    SpineTipInvalid = 81,
    /// Spine challenge, answer, slash or finalize outside its window.
    SpineWindow = 82,
    /// Spine fault out of range, or answered as another kind.
    SpineFaultInvalid = 83,
    /// The answer does not prove the challenged fault absent.
    SpineResponseInvalid = 84,
    /// The outbox payout carries no verified receipt for its statement.
    SpineUnprovenPayout = 85,
    /// The outbox payout exceeds the vault's finalized liability or its spendable lamports.
    SpineLiabilityExceeded = 86,
    /// External domain attempted to authorize outflows exceeding its cumulative verified inflows.
    SpineDomainCapExceeded = 87,
    /// Rejected zero sentinel (`tip_root == 0`, `statements_root == 0`, etc.).
    SpineZeroSentinel = 88,
    /// `DRGPOOL5` multi-asset pool or vault invalid, already initialized, or mismatched.
    Pool5Invalid = 96,
    /// `DRGPOOL5` conservation, asset uniformity, or note commitment invariant failed.
    Pool5ConservationFailed = 97,
    /// `ShieldedCoReceipt` terms invalid, below `min_lot`, or outside allowed expiry window.
    CoReceiptInvalid = 98,
    /// Solver `buy_delivered` fell below `Phi_min(sold, now_slot)` in `FLASH_SETTLE_CORECEIPT_FILL`.
    CoReceiptShortfall = 99,
    /// `FLASH_BEGIN_CORECEIPT_FILL` lacked a matching atomic `FLASH_SETTLE_CORECEIPT_FILL` in the same tx.
    CoReceiptAtomicPairMissing = 100,
    /// Linked `PQMMRA02` `.zolean` theorem / `pqtlsn` oracle verification or `DRGLINK/BUS/v1` binding failed.
    CoReceiptMmrLinkFailed = 101,
    /// `PQVERF02` receipt or `PQMMRA02` link security tier is strictly below the pool's minimum required tier (`Standard128`).
    ZkTierDowngrade = 102,
    /// `INIT_POOL5` verifying-key digests are zero or not pairwise distinct (one circuit's
    /// receipts would be accepted as another statement's).
    Pool5VkDigestInvalid = 103,
    /// `DRGPAYW/v1` shielded PayWord settlement terms, mode, or dual-note invariants invalid.
    PayWordInvalid = 104,
    /// `SETTLE_OR_REFUND_POOL5_PAYWORD` payer refund (`settle_mode == 1`, `k == 0`) submitted before `expiry_slot`.
    PayWordRefundBeforeExpiry = 105,
    /// A `DRGP5TK1` retained exit ticket or `DRGP5LG1` ledger account is absent, already
    /// present, or belongs to another pool or channel.
    Pool5TicketInvalid = 106,
    /// A fiat escrow record or claim is malformed, of another pool or escrow, or its funding is
    /// not the `EXECUTE_POOL5_JOINSPLIT` it names.
    FiatEscrowInvalid = 107,
    /// `FiatRelease.endorse64` refused a seat's endorsement.
    FiatEndorsementRefused = 108,
    /// `FiatRelease.release64` refused the release.
    FiatReleaseRefused = 109,
    /// `FiatRelease.cancel64` refused the reclaim.
    FiatReclaimRefused = 110,
    /// Single-hop evidence missing or malformed, for a matrix or contract that is not the
    /// registered one, or its openings do not authenticate, or its values cannot be judged.
    HopEvidenceInvalid = 111,
    /// The single-hop evidence authenticates, and the committed output is within the matrix's
    /// rounding contract.
    HopWithinRadius = 112,
}

impl From<crate::pool5::Pool5Error> for DreggError {
    #[inline]
    fn from(e: crate::pool5::Pool5Error) -> Self {
        use crate::pool5::Pool5Error;
        match e {
            Pool5Error::NullifierAlreadySpent => Self::NullifierAlreadySpent,
            Pool5Error::UnknownRoot => Self::AnonPoolUnknownRoot,
            Pool5Error::PoolFull => Self::AnonPoolFull,
            Pool5Error::ZeroLeaf => Self::AnonPoolZeroLeaf,
            Pool5Error::InsufficientVaultFunds => Self::AnonPoolInsufficientVaultFunds,
            Pool5Error::Overflow => Self::ArithmeticOverflow,
            Pool5Error::MintMismatch => Self::MintMismatch,
            Pool5Error::ZeroVkDigest | Pool5Error::VkDigestsNotDistinct => {
                Self::Pool5VkDigestInvalid
            }
            Pool5Error::ConservationViolation
            | Pool5Error::AssetMismatch
            | Pool5Error::PublicAssetMismatch
            | Pool5Error::NonStandardNoteInSpend => Self::Pool5ConservationFailed,
            _ => Self::Pool5Invalid,
        }
    }
}

impl From<crate::coreceipt_flash::CoReceiptFlashError> for DreggError {
    #[inline]
    fn from(e: crate::coreceipt_flash::CoReceiptFlashError) -> Self {
        use crate::coreceipt_flash::CoReceiptFlashError;
        match e {
            CoReceiptFlashError::ShortfallBuyDelivered => Self::CoReceiptShortfall,
            CoReceiptFlashError::MissingAtomicSettleInstruction
            | CoReceiptFlashError::FlashLockMismatch => Self::CoReceiptAtomicPairMissing,
            CoReceiptFlashError::MissingLinkedMmrFact
            | CoReceiptFlashError::LinkedVkMismatch
            | CoReceiptFlashError::InvalidMmrLink => Self::CoReceiptMmrLinkFailed,
            CoReceiptFlashError::Overflow => Self::ArithmeticOverflow,
            CoReceiptFlashError::Pool5(pe) => Self::from(pe),
            _ => Self::CoReceiptInvalid,
        }
    }
}

impl From<crate::pool5_payword::Pool5PayWordError> for DreggError {
    #[inline]
    fn from(e: crate::pool5_payword::Pool5PayWordError) -> Self {
        use crate::pool5_payword::Pool5PayWordError;
        match e {
            Pool5PayWordError::RefundBeforeExpiry => Self::PayWordRefundBeforeExpiry,
            Pool5PayWordError::SettlerNotAuthorized => Self::Unauthorized,
            Pool5PayWordError::Overflow => Self::ArithmeticOverflow,
            Pool5PayWordError::VerificationFailed => Self::AnonPoolUnprovenOpen,
            Pool5PayWordError::Pool5(pe) => Self::from(pe),
            _ => Self::PayWordInvalid,
        }
    }
}

impl From<crate::spine_vault::SpineError> for DreggError {
    #[inline]
    fn from(e: crate::spine_vault::SpineError) -> Self {
        use crate::spine_vault::SpineError;
        match e {
            SpineError::InvalidAccount => Self::SpineVaultInvalid,
            SpineError::InvalidTip => Self::SpineTipInvalid,
            SpineError::Window => Self::SpineWindow,
            SpineError::InvalidFault => Self::SpineFaultInvalid,
            SpineError::InvalidResponse => Self::SpineResponseInvalid,
            SpineError::UnprovenPayout => Self::SpineUnprovenPayout,
            SpineError::LiabilityExceeded => Self::SpineLiabilityExceeded,
            SpineError::DomainCapExceeded => Self::SpineDomainCapExceeded,
            SpineError::ZeroSentinel => Self::SpineZeroSentinel,
            SpineError::Overflow => Self::ArithmeticOverflow,
        }
    }
}

impl From<crate::pay_channel::VaultError> for DreggError {
    #[inline]
    fn from(e: crate::pay_channel::VaultError) -> Self {
        use crate::pay_channel::VaultError;
        match e {
            VaultError::InvalidTerms | VaultError::ChannelsOpen => Self::VaultInvalid,
            VaultError::InsufficientFree => Self::VaultInsufficientFree,
            VaultError::Overflow => Self::ArithmeticOverflow,
            VaultError::Voucher(_) | VaultError::BadRelease => Self::ChannelSettleInvalid,
            VaultError::CloseWindow => Self::ChannelCloseWindow,
            VaultError::ChannelIdNotFresh => Self::ChannelIdNotFresh,
        }
    }
}

impl From<crate::tab_escrow::TabEscrowError> for DreggError {
    #[inline]
    fn from(e: crate::tab_escrow::TabEscrowError) -> Self {
        use crate::tab_escrow::TabEscrowError;
        match e {
            TabEscrowError::InvalidTerms => Self::PqTabInvalid,
            TabEscrowError::StaleOrOutOfRange
            | TabEscrowError::StepTooLarge
            | TabEscrowError::InvalidPreimage => Self::PqTabClaimInvalid,
            TabEscrowError::ExpiryWindow => Self::PqTabExpiryWindow,
            TabEscrowError::Overflow => Self::ArithmeticOverflow,
        }
    }
}

impl From<crate::scan_slash::ScanError> for DreggError {
    #[inline]
    fn from(e: crate::scan_slash::ScanError) -> Self {
        match e {
            crate::scan_slash::ScanError::MatchesHonest => Self::ScanMatchesHonest,
            _ => Self::ScanEvidenceInvalid,
        }
    }
}

impl From<crate::hop_slash::HopError> for DreggError {
    #[inline]
    fn from(e: crate::hop_slash::HopError) -> Self {
        match e {
            crate::hop_slash::HopError::WithinRadius => Self::HopWithinRadius,
            _ => Self::HopEvidenceInvalid,
        }
    }
}

impl From<crate::anon_pool::AnonPoolError> for DreggError {
    #[inline]
    fn from(e: crate::anon_pool::AnonPoolError) -> Self {
        use crate::anon_pool::AnonPoolError;
        match e {
            AnonPoolError::ZeroPoolId
            | AnonPoolError::InvalidDepth
            | AnonPoolError::InvalidDenomination
            | AnonPoolError::UnpinnedQsagProgram
            | AnonPoolError::ZeroNullifier
            | AnonPoolError::ZeroChanNym
            | AnonPoolError::ZeroChannelPda => Self::AnonPoolInvalidConfig,
            AnonPoolError::PoolIdMismatch => Self::AnonPoolIdMismatch,
            AnonPoolError::DepthMismatch => Self::AnonPoolDepthMismatch,
            AnonPoolError::InvalidSpendTicketNonce => Self::AnonPoolInvalidSpendNonce,
            AnonPoolError::ZeroLeaf => Self::AnonPoolZeroLeaf,
            AnonPoolError::PoolFull => Self::AnonPoolFull,
            AnonPoolError::UnknownRoot => Self::AnonPoolUnknownRoot,
            AnonPoolError::NullifierAlreadySpent => Self::NullifierAlreadySpent,
            AnonPoolError::DenominationMismatch => Self::AnonPoolDenominationMismatch,
            AnonPoolError::AlreadyInitialized => Self::AlreadyInitialized,
            AnonPoolError::InvalidSpendGate => Self::AnonPoolInvalidSpendGate,
            AnonPoolError::SpendReceiptMissing
            | AnonPoolError::SpendReceiptVkMismatch
            | AnonPoolError::SpendReceiptStatementMismatch => Self::AnonPoolUnprovenOpen,
            AnonPoolError::SpendReceiptTierDowngrade => Self::ZkTierDowngrade,
        }
    }
}

/// Sybil-capped reputation weight: `min(bond, max_bond_cap) * isqrt(min(epochs_clean, 15) + 1)`.
#[inline]
pub const fn compute_reputation_weight(bond: u64, max_bond_cap: u64, epochs_clean: u64) -> u128 {
    let capped = if bond < max_bond_cap {
        bond
    } else {
        max_bond_cap
    };
    let clean = if epochs_clean > MAX_CLEAN_EPOCHS {
        MAX_CLEAN_EPOCHS
    } else {
        epochs_clean
    };
    let factor = (clean + 1).isqrt();
    (capped as u128) * (factor as u128)
}

/// Exact `DRGTAB01` claim split with strict conservation (`creator_royalty + worker_payout + treasury_payout == total`).
/// Escrows funded in `$DREGG` charge `0%` treasury fee (`100%` to the GPU worker net of model royalty).
/// Escrows funded in SOL or other SPL tokens charge `treasury_bps` (default `15%`, i.e., `85/15`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PaymentSplit {
    pub creator_royalty: u64,
    pub worker_payout: u64,
    pub treasury_payout: u64,
}

pub fn compute_payment_split(
    total_amount: u64,
    is_dregg_payment: bool,
    treasury_bps: u16,
    royalty_bps: u16,
) -> Option<PaymentSplit> {
    if u64::from(royalty_bps) > BPS_DENOM || u64::from(treasury_bps) > BPS_DENOM {
        return None;
    }
    let creator_royalty =
        ((total_amount as u128) * (royalty_bps as u128) / (BPS_DENOM as u128)) as u64;
    let net = total_amount.checked_sub(creator_royalty)?;
    let treasury_payout = if is_dregg_payment {
        0u64
    } else {
        ((net as u128) * (treasury_bps as u128) / (BPS_DENOM as u128)) as u64
    };
    let worker_payout = net.checked_sub(treasury_payout)?;
    Some(PaymentSplit {
        creator_royalty,
        worker_payout,
        treasury_payout,
    })
}

/// Exact `10/90` slash split (`bounty + treasury == slash_total`), conserving every atomic unit:
/// `10%` (`SLASH_FINDER_BPS`) goes to the challenger/finder and `90%` goes to treasury/burn.
/// Even a guilty worker that disputes its own receipt from a second sybil wallet loses `90%`
/// of its slashed stake.
pub fn compute_slash_split(total_at_risk: u64, slash_bps: u16) -> Option<(u64, u64, u64)> {
    if slash_bps == 0 || u64::from(slash_bps) > BPS_DENOM {
        return None;
    }
    let slash_total = ((total_at_risk as u128) * (slash_bps as u128) / (BPS_DENOM as u128)) as u64;
    let bounty =
        ((slash_total as u128) * (SLASH_FINDER_BPS as u128) / (BPS_DENOM as u128)) as u64;
    let treasury = slash_total - bounty;
    Some((slash_total, bounty, treasury))
}

/// Finder share in basis points for `Ed448` fraud slashes (same `10%` finder / `90%` treasury/burn
/// split as [`SLASH_FINDER_BPS`]).
pub const ED448_FRAUD_FINDER_BPS: u16 = SLASH_FINDER_BPS;

/// Exact `10/90` `Ed448` fraud slash split (`finder_bounty + treasury == slash_total`), matching
/// [`compute_slash_split`].
pub fn compute_ed448_fraud_slash_split(
    total_at_risk: u64,
    slash_bps: u16,
) -> Option<(u64, u64, u64)> {
    compute_slash_split(total_at_risk, slash_bps)
}

/// Check RFC 8032 canonical scalar `s < L` without heap allocation.
pub fn scalar_is_canonical(s: &[u8; 32]) -> bool {
    const ORDER_L: [u64; 4] = [
        0x5812_631a_5cf5_d3ed,
        0x14de_f9de_a2f7_9cd6,
        0x0000_0000_0000_0000,
        0x1000_0000_0000_0000,
    ];
    let limbs = [
        u64::from_le_bytes(s[0..8].try_into().unwrap()),
        u64::from_le_bytes(s[8..16].try_into().unwrap()),
        u64::from_le_bytes(s[16..24].try_into().unwrap()),
        u64::from_le_bytes(s[24..32].try_into().unwrap()),
    ];
    for i in (0..4).rev() {
        if limbs[i] < ORDER_L[i] {
            return true;
        }
        if limbs[i] > ORDER_L[i] {
            return false;
        }
    }
    false
}

/// Check that the compressed Edwards `y`-coordinate (low 255 bits) is strictly `< 2^255 - 19`.
pub fn ed25519_y_is_canonical(bytes: &[u8; 32]) -> bool {
    const P_ED: [u64; 4] = [
        0xffff_ffff_ffff_ffed,
        0xffff_ffff_ffff_ffff,
        0xffff_ffff_ffff_ffff,
        0x7fff_ffff_ffff_ffff,
    ];
    let mut y = *bytes;
    y[31] &= 0x7f;
    let limbs = [
        u64::from_le_bytes(y[0..8].try_into().unwrap()),
        u64::from_le_bytes(y[8..16].try_into().unwrap()),
        u64::from_le_bytes(y[16..24].try_into().unwrap()),
        u64::from_le_bytes(y[24..32].try_into().unwrap()),
    ];
    for i in (0..4).rev() {
        if limbs[i] < P_ED[i] {
            return true;
        }
        if limbs[i] > P_ED[i] {
            return false;
        }
    }
    false
}

// -----------------------------------------------------------------------------------------------
// Fixed-size On-Chain Account Structs (zero-alloc deterministic little-endian codecs)
// -----------------------------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ProtocolConfig {
    pub authority: [u8; 32],
    pub dregg_mint: [u8; 32],
    pub builder_treasury: [u8; 32],
    pub col_dispute_program_id: [u8; 32],
    pub treasury_bps: u16,
    pub slash_bps: u16,
    pub unbond_slots: u64,
    pub challenge_window_slots: u64,
    pub max_bond_cap: u64,
    pub min_operator_bond: u64,
    pub dregg_decimals: u8,
    pub bump: u8,
}

impl ProtocolConfig {
    pub const LEN: usize = 8 + 32 * 4 + 2 * 2 + 8 * 4 + 2;

    /// Minimum `unbond_slots` required so an operator can never race `withdraw_unbond` past
    /// an in-window `StreamReceipt` challenge + `Dispute58` court resolution.
    #[inline]
    pub const fn min_required_unbond_slots(challenge_window_slots: u64) -> Option<u64> {
        let Some(s1) = challenge_window_slots.checked_add(COURT_WINDOW_SLOTS) else {
            return None;
        };
        let Some(s2) = s1.checked_add(UNBOND_SAFETY_SLOTS) else {
            return None;
        };
        if s2 > MIN_UNBOND_SLOTS {
            Some(s2)
        } else {
            Some(MIN_UNBOND_SLOTS)
        }
    }

    /// First slot `WITHDRAW_UNBOND` may move stake that backed an escrow claimable until
    /// `last_claim_slot`. A receipt the worker issues as late as that slot (dated up to
    /// [`MAX_RECEIPT_FUTURE_SKEW_SLOTS`] ahead) stays open to a scan slash, an `Ed448` slash or
    /// `OPEN_BOND_DISPUTE` for the whole challenge window, and a dispute opened on its last slot
    /// still reaches a verdict: the same span [`Self::min_required_unbond_slots`] puts after an
    /// unbond request, here counted from the end of the escrow.
    #[inline]
    pub const fn tab_withdraw_lock_slot(
        challenge_window_slots: u64,
        last_claim_slot: u64,
    ) -> Option<u64> {
        let Some(span) = Self::min_required_unbond_slots(challenge_window_slots) else {
            return None;
        };
        let Some(latest_issued) = last_claim_slot.checked_add(MAX_RECEIPT_FUTURE_SKEW_SLOTS) else {
            return None;
        };
        latest_issued.checked_add(span)
    }

    /// Minimum active staked `$DREGG` a worker needs for a `DRGTAB01` escrow to be opened to it.
    #[inline]
    pub const fn slash_penalty_floor(&self) -> u64 {
        let p =
            ((self.min_operator_bond as u128) * (self.slash_bps as u128) / (BPS_DENOM as u128))
                as u64;
        if p > self.min_operator_bond {
            p
        } else {
            self.min_operator_bond
        }
    }

    pub fn pack(&self, dst: &mut [u8]) -> Option<()> {
        if dst.len() < Self::LEN {
            return None;
        }
        let mut o = 0;
        write_bytes(dst, &mut o, &disc::CONFIG);
        write_bytes(dst, &mut o, &self.authority);
        write_bytes(dst, &mut o, &self.dregg_mint);
        write_bytes(dst, &mut o, &self.builder_treasury);
        write_bytes(dst, &mut o, &self.col_dispute_program_id);
        write_u16(dst, &mut o, self.treasury_bps);
        write_u16(dst, &mut o, self.slash_bps);
        write_u64(dst, &mut o, self.unbond_slots);
        write_u64(dst, &mut o, self.challenge_window_slots);
        write_u64(dst, &mut o, self.max_bond_cap);
        write_u64(dst, &mut o, self.min_operator_bond);
        dst[o] = self.dregg_decimals;
        dst[o + 1] = self.bump;
        Some(())
    }

    pub fn unpack(src: &[u8]) -> Option<Self> {
        if src.len() < Self::LEN || src[..8] != disc::CONFIG {
            return None;
        }
        let mut o = 8;
        Some(Self {
            authority: read_32(src, &mut o),
            dregg_mint: read_32(src, &mut o),
            builder_treasury: read_32(src, &mut o),
            col_dispute_program_id: read_32(src, &mut o),
            treasury_bps: read_u16(src, &mut o),
            slash_bps: read_u16(src, &mut o),
            unbond_slots: read_u64(src, &mut o),
            challenge_window_slots: read_u64(src, &mut o),
            max_bond_cap: read_u64(src, &mut o),
            min_operator_bond: read_u64(src, &mut o),
            dregg_decimals: src[o],
            bump: src[o + 1],
        })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ModelRecord {
    pub model_id: u64,
    pub registrar: [u8; 32],
    /// For `num_layers == 1`: single-matrix `PTQ1_0` weight Merkle root (`W_matrix_root`).
    /// For `num_layers > 1`: `ModelManifest` Merkle root over `ManifestEntry` leaves (`1..=512`).
    pub ptq1_merkle_root: [u8; 32],
    pub dim_m: u32,
    pub dim_k: u32,
    pub dim_n: u32,
    pub dim_r: u32,
    pub num_layers: u32,
    pub block_admissible_flag: u8,
    pub creator_royalty_pubkey: [u8; 32],
    pub royalty_bps: u16,
    pub bump: u8,
    /// Dedicated `Dispute58` Case B `W` column-root Merkle tree root (`DPW/WMAT` or manifest root).
    pub w_mat_root: [u8; 32],
    /// Dedicated `Dispute58` Case A `H'_W` column-root Merkle tree root (`DPW/HMAT` or manifest root).
    pub h_mat_root: [u8; 32],
    /// Case A flattened ring-packing inner dimension (`ell * n`, e.g. `16,384` or `32,768`).
    pub case_a_len: u32,
    /// `Dispute58` [`ScaleMode`](crate::col_dispute::dispute58::ScaleMode)
    /// (`0 = ColMaxNorm7Int`, `1 = ColSharedExp14`, `2 = F16Scaled`).
    pub scale_mode: u8,
    /// `Dispute58` integer `f16` bit-shift exponent (`0` for `f16_of_small_int`).
    pub scale_shift_s: i8,
}

impl ModelRecord {
    pub const LEN: usize = 8 + 8 + 32 * 3 + 4 * 5 + 1 + 2 + 1 + 32 * 2 + 4 + 1 + 1;

    pub const fn is_manifest(&self) -> bool {
        self.num_layers > 1
    }

    pub fn pack(&self, dst: &mut [u8]) -> Option<()> {
        if dst.len() < Self::LEN {
            return None;
        }
        let mut o = 0;
        write_bytes(dst, &mut o, &disc::MODEL);
        write_u64(dst, &mut o, self.model_id);
        write_bytes(dst, &mut o, &self.registrar);
        write_bytes(dst, &mut o, &self.ptq1_merkle_root);
        write_u32(dst, &mut o, self.dim_m);
        write_u32(dst, &mut o, self.dim_k);
        write_u32(dst, &mut o, self.dim_n);
        write_u32(dst, &mut o, self.dim_r);
        write_u32(dst, &mut o, self.num_layers);
        dst[o] = self.block_admissible_flag;
        o += 1;
        write_bytes(dst, &mut o, &self.creator_royalty_pubkey);
        write_u16(dst, &mut o, self.royalty_bps);
        dst[o] = self.bump;
        o += 1;
        write_bytes(dst, &mut o, &self.w_mat_root);
        write_bytes(dst, &mut o, &self.h_mat_root);
        write_u32(dst, &mut o, self.case_a_len);
        dst[o] = self.scale_mode;
        dst[o + 1] = self.scale_shift_s as u8;
        Some(())
    }

    pub fn unpack(src: &[u8]) -> Option<Self> {
        if src.len() < Self::LEN || src[..8] != disc::MODEL {
            return None;
        }
        let mut o = 8;
        let model_id = read_u64(src, &mut o);
        let registrar = read_32(src, &mut o);
        let ptq1_merkle_root = read_32(src, &mut o);
        let dim_m = read_u32(src, &mut o);
        let dim_k = read_u32(src, &mut o);
        let dim_n = read_u32(src, &mut o);
        let dim_r = read_u32(src, &mut o);
        let num_layers = read_u32(src, &mut o);
        let block_admissible_flag = src[o];
        o += 1;
        let creator_royalty_pubkey = read_32(src, &mut o);
        let royalty_bps = read_u16(src, &mut o);
        let bump = src[o];
        o += 1;
        let w_mat_root = read_32(src, &mut o);
        let h_mat_root = read_32(src, &mut o);
        let case_a_len = read_u32(src, &mut o);
        let scale_mode = src[o];
        let scale_shift_s = src[o + 1] as i8;
        Some(Self {
            model_id,
            registrar,
            ptq1_merkle_root,
            dim_m,
            dim_k,
            dim_n,
            dim_r,
            num_layers,
            block_admissible_flag,
            creator_royalty_pubkey,
            royalty_bps,
            bump,
            w_mat_root,
            h_mat_root,
            case_a_len,
            scale_mode,
            scale_shift_s,
        })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OperatorBond {
    pub operator: [u8; 32],
    pub vault: [u8; 32],
    pub bonded_amount: u64,
    pub unbonding_amount: u64,
    pub unbond_requested_slot: u64,
    pub unbond_ready_slot: u64,
    pub withdraw_locked_until_slot: u64,
    pub epochs_clean: u64,
    pub reputation_weight: u128,
    pub slashed_count: u32,
    pub active_challenges: u32,
    pub active_disputes: u32,
    pub total_slashed: u64,
    pub auto_compound: u8,
    pub active: u8,
    pub bump: u8,
    pub vault_bump: u8,
    pub last_clean_epoch: u64,
}

/// Account order of `CLOSE_OPERATOR` ([`ix::CLOSE_OPERATOR`]).
///
/// `vault` is the bond's Token-2022 `$DREGG` vault: any balance it still holds (a donation, or
/// dust left after a slash; the bond itself accounts for none of it once drained) moves to
/// `operator_dregg` first, so a third party cannot pin the account open by sending it one atom.
/// `node_id`, `pop_job` and `rotate_job` are the operator's `[nodeid, operator]` identity and its
/// own registration / rotation proof-of-possession jobs; each may be empty and is closed when not.
pub mod close_operator_accounts {
    pub const OPERATOR: usize = 0;
    pub const CONFIG: usize = 1;
    pub const BOND: usize = 2;
    pub const VAULT: usize = 3;
    pub const OPERATOR_DREGG: usize = 4;
    pub const DREGG_MINT: usize = 5;
    pub const TOKEN_2022: usize = 6;
    pub const NODE_ID: usize = 7;
    pub const POP_JOB: usize = 8;
    pub const ROTATE_JOB: usize = 9;
    pub const LEN: usize = 10;
}

/// Why `CLOSE_OPERATOR` refuses to close a bond ([`OperatorBond::close_block`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CloseOperatorBlock {
    /// Stake is still bonded: `unbond` it first.
    Bonded(u64),
    /// An unbond is still pending: `withdraw-unbond` it first.
    Unbonding(u64),
    /// Disputes or fraud jobs against the operator are still open.
    OpenDisputes(u32),
    /// A tab or court lock holds the bond until this slot.
    WithdrawLocked(u64),
    /// Evidence signed by the node keys the last rotation replaced convicts until this slot.
    ReplacedKeysSlashable(u64),
}

impl OperatorBond {
    pub const LEN: usize = 8 + 32 * 2 + 8 * 6 + 16 + 4 * 3 + 8 + 4 + 8;

    /// `None` if `CLOSE_OPERATOR` closes this bond at `slot`, else the first reason it does not.
    /// `replaced_keys_valid_until` is the operator identity's `prev_valid_until_slot` (`0` with no
    /// identity or no rotation). The program and the operator tooling both decide with this.
    pub fn close_block(&self, replaced_keys_valid_until: u64, slot: u64) -> Option<CloseOperatorBlock> {
        if self.bonded_amount != 0 {
            return Some(CloseOperatorBlock::Bonded(self.bonded_amount));
        }
        if self.unbonding_amount != 0 {
            return Some(CloseOperatorBlock::Unbonding(self.unbonding_amount));
        }
        let open = self.active_disputes.saturating_add(self.active_challenges);
        if open != 0 {
            return Some(CloseOperatorBlock::OpenDisputes(open));
        }
        let locked = self.withdraw_locked_until_slot.max(self.unbond_ready_slot);
        if slot < locked {
            return Some(CloseOperatorBlock::WithdrawLocked(locked));
        }
        if slot < replaced_keys_valid_until {
            return Some(CloseOperatorBlock::ReplacedKeysSlashable(replaced_keys_valid_until));
        }
        None
    }

    pub fn can_compound(&self) -> bool {
        self.active != 0 && self.unbonding_amount == 0 && self.auto_compound != 0
    }

    pub fn pack(&self, dst: &mut [u8]) -> Option<()> {
        if dst.len() < Self::LEN {
            return None;
        }
        let mut o = 0;
        write_bytes(dst, &mut o, &disc::OPERATOR);
        write_bytes(dst, &mut o, &self.operator);
        write_bytes(dst, &mut o, &self.vault);
        write_u64(dst, &mut o, self.bonded_amount);
        write_u64(dst, &mut o, self.unbonding_amount);
        write_u64(dst, &mut o, self.unbond_requested_slot);
        write_u64(dst, &mut o, self.unbond_ready_slot);
        write_u64(dst, &mut o, self.withdraw_locked_until_slot);
        write_u64(dst, &mut o, self.epochs_clean);
        write_u128(dst, &mut o, self.reputation_weight);
        write_u32(dst, &mut o, self.slashed_count);
        write_u32(dst, &mut o, self.active_challenges);
        write_u32(dst, &mut o, self.active_disputes);
        write_u64(dst, &mut o, self.total_slashed);
        dst[o] = self.auto_compound;
        dst[o + 1] = self.active;
        dst[o + 2] = self.bump;
        dst[o + 3] = self.vault_bump;
        dst[o + 4..o + 12].copy_from_slice(&self.last_clean_epoch.to_le_bytes());
        Some(())
    }

    pub fn unpack(src: &[u8]) -> Option<Self> {
        if src.len() < Self::LEN || src[..8] != disc::OPERATOR {
            return None;
        }
        let mut o = 8;
        Some(Self {
            operator: read_32(src, &mut o),
            vault: read_32(src, &mut o),
            bonded_amount: read_u64(src, &mut o),
            unbonding_amount: read_u64(src, &mut o),
            unbond_requested_slot: read_u64(src, &mut o),
            unbond_ready_slot: read_u64(src, &mut o),
            withdraw_locked_until_slot: read_u64(src, &mut o),
            epochs_clean: read_u64(src, &mut o),
            reputation_weight: read_u128(src, &mut o),
            slashed_count: read_u32(src, &mut o),
            active_challenges: read_u32(src, &mut o),
            active_disputes: read_u32(src, &mut o),
            total_slashed: read_u64(src, &mut o),
            auto_compound: src[o],
            active: src[o + 1],
            bump: src[o + 2],
            vault_bump: src[o + 3],
            last_clean_epoch: u64::from_le_bytes(src[o + 4..o + 12].try_into().ok()?),
        })
    }
}

// -----------------------------------------------------------------------------------------------
// Instruction Payloads
// -----------------------------------------------------------------------------------------------

/// Body of `UPDATE_CONFIG`, signed by `ProtocolConfig::authority`. Replaces every operational
/// parameter at once; `dregg_mint` and `col_dispute_program_id` stay as `INIT_CONFIG` set them,
/// since bond vaults are denominated in the one and every pending slash is judged by the other.
/// The program checks the same bounds `INIT_CONFIG` does, and that both keys are non-zero.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct UpdateConfigArgs {
    pub new_authority: [u8; 32],
    pub builder_treasury: [u8; 32],
    pub treasury_bps: u16,
    pub slash_bps: u16,
    pub unbond_slots: u64,
    pub challenge_window_slots: u64,
    pub max_bond_cap: u64,
    pub min_operator_bond: u64,
}

impl UpdateConfigArgs {
    pub const BODY_LEN: usize = 32 * 2 + 2 * 2 + 8 * 4;

    pub fn encode_bytes(&self) -> [u8; 1 + Self::BODY_LEN] {
        let mut out = [0u8; 1 + Self::BODY_LEN];
        out[0] = ix::UPDATE_CONFIG;
        let mut o = 1;
        write_bytes(&mut out, &mut o, &self.new_authority);
        write_bytes(&mut out, &mut o, &self.builder_treasury);
        write_u16(&mut out, &mut o, self.treasury_bps);
        write_u16(&mut out, &mut o, self.slash_bps);
        write_u64(&mut out, &mut o, self.unbond_slots);
        write_u64(&mut out, &mut o, self.challenge_window_slots);
        write_u64(&mut out, &mut o, self.max_bond_cap);
        write_u64(&mut out, &mut o, self.min_operator_bond);
        out
    }

    pub fn decode(body: &[u8]) -> Option<Self> {
        if body.len() != Self::BODY_LEN {
            return None;
        }
        let mut o = 0;
        Some(Self {
            new_authority: read_32(body, &mut o),
            builder_treasury: read_32(body, &mut o),
            treasury_bps: read_u16(body, &mut o),
            slash_bps: read_u16(body, &mut o),
            unbond_slots: read_u64(body, &mut o),
            challenge_window_slots: read_u64(body, &mut o),
            max_bond_cap: read_u64(body, &mut o),
            min_operator_bond: read_u64(body, &mut o),
        })
    }
}

/// Body of `UPDATE_MODEL_RECORD`: the model's royalty terms, the only part of a `ModelRecord`
/// that may change (its weight roots, dimensions and scale mode decide every dispute over a
/// receipt already issued). `ProtocolConfig::authority` sets any terms up to `MAX_ROYALTY_BPS`;
/// the current `creator_royalty_pubkey` may move its royalty to another key and lower its rate.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct UpdateModelRecordArgs {
    pub creator_royalty_pubkey: [u8; 32],
    pub royalty_bps: u16,
}

impl UpdateModelRecordArgs {
    pub const BODY_LEN: usize = 32 + 2;

    pub fn encode_bytes(&self) -> [u8; 1 + Self::BODY_LEN] {
        let mut out = [0u8; 1 + Self::BODY_LEN];
        out[0] = ix::UPDATE_MODEL_RECORD;
        let mut o = 1;
        write_bytes(&mut out, &mut o, &self.creator_royalty_pubkey);
        write_u16(&mut out, &mut o, self.royalty_bps);
        out
    }

    pub fn decode(body: &[u8]) -> Option<Self> {
        if body.len() != Self::BODY_LEN {
            return None;
        }
        let mut o = 0;
        Some(Self { creator_royalty_pubkey: read_32(body, &mut o), royalty_bps: read_u16(body, &mut o) })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct InitConfigArgs {
    pub col_dispute_program_id: [u8; 32],
    pub dregg_mint: [u8; 32],
    pub builder_treasury: [u8; 32],
    pub treasury_bps: u16,
    pub slash_bps: u16,
    pub unbond_slots: u64,
    pub challenge_window_slots: u64,
    pub max_bond_cap: u64,
    pub min_operator_bond: u64,
    pub dregg_decimals: u8,
}

impl InitConfigArgs {
    pub const BODY_LEN: usize = 32 * 3 + 2 * 2 + 8 * 4 + 1;

    pub fn encode_bytes(&self) -> [u8; 1 + Self::BODY_LEN] {
        let mut out = [0u8; 1 + Self::BODY_LEN];
        out[0] = ix::INIT_CONFIG;
        let mut o = 1;
        write_bytes(&mut out, &mut o, &self.col_dispute_program_id);
        write_bytes(&mut out, &mut o, &self.dregg_mint);
        write_bytes(&mut out, &mut o, &self.builder_treasury);
        write_u16(&mut out, &mut o, self.treasury_bps);
        write_u16(&mut out, &mut o, self.slash_bps);
        write_u64(&mut out, &mut o, self.unbond_slots);
        write_u64(&mut out, &mut o, self.challenge_window_slots);
        write_u64(&mut out, &mut o, self.max_bond_cap);
        write_u64(&mut out, &mut o, self.min_operator_bond);
        out[o] = self.dregg_decimals;
        out
    }

    pub fn decode(body: &[u8]) -> Option<Self> {
        if body.len() != Self::BODY_LEN {
            return None;
        }
        let mut o = 0;
        Some(Self {
            col_dispute_program_id: read_32(body, &mut o),
            dregg_mint: read_32(body, &mut o),
            builder_treasury: read_32(body, &mut o),
            treasury_bps: read_u16(body, &mut o),
            slash_bps: read_u16(body, &mut o),
            unbond_slots: read_u64(body, &mut o),
            challenge_window_slots: read_u64(body, &mut o),
            max_bond_cap: read_u64(body, &mut o),
            min_operator_bond: read_u64(body, &mut o),
            dregg_decimals: body[o],
        })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RegisterModelArgs {
    pub model_id: u64,
    pub ptq1_merkle_root: [u8; 32],
    pub dim_m: u32,
    pub dim_k: u32,
    pub dim_n: u32,
    pub dim_r: u32,
    pub num_layers: u32,
    pub block_admissible_flag: u8,
    pub creator_royalty_pubkey: [u8; 32],
    pub royalty_bps: u16,
}

impl RegisterModelArgs {
    pub const BODY_LEN: usize = 8 + 32 + 4 * 5 + 1 + 32 + 2;

    pub fn encode_bytes(&self) -> [u8; 1 + Self::BODY_LEN] {
        let mut out = [0u8; 1 + Self::BODY_LEN];
        out[0] = ix::REGISTER_MODEL;
        let mut o = 1;
        write_u64(&mut out, &mut o, self.model_id);
        write_bytes(&mut out, &mut o, &self.ptq1_merkle_root);
        write_u32(&mut out, &mut o, self.dim_m);
        write_u32(&mut out, &mut o, self.dim_k);
        write_u32(&mut out, &mut o, self.dim_n);
        write_u32(&mut out, &mut o, self.dim_r);
        write_u32(&mut out, &mut o, self.num_layers);
        out[o] = self.block_admissible_flag;
        o += 1;
        write_bytes(&mut out, &mut o, &self.creator_royalty_pubkey);
        write_u16(&mut out, &mut o, self.royalty_bps);
        out
    }

    pub fn decode(body: &[u8]) -> Option<Self> {
        if body.len() != Self::BODY_LEN {
            return None;
        }
        let mut o = 0;
        let model_id = read_u64(body, &mut o);
        let ptq1_merkle_root = read_32(body, &mut o);
        let dim_m = read_u32(body, &mut o);
        let dim_k = read_u32(body, &mut o);
        let dim_n = read_u32(body, &mut o);
        let dim_r = read_u32(body, &mut o);
        let num_layers = read_u32(body, &mut o);
        let block_admissible_flag = body[o];
        o += 1;
        let creator_royalty_pubkey = read_32(body, &mut o);
        let royalty_bps = read_u16(body, &mut o);
        Some(Self {
            model_id,
            ptq1_merkle_root,
            dim_m,
            dim_k,
            dim_n,
            dim_r,
            num_layers,
            block_admissible_flag,
            creator_royalty_pubkey,
            royalty_bps,
        })
    }
}

/// Extended `REGISTER_MODEL` payload carrying dedicated `Dispute58` `W` + `H'_W` roots & integer scale metadata.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RegisterStreamModelArgs {
    pub base: RegisterModelArgs,
    pub w_mat_root: [u8; 32],
    pub h_mat_root: [u8; 32],
    pub case_a_len: u32,
    pub scale_mode: u8,
    pub scale_shift_s: i8,
}

impl RegisterStreamModelArgs {
    pub const BODY_LEN: usize = RegisterModelArgs::BODY_LEN + 32 * 2 + 4 + 1 + 1;

    pub fn encode_bytes(&self) -> [u8; 1 + Self::BODY_LEN] {
        let mut out = [0u8; 1 + Self::BODY_LEN];
        let prefix = self.base.encode_bytes();
        out[..prefix.len()].copy_from_slice(&prefix);
        let mut o = prefix.len();
        write_bytes(&mut out, &mut o, &self.w_mat_root);
        write_bytes(&mut out, &mut o, &self.h_mat_root);
        write_u32(&mut out, &mut o, self.case_a_len);
        out[o] = self.scale_mode;
        out[o + 1] = self.scale_shift_s as u8;
        out
    }

    pub fn decode(body: &[u8]) -> Option<Self> {
        if body.len() != Self::BODY_LEN {
            return None;
        }
        let base = RegisterModelArgs::decode(&body[..RegisterModelArgs::BODY_LEN])?;
        let mut o = RegisterModelArgs::BODY_LEN;
        let w_mat_root = read_32(body, &mut o);
        let h_mat_root = read_32(body, &mut o);
        let case_a_len = read_u32(body, &mut o);
        let scale_mode = body[o];
        let scale_shift_s = body[o + 1] as i8;
        Some(Self {
            base,
            w_mat_root,
            h_mat_root,
            case_a_len,
            scale_mode,
            scale_shift_s,
        })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BondOperatorArgs {
    pub amount: u64,
    pub auto_compound: u8,
}

impl BondOperatorArgs {
    pub const BODY_LEN: usize = 9;

    pub fn encode_bytes(&self) -> [u8; 1 + Self::BODY_LEN] {
        let mut out = [0u8; 1 + Self::BODY_LEN];
        out[0] = ix::BOND_OPERATOR;
        out[1..9].copy_from_slice(&self.amount.to_le_bytes());
        out[9] = self.auto_compound;
        out
    }

    pub fn decode(body: &[u8]) -> Option<Self> {
        if body.len() != Self::BODY_LEN {
            return None;
        }
        let mut o = 0;
        Some(Self {
            amount: read_u64(body, &mut o),
            auto_compound: body[o],
        })
    }
}

/// Compact instruction body for `DISPUTE_WINNING_TILE` (`15 B`): points into a caller-staged
/// witness account containing `blocks(3584 B) || q(128 B) || merkle_path(path_len * 32 B)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DisputeWinningTileArgs {
    pub witness_offset: u32,
    pub prime_idx: u8,
    pub bl: u32,
    pub bj: u32,
    pub off_diag_idx: u8,
    pub path_len: u8,
}

impl DisputeWinningTileArgs {
    pub const BODY_LEN: usize = 4 + 1 + 4 + 4 + 1 + 1;
    pub const MAX_PATH_LEN: usize = 20;
    pub const TILE_WITNESS_PREFIX: usize = TILE * PTQ1_BLOCK_BYTES + TILE; // 3,712 B

    pub fn encode_bytes(&self) -> [u8; 1 + Self::BODY_LEN] {
        let mut out = [0u8; 1 + Self::BODY_LEN];
        out[0] = ix::DISPUTE_WINNING_TILE;
        let mut o = 1;
        write_u32(&mut out, &mut o, self.witness_offset);
        out[o] = self.prime_idx;
        o += 1;
        write_u32(&mut out, &mut o, self.bl);
        write_u32(&mut out, &mut o, self.bj);
        out[o] = self.off_diag_idx;
        out[o + 1] = self.path_len;
        out
    }

    pub fn decode(body: &[u8]) -> Option<Self> {
        if body.len() != Self::BODY_LEN {
            return None;
        }
        let mut o = 0;
        let witness_offset = read_u32(body, &mut o);
        let prime_idx = body[o];
        o += 1;
        let bl = read_u32(body, &mut o);
        let bj = read_u32(body, &mut o);
        let off_diag_idx = body[o];
        let path_len = body[o + 1];
        Some(Self {
            witness_offset,
            prime_idx,
            bl,
            bj,
            off_diag_idx,
            path_len,
        })
    }
}

// -----------------------------------------------------------------------------------------------
// Zero-Alloc `PTQ1_0` Inadmissibility Check (`0 B` heap, < 3 KiB SBF stack frame)
// -----------------------------------------------------------------------------------------------

const KRON_MIN_RANK: usize = 12;
const SUB32: usize = TILE / 4; // 32
const OFF_DIAG_MIN_RANK_128: usize = (3 * SUB32) / 4; // 24

/// Precompute `(byte_offset, power_of_3)` inside a 28-byte `PTQ1_0` column block for row `0..128`.
#[inline(always)]
const fn ptq1_row_addr(row: usize) -> (usize, u8) {
    const POW3: [u8; 5] = [1, 3, 9, 27, 81];
    if row < 80 {
        (row & 15, POW3[row >> 4])
    } else if row < 120 {
        let off = row - 80;
        (16 + (off & 7), POW3[off >> 3])
    } else {
        let off = row - 120;
        (24 + (off & 1), POW3[off >> 1])
    }
}

#[inline(always)]
const fn prime_mu(p: u32) -> u64 {
    (1u64 << 32) / (p as u64)
}

/// Wrapping Barrett reduction for `p in 157..=251`, `x < 2^32`: `x * mu < 2^57 < 2^64`, so
/// wrapping multiplication compiles to a single SBF `mul64` even with `overflow-checks = true`.
#[inline(always)]
const fn red_fast(x: u32, p: u32, mu: u64) -> u32 {
    let q = ((x as u64).wrapping_mul(mu) >> 32) as u32;
    let r = x.wrapping_sub(q.wrapping_mul(p));
    if r >= p { r - p } else { r }
}

#[inline(always)]
fn precompute_col_lut(q: &[i8], f: &Prime) -> [[u8; 4]; TILE] {
    let mut lut = [[0u8; 4]; TILE];
    let p = f.p as u8;
    for c in 0..TILE {
        let pos = f.from_i64(q[c] as i64) as u8;
        let neg = if pos == 0 { 0 } else { p - pos };
        lut[c] = [neg, 0, pos, 0];
    }
    lut
}

#[inline(always)]
fn ptq1_cell_from_addr(
    blocks: &[u8; TILE * PTQ1_BLOCK_BYTES],
    lut: &[[u8; 4]; TILE],
    byte_off: usize,
    power: u8,
    col: usize,
) -> u8 {
    let digit = blocks[(col & 127).wrapping_mul(PTQ1_BLOCK_BYTES).wrapping_add(byte_off)]
        .wrapping_mul(power);
    let idx = ((u32::from(digit).wrapping_mul(3) >> 8) as usize) & 3;
    lut[col & 127][idx]
}

#[inline(never)]
fn rank_until_u8(a: &mut [u8], r: usize, f: &Prime, required: usize) -> usize {
    let p = f.p;
    let mu = prime_mu(p);
    let mut rank = 0usize;
    for col in 0..r {
        let Some(piv) = (rank..r).find(|&row| a[row.wrapping_mul(r).wrapping_add(col)] != 0) else {
            continue;
        };
        if piv != rank {
            for k in col..r {
                a.swap(
                    piv.wrapping_mul(r).wrapping_add(k),
                    rank.wrapping_mul(r).wrapping_add(k),
                );
            }
        }
        let piv_val = a[rank.wrapping_mul(r).wrapping_add(col)] as u32;
        let inv = f.inv(piv_val);
        let p_minus_inv = p - inv;
        let (head, tail) = a.split_at_mut(rank.wrapping_add(1).wrapping_mul(r));
        let piv_tail =
            &head[rank.wrapping_mul(r).wrapping_add(col).wrapping_add(1)..rank.wrapping_add(1).wrapping_mul(r)];
        for row_slice in tail.chunks_exact_mut(r) {
            let entry = row_slice[col] as u32;
            if entry == 0 {
                continue;
            }
            let nf = red_fast(entry.wrapping_mul(p_minus_inv), p, mu);
            for (dst, &src) in row_slice[col + 1..].iter_mut().zip(piv_tail) {
                let sum = u32::from(*dst).wrapping_add(nf.wrapping_mul(u32::from(src)));
                *dst = red_fast(sum, p, mu) as u8;
            }
        }
        rank += 1;
        if rank == required {
            break;
        }
    }
    rank
}

#[inline(never)]
fn off_diag_minor_deficient_noalloc(
    blocks: &[u8; TILE * PTQ1_BLOCK_BYTES],
    lut: &[[u8; 4]; TILE],
    f: &Prime,
    off_diag_idx: u8,
) -> bool {
    let idx = usize::from(off_diag_idx) % 12;
    let a = idx / 3;
    let b = idx % 3 + usize::from(idx % 3 >= a);
    let mut minor = [0u8; SUB32 * SUB32];
    for row in 0..SUB32 {
        let (byte_off, power) = ptq1_row_addr(a * SUB32 + row);
        let dst_row = &mut minor[row * SUB32..(row + 1) * SUB32];
        for col in 0..SUB32 {
            dst_row[col] = ptq1_cell_from_addr(blocks, lut, byte_off, power, b * SUB32 + col);
        }
    }
    rank_until_u8(&mut minor, SUB32, f, OFF_DIAG_MIN_RANK_128) < OFF_DIAG_MIN_RANK_128
}

/// Exact zero-alloc streaming rank check on the `16 x N` Kronecker unfolding of a `128 x 128`
/// `PTQ1_0` block (`mode = 0`: even columns, `mode = 1`: odd columns, `mode = 2`: all 1,024 columns).
///
/// Maintains a normalized upper-triangular row-echelon basis of at most `KRON_MIN_RANK = 12`
/// 16-element vectors (`192 B` stack, zero Keccak calls) and exits the instant `rank == 12`.
/// Returns `true` iff the exact unfolding rank is strictly `< 12` (zero false positives/negatives).
#[inline(never)]
fn exact_kron_rank_deficient_noalloc(
    blocks: &[u8; TILE * PTQ1_BLOCK_BYTES],
    lut: &[[u8; 4]; TILE],
    f: &Prime,
    mode: u8,
) -> bool {
    let p = f.p;
    let mu = prime_mu(p);
    let mut basis = [[0u8; 16]; KRON_MIN_RANK];
    let mut piv_col = [0usize; KRON_MIN_RANK];
    let mut rank = 0usize;

    let d_start = usize::from(mode == 1);
    let d_step = if mode == 2 { 1 } else { 2 };

    for c in 0..SUB32 {
        let row_addrs = [
            ptq1_row_addr(c),
            ptq1_row_addr(SUB32 + c),
            ptq1_row_addr(2 * SUB32 + c),
            ptq1_row_addr(3 * SUB32 + c),
        ];
        let mut d = d_start;
        while d < SUB32 {
            let mut v = [0u8; 16];
            for bc in 0..4 {
                let col = (bc << 5) | d;
                let col_lut = lut[col];
                if col_lut[2] == 0 {
                    continue;
                }
                let col_base = col.wrapping_mul(PTQ1_BLOCK_BYTES);
                for br in 0..4 {
                    let (byte_off, power) = row_addrs[br];
                    let digit = blocks[col_base.wrapping_add(byte_off)].wrapping_mul(power);
                    let idx = ((u32::from(digit).wrapping_mul(3) >> 8) as usize) & 3;
                    v[(br << 2) | bc] = col_lut[idx];
                }
            }
            for r in 0..rank {
                let pc = piv_col[r];
                let factor = u32::from(v[pc]);
                if factor == 0 {
                    continue;
                }
                let neg = p - factor;
                let brow = &basis[r];
                for k in pc..16 {
                    let b = u32::from(brow[k]);
                    if b != 0 {
                        v[k] = red_fast(u32::from(v[k]).wrapping_add(neg.wrapping_mul(b)), p, mu)
                            as u8;
                    }
                }
            }
            let mut found = 16usize;
            for k in 0..16 {
                if v[k] != 0 {
                    found = k;
                    break;
                }
            }
            if found < 16 {
                let inv = f.inv(u32::from(v[found]));
                if inv != 1 {
                    for k in found..16 {
                        if v[k] != 0 {
                            v[k] = red_fast(u32::from(v[k]).wrapping_mul(inv), p, mu) as u8;
                        }
                    }
                }
                basis[rank] = v;
                piv_col[rank] = found;
                rank += 1;
                if rank == KRON_MIN_RANK {
                    return false;
                }
            }
            d += d_step;
        }
    }
    true
}

/// Targeted single-defect zero-alloc `PTQ1_0` admissibility verifier for on-chain SBF fraud proofs.
///
/// `defect_selector` selects the exact failing check found off-chain by the challenger:
/// - `0..12`: off-diagonal `32 x 32` minor `defect_selector` has rank `< 24`
/// - `12`: exact Kronecker unfolding over even columns (`16 x 512`) has rank `< 12`
/// - `13`: exact Kronecker unfolding over odd columns (`16 x 512`) has rank `< 12`
/// - `14`: exact full Kronecker unfolding (`16 x 1024`) has rank `< 12`
pub fn ptq1_check_defect_noalloc(
    blocks: &[u8],
    q: &[i8],
    f: &Prime,
    defect_selector: u8,
) -> bool {
    let Ok(blocks): Result<&[u8; TILE * PTQ1_BLOCK_BYTES], _> = blocks.try_into() else {
        return false;
    };
    if q.len() != TILE {
        return false;
    }
    let lut = precompute_col_lut(q, f);
    match defect_selector {
        0..=11 => off_diag_minor_deficient_noalloc(blocks, &lut, f, defect_selector),
        12 => exact_kron_rank_deficient_noalloc(blocks, &lut, f, 0),
        13 => exact_kron_rank_deficient_noalloc(blocks, &lut, f, 1),
        14 => exact_kron_rank_deficient_noalloc(blocks, &lut, f, 2),
        _ => false,
    }
}

/// Zero-alloc `#![no_std]` admissibility defect check covering off-diagonal minor `off_diag_idx`
/// and exact full/even/odd Kronecker unfolding ranks (`< 12`).
pub fn ptq1_inadmissible_minor_noalloc(
    blocks: &[u8],
    q: &[i8],
    f: &Prime,
    off_diag_idx: u8,
) -> bool {
    let Ok(blocks): Result<&[u8; TILE * PTQ1_BLOCK_BYTES], _> = blocks.try_into() else {
        return false;
    };
    if q.len() != TILE {
        return false;
    }
    let lut = precompute_col_lut(q, f);
    off_diag_minor_deficient_noalloc(blocks, &lut, f, off_diag_idx)
        || exact_kron_rank_deficient_noalloc(blocks, &lut, f, 2)
        || exact_kron_rank_deficient_noalloc(blocks, &lut, f, 0)
        || exact_kron_rank_deficient_noalloc(blocks, &lut, f, 1)
}

// -----------------------------------------------------------------------------------------------
// Little-Endian Cursor Helpers
// -----------------------------------------------------------------------------------------------

fn write_bytes(dst: &mut [u8], o: &mut usize, src: &[u8]) {
    dst[*o..*o + src.len()].copy_from_slice(src);
    *o += src.len();
}

fn write_u16(dst: &mut [u8], o: &mut usize, v: u16) {
    write_bytes(dst, o, &v.to_le_bytes());
}

fn write_u32(dst: &mut [u8], o: &mut usize, v: u32) {
    write_bytes(dst, o, &v.to_le_bytes());
}

fn write_u64(dst: &mut [u8], o: &mut usize, v: u64) {
    write_bytes(dst, o, &v.to_le_bytes());
}

fn write_u128(dst: &mut [u8], o: &mut usize, v: u128) {
    write_bytes(dst, o, &v.to_le_bytes());
}

fn read_32(src: &[u8], o: &mut usize) -> [u8; 32] {
    let mut out = [0u8; 32];
    out.copy_from_slice(&src[*o..*o + 32]);
    *o += 32;
    out
}

fn read_u16(src: &[u8], o: &mut usize) -> u16 {
    let v = u16::from_le_bytes(src[*o..*o + 2].try_into().unwrap());
    *o += 2;
    v
}

fn read_u32(src: &[u8], o: &mut usize) -> u32 {
    let v = u32::from_le_bytes(src[*o..*o + 4].try_into().unwrap());
    *o += 4;
    v
}

fn read_u64(src: &[u8], o: &mut usize) -> u64 {
    let v = u64::from_le_bytes(src[*o..*o + 8].try_into().unwrap());
    *o += 8;
    v
}

fn read_u128(src: &[u8], o: &mut usize) -> u128 {
    let v = u128::from_le_bytes(src[*o..*o + 16].try_into().unwrap());
    *o += 16;
    v
}

#[cfg(test)]
mod tests {
    use super::*;

    fn drained_bond() -> OperatorBond {
        OperatorBond {
            operator: [1; 32],
            vault: [2; 32],
            bonded_amount: 0,
            unbonding_amount: 0,
            unbond_requested_slot: 0,
            unbond_ready_slot: 0,
            withdraw_locked_until_slot: 900,
            epochs_clean: 3,
            reputation_weight: 0,
            slashed_count: 0,
            active_challenges: 0,
            active_disputes: 0,
            total_slashed: 0,
            auto_compound: 0,
            active: 0,
            bump: 255,
            vault_bump: 254,
            last_clean_epoch: 0,
        }
    }

    #[test]
    fn close_operator_waits_for_every_stake_dispute_lock_and_key_window() {
        let b = drained_bond();
        assert_eq!(b.close_block(0, 900), None);
        assert_eq!(b.close_block(0, 899), Some(CloseOperatorBlock::WithdrawLocked(900)));
        assert_eq!(
            b.close_block(1_000, 999),
            Some(CloseOperatorBlock::ReplacedKeysSlashable(1_000))
        );
        assert_eq!(b.close_block(1_000, 1_000), None);
        assert_eq!(
            OperatorBond { bonded_amount: 1, ..b }.close_block(0, u64::MAX),
            Some(CloseOperatorBlock::Bonded(1))
        );
        assert_eq!(
            OperatorBond { unbonding_amount: 7, ..b }.close_block(0, u64::MAX),
            Some(CloseOperatorBlock::Unbonding(7))
        );
        assert_eq!(
            OperatorBond { active_disputes: 1, ..b }.close_block(0, u64::MAX),
            Some(CloseOperatorBlock::OpenDisputes(1))
        );
        assert_eq!(
            OperatorBond { active_challenges: 2, ..b }.close_block(0, u64::MAX),
            Some(CloseOperatorBlock::OpenDisputes(2))
        );
        // A pending unbond's cooldown also holds the close, even if the lock field is lower.
        assert_eq!(
            OperatorBond { unbond_ready_slot: 2_000, ..b }.close_block(0, 1_999),
            Some(CloseOperatorBlock::WithdrawLocked(2_000))
        );
    }

    #[test]
    fn challenger_bond_stays_flat_below_four_then_escalates_linearly() {
        for active in 0..DISPUTE_ESCALATION_THRESHOLD {
            assert_eq!(required_challenger_bond_lamports(active), Some(COLUMN_BOND_LAMPORTS));
        }
        assert_eq!(
            required_challenger_bond_lamports(4),
            Some(5 * COLUMN_BOND_LAMPORTS)
        );
        assert_eq!(
            required_challenger_bond_lamports(15),
            Some(DISPUTE_ESCALATION_MAX_MULTIPLIER * COLUMN_BOND_LAMPORTS)
        );
    }

    /// GLM-PE-A-1: an operator opening `N` cases against itself cannot raise an honest
    /// challenger's bond past the cap, whatever `N`.
    #[test]
    fn self_opened_disputes_cannot_price_out_an_honest_challenger() {
        let cap = DISPUTE_ESCALATION_MAX_MULTIPLIER * COLUMN_BOND_LAMPORTS;
        for n in [16u32, 50, 1_000, u32::MAX] {
            assert_eq!(required_challenger_bond_lamports(n), Some(cap), "{n}");
        }
        // Monotone and never above the cap.
        let mut prev = 0;
        for n in 0..200u32 {
            let b = required_challenger_bond_lamports(n).unwrap();
            assert!(b >= prev && b <= cap);
            prev = b;
        }
    }

    /// GLM-PE-A-1: the receipt's own client (the party a fraud on it wrongs) always pays the base
    /// bond, however many cases the operator has had opened on itself; third parties pay the
    /// capped escalation.
    #[test]
    fn the_receipts_own_client_challenges_at_the_base_bond() {
        let (client, finder) = ([7u8; 32], [8u8; 32]);
        for n in [0u32, 3, 4, 50, u32::MAX] {
            assert_eq!(challenger_bond_for(n, &client, &client), Some(COLUMN_BOND_LAMPORTS));
            assert_eq!(challenger_bond_for(n, &finder, &client), required_challenger_bond_lamports(n));
        }
        assert_eq!(
            challenger_bond_for(1_000, &finder, &client),
            Some(DISPUTE_ESCALATION_MAX_MULTIPLIER * COLUMN_BOND_LAMPORTS)
        );
    }

    #[test]
    fn slash_split_is_10_90_finder_treasury_across_all_paths() {
        assert_eq!(SLASH_FINDER_BPS, 1_000);
        assert_eq!(ED448_FRAUD_FINDER_BPS, SLASH_FINDER_BPS);
        assert_eq!(
            compute_slash_split(50_000_000_000, DEFAULT_SLASH_BPS),
            Some((25_000_000_000, 2_500_000_000, 22_500_000_000))
        );
        for total in [0, 1, 2, 9, 10, 19, 20, 10_000, u64::MAX] {
            let (slash, bounty, treasury) = compute_slash_split(total, DEFAULT_SLASH_BPS).unwrap();
            assert_eq!(bounty + treasury, slash);
            assert!(treasury >= bounty * 9);
            assert_eq!(
                compute_ed448_fraud_slash_split(total, DEFAULT_SLASH_BPS),
                Some((slash, bounty, treasury))
            );
        }
        assert!(compute_slash_split(10_000, 0).is_none());
        assert!(compute_slash_split(10_000, 10_001).is_none());
    }
}
