// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Pure `#![no_std]` deterministic binary codecs, account layouts, instruction payloads, fee split
//! math, Sybil-capped reputation weight, and committee selection shared between
//! `dreggference-program` (SBF) and `dreggference-sdk` (host client).

use alloc::boxed::Box;
use alloc::vec::Vec;

use crate::keccak::TurboShake256;
pub use crate::outer_lab::outer_lab_statement_digest;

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

pub const DEFAULT_GPU_BPS: u16 = 7_000;
pub const DEFAULT_CUSTODIAN_BPS: u16 = 1_500;
pub const DEFAULT_TREASURY_BPS: u16 = 1_500;
pub const DEFAULT_SLASH_BPS: u16 = 5_000;
pub const BPS_DENOM: u64 = 10_000;

pub const MAX_INLINE_PAYLOAD: usize = 600;
pub const MAX_PROOF_CHUNK: usize = 960;
pub const MAX_PROOF_BUFFER: usize = 131_072; // 128 KiB hard cap
pub const MAX_ACTIVE_OPERATORS: usize = 64;

/// PDA seeds.
pub mod seeds {
    pub const CONFIG: &[u8] = b"config";
    pub const REGISTRY: &[u8] = b"registry";
    pub const MODEL: &[u8] = b"model";
    pub const OPERATOR: &[u8] = b"operator";
    pub const OPERATOR_VAULT: &[u8] = b"operator_vault";
    pub const JOB: &[u8] = b"job";
    pub const JOB_ESCROW: &[u8] = b"job_escrow";
    pub const PROOF_BUF: &[u8] = b"proof_buf";
    pub const FBA_BATCH: &[u8] = b"fba_batch";
}

/// Account discriminators (8-byte magic headers).
pub mod disc {
    pub const CONFIG: [u8; 8] = *b"DRGCONF3";
    pub const REGISTRY: [u8; 8] = *b"DRGREG02";
    pub const MODEL: [u8; 8] = *b"DRGMODL1";
    pub const OPERATOR: [u8; 8] = *b"DRGOPBD3";
    pub const JOB: [u8; 8] = *b"DRGJOB03";
    pub const PROOF_BUF: [u8; 8] = *b"DRGPBUF1";
    pub const FBA_BATCH: [u8; 8] = *b"DRGFBA01";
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
    RegistryFull = 9,
    InsufficientOperators = 10,
    UnbondAlreadyPending = 11,
    NoPendingUnbond = 12,
    UnbondCooldownActive = 13,
    InvalidPayloadLength = 14,
    InvalidJobStatus = 15,
    NotCommitteeMember = 16,
    ChallengeWindowActive = 17,
    VfheNotVerified = 18,
    ChallengeAlreadyOpen = 19,
    NoActiveChallenge = 20,
    ErasureWindowNotExpired = 21,
    InvalidErasureReceipt = 22,
    ProofBufferOverflow = 23,
    ProofBufferIncomplete = 24,
    Ring71VerifyFailed = 25,
    TileDisputeFailed = 26,
    ArithmeticOverflow = 27,
    MintMismatch = 28,
    ProofBufferFrozen = 29,
    ChallengeWindowExpired = 30,
    FbaSettlementInvalid = 31,
    BatchSumcheckInvalid = 32,
    /// A channel state is stale, over the deposit, or the channel is in the
    /// wrong status for it.
    ChannelStateInvalid = 33,
    /// Outside the slot window a channel may be opened or deleted in.
    ChannelWindow = 34,
    /// The disputed receipt, model or case does not match the channel.
    ChannelDisputeInvalid = 35,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum JobMode {
    Optimistic = 0,
    EagerPqVfhe = 1,
    /// Direct zero-custodian sovereign mode: skips `ASSIGN_COMMITTEE` (0 slot-beacon wait,
    /// 0 custodian collusion surface), lets any active `$DREGG`-bonded GPU operator execute
    /// and post the settled response with a single tx signer while locking its own `$DREGG`
    /// bond for `challenge_window_slots`, routes the 15% custodian share to the GPU worker
    /// (85/15 in SOL/SPL, 100/0 in `$DREGG`), and slashes that worker's bond 50/50 via `PTJ1`.
    ZeroCustodian = 2,
}

impl JobMode {
    pub fn from_u8(v: u8) -> Option<Self> {
        match v {
            0 => Some(Self::Optimistic),
            1 => Some(Self::EagerPqVfhe),
            2 => Some(Self::ZeroCustodian),
            _ => None,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum JobStatus {
    Open = 0,
    Responded = 1,
    Settled = 2,
    Challenged = 3,
    Slashed = 4,
    Cancelled = 5,
}

impl JobStatus {
    pub fn from_u8(v: u8) -> Option<Self> {
        match v {
            0 => Some(Self::Open),
            1 => Some(Self::Responded),
            2 => Some(Self::Settled),
            3 => Some(Self::Challenged),
            4 => Some(Self::Slashed),
            5 => Some(Self::Cancelled),
            _ => None,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum ProofKind {
    WinningTileDispute = 1,
    ErasureReceipt = 2,
}

impl ProofKind {
    pub fn from_u8(v: u8) -> Option<Self> {
        match v {
            1 => Some(Self::WinningTileDispute),
            2 => Some(Self::ErasureReceipt),
            _ => None,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum FbaBatchStatus {
    Frozen = 0,
    Settled = 1,
    Slashed = 2,
}

impl FbaBatchStatus {
    pub fn from_u8(v: u8) -> Option<Self> {
        match v {
            0 => Some(Self::Frozen),
            1 => Some(Self::Settled),
            2 => Some(Self::Slashed),
            _ => None,
        }
    }
}

/// Exact clearing fee conservation for a `$DREGG`-bonded Dark FBA batch:
/// `treasury_bps` to Builder Treasury, remainder split equally across the 3 bonded custodians
/// (rounding dust to `committee[0]`).
pub fn compute_fba_fee_split(clearing_fee: u64, treasury_bps: u16) -> Option<([u64; 3], u64)> {
    if u64::from(treasury_bps) > BPS_DENOM {
        return None;
    }
    let treasury_payout =
        ((clearing_fee as u128) * (treasury_bps as u128) / (BPS_DENOM as u128)) as u64;
    let custodian_total = clearing_fee.checked_sub(treasury_payout)?;
    let each = custodian_total / 3;
    let rem = custodian_total % 3;
    Some(([each + rem, each, each], treasury_payout))
}

/// Sybil-capped reputation weight: `min(bond, max_bond_cap) * isqrt(epochs_clean + 1)`.
#[inline]
pub const fn compute_reputation_weight(bond: u64, max_bond_cap: u64, epochs_clean: u64) -> u128 {
    let capped = if bond < max_bond_cap {
        bond
    } else {
        max_bond_cap
    };
    let clean = if epochs_clean > 15 { 15 } else { epochs_clean };
    let factor = (clean + 1).isqrt();
    (capped as u128) * (factor as u128)
}

/// Exact settlement payout split with conservation (`sum == total_amount`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SettlementSplit {
    pub creator_royalty: u64,
    pub gpu_payout: u64,
    pub custodian_payouts: [u64; 3],
    pub treasury_payout: u64,
}

pub fn compute_settlement_split(
    total_amount: u64,
    is_dregg_payment: bool,
    custodian_bps: u16,
    treasury_bps: u16,
    royalty_bps: u16,
) -> Option<SettlementSplit> {
    if u64::from(royalty_bps) > BPS_DENOM
        || u64::from(treasury_bps) + u64::from(custodian_bps) > BPS_DENOM
    {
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
    let custodian_total = ((net as u128) * (custodian_bps as u128) / (BPS_DENOM as u128)) as u64;
    let gpu_payout = net
        .checked_sub(treasury_payout)?
        .checked_sub(custodian_total)?;
    let each = custodian_total / 3;
    let rem = custodian_total % 3;
    let custodian_payouts = [each + rem, each, each];
    Some(SettlementSplit {
        creator_royalty,
        gpu_payout,
        custodian_payouts,
        treasury_payout,
    })
}

pub fn compute_zero_custodian_split(
    total_amount: u64,
    is_dregg_payment: bool,
    treasury_bps: u16,
    royalty_bps: u16,
) -> Option<SettlementSplit> {
    compute_settlement_split(total_amount, is_dregg_payment, 0, treasury_bps, royalty_bps)
}

/// Sample without replacement from the stake snapshot committed at submission.
pub fn select_committee(
    program_id: &[u8; 32],
    operators: &[[u8; 32]],
    weights: &[u128],
    beacon: &[u8; 32],
    job_id: u64,
) -> Option<[[u8; 32]; 3]>{
    if operators.len() != weights.len() {
        return None;
    }
    let mut h = TurboShake256::new(0x31);
    h.absorb(b"dreggference/committee/v3")
        .absorb(program_id)
        .absorb(beacon)
        .absorb_u64(job_id);
    let mut rng = h.reader();
    let mut chosen = [[0; 32]; 3];
    for i in 0..3 {
        let eligible = || {
            operators
                .iter()
                .zip(weights)
                .filter(|(pk, w)| **w > 0 && **pk != [0; 32] && !chosen[..i].contains(pk))
        };
        let total = eligible().try_fold(0u128, |sum, (_, w)| sum.checked_add(*w))?;
        if total == 0 {
            return None;
        }
        let threshold = total.wrapping_neg() % total;
        let mut ticket = loop {
            let draw = u128::from_le_bytes(core::array::from_fn(|_| rng.next_byte()));
            if draw >= threshold {
                break draw % total;
            }
        };
        let selected = eligible().find_map(|(pk, w)| {
            if ticket < *w {
                Some(*pk)
            } else {
                ticket -= *w;
                None
            }
        })?;
        chosen[i] = selected;
    }
    Some(chosen)
}

/// Encode self-contained `Ed25519SigVerify` precompile instruction data (`364 B`) verifying all 3
/// custodian Ed25519 signatures over `msg`.
pub fn build_ed25519_batch3_ix_data(
    custodians: &[[u8; 32]; 3],
    msg: &[u8; 32],
    signatures: &[[u8; 64]; 3],
) -> Vec<u8> {
    const HEADER_END: u16 = 2 + 3 * 14; // 44
    const MSG_OFF: u16 = HEADER_END; // 44..76
    const PKS_OFF: u16 = MSG_OFF + 32; // 76..172
    const SIGS_OFF: u16 = PKS_OFF + 96; // 172..364

    let mut out = Vec::with_capacity(364);
    out.push(3u8);
    out.push(0u8);
    for i in 0..3u16 {
        let sig_off = SIGS_OFF + 64 * i;
        let pk_off = PKS_OFF + 32 * i;
        out.extend_from_slice(&sig_off.to_le_bytes());
        out.extend_from_slice(&u16::MAX.to_le_bytes());
        out.extend_from_slice(&pk_off.to_le_bytes());
        out.extend_from_slice(&u16::MAX.to_le_bytes());
        out.extend_from_slice(&MSG_OFF.to_le_bytes());
        out.extend_from_slice(&32u16.to_le_bytes());
        out.extend_from_slice(&u16::MAX.to_le_bytes());
    }
    out.extend_from_slice(msg);
    for pk in custodians {
        out.extend_from_slice(pk);
    }
    for sig in signatures {
        out.extend_from_slice(sig);
    }
    debug_assert_eq!(out.len(), 364);
    out
}

/// Verify that an introspected `Ed25519SigVerify` instruction's data proves all 3 custodian
/// signatures `(expected_custodians[i], expected_msg, expected_signatures[i])` with canonical `S < L`.
pub fn verify_ed25519_batch3_ix_data(
    ed_data: &[u8],
    expected_custodians: &[[u8; 32]; 3],
    expected_msg: &[u8; 32],
    expected_signatures: &[[u8; 64]; 3],
) -> bool {
    if ed_data.len() < 2 + 3 * 14 || ed_data[0] < 3 {
        return false;
    }
    for i in 0..3 {
        let s_bytes: &[u8; 32] = expected_signatures[i][32..64].try_into().unwrap();
        if !crate::ed25519_strict::scalar_is_canonical(s_bytes) {
            return false;
        }
        let base = 2 + 14 * i;
        let sig_off = u16::from_le_bytes(ed_data[base..base + 2].try_into().unwrap()) as usize;
        let sig_ix = u16::from_le_bytes(ed_data[base + 2..base + 4].try_into().unwrap());
        let pk_off = u16::from_le_bytes(ed_data[base + 4..base + 6].try_into().unwrap()) as usize;
        let pk_ix = u16::from_le_bytes(ed_data[base + 6..base + 8].try_into().unwrap());
        let msg_off = u16::from_le_bytes(ed_data[base + 8..base + 10].try_into().unwrap()) as usize;
        let msg_len =
            u16::from_le_bytes(ed_data[base + 10..base + 12].try_into().unwrap()) as usize;
        let msg_ix = u16::from_le_bytes(ed_data[base + 12..base + 14].try_into().unwrap());

        if sig_ix != u16::MAX || pk_ix != u16::MAX || msg_ix != u16::MAX || msg_len != 32 {
            return false;
        }
        let Some(sig_slice) = ed_data.get(sig_off..sig_off.saturating_add(64)) else {
            return false;
        };
        let Some(pk_slice) = ed_data.get(pk_off..pk_off.saturating_add(32)) else {
            return false;
        };
        let Some(msg_slice) = ed_data.get(msg_off..msg_off.saturating_add(32)) else {
            return false;
        };
        if sig_slice != &expected_signatures[i][..]
            || pk_slice != &expected_custodians[i][..]
            || msg_slice != &expected_msg[..]
        {
            return false;
        }
        if !crate::ed25519_strict::strict_point(&expected_custodians[i])
            || !crate::ed25519_strict::strict_point(
                expected_signatures[i][..32].try_into().unwrap(),
            )
        {
            return false;
        }
    }
    true
}

pub const COLUMN_BOND_LAMPORTS: u64 = 10_000_000;
pub const COLUMN_REVIEW_SLOTS: u64 = 1500;
pub const JOB_EXPIRY_SLOTS: u64 = 1500;
/// Maximum slots after `submit_slot` during which `ATTACH_PROMPT` is accepted.
pub const ATTACH_WINDOW_SLOTS: u64 = 300;
/// Maximum slots after `response_slot` during which an `EagerPqVfhe` worker may finalize
/// `BPS2 + ZCLB` settlement before `CANCEL_EXPIRED_JOB` refunds the user.
pub const VFHE_PROOF_WINDOW_SLOTS: u64 = 1500;
pub const COMMITTEE_DELAY_SLOTS: u64 = 2;
pub const LOADER_ID: [u8; 32] = [
    2, 168, 246, 145, 78, 136, 161, 176, 226, 16, 21, 62, 247, 99, 174, 43, 0, 194, 185, 61, 22,
    193, 36, 210, 192, 83, 122, 16, 4, 128, 0, 0,
];
pub const SLOT_HASHES_ID: [u8; 32] = [
    6, 167, 213, 23, 25, 47, 10, 175, 198, 242, 101, 227, 251, 119, 204, 122, 218, 130, 197, 41,
    208, 190, 59, 19, 110, 45, 0, 85, 32, 0, 0, 0,
];

/// Canonical 32-byte attestation digest signed by all 3 custodians before freezing a
/// `$DREGG`-bonded Dark FBA batch via `FREEZE_BONDED_FBA_BATCH` (`op = 28`).
pub fn fba_freeze_digest(
    program_id: &[u8; 32],
    fba_batch: &[u8; 32],
    num_orders: u16,
    book_root: &[u8; 32],
    clearing_fee: u64,
    deadline_slot: u64,
) -> [u8; 32] {
    let mut h = TurboShake256::new(0x36);
    h.absorb(b"dreggference/fba-freeze/v2")
        .absorb(program_id)
        .absorb(fba_batch)
        .absorb(&num_orders.to_le_bytes())
        .absorb(book_root)
        .absorb_u64(clearing_fee)
        .absorb_u64(deadline_slot);
    h.digest32()
}

/// One attestation domain per deployed program. Lengths and encoding flags bind inline/CID semantics,
/// operator rolling checkpoints (`heads`), and pre-erasure realm custody heads (`args.custody_heads`).
pub fn response_digest(
    program: &[u8; 32],
    job: &PromptJob,
    args: &PostResponseArgs,
    heads: &[[u8; 32]; 3],
) -> [u8; 32] {
    let payload_hash = |bytes: &[u8]| {
        let mut h = TurboShake256::new(0x35);
        h.absorb(bytes);
        h.digest32()
    };
    let mut h = TurboShake256::new(0x35);
    h.absorb(b"dreggference/response/v4")
        .absorb(program)
        .absorb_u64(job.job_id)
        .absorb_u64(job.model_id)
        .absorb(&job.user)
        .absorb(&[job.prompt_is_cid, args.response_is_cid])
        .absorb(&payload_hash(&job.prompt_data[..job.prompt_len as usize]))
        .absorb(&payload_hash(&args.response_payload))
        .absorb(&args.settled_root)
        .absorb_u64(args.realm)
        .absorb_u64(args.target_episode)
        .absorb(&args.gpu_worker);
    for head in heads {
        h.absorb(head);
    }
    for ch in &args.custody_heads {
        h.absorb(ch);
    }
    h.digest32()
}

// -----------------------------------------------------------------------------------------------
// Fixed-size On-Chain Account Structs (zero-bloat deterministic little-endian codecs)
// -----------------------------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProtocolConfig {
    pub authority: [u8; 32],
    pub dregg_mint: [u8; 32],
    pub builder_treasury: [u8; 32],
    pub col_dispute_program_id: [u8; 32],
    pub batch_sumcheck_program_id: [u8; 32],
    pub darkfba_program_id: [u8; 32],
    pub gpu_bps: u16,
    pub custodian_bps: u16,
    pub treasury_bps: u16,
    pub slash_bps: u16,
    pub unbond_slots: u64,
    pub challenge_window_slots: u64,
    pub erasure_window_slots: u64,
    pub max_bond_cap: u64,
    pub min_operator_bond: u64,
    pub next_job_id: u64,
    pub active_operator_count: u32,
    pub dregg_decimals: u8,
    pub bump: u8,
}

impl ProtocolConfig {
    pub const LEN: usize = 8 + 32 * 6 + 2 * 4 + 8 * 6 + 4 + 2;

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
        write_bytes(dst, &mut o, &self.batch_sumcheck_program_id);
        write_bytes(dst, &mut o, &self.darkfba_program_id);
        write_u16(dst, &mut o, self.gpu_bps);
        write_u16(dst, &mut o, self.custodian_bps);
        write_u16(dst, &mut o, self.treasury_bps);
        write_u16(dst, &mut o, self.slash_bps);
        write_u64(dst, &mut o, self.unbond_slots);
        write_u64(dst, &mut o, self.challenge_window_slots);
        write_u64(dst, &mut o, self.erasure_window_slots);
        write_u64(dst, &mut o, self.max_bond_cap);
        write_u64(dst, &mut o, self.min_operator_bond);
        write_u64(dst, &mut o, self.next_job_id);
        write_u32(dst, &mut o, self.active_operator_count);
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
            batch_sumcheck_program_id: read_32(src, &mut o),
            darkfba_program_id: read_32(src, &mut o),
            gpu_bps: read_u16(src, &mut o),
            custodian_bps: read_u16(src, &mut o),
            treasury_bps: read_u16(src, &mut o),
            slash_bps: read_u16(src, &mut o),
            unbond_slots: read_u64(src, &mut o),
            challenge_window_slots: read_u64(src, &mut o),
            erasure_window_slots: read_u64(src, &mut o),
            max_bond_cap: read_u64(src, &mut o),
            min_operator_bond: read_u64(src, &mut o),
            next_job_id: read_u64(src, &mut o),
            active_operator_count: read_u32(src, &mut o),
            dregg_decimals: src[o],
            bump: src[o + 1],
        })
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OperatorRegistry {
    pub count: u32,
    pub bump: u8,
    pub operators: alloc::vec::Vec<[u8; 32]>,
    pub weights: alloc::vec::Vec<u128>,
}

impl OperatorRegistry {
    pub const LEN: usize = 8 + 4 + 1 + 48 * MAX_ACTIVE_OPERATORS;

    pub fn empty(bump: u8) -> Self {
        Self {
            count: 0,
            bump,
            operators: alloc::vec![[0u8;32];MAX_ACTIVE_OPERATORS],
            weights: alloc::vec![0; MAX_ACTIVE_OPERATORS],
        }
    }

    pub fn active_slice(&self) -> &[[u8; 32]] {
        let n = (self.count as usize)
            .min(self.operators.len())
            .min(MAX_ACTIVE_OPERATORS);
        &self.operators[..n]
    }

    pub fn insert(&mut self, pk: [u8; 32], weight: u128) -> Result<(), DreggError> {
        let n = self.count as usize;
        if n > MAX_ACTIVE_OPERATORS
            || self.operators.len() != MAX_ACTIVE_OPERATORS
            || self.weights.len() != MAX_ACTIVE_OPERATORS
        {
            return Err(DreggError::InvalidAccountData);
        }
        if let Some(i) = self.operators[..n].iter().position(|p| *p == pk) {
            self.weights[i] = weight;
            return Ok(());
        }
        if n >= MAX_ACTIVE_OPERATORS {
            return Err(DreggError::RegistryFull);
        }
        self.operators[n] = pk;
        self.weights[n] = weight;
        self.count += 1;
        Ok(())
    }

    pub fn remove(&mut self, pk: &[u8; 32]) {
        let n = self.count as usize;
        if n > self.operators.len() || n > self.weights.len() {
            return;
        }
        if let Some(pos) = self.operators[..n].iter().position(|x| x == pk) {
            self.operators[pos] = self.operators[n - 1];
            self.weights[pos] = self.weights[n - 1];
            self.weights[n - 1] = 0;
            self.operators[n - 1] = [0u8; 32];
            self.count -= 1;
        }
    }

    pub fn pack(&self, dst: &mut [u8]) -> Option<()> {
        if dst.len() < Self::LEN
            || self.operators.len() != MAX_ACTIVE_OPERATORS
            || self.weights.len() != MAX_ACTIVE_OPERATORS
            || self.count as usize > MAX_ACTIVE_OPERATORS
        {
            return None;
        }
        let mut o = 0;
        write_bytes(dst, &mut o, &disc::REGISTRY);
        write_u32(dst, &mut o, self.count);
        dst[o] = self.bump;
        o += 1;
        for op in &self.operators {
            write_bytes(dst, &mut o, op);
        }
        for &w in &self.weights {
            write_u128(dst, &mut o, w);
        }
        Some(())
    }

    #[inline(never)]
    pub fn unpack_box(src: &[u8]) -> Option<Box<Self>> {
        if src.len() < Self::LEN || src[..8] != disc::REGISTRY {
            return None;
        }
        let mut o = 8;
        let count = read_u32(src, &mut o);
        let bump = src[o];
        o += 1;
        if count as usize > MAX_ACTIVE_OPERATORS {
            return None;
        }
        let mut reg = Box::new(Self {
            count,
            bump,
            operators: alloc::vec![[0u8;32];MAX_ACTIVE_OPERATORS],
            weights: alloc::vec![0; MAX_ACTIVE_OPERATORS],
        });
        for op in &mut reg.operators {
            *op = read_32(src, &mut o);
        }
        for w in &mut reg.weights {
            *w = read_u128(src, &mut o);
        }
        Some(reg)
    }

    #[inline(never)]
    pub fn empty_box(bump: u8) -> Box<Self> {
        Box::new(Self {
            count: 0,
            bump,
            operators: alloc::vec![[0u8;32];MAX_ACTIVE_OPERATORS],
            weights: alloc::vec![0; MAX_ACTIVE_OPERATORS],
        })
    }

    pub fn unpack(src: &[u8]) -> Option<Self> {
        Some(*Self::unpack_box(src)?)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ModelRecord {
    pub model_id: u64,
    pub registrar: [u8; 32],
    pub ptq1_merkle_root: [u8; 32],
    /// Separate succinct `Ring71 + OuterLab` static Ajtai commitment root (`WOPN` v3,
    /// zero-padded power-of-2 dimensions e.g. `K = 5120 -> 8192`) for `SETTLE_FROM_BATCH_SUMCHECK`,
    /// or `[0; 32]` when batch-sumcheck settlement is not enabled for this model.
    pub batch_sumcheck_weight_root: [u8; 32],
    pub dim_m: u32,
    pub dim_k: u32,
    pub dim_n: u32,
    pub dim_r: u32,
    pub block_admissible_flag: u8,
    pub creator_royalty_pubkey: [u8; 32],
    pub royalty_bps: u16,
    pub bump: u8,
}

impl ModelRecord {
    pub const LEN: usize = 8 + 8 + 32 * 4 + 4 * 4 + 1 + 2 + 1;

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
        dst[o] = self.block_admissible_flag;
        o += 1;
        write_bytes(dst, &mut o, &self.creator_royalty_pubkey);
        write_u16(dst, &mut o, self.royalty_bps);
        dst[o] = self.bump;
        o += 1;
        write_bytes(dst, &mut o, &self.batch_sumcheck_weight_root);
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
        let block_admissible_flag = src[o];
        o += 1;
        let creator_royalty_pubkey = read_32(src, &mut o);
        let royalty_bps = read_u16(src, &mut o);
        let bump = src[o];
        o += 1;
        let batch_sumcheck_weight_root = read_32(src, &mut o);
        Some(Self {
            model_id,
            registrar,
            ptq1_merkle_root,
            batch_sumcheck_weight_root,
            dim_m,
            dim_k,
            dim_n,
            dim_r,
            block_admissible_flag,
            creator_royalty_pubkey,
            royalty_bps,
            bump,
        })
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OperatorBond {
    pub operator: [u8; 32],
    pub vault: [u8; 32],
    pub bonded_amount: u64,
    pub unbonding_amount: u64,
    pub unbond_ready_slot: u64,
    pub withdraw_locked_until_slot: u64,
    pub epochs_clean: u64,
    pub reputation_weight: u128,
    pub slashed_count: u32,
    pub active_challenges: u32,
    pub last_clean_epoch: u64,
    pub last_custody_commit: [u8; 32],
    pub auto_compound: u8,
    pub active: u8,
    pub bump: u8,
    pub vault_bump: u8,
}

impl OperatorBond {
    pub fn can_compound(&self) -> bool {
        self.active != 0 && self.unbonding_amount == 0 && self.auto_compound != 0
    }

    pub const LEN: usize = 8 + 32 * 2 + 8 * 5 + 16 + 4 + 4 + 4 + 8 + 32;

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
        write_u64(dst, &mut o, self.unbond_ready_slot);
        write_u64(dst, &mut o, self.withdraw_locked_until_slot);
        write_u64(dst, &mut o, self.epochs_clean);
        write_u128(dst, &mut o, self.reputation_weight);
        write_u32(dst, &mut o, self.slashed_count);
        write_u32(dst, &mut o, self.active_challenges);
        dst[o] = self.auto_compound;
        dst[o + 1] = self.active;
        dst[o + 2] = self.bump;
        dst[o + 3] = self.vault_bump;
        dst[o + 4..o + 12].copy_from_slice(&self.last_clean_epoch.to_le_bytes());
        dst[o + 12..o + 44].copy_from_slice(&self.last_custody_commit);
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
            unbond_ready_slot: read_u64(src, &mut o),
            withdraw_locked_until_slot: read_u64(src, &mut o),
            epochs_clean: read_u64(src, &mut o),
            reputation_weight: read_u128(src, &mut o),
            slashed_count: read_u32(src, &mut o),
            active_challenges: read_u32(src, &mut o),
            auto_compound: src[o],
            active: src[o + 1],
            bump: src[o + 2],
            vault_bump: src[o + 3],
            last_clean_epoch: u64::from_le_bytes(src[o + 4..o + 12].try_into().ok()?),
            last_custody_commit: src[o+12..o+44].try_into().ok()?,
        })
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PromptJob {
    pub job_id: u64,
    pub user: [u8; 32],
    pub model_id: u64,
    pub mode: u8,
    pub status: u8,
    pub payment_mint: [u8; 32],
    pub payment_decimals: u8,
    pub escrow_amount: u64,
    pub committee: [[u8; 32]; 3],
    pub responder: [u8; 32],
    pub gpu_worker: [u8; 32],
    pub submit_slot: u64,
    pub response_slot: u64,
    pub settled_root: [u8; 32],
    pub vfhe_verified: u8,
    pub erasure_challenger: [u8; 32],
    pub liveness_commitments: [[u8; 32]; 3],
    pub erasure_challenge_slot: u64,
    pub erasure_realm: u64,
    pub erasure_target_episode: u64,
    pub erasure_resolved: u8,
    pub prompt_is_cid: u8,
    pub prompt_len: u16,
    pub prompt_data: [u8; MAX_INLINE_PAYLOAD],
    pub response_is_cid: u8,
    pub response_len: u16,
    pub response_data: [u8; MAX_INLINE_PAYLOAD],
    pub bump: u8,
    pub escrow_bump: u8,
    pub column_case: [u8; 32],
    pub column_opener: [u8; 32],
    pub column_deadline: u64,
    pub slashed_mask: u8,
    /// Anchored pre-erasure 3-custodian state commitments persisted at `POST_RESPONSE` and
    /// enforced by `POST_LIVENESS` and `SUBMIT_ERASURE_RECEIPT` (eliminates self-comparing `prev_commits`).
    pub custody_heads: [[u8; 32]; 3],
}

impl PromptJob {
    pub fn is_zero_custodian(&self) -> bool {
        self.mode == JobMode::ZeroCustodian as u8
    }

    pub const LEN: usize = 8
        + 8
        + 32
        + 8
        + 2
        + 32
        + 1
        + 8
        + 32 * 3
        + 32 * 2
        + 8 * 2
        + 32
        + 1
        + 32 * 2
        + 64
        + 8 * 3
        + 1
        + (1 + 2 + MAX_INLINE_PAYLOAD) * 2
        + 2
        + 73
        + 96;

    pub fn pack(&self, dst: &mut [u8]) -> Option<()> {
        if dst.len() < Self::LEN {
            return None;
        }
        let mut o = 0;
        write_bytes(dst, &mut o, &disc::JOB);
        write_u64(dst, &mut o, self.job_id);
        write_bytes(dst, &mut o, &self.user);
        write_u64(dst, &mut o, self.model_id);
        dst[o] = self.mode;
        dst[o + 1] = self.status;
        o += 2;
        write_bytes(dst, &mut o, &self.payment_mint);
        dst[o] = self.payment_decimals;
        o += 1;
        write_u64(dst, &mut o, self.escrow_amount);
        for c in &self.committee {
            write_bytes(dst, &mut o, c);
        }
        write_bytes(dst, &mut o, &self.responder);
        write_bytes(dst, &mut o, &self.gpu_worker);
        write_u64(dst, &mut o, self.submit_slot);
        write_u64(dst, &mut o, self.response_slot);
        write_bytes(dst, &mut o, &self.settled_root);
        dst[o] = self.vfhe_verified;
        o += 1;
        write_bytes(dst, &mut o, &self.erasure_challenger);
        for c in &self.liveness_commitments {
            write_bytes(dst, &mut o, c);
        }
        write_u64(dst, &mut o, self.erasure_challenge_slot);
        write_u64(dst, &mut o, self.erasure_realm);
        write_u64(dst, &mut o, self.erasure_target_episode);
        dst[o] = self.erasure_resolved;
        o += 1;
        dst[o] = self.prompt_is_cid;
        o += 1;
        write_u16(dst, &mut o, self.prompt_len);
        write_bytes(dst, &mut o, &self.prompt_data);
        dst[o] = self.response_is_cid;
        o += 1;
        write_u16(dst, &mut o, self.response_len);
        write_bytes(dst, &mut o, &self.response_data);
        dst[o] = self.bump;
        dst[o + 1] = self.escrow_bump;
        o += 2;
        write_bytes(dst, &mut o, &self.column_case);
        write_bytes(dst, &mut o, &self.column_opener);
        write_u64(dst, &mut o, self.column_deadline);
        dst[o] = self.slashed_mask;
        o += 1;
        for ch in &self.custody_heads {
            write_bytes(dst, &mut o, ch);
        }
        Some(())
    }

    #[inline(never)]
    pub fn empty_box() -> Box<Self> {
        Box::new(Self {
            job_id: 0,
            user: [0; 32],
            model_id: 0,
            mode: 0,
            status: 0,
            payment_mint: [0; 32],
            payment_decimals: 0,
            escrow_amount: 0,
            committee: [[0; 32]; 3],
            responder: [0; 32],
            gpu_worker: [0; 32],
            submit_slot: 0,
            response_slot: 0,
            settled_root: [0; 32],
            vfhe_verified: 0,
            erasure_challenger: [0; 32],
            liveness_commitments: [[0; 32]; 3],
            erasure_challenge_slot: 0,
            erasure_realm: 0,
            erasure_target_episode: 0,
            erasure_resolved: 0,
            prompt_is_cid: 0,
            prompt_len: 0,
            prompt_data: [0; MAX_INLINE_PAYLOAD],
            response_is_cid: 0,
            response_len: 0,
            response_data: [0; MAX_INLINE_PAYLOAD],
            bump: 0,
            escrow_bump: 0,
            column_case: [0; 32],
            column_opener: [0; 32],
            column_deadline: 0,
            slashed_mask: 0,
            custody_heads: [[0; 32]; 3],
        })
    }

    #[inline(never)]
    pub fn unpack_box(src: &[u8]) -> Option<Box<Self>> {
        if src.len() < Self::LEN || src[..8] != disc::JOB {
            return None;
        }
        let mut o = 8;
        let mut job = Self::empty_box();
        job.job_id = read_u64(src, &mut o);
        job.user = read_32(src, &mut o);
        job.model_id = read_u64(src, &mut o);
        job.mode = src[o];
        job.status = src[o + 1];
        o += 2;
        job.payment_mint = read_32(src, &mut o);
        job.payment_decimals = src[o];
        o += 1;
        job.escrow_amount = read_u64(src, &mut o);
        job.committee = [
            read_32(src, &mut o),
            read_32(src, &mut o),
            read_32(src, &mut o),
        ];
        job.responder = read_32(src, &mut o);
        job.gpu_worker = read_32(src, &mut o);
        job.submit_slot = read_u64(src, &mut o);
        job.response_slot = read_u64(src, &mut o);
        job.settled_root = read_32(src, &mut o);
        job.vfhe_verified = src[o];
        o += 1;
        job.erasure_challenger = read_32(src, &mut o);
        job.liveness_commitments = core::array::from_fn(|_| read_32(src, &mut o));
        job.erasure_challenge_slot = read_u64(src, &mut o);
        job.erasure_realm = read_u64(src, &mut o);
        job.erasure_target_episode = read_u64(src, &mut o);
        job.erasure_resolved = src[o];
        o += 1;
        job.prompt_is_cid = src[o];
        o += 1;
        job.prompt_len = read_u16(src, &mut o);
        job.prompt_data
            .copy_from_slice(&src[o..o + MAX_INLINE_PAYLOAD]);
        o += MAX_INLINE_PAYLOAD;
        job.response_is_cid = src[o];
        o += 1;
        job.response_len = read_u16(src, &mut o);
        job.response_data
            .copy_from_slice(&src[o..o + MAX_INLINE_PAYLOAD]);
        o += MAX_INLINE_PAYLOAD;
        job.bump = src[o];
        job.escrow_bump = src[o + 1];
        o += 2;
        job.column_case = read_32(src, &mut o);
        job.column_opener = read_32(src, &mut o);
        job.column_deadline = read_u64(src, &mut o);
        job.slashed_mask = src[o];
        o += 1;
        job.custody_heads = core::array::from_fn(|_| read_32(src, &mut o));
        Some(job)
    }

    pub fn unpack(src: &[u8]) -> Option<Self> {
        Some(*Self::unpack_box(src)?)
    }
}

/// Header of a `ProofBuffer` PDA (`HEADER_LEN = 59` bytes), followed immediately by `total_len` bytes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProofBufferHeader {
    pub job_id: u64,
    pub uploader: [u8; 32],
    pub proof_kind: u8,
    pub total_len: u32,
    pub written_len: u32,
    pub bump: u8,
    pub frozen: u8,
}

impl ProofBufferHeader {
    pub const HEADER_LEN: usize = 8 + 8 + 32 + 1 + 4 + 4 + 1 + 1;

    pub fn pack(&self, dst: &mut [u8]) -> Option<()> {
        if dst.len() < Self::HEADER_LEN {
            return None;
        }
        let mut o = 0;
        write_bytes(dst, &mut o, &disc::PROOF_BUF);
        write_u64(dst, &mut o, self.job_id);
        write_bytes(dst, &mut o, &self.uploader);
        dst[o] = self.proof_kind;
        o += 1;
        write_u32(dst, &mut o, self.total_len);
        write_u32(dst, &mut o, self.written_len);
        dst[o] = self.bump;
        dst[o + 1] = self.frozen;
        Some(())
    }

    pub fn unpack(src: &[u8]) -> Option<Self> {
        if src.len() < Self::HEADER_LEN || src[..8] != disc::PROOF_BUF {
            return None;
        }
        let mut o = 8;
        let job_id = read_u64(src, &mut o);
        let uploader = read_32(src, &mut o);
        let proof_kind = src[o];
        o += 1;
        let total_len = read_u32(src, &mut o);
        let written_len = read_u32(src, &mut o);
        let bump = src[o];
        let frozen = src[o + 1];
        Some(Self {
            job_id,
            uploader,
            proof_kind,
            total_len,
            written_len,
            bump,
            frozen,
        })
    }
}

/// On-chain `$DREGG`-bonded Dark FBA batch anchor (`LEN = 266` bytes), linking an `FBA1`
/// batch account owned by `cfg.darkfba_program_id` to a 3-custodian committee drawn from
/// `dreggference-program`'s active `OperatorRegistry` and secured by their `$DREGG` bonds.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FbaBatchRecord {
    pub batch: [u8; 32],
    pub creator: [u8; 32],
    pub committee: [[u8; 32]; 3],
    pub num_orders: u16,
    pub book_root: [u8; 32],
    pub clearing_fee: u64,
    pub freeze_slot: u64,
    pub deadline_slot: u64,
    pub status: u8,
    pub price: u8,
    pub dual: u8,
    pub volume: u32,
    pub fill_root: [u8; 32],
    pub bump: u8,
}

impl FbaBatchRecord {
    pub const LEN: usize = 8 + 32 * 5 + 2 + 32 + 8 * 3 + 3 + 4 + 32 + 1;

    pub fn pack(&self, dst: &mut [u8]) -> Option<()> {
        if dst.len() < Self::LEN {
            return None;
        }
        let mut o = 0;
        write_bytes(dst, &mut o, &disc::FBA_BATCH);
        write_bytes(dst, &mut o, &self.batch);
        write_bytes(dst, &mut o, &self.creator);
        for c in &self.committee {
            write_bytes(dst, &mut o, c);
        }
        write_u16(dst, &mut o, self.num_orders);
        write_bytes(dst, &mut o, &self.book_root);
        write_u64(dst, &mut o, self.clearing_fee);
        write_u64(dst, &mut o, self.freeze_slot);
        write_u64(dst, &mut o, self.deadline_slot);
        dst[o] = self.status;
        dst[o + 1] = self.price;
        dst[o + 2] = self.dual;
        o += 3;
        write_u32(dst, &mut o, self.volume);
        write_bytes(dst, &mut o, &self.fill_root);
        dst[o] = self.bump;
        Some(())
    }

    pub fn unpack(src: &[u8]) -> Option<Self> {
        if src.len() < Self::LEN || src[..8] != disc::FBA_BATCH {
            return None;
        }
        let mut o = 8;
        let batch = read_32(src, &mut o);
        let creator = read_32(src, &mut o);
        let committee = [
            read_32(src, &mut o),
            read_32(src, &mut o),
            read_32(src, &mut o),
        ];
        let num_orders = read_u16(src, &mut o);
        let book_root = read_32(src, &mut o);
        let clearing_fee = read_u64(src, &mut o);
        let freeze_slot = read_u64(src, &mut o);
        let deadline_slot = read_u64(src, &mut o);
        let status = src[o];
        let price = src[o + 1];
        let dual = src[o + 2];
        o += 3;
        let volume = read_u32(src, &mut o);
        let fill_root = read_32(src, &mut o);
        let bump = src[o];
        Some(Self {
            batch,
            creator,
            committee,
            num_orders,
            book_root,
            clearing_fee,
            freeze_slot,
            deadline_slot,
            status,
            price,
            dual,
            volume,
            fill_root,
            bump,
        })
    }
}

// -----------------------------------------------------------------------------------------------
// Instruction Opcodes & Wire Payloads
// -----------------------------------------------------------------------------------------------

pub mod ix {
    pub const INIT_CONFIG: u8 = 0;
    pub const REGISTER_MODEL: u8 = 1;
    pub const BOND_OPERATOR: u8 = 2;
    pub const REQUEST_UNBOND: u8 = 3;
    pub const WITHDRAW_UNBOND: u8 = 4;
    pub const ADVANCE_OPERATOR_EPOCH: u8 = 5;
    pub const SUBMIT_PROMPT: u8 = 6;
    pub const POST_RESPONSE: u8 = 7;
    pub const SETTLE_JOB: u8 = 8;
    pub const INIT_PROOF_BUFFER: u8 = 9;
    pub const APPEND_PROOF_CHUNK: u8 = 10;
    /// Consume a verified standalone zero-copy `ZCLB` proof (`r1` or `r2` `n0 = 900`) owned by
    /// `cfg.batch_sumcheck_program_id` for a zero-escrow diagnostic `EagerPqVfhe` job.
    pub const VERIFY_ZCLB_DIAGNOSTIC: u8 = 11;
    pub const CLOSE_PROOF_BUFFER: u8 = 12;
    pub const CHALLENGE_ERASURE: u8 = 13;
    pub const SUBMIT_ERASURE_RECEIPT: u8 = 14;
    pub const SLASH_ERASURE_TIMEOUT: u8 = 15;
    pub const DISPUTE_WINNING_TILE: u8 = 16;
    pub const REFUND_SLASHED_JOB: u8 = 17;
    pub const CANCEL_EXPIRED_JOB: u8 = 18;
    pub const ASSIGN_COMMITTEE: u8 = 19;
    pub const POST_LIVENESS: u8 = 20;
    pub const SLASH_FROM_COL_DISPUTE: u8 = 21;
    pub const ATTACH_PROMPT: u8 = 22;
    pub const OPEN_COLUMN_CASE: u8 = 23;
    pub const RELEASE_COLUMN_CASE: u8 = 24;
    pub const CLOSE_JOB: u8 = 25;
    pub const MIGRATE_ACCOUNT: u8 = 26;
    /// Atomically settle an `EagerPqVfhe` job (paid or zero-escrow) by verifying chained
    /// `BPS2` + `ZCLB` accounts owned by `cfg.batch_sumcheck_program_id` bound to
    /// `(model_root, prompt_root, response_root)`.
    pub const SETTLE_FROM_BATCH_SUMCHECK: u8 = 27;
    /// Freeze an `FBA1` batch via CPI to `cfg.darkfba_program_id`, locking 3 `$DREGG`-bonded
    /// custodians from `OperatorRegistry` and escrowing the clearing fee.
    pub const FREEZE_BONDED_FBA_BATCH: u8 = 28;
    /// Settle a frozen `$DREGG`-bonded Dark FBA batch once `FBA1` clears (`settled == 1`),
    /// releasing custodian bond locks and distributing the clearing fee (85/15).
    pub const SETTLE_BONDED_FBA_BATCH: u8 = 29;
    /// Slash the 3 `$DREGG`-bonded custodians if an `FBA1` batch misses its clearing deadline
    /// (`settled == 0`), refunding the clearing fee to the batch creator.
    pub const SLASH_BONDED_FBA_TIMEOUT: u8 = 30;
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InitConfigArgs {
    pub col_dispute_program_id: [u8; 32],
    pub batch_sumcheck_program_id: [u8; 32],
    pub darkfba_program_id: [u8; 32],
    pub dregg_mint: [u8; 32],
    pub builder_treasury: [u8; 32],
    pub gpu_bps: u16,
    pub custodian_bps: u16,
    pub treasury_bps: u16,
    pub slash_bps: u16,
    pub unbond_slots: u64,
    pub challenge_window_slots: u64,
    pub erasure_window_slots: u64,
    pub max_bond_cap: u64,
    pub min_operator_bond: u64,
    pub dregg_decimals: u8,
}

impl InitConfigArgs {
    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(1 + 32 * 5 + 8 + 40 + 1);
        out.push(ix::INIT_CONFIG);
        out.extend_from_slice(&self.col_dispute_program_id);
        out.extend_from_slice(&self.batch_sumcheck_program_id);
        out.extend_from_slice(&self.darkfba_program_id);
        out.extend_from_slice(&self.dregg_mint);
        out.extend_from_slice(&self.builder_treasury);
        out.extend_from_slice(&self.gpu_bps.to_le_bytes());
        out.extend_from_slice(&self.custodian_bps.to_le_bytes());
        out.extend_from_slice(&self.treasury_bps.to_le_bytes());
        out.extend_from_slice(&self.slash_bps.to_le_bytes());
        out.extend_from_slice(&self.unbond_slots.to_le_bytes());
        out.extend_from_slice(&self.challenge_window_slots.to_le_bytes());
        out.extend_from_slice(&self.erasure_window_slots.to_le_bytes());
        out.extend_from_slice(&self.max_bond_cap.to_le_bytes());
        out.extend_from_slice(&self.min_operator_bond.to_le_bytes());
        out.push(self.dregg_decimals);
        out
    }

    pub fn decode(body: &[u8]) -> Option<Self> {
        if body.len() != 32 * 5 + 8 + 40 + 1 {
            return None;
        }
        let mut o = 0;
        Some(Self {
            col_dispute_program_id: read_32(body, &mut o),
            batch_sumcheck_program_id: read_32(body, &mut o),
            darkfba_program_id: read_32(body, &mut o),
            dregg_mint: read_32(body, &mut o),
            builder_treasury: read_32(body, &mut o),
            gpu_bps: read_u16(body, &mut o),
            custodian_bps: read_u16(body, &mut o),
            treasury_bps: read_u16(body, &mut o),
            slash_bps: read_u16(body, &mut o),
            unbond_slots: read_u64(body, &mut o),
            challenge_window_slots: read_u64(body, &mut o),
            erasure_window_slots: read_u64(body, &mut o),
            max_bond_cap: read_u64(body, &mut o),
            min_operator_bond: read_u64(body, &mut o),
            dregg_decimals: body[o],
        })
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FreezeBondedFbaArgs {
    pub num_orders: u16,
    pub book_root: [u8; 32],
    pub clearing_fee: u64,
    pub beacon_slot: u64,
    /// Explicit clearing deadline slot signed by all 3 custodians in `fba_freeze_digest`.
    pub deadline_slot: u64,
}

impl FreezeBondedFbaArgs {
    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(1 + 2 + 32 + 8 + 8 + 8);
        out.push(ix::FREEZE_BONDED_FBA_BATCH);
        out.extend_from_slice(&self.num_orders.to_le_bytes());
        out.extend_from_slice(&self.book_root);
        out.extend_from_slice(&self.clearing_fee.to_le_bytes());
        out.extend_from_slice(&self.beacon_slot.to_le_bytes());
        out.extend_from_slice(&self.deadline_slot.to_le_bytes());
        out
    }

    pub fn decode(body: &[u8]) -> Option<Self> {
        if body.len() != 2 + 32 + 8 + 8 + 8 {
            return None;
        }
        let mut o = 0;
        Some(Self {
            num_orders: read_u16(body, &mut o),
            book_root: read_32(body, &mut o),
            clearing_fee: read_u64(body, &mut o),
            beacon_slot: read_u64(body, &mut o),
            deadline_slot: read_u64(body, &mut o),
        })
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RegisterModelArgs {
    pub model_id: u64,
    pub ptq1_merkle_root: [u8; 32],
    /// Optional separate succinct `Ring71 + OuterLab` static Ajtai commitment root (`[0; 32]` if unused).
    pub batch_sumcheck_weight_root: [u8; 32],
    pub dim_m: u32,
    pub dim_k: u32,
    pub dim_n: u32,
    pub dim_r: u32,
    pub block_admissible_flag: u8,
    pub creator_royalty_pubkey: [u8; 32],
    pub royalty_bps: u16,
}

impl RegisterModelArgs {
    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(1 + 8 + 32 + 16 + 1 + 32 + 2 + 32);
        out.push(ix::REGISTER_MODEL);
        out.extend_from_slice(&self.model_id.to_le_bytes());
        out.extend_from_slice(&self.ptq1_merkle_root);
        out.extend_from_slice(&self.dim_m.to_le_bytes());
        out.extend_from_slice(&self.dim_k.to_le_bytes());
        out.extend_from_slice(&self.dim_n.to_le_bytes());
        out.extend_from_slice(&self.dim_r.to_le_bytes());
        out.push(self.block_admissible_flag);
        out.extend_from_slice(&self.creator_royalty_pubkey);
        out.extend_from_slice(&self.royalty_bps.to_le_bytes());
        out.extend_from_slice(&self.batch_sumcheck_weight_root);
        out
    }

    pub fn decode(body: &[u8]) -> Option<Self> {
        let base_len = 8 + 32 + 16 + 1 + 32 + 2;
        if body.len() != base_len && body.len() != base_len + 32 {
            return None;
        }
        let mut o = 0;
        let model_id = read_u64(body, &mut o);
        let ptq1_merkle_root = read_32(body, &mut o);
        let dim_m = read_u32(body, &mut o);
        let dim_k = read_u32(body, &mut o);
        let dim_n = read_u32(body, &mut o);
        let dim_r = read_u32(body, &mut o);
        let block_admissible_flag = body[o];
        o += 1;
        let creator_royalty_pubkey = read_32(body, &mut o);
        let royalty_bps = read_u16(body, &mut o);
        let batch_sumcheck_weight_root = if body.len() == base_len + 32 {
            read_32(body, &mut o)
        } else {
            [0; 32]
        };
        Some(Self {
            model_id,
            ptq1_merkle_root,
            batch_sumcheck_weight_root,
            dim_m,
            dim_k,
            dim_n,
            dim_r,
            block_admissible_flag,
            creator_royalty_pubkey,
            royalty_bps,
        })
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BondOperatorArgs {
    pub amount: u64,
    pub auto_compound: u8,
}

impl BondOperatorArgs {
    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(10);
        out.push(ix::BOND_OPERATOR);
        out.extend_from_slice(&self.amount.to_le_bytes());
        out.push(self.auto_compound);
        out
    }

    pub fn decode(body: &[u8]) -> Option<Self> {
        if body.len() != 9 {
            return None;
        }
        let mut o = 0;
        Some(Self {
            amount: read_u64(body, &mut o),
            auto_compound: body[o],
        })
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SubmitPromptArgs {
    pub model_id: u64,
    pub mode: u8,
    pub escrow_amount: u64,
    pub payment_decimals: u8,
    pub prompt_is_cid: u8,
    pub prompt_payload: Vec<u8>,
}

impl SubmitPromptArgs {
    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(1 + 8 + 1 + 8 + 1 + 1 + 2 + self.prompt_payload.len());
        out.push(ix::SUBMIT_PROMPT);
        out.extend_from_slice(&self.model_id.to_le_bytes());
        out.push(self.mode);
        out.extend_from_slice(&self.escrow_amount.to_le_bytes());
        out.push(self.payment_decimals);
        out.push(self.prompt_is_cid);
        out.extend_from_slice(&(self.prompt_payload.len() as u16).to_le_bytes());
        out.extend_from_slice(&self.prompt_payload);
        out
    }

    pub fn decode(body: &[u8]) -> Option<Self> {
        if body.len() < 8 + 1 + 8 + 1 + 1 + 2 {
            return None;
        }
        let mut o = 0;
        let model_id = read_u64(body, &mut o);
        let mode = body[o];
        o += 1;
        let escrow_amount = read_u64(body, &mut o);
        let payment_decimals = body[o];
        o += 1;
        let prompt_is_cid = body[o];
        o += 1;
        let len = read_u16(body, &mut o) as usize;
        if body.len() != o + len || len > MAX_INLINE_PAYLOAD {
            return None;
        }
        if prompt_is_cid > 1 || (prompt_is_cid == 1 && len != 0 && len != 32) {
            return None;
        }
        Some(Self {
            model_id,
            mode,
            escrow_amount,
            payment_decimals,
            prompt_is_cid,
            prompt_payload: body[o..o + len].to_vec(),
        })
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PostResponseArgs {
    pub realm: u64,
    pub target_episode: u64,
    pub job_id: u64,
    pub gpu_worker: [u8; 32],
    pub settled_root: [u8; 32],
    /// Pre-erasure 3-custodian realm commitments anchored into `PromptJob.custody_heads`
    /// (`[[0; 32]; 3]` for `ZeroCustodian` and `EagerPqVfhe` modes).
    pub custody_heads: [[u8; 32]; 3],
    pub response_is_cid: u8,
    pub response_payload: Vec<u8>,
}

impl PostResponseArgs {
    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(1 + 24 + 64 + 96 + 1 + 2 + self.response_payload.len());
        out.push(ix::POST_RESPONSE);
        out.extend_from_slice(&self.realm.to_le_bytes());
        out.extend_from_slice(&self.target_episode.to_le_bytes());
        out.extend_from_slice(&self.job_id.to_le_bytes());
        out.extend_from_slice(&self.gpu_worker);
        out.extend_from_slice(&self.settled_root);
        for ch in &self.custody_heads {
            out.extend_from_slice(ch);
        }
        out.push(self.response_is_cid);
        out.extend_from_slice(&(self.response_payload.len() as u16).to_le_bytes());
        out.extend_from_slice(&self.response_payload);
        out
    }

    pub fn decode(body: &[u8]) -> Option<Self> {
        if body.len() < 24 + 64 + 96 + 1 + 2 {
            return None;
        }
        let mut o = 0;
        let realm = read_u64(body, &mut o);
        let target_episode = read_u64(body, &mut o);
        let job_id = read_u64(body, &mut o);
        let gpu_worker = read_32(body, &mut o);
        let settled_root = read_32(body, &mut o);
        let custody_heads = core::array::from_fn(|_| read_32(body, &mut o));
        let response_is_cid = body[o];
        o += 1;
        let len = read_u16(body, &mut o) as usize;
        if body.len() != o + len || len > MAX_INLINE_PAYLOAD {
            return None;
        }
        if response_is_cid > 1 || len == 0 || (response_is_cid == 1 && len != 32) {
            return None;
        }
        Some(Self {
            realm,
            target_episode,
            job_id,
            gpu_worker,
            settled_root,
            custody_heads,
            response_is_cid,
            response_payload: body[o..o + len].to_vec(),
        })
    }
}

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
