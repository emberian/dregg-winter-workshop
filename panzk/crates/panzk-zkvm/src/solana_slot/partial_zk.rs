// SPDX-License-Identifier: AGPL-3.0-or-later
//! Token conservation over some of a slot's accounts (`PARTZK01`): a section of a slot receipt that
//! opens SPL Token and Token-2022 accounts before and after the slot against the receipt's bank
//! commitment, and accounts for their whole change by a list of steps.
//!
//! What [`PartialExecProof::verify`] establishes, given the verified [`Statement`] and the
//! [`BankTable`] of the verified bank step proof:
//! * each account's image before and after the slot is the one the bank step hashes at that address
//!   ([`super::account_proof`]), and the two agree on everything but the balance, the lamports, the
//!   delegation and the withheld fee ([`DecodedTokenAccount::check_frame_preserved`]);
//! * the steps, applied in order from the images before, end at the images after, each step a
//!   `SolanaLift.PartialConservation.PartialConservation`: the source debited by the gross amount,
//!   the destination credited by the net amount and the withheld fee, one mint, the authority the
//!   source's owner or its delegate within the allowance, and lamports moved only for wrapped SOL;
//! * a **signed transfer** step is a top-level `Transfer` (tag 3) or `TransferChecked` (tag 12)
//!   of a message of the block, with that program, source, destination, mint, amount and decimals,
//!   and the authority one of the message's signers, whose signature the receipt verified. The
//!   steps follow the block's order and no instruction is counted twice. An instruction that names
//!   an account through an address lookup table is refused, for the message does not hold it;
//! * a **balance pair** step ([`PAIR_STEP`]) is two accounts whose changes over the slot match as
//!   one transfer's would, the source's authority a signer of a message of the block that names
//!   the source. No instruction is read: that a transfer was invoked between the two is not
//!   claimed.
//!
//! What it does not establish: that a transaction holding a signed transfer succeeded (a block
//! holds failed ones); that the withheld fee is the rate of the mint's `TransferFeeConfig`; that a
//! `TransferChecked`'s decimals are the mint account's (the mint is not opened: the circuit's
//! `mintDec` word is the instruction's).
//!
//! The steps' arithmetic and account rules are the word circuit
//! `SolanaLift.PartialConservation.partialConservationStep`
//! (`solana-lift/artifacts/solana_partial_token_conservation.wprg`, 94 words, 85 AND rows), proved
//! for all steps at once on [`ZkSlabProver`]. The images, the frame, the instructions and the
//! chaining from step to step are checked here, in Rust, outside the circuit. All 65 port words of
//! a step are public, sent in the section beside the images they are read from, and the other 29
//! are a function of them (`solveTrace`): the proof keeps nothing about a transfer from the
//! receiver, and `partialConservationRows_complete` makes evaluating the rows on the ports
//! ([`solve_partial_conservation_witness`]) an equivalent check: for the 28 steps of slot
//! 482,658,250, 33 us against 4.5 ms to verify the 75 KB circuit proof (one Zen 5 core at 4 GHz).

use std::collections::{BTreeMap, BTreeSet};
use std::sync::OnceLock;

use dsig_binfield::pcs::BinCommitment;
use dsig_binfield::pcs_plan::Destination;
use dsig_binfield::wire::{Reader, Writer};
use dsig_binfield::{BinTarget, BinTranscript, BinZkProfile};
use dsig_field::rng::XofRng;
use dsig_realcrypto::sha256::sha256;
use dsig_slab::hidden::{Coprocessor, HiddenProof};
use dsig_slab::layout::Layout;
use dsig_slab::slab_circuit::{CommittedSlabTable, LoadedSlabCircuit};
use dsig_slab::wiring::{Wiring, WiringProof};
use dsig_slab::word_ops::{WordAndCo, WordAndProof, WordCircuitBundle, WordSystem, WordSystemComposer};
use dsig_slab::zk::{PlanChoice, ZkSlabError, ZkSlabOpening, ZkSlabProver, ZkSlabVerifier};

use super::account_proof::{
    AccountInfoSnapshot, BLAKE3_PACK_WORDS, BankOpenStructure, BankTable, BankWordOpeningProof,
    blake3_root_pack13, prove_bank_words, verify_bank_words,
};
use super::{Level, Statement};

/// Exact Lean-emitted `WPRG` v1 bytes for `SolanaLift.PartialConservation.partialConservationStep`.
pub const PARTIAL_CONSERVATION_WPRG_BYTES: &[u8] =
    include_bytes!("../../../../../solana-lift/artifacts/solana_partial_token_conservation.wprg");

/// Pinned SHA-256 hex digest of [`PARTIAL_CONSERVATION_WPRG_BYTES`] (`5,440 B`).
pub const PARTIAL_CONSERVATION_WPRG_SHA256: &str =
    "b610632d91caa708fd5f549314255cce8d27bd98b3b4fdcf71605529ae8f35c5";

/// `SPL Token` (`TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA`).
pub const SPL_TOKEN_PROGRAM_ID: [u8; 32] = [
    0x06, 0xdd, 0xf6, 0xe1, 0xd7, 0x65, 0xa1, 0x93, 0xd9, 0xcb, 0xe1, 0x46, 0xce, 0xeb, 0x79, 0xac,
    0x1c, 0xb4, 0x85, 0xed, 0x5f, 0x5b, 0x37, 0x91, 0x3a, 0x8c, 0xf5, 0x85, 0x7e, 0xff, 0x00, 0xa9,
];

/// `Token-2022` (`TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb`).
pub const TOKEN_2022_PROGRAM_ID: [u8; 32] = [
    0x06, 0xdd, 0xf6, 0xe1, 0xee, 0x75, 0x8f, 0xde, 0x18, 0x42, 0x5d, 0xbc, 0xe4, 0x6c, 0xcd, 0xda,
    0xb6, 0x1a, 0xfc, 0x4d, 0x83, 0xb9, 0x0d, 0x27, 0xfe, 0xbd, 0xf9, 0x28, 0xd8, 0xa1, 0x8b, 0xfc,
];

pub const STEP_TOTAL_WORDS: usize = 94;
pub const STEP_PORT_WORDS: usize = 65;
pub const STEP_AND_ROWS: usize = 85;

// Port word offsets matching `SolanaLift/PartialConservation.lean` (`0 .. 64`)
pub const W_SRC_KEY: usize = 0;
pub const W_DST_KEY: usize = 4;
pub const W_SRC_MINT: usize = 8;
pub const W_SRC_OWNER: usize = 12;
pub const W_SRC_BAL_PRE: usize = 16;
pub const W_SRC_DEL_TAG: usize = 17;
pub const W_SRC_DEL: usize = 18;
pub const W_SRC_STATE: usize = 22;
pub const W_SRC_DEL_AMT_PRE: usize = 23;
pub const W_SRC_PROG: usize = 24;
pub const W_SRC_LAMP_PRE: usize = 28;
pub const W_DST_MINT: usize = 29;
pub const W_DST_BAL_PRE: usize = 33;
pub const W_DST_STATE: usize = 34;
pub const W_DST_WITHHELD_PRE: usize = 35;
pub const W_DST_PROG: usize = 36;
pub const W_DST_LAMP_PRE: usize = 40;
pub const W_MINT_KEY: usize = 41;
pub const W_MINT_DEC: usize = 45;
pub const W_IX_DEC: usize = 46;
pub const W_IS_CHECKED: usize = 47;
pub const W_IS_TOKEN2022: usize = 48;
pub const W_USE_DELEGATE: usize = 49;
pub const W_IS_NATIVE: usize = 50;
pub const W_IS_SELF: usize = 51;
pub const W_AUTH: usize = 52;
pub const W_GROSS_AMT: usize = 56;
pub const W_NET_AMT: usize = 57;
pub const W_FEE_AMT: usize = 58;
pub const W_SRC_BAL_POST: usize = 59;
pub const W_SRC_DEL_AMT_POST: usize = 60;
pub const W_DST_BAL_POST: usize = 61;
pub const W_DST_WITHHELD_POST: usize = 62;
pub const W_SRC_LAMP_POST: usize = 63;
pub const W_DST_LAMP_POST: usize = 64;

const PARTIAL_TAG: &[u8; 8] = b"PARTZK01";
const PROTOCOL_PARTIAL_ZK: &[u8] = b"panzk-zkvm/solana-partial-token-conservation/v1";
const CONTEXT_PARTIAL_BANK_OPEN: &[u8] = b"panzk-zkvm/solana-partial-bank-open/v1";
const MAX_GP_RETRIES: usize = 16;

/// The instruction index of a balance pair ([`CoveredTransferStep`]).
pub const PAIR_STEP: u16 = u16::MAX;

static PINNED_PARTIAL_BUNDLE: OnceLock<WordCircuitBundle> = OnceLock::new();

fn hex_lower(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

/// Load and SHA-256-verify the single-source Lean `solana_partial_token_conservation.wprg` circuit.
pub fn pinned_partial_conservation_bundle() -> Result<&'static WordCircuitBundle, String> {
    let got = hex_lower(&sha256(PARTIAL_CONSERVATION_WPRG_BYTES));
    if got != PARTIAL_CONSERVATION_WPRG_SHA256 {
        return Err(format!(
            "solana_partial_token_conservation.wprg SHA-256 mismatch: expected {PARTIAL_CONSERVATION_WPRG_SHA256}, got {got}"
        ));
    }
    if let Some(b) = PINNED_PARTIAL_BUNDLE.get() {
        return Ok(b);
    }
    let b = WordCircuitBundle::from_lean_wprg_bytes(PARTIAL_CONSERVATION_WPRG_BYTES)
        .map_err(|e| format!("solana_partial_token_conservation.wprg decode: {e:?}"))?;
    if b.num_words() != STEP_TOTAL_WORDS
        || b.input_words != STEP_PORT_WORDS
        || b.output_offset != W_SRC_BAL_POST
        || b.output_words != 6
        || b.and_system.num_rows() != STEP_AND_ROWS
        || !b.mul_rows.is_empty()
    {
        return Err("solana_partial_token_conservation.wprg header does not match Lean spec".into());
    }
    Ok(PINNED_PARTIAL_BUNDLE.get_or_init(|| b))
}

#[inline]
pub fn pack_pubkey_words(pk: &[u8; 32]) -> [u64; 4] {
    [
        u64::from_le_bytes(pk[0..8].try_into().unwrap()),
        u64::from_le_bytes(pk[8..16].try_into().unwrap()),
        u64::from_le_bytes(pk[16..24].try_into().unwrap()),
        u64::from_le_bytes(pk[24..32].try_into().unwrap()),
    ]
}

#[inline]
pub fn unpack_pubkey_words(w: &[u64]) -> [u8; 32] {
    let mut out = [0u8; 32];
    for i in 0..4 {
        out[8 * i..8 * (i + 1)].copy_from_slice(&w[i].to_le_bytes());
    }
    out
}

/// Decoded SPL Token / Token-2022 base + `TransferFeeAmount` extension view of an account snapshot.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DecodedTokenAccount {
    pub is_token_2022: bool,
    pub mint: [u8; 32],
    pub owner: [u8; 32],
    pub balance: u64,
    pub delegate_tag: u32,
    pub delegate: [u8; 32],
    pub state: u8,
    pub is_native_tag: u32,
    pub native_reserve: u64,
    pub delegated_amount: u64,
    pub withheld_amount: u64,
    pub withheld_offset: Option<usize>,
}

impl DecodedTokenAccount {
    pub fn decode(snap: &AccountInfoSnapshot) -> Result<Self, String> {
        let is_token_2022 = if snap.owner == SPL_TOKEN_PROGRAM_ID {
            false
        } else if snap.owner == TOKEN_2022_PROGRAM_ID {
            true
        } else {
            return Err("account is owned by neither SPL Token nor Token-2022".into());
        };
        if snap.executable {
            return Err("token account cannot be executable".into());
        }
        let d = &snap.data;
        if d.len() < 165 || (!is_token_2022 && d.len() != 165) {
            return Err(format!("invalid token account data length {}", d.len()));
        }
        let mint: [u8; 32] = d[0..32].try_into().unwrap();
        let owner: [u8; 32] = d[32..64].try_into().unwrap();
        let balance = u64::from_le_bytes(d[64..72].try_into().unwrap());
        let delegate_tag = u32::from_le_bytes(d[72..76].try_into().unwrap());
        if delegate_tag > 1 {
            return Err(format!("invalid delegate COption tag {delegate_tag}"));
        }
        let delegate: [u8; 32] = d[76..108].try_into().unwrap();
        let state = d[108];
        let is_native_tag = u32::from_le_bytes(d[109..113].try_into().unwrap());
        if is_native_tag > 1 {
            return Err(format!("invalid is_native COption tag {is_native_tag}"));
        }
        let native_reserve = u64::from_le_bytes(d[113..121].try_into().unwrap());
        let delegated_amount = u64::from_le_bytes(d[121..129].try_into().unwrap());

        let mut withheld_amount = 0u64;
        let mut withheld_offset = None;
        if is_token_2022 && d.len() > 165 {
            if d[165] != 2 {
                return Err(format!("Token-2022 account type byte is {}, expected 2", d[165]));
            }
            let mut p = 166usize;
            while p + 4 <= d.len() {
                let ext_type = u16::from_le_bytes([d[p], d[p + 1]]);
                let ext_len = u16::from_le_bytes([d[p + 2], d[p + 3]]) as usize;
                p += 4;
                if ext_type == 0 {
                    break;
                }
                if p + ext_len > d.len() {
                    return Err("Token-2022 TLV extension truncated".into());
                }
                if ext_type == 2 {
                    if withheld_offset.is_some() {
                        return Err("two TransferFeeAmount extensions".into());
                    }
                    // ExtensionType::TransferFeeAmount = 2 (8-byte u64 withheld_amount)
                    if ext_len != 8 {
                        return Err(format!("TransferFeeAmount TLV length {ext_len} != 8"));
                    }
                    withheld_amount = u64::from_le_bytes(d[p..p + 8].try_into().unwrap());
                    withheld_offset = Some(p);
                }
                p += ext_len;
            }
        }

        Ok(Self {
            is_token_2022,
            mint,
            owner,
            balance,
            delegate_tag,
            delegate,
            state,
            is_native_tag,
            native_reserve,
            delegated_amount,
            withheld_amount,
            withheld_offset,
        })
    }

    /// `post_snap` keeps every byte of `pre_snap` but the balance, the delegate's tag, the
    /// delegated amount and the withheld fee, which the steps account for. A delegation spent to
    /// zero clears the tag; SPL Token leaves the delegate's address behind it and Token-2022 zeroes
    /// it.
    pub fn check_frame_preserved(
        pre_snap: &AccountInfoSnapshot,
        post_snap: &AccountInfoSnapshot,
        pre_dec: &Self,
        post_dec: &Self,
    ) -> Result<(), String> {
        if pre_snap.pubkey != post_snap.pubkey
            || pre_snap.owner != post_snap.owner
            || pre_snap.executable != post_snap.executable
            || pre_snap.data.len() != post_snap.data.len()
        {
            return Err("token account metadata or length changed across slot".into());
        }
        if pre_snap.data[0..64] != post_snap.data[0..64] {
            return Err("token account mint or owner mutated".into());
        }
        let cleared = pre_dec.delegate_tag == 1 && post_dec.delegate_tag == 0;
        if pre_dec.delegate != post_dec.delegate && !(cleared && post_dec.delegate == [0; 32]) {
            return Err("token account delegate mutated".into());
        }
        // Byte 108 (state == 1), bytes 109..121 (is_native), bytes 129..165 (close_authority)
        if pre_snap.data[108..121] != post_snap.data[108..121]
            || pre_snap.data[129..165] != post_snap.data[129..165]
        {
            return Err("token account state, is_native, or close_authority mutated".into());
        }
        // Token-2022 extension bytes outside TransferFeeAmount.withheld_amount (`p..p+8`) must match.
        if pre_snap.data.len() > 165 {
            if pre_dec.withheld_offset != post_dec.withheld_offset {
                return Err("Token-2022 TransferFeeAmount TLV layout shifted".into());
            }
            match pre_dec.withheld_offset {
                None => {
                    if pre_snap.data[165..] != post_snap.data[165..] {
                        return Err("Token-2022 extension bytes mutated without TransferFeeAmount".into());
                    }
                }
                Some(off) => {
                    if pre_snap.data[165..off] != post_snap.data[165..off]
                        || pre_snap.data[off + 8..] != post_snap.data[off + 8..]
                    {
                        return Err("Token-2022 non-fee extension bytes mutated".into());
                    }
                }
            }
        }
        Ok(())
    }
}

/// The words of a step from its ports (`SolanaLift.PartialConservation.solveTrace`), refused unless
/// they satisfy the circuit's rows.
pub fn solve_partial_conservation_witness(
    bundle: &WordCircuitBundle,
    ports: &[u64; STEP_PORT_WORDS],
) -> Result<[u64; STEP_TOTAL_WORDS], String> {
    let w = solve_trace(ports);
    if !bundle.eval_check(&w) {
        return Err("witness violates Lean partialConservationRows".into());
    }
    Ok(w)
}

/// `SolanaLift.PartialConservation.solveTrace`.
fn solve_trace(ports: &[u64; STEP_PORT_WORDS]) -> [u64; STEP_TOTAL_WORDS] {
    let mask_of = |b: u64| -> u64 { ((b << 63) as i64 >> 63) as u64 };
    let t22_mask = mask_of(ports[W_IS_TOKEN2022]);
    let chk_mask = mask_of(ports[W_IS_CHECKED]);
    let del_mask = mask_of(ports[W_USE_DELEGATE]);
    let nat_mask = mask_of(ports[W_IS_NATIVE]);
    let self_mask = mask_of(ports[W_IS_SELF]);

    let d01 = (ports[0] ^ ports[4]) | (ports[1] ^ ports[5]);
    let d23 = (ports[2] ^ ports[6]) | (ports[3] ^ ports[7]);
    let kdiff = d01 | d23;
    let nz_key = kdiff | ports[W_IS_SELF];
    let not_self = !self_mask;
    let eff_g = not_self & ports[W_GROSS_AMT];
    let eff_n = not_self & ports[W_NET_AMT];
    let eff_f = not_self & ports[W_FEE_AMT];
    let del_req = del_mask & ports[W_GROSS_AMT];

    let mut w = [0u64; STEP_TOTAL_WORDS];
    w[..STEP_PORT_WORDS].copy_from_slice(ports);
    w[65] = 1;
    w[66] = ports[W_SRC_LAMP_PRE].wrapping_sub(1);
    w[67] = ports[W_DST_LAMP_PRE].wrapping_sub(1);
    w[68] = ports[W_SRC_LAMP_POST].wrapping_sub(1);
    w[69] = ports[W_DST_LAMP_POST].wrapping_sub(1);
    w[70] = ports[W_IS_TOKEN2022] << 63;
    w[71] = t22_mask;
    w[72] = ports[W_IS_CHECKED] << 63;
    w[73] = chk_mask;
    w[74] = ports[W_USE_DELEGATE] << 63;
    w[75] = del_mask;
    w[76] = ports[W_IS_NATIVE] << 63;
    w[77] = nat_mask;
    w[78] = ports[W_IS_SELF] << 63;
    w[79] = self_mask;
    w[80] = d01;
    w[81] = d23;
    w[82] = kdiff;
    w[83] = nz_key;
    w[84] = nz_key.wrapping_sub(1);
    w[85] = eff_g;
    w[86] = eff_n;
    w[87] = eff_f;
    w[88] = ports[W_SRC_BAL_PRE].wrapping_sub(ports[W_GROSS_AMT]);
    w[89] = del_req;
    w[90] = ports[W_SRC_DEL_AMT_PRE].wrapping_sub(del_req);
    w[91] = del_mask & eff_g;
    w[92] = nat_mask & eff_g;
    w[93] = nat_mask & eff_n;
    w
}

/// The delegate tag an account holds once its allowance has gone from `pre` to `now` by delegated
/// transfers: the one that spends the last of it clears the delegation.
fn delegate_tag_after(tag: u32, pre: u64, now: u64) -> u32 {
    if pre > 0 && now == 0 { 0 } else { tag }
}

/// One token account whose images before and after the slot are opened in the bank step.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OpenedTokenAccount {
    /// Word offset of the packed root input of the image before the slot (13 words).
    pub old_pack_word: usize,
    /// `AFTER` record index `j` (`arec = after_base + 64 * j`) in `BankOpen`.
    pub after_index: usize,
    pub pre: AccountInfoSnapshot,
    pub post: AccountInfoSnapshot,
}

/// One step: a signed transfer, or a balance pair (see the module's header).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoveredTransferStep {
    /// Index of the source account in [`PartialExecProof::accounts`].
    pub src_account_idx: u16,
    /// Index of the destination account in [`PartialExecProof::accounts`].
    pub dst_account_idx: u16,
    /// Index into [`Statement::items`] of the authority's signature.
    pub statement_sig_idx: u32,
    /// The transfer's index among its message's top-level instructions, or [`PAIR_STEP`].
    pub instruction_idx: u16,
    /// The 65 port words of `SolanaLift.PartialConservation`.
    pub ports: [u64; STEP_PORT_WORDS],
}

impl CoveredTransferStep {
    pub fn is_pair(&self) -> bool {
        self.instruction_idx == PAIR_STEP
    }
}

/// A `ZkSlab` proof of one copy of `solana_partial_token_conservation.wprg` per step, on public
/// ports.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BatchedConservationZkProof {
    pub word_proof: HiddenProof<WordAndProof>,
    pub wiring_proof: HiddenProof<WiringProof>,
    pub opening: ZkSlabOpening,
}

/// The conservation section of a slot receipt (`PARTZK01`); the module's header says what it shows.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PartialExecProof {
    pub accounts: Vec<OpenedTokenAccount>,
    pub steps: Vec<CoveredTransferStep>,
    /// One opening of every account's packed root input before the slot and record after it.
    pub bank_opening: BankWordOpeningProof,
    /// The steps' circuit proof.
    pub conservation_zk: BatchedConservationZkProof,
}

/// What a verified [`PartialExecProof`] covers. `covered_transfers` counts the signed transfers and
/// `balance_pairs` the other steps; the counts after them are over both.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct PartialVerifyStats {
    pub covered_accounts: usize,
    pub covered_transfers: usize,
    pub balance_pairs: usize,
    pub spl_transfers: usize,
    pub token2022_transfers: usize,
    pub fee_withholding_transfers: usize,
    pub self_transfers: usize,
}

fn zk_profile_for_bank_target(target: BinTarget) -> BinZkProfile {
    match target {
        BinTarget::Everyday80 => BinZkProfile::Everyday80,
        _ => BinZkProfile::Standard128,
    }
}

fn compose_batched_word_system(bundle: &WordCircuitBundle, count: usize) -> Result<WordSystem, String> {
    if count == 0 {
        return Err("batched conservation system requires count >= 1".into());
    }
    let mut composer = WordSystemComposer::empty();
    let indices = composer.alloc_vec(count * STEP_TOTAL_WORDS);
    for i in 0..count {
        composer
            .embed(
                &bundle.and_system,
                &indices[i * STEP_TOTAL_WORDS..(i + 1) * STEP_TOTAL_WORDS],
            )
            .map_err(|e| format!("WordSystemComposer embed step {i}: {e:?}"))?;
    }
    composer
        .finish()
        .map_err(|e| format!("WordSystemComposer finish: {e:?}"))
}

fn build_batched_conservation_wiring_and_stmt(
    layout: &Layout,
    co: &WordAndCo<'_>,
    steps: &[CoveredTransferStep],
    bank_commitment: &BinCommitment,
) -> (Wiring, Vec<u8>) {
    let mut wiring = Wiring::default();
    let mut stmt = Vec::with_capacity(64 + steps.len() * STEP_PORT_WORDS * 8);
    stmt.extend_from_slice(&sha256(PARTIAL_CONSERVATION_WPRG_BYTES));
    stmt.extend_from_slice(&bank_commitment.root);
    stmt.extend_from_slice(&(steps.len() as u64).to_le_bytes());
    for (i, step) in steps.iter().enumerate() {
        for (k, &val) in step.ports.iter().enumerate() {
            wiring.fix_word(co.bit_position(layout, i * STEP_TOTAL_WORDS + k, 0), val, 64);
            stmt.extend_from_slice(&val.to_le_bytes());
        }
    }
    (wiring, stmt)
}

pub fn prove_batched_conservation_zk(
    steps: &[CoveredTransferStep],
    bank_commitment: &BinCommitment,
    profile: BinZkProfile,
    rng: &mut XofRng,
) -> Result<BatchedConservationZkProof, String> {
    let bundle = pinned_partial_conservation_bundle()?;
    let mut flat_witness = Vec::with_capacity(steps.len() * STEP_TOTAL_WORDS);
    for step in steps {
        flat_witness.extend_from_slice(&solve_partial_conservation_witness(bundle, &step.ports)?);
    }
    let sys = compose_batched_word_system(bundle, steps.len())?;
    let layout = Layout::new(&[("cons", WordAndCo::segment_vars(&sys))])
        .map_err(|e| format!("conservation layout: {e:?}"))?;
    let co = WordAndCo::new(&layout, "cons", &sys)
        .map_err(|e| format!("conservation WordAndCo: {e:?}"))?;
    let (wiring, stmt) = build_batched_conservation_wiring_and_stmt(&layout, &co, steps, bank_commitment);

    let mut data = vec![0u64; layout.words()];
    co.fill(&layout, &flat_witness, &mut data);
    let shapes = vec![
        co.hidden_shape(&layout).mask_shape(),
        wiring.hidden_shape(&layout).mask_shape(),
    ];

    for _ in 0..MAX_GP_RETRIES {
        let mut tp = BinTranscript::new(PROTOCOL_PARTIAL_ZK);
        let mut sp = ZkSlabProver::commit_uniform(
            layout.clone(),
            &data,
            &shapes,
            &stmt,
            profile,
            &PlanChoice::Table(Destination::Offchain),
            rng,
            &mut tp,
        )
        .map_err(|e| format!("conservation commit: {e:?}"))?;
        let word_proof = sp
            .run_hidden(&co, rng, &mut tp)
            .map_err(|e| format!("conservation word prove: {e:?}"))?;
        let wiring_proof = sp
            .run_hidden(&wiring, rng, &mut tp)
            .map_err(|e| format!("conservation wiring prove: {e:?}"))?;
        match sp.open_slab(&mut tp) {
            Ok(opening) => {
                return Ok(BatchedConservationZkProof {
                    word_proof,
                    wiring_proof,
                    opening,
                });
            }
            Err(ZkSlabError::GeneralPosition) => continue,
            Err(e) => return Err(format!("conservation open: {e:?}")),
        }
    }
    Err("conservation open: GeneralPosition retries exhausted".into())
}

pub fn verify_batched_conservation_zk(
    steps: &[CoveredTransferStep],
    bank_commitment: &BinCommitment,
    profile: BinZkProfile,
    proof: &BatchedConservationZkProof,
) -> Result<(), String> {
    let bundle = pinned_partial_conservation_bundle()?;
    let sys = compose_batched_word_system(bundle, steps.len())?;
    let layout = Layout::new(&[("cons", WordAndCo::segment_vars(&sys))])
        .map_err(|e| format!("conservation layout: {e:?}"))?;
    let co = WordAndCo::new(&layout, "cons", &sys)
        .map_err(|e| format!("conservation WordAndCo: {e:?}"))?;
    let (wiring, stmt) = build_batched_conservation_wiring_and_stmt(&layout, &co, steps, bank_commitment);
    let shapes = vec![
        co.hidden_shape(&layout).mask_shape(),
        wiring.hidden_shape(&layout).mask_shape(),
    ];

    let mut tv = BinTranscript::new(PROTOCOL_PARTIAL_ZK);
    let mut sv = ZkSlabVerifier::new_for_opening(
        layout,
        &shapes,
        &proof.opening,
        &stmt,
        profile,
        &PlanChoice::Table(Destination::Offchain),
        &mut tv,
    )
    .map_err(|e| format!("conservation verifier init: {e:?}"))?;
    sv.run_hidden(&co, &proof.word_proof, &mut tv)
        .map_err(|e| format!("conservation word verify: {e:?}"))?;
    sv.run_hidden(&wiring, &proof.wiring_proof, &mut tv)
        .map_err(|e| format!("conservation wiring verify: {e:?}"))?;
    sv.finish_slab(&proof.opening, &mut tv)
        .map_err(|e| format!("conservation finish: {e:?}"))
}

// --- Solana Signed Transaction Message Parser (Legacy & v0) ---

#[derive(Clone, Debug)]
pub struct ParsedCompiledIx<'a> {
    pub program_idx: u8,
    pub accounts: &'a [u8],
    pub data: &'a [u8],
}

#[derive(Clone, Debug)]
pub struct ParsedSolanaMessage<'a> {
    pub num_required_signatures: usize,
    pub static_keys: Vec<[u8; 32]>,
    pub instructions: Vec<ParsedCompiledIx<'a>>,
}

fn read_short_vec(b: &[u8], at: &mut usize) -> Result<usize, String> {
    let mut val = 0usize;
    for shift in [0, 7, 14] {
        let byte = *b.get(*at).ok_or("short_vec truncated")? as usize;
        *at += 1;
        val |= (byte & 0x7f) << shift;
        if byte < 0x80 {
            return Ok(val);
        }
    }
    Err("short_vec exceeds 3 bytes".into())
}

/// Parse a Solana transaction's signed message bytes (Legacy or Versioned v0).
pub fn parse_solana_message(msg: &[u8]) -> Result<ParsedSolanaMessage<'_>, String> {
    let mut at = 0usize;
    let first = *msg.first().ok_or("empty transaction message")?;
    let is_v0 = if first & 0x80 != 0 {
        if first != 0x80 {
            return Err(format!("unsupported message version {}", first & 0x7f));
        }
        at += 1;
        true
    } else {
        false
    };
    let hdr = msg.get(at..at + 3).ok_or("message header truncated")?;
    let num_required_signatures = hdr[0] as usize;
    at += 3;

    let n_keys = read_short_vec(msg, &mut at)?;
    if num_required_signatures > n_keys {
        return Err("num_required_signatures exceeds static_keys".into());
    }
    let keys_end = at
        .checked_add(n_keys.checked_mul(32).ok_or("key count overflow")?)
        .ok_or("keys end overflow")?;
    let raw_keys = msg.get(at..keys_end).ok_or("static keys truncated")?;
    let static_keys: Vec<[u8; 32]> = raw_keys
        .chunks_exact(32)
        .map(|c| c.try_into().unwrap())
        .collect();
    at = keys_end;

    // Recent blockhash (32 B)
    if at + 32 > msg.len() {
        return Err("recent blockhash truncated".into());
    }
    at += 32;

    let n_ix = read_short_vec(msg, &mut at)?;
    let mut instructions = Vec::with_capacity(n_ix.min(64));
    for _ in 0..n_ix {
        let program_idx = *msg.get(at).ok_or("ix program_idx truncated")?;
        at += 1;
        let n_acc = read_short_vec(msg, &mut at)?;
        let acc_end = at.checked_add(n_acc).ok_or("ix accounts overflow")?;
        let accounts = msg.get(at..acc_end).ok_or("ix accounts truncated")?;
        at = acc_end;
        let dlen = read_short_vec(msg, &mut at)?;
        let data_end = at.checked_add(dlen).ok_or("ix data overflow")?;
        let data = msg.get(at..data_end).ok_or("ix data truncated")?;
        at = data_end;
        instructions.push(ParsedCompiledIx {
            program_idx,
            accounts,
            data,
        });
    }

    if is_v0 {
        let n_alt = read_short_vec(msg, &mut at)?;
        for _ in 0..n_alt {
            at = at.checked_add(32).ok_or("ALT key overflow")?;
            if at > msg.len() {
                return Err("ALT key truncated".into());
            }
            let nw = read_short_vec(msg, &mut at)?;
            at = at.checked_add(nw).ok_or("ALT writable overflow")?;
            let nr = read_short_vec(msg, &mut at)?;
            at = at.checked_add(nr).ok_or("ALT readonly overflow")?;
            if at > msg.len() {
                return Err("ALT indices truncated".into());
            }
        }
    }
    if at != msg.len() {
        return Err("trailing bytes in signed transaction message".into());
    }

    Ok(ParsedSolanaMessage {
        num_required_signatures,
        static_keys,
        instructions,
    })
}

/// The message signature `sig_idx` of the block signs, and the block index of its transaction's
/// first signature: the transaction's signatures are the consecutive items of its required signers
/// on that message.
fn signed_message(st: &Statement, sig_idx: u32) -> Result<(usize, ParsedSolanaMessage<'_>), String> {
    let at = sig_idx as usize;
    let (signer, _, msg) =
        st.items.get(at).ok_or_else(|| format!("signature {at} of a block of {}", st.items.len()))?;
    let parsed = parse_solana_message(msg)?;
    let signers = &parsed.static_keys[..parsed.num_required_signatures];
    let first = signers
        .iter()
        .position(|k| k == signer)
        .and_then(|p| at.checked_sub(p))
        .ok_or("the signature's key is not a signer of its message")?;
    let whole = st.items.get(first..first + signers.len()).is_some_and(|items| {
        items.iter().zip(signers).all(|((key, _, m), signer)| key == signer && m == msg)
    });
    if !whole {
        return Err("the block's signatures are not its message's signers in order".into());
    }
    Ok((first, parsed))
}

/// The program, accounts and authority a step's ports name.
struct StepKeys<'a> {
    program: &'a [u8; 32],
    src: &'a [u8; 32],
    dst: &'a [u8; 32],
    mint: &'a [u8; 32],
    auth: &'a [u8; 32],
}

/// Check that a step's authority signed what the step says it did: for a signed transfer, the
/// instruction itself, every account of it in the message; for a balance pair, a message that names
/// the source. Returns the block index of the transaction's first signature.
fn verify_step_authority(st: &Statement, step: &CoveredTransferStep, keys: &StepKeys<'_>) -> Result<usize, String> {
    let (tx, msg) = signed_message(st, step.statement_sig_idx)?;
    if &st.items[step.statement_sig_idx as usize].0 != keys.auth {
        return Err("transfer authority is not the signer at statement_sig_idx".into());
    }
    let (checked, mint_dec, ix_dec) =
        (step.ports[W_IS_CHECKED], step.ports[W_MINT_DEC], step.ports[W_IX_DEC]);
    if checked == 0 && (mint_dec != 0 || ix_dec != 0) {
        return Err("decimals given for a step that states none".into());
    }
    if step.is_pair() {
        if checked != 0 {
            return Err("a balance pair is not a TransferChecked".into());
        }
        if !msg.static_keys.contains(keys.src) {
            return Err("the signed message does not name the pair's source".into());
        }
        return Ok(tx);
    }

    let ix = msg
        .instructions
        .get(step.instruction_idx as usize)
        .ok_or_else(|| format!("instruction_idx {} out of range", step.instruction_idx))?;
    let account = |i: u8, what: &str, want: &[u8; 32]| match msg.static_keys.get(i as usize) {
        None => Err(format!("instruction {what} is not among the message's own keys")),
        Some(k) if k != want => Err(format!("instruction {what} mismatch")),
        Some(_) => Ok(()),
    };
    account(ix.program_idx, "program", keys.program)?;
    let amount = |d: &[u8]| u64::from_le_bytes(d[1..9].try_into().unwrap());
    let auth_i = match (checked, ix.data.first(), ix.data.len(), ix.accounts) {
        (0, Some(3), 9, &[src, dst, auth, ..]) => {
            account(src, "source", keys.src)?;
            account(dst, "destination", keys.dst)?;
            auth
        }
        (1, Some(12), 10, &[src, mint, dst, auth, ..]) => {
            account(src, "source", keys.src)?;
            account(mint, "mint", keys.mint)?;
            account(dst, "destination", keys.dst)?;
            if ix.data[9] as u64 != ix_dec {
                return Err(format!("instruction decimals {} != the step's {ix_dec}", ix.data[9]));
            }
            auth
        }
        _ => return Err("not the step's Transfer or TransferChecked instruction".into()),
    };
    if amount(ix.data) != step.ports[W_GROSS_AMT] {
        return Err(format!("instruction amount {} != the step's {}", amount(ix.data), step.ports[W_GROSS_AMT]));
    }
    account(auth_i, "authority", keys.auth)?;
    if auth_i as usize >= msg.num_required_signatures {
        return Err("instruction authority is not a signer".into());
    }
    Ok(tx)
}

impl PartialExecProof {
    /// The slices of the bank step's words `(offset, values)` that [`Self::bank_opening`] opens.
    fn collect_bank_slices(
        accounts: &[OpenedTokenAccount],
        structure: &BankOpenStructure,
    ) -> Result<Vec<(usize, Vec<u64>)>, String> {
        if accounts.is_empty() {
            return Err("PartialExecProof requires at least one opened token account".into());
        }
        let mut seen_after = BTreeSet::new();
        let mut seen_old = BTreeSet::new();
        let mut prev_pk: Option<[u8; 32]> = None;
        let mut slices = Vec::with_capacity(accounts.len() * 2);

        for acc in accounts {
            if acc.pre.pubkey != acc.post.pubkey {
                return Err("OpenedTokenAccount pre and post pubkeys differ".into());
            }
            if let Some(p) = prev_pk
                && acc.pre.pubkey <= p
            {
                return Err("OpenedTokenAccounts must be strictly sorted by 32-byte pubkey".into());
            }
            prev_pk = Some(acc.pre.pubkey);

            if !seen_after.insert(acc.after_index) {
                return Err("duplicate AFTER record index in PartialExecProof".into());
            }
            if !structure.old_pack_bases.contains(&acc.old_pack_word) {
                return Err(format!(
                    "old_pack_word {} is not a valid opened OLD sidePack in BankOpen",
                    acc.old_pack_word
                ));
            }
            if !seen_old.insert(acc.old_pack_word) {
                return Err("duplicate old_pack_word in PartialExecProof".into());
            }

            let arec = structure.after_record_word(acc.after_index)?;
            let pre_pack = blake3_root_pack13(&acc.pre.simd0215_image());
            let post_hdr = acc.post.expected_after_header_words();
            slices.push((acc.old_pack_word, pre_pack.to_vec()));
            slices.push((arec, post_hdr.to_vec()));
        }
        Ok(slices)
    }

    /// The section of `accounts` and `steps` against the committed bank step table `bank_table`.
    pub fn prove<L: Level>(
        accounts: Vec<OpenedTokenAccount>,
        steps: Vec<CoveredTransferStep>,
        bank_circuit: &LoadedSlabCircuit,
        bank_table: &CommittedSlabTable,
        rng: &mut XofRng,
    ) -> Result<Self, String> {
        if steps.is_empty() {
            return Err("PartialExecProof requires at least one covered transfer step".into());
        }
        let structure = BankOpenStructure::from_circuit(bank_circuit)?;
        let owned_slices = Self::collect_bank_slices(&accounts, &structure)?;
        let slice_refs: Vec<(usize, &[u64])> =
            owned_slices.iter().map(|(off, v)| (*off, v.as_slice())).collect();
        let bank_opening = prove_bank_words(bank_table, &slice_refs, CONTEXT_PARTIAL_BANK_OPEN, rng)?;
        let profile = zk_profile_for_bank_target(L::BANK);
        let conservation_zk =
            prove_batched_conservation_zk(&steps, bank_table.table.commitment(), profile, rng)?;
        Ok(Self {
            accounts,
            steps,
            bank_opening,
            conservation_zk,
        })
    }

    /// Check the section against the receipt's verified statement `st`, the bank step's circuit and
    /// the table `bank` its verified proof left (the module's header says what that shows).
    pub fn verify<L: Level>(
        &self,
        st: &Statement,
        bank_circuit: &LoadedSlabCircuit,
        bank: &BankTable,
    ) -> Result<PartialVerifyStats, String> {
        if self.steps.is_empty() {
            return Err("partial-zk: empty steps".into());
        }
        let structure = BankOpenStructure::from_circuit(bank_circuit)?;
        let owned_slices = Self::collect_bank_slices(&self.accounts, &structure)?;
        let slice_refs: Vec<(usize, &[u64])> =
            owned_slices.iter().map(|(off, v)| (*off, v.as_slice())).collect();
        let (params, words_word_offset) = bank_circuit
            .transparent_words_placement(L::BANK, Destination::Offchain)
            .map_err(|e| format!("partial-zk bank placement: {e:?}"))?;

        // 1. Every image is the bank step's.
        verify_bank_words(
            &params,
            words_word_offset,
            bank,
            &slice_refs,
            CONTEXT_PARTIAL_BANK_OPEN,
            &self.bank_opening,
        )
        .map_err(|e| format!("partial-zk BankOpen binding refused: {e}"))?;

        // 2. The images decoded, their frame, and each account's state before the first step.
        #[derive(Clone)]
        struct RunningState {
            pubkey: [u8; 32],
            program: [u8; 32],
            is_t22: bool,
            mint: [u8; 32],
            owner: [u8; 32],
            delegate_tag: u32,
            delegate: [u8; 32],
            state: u8,
            is_native_tag: u32,
            balance: u64,
            delegated_amount: u64,
            withheld_amount: u64,
            lamports: u64,
            touched_by_step: bool,
            /// The account of a balance pair, which no other step may touch.
            paired: bool,
        }

        let mut running = Vec::with_capacity(self.accounts.len());
        let mut target_post = Vec::with_capacity(self.accounts.len());
        for acc in &self.accounts {
            let pre_d = DecodedTokenAccount::decode(&acc.pre)?;
            let post_d = DecodedTokenAccount::decode(&acc.post)?;
            DecodedTokenAccount::check_frame_preserved(&acc.pre, &acc.post, &pre_d, &post_d)?;
            running.push(RunningState {
                pubkey: acc.pre.pubkey,
                program: acc.pre.owner,
                is_t22: pre_d.is_token_2022,
                mint: pre_d.mint,
                owner: pre_d.owner,
                delegate_tag: pre_d.delegate_tag,
                delegate: pre_d.delegate,
                state: pre_d.state,
                is_native_tag: pre_d.is_native_tag,
                balance: pre_d.balance,
                delegated_amount: pre_d.delegated_amount,
                withheld_amount: pre_d.withheld_amount,
                lamports: acc.pre.lamports,
                touched_by_step: false,
                paired: false,
            });
            target_post.push((
                post_d.balance,
                post_d.delegate_tag,
                post_d.delegated_amount,
                post_d.withheld_amount,
                acc.post.lamports,
            ));
        }

        // 3. The steps in order: every port is the running state's or the signed instruction's, or
        //    constrained by the circuit. Signed transfers come first, in the block's order, then
        //    the balance pairs by source.
        let mut stats = PartialVerifyStats { covered_accounts: self.accounts.len(), ..Default::default() };
        let mut prev: Option<(bool, usize, u16)> = None;
        for (idx, step) in self.steps.iter().enumerate() {
            let si = step.src_account_idx as usize;
            let di = step.dst_account_idx as usize;
            if si >= running.len() || di >= running.len() {
                return Err(format!("partial-zk step {idx} account index out of bounds"));
            }
            let is_self = si == di;
            let p = &step.ports;

            let src_cur = running[si].clone();
            let dst_cur = running[di].clone();

            if src_cur.paired || dst_cur.paired || (step.is_pair() && (is_self || src_cur.touched_by_step || dst_cur.touched_by_step)) {
                return Err(format!("partial-zk step {idx}: another step touches a balance pair's account"));
            }
            if p[W_SRC_KEY..W_SRC_KEY + 4] != pack_pubkey_words(&src_cur.pubkey)
                || p[W_DST_KEY..W_DST_KEY + 4] != pack_pubkey_words(&dst_cur.pubkey)
            {
                return Err(format!("partial-zk step {idx}: srcKey/dstKey port mismatch"));
            }
            if p[W_SRC_MINT..W_SRC_MINT + 4] != pack_pubkey_words(&src_cur.mint)
                || p[W_DST_MINT..W_DST_MINT + 4] != pack_pubkey_words(&dst_cur.mint)
            {
                return Err(format!("partial-zk step {idx}: srcMint/dstMint port mismatch vs opened image"));
            }
            if p[W_SRC_OWNER..W_SRC_OWNER + 4] != pack_pubkey_words(&src_cur.owner)
                || p[W_SRC_DEL..W_SRC_DEL + 4] != pack_pubkey_words(&src_cur.delegate)
                || p[W_SRC_DEL_TAG] != src_cur.delegate_tag as u64
            {
                return Err(format!("partial-zk step {idx}: owner/delegate port mismatch vs opened image"));
            }
            if p[W_SRC_PROG..W_SRC_PROG + 4] != pack_pubkey_words(&src_cur.program)
                || p[W_DST_PROG..W_DST_PROG + 4] != pack_pubkey_words(&dst_cur.program)
            {
                return Err(format!("partial-zk step {idx}: program port mismatch vs opened image"));
            }
            if p[W_SRC_STATE] != src_cur.state as u64 || p[W_DST_STATE] != dst_cur.state as u64 {
                return Err(format!("partial-zk step {idx}: state byte mismatch vs opened image"));
            }
            if src_cur.is_native_tag != dst_cur.is_native_tag || p[W_IS_NATIVE] != src_cur.is_native_tag as u64 {
                return Err(format!("partial-zk step {idx}: is_native tag mismatch"));
            }
            if p[W_IS_TOKEN2022] != u64::from(src_cur.is_t22) || p[W_IS_SELF] != u64::from(is_self) {
                return Err(format!("partial-zk step {idx}: isToken2022/isSelf mode bit mismatch"));
            }
            if p[W_SRC_BAL_PRE] != src_cur.balance
                || p[W_SRC_DEL_AMT_PRE] != src_cur.delegated_amount
                || p[W_SRC_LAMP_PRE] != src_cur.lamports
                || p[W_DST_BAL_PRE] != dst_cur.balance
                || p[W_DST_WITHHELD_PRE] != dst_cur.withheld_amount
                || p[W_DST_LAMP_PRE] != dst_cur.lamports
            {
                return Err(format!("partial-zk step {idx}: pre-balance/lamport/withheld chain mismatch"));
            }

            let mint_pk = unpack_pubkey_words(&p[W_MINT_KEY..W_MINT_KEY + 4]);
            let auth_pk = unpack_pubkey_words(&p[W_AUTH..W_AUTH + 4]);
            let keys = StepKeys {
                program: &src_cur.program,
                src: &src_cur.pubkey,
                dst: &dst_cur.pubkey,
                mint: &mint_pk,
                auth: &auth_pk,
            };
            let tx = verify_step_authority(st, step, &keys)
                .map_err(|e| format!("partial-zk step {idx} signer/instruction check refused: {e}"))?;
            let at = if step.is_pair() { (true, si, 0) } else { (false, tx, step.instruction_idx) };
            if prev.is_some_and(|p| at <= p) {
                return Err(format!("partial-zk step {idx} is out of order or repeated"));
            }
            prev = Some(at);

            // Advance running account states to post-step values
            running[si].balance = p[W_SRC_BAL_POST];
            running[si].delegated_amount = p[W_SRC_DEL_AMT_POST];
            if p[W_USE_DELEGATE] == 1 && !is_self && p[W_SRC_DEL_AMT_POST] == 0 {
                running[si].delegate_tag = 0;
            }
            running[si].lamports = p[W_SRC_LAMP_POST];
            running[si].touched_by_step = true;
            if is_self {
                running[si].withheld_amount = p[W_DST_WITHHELD_POST];
                stats.self_transfers += 1;
            } else {
                running[di].balance = p[W_DST_BAL_POST];
                running[di].withheld_amount = p[W_DST_WITHHELD_POST];
                running[di].lamports = p[W_DST_LAMP_POST];
                running[di].touched_by_step = true;
            }
            if step.is_pair() {
                running[si].paired = true;
                running[di].paired = true;
                stats.balance_pairs += 1;
            } else {
                stats.covered_transfers += 1;
            }
            if src_cur.is_t22 {
                stats.token2022_transfers += 1;
            } else {
                stats.spl_transfers += 1;
            }
            if p[W_FEE_AMT] > 0 {
                stats.fee_withholding_transfers += 1;
            }
        }

        // 4. Every account ends at its image after the slot.
        for (i, (r, want)) in running.iter().zip(&target_post).enumerate() {
            if !r.touched_by_step {
                return Err(format!("partial-zk opened account {i} unused by any transfer step"));
            }
            let got = (r.balance, r.delegate_tag, r.delegated_amount, r.withheld_amount, r.lamports);
            if got != *want {
                return Err(format!("partial-zk account {i} final chained state {got:?} != the image after the slot {want:?}"));
            }
        }

        // 5. Every step's words satisfy the Lean rows.
        let profile = zk_profile_for_bank_target(L::BANK);
        verify_batched_conservation_zk(&self.steps, &bank.commitment, profile, &self.conservation_zk)
            .map_err(|e| format!("partial-zk Lean circuit proof refused: {e}"))?;

        Ok(stats)
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Writer::new();
        w.tag(PARTIAL_TAG);
        w.count(self.accounts.len());
        for a in &self.accounts {
            w.count(a.old_pack_word);
            w.count(a.after_index);
            a.pre.write_to(&mut w);
            a.post.write_to(&mut w);
        }
        w.count(self.steps.len());
        for s in &self.steps {
            w.count(s.src_account_idx as usize);
            w.count(s.dst_account_idx as usize);
            w.count(s.statement_sig_idx as usize);
            w.count(s.instruction_idx as usize);
            for &pw in &s.ports {
                w.part(&pw.to_le_bytes());
            }
        }
        let bob = self.bank_opening.to_bytes();
        w.count(bob.len());
        w.part(&bob);

        self.conservation_zk
            .word_proof
            .write_with(&mut w, &self.conservation_zk.word_proof.inner().to_bytes());
        self.conservation_zk
            .wiring_proof
            .write_with(&mut w, &self.conservation_zk.wiring_proof.inner().to_bytes());
        let zob = self.conservation_zk.opening.to_bytes();
        w.count(zob.len());
        w.part(&zob);
        w.finish()
    }

    pub fn from_bytes(bytes: &[u8]) -> Result<Self, String> {
        let mut r = Reader::new(bytes);
        r.tag(PARTIAL_TAG).ok_or("partial-zk: not PARTZK01")?;
        let n_acc = r
            .count_within(65535, 32)
            .ok_or("partial-zk: account count out of bounds")?;
        let mut accounts = Vec::with_capacity(n_acc);
        for _ in 0..n_acc {
            let old_pack_word = r.count().ok_or("partial-zk: missing old_pack_word")?;
            let after_index = r.count().ok_or("partial-zk: missing after_index")?;
            let pre = AccountInfoSnapshot::read_from(&mut r)?;
            let post = AccountInfoSnapshot::read_from(&mut r)?;
            accounts.push(OpenedTokenAccount {
                old_pack_word,
                after_index,
                pre,
                post,
            });
        }
        let n_steps = r
            .count_within(65535, STEP_PORT_WORDS * 8)
            .ok_or("partial-zk: step count out of bounds")?;
        let mut steps = Vec::with_capacity(n_steps);
        for _ in 0..n_steps {
            let src_account_idx = u16::try_from(r.count().ok_or("partial-zk: missing src_idx")?)
                .map_err(|_| "partial-zk: src_idx overflow")?;
            let dst_account_idx = u16::try_from(r.count().ok_or("partial-zk: missing dst_idx")?)
                .map_err(|_| "partial-zk: dst_idx overflow")?;
            let statement_sig_idx = u32::try_from(r.count().ok_or("partial-zk: missing sig_idx")?)
                .map_err(|_| "partial-zk: sig_idx overflow")?;
            let instruction_idx = u16::try_from(r.count().ok_or("partial-zk: missing ix_idx")?)
                .map_err(|_| "partial-zk: ix_idx overflow")?;
            let mut ports = [0u64; STEP_PORT_WORDS];
            for slot in &mut ports {
                let b = r.part(8).ok_or("partial-zk: truncated ports")?;
                *slot = u64::from_le_bytes(b.try_into().unwrap());
            }
            steps.push(CoveredTransferStep {
                src_account_idx,
                dst_account_idx,
                statement_sig_idx,
                instruction_idx,
                ports,
            });
        }
        let bolen = r
            .count_within(usize::MAX, 1)
            .ok_or("partial-zk: bank_opening len overflow")?;
        let bob = r.part(bolen).ok_or("partial-zk: truncated bank_opening")?;
        let bank_opening = BankWordOpeningProof::from_bytes(bob)?;

        let word_proof = HiddenProof::read_with(&mut r, WordAndProof::from_bytes)
            .ok_or("partial-zk: invalid hidden WordAndProof")?;
        let wiring_proof = HiddenProof::read_with(&mut r, WiringProof::from_bytes)
            .ok_or("partial-zk: invalid hidden WiringProof")?;
        let zolen = r
            .count_within(usize::MAX, 1)
            .ok_or("partial-zk: zk opening len overflow")?;
        let zob = r.part(zolen).ok_or("partial-zk: truncated zk opening")?;
        r.finish().ok_or("partial-zk: trailing bytes")?;
        let opening =
            ZkSlabOpening::from_bytes(zob).ok_or("partial-zk: invalid ZkSlabOpening")?;

        Ok(Self {
            accounts,
            steps,
            bank_opening,
            conservation_zk: BatchedConservationZkProof {
                word_proof,
                wiring_proof,
                opening,
            },
        })
    }
}

// --- Real Mainnet Slot `SBNK` v2 + `SVMWIRE1` Canonical Transfer Extractor ---

/// Parse an `SBNK` v2 binary bank change export (`SolanaLift.Consensus.Bank.ofReplay`, or
/// Emberdancer's `fd_zk_sidecar` `block-<slot>.bank`) into sorted `(pubkey, old_opt, new_opt)`.
pub fn parse_sbnk_v2_changes(
    sbnk: &[u8],
) -> Result<Vec<([u8; 32], Option<AccountInfoSnapshot>, Option<AccountInfoSnapshot>)>, String> {
    if sbnk.get(..4) != Some(b"SBNK") {
        return Err("not an SBNK file".into());
    }
    let ver = u32::from_le_bytes(sbnk.get(4..8).ok_or("SBNK header")?.try_into().unwrap());
    if ver != 2 {
        return Err(format!("unsupported SBNK version {ver}"));
    }
    // Header: 8 + 3*8 + 4*32 + 8 + 2*2048 = 4264 bytes, then u64 count.
    let mut at = 8 + 24 + 128 + 8 + 4096;
    let count = u64::from_le_bytes(
        sbnk.get(at..at + 8)
            .ok_or("SBNK missing count")?
            .try_into()
            .unwrap(),
    ) as usize;
    at += 8;

    let read_side = |at: &mut usize, pubkey: [u8; 32]| -> Result<Option<AccountInfoSnapshot>, String> {
        let tag = *sbnk.get(*at).ok_or("SBNK side truncated")?;
        *at += 1;
        if tag == 0 {
            return Ok(None);
        }
        if tag != 1 {
            return Err(format!("SBNK unknown side tag {tag}"));
        }
        let lamports = u64::from_le_bytes(sbnk.get(*at..*at + 8).ok_or("SBNK lamports")?.try_into().unwrap());
        *at += 8;
        let owner: [u8; 32] = sbnk.get(*at..*at + 32).ok_or("SBNK owner")?.try_into().unwrap();
        *at += 32;
        let executable = *sbnk.get(*at).ok_or("SBNK exec")? != 0;
        *at += 1;
        let dlen = u64::from_le_bytes(sbnk.get(*at..*at + 8).ok_or("SBNK dlen")?.try_into().unwrap()) as usize;
        *at += 8;
        let data = sbnk.get(*at..*at + dlen).ok_or("SBNK data truncated")?.to_vec();
        *at += dlen;
        Ok(Some(AccountInfoSnapshot {
            pubkey,
            lamports,
            owner,
            executable,
            data,
        }))
    };

    let mut out = Vec::with_capacity(count.min(65536));
    for _ in 0..count {
        let pubkey: [u8; 32] = sbnk.get(at..at + 32).ok_or("SBNK key")?.try_into().unwrap();
        at += 32;
        let old = read_side(&mut at, pubkey)?;
        let new = read_side(&mut at, pubkey)?;
        out.push((pubkey, old, new));
    }
    if at != sbnk.len() {
        return Err("SBNK trailing bytes".into());
    }
    out.sort_by_key(|(k, _, _)| *k);
    Ok(out)
}

/// The accounts and steps a slot's section can cover, from its transactions (`SVMWIRE1`), its
/// account changes (`SBNK` v2) and the bank step's words: the signed transfers among accounts whose
/// whole change they explain, then balance pairs among the accounts left, a source with exactly
/// one destination of the same mint credited by its debit.
pub fn extract_slot_partial_conservation(
    wire: &[u8],
    sbnk: &[u8],
    bank_circuit: &LoadedSlabCircuit,
    bank_witness: &[u64],
) -> Result<(Vec<OpenedTokenAccount>, Vec<CoveredTransferStep>), String> {
    let bundle = pinned_partial_conservation_bundle()?;
    let structure = BankOpenStructure::from_circuit(bank_circuit)?;
    let changes = parse_sbnk_v2_changes(sbnk)?;

    // Map each live modified account in `BankOpen` to `(old_pack_word, after_index, pre, post)`
    // by matching its `blake3_root_pack13` in `bank_witness`!
    let mut old_by_pack: BTreeMap<[u64; BLAKE3_PACK_WORDS], Vec<usize>> = BTreeMap::new();
    for &orb in &structure.old_pack_bases {
        if let Some(slice) = bank_witness.get(orb..orb + BLAKE3_PACK_WORDS) {
            let arr: [u64; BLAKE3_PACK_WORDS] = slice.try_into().unwrap();
            old_by_pack.entry(arr).or_default().push(orb);
        }
    }

    let mut after_idx_by_key: BTreeMap<[u8; 32], usize> = BTreeMap::new();
    for j in 0..structure.after_count {
        let arec = structure.after_base + super::account_proof::BANK_RECORD_WORDS * j;
        let mut pk = [0u8; 32];
        for i in 0..32 {
            pk[i] = bank_witness[arec + i] as u8;
        }
        after_idx_by_key.insert(pk, j);
    }

    let mut token_candidates: BTreeMap<
        [u8; 32],
        (usize, usize, AccountInfoSnapshot, AccountInfoSnapshot, DecodedTokenAccount, DecodedTokenAccount),
    > = BTreeMap::new();

    for (pk, old_opt, new_opt) in &changes {
        let (Some(pre), Some(post)) = (old_opt, new_opt) else { continue };
        let (Ok(pre_d), Ok(post_d)) = (DecodedTokenAccount::decode(pre), DecodedTokenAccount::decode(post)) else {
            continue;
        };
        if pre_d.state != 1 || post_d.state != 1 {
            continue;
        }
        if DecodedTokenAccount::check_frame_preserved(pre, post, &pre_d, &post_d).is_err() {
            continue;
        }
        let Some(&after_index) = after_idx_by_key.get(pk) else { continue };
        let pre_pack = blake3_root_pack13(&pre.simd0215_image());
        let Some(orbs) = old_by_pack.get_mut(&pre_pack) else { continue };
        let Some(old_pack_word) = orbs.pop() else { continue };
        token_candidates.insert(*pk, (old_pack_word, after_index, pre.clone(), post.clone(), pre_d, post_d));
    }

    // Walk transactions in block order, tracking signature offsets matching `Statement::items`.
    let sig_items = dsig_sidecar::ed25519::wire_signatures(wire)
        .ok_or("SVMWIRE1 decode failed during partial-zk extraction")?;
    let txs = super::wire_transactions(wire)?;

    #[derive(Clone)]
    struct RawCandidateIx {
        sig_base_idx: usize,
        auth_in_tx: usize,
        ix_idx: u16,
        is_t22: bool,
        is_checked: bool,
        src_pk: [u8; 32],
        dst_pk: [u8; 32],
        mint_pk: [u8; 32],
        auth_pk: [u8; 32],
        gross: u64,
        ix_dec: u8,
    }

    let mut raw_ixs = Vec::new();
    // The first signature of a signer on a message naming an account: a balance pair's authority.
    let mut cpi_signer_touches: BTreeMap<([u8; 32], [u8; 32]), usize> = BTreeMap::new();
    let mut sig_cursor = 0usize;
    for tx_bytes in txs {
        // Count signatures in this transaction to advance `sig_cursor` identically to `Statement::items`.
        let (nsig, msg_bytes) = if tx_bytes[0] == 0x81 {
            let n = tx_bytes[1] as usize;
            let m = tx_bytes.len() - 64 * n;
            (n, &tx_bytes[..m])
        } else {
            let mut at = 0usize;
            let n = read_short_vec(tx_bytes, &mut at)?;
            let m = at + 64 * n;
            (n, &tx_bytes[m..])
        };
        let tx_sig_base = sig_cursor;
        sig_cursor += nsig;

        let Ok(parsed) = parse_solana_message(msg_bytes) else { continue };
        if !parsed.instructions.is_empty() {
            let n_req = parsed.num_required_signatures.min(nsig).min(parsed.static_keys.len());
            for s_i in 0..n_req {
                let auth_pk = parsed.static_keys[s_i];
                if sig_items.get(tx_sig_base + s_i).map(|x| x.0) == Some(auth_pk) {
                    for &acct_pk in &parsed.static_keys {
                        if token_candidates.contains_key(&acct_pk) {
                            cpi_signer_touches
                                .entry((auth_pk, acct_pk))
                                .or_insert(tx_sig_base + s_i);
                        }
                    }
                }
            }
        }
        for (ix_idx, ix) in parsed.instructions.iter().enumerate() {
            let Some(&prog_pk) = parsed.static_keys.get(ix.program_idx as usize) else { continue };
            let is_t22 = if prog_pk == SPL_TOKEN_PROGRAM_ID {
                false
            } else if prog_pk == TOKEN_2022_PROGRAM_ID {
                true
            } else {
                continue;
            };

            let (is_checked, gross, ix_dec, src_i, mint_opt, dst_i, auth_i) =
                if ix.data.len() == 9 && ix.data[0] == 3 && ix.accounts.len() >= 3 {
                    let amt = u64::from_le_bytes(ix.data[1..9].try_into().unwrap());
                    (
                        false,
                        amt,
                        0u8,
                        ix.accounts[0] as usize,
                        None,
                        ix.accounts[1] as usize,
                        ix.accounts[2] as usize,
                    )
                } else if ix.data.len() == 10 && ix.data[0] == 12 && ix.accounts.len() >= 4 {
                    let amt = u64::from_le_bytes(ix.data[1..9].try_into().unwrap());
                    (
                        true,
                        amt,
                        ix.data[9],
                        ix.accounts[0] as usize,
                        Some(ix.accounts[1] as usize),
                        ix.accounts[2] as usize,
                        ix.accounts[3] as usize,
                    )
                } else {
                    continue;
                };

            if auth_i >= parsed.num_required_signatures || auth_i >= nsig {
                continue;
            }
            let (Some(&src_pk), Some(&dst_pk)) = (
                parsed.static_keys.get(src_i),
                parsed.static_keys.get(dst_i),
            ) else {
                continue;
            };
            let auth_pk = parsed.static_keys[auth_i];
            if sig_items.get(tx_sig_base + auth_i).map(|x| x.0) != Some(auth_pk) {
                continue;
            }
            let Some(src_cand) = token_candidates.get(&src_pk) else { continue };
            let Some(dst_cand) = token_candidates.get(&dst_pk) else { continue };
            if src_cand.4.is_token_2022 != is_t22 || dst_cand.4.is_token_2022 != is_t22 {
                continue;
            }
            if src_cand.4.mint != dst_cand.4.mint {
                continue;
            }
            let mint_pk = match mint_opt {
                Some(mi) => {
                    let Some(&mpk) = parsed.static_keys.get(mi) else { continue };
                    if mpk != src_cand.4.mint {
                        continue;
                    }
                    mpk
                }
                None => src_cand.4.mint,
            };

            raw_ixs.push(RawCandidateIx {
                sig_base_idx: tx_sig_base,
                auth_in_tx: auth_i,
                ix_idx: ix_idx as u16,
                is_t22,
                is_checked,
                src_pk,
                dst_pk,
                mint_pk,
                auth_pk,
                gross,
                ix_dec,
            });
        }
    }

    // Group and filter to accounts whose full slot balance/withheld/lamport transition is
    // 100% closed by the extracted transfer instructions (iteratively pruning any component
    // whose endpoint also underwent an uncovered CPI / MintTo / Burn / SyncNative).
    let mut active: Vec<bool> = vec![true; raw_ixs.len()];
    loop {
        let mut sim_state: BTreeMap<[u8; 32], (u64, u64, u64, u64)> = BTreeMap::new();
        let mut touched_keys: BTreeSet<[u8; 32]> = BTreeSet::new();
        let mut bad_ixs: Vec<usize> = Vec::new();

        // Count how many active instructions credit each destination (needed to split withheld fee)
        let mut dst_credit_count: BTreeMap<[u8; 32], usize> = BTreeMap::new();
        for (k, ix) in raw_ixs.iter().enumerate() {
            if active[k] && ix.src_pk != ix.dst_pk {
                *dst_credit_count.entry(ix.dst_pk).or_default() += 1;
            }
        }

        for (k, ix) in raw_ixs.iter().enumerate() {
            if !active[k] {
                continue;
            }
            let src_entry = &token_candidates[&ix.src_pk];
            let dst_entry = &token_candidates[&ix.dst_pk];
            sim_state
                .entry(ix.src_pk)
                .or_insert((src_entry.4.balance, src_entry.4.delegated_amount, src_entry.4.withheld_amount, src_entry.2.lamports));
            sim_state
                .entry(ix.dst_pk)
                .or_insert((dst_entry.4.balance, dst_entry.4.delegated_amount, dst_entry.4.withheld_amount, dst_entry.2.lamports));

            let use_delegate = if ix.auth_pk == src_entry.4.owner {
                false
            } else if src_entry.4.delegate_tag == 1 && ix.auth_pk == src_entry.4.delegate {
                true
            } else {
                bad_ixs.push(k);
                continue;
            };

            let is_self = ix.src_pk == ix.dst_pk;
            let (s_bal, s_del, _, s_lamp) = sim_state[&ix.src_pk];
            if s_bal < ix.gross || (use_delegate && (ix.gross == 0 || s_del < ix.gross)) {
                bad_ixs.push(k);
                continue;
            }

            // Compute fee on Token-2022 TransferFeeAmount accounts
            let total_wh_delta = dst_entry
                .5
                .withheld_amount
                .saturating_sub(dst_entry.4.withheld_amount);
            let fee = if !ix.is_t22 || is_self || total_wh_delta == 0 {
                0u64
            } else if dst_credit_count.get(&ix.dst_pk).copied().unwrap_or(0) == 1 {
                total_wh_delta
            } else {
                // Multi-credit fee-withholding destination: conservative skip if ambiguous
                bad_ixs.push(k);
                continue;
            };
            if fee > ix.gross || (src_entry.4.is_native_tag == 1 && (ix.is_t22 || fee > 0 || s_lamp <= ix.gross)) {
                bad_ixs.push(k);
                continue;
            }
            let net = ix.gross - fee;
            let is_nat = src_entry.4.is_native_tag == 1;

            if !is_self {
                if let Some(st_src) = sim_state.get_mut(&ix.src_pk) {
                    st_src.0 -= ix.gross;
                    if use_delegate {
                        st_src.1 -= ix.gross;
                    }
                    if is_nat {
                        st_src.3 -= ix.gross;
                    }
                }
                if let Some(st_dst) = sim_state.get_mut(&ix.dst_pk) {
                    let Some(nb) = st_dst.0.checked_add(net) else { bad_ixs.push(k); continue; };
                    let Some(nw) = st_dst.2.checked_add(fee) else { bad_ixs.push(k); continue; };
                    let nl = if is_nat {
                        let Some(l) = st_dst.3.checked_add(net) else { bad_ixs.push(k); continue; };
                        l
                    } else {
                        st_dst.3
                    };
                    st_dst.0 = nb;
                    st_dst.2 = nw;
                    st_dst.3 = nl;
                }
            }
            touched_keys.insert(ix.src_pk);
            touched_keys.insert(ix.dst_pk);
        }

        let mut bad_keys: BTreeSet<[u8; 32]> = BTreeSet::new();
        for pk in &touched_keys {
            let cand = &token_candidates[pk];
            let got = sim_state[pk];
            let want = (cand.5.balance, cand.5.delegated_amount, cand.5.withheld_amount, cand.3.lamports);
            let tag = delegate_tag_after(cand.4.delegate_tag, cand.4.delegated_amount, got.1);
            if got != want || tag != cand.5.delegate_tag {
                bad_keys.insert(*pk);
            }
        }

        let mut changed = false;
        for idx in bad_ixs {
            if active[idx] {
                active[idx] = false;
                changed = true;
            }
        }
        if !bad_keys.is_empty() {
            for (k, ix) in raw_ixs.iter().enumerate() {
                if active[k] && (bad_keys.contains(&ix.src_pk) || bad_keys.contains(&ix.dst_pk)) {
                    active[k] = false;
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }

    // Build final sorted `OpenedTokenAccount` list and `CoveredTransferStep` port vectors.
    let mut final_keys: BTreeSet<[u8; 32]> = BTreeSet::new();
    for (k, ix) in raw_ixs.iter().enumerate() {
        if active[k] {
            final_keys.insert(ix.src_pk);
            final_keys.insert(ix.dst_pk);
        }
    }

    // Balance pairs among the accounts no signed transfer touches, in the order of their sources.
    #[derive(Clone)]
    struct CpiPairStep {
        sig_idx: u32,
        src_pk: [u8; 32],
        dst_pk: [u8; 32],
        auth_pk: [u8; 32],
        use_delegate: bool,
        gross: u64,
        net: u64,
        fee: u64,
    }
    let mut cpi_steps: Vec<CpiPairStep> = Vec::new();
    {
        let mut avail_dsts: Vec<[u8; 32]> = token_candidates
            .iter()
            .filter_map(|(&pk, c)| {
                if final_keys.contains(&pk) {
                    return None;
                }
                // Credited destination: balance strictly increased (or withheld increased), delegated unchanged
                let net = c.5.balance.checked_sub(c.4.balance)?;
                let fee = c.5.withheld_amount.checked_sub(c.4.withheld_amount)?;
                if net == 0 && fee == 0 {
                    return None;
                }
                if !c.4.is_token_2022 && fee != 0 {
                    return None;
                }
                if c.5.delegated_amount != c.4.delegated_amount || c.5.delegate_tag != c.4.delegate_tag {
                    return None;
                }
                let want_lamp = if c.4.is_native_tag == 1 {
                    if c.4.is_token_2022 || fee != 0 {
                        return None;
                    }
                    c.2.lamports.checked_add(net)?
                } else {
                    c.2.lamports
                };
                if c.3.lamports != want_lamp {
                    return None;
                }
                Some(pk)
            })
            .collect();

        let mut used_dst: BTreeSet<[u8; 32]> = BTreeSet::new();
        for (&src_pk, sc) in &token_candidates {
            if final_keys.contains(&src_pk) || used_dst.contains(&src_pk) {
                continue;
            }
            let Some(gross) = sc.4.balance.checked_sub(sc.5.balance) else { continue };
            if gross == 0
                || sc.5.withheld_amount != sc.4.withheld_amount
                || sc.5.delegate_tag != delegate_tag_after(sc.4.delegate_tag, sc.4.delegated_amount, sc.5.delegated_amount)
            {
                continue;
            }
            let want_src_lamp = if sc.4.is_native_tag == 1 {
                if sc.4.is_token_2022 || sc.2.lamports <= gross {
                    continue;
                }
                sc.2.lamports - gross
            } else {
                sc.2.lamports
            };
            if sc.3.lamports != want_src_lamp {
                continue;
            }
            let (auth_pk, use_delegate, sig_idx) = if sc.5.delegated_amount == sc.4.delegated_amount {
                let Some(&si) = cpi_signer_touches.get(&(sc.4.owner, src_pk)) else { continue };
                (sc.4.owner, false, si as u32)
            } else if sc.4.delegate_tag == 1
                && sc.4.delegated_amount.checked_sub(sc.5.delegated_amount) == Some(gross)
            {
                let Some(&si) = cpi_signer_touches.get(&(sc.4.delegate, src_pk)) else { continue };
                (sc.4.delegate, true, si as u32)
            } else {
                continue;
            };

            // Find unique matching credited destination in the same program & mint with `net + fee == gross`.
            let matches: Vec<[u8; 32]> = avail_dsts
                .iter()
                .copied()
                .filter(|&dpk| {
                    if dpk == src_pk || used_dst.contains(&dpk) || final_keys.contains(&dpk) {
                        return false;
                    }
                    let dc = &token_candidates[&dpk];
                    if dc.4.is_token_2022 != sc.4.is_token_2022
                        || dc.4.mint != sc.4.mint
                        || dc.4.is_native_tag != sc.4.is_native_tag
                    {
                        return false;
                    }
                    let net = dc.5.balance - dc.4.balance;
                    let fee = dc.5.withheld_amount - dc.4.withheld_amount;
                    net.checked_add(fee) == Some(gross)
                })
                .collect();
            if matches.len() == 1 {
                let dst_pk = matches[0];
                let dc = &token_candidates[&dst_pk];
                let net = dc.5.balance - dc.4.balance;
                let fee = dc.5.withheld_amount - dc.4.withheld_amount;
                used_dst.insert(dst_pk);
                final_keys.insert(src_pk);
                final_keys.insert(dst_pk);
                cpi_steps.push(CpiPairStep {
                    sig_idx,
                    src_pk,
                    dst_pk,
                    auth_pk,
                    use_delegate,
                    gross,
                    net,
                    fee,
                });
            }
        }
        avail_dsts.clear();
    }

    let mut key_to_idx: BTreeMap<[u8; 32], u16> = BTreeMap::new();
    let mut accounts = Vec::with_capacity(final_keys.len());
    for (idx, pk) in final_keys.iter().enumerate() {
        let cand = &token_candidates[pk];
        key_to_idx.insert(*pk, idx as u16);
        accounts.push(OpenedTokenAccount {
            old_pack_word: cand.0,
            after_index: cand.1,
            pre: cand.2.clone(),
            post: cand.3.clone(),
        });
    }

    let mut run_map: BTreeMap<[u8; 32], (u64, u64, u64, u64)> = final_keys
        .iter()
        .map(|pk| {
            let c = &token_candidates[pk];
            (*pk, (c.4.balance, c.4.delegated_amount, c.4.withheld_amount, c.2.lamports))
        })
        .collect();

    let mut steps = Vec::new();
    for (k, ix) in raw_ixs.iter().enumerate() {
        if !active[k] {
            continue;
        }
        let src_c = &token_candidates[&ix.src_pk];
        let dst_c = &token_candidates[&ix.dst_pk];
        let is_self = ix.src_pk == ix.dst_pk;
        let use_delegate = ix.auth_pk != src_c.4.owner;
        let is_nat = src_c.4.is_native_tag == 1;
        let fee = if !ix.is_t22 || is_self {
            0u64
        } else {
            dst_c.5.withheld_amount - dst_c.4.withheld_amount
        };
        let net = ix.gross - fee;

        let (src_bal_pre, src_del_pre, _, src_lamp_pre) = run_map[&ix.src_pk];
        let (dst_bal_pre, _, dst_wh_pre, dst_lamp_pre) = run_map[&ix.dst_pk];

        let (src_bal_post, src_del_post, dst_bal_post, dst_wh_post, src_lamp_post, dst_lamp_post) =
            if is_self {
                (src_bal_pre, src_del_pre, dst_bal_pre, dst_wh_pre, src_lamp_pre, dst_lamp_pre)
            } else {
                (
                    src_bal_pre - ix.gross,
                    if use_delegate { src_del_pre - ix.gross } else { src_del_pre },
                    dst_bal_pre + net,
                    dst_wh_pre + fee,
                    if is_nat { src_lamp_pre - ix.gross } else { src_lamp_pre },
                    if is_nat { dst_lamp_pre + net } else { dst_lamp_pre },
                )
            };

        let mut ports = [0u64; STEP_PORT_WORDS];
        ports[W_SRC_KEY..W_SRC_KEY + 4].copy_from_slice(&pack_pubkey_words(&ix.src_pk));
        ports[W_DST_KEY..W_DST_KEY + 4].copy_from_slice(&pack_pubkey_words(&ix.dst_pk));
        ports[W_SRC_MINT..W_SRC_MINT + 4].copy_from_slice(&pack_pubkey_words(&src_c.4.mint));
        ports[W_SRC_OWNER..W_SRC_OWNER + 4].copy_from_slice(&pack_pubkey_words(&src_c.4.owner));
        ports[W_SRC_BAL_PRE] = src_bal_pre;
        ports[W_SRC_DEL_TAG] =
            delegate_tag_after(src_c.4.delegate_tag, src_c.4.delegated_amount, src_del_pre) as u64;
        ports[W_SRC_DEL..W_SRC_DEL + 4].copy_from_slice(&pack_pubkey_words(&src_c.4.delegate));
        ports[W_SRC_STATE] = src_c.4.state as u64;
        ports[W_SRC_DEL_AMT_PRE] = src_del_pre;
        ports[W_SRC_PROG..W_SRC_PROG + 4].copy_from_slice(&pack_pubkey_words(&src_c.2.owner));
        ports[W_SRC_LAMP_PRE] = src_lamp_pre;

        ports[W_DST_MINT..W_DST_MINT + 4].copy_from_slice(&pack_pubkey_words(&dst_c.4.mint));
        ports[W_DST_BAL_PRE] = dst_bal_pre;
        ports[W_DST_STATE] = dst_c.4.state as u64;
        ports[W_DST_WITHHELD_PRE] = dst_wh_pre;
        ports[W_DST_PROG..W_DST_PROG + 4].copy_from_slice(&pack_pubkey_words(&dst_c.2.owner));
        ports[W_DST_LAMP_PRE] = dst_lamp_pre;

        ports[W_MINT_KEY..W_MINT_KEY + 4].copy_from_slice(&pack_pubkey_words(&ix.mint_pk));
        ports[W_MINT_DEC] = ix.ix_dec as u64;
        ports[W_IX_DEC] = ix.ix_dec as u64;
        ports[W_IS_CHECKED] = u64::from(ix.is_checked);
        ports[W_IS_TOKEN2022] = u64::from(ix.is_t22);
        ports[W_USE_DELEGATE] = u64::from(use_delegate);
        ports[W_IS_NATIVE] = u64::from(is_nat);
        ports[W_IS_SELF] = u64::from(is_self);
        ports[W_AUTH..W_AUTH + 4].copy_from_slice(&pack_pubkey_words(&ix.auth_pk));
        ports[W_GROSS_AMT] = ix.gross;
        ports[W_NET_AMT] = net;
        ports[W_FEE_AMT] = fee;
        ports[W_SRC_BAL_POST] = src_bal_post;
        ports[W_SRC_DEL_AMT_POST] = src_del_post;
        ports[W_DST_BAL_POST] = dst_bal_post;
        ports[W_DST_WITHHELD_POST] = dst_wh_post;
        ports[W_SRC_LAMP_POST] = src_lamp_post;
        ports[W_DST_LAMP_POST] = dst_lamp_post;

        // Confirm witness solves cleanly against the pinned Lean WPRG rows
        solve_partial_conservation_witness(bundle, &ports)?;

        if !is_self {
            if let Some(s) = run_map.get_mut(&ix.src_pk) {
                s.0 = src_bal_post;
                s.1 = src_del_post;
                s.3 = src_lamp_post;
            }
            if let Some(d) = run_map.get_mut(&ix.dst_pk) {
                d.0 = dst_bal_post;
                d.2 = dst_wh_post;
                d.3 = dst_lamp_post;
            }
        }

        steps.push(CoveredTransferStep {
            src_account_idx: key_to_idx[&ix.src_pk],
            dst_account_idx: key_to_idx[&ix.dst_pk],
            statement_sig_idx: (ix.sig_base_idx + ix.auth_in_tx) as u32,
            instruction_idx: ix.ix_idx,
            ports,
        });
    }

    for cs in cpi_steps {
        let src_c = &token_candidates[&cs.src_pk];
        let dst_c = &token_candidates[&cs.dst_pk];
        let is_nat = src_c.4.is_native_tag == 1;

        let mut ports = [0u64; STEP_PORT_WORDS];
        ports[W_SRC_KEY..W_SRC_KEY + 4].copy_from_slice(&pack_pubkey_words(&cs.src_pk));
        ports[W_DST_KEY..W_DST_KEY + 4].copy_from_slice(&pack_pubkey_words(&cs.dst_pk));
        ports[W_SRC_MINT..W_SRC_MINT + 4].copy_from_slice(&pack_pubkey_words(&src_c.4.mint));
        ports[W_SRC_OWNER..W_SRC_OWNER + 4].copy_from_slice(&pack_pubkey_words(&src_c.4.owner));
        ports[W_SRC_BAL_PRE] = src_c.4.balance;
        ports[W_SRC_DEL_TAG] = src_c.4.delegate_tag as u64;
        ports[W_SRC_DEL..W_SRC_DEL + 4].copy_from_slice(&pack_pubkey_words(&src_c.4.delegate));
        ports[W_SRC_STATE] = src_c.4.state as u64;
        ports[W_SRC_DEL_AMT_PRE] = src_c.4.delegated_amount;
        ports[W_SRC_PROG..W_SRC_PROG + 4].copy_from_slice(&pack_pubkey_words(&src_c.2.owner));
        ports[W_SRC_LAMP_PRE] = src_c.2.lamports;

        ports[W_DST_MINT..W_DST_MINT + 4].copy_from_slice(&pack_pubkey_words(&dst_c.4.mint));
        ports[W_DST_BAL_PRE] = dst_c.4.balance;
        ports[W_DST_STATE] = dst_c.4.state as u64;
        ports[W_DST_WITHHELD_PRE] = dst_c.4.withheld_amount;
        ports[W_DST_PROG..W_DST_PROG + 4].copy_from_slice(&pack_pubkey_words(&dst_c.2.owner));
        ports[W_DST_LAMP_PRE] = dst_c.2.lamports;

        ports[W_MINT_KEY..W_MINT_KEY + 4].copy_from_slice(&pack_pubkey_words(&src_c.4.mint));
        ports[W_MINT_DEC] = 0;
        ports[W_IX_DEC] = 0;
        ports[W_IS_CHECKED] = 0;
        ports[W_IS_TOKEN2022] = u64::from(src_c.4.is_token_2022);
        ports[W_USE_DELEGATE] = u64::from(cs.use_delegate);
        ports[W_IS_NATIVE] = u64::from(is_nat);
        ports[W_IS_SELF] = 0;
        ports[W_AUTH..W_AUTH + 4].copy_from_slice(&pack_pubkey_words(&cs.auth_pk));
        ports[W_GROSS_AMT] = cs.gross;
        ports[W_NET_AMT] = cs.net;
        ports[W_FEE_AMT] = cs.fee;
        ports[W_SRC_BAL_POST] = src_c.5.balance;
        ports[W_SRC_DEL_AMT_POST] = src_c.5.delegated_amount;
        ports[W_DST_BAL_POST] = dst_c.5.balance;
        ports[W_DST_WITHHELD_POST] = dst_c.5.withheld_amount;
        ports[W_SRC_LAMP_POST] = src_c.3.lamports;
        ports[W_DST_LAMP_POST] = dst_c.3.lamports;

        solve_partial_conservation_witness(bundle, &ports)?;

        steps.push(CoveredTransferStep {
            src_account_idx: key_to_idx[&cs.src_pk],
            dst_account_idx: key_to_idx[&cs.dst_pk],
            statement_sig_idx: cs.sig_idx,
            instruction_idx: PAIR_STEP,
            ports,
        });
    }

    Ok((accounts, steps))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sample_spl_ports(src: [u8; 32], dst: [u8; 32], mint: [u8; 32], auth: [u8; 32]) -> [u64; STEP_PORT_WORDS] {
        let is_self = src == dst;
        let mut p = [0u64; STEP_PORT_WORDS];
        p[W_SRC_KEY..W_SRC_KEY + 4].copy_from_slice(&pack_pubkey_words(&src));
        p[W_DST_KEY..W_DST_KEY + 4].copy_from_slice(&pack_pubkey_words(&dst));
        p[W_SRC_MINT..W_SRC_MINT + 4].copy_from_slice(&pack_pubkey_words(&mint));
        p[W_SRC_OWNER..W_SRC_OWNER + 4].copy_from_slice(&pack_pubkey_words(&auth));
        p[W_SRC_BAL_PRE] = 1_000_000;
        p[W_SRC_DEL_TAG] = 0;
        p[W_SRC_STATE] = 1;
        p[W_SRC_PROG..W_SRC_PROG + 4].copy_from_slice(&pack_pubkey_words(&SPL_TOKEN_PROGRAM_ID));
        p[W_SRC_LAMP_PRE] = 2_039_280;
        p[W_DST_MINT..W_DST_MINT + 4].copy_from_slice(&pack_pubkey_words(&mint));
        p[W_DST_BAL_PRE] = if is_self { 1_000_000 } else { 500_000 };
        p[W_DST_STATE] = 1;
        p[W_DST_PROG..W_DST_PROG + 4].copy_from_slice(&pack_pubkey_words(&SPL_TOKEN_PROGRAM_ID));
        p[W_DST_LAMP_PRE] = 2_039_280;
        p[W_MINT_KEY..W_MINT_KEY + 4].copy_from_slice(&pack_pubkey_words(&mint));
        p[W_MINT_DEC] = 6;
        p[W_IX_DEC] = 6;
        p[W_IS_CHECKED] = 1;
        p[W_IS_TOKEN2022] = 0;
        p[W_USE_DELEGATE] = 0;
        p[W_IS_NATIVE] = 0;
        p[W_IS_SELF] = u64::from(is_self);
        p[W_AUTH..W_AUTH + 4].copy_from_slice(&pack_pubkey_words(&auth));
        p[W_GROSS_AMT] = 250_000;
        p[W_NET_AMT] = 250_000;
        p[W_FEE_AMT] = 0;
        p[W_SRC_BAL_POST] = if is_self { 1_000_000 } else { 750_000 };
        p[W_DST_BAL_POST] = if is_self { 1_000_000 } else { 750_000 };
        p[W_SRC_LAMP_POST] = 2_039_280;
        p[W_DST_LAMP_POST] = 2_039_280;
        p
    }

    fn token2022_fee_ports() -> [u64; STEP_PORT_WORDS] {
        // A transfer of slot 482,658,250: 536,489,440 = 531,124,545 + 5,364,895.
        let mut p = sample_spl_ports([1u8; 32], [2u8; 32], [9u8; 32], [7u8; 32]);
        p[W_SRC_PROG..W_SRC_PROG + 4].copy_from_slice(&pack_pubkey_words(&TOKEN_2022_PROGRAM_ID));
        p[W_DST_PROG..W_DST_PROG + 4].copy_from_slice(&pack_pubkey_words(&TOKEN_2022_PROGRAM_ID));
        p[W_IS_TOKEN2022] = 1;
        p[W_SRC_BAL_PRE] = 4_892_238_600;
        p[W_DST_BAL_PRE] = 30_579_640_408;
        p[W_GROSS_AMT] = 536_489_440;
        p[W_NET_AMT] = 531_124_545;
        p[W_FEE_AMT] = 5_364_895;
        p[W_SRC_BAL_POST] = 4_355_749_160;
        p[W_DST_BAL_POST] = 31_110_764_953;
        p[W_DST_WITHHELD_POST] = 5_364_895;
        p
    }

    fn steps_of(ports: &[[u64; STEP_PORT_WORDS]]) -> Vec<CoveredTransferStep> {
        ports
            .iter()
            .map(|&ports| CoveredTransferStep {
                src_account_idx: 0,
                dst_account_idx: 1,
                statement_sig_idx: 0,
                instruction_idx: 0,
                ports,
            })
            .collect()
    }

    /// The rows hold of a transfer between two accounts, one from an account to itself and one with a
    /// withheld fee, whose circuit proof is received; each change to one of them breaks a row, so it
    /// has no witness (`partialConservationRows_complete`), and the proof is not one of the changed
    /// ports. That a prover which goes on from words breaking a row is refused is `dsig-slab`'s test of
    /// the two coprocessors (`false_table_outcomes` in `word_ops` and `wiring`).
    #[test]
    fn each_broken_rule_of_a_transfer_breaks_a_row() {
        let bundle = pinned_partial_conservation_bundle().unwrap();
        let spl = sample_spl_ports([1u8; 32], [2u8; 32], [9u8; 32], [7u8; 32]);
        let to_self = sample_spl_ports([5u8; 32], [5u8; 32], [9u8; 32], [7u8; 32]);
        let fee = token2022_fee_ports();
        let comm = BinCommitment { root: [0u8; 48] };
        let mut rng = XofRng::from_seed([0x77; 32]);
        let held = [spl, to_self, fee];
        let zk = prove_batched_conservation_zk(&steps_of(&held), &comm, BinZkProfile::Everyday80, &mut rng).unwrap();
        let receive = |ports: &[[u64; STEP_PORT_WORDS]]| {
            verify_batched_conservation_zk(&steps_of(ports), &comm, BinZkProfile::Everyday80, &zk)
        };
        receive(&held).unwrap();

        let broken: [(&str, [u64; STEP_PORT_WORDS], &[(usize, u64)]); 9] = [
            ("one unit more credited than debited", fee, &[(W_DST_BAL_POST, 31_110_764_954)]),
            ("one unit less debited", fee, &[(W_SRC_BAL_POST, 4_355_749_161)]),
            ("a fee not withheld", fee, &[(W_DST_WITHHELD_POST, 0)]),
            ("a fee on SPL Token", spl, &[(W_NET_AMT, 249_999), (W_FEE_AMT, 1), (W_DST_BAL_POST, 749_999), (W_DST_WITHHELD_POST, 1)]),
            ("another authority", spl, &[(W_AUTH, 1)]),
            ("another mint credited", spl, &[(W_DST_MINT, 1)]),
            ("other decimals", spl, &[(W_IX_DEC, 9)]),
            ("lamports moved without wrapped SOL", spl, &[(W_SRC_LAMP_POST, 2_039_279), (W_DST_LAMP_POST, 2_039_281)]),
            ("a transfer to itself of more than it holds", to_self, &[(W_GROSS_AMT, 1_000_001), (W_NET_AMT, 1_000_001)]),
        ];
        for (what, mut ports, edits) in broken {
            for &(at, v) in edits {
                assert_ne!(ports[at], v, "{what}");
                ports[at] = v;
            }
            assert!(solve_partial_conservation_witness(bundle, &ports).is_err(), "{what}");
            let at = held.iter().position(|h| h[..W_SRC_BAL_PRE] == ports[..W_SRC_BAL_PRE] && h[W_IS_TOKEN2022] == ports[W_IS_TOKEN2022]).unwrap();
            let mut changed = held;
            changed[at] = ports;
            let e = receive(&changed).expect_err(what);
            assert!(e.starts_with("conservation finish") || e.starts_with("conservation wiring verify"), "{what}: {e}");
        }
    }
}
