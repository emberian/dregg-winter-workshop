// SPDX-License-Identifier: AGPL-3.0-or-later
//! Solana legacy transaction planner (< 1,232 bytes), PDA/ATA derivation, cost estimator,
//! and incremental crank planner for withdrawing SOL, bridged SPL/Token-2022 tokens,
//! un-opened payment links, and private notes from a frozen Solana² vault.

use std::collections::BTreeMap;

use dsig_solana_wire::bridge_vault::{
    self as vault, EscapeStatementV3, V3AccountMeta as WireMeta,
};
use dsig_solana_wire::claim_run::dg;
use dsig_solana_wire::escape_item::{self as item, Account as Leaves, bridged as wire_bridged};
use dsig_solana_wire::keccak::{HostKeccak256, Keccak256Oracle};
use dsig_solana_wire::ledger_run;
use dsig_solana_wire::prover::ProvedSlab;
use dsig_solana_wire::wind_out::{self, ONE_TIME, SIGNER, UNMADE, Unmade};
use dsig_solana_wire::wire;
use ed25519_dalek::VerifyingKey;
use serde::{Deserialize, Serialize};
use sha2::{Digest as _, Sha256};

use crate::notes::{direct_key, note_key_at, note_key_of, pins_bytes};

#[path = "port.rs"]
pub mod port;
#[path = "cross_token.rs"]
pub mod cross_token;
#[path = "direct_buffer.rs"]
pub mod direct_buffer;
#[path = "direct_account.rs"]
mod direct_account;
pub use direct_account::{DirectPdasInput, direct_pdas, direct_vault};
#[path = "direct_note.rs"]
mod direct_note;
pub use direct_note::*;

pub type Address = [u8; 32];

pub const MAX_LEGACY_PACKET: usize = 1_232;
pub const SIGNATURE_FEE_LAMPORTS: u64 = 5_000;
/// Lamports per byte-year * 2 years on standard Solana rent schedule (`3480 * 2 * (128 + len)`).
pub const DEFAULT_RENT_PER_BYTE: u64 = 6_960;
pub const ACCOUNT_STORAGE_OVERHEAD: u64 = 128;

pub const SYSTEM_PROGRAM: Address = [0u8; 32];
pub const COMPUTE_BUDGET: Address = const_unbase58("ComputeBudget111111111111111111111111111111");
pub const ED25519_PROGRAM: Address = const_unbase58("Ed25519SigVerify111111111111111111111111111");
pub const TOKEN_PROGRAM: Address = const_unbase58("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA");
pub const TOKEN_2022_PROGRAM: Address = const_unbase58("TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb");
pub const ATA_PROGRAM: Address = const_unbase58("ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL");

const RUN_SEED: &[u8; 8] = b"SSQESRUN";
/// Byte offset of `nw 7` (note run stage: 1=pState, 2=pBlocks, 3=pWhole, 4=pWaits, 5=pPath) in `SSQESRUN`.
const NOTE_RUN_STAGE_OFF: usize = 448 + 8 * 7;
const NOTE_RUN_WHOLE: u64 = 3;
/// First u64 of a certified `escape_item` receipt (`EscapeItemBase.checked`).
const RECEIPT_CHECKED: u64 = 2;
const CLOSE_RUN_OP: u8 = 2;
const OPEN_NOTE_OP: u8 = 10;
const ITEMS_NOTE_OP: u8 = 11;
const CERTIFY_NOTE_OP: u8 = 12;
const OPEN_TOKEN_NOTE_OP: u8 = 34;

const ACCOUNT_INLINE: usize = 450;
const NOTE_INLINE: usize = 450;
const BUFFER_CHUNK: usize = 900;
const CONSENT_SHOWN_CHUNK: usize = 20;
const DIRECT_SHOWN: usize = 16;
const STAGE_CHUNK: usize = 900;
const CALL_UNITS: u32 = 400_000;
const WRITE_UNITS: u32 = 200_000;
const HEAVY_UNITS: u32 = 1_400_000;
/// The units that one call of the proof's check counts out for itself, under what a transaction may take.
const CRANK_COUNTED: u32 = 1_250_000;

pub fn rent_exempt_minimum(len: usize, rent_per_byte: u64) -> u64 {
    let per = if rent_per_byte == 0 { DEFAULT_RENT_PER_BYTE } else { rent_per_byte };
    (ACCOUNT_STORAGE_OVERHEAD + len as u64).saturating_mul(per)
}

pub fn base58_encode(b: &[u8]) -> String {
    const ALPHABET: &[u8; 58] = b"123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";
    let mut digits: Vec<u8> = Vec::new();
    for &x in b {
        let mut carry = x as u32;
        for d in &mut digits {
            carry += (*d as u32) << 8;
            *d = (carry % 58) as u8;
            carry /= 58;
        }
        while carry > 0 {
            digits.push((carry % 58) as u8);
            carry /= 58;
        }
    }
    let zeros = b.iter().take_while(|x| **x == 0).count();
    std::iter::repeat_n(b'1', zeros)
        .chain(digits.iter().rev().map(|d| ALPHABET[*d as usize]))
        .map(char::from)
        .collect()
}

pub fn base58_decode_32(s: &str) -> Result<Address, String> {
    let mut out = [0u8; 32];
    for c in s.bytes() {
        let mut carry = match c {
            b'1'..=b'9' => c - b'1',
            b'A'..=b'H' => c - b'A' + 9,
            b'J'..=b'N' => c - b'J' + 17,
            b'P'..=b'Z' => c - b'P' + 22,
            b'a'..=b'k' => c - b'a' + 33,
            b'm'..=b'z' => c - b'm' + 44,
            _ => return Err(format!("invalid base58 character in '{s}'")),
        } as u32;
        for byte in out.iter_mut().rev() {
            carry += (*byte as u32) * 58;
            *byte = (carry & 0xff) as u8;
            carry >>= 8;
        }
        if carry != 0 {
            return Err(format!("base58 address '{s}' overflows 32 bytes"));
        }
    }
    Ok(out)
}

const fn const_unbase58(s: &str) -> Address {
    let (s, mut out, mut i) = (s.as_bytes(), [0u8; 32], 0);
    while i < s.len() {
        let c = s[i];
        let mut carry = match c {
            b'1'..=b'9' => c - b'1',
            b'A'..=b'H' => c - b'A' + 9,
            b'J'..=b'N' => c - b'J' + 17,
            b'P'..=b'Z' => c - b'P' + 22,
            b'a'..=b'k' => c - b'a' + 33,
            b'm'..=b'z' => c - b'm' + 44,
            _ => panic!("not base58"),
        } as u32;
        let mut k = 32;
        while k > 0 {
            k -= 1;
            carry += out[k] as u32 * 58;
            out[k] = carry as u8;
            carry >>= 8;
        }
        i += 1;
    }
    out
}

/// Exact Solana `Pubkey::find_program_address`.
pub fn find_program_address(seeds: &[&[u8]], program_id: &Address) -> (Address, u8) {
    for bump in (0u8..=255).rev() {
        let mut h = Sha256::new();
        for s in seeds {
            h.update(s);
        }
        h.update([bump]);
        h.update(program_id);
        h.update(b"ProgramDerivedAddress");
        let cand: Address = h.finalize().into();
        if VerifyingKey::from_bytes(&cand).is_err() {
            return (cand, bump);
        }
    }
    panic!("no valid PDA bump")
}

pub fn ata_address(owner: &Address, mint: &Address, token_program: &Address) -> Address {
    find_program_address(&[owner, token_program, mint], &ATA_PROGRAM).0
}

pub fn reserve_address(bridge: &Address, vault: &Address, mint: &Address) -> Address {
    find_program_address(&[b"SSQRESRV", vault, mint], bridge).0
}

pub fn escape_nullifier_pda(bridge: &Address, vault: &Address, item_id: &Address) -> Address {
    find_program_address(&[b"SSQESCAP", vault, item_id], bridge).0
}

#[derive(Clone, Debug)]
pub struct Meta {
    pub pubkey: Address,
    pub is_signer: bool,
    pub is_writable: bool,
}

impl Meta {
    pub fn signer(pubkey: Address) -> Self {
        Self { pubkey, is_signer: true, is_writable: true }
    }
    pub fn rw(pubkey: Address) -> Self {
        Self { pubkey, is_signer: false, is_writable: true }
    }
    pub fn ro(pubkey: Address) -> Self {
        Self { pubkey, is_signer: false, is_writable: false }
    }
}

#[derive(Clone, Debug)]
pub struct Ix {
    pub program_id: Address,
    pub accounts: Vec<Meta>,
    pub data: Vec<u8>,
}

fn wire_metas(m: &[WireMeta]) -> Vec<Meta> {
    m.iter()
        .map(|a| Meta { pubkey: a.pubkey, is_signer: a.is_signer, is_writable: a.is_writable })
        .collect()
}

fn push_short_u16(out: &mut Vec<u8>, mut val: usize) {
    loop {
        let mut elem = (val & 0x7f) as u8;
        val >>= 7;
        if val == 0 {
            out.push(elem);
            break;
        }
        elem |= 0x80;
        out.push(elem);
    }
}

fn compute_budget_ix(units: u32) -> Ix {
    let mut data = Vec::with_capacity(5);
    data.push(2);
    data.extend_from_slice(&units.to_le_bytes());
    Ix { program_id: COMPUTE_BUDGET, accounts: vec![], data }
}

/// Ed25519SigVerify precompile instruction for one message and one 64-byte signature.
pub fn ed25519_ix(pubkey: &Address, message: &[u8], signature: &[u8; 64]) -> Ix {
    // Layout: [num=1, pad=0, sig_off(u16)=16, sig_ix=u16::MAX, pk_off=80, pk_ix=u16::MAX,
    //          msg_off=112, msg_len, msg_ix=u16::MAX, sig(64), pk(32), msg]
    let mut data = Vec::with_capacity(112 + message.len());
    data.push(1);
    data.push(0);
    data.extend_from_slice(&16u16.to_le_bytes());
    data.extend_from_slice(&u16::MAX.to_le_bytes());
    data.extend_from_slice(&80u16.to_le_bytes());
    data.extend_from_slice(&u16::MAX.to_le_bytes());
    data.extend_from_slice(&112u16.to_le_bytes());
    data.extend_from_slice(&(message.len() as u16).to_le_bytes());
    data.extend_from_slice(&u16::MAX.to_le_bytes());
    data.extend_from_slice(signature);
    data.extend_from_slice(pubkey);
    data.extend_from_slice(message);
    Ix { program_id: ED25519_PROGRAM, accounts: vec![], data }
}

pub fn create_ata_idempotent_ix(
    payer: &Address,
    owner: &Address,
    mint: &Address,
    token_program: &Address,
) -> Ix {
    let ata = ata_address(owner, mint, token_program);
    Ix {
        program_id: ATA_PROGRAM,
        accounts: vec![
            Meta::signer(*payer),
            Meta::rw(ata),
            Meta::ro(*owner),
            Meta::ro(*mint),
            Meta::ro(SYSTEM_PROGRAM),
            Meta::ro(*token_program),
        ],
        data: vec![1], // CreateIdempotent
    }
}

/// Compile a legacy Solana transaction with zeroed signature slot(s) ready for Wallet Standard
/// (`signTransaction`) or `wallet.wasm`, enforcing the 1,232-byte legacy packet limit.
pub fn compile_legacy_tx(
    payer: &Address,
    blockhash: &Address,
    ixs: &[Ix],
    units: u32,
) -> Result<(Vec<u8>, Vec<u8>), String> {
    // ComputeBudget goes LAST so Ed25519 precompile index 0 matches `EscapeItem` (`shows = &[0]`).
    let mut all_ixs = Vec::with_capacity(ixs.len() + 1);
    all_ixs.extend_from_slice(ixs);
    if units > 0 {
        all_ixs.push(compute_budget_ix(units));
    }

    // Track (is_signer, is_writable) per key; payer is always index 0, signer + writable.
    let mut flags: BTreeMap<Address, (bool, bool)> = BTreeMap::new();
    flags.insert(*payer, (true, true));
    for ix in &all_ixs {
        flags.entry(ix.program_id).or_insert((false, false));
        for a in &ix.accounts {
            let e = flags.entry(a.pubkey).or_insert((false, false));
            e.0 |= a.is_signer;
            e.1 |= a.is_writable;
        }
    }

    let mut rw_signers = vec![*payer];
    let mut ro_signers = Vec::new();
    let mut rw_non = Vec::new();
    let mut ro_non = Vec::new();
    for (k, (s, w)) in flags {
        if k == *payer {
            continue;
        }
        match (s, w) {
            (true, true) => rw_signers.push(k),
            (true, false) => ro_signers.push(k),
            (false, true) => rw_non.push(k),
            (false, false) => ro_non.push(k),
        }
    }
    let num_required_signatures = (rw_signers.len() + ro_signers.len()) as u8;
    let num_readonly_signed = ro_signers.len() as u8;
    let num_readonly_unsigned = ro_non.len() as u8;

    let mut keys = Vec::with_capacity(rw_signers.len() + ro_signers.len() + rw_non.len() + ro_non.len());
    keys.extend(rw_signers);
    keys.extend(ro_signers);
    keys.extend(rw_non);
    keys.extend(ro_non);

    let index_of = |k: &Address| -> u8 {
        keys.iter().position(|x| x == k).expect("account collected") as u8
    };

    let mut msg = Vec::with_capacity(512);
    msg.push(num_required_signatures);
    msg.push(num_readonly_signed);
    msg.push(num_readonly_unsigned);
    push_short_u16(&mut msg, keys.len());
    for k in &keys {
        msg.extend_from_slice(k);
    }
    msg.extend_from_slice(blockhash);
    push_short_u16(&mut msg, all_ixs.len());
    for ix in &all_ixs {
        msg.push(index_of(&ix.program_id));
        push_short_u16(&mut msg, ix.accounts.len());
        for a in &ix.accounts {
            msg.push(index_of(&a.pubkey));
        }
        push_short_u16(&mut msg, ix.data.len());
        msg.extend_from_slice(&ix.data);
    }

    let mut wire_tx = Vec::with_capacity(1 + 64 * usize::from(num_required_signatures) + msg.len());
    push_short_u16(&mut wire_tx, usize::from(num_required_signatures));
    wire_tx.resize(wire_tx.len() + 64 * usize::from(num_required_signatures), 0);
    wire_tx.extend_from_slice(&msg);

    if wire_tx.len() > MAX_LEGACY_PACKET {
        return Err(format!(
            "compiled legacy transaction is {} bytes (exceeds {MAX_LEGACY_PACKET}-byte Solana packet limit)",
            wire_tx.len()
        ));
    }
    Ok((wire_tx, msg))
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct PlannedTx {
    pub label: String,
    pub wire_hex: String,
    pub message_hex: String,
    pub bytes: usize,
    pub units: u32,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub initialize_buffer: Option<direct_buffer::Initialize>,
}

fn pack_tx(label: impl Into<String>, payer: &Address, blockhash: &Address, ixs: &[Ix], units: u32) -> Result<PlannedTx, String> {
    let (wire_tx, msg) = compile_legacy_tx(payer, blockhash, ixs, units)?;
    let bytes = wire_tx.len();
    Ok(PlannedTx {
        label: label.into(),
        wire_hex: hex::encode(&wire_tx),
        message_hex: hex::encode(&msg),
        bytes,
        units,
        initialize_buffer: None,
    })
}

/// Shared bundle schema (100% compatible with `ops_escape_door::FrozenEscapeBundle` `ssq-frozen-escape/v1`).
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum SignedAuth {
    Ed25519 {
        public_key_hex: String,
        signature_hex: String,
    },
    OneTime {
        vk_hex: String,
        generation: u64,
        salt: u64,
        shown_hex: Vec<String>,
        path_hex: Vec<String>,
    },
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct BundledToken {
    pub mint_hex: String,
    pub decimals: u8,
    pub bridge_opening_hex: String,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct SignedAccountEscape {
    pub address_hex: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub opening_hex: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub unmade_hex: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub bridged: Option<BundledToken>,
    pub auth: SignedAuth,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct ProvedSlabWire {
    pub proof_bytes_hex: String,
    pub vk_digest_hex: String,
    pub statements_root_hex: String,
    pub batch_count: u16,
    pub security_tier: u8,
}

impl ProvedSlabWire {
    pub fn from_slab(s: &ProvedSlab) -> Self {
        Self {
            proof_bytes_hex: hex::encode(&s.proof_bytes),
            vk_digest_hex: hex::encode(s.vk_digest),
            statements_root_hex: hex::encode(s.statements_root),
            batch_count: s.batch_count,
            security_tier: s.security_tier,
        }
    }

    pub fn to_slab(&self) -> Result<ProvedSlab, String> {
        Ok(ProvedSlab {
            proof_bytes: decode_hex_vec("proof.proof_bytes_hex", &self.proof_bytes_hex)?,
            vk_digest: decode_hex_exact::<32>("proof.vk_digest_hex", &self.vk_digest_hex)?,
            statements_root: decode_hex_exact::<32>("proof.statements_root_hex", &self.statements_root_hex)?,
            batch_count: self.batch_count,
            security_tier: self.security_tier,
        })
    }
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct ProvedNoteEscape {
    pub root_hex: String,
    pub nullifier_hex: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub mint_hex: Option<String>,
    #[serde(default)]
    pub decimals: u8,
    pub amount: u64,
    pub proof: ProvedSlabWire,
    pub head_hex: String,
    pub body_hex: String,
    pub items_hex: Vec<String>,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct CostEstimate {
    pub tx_count: u64,
    pub fee_lamports: u64,
    pub peak_temp_rent_lamports: u64,
    pub vk_rent_lamports: u64,
    pub ata_rent_lamports: u64,
    pub refundable_rent_lamports: u64,
    pub peak_sol_required_lamports: u64,
}

#[derive(Clone, Debug, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct CostInput {
    #[serde(default)]
    pub direct: bool,
    pub direct_note: Option<DirectNoteSize>,
    pub accounts_sol: u64,
    pub accounts_token: u64,
    pub one_time_runs: u64,
    pub notes_sol: u64,
    pub notes_token: u64,
    pub missing_atas: u64,
    #[serde(default)]
    pub needs_note_vk_seal: bool,
    /// The notes are of a tree of depth 20.
    #[serde(default)]
    pub grown: bool,
    #[serde(default)]
    pub rent_per_byte: u64,
    /// Optional actual proof byte sizes when notes have already been proved.
    #[serde(default)]
    pub note_proof_bytes: Vec<usize>,
}

/// Information available before the wallet proves a direct-vault withdrawal.
#[derive(Clone, Debug, Deserialize)]
#[serde(default, rename_all = "camelCase")]
pub struct DirectNoteSize {
    pub named_bytes: usize,
    pub opening_bytes: usize,
    pub anchor_count: usize,
    pub spent_count: usize,
    pub tier: u8,
}

impl Default for DirectNoteSize {
    fn default() -> Self {
        Self {
            // One sealed batch key followed by a plain ledger name.
            named_bytes: 1 + 32 + 48 + 3,
            opening_bytes: wind_out::DATA - 1,
            anchor_count: 1,
            spent_count: 0,
            tier: dsig_solana_wire::pcs::TIER_EVERYDAY80,
        }
    }
}

impl DirectNoteSize {
    /// OPEN always uses a buffer. For each ITEMS, the planner checks whether
    /// it fits inline. A buffer takes init, writes, and consume with close.
    fn opening_txs(&self) -> u64 {
        use dsig_solana_wire::note_out as n;
        let buffer = |len: usize| 2 + len.div_ceil(wire::MAX_CHUNK_LEGACY) as u64;
        let item = |len| if len <= NOTE_INLINE { 1 } else { buffer(len) };
        let open = self.named_bytes.saturating_add(self.opening_bytes).saturating_add(n::SPEND + n::KEY);
        let state = n::STATE_LEN - 32 * (n::ANCHORS - self.anchor_count.min(n::ANCHORS));
        // The sentinel takes one position. The tree doubles on the first
        // insertion beyond its current capacity.
        let depth = ((usize::BITS - self.spent_count.leading_zeros()) as usize).clamp(n::START_DEPTH, n::MAX_DEPTH);
        buffer(open) + item(state) + item(2 * n::opening_len(depth))
    }
}

const DEFAULT_NOTE_PROOF_BYTES: usize = 250_000;

pub fn estimate_cost(c: &CostInput) -> CostEstimate {
    let per = if c.rent_per_byte == 0 { DEFAULT_RENT_PER_BYTE } else { c.rent_per_byte };
    let note_count = (c.notes_sol + c.notes_token) as usize;
    let shape = c.direct_note.clone().unwrap_or_default();
    // The ordinary spend in tests/direct_note.rs, at the same crank budget
    // as stage_step. Other tiers keep the previous provisional estimates.
    let everyday = c.direct && shape.tier == dsig_solana_wire::pcs::TIER_EVERYDAY80;
    let proof_sizes: Vec<usize> = if !c.note_proof_bytes.is_empty() {
        c.note_proof_bytes.clone()
    } else {
        vec![if everyday { 178_600 } else { DEFAULT_NOTE_PROOF_BYTES }; note_count]
    };

    // A direct opening typically takes a buffer, two writes and redemption.
    // A crossing also fetches its tokens. Consent opens, reveals chains,
    // supplies the path and closes.
    let mut tx_count = if c.direct {
        let consent = 3 + ledger_run::SIG_CHAINS.div_ceil(DIRECT_SHOWN) as u64;
        c.accounts_sol * 4 + c.accounts_token * 5 + c.one_time_runs * consent
    } else {
        c.accounts_sol * 5 + c.accounts_token * 6 + c.one_time_runs * 6 + c.missing_atas
    };

    // A direct verifier allocates its entire scratch tail when it takes
    // rent. Use the same key, layout and wire calculation as OP_INIT_STAGE.
    let vk = if c.direct { direct_key().0 } else { note_key_at(c.grown).0.as_slice() };
    let tail = if c.direct && !proof_sizes.is_empty() {
        dsig_solana_wire::wprg::VkView::from_frozen(vk).map(|v| wire::slab_tail_len(&v, shape.tier, 0))
    } else {
        None
    };
    let mut max_stage_bytes = 0usize;
    for &plen in &proof_sizes {
        let stage_bytes = tail.and_then(|len| wire::slab_stage_size(shape.tier, 0, plen, len))
            .unwrap_or_else(|| plen.saturating_add(16_384));
        max_stage_bytes = max_stage_bytes.max(stage_bytes);
        let write_txs = plen.div_ceil(STAGE_CHUNK) as u64;
        let resize_txs = stage_bytes.div_ceil(wire::MAX_RESIZE_STEP).saturating_sub(1).div_ceil(8) as u64;
        let overhead = if c.direct {
            // Init, freeze, cranks, OUT (closes stage) and CLOSE.
            shape.opening_txs() + 4 + if everyday { 28 } else { 40 }
        } else {
            // Receipt vaults also certify the note and pay it by its receipt.
            50
        };
        tx_count += write_txs + resize_txs + overhead;
    }

    let vk_len = vk.len();
    if c.needs_note_vk_seal {
        // OP_INIT_VK + OP_WRITE_VK chunks + OP_FREEZE_VK
        tx_count += vk_len.div_ceil(STAGE_CHUNK) as u64 + 2;
    }
    let fee_lamports = tx_count.saturating_mul(SIGNATURE_FEE_LAMPORTS);
    let ata_rent_lamports = c.missing_atas.saturating_mul(rent_exempt_minimum(165, per));

    // Peak temporary REFUNDABLE rent held simultaneously (closed after each item completes):
    let account_temp = if c.accounts_sol + c.accounts_token > 0 {
        rent_exempt_minimum(2_200, per)
            + rent_exempt_minimum(512, per)
            + if c.one_time_runs > 0 { rent_exempt_minimum(2_048, per) } else { 0 }
    } else {
        0
    };
    let note_temp = if max_stage_bytes > 0 {
        rent_exempt_minimum(4_096, per) + rent_exempt_minimum(max_stage_bytes, per)
    } else {
        0
    };
    let refundable_rent_lamports = account_temp.max(note_temp);
    // Non-refundable one-time VK rent if nobody (neither manifest sealer nor payer) has sealed `escape_note` yet.
    let vk_rent_lamports = if c.needs_note_vk_seal {
        rent_exempt_minimum(wire::VK_HEADER_BYTES + vk_len, per)
    } else {
        0
    };
    // Simultaneous peak SOL required in the payer's wallet (VK + stage + ATA + fees coexist!).
    let peak_sol_required_lamports = fee_lamports
        .saturating_add(ata_rent_lamports)
        .saturating_add(vk_rent_lamports)
        .saturating_add(refundable_rent_lamports);

    CostEstimate {
        tx_count,
        fee_lamports,
        peak_temp_rent_lamports: refundable_rent_lamports,
        vk_rent_lamports,
        ata_rent_lamports,
        refundable_rent_lamports,
        peak_sol_required_lamports,
    }
}

fn read_short_u16(b: &[u8], off: &mut usize) -> Result<usize, String> {
    let mut val = 0usize;
    let mut shift = 0u32;
    for _ in 0..3 {
        let byte = *b.get(*off).ok_or("truncated short_u16 in legacy transaction")?;
        *off += 1;
        val |= usize::from(byte & 0x7f) << shift;
        if (byte & 0x80) == 0 {
            return Ok(val);
        }
        shift += 7;
    }
    Err("malformed short_u16 in legacy transaction".into())
}

/// Stamp a fresh 32-byte blockhash into an unsigned compiled legacy Solana transaction right before signing.
pub fn replace_blockhash(wire_hex: &str, blockhash_hex: &str) -> Result<(String, String), String> {
    let mut wire = decode_hex_vec("wireHex", wire_hex)?;
    let bh = decode_hex_exact::<32>("blockhashHex", blockhash_hex)?;
    let mut off = 0usize;
    let sigs = read_short_u16(&wire, &mut off)?;
    let msg_off = off.checked_add(sigs.checked_mul(64).ok_or("sig overflow")?).ok_or("msg_off overflow")?;
    if msg_off + 3 > wire.len() {
        return Err("truncated legacy transaction header".into());
    }
    off = msg_off + 3; // num_req_sigs, num_ro_signed, num_ro_unsigned
    let key_count = read_short_u16(&wire, &mut off)?;
    let bh_off = off.checked_add(key_count.checked_mul(32).ok_or("key overflow")?).ok_or("bh_off overflow")?;
    if bh_off + 32 > wire.len() {
        return Err("truncated legacy transaction blockhash".into());
    }
    wire[bh_off..bh_off + 32].copy_from_slice(&bh);
    Ok((hex::encode(&wire), hex::encode(&wire[msg_off..])))
}

#[derive(Clone, Debug, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct VkStatus {
    pub exists: bool,
    pub valid: bool,
    pub frozen: bool,
    pub written: u32,
    pub total_len: u32,
}

/// Inspect raw on-chain `WprgVk` bytes using `dsig_solana_wire::wire` offsets (zero magic offsets in JS).
pub fn inspect_vk(data: &[u8]) -> VkStatus {
    inspect_key(data, |d| note_key_of(d).is_some())
}

pub fn inspect_direct_vk(data: &[u8]) -> VkStatus {
    inspect_key(data, |d| *d == direct_key().1)
}

fn inspect_key(data: &[u8], ours: impl Fn(&Address) -> bool) -> VkStatus {
    if data.is_empty() {
        return VkStatus { exists: false, valid: false, frozen: false, written: 0, total_len: 0 };
    }
    if data.len() < wire::VK_HEADER_BYTES || !data.starts_with(wire::VK_MAGIC) {
        return VkStatus { exists: true, valid: false, frozen: false, written: 0, total_len: 0 };
    }
    // The program writes the digest when it seals the key. Until then the account is known by its address, which is made of the digest.
    let valid = data[wire::VK_PHASE] == wire::PHASE_WRITING || data[wire::VK_DIGEST..wire::VK_PHASE].try_into().is_ok_and(|d| ours(&d));
    let frozen = valid && data[wire::VK_PHASE] == wire::PHASE_FROZEN;
    let total_len = u32::from_le_bytes(data[wire::VK_TOTAL_LEN..wire::VK_TOTAL_LEN + 4].try_into().unwrap());
    let written = u32::from_le_bytes(data[wire::VK_WRITTEN..wire::VK_WRITTEN + 4].try_into().unwrap());
    VkStatus { exists: true, valid, frozen, written, total_len }
}

#[derive(Clone, Debug, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct NotePdasInput {
    pub vault_hex: String,
    pub bridge_hex: String,
    pub escape_verifier_hex: String,
    pub exit_verifier_hex: String,
    pub payer_hex: String,
    pub salt: u64,
    pub note: ProvedNoteEscape,
}

#[derive(Clone, Debug, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct NotePdasOutput {
    pub own_vk_pda_hex: String,
    pub stage_pda_hex: String,
    pub run_pda_hex: String,
    pub nullifier_pda_hex: String,
}

pub fn note_pdas(inp: &NotePdasInput) -> Result<NotePdasOutput, String> {
    let vault = decode_hex_exact::<32>("vault", &inp.vault_hex)?;
    let bridge = decode_hex_exact::<32>("bridge", &inp.bridge_hex)?;
    let escape_prog = decode_hex_exact::<32>("escapeVerifier", &inp.escape_verifier_hex)?;
    let exit_prog = decode_hex_exact::<32>("exitVerifier", &inp.exit_verifier_hex)?;
    let payer = decode_hex_exact::<32>("payer", &inp.payer_hex)?;
    let nullifier_id = decode_hex_exact::<32>("note.nullifier", &inp.note.nullifier_hex)?;
    let proof_slab = inp.note.proof.to_slab()?;
    let (_, vk_digest) = note_key_of(&proof_slab.vk_digest).ok_or("a proof under another key")?;
    let own_vk = find_program_address(&[wire::VK_SEED, &payer, vk_digest], &exit_prog).0;
    let proof_salt = HostKeccak256.keccak256(&proof_slab.proof_bytes);
    let stage = find_program_address(&[wire::STAGE_SEED, &payer, &proof_salt], &exit_prog).0;
    let run = find_program_address(&[RUN_SEED, &payer, &inp.salt.to_le_bytes()], &escape_prog).0;
    let nullifier_pda = escape_nullifier_pda(&bridge, &vault, &nullifier_id);
    Ok(NotePdasOutput {
        own_vk_pda_hex: hex::encode(own_vk),
        stage_pda_hex: hex::encode(stage),
        run_pda_hex: hex::encode(run),
        nullifier_pda_hex: hex::encode(nullifier_pda),
    })
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct TrackedBuffer {
    pub pda_hex: String,
    pub salt: u64,
}

#[derive(Clone, Debug, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct PlanAccountOutput {
    pub txs: Vec<PlannedTx>,
    pub consent_runs: Vec<String>,
    pub receipt_runs: Vec<String>,
    pub buffers: Vec<TrackedBuffer>,
}

#[derive(Clone, Debug, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct PlanCleanupInput {
    #[serde(default)]
    pub direct: bool,
    pub escape_verifier_hex: String,
    #[serde(default)]
    pub exit_verifier_hex: Option<String>,
    pub payer_hex: String,
    pub blockhash_hex: String,
    #[serde(default)]
    pub close_runs: Vec<String>,
    #[serde(default)]
    pub close_stages: Vec<String>,
    #[serde(default)]
    pub close_consent_runs: Vec<String>,
    #[serde(default)]
    pub close_buffers: Vec<TrackedBuffer>,
}

/// Plan rent-reclaim transactions for any temporary receipt, stage, consent, or buffer accounts left open after an interrupted run.
pub fn plan_cleanup(inp: &PlanCleanupInput) -> Result<Vec<PlannedTx>, String> {
    let escape_prog = decode_hex_exact::<32>("escapeVerifier", &inp.escape_verifier_hex)?;
    let payer = decode_hex_exact::<32>("payer", &inp.payer_hex)?;
    let blockhash = decode_hex_exact::<32>("blockhash", &inp.blockhash_hex)?;
    let mut txs = Vec::new();
    for h in &inp.close_runs {
        let run = decode_hex_exact::<32>("closeRun", h)?;
        let ix = if inp.direct {
            Ix {
                program_id: escape_prog,
                accounts: vec![Meta::signer(payer), Meta::rw(run)],
                data: vec![dsig_solana_wire::note_out::CLOSE],
            }
        } else {
            Ix {
                program_id: escape_prog,
                accounts: vec![Meta::signer(payer), Meta::rw(run), Meta::rw(payer)],
                data: vec![CLOSE_RUN_OP],
            }
        };
        txs.push(pack_tx("Reclaim temporary receipt rent", &payer, &blockhash, &[ix], CALL_UNITS)?);
    }
    if !inp.close_stages.is_empty() {
        let exit_prog = decode_hex_exact::<32>(
            "exitVerifier",
            inp.exit_verifier_hex.as_deref().ok_or("exitVerifier required to close stage accounts")?,
        )?;
        for h in &inp.close_stages {
            let stage = decode_hex_exact::<32>("closeStage", h)?;
            let ix = Ix {
                program_id: exit_prog,
                accounts: vec![Meta::signer(payer), Meta::rw(stage)],
                data: vec![wire::OP_CLOSE_STAGE],
            };
            txs.push(pack_tx("Reclaim proof stage rent", &payer, &blockhash, &[ix], CALL_UNITS)?);
        }
    }
    for h in &inp.close_consent_runs {
        let run = decode_hex_exact::<32>("closeConsentRun", h)?;
        let ix = Ix {
            program_id: escape_prog,
            accounts: vec![Meta::signer(payer), Meta::rw(run)],
            data: vec![if inp.direct { vault::RUN_CLOSE } else { item::CONSENT_CLOSE }],
        };
        txs.push(pack_tx("Reclaim one-time consent rent", &payer, &blockhash, &[ix], CALL_UNITS)?);
    }
    for b in &inp.close_buffers {
        let buf = decode_hex_exact::<32>("closeBuffer", &b.pda_hex)?;
        if inp.direct {
            let ix = Ix {
                program_id: escape_prog,
                accounts: vec![Meta::signer(payer), Meta::rw(buf)],
                data: vec![wire::OP_CLOSE_VK],
            };
            txs.push(pack_tx("Reclaim temporary opening rent", &payer, &blockhash, &[ix], CALL_UNITS)?);
        } else {
            push_buffer_close(&mut txs, &payer, &blockhash, &escape_prog, b.salt, buf, "Interrupted opening")?;
        }
    }
    Ok(txs)
}

pub fn decode_hex_exact<const N: usize>(label: &str, h: &str) -> Result<[u8; N], String> {
    let b = hex::decode(h.trim()).map_err(|e| format!("{label}: invalid hex: {e}"))?;
    b.try_into().map_err(|_| format!("{label}: expected {N} bytes"))
}

pub fn decode_hex_vec(label: &str, h: &str) -> Result<Vec<u8>, String> {
    hex::decode(h.trim()).map_err(|e| format!("{label}: invalid hex: {e}"))
}

#[derive(Clone, Debug, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct PlanAccountInput {
    #[serde(default)]
    pub direct: bool,
    pub instance_hex: String,
    pub vault_hex: String,
    pub bridge_hex: String,
    pub escape_verifier_hex: String,
    #[serde(default)]
    pub exit_verifier_hex: Option<String>,
    #[serde(default)]
    pub exit_tier: Option<u8>,
    pub state_root_hex: String,
    pub inbox: u64,
    pub payer_hex: String,
    pub to_hex: String,
    pub blockhash_hex: String,
    pub salt: u64,
    pub item: SignedAccountEscape,
    #[serde(default)]
    pub token_program_hex: Option<String>,
    #[serde(default)]
    pub needs_ata: bool,
    #[serde(default)]
    pub skip_sol: bool,
    #[serde(default)]
    pub skip_token: bool,
}

fn parse_unmade(raw: &[u8]) -> Result<Unmade, String> {
    if raw.len() != UNMADE {
        return Err(format!("item.unmade must be {UNMADE} bytes, got {}", raw.len()));
    }
    let has_floor = match raw[0] {
        0 => false,
        1 => true,
        other => return Err(format!("item.unmade floor flag must be 0 or 1, got {other}")),
    };
    let vk = dg(raw[1..33].try_into().unwrap());
    let floor_bytes: [u8; 32] = raw[33..65].try_into().unwrap();
    let floor = has_floor.then(|| dg(&floor_bytes));
    let commitment = dg(raw[65..97].try_into().unwrap());
    let number = u64::from_le_bytes(raw[97..105].try_into().unwrap());
    Ok(Unmade { vk, floor, commitment, number })
}

fn push_buffer_write(
    txs: &mut Vec<PlannedTx>,
    payer: &Address,
    blockhash: &Address,
    escape_prog: &Address,
    salt: u64,
    bytes: &[u8],
    label: &str,
) -> Result<(Address, Vec<u8>), String> {
    if bytes.is_empty() || bytes.len() > item::MAX_OPENING {
        return Err(format!("{label}: opening payload is {} bytes (max {})", bytes.len(), item::MAX_OPENING));
    }
    let buffer = find_program_address(&[item::BUFFER_SEED, payer, &salt.to_le_bytes()], escape_prog).0;
    let size = bytes.len() as u32;
    for (i, part) in bytes.chunks(BUFFER_CHUNK).enumerate() {
        let ix = Ix {
            program_id: *escape_prog,
            accounts: vec![Meta::signer(*payer), Meta::rw(buffer), Meta::ro(SYSTEM_PROGRAM)],
            data: item::buffer_data(salt, size, (BUFFER_CHUNK * i) as u32, part),
        };
        txs.push(pack_tx(format!("{label} buffer chunk {}", i + 1), payer, blockhash, &[ix], CALL_UNITS)?);
    }
    Ok((buffer, item::buffered(size)))
}

fn push_buffer_close(
    txs: &mut Vec<PlannedTx>,
    payer: &Address,
    blockhash: &Address,
    escape_prog: &Address,
    salt: u64,
    buffer: Address,
    label: &str,
) -> Result<(), String> {
    let ix = Ix {
        program_id: *escape_prog,
        accounts: vec![Meta::signer(*payer), Meta::rw(buffer), Meta::ro(SYSTEM_PROGRAM)],
        data: item::buffer_data(salt, 0, 0, &[]),
    };
    txs.push(pack_tx(format!("{label} reclaim buffer rent"), payer, blockhash, &[ix], CALL_UNITS)?);
    Ok(())
}

/// Build the complete ordered sequence of `< 1,232`-byte legacy transactions to withdraw SOL
/// and/or bridged tokens from one signed account or un-opened payment link, along with every
/// temporary PDA created so interrupted runs can cleanly reclaim their rent (Z1).
pub fn plan_account_txs(inp: &PlanAccountInput) -> Result<PlanAccountOutput, String> {
    if inp.direct {
        return direct_account::plan(inp);
    }
    let instance = decode_hex_exact::<32>("instance", &inp.instance_hex)?;
    let vault = decode_hex_exact::<32>("vault", &inp.vault_hex)?;
    let bridge = decode_hex_exact::<32>("bridge", &inp.bridge_hex)?;
    let escape_prog = decode_hex_exact::<32>("escapeVerifier", &inp.escape_verifier_hex)?;
    let exit_verifier = match &inp.exit_verifier_hex {
        Some(h) if !h.is_empty() => decode_hex_exact::<32>("exitVerifier", h)?,
        _ => [0u8; 32],
    };
    let pins = pins_bytes(&instance, &exit_verifier, inp.exit_tier.unwrap_or(1));
    let state = decode_hex_exact::<32>("stateRoot", &inp.state_root_hex)?;
    let payer = decode_hex_exact::<32>("payer", &inp.payer_hex)?;
    let to = decode_hex_exact::<32>("to", &inp.to_hex)?;
    let blockhash = decode_hex_exact::<32>("blockhash", &inp.blockhash_hex)?;
    let addr = decode_hex_exact::<32>("item.address", &inp.item.address_hex)?;
    let key = dg(&addr);
    let opening = decode_hex_vec(
        "item.opening",
        inp.item.opening_hex.as_deref().ok_or("missing account opening_hex")?,
    )?;
    let unmade = inp
        .item
        .unmade_hex
        .as_deref()
        .map(|h| decode_hex_vec("item.unmade", h).and_then(|b| parse_unmade(&b)))
        .transpose()?;

    let mut txs = Vec::new();
    let mut consent_runs = Vec::new();
    let mut receipt_runs = Vec::new();
    let mut buffers = Vec::new();

    // 1. Optional ATA creation for bridged token
    let bridged_info = if !inp.skip_token {
        if let Some(bt) = &inp.item.bridged {
            let mint = decode_hex_exact::<32>("bridged.mint", &bt.mint_hex)?;
            let bridge_opening = decode_hex_vec("bridged.bridge_opening", &bt.bridge_opening_hex)?;
            let tok_prog = match &inp.token_program_hex {
                Some(h) => decode_hex_exact::<32>("tokenProgram", h)?,
                None => TOKEN_PROGRAM,
            };
            if inp.needs_ata {
                let ix = create_ata_idempotent_ix(&payer, &to, &mint, &tok_prog);
                txs.push(pack_tx("Create destination token account (ATA)", &payer, &blockhash, &[ix], CALL_UNITS)?);
            }
            Some((mint, bt.decimals, bridge_opening, tok_prog))
        } else {
            None
        }
    } else {
        None
    };

    if inp.skip_sol && bridged_info.is_none() {
        return Ok(PlanAccountOutput { txs, consent_runs, receipt_runs, buffers });
    }

    // 2. If one-time key, open ONE shared SSQRUN01 consent run reused by BOTH SOL and bridged token!
    let consent_run = match &inp.item.auth {
        SignedAuth::Ed25519 { .. } => None,
        SignedAuth::OneTime { vk_hex, generation, salt: sig_salt, shown_hex, path_hex } => {
            let vk_bytes = decode_hex_exact::<32>("auth.vk", vk_hex)?;
            let vk = dg(&vk_bytes);
            let mut shown = Vec::with_capacity(shown_hex.len());
            for (i, h) in shown_hex.iter().enumerate() {
                let b = decode_hex_exact::<32>(&format!("auth.shown[{i}]"), h)?;
                shown.push(dg(&b));
            }
            let mut path = Vec::with_capacity(path_hex.len());
            for (i, h) in path_hex.iter().enumerate() {
                let b = decode_hex_exact::<32>(&format!("auth.path[{i}]"), h)?;
                path.push(dg(&b));
            }
            let run_salt = inp.salt.wrapping_add(1);
            let run = find_program_address(&[ledger_run::RUN_SEED, &vault, &payer, &run_salt.to_le_bytes()], &escape_prog).0;
            consent_runs.push(hex::encode(run));
            let begun = item::consent_data(run_salt, &vault, &key, &vk, &to, *sig_salt, *generation);
            let open_ix = Ix {
                program_id: escape_prog,
                accounts: vec![Meta::signer(payer), Meta::rw(run), Meta::ro(SYSTEM_PROGRAM)],
                data: begun,
            };
            txs.push(pack_tx("Open one-time consent run", &payer, &blockhash, &[open_ix], CALL_UNITS)?);

            let le_words = |x: &[u64]| -> Vec<u8> { x.iter().flat_map(|w| w.to_le_bytes()).collect() };
            for (ci, chunk) in shown.chunks(CONSENT_SHOWN_CHUNK).enumerate() {
                let mut data = vec![item::CONSENT_ITEMS, ledger_run::SHOWN, chunk.len() as u8];
                data.extend_from_slice(&le_words(chunk.as_flattened()));
                let ix = Ix {
                    program_id: escape_prog,
                    accounts: vec![Meta::signer(payer), Meta::rw(run)],
                    data,
                };
                txs.push(pack_tx(format!("Upload one-time key reveal {}", ci + 1), &payer, &blockhash, &[ix], HEAVY_UNITS)?);
            }
            let mut path_data = vec![item::CONSENT_ITEMS, ledger_run::KEY_PATH];
            path_data.extend_from_slice(&le_words(path.as_flattened()));
            let path_ix = Ix {
                program_id: escape_prog,
                accounts: vec![Meta::signer(payer), Meta::rw(run)],
                data: path_data,
            };
            txs.push(pack_tx("Verify one-time Merkle path", &payer, &blockhash, &[path_ix], HEAVY_UNITS)?);
            Some(run)
        }
    };

    let ed25519_auth = match &inp.item.auth {
        SignedAuth::Ed25519 { public_key_hex, signature_hex } => {
            let pk = decode_hex_exact::<32>("auth.public_key", public_key_hex)?;
            let sig = decode_hex_exact::<64>("auth.signature", signature_hex)?;
            let wide = ledger_run::wide(&wind_out::consent(&vault, &key, &to));
            Some((pk, sig, wide))
        }
        SignedAuth::OneTime { .. } => None,
    };

    let by = if consent_run.is_some() { ONE_TIME } else { SIGNER };
    let shows: &[u8] = if ed25519_auth.is_some() { &[0] } else { &[] };
    let auth_meta = if ed25519_auth.is_some() {
        Meta::ro(const_unbase58("Sysvar1nstructions1111111111111111111111111"))
    } else {
        Meta::ro(consent_run.expect("consent run"))
    };
    let leaves = Leaves {
        by,
        vault: &vault,
        root: &state,
        inbox: inp.inbox,
        pins: &pins,
        to: &to,
        opening: &opening,
        unmade: unmade.as_ref(),
    };

    // 3. SOL escape (if unpaid and requested)
    if !inp.skip_sol {
        let receipt_salt = inp.salt.wrapping_add(10);
        let receipt = find_program_address(&[item::ACCOUNT_SEED, &payer, &receipt_salt.to_le_bytes()], &escape_prog).0;
        receipt_runs.push(hex::encode(receipt));
        let inline_data = leaves.data(receipt_salt, shows);
        let mut buf_to_close = None;
        let mut ixs = Vec::new();
        if let Some((pk, sig, msg)) = &ed25519_auth {
            ixs.push(ed25519_ix(pk, msg, sig));
        }
        if inline_data.len() <= ACCOUNT_INLINE + 251 {
            ixs.push(Ix {
                program_id: escape_prog,
                accounts: vec![Meta::signer(payer), Meta::rw(receipt), Meta::ro(SYSTEM_PROGRAM), auth_meta.clone()],
                data: inline_data,
            });
        } else {
            let payload = leaves.sol_payload(shows);
            let buf_salt = inp.salt.wrapping_add(11);
            let (buf, _descr) = push_buffer_write(&mut txs, &payer, &blockhash, &escape_prog, buf_salt, &payload, "SOL account")?;
            buffers.push(TrackedBuffer { pda_hex: hex::encode(buf), salt: buf_salt });
            buf_to_close = Some((buf_salt, buf));
            let data = leaves.buffered_data(receipt_salt, item::BUFFER_HEADER, payload.len() as u32);
            ixs.push(Ix {
                program_id: escape_prog,
                accounts: vec![Meta::signer(payer), Meta::rw(receipt), Meta::ro(SYSTEM_PROGRAM), Meta::ro(buf), auth_meta.clone()],
                data,
            });
        }
        txs.push(pack_tx("Certify SOL account escape receipt", &payer, &blockhash, &ixs, HEAVY_UNITS)?);
        if let Some((buf_salt, buf)) = buf_to_close {
            push_buffer_close(&mut txs, &payer, &blockhash, &escape_prog, buf_salt, buf, "SOL account")?;
        }
        let item_id = item::account_id(&HostKeccak256, &key);
        let nullifier = escape_nullifier_pda(&bridge, &vault, &item_id);
        let pay_ix = Ix {
            program_id: bridge,
            accounts: wire_metas(&vault::escape_frozen_sol_v3_accounts(payer, vault, receipt, nullifier, to, [0; 32])),
            data: vault::encode_escape_frozen_v3().to_vec(),
        };
        txs.push(pack_tx("Withdraw SOL from frozen vault", &payer, &blockhash, &[pay_ix], HEAVY_UNITS)?);
        let close_receipt_ix = Ix {
            program_id: escape_prog,
            accounts: vec![Meta::signer(payer), Meta::rw(receipt), Meta::rw(payer)],
            data: vec![CLOSE_RUN_OP],
        };
        txs.push(pack_tx("Reclaim SOL receipt rent", &payer, &blockhash, &[close_receipt_ix], CALL_UNITS)?);
    }

    // 4. Bridged-token escape (reusing the SAME consent_run if OTK!)
    if let Some((mint, _decimals, bridge_opening, tok_prog)) = bridged_info {
        let receipt_salt = inp.salt.wrapping_add(20);
        let receipt = find_program_address(&[item::ACCOUNT_SEED, &payer, &receipt_salt.to_le_bytes()], &escape_prog).0;
        receipt_runs.push(hex::encode(receipt));
        let payload = leaves.token_payload(&bridge_opening, shows);
        let mut buf_to_close = None;
        let mut ixs = Vec::new();
        if let Some((pk, sig, msg)) = &ed25519_auth {
            ixs.push(ed25519_ix(pk, msg, sig));
        }
        if payload.len() <= ACCOUNT_INLINE {
            let data = leaves.token_data(receipt_salt, Ok(&payload));
            ixs.push(Ix {
                program_id: escape_prog,
                accounts: vec![Meta::signer(payer), Meta::rw(receipt), Meta::ro(SYSTEM_PROGRAM), Meta::ro(SYSTEM_PROGRAM), auth_meta.clone()],
                data,
            });
        } else {
            let buf_salt = inp.salt.wrapping_add(21);
            let (buf, _descr) = push_buffer_write(&mut txs, &payer, &blockhash, &escape_prog, buf_salt, &payload, "Bridged token")?;
            buffers.push(TrackedBuffer { pda_hex: hex::encode(buf), salt: buf_salt });
            buf_to_close = Some((buf_salt, buf));
            let data = leaves.token_data(receipt_salt, Err((item::BUFFER_HEADER, payload.len() as u32)));
            ixs.push(Ix {
                program_id: escape_prog,
                accounts: vec![Meta::signer(payer), Meta::rw(receipt), Meta::ro(SYSTEM_PROGRAM), Meta::ro(buf), auth_meta.clone()],
                data,
            });
        }
        txs.push(pack_tx("Certify bridged-token escape receipt", &payer, &blockhash, &ixs, HEAVY_UNITS)?);
        if let Some((buf_salt, buf)) = buf_to_close {
            push_buffer_close(&mut txs, &payer, &blockhash, &escape_prog, buf_salt, buf, "Bridged token")?;
        }

        let item_id = wire_bridged::account_token_id(&HostKeccak256, &key, &mint);
        let nullifier = escape_nullifier_pda(&bridge, &vault, &item_id);
        let dst_ata = ata_address(&to, &mint, &tok_prog);
        let reserve = reserve_address(&bridge, &vault, &mint);
        let pay_ix = Ix {
            program_id: bridge,
            accounts: wire_metas(&vault::escape_frozen_spl_v3_accounts(
                payer, vault, receipt, nullifier, dst_ata, [0; 32], reserve, mint, tok_prog,
            )),
            data: vault::encode_escape_frozen_v3().to_vec(),
        };
        txs.push(pack_tx("Withdraw bridged tokens from frozen vault", &payer, &blockhash, &[pay_ix], HEAVY_UNITS)?);
        let close_ix = Ix {
            program_id: escape_prog,
            accounts: vec![Meta::signer(payer), Meta::rw(receipt), Meta::rw(payer)],
            data: vec![CLOSE_RUN_OP],
        };
        txs.push(pack_tx("Reclaim bridged-token receipt rent", &payer, &blockhash, &[close_ix], CALL_UNITS)?);
    }

    // 5. Close shared one-time consent run
    if let Some(run) = consent_run {
        let close_ix = Ix {
            program_id: escape_prog,
            accounts: vec![Meta::signer(payer), Meta::rw(run)],
            data: vec![item::CONSENT_CLOSE],
        };
        txs.push(pack_tx("Reclaim one-time consent rent", &payer, &blockhash, &[close_ix], CALL_UNITS)?);
    }

    Ok(PlanAccountOutput { txs, consent_runs, receipt_runs, buffers })
}

#[derive(Clone, Debug, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct PlanNoteStepInput {
    pub vault_hex: String,
    pub bridge_hex: String,
    pub escape_verifier_hex: String,
    pub exit_verifier_hex: String,
    pub payer_hex: String,
    pub to_hex: String,
    pub blockhash_hex: String,
    pub salt: u64,
    pub note: ProvedNoteEscape,
    #[serde(default)]
    pub token_program_hex: Option<String>,
    #[serde(default)]
    pub needs_ata: bool,
    /// Existing sealed VK account address (hex) if already frozen on-chain (e.g. sealed by authority or payer).
    #[serde(default)]
    pub sealed_vk_hex: Option<String>,
    /// Current full raw bytes of payer's own VK PDA (empty if nonexistent).
    #[serde(default, alias = "vkHeadHex")]
    pub vk_data_hex: String,
    /// Current raw bytes of stage PDA (empty if nonexistent).
    #[serde(default)]
    pub stage_data_hex: String,
    /// Current raw bytes of the escape_item note run PDA (empty if nonexistent; Z1 inspects stage / certified header!).
    #[serde(default)]
    pub run_data_hex: String,
    /// Legacy fallback when only existence is known.
    #[serde(default)]
    pub run_exists: bool,
    /// Whether the `SSQESCAP` nullifier PDA already exists on-chain (means payout succeeded, only cleanup left).
    #[serde(default)]
    pub paid: bool,
    /// Crank nonce counter to keep crank transactions distinct across calls.
    #[serde(default)]
    pub crank_nonce: u32,
}

#[derive(Clone, Debug, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct NoteStepOutput {
    pub done: bool,
    pub phase: String,
    pub vk_pda_hex: String,
    pub stage_pda_hex: String,
    pub run_pda_hex: String,
    pub nullifier_pda_hex: String,
    pub txs: Vec<PlannedTx>,
}

/// Incremental state-machine planner for one proved private note (SOL or bridged token).
/// Caller loops: fetch live RPC state for `(vkPda, stagePda, runPda, nullifierPda)` ->
/// call `plan_note_step` -> sign & submit returned `< 1,232`-byte txs -> repeat until `done == true`.
pub fn plan_note_step(inp: &PlanNoteStepInput) -> Result<NoteStepOutput, String> {
    let vault = decode_hex_exact::<32>("vault", &inp.vault_hex)?;
    let bridge = decode_hex_exact::<32>("bridge", &inp.bridge_hex)?;
    let escape_prog = decode_hex_exact::<32>("escapeVerifier", &inp.escape_verifier_hex)?;
    let exit_prog = decode_hex_exact::<32>("exitVerifier", &inp.exit_verifier_hex)?;
    let payer = decode_hex_exact::<32>("payer", &inp.payer_hex)?;
    let to = decode_hex_exact::<32>("to", &inp.to_hex)?;
    let blockhash = decode_hex_exact::<32>("blockhash", &inp.blockhash_hex)?;
    let nullifier_id = decode_hex_exact::<32>("note.nullifier", &inp.note.nullifier_hex)?;
    let mint = match &inp.note.mint_hex {
        Some(h) if !h.is_empty() => decode_hex_exact::<32>("note.mint", h)?,
        _ => [0u8; 32],
    };
    let tok_prog = match &inp.token_program_hex {
        Some(h) => decode_hex_exact::<32>("tokenProgram", h)?,
        None => TOKEN_PROGRAM,
    };

    let proof = inp.note.proof.to_slab()?;
    let (vk_payload, vk_digest) = note_key_of(&proof.vk_digest).ok_or("a proof under another key")?;
    let own_vk = find_program_address(&[wire::VK_SEED, &payer, vk_digest], &exit_prog).0;
    let active_vk = match &inp.sealed_vk_hex {
        Some(h) if !h.is_empty() => decode_hex_exact::<32>("sealedVk", h)?,
        _ => own_vk,
    };
    let proof_salt = HostKeccak256.keccak256(&proof.proof_bytes);
    let stage = find_program_address(&[wire::STAGE_SEED, &payer, &proof_salt], &exit_prog).0;
    let salt_bytes = inp.salt.to_le_bytes();
    let run = find_program_address(&[RUN_SEED, &payer, &salt_bytes], &escape_prog).0;
    let nullifier_pda = escape_nullifier_pda(&bridge, &vault, &nullifier_id);

    let stage_data = decode_hex_vec("stageData", &inp.stage_data_hex)?;
    let run_data = decode_hex_vec("runData", &inp.run_data_hex)?;
    let run_exists = !run_data.is_empty() || inp.run_exists;
    let run_is_certified = run_data.len() >= 8
        && u64::from_le_bytes(run_data[..8].try_into().unwrap()) == RECEIPT_CHECKED;
    let run_is_incomplete = !run_data.is_empty()
        && !run_is_certified
        && !(run_data.starts_with(RUN_SEED)
            && run_data.len() >= NOTE_RUN_STAGE_OFF + 8
            && u64::from_le_bytes(run_data[NOTE_RUN_STAGE_OFF..NOTE_RUN_STAGE_OFF + 8].try_into().unwrap())
                == NOTE_RUN_WHOLE);

    let out = |done: bool, phase: &str, txs: Vec<PlannedTx>| NoteStepOutput {
        done,
        phase: phase.into(),
        vk_pda_hex: hex::encode(active_vk),
        stage_pda_hex: hex::encode(stage),
        run_pda_hex: hex::encode(run),
        nullifier_pda_hex: hex::encode(nullifier_pda),
        txs,
    };

    // Phase 6: Paid — close any remaining temp accounts (run + stage) to reclaim rent!
    if inp.paid {
        let mut txs = Vec::new();
        if run_exists {
            let close_run = Ix {
                program_id: escape_prog,
                accounts: vec![Meta::signer(payer), Meta::rw(run), Meta::rw(payer)],
                data: vec![CLOSE_RUN_OP],
            };
            txs.push(pack_tx("Reclaim note receipt rent", &payer, &blockhash, &[close_run], CALL_UNITS)?);
        }
        if !stage_data.is_empty() {
            let close_stage = Ix {
                program_id: exit_prog,
                accounts: vec![Meta::signer(payer), Meta::rw(stage)],
                data: vec![wire::OP_CLOSE_STAGE],
            };
            txs.push(pack_tx("Reclaim proof stage rent", &payer, &blockhash, &[close_stage], CALL_UNITS)?);
        }
        return Ok(out(txs.is_empty(), if txs.is_empty() { "done" } else { "cleanup" }, txs));
    }

    // Phase 0: Ensure ATA for bridged token note
    if mint != [0u8; 32] && inp.needs_ata {
        let ix = create_ata_idempotent_ix(&payer, &to, &mint, &tok_prog);
        let tx = pack_tx("Create destination token account (ATA)", &payer, &blockhash, &[ix], CALL_UNITS)?;
        return Ok(out(false, "ata", vec![tx]));
    }

    // Z1: If the run was ALREADY certified into a receipt (header == 2) on a prior try before PAY landed,
    // skip directly to OP_ESCAPE_FROZEN without re-running CERTIFY or re-staging the proof!
    if run_is_certified {
        let pay_ix = if mint == [0u8; 32] {
            Ix {
                program_id: bridge,
                accounts: wire_metas(&vault::escape_frozen_sol_v3_accounts(payer, vault, run, nullifier_pda, to, [0; 32])),
                data: vault::encode_escape_frozen_v3().to_vec(),
            }
        } else {
            let dst_ata = ata_address(&to, &mint, &tok_prog);
            let reserve = reserve_address(&bridge, &vault, &mint);
            Ix {
                program_id: bridge,
                accounts: wire_metas(&vault::escape_frozen_spl_v3_accounts(
                    payer, vault, run, nullifier_pda, dst_ata, [0; 32], reserve, mint, tok_prog,
                )),
                data: vault::encode_escape_frozen_v3().to_vec(),
            }
        };
        return Ok(out(
            false,
            "pay_only",
            vec![pack_tx("Withdraw certified private note from frozen vault", &payer, &blockhash, &[pay_ix], HEAVY_UNITS)?],
        ));
    }

    // Z1: If a previous run stopped between OPEN and its ITEMS (`nw 7 != pWhole`), close it so next step re-opens cleanly!
    if run_is_incomplete {
        let close_run = Ix {
            program_id: escape_prog,
            accounts: vec![Meta::signer(payer), Meta::rw(run), Meta::rw(payer)],
            data: vec![CLOSE_RUN_OP],
        };
        return Ok(out(
            false,
            "reset_run",
            vec![pack_tx("Reset incomplete note escape run", &payer, &blockhash, &[close_run], CALL_UNITS)?],
        ));
    }

    if let Some((phase, txs)) = seal_step(inp, own_vk, vk_payload, vk_digest)? {
        return Ok(out(false, phase, txs));
    }

    // Phase 2: Open escape_item receipt run & feed ITEMS (buffered via SSQEBYTS when > 450 B)
    if !run_exists {
        let mut txs = Vec::new();
        let head = decode_hex_vec("note.head", &inp.note.head_hex)?;
        let body = decode_hex_vec("note.body", &inp.note.body_hex)?;
        if mint == [0u8; 32] {
            if body.len() <= NOTE_INLINE {
                let data = [&[OPEN_NOTE_OP][..], &salt_bytes, &head, &body].concat();
                let ix = Ix {
                    program_id: escape_prog,
                    accounts: vec![Meta::signer(payer), Meta::rw(run), Meta::ro(SYSTEM_PROGRAM)],
                    data,
                };
                txs.push(pack_tx("Open SOL note escape run", &payer, &blockhash, &[ix], HEAVY_UNITS)?);
            } else {
                let buf_salt = inp.salt.wrapping_add(100);
                let (buf, descr) = push_buffer_write(&mut txs, &payer, &blockhash, &escape_prog, buf_salt, &body, "SOL note")?;
                let data = [&[OPEN_NOTE_OP][..], &salt_bytes, &head, &descr].concat();
                let ix = Ix {
                    program_id: escape_prog,
                    accounts: vec![Meta::signer(payer), Meta::rw(run), Meta::ro(SYSTEM_PROGRAM), Meta::ro(buf)],
                    data,
                };
                txs.push(pack_tx("Open SOL note escape run", &payer, &blockhash, &[ix], HEAVY_UNITS)?);
                push_buffer_close(&mut txs, &payer, &blockhash, &escape_prog, buf_salt, buf, "SOL note")?;
            }
        } else if body.len() <= NOTE_INLINE {
            let data = [&[OPEN_TOKEN_NOTE_OP][..], &salt_bytes, &head, &[0], &body].concat();
            let ix = Ix {
                program_id: escape_prog,
                accounts: vec![Meta::signer(payer), Meta::rw(run), Meta::ro(SYSTEM_PROGRAM), Meta::ro(SYSTEM_PROGRAM)],
                data,
            };
            txs.push(pack_tx("Open bridged-token note escape run", &payer, &blockhash, &[ix], HEAVY_UNITS)?);
        } else {
            let buf_salt = inp.salt.wrapping_add(100);
            let (buf, descr) = push_buffer_write(&mut txs, &payer, &blockhash, &escape_prog, buf_salt, &body, "Token note")?;
            let data = [&[OPEN_TOKEN_NOTE_OP][..], &salt_bytes, &head, &descr].concat();
            let ix = Ix {
                program_id: escape_prog,
                accounts: vec![Meta::signer(payer), Meta::rw(run), Meta::ro(SYSTEM_PROGRAM), Meta::ro(buf)],
                data,
            };
            txs.push(pack_tx("Open bridged-token note escape run", &payer, &blockhash, &[ix], HEAVY_UNITS)?);
            push_buffer_close(&mut txs, &payer, &blockhash, &escape_prog, buf_salt, buf, "Token note")?;
        }

        for (pi, piece_hex) in inp.note.items_hex.iter().enumerate() {
            let piece = decode_hex_vec(&format!("note.items[{pi}]"), piece_hex)?;
            if piece.len() <= NOTE_INLINE {
                let data = [&[ITEMS_NOTE_OP, 0][..], &piece].concat();
                let ix = Ix {
                    program_id: escape_prog,
                    accounts: vec![Meta::signer(payer), Meta::rw(run)],
                    data,
                };
                txs.push(pack_tx(format!("Upload note unspent proof {}", pi + 1), &payer, &blockhash, &[ix], HEAVY_UNITS)?);
            } else {
                let buf_salt = inp.salt.wrapping_add(110 + pi as u64);
                let (buf, descr) = push_buffer_write(&mut txs, &payer, &blockhash, &escape_prog, buf_salt, &piece, "Note items")?;
                let data = [&[ITEMS_NOTE_OP][..], &descr].concat();
                let ix = Ix {
                    program_id: escape_prog,
                    accounts: vec![Meta::signer(payer), Meta::rw(run), Meta::ro(buf)],
                    data,
                };
                txs.push(pack_tx(format!("Upload note unspent proof {}", pi + 1), &payer, &blockhash, &[ix], HEAVY_UNITS)?);
                push_buffer_close(&mut txs, &payer, &blockhash, &escape_prog, buf_salt, buf, "Note items")?;
            }
        }
        return Ok(out(false, "open_run", txs));
    }

    let (phase, txs) = stage_step(inp, active_vk, stage, &proof, &stage_data, || {
        // Phase 4 & 5: CERTIFY receipt + OP_ESCAPE_FROZEN payout!
        let certify_ix = Ix {
            program_id: escape_prog,
            accounts: vec![Meta::signer(payer), Meta::rw(run), Meta::ro(exit_prog), Meta::rw(stage)],
            data: vec![CERTIFY_NOTE_OP],
        };
        let pay_ix = if mint == [0u8; 32] {
            Ix {
                program_id: bridge,
                accounts: wire_metas(&vault::escape_frozen_sol_v3_accounts(payer, vault, run, nullifier_pda, to, [0; 32])),
                data: vault::encode_escape_frozen_v3().to_vec(),
            }
        } else {
            let dst_ata = ata_address(&to, &mint, &tok_prog);
            let reserve = reserve_address(&bridge, &vault, &mint);
            Ix {
                program_id: bridge,
                accounts: wire_metas(&vault::escape_frozen_spl_v3_accounts(
                    payer, vault, run, nullifier_pda, dst_ata, [0; 32], reserve, mint, tok_prog,
                )),
                data: vault::encode_escape_frozen_v3().to_vec(),
            }
        };
        let txs = vec![
            pack_tx("Certify private-note escape receipt", &payer, &blockhash, &[certify_ix], HEAVY_UNITS)?,
            pack_tx("Withdraw private note from frozen vault", &payer, &blockhash, &[pay_ix], HEAVY_UNITS)?,
        ];
        Ok(txs)
    })?;
    Ok(out(false, phase, txs))
}

// Both vaults use the same slab verifier. Only the proof's key and the
// instructions that redeem a successful check differ.
type Progress = (&'static str, Vec<PlannedTx>);

fn seal_step(inp: &PlanNoteStepInput, own_vk: Address, vk_payload: &[u8], vk_digest: &Address) -> Result<Option<Progress>, String> {
    let exit_prog = decode_hex_exact::<32>("exitVerifier", &inp.exit_verifier_hex)?;
    let payer = decode_hex_exact::<32>("payer", &inp.payer_hex)?;
    let blockhash = decode_hex_exact::<32>("blockhash", &inp.blockhash_hex)?;
    let vk_data = decode_hex_vec("vkData", &inp.vk_data_hex)?;
    // Phase 1: Seal escape_note VK on exit_verifier if not already sealed by authority/payer.
    // Resumes half-written VK accounts cleanly by uploading only missing chunks before OP_FREEZE_VK.
    let vk_status = inspect_key(&vk_data, |d| d == vk_digest);
    let vk_frozen = inp.sealed_vk_hex.as_ref().is_some_and(|h| !h.is_empty()) || vk_status.frozen;
    if !vk_frozen {
        let mut txs = Vec::new();
        if !vk_status.exists {
            let data = [&[wire::OP_INIT_VK][..], vk_digest, &(vk_payload.len() as u32).to_le_bytes()].concat();
            let ix = Ix {
                program_id: exit_prog,
                accounts: vec![Meta::signer(payer), Meta::rw(own_vk), Meta::ro(SYSTEM_PROGRAM)],
                data,
            };
            txs.push(pack_tx("Initialize escape_note verifier key", &payer, &blockhash, &[ix], CALL_UNITS)?);
            for (i, chunk) in vk_payload.chunks(STAGE_CHUNK).enumerate() {
                let d = [&[wire::OP_WRITE_VK][..], &((i * STAGE_CHUNK) as u32).to_le_bytes(), chunk].concat();
                let wix = Ix { program_id: exit_prog, accounts: vec![Meta::signer(payer), Meta::rw(own_vk)], data: d };
                txs.push(pack_tx(format!("Upload escape_note key chunk {}", i + 1), &payer, &blockhash, &[wix], WRITE_UNITS)?);
            }
            return Ok(Some(("seal_vk_write", txs)));
        }
        if !vk_status.valid {
            return Err("payer VK account exists with mismatched magic or digest".into());
        }
        let written = vk_status.written as usize;
        let last = vk_payload.chunks(STAGE_CHUNK).count().saturating_sub(1);
        for (i, chunk) in vk_payload.chunks(STAGE_CHUNK).enumerate() {
            let off = wire::VK_HEADER_BYTES + i * STAGE_CHUNK;
            if vk_data.get(off..off + chunk.len()) != Some(chunk) || (i == last && written < vk_payload.len()) {
                let d = [&[wire::OP_WRITE_VK][..], &((i * STAGE_CHUNK) as u32).to_le_bytes(), chunk].concat();
                let wix = Ix { program_id: exit_prog, accounts: vec![Meta::signer(payer), Meta::rw(own_vk)], data: d };
                txs.push(pack_tx(format!("Resume escape_note key chunk {}", i + 1), &payer, &blockhash, &[wix], WRITE_UNITS)?);
            }
        }
        if !txs.is_empty() {
            return Ok(Some(("seal_vk_write", txs)));
        }
        let freeze_ix = Ix {
            program_id: exit_prog,
            accounts: vec![Meta::signer(payer), Meta::rw(own_vk)],
            data: vec![wire::OP_FREEZE_VK],
        };
        let tx = pack_tx("Finalize escape_note verifier key", &payer, &blockhash, &[freeze_ix], HEAVY_UNITS - (inp.crank_nonce % 1000))?;
        return Ok(Some(("seal_vk_freeze", vec![tx])));
    }
    Ok(None)
}

fn stage_step(
    inp: &PlanNoteStepInput,
    active_vk: Address,
    stage: Address,
    proof: &ProvedSlab,
    stage_data: &[u8],
    verified: impl FnOnce() -> Result<Vec<PlannedTx>, String>,
) -> Result<Progress, String> {
    let exit_prog = decode_hex_exact::<32>("exitVerifier", &inp.exit_verifier_hex)?;
    let payer = decode_hex_exact::<32>("payer", &inp.payer_hex)?;
    let blockhash = decode_hex_exact::<32>("blockhash", &inp.blockhash_hex)?;
    // Phase 3: Stage & verify the slab proof on exit_verifier (`dsig_solana_sbf.so`)
    if stage_data.is_empty() {
        let proof_salt = HostKeccak256.keccak256(&proof.proof_bytes);
        let data = [
            &[wire::OP_INIT_STAGE][..],
            &proof_salt,
            &proof.statements_root,
            &proof.batch_count.to_le_bytes(),
            &[proof.security_tier],
            &(proof.proof_bytes.len() as u32).to_le_bytes(),
        ]
        .concat();
        let init_ix = Ix {
            program_id: exit_prog,
            accounts: vec![Meta::signer(payer), Meta::ro(active_vk), Meta::rw(stage), Meta::ro(SYSTEM_PROGRAM)],
            data,
        };
        let tx = pack_tx("Initialize note proof stage", &payer, &blockhash, &[init_ix], CALL_UNITS)?;
        return Ok(("stage_init", vec![tx]));
    }
    if stage_data.len() < wire::STAGE_STATE_OFF {
        return Err("truncated proof stage account".into());
    }
    match stage_data[wire::STAGE_PHASE] {
        wire::PHASE_WRITING => {
            let size = wire::slab_stage_size(
                stage_data[wire::STAGE_TIER],
                stage_data[wire::STAGE_LAYOUT],
                proof.proof_bytes.len(),
                wire::stage_tail_len(stage_data),
            )
            .ok_or("unknown slab stage size")?;
            if stage_data.len() < size {
                let mut txs = Vec::new();
                let start_step = stage_data.len() / wire::MAX_RESIZE_STEP;
                let end_step = size.div_ceil(wire::MAX_RESIZE_STEP);
                let steps: Vec<Ix> = (start_step..end_step)
                    .map(|i| Ix {
                        program_id: exit_prog,
                        accounts: vec![Meta::signer(payer), Meta::rw(stage)],
                        data: [&[wire::OP_WRITE_STAGE][..], &(i as u32).to_le_bytes()].concat(),
                    })
                    .collect();
                for (ci, chunk) in steps.chunks(8).enumerate() {
                    txs.push(pack_tx(format!("Allocate proof stage {}", ci + 1), &payer, &blockhash, chunk, CALL_UNITS)?);
                }
                return Ok(("stage_resize", txs));
            }
            let from = wire::stage_payload_off_for_tier(proof.security_tier).ok_or("unknown proof tier")?;
            let written = u32::from_le_bytes(stage_data[wire::STAGE_WRITTEN..wire::STAGE_WRITTEN + 4].try_into().unwrap()) as usize;
            let last = proof.proof_bytes.chunks(STAGE_CHUNK).count().saturating_sub(1);
            let mut txs = Vec::new();
            for (i, piece) in proof.proof_bytes.chunks(STAGE_CHUNK).enumerate() {
                let off = from + i * STAGE_CHUNK;
                if stage_data.get(off..off + piece.len()) != Some(piece) || (i == last && written < proof.proof_bytes.len()) {
                    let data = [&[wire::OP_WRITE_STAGE][..], &((i * STAGE_CHUNK) as u32).to_le_bytes(), piece].concat();
                    let ix = Ix { program_id: exit_prog, accounts: vec![Meta::signer(payer), Meta::rw(stage)], data };
                    txs.push(pack_tx(format!("Upload note proof chunk {}", i + 1), &payer, &blockhash, &[ix], WRITE_UNITS)?);
                }
            }
            if !txs.is_empty() {
                return Ok(("stage_write", txs));
            }
            let freeze_ix = Ix {
                program_id: exit_prog,
                accounts: vec![Meta::signer(payer), Meta::ro(active_vk), Meta::rw(stage)],
                data: vec![wire::OP_FREEZE_STAGE],
            };
            let tx = pack_tx("Freeze note proof stage", &payer, &blockhash, &[freeze_ix], HEAVY_UNITS)?;
            Ok(("stage_freeze", vec![tx]))
        }
        wire::PHASE_VERIFIED => Ok(("pay", verified()?)),
        _ => {
            let crank_ix = Ix {
                program_id: exit_prog,
                accounts: vec![Meta::ro(active_vk), Meta::rw(stage)],
                data: [&[wire::OP_VERIFY_CRANK, u8::MAX][..], &CRANK_COUNTED.to_le_bytes()].concat(),
            };
            let units = HEAVY_UNITS - (inp.crank_nonce % 20_000);
            let tx = pack_tx(format!("Verify note proof step {}", inp.crank_nonce + 1), &payer, &blockhash, &[crank_ix], units)?;
            Ok(("stage_crank", vec![tx]))
        }
    }
}

/// Helper to read `EscapeStatementV3` layout sanity (re-exported for tests).
pub fn statement_v3_item_id(st: &EscapeStatementV3) -> Address {
    st.escape_item_id
}
