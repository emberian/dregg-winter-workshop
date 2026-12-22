// SPDX-License-Identifier: AGPL-3.0-or-later
//! Conservation over some of the accounts of a slot or a span (`PARTZK02`): a section of a receipt
//! that opens accounts before and after each block against the block's bank step, and accounts for
//! their whole change by a list of steps of Solana's builtin programs.
//!
//! What [`PartialExecProof::verify`] establishes, given every block's verified signatures, the
//! shape its bank step's key was computed from and the [`BankTable`] of its verified bank proof:
//! * each account's image before and after the block is the one the bank step hashes at that address
//!   ([`super::account_proof`]), and a side given as absent is one the step's shape has no image for;
//! * the steps, applied in order from the images before, end at the images after. Each is a
//!   `SolanaLift.PartialConservation.Step`, of one of these kinds:
//!   - **an instruction** at the top level of a signed message: `Transfer` of the System program (tag
//!     2), `Transfer`, `TransferChecked` or `CloseAccount` of SPL Token or Token-2022 (tags 3, 12, 9),
//!     or any instruction of the compute budget program (tags 1 to 4), which moves nothing. Accounts
//!     named through an address lookup table are read from the table's image;
//!   - **a fee**: what a message's own fields charge its first signer ([`transaction_fee`]);
//!   - **a balance pair**: two token accounts whose changes match as one transfer's would, the
//!     source's authority a signer of a message that names it. No instruction is read: that a transfer
//!     was invoked between the two is not claimed.
//!
//!   Instructions and fees follow the block's order and none is counted twice;
//! * everything else of an opened account is as it was: owner, data, flag, and for a token account all
//!   but its balance, delegation and withheld fee.
//!
//! **Mints and lookup tables.** A `TransferChecked`'s decimals and a Token-2022 transfer's fee are the
//! mint's, and a slot's bank step holds only the accounts the slot changed, so most mints are not in it
//! and nothing in a receipt can prove what they are. The receiver takes a mint's image from a block of
//! the receipt that changed it ([`SeenAccount`]), or from what it holds ([`HeldAccounts`]), and refuses
//! a step that needs one it has in neither place. An image from another slot will do because only facts
//! that cannot change since are read from it ([`MintFacts`], [`lookup_table`]).
//!
//! What it does not establish: that a transaction holding a step succeeded (a block holds failed ones).
//!
//! The steps' arithmetic and the programs' rules are the word circuit
//! `SolanaLift.PartialConservation.partialConservationStep` (130 words, 150 AND rows, 2 products),
//! proved for all steps of all blocks at once on [`ZkSlabProver`]. The receiver computes all 72 port
//! words of a step ([`Walk`]) and the section carries none: a word of a step is either an image's or a
//! signed message's, or follows from them. The other 58 are a function of the ports (`solveTrace`), so
//! the proof keeps nothing from the receiver, and by `partialConservationRows_complete` evaluating the
//! rows on the ports ([`solve_partial_conservation_witness`]) is an equivalent check.

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::OnceLock;

use dsig_binfield::pcs::BinCommitment;
use dsig_binfield::pcs_plan::Destination;
use dsig_binfield::wire::{Reader, Writer};
use dsig_binfield::{BinTarget, BinTranscript, BinZkProfile};
use dsig_field::rng::XofRng;
use dsig_realcrypto::sha256::sha256;
use dsig_slab::hidden::{Coprocessor, HiddenProof};
use dsig_slab::intmul::{IntMulCo, IntMulProof, MulShape};
use dsig_slab::layout::Layout;
use dsig_slab::slab_circuit::{CommittedSlabTable, LoadedSlabCircuit};
use dsig_slab::wiring::{Wiring, WiringProof};
use dsig_slab::word_ops::{UniformWordBlock, WordAndCo, WordAndProof, WordBlockRef, WordCircuitBundle, WordSystem};
use dsig_slab::zk::{PlanChoice, ZkSlabError, ZkSlabOpening, ZkSlabProver, ZkSlabVerifier};

use super::account_proof::{
    AccountInfoSnapshot, BANK_REC_PACK_OFFSET, BankTable, BankWordOpeningProof, blake3_root_pack13, prove_bank_words, verify_bank_words,
};
use super::{ChangeRecords, Level};

/// Exact Lean-emitted `WPRG` v1 bytes for `SolanaLift.PartialConservation.partialConservationStep`.
pub const PARTIAL_CONSERVATION_WPRG_BYTES: &[u8] =
    include_bytes!("../../../../../solana-lift/artifacts/solana_partial_token_conservation.wprg");

/// Pinned SHA-256 hex digest of [`PARTIAL_CONSERVATION_WPRG_BYTES`] (`9,796 B`).
pub const PARTIAL_CONSERVATION_WPRG_SHA256: &str = "c91adbd11ffe7aef309e6dac947ab3bf9082a52e563ccaf971c836e980c8ca77";

/// A 32-byte account address.
pub type Key = [u8; 32];

/// The System program, `11111111111111111111111111111111`.
pub const SYSTEM_PROGRAM_ID: Key = [0; 32];

/// `SPL Token` (`TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA`).
pub const SPL_TOKEN_PROGRAM_ID: Key = [
    0x06, 0xdd, 0xf6, 0xe1, 0xd7, 0x65, 0xa1, 0x93, 0xd9, 0xcb, 0xe1, 0x46, 0xce, 0xeb, 0x79, 0xac,
    0x1c, 0xb4, 0x85, 0xed, 0x5f, 0x5b, 0x37, 0x91, 0x3a, 0x8c, 0xf5, 0x85, 0x7e, 0xff, 0x00, 0xa9,
];

/// `Token-2022` (`TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb`).
pub const TOKEN_2022_PROGRAM_ID: Key = [
    0x06, 0xdd, 0xf6, 0xe1, 0xee, 0x75, 0x8f, 0xde, 0x18, 0x42, 0x5d, 0xbc, 0xe4, 0x6c, 0xcd, 0xda,
    0xb6, 0x1a, 0xfc, 0x4d, 0x83, 0xb9, 0x0d, 0x27, 0xfe, 0xbd, 0xf9, 0x28, 0xd8, 0xa1, 0x8b, 0xfc,
];

/// `ComputeBudget111111111111111111111111111111`.
pub const COMPUTE_BUDGET_PROGRAM_ID: Key = [
    0x03, 0x06, 0x46, 0x6f, 0xe5, 0x21, 0x17, 0x32, 0xff, 0xec, 0xad, 0xba, 0x72, 0xc3, 0x9b, 0xe7,
    0xbc, 0x8c, 0xe5, 0xbb, 0xc5, 0xf7, 0x12, 0x6b, 0x2c, 0x43, 0x9b, 0x3a, 0x40, 0x00, 0x00, 0x00,
];

/// `AddressLookupTab1e1111111111111111111111111`.
pub const LOOKUP_TABLE_PROGRAM_ID: Key = [
    0x02, 0x77, 0xa6, 0xaf, 0x97, 0x33, 0x9b, 0x7a, 0xc8, 0x8d, 0x18, 0x92, 0xc9, 0x04, 0x46, 0xf5,
    0x00, 0x02, 0x30, 0x92, 0x66, 0xf6, 0x2e, 0x53, 0xc1, 0x18, 0x24, 0x49, 0x82, 0x00, 0x00, 0x00,
];

/// The programs whose signature checks a transaction pays for beside its own (`Ed25519SigVerify…`,
/// `KeccakSecp256k1…`, `Secp256r1SigVerify…`).
const PRECOMPILES: [Key; 3] = [
    [
        0x03, 0x7d, 0x46, 0xd6, 0x7c, 0x93, 0xfb, 0xbe, 0x12, 0xf9, 0x42, 0x8f, 0x83, 0x8d, 0x40, 0xff,
        0x05, 0x70, 0x74, 0x49, 0x27, 0xf4, 0x8a, 0x64, 0xfc, 0xca, 0x70, 0x44, 0x80, 0x00, 0x00, 0x00,
    ],
    [
        0x04, 0xc6, 0xfc, 0x20, 0xf0, 0x50, 0xcc, 0xf0, 0x55, 0x84, 0xd7, 0x21, 0x1c, 0x9f, 0x8c, 0xf5,
        0x9e, 0xc1, 0x47, 0x85, 0xbb, 0x16, 0x6a, 0x1e, 0x28, 0x30, 0xe8, 0x12, 0x20, 0x00, 0x00, 0x00,
    ],
    [
        0x06, 0x92, 0x0d, 0xec, 0x2f, 0xea, 0x71, 0xb5, 0xb7, 0x23, 0x81, 0x4d, 0x74, 0x2d, 0xa9, 0x03,
        0x1c, 0x83, 0xe7, 0x5f, 0xdb, 0x79, 0x5d, 0x56, 0x8e, 0x75, 0x47, 0x80, 0x20, 0x00, 0x00, 0x00,
    ],
];

/// Slots of an epoch.
const EPOCH_SLOTS: u64 = 432_000;

pub const STEP_TOTAL_WORDS: usize = 130;
pub const STEP_PORT_WORDS: usize = 72;
pub const STEP_AND_ROWS: usize = 150;

/// The words of a step before the solved ones (`SolanaLift.PartialConservation`, `0 .. 71`).
pub type Ports = [u64; STEP_PORT_WORDS];

// Port words, as `SolanaLift/PartialConservation.lean` numbers them.
pub const W_KIND: usize = 0;
pub const W_SRC_KEY: usize = 1;
pub const W_DST_KEY: usize = 5;
pub const W_SRC_PROG: usize = 9;
pub const W_DST_PROG: usize = 13;
pub const W_AUTH: usize = 17;
pub const W_AMOUNT: usize = 21;
pub const W_SRC_LAMP_PRE: usize = 22;
pub const W_DST_LAMP_PRE: usize = 23;
pub const W_SRC_MINT: usize = 24;
pub const W_DST_MINT: usize = 28;
pub const W_SRC_OWNER: usize = 32;
pub const W_ALT: usize = 36;
pub const W_ALT_TAG: usize = 40;
pub const W_SRC_STATE: usize = 41;
pub const W_DST_STATE: usize = 42;
pub const W_SRC_BAL_PRE: usize = 43;
pub const W_DST_BAL_PRE: usize = 44;
pub const W_ALLOW_PRE: usize = 45;
pub const W_SRC_WITHHELD: usize = 46;
pub const W_DST_WITHHELD_PRE: usize = 47;
pub const W_MINT_KEY: usize = 48;
pub const W_MINT_DEC: usize = 52;
pub const W_IX_DEC: usize = 53;
pub const W_BPS: usize = 54;
pub const W_MAX_FEE: usize = 55;
pub const W_HOOK: usize = 56;
pub const W_TOKEN2022: usize = 57;
pub const W_CHECKED: usize = 58;
pub const W_USE_ALT: usize = 59;
pub const W_NATIVE: usize = 60;
pub const W_SELF: usize = 61;
pub const W_DATA_LEN: usize = 62;
pub const W_BUDGET_TAG: usize = 63;
pub const W_NET: usize = 64;
pub const W_FEE: usize = 65;
pub const W_SRC_LAMP_POST: usize = 66;
pub const W_DST_LAMP_POST: usize = 67;
pub const W_SRC_BAL_POST: usize = 68;
pub const W_DST_BAL_POST: usize = 69;
pub const W_ALLOW_POST: usize = 70;
pub const W_DST_WITHHELD_POST: usize = 71;

// The kinds of step ([`W_KIND`]).
pub const KIND_SYSTEM: u64 = 0;
pub const KIND_TOKEN: u64 = 1;
pub const KIND_CLOSE: u64 = 2;
pub const KIND_BUDGET: u64 = 3;
pub const KIND_FEE: u64 = 4;

const PARTIAL_TAG: &[u8; 8] = b"PARTZK02";
const PROTOCOL_PARTIAL_ZK: &[u8] = b"panzk-zkvm/solana-builtin-conservation/v2";
const CONTEXT_PARTIAL_BANK_OPEN: &[u8] = b"panzk-zkvm/solana-partial-bank-open/v2";
const MAX_GP_RETRIES: usize = 16;

static PINNED_PARTIAL_BUNDLE: OnceLock<WordCircuitBundle> = OnceLock::new();

fn hex_lower(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

/// The step's circuit, its bytes checked against their pin once.
pub fn pinned_partial_conservation_bundle() -> Result<&'static WordCircuitBundle, String> {
    if let Some(b) = PINNED_PARTIAL_BUNDLE.get() {
        return Ok(b);
    }
    let got = hex_lower(&sha256(PARTIAL_CONSERVATION_WPRG_BYTES));
    if got != PARTIAL_CONSERVATION_WPRG_SHA256 {
        return Err(format!(
            "solana_partial_token_conservation.wprg SHA-256 is {got}, not the pinned {PARTIAL_CONSERVATION_WPRG_SHA256} (scripts/emit-all solift/transfer-wprg)"
        ));
    }
    let b = WordCircuitBundle::from_lean_wprg_bytes(PARTIAL_CONSERVATION_WPRG_BYTES)
        .map_err(|e| format!("solana_partial_token_conservation.wprg decode: {e:?}"))?;
    if b.num_words() != STEP_TOTAL_WORDS
        || b.input_words != STEP_PORT_WORDS
        || b.output_offset != W_NET
        || b.output_words != 8
        || b.and_system.num_rows() != STEP_AND_ROWS
        || b.mul_rows.len() != 2
    {
        return Err("solana_partial_token_conservation.wprg header does not match Lean spec".into());
    }
    Ok(PINNED_PARTIAL_BUNDLE.get_or_init(|| b))
}

#[inline]
pub fn pack_pubkey_words(pk: &Key) -> [u64; 4] {
    core::array::from_fn(|i| u64::from_le_bytes(pk[8 * i..8 * i + 8].try_into().unwrap()))
}

fn le_u16(d: &[u8], at: usize) -> u16 {
    u16::from_le_bytes(d[at..at + 2].try_into().unwrap())
}
fn le_u32(d: &[u8], at: usize) -> u32 {
    u32::from_le_bytes(d[at..at + 4].try_into().unwrap())
}
fn le_u64(d: &[u8], at: usize) -> u64 {
    u64::from_le_bytes(d[at..at + 8].try_into().unwrap())
}
fn key_at(d: &[u8], at: usize) -> Key {
    d[at..at + 32].try_into().unwrap()
}

// --- Images ---

/// The extensions of a Token-2022 account or mint, `(type, offset of its value, length)`: the entries
/// after byte 165, whose byte is `kind` (1 a mint, 2 an account).
fn extensions(d: &[u8], kind: u8) -> Result<Vec<(u16, usize, usize)>, String> {
    let mut out: Vec<(u16, usize, usize)> = Vec::new();
    if d.len() <= 165 {
        return Ok(out);
    }
    if d.len() == MULTISIG_BYTES {
        return Err("a multisignature account".into());
    }
    if d[165] != kind {
        return Err(format!("Token-2022 account type byte is {}, expected {kind}", d[165]));
    }
    let mut at = 166;
    while at + 4 <= d.len() {
        let (ty, len) = (le_u16(d, at), le_u16(d, at + 2) as usize);
        at += 4;
        if ty == 0 {
            break;
        }
        if at + len > d.len() {
            return Err("Token-2022 extension truncated".into());
        }
        if out.iter().any(|e| e.0 == ty) {
            return Err(format!("two Token-2022 extensions of type {ty}"));
        }
        out.push((ty, at, len));
        at += len;
    }
    Ok(out)
}

/// The data length of a multisignature account, which neither token program reads as anything else.
const MULTISIG_BYTES: usize = 355;

const EXT_TRANSFER_FEE_CONFIG: u16 = 1;
const EXT_TRANSFER_FEE_AMOUNT: u16 = 2;
const EXT_MINT_CLOSE_AUTHORITY: u16 = 3;
const EXT_TRANSFER_HOOK: u16 = 14;
const EXT_TRANSFER_HOOK_ACCOUNT: u16 = 15;

/// A token account of SPL Token or Token-2022, read from its image.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DecodedTokenAccount {
    pub is_token_2022: bool,
    pub mint: Key,
    pub owner: Key,
    pub balance: u64,
    pub delegate: Option<Key>,
    /// The delegate's address as the image has it: SPL Token leaves it behind a spent delegation.
    pub delegate_bytes: Key,
    pub state: u8,
    pub is_native: bool,
    pub delegated_amount: u64,
    pub close_authority: Option<Key>,
    pub withheld_amount: u64,
    withheld_offset: Option<usize>,
    /// The account has the extension that goes with a mint's fee or its transfer hook, so a transfer
    /// between such accounts is not known without the mint.
    pub needs_mint: bool,
}

impl DecodedTokenAccount {
    pub fn decode(snap: &AccountInfoSnapshot) -> Result<Self, String> {
        let is_token_2022 = match snap.owner {
            SPL_TOKEN_PROGRAM_ID => false,
            TOKEN_2022_PROGRAM_ID => true,
            _ => return Err("account is owned by neither SPL Token nor Token-2022".into()),
        };
        let d = &snap.data;
        if snap.executable || d.len() < 165 || (!is_token_2022 && d.len() != 165) {
            return Err(format!("not a token account: {} bytes of data", d.len()));
        }
        let option = |at: usize, what: &str| match le_u32(d, at) {
            0 => Ok(false),
            1 => Ok(true),
            t => Err(format!("invalid {what} tag {t}")),
        };
        let exts = extensions(d, 2)?;
        let withheld_offset = match exts.iter().find(|e| e.0 == EXT_TRANSFER_FEE_AMOUNT) {
            Some(&(_, at, 8)) => Some(at),
            Some(&(_, _, len)) => return Err(format!("TransferFeeAmount of {len} bytes")),
            None => None,
        };
        Ok(Self {
            is_token_2022,
            mint: key_at(d, 0),
            owner: key_at(d, 32),
            balance: le_u64(d, 64),
            delegate: option(72, "delegate")?.then(|| key_at(d, 76)),
            delegate_bytes: key_at(d, 76),
            state: d[108],
            is_native: option(109, "is_native")?,
            delegated_amount: le_u64(d, 121),
            close_authority: option(129, "close_authority")?.then(|| key_at(d, 133)),
            withheld_amount: withheld_offset.map_or(0, |at| le_u64(d, at)),
            withheld_offset,
            needs_mint: withheld_offset.is_some() || exts.iter().any(|e| e.0 == EXT_TRANSFER_HOOK_ACCOUNT),
        })
    }

    /// `post` keeps every byte of `pre` but the balance, the delegation and the withheld fee, which the
    /// steps account for. A delegation spent to zero clears the tag; SPL Token leaves the delegate's
    /// address behind it and Token-2022 zeroes it.
    fn check_frame(pre: &AccountInfoSnapshot, post: &AccountInfoSnapshot, a: &Self, b: &Self) -> Result<(), String> {
        if pre.data.len() != post.data.len() || a.withheld_offset != b.withheld_offset {
            return Err("token account's length or extensions changed".into());
        }
        let cleared = a.delegate.is_some() && b.delegate.is_none();
        if a.delegate_bytes != b.delegate_bytes && !(cleared && b.delegate_bytes == [0; 32]) {
            return Err("token account's delegate changed".into());
        }
        let mut masked = post.data.clone();
        let mut keep = |r: core::ops::Range<usize>| masked[r.clone()].copy_from_slice(&pre.data[r]);
        keep(64..108);
        keep(121..129);
        if let Some(at) = a.withheld_offset {
            keep(at..at + 8);
        }
        if masked != pre.data {
            return Err("token account changed outside its balance, delegation and withheld fee".into());
        }
        Ok(())
    }
}

/// What a transfer reads of its mint, from an image of the mint at some slot. Each fact is the mint's at
/// every slot of the image's epoch, before the image and after it, or the image is refused:
/// * the decimals are set once, when the mint is made. A mint whose close authority is set could be closed
///   and made again with others, so it is refused;
/// * a fee rate set in epoch `e` begins in epoch `e + 2` (`TransferFeeConfig` keeps the rate before it), so
///   the rate of the image's own epoch cannot change;
/// * the transfer hook's program can be set at any time by the hook's authority. A mint with a hook
///   program runs that program in every transfer and is refused by the circuit ([`W_HOOK`]); one with no
///   program but an authority is refused here.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MintFacts {
    program: Key,
    pub decimals: u8,
    /// The epoch's rate in 1/10,000 and its maximum; zero for a mint without a fee.
    pub fee_bps: u16,
    pub max_fee: u64,
    pub hook: bool,
}

impl MintFacts {
    /// The facts of the mint in `image`. `epoch`: the epoch of the steps that read it, which the image is
    /// known to be of; without one a mint with a fee is refused.
    pub fn of(image: &AccountInfoSnapshot, epoch: Option<u64>) -> Result<Self, String> {
        let d = &image.data;
        let t22 = match image.owner {
            SPL_TOKEN_PROGRAM_ID => false,
            TOKEN_2022_PROGRAM_ID => true,
            _ => return Err("the mint is owned by neither token program".into()),
        };
        if !(d.len() == 82 || (t22 && d.len() > 165)) || d[45] != 1 {
            return Err("not an initialized mint".into());
        }
        let mut f = MintFacts { program: image.owner, decimals: d[44], fee_bps: 0, max_fee: 0, hook: false };
        for (ty, at, len) in extensions(d, 1)? {
            let set = |at: usize| d[at..at + 32] != [0; 32];
            match (ty, len) {
                (EXT_TRANSFER_FEE_CONFIG, 108) => {
                    let epoch = epoch.ok_or("the mint has a fee and its image is not known to be of the steps' epoch")?;
                    let (older, newer) = (at + 72, at + 90);
                    let rate = if epoch >= le_u64(d, newer) { newer } else { older };
                    f.max_fee = le_u64(d, rate + 8);
                    f.fee_bps = le_u16(d, rate + 16);
                }
                (EXT_MINT_CLOSE_AUTHORITY, 32) => {
                    if set(at) {
                        return Err("the mint can be closed and made again".into());
                    }
                }
                (EXT_TRANSFER_HOOK, 64) => {
                    f.hook = set(at + 32);
                    if set(at) && !f.hook {
                        return Err("the mint's transfer hook can be set at any time".into());
                    }
                }
                (EXT_TRANSFER_FEE_CONFIG | EXT_MINT_CLOSE_AUTHORITY | EXT_TRANSFER_HOOK, _) => {
                    return Err(format!("mint extension {ty} of {len} bytes"));
                }
                _ => {}
            }
        }
        Ok(f)
    }
}

/// The addresses of the lookup table in `image`. A table is only ever appended to, and its address,
/// derived from the slot that made it, cannot be made again once it is closed: an entry of one image is
/// the table's entry at every slot that has it.
pub fn lookup_table(image: &AccountInfoSnapshot) -> Result<Vec<Key>, String> {
    let d = &image.data;
    if image.owner != LOOKUP_TABLE_PROGRAM_ID || d.len() < 56 || le_u32(d, 0) != 1 || (d.len() - 56) % 32 != 0 {
        return Err("not an address lookup table".into());
    }
    Ok(d[56..].chunks_exact(32).map(|k| k.try_into().unwrap()).collect())
}

/// Accounts a receiver holds beside its receipts: mints and lookup tables, each as it stood at some slot
/// of the epoch of `slot` up to `slot`, the block before the receipt's first. Like the parent bank hash
/// it holds, they are trusted: the receiver's own only when it took them from account proofs
/// ([`super::account_proof::AccountInfoProof`]) or sections it verified ([`Self::learn`]).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct HeldAccounts {
    pub slot: u64,
    pub images: BTreeMap<Key, AccountInfoSnapshot>,
}

impl HeldAccounts {
    /// Go on to hold the state after `slot`, with the accounts a verified section saw. Past an epoch's
    /// end the images held before are dropped: a mint's rate is known for the epoch of its image alone.
    pub fn learn(&mut self, slot: u64, seen: &[SeenAccount]) {
        if slot / EPOCH_SLOTS != self.slot / EPOCH_SLOTS {
            self.images.clear();
        }
        self.slot = slot;
        for s in seen {
            self.images.insert(s.image.pubkey, s.image.clone());
        }
    }
}

impl HeldAccounts {
    /// Hold the mints and lookup tables among the account changes of block `slot`, as they stand after it:
    /// for a receiver that has followed the chain through the blocks before a receipt.
    pub fn follow(&mut self, slot: u64, changes: &[AccountChange]) {
        self.learn(slot, &[]);
        for (key, _, new) in changes {
            match new {
                Some(a) if lookup_table(a).is_ok() || MintFacts::of(a, Some(slot / EPOCH_SLOTS)).is_ok() => {
                    self.images.insert(*key, a.clone());
                }
                _ => {
                    self.images.remove(key);
                }
            }
        }
    }
}

/// The mints and lookup tables steps may read, and which they did.
pub(crate) struct Known<'a> {
    images: BTreeMap<Key, &'a AccountInfoSnapshot>,
    epoch: Option<u64>,
    used: RefCell<BTreeSet<Key>>,
}

impl<'a> Known<'a> {
    /// The images `held`, then `seen` where nothing is held, for the `blocks` blocks up to `tip`.
    pub(crate) fn new(held: &'a HeldAccounts, seen: impl Iterator<Item = &'a AccountInfoSnapshot>, blocks: usize, tip: u64) -> Self {
        let epoch = tip / EPOCH_SLOTS;
        let held_epoch = held.slot / EPOCH_SLOTS == epoch;
        let mut images = BTreeMap::new();
        for s in seen {
            images.insert(s.pubkey, s);
        }
        // Held images are of the held slot's epoch; from another they are not used at all.
        if held_epoch {
            images.extend(held.images.iter().map(|(k, s)| (*k, s)));
        }
        Known { images, epoch: (held_epoch || blocks == 1).then_some(epoch), used: RefCell::default() }
    }

    fn image(&self, key: &Key, what: &str) -> Result<&'a AccountInfoSnapshot, String> {
        self.used.borrow_mut().insert(*key);
        self.images.get(key).copied().ok_or_else(|| format!("no image of the {what} {}", hex_lower(key)))
    }

    fn mint(&self, key: &Key) -> Result<MintFacts, String> {
        MintFacts::of(self.image(key, "mint")?, self.epoch)
    }

    fn table(&self, key: &Key) -> Result<Vec<Key>, String> {
        lookup_table(self.image(key, "lookup table")?)
    }
}

// --- Signed messages ---

#[derive(Clone, Debug)]
pub struct ParsedCompiledIx<'a> {
    pub program_idx: u8,
    pub accounts: &'a [u8],
    pub data: &'a [u8],
}

/// A transaction's message: legacy, v0 or v1 (SIMD-0385).
#[derive(Clone, Debug)]
pub struct ParsedSolanaMessage<'a> {
    pub num_required_signatures: usize,
    pub static_keys: Vec<Key>,
    pub instructions: Vec<ParsedCompiledIx<'a>>,
    /// The accounts loaded from lookup tables, which follow the static keys: table and entry.
    pub loaded: Vec<(Key, u8)>,
    /// A v1 message states its whole priority fee, in lamports; others set a price by instruction.
    pub priority_fee: Option<u64>,
}

struct Bytes<'a>(&'a [u8]);

impl<'a> Bytes<'a> {
    fn take(&mut self, n: usize) -> Result<&'a [u8], String> {
        let (a, b) = self.0.split_at_checked(n).ok_or("message truncated")?;
        self.0 = b;
        Ok(a)
    }
    fn byte(&mut self) -> Result<u8, String> {
        Ok(self.take(1)?[0])
    }
    fn short_vec(&mut self) -> Result<usize, String> {
        let mut v = 0usize;
        for shift in [0, 7, 14] {
            let b = self.byte()? as usize;
            v |= (b & 0x7f) << shift;
            if b < 0x80 {
                return Ok(v);
            }
        }
        Err("short_vec exceeds 3 bytes".into())
    }
    fn keys(&mut self, n: usize) -> Result<Vec<Key>, String> {
        Ok(self.take(32 * n)?.chunks_exact(32).map(|c| c.try_into().unwrap()).collect())
    }
}

/// Parse a transaction's signed message to its exact end.
pub fn parse_solana_message(msg: &[u8]) -> Result<ParsedSolanaMessage<'_>, String> {
    let first = *msg.first().ok_or("empty transaction message")?;
    if first == 0x81 {
        return parse_v1(msg);
    }
    let mut r = Bytes(msg);
    let v0 = first & 0x80 != 0;
    if v0 && r.byte()? != 0x80 {
        return Err(format!("unsupported message version {}", first & 0x7f));
    }
    let num_required_signatures = r.take(3)?[0] as usize;
    let n = r.short_vec()?;
    let static_keys = r.keys(n)?;
    r.take(32)?; // the recent blockhash
    let mut instructions = Vec::new();
    for _ in 0..r.short_vec()? {
        let program_idx = r.byte()?;
        let n = r.short_vec()?;
        let accounts = r.take(n)?;
        let n = r.short_vec()?;
        instructions.push(ParsedCompiledIx { program_idx, accounts, data: r.take(n)? });
    }
    let (mut writable, mut readonly) = (Vec::new(), Vec::new());
    if v0 {
        for _ in 0..r.short_vec()? {
            let table: Key = r.take(32)?.try_into().unwrap();
            for list in [&mut writable, &mut readonly] {
                let n = r.short_vec()?;
                list.extend(r.take(n)?.iter().map(|&i| (table, i)));
            }
        }
    }
    writable.extend(readonly);
    finish_message(r, ParsedSolanaMessage { num_required_signatures, static_keys, instructions, loaded: writable, priority_fee: None })
}

/// A v1 message: version, header, the mask of the fields it sets, lifetime, counts, keys, those fields'
/// words, the instructions' headers, then their accounts and data.
fn parse_v1(msg: &[u8]) -> Result<ParsedSolanaMessage<'_>, String> {
    let mut r = Bytes(msg);
    r.byte()?;
    let num_required_signatures = r.take(3)?[0] as usize;
    let mask = le_u32(r.take(4)?, 0);
    r.take(32)?;
    let (n_ix, n_keys) = (r.byte()? as usize, r.byte()? as usize);
    let static_keys = r.keys(n_keys)?;
    // Bits 0 and 1 together are the two words of the priority fee; 2, 3 and 4 one word each.
    if mask >> 5 != 0 || mask & 3 == 1 || mask & 3 == 2 {
        return Err(format!("v1 message with fields {mask:#x}"));
    }
    let fields = r.take(4 * mask.count_ones() as usize)?;
    let priority_fee = Some(if mask & 3 == 3 { le_u64(fields, 0) } else { 0 });
    let heads: Vec<&[u8]> = (0..n_ix).map(|_| r.take(4)).collect::<Result<_, _>>()?;
    let instructions = heads
        .iter()
        .map(|h| {
            let accounts = r.take(h[1] as usize)?;
            Ok(ParsedCompiledIx { program_idx: h[0], accounts, data: r.take(le_u16(h, 2) as usize)? })
        })
        .collect::<Result<_, String>>()?;
    finish_message(r, ParsedSolanaMessage { num_required_signatures, static_keys, instructions, loaded: Vec::new(), priority_fee })
}

fn finish_message<'a>(r: Bytes<'_>, m: ParsedSolanaMessage<'a>) -> Result<ParsedSolanaMessage<'a>, String> {
    if !r.0.is_empty() {
        return Err("trailing bytes in signed transaction message".into());
    }
    if m.num_required_signatures == 0 || m.num_required_signatures > m.static_keys.len() {
        return Err("the message's signers are not among its keys".into());
    }
    Ok(m)
}

/// The fee a message's payer is charged, in lamports: 5,000 a signature and the priority fee, which a v1
/// message states and any other sets as a price in millionths of a lamport for each compute unit of its
/// limit, rounded up. Refused where the message leaves a term to the runtime: a price with no limit, or
/// signatures checked by a precompile.
pub fn transaction_fee(msg: &ParsedSolanaMessage<'_>) -> Result<u64, String> {
    let (mut price, mut limit) = (0u64, None);
    for ix in &msg.instructions {
        let Some(program) = msg.static_keys.get(ix.program_idx as usize) else { continue };
        if PRECOMPILES.contains(program) {
            return Err("the message pays for a precompile's signatures".into());
        }
        if *program == COMPUTE_BUDGET_PROGRAM_ID {
            match (ix.data.first(), ix.data.len()) {
                (Some(2), 5) => limit = Some(le_u32(ix.data, 1).min(1_400_000)),
                (Some(3), 9) => price = le_u64(ix.data, 1),
                _ => {}
            }
        }
    }
    let priority = match (msg.priority_fee, price, limit) {
        (Some(fee), _, _) => fee,
        (None, 0, _) => 0,
        (None, p, Some(l)) => u64::try_from((p as u128 * l as u128).div_ceil(1_000_000)).map_err(|_| "the priority fee passes 64 bits")?,
        (None, _, None) => return Err("the message sets a price and no compute unit limit".into()),
    };
    priority.checked_add(5_000 * msg.num_required_signatures as u64).ok_or("the fee passes 64 bits".into())
}

/// A signature as a verified statement returns it: signer, signature, message.
pub type SignedItem = (Key, [u8; 64], Vec<u8>);

/// The message signature `at` of the block signs, and the block index of its transaction's first
/// signature: the transaction's signatures are the consecutive items of its required signers on that
/// message.
fn signed_message(items: &[SignedItem], at: usize) -> Result<(usize, ParsedSolanaMessage<'_>), String> {
    let (signer, _, msg) = items.get(at).ok_or_else(|| format!("signature {at} of a block of {}", items.len()))?;
    let parsed = parse_solana_message(msg)?;
    let signers = &parsed.static_keys[..parsed.num_required_signatures];
    let first = signers
        .iter()
        .position(|k| k == signer)
        .and_then(|p| at.checked_sub(p))
        .ok_or("the signature's key is not a signer of its message")?;
    let whole = items
        .get(first..first + signers.len())
        .is_some_and(|run| run.iter().zip(signers).all(|((key, _, m), signer)| key == signer && m == msg));
    if !whole {
        return Err("the block's signatures are not its message's signers in order".into());
    }
    Ok((first, parsed))
}

/// What a step does, its accounts by address.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Act {
    System { src: Key, dst: Key, amount: u64 },
    /// `checked`: the mint and decimals a `TransferChecked` names.
    Token { program: Key, src: Key, dst: Key, auth: Key, amount: u64, checked: Option<(Key, u8)> },
    Close { program: Key, src: Key, dst: Key, auth: Key },
    Budget { tag: u8 },
    Fee { payer: Key, amount: u64 },
}

impl Act {
    /// The accounts it reads and writes, source first; one twice when they are the same.
    pub(crate) fn accounts(&self) -> Option<[Key; 2]> {
        match *self {
            Act::System { src, dst, .. } | Act::Token { src, dst, .. } | Act::Close { src, dst, .. } => Some([src, dst]),
            Act::Fee { payer, .. } => Some([payer, payer]),
            Act::Budget { .. } => None,
        }
    }
}

/// The step instruction `ix` of `msg` is, or why it is none.
pub(crate) fn instruction_act(msg: &ParsedSolanaMessage<'_>, ix: usize, known: &Known<'_>) -> Result<Act, String> {
    let ix = msg.instructions.get(ix).ok_or_else(|| format!("instruction {ix} out of range"))?;
    let program = *msg.static_keys.get(ix.program_idx as usize).ok_or("the instruction's program is not among the message's own keys")?;
    let d = ix.data;
    let named = |k: usize| ix.accounts.get(k).map(|&i| i as usize).ok_or("the instruction names too few accounts");
    let account = |k: usize| -> Result<Key, String> {
        let i = named(k)?;
        if let Some(key) = msg.static_keys.get(i) {
            return Ok(*key);
        }
        let (table, entry) = msg.loaded.get(i - msg.static_keys.len()).ok_or("the instruction names an account the message does not")?;
        known.table(table)?.get(*entry as usize).copied().ok_or("the lookup table's image has no such entry".into())
    };
    let signer = |k: usize| -> Result<Key, String> {
        if named(k)? < msg.num_required_signatures { account(k) } else { Err("instruction authority is not a signer".into()) }
    };
    match (program, d.first()) {
        (SYSTEM_PROGRAM_ID, Some(2)) if d.len() == 12 && d[1..4] == [0; 3] => {
            Ok(Act::System { src: signer(0)?, dst: account(1)?, amount: le_u64(d, 4) })
        }
        (SPL_TOKEN_PROGRAM_ID | TOKEN_2022_PROGRAM_ID, Some(3)) if d.len() == 9 => {
            Ok(Act::Token { program, src: account(0)?, dst: account(1)?, auth: signer(2)?, amount: le_u64(d, 1), checked: None })
        }
        (SPL_TOKEN_PROGRAM_ID | TOKEN_2022_PROGRAM_ID, Some(12)) if d.len() == 10 => Ok(Act::Token {
            program,
            src: account(0)?,
            dst: account(2)?,
            auth: signer(3)?,
            amount: le_u64(d, 1),
            checked: Some((account(1)?, d[9])),
        }),
        (SPL_TOKEN_PROGRAM_ID | TOKEN_2022_PROGRAM_ID, Some(9)) if d.len() == 1 => {
            Ok(Act::Close { program, src: account(0)?, dst: account(1)?, auth: signer(2)? })
        }
        (COMPUTE_BUDGET_PROGRAM_ID, Some(&tag)) => Ok(Act::Budget { tag }),
        _ => Err("not an instruction this section covers".into()),
    }
}

// --- Accounts through the steps ---

/// An account as the steps so far leave it.
#[derive(Clone, Debug)]
pub(crate) struct Running {
    pub(crate) lamports: u64,
    owner: Key,
    data_len: usize,
    pub(crate) token: Option<DecodedTokenAccount>,
    /// It does not exist, or did not before some step paid it: no data, and the System program's.
    empty: bool,
    used: bool,
    /// The account of a balance pair, which no other step may touch.
    paired: bool,
}

impl Running {
    pub(crate) fn of(pre: Option<&AccountInfoSnapshot>) -> Self {
        match pre {
            None => Running { lamports: 0, owner: SYSTEM_PROGRAM_ID, data_len: 0, token: None, empty: true, used: false, paired: false },
            Some(a) => Running {
                lamports: a.lamports,
                owner: a.owner,
                data_len: a.data.len(),
                token: DecodedTokenAccount::decode(a).ok(),
                empty: false,
                used: false,
                paired: false,
            },
        }
    }

    /// The account ends as `post`, having started as `pre`.
    fn ends_at(&self, pre: Option<&AccountInfoSnapshot>, post: Option<&AccountInfoSnapshot>) -> Result<(), String> {
        let Some(post) = post else {
            return if self.lamports == 0 { Ok(()) } else { Err(format!("final state holds {} lamports, and the account is gone", self.lamports)) };
        };
        if post.lamports != self.lamports || self.lamports == 0 {
            return Err(format!("final state holds {} lamports, the image after {}", self.lamports, post.lamports));
        }
        let pre = match pre {
            Some(pre) if !self.empty => pre,
            _ => {
                return if post.owner == SYSTEM_PROGRAM_ID && post.data.is_empty() && !post.executable {
                    Ok(())
                } else {
                    Err("an account made in the block is not an empty one of the System program".into())
                };
            }
        };
        if post.owner != pre.owner || post.executable != pre.executable {
            return Err("the account's owner or executable flag changed".into());
        }
        let Some(now) = &self.token else {
            return if post.data == pre.data { Ok(()) } else { Err("the account's data changed".into()) };
        };
        let (a, b) = (DecodedTokenAccount::decode(pre)?, DecodedTokenAccount::decode(post)?);
        DecodedTokenAccount::check_frame(pre, post, &a, &b)?;
        let state = |t: &DecodedTokenAccount| (t.balance, t.delegate, t.delegated_amount, t.withheld_amount);
        if state(now) != state(&b) {
            return Err(format!("final state {:?} is not the image after's {:?}", state(now), state(&b)));
        }
        Ok(())
    }
}

/// The ports of `act` on the accounts `src` and `dst` (one account twice in a step on itself), with the
/// words after the step as its kind computes them, wrapping: which steps are allowed is for the circuit's
/// rows alone to say.
pub(crate) fn step_ports(act: &Act, src: &Running, dst: &Running, known: &Known<'_>) -> Result<Ports, String> {
    let mut p = [0u64; STEP_PORT_WORDS];
    let key = |p: &mut Ports, at: usize, k: &Key| p[at..at + 4].copy_from_slice(&pack_pubkey_words(k));
    if let Act::Budget { tag } = *act {
        (p[W_KIND], p[W_SELF], p[W_BUDGET_TAG]) = (KIND_BUDGET, 1, tag as u64);
        return Ok(p);
    }
    let [s, d] = act.accounts().expect("only a compute budget step names no account");
    let own = s == d;
    p[W_SELF] = u64::from(own);
    key(&mut p, W_SRC_KEY, &s);
    key(&mut p, W_DST_KEY, &d);
    key(&mut p, W_SRC_PROG, &src.owner);
    key(&mut p, W_DST_PROG, &dst.owner);
    (p[W_SRC_LAMP_PRE], p[W_DST_LAMP_PRE]) = (src.lamports, dst.lamports);
    let token = |r: &Running, program: &Key, what: &str| -> Result<DecodedTokenAccount, String> {
        if r.owner != *program {
            return Err(format!("the {what} is not the instruction's program's"));
        }
        r.token.clone().ok_or(format!("the {what} is not a token account"))
    };
    let moved = |v: u64| if own { 0 } else { v };
    let (mut out, mut into) = (0, 0);
    match act {
        Act::Budget { .. } => unreachable!("returned above"),
        Act::System { amount, .. } => {
            p[W_KIND] = KIND_SYSTEM;
            key(&mut p, W_AUTH, &s);
            p[W_DATA_LEN] = src.data_len as u64;
            (p[W_AMOUNT], p[W_NET]) = (*amount, *amount);
            (out, into) = (moved(*amount), moved(*amount));
        }
        Act::Fee { amount, .. } => {
            p[W_KIND] = KIND_FEE;
            key(&mut p, W_AUTH, &s);
            (p[W_AMOUNT], p[W_NET]) = (*amount, *amount);
            out = *amount;
        }
        Act::Token { program, auth, amount, checked, .. } => {
            let (a, b) = (token(src, program, "source")?, token(dst, program, "destination")?);
            let mint = checked.map_or(a.mint, |(m, _)| m);
            let facts = if checked.is_some() || a.needs_mint || b.needs_mint { Some(known.mint(&mint)?) } else { None };
            if facts.is_some_and(|f| f.program != *program) {
                return Err("the mint is another program's".into());
            }
            let by_delegate = a.delegate == Some(*auth);
            p[W_KIND] = KIND_TOKEN;
            key(&mut p, W_AUTH, auth);
            key(&mut p, W_SRC_MINT, &a.mint);
            key(&mut p, W_DST_MINT, &b.mint);
            key(&mut p, W_MINT_KEY, &mint);
            key(&mut p, W_SRC_OWNER, &a.owner);
            key(&mut p, W_ALT, &a.delegate_bytes);
            (p[W_ALT_TAG], p[W_USE_ALT]) = (u64::from(a.delegate.is_some()), u64::from(by_delegate));
            (p[W_SRC_STATE], p[W_DST_STATE]) = (a.state as u64, b.state as u64);
            (p[W_SRC_BAL_PRE], p[W_DST_BAL_PRE]) = (a.balance, b.balance);
            (p[W_ALLOW_PRE], p[W_SRC_WITHHELD], p[W_DST_WITHHELD_PRE]) = (a.delegated_amount, a.withheld_amount, b.withheld_amount);
            (p[W_TOKEN2022], p[W_NATIVE]) = (u64::from(a.is_token_2022), u64::from(a.is_native));
            if let Some(f) = facts {
                (p[W_MINT_DEC], p[W_BPS], p[W_MAX_FEE], p[W_HOOK]) = (f.decimals as u64, f.fee_bps as u64, f.max_fee, u64::from(f.hook));
            }
            if let Some((_, dec)) = checked {
                (p[W_CHECKED], p[W_IX_DEC]) = (1, *dec as u64);
            }
            let fee = u64::try_from((*amount as u128 * p[W_BPS] as u128).div_ceil(10_000)).unwrap_or(u64::MAX).min(p[W_MAX_FEE]);
            let net = amount.wrapping_sub(fee);
            (p[W_AMOUNT], p[W_NET], p[W_FEE]) = (*amount, net, fee);
            p[W_SRC_BAL_POST] = a.balance.wrapping_sub(moved(*amount));
            p[W_DST_BAL_POST] = b.balance.wrapping_add(moved(net));
            p[W_ALLOW_POST] = a.delegated_amount.wrapping_sub(if by_delegate { moved(*amount) } else { 0 });
            p[W_DST_WITHHELD_POST] = b.withheld_amount.wrapping_add(moved(fee));
            if a.is_native {
                (out, into) = (moved(*amount), moved(net));
            }
        }
        Act::Close { program, auth, .. } => {
            let a = token(src, program, "closed account")?;
            p[W_KIND] = KIND_CLOSE;
            key(&mut p, W_AUTH, auth);
            key(&mut p, W_SRC_MINT, &a.mint);
            key(&mut p, W_SRC_OWNER, &a.owner);
            key(&mut p, W_ALT, &a.close_authority.unwrap_or_default());
            let by = u64::from(a.close_authority.is_some());
            (p[W_ALT_TAG], p[W_USE_ALT]) = (by, by);
            (p[W_SRC_STATE], p[W_SRC_BAL_PRE], p[W_SRC_WITHHELD]) = (a.state as u64, a.balance, a.withheld_amount);
            (p[W_ALLOW_PRE], p[W_ALLOW_POST]) = (a.delegated_amount, a.delegated_amount);
            (p[W_TOKEN2022], p[W_NATIVE]) = (u64::from(a.is_token_2022), u64::from(a.is_native));
            (out, into) = (src.lamports, src.lamports);
        }
    }
    p[W_SRC_LAMP_POST] = src.lamports.wrapping_sub(out);
    p[W_DST_LAMP_POST] = dst.lamports.wrapping_add(into);
    Ok(p)
}

/// Move the accounts of `act` (`s` and `d` among `all`) to the words after its step `p`.
pub(crate) fn advance(act: &Act, p: &Ports, all: &mut [Running], s: usize, d: usize) {
    if s != d {
        all[d].lamports = p[W_DST_LAMP_POST];
    }
    all[s].lamports = p[W_SRC_LAMP_POST];
    (all[s].used, all[d].used) = (true, true);
    match act {
        Act::Token { .. } if s != d => {
            if let Some(t) = &mut all[s].token {
                (t.balance, t.delegated_amount) = (p[W_SRC_BAL_POST], p[W_ALLOW_POST]);
                // The transfer that spends the last of an allowance clears the delegation.
                if p[W_USE_ALT] == 1 && t.delegated_amount == 0 {
                    t.delegate = None;
                }
            }
            if let Some(t) = &mut all[d].token {
                (t.balance, t.withheld_amount) = (p[W_DST_BAL_POST], p[W_DST_WITHHELD_POST]);
            }
        }
        Act::Close { .. } => {
            let used = Running { used: true, ..Running::of(None) };
            all[s] = used;
        }
        _ => {}
    }
}

// --- The section ---

/// One step of a block ([`Act`] says what it does; the receiver reads that from the message).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Step {
    /// The fee of the transaction whose first signature is the block's `sig`th.
    Fee { sig: u32 },
    /// The transaction's top-level instruction `ix`.
    Instruction { sig: u32, ix: u16 },
    /// Accounts `src` and `dst` of the section changed as by one transfer; `sig` is the signature of the
    /// source's authority.
    Pair { sig: u32, src: u16, dst: u16 },
}

/// One account across a block, its images opened in the block's bank step: `None` where it does not exist.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OpenedAccount {
    /// Which of the bank step's changes it is ([`super::BankRecords::changes`]).
    pub change: usize,
    pub pre: Option<AccountInfoSnapshot>,
    pub post: Option<AccountInfoSnapshot>,
}

impl OpenedAccount {
    fn key(&self) -> Option<Key> {
        match (&self.pre, &self.post) {
            (Some(a), Some(b)) if a.pubkey != b.pubkey => None,
            (Some(a), _) | (None, Some(a)) => Some(a.pubkey),
            (None, None) => None,
        }
    }
}

/// A mint or lookup table a block changed, opened in its bank step for the steps that read it: as it
/// stands after the block, or before it when the block removed it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SeenAccount {
    pub block: u16,
    pub change: usize,
    pub image: AccountInfoSnapshot,
}

/// One block's part of a section. Accounts are in the order of their addresses.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BlockSection {
    /// The block's place among the receipt's.
    pub block: u16,
    pub accounts: Vec<OpenedAccount>,
    pub steps: Vec<Step>,
}

/// What a receipt's section says before it is proved ([`extract_conservation`]).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Section {
    pub seen: Vec<SeenAccount>,
    pub blocks: Vec<BlockSection>,
}

/// The proof that every step's words satisfy the circuit, on public ports.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BatchedConservationZkProof {
    pub word_proof: HiddenProof<WordAndProof>,
    pub mul_proof: HiddenProof<IntMulProof>,
    pub wiring_proof: HiddenProof<WiringProof>,
    pub opening: ZkSlabOpening,
}

/// The conservation section of a slot or span receipt (`PARTZK02`); the module's header says what it
/// shows.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PartialExecProof {
    pub seen: Vec<SeenAccount>,
    pub blocks: Vec<BlockSection>,
    /// For each of `blocks`, one opening of all its images in its bank step.
    pub bank_openings: Vec<BankWordOpeningProof>,
    pub conservation_zk: BatchedConservationZkProof,
}

/// What a receiver has of a block once its bank proof is verified.
pub struct BlockView<'a> {
    pub items: &'a [SignedItem],
    /// [`super::BankRecords::changes`] of the shape the block's key was computed from.
    pub changes: Vec<ChangeRecords>,
    pub circuit: &'a LoadedSlabCircuit,
    pub bank: BankTable,
}

/// What a verified [`PartialExecProof`] covers.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct PartialVerifyStats {
    pub covered_accounts: usize,
    /// Mints and lookup tables opened for the steps that read them.
    pub seen_accounts: usize,
    pub steps: usize,
    pub system_transfers: usize,
    /// Signed transfers of each token program.
    pub spl_transfers: usize,
    pub token2022_transfers: usize,
    pub closes: usize,
    pub budget_instructions: usize,
    pub fees: usize,
    pub balance_pairs: usize,
    /// Of the transfers and pairs: with a withheld fee, and from an account to itself.
    pub fee_withholding_transfers: usize,
    pub self_transfers: usize,
    /// Transactions every top-level instruction of which, and whose fee, is a step.
    pub whole_transactions: usize,
}

impl core::fmt::Display for PartialVerifyStats {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(
            f,
            "{} accounts ({} mints and tables seen), {} steps: {} System, {} SPL Token, {} Token-2022 transfers, {} closes, {} compute budget, {} fees, {} balance pairs; {} with a withheld fee, {} to itself; {} whole transactions",
            self.covered_accounts,
            self.seen_accounts,
            self.steps,
            self.system_transfers,
            self.spl_transfers,
            self.token2022_transfers,
            self.closes,
            self.budget_instructions,
            self.fees,
            self.balance_pairs,
            self.fee_withholding_transfers,
            self.self_transfers,
            self.whole_transactions,
        )
    }
}

/// A block's steps applied to its accounts: the walk prover and receiver both make.
struct Walk<'a> {
    known: &'a Known<'a>,
    ports: Vec<Ports>,
    stats: PartialVerifyStats,
}

impl Walk<'_> {
    fn block(&mut self, items: &[SignedItem], b: &BlockSection) -> Result<(), String> {
        let mut index = BTreeMap::new();
        let mut last: Option<Key> = None;
        for (i, a) in b.accounts.iter().enumerate() {
            let key = a.key().ok_or("an opened account has no image, or images of two addresses")?;
            if last.is_some_and(|l| l >= key) {
                return Err("opened accounts are not in the order of their addresses".into());
            }
            last = Some(key);
            index.insert(key, i);
        }
        let mut all: Vec<Running> = b.accounts.iter().map(|a| Running::of(a.pre.as_ref())).collect();
        // Fees and instructions in the block's order, a transaction's fee first; then pairs by source.
        let mut order: Option<(bool, u32, u32)> = None;
        // The transaction of the last step: its first signature, its message and the steps it has had.
        let mut tx: Option<(u32, ParsedSolanaMessage<'_>, usize, bool)> = None;
        for (n, step) in b.steps.iter().enumerate() {
            let place = match *step {
                Step::Fee { sig } => (false, sig, 0),
                Step::Instruction { sig, ix } => (false, sig, 1 + ix as u32),
                Step::Pair { src, .. } => (true, src as u32, 0),
            };
            if order.is_some_and(|o| place <= o) {
                return Err(format!("step {n} is out of order or repeated"));
            }
            order = Some(place);
            let e = |e: String| format!("step {n}: {e}");
            let act = match *step {
                Step::Fee { sig } | Step::Instruction { sig, .. } => {
                    if tx.as_ref().is_none_or(|t| t.0 != sig) {
                        let (first, msg) = signed_message(items, sig as usize).map_err(e)?;
                        if first != sig as usize {
                            return Err(e("not its transaction's first signature".into()));
                        }
                        tx = Some((sig, msg, 0, false));
                    }
                    let (_, msg, instructions, fee) = tx.as_mut().expect("set above");
                    let act = match *step {
                        Step::Instruction { ix, .. } => {
                            *instructions += 1;
                            instruction_act(msg, ix as usize, self.known).map_err(e)?
                        }
                        _ => {
                            *fee = true;
                            Act::Fee { payer: msg.static_keys[0], amount: transaction_fee(msg).map_err(e)? }
                        }
                    };
                    self.stats.whole_transactions += usize::from(*fee && *instructions > 0 && *instructions == msg.instructions.len());
                    act
                }
                Step::Pair { sig, src, dst } => pair_act(items, sig, b, src, dst, &all, self.known).map_err(e)?,
            };
            let at = |key: &Key| index.get(key).copied().ok_or_else(|| e(format!("account {} is not opened", hex_lower(key))));
            let (s, d) = match act.accounts() {
                Some([s, d]) => (at(&s)?, at(&d)?),
                None => (usize::MAX, usize::MAX),
            };
            let none = Running::of(None);
            let read = |i: usize| all.get(i).unwrap_or(&none);
            if read(s).paired || read(d).paired {
                return Err(e("another step touches a balance pair's account".into()));
            }
            let p = step_ports(&act, read(s), read(d), self.known).map_err(e)?;
            if s != usize::MAX {
                advance(&act, &p, &mut all, s, d);
            }
            if matches!(step, Step::Pair { .. }) {
                (all[s].paired, all[d].paired) = (true, true);
            }
            self.count(step, &act, &p);
            self.ports.push(p);
        }
        for (i, (r, a)) in all.iter().zip(&b.accounts).enumerate() {
            if !r.used {
                return Err(format!("opened account {i} is in no step"));
            }
            r.ends_at(a.pre.as_ref(), a.post.as_ref()).map_err(|e| format!("account {i}: {e}"))?;
        }
        self.stats.covered_accounts += b.accounts.len();
        Ok(())
    }

    fn count(&mut self, step: &Step, act: &Act, p: &Ports) {
        let s = &mut self.stats;
        s.steps += 1;
        let which = match (step, act) {
            (Step::Pair { .. }, _) => &mut s.balance_pairs,
            (_, Act::System { .. }) => &mut s.system_transfers,
            (_, Act::Token { program, .. }) if *program == TOKEN_2022_PROGRAM_ID => &mut s.token2022_transfers,
            (_, Act::Token { .. }) => &mut s.spl_transfers,
            (_, Act::Close { .. }) => &mut s.closes,
            (_, Act::Budget { .. }) => &mut s.budget_instructions,
            (_, Act::Fee { .. }) => &mut s.fees,
        };
        *which += 1;
        s.fee_withholding_transfers += usize::from(p[W_FEE] > 0);
        s.self_transfers += usize::from(p[W_SELF] == 1 && matches!(act, Act::System { .. } | Act::Token { .. }));
    }
}

/// The transfer a balance pair is as good as: all its source lost, by the key of signature `sig`, whose
/// message names the source.
fn pair_act(items: &[SignedItem], sig: u32, b: &BlockSection, src: u16, dst: u16, all: &[Running], known: &Known<'_>) -> Result<Act, String> {
    let (Some(s), Some(d)) = (b.accounts.get(src as usize), b.accounts.get(dst as usize)) else {
        return Err("a pair's account is out of range".into());
    };
    let (Some(from), Some(to)) = (s.key(), d.key()) else { return Err("a pair's account has no image".into()) };
    if src == dst || all[src as usize].used || all[dst as usize].used {
        return Err("another step touches a balance pair's account".into());
    }
    let (_, msg) = signed_message(items, sig as usize)?;
    let named = msg.static_keys.contains(&from)
        || msg.loaded.iter().any(|(t, i)| known.table(t).is_ok_and(|t| t.get(*i as usize) == Some(&from)));
    if !named {
        return Err("the signed message does not name the pair's source".into());
    }
    let (Some(pre), Some(post)) = (&s.pre, &s.post) else { return Err("a pair's source is made or removed".into()) };
    let (a, z) = (DecodedTokenAccount::decode(pre)?, DecodedTokenAccount::decode(post)?);
    let amount = a.balance.checked_sub(z.balance).ok_or("a pair's source gained tokens")?;
    Ok(Act::Token { program: pre.owner, src: from, dst: to, auth: items[sig as usize].0, amount, checked: None })
}

// --- The circuit proof ---

/// The words of a step from its ports, refused unless they satisfy the circuit.
pub fn solve_partial_conservation_witness(bundle: &WordCircuitBundle, ports: &Ports) -> Result<[u64; STEP_TOTAL_WORDS], String> {
    let w = solve_trace(ports);
    if !bundle.eval_check(&w) {
        return Err("the step breaks a rule of Lean partialConservationRows".into());
    }
    Ok(w)
}

/// `SolanaLift.PartialConservation.solveTrace`.
fn solve_trace(g: &Ports) -> [u64; STEP_TOTAL_WORDS] {
    let mask = |b: bool| if b { u64::MAX } else { 0 };
    let pick = |b: bool, v: u64| if b { v } else { 0 };
    let kind = |k: u64| g[W_KIND] == k;
    let x = g[W_AMOUNT] as u128 * g[W_BPS] as u128;
    let q = x.div_ceil(10_000);
    let whole = q.wrapping_mul(10_000);
    let r = whole.wrapping_sub(x) as u64;
    let capped = (g[W_MAX_FEE] as u128) < q;
    let other = if capped { q as u64 } else { g[W_MAX_FEE] };
    let d01 = (g[1] ^ g[5]) | (g[2] ^ g[6]);
    let d23 = (g[3] ^ g[7]) | (g[4] ^ g[8]);
    let nz = d01 | d23 | g[W_SELF];
    let apart = g[W_SELF] != 1;
    let (amt, net, fee) = (pick(apart, g[W_AMOUNT]), pick(apart, g[W_NET]), pick(apart, g[W_FEE]));
    let native = g[W_NATIVE] == 1;
    let carries = kind(KIND_SYSTEM) || (kind(KIND_TOKEN) && native);
    let by_alt = g[W_USE_ALT] == 1;
    let (tok, close) = (kind(KIND_TOKEN), kind(KIND_CLOSE));
    let one_tok = u64::from(tok);
    let budget = u64::from(kind(KIND_BUDGET));

    let mut w = [0u64; STEP_TOTAL_WORDS];
    w[..STEP_PORT_WORDS].copy_from_slice(g);
    w[STEP_PORT_WORDS..].copy_from_slice(&[
        1,
        10_000,
        9_999,
        4,
        mask(tok),
        mask(close),
        mask(kind(KIND_BUDGET)),
        mask(kind(KIND_FEE)),
        mask(g[W_TOKEN2022] == 1),
        mask(g[W_CHECKED] == 1),
        mask(by_alt),
        mask(native),
        mask(!apart),
        mask(capped),
        d01,
        d23,
        d01 | d23,
        nz,
        nz.wrapping_sub(1),
        x as u64,
        (x >> 64) as u64,
        q as u64,
        whole as u64,
        (whole >> 64) as u64,
        r,
        9_999u64.wrapping_sub(r),
        10_000u64.wrapping_sub(g[W_BPS]),
        ((x as u64 as u128 + r as u128) >> 64) as u64,
        other,
        other.wrapping_sub(g[W_FEE]),
        amt,
        net,
        fee,
        pick(tok, amt),
        pick(close, g[W_SRC_BAL_PRE]),
        pick(tok, amt) ^ pick(close, g[W_SRC_BAL_PRE]),
        pick(tok, net),
        pick(tok, g[W_AMOUNT]),
        g[W_SRC_BAL_PRE].wrapping_sub(pick(tok, g[W_AMOUNT])),
        pick(kind(KIND_SYSTEM), g[W_AMOUNT]),
        g[W_SRC_LAMP_PRE].wrapping_sub(pick(kind(KIND_SYSTEM), g[W_AMOUNT])),
        pick(by_alt, g[W_AMOUNT]),
        g[W_ALLOW_PRE].wrapping_sub(pick(by_alt, g[W_AMOUNT])),
        pick(by_alt, amt),
        mask(tok && native),
        pick(carries, amt),
        pick(close, g[W_SRC_LAMP_PRE]),
        pick(kind(KIND_FEE), g[W_AMOUNT]),
        pick(carries, amt) ^ pick(close, g[W_SRC_LAMP_PRE]) ^ pick(kind(KIND_FEE), g[W_AMOUNT]),
        pick(carries, net),
        pick(carries, net) ^ pick(close, g[W_SRC_LAMP_PRE]),
        mask(close && !native),
        one_tok,
        g[W_SRC_LAMP_POST].wrapping_sub(one_tok),
        g[W_DST_LAMP_PRE].wrapping_sub(one_tok),
        budget,
        g[W_BUDGET_TAG].wrapping_sub(budget),
        4u64.wrapping_sub(g[W_BUDGET_TAG]),
    ]);
    w
}

/// Words from one step's first to the next's: a power of two, for which the receiver evaluates the
/// repeated rows once.
const STEP_STRIDE: usize = 256;
/// Trace bits a proof of conservation steps commits for each of them.
pub const STEP_BITS: u64 = 64 * STEP_STRIDE as u64;

/// `count` copies of the step's rows, one uniform block.
fn steps_system(bundle: &WordCircuitBundle, count: usize) -> WordSystem {
    let one = &bundle.and_system;
    let mut sys = WordSystem::new(count * STEP_STRIDE);
    sys.push_block(UniformWordBlock {
        count,
        idx_base: 0,
        refs: (0..one.word_count).map(|w| WordBlockRef::Affine { off: w, stride: STEP_STRIDE }).collect(),
        terms: one.terms.clone(),
        row_offs: one.row_offs.clone(),
        consts: one.consts.clone(),
    });
    sys
}

/// The rows, products, ports and statement of `ports`' proof.
struct StepsPlan<'a> {
    layout: Layout,
    words: WordAndCo<'a>,
    products: IntMulCo,
    wiring: Wiring,
    statement: Vec<u8>,
}

impl<'a> StepsPlan<'a> {
    fn new(bundle: &WordCircuitBundle, sys: &'a WordSystem, ports: &[Ports], banks: &[&BinCommitment]) -> Result<Self, String> {
        let layout = Layout::new(&[("steps", WordAndCo::segment_vars(sys)), ("mulmask", MulShape::WORD.mask_segment_vars())])
            .map_err(|e| format!("conservation layout: {e:?}"))?;
        let words = WordAndCo::new(&layout, "steps", sys).map_err(|e| format!("conservation rows: {e:?}"))?;
        let one = bundle.lower_for_slab().map_err(|e| format!("conservation products: {e:?}"))?;
        if one.and_system.word_count != STEP_TOTAL_WORDS {
            return Err("a product of the step's circuit is not of its words".into());
        }
        let rows = one.mul_rows();
        let rows = (0..ports.len()).flat_map(|i| rows.iter().map(move |&w| w + (i * STEP_STRIDE) as u32)).collect();
        let products = IntMulCo::new(&layout, "steps", "mulmask", MulShape::WORD, rows).map_err(|e| format!("conservation products: {e:?}"))?;
        let mut wiring = Wiring::default();
        let mut statement = sha256(PARTIAL_CONSERVATION_WPRG_BYTES).to_vec();
        statement.extend_from_slice(&(banks.len() as u64).to_le_bytes());
        banks.iter().for_each(|b| statement.extend_from_slice(&b.root));
        statement.extend_from_slice(&(ports.len() as u64).to_le_bytes());
        for p in ports {
            p.iter().for_each(|v| statement.extend_from_slice(&v.to_le_bytes()));
        }
        for k in 0..STEP_PORT_WORDS {
            wiring.fix_word_slice(words.bit_position(&layout, k, 0), STEP_STRIDE, ports.iter().map(|p| p[k]).collect());
        }
        Ok(StepsPlan { layout, words, products, wiring, statement })
    }

    fn shapes(&self) -> Vec<Vec<Vec<usize>>> {
        vec![
            self.words.hidden_shape(&self.layout).mask_shape(),
            self.products.hidden_shape(&self.layout).mask_shape(),
            self.wiring.hidden_shape(&self.layout).mask_shape(),
        ]
    }
}

/// What [`prove_batched_conservation_zk`] proves of `ports`, checked by evaluating the rows.
pub fn check_conservation_steps(ports: &[Ports]) -> Result<(), String> {
    let bundle = pinned_partial_conservation_bundle()?;
    ports.iter().enumerate().try_for_each(|(k, p)| solve_partial_conservation_witness(bundle, p).map(|_| ()).map_err(|e| format!("step {k}: {e}")))
}

/// Prove that the steps with `ports` satisfy the circuit, bound to the bank commitments `banks`.
pub fn prove_batched_conservation_zk(ports: &[Ports], banks: &[&BinCommitment], profile: BinZkProfile, rng: &mut XofRng) -> Result<BatchedConservationZkProof, String> {
    if ports.is_empty() {
        return Err("a conservation proof has at least one step".into());
    }
    let bundle = pinned_partial_conservation_bundle()?;
    let mut trace = vec![0u64; ports.len() * STEP_STRIDE];
    for (k, (p, w)) in ports.iter().zip(trace.chunks_exact_mut(STEP_STRIDE)).enumerate() {
        w[..STEP_TOTAL_WORDS].copy_from_slice(&solve_partial_conservation_witness(bundle, p).map_err(|e| format!("step {k}: {e}"))?);
    }
    let sys = steps_system(bundle, ports.len());
    let plan = StepsPlan::new(bundle, &sys, ports, banks)?;
    let mut data = vec![0u64; plan.layout.words()];
    plan.words.fill(&plan.layout, &trace, &mut data);
    plan.products.fill_mask(&plan.layout, &mut data, rng);
    let shapes = plan.shapes();
    for _ in 0..MAX_GP_RETRIES {
        let mut t = BinTranscript::new(PROTOCOL_PARTIAL_ZK);
        let choice = PlanChoice::Table(Destination::Offchain);
        let mut sp = ZkSlabProver::commit_uniform(plan.layout.clone(), &data, &shapes, &plan.statement, profile, &choice, rng, &mut t)
            .map_err(|e| format!("conservation commit: {e:?}"))?;
        let word_proof = sp.run_hidden(&plan.words, rng, &mut t).map_err(|e| format!("conservation word prove: {e:?}"))?;
        let mul_proof = sp.run_hidden(&plan.products, rng, &mut t).map_err(|e| format!("conservation product prove: {e:?}"))?;
        let wiring_proof = sp.run_hidden(&plan.wiring, rng, &mut t).map_err(|e| format!("conservation wiring prove: {e:?}"))?;
        match sp.open_slab(&mut t) {
            Ok(opening) => return Ok(BatchedConservationZkProof { word_proof, mul_proof, wiring_proof, opening }),
            Err(ZkSlabError::GeneralPosition) => continue,
            Err(e) => return Err(format!("conservation open: {e:?}")),
        }
    }
    Err("conservation open: GeneralPosition retries exhausted".into())
}

pub fn verify_batched_conservation_zk(ports: &[Ports], banks: &[&BinCommitment], profile: BinZkProfile, proof: &BatchedConservationZkProof) -> Result<(), String> {
    if ports.is_empty() {
        return Err("a conservation proof has at least one step".into());
    }
    let bundle = pinned_partial_conservation_bundle()?;
    let sys = steps_system(bundle, ports.len());
    let plan = StepsPlan::new(bundle, &sys, ports, banks)?;
    let mut t = BinTranscript::new(PROTOCOL_PARTIAL_ZK);
    let choice = PlanChoice::Table(Destination::Offchain);
    let mut sv = ZkSlabVerifier::new_for_opening(plan.layout.clone(), &plan.shapes(), &proof.opening, &plan.statement, profile, &choice, &mut t)
        .map_err(|e| format!("conservation verifier init: {e:?}"))?;
    sv.run_hidden(&plan.words, &proof.word_proof, &mut t).map_err(|e| format!("conservation word verify: {e:?}"))?;
    sv.run_hidden(&plan.products, &proof.mul_proof, &mut t).map_err(|e| format!("conservation product verify: {e:?}"))?;
    sv.run_hidden(&plan.wiring, &proof.wiring_proof, &mut t).map_err(|e| format!("conservation wiring verify: {e:?}"))?;
    sv.finish_slab(&proof.opening, &mut t).map_err(|e| format!("conservation finish: {e:?}"))
}

/// The hiding profile of `target` ([`BinZkProfile::for_target`]); `Classical128`, which no hiding
/// profile runs, is proved at `Standard128`.
fn zk_profile(target: BinTarget) -> BinZkProfile {
    BinZkProfile::for_target(target).unwrap_or(BinZkProfile::Standard128)
}

// --- Proving and receiving a section ---

/// The words of block `b`'s bank step that hold the images of `b` and of `seen`: an image before is bound
/// by its 13 packed root input words, one after by its address, length and those.
fn bank_slices(b: &BlockSection, seen: &[SeenAccount], changes: &[ChangeRecords]) -> Result<Vec<(usize, Vec<u64>)>, String> {
    let records = |change: usize| changes.get(change).ok_or_else(|| format!("the bank step has no change {change}"));
    let old = |at: usize, a: &AccountInfoSnapshot| (at + BANK_REC_PACK_OFFSET, blake3_root_pack13(&a.simd0215_image()).to_vec());
    let new = |at: usize, a: &AccountInfoSnapshot| (at, a.expected_after_header_words().to_vec());
    let mut out = Vec::new();
    for a in &b.accounts {
        let r = records(a.change)?;
        match (r.old, &a.pre) {
            (Some(at), Some(pre)) => out.push(old(at, pre)),
            (None, None) => {}
            _ => return Err(format!("change {} of the bank step has another side before the block", a.change)),
        }
        match (r.new, &a.post) {
            (Some(at), Some(post)) => out.push(new(at, post)),
            (None, None) => {}
            _ => return Err(format!("change {} of the bank step has another side after the block", a.change)),
        }
    }
    for s in seen.iter().filter(|s| s.block == b.block) {
        let r = records(s.change)?;
        out.push(match (r.new, r.old) {
            (Some(at), _) => new(at, &s.image),
            (None, Some(at)) => old(at, &s.image),
            (None, None) => return Err("a change of no side".into()),
        });
    }
    Ok(out)
}

fn opening_context(block: u16) -> Vec<u8> {
    [CONTEXT_PARTIAL_BANK_OPEN, &block.to_le_bytes()].concat()
}

/// The blocks a section speaks of are among the receipt's, in order, and hold every seen account's.
fn check_blocks(seen: &[SeenAccount], blocks: &[BlockSection], n: usize) -> Result<(), String> {
    if blocks.is_empty() || blocks.iter().all(|b| b.steps.is_empty()) {
        return Err("partial-zk: no steps".into());
    }
    if blocks.windows(2).any(|w| w[0].block >= w[1].block) || blocks.last().is_some_and(|b| b.block as usize >= n) {
        return Err("partial-zk: the section's blocks are not the receipt's in order".into());
    }
    if seen.iter().any(|s| blocks.iter().all(|b| b.block != s.block)) {
        return Err("partial-zk: a mint or table is seen in a block the section does not open".into());
    }
    Ok(())
}

/// A block as a section's prover has it: its signatures, its bank step's changes, circuit and committed
/// table.
pub struct ProvedBlock<'a> {
    pub items: &'a [SignedItem],
    pub changes: &'a [ChangeRecords],
    pub table: &'a CommittedSlabTable,
}

impl PartialExecProof {
    /// Prove `section` against the receipt's `blocks`, the last of them slot `tip`.
    pub fn prove<L: Level>(section: Section, blocks: &[ProvedBlock<'_>], tip: u64, held: &HeldAccounts, rng: &mut XofRng) -> Result<Self, String> {
        let Section { seen, blocks: sections } = section;
        check_blocks(&seen, &sections, blocks.len())?;
        let known = Known::new(held, seen.iter().map(|s| &s.image), blocks.len(), tip);
        let mut walk = Walk { known: &known, ports: Vec::new(), stats: PartialVerifyStats::default() };
        let (mut bank_openings, mut banks) = (Vec::new(), Vec::new());
        for b in &sections {
            let of = &blocks[b.block as usize];
            walk.block(of.items, b).map_err(|e| format!("partial-zk block {}: {e}", b.block))?;
            let slices = bank_slices(b, &seen, of.changes)?;
            let slices: Vec<(usize, &[u64])> = slices.iter().map(|(at, v)| (*at, &v[..])).collect();
            bank_openings.push(prove_bank_words(of.table, &slices, &opening_context(b.block), rng)?);
            banks.push(of.table.table.commitment());
        }
        let conservation_zk = prove_batched_conservation_zk(&walk.ports, &banks, zk_profile(L::BANK), rng)?;
        Ok(Self { seen, blocks: sections, bank_openings, conservation_zk })
    }

    /// Check the section against the receipt's verified blocks, the last of them slot `tip` (the module's
    /// header says what that shows).
    pub fn verify<L: Level>(&self, blocks: &[BlockView<'_>], tip: u64, held: &HeldAccounts) -> Result<PartialVerifyStats, String> {
        check_blocks(&self.seen, &self.blocks, blocks.len())?;
        if self.bank_openings.len() != self.blocks.len() {
            return Err("partial-zk: not one bank opening per block".into());
        }
        // 1. Every image is its block's bank step's.
        for (b, opening) in self.blocks.iter().zip(&self.bank_openings) {
            let of = &blocks[b.block as usize];
            let slices = bank_slices(b, &self.seen, &of.changes).map_err(|e| format!("partial-zk block {}: {e}", b.block))?;
            let slices: Vec<(usize, &[u64])> = slices.iter().map(|(at, v)| (*at, &v[..])).collect();
            let (params, words_word_offset) = of
                .circuit
                .transparent_words_placement(L::BANK, Destination::Offchain)
                .map_err(|e| format!("partial-zk bank placement: {e:?}"))?;
            verify_bank_words(&params, words_word_offset, &of.bank, &slices, &opening_context(b.block), opening)
                .map_err(|e| format!("partial-zk block {}: BankOpen binding refused: {e}", b.block))?;
        }
        // 2. The steps, each read from its signed message, lead from the images before to those after.
        let known = Known::new(held, self.seen.iter().map(|s| &s.image), blocks.len(), tip);
        let mut walk = Walk { known: &known, ports: Vec::new(), stats: PartialVerifyStats { seen_accounts: self.seen.len(), ..Default::default() } };
        for b in &self.blocks {
            walk.block(blocks[b.block as usize].items, b).map_err(|e| format!("partial-zk block {}: {e}", b.block))?;
        }
        // 3. Every step's words satisfy the Lean rows.
        let banks: Vec<&BinCommitment> = self.blocks.iter().map(|b| &blocks[b.block as usize].bank.commitment).collect();
        verify_batched_conservation_zk(&walk.ports, &banks, zk_profile(L::BANK), &self.conservation_zk)
            .map_err(|e| format!("partial-zk Lean circuit proof refused: {e}"))?;
        Ok(walk.stats)
    }

    /// The ports of every step as the receiver computes them, the images not checked: for measuring the
    /// circuit proof apart.
    pub fn ports(&self, blocks: &[BlockView<'_>], tip: u64, held: &HeldAccounts) -> Result<Vec<Ports>, String> {
        check_blocks(&self.seen, &self.blocks, blocks.len())?;
        let known = Known::new(held, self.seen.iter().map(|s| &s.image), blocks.len(), tip);
        let mut walk = Walk { known: &known, ports: Vec::new(), stats: PartialVerifyStats::default() };
        for b in &self.blocks {
            walk.block(blocks[b.block as usize].items, b)?;
        }
        Ok(walk.ports)
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        fn part(w: &mut Writer, b: &[u8]) {
            w.count(b.len());
            w.part(b);
        }
        fn side(w: &mut Writer, a: &Option<AccountInfoSnapshot>) {
            w.count(usize::from(a.is_some()));
            if let Some(a) = a {
                a.write_to(w);
            }
        }
        let mut w = Writer::new();
        w.tag(PARTIAL_TAG);
        w.count(self.seen.len());
        for s in &self.seen {
            w.count(s.block as usize);
            w.count(s.change);
            s.image.write_to(&mut w);
        }
        w.count(self.blocks.len());
        for (b, opening) in self.blocks.iter().zip(&self.bank_openings) {
            w.count(b.block as usize);
            w.count(b.accounts.len());
            for a in &b.accounts {
                w.count(a.change);
                side(&mut w, &a.pre);
                side(&mut w, &a.post);
            }
            w.count(b.steps.len());
            for s in &b.steps {
                let (tag, sig, x, y) = match *s {
                    Step::Fee { sig } => (0, sig, 0, 0),
                    Step::Instruction { sig, ix } => (1, sig, ix, 0),
                    Step::Pair { sig, src, dst } => (2, sig, src, dst),
                };
                w.part(&[tag]);
                w.part(&sig.to_le_bytes());
                w.part(&x.to_le_bytes());
                w.part(&y.to_le_bytes());
            }
            part(&mut w, &opening.to_bytes());
        }
        let zk = &self.conservation_zk;
        zk.word_proof.write_with(&mut w, &zk.word_proof.inner().to_bytes());
        zk.mul_proof.write_with(&mut w, &zk.mul_proof.inner().to_bytes());
        zk.wiring_proof.write_with(&mut w, &zk.wiring_proof.inner().to_bytes());
        part(&mut w, &zk.opening.to_bytes());
        w.finish()
    }

    pub fn from_bytes(bytes: &[u8]) -> Result<Self, String> {
        const STEP_BYTES: usize = 9;
        fn part<'a>(r: &mut Reader<'a>, what: &str) -> Result<&'a [u8], String> {
            let n = r.count_within(usize::MAX, 1).ok_or(format!("partial-zk: the {what}'s length passes the end"))?;
            r.part(n).ok_or(format!("partial-zk: the {what} passes the end"))
        }
        fn side(r: &mut Reader<'_>) -> Result<Option<AccountInfoSnapshot>, String> {
            match r.count() {
                Some(0) => Ok(None),
                Some(1) => AccountInfoSnapshot::read_from(r).map(Some),
                _ => Err("partial-zk: an image is neither there nor not".into()),
            }
        }
        let short = |n: Option<usize>, what: &str| n.and_then(|n| u16::try_from(n).ok()).ok_or(format!("partial-zk: no {what}"));
        let mut r = Reader::new(bytes);
        r.tag(PARTIAL_TAG).ok_or("partial-zk: not PARTZK02")?;
        let n = r.count_within(65535, 64).ok_or("partial-zk: the seen accounts pass the end")?;
        let seen = (0..n)
            .map(|_| {
                Ok(SeenAccount {
                    block: short(r.count(), "seen account's block")?,
                    change: r.count().ok_or("partial-zk: no seen account's change")?,
                    image: AccountInfoSnapshot::read_from(&mut r)?,
                })
            })
            .collect::<Result<_, String>>()?;
        let n = r.count_within(65535, 32).ok_or("partial-zk: the blocks pass the end")?;
        let (mut blocks, mut bank_openings) = (Vec::with_capacity(n), Vec::with_capacity(n));
        for _ in 0..n {
            let block = short(r.count(), "block")?;
            let n = r.count_within(65535, 24).ok_or("partial-zk: the accounts pass the end")?;
            let accounts = (0..n)
                .map(|_| Ok(OpenedAccount { change: r.count().ok_or("partial-zk: no change")?, pre: side(&mut r)?, post: side(&mut r)? }))
                .collect::<Result<_, String>>()?;
            let n = r.count_within(1 << 20, STEP_BYTES).ok_or("partial-zk: the steps pass the end")?;
            let steps = (0..n)
                .map(|_| {
                    let b = r.part(STEP_BYTES).ok_or("partial-zk: a step passes the end")?;
                    let (sig, x, y) = (le_u32(b, 1), le_u16(b, 5), le_u16(b, 7));
                    match (b[0], x, y) {
                        (0, 0, 0) => Ok(Step::Fee { sig }),
                        (1, ix, 0) => Ok(Step::Instruction { sig, ix }),
                        (2, src, dst) => Ok(Step::Pair { sig, src, dst }),
                        _ => Err("partial-zk: not a step".to_string()),
                    }
                })
                .collect::<Result<_, String>>()?;
            blocks.push(BlockSection { block, accounts, steps });
            bank_openings.push(BankWordOpeningProof::from_bytes(part(&mut r, "bank opening")?)?);
        }
        let word_proof = HiddenProof::read_with(&mut r, WordAndProof::from_bytes).ok_or("partial-zk: the word proof does not decode")?;
        let mul_proof = HiddenProof::read_with(&mut r, IntMulProof::from_bytes).ok_or("partial-zk: the product proof does not decode")?;
        let wiring_proof = HiddenProof::read_with(&mut r, WiringProof::from_bytes).ok_or("partial-zk: the wiring proof does not decode")?;
        let opening = ZkSlabOpening::from_bytes(part(&mut r, "circuit opening")?).ok_or("partial-zk: the circuit opening does not decode")?;
        r.finish().ok_or("partial-zk: trailing bytes")?;
        Ok(Self { seen, blocks, bank_openings, conservation_zk: BatchedConservationZkProof { word_proof, mul_proof, wiring_proof, opening } })
    }
}

// --- What a block's section can cover ---

/// One account's change over a block: its address, and its image before and after.
pub type AccountChange = (Key, Option<AccountInfoSnapshot>, Option<AccountInfoSnapshot>);

/// Parse an `SBNK` v2 binary bank change export (`SolanaLift.Consensus.Bank.ofReplay`, or
/// Emberdancer's `fd_zk_sidecar` `block-<slot>.bank`) into sorted `(pubkey, old_opt, new_opt)`.
pub fn parse_sbnk_v2_changes(
    sbnk: &[u8],
) -> Result<Vec<AccountChange>, String> {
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


/// A block for [`extract_conservation`]: its signatures, its account changes in the order of their
/// addresses ([`parse_sbnk_v2_changes`]), and its bank step's records and words.
pub struct BlockData<'a> {
    pub items: &'a [SignedItem],
    pub accounts: &'a [AccountChange],
    pub changes: &'a [ChangeRecords],
    pub words: &'a [u64],
}

/// The most a section can cover of `blocks`, the last of them slot `tip`: in each block the fees and
/// instructions among accounts whose whole change they explain, then balance pairs among the token
/// accounts left. A step whose rules do not hold, and every step touching an account that does not end at
/// its image, is dropped until none is left to drop. Accounts whose change is not explained (a program
/// changed them, or a transaction with a step failed) are not in the section.
pub fn extract_conservation(blocks: &[BlockData<'_>], tip: u64, held: &HeldAccounts) -> Result<Section, String> {
    let all = blocks.iter().flat_map(|b| b.accounts).filter_map(|(_, old, new)| new.as_ref().or(old.as_ref()));
    let known = Known::new(held, all, blocks.len(), tip);
    let mut out = Section::default();
    for (n, b) in blocks.iter().enumerate() {
        let block = u16::try_from(n).map_err(|_| "a receipt of more than 65,535 blocks")?;
        out.blocks.push(extract_block(block, b, &known)?);
    }
    // The mints and tables the kept steps read, where the receiver does not hold them.
    known.used.borrow_mut().clear();
    let mut walk = Walk { known: &known, ports: Vec::new(), stats: PartialVerifyStats::default() };
    for (b, of) in out.blocks.iter().zip(blocks) {
        walk.block(of.items, b)?;
    }
    let held_now = held.slot / EPOCH_SLOTS == tip / EPOCH_SLOTS;
    for key in known.used.borrow().iter() {
        if held_now && held.images.contains_key(key) {
            continue;
        }
        let Some((block, b, i)) = blocks.iter().enumerate().rev().find_map(|(k, b)| Some((k, b, b.accounts.binary_search_by_key(key, |c| c.0).ok()?)))
        else {
            continue;
        };
        let (_, old, new) = &b.accounts[i];
        let image = new.as_ref().or(old.as_ref()).ok_or("a change of no side")?.clone();
        let change = change_index(b).get(key).copied().ok_or("a changed account has no record")?;
        out.seen.push(SeenAccount { block: block as u16, change, image });
    }
    out.blocks.retain(|b| !b.steps.is_empty() || out.seen.iter().any(|s| s.block == b.block));
    Ok(out)
}

/// The change of each address, read off the heads of the bank step's records.
fn change_index(b: &BlockData<'_>) -> BTreeMap<Key, usize> {
    let head = |r: &ChangeRecords| r.new.or(r.old);
    b.changes
        .iter()
        .enumerate()
        .filter_map(|(i, r)| {
            let words = b.words.get(head(r)?..)?.get(..32)?;
            Some((core::array::from_fn(|j| words[j] as u8), i))
        })
        .collect()
}

fn extract_block(block: u16, b: &BlockData<'_>, known: &Known<'_>) -> Result<BlockSection, String> {
    let bundle = pinned_partial_conservation_bundle()?;
    let at = |key: &Key| b.accounts.binary_search_by_key(key, |c| c.0).ok();
    let start: Vec<Running> = b.accounts.iter().map(|(_, pre, _)| Running::of(pre.as_ref())).collect();

    // Every fee and covered instruction among changed accounts, in the block's order; and the first
    // signature of each signer on a message naming a token account, for the pairs.
    let mut events: Vec<(Step, Act, usize, usize)> = Vec::new();
    let mut named: BTreeMap<(Key, Key), u32> = BTreeMap::new();
    let mut first = 0;
    while first < b.items.len() {
        let msg = parse_solana_message(&b.items[first].2)?;
        let sig = u32::try_from(first).map_err(|_| "a block of more signatures than a u32")?;
        let acts = [transaction_fee(&msg).map(|amount| (Step::Fee { sig }, Act::Fee { payer: msg.static_keys[0], amount }))]
            .into_iter()
            .chain((0..msg.instructions.len()).map(|ix| Ok((Step::Instruction { sig, ix: ix as u16 }, instruction_act(&msg, ix, known)?))));
        for (step, act) in acts.flatten() {
            match act.accounts() {
                None => events.push((step, act, usize::MAX, usize::MAX)),
                Some([s, d]) => {
                    if let (Some(s), Some(d)) = (at(&s), at(&d)) {
                        events.push((step, act, s, d));
                    }
                }
            }
        }
        let loaded = msg.loaded.iter().filter_map(|(t, i)| known.table(t).ok()?.get(*i as usize).copied());
        for key in msg.static_keys.iter().copied().chain(loaded) {
            if at(&key).is_some_and(|i| start[i].token.is_some()) {
                for (k, signer) in msg.static_keys[..msg.num_required_signatures].iter().enumerate() {
                    named.entry((*signer, key)).or_insert(sig + k as u32);
                }
            }
        }
        first += msg.num_required_signatures;
    }

    let mut kept = vec![true; events.len()];
    let used = loop {
        let mut now = start.clone();
        let mut dropped = false;
        for (k, (_, act, s, d)) in events.iter().enumerate() {
            if !kept[k] || *s == usize::MAX {
                continue;
            }
            match step_ports(act, &now[*s], &now[*d], known) {
                Ok(p) if bundle.eval_check(&solve_trace(&p)) => advance(act, &p, &mut now, *s, *d),
                _ => (kept[k], dropped) = (false, true),
            }
        }
        let bad: Vec<bool> = now.iter().zip(b.accounts).map(|(r, (_, pre, post))| r.used && r.ends_at(pre.as_ref(), post.as_ref()).is_err()).collect();
        for (k, (_, _, s, d)) in events.iter().enumerate() {
            if kept[k] && *s != usize::MAX && (bad[*s] || bad[*d]) {
                (kept[k], dropped) = (false, true);
            }
        }
        if !dropped {
            break now.iter().map(|r| r.used).collect::<Vec<bool>>();
        }
    };
    // Compute budget instructions of the transactions with another step.
    let sig_of = |s: &Step| match *s {
        Step::Fee { sig } | Step::Instruction { sig, .. } | Step::Pair { sig, .. } => sig,
    };
    let touched: BTreeSet<u32> = events.iter().zip(&kept).filter(|((_, _, s, _), k)| **k && *s != usize::MAX).map(|((step, ..), _)| sig_of(step)).collect();
    let mut steps: Vec<Step> =
        events.iter().zip(&kept).filter(|((step, ..), k)| **k && touched.contains(&sig_of(step))).map(|((step, ..), _)| *step).collect();

    // Balance pairs: a source with exactly one destination of its mint credited by its debit.
    let mut used = used;
    let mut pairs: Vec<(u32, usize, usize)> = Vec::new();
    let mut credited: BTreeMap<(Key, Key), Vec<usize>> = BTreeMap::new();
    for (i, (_, pre, post)) in b.accounts.iter().enumerate() {
        if let (Some(pre), Some(post), Some(t)) = (pre, post, &start[i].token)
            && !used[i]
            && DecodedTokenAccount::decode(post).is_ok_and(|z| z.balance > t.balance || z.withheld_amount > t.withheld_amount)
        {
            credited.entry((pre.owner, t.mint)).or_default().push(i);
        }
    }
    for (i, (src, pre, post)) in b.accounts.iter().enumerate() {
        let (Some(pre), Some(post), Some(t)) = (pre, post, &start[i].token) else { continue };
        let Some(amount) = DecodedTokenAccount::decode(post).ok().and_then(|z| t.balance.checked_sub(z.balance)).filter(|&a| a > 0) else { continue };
        if used[i] {
            continue;
        }
        let authorities = [Some(t.owner), t.delegate].into_iter().flatten();
        let Some((sig, auth)) = authorities.into_iter().filter_map(|k| Some((*named.get(&(k, *src))?, k))).find(|(_, auth)| {
            // The delegation says which of the two it was.
            let after = DecodedTokenAccount::decode(post).map(|z| z.delegated_amount);
            (Some(*auth) == t.delegate) == (after != Ok(t.delegated_amount))
        }) else {
            continue;
        };
        let fits: Vec<usize> = credited
            .get(&(pre.owner, t.mint))
            .into_iter()
            .flatten()
            .copied()
            .filter(|&d| {
                let (dst, dpre, dpost) = &b.accounts[d];
                if d == i || used[d] {
                    return false;
                }
                let act = Act::Token { program: pre.owner, src: *src, dst: *dst, auth, amount, checked: None };
                let Ok(p) = step_ports(&act, &start[i], &start[d], known) else { return false };
                if !bundle.eval_check(&solve_trace(&p)) {
                    return false;
                }
                let mut two = vec![start[i].clone(), start[d].clone()];
                advance(&act, &p, &mut two, 0, 1);
                two[0].ends_at(Some(pre), Some(post)).is_ok() && two[1].ends_at(dpre.as_ref(), dpost.as_ref()).is_ok()
            })
            .collect();
        if let [d] = fits[..] {
            (used[i], used[d]) = (true, true);
            pairs.push((sig, i, d));
        }
    }

    let index = change_index(b);
    let mut place = vec![0u16; used.len()];
    let mut accounts = Vec::new();
    for (i, (key, pre, post)) in b.accounts.iter().enumerate().filter(|(i, _)| used[*i]) {
        place[i] = u16::try_from(accounts.len()).map_err(|_| "a section of more than 65,535 accounts")?;
        let change = *index.get(key).ok_or("a changed account has no record in the bank step")?;
        accounts.push(OpenedAccount { change, pre: pre.clone(), post: post.clone() });
    }
    steps.extend(pairs.iter().map(|&(sig, s, d)| Step::Pair { sig, src: place[s], dst: place[d] }));
    Ok(BlockSection { block, accounts, steps })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn account(key: u8, lamports: u64, owner: Key, data: Vec<u8>) -> AccountInfoSnapshot {
        AccountInfoSnapshot { pubkey: [key; 32], lamports, owner, executable: false, data }
    }

    /// A token account of mint `[9; 32]` and owner `[7; 32]`; `withheld` makes it a Token-2022 one with a
    /// `TransferFeeAmount`; `native` its is_native tag.
    fn token(key: u8, balance: u64, withheld: Option<u64>, native: bool) -> AccountInfoSnapshot {
        let mut d = vec![0u8; 165];
        d[..32].copy_from_slice(&[9; 32]);
        d[32..64].copy_from_slice(&[7; 32]);
        d[64..72].copy_from_slice(&balance.to_le_bytes());
        d[108] = 1;
        d[109] = u8::from(native);
        if let Some(w) = withheld {
            d.extend_from_slice(&[2, 2, 0, 8, 0]);
            d.extend_from_slice(&w.to_le_bytes());
        }
        account(key, 2_039_280 + if native { balance } else { 0 }, if withheld.is_some() { TOKEN_2022_PROGRAM_ID } else { SPL_TOKEN_PROGRAM_ID }, d)
    }

    /// A Token-2022 mint of 6 decimals: 1 per cent before epoch 1,117, 2 from it, at most 10,000,000.
    fn fee_mint() -> AccountInfoSnapshot {
        let mut d = vec![0u8; 166];
        (d[44], d[45], d[165]) = (6, 1, 1);
        d.extend_from_slice(&[1, 0, 108, 0]);
        d.extend_from_slice(&[0; 72]);
        for (epoch, bps) in [(0u64, 100u16), (1_117, 200)] {
            d.extend_from_slice(&epoch.to_le_bytes());
            d.extend_from_slice(&10_000_000u64.to_le_bytes());
            d.extend_from_slice(&bps.to_le_bytes());
        }
        account(9, 1, TOKEN_2022_PROGRAM_ID, d)
    }

    fn plain_mint(program: Key) -> AccountInfoSnapshot {
        let mut d = vec![0u8; 82];
        (d[44], d[45]) = (6, 1);
        account(9, 1, program, d)
    }

    fn ports(act: Act, src: &AccountInfoSnapshot, dst: &AccountInfoSnapshot, mint: &AccountInfoSnapshot, epoch: u64) -> Result<Ports, String> {
        let held = HeldAccounts { slot: epoch * EPOCH_SLOTS, images: BTreeMap::from([(mint.pubkey, mint.clone())]) };
        let known = Known::new(&held, std::iter::empty(), 1, epoch * EPOCH_SLOTS);
        step_ports(&act, &Running::of(Some(src)), &Running::of(Some(dst)), &known)
    }

    const AMOUNT: u64 = 536_489_440;

    /// One step of every kind, as the receiver computes it from images; the fee transfer is one of slot
    /// 482,658,250: 536,489,440 = 531,124,545 + 5,364,895 at 1 per cent.
    fn held_steps() -> Vec<(&'static str, Ports)> {
        let (payer, payee) = (account(1, 9_000_000, SYSTEM_PROGRAM_ID, vec![]), account(2, 5, [8; 32], vec![1, 2]));
        let (k1, k2, auth) = ([1; 32], [2; 32], [7; 32]);
        let p = |act, src: &_, dst: &_, mint: &_| ports(act, src, dst, mint, 1_116).unwrap();
        let t22 = |amount, checked| Act::Token { program: TOKEN_2022_PROGRAM_ID, src: k1, dst: k2, auth, amount, checked };
        let spl = |dst, amount| Act::Token { program: SPL_TOKEN_PROGRAM_ID, src: k1, dst, auth, amount, checked: Some(([9; 32], 6)) };
        let close = Act::Close { program: SPL_TOKEN_PROGRAM_ID, src: k1, dst: k2, auth };
        let plain = plain_mint(SPL_TOKEN_PROGRAM_ID);
        vec![
            ("system", p(Act::System { src: k1, dst: k2, amount: 9_000_000 }, &payer, &payee, &plain)),
            ("system to itself", p(Act::System { src: k1, dst: k1, amount: 9_000_000 }, &payer, &payer, &plain)),
            ("fee", p(t22(AMOUNT, Some(([9; 32], 6))), &token(1, 4_892_238_600, Some(0), false), &token(2, 30_579_640_408, Some(77), false), &fee_mint())),
            ("capped fee", p(t22(4_000_000_000, None), &token(1, 4_892_238_600, Some(0), false), &token(2, 0, Some(0), false), &fee_mint())),
            ("spl", p(spl(k2, 250), &token(1, 1_000, None, false), &token(2, 5, None, false), &plain)),
            ("spl to itself", p(spl(k1, 250), &token(1, 1_000, None, false), &token(1, 1_000, None, false), &plain)),
            ("wrapped", p(spl(k2, 250), &token(1, 1_000, None, true), &token(2, 5, None, true), &plain)),
            ("close", p(close, &token(1, 0, None, false), &payee, &plain)),
            ("close wrapped", p(close, &token(1, 40, None, true), &payee, &plain)),
            ("budget", p(Act::Budget { tag: 2 }, &payer, &payer, &plain)),
            ("payer's fee", p(Act::Fee { payer: k1, amount: 5_000 }, &payer, &payer, &plain)),
        ]
    }

    /// Every kind of step has a witness and the proof of them all is received; each change that breaks a
    /// rule leaves the circuit without one, and the proof is not one of the changed step.
    #[test]
    fn each_broken_rule_of_a_step_breaks_a_row() {
        let bundle = pinned_partial_conservation_bundle().unwrap();
        let steps = held_steps();
        let find = |name: &str| steps.iter().position(|s| s.0 == name).unwrap();
        assert_eq!((steps[find("fee")].1[W_NET], steps[find("fee")].1[W_FEE]), (531_124_545, 5_364_895));
        assert_eq!(steps[find("capped fee")].1[W_FEE], 10_000_000);
        let held: Vec<Ports> = steps.iter().map(|s| s.1).collect();
        for (name, p) in &steps {
            solve_partial_conservation_witness(bundle, p).unwrap_or_else(|e| panic!("{name}: {e}"));
        }
        let bank = BinCommitment { root: [0u8; 48] };
        let mut rng = XofRng::from_seed([0x77; 32]);
        let zk = prove_batched_conservation_zk(&held, &[&bank], BinZkProfile::Everyday80, &mut rng).unwrap();
        let receive = |ports: &[Ports]| verify_batched_conservation_zk(ports, &[&bank], BinZkProfile::Everyday80, &zk);
        receive(&held).unwrap();

        type Edit = fn(&mut Ports);
        let broken: [(&str, &str, Edit); 24] = [
            ("fee", "the decimals stated are not the mint's", |p| p[W_IX_DEC] ^= 1),
            ("fee", "one unit less withheld, credited instead", |p| {
                (p[W_FEE], p[W_NET]) = (p[W_FEE] - 1, p[W_NET] + 1);
                (p[W_DST_WITHHELD_POST], p[W_DST_BAL_POST]) = (p[W_DST_WITHHELD_POST] - 1, p[W_DST_BAL_POST] + 1);
            }),
            ("fee", "another rate", |p| p[W_BPS] = 200),
            ("capped fee", "another maximum", |p| p[W_MAX_FEE] += 1),
            ("fee", "a transfer hook", |p| p[W_HOOK] = 1),
            ("fee", "one unit more credited", |p| p[W_DST_BAL_POST] += 1),
            ("fee", "one unit less debited", |p| p[W_SRC_BAL_POST] += 1),
            ("spl", "a fee on SPL Token", |p| (p[W_BPS], p[W_MAX_FEE]) = (100, 9)),
            ("spl", "another authority", |p| p[W_AUTH] ^= 1),
            ("spl", "another mint credited", |p| p[W_DST_MINT] ^= 1),
            ("spl", "a frozen source", |p| p[W_SRC_STATE] = 2),
            ("spl", "lamports moved without wrapped SOL", |p| (p[W_SRC_LAMP_POST], p[W_DST_LAMP_POST]) = (p[W_SRC_LAMP_POST] - 1, p[W_DST_LAMP_POST] + 1)),
            ("spl to itself", "more than it holds", |p| (p[W_AMOUNT], p[W_NET]) = (1_001, 1_001)),
            ("system", "a signer that is not the source", |p| p[W_AUTH] ^= 1),
            ("system", "more than the source holds, wrapping", |p| {
                (p[W_AMOUNT], p[W_NET]) = (9_000_001, 9_000_001);
                (p[W_SRC_LAMP_POST], p[W_DST_LAMP_POST]) = (u64::MAX, 9_000_006);
            }),
            ("system", "a destination that wraps", |p| (p[W_DST_LAMP_PRE], p[W_DST_LAMP_POST]) = (u64::MAX, 8_999_999)),
            ("system", "a source with data", |p| p[W_DATA_LEN] = 80),
            ("system", "another program's source", |p| p[W_SRC_PROG] = 1),
            ("system to itself", "more than it holds", |p| (p[W_AMOUNT], p[W_NET]) = (9_000_001, 9_000_001)),
            ("close", "a token left", |p| p[W_SRC_BAL_PRE] = 1),
            ("close", "a fee left", |p| p[W_SRC_WITHHELD] = 1),
            ("close", "a lamport kept", |p| (p[W_SRC_LAMP_POST], p[W_DST_LAMP_POST]) = (1, p[W_DST_LAMP_POST] - 1)),
            ("budget", "not one of the program's instructions", |p| p[W_BUDGET_TAG] = 5),
            ("payer's fee", "a lamport more taken", |p| p[W_SRC_LAMP_POST] -= 1),
        ];
        for (step, what, edit) in broken {
            let mut changed = held.clone();
            edit(&mut changed[find(step)]);
            assert!(solve_partial_conservation_witness(bundle, &changed[find(step)]).is_err(), "{step}: {what}");
            assert!(receive(&changed).is_err(), "{step}: {what}");
        }
        assert!(receive(&held[1..]).is_err());
    }

    /// 355 bytes are a multisignature account, whatever they hold: neither a token account nor a mint.
    #[test]
    fn a_multisignature_account_is_neither_token_account_nor_mint() {
        let mut a = token(1, 5, Some(0), false);
        let mut m = fee_mint();
        assert!(DecodedTokenAccount::decode(&a).is_ok() && MintFacts::of(&m, Some(0)).is_ok());
        a.data.resize(355, 0);
        m.data.resize(355, 0);
        assert!(DecodedTokenAccount::decode(&a).is_err() && MintFacts::of(&m, Some(0)).is_err());
        a.data.push(0);
        m.data.push(0);
        assert!(DecodedTokenAccount::decode(&a).is_ok() && MintFacts::of(&m, Some(0)).is_ok());
    }

    /// The rate is the one of the steps' epoch, and a mint whose facts could change is not read.
    #[test]
    fn mint_facts_are_the_epochs_or_refused() {
        let mint = fee_mint();
        let rate = |epoch| MintFacts::of(&mint, epoch).map(|f| (f.decimals, f.fee_bps, f.max_fee));
        assert_eq!(rate(Some(1_116)), Ok((6, 100, 10_000_000)));
        assert_eq!(rate(Some(1_117)), Ok((6, 200, 10_000_000)));
        assert!(rate(None).is_err());
        assert_eq!(MintFacts::of(&plain_mint(SPL_TOKEN_PROGRAM_ID), None).unwrap().decimals, 6);
        let with = |ty: u8, value: &[u8]| {
            let mut m = plain_mint(TOKEN_2022_PROGRAM_ID);
            m.data.resize(166, 0);
            m.data[165] = 1;
            m.data.extend_from_slice(&[ty, 0, value.len() as u8, 0]);
            m.data.extend_from_slice(value);
            MintFacts::of(&m, None)
        };
        assert!(with(3, &[1; 32]).unwrap_err().contains("closed and made again"));
        assert!(with(3, &[0; 32]).is_ok());
        assert!(with(14, &[[1; 32], [0; 32]].concat()).unwrap_err().contains("set at any time"));
        assert!(with(14, &[1; 64]).unwrap().hook);
        assert!(!with(14, &[0; 64]).unwrap().hook);
    }
}
