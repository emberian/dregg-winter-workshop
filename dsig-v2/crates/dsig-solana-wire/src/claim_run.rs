// SPDX-License-Identifier: AGPL-3.0-or-later
//! The claims of a step ledger's batch, established by the L1 program itself.
//!
//! A batch's proof names by one digest the statements it does not check: the accounts a Solana transaction
//! wrote, a leg under a key the program does not read, a key's consent to its successor, a key's floor (Lean
//! `Meaning`). Here nobody states a claim. Each call is given evidence, finds out what the evidence shows, and
//! chains the digest of *that* statement ([`Head::claims`]); a vault settles a proof with claims only beside a
//! run of these whose chain is the proof's. A claim left out, changed or without evidence leaves another chain.
//!
//! What counts as evidence (Lean `Call.finds` of `SolanaSquaredBook.L1Claims`):
//!
//! * **a leg or a consent** under an Ed25519 key: the precompile accepted the holder's signature of the
//!   statement ([`leg`], [`consent`]);
//! * **a leg under a program's key**: the owner's signature, and the program's run here from the state before to
//!   the state after ([`canon`]). Off chain a circuit stands for the program; here the program runs, so no
//!   circuit has to be trusted, and the key refines its floor when the floor is that program ([`floor`]);
//! * **a leg under a treasury's key**: the owner's signature, and the wires of the key's circuit, whose gates are evaluated here; the
//!   lamports it moves out are what the count gained;
//! * **that a treasury's circuit is admitted for its floor**: a check of a `.zolean` certificate this program finished, under the key
//!   the instance names, of the statement about that floor and that circuit ([`admitted`]). No signer's word is taken for one;
//! * **a leg under a book's key**: a check of a proof this program finished, under that key, of the leg's statement ([`proven_leg`]). So any rule that a `SemVm` book
//!   can state, a wallet's of another signature or a pool's, is a key here;
//! * **a leg of an account of private notes**, and of the pool that its owners trade with: the account's rule carried out here, beside checks of the owners' proofs that
//!   the program its key names finished ([`shielded`]);
//! * **a leg of a child ledger's account**: a check of a proof of the child's own batch, and what that batch leaves to be claimed, established for the child as this is
//!   for its parent ([`child`]);
//! * **a Solana transaction**: its signatures, and its message carried out here ([`Tx`]): the fee, lamports
//!   moved by the System program and the ledger's bridge, and the deployed bytecode of every other
//!   instruction, instruction by instruction. The rules are those of `sbpf_zk_exec` and of the runtime's
//!   (de)serialization, which the off-chain prover has.
//!
//! A program may invoke the System program and the ledger's bridge, which are rules here as they are off chain, ask what rent is, and look for its addresses.
//!
//! What is not known here is refused: another key's leg, a program that invokes another, a syscall the
//! execution book does not have. Then the batch does not settle; it is never settled on somebody's word.

use dsig_field::keccak::{Sponge, digest50_framed};

use crate::bridge_vault::{Call as Asked, call_digest};
use crate::crossing::{self, System};
use crate::keccak::Keccak256Oracle;
use crate::ledger_run::{ACCOUNT, CALL, Crossing, Dg, LIMIT, VALUE, ZERO, carried, chain_from, compress, owe, wide};
use crate::semvm::{machine, settle};
use crate::vault_floor::{self, CHECKER, Checker, Circuit, Terms};

pub mod shielded;
pub mod child;
pub mod stuck;

pub type Key = [u8; 32];
type D50 = [u8; 50];

pub const MAGIC: u64 = u64::from_le_bytes(*b"SSQCLM02");
/// The first word of a sealed program ([`Prog`]).
pub const PROGRAM_MAGIC: u64 = u64::from_le_bytes(*b"SSQPROG1");
pub const RECORD_SEED: &[u8; 8] = b"SSQPRGRC";

/// Programs a ledger may have here, Solana accounts a transaction may write, and accounts with a leg in it.
pub const MAX_PROGRAMS: usize = 4;
pub const MAX_IMAGES: usize = 16;
pub const MAX_CALLS: usize = 8;
/// Accounts an instruction may name.
const MAX_IX_ACCOUNTS: usize = 32;
/// Bytes of a book's digest.
const BOOK: usize = 48;
/// Bytes kept for a message.
pub const MESSAGE: usize = 1_280;
/// The stack and the heap a run may have; an account of claims may keep less, and a run that needs more is refused.
pub const STACK: usize = 64 * FRAME as usize;
pub const HEAP: usize = 32 * 1024;
const FRAME: u64 = 4_096;
const FRAMES: usize = 64;
/// Units an instruction of a transaction may use, growth of an account in one, and instructions run in one transaction.
const UNITS: u64 = 200_000;
const GROWTH: usize = 10_240;
const MAX_DATA: usize = 10 << 20;
const MAX_TRACE: u64 = 64;

const SYSTEM: Key = [0; 32];
/// `SysvarRent111111111111111111111111111111111`, and what an instance's programs find there unless its configuration says otherwise: what Solana has had
/// since it lowered rent to 2,575 lamports a byte, in bincode: that, the threshold 1.0, and 50 percent burnt. Where Solana's is another, the bridge takes no
/// program of the ledger for one whose accounts cross ([`crate::crossing::MOVER`]).
pub const RENT_ID: Key = [
    6, 167, 213, 23, 25, 44, 92, 81, 33, 140, 201, 76, 61, 74, 241, 127, 88, 218, 238, 8, 155, 161, 253, 68, 227, 219, 217, 138, 0, 0, 0, 0,
];
pub type Rent = [u8; 17];
pub const RENT: Rent = [0x0F, 0x0A, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0xF0, 0x3F, 50];
pub const BRIDGE: Key = *b"SolanaSquared bridge program v1.";
pub const TOKEN: Key = [
    6, 221, 246, 225, 215, 101, 161, 147, 217, 203, 225, 70, 206, 235, 121, 172, 28, 180, 133, 237, 95, 91, 55, 145, 58, 140,
    245, 133, 126, 255, 0, 169,
];
pub const TOKEN_2022: Key = [
    6, 221, 246, 225, 238, 117, 143, 222, 24, 66, 93, 188, 228, 108, 205, 218, 182, 26, 252, 77, 131, 185, 13, 39, 254, 189,
    249, 40, 216, 161, 139, 252,
];
const COMPUTE_BUDGET: Key = [
    3, 6, 70, 111, 229, 33, 23, 50, 255, 236, 173, 186, 114, 195, 155, 231, 188, 140, 229, 187, 197, 247, 18, 107, 44, 67, 155,
    58, 64, 0, 0, 0,
];
/// The precompiles: a message that pays for one's signatures has a fee this does not know.
const PRECOMPILES: [Key; 3] = [
    [3, 125, 70, 214, 124, 147, 251, 190, 18, 249, 66, 143, 131, 141, 64, 255, 5, 112, 116, 73, 39, 244, 138, 100, 252, 202, 112, 68, 128, 0, 0, 0],
    [4, 198, 252, 32, 240, 80, 204, 240, 85, 132, 215, 33, 28, 159, 140, 245, 158, 193, 71, 133, 187, 22, 106, 30, 40, 48, 232, 18, 32, 0, 0, 0],
    [6, 146, 13, 236, 47, 234, 113, 181, 183, 35, 129, 77, 116, 45, 169, 3, 28, 131, 231, 95, 219, 121, 93, 86, 142, 117, 71, 128, 32, 0, 0, 0],
];

/// Why a claim is not established.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u32)]
pub enum Refused {
    /// The account is not one of claims, or not in the state for the call.
    State = 300,
    /// Data cut short, or of no known form.
    Shape,
    /// No signature of the statement by the key.
    Signature,
    /// Not this ledger's configuration, or another program than the one that is to go on.
    Chain,
    /// The program of a key does not take the state before to the state after.
    Program,
    /// A message, or an instruction, that is not carried out here.
    Message,
    /// An account the transaction does not write, or not as it is described.
    Account,
    /// Lamports or tokens out of range, or that do not add up.
    Amount,
    /// The bytecode faults, runs out of units, or returns an error.
    Fault,
    /// The run needs more memory than the account has.
    Memory,
    /// The bytecode calls what the execution book does not have.
    Syscall,
    /// The runtime does not let the instruction leave an account so.
    Rule,
    /// A private wire of a circuit whose index is too large for a statement.
    Numeral,
    /// A call said not to run, which nothing here stops.
    Runs,
    /// The instance names no checker of floors, or the check is of another key, unfinished, or of another floor, circuit or environment.
    Floor,
}

type Res<T = ()> = Result<T, Refused>;

// What the account is doing.
pub const IDLE: u64 = 0;
/// Reading the accounts as they were, one by one.
const BEFORE: u64 = 1;
/// Between two instructions.
const WALK: u64 = 2;
/// Inside the bytecode of one.
const RUN: u64 = 3;
/// Reading the accounts as they are left.
const AFTER: u64 = 4;
/// Opening the accounts of a call that is said not to run ([`stuck`]).
const OPENS: u64 = 5;
/// Inside a leg of an account of private notes ([`shielded`]), or after one that gave a pool an order, which the pool's leg has yet to show.
const SHIELDED: u64 = 6;
/// A leg of private notes gave a pool an order, and nothing else is taken before the pool's leg.
pub const ORDERED: u64 = 7;
/// A leg of a child ledger was shown ([`step_child`]), and nothing else is taken before the evidence of the transaction that it is of.
const AWAITS: u64 = 8;

/// Compute units of the work, over what it costs.
use price::BLOCK;

pub mod price {
    pub const CALL: u64 = 12_000;
    /// A block of the sponge.
    pub const BLOCK: u64 = 6_600;
    /// One instruction of the bytecode, and a syscall.
    pub const STEP: u64 = 190;
    pub const SYSCALL: u64 = 900;
    /// One trial for an address of a program; and for how many a call has to have units left to begin with one (Lean `Shown.addressF`). A search takes more once in 65,536.
    pub const TRIAL: u64 = 2_500;
    pub const TRIALS: u64 = 16;
    pub const INSTRUCTION: u64 = 20_000;
}

/// An account with a leg in the transaction.
#[derive(Clone, Copy)]
#[repr(C)]
struct Call {
    key: Dg,
    commitment: Dg,
    /// Lamports the leg moves in, and those the message moved so far, both signed.
    lamports: u64,
    flow: u64,
}

/// A Solana account the transaction writes, as it now is.
#[derive(Clone, Copy)]
#[repr(C)]
struct Image {
    /// Its place among the message's keys.
    index: u64,
    lamports: u64,
    owner: Dg,
    /// Its data in the memory after the head: where, how many bytes, and how many there may be.
    at: u64,
    len: u64,
    cap: u64,
    there: u64,
    /// One more than the number it came down under ([`crossing`]); zero for an account of this ledger's own.
    mark: u64,
    /// How many bytes it had when the running instruction began.
    laid: u64,
    /// What it had when the transaction began ([`crossing::content`]): one more than its bytes, or zero for none; and its lamports.
    was: [u64; 2],
    /// Whether the running program is told only that the bridge has it ([`Tx::enter`]), and its lamports meanwhile.
    aside: [u64; 2],
    /// The digest of its record before, zero where nothing was; and after.
    old: Dg,
    new: Dg,
}

/// The words an account of claims begins with. The message, the stack, the heap, the accounts' data and the input follow.
#[repr(C)]
pub struct Head {
    pub magic: u64,
    pub payer: Dg,
    pub vault: Dg,
    /// The instance's name (Lean `Cx.inst`), which the opening showed to be of the vault and of the configuration `chain`.
    pub inst: Dg,
    /// The digest of the claims so far, in order (Lean `chain` of `Discharge.claim`s).
    pub claims: Dg,
    pub count: u64,
    pub phase: u64,
    /// Claims among them that are not about a call of the queue alone: a key's leg or consent, a floor, a transaction that was signed here or has a leg.
    pub foreign: u64,
    stuck: stuck::Stuck,
    chain: [u64; 7],
    /// Whether the ledger has a checker of floors, it, and the terms made for its statements.
    floors: u64,
    checker: Checker,
    terms: Terms,
    /// Whether the ledger runs Solana transactions, and its programs.
    solana: u64,
    /// The rent its programs are told, and zeros after it.
    rent: [u64; 3],
    programs: u64,
    program: [Dg; MAX_PROGRAMS],
    sealed: [Dg; MAX_PROGRAMS],
    // The transaction.
    message: u64,
    slot: u64,
    fee: u64,
    /// Whether an entry of the queue ordered it.
    ordered: u64,
    /// Where the next instruction is in the message, and how many are left.
    next: u64,
    left: u64,
    calls: u64,
    images: u64,
    at: u64,
    trace: u64,
    call: [Call; MAX_CALLS],
    image: [Image; MAX_IMAGES],
    // The run.
    stack: u64,
    heap: u64,
    data: u64,
    input: u64,
    input_len: u64,
    start: [u64; 2],
    regs: [u64; 11],
    pc: u64,
    spent: u64,
    depth: u64,
    frame: [[u64; 6]; FRAMES],
    // The order that a leg of private notes gave a pool, in the phase `ORDERED`.
    order: shielded::Order,
    /// In the phase [`AWAITS`] and until the evidence is there, the transaction that it has to be of, and the child whose leg waits.
    awaits: Dg,
    child: Dg,
}

pub const HEAD: usize = size_of::<Head>();
// The vault that Lean writes reads the same accounts by the words of `SolanaLift/Shown/Layout.lean` (`headWords`): a field here is a field there.
const _: () = assert!(HEAD == 8 * 1366);
/// Bytes of an account of claims with this much stack, heap, account data and input.
pub const fn space(stack: usize, heap: usize, data: usize, input: usize) -> usize {
    HEAD + MESSAGE + stack + heap + data + input
}

/// The head of an account's bytes, and the memory after it.
pub fn split(b: &mut [u8]) -> Option<(&mut Head, &mut [u8])> {
    if b.as_ptr() as usize % 8 != 0 || b.len() < HEAD + MESSAGE {
        return None;
    }
    let (h, m) = b.split_at_mut(HEAD);
    // SAFETY: aligned, of its size, and any bytes are words.
    Some((unsafe { &mut *h.as_mut_ptr().cast() }, m))
}

/// The head alone, to read.
pub fn head(b: &[u8]) -> Option<&Head> {
    // SAFETY: as in `split`.
    (b.as_ptr() as usize % 8 == 0 && b.len() >= HEAD).then(|| unsafe { &*b.as_ptr().cast() })
}

pub fn dg(b: &[u8]) -> Dg {
    core::array::from_fn(|i| u64_at(b, 8 * i))
}

pub fn bytes(x: &Dg) -> &Key {
    // SAFETY: words are bytes, and the target is little-endian.
    unsafe { &*x.as_ptr().cast() }
}

fn u64_at(b: &[u8], at: usize) -> u64 {
    u64::from_le_bytes(b[at..at + 8].try_into().expect("8 bytes"))
}

fn u32_at(b: &[u8], at: usize) -> u32 {
    u32::from_le_bytes(b[at..at + 4].try_into().expect("4 bytes"))
}

fn short(d: &D50) -> Dg {
    dg(&d[..32])
}

fn chain(l: &[Dg]) -> Dg {
    chain_from(ZERO, l)
}

/// Data of a call, read from the front.
pub struct Reader<'a>(pub &'a [u8]);

impl<'a> Reader<'a> {
    pub fn take(&mut self, n: usize) -> Res<&'a [u8]> {
        let (a, b) = self.0.split_at_checked(n).ok_or(Refused::Shape)?;
        self.0 = b;
        Ok(a)
    }
    pub fn u8(&mut self) -> Res<u8> {
        Ok(self.take(1)?[0])
    }
    pub fn u32(&mut self) -> Res<u32> {
        Ok(u32_at(self.take(4)?, 0))
    }
    pub fn u64(&mut self) -> Res<u64> {
        Ok(u64_at(self.take(8)?, 0))
    }
    pub fn dg(&mut self) -> Res<Dg> {
        Ok(dg(self.take(32)?))
    }
    fn short(&mut self) -> Res<usize> {
        let mut v = 0;
        for shift in [0, 7, 14] {
            let b = self.u8()? as usize;
            if shift == 14 && b > 3 {
                return Err(Refused::Message);
            }
            v |= (b & 0x7F) << shift;
            if b < 0x80 {
                if shift != 0 && b == 0 {
                    return Err(Refused::Message);
                }
                return Ok(v);
            }
        }
        Err(Refused::Message)
    }
    pub(crate) fn long(&mut self) -> Res<&'a [u8]> {
        let n = self.u32()? as usize;
        self.take(n)
    }
}

// --- Programs ---

/// A deployed program, sealed on L1: words `[PROGRAM_MAGIC, key (4), version, entry, instructions, bytes of read-only data, text_vaddr]`, the
/// instructions, the read-only data.
#[derive(Clone, Copy)]
pub struct Prog<'a> {
    pub key: Dg,
    version: u64,
    entry: u64,
    text_vaddr: u64,
    code: &'a [u64],
    ro: &'a [u8],
}

const PROG_HEAD: usize = 10;
pub const TEXT_BASE: u64 = 1 << 32;
pub const RECORD_STACK: usize = 27;

impl<'a> Prog<'a> {
    /// Whether this is the program of an ELF of the third version, given its code, read-only data and entry ([`crate::crossing::strict_elf`]).
    pub fn is(&self, (code, ro, entry): (&[u8], &[u8], u64)) -> bool {
        // SAFETY: words are bytes.
        let own = unsafe { core::slice::from_raw_parts(self.code.as_ptr().cast::<u8>(), 8 * self.code.len()) };
        self.version == 3 && self.text_vaddr == TEXT_BASE && self.entry == entry && own == code && self.ro == ro
    }

    pub fn read(w: &'a [u64]) -> Option<Self> {
        let h = w.get(..PROG_HEAD)?;
        let (code, ro, text_vaddr) = (h[7] as usize, h[8] as usize, h[9]);
        let rest = &w[PROG_HEAD..];
        // The versions before the third have their read-only data from `TEXT_BASE` on, with `.text` inside it at `text_vaddr`.
        // The second moves the memory instructions; no cluster runs it.
        if h[0] != PROGRAM_MAGIC || !matches!(h[5], 0 | 1 | 3) || code == 0 || code > rest.len() || h[6] >= h[7] || h[8] > u32::MAX as u64 || ro.div_ceil(8) != rest.len() - code {
            return None;
        }
        if h[5] == 3 {
            if text_vaddr != TEXT_BASE {
                return None;
            }
        } else {
            let off = text_vaddr.checked_sub(TEXT_BASE)?;
            let code_bytes = h[7].checked_mul(8)?;
            if off.checked_add(code_bytes).is_none_or(|end| end > h[8]) {
                return None;
            }
        }
        let (code, tail) = rest.split_at(code);
        // SAFETY: words are bytes.
        let tail = unsafe { core::slice::from_raw_parts(tail.as_ptr().cast::<u8>(), 8 * tail.len()) };
        Some(Prog { key: h[1..5].try_into().expect("4 words"), version: h[5], entry: h[6], text_vaddr, code, ro: &tail[..ro] })
    }
}

/// What is known of a sealed program once it is hashed: its `solana-squared.program/v2` digest as a ledger's configuration and the sBPF evidence book have it.
#[repr(C)]
pub struct Record {
    pub magic: u64,
    pub sealed: Dg,
    pub key: Dg,
    phase: u64,
    idx: u64,
    lvl: u64,
    carry: u64,
    flags: u64,
    cur: Dg,
    empty: Dg,
    code_root: Dg,
    stack: [Dg; RECORD_STACK],
    pub done: u64,
    digest: [u64; 7],
}

pub const RECORD: usize = size_of::<Record>();
const RECORD_MAGIC: u64 = u64::from_le_bytes(*RECORD_SEED);
const RATE: usize = 136;

pub fn record_mut(b: &mut [u8]) -> Option<&mut Record> {
    // SAFETY: as in `split`.
    (b.as_ptr() as usize % 8 == 0 && b.len() == RECORD).then(|| unsafe { &mut *b.as_mut_ptr().cast() })
}

pub fn record(b: &[u8]) -> Option<&Record> {
    // SAFETY: as in `split`.
    (b.as_ptr() as usize % 8 == 0 && b.len() == RECORD).then(|| unsafe { &*b.as_ptr().cast() })
}

impl Record {
    pub fn begin(&mut self, sealed: Dg, p: &Prog) {
        *self = Record {
            magic: RECORD_MAGIC,
            sealed,
            key: p.key,
            phase: 0,
            idx: 0,
            lvl: 0,
            carry: 0,
            flags: 0,
            cur: ZERO,
            empty: ZERO,
            code_root: ZERO,
            stack: [ZERO; RECORD_STACK],
            done: 0,
            digest: [0; 7],
        };
    }

    /// A hashed program: its key, the digest it is sealed under, and the one a configuration has.
    pub fn hashed(&self) -> Option<(Dg, Dg, D50)> {
        (self.magic == RECORD_MAGIC && self.done == 1).then(|| (self.key, self.sealed, bytes50(&self.digest)))
    }

    /// Go on for `budget` units with `digest50("solana-squared.program/v2", [key, shape, code_root, ro_root, stack_len, text_vaddr])`.
    pub fn hash(&mut self, p: &Prog, budget: u64) -> Res<bool> {
        if self.magic != RECORD_MAGIC || self.key != p.key {
            return Err(Refused::State);
        }
        if self.done == 1 {
            return Ok(true);
        }
        // SAFETY: words are bytes.
        let code_bytes = unsafe { core::slice::from_raw_parts(p.code.as_ptr().cast::<u8>(), 8 * p.code.len()) };
        let mut left = budget / price::BLOCK;
        while left > 0 {
            if self.phase == 4 {
                if left < 2 {
                    break;
                }
                let stack_len: u64 = if self.flags & 1 == 0 {
                    4_096
                } else if p.version == 0 {
                    131_072
                } else {
                    65_536
                };
                let shape = [p.version, p.code.len() as u64, p.entry, p.ro.len() as u64];
                let d = digest50_framed(
                    b"solana-squared.program/v2",
                    &[
                        bytes(&p.key),
                        bytes(&shape),
                        bytes(&self.code_root),
                        bytes(&self.cur),
                        &stack_len.to_le_bytes(),
                        &p.text_vaddr.to_le_bytes(),
                    ],
                );
                self.digest = words50(&d);
                self.done = 1;
                return Ok(true);
            }
            if self.phase > 4 {
                return Err(Refused::State);
            }
            left -= 1;
            let is_code = self.phase < 2;
            let (buf, byte_len) = if is_code { (code_bytes, code_bytes.len()) } else { (p.ro, p.ro.len()) };
            let used = (byte_len as u64).div_ceil(64).max(1);
            let mut depth: u64 = 0;
            while (1u64 << depth) < used {
                depth += 1;
            }
            if self.phase == 0 || self.phase == 2 {
                if self.carry == 0 {
                    let mut leaf = [0u8; 64];
                    let off = (self.idx as usize).saturating_mul(64);
                    if off < byte_len {
                        let n = (byte_len - off).min(64);
                        leaf[..n].copy_from_slice(&buf[off..off + n]);
                        if is_code {
                            for k in 0..(n / 8) {
                                if self.flags & 2 != 0 {
                                    self.flags &= !2;
                                } else {
                                    let w = u64::from_le_bytes(leaf[8 * k..8 * k + 8].try_into().expect("8"));
                                    let opc = w as u8;
                                    let src = ((w >> 12) & 0x0f) as u8;
                                    if (opc == 0x85 && src == 1) || opc == 0x8d {
                                        self.flags |= 1;
                                    }
                                    if opc == 0x18 {
                                        self.flags |= 2;
                                    }
                                }
                            }
                        }
                    }
                    let a: Dg = core::array::from_fn(|i| u64::from_le_bytes(leaf[8 * i..8 * i + 8].try_into().expect("8")));
                    let b: Dg = core::array::from_fn(|i| u64::from_le_bytes(leaf[32 + 8 * i..40 + 8 * i].try_into().expect("8")));
                    self.cur = compress(&a, &b);
                    self.lvl = 0;
                    if self.idx & 1 == 1 {
                        self.carry = 1;
                    } else {
                        self.stack[0] = self.cur;
                        self.idx += 1;
                        if self.idx == used {
                            if used == (1u64 << depth) {
                                let d = depth as usize;
                                if d >= RECORD_STACK {
                                    return Err(Refused::State);
                                }
                                if is_code {
                                    self.code_root = self.stack[d];
                                    self.phase = 2;
                                    self.idx = 0;
                                    self.lvl = 0;
                                    self.carry = 0;
                                    self.cur = ZERO;
                                    self.empty = ZERO;
                                } else {
                                    self.cur = self.stack[d];
                                    self.phase = 4;
                                    self.idx = 0;
                                    self.lvl = 0;
                                    self.carry = 0;
                                    self.empty = ZERO;
                                }
                            } else {
                                self.phase += 1;
                                self.lvl = 0;
                                self.carry = 0;
                            }
                        }
                    }
                } else {
                    let l = self.lvl as usize;
                    if l >= RECORD_STACK {
                        return Err(Refused::State);
                    }
                    self.cur = compress(&self.stack[l], &self.cur);
                    self.lvl += 1;
                    if (self.idx >> self.lvl) & 1 == 1 {
                        self.carry = 1;
                    } else {
                        let nl = self.lvl as usize;
                        if nl >= RECORD_STACK {
                            return Err(Refused::State);
                        }
                        self.stack[nl] = self.cur;
                        self.idx += 1;
                        self.carry = 0;
                        if self.idx == used {
                            if used == (1u64 << depth) {
                                let d = depth as usize;
                                if d >= RECORD_STACK {
                                    return Err(Refused::State);
                                }
                                if is_code {
                                    self.code_root = self.stack[d];
                                    self.phase = 2;
                                    self.idx = 0;
                                    self.lvl = 0;
                                    self.carry = 0;
                                    self.cur = ZERO;
                                    self.empty = ZERO;
                                } else {
                                    self.cur = self.stack[d];
                                    self.phase = 4;
                                    self.idx = 0;
                                    self.lvl = 0;
                                    self.carry = 0;
                                    self.empty = ZERO;
                                }
                            } else {
                                self.phase += 1;
                                self.lvl = 0;
                                self.carry = 0;
                            }
                        }
                    }
                }
            } else if self.carry == 0 {
                self.empty = compress(&ZERO, &ZERO);
                self.cur = self.empty;
                self.lvl = 0;
                self.carry = 1;
            } else if self.carry == 1 {
                if (used >> self.lvl) & 1 == 1 {
                    let l = self.lvl as usize;
                    if l >= RECORD_STACK {
                        return Err(Refused::State);
                    }
                    self.cur = compress(&self.stack[l], &self.cur);
                } else {
                    self.cur = compress(&self.cur, &self.empty);
                }
                self.lvl += 1;
                if self.lvl == depth {
                    if is_code {
                        self.code_root = self.cur;
                        self.phase = 2;
                        self.idx = 0;
                        self.lvl = 0;
                        self.carry = 0;
                        self.cur = ZERO;
                        self.empty = ZERO;
                    } else {
                        self.phase = 4;
                        self.idx = 0;
                        self.lvl = 0;
                        self.carry = 0;
                        self.empty = ZERO;
                    }
                } else {
                    self.carry = 2;
                }
            } else {
                self.empty = compress(&self.empty, &self.empty);
                self.carry = 1;
            }
        }
        Ok(false)
    }
}

fn words50(d: &D50) -> [u64; 7] {
    let mut w = [0; 7];
    for (w, c) in w.iter_mut().zip(d.chunks(8)) {
        let mut b = [0; 8];
        b[..c.len()].copy_from_slice(c);
        *w = u64::from_le_bytes(b);
    }
    w
}

fn bytes50(w: &[u64; 7]) -> D50 {
    let mut d = [0; 50];
    d.chunks_mut(8).zip(w).for_each(|(c, w)| c.copy_from_slice(&w.to_le_bytes()[..c.len()]));
    d
}

// --- Opening ---

/// Begin the claims of the ledger of `vault`: whose they are is computed from its configuration, and a vault compares it with the
/// instance in its proof. Data: stack and heap to keep (`u32` each), the step book's digest, and for a ledger that runs Solana
/// transactions a 1, its assets, its bridged assets (each with a `u32` length), the token program, the profile's id and the rent, as
/// `evidence::Chain::digest` has them; its programs are the `records` that `record_at` gives, in order ([`Record::hashed`]). Otherwise
/// a 0. Then for a ledger with treasuries a 1 and its [`Checker`], or a 0.
pub fn open(h: &mut Head, m: &[u8], payer: &Key, vault: &Key, data: &[u8], records: usize, record_at: impl Fn(usize) -> Option<(Dg, Dg, D50)>) -> Res {
    if h.magic != 0 {
        return Err(Refused::State);
    }
    // Whatever the account held, nothing of it is taken for a claim or for work done.
    // SAFETY: `Head` is words, and all zero they are a head with nothing under way. In place: it is larger than a stack frame.
    unsafe { core::ptr::write_bytes(h, 0, 1) };
    let mut r = Reader(data);
    let (stack, heap) = (r.u32()? as usize, r.u32()? as usize);
    if stack % 8 != 0 || heap % 8 != 0 || stack > STACK || heap > HEAP || MESSAGE + stack + heap > m.len() {
        return Err(Refused::Memory);
    }
    let book = r.take(BOOK)?;
    let mut id = wide(&dg(vault));
    let solana = r.u8()?;
    if solana == 1 || solana == 2 {
        if solana == 2 {
            id = r.take(50)?.try_into().expect("50 bytes");
        }
        let (assets, bridged, token, profile, rent) = (r.long()?, r.long()?, r.take(32)?, r.take(1)?, r.take(17)?);
        if records > MAX_PROGRAMS {
            return Err(Refused::Chain);
        }
        let mut programs = [0; 50 * MAX_PROGRAMS];
        for i in 0..records {
            let d;
            (h.program[i], h.sealed[i], d) = record_at(i).ok_or(Refused::Chain)?;
            programs[50 * i..50 * i + 50].copy_from_slice(&d);
        }
        let chain = digest50_framed(b"solana-squared.chain/v1", &[&id, assets, bridged, &programs[..50 * records], token, profile, rent]);
        (h.chain, h.solana, h.programs) = (words50(&chain), 1, records as u64);
        h.rent = [u64_at(rent, 0), u64_at(rent, 8), rent[16] as u64];
        id = digest50_framed(b"solana-squared.step-solana/v1", &[&id, &chain]);
    } else if solana != 0 || records != 0 {
        return Err(Refused::Chain);
    }
    if r.u8()? == 1 {
        h.checker = Checker::from_bytes(r.take(CHECKER)?.try_into().expect("a checker"));
        h.floors = 1;
        h.terms.begin(&h.checker);
        id = digest50_framed(b"solana-squared.step-floors/v1", &[&id, &h.checker.digest()]);
    }
    if !r.0.is_empty() {
        return Err(Refused::Shape);
    }
    (h.payer, h.vault, h.stack, h.heap) = (dg(payer), dg(vault), stack as u64, heap as u64);
    h.inst = short(&digest50_framed(b"solana-squared.step-instance/v1", &[&id, book]));
    h.magic = MAGIC;
    Ok(())
}

/// Whether all the claims of `h` are about calls of the queue, by themselves: so a batch that leaves them has nothing of anybody's choice in them
/// (Lean `Mempool.Faithful`).
pub fn of_the_queue(h: &Head) -> bool {
    h.foreign == 0
}

/// Whether `h` is of `vault`'s ledger `inst`, has nothing under way, and established the claims with the digest `claims`.
pub fn shows(h: &Head, vault: &Dg, inst: &Dg, claims: &Dg) -> bool {
    h.magic == MAGIC && h.phase == IDLE && h.vault == *vault && h.inst == *inst && h.claims == *claims && h.count != 0
}

impl Head {
    /// The statement whose blocks are `l` holds.
    fn holds(&mut self, l: &[Dg]) {
        self.claims = compress(&self.claims, &chain(l));
        self.count += 1;
    }

    /// Whether the ledger runs the program at `key`, sealed under `digest`.
    pub fn runs(&self, key: &Dg, digest: &Dg) -> bool {
        (0..self.programs as usize).any(|i| self.program[i] == *key && self.sealed[i] == *digest)
    }

    /// Whether an account that has what its programs' rent asks for has what `rent` does.
    pub fn covers(&self, rent: &Rent) -> bool {
        let here = crossing::per_byte([self.rent[0], self.rent[1]]);
        crossing::per_byte([u64_at(rent, 0), u64_at(rent, 8)]).is_some_and(|n| here.is_some_and(|here| n <= here))
    }

    /// Nothing is under way, but for a child's leg that waits for the evidence of its transaction.
    fn takes_message(&self) -> Res {
        if self.magic == MAGIC && matches!(self.phase, IDLE | AWAITS) { Ok(()) } else { Err(Refused::State) }
    }

    fn idle(&self) -> Res {
        if self.magic == MAGIC && self.phase == IDLE { Ok(()) } else { Err(Refused::State) }
    }
}

// --- Keys ---

const SIGNER: u8 = 0;
const PROGRAM: u8 = 1;
const VAULT: u8 = 2;

/// The digest a treasury's key goes by.
pub(crate) fn vault_vk(floor: &[u8], circuit: &[u8], owner: &Key) -> Dg {
    short(&digest50_framed(b"solana-squared.vk.vault/v1", &[floor, circuit, owner]))
}

/// The digest a program's key goes by.
pub(crate) fn program_vk(prog: &[u8], circuit: &[u8], owner: &Key) -> Dg {
    short(&digest50_framed(b"solana-squared.vk.program/v1", &[prog, circuit, owner]))
}

/// The key of an Ed25519 signer.
pub(crate) fn signer_vk(pk: &Key) -> Dg {
    short(&digest50_framed(b"solana-squared.vk.signer/v1", &[pk]))
}

/// The key of the accounts that proofs of a `SemVm` book move, by the digest of the book's sealed key. The state before a run is the digest of what it proves.
pub fn book_vk(key: &Key) -> Dg {
    short(&digest50_framed(b"solana-squared.vk.book/v1", &[key]))
}

/// Whether `check` are the words of a finished check of a proof, under the key that `vk` is of, of `statement` (Lean `Native.proves`). Whoever chose the account's
/// key chose the book, so what it takes for a proof is theirs to say.
pub fn proves(check: &[u64], vk: &Dg, statement: &Dg) -> bool {
    use machine::{CHECK_MAGIC, DONE, STATEMENT_WORDS, c};
    let Some(st) = check.get(c::LEN..c::LEN + STATEMENT_WORDS) else { return false };
    let key: Dg = check[c::KEY..c::PHASE].try_into().expect("a digest");
    check[c::MAGIC] == CHECK_MAGIC && check[c::PHASE] == DONE && st[4..8] == statement[..] && book_vk(bytes(&key)) == *vk
}

/// The commitment of a program account in state `v`.
pub(crate) fn cell(v: u64) -> Dg {
    short(&digest50_framed(b"solana-squared.cell/v1", &[&v.to_le_bytes()]))
}

/// A leg (Lean `legOf`). Data: 0 for the key of a signer, 1 for a program's or 2 for a treasury's; the signer or the owner; the transaction, the account,
/// its commitment after, lamports, asset and amount moved in, the nonce, the slot. A signer's: the commitment before. A program's:
/// the circuit's digest, the states before and after, and the program. A treasury's: its floor's digest, the counts before and after, the
/// length of the circuit's code (`u16`), the code, and the wires ([`vault_floor::satisfied`]). `signed` says whether a key signed a
/// message.
pub fn leg(h: &mut Head, data: &[u8], signed: impl Fn(&Key, &[u8]) -> bool) -> Res {
    h.idle()?;
    let mut r = Reader(data);
    let kind = r.u8()?;
    let pk: &Key = r.take(32)?.try_into().expect("32 bytes");
    let (tx, key, com) = (r.dg()?, r.dg()?, r.dg()?);
    let moves = [r.u64()?, r.u64()?, r.u64()?, 0];
    let (nonce, slot) = (r.u64()?, r.u64()?);
    let (before, vk) = match kind {
        SIGNER => {
            let before = r.dg()?;
            if !r.0.is_empty() {
                return Err(Refused::Shape);
            }
            (before, signer_vk(pk))
        }
        PROGRAM => {
            let circuit = r.take(50)?;
            let (from, to) = (r.u64()?, r.u64()?);
            if canon(r.0, from)? != to || cell(to) != com {
                return Err(Refused::Program);
            }
            (cell(from), program_vk(&canon_digest(r.0), circuit, pk))
        }
        VAULT => {
            let floor = r.take(50)?;
            let (from, to) = (r.u64()?, r.u64()?);
            let n = u16::from_le_bytes(r.take(2)?.try_into().expect("2 bytes")) as usize;
            let circuit = Circuit::read(r.take(n)?)?;
            vault_floor::satisfied(&circuit, from, to, &mut r)?;
            // Lamports alone, and as many out as the count gained.
            let out = to as i128 - from as i128;
            if !r.0.is_empty() || cell(to) != com || moves[1..3] != [0, 0] || moves[0] as i64 as i128 != -out {
                return Err(Refused::Program);
            }
            (cell(from), vault_vk(floor, &circuit.digest(), pk))
        }
        _ => return Err(Refused::Shape),
    };
    let blocks = [tx, key, com, moves, before, vk, h.inst, [1, nonce, slot, 0]];
    if !signed(pk, &wide(&chain(&blocks))) {
        return Err(Refused::Signature);
    }
    h.foreign += 1;
    h.holds(&blocks);
    Ok(())
}

/// A leg under a book's key, by a finished check of a proof of it (Lean `Call.provenLeg`). Data: the transaction, the account, its commitment after, lamports, asset and
/// amount moved in, the commitment before, the key, the nonce, the slot.
pub fn proven_leg(h: &mut Head, data: &[u8], check: &[u64]) -> Res {
    h.idle()?;
    let mut r = Reader(data);
    let (tx, key, com) = (r.dg()?, r.dg()?, r.dg()?);
    let moves = [r.u64()?, r.u64()?, r.u64()?, 0];
    let (before, vk) = (r.dg()?, r.dg()?);
    let blocks = [tx, key, com, moves, before, vk, h.inst, [1, r.u64()?, r.u64()?, 0]];
    if !r.0.is_empty() {
        return Err(Refused::Shape);
    }
    if !proves(check, &vk, &chain(&blocks)) {
        return Err(Refused::Signature);
    }
    h.foreign += 1;
    h.holds(&blocks);
    Ok(())
}

/// A leg of a child ledger settled by a transparent `SemVm` batch proof (`child_check`) under one
/// of this vault's registered proof keys and optional child claims (`child_claims`).
///
/// The parent's Solana message must already be written at `m[..msg_len]`. The child's instance,
/// step code, and `VkDesc::Step` key are derived on-chain from the parent's authenticated `h.chain`
/// and `h.inst`, and the child's deposits, exits, lamport delta, and parent transaction digest are
/// recomputed directly from `m[..msg_len]`.
///
/// That an account which goes down was sealed by its program, and who signed the message, is shown by the evidence of the message alone ([`Tx`]). A batch leaves
/// a claim of that only where the transaction writes an account of Solana, and which of the message's accounts are written is not to be seen here: one may be named as
/// a program, or have a leg of its own. So the claims wait for the evidence of this very transaction ([`AWAITS`]): without it they are of no use to a vault.
pub fn step_child(
    h: &mut Head,
    m: &[u8],
    hash: &impl Keccak256Oracle,
    vault_execution: &[u8; 32],
    data: &[u8],
    child_check: &[u64],
    child_claims: Option<&Head>,
) -> Res {
    h.idle()?;
    if h.solana != 1 {
        return Err(Refused::Chain);
    }
    let mut r = Reader(data);
    let child_key = r.dg()?;
    let msg_len = u16::from_le_bytes(r.take(2)?.try_into().expect("2 bytes")) as usize;
    let nonce = r.u64()?;
    let slot = r.u64()?;
    let book = r.take(BOOK)?;
    let (assets, bridged, programs) = (r.long()?, r.long()?, r.long()?);
    let (token, profile, rent) = (r.take(32)?, r.take(1)?, r.take(17)?);
    let vault_keys = r.long()?;
    if !r.0.is_empty() || msg_len > MESSAGE || programs.len() != 50 * h.programs as usize {
        return Err(Refused::Shape);
    }

    // Authenticate `(book, assets, bridged, programs, token, profile, rent)` against `h.chain` and `h.inst`.
    let parent_id = wide(&h.vault);
    let parent_chain = digest50_framed(b"solana-squared.chain/v1", &[&parent_id, assets, bridged, programs, token, profile, rent]);
    if words50(&parent_chain) != h.chain {
        return Err(Refused::Chain);
    }
    let mut pid = digest50_framed(b"solana-squared.step-solana/v1", &[&parent_id, &parent_chain]);
    if h.floors == 1 {
        pid = digest50_framed(b"solana-squared.step-floors/v1", &[&pid, &h.checker.digest()]);
    }
    if short(&digest50_framed(b"solana-squared.step-instance/v1", &[&pid, book])) != h.inst {
        return Err(Refused::Chain);
    }

    // Derive the child's authentic instance and `VkDesc::Step` key.
    let child_id = wide(&chain(&[h.inst, child_key, [13, 0, 0, 0]]));
    let child_chain = digest50_framed(b"solana-squared.chain/v1", &[&child_id, assets, bridged, programs, token, profile, rent]);
    let child_step_id = digest50_framed(b"solana-squared.step-solana/v1", &[&child_id, &child_chain]);
    let child_inst = short(&digest50_framed(b"solana-squared.step-instance/v1", &[&child_step_id, book]));
    let child_chain_code = digest50_framed(b"solana-squared.chain-code/v1", &[&[], assets, bridged, programs, token, profile, rent]);
    let child_step_code = digest50_framed(b"solana-squared.step-code/v1", &[book, profile, &child_chain_code, &[]]);
    let child_vk = short(&digest50_framed(b"solana-squared.vk.step/v1", &[&child_step_code]));

    // Verify `child_check` is a finished check under one of the vault's registered proof keys.
    if vault_keys.is_empty()
        || vault_keys.len() > 32 * settle::MAX_KEYS
        || vault_keys.len() % 32 != 0
        || settle::name(hash, &h.inst, vault_keys) != *vault_execution
    {
        return Err(Refused::Chain);
    }
    if child_check.len() < machine::c::LEN + machine::STATEMENT_WORDS
        || child_check[machine::c::MAGIC] != machine::CHECK_MAGIC
        || child_check[machine::c::PHASE] != machine::DONE
    {
        return Err(Refused::Signature);
    }
    let ck: Dg = child_check[machine::c::KEY..machine::c::PHASE].try_into().expect("a digest");
    if !vault_keys.chunks_exact(32).any(|k| k == bytes(&ck)) {
        return Err(Refused::Chain);
    }
    let b = settle::batch_ref(child_check).ok_or(Refused::Shape)?;
    if b.instance != child_inst {
        return Err(Refused::Chain);
    }
    if b.claims != ZERO && !child_claims.is_some_and(|c| shows(c, &h.vault, &child_inst, &b.claims)) {
        return Err(Refused::Signature);
    }

    // Parse parent message at `m[..msg_len]` and verify tx digest and child deposits/exits.
    let msg_bytes = m.get(..msg_len).ok_or(Refused::Memory)?;
    let (msg, prog_bits, _) = plan(h, msg_bytes, 1)?;
    if !msg.keys.iter().any(|k| dg(k) == child_key) {
        return Err(Refused::Message);
    }
    let (exit_count, _) = exits(msg_bytes, &msg)?;
    let mut owed = ZERO;
    for n in (0..exit_count).rev() {
        owed = owe(&exit_at(msg_bytes, &msg, n)?, &owed);
    }
    let salt = short(&digest50_framed(b"solana-squared.tx/v1", &[msg_bytes]));
    let mut tx = compress(&ZERO, &compress(&salt, &owed));
    for (i, k) in msg.keys.iter().enumerate() {
        let kd = dg(k);
        if kd != child_key && written(h, &prog_bits, i, &kd) {
            tx = compress(&tx, &kd);
        }
    }
    tx = compress(&tx, &child_key);

    let (mut dep_told, mut exit_told, mut gained) = (ZERO, ZERO, 0i128);
    let mut at = msg.body;
    for _ in 0..msg.instructions {
        let (ix, next) = instruction(msg_bytes, at)?;
        let program = msg.key(ix.program)?;
        let acct = |idx: usize| -> Res<Dg> {
            let i = *ix.accounts.get(idx).ok_or(Refused::Message)? as usize;
            Ok(dg(msg.key(i)?))
        };
        if *program == SYSTEM {
            if let [2, 0, 0, 0, amt @ ..] = ix.data
                && amt.len() == 8
            {
                let (src, dst, amount) = (acct(0)?, acct(1)?, u64_at(amt, 0));
                if dst == child_key {
                    return Err(Refused::Rule);
                }
                if src == child_key {
                    if amount >= LIMIT {
                        return Err(Refused::Amount);
                    }
                    let x = Crossing::value(dst, amount);
                    exit_told = chain_from(exit_told, &x.blocks(2));
                    gained -= i128::from(amount);
                }
            }
        } else if *program == BRIDGE {
            match ix.data {
                [0, rest @ ..] if rest.len() == 58 => {
                    let (src, dst, amount) = (acct(0)?, acct(1)?, u64_at(rest, 0));
                    if src == child_key {
                        return Err(Refused::Rule);
                    }
                    if dst == child_key {
                        if rest[40..58] != [0; 18] || amount >= LIMIT {
                            return Err(Refused::Amount);
                        }
                        let x = Crossing { to: dg(&rest[8..40]), n: amount, kind: VALUE, data: carried(&src, &ZERO) };
                        dep_told = chain_from(dep_told, &x.blocks(1));
                        gained += i128::from(amount);
                    }
                }
                [1, rest @ ..] if rest.len() == 40 => {
                    if acct(0)? == child_key {
                        return Err(Refused::Rule);
                    }
                }
                [2, rest @ ..] if rest.len() > 40 => {
                    if acct(0)? == child_key {
                        return Err(Refused::Rule);
                    }
                }
                [3, rest @ ..] if rest.len() > 8 => {
                    let (src, dst, amount) = (acct(0)?, acct(1)?, u64_at(rest, 0));
                    if src == child_key {
                        return Err(Refused::Rule);
                    }
                    if dst == child_key {
                        let sub = &rest[8..];
                        let sub_msg = Message::read(sub)?;
                        if sub_msg.signers == 0 || !sub_msg.keys[..sub_msg.signers].iter().all(|k| msg.keys[..msg.signers].contains(k)) {
                            return Err(Refused::Message);
                        }
                        if amount >= LIMIT {
                            return Err(Refused::Amount);
                        }
                        let to = dg(&sub_msg.keys[0]);
                        let what = short(&digest50_framed(b"solana-squared.tx/v1", &[sub]));
                        let x = Crossing { to, n: amount, kind: CALL, data: carried(&src, &what) };
                        dep_told = chain_from(dep_told, &x.blocks(1));
                        gained += i128::from(amount);
                    }
                }
                [5, rest @ ..] if rest.len() == 40 => {
                    let (back, dst, amount) = (acct(0)?, acct(1)?, u64_at(rest, 0));
                    if dst == child_key {
                        if amount >= LIMIT {
                            return Err(Refused::Amount);
                        }
                        let x = Crossing { to: back, n: amount, kind: ACCOUNT, data: carried(&back, &dg(&rest[8..])) };
                        dep_told = chain_from(dep_told, &x.blocks(1));
                        gained += i128::from(amount);
                    }
                }
                [6, rest @ ..] if rest.len() == 40 || rest.len() == 16 => {
                    let (acc, dst, amount) = (acct(0)?, acct(1)?, u64_at(rest, 0));
                    if dst == child_key {
                        if amount >= LIMIT {
                            return Err(Refused::Amount);
                        }
                        let x = if rest.len() == 40 {
                            Crossing { to: acc, n: amount, kind: ACCOUNT, data: dg(&rest[8..]) }
                        } else {
                            Crossing::given_back(acc, amount, u64_at(&rest[8..], 0))
                        };
                        exit_told = chain_from(exit_told, &x.blocks(2));
                        gained -= i128::from(amount);
                    }
                }
                [7, rest @ ..] if rest.len() == 16 => {
                    let (src, dst, amount) = (acct(0)?, acct(1)?, u64_at(rest, 0));
                    if dst == child_key {
                        return Err(Refused::Rule);
                    }
                    if src == child_key {
                        if amount >= LIMIT {
                            return Err(Refused::Amount);
                        }
                        let x = Crossing::given_back(dst, amount, u64_at(&rest[8..], 0));
                        exit_told = chain_from(exit_told, &x.blocks(2));
                        gained -= i128::from(amount);
                    }
                }
                _ => {}
            }
        }
        at = next;
    }

    if dep_told != b.deposits_digest() || exit_told != b.exits_digest() {
        return Err(Refused::Amount);
    }
    let lamports = i64::try_from(gained).map_err(|_| Refused::Amount)?;
    if lamports.unsigned_abs() >= LIMIT {
        return Err(Refused::Amount);
    }
    let blocks = [tx, child_key, b.post, [lamports as u64, 0, 0, 0], b.pre, child_vk, h.inst, [1, nonce, slot, 0]];
    h.foreign += 1;
    h.holds(&blocks);
    (h.awaits, h.child, h.phase) = (tx, child_key, AWAITS);
    Ok(())
}

/// A key's consent to its successor (Lean `consentOf`). Data: the kind of the present key and who signs for it, the account, the next
/// key, the nonce; for a program's key the digests of the program and the circuit, for a treasury's those of the floor and the circuit.
pub fn consent(h: &mut Head, data: &[u8], signed: impl Fn(&Key, &[u8]) -> bool) -> Res {
    h.idle()?;
    let mut r = Reader(data);
    let kind = r.u8()?;
    let pk: &Key = r.take(32)?.try_into().expect("32 bytes");
    let (key, next, nonce) = (r.dg()?, r.dg()?, r.u64()?);
    let vk = match kind {
        SIGNER => signer_vk(pk),
        PROGRAM => program_vk(r.take(50)?, r.take(50)?, pk),
        VAULT => vault_vk(r.take(50)?, r.take(50)?, pk),
        _ => return Err(Refused::Shape),
    };
    let to = chain(&[key, next, [3, nonce, 0, 0]]);
    if !r.0.is_empty() {
        return Err(Refused::Shape);
    }
    if !signed(pk, &digest50_framed(b"solana-squared.step-consent/v1", &[&wide(&h.inst), &wide(&to)])) {
        return Err(Refused::Signature);
    }
    h.foreign += 1;
    h.holds(&[vk, to, [4, 0, 0, 0]]);
    Ok(())
}

/// That a program's key refines the floor that is the program (Lean `floorOf`): a leg under the key runs the program ([`leg`]), so
/// the two are one. Data: the digests of the program and the circuit, the owner.
pub fn floor(h: &mut Head, data: &[u8]) -> Res {
    h.idle()?;
    if data.len() != 132 {
        return Err(Refused::Shape);
    }
    let (prog, rest) = data.split_at(50);
    let (circuit, owner) = rest.split_at(50);
    h.foreign += 1;
    h.holds(&[dg(&prog[..32]), program_vk(prog, circuit, owner.try_into().expect("32 bytes")), [5, 0, 0, 0]]);
    Ok(())
}

/// Make the digest of the number `n` and keep it, for a floor's statement of numbers so large that one call cannot write them all.
pub fn number(h: &mut Head, n: u64) -> Res {
    h.idle()?;
    if h.floors != 1 {
        return Err(Refused::Floor);
    }
    h.terms.make(n);
    Ok(())
}

/// That a treasury's key refines its floor (Lean `floorOf`, `Seen.admitted`): `check` are the words of a check this program made and
/// finished ([`machine::DONE`]) under the key the instance names, and its statement is that the kernel accepts a proof of the statement
/// about this floor and this circuit. Data: the owner, the floor's unit and count, the circuit's code. Every one of them goes into the
/// digest that is chained, and the last three into the statement compared.
pub fn admitted(h: &mut Head, data: &[u8], check: &[u64]) -> Res {
    use machine::{CHECK_MAGIC, DONE, STATEMENT_WORDS, c};
    h.idle()?;
    let mut r = Reader(data);
    let owner: &Key = r.take(32)?.try_into().expect("32 bytes");
    let (unit, count) = (r.u64()?, r.u64()?);
    let circuit = Circuit::read(r.0)?;
    let st = check.get(c::LEN..c::LEN + STATEMENT_WORDS).ok_or(Refused::Floor)?;
    if h.floors != 1 || check[c::MAGIC] != CHECK_MAGIC || check[c::PHASE] != DONE || check[c::KEY..c::PHASE] != h.checker.key {
        return Err(Refused::Floor);
    }
    let (pre, post) = h.checker.roots(&mut h.terms, unit, count, &circuit)?;
    if st[4..8] != pre || st[11..15] != post {
        return Err(Refused::Floor);
    }
    let floor = h.checker.floor(unit, count);
    h.foreign += 1;
    h.holds(&[short(&floor), vault_vk(&floor, &circuit.digest(), owner), [5, 0, 0, 0]]);
    Ok(())
}

// --- A key's program ---

pub(crate) fn canon_digest(b: &[u8]) -> D50 {
    digest50_framed(b"panzk.vk-refine.program", &[b])
}

/// Nesting of a program's commands and expressions.
const NEST: usize = 24;

/// Lean `ExecCanon`, of the program with the prefix code `b` on `input`. A failed assertion and a value past 64 bits are refused.
pub fn canon(b: &[u8], input: u64) -> Res<u64> {
    let mut at = 0;
    let mut regs = [input, 0, 0];
    cmd(b, &mut at, &mut regs, true, NEST)?;
    let out = exp(b, &mut at, &regs, NEST)?;
    if at == b.len() { Ok(out) } else { Err(Refused::Shape) }
}

fn byte(b: &[u8], at: &mut usize) -> Res<u8> {
    let x = *b.get(*at).ok_or(Refused::Shape)?;
    *at += 1;
    Ok(x)
}

/// The value of the expression at `at`, which is passed over.
fn exp(b: &[u8], at: &mut usize, regs: &[u64; 3], nest: usize) -> Res<u64> {
    let nest = nest.checked_sub(1).ok_or(Refused::Shape)?;
    let op = byte(b, at)?;
    match op {
        0 => regs.get(byte(b, at)? as usize).copied().ok_or(Refused::Shape),
        1 => {
            let w = b.get(*at..*at + 8).ok_or(Refused::Shape)?;
            *at += 8;
            Ok(u64_at(w, 0))
        }
        2..=4 => {
            let (x, y) = (exp(b, at, regs, nest)?, exp(b, at, regs, nest)?);
            match op {
                2 => x.checked_add(y),
                3 => x.checked_mul(y),
                _ => Some(x.saturating_sub(y)),
            }
            .ok_or(Refused::Program)
        }
        _ => Err(Refused::Shape),
    }
}

/// Pass over the expression at `at`.
fn skip(b: &[u8], at: &mut usize, nest: usize) -> Res {
    let nest = nest.checked_sub(1).ok_or(Refused::Shape)?;
    match byte(b, at)? {
        0 => drop(byte(b, at)?),
        1 => *at += 8,
        2..=4 => {
            skip(b, at, nest)?;
            skip(b, at, nest)?;
        }
        _ => return Err(Refused::Shape),
    }
    Ok(())
}

/// Run the command at `at`, or with `on` unset pass over it.
fn cmd(b: &[u8], at: &mut usize, regs: &mut [u64; 3], on: bool, nest: usize) -> Res {
    let nest = nest.checked_sub(1).ok_or(Refused::Shape)?;
    let value = |at: &mut usize, regs: &[u64; 3]| if on { exp(b, at, regs, nest) } else { skip(b, at, nest).map(|()| 0) };
    match byte(b, at)? {
        0 => {}
        1 => {
            let r = byte(b, at)? as usize;
            let v = value(at, regs)?;
            let r = regs.get_mut(r).ok_or(Refused::Shape)?;
            if on {
                *r = v;
            }
        }
        2 => {
            cmd(b, at, regs, on, nest)?;
            cmd(b, at, regs, on, nest)?;
        }
        3 => {
            let (x, y) = (value(at, regs)?, value(at, regs)?);
            cmd(b, at, regs, on && x <= y, nest)?;
            cmd(b, at, regs, on && x > y, nest)?;
        }
        4 => {
            let (x, y) = (value(at, regs)?, value(at, regs)?);
            if on && x > y {
                return Err(Refused::Program);
            }
        }
        5 => {
            let n = value(at, regs)?;
            let from = *at;
            cmd(b, at, regs, false, nest)?;
            let to = *at;
            for _ in 0..n {
                *at = from;
                cmd(b, at, regs, true, nest)?;
            }
            *at = to;
        }
        _ => return Err(Refused::Shape),
    }
    Ok(())
}

// --- Messages ---

/// A legacy message.
struct Message<'a> {
    signers: usize,
    ro_signed: usize,
    ro_unsigned: usize,
    keys: &'a [Key],
    lifetime: &'a [u8],
    /// Where its instructions are, after their number.
    body: usize,
    instructions: usize,
}

struct Ix<'a> {
    program: usize,
    accounts: &'a [u8],
    data: &'a [u8],
}

impl<'a> Message<'a> {
    fn read(b: &'a [u8]) -> Res<Self> {
        let mut r = Reader(b);
        let head = r.take(3)?;
        if head[0] & 0x80 != 0 {
            return Err(Refused::Message);
        }
        let n = r.short()?;
        let keys = r.take(32 * n)?.as_chunks::<32>().0;
        let lifetime = r.take(32)?;
        let instructions = r.short()?;
        let m = Message {
            signers: head[0] as usize,
            ro_signed: head[1] as usize,
            ro_unsigned: head[2] as usize,
            keys,
            lifetime,
            body: b.len() - r.0.len(),
            instructions,
        };
        if n > 64 || m.signers == 0 || m.ro_signed >= m.signers || m.signers + m.ro_unsigned > n {
            Err(Refused::Message)
        } else {
            Ok(m)
        }
    }

    fn writable(&self, i: usize) -> bool {
        if i < self.signers { i + self.ro_signed < self.signers } else { i + self.ro_unsigned < self.keys.len() }
    }

    fn key(&self, i: usize) -> Res<&'a Key> {
        self.keys.get(i).ok_or(Refused::Message)
    }
}

/// The instruction at `at` of the message `b`, and where the next is.
fn instruction(b: &[u8], at: usize) -> Res<(Ix<'_>, usize)> {
    let mut r = Reader(b.get(at..).ok_or(Refused::Message)?);
    let program = r.u8()? as usize;
    let n = r.short()?;
    let accounts = r.take(n)?;
    let n = r.short()?;
    let data = r.take(n)?;
    Ok((Ix { program, accounts, data }, b.len() - r.0.len()))
}

/// Lamports an instruction of the System program or the bridge moves: from its first account, to its second or, as an exit, above.
/// The exit is as [`Crossing`] has it, but for the data of a call or an account, which [`exit_at`] finds. Those that make an account or take an empty address are
/// [`rule`]'s.
fn moved(program: &Key, ix: &Ix<'_>) -> Res<Option<(u64, Option<Dg>)>> {
    Ok(match ix.data {
        [2, 0, 0, 0, n @ ..] if *program == SYSTEM && n.len() == 8 => Some((u64_at(n, 0), None)),
        [0, n @ ..] if *program == BRIDGE && n.len() == 58 => Some((u64_at(n, 0), None)),
        [1, n @ ..] if *program == BRIDGE && n.len() == 40 => Some((u64_at(n, 0), Some(dg(&n[8..])))),
        [2, n @ ..] if *program == BRIDGE && n.len() > 40 && u64_at(n, 0) != 0 && Asked::read(&n[40..]).is_some() => {
            Some((u64_at(n, 0), Some(dg(&n[8..]))))
        }
        // An account that its program gave to the bridge: its lamports and digest.
        [4, n @ ..] if *program == BRIDGE && n.len() == 40 => Some((u64_at(n, 0), Some(dg(&n[8..])))),
        // An account crossing into a child ledger or returning from one (`Tx::down`, `Tx::up`).
        [5, n @ ..] if *program == BRIDGE && n.len() == 40 => None,
        [6, n @ ..] if *program == BRIDGE && (n.len() == 40 || n.len() == 16) => None,
        [crossing::TAKE | crossing::SEND_TOKEN] if *program == BRIDGE => None,
        _ if *program == BRIDGE => return Err(Refused::Message),
        _ => None,
    })
}

/// The address of a program for some seeds, if it is one: Solana's `create_program_address`.
pub type Derive = fn(&[&[u8]], &Key) -> Option<Key>;
/// Whether an address is a point of the curve of Ed25519, as a wallet's is and no derived one: Solana's `sol_curve_validate_point`.
pub type OnCurve = fn(&Key) -> bool;

/// An account of an instruction of the System program or the bridge: its place in the message, and what the instruction may do with it.
#[derive(Clone, Copy)]
struct Role {
    index: usize,
    writable: bool,
    signer: bool,
}

/// How many of them there may be.
const MAX_ROLES: usize = 16;

/// An account of claims with a transaction under way.
pub struct Tx<'a> {
    h: &'a mut Head,
    m: &'a mut [u8],
    left: u64,
    derive: Derive,
    on_curve: OnCurve,
}

/// Write into the memory of claims with nothing under way: a message, and at [`data_at`] the accounts as they were.
pub fn write(h: &Head, m: &mut [u8], at: usize, b: &[u8]) -> Res {
    h.takes_message()?;
    m.get_mut(at..at + b.len()).ok_or(Refused::Memory)?.copy_from_slice(b);
    Ok(())
}

/// Where the accounts' data begins in the memory.
pub fn data_at(stack: usize, heap: usize) -> usize {
    MESSAGE + stack + heap
}

/// Bytes before the data of an account written into the memory: whether it is there, lamports, owner, bytes, room, one more than the number it
/// came down under or zero.
pub const IMAGE_HEAD: usize = 72;

/// Whether the account at place `i` of a message, with the key `k` and no leg, is one it writes: any that is no program.
fn written(h: &Head, programs: &u64, i: usize, k: &Dg) -> bool {
    !(programs >> i & 1 == 1 || *bytes(k) == SYSTEM || *bytes(k) == BRIDGE || h.program[..h.programs as usize].contains(k))
}

/// What the message `b` is to this ledger, whoever gives it: its parts, the programs it runs as a set of places, and the fee. A refusal is of the
/// message itself. `calls` of its accounts have legs.
fn plan<'a>(h: &Head, b: &'a [u8], calls: usize) -> Res<(Message<'a>, u64, u64)> {
    let n = b.len();
    let msg = Message::read(b)?;
    // Written for this ledger, each account named once, and the first one there to pay.
    if msg.lifetime[..24] != bytes50(&h.chain)[..24] {
        return Err(Refused::Chain);
    }
    for (i, k) in msg.keys.iter().enumerate() {
        if msg.keys[..i].contains(k) {
            return Err(Refused::Message);
        }
    }
    // Its instructions, the programs they run, and the fee.
    let (mut at, mut programs, mut priced, mut limit) = (msg.body, 0u64, 0, None);
    for _ in 0..msg.instructions {
        let (ix, next) = instruction(b, at)?;
        let p = msg.key(ix.program)?;
        programs |= 1 << ix.program;
        if PRECOMPILES.contains(p) || ix.accounts.len() > MAX_IX_ACCOUNTS || ix.accounts.iter().any(|a| *a as usize >= msg.keys.len()) {
            return Err(Refused::Message);
        }
        if *p == COMPUTE_BUDGET {
            match ix.data {
                [2, l @ ..] if l.len() == 4 => limit = Some(u32_at(l, 0).min(1_400_000) as u128),
                [3, l @ ..] if l.len() == 8 => priced = u64_at(l, 0) as u128,
                _ => return Err(Refused::Message),
            }
        }
        at = next;
    }
    if at != n {
        return Err(Refused::Message);
    }
    let priority = if priced == 0 { 0 } else { (priced * limit.ok_or(Refused::Message)?).div_ceil(1_000_000) };
    let fee = u64::try_from(priority + 5_000 * msg.signers as u128).map_err(|_| Refused::Amount)?;
    let images = msg.keys.iter().enumerate().filter(|(i, k)| written(h, &programs, *i, &dg(*k))).count();
    if !msg.writable(0) || (calls == 0 && !written(h, &programs, 0, &dg(&msg.keys[0]))) || images > MAX_IMAGES + calls {
        return Err(Refused::Message);
    }
    Ok((msg, programs, fee))
}

/// Begin the evidence of a transaction (Lean `evBlocks`). Data: the message's bytes (`u16`), those the accounts take (`u32`), the
/// slot, and for each account of a key with a leg in it, in the message's order, the key, its commitment after and the lamports
/// it takes in. Without `signed` the message is one that an entry of the queue ordered: the claim says so (Lean `EvItem.posted`), and only a
/// transaction that the entry opened has a claim that does, so nobody's word is taken here for its signers.
pub fn begin(h: &mut Head, m: &mut [u8], data: &[u8], signed: Option<impl Fn(&Key, &[u8]) -> bool>) -> Res {
    h.takes_message()?;
    if h.solana != 1 {
        return Err(Refused::Chain);
    }
    let mut r = Reader(data);
    let n = u16::from_le_bytes(r.take(2)?.try_into().expect("2 bytes")) as usize;
    let len = r.u32()? as usize;
    h.slot = r.u64()?;
    if n > MESSAGE || r.0.len() % 72 != 0 || r.0.len() / 72 > MAX_CALLS {
        return Err(Refused::Shape);
    }
    h.calls = (r.0.len() / 72) as u64;
    for c in &mut h.call[..h.calls as usize] {
        *c = Call { key: r.dg()?, commitment: r.dg()?, lamports: r.u64()?, flow: 0 };
    }
    let b = &m[..n];
    let (msg, programs, fee) = plan(h, b, h.calls as usize)?;
    h.fee = fee;
    h.ordered = signed.is_none() as u64;
    if signed.is_some_and(|signed| !msg.keys[..msg.signers].iter().all(|k| signed(k, b))) {
        return Err(Refused::Signature);
    }
    // The legs are of the message's accounts, each once, in its order; every other account that is no program is written.
    let (mut calls, mut images) = (0, 0);
    let end = m.len();
    let start = data_at(h.stack as usize, h.heap as usize);
    let mut at = start;
    for (i, k) in msg.keys.iter().enumerate() {
        let k = dg(k);
        if calls < h.calls as usize && h.call[calls].key == k {
            calls += 1;
            continue;
        }
        if !written(h, &programs, i, &k) {
            continue;
        }
        let head = m.get(at..at + IMAGE_HEAD).ok_or(Refused::Account)?;
        let w = |j: usize| u64_at(head, 8 * j);
        let (there, lamports, owner, len, cap, mark) = (w(0), w(1), dg(&head[16..48]), w(6), w(7), w(8));
        at += IMAGE_HEAD;
        if images == MAX_IMAGES
            || there > 1
            || (there == 0 && (lamports, owner, len, mark) != (0, ZERO, 0, 0))
            || len > cap
            || cap % 8 != 0
            || cap > (end - at) as u64
        {
            return Err(Refused::Account);
        }
        h.image[images] = Image { index: i as u64, lamports, owner, at: at as u64, len, cap, there, mark, laid: 0, was: [0, lamports], aside: [0; 2], old: ZERO, new: ZERO };
        h.image[images].was[0] = crossing::content(bytes(&owner), &m[at..at + len as usize]).map_or(0, |n| n + 1);
        at += cap as usize;
        images += 1;
    }
    if calls != h.calls as usize || len % 8 != 0 || start + len > end || at > start + len {
        return Err(Refused::Account);
    }
    // Optional 8-byte-aligned `brought` table for `BRIDGE` opcode 6 (`Move::Up`) entries at `m[at..start + len]`.
    if at < start + len {
        let limit = start + len;
        if at + 4 > limit {
            return Err(Refused::Account);
        }
        let count = u32_at(m, at) as usize;
        if count == 0 || count > MAX_IMAGES {
            return Err(Refused::Account);
        }
        let mut cur = at + 4;
        let mut seen = [[0u8; 32]; MAX_IMAGES];
        for idx in 0..count {
            if cur + 69 > limit || m[cur] != 0 {
                return Err(Refused::Account);
            }
            let key: [u8; 32] = m[cur + 1..cur + 33].try_into().expect("32 bytes");
            if seen[..idx].contains(&key) {
                return Err(Refused::Account);
            }
            seen[idx] = key;
            let dlen = u32_at(m, cur + 65) as usize;
            cur += 69;
            if cur + dlen > limit {
                return Err(Refused::Account);
            }
            cur += dlen;
        }
        if limit - cur >= 8 || m[cur..limit].iter().any(|&b| b != 0) {
            return Err(Refused::Account);
        }
    }
    (h.message, h.next, h.left, h.images) = (n as u64, msg.body as u64, msg.instructions as u64, images as u64);
    (h.data, h.input, h.at, h.trace) = (at as u64, (start + len) as u64, 0, 0);
    h.phase = BEFORE;
    Ok(())
}

/// The digest of an account's record in the ledger (`step_account`, Lean `chain (enc k a)`).
fn leaf(m: &[u8], key: &Dg, i: &Image) -> Res<Dg> {
    let data = &m[i.at as usize..(i.at + i.len) as usize];
    let owner = bytes(&i.owner);
    if i.mark != 0 {
        if i.lamports >= LIMIT {
            return Err(Refused::Amount);
        }
        return Ok(chain(&[*key, crossing::marked(i.mark - 1, owner, data), [1, i.lamports, 0, 0], ZERO, ZERO, ZERO]));
    }
    let token = crossing::is_token(owner);
    let asset = |mint: Dg| chain(&[mint, [2, 0, 0, 0]])[0];
    // The amount a mint or a token account has beside its data, and the block that says what the account is.
    let (hole, block) = match data.len() {
        _ if !token => (0, [1, i.lamports, 0, 0]),
        82 => (36, [3, i.lamports, asset(*key), u64_at(data, 36)]),
        165 => {
            let option = |at: usize| if u32_at(data, at) > 1 { Err(Refused::Account) } else { Ok(u32_at(data, at) == 1) };
            let (_, native, _) = (option(72)?, option(109)?, option(129)?);
            if data[108] == 0 || native { (0, [1, i.lamports, 0, 0]) } else { (64, [2, i.lamports, asset(dg(data)), u64_at(data, 64)]) }
        }
        // An account of a token program with extensions, or of several signers.
        _ => return Err(Refused::Account),
    };
    if block[1] >= LIMIT || block[3] >= LIMIT || (block[0] == 1) != (block[2] == 0) {
        return Err(Refused::Amount);
    }
    let mut s = Sponge::new(12);
    let label = b"solana-squared.account/v1";
    s.absorb_u64(label.len() as u64).absorb(label).absorb_u64(32).absorb(owner).absorb_u64(1).absorb(&[0]).absorb_u64(data.len() as u64);
    if hole == 0 {
        s.absorb(data);
    } else {
        s.absorb(&data[..hole]).absorb(&[0; 8]).absorb(&data[hole + 8..]);
    }
    let mut d = [0; 50];
    s.finalize_into(0x1F, &mut d);
    Ok(chain(&[*key, short(&d), block, ZERO, ZERO, ZERO]))
}

impl<'a> Tx<'a> {
    pub fn of(h: &'a mut Head, m: &'a mut [u8], derive: Derive, on_curve: OnCurve) -> Self {
        Tx { h, m, left: 0, derive, on_curve }
    }

    /// The program the next instruction runs, or the one that is running, as its place among the ledger's: whoever goes on gives it.
    pub fn wants(&self) -> Option<usize> {
        if self.h.magic != MAGIC || !matches!(self.h.phase, WALK | RUN) || self.h.left == 0 {
            return None;
        }
        let b = &self.m[..self.h.message as usize];
        let (ix, _) = instruction(b, self.h.next as usize).ok()?;
        let key = dg(Message::read(b).ok()?.key(ix.program).ok()?);
        self.h.program[..self.h.programs as usize].iter().position(|p| *p == key)
    }

    /// Whether the ledger has the program sealed under `digest`.
    pub fn knows(&self, digest: &Dg) -> bool {
        self.h.sealed[..self.h.programs as usize].contains(digest)
    }

    /// Go on for `budget` compute units, with the program [`Self::wants`] when it wants one; whether the transaction is done, and
    /// its claim chained.
    pub fn go(&mut self, prog: Option<&Prog>, budget: u64) -> Res<bool> {
        match self.on(prog, budget) {
            Err(e) if self.h.stuck.is_on() && e.is_the_messages() => {
                stuck::stops(self.h);
                Ok(true)
            }
            r => r,
        }
    }

    fn on(&mut self, prog: Option<&Prog>, budget: u64) -> Res<bool> {
        if self.h.magic != MAGIC || self.h.phase == IDLE {
            return Err(Refused::State);
        }
        self.left = budget.saturating_sub(price::CALL);
        loop {
            let on = match self.h.phase {
                BEFORE => self.leaves(false)?,
                WALK => self.walk(prog)?,
                RUN => self.run(prog.ok_or(Refused::Chain)?)?,
                AFTER => self.leaves(true)?,
                _ => return Ok(true),
            };
            if !on {
                return Ok(false);
            }
        }
    }

    fn take(&mut self, n: u64) -> bool {
        let ok = self.left >= n;
        if ok {
            self.left -= n;
        }
        ok
    }

    fn message(&self) -> &[u8] {
        &self.m[..self.h.message as usize]
    }

    fn leaves(&mut self, after: bool) -> Res<bool> {
        while self.h.at < self.h.images {
            let j = self.h.at as usize;
            if !self.take(price::BLOCK * (11 + self.h.image[j].len / RATE as u64)) {
                return Ok(false);
            }
            let i = self.h.image[j];
            let key = dg(Message::read(self.message())?.key(i.index as usize)?);
            let x = if after || i.there == 1 { leaf(self.m, &key, &i)? } else { ZERO };
            if after {
                self.h.image[j].new = x;
            } else {
                self.h.image[j].old = x;
            }
            self.h.at += 1;
        }
        if after {
            return self.finish();
        }
        // The fee, from the first signer.
        let msg = Message::read(self.message())?;
        self.pay(dg(&msg.keys[0]), 0, self.h.fee)?;
        self.h.phase = WALK;
        Ok(true)
    }

    /// `amount` out of the account at place `index` of the message: a key's, which its leg has to answer for, or a Solana account
    /// without data that the System program owns.
    fn pay(&mut self, key: Dg, index: usize, amount: u64) -> Res {
        if let Some(c) = self.call(&key) {
            c.flow = signed_add(c.flow, amount, true)?;
            return Ok(());
        }
        let i = self.image(index).ok_or(Refused::Account)?;
        if i.owner != ZERO || i.len != 0 {
            return Err(Refused::Rule);
        }
        i.lamports = i.lamports.checked_sub(amount).ok_or(Refused::Amount)?;
        Ok(())
    }

    /// The leg of the child that an account goes down to or comes up from. What comes up is what the exits of the child's proved batch say, and what goes down is its entry: so
    /// it is the one whose leg waits for this evidence ([`step_child`]), and not an account under another key, whose holder would say what comes.
    fn below(&mut self, child: &Dg) -> Res<&mut Call> {
        if self.h.awaits == ZERO || self.h.child != *child {
            return Err(Refused::Rule);
        }
        self.call(child).ok_or(Refused::Rule)
    }

    fn call(&mut self, key: &Dg) -> Option<&mut Call> {
        let n = self.h.calls as usize;
        self.h.call[..n].iter_mut().find(|c| c.key == *key)
    }

    fn image(&mut self, index: usize) -> Option<&mut Image> {
        let n = self.h.images as usize;
        self.h.image[..n].iter_mut().find(|i| i.index == index as u64)
    }

    fn walk(&mut self, prog: Option<&Prog>) -> Res<bool> {
        if self.h.left == 0 {
            // Every leg moves what the message moved.
            if self.h.call[..self.h.calls as usize].iter().any(|c| c.flow != c.lamports) {
                return Err(Refused::Amount);
            }
            for j in 0..self.h.images as usize {
                self.kept(&self.h.image[j])?;
                let i = &mut self.h.image[j];
                if crossing::ends(i.lamports, bytes(&i.owner)) {
                    (i.owner, i.len) = (ZERO, 0);
                }
            }
            (self.h.phase, self.h.at) = (AFTER, 0);
            return Ok(true);
        }
        if !self.take(price::INSTRUCTION) {
            return Ok(false);
        }
        let b = self.message();
        let msg = Message::read(b)?;
        let (ix, next) = instruction(b, self.h.next as usize)?;
        let program = msg.key(ix.program)?;
        if *program == BRIDGE && ix.data.first() == Some(&4) {
            let (amount, x) = moved(program, &ix)?.ok_or(Refused::Message)?;
            let &[k] = ix.accounts else { return Err(Refused::Message) };
            if !msg.writable(k as usize) {
                return Err(Refused::Message);
            }
            self.release(k as usize, amount, x.ok_or(Refused::Message)?)?;
        } else if *program == BRIDGE && ix.data.first() == Some(&5) {
            if ix.data.len() != 41 {
                return Err(Refused::Message);
            }
            let &[acc, child] = ix.accounts else { return Err(Refused::Message) };
            if !msg.writable(acc as usize) || !msg.writable(child as usize) {
                return Err(Refused::Message);
            }
            let (amount, what) = (u64_at(&ix.data[1..], 0), dg(&ix.data[9..]));
            let child_key = dg(msg.key(child as usize)?);
            self.down(acc as usize, child_key, amount, what)?;
        } else if *program == BRIDGE && ix.data.first() == Some(&6) {
            if ix.data.len() != 41 && ix.data.len() != 17 {
                return Err(Refused::Message);
            }
            let &[acc, child] = ix.accounts else { return Err(Refused::Message) };
            if !msg.writable(acc as usize) || !msg.writable(child as usize) {
                return Err(Refused::Message);
            }
            let (amount, is_account) = (u64_at(&ix.data[1..], 0), ix.data.len() == 41);
            let exit_data = if is_account { dg(&ix.data[9..]) } else { ZERO };
            let (acc_key, child_key) = (*msg.key(acc as usize)?, dg(msg.key(child as usize)?));
            self.up(acc as usize, acc_key, child_key, amount, is_account, exit_data)?;
        } else if let Some((amount, exit)) = moved(program, &ix)? {
            let [from, rest @ ..] = ix.accounts else { return Err(Refused::Message) };
            let from = *from as usize;
            let (src, may) = (dg(msg.key(from)?), from < msg.signers && msg.writable(from));
            let to = match (exit, rest) {
                (Some(_), _) => None,
                (None, [to, ..]) if msg.writable(*to as usize) && *to as usize != from => Some((*to as usize, dg(msg.key(*to as usize)?))),
                _ => return Err(Refused::Message),
            };
            let bridged = *program == BRIDGE;
            // Whoever pays signs, or has a leg that names this transaction. That it does neither is to be read in the message, so it is the message's fault ([`stuck`]).
            if self.call(&src).is_none() && !may {
                return Err(Refused::Rule);
            }
            self.pay(src, from, amount)?;
            if let Some((index, key)) = to {
                if let Some(c) = self.call(&key) {
                    c.flow = signed_add(c.flow, amount, false)?;
                } else if bridged {
                    return Err(Refused::Message);
                } else {
                    let i = self.image(index).ok_or(Refused::Account)?;
                    i.lamports = i.lamports.checked_add(amount).ok_or(Refused::Amount)?;
                }
            }
        } else if *program == SYSTEM || *program == BRIDGE {
            self.rule()?;
        } else if *program == COMPUTE_BUDGET {
            // Read with the fee.
        } else {
            // One that the ledger does not have, whoever brings what.
            if self.h.program[..self.h.programs as usize].iter().all(|p| *bytes(p) != *program) {
                return Err(Refused::Message);
            }
            // Whoever goes on has to bring the program.
            return match prog.filter(|p| *bytes(&p.key) == *program) {
                Some(p) => self.enter(p),
                None => Ok(false),
            };
        }
        (self.h.next, self.h.left) = (next as u64, self.h.left - 1);
        Ok(true)
    }

    /// An account that came down has what it needs to be home again ([`crossing::kept`]).
    fn kept(&self, i: &Image) -> Res {
        let data = &self.m[i.at as usize..(i.at + i.len) as usize];
        let rent = crossing::per_byte([self.h.rent[0], self.h.rent[1]]).ok_or(Refused::Chain)?;
        if i.mark == 0 || crossing::kept(rent, bytes(&i.owner), data, i.lamports, (i.was[0].checked_sub(1), i.was[1])) { Ok(()) } else { Err(Refused::Amount) }
    }

    /// The next instruction, one of the System program or the bridge that [`rule`] has.
    fn rule(&mut self) -> Res {
        // SAFETY: the message is the first of the memory, and what the rule changes is after it.
        let b = unsafe { core::slice::from_raw_parts(self.m.as_ptr(), self.h.message as usize) };
        let msg = Message::read(b)?;
        let (ix, _) = instruction(b, self.h.next as usize)?;
        let mut roles = [Role { index: 0, writable: false, signer: false }; MAX_ROLES];
        let roles = roles.get_mut(..ix.accounts.len()).ok_or(Refused::Message)?;
        for (r, &a) in roles.iter_mut().zip(ix.accounts) {
            *r = Role { index: a as usize, writable: msg.writable(a as usize), signer: (a as usize) < msg.signers };
        }
        self.h.trace += 1;
        if self.h.trace > MAX_TRACE {
            return Err(Refused::Message);
        }
        rule(self.h, self.m.as_mut_ptr(), msg.keys, msg.key(ix.program)?, roles, ix.data, self.derive).map(|_| ())
    }

    /// The account at place `index`, which its program gave to the bridge to go home, leaves with its lamports, as `x` says it is
    /// ([`crossing::sealed_data`]). Anybody may say so: nothing can change it any more. Its place is free after.
    fn release(&mut self, index: usize, amount: u64, x: Dg) -> Res {
        let i = *self.image(index).ok_or(Refused::Account)?;
        let data = &self.m[i.at as usize..(i.at + i.len) as usize];
        let (to, rest) = data.split_first_chunk::<32>().ok_or(Refused::Rule)?;
        let (owner, data) = rest.split_first_chunk::<32>().ok_or(Refused::Rule)?;
        if i.mark == 0 || *bytes(&i.owner) != BRIDGE || *to != BRIDGE || crossing::marked(i.mark - 1, owner, data) != x || i.lamports != amount {
            return Err(Refused::Rule);
        }
        self.kept(&i)?;
        let i = self.image(index).ok_or(Refused::Account)?;
        (i.lamports, i.owner, i.len, i.mark) = (0, ZERO, 0, 0);
        Ok(())
    }

    /// Move an account that its program sealed for `child` down into that child ledger, leaving a
    /// 96-byte `BELOW` shell with its original departure mark (`evidence.rs` `Move::Down`).
    fn down(&mut self, index: usize, child: Dg, amount: u64, what: Dg) -> Res {
        self.below(&child)?;
        let i = *self.image(index).ok_or(Refused::Account)?;
        let at = i.at as usize;
        let data = &self.m[at..at + i.len as usize];
        let (to, rest) = data.split_first_chunk::<32>().ok_or(Refused::Rule)?;
        let (owner_ref, payload) = rest.split_first_chunk::<32>().ok_or(Refused::Rule)?;
        let owner = *owner_ref;
        if i.mark == 0
            || *bytes(&i.owner) != BRIDGE
            || to != bytes(&child)
            || crossing::marked(i.mark - 1, &owner, payload) != what
            || i.lamports != amount
            || (i.cap as usize) < crossing::AWAY_LEN
        {
            return Err(Refused::Rule);
        }
        self.kept(&i)?;
        let c = self.call(&child).ok_or(Refused::Rule)?;
        c.flow = signed_add(c.flow, amount, false)?;
        self.m[at..at + 32].copy_from_slice(bytes(&child));
        self.m[at + 32..at + 64].copy_from_slice(&owner);
        self.m[at + 64..at + 96].copy_from_slice(bytes(&what));
        let i = self.image(index).ok_or(Refused::Account)?;
        (i.lamports, i.owner, i.len) = (0, dg(&crossing::BELOW), crossing::AWAY_LEN as u64);
        Ok(())
    }

    /// Restore an account from its `BELOW` shell using the matching unused entry in the `brought`
    /// table (`m[h.data..h.input]`) (`evidence.rs` `Move::Up`).
    fn up(&mut self, index: usize, key: Key, child: Dg, amount: u64, is_account: bool, exit_data: Dg) -> Res {
        self.below(&child)?;
        let i = *self.image(index).ok_or(Refused::Account)?;
        let at = i.at as usize;
        if i.mark == 0
            || *bytes(&i.owner) != crossing::BELOW
            || i.len as usize != crossing::AWAY_LEN
            || &self.m[at..at + 32] != bytes(&child)
        {
            return Err(Refused::Rule);
        }
        let shell_owner: Key = self.m[at + 32..at + 64].try_into().expect("32 bytes");
        let shell_what = dg(&self.m[at + 64..at + 96]);
        let (tstart, tend) = (self.h.data as usize, self.h.input as usize);
        if tstart >= tend {
            return Err(Refused::Account);
        }
        let count = u32_at(self.m, tstart) as usize;
        let mut cur = tstart + 4;
        let mut found = None;
        for _ in 0..count {
            let used_off = cur;
            let ekey = &self.m[cur + 1..cur + 33];
            let owner: Key = self.m[cur + 33..cur + 65].try_into().expect("32 bytes");
            let dlen = u32_at(self.m, cur + 65) as usize;
            let dstart = cur + 69;
            cur = dstart + dlen;
            if ekey == key {
                if self.m[used_off] != 0 {
                    return Err(Refused::Account);
                }
                found = Some((used_off, owner, dstart, dlen));
                break;
            }
        }
        let (used_off, owner, dstart, dlen) = found.ok_or(Refused::Account)?;
        let is_digest = if is_account { exit_data } else { shell_what };
        let payload = &self.m[dstart..dstart + dlen];
        // A token program has back only what left as its account: another's tokens would not be in the ledger's record of it ([`crossing::may_own`]).
        let may_own = owner == SYSTEM
            || self.h.program[..self.h.programs as usize].contains(&dg(&owner))
            || owner == shell_owner;
        if crossing::marked(i.mark - 1, &owner, payload) != is_digest || !may_own || dlen > i.cap as usize {
            return Err(Refused::Rule);
        }
        let was_content = crossing::content(&owner, payload).map_or(0, |n| n + 1);
        let new_lamports = i.lamports.checked_add(amount).ok_or(Refused::Amount)?;
        let c = self.call(&child).ok_or(Refused::Rule)?;
        c.flow = signed_add(c.flow, amount, true)?;
        self.m[used_off] = 1;
        self.m.copy_within(dstart..dstart + dlen, at);
        let i = self.image(index).ok_or(Refused::Account)?;
        (i.lamports, i.owner, i.len) = (new_lamports, dg(&owner), dlen as u64);
        i.was = [was_content, new_lamports];
        Ok(())
    }

    /// Every write's digests, every leg and every exit, in order: the transaction's digest and its claim.
    fn finish(&mut self) -> Res<bool> {
        if self.h.stuck.is_on() {
            return Err(Refused::Runs);
        }
        let b = &self.m[..self.h.message as usize];
        let msg = Message::read(b)?;
        let (exits, blocks) = exits(b, &msg)?;
        if self.left < price::BLOCK * (8 + 3 * self.h.images + 7 * self.h.calls + blocks) {
            return Ok(false);
        }
        let salt = short(&digest50_framed(b"solana-squared.tx/v1", &[b]));
        let (images, calls) = (&self.h.image[..self.h.images as usize], &self.h.call[..self.h.calls as usize]);
        // What is owed is chained from the last exit back.
        let mut owed = ZERO;
        for n in (0..exits).rev() {
            owed = owe(&exit_at(b, &msg, n)?, &owed);
        }
        let mut tx = compress(&ZERO, &compress(&salt, &owed));
        for i in images {
            tx = compress(&tx, &dg(msg.key(i.index as usize)?));
        }
        for c in calls {
            tx = compress(&tx, &c.key);
        }
        // The evidence that a child's leg waits for is of the leg's own transaction, so of its message.
        if self.h.awaits != ZERO && self.h.awaits != tx {
            return Err(Refused::Signature);
        }
        (self.h.awaits, self.h.child) = (ZERO, ZERO);
        let mut x = compress(&ZERO, &tx);
        if self.h.ordered == 1 {
            x = compress(&x, &[10, 0, 0, 0]);
        }
        for i in images {
            x = chain_from(x, &[[6, 0, 0, 0], chain(&[i.old, i.new])]);
        }
        for c in calls {
            x = chain_from(x, &[[7, 0, 0, 0], chain(&[tx, c.key, c.commitment, [c.lamports, 0, 0, 0]])]);
        }
        for n in 0..exits {
            let e = exit_at(b, &msg, n)?;
            x = chain_from(x, &[[8, e.n, e.kind, 0], e.to, e.data]);
        }
        x = compress(&x, &[9, self.h.fee, self.h.slot, 0]);
        self.h.claims = compress(&self.h.claims, &x);
        self.h.count += 1;
        self.h.foreign += u64::from(self.h.ordered == 0 || self.h.calls != 0);
        self.h.phase = IDLE;
        Ok(true)
    }

    // --- Bytecode ---

    /// Lay out the input of the next instruction as the loader does (`cpi::serialize`), and start.
    ///
    /// A program is not told that nothing is at a derived address unless the address came down (Lean `AccountHomes.Step.run`, `there`): the account may be above. So such an
    /// instruction is refused. One such address the crossing's own instruction has to name, the running program's signing address: the program is told that the bridge has it, which
    /// says nothing of what is there.
    fn enter(&mut self, p: &Prog) -> Res<bool> {
        self.h.trace += 1;
        if self.h.trace > MAX_TRACE {
            return Err(Refused::Message);
        }
        let input = self.h.input as usize;
        let len = self.input_len()?;
        if input + len > self.m.len() {
            return Err(Refused::Memory);
        }
        if !self.take(price::INSTRUCTION + len as u64 / 100) {
            self.h.trace -= 1;
            return Ok(false);
        }
        let (front, back) = self.m.split_at_mut(input);
        let (message, rest) = front.split_at_mut(self.h.message as usize);
        let message = &*message;
        rest[MESSAGE - self.h.message as usize..][..(self.h.stack + self.h.heap) as usize].fill(0);
        let data = |i: &Image| &rest[i.at as usize - message.len()..][..i.len as usize];
        let b = &mut back[..len];
        b.fill(0);
        let msg = Message::read(message)?;
        let (ix, _) = instruction(message, self.h.next as usize)?;
        let mut w = Writer { b, at: 0 };
        w.put(&(ix.accounts.len() as u64).to_le_bytes());
        let mut sum = 0u128;
        for (n, &a) in ix.accounts.iter().enumerate() {
            if let Some(j) = ix.accounts[..n].iter().position(|e| *e == a) {
                w.put(&(j as u64).to_le_bytes());
                continue;
            }
            let i = a as usize;
            let key = msg.key(i)?;
            let flags = |executable: bool| [0xFF, u8::from(i < msg.signers), u8::from(msg.writable(i)), u8::from(executable), 0, 0, 0, 0];
            let mut image = self.h.image[..self.h.images as usize].iter_mut().find(|x| x.index == i as u64);
            if let Some(x) = &mut image {
                x.laid = x.len;
                if x.mark == 0 && x.owner == ZERO && x.len == 0 && !(self.on_curve)(key) {
                    let signs = |bump| (self.derive)(&[crossing::SIGNER_SEED, &[bump]], bytes(&p.key)) == Some(*key);
                    if n != 1 || msg.writable(i) || !crossing::signing(ix.data).is_some_and(signs) {
                        return Err(Refused::Rule);
                    }
                    (x.aside, x.lamports, x.owner) = ([1, x.lamports], 0, dg(&BRIDGE));
                }
            }
            let image = image.map(|x| &*x);
            let is_call = image.is_none() && self.h.call[..self.h.calls as usize].iter().any(|c| c.key == dg(key));
            let (executable, owner, lamports, held) = match image {
                Some(x) => (false, *bytes(&x.owner), x.lamports, data(x)),
                // An account of a key is the bridge's to a program: it sees nothing of it and changes nothing of it.
                None if is_call => (false, BRIDGE, 0, &[][..]),
                // A program, as the off-chain walk has it.
                None => (true, [2; 32], 1, &[][..]),
            };
            if image.is_none() && !is_call && *key != SYSTEM && *key != BRIDGE && !self.h.program[..self.h.programs as usize].contains(&dg(key)) {
                return Err(Refused::Account);
            }
            sum += lamports as u128;
            w.put(&flags(executable));
            w.put(key);
            w.put(&owner);
            w.put(&lamports.to_le_bytes());
            w.put(&(held.len() as u64).to_le_bytes());
            w.put(held);
            w.at += held.len().next_multiple_of(8) - held.len() + GROWTH;
            w.put(&u64::MAX.to_le_bytes());
        }
        w.put(&(ix.data.len() as u64).to_le_bytes());
        w.put(ix.data);
        w.put(bytes(&p.key));
        let h = &mut *self.h;
        h.start = [sum as u64, (sum >> 64) as u64];
        h.input_len = len as u64;
        h.regs = [0; 11];
        h.regs[1] = 4 << 32;
        h.regs[10] = (2 << 32) + if p.version == 1 { 64 * FRAME } else { FRAME };
        (h.pc, h.spent, h.depth, h.phase) = (p.entry, 0, 0, RUN);
        Ok(true)
    }

    /// Bytes of the next instruction's input.
    fn input_len(&self) -> Res<usize> {
        let b = self.message();
        let (ix, _) = instruction(b, self.h.next as usize)?;
        let mut n = 8 + 8 + ix.data.len() + 32;
        for (j, a) in ix.accounts.iter().enumerate() {
            let len = self.h.image[..self.h.images as usize].iter().find(|x| x.index == *a as u64).map_or(0, |x| x.len as usize);
            n += if ix.accounts[..j].contains(a) { 8 } else { 96 + len.next_multiple_of(8) + GROWTH };
        }
        Ok(n)
    }

    /// What the program left in its input is what the accounts are (`cpi::deserialize`, `Txn::pop`).
    fn leave(&mut self) -> Res {
        let program = {
            let b = self.message();
            let (ix, _) = instruction(b, self.h.next as usize)?;
            dg(Message::read(b)?.key(ix.program)?)
        };
        let (front, back) = self.m.split_at_mut(self.h.input as usize);
        let (message, rest) = front.split_at_mut(MESSAGE);
        let message = &message[..self.h.message as usize];
        let msg = Message::read(message)?;
        let (ix, next) = instruction(message, self.h.next as usize)?;
        let mut at = 8;
        let mut sum = 0u128;
        for (n, &a) in ix.accounts.iter().enumerate() {
            if ix.accounts[..n].contains(&a) {
                at += 8;
                continue;
            }
            let (owner, lamports, len) = (dg(&back[at + 40..]), u64_at(back, at + 72), u64_at(back, at + 80) as usize);
            let from = at + 88;
            sum += lamports as u128;
            let Some(i) = self.h.image[..self.h.images as usize].iter_mut().find(|x| x.index == a as u64) else {
                let key = dg(msg.key(a as usize)?);
                let expected = if self.h.call[..self.h.calls as usize].iter().any(|c| c.key == key) {
                    (dg(&BRIDGE), 0, 0)
                } else {
                    (dg(&[2; 32]), 1, 0)
                };
                // A program's or called key's account stays as it is.
                if (owner, lamports, len) != expected {
                    return Err(Refused::Rule);
                }
                at = from + GROWTH + 8;
                continue;
            };
            at = from + (i.laid as usize).next_multiple_of(8) + GROWTH + 8;
            if len > MAX_DATA || len > i.laid as usize + GROWTH {
                return Err(Refused::Rule);
            }
            let held = &mut rest[i.at as usize - MESSAGE..][..i.cap as usize];
            put(i, held, &program, msg.writable(a as usize), lamports, &back[from..from + len], owner)?;
            if i.aside[0] == 1 {
                (i.lamports, i.owner, i.aside) = (i.aside[1], ZERO, [0; 2]);
            }
        }
        if [sum as u64, (sum >> 64) as u64] != self.h.start {
            return Err(Refused::Amount);
        }
        (self.h.next, self.h.left, self.h.phase) = (next as u64, self.h.left - 1, WALK);
        Ok(())
    }

    /// Run the bytecode (`sbpf_zk_exec::trace_sbpf_shard`, Lean `SbpfWordSem`).
    fn run(&mut self, p: &Prog) -> Res<bool> {
        // The one it was entered with: nobody goes on with another.
        {
            let b = &self.m[..self.h.message as usize];
            let (ix, _) = instruction(b, self.h.next as usize)?;
            if *bytes(&p.key) != *Message::read(b)?.key(ix.program)? {
                return Err(Refused::Chain);
            }
        }
        let h = &mut *self.h;
        let base = self.m.as_mut_ptr();
        // SAFETY: the regions lie in the memory one after another ([`open`], [`Self::enter`]).
        let mem = unsafe {
            Memory {
                stack: (base.add(MESSAGE), h.stack),
                heap: (base.add(MESSAGE + h.stack as usize), h.heap),
                input: (base.add(h.input as usize), h.input_len),
                ro: p.ro,
                ro_at: if p.version == 3 { 0 } else { 1 << 32 },
            }
        };
        let (mut r, mut pc, mut spent) = (h.regs, h.pc as usize, h.spent);
        let mut left = self.left;
        let v3 = p.version == 3;
        let mut done = false;
        loop {
            if left < price::STEP {
                break;
            }
            left -= price::STEP;
            if spent >= UNITS {
                return Err(Refused::Fault);
            }
            let raw = *p.code.get(pc).ok_or(Refused::Fault)?;
            let op = raw as u8;
            let (dst, src) = ((raw >> 8 & 15) as usize, (raw >> 12 & 15) as usize);
            let off = (raw >> 16) as i16 as i64 as u64;
            let imm = (raw >> 32) as u32;
            let simm = imm as i32 as i64 as u64;
            if dst > 10 || src > 10 {
                return Err(Refused::Fault);
            }
            spent += 1;
            let rhs = if op & 8 != 0 { r[src] } else { simm };
            let a = r[dst];
            match op & 7 {
                // Loads.
                1 if matches!(op, 0x61 | 0x69 | 0x71 | 0x79) && dst < 10 => {
                    r[dst] = mem.load(r[src].wrapping_add(off), op)?;
                    pc += 1;
                }
                // Stores of a register or an immediate.
                2 | 3 if matches!(op, 0x62 | 0x63 | 0x6a | 0x6b | 0x72 | 0x73 | 0x7a | 0x7b) => {
                    mem.store(a.wrapping_add(off), op, if op & 1 == 1 { r[src] } else { simm })?;
                    pc += 1;
                }
                0 if op == 0x18 => {
                    let next = *p.code.get(pc + 1).ok_or(Refused::Fault)?;
                    if dst == 10 || next as u8 != 0 {
                        return Err(Refused::Fault);
                    }
                    r[dst] = imm as u64 | next >> 32 << 32;
                    pc += 2;
                }
                5 => match op {
                    0x95 => {
                        if h.depth == 0 {
                            done = true;
                            break;
                        }
                        h.depth -= 1;
                        let f = &h.frame[h.depth as usize];
                        r[6..11].copy_from_slice(&f[..5]);
                        pc = f[5] as usize;
                    }
                    0x85 if src == 1 => {
                        push(h, &mut r, pc, p)?;
                        pc = (pc as u64).wrapping_add(1).wrapping_add(simm) as usize;
                    }
                    0x8d => {
                        let at = if v3 { dst } else { imm as usize };
                        let to = r[..10].get(at).ok_or(Refused::Fault)?.checked_sub(p.text_vaddr).ok_or(Refused::Fault)? >> 3;
                        push(h, &mut r, pc, p)?;
                        pc = to as usize;
                    }
                    0x85 if src == 0 || !v3 => {
                        let price = syscall_price(imm, &r);
                        if left < price {
                            // Not begun: the next call begins it.
                            spent -= 1;
                            break;
                        }
                        left -= price;
                        r[0] = match imm {
                            sys::INVOKE_SIGNED_C | sys::INVOKE_SIGNED_RUST => invoke(h, base, &mem, imm, &r, &mut spent, self.derive)?,
                            sys::CREATE_ADDRESS | sys::FIND_ADDRESS => match address(&mem, imm, &r, &mut spent, &mut left, self.derive)? {
                                Some(r0) => r0,
                                // Nothing is written yet: the next call begins it again, with all of its units.
                                None => {
                                    spent -= 1;
                                    break;
                                }
                            },
                            _ => syscall(&mem, imm, &r, &mut spent, &h.rent)?,
                        };
                        pc += 1;
                    }
                    _ => {
                        let taken = match op >> 4 {
                            0 if op == 5 => true,
                            c => compare(c, a, rhs, a as i64, rhs as i64)?,
                        };
                        pc = if taken { (pc as u64).wrapping_add(1).wrapping_add(off) as usize } else { pc + 1 };
                    }
                },
                6 if v3 => {
                    let taken = compare(op >> 4, a as u32 as u64, rhs as u32 as u64, a as i32 as i64, rhs as i32 as i64)?;
                    pc = if taken { (pc as u64).wrapping_add(1).wrapping_add(off) as usize } else { pc + 1 };
                }
                c @ (4 | 7) => {
                    if dst == 10 && !(p.version == 1 && op == 0x07 && imm & 63 == 0) {
                        return Err(Refused::Fault);
                    }
                    r[dst] = if c == 7 { alu64(op, a, rhs)? } else { alu32(op, a, rhs, imm)? };
                    pc += 1;
                }
                _ => return Err(Refused::Fault),
            }
        }
        (h.regs, h.pc, h.spent) = (r, pc as u64, spent);
        self.left = left;
        if !done {
            self.left = 0;
            return Ok(false);
        }
        if r[0] != 0 {
            return Err(Refused::Fault);
        }
        self.leave()?;
        Ok(true)
    }
}

/// An input being written over zeros.
struct Writer<'a> {
    b: &'a mut [u8],
    at: usize,
}

impl Writer<'_> {
    fn put(&mut self, part: &[u8]) {
        self.b[self.at..self.at + part.len()].copy_from_slice(part);
        self.at += part.len();
    }
}

/// Blocks of [`call_digest`] of a call of `len` bytes: its label and the account that asks, each after its length, then the call after its own.
fn call_blocks(len: usize) -> u64 {
    ((8 + 22 + 8 + 32 + 8 + len) / 136 + 1) as u64
}

/// How many exits the message asks for, and the blocks that [`Tx::finish`] hashes for them: three of what is owed and three of the claim for each, and
/// the bytes of a call twice. That is one piece of work, so it has to fit in one call for every message there is.
fn exits(b: &[u8], msg: &Message<'_>) -> Res<(u64, u64)> {
    let (mut at, mut n, mut blocks) = (msg.body, 0, 0);
    for _ in 0..msg.instructions {
        let (ix, next) = instruction(b, at)?;
        if let Some((_, Some(_))) = moved(msg.key(ix.program)?, &ix)? {
            n += 1;
            blocks += 6 + if ix.data[0] == 2 { 2 * call_blocks(ix.data.len() - 41) } else { 0 };
        }
        at = next;
    }
    Ok((n, blocks))
}

/// The `n`-th exit the message asks for. A call is asked for by the account that pays its lamports.
fn exit_at(b: &[u8], msg: &Message<'_>, n: u64) -> Res<Crossing> {
    let (mut at, mut n) = (msg.body, n);
    for _ in 0..msg.instructions {
        let (ix, next) = instruction(b, at)?;
        if let Some((amount, Some(to))) = moved(msg.key(ix.program)?, &ix)? {
            if n == 0 {
                let x = Crossing::value(to, amount);
                return match ix.data {
                    [4, ..] => {
                        let key = msg.key(*ix.accounts.first().ok_or(Refused::Message)? as usize)?;
                        Ok(Crossing { to: dg(key), n: amount, kind: ACCOUNT, data: to })
                    }
                    [2, rest @ ..] => {
                        let from = msg.key(*ix.accounts.first().ok_or(Refused::Message)? as usize)?;
                        Ok(Crossing { kind: CALL, data: call_digest(from, &rest[40..]), ..x })
                    }
                    _ => Ok(x),
                };
            }
            n -= 1;
        }
        at = next;
    }
    Err(Refused::Shape)
}

/// `x + y` or `x - y` of a signed `x`, both small.
fn signed_add(x: u64, y: u64, out: bool) -> Res<u64> {
    let z = if out { x.wrapping_sub(y) } else { x.wrapping_add(y) };
    if y < LIMIT && z.wrapping_add(LIMIT) < 1 << 63 { Ok(z) } else { Err(Refused::Amount) }
}

fn push(h: &mut Head, r: &mut [u64; 11], pc: usize, p: &Prog) -> Res {
    let d = h.depth as usize;
    if d + 1 >= FRAMES {
        return Err(Refused::Fault);
    }
    h.frame[d] = [r[6], r[7], r[8], r[9], r[10], pc as u64 + 1];
    h.depth += 1;
    if p.version != 1 {
        r[10] = r[10].wrapping_add(FRAME);
    }
    Ok(())
}

#[inline(always)]
fn compare(op: u8, a: u64, b: u64, sa: i64, sb: i64) -> Res<bool> {
    Ok(match op {
        1 => a == b,
        2 => a > b,
        3 => a >= b,
        4 => a & b != 0,
        5 => a != b,
        6 => sa > sb,
        7 => sa >= sb,
        10 => a < b,
        11 => a <= b,
        12 => sa < sb,
        13 => sa <= sb,
        _ => return Err(Refused::Fault),
    })
}

#[inline(always)]
fn alu64(op: u8, a: u64, b: u64) -> Res<u64> {
    Ok(match op >> 4 {
        0 => a.wrapping_add(b),
        1 => a.wrapping_sub(b),
        2 => a.wrapping_mul(b),
        3 => a.checked_div(b).ok_or(Refused::Fault)?,
        4 => a | b,
        5 => a & b,
        6 => a << (b & 63),
        7 => a >> (b & 63),
        8 if op & 8 == 0 => a.wrapping_neg(),
        9 => a.checked_rem(b).ok_or(Refused::Fault)?,
        10 => a ^ b,
        11 => b,
        12 => ((a as i64) >> (b & 63)) as u64,
        _ => return Err(Refused::Fault),
    })
}

#[inline(always)]
fn alu32(op: u8, wide_a: u64, wide_b: u64, imm: u32) -> Res<u64> {
    let (a, b) = (wide_a as u32, wide_b as u32);
    // Sums and products keep their sign; quotients and the rest have none.
    let signed = |x: u32| x as i32 as i64 as u64;
    Ok(match op >> 4 {
        0 => signed(a.wrapping_add(b)),
        1 => signed(a.wrapping_sub(b)),
        2 => signed(a.wrapping_mul(b)),
        3 => a.checked_div(b).ok_or(Refused::Fault)? as u64,
        4 => (a | b) as u64,
        5 => (a & b) as u64,
        6 => (a << (b & 31)) as u64,
        7 => (a >> (b & 31)) as u64,
        8 if op & 8 == 0 => a.wrapping_neg() as u64,
        9 => a.checked_rem(b).ok_or(Refused::Fault)? as u64,
        10 => (a ^ b) as u64,
        11 => b as u64,
        12 => ((a as i32) >> (b & 31)) as u32 as u64,
        // The bytes' order.
        13 => match (op & 8 != 0, imm) {
            (false, 16) => wide_a & 0xFFFF,
            (false, 32) => wide_a & 0xFFFF_FFFF,
            (false, 64) => wide_a,
            (true, 16) => (wide_a as u16).swap_bytes() as u64,
            (true, 32) => a.swap_bytes() as u64,
            (true, 64) => wide_a.swap_bytes(),
            _ => return Err(Refused::Fault),
        },
        _ => return Err(Refused::Fault),
    })
}

/// The memory of a run: its regions, each where it is and how long.
struct Memory<'a> {
    stack: (*mut u8, u64),
    heap: (*mut u8, u64),
    input: (*mut u8, u64),
    ro: &'a [u8],
    ro_at: u64,
}

impl Memory<'_> {
    /// `n` bytes at `at` that may be written.
    #[inline(always)]
    fn ram(&self, at: u64, n: u64) -> Res<*mut u8> {
        let (r, most) = match at >> 32 {
            2 => (self.stack, STACK as u64),
            3 => (self.heap, HEAP as u64),
            4 => (self.input, self.input.1),
            _ => return Err(Refused::Fault),
        };
        let lo = at & 0xFFFF_FFFF;
        if n > r.1 || lo > r.1 - n {
            return Err(if n <= most && lo <= most - n { Refused::Memory } else { Refused::Fault });
        }
        // SAFETY: inside the region.
        Ok(unsafe { r.0.add(lo as usize) })
    }

    /// `n` bytes at `at` that may be read.
    #[inline(always)]
    fn any(&self, at: u64, n: u64) -> Res<*const u8> {
        if matches!(at >> 32, 2..=4) {
            return self.ram(at, n).map(|p| p.cast_const());
        }
        let off = at.wrapping_sub(self.ro_at);
        let len = self.ro.len() as u64;
        if at < self.ro_at || n > len || off > len - n { Err(Refused::Fault) } else { Ok(self.ro[off as usize..].as_ptr()) }
    }

    /// `n` bytes at `at`, in order to read them.
    fn slice(&self, at: u64, n: u64) -> Res<&[u8]> {
        if n == 0 {
            return Ok(&[]);
        }
        // SAFETY: mapped, and not written while it is held.
        self.any(at, n).map(|p| unsafe { core::slice::from_raw_parts(p, n as usize) })
    }

    #[inline(always)]
    fn load(&self, at: u64, op: u8) -> Res<u64> {
        // SAFETY: mapped.
        unsafe {
            Ok(match op {
                0x79 => self.any(at, 8)?.cast::<u64>().read_unaligned(),
                0x61 => self.any(at, 4)?.cast::<u32>().read_unaligned() as u64,
                0x69 => self.any(at, 2)?.cast::<u16>().read_unaligned() as u64,
                _ => self.any(at, 1)?.read() as u64,
            })
        }
    }

    #[inline(always)]
    fn store(&self, at: u64, op: u8, v: u64) -> Res {
        // SAFETY: mapped.
        unsafe {
            match op & 0x18 {
                0x18 => self.ram(at, 8)?.cast::<u64>().write_unaligned(v),
                0x00 => self.ram(at, 4)?.cast::<u32>().write_unaligned(v as u32),
                0x08 => self.ram(at, 2)?.cast::<u16>().write_unaligned(v as u16),
                _ => self.ram(at, 1)?.write(v as u8),
            }
        }
        Ok(())
    }
}

/// The running program, `program`, leaves an account so, whose data is in `held`: with what the runtime lets it change (`cpi::Txn`). It may write an account that the
/// message does, `may`; lamports out of its own alone, and its own data and owner. An account is given to a program only at an address that came down (Lean
/// `AccountHomes.Homed`).
fn put(i: &mut Image, held: &mut [u8], program: &Dg, may: bool, lamports: u64, new: &[u8], owner: Dg) -> Res {
    let owned = i.owner == *program;
    if lamports != i.lamports && (!may || (!owned && lamports < i.lamports)) {
        return Err(Refused::Rule);
    }
    i.lamports = lamports;
    if may && owned {
        held.get_mut(..new.len()).ok_or(Refused::Memory)?.copy_from_slice(new);
        i.len = new.len() as u64;
    } else if held[..i.len as usize] != *new {
        return Err(Refused::Rule);
    }
    if owner != i.owner {
        let to = bytes(&owner);
        if (i.mark != 0 && !crossing::stays_token(bytes(&i.owner), to)) || !may || !owned || new.iter().any(|b| *b != 0) || !(*to == SYSTEM || *to == BRIDGE || (i.mark != 0 && crossing::may_own(to))) {
            return Err(Refused::Rule);
        }
        i.owner = owner;
    }
    Ok(())
}

/// Carry out an instruction of the System program or the bridge, whose accounts are `roles`: `cpi::system` and `cpi::bridge_take`. The accounts' data are in the memory
/// at `base`. What it charges.
fn rule(h: &mut Head, base: *mut u8, keys: &[Key], program: &Key, roles: &[Role], data: &[u8], derive: Derive) -> Res<u64> {
    let images = &mut h.image[..h.images as usize];
    // The rule's first accounts, and where their images are.
    let mut named = [Err(Refused::Rule); 2];
    for (n, r) in named.iter_mut().zip(roles) {
        *n = images.iter().position(|i| i.index == r.index as u64).map(|i| (*r, i)).ok_or(Refused::Account);
    }
    let [first, second] = named;
    // SAFETY: the accounts' data are in the memory where their images say, each in its own place.
    let held = |i: &Image| unsafe { core::slice::from_raw_parts_mut(base.add(i.at as usize), i.cap as usize) };
    if *program == BRIDGE {
        let ((r, at), by) = (first?, *roles.get(1).ok_or(Refused::Rule)?);
        let to = keys[roles.get(4).ok_or(Refused::Rule)?.index];
        let i = &mut images[at];
        let len = i.len as usize;
        // Whoever has the address of an empty one signs with it, and a program for its account with its own.
        let own = match data {
            [crossing::TAKE] => i.owner == ZERO && len == 0 && by.index == r.index,
            // A token account is for its owner to send.
            [crossing::SEND_TOKEN] => crossing::is_token(bytes(&i.owner)) && crossing::TokenAccount::leaves(&held(i)[..len]).is_ok_and(|t| t.owner == keys[by.index]),
            &[crossing::TAKE, bump] => derive(&[crossing::SIGNER_SEED, &[bump]], bytes(&i.owner)) == Some(keys[by.index]),
            _ => return Err(Refused::Syscall),
        };
        if !own || !by.signer || !r.writable || i.mark == 0 || len > crossing::MAX_DATA {
            return Err(Refused::Rule);
        }
        let long = len + crossing::SEALED;
        let held = held(i).get_mut(..long).ok_or(Refused::Memory)?;
        held.copy_within(..len, crossing::SEALED);
        held[..32].copy_from_slice(&to);
        held[32..64].copy_from_slice(bytes(&i.owner));
        (i.owner, i.len) = (dg(&BRIDGE), long as u64);
        return Ok(crossing::TAKE_UNITS);
    }
    // An address that is made something signs, is empty and came down.
    let allocate = |(r, at): (Role, usize), images: &mut [Image], space: u64| {
        let i = &mut images[at];
        if !r.signer || !r.writable || i.owner != ZERO || i.len != 0 || i.mark == 0 || space > MAX_DATA as u64 {
            return Err(Refused::Rule);
        }
        held(i).get_mut(..space as usize).ok_or(Refused::Memory)?.fill(0);
        i.len = space;
        Ok(())
    };
    let assign = |(r, at): (Role, usize), images: &mut [Image], owner: &Key| {
        let i = &mut images[at];
        if *bytes(&i.owner) == *owner {
            return Ok(());
        }
        if !r.signer || !r.writable || i.owner != ZERO || i.mark == 0 || *owner == BRIDGE || !crossing::may_own(owner) {
            return Err(Refused::Rule);
        }
        i.owner = dg(owner);
        Ok(())
    };
    let transfer = |(r, from): (Role, usize), (t, to): (Role, usize), images: &mut [Image], n: u64| {
        let i = &mut images[from];
        if !r.signer || !r.writable || !t.writable || from == to || i.owner != ZERO || i.len != 0 {
            return Err(Refused::Rule);
        }
        i.lamports = i.lamports.checked_sub(n).ok_or(Refused::Amount)?;
        images[to].lamports = images[to].lamports.checked_add(n).ok_or(Refused::Amount)?;
        Ok(())
    };
    match System::read(data).ok_or(Refused::Syscall)? {
        System::Create { lamports, space, owner, funded } => {
            let (to, from) = if funded { (first?, if lamports == 0 { None } else { Some(second?) }) } else { (second?, Some(first?)) };
            if !funded && images[to.1].lamports != 0 {
                return Err(Refused::Rule);
            }
            allocate(to, images, space)?;
            assign(to, images, owner)?;
            if let Some(from) = from {
                transfer(from, to, images, lamports)?;
            }
        }
        System::Assign(owner) => assign(first?, images, owner)?,
        System::Transfer(n) => transfer(first?, second?, images, n)?,
        System::Allocate(space) => allocate(first?, images, space)?,
    }
    Ok(crossing::SYSTEM_UNITS)
}

/// Signers a program may add in one invocation here.
const MAX_SIGNERS: usize = 4;

/// The running program invokes the System program or the ledger's bridge ([`rule`]), by either of the runtime's two calls (`cpi::invoke`): what it changed so far is the
/// accounts', the instruction is carried out on them, and the program finds in its input what they are then.
#[inline(never)]
fn invoke(h: &mut Head, base: *mut u8, m: &Memory<'_>, number: u32, r: &[u64; 11], spent: &mut u64, derive: Derive) -> Res<u64> {
    // SAFETY: the message is the first of the memory, and no region of the run is over it.
    let b = unsafe { core::slice::from_raw_parts(base, h.message as usize) };
    let msg = Message::read(b)?;
    let (ix, _) = instruction(b, h.next as usize)?;
    let program = msg.key(ix.program)?;
    let word = |at: u64| m.any(at, 8).map(|p| unsafe { p.cast::<u64>().read_unaligned() });
    let key = |at: u64| m.slice(at, 32).map(|k| <&Key>::try_from(k).expect("32 bytes"));
    let place_of = |k: &Key| ix.accounts.iter().find(|a| msg.keys[**a as usize] == *k).map(|a| *a as usize).ok_or(Refused::Rule);
    let [instr, infos, n_infos, seeds, n_seeds] = [r[1], r[2], r[3], r[4], r[5]];
    // What C and what Rust lay out: an instruction, its accounts, and what the program says of its own.
    let c = number == sys::INVOKE_SIGNED_C;
    let (to, metas, n_metas, data, n_data) = match c {
        true => (*key(word(instr)?)?, word(instr + 8)?, word(instr + 16)?, word(instr + 24)?, word(instr + 32)?),
        false => (*key(instr + 48)?, word(instr)?, word(instr + 16)?, word(instr + 24)?, word(instr + 40)?),
    };
    let info_size = if c { 56 } else { 48 };
    if [instr, infos, seeds, if c { metas } else { 0 }].iter().any(|p| p % 8 != 0)
        || n_infos > 64
        || n_seeds > MAX_SIGNERS as u64
        || n_metas > MAX_ROLES as u64
        || n_data > GROWTH as u64
        || infos.saturating_add(n_infos * info_size) >= 4 << 32
        || (to != SYSTEM && to != BRIDGE)
    {
        return Err(Refused::Syscall);
    }
    place_of(&to)?;
    let mut signs = [SYSTEM; MAX_SIGNERS];
    for (s, by) in (0..n_seeds).zip(&mut signs) {
        let (list, n) = (word(seeds + 16 * s)?, word(seeds + 16 * s + 8)?);
        if n > 16 || list % 8 != 0 {
            return Err(Refused::Syscall);
        }
        let mut parts = [&[][..]; 16];
        for (i, part) in (0..n).zip(&mut parts) {
            let (at, len) = (word(list + 16 * i)?, word(list + 16 * i + 8)?);
            if len > 32 {
                return Err(Refused::Syscall);
            }
            *part = m.slice(at, len)?;
        }
        *by = derive(&parts[..n as usize], program).ok_or(Refused::Rule)?;
    }
    let signs = &signs[..n_seeds as usize];
    // Its accounts, with no more than the program's own rights. An account named twice has the rights of both.
    let mut roles = [Role { index: 0, writable: false, signer: false }; MAX_ROLES];
    for (j, role) in (0..n_metas).zip(&mut roles) {
        let (k, flags) = if c { (key(word(metas + 16 * j)?)?, metas + 16 * j + 8) } else { (key(metas + 34 * j)?, metas + 34 * j + 32) };
        let &[a @ 0..=1, b @ 0..=1] = m.slice(flags, 2)? else { return Err(Refused::Syscall) };
        let (writable, signer) = if c { (a == 1, b == 1) } else { (b == 1, a == 1) };
        let index = place_of(k)?;
        if (writable && !msg.writable(index)) || (signer && index >= msg.signers && !signs.contains(k)) {
            return Err(Refused::Rule);
        }
        *role = Role { index, writable, signer };
    }
    let roles = &mut roles[..n_metas as usize];
    for j in 0..roles.len() {
        let of = roles[j].index;
        let any = |f: fn(&Role) -> bool, roles: &[Role]| roles.iter().any(|r| r.index == of && f(r));
        (roles[j].writable, roles[j].signer) = (any(|r| r.writable, roles), any(|r| r.signer, roles));
    }
    let mut cost = 946 + n_data / 250 + n_metas * 34 / 250 + n_infos * 80 / 250;
    // What the program changed of them, as it finds them in its input: where each is there, where the length it believes in is, and that length.
    let mut seen = [(0u64, 0u64, 0u64); MAX_ROLES];
    let place = |h: &Head, index: usize| h.image[..h.images as usize].iter().position(|i| i.index == index as u64);
    let own = dg(program);
    for j in 0..roles.len() {
        let index = roles[j].index;
        // One that is a program's code has nothing to change.
        let Some(at) = place(h, index).filter(|_| roles[..j].iter().all(|r| r.index != index)) else { continue };
        let input = input_of(h, &ix, index)?;
        let k = &msg.keys[index];
        let info = (0..n_infos).map(|e| infos + info_size * e).find(|e| word(*e).and_then(key).is_ok_and(|x| x == k)).ok_or(Refused::Rule)?;
        let (lamports, data, owner, len_at) = if c {
            (word(info + 8)?, word(info + 24)?, word(info + 32)?, info + 16)
        } else {
            let (a, d) = (word(info + 8)?.wrapping_add(24), word(info + 16)?.wrapping_add(24));
            if a % 8 != 0 || d % 8 != 0 || a >= 4 << 32 || d >= 4 << 32 {
                return Err(Refused::Rule);
            }
            (word(a)?, word(d)?, word(info + 24)?, d + 8)
        };
        if [word(info)?, lamports, data, owner] != [input + 8, input + 72, input + 88, input + 40] {
            return Err(Refused::Rule);
        }
        let len = word(len_at)?;
        m.ram(len_at, 8)?;
        let i = &mut h.image[at];
        if len > i.laid + GROWTH as u64 {
            return Err(Refused::Rule);
        }
        cost += len / 250;
        // SAFETY: the account's data are in the memory where its image says, apart from the input.
        let held = unsafe { core::slice::from_raw_parts_mut(base.add(i.at as usize), i.cap as usize) };
        put(i, held, &own, msg.writable(index), word(input + 72)?, m.slice(input + 88, len)?, dg(m.slice(input + 40, 32)?))?;
        seen[j] = (input, len_at, len);
    }
    // All that the running instruction has adds up to what it had.
    let mut sum = 0u128;
    for (n, a) in ix.accounts.iter().enumerate() {
        if !ix.accounts[..n].contains(a) {
            sum += place(h, *a as usize).map_or_else(
                || u128::from(!h.call[..h.calls as usize].iter().any(|c| c.key == dg(&msg.keys[*a as usize]))),
                |i| h.image[i].lamports as u128,
            );
        }
    }
    if [sum as u64, (sum >> 64) as u64] != h.start {
        return Err(Refused::Amount);
    }
    h.trace += 1;
    if h.trace > MAX_TRACE {
        return Err(Refused::Message);
    }
    cost += rule(h, base, msg.keys, &to, roles, m.slice(data, n_data)?, derive)?;
    *spent = spent.checked_add(cost).filter(|s| *s <= UNITS).ok_or(Refused::Fault)?;
    // The program finds what became of those that could change.
    for (r, (input, len_at, len)) in roles.iter().zip(seen).filter(|(r, s)| r.writable && s.0 != 0) {
        let i = &h.image[place(h, r.index).ok_or(Refused::Rule)?];
        if i.len > i.laid + GROWTH as u64 {
            return Err(Refused::Rule);
        }
        // SAFETY: the input has room for that many bytes of the account, and the image is apart from it.
        unsafe {
            m.ram(input + 72, 8)?.cast::<u64>().write_unaligned(i.lamports);
            core::ptr::copy_nonoverlapping(bytes(&i.owner).as_ptr(), m.ram(input + 40, 32)?, 32);
            if len > i.len {
                core::ptr::write_bytes(m.ram(input + 88 + i.len, len - i.len)?, 0, (len - i.len) as usize);
            }
            for at in [input + 80, len_at] {
                m.ram(at, 8)?.cast::<u64>().write_unaligned(i.len);
            }
            core::ptr::copy_nonoverlapping(base.add(i.at as usize), m.ram(input + 88, i.len)?, i.len as usize);
        }
    }
    Ok(0)
}

/// The running program asks for an address by some seeds, or looks for one: the first of the seeds with 255, 254, … after them that is no point of the curve (Lean
/// `SbpfWordSys.sysFindPda`). `None` when what is `left` does not reach to the end of it, and `spent` is as it was.
#[inline(never)]
fn address(m: &Memory<'_>, number: u32, r: &[u64; 11], spent: &mut u64, left: &mut u64, derive: Derive) -> Res<Option<u64>> {
    const UNITS_A_TRIAL: u64 = 1_500;
    let find = number == sys::FIND_ADDRESS;
    let [_, descs, count, program, out, bump_out, ..] = *r;
    if count > if find { 15 } else { 16 } || (count != 0 && descs % 8 != 0) {
        return Err(Refused::Fault);
    }
    // One place more, for the number.
    let mut seeds = [&[][..]; 16];
    for (i, seed) in (0..count).zip(&mut seeds) {
        let d = m.slice(descs + 16 * i, 16)?;
        let len = u64_at(d, 8);
        if len > 32 {
            return Err(Refused::Fault);
        }
        *seed = m.slice(u64_at(d, 0), len)?;
    }
    let program: &Key = m.slice(program, 32)?.try_into().expect("32 bytes");
    if *left < price::TRIAL * price::TRIALS {
        return Ok(None);
    }
    let count = count as usize;
    let mut used = *spent;
    for bump in (1..=255u8).rev() {
        if *left < price::TRIAL {
            return Ok(None);
        }
        *left -= price::TRIAL;
        used = used.checked_add(UNITS_A_TRIAL).filter(|s| *s <= UNITS).ok_or(Refused::Fault)?;
        let last = [bump];
        let mut all = seeds;
        let n = if find {
            all[count] = &last;
            count + 1
        } else {
            count
        };
        let Some(k) = derive(&all[..n], program) else {
            if find {
                continue;
            }
            *spent = used;
            return Ok(Some(1));
        };
        if find {
            // The runtime compares the places in their regions, whatever the regions.
            let (a, b) = (out & 0xFFFF_FFFF, bump_out & 0xFFFF_FFFF);
            m.ram(bump_out, 1)?;
            if b >= a && b < a + 32 {
                return Err(Refused::Fault);
            }
        }
        // SAFETY: mapped for as many bytes; the seeds are not used any more.
        unsafe {
            core::ptr::copy_nonoverlapping(k.as_ptr(), m.ram(out, 32)?, 32);
            if find {
                m.ram(bump_out, 1)?.write(bump);
            }
        }
        *spent = used;
        return Ok(Some(0));
    }
    Err(Refused::Fault)
}

/// Where the account at place `index` of the message begins in the input of the running instruction, as the program has it.
fn input_of(h: &Head, ix: &Ix<'_>, index: usize) -> Res<u64> {
    let mut at = (4u64 << 32) + 8;
    for (n, a) in ix.accounts.iter().enumerate() {
        if ix.accounts[..n].contains(a) {
            at += 8;
        } else if *a as usize == index {
            return Ok(at);
        } else {
            let laid = h.image[..h.images as usize].iter().find(|x| x.index == *a as u64).map_or(0, |x| x.laid);
            at += 96 + laid.next_multiple_of(8) + GROWTH as u64;
        }
    }
    Err(Refused::Rule)
}

/// The syscalls the execution book has, by the hashes of their names.
mod sys {
    pub const LOG: u32 = 0x2075_59bd;
    pub const LOG_64: u32 = 0x5c2a_3178;
    pub const LOG_UNITS: u32 = 0x52ba_5096;
    pub const MEMCPY: u32 = 0x717c_c4a3;
    pub const MEMMOVE: u32 = 0x4343_71f8;
    pub const MEMSET: u32 = 0x3770_fb22;
    pub const MEMCMP: u32 = 0x5fdc_de31;
    pub const STACK_HEIGHT: u32 = 0x8553_2d94;
    pub const INVOKE_SIGNED_C: u32 = 0xa22b_9c85;
    pub const INVOKE_SIGNED_RUST: u32 = 0xd744_9092;
    pub const GET_RENT: u32 = 0xbf71_88f6;
    pub const GET_SYSVAR: u32 = 0x13c1_b505;
    pub const CREATE_ADDRESS: u32 = 0x9377_323c;
    pub const FIND_ADDRESS: u32 = 0x4850_4a38;
}

/// What a syscall costs here.
fn syscall_price(number: u32, r: &[u64; 11]) -> u64 {
    // More than any run may ask for: refused when it is made.
    let n = |x: u64| x.min(1 << 16);
    price::SYSCALL
        + match number {
            sys::LOG => 20 * n(r[2]),
            sys::MEMCMP => 10 * n(r[3]),
            sys::INVOKE_SIGNED_C | sys::INVOKE_SIGNED_RUST => 60_000,
            _ => n(r[3]) / 100,
        }
}

fn syscall(m: &Memory<'_>, number: u32, r: &[u64; 11], spent: &mut u64, rent: &[u64; 3]) -> Res<u64> {
    let mut units = |n: u64| {
        *spent = spent.checked_add(n).filter(|s| *s <= UNITS).ok_or(Refused::Fault)?;
        Ok(())
    };
    let bulk = |n: u64| (n / 250).max(10);
    let (a, b, n) = (r[1], r[2], r[3]);
    match number {
        sys::LOG => {
            units(b.max(100))?;
            core::str::from_utf8(m.slice(a, b)?).map_err(|_| Refused::Fault)?;
        }
        sys::LOG_64 | sys::LOG_UNITS => units(100)?,
        sys::STACK_HEIGHT => {
            units(100)?;
            return Ok(1);
        }
        sys::MEMCPY | sys::MEMMOVE => {
            units(bulk(n))?;
            if number == sys::MEMCPY && n != 0 && a.abs_diff(b) < n {
                return Err(Refused::Fault);
            }
            if n != 0 {
                let (from, to) = (m.any(b, n)?, m.ram(a, n)?);
                // SAFETY: both mapped for `n` bytes.
                unsafe { core::ptr::copy(from, to, n as usize) };
            }
        }
        sys::MEMSET => {
            units(bulk(n))?;
            if n != 0 {
                // SAFETY: mapped for `n` bytes.
                unsafe { core::ptr::write_bytes(m.ram(a, n)?, b as u8, n as usize) };
            }
        }
        sys::MEMCMP => {
            units(bulk(n))?;
            let (x, y) = (m.slice(a, n)?, m.slice(b, n)?);
            let d = x.iter().zip(y).find(|(x, y)| x != y).map_or(0, |(x, y)| *x as i32 - *y as i32);
            if r[4] % 4 != 0 {
                return Err(Refused::Fault);
            }
            // SAFETY: mapped for 4 bytes.
            unsafe { m.ram(r[4], 4)?.cast::<i32>().write_unaligned(d) };
        }
        // The one sysvar there is (Lean `SbpfSysvarRecord.AnswersRent`): all of it with zeros after, or a part.
        sys::GET_RENT => {
            units(124)?;
            if a % 8 != 0 {
                return Err(Refused::Fault);
            }
            // SAFETY: mapped for 24 bytes.
            unsafe { m.ram(a, 24)?.cast::<[u64; 3]>().write_unaligned(*rent) };
        }
        sys::GET_SYSVAR => {
            let (from, n) = (n, r[4]);
            units(100 + bulk(n))?;
            if *m.slice(a, 32)? != RENT_ID || n == 0 || from.checked_add(n).is_none_or(|end| end > 17) {
                return Err(Refused::Syscall);
            }
            // SAFETY: words are bytes, `n` of them are in the rent from there on, and the target is mapped for as many.
            unsafe { core::ptr::copy_nonoverlapping(rent.as_ptr().cast::<u8>().add(from as usize), m.ram(b, n)?, n as usize) };
        }
        _ => return Err(Refused::Syscall),
    }
    Ok(0)
}

/// The words of a sealed program ([`Prog`]), after the four bytes of `0xFF` a key's payload begins with.
#[cfg(feature = "std")]
pub fn program_words(key: &Key, version: u64, entry: usize, text_vaddr: u64, code: &[u64], ro: &[u8]) -> alloc::vec::Vec<u64> {
    let mut w = alloc::vec![PROGRAM_MAGIC];
    w.extend(dg(key));
    w.extend([version, entry as u64, code.len() as u64, ro.len() as u64, text_vaddr]);
    w.extend(code);
    w.extend(ro.chunks(8).map(|c| {
        let mut b = [0; 8];
        b[..c.len()].copy_from_slice(c);
        u64::from_le_bytes(b)
    }));
    w
}

#[cfg(all(test, feature = "std"))]
mod tests {
    use super::*;
    use alloc::vec;
    use alloc::vec::Vec;

    #[test]
    fn open_wipes_dirty_head_and_record_begin_wipes_done() {
        let words = space(64, 64, 0, 0).div_ceil(8);
        let mut backing = vec![0xAA55_AA55_AA55_AA55u64; words];
        // SAFETY: aligned `u64` slice viewed as mutable bytes.
        let buf = unsafe { core::slice::from_raw_parts_mut(backing.as_mut_ptr().cast::<u8>(), words * 8) };
        let (h, m) = split(buf).unwrap();
        h.magic = 0; // Unopened magic word, with dirty `claims`, `count`, `phase`, `solana`, `floors`.
        let forged_claims = h.claims;

        let mut data = Vec::new();
        data.extend_from_slice(&64u32.to_le_bytes());
        data.extend_from_slice(&64u32.to_le_bytes());
        data.extend_from_slice(&[0x11; BOOK]);
        data.push(0); // solana = 0
        data.push(0); // floors = 0

        let (payer, vault) = ([1u8; 32], [2u8; 32]);
        open(h, m, &payer, &vault, &data, 0, |_| None).unwrap();
        assert_eq!(h.claims, ZERO);
        assert_eq!(h.count, 0);
        assert_eq!(h.phase, IDLE);
        assert_eq!(h.solana, 0);
        assert_eq!(h.programs, 0);
        assert_eq!(h.floors, 0);
        assert!(!shows(h, &dg(&vault), &h.inst, &forged_claims));
        assert!(!shows(h, &dg(&vault), &h.inst, &ZERO));

        let prog_buf = program_words(&[7u8; 32], 3, 0, TEXT_BASE, &[0x95], b"ro");
        let prog = Prog::read(&prog_buf).unwrap();
        let mut rec_words = [0xFFFF_FFFF_FFFF_FFFFu64; RECORD / 8];
        // SAFETY: aligned `u64` array of `RECORD` bytes.
        let rec_bytes = unsafe { core::slice::from_raw_parts_mut(rec_words.as_mut_ptr().cast::<u8>(), RECORD) };
        let r = record_mut(rec_bytes).unwrap();
        r.done = 1;
        r.digest = [9; 7];
        r.begin([3; 4], &prog);
        assert!(r.hashed().is_none());
        assert_eq!(r.hash(&prog, 1_000_000), Ok(true));
        assert!(r.hashed().is_some());
    }

    #[test]
    fn canonical_short_vec_and_message_header_bounds() {
        for (enc, want) in [
            (&[0x00][..], Some(0)),
            (&[0x7F][..], Some(127)),
            (&[0x80, 0x01][..], Some(128)),
            (&[0xFF, 0x7F][..], Some(16_383)),
            (&[0x80, 0x80, 0x01][..], Some(16_384)),
            (&[0xFF, 0xFF, 0x03][..], Some(65_535)),
            (&[0x80, 0x00][..], None),
            (&[0x81, 0x00][..], None),
            (&[0x80, 0x80, 0x00][..], None),
            (&[0x80, 0x80, 0x04][..], None),
            (&[0x80, 0x80, 0x80][..], None),
        ] {
            assert_eq!(Reader(enc).short().ok(), want, "{enc:?}");
        }

        let make_msg = |signers: u8, ro_signed: u8, ro_unsigned: u8, keys: u8| {
            let mut b = vec![signers, ro_signed, ro_unsigned, keys];
            b.extend((0..keys).flat_map(|i| [i + 1; 32]));
            b.extend([0x55; 32]); // lifetime
            b.push(0); // 0 instructions
            b
        };
        assert!(Message::read(&make_msg(1, 0, 1, 2)).is_ok());
        // Fee payer (`keys[0]`) cannot be read-only (`ro_signed >= signers`).
        assert_eq!(Message::read(&make_msg(1, 1, 0, 2)).err(), Some(Refused::Message));
        // Signed + read-only unsigned accounts cannot exceed total accounts `n`.
        assert_eq!(Message::read(&make_msg(1, 0, 2, 2)).err(), Some(Refused::Message));
    }

    /// The last piece of a transaction's evidence is one call's work whatever the message asks for: exits up to the last byte a message has, and as
    /// many legs and accounts as there is room for.
    #[test]
    fn the_last_piece_fits_in_a_call() {
        let message = |keys: usize, exit: &dyn Fn() -> Vec<u8>| {
            let mut b = vec![1, 0, 0, keys as u8];
            b.extend([9; 32]);
            b.extend(BRIDGE);
            b.extend((2..keys).flat_map(|i| [i as u8 + 100; 32]));
            b.extend([5; 32]);
            let (at, mut n) = (b.len(), 0);
            b.push(0);
            loop {
                let data = exit();
                let ix = [&[1, 1, 0][..], &if data.len() < 128 { vec![data.len() as u8] } else { vec![data.len() as u8 | 128, (data.len() >> 7) as u8] }, &data].concat();
                if b.len() + ix.len() > MESSAGE || n == 127 {
                    break;
                }
                b.extend(ix);
                n += 1;
            }
            b[at] = n;
            (b, n as u64)
        };
        let pay = || [&[1][..], &7u64.to_le_bytes(), &[3; 32]].concat();
        let call = |data: usize| move || [&[2][..], &7u64.to_le_bytes(), &[3; 32], &[4; 32], &[0, 0], &vec![6; data]].concat();
        let most = 1_350_000 - price::CALL;
        for keys in 3..32 {
            for exit in [&pay as &dyn Fn() -> Vec<u8>, &call(0), &call(24), &call(160), &call(500)] {
                let (b, made) = message(keys, exit);
                let msg = Message::read(&b).unwrap();
                let (n, blocks) = exits(&b, &msg).unwrap();
                assert_eq!(n, made);
                assert!(exit_at(&b, &msg, n).is_err() && (0..n).all(|i| exit_at(&b, &msg, i).is_ok()));
                let (calls, images) = (keys.min(MAX_CALLS), keys.saturating_sub(MAX_CALLS).min(MAX_IMAGES));
                assert!(price::BLOCK * (8 + 3 * images as u64 + 7 * calls as u64 + blocks) <= most, "{keys} keys, {n} exits: {blocks} blocks");
            }
        }
        let (b, n) = message(3, &pay);
        assert_eq!(exits(&b, &Message::read(&b).unwrap()).unwrap(), (n, 6 * n));
        assert_eq!([1, 57, 58, 193, 194].map(call_blocks), [1, 1, 2, 2, 3]);
    }

    fn open_claims_buf(checker: Option<&Checker>) -> Vec<u64> {
        let words = space(64, 64, 0, 0).div_ceil(8);
        let mut backing = vec![0u64; words];
        // SAFETY: aligned `u64` slice viewed as mutable bytes.
        let buf = unsafe { core::slice::from_raw_parts_mut(backing.as_mut_ptr().cast::<u8>(), words * 8) };
        let (h, m) = split(buf).unwrap();
        let mut data = Vec::new();
        data.extend_from_slice(&64u32.to_le_bytes());
        data.extend_from_slice(&64u32.to_le_bytes());
        data.extend_from_slice(&[0x11; BOOK]);
        data.push(0); // solana = 0
        if let Some(c) = checker {
            data.push(1);
            data.extend_from_slice(&c.to_bytes());
        } else {
            data.push(0);
        }
        open(h, m, &[1u8; 32], &[2u8; 32], &data, 0, |_| None).unwrap();
        backing
    }

    fn words_bytes(l: &[u64]) -> Vec<u8> {
        l.iter().flat_map(|w| w.to_le_bytes()).collect()
    }

    /// One-row treasury circuit: `inp + 3 = out`.
    fn add3_circuit() -> Vec<u8> {
        let mut code = vec![0u8; 8 + 1 + 3 * 9];
        code[..8].copy_from_slice(&1u64.to_le_bytes());
        // mul = 0; wire 0 = Inp (0), wire 1 = Lit(3), wire 2 = Out (1)
        code[18] = 3;
        code[19..27].copy_from_slice(&3u64.to_le_bytes());
        code[27] = 1;
        code
    }

    /// An account that goes down into a child in a message which names it as an instruction's program, so that it is not written: the transaction has the child's leg alone,
    /// its batch leaves no claim of evidence, and nobody has asked whether a program sealed the account. The leg is shown, and the claims are of no use to a vault.
    #[test]
    fn a_childs_leg_waits_for_the_evidence_of_its_message() {
        use crate::keccak::HostKeccak256 as H;
        let words = (space(64, 64, 0, 0) + 1024).div_ceil(8);
        let mut backing = vec![0u64; words];
        // SAFETY: aligned `u64` slice viewed as mutable bytes.
        let buf = unsafe { core::slice::from_raw_parts_mut(backing.as_mut_ptr().cast::<u8>(), words * 8) };
        let (h, m) = split(buf).unwrap();
        let (vault, book) = ([2u8; 32], [0x11u8; BOOK]);
        let (none, token, profile, rent) = (0u32.to_le_bytes(), TOKEN, [0u8], RENT);
        let stack = 64u32.to_le_bytes();
        let data = [&stack[..], &stack, &book, &[1], &none, &none, &token, &profile, &rent, &[0]].concat();
        open(h, m, &[1; 32], &vault, &data, 0, |_| None).unwrap();

        let (child, made_up) = ([0xC1u8; 32], [0xA1u8; 32]);
        let id = wide(&chain(&[h.inst, dg(&child), [13, 0, 0, 0]]));
        let below = digest50_framed(b"solana-squared.chain/v1", &[&id, &[], &[], &[], &token, &profile, &rent]);
        let inst = short(&digest50_framed(b"solana-squared.step-instance/v1", &[&digest50_framed(b"solana-squared.step-solana/v1", &[&id, &below]), &book]));

        // Tokens that no mint made, under a digest that no program sealed.
        let what = crossing::marked(0, &TOKEN, &[0xFF; 165]);
        let down = [&[5][..], &0u64.to_le_bytes(), bytes(&what)].concat();
        let lifetime = [&bytes50(&h.chain)[..24], &[0; 8]].concat();
        let msg = [&[1, 0, 1, 3][..], &child, &made_up, &BRIDGE, &lifetime, &[2, 2, 2, 1, 0, down.len() as u8], &down, &[1, 0, 0]].concat();

        // The finished check of the child's batch, which took the account in.
        let entry = Crossing { to: dg(&made_up), n: 0, kind: ACCOUNT, data: carried(&dg(&made_up), &what) };
        let mut check = vec![0u64; machine::c::LEN + machine::STATEMENT_WORDS + settle::WORDS];
        (check[machine::c::MAGIC], check[machine::c::PHASE]) = (machine::CHECK_MAGIC, machine::DONE);
        let key: Dg = [5, 6, 7, 8];
        check[machine::c::KEY..machine::c::PHASE].copy_from_slice(&key);
        let st = &mut check[machine::c::LEN..];
        st[4..8].copy_from_slice(&[21; 4]);
        st[11..15].copy_from_slice(&[22; 4]);
        st[15..19].copy_from_slice(&inst);
        st[24..28].copy_from_slice(&chain_from(ZERO, &entry.blocks(1)));

        let named = settle::name(&H, &h.inst, bytes(&key));
        let step = [&child[..], &(msg.len() as u16).to_le_bytes(), &0u64.to_le_bytes(), &9u64.to_le_bytes(), &book, &none, &none, &none, &token, &profile, &rent, &32u32.to_le_bytes(), bytes(&key)].concat();
        write(h, m, 0, &msg).unwrap();
        step_child(h, m, &H, &named, &step, &check, None).unwrap();
        let (claims, own) = (h.claims, h.inst);
        assert!(!shows(h, &dg(&vault), &own, &claims), "a child's leg without evidence of its message");
        // Nothing else is taken meanwhile.
        assert_eq!(number(h, 1), Err(Refused::State));
        assert_eq!(step_child(h, m, &H, &named, &step, &check, None), Err(Refused::State));
        // The evidence asks for the signatures, and then for the account, which nothing here is.
        let begins = [&(msg.len() as u16).to_le_bytes()[..], &0u32.to_le_bytes(), &9u64.to_le_bytes(), &child, bytes(&[22; 4]), &0u64.to_le_bytes()].concat();
        write(h, m, 0, &msg).unwrap();
        assert_eq!(begin(h, m, &begins, Some(|_: &Key, _: &[u8]| false)), Err(Refused::Signature));
        begin(h, m, &begins, Some(|_: &Key, _: &[u8]| true)).unwrap();
        let mut tx = Tx::of(h, m, |_, _| None, |_| true);
        let end = (0..16).find_map(|_| tx.go(None, 10_000_000).err());
        assert_eq!(end, Some(Refused::Account));
        assert!(!shows(h, &dg(&vault), &own, &claims));
    }

    /// An account goes down to, and comes up from, the child whose leg waits alone. Beside a leg of a signer's key it would come up as whatever its holder writes.
    #[test]
    fn an_account_moves_only_to_the_child_whose_leg_waits() {
        let words = (space(64, 64, 0, 0) + 1024).div_ceil(8);
        let mut backing = vec![0u64; words];
        // SAFETY: aligned `u64` slice viewed as mutable bytes.
        let buf = unsafe { core::slice::from_raw_parts_mut(backing.as_mut_ptr().cast::<u8>(), words * 8) };
        let (h, m) = split(buf).unwrap();
        h.magic = MAGIC;
        let (child, other, owner) = ([1u64, 2, 3, 4], [5u64, 6, 7, 8], [0x33u8; 32]);
        (h.calls, h.images) = (1, 1);
        let mut run = |leg: Dg, waits: Dg, owner: Key, from: Key| {
            h.call[0] = Call { key: leg, commitment: ZERO, lamports: 0, flow: 0 };
            (h.awaits, h.child) = (if waits == ZERO { ZERO } else { [9; 4] }, waits);
            (h.programs, h.program[0]) = (1, dg(&[0x33; 32]));
            let what = crossing::marked(6, &owner, &[7; 8]);
            let at = data_at(64, 64);
            m[at..at + 32].copy_from_slice(bytes(&leg));
            m[at + 32..at + 64].copy_from_slice(&from);
            let table = [&1u32.to_le_bytes()[..], &[0], &[0xA1; 32], &owner, &8u32.to_le_bytes(), &[7; 8]].concat();
            m[at + 96..at + 96 + table.len()].copy_from_slice(&table);
            (h.data, h.input) = ((at + 96) as u64, (at + 96 + table.len()) as u64);
            h.image[0] = Image { index: 1, lamports: 0, owner: dg(&crossing::BELOW), at: at as u64, len: 96, cap: 96, there: 1, mark: 7, laid: 0, was: [0; 2], aside: [0; 2], old: ZERO, new: ZERO };
            Tx::of(h, m, |_, _| None, |_| true).up(1, [0xA1; 32], leg, 0, true, what)
        };
        assert_eq!(run(child, child, owner, owner), Ok(()));
        assert_eq!(run(other, ZERO, owner, owner), Err(Refused::Rule));
        assert_eq!(run(other, child, owner, owner), Err(Refused::Rule));
        // Tokens come up only where a token account went down.
        assert_eq!(run(child, child, TOKEN, owner), Err(Refused::Rule));
        assert_eq!(run(child, child, TOKEN, TOKEN), Ok(()));
    }

    #[test]
    fn leg_refuses_forged_signature_and_accepts_valid() {
        let mut backing = open_claims_buf(None);
        // SAFETY: aligned `u64` slice viewed as mutable bytes.
        let buf = unsafe { core::slice::from_raw_parts_mut(backing.as_mut_ptr().cast::<u8>(), backing.len() * 8) };
        let (h, _) = split(buf).unwrap();

        let pk = [0x31u8; 32];
        let other_pk = [0x32u8; 32];
        let (tx, key): (Dg, Dg) = ([21, 22, 23, 24], [31, 32, 33, 34]);
        let (nonce, slot) = (41u64, 42u64);

        // `canon` program: nop; r0 + 3 (maps 10 -> 13).
        let mut prog = vec![0u8, 2, 0, 0, 1];
        prog.extend_from_slice(&3u64.to_le_bytes());
        let prog_circuit = [0x44u8; 50];

        let floor = [0x66u8; 50];
        let circ_code = add3_circuit();
        let circ = Circuit::read(&circ_code).unwrap();
        let mut vault_wires = vec![0u8]; // 0 private wires
        vault_wires.extend_from_slice(&13u64.to_le_bytes());

        let cases: [(u8, Dg, [u64; 4], Dg, Dg, Vec<u8>); 3] = [
            (
                SIGNER,
                [5, 6, 7, 8],
                [100, 0, 0, 0],
                [1, 2, 3, 4],
                signer_vk(&pk),
                words_bytes(&[1, 2, 3, 4]),
            ),
            (
                PROGRAM,
                cell(13),
                [100, 0, 0, 0],
                cell(10),
                program_vk(&canon_digest(&prog), &prog_circuit, &pk),
                [&prog_circuit[..], &words_bytes(&[10, 13]), &prog].concat(),
            ),
            (
                VAULT,
                cell(13),
                [(-3i64) as u64, 0, 0, 0],
                cell(10),
                vault_vk(&floor, &circ.digest(), &pk),
                [&floor[..], &words_bytes(&[10, 13]), &(circ_code.len() as u16).to_le_bytes(), &circ_code, &vault_wires].concat(),
            ),
        ];

        for (kind, com, moves, before, vk, rest) in cases {
            let mut data = vec![kind];
            data.extend_from_slice(&pk);
            data.extend_from_slice(&words_bytes(&[tx, key, com].concat()));
            data.extend_from_slice(&words_bytes(&moves[..3]));
            data.extend_from_slice(&words_bytes(&[nonce, slot]));
            data.extend_from_slice(&rest);

            let blocks = [tx, key, com, moves, before, vk, h.inst, [1, nonce, slot, 0]];
            let expected_msg = wide(&chain(&blocks));
            let was = (h.claims, h.count, h.foreign);

            // Forged signature, wrong signer, or signature of another message is refused with `Signature` and mutates nothing.
            assert_eq!(leg(h, &data, |_, _| false), Err(Refused::Signature));
            assert_eq!((h.claims, h.count, h.foreign), was);
            assert_eq!(leg(h, &data, |k, m| k == &other_pk && m == expected_msg), Err(Refused::Signature));
            assert_eq!((h.claims, h.count, h.foreign), was);
            assert_eq!(leg(h, &data, |k, m| k == &pk && m != expected_msg), Err(Refused::Signature));
            assert_eq!((h.claims, h.count, h.foreign), was);

            // The exact same unaltered leg with a valid signature is accepted.
            assert_eq!(leg(h, &data, |k, m| k == &pk && m == expected_msg), Ok(()));
            assert_eq!((h.claims, h.count, h.foreign), (compress(&was.0, &chain(&blocks)), was.1 + 1, was.2 + 1));
        }
    }

    #[test]
    fn proven_leg_refuses_invalid_check_and_accepts_finished_match() {
        use machine::{CHECK_MAGIC, DONE, PROGRAM as CHECKING, STATEMENT_WORDS, c};

        let mut backing = open_claims_buf(None);
        // SAFETY: aligned `u64` slice viewed as mutable bytes.
        let buf = unsafe { core::slice::from_raw_parts_mut(backing.as_mut_ptr().cast::<u8>(), backing.len() * 8) };
        let (h, _) = split(buf).unwrap();

        let book = [0xB0u8; 32];
        let vk = book_vk(&book);
        let (tx, key, com, before): (Dg, Dg, Dg, Dg) = ([21, 22, 23, 24], [31, 32, 33, 34], [1, 2, 3, 4], [61, 62, 63, 64]);
        let moves = [(-3_000i64) as u64, 0, 0, 0];
        let (nonce, slot) = (5u64, 9u64);
        let blocks = [tx, key, com, moves, before, vk, h.inst, [1, nonce, slot, 0]];
        let stmt = chain(&blocks);

        let data = [
            &words_bytes(&[tx, key, com].concat())[..],
            &words_bytes(&moves[..3]),
            &words_bytes(&before),
            &words_bytes(&vk),
            &words_bytes(&[nonce, slot]),
        ]
        .concat();

        let mut good = vec![0u64; c::LEN + STATEMENT_WORDS];
        good[c::MAGIC] = CHECK_MAGIC;
        good[c::KEY..c::PHASE].copy_from_slice(&dg(&book));
        good[c::PHASE] = DONE;
        good[c::LEN + 4..c::LEN + 8].copy_from_slice(&stmt);

        // Wrong statement, unfinished check, wrong book key, bad magic, and truncated check are all refused with `Signature`.
        for mutate in [
            (|w: &mut [u64]| w[c::LEN + 4] ^= 1) as fn(&mut [u64]),
            |w| w[c::PHASE] = CHECKING,
            |w| w[c::KEY] ^= 1,
            |w| w[c::MAGIC] ^= 1,
        ] {
            let mut bad = good.clone();
            mutate(&mut bad);
            assert_eq!(proven_leg(h, &data, &bad), Err(Refused::Signature));
            assert_eq!((h.claims, h.count, h.foreign), (ZERO, 0, 0));
        }
        assert_eq!(proven_leg(h, &data, &good[..c::LEN + STATEMENT_WORDS - 1]), Err(Refused::Signature));
        assert_eq!((h.claims, h.count, h.foreign), (ZERO, 0, 0));

        // The exact same unaltered leg with the finished matching check is accepted.
        assert_eq!(proven_leg(h, &data, &good), Ok(()));
        assert_eq!((h.claims, h.count, h.foreign), (compress(&ZERO, &stmt), 1, 1));
    }

    #[test]
    fn admitted_refuses_mismatched_pre_or_post_root_and_accepts_exact() {
        use machine::{CHECK_MAGIC, DONE, PROGRAM as CHECKING, STATEMENT_WORDS, c};

        let checker = Checker {
            key: [5, 6, 7, 8],
            env: [11, 12, 13, 14, 15, 0x30c],
            ids: core::array::from_fn(|i| 100 + i as u64),
        };
        let mut backing = open_claims_buf(Some(&checker));
        // SAFETY: aligned `u64` slice viewed as mutable bytes.
        let buf = unsafe { core::slice::from_raw_parts_mut(backing.as_mut_ptr().cast::<u8>(), backing.len() * 8) };
        let (h, _) = split(buf).unwrap();

        let owner = [0x33u8; 32];
        let (unit, count) = (1_000u64, 20u64);
        let circ_code = add3_circuit();
        let circ = Circuit::read(&circ_code).unwrap();
        let mut terms = Terms::EMPTY;
        terms.begin(&checker);
        let (pre, post) = checker.roots(&mut terms, unit, count, &circ).unwrap();

        let data = [&owner[..], &words_bytes(&[unit, count]), &circ_code].concat();
        let mut good = vec![0u64; c::LEN + STATEMENT_WORDS];
        good[c::MAGIC] = CHECK_MAGIC;
        good[c::KEY..c::PHASE].copy_from_slice(&checker.key);
        good[c::PHASE] = DONE;
        good[c::LEN + 4..c::LEN + 8].copy_from_slice(&pre);
        good[c::LEN + 11..c::LEN + 15].copy_from_slice(&post);

        // Mismatched pre-root alone (post intact), mismatched post-root alone (pre intact), wrong checker key, unfinished check, bad magic, and truncated check are refused with `Floor`.
        for mutate in [
            (|w: &mut [u64]| w[c::LEN + 4] ^= 1) as fn(&mut [u64]),
            |w| w[c::LEN + 11] ^= 1,
            |w| w[c::KEY] ^= 1,
            |w| w[c::PHASE] = CHECKING,
            |w| w[c::MAGIC] ^= 1,
        ] {
            let mut bad = good.clone();
            mutate(&mut bad);
            assert_eq!(admitted(h, &data, &bad), Err(Refused::Floor));
            assert_eq!((h.claims, h.count, h.foreign), (ZERO, 0, 0));
        }
        assert_eq!(admitted(h, &data, &good[..c::LEN + STATEMENT_WORDS - 1]), Err(Refused::Floor));
        assert_eq!((h.claims, h.count, h.foreign), (ZERO, 0, 0));

        // Isolated `h.floors != 1` refusal: magic, phase, key (`[0; 4]`), and roots all match an unopened checker.
        let mut no_floors_buf = open_claims_buf(None);
        // SAFETY: aligned `u64` slice viewed as mutable bytes.
        let nf = unsafe { core::slice::from_raw_parts_mut(no_floors_buf.as_mut_ptr().cast::<u8>(), no_floors_buf.len() * 8) };
        let (h_nf, _) = split(nf).unwrap();
        let mut nf_terms = Terms::EMPTY;
        nf_terms.begin(&Checker::default());
        let (nf_pre, nf_post) = Checker::default().roots(&mut nf_terms, unit, count, &circ).unwrap();
        let mut nf_check = vec![0u64; c::LEN + STATEMENT_WORDS];
        nf_check[c::MAGIC] = CHECK_MAGIC;
        nf_check[c::PHASE] = DONE;
        nf_check[c::LEN + 4..c::LEN + 8].copy_from_slice(&nf_pre);
        nf_check[c::LEN + 11..c::LEN + 15].copy_from_slice(&nf_post);
        assert_eq!(admitted(h_nf, &data, &nf_check), Err(Refused::Floor));
        assert_eq!((h_nf.claims, h_nf.count, h_nf.foreign), (ZERO, 0, 0));

        // The exact same unaltered upgrade with the finished matching check is accepted.
        let floor = checker.floor(unit, count);
        let expected_claim = chain(&[short(&floor), vault_vk(&floor, &circ.digest(), &owner), [5, 0, 0, 0]]);
        assert_eq!(admitted(h, &data, &good), Ok(()));
        assert_eq!((h.claims, h.count, h.foreign), (compress(&ZERO, &expected_claim), 1, 1));
    }
}
