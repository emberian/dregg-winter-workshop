// SPDX-License-Identifier: AGPL-3.0-or-later
//! Cross-program invocation of the sBPF execution proofs.
//!
//! A run states an invocation as an [`SbpfCallRecord`]: the slices of the caller's memory the syscall
//! read and wrote, the units it charged and `r0` (Lean `PanZk.Zkvm.SbpfWordSem.CallRecord`). The run's
//! statement holds the digest of its records ([`super::tape_digest`], Lean `tapeDigest`; for the book over a whole program
//! [`calls_digest`], Lean `transcript`).
//!
//! [`join`] decides from a record alone, with the caller's accounts and what came of the callee, whether
//! the runtime makes that invocation: it runs the syscall on the slices the record read and compares the
//! rest. It is written after `SolanaLift.Cpi.join`, whose soundness against the runtime specification's
//! `invokeSigned` is `SolanaLift.Cpi.join_sound`, and no theorem says that the two are one function. The job
//! `solift/cpi-join-verdicts` of `scripts/artifacts.tsv` has the Lean one decide the honest and the changed
//! records of `tests/sbpf_cpi_join.rs`, and stops where they differ. Owed: that a receiver runs the compiled
//! Lean `join`. [`record`] is the same code on the caller's whole memory, which
//! finds the slices.
//!
//! The input is one copied buffer (no `virtual_address_space_adjustments`), as the execution book has it. What goes
//! through on Solana today, where each account is a region of its own, goes through here and leaves the same
//! (`SolanaLift.Layout.instructions_today_are_the_older_ones`, which names what it leaves out); a program that reads
//! past an account's data goes through here alone (`the_layouts_differ`).

use std::collections::{BTreeMap, BTreeSet};
use std::sync::{Arc, OnceLock};

use curve25519_dalek::edwards::CompressedEdwardsY;
use sha2::{Digest, Sha256};

use super::address::{self, Roots};
use super::syscall_number::{CREATE_PROGRAM_ADDRESS, GET_RENT_SYSVAR, GET_SYSVAR, TRY_FIND_PROGRAM_ADDRESS};
use super::{
    SYSVAR_RENT_ID, SBPF_MM_HEAP_START, SBPF_MM_INPUT_START, SBPF_MM_STACK_START, SbpfLayout, SbpfShardInput, SbpfZkError,
};
use crate::ts12;
use dsig_solana_wire::crossing::{SYSTEM_UNITS, System, may_own, strict_elf};

/// `sol_invoke_signed_c`.
pub const INVOKE_SIGNED_C: u32 = 0xa22b_9c85;
/// `sol_invoke_signed_rust`.
pub const INVOKE_SIGNED_RUST: u32 = 0xd744_9092;

/// `"SBPFCALL"`, Lean `domCalls`.
pub const DOM_SBPF_CALLS: u64 = 0x5342_5046_4341_4C4C;

pub type Key = [u8; 32];
pub use dsig_solana_wire::claim_run::{RENT, Rent};
type Chunk = (u64, Vec<u8>);

/// The caller at a syscall whose record the run does not have.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CallSite {
    pub number: u32,
    pub args: [u64; 5],
    pub spent: u64,
    /// The stack, heap and input as aligned words, absent words being zero.
    pub ram: BTreeMap<u64, u64>,
}

/// One syscall the execution book does not compute (Lean `CallRecord`). No chunk is empty.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SbpfCallRecord {
    pub number: u32,
    pub args: [u64; 5],
    /// Units consumed when the syscall starts, the call instruction's own included.
    pub spent: u64,
    /// Units charged beyond that one.
    pub units: u64,
    pub reads: Vec<Chunk>,
    pub writes: Vec<Chunk>,
    pub r0: u64,
}

impl SbpfCallRecord {
    /// Lean `CallRecord.cells`.
    pub fn cells(&self) -> Vec<[u64; 2]> {
        let a = &self.args;
        let mut out =
            vec![[u64::from(self.number), self.spent], [self.units, a[0]], [a[1], a[2]], [a[3], a[4]]];
        for (role, chunks) in [(1u64, &self.reads), (2, &self.writes)] {
            for (va, bytes) in chunks {
                out.push([*va, bytes.len() as u64 + (role << 62)]);
                out.extend(bytes.chunks(16).map(|c| {
                    let mut b = [0u8; 16];
                    b[..c.len()].copy_from_slice(c);
                    [u64_at(&b, 0), u64_at(&b, 8)]
                }));
            }
        }
        out.push([self.r0, 0]);
        out
    }
}

/// Lean `tapeCells`.
pub fn tape_cells(tape: &[SbpfCallRecord]) -> Vec<[u64; 2]> {
    tape.iter().flat_map(SbpfCallRecord::cells).chain([[0, 0]]).collect()
}

/// Lean `transcript` with the sponge of the book: the statement word of a run's records.
pub fn calls_digest(tape: &[SbpfCallRecord]) -> [u64; 4] {
    let cells = tape_cells(tape);
    let h = cells.iter().enumerate().fold([DOM_SBPF_CALLS, 0, 0, 0], |h, (i, c)| {
        ts12([h[0], h[1], h[2], h[3], c[0], c[1], i as u64, 1])
    });
    ts12([h[0], h[1], h[2], h[3], cells.len() as u64, DOM_SBPF_CALLS, 0, 0])
}

// =================================================================================================
// The runtime's accounts and instructions (`Svm.Spec.Runtime`)
// =================================================================================================

/// Why an invocation is refused.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CpiError {
    /// An access outside the slices the record read.
    OutsideRecord,
    /// An unmapped, misaligned or misplaced pointer.
    Pointer(&'static str),
    /// A pointer of an `AccountInfo` is not the one the loader serialized.
    AccountInfoPointer(&'static str),
    PrivilegeEscalation,
    MissingAccount,
    /// A rule about who may change an account.
    AccountRule(&'static str),
    UnbalancedInstruction,
    Reentrancy,
    CallDepth,
    TraceLength,
    UnauthorizedProgram,
    Limit(&'static str),
    OutOfUnits,
    /// The callee was not shown to do what the caller's record needs.
    Callee(&'static str),
    /// The record is not what the syscall does.
    Record(&'static str),
    /// A proof's statement is not the one the accounts and records make.
    Statement(&'static str),
}

type Res<T> = Result<T, CpiError>;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Account {
    pub lamports: u64,
    pub data: Vec<u8>,
    pub owner: Key,
    pub executable: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct InstrAccount {
    pub index: usize,
    pub writable: bool,
    pub signer: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Instr {
    pub program: usize,
    pub accounts: Vec<InstrAccount>,
    pub data: Vec<u8>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Frame {
    pub instr: Instr,
    pub start_lamports: u128,
}

/// The accounts of a transaction and its instruction stack, outermost first.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Txn {
    pub keys: Vec<Key>,
    pub accounts: Vec<Account>,
    pub stack: Vec<Frame>,
    /// Instructions started so far.
    pub trace: usize,
    /// Net growth of account data so far.
    pub resize: i64,
    /// On an instance, for each account whether its address came down from the layer above, so that an account may be made or given to a program there (Lean
    /// `AccountHomes.Homed`). `None` on Solana, where every address begins.
    pub came: Option<Came>,
}

/// Which addresses of a transaction on an instance came down from the layer above, and which are programs that were deployed on the instance itself.
///
/// A program that is above too may have made its account at an address there, so it gets one here only where the address came down. A program that is here alone has made none above: it gets
/// one only where the address did **not** come down, and since nothing leaves without the number that it came under, no account of such a program ever leaves (Lean
/// `AccountHomes.one_account_an_address`, whose premise is that the programs which make accounts below do not move).
///
/// L1 does not know what was deployed here, so a message that its queue orders may give an address that came down to such a program all the same. The bridge does not take that account ([`rule`]).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Came {
    /// For each account of the transaction.
    pub down: Vec<bool>,
    /// The addresses of all programs that were deployed here, whether the transaction names them or not.
    pub native: Arc<BTreeSet<Key>>,
}

impl From<Vec<bool>> for Came {
    fn from(down: Vec<bool>) -> Self {
        Came { down, native: Arc::default() }
    }
}

const MAX_STACK: usize = 5;
const MAX_TRACE: usize = 64;
const MAX_DATA: usize = 10 << 20;
const MAX_RESIZE: i64 = 20 << 20;
/// Growth of an account's data one instruction may make.
const MAX_INCREASE: usize = 10_240;

impl Txn {
    fn sum(&self, instr: &Instr) -> u128 {
        let mut seen = Vec::new();
        for a in &instr.accounts {
            if !seen.contains(&a.index) {
                seen.push(a.index);
            }
        }
        seen.iter().filter_map(|&i| self.accounts.get(i)).map(|a| u128::from(a.lamports)).sum()
    }

    /// `TxnCtx.push`, with the instruction counted in the trace first.
    pub fn push(&mut self, instr: &Instr) -> Res<()> {
        self.trace += 1;
        if instr.program >= self.keys.len() {
            return Err(CpiError::MissingAccount);
        }
        if let Some(top) = self.stack.last() {
            if top.instr.program != instr.program && self.stack.iter().any(|f| f.instr.program == instr.program) {
                return Err(CpiError::Reentrancy);
            }
            if self.sum(&top.instr) != top.start_lamports {
                return Err(CpiError::UnbalancedInstruction);
            }
        }
        if self.trace > MAX_TRACE {
            return Err(CpiError::TraceLength);
        }
        if self.stack.len() >= MAX_STACK {
            return Err(CpiError::CallDepth);
        }
        let start_lamports = self.sum(instr);
        self.stack.push(Frame { instr: instr.clone(), start_lamports });
        Ok(())
    }

    /// `TxnCtx.pop` of an instruction that succeeded.
    pub fn pop(&mut self) -> Res<()> {
        let top = self.stack.pop().ok_or(CpiError::CallDepth)?;
        if self.sum(&top.instr) != top.start_lamports {
            return Err(CpiError::UnbalancedInstruction);
        }
        Ok(())
    }

    fn at(&self, instr: &Instr, i: usize) -> Res<(InstrAccount, &Account)> {
        let ia = *instr.accounts.get(i).ok_or(CpiError::MissingAccount)?;
        Ok((ia, self.accounts.get(ia.index).ok_or(CpiError::MissingAccount)?))
    }

    /// Whether an account may be made at the address, or the address may leave.
    fn here(&self, a: InstrAccount) -> bool {
        self.came.as_ref().is_none_or(|c| c.down[a.index])
    }

    /// Whether data may be allotted at the address: where it came down, or on an instance with programs of its own, one of which is to have it when the transaction ends
    /// (`evidence::walk`).
    fn may_allot(&self, a: InstrAccount) -> bool {
        self.here(a) || self.came.as_ref().is_some_and(|c| !c.native.is_empty())
    }

    /// Whether the program at `owner` was deployed on this instance.
    fn is_native(&self, owner: &Key) -> bool {
        self.came.as_ref().is_some_and(|c| c.native.contains(owner))
    }

    /// Whether the account may be given to `owner`.
    fn may_give(&self, a: InstrAccount, owner: &Key) -> bool {
        match &self.came {
            None => true,
            // What only the bridge has, it takes itself.
            Some(c) => *owner != BRIDGE_PROGRAM && may_own(owner) && c.down[a.index] != self.is_native(owner),
        }
    }

    /// Whether account `i` is an address that lives above for all that is known here: nothing but lamports is at it, it did not come down, and it is derived, so that a program may have made its
    /// account there. No program is told that nothing is there (Lean `AccountHomes.Step.run`, `there`). An address of the curve is a wallet's.
    fn lives_above(&self, i: usize) -> bool {
        let a = &self.accounts[i];
        self.came.as_ref().is_some_and(|c| !c.down[i]) && a.owner == SYSTEM_PROGRAM && a.data.is_empty() && !on_curve(&self.keys[i])
    }

    fn owned(&self, instr: &Instr, a: &Account) -> bool {
        self.keys.get(instr.program) == Some(&a.owner)
    }

    fn may_change_data(&self, instr: &Instr, i: usize) -> Res<()> {
        let (ia, a) = self.at(instr, i)?;
        if !ia.writable {
            return Err(CpiError::AccountRule("read-only data modified"));
        }
        if !self.owned(instr, a) {
            return Err(CpiError::AccountRule("data of another program's account modified"));
        }
        Ok(())
    }

    fn set_lamports(&mut self, instr: &Instr, i: usize, lamports: u64) -> Res<()> {
        let (ia, a) = self.at(instr, i)?;
        if !self.owned(instr, a) && lamports < a.lamports {
            return Err(CpiError::AccountRule("another program's lamports spent"));
        }
        if !ia.writable {
            return Err(CpiError::AccountRule("read-only lamports changed"));
        }
        self.accounts[ia.index].lamports = lamports;
        Ok(())
    }

    fn may_resize(&self, instr: &Instr, i: usize, len: usize) -> Res<()> {
        let (_, a) = self.at(instr, i)?;
        if len > MAX_DATA || self.resize + (len as i64 - a.data.len() as i64) > MAX_RESIZE {
            return Err(CpiError::Limit("account data"));
        }
        self.may_change_data(instr, i)
    }

    /// The bytes the instruction leaves in an account: written if it may, and otherwise the ones there.
    fn put_data(&mut self, instr: &Instr, i: usize, data: Vec<u8>) -> Res<()> {
        let (ia, a) = self.at(instr, i)?;
        match self.may_resize(instr, i, data.len()) {
            Ok(()) => {
                self.resize += data.len() as i64 - a.data.len() as i64;
                self.accounts[ia.index].data = data;
                Ok(())
            }
            Err(_) if a.data == data => Ok(()),
            Err(e) => Err(e),
        }
    }

    fn put_owner(&mut self, instr: &Instr, i: usize, owner: Key) -> Res<()> {
        let (ia, a) = self.at(instr, i)?;
        if a.owner == owner {
            return Ok(());
        }
        if !self.owned(instr, a) || !ia.writable || a.data.iter().any(|&b| b != 0) {
            return Err(CpiError::AccountRule("owner changed"));
        }
        self.accounts[ia.index].owner = owner;
        Ok(())
    }
}

// =================================================================================================
// The input buffer (`Svm.Spec.Runtime.{Serialize,Deserialize}`, ABI v1, one region)
// =================================================================================================

/// Where an instruction account lies in the input.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AccountPlace {
    pub key: u64,
    pub owner: u64,
    pub lamports: u64,
    pub data: u64,
    pub len: usize,
}

/// An instruction as its program sees it. `offsets[i]` places position `i`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Serialized {
    pub buffer: Vec<u8>,
    pub places: Vec<AccountPlace>,
    first: Vec<bool>,
}

pub fn serialize(txn: &Txn, instr: &Instr) -> Res<Serialized> {
    let mut b = (instr.accounts.len() as u64).to_le_bytes().to_vec();
    let mut places: Vec<AccountPlace> = Vec::new();
    let mut first = Vec::new();
    for (i, ia) in instr.accounts.iter().enumerate() {
        if let Some(j) = instr.accounts[..i].iter().position(|e| e.index & 255 == ia.index & 255) {
            b.extend_from_slice(&[j as u8, 0, 0, 0, 0, 0, 0, 0]);
            places.push(places[j]);
            first.push(false);
            continue;
        }
        let (a, k) = (&txn.accounts[ia.index], &txn.keys[ia.index]);
        let base = SBPF_MM_INPUT_START + b.len() as u64;
        b.extend_from_slice(&[0xff, ia.signer as u8, ia.writable as u8, a.executable as u8, 0, 0, 0, 0]);
        b.extend_from_slice(k);
        b.extend_from_slice(&a.owner);
        b.extend_from_slice(&a.lamports.to_le_bytes());
        b.extend_from_slice(&(a.data.len() as u64).to_le_bytes());
        b.extend_from_slice(&a.data);
        b.resize(b.len() + MAX_INCREASE + a.data.len().next_multiple_of(8) - a.data.len(), 0);
        b.extend_from_slice(&u64::MAX.to_le_bytes());
        places.push(AccountPlace {
            key: base + 8,
            owner: base + 40,
            lamports: base + 72,
            data: base + 88,
            len: a.data.len(),
        });
        first.push(true);
    }
    b.extend_from_slice(&(instr.data.len() as u64).to_le_bytes());
    b.extend_from_slice(&instr.data);
    b.extend_from_slice(txn.keys.get(instr.program).ok_or(CpiError::MissingAccount)?);
    Ok(Serialized { buffer: b, places, first })
}

/// Write back what a program that returned `0` left in its input.
pub fn deserialize(txn: &mut Txn, instr: &Instr, sr: &Serialized, buffer: &[u8]) -> Res<()> {
    let at = |va: u64| (va - SBPF_MM_INPUT_START) as usize;
    for i in 0..instr.accounts.len() {
        if !sr.first[i] {
            continue;
        }
        let p = sr.places[i];
        let lamports = u64_at(buffer, at(p.lamports));
        if lamports != txn.at(instr, i)?.1.lamports {
            txn.set_lamports(instr, i, lamports)?;
        }
        let len = u64_at(buffer, at(p.data) - 8) as usize;
        if len > MAX_DATA || len > p.len + MAX_INCREASE {
            return Err(CpiError::Limit("account data"));
        }
        let data = buffer.get(at(p.data)..at(p.data) + len).ok_or(CpiError::Pointer("account data"))?.to_vec();
        txn.put_data(instr, i, data)?;
        txn.put_owner(instr, i, buffer[at(p.owner)..at(p.owner) + 32].try_into().expect("32 bytes"))?;
    }
    Ok(())
}

// =================================================================================================
// The caller's memory
// =================================================================================================

fn u64_at(b: &[u8], off: usize) -> u64 {
    u64::from_le_bytes(b[off..off + 8].try_into().expect("8 bytes"))
}

/// The caller's memory during one invocation: the slices read, and the bytes over them as the syscall
/// changes them.
struct Mem<'a> {
    /// The caller's memory, when there is one: a slice not seen yet is read from it.
    whole: Option<&'a dyn Fn(u64, u64) -> Option<Vec<u8>>>,
    /// The slices read, as the syscall found them.
    reads: Vec<Chunk>,
    /// The same slices as they are now.
    now: Vec<Vec<u8>>,
    writes: Vec<Chunk>,
}

impl Mem<'_> {
    /// The slice `[va, va + n)`: which read holds it, and where in it.
    fn find(&mut self, va: u64, n: u64) -> Res<(usize, usize)> {
        let hit = |(at, b): &Chunk| *at <= va && va.checked_add(n).is_some_and(|e| e <= at + b.len() as u64);
        if let Some(k) = self.reads.iter().position(hit) {
            return Ok((k, (va - self.reads[k].0) as usize));
        }
        let whole = self.whole.ok_or(CpiError::OutsideRecord)?;
        let found = whole(va, n).ok_or(CpiError::Pointer("unmapped"))?;
        // Bytes an earlier write changed are not what the caller had.
        if self.writes.iter().any(|(at, b)| *at < va + n && va < at + b.len() as u64) {
            return Err(CpiError::Record("a slice first read after a write to it"));
        }
        self.now.push(found.clone());
        self.reads.push((va, found));
        Ok((self.reads.len() - 1, 0))
    }

    fn aligned(va: u64, align: u64) -> Res<()> {
        if va % align != 0 {
            return Err(CpiError::Pointer("misaligned"));
        }
        Ok(())
    }

    fn read(&mut self, va: u64, n: u64, align: u64) -> Res<Vec<u8>> {
        if n == 0 {
            return Ok(Vec::new());
        }
        Self::aligned(va, align)?;
        let (k, o) = self.find(va, n)?;
        Ok(self.now[k][o..o + n as usize].to_vec())
    }

    fn read_u64(&mut self, va: u64, align: u64) -> Res<u64> {
        Ok(u64_at(&self.read(va, 8, align)?, 0))
    }

    fn read_key(&mut self, va: u64) -> Res<Key> {
        Ok(self.read(va, 32, 1)?.try_into().expect("32 bytes"))
    }

    /// The slice must be writable: on the stack, the heap or the input.
    fn writable(&mut self, va: u64, n: u64, align: u64) -> Res<()> {
        if n == 0 {
            return Ok(());
        }
        if va < SBPF_MM_STACK_START {
            return Err(CpiError::Pointer("read-only"));
        }
        Self::aligned(va, align)?;
        self.find(va, n).map(|_| ())
    }

    fn write(&mut self, va: u64, bytes: &[u8]) -> Res<()> {
        if bytes.is_empty() {
            return Ok(());
        }
        self.writable(va, bytes.len() as u64, 1)?;
        for (at, now) in self.reads.iter().map(|r| r.0).zip(&mut self.now) {
            let end = at + now.len() as u64;
            for (i, &b) in bytes.iter().enumerate() {
                let a = va + i as u64;
                if at <= a && a < end {
                    now[(a - at) as usize] = b;
                }
            }
        }
        self.writes.push((va, bytes.to_vec()));
        Ok(())
    }
}

// =================================================================================================
// The syscall (`Svm.Sys.invokeSignedCore`)
// =================================================================================================

/// `11111111111111111111111111111111`.
pub const SYSTEM_PROGRAM: Key = [0; 32];

/// The programs an invocation may not name: loaders (the upgradeable loader for some instructions only)
/// and precompiles.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Reserved {
    pub refused: Vec<Key>,
    pub upgradeable_loader: Key,
    /// On an instance, the programs that were deployed on it.
    pub native: Arc<BTreeSet<Key>>,
}

impl Reserved {
    /// `Svm.Sys.authorizedProgram`: the native loader, the two older BPF loaders and the ed25519, secp256k1
    /// and secp256r1 precompiles.
    pub fn runtime() -> Self {
        Self { refused: RESERVED.to_vec(), upgradeable_loader: UPGRADEABLE_LOADER, native: Arc::default() }
    }
}

/// `Svm.Pubkey.{nativeLoader, bpfLoader, bpfLoaderDeprecated}` and `Svm.precompiles`.
const RESERVED: [Key; 6] = [
    [
        0x05, 0x87, 0x84, 0xbf, 0x14, 0x8b, 0xa4, 0x28, 0x2f, 0xb0, 0x12, 0x57, 0x48, 0x88, 0xa9, 0xf1,
        0x53, 0xa0, 0x7d, 0xad, 0xf7, 0x65, 0xc0, 0x45, 0x5c, 0x9a, 0x97, 0x03, 0x80, 0x00, 0x00, 0x00,
    ],
    [
        0x02, 0xa8, 0xf6, 0x91, 0x4e, 0x88, 0xa1, 0x6e, 0x39, 0x5a, 0xe1, 0x28, 0x94, 0x8f, 0xfa, 0x69,
        0x56, 0x93, 0x37, 0x68, 0x18, 0xdd, 0x47, 0x43, 0x52, 0x21, 0xf3, 0xc6, 0x00, 0x00, 0x00, 0x00,
    ],
    [
        0x02, 0xa8, 0xf6, 0x91, 0x4e, 0x88, 0xa1, 0x6b, 0xbd, 0x23, 0x95, 0x85, 0x5f, 0x64, 0x04, 0xd9,
        0xb4, 0xf4, 0x56, 0xb7, 0x82, 0x1b, 0xb0, 0x14, 0x57, 0x49, 0x42, 0x8c, 0x00, 0x00, 0x00, 0x00,
    ],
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
/// `Svm.Pubkey.bpfLoaderUpgradeable`.
const UPGRADEABLE_LOADER: Key = [
    0x02, 0xa8, 0xf6, 0x91, 0x4e, 0x88, 0xa1, 0xb0, 0xe2, 0x10, 0x15, 0x3e, 0xf7, 0x63, 0xae, 0x2b,
    0x00, 0xc2, 0xb9, 0x3d, 0x16, 0xc1, 0x24, 0xd2, 0xc0, 0x53, 0x7a, 0x10, 0x04, 0x80, 0x00, 0x00,
];

/// What an executed callee did: the transaction with the instruction popped, and the units it used.
pub type Outcome = (Txn, u64);
/// The callee: the transaction with the instruction pushed, the instruction and the units there are.
pub type Callee<'a> = dyn FnMut(&Txn, &Instr, u64) -> Res<Outcome> + 'a;

/// A caller at an invocation.
pub struct Caller<'a> {
    pub txn: &'a Txn,
    pub instr: &'a Instr,
    pub input: &'a Serialized,
    pub reserved: &'a Reserved,
    /// Units left after the call instruction's own.
    pub units: u64,
}

struct Seen {
    pos: usize,
    writable: bool,
    /// Address of the length field of the `AccountInfo`.
    len: u64,
}

fn charge(left: &mut u64, n: u64) -> Res<()> {
    *left = left.checked_sub(n).ok_or(CpiError::OutOfUnits)?;
    Ok(())
}

/// The program address of `seeds`, `None` for a curve point or too many seeds.
pub fn derive_address(seeds: &[Vec<u8>], program: &Key) -> Option<Key> {
    let mut h = Sha256::new();
    seeds.iter().for_each(|s| h.update(s));
    h.update(program);
    h.update(b"ProgramDerivedAddress");
    let k: Key = h.finalize().into();
    (seeds.len() <= 16 && !on_curve(&k)).then_some(k)
}

/// Whether an address is a point of the curve of Ed25519, as a wallet's is and no derived one.
pub fn on_curve(k: &Key) -> bool {
    CompressedEdwardsY(*k).decompress().is_some()
}

struct RawInstr {
    program: Key,
    metas: Vec<(Key, bool, bool)>,
    data: Vec<u8>,
}

fn translate_instruction(c: bool, mem: &mut Mem<'_>, va: u64, left: &mut u64) -> Res<RawInstr> {
    let h = mem.read(va, if c { 40 } else { 80 }, 8)?;
    let w = |i: usize| u64_at(&h, 8 * i);
    let (program, metas, data) = if c {
        (mem.read_key(w(0))?, (w(1), w(2)), (w(3), w(4)))
    } else {
        (h[48..80].try_into().expect("32 bytes"), (w(0), w(2)), (w(3), w(5)))
    };
    let (size, align) = if c { (16, 8) } else { (34, 1) };
    if metas.1 > 255 || data.1 > 10 * 1024 {
        return Err(CpiError::Limit("instruction"));
    }
    charge(left, data.1 / 250 + metas.1 * 34 / 250)?;
    let raw = mem.read(metas.0, metas.1 * size, align)?;
    let mut out = Vec::new();
    for m in raw.chunks(size as usize) {
        let (signer, writable) = if c { (m[9], m[8]) } else { (m[32], m[33]) };
        if signer > 1 || writable > 1 {
            return Err(CpiError::Limit("flags of an account meta"));
        }
        let key = if c { mem.read_key(u64_at(m, 0))? } else { m[..32].try_into().expect("32 bytes") };
        out.push((key, writable == 1, signer == 1));
    }
    let data = mem.read(data.0, data.1, 1)?;
    Ok(RawInstr { program, metas: out, data })
}

fn slice_descs(mem: &mut Mem<'_>, va: u64, n: u64, max: u64) -> Res<Vec<(u64, u64)>> {
    if n > max {
        return Err(CpiError::Limit("signer seeds"));
    }
    Ok(mem.read(va, 16 * n, 8)?.chunks(16).map(|d| (u64_at(d, 0), u64_at(d, 8))).collect())
}

fn translate_signers(mem: &mut Mem<'_>, va: u64, n: u64, program: &Key) -> Res<Vec<Key>> {
    let mut out = Vec::new();
    for (at, len) in slice_descs(mem, va, n, 16)? {
        let mut seeds = Vec::new();
        for (p, k) in slice_descs(mem, at, len, 16)? {
            if k > 32 {
                return Err(CpiError::Limit("signer seeds"));
            }
            seeds.push(mem.read(p, k, 1)?);
        }
        out.push(derive_address(&seeds, program).ok_or(CpiError::Limit("signer seeds"))?);
    }
    Ok(out)
}

/// `Svm.prepareInstruction`: the instruction the caller asks for, with no more than its own privileges.
fn prepare(caller: &Caller<'_>, ci: &RawInstr, signers: &[Key]) -> Res<(Instr, Vec<usize>)> {
    let find = |k: &Key| caller.txn.keys.iter().position(|x| x == k).ok_or(CpiError::MissingAccount);
    let idx: Vec<usize> = ci.metas.iter().map(|m| find(&m.0)).collect::<Res<_>>()?;
    let program = find(&ci.program)?;
    let mut accounts = Vec::new();
    let mut in_caller = Vec::new();
    for &i in &idx {
        let any = |f: fn(&(Key, bool, bool)) -> bool| ci.metas.iter().zip(&idx).any(|(m, &j)| j == i && f(m));
        let (writable, signer) = (any(|m| m.1), any(|m| m.2));
        let pos = caller.instr.accounts.iter().position(|a| a.index == i).ok_or(CpiError::MissingAccount)?;
        let have = caller.instr.accounts[pos];
        if writable && !have.writable || signer && !have.signer && !signers.contains(&caller.txn.keys[i]) {
            return Err(CpiError::PrivilegeEscalation);
        }
        accounts.push(InstrAccount { index: i, writable, signer });
        in_caller.push(pos);
    }
    if !caller.instr.accounts.iter().any(|a| a.index == program) {
        return Err(CpiError::MissingAccount);
    }
    Ok((Instr { program, accounts, data: ci.data.clone() }, in_caller))
}

/// Check that account info `j` points at the caller's copy of its account.
fn translate_account(
    c: bool, mem: &mut Mem<'_>, info: u64, raw: &[u8], place: &AccountPlace, left: &mut u64,
) -> Res<(u64, u64)> {
    let same = |a: u64, b: u64, what| if a == b { Ok(()) } else { Err(CpiError::AccountInfoPointer(what)) };
    let w = |i: usize| u64_at(raw, 8 * i);
    let owner = if c { w(4) } else { w(3) };
    same(w(0), place.key, "key")?;
    same(owner, place.owner, "owner")?;
    let cell = |rc: u64| rc.wrapping_add(24);
    let outside = |va: u64| if va < SBPF_MM_INPUT_START { Ok(()) } else { Err(CpiError::Pointer("in the input")) };
    let lamports = if c {
        w(1)
    } else {
        let v = mem.read_u64(cell(w(1)), 8)?;
        outside(cell(w(1)))?;
        v
    };
    same(lamports, place.lamports, "lamports")?;
    mem.writable(lamports, 8, 8)?;
    mem.writable(owner, 32, 1)?;
    let (data, len) = if c {
        (w(3), info + 16)
    } else {
        outside(cell(w(2)))?;
        (u64_at(&mem.read(cell(w(2)), 16, 8)?, 0), cell(w(2)).saturating_add(8))
    };
    same(data, place.data, "data")?;
    outside(len)?;
    mem.writable(len, 8, 1)?;
    let claimed = mem.read_u64(len, 1)?;
    if claimed as usize > place.len + MAX_INCREASE {
        return Err(CpiError::Limit("account data"));
    }
    mem.writable(data, claimed, 1)?;
    charge(left, claimed / 250)?;
    Ok((len, claimed))
}

fn invoke(c: bool, caller: &Caller<'_>, args: [u64; 5], mem: &mut Mem<'_>, callee: &mut Callee<'_>) -> Res<Outcome> {
    let [instr_va, infos_va, infos, seeds_va, seeds] = args;
    let mut left = caller.units;
    let mut txn = caller.txn.clone();
    charge(&mut left, 946)?;
    let ci = translate_instruction(c, mem, instr_va, &mut left)?;
    let program = txn.keys[caller.instr.program];
    let signers = translate_signers(mem, seeds_va, seeds, &program)?;
    let tag = ci.data.first().copied();
    if caller.reserved.refused.contains(&ci.program)
        || ci.program == caller.reserved.upgradeable_loader && !matches!(tag, Some(3 | 4 | 5 | 7))
    {
        return Err(CpiError::UnauthorizedProgram);
    }
    let (instr, in_caller) = prepare(caller, &ci, &signers)?;
    let size: u64 = if c { 56 } else { 48 };
    if infos > 255 {
        return Err(CpiError::Limit("account infos"));
    }
    if infos_va.saturating_add(infos * size) >= SBPF_MM_INPUT_START {
        return Err(CpiError::Pointer("in the input"));
    }
    charge(&mut left, infos * 80 / 250)?;
    let raw = mem.read(infos_va, infos * size, 8)?;
    let raw: Vec<&[u8]> = raw.chunks(size as usize).collect();
    let keys: Vec<Key> = raw.iter().map(|r| mem.read_key(u64_at(r, 0))).collect::<Res<_>>()?;
    // The caller's copy of each distinct account that is not executable.
    let mut seen: Vec<(Seen, u64)> = Vec::new();
    for (i, a) in instr.accounts.iter().enumerate() {
        if instr.accounts[..i].iter().any(|e| e.index == a.index) {
            continue;
        }
        let acct = &txn.accounts[a.index];
        if acct.executable {
            charge(&mut left, acct.data.len() as u64 / 250)?;
            continue;
        }
        let j = keys.iter().position(|k| *k == txn.keys[a.index]).ok_or(CpiError::MissingAccount)?;
        let place = &caller.input.places[in_caller[i]];
        let (len, claimed) = translate_account(c, mem, infos_va + j as u64 * size, raw[j], place, &mut left)?;
        seen.push((Seen { pos: in_caller[i], writable: a.writable, len }, claimed));
    }
    // What the caller changed, under its own rights.
    for (s, claimed) in &seen {
        let p = caller.input.places[s.pos];
        let lamports = mem.read_u64(p.lamports, 1)?;
        if txn.at(caller.instr, s.pos)?.1.lamports != lamports {
            txn.set_lamports(caller.instr, s.pos, lamports)?;
        }
        let data = mem.read(p.data, *claimed, 1)?;
        txn.put_data(caller.instr, s.pos, data)?;
        let owner = mem.read_key(p.owner)?;
        txn.put_owner(caller.instr, s.pos, owner)?;
    }
    txn.push(&instr)?;
    let (after, used) = callee(&txn, &instr, left)?;
    charge(&mut left, used)?;
    let mut txn = after;
    txn.pop()?;
    // What the callee changed.
    for (s, claimed) in seen.iter().filter(|(s, _)| s.writable) {
        let p = caller.input.places[s.pos];
        let a = txn.at(caller.instr, s.pos)?.1.clone();
        mem.write(p.lamports, &a.lamports.to_le_bytes())?;
        mem.write(p.owner, &a.owner)?;
        let post = a.data.len() as u64;
        if a.data.len() > p.len + MAX_INCREASE {
            return Err(CpiError::Limit("account data"));
        }
        if mem.read_u64(s.len, 1)? != post {
            if post < *claimed {
                mem.write(p.data + post, &vec![0; (*claimed - post) as usize])?;
            }
            mem.writable(p.data, post, 1)?;
            mem.write(s.len, &post.to_le_bytes())?;
            mem.write(p.data - 8, &post.to_le_bytes())?;
        }
        mem.write(p.data, &a.data)?;
    }
    Ok((txn, caller.units - left))
}

/// The slices of the caller's memory an invocation reads and writes, from the whole memory.
pub fn record(
    caller: &Caller<'_>, site: &CallSite, layout: &SbpfLayout, rodata: &[u8], callee: &mut Callee<'_>,
) -> Res<(SbpfCallRecord, Txn)> {
    let c = is_c(site.number)?;
    let whole = |va: u64, n: u64| guest_slice(layout, rodata, &site.ram, va, n);
    let mut mem = Mem { whole: Some(&whole), reads: Vec::new(), now: Vec::new(), writes: Vec::new() };
    let (txn, units) = invoke(c, caller, site.args, &mut mem, callee)?;
    let (reads, writes) = (mem.reads, mem.writes);
    let record = SbpfCallRecord { number: site.number, args: site.args, spent: site.spent, units, reads, writes, r0: 0 };
    Ok((record, txn))
}

/// The accounts after the invocation a record describes, when it is one the runtime makes with this callee.
pub fn join(caller: &Caller<'_>, r: &SbpfCallRecord, callee: &mut Callee<'_>) -> Res<Txn> {
    let c = is_c(r.number)?;
    if r.reads.iter().chain(&r.writes).any(|(va, b)| b.is_empty() || va.checked_add(b.len() as u64).is_none()) {
        return Err(CpiError::Record("chunk"));
    }
    let now = r.reads.iter().map(|x| x.1.clone()).collect();
    let mut mem = Mem { whole: None, reads: r.reads.clone(), now, writes: Vec::new() };
    let (txn, units) = invoke(c, caller, r.args, &mut mem, callee)?;
    if units != r.units {
        return Err(CpiError::Record("units"));
    }
    if r.r0 != 0 {
        return Err(CpiError::Record("r0"));
    }
    if mem.writes != r.writes {
        return Err(CpiError::Record("writes"));
    }
    Ok(txn)
}

/// `sol_get_rent_sysvar` and `sol_get_sysvar`, which a record answers too (Lean `SbpfSysvarRecord.asksSysvar`).
pub fn asks_sysvar(number: u32) -> bool {
    matches!(number, GET_RENT_SYSVAR | GET_SYSVAR)
}

/// `sol_create_program_address` and `sol_try_find_program_address`, which a record answers (Lean `SbpfSysvarRecord.asksAddress`).
pub fn asks_address(number: u32) -> bool {
    matches!(number, CREATE_PROGRAM_ADDRESS | TRY_FIND_PROGRAM_ADDRESS)
}

/// Whether a run has a record of a call of this number (Lean `isRecorded`).
pub fn is_recorded(number: u32) -> bool {
    matches!(number, INVOKE_SIGNED_C | INVOKE_SIGNED_RUST) || asks_sysvar(number) || asks_address(number)
}

/// Whether the record is what the runtime does when it is asked for the rent, which is `rent` (Lean `SbpfSysvarRecord.AnswersRent`). There is no such record of a
/// question about another sysvar, or for more than the rent has.
fn answers_rent(r: &SbpfCallRecord, rent: &Rent) -> bool {
    let [a, b, from, n, _] = r.args;
    let (units, reads, writes) = if r.number == GET_RENT_SYSVAR {
        if a % 8 != 0 {
            return false;
        }
        (124, vec![], (a, [&rent[..], &[0; 7]].concat()))
    } else {
        let part = from.checked_add(n).filter(|_| n != 0).and_then(|end| rent.get(from as usize..usize::try_from(end).ok()?));
        let Some(part) = part else { return false };
        (100 + super::syscalls::mem_op_cost(n), vec![(a, SYSVAR_RENT_ID.to_vec())], (b, part.to_vec()))
    };
    (r.units, r.r0) == (units, 0) && r.reads == reads && r.writes == [writes]
}

fn is_c(number: u32) -> Res<bool> {
    match number {
        INVOKE_SIGNED_C => Ok(true),
        INVOKE_SIGNED_RUST => Ok(false),
        _ => Err(CpiError::Record("not an invocation")),
    }
}

/// Lean `readSlice`: the bytes at `va`, all in one region.
pub(super) fn guest_slice(l: &SbpfLayout, ro: &[u8], ram: &BTreeMap<u64, u64>, va: u64, n: u64) -> Option<Vec<u8>> {
    let within = |base: u64, len: u64| va >= base && (va - base).checked_add(n).is_some_and(|e| e <= len);
    let stack = if l.gaps {
        va >= SBPF_MM_STACK_START && {
            let off = va - SBPF_MM_STACK_START;
            off / 4096 % 2 == 0 && off % 4096 + n <= 4096 && off / 8192 * 4096 + off % 4096 + n <= l.stack_len
        }
    } else {
        within(SBPF_MM_STACK_START, l.stack_len)
    };
    if stack || within(SBPF_MM_HEAP_START, l.heap_len) || within(SBPF_MM_INPUT_START, l.input_len) {
        return Some((va..va + n).map(|a| (ram.get(&(a & !7)).copied().unwrap_or(0) >> (8 * (a & 7))) as u8).collect());
    }
    let off = va.checked_sub(l.ro_vaddr)? as usize;
    ro.get(off..off.checked_add(n as usize)?).map(<[u8]>::to_vec)
}

// =================================================================================================
// Programs run by the execution book
// =================================================================================================

/// A deployed program of the execution book.
#[derive(Clone, Debug)]
pub struct Program {
    pub(crate) version: super::SbpfVersion,
    pub(crate) code: Vec<u64>,
    pub(crate) entry: usize,
    pub(crate) rodata: Vec<u8>,
    pub(crate) text_vaddr: u64,
    /// Deployed on the instance that runs it, and named by an account of its ledger and not by the chain.
    native: bool,
    image: OnceLock<Arc<super::SparseProgramImage>>,
}

impl Program {
    /// Input to the ledger's program commitment. The cached image remains immutable.
    pub fn code(&self) -> &[u64] { &self.code }
    pub fn rodata(&self) -> &[u8] { &self.rodata }
    pub fn entry(&self) -> usize { self.entry }
    pub fn version(&self) -> super::SbpfVersion { self.version }
    /// Virtual address of `.text`, from which `callx` computes 8-byte slot indices.
    pub fn text_vaddr(&self) -> u64 { self.text_vaddr }

    pub fn new(version: super::SbpfVersion, code: Vec<u64>, entry: usize, rodata: Vec<u8>) -> Self {
        Self {
            version,
            code,
            entry,
            rodata,
            text_vaddr: super::SBPF_MM_RODATA_START,
            native: false,
            image: OnceLock::new(),
        }
    }

    /// The same program as one that was deployed on the instance.
    pub fn deployed_here(mut self) -> Self {
        self.native = true;
        self
    }

    pub fn is_native(&self) -> bool {
        self.native
    }

    /// Set the virtual address at which the loader maps `.text`.
    pub fn with_text_vaddr(mut self, text_vaddr: u64) -> Self {
        self.text_vaddr = text_vaddr;
        self
    }

    /// A program of the third version, as `cargo build-sbf --arch v3` writes it. `None` for a file that the loader does not take.
    pub fn from_elf(elf: &[u8]) -> Option<Self> {
        let (code, rodata, entry) = strict_elf(elf)?;
        let code = code.chunks(8).map(|w| u64::from_le_bytes(w.try_into().expect("eight bytes"))).collect();
        Some(Self::new(super::SbpfVersion::V3, code, entry as usize, rodata.to_vec()))
    }

    /// The program's tree, made at the first run proved or checked and kept: nothing changes a program after
    /// [`Self::new`].
    pub fn sparse_image(&self) -> &Arc<super::SparseProgramImage> {
        self.image.get_or_init(|| Arc::new(super::SparseProgramImage::new(self.version, &self.code, self.entry, &self.rodata)))
    }

    /// The run of `instr`, which is on top of `txn`'s stack, with `units` and no call records yet. A program that asks is told the `rent`;
    /// where there is none, its run fails.
    pub fn start(&self, txn: &Txn, instr: &Instr, units: u64, rent: Option<&Rent>) -> Res<(SbpfShardInput, Serialized)> {
        // A program of this instance alone has no accounts above that it could be told are missing.
        if !self.native && instr.accounts.iter().any(|a| txn.lives_above(a.index)) {
            return Err(CpiError::AccountRule("an address that lives above"));
        }
        let sr = serialize(txn, instr)?;
        let mut regs = [0u64; 10];
        regs[0] = SBPF_MM_INPUT_START;
        regs[9] = SBPF_MM_STACK_START
            + if self.version.manual_stack_frame_bump() { 64 * super::SBPF_FRAME_SIZE } else { super::SBPF_FRAME_SIZE };
        let layout = SbpfLayout::for_program(self.version, self.text_vaddr, sr.buffer.len() as u64);
        let sys = super::SbpfSysCfg {
            stack_height: txn.stack.len() as u64,
            program_id: txn.keys[instr.program],
            sysvars: rent.iter().map(|r| (SYSVAR_RENT_ID, r.to_vec())).collect(),
            ..Default::default()
        };
        let input = SbpfShardInput {
            shard_index: 0,
            version: self.version,
            code_slots: self.code.clone(),
            entry_pc: self.entry,
            rodata: self.rodata.clone(),
            initial_regs: regs,
            initial_ram: input_words(&sr.buffer),
            layout,
            sys,
            fuel_budget: units,
        };
        Ok((input, sr))
    }
}

fn input_words(buffer: &[u8]) -> BTreeMap<u64, u64> {
    buffer
        .chunks(8)
        .enumerate()
        .map(|(i, c)| {
            let mut b = [0u8; 8];
            b[..c.len()].copy_from_slice(c);
            (SBPF_MM_INPUT_START + 8 * i as u64, u64::from_le_bytes(b))
        })
        .collect()
}

/// Run a program, making the record of each invocation with `callees`, in order. Returns the run's input with
/// its records, and the accounts as the program leaves them (the instruction still on the stack).
pub fn run_program(
    program: &Program, txn: &Txn, instr: &Instr, units: u64, (reserved, rent): (&Reserved, Option<&Rent>), callee: &mut Callee<'_>,
) -> Result<(SbpfShardInput, Txn, u64), SbpfZkError> {
    let refused = |e: CpiError| SbpfZkError::Cpi(e);
    let (mut input, sr) = program.start(txn, instr, units, rent).map_err(refused)?;
    let mut now = txn.clone();
    loop {
        match super::trace_run(&input) {
            Err(SbpfZkError::NeedsRecord(site)) => {
                let caller = Caller { txn: &now, instr, input: &sr, reserved, units: units - site.spent };
                let (r, after) = record(&caller, &site, &input.layout, &input.rodata, callee).map_err(refused)?;
                now = after;
                input.sys.calls.push(r);
            }
            Err(e) => return Err(e),
            Ok(t) => {
                if super::recorded_calls(&t).iter().any(|r| asks_sysvar(r.number) && !rent.is_some_and(|rent| answers_rent(r, rent))) {
                    return Err(refused(CpiError::Callee("a sysvar that an instance does not have")));
                }
                if t.exit_code != 0 {
                    return Err(refused(CpiError::Callee("the program returned an error")));
                }
                let buffer = input_after(&sr, &t.slots.iter().map(|s| (s.addr, s.post_val)).collect());
                deserialize(&mut now, instr, &sr, &buffer).map_err(refused)?;
                return Ok((input, now, t.cu_used));
            }
        }
    }
}

/// The input buffer with the words a run touched as it left them.
pub fn input_after(sr: &Serialized, post: &BTreeMap<u64, u64>) -> Vec<u8> {
    let mut b = sr.buffer.clone();
    for (&a, w) in post.range(SBPF_MM_INPUT_START..) {
        let at = (a - SBPF_MM_INPUT_START) as usize;
        for (d, s) in b.iter_mut().skip(at).zip(w.to_le_bytes()) {
            *d = s;
        }
    }
    b
}

// =================================================================================================
// Proofs
// =================================================================================================

/// A proof of an executed instruction and what its statement's digests cover.
#[derive(Clone, Debug)]
pub struct RunProof {
    pub proof: super::SparseRunProof,
    /// The words of memory the run touched: address, before, after.
    pub slots: Vec<(u64, u64, u64)>,
    /// The records of the run's invocations and what answers for each callee.
    pub calls: Vec<(SbpfCallRecord, CalleeProof)>,
}

/// What answers for a callee (Lean `SolanaLift.Cpi.Discharged`).
#[derive(Clone, Debug)]
pub enum CalleeProof {
    /// The System program, which is a rule of the runtime ([`system`]).
    System,
    /// The bridge, which is the instance's.
    Bridge,
    /// A Transfer of the deployed SPL Token bytecode, by its circuit.
    Token(Box<super::token_leaf::TokenTransferProof>),
    /// A run of the callee's bytecode.
    Run(Box<RunProof>),
    /// No callee: a question about the rent, whose answer is in [`Programs`].
    Rent,
    /// No callee: an address of the program, with what shows of each digest on the way whether it is a point of the curve.
    Address(Roots),
}

/// The programs a verifier knows, by address.
#[derive(Clone, Debug)]
pub struct Programs {
    pub deployed: Vec<(Key, Program)>,
    pub token: Key,
    pub reserved: Reserved,
    /// What a program that asks for the rent is told, in bincode.
    pub rent: Rent,
}

impl Programs {
    fn get(&self, k: &Key) -> Res<&Program> {
        self.deployed.iter().find(|p| p.0 == *k).map(|p| &p.1).ok_or(CpiError::Callee("unknown program"))
    }
}

/// What an instruction of the System program does (`Svm.System.execute`): a transfer from a data-free account it owns, and an account made at an address that is
/// empty, signs, and is of this layer. An address with lamports is refused by the one `CreateAccount` and taken by the other.
fn system(txn: &Txn, instr: &Instr, units: u64) -> Res<Outcome> {
    let ix = System::read(&instr.data).filter(|_| txn.keys[instr.program] == SYSTEM_PROGRAM);
    let ix = ix.ok_or(CpiError::Callee("not an instruction of the System program that an instance has"))?;
    let mut out = txn.clone();
    let transfer = |out: &mut Txn, from: usize, to: usize, n: u64| -> Res<()> {
        let ((f, a), (t, b)) = (out.at(instr, from)?, out.at(instr, to)?);
        if !f.signer || !f.writable || !t.writable || !a.data.is_empty() || a.owner != SYSTEM_PROGRAM || f.index == t.index {
            return Err(CpiError::Callee("not a System transfer"));
        }
        let left = a.lamports.checked_sub(n).ok_or(CpiError::Callee("insufficient lamports"))?;
        let more = b.lamports.checked_add(n).ok_or(CpiError::Callee("lamports overflow"))?;
        (out.accounts[f.index].lamports, out.accounts[t.index].lamports) = (left, more);
        Ok(())
    };
    let allocate = |out: &mut Txn, i: usize, space: u64| -> Res<()> {
        let (r, a) = out.at(instr, i)?;
        if !r.signer || !a.data.is_empty() || a.owner != SYSTEM_PROGRAM || !out.may_allot(r) {
            return Err(CpiError::Callee("not an address where an account may be made"));
        }
        out.may_resize(instr, i, usize::try_from(space).unwrap_or(usize::MAX))?;
        out.put_data(instr, i, vec![0; space as usize])
    };
    let assign = |out: &mut Txn, i: usize, owner: &Key| -> Res<()> {
        let (r, a) = out.at(instr, i)?;
        if a.owner == *owner {
            return Ok(());
        }
        if !r.signer || !out.may_give(r, owner) {
            return Err(CpiError::Callee("not an account to give to that program"));
        }
        out.put_owner(instr, i, *owner)
    };
    match ix {
        System::Create { lamports, space, owner, funded } => {
            let (to, from) = if funded { (0, 1) } else { (1, 0) };
            if !funded && out.at(instr, to)?.1.lamports != 0 {
                return Err(CpiError::Callee("an address in use"));
            }
            allocate(&mut out, to, space)?;
            assign(&mut out, to, owner)?;
            if !funded || lamports != 0 {
                transfer(&mut out, from, to, lamports)?;
            }
        }
        System::Assign(owner) => assign(&mut out, 0, owner)?,
        System::Transfer(n) => transfer(&mut out, 0, 1, n)?,
        System::Allocate(space) => allocate(&mut out, 0, space)?,
    }
    if units < SYSTEM_UNITS {
        return Err(CpiError::OutOfUnits);
    }
    Ok((out, SYSTEM_UNITS))
}

/// The bridge of an instance takes an account from the program that owns it, to leave for where `to` says
/// ([`dsig_solana_wire::crossing`]): `[TAKE, bump]` on the account, the program's signing address, payer, shell and `to`. The bridge is the
/// instance's own, so nothing is asked of the program afterwards: the account is the bridge's, and its data is `to`, the program and what it had.
/// An address where nothing is leaves by `[TAKE]`, and signs in the place of the program; a token account by `[SEND_TOKEN]`, and its owner signs. Only what came down leaves.
fn bridge_take(txn: &Txn, instr: &Instr, units: u64) -> Res<Outcome> {
    use dsig_solana_wire::crossing::{MAX_DATA, SEND_TOKEN, SIGNER_SEED, TAKE, TAKE_UNITS, TokenAccount, is_token, sealed_data};
    let ((key, a), (signer, _), (to, _)) = (txn.at(instr, 0)?, txn.at(instr, 1)?, txn.at(instr, 4)?);
    let own = match instr.data[..] {
        [TAKE] => a.owner == SYSTEM_PROGRAM && a.data.is_empty() && signer.index == key.index,
        [SEND_TOKEN] => is_token(&a.owner) && TokenAccount::leaves(&a.data).is_ok_and(|t| t.owner == txn.keys[signer.index]),
        // The one that signs for the account's owner is that program: its address of this seed.
        [TAKE, bump] => derive_address(&[SIGNER_SEED.to_vec(), vec![bump]], &a.owner) == Some(txn.keys[signer.index]),
        _ => return Err(CpiError::Callee("not a call of the bridge")),
    };
    if !key.writable || a.executable || !signer.signer || !own || !txn.here(key) || txn.is_native(&a.owner) || a.data.len() > MAX_DATA {
        return Err(CpiError::Callee("the bridge does not take the account"));
    }
    if units < TAKE_UNITS {
        return Err(CpiError::OutOfUnits);
    }
    let mut out = txn.clone();
    let data = sealed_data(&txn.keys[to.index], &a.owner, &a.data);
    out.resize += data.len() as i64 - a.data.len() as i64;
    (out.accounts[key.index].owner, out.accounts[key.index].data) = (BRIDGE_PROGRAM, data);
    Ok((out, TAKE_UNITS))
}

pub const BRIDGE_PROGRAM: Key = dsig_solana_wire::claim_run::BRIDGE;

/// What an instruction of the System program or the bridge does, which are rules here and not bytecode: `instr` is on top of `txn`'s stack.
pub fn rule(txn: &Txn, instr: &Instr, units: u64) -> Result<Outcome, CpiError> {
    if txn.keys[instr.program] == BRIDGE_PROGRAM { bridge_take(txn, instr, units) } else { system(txn, instr, units) }
}

/// What a callee does, without a proof: `instr` is on top of `txn`'s stack.
pub fn execute(programs: &Programs, txn: &Txn, instr: &Instr, units: u64) -> Result<Outcome, SbpfZkError> {
    let key = txn.keys[instr.program];
    if key == SYSTEM_PROGRAM || key == BRIDGE_PROGRAM {
        return rule(txn, instr, units).map_err(SbpfZkError::Cpi);
    }
    if key == programs.token {
        return super::token_leaf::execute(txn, instr, units).map_err(SbpfZkError::Cpi);
    }
    let program = programs.get(&key).map_err(SbpfZkError::Cpi)?;
    let mut callee = |t: &Txn, i: &Instr, u: u64| execute(programs, t, i, u).map_err(callee_error);
    let (_, after, used) = run_program(program, txn, instr, units, (&programs.reserved, Some(&programs.rent)), &mut callee)?;
    Ok((after, used))
}

fn callee_error(e: SbpfZkError) -> CpiError {
    match e {
        SbpfZkError::Cpi(e) => e,
        _ => CpiError::Callee("its run fails"),
    }
}

/// Prove the run of `instr` (on top of `txn`'s stack) and of everything it invokes.
pub fn prove_run(
    programs: &Programs, txn: &Txn, instr: &Instr, units: u64, profile: dsig_binfield::BinZkProfile, entropy: [u8; 32],
) -> Result<(RunProof, Outcome), SbpfZkError> {
    let program = programs.get(&txn.keys[instr.program]).map_err(SbpfZkError::Cpi)?;
    let mut proofs = Vec::new();
    let mut callee = |txn: &Txn, instr: &Instr, units: u64| -> Res<Outcome> {
        let key = txn.keys[instr.program];
        let mut seed = entropy;
        seed[0] ^= proofs.len() as u8 + 1;
        let (proof, out) = if key == SYSTEM_PROGRAM {
            (CalleeProof::System, system(txn, instr, units)?)
        } else if key == BRIDGE_PROGRAM {
            (CalleeProof::Bridge, bridge_take(txn, instr, units)?)
        } else if key == programs.token {
            let (p, out) = super::token_leaf::prove(txn, instr, units, profile, seed)?;
            (CalleeProof::Token(Box::new(p)), out)
        } else {
            let (p, out) = prove_run(programs, txn, instr, units, profile, seed).map_err(callee_error)?;
            (CalleeProof::Run(Box::new(p)), out)
        };
        proofs.push(proof);
        Ok(out)
    };
    let (input, after, used) = run_program(program, txn, instr, units, (&programs.reserved, Some(&programs.rent)), &mut callee)?;
    let (proof, trace) = super::prove_sparse_run(&input, program.sparse_image(), profile, entropy)?;
    let slots = trace.slots.iter().map(|s| (s.addr, s.pre_val, s.post_val)).collect();
    // The callees' proofs go with the invocations, in order.
    let mut proofs = proofs.into_iter();
    let calls = super::recorded_calls(&trace).into_iter();
    let calls = calls.map(|r| {
        let by = match r.number {
            n if asks_sysvar(n) => CalleeProof::Rent,
            n if asks_address(n) => CalleeProof::Address(address::roots(&input, &r).ok_or(SbpfZkError::InvalidBytecode("a search that finds no address"))?),
            _ => proofs.next().ok_or(SbpfZkError::InvalidBytecode("an invocation without its callee"))?,
        };
        Ok((r, by))
    });
    let calls = calls.collect::<Result<_, SbpfZkError>>()?;
    Ok((RunProof { proof, slots, calls }, (after, used)))
}

/// Check a run of `instr` (on top of `txn`'s stack) with everything it invokes, and return what it did.
pub fn verify_run(
    programs: &Programs, txn: &Txn, instr: &Instr, units: u64, profile: dsig_binfield::BinZkProfile, run: &RunProof,
) -> Res<Outcome> {
    let program = programs.get(&txn.keys[instr.program])?;
    let (input, sr) = program.start(txn, instr, units, Some(&programs.rent))?;
    let io = &run.proof.public_io;
    // The statement: this program, from the runtime's entry state, with these records.
    let tape: Vec<SbpfCallRecord> = run.calls.iter().map(|c| c.0.clone()).collect();
    if super::tape_digest(&tape) != io.calls_digest {
        return Err(CpiError::Statement("call records"));
    }
    let slots: Vec<super::SparseBoundarySlot> =
        run.slots.iter().map(|&(addr, pre_val, post_val)| super::SparseBoundarySlot { addr, pre_val, post_val }).collect();
    if (super::touched_digest(&slots), slots.len() as u64) != (io.words_digest, io.words) {
        return Err(CpiError::Statement("memory"));
    }
    if slots.iter().any(|s| s.pre_val != input.initial_ram.get(&s.addr).copied().unwrap_or(0)) {
        return Err(CpiError::Statement("memory at the start"));
    }
    let code = program.sparse_image().digest(&input.layout);
    let regs = super::compute_sbpf_init_regs_digest(&input.initial_regs, &input.layout, input.sys.stack_height);
    if (io.version, io.prog_digest, io.init_regs_digest, io.exit_code) != (input.version, code, regs, 0) {
        return Err(CpiError::Statement("program or entry state"));
    }
    if io.cu_used > units {
        return Err(CpiError::OutOfUnits);
    }
    super::verify_sparse_run(io, &run.proof, profile).map_err(|_| CpiError::Statement("proof of the run"))?;
    // The invocations, in order.
    let mut now = txn.clone();
    for (r, by) in &run.calls {
        if asks_sysvar(r.number) {
            if !matches!(by, CalleeProof::Rent) || !answers_rent(r, &programs.rent) {
                return Err(CpiError::Record("not what rent is"));
            }
            continue;
        }
        if asks_address(r.number) {
            if !matches!(by, CalleeProof::Address(roots) if address::is_shown(&input, r, roots)) {
                return Err(CpiError::Record("not the address that the runtime finds"));
            }
            continue;
        }
        let left = units.checked_sub(r.spent).ok_or(CpiError::OutOfUnits)?;
        let caller = Caller { txn: &now, instr, input: &sr, reserved: &programs.reserved, units: left };
        now = join(&caller, r, &mut |t, i, u| verify_callee(programs, t, i, u, profile, by))?;
    }
    let buffer = input_after(&sr, &slots.iter().map(|s| (s.addr, s.post_val)).collect());
    deserialize(&mut now, instr, &sr, &buffer)?;
    Ok((now, io.cu_used))
}

fn verify_callee(
    programs: &Programs, txn: &Txn, instr: &Instr, units: u64, profile: dsig_binfield::BinZkProfile, by: &CalleeProof,
) -> Res<Outcome> {
    match by {
        CalleeProof::System => system(txn, instr, units),
        CalleeProof::Rent | CalleeProof::Address(_) => Err(CpiError::Callee("an invocation answered as a question")),
        CalleeProof::Bridge if txn.keys[instr.program] == BRIDGE_PROGRAM => bridge_take(txn, instr, units),
        CalleeProof::Bridge => Err(CpiError::Callee("not the bridge")),
        CalleeProof::Token(p) => {
            if txn.keys[instr.program] != programs.token {
                return Err(CpiError::Callee("not the token program"));
            }
            super::token_leaf::verify(txn, instr, units, profile, p)
        }
        CalleeProof::Run(p) => verify_run(programs, txn, instr, units, profile, p),
    }
}
