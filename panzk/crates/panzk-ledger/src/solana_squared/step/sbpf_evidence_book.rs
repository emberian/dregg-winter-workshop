// SPDX-License-Identifier: AGPL-3.0-or-later
//! Posted V3 messages over the legacy contiguous input ABI: one instruction of any
//! program in the chain's name, on any accounts of the ledger. One state child takes a
//! nonempty contiguous range (`1..=64`) of successful execution claims or one failed call under one
//! universal verifier key. The separate local pair book can also take two
//! successful instructions of one genesis program as one execution claim.
//!
//! A program that somebody deployed on the ledger ([`super::super::deployed`]) is not in the chain's name. The child finds its record in the state that the batch begins with, and says in its outputs
//! which root that state has. The closing compares it with the first root of the batch it closes (Lean `Closing.firstRootM`), and nothing in a batch changes such a record (`DeployedPrograms.a_program_stays`).

mod failed;
use crate::sbpf_instructions::{Cursor, posted::{CheckedPair, pair_cursors}};
use failed::Failure;
use std::sync::OnceLock;

use super::super::{
    Digest,
    Account as Kept,
    evidence::{self, Address, Aside, Chain, INSTRUCTION_UNITS},
};
use super::{
    Batch, Ledger, Root, StepError, Transaction, record, short,
    claims::{Claim, EvItem},
    closed::Opening,
    h,
    last_wire::{LastOpening, LastWireProof},
    step_book,
};
use crate::{
    bushel_host::digest50,
    sbpf_zk_exec::{
        self as sbpf, SbpfVersion, SparsePublicIo,
        cpi::{self, on_curve, Program, Programs, RENT, Reserved},
    },
    sem_vm::{SemEffect, SemExecution, SemOutcome, SemTileCounts, SemVmProgram, StateAbi},
    solana_slot::account_proof::AccountInfoSnapshot as Image,
};
use dsig_binfield::BinZkProfile;
use dsig_solana_wire::{
    bridge_vault::inbox_payload_hash_v3,
    claim_run::{TOKEN, dg},
    crossing::{SYSTEM_UNITS, ends, marked},
    keccak::HostKeccak256,
};

/// Shape directory name under `artifacts/sem_vm/verifier/`.
pub const SHAPE: &str = "sbpf-evidence";

/// Its outputs: how many runs, and the root of the ledger that the batch begins with.
pub const ABI: StateAbi = StateAbi { nargs: 4, nouts: 5 };

/// The emitted joined sBPF evidence state book.
pub fn sbpf_evidence_book() -> &'static SemVmProgram {
    static BOOK: OnceLock<SemVmProgram> = OnceLock::new();
    BOOK.get_or_init(|| {
        let b = SemVmProgram::from_lean_state_book_bytes(include_bytes!(
            "../../../../panzk-zkvm/artifacts/sem_vm/solana_squared_sbpf_evidence.semstate"
        ))
        .expect("the emitted sBPF evidence book loads");
        assert_eq!(b.state_abi(), Some(ABI));
        b
    })
}

/// The room of a short run or two, of any programs: about 300 instructions, ten addresses in the messages, four programs in the chain's name. Each instruction of the token
/// program has a run that fits, and two transfers do. Two addresses may be shown to be wallets, the payers' among them: a product of words costs the closing's proof
/// about eight of its checks, which are its tightest count beside this child. Every kind of instruction has some places, so that what a run is made of matters less than how long it is.
/// One slot-6 verifier descriptor for all, which fits inside [`super::closing::room`].
///
/// The underlying book ([`sbpf_evidence_book`]) accepts stretches of `1..=64` runs
/// up to `200_000` CU per run; batches exceeding this room's tile counts either
/// issue multiple region-20 stretches in `ClosingBook` or register a larger room.
pub fn room() -> SemTileCounts {
    SemTileCounts {
        activations: vec![
            2,   // 0: sparseEntry
            96,  // 1: rAlu
            8,   // 2: rShift
            8,   // 3: rCall
            4,   // 4: rMul
            112, // 5: rMem
            96,  // 6: rDict
            // Two rent calls can occupy 2 × 11 cells plus the terminator. Both the sparse entry
            // and the evidence region hash two cells per row, hence 2 × ceil(23 / 2).
            24,  // 7: tapeHash
            112, // 8: rBranch
            320, // 9: rDecode
            0,   // 10: rOpTab (checked once, by region 29)
            2,   // 11: rDiv
            4,   // 12: rEndian
            16,  // 13: rMemSplit
            8,   // 14: rRodata
            2,   // 15: rSys
            16,  // 16: rSysCopy
            4,   // 17: rSysCmp
            2,   // 18: rSysRet
            2,   // 19: rRec
            6,   // 20: rRecChunk
            12,  // 21: rRecBytes
            2,   // 22: rRecEnd
            256, // 23: rOpen
            1,   // 24: entry
            2,   // 25: run
            112, // 26: touches
            16,  // 27: data_head
            24,  // 28: data_block
            256, // 29: op_table_pair
            10,  // 30: text
            10,  // 31: account
            10,  // 32: position
            10,  // 33: distinct
            12,  // 34: program
            24,  // 35: tail
            4,   // 36: names
            4,   // 37: directory
            4,   // 38: asks
            2,   // 39: curve
            8,   // 40: reduces
            2,   // 41: deployed
            2,   // 42: under
            16,  // 43: climb
            2,   // 44: assign
        ],
        arena_words: 10_240,
        hash_ops: 768,
    }
}

/// The loader's relocated program. Both trees use the existing sparse
/// machine's padding and hash, including its one leaf for empty rodata,
/// `stack_len` pins the legacy VM stack size derived from the bytecode,
/// and `text_vaddr` pins the loader's `.text` virtual address used by `callx`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProgramEntry {
    pub version: SbpfVersion,
    pub slots: u64,
    pub entry: u64,
    pub ro_len: u64,
    pub code_root: Root,
    pub ro_root: Root,
    pub stack_len: u64,
    pub text_vaddr: u64,
}

fn bytes(d: Root) -> [u8; 32] {
    let mut out = [0; 32];
    for (dst, w) in out.chunks_exact_mut(8).zip(d) {
        dst.copy_from_slice(&w.to_le_bytes());
    }
    out
}

impl ProgramEntry {
    pub fn of(program: &Program) -> Self {
        let [code_root, ro_root] = program.sparse_image().roots();
        Self {
            version: program.version(),
            slots: program.code().len() as u64,
            entry: program.entry() as u64,
            ro_len: program.rodata().len() as u64,
            code_root,
            ro_root,
            stack_len: legacy_stack_len(program),
            text_vaddr: program.text_vaddr(),
        }
    }

    fn shape(&self) -> Root {
        [self.version.as_u64(), self.slots, self.entry, self.ro_len]
    }

    pub fn digest(&self, key: &Address) -> Digest {
        digest50(
            b"solana-squared.program/v2",
            &[
                key,
                &bytes(self.shape()),
                &bytes(self.code_root),
                &bytes(self.ro_root),
                &self.stack_len.to_le_bytes(),
                &self.text_vaddr.to_le_bytes(),
            ],
        )
    }
}

impl Chain {
    /// Retained as an idempotent helper: every deployed program now uses
    /// `solana-squared.program/v2` unconditionally.
    pub fn with_sparse_programs(self) -> Self {
        self
    }
}

/// The opcode table of a version, as the book has it.
fn op_table(version: SbpfVersion) -> Result<Vec<u64>, StepError> {
    let region = sbpf_evidence_book().regions().get(29).ok_or(StepError::Shape("no opcode table region"))?;
    let table = region.effects.iter().find_map(|e| match e {
        SemEffect::TableRead(p) => Some(p.rows().map(|r| r[version as usize]).collect::<Vec<_>>()),
        _ => None,
    });
    table.filter(|t| t.len() == 256).ok_or(StepError::Shape("no opcode table"))
}

/// The opening of a chain whose programs the book reads out of its name.
pub fn opening(chain: &Chain) -> Result<Opening, StepError> {
    let deployed = &chain.programs.deployed;
    let names = |k: &Address| deployed.iter().filter(|p| p.0 == *k).count();
    if named(chain).count() > 255
        || deployed.iter().any(|(k, _)| names(k) != 1 || [[0; 32], [0xff; 32], evidence::BRIDGE_PROGRAM].contains(k))
        || chain.programs.token != TOKEN
        || chain.programs.rent != RENT
        || !chain.assets.is_empty()
        || !chain.bridged.is_empty()
    {
        return Err(StepError::Shape("a chain whose programs the book does not read"));
    }
    Ok(Opening { id: chain.id, chain: chain.digest() })
}

fn has_internal_calls(code: &[u64]) -> bool {
    let mut i = 0;
    while i < code.len() {
        let slot = code[i];
        let opc = (slot & 0xff) as u8;
        let src = ((slot >> 12) & 0x0f) as u8;
        if (opc == 0x85 && src == 1) || opc == 0x8d {
            return true;
        }
        i += if opc == 0x18 { 2 } else { 1 };
    }
    false
}

/// Match `Trjitt.MainnetBench.scenarioVm` stack sizing under legacy `vasAdjust = false`:
/// 4 KiB without internal calls, 128 KiB for sBPF v0 (`stackFrameGaps = true`) with calls,
/// 64 KiB for sBPF v3 (`stackFrameGaps = false`) with calls.
pub fn legacy_stack_len(program: &Program) -> u64 {
    if !has_internal_calls(program.code()) {
        4096
    } else if program.version() == SbpfVersion::V0 {
        131_072
    } else {
        65_536
    }
}

fn words(data: &[u8]) -> impl Iterator<Item = u64> + '_ {
    data.chunks(8)
        .map(|x| x.iter().rev().fold(0, |w, b| (w << 8) | u64::from(*b)))
}

/// Whether a call asks for the rent alone: all its bytes, which are in the chain's name.
fn asks_rent(r: &cpi::SbpfCallRecord) -> bool {
    use sbpf::syscall_number::{GET_RENT_SYSVAR, GET_SYSVAR};
    r.number == GET_RENT_SYSVAR || r.number == GET_SYSVAR && (r.args[2], r.args[3]) == (0, RENT.len() as u64) && r.reads.first().is_some_and(|x| x.1 == sbpf::SYSVAR_RENT_ID)
}

/// Where the input of a run begins.
const INPUT: u64 = 0x4_0000_0000;

/// Append words from an even cell on. The cell.
fn put(arena: &mut Vec<u64>, words: impl IntoIterator<Item = u64>) -> u64 {
    arena.resize(arena.len().next_multiple_of(4), 0);
    let at = arena.len() / 2;
    arena.extend(words);
    at as u64
}

/// The parts of a message that the book reads: one signer, who pays, and one instruction, each length in its shortest form.
struct Message<'a> {
    keys: Vec<Address>,
    program: usize,
    /// How many of the last addresses are read-only.
    read_only: usize,
    accounts: &'a [u8],
    data: &'a [u8],
}

impl<'a> Message<'a> {
    fn read(chain: &Chain, msg: &'a [u8]) -> Result<Self, String> {
        let (&[1, 0, read_only, n], rest) = msg.split_first_chunk::<4>().ok_or("a short message")? else {
            return Err("a message of more than one signer".into());
        };
        let (read_only, n) = (usize::from(read_only), usize::from(n));
        if !(2..128).contains(&n) || read_only >= n || msg.len() >= 1 << 16 {
            return Err("the message's addresses".into());
        }
        let (keys, rest) = rest.split_at_checked(32 * n).ok_or("a short message")?;
        let keys: Vec<Address> = keys.chunks_exact(32).map(|k| k.try_into().expect("32 bytes")).collect();
        if !chain.names(msg) {
            return Err("a message for another instance".into());
        }
        let Some((&[1, program, nacc], rest)) = rest.get(32..).and_then(|r| r.split_first_chunk::<3>()) else {
            return Err("a message of more than one instruction".into());
        };
        let (accounts, rest) = rest.split_at_checked(usize::from(nacc)).filter(|_| nacc < 128).ok_or("the instruction's accounts")?;
        let (len, data) = match rest {
            [a, data @ ..] if *a < 128 => (usize::from(*a), data),
            [a, b @ 1..=127, data @ ..] => (usize::from(*a & 127) | usize::from(*b) << 7, data),
            _ => return Err("the length of the instruction's data".into()),
        };
        if data.len() != len || usize::from(program) >= n || accounts.iter().any(|&a| usize::from(a) >= n) {
            return Err("the message's instruction".into());
        }
        Ok(Self { keys, program: usize::from(program), read_only, accounts, data })
    }

    fn writable(&self, i: usize) -> bool {
        i == 0 || i + self.read_only < self.keys.len()
    }
}

/// An address of a message as the book has it: its account before the run and after, word by word as the input has it.
#[derive(Clone, Debug)]
struct Account {
    cells: Vec<[u64; 2]>,
    /// The first place that the instruction names it in.
    first: u64,
    mark: Option<u64>,
    /// Its entry among the chain's programs, or the one before its place.
    entry: u64,
    /// Whether it is a program that was deployed on the ledger.
    later: bool,
    /// For an address with nothing that did not come down: that it is a wallet's.
    point: Option<Vec<u64>>,
}

impl Account {
    fn key(&self) -> Root {
        std::array::from_fn(|i| self.cells[i + 1][0])
    }
}

/// What the region `curve` reads of an address that is a point of the curve of Ed25519: a root of `(y² - 1)(d y² + 1)`, and the quotient and the
/// remainder of each product by `2^255 - 19`.
fn point(key: &Address) -> Option<Vec<u64>> {
    type N = [u64; 4];
    const D: N = [0x75eb_4dca_1359_78a3, 0x0070_0a4d_4141_d8ab, 0x8cc7_4079_7779_e898, 0x5203_6cee_2b6f_fe73];
    const P_LESS_ONE: N = [u64::MAX - 19, u64::MAX, u64::MAX, u64::MAX >> 1];
    /// `a` and `by b`, in place; nothing is over the ninth word.
    fn add(a: &mut [u64; 9], b: &[u64], by: u64) {
        let mut carry = 0u128;
        for (i, x) in a.iter_mut().enumerate() {
            carry += u128::from(*x) + u128::from(by) * u128::from(b.get(i).copied().unwrap_or(0));
            *x = carry as u64;
            carry >>= 64;
        }
    }
    /// `a b + e` by the modulus.
    fn divide(a: &N, b: &N, e: u64) -> [N; 2] {
        let mut left = [0; 9];
        left[0] = e;
        for (i, x) in a.iter().enumerate() {
            let mut row = vec![0; i];
            row.extend(b);
            add(&mut left, &row, *x);
        }
        let mut quotient = [0; 9];
        loop {
            // 2^255 is 19.
            let high: Vec<u64> = (3..9).map(|i| left[i] >> 63 | left.get(i + 1).map_or(0, |x| x << 1)).collect();
            if high.iter().all(|x| *x == 0) {
                break;
            }
            add(&mut quotient, &high, 1);
            left[3] &= u64::MAX >> 1;
            left[4..].fill(0);
            add(&mut left, &high, 19);
        }
        [quotient, left].map(|x| x[..4].try_into().expect("four words"))
    }
    let root: N = dg(&sbpf::address::shown_by(key).filter(|_| on_curve(key))?);
    let mut y = dg(key);
    y[3] &= u64::MAX >> 1;
    let [q1, r1] = divide(&y, &y, 0);
    let [q2, r2] = divide(&D, &r1, 1);
    let mut less = [0; 9];
    less[..4].copy_from_slice(&r1);
    add(&mut less, &P_LESS_ONE, 1);
    let [q3, r3] = divide(&less[..4].try_into().expect("four words"), &r2, 0);
    let [q4, r4] = divide(&root, &root, 0);
    // One remainder for both: the least.
    if r3 != r4 {
        return None;
    }
    Some([root, q1, r1, q2, r2, q3, r3, q4, r4].concat())
}

/// The programs in the chain's name, in its order.
fn named(chain: &Chain) -> impl Iterator<Item = &(Address, Program)> {
    chain.programs.deployed.iter().filter(|p| !p.1.is_native())
}

/// Their addresses as they rise, with the place of each in the chain's name.
fn directory(chain: &Chain) -> Vec<(Root, usize)> {
    let mut d: Vec<_> = named(chain).enumerate().map(|(i, p)| (dg(&p.0), i)).collect();
    d.sort_unstable();
    d
}

/// The regions of a message's lane.
const RUN: u64 = 25;
const ASSIGN: u64 = 44;

/// A posted message and what it does: a run of a program, or the System program's instruction by which the payer gives its own address to a program that was deployed on the ledger.
#[derive(Clone, Debug)]
pub struct PostedRun {
    instance: Root,
    transaction: Transaction,
    after: Vec<Image>,
    items: Vec<EvItem>,
    message: Vec<u8>,
    act: Act,
}

#[derive(Clone, Debug)]
enum Act {
    Run(Box<Ran>),
    /// To whom, and the place that this address has among those of the chain's programs.
    Assign { to: Root, entry: u64 },
}

/// The sparse witness and the instruction-specific view of each account.
#[derive(Clone, Debug)]
struct Invocation {
    io: SparsePublicIo,
    /// The indices of the instruction's accounts, and the words after them in the input: the data's length, the data, the program's address.
    indices: Vec<u8>,
    last_words: Vec<u64>,
    accounts: Vec<Account>,
    program_entry: u64,
    /// The program's address, if it was deployed on the ledger.
    later: Option<Root>,
    sparse: Vec<u64>,
}

/// Only the separate pair book accepts a second instruction.
/// Each invocation has its own account positions and sparse arena. The net
/// table is an independently checked projection for the single claim.
#[derive(Clone, Debug)]
struct Suffix {
    second: Invocation,
    indices_at: [u64; 2],
    net: Vec<Account>,
}

#[derive(Clone, Debug)]
struct Ran {
    first: Invocation,
    suffix: Option<Box<Suffix>>,
    order: Vec<u64>,
    failure: Option<Box<Failure>>,
}

impl PostedRun {
    /// Before-images in message order, after the inbox credit and before
    /// fees. A capture must supply the actual EXECWIT1 features field.
    pub fn replay(
        chain: &Chain,
        msg: &[u8],
        before: &[Image],
        aside: &Aside,
        features: u32,
    ) -> Result<Self, String> {
        if features != 0 {
            return Err("EXECWIT1 is not the legacy contiguous ABI".into());
        }
        Self::reexecute(chain, msg, before, aside)
    }

    /// Run a posted message again: one instruction of any program of the chain, on any accounts of the ledger. The input is one copied region
    /// without account mappings (`features = 0`), and the stack has the gaps of version 0. No capture is trusted: a caller that has one compares
    /// it by [`Self::check_capture`].
    ///
    /// A run that fails, invokes a program, derives an address or asks for a sysvar other than the rent is refused.
    pub fn reexecute(
        chain: &Chain,
        msg: &[u8],
        before: &[Image],
        aside: &Aside,
    ) -> Result<Self, String> {
        Self::run(chain, msg, before, aside, true, None)
    }

    /// What a prover would claim who takes whatever the program left in its input for the accounts after, whether or not the program may change them.
    /// The book refuses it where [`Self::reexecute`] does.
    #[doc(hidden)]
    pub fn lawless(chain: &Chain, msg: &[u8], before: &[Image], aside: &Aside) -> Result<Self, String> {
        Self::run(chain, msg, before, aside, false, None)
    }

    fn run(chain: &Chain, msg: &[u8], before: &[Image], aside: &Aside, lawful: bool, failure: Option<Box<Failure>>) -> Result<Self, String> {
        Self::walk(chain, msg, before, aside, lawful, failure, None)
    }

    /// Execute both instructions of one message for the separate local pair book.
    /// Supply images after credit and before the single fee. Both invocations
    /// must succeed without recorded calls and preserve owners and lengths.
    /// This produces advice only. The caller must independently authenticate
    /// the post and bind the credited images and claim to the ledger.
    pub fn reexecute_pair(
        chain: &Chain, msg: &[u8], before: &[Image], aside: &Aside,
    ) -> Result<Self, String> {
        let cursors = pair_cursors(chain, msg, before, aside)?;
        Self::walk(chain, msg, before, aside, true, None, Some(cursors))
    }

    /// Replay the exact inputs and cursors checked at append, then compare
    /// both instruction charges, the final images and the posted claim.
    pub fn from_checked_pair(pair: &CheckedPair<'_>) -> Result<Self, String> {
        let out = Self::walk(pair.chain(), pair.message(), pair.before(), pair.aside(), true, None, Some(*pair.cursors()))?;
        pair.check_book(&out)?;
        Ok(out)
    }

    fn walk(chain: &Chain, msg: &[u8], before: &[Image], aside: &Aside,
        lawful: bool, failure: Option<Box<Failure>>, pair: Option<[Cursor; 2]>) -> Result<Self, String>
    {
        let instance = opening(chain).map_err(|e| format!("{e:?}"))?.instance();
        let single = if pair.is_none() { Some(Message::read(chain, msg)?) } else { None };
        // Both pair paths obtain their cursors and distinct key table from pair_cursors.
        let keys = match &single {
            Some(m) => m.keys.as_slice(),
            None => msg[4..4 + 32 * usize::from(msg[3])].as_chunks::<32>().0,
        };
        if !evidence::ledger_accounts(chain, msg, &[])?.into_iter().eq(before.iter().map(|a| a.pubkey)) {
            return Err("not the message's accounts in its order".into());
        }
        if !aside.brought.is_empty() || before.iter().any(|a| a.executable) {
            return Err("invalid posted account type".into());
        }
        // The fee is a step of the System program: it is paid from an account of its own, without data.
        if lawful && before.first().is_none_or(|a| a.pubkey != keys[0] || a.owner != [0; 32] || !a.data.is_empty()) {
            return Err("a payer that is no wallet".into());
        }
        let places = directory(chain);
        let entry_of = |k: &Address| places.partition_point(|e| e.0 <= dg(k)) as u64;
        if let Some(m) = &single && m.keys[m.program] == [0; 32] {
            if failure.is_some() {
                return Err("no sBPF exit from a System instruction".into());
            }
            let walked = evidence::walk(chain, msg, before, aside, &Default::default(), &mut |_, _, _| Err("a message of the System program".into()))?;
            let to: Address = m.data.strip_prefix(&[1, 0, 0, 0]).and_then(|d| d.try_into().ok()).ok_or("another instruction of the System program than Assign")?;
            if m.keys.len() != 2 || m.read_only != 1 || m.accounts != [0] || !chain.is_deployed_here(&to) {
                return Err("an address that its payer does not give to a program that was deployed here".into());
            }
            return Self::claimed(instance, msg, before, aside, walked, Act::Assign { to: dg(&to), entry: entry_of(&to) });
        }
        let at = |b: &[u8], i: usize| {
            let mut w = [0; 8];
            b.get(i..).unwrap_or_default().iter().take(8).zip(&mut w).for_each(|(x, y)| *y = *x);
            u64::from_le_bytes(w)
        };
        let mut results = Vec::new();
        let mut taken = Vec::new();
        let walked = evidence::walk(chain, msg, before, aside, &Default::default(), &mut |i, t, ix| {
            if i != results.len() {
                return Err("skipped an instruction".into());
            }
            let key = t.keys[ix.program];
            let (_, program) = chain.programs.deployed.iter().find(|p| p.0 == key).ok_or("not a program of the chain")?;
            if ![SbpfVersion::V0, SbpfVersion::V3].contains(&program.version()) {
                return Err("a program of version 1 or 2".into());
            }
            if before.iter().any(|b| t.keys.iter().zip(&t.accounts).any(|(k, a)| *k == b.pubkey && a.owner != b.owner)) {
                return Err("a call that sends an account away".into());
            }
            // Who takes no rule for one runs a program on any address.
            let free = (!lawful).then(|| cpi::Txn { came: None, ..t.clone() });
            let t = free.as_ref().unwrap_or(t);
            let (mut input, sr) = program.start(t, ix, INSTRUCTION_UNITS, Some(&RENT)).map_err(|e| format!("{e:?}"))?;
            input.layout.gaps = program.version() == SbpfVersion::V0;
            input.layout.stack_len = legacy_stack_len(program);
            let (trace, io, exec) = sbpf::execute_sparse_run(&input, program.sparse_image()).map_err(|e| format!("{e:?}"))?;
            let calls = sbpf::recorded_calls(&trace);
            if let Some(cursors) = pair && (i >= cursors.len() || io.cu_used > INSTRUCTION_UNITS
                || !calls.is_empty() || program.is_native() || usize::from(msg[cursors[0].program]) != ix.program)
            {
                return Err("expected two calls to one chain program without a tape".into());
            }
            if failure.is_some() {
                if io.exit_code == 0 {
                    return Err("successful exit cannot be refunded".into());
                }
                if !calls.is_empty() {
                    return Err("a failed run with calls".into());
                }
            } else if io.exit_code != 0 {
                return Err("a run that fails".into());
            }
            if calls.iter().any(|r| !asks_rent(r)) {
                return Err("a run that invokes a program, or asks for more than the rent".into());
            }
            let after = cpi::input_after(&sr, &trace.post_ram);
            if failure.is_some() && after != sr.buffer {
                return Err("a failed run that changed its input".into());
            }
            let mut next = t.clone();
            if lawful {
                cpi::deserialize(&mut next, ix, &sr, &after).map_err(|e| format!("{e:?}"))?;
            } else {
                for (x, place) in ix.accounts.iter().zip(&sr.places) {
                    let from = (place.key - 8 - INPUT) as usize;
                    let a = &mut next.accounts[x.index];
                    a.owner = after[from + 40..from + 72].try_into().expect("32 bytes");
                    a.lamports = at(&after, from + 72);
                    a.data = after[from + 88..].iter().take(at(&after, from + 80) as usize).copied().collect();
                }
            }
            let accounts = t.keys.iter().zip(&t.accounts).enumerate().map(|(i, (k, a))| {
                let first = ix.accounts.iter().position(|x| x.index == i);
                let cells = match first {
                    Some(f) => {
                        let from = (sr.places[f].key - 8 - INPUT) as usize;
                        let len = at(&sr.buffer, from + 80).max(at(&after, from + 80)) as usize;
                        (0..11 + len.div_ceil(8)).map(|j| [at(&sr.buffer, from + 8 * j), at(&after, from + 8 * j)]).collect()
                    }
                    None => {
                        let writable = match &single {
                            Some(m) => m.writable(i),
                            None => i == 0 || i + usize::from(msg[2]) < keys.len(),
                        };
                        let flags = [0xff, u8::from(i == 0), u8::from(writable), u8::from(a.executable), 0, 0, 0, 0];
                        let b = [&flags[..], k, &a.owner, &a.lamports.to_le_bytes(), &(a.data.len() as u64).to_le_bytes(), &a.data].concat();
                        words(&b).map(|w| [w, w]).collect()
                    }
                };
                let mark = aside.marks.get(k).copied();
                let bare = !a.executable && a.owner == [0; 32] && a.data.is_empty() && mark.is_none();
                Account { cells, first: first.unwrap_or(0) as u64, mark, entry: entry_of(k), later: chain.is_deployed_here(k), point: bare.then(|| point(k)).flatten() }
            });
            let (data, indices) = match &single {
                Some(m) => (m.data, m.accounts.to_vec()),
                None => (ix.data.as_slice(), ix.accounts.iter().map(|x| x.index as u8).collect()),
            };
            let last_words = std::iter::once(data.len() as u64).chain(words(&[data, &key].concat())).collect();
            results.push(Invocation {
                io, indices, last_words,
                accounts: accounts.collect(), program_entry: entry_of(&key), later: program.is_native().then(|| dg(&key)),
                sparse: exec.arena_words,
            });
            if !lawful {
                let left = |b: &Image| {
                    let a = &next.accounts[t.keys.iter().position(|k| *k == b.pubkey).expect("an account of the message")];
                    let gone = ends(a.lamports, &a.owner);
                    let (owner, data) = if gone { ([0; 32], Vec::new()) } else { (a.owner, a.data.clone()) };
                    Image { pubkey: b.pubkey, owner, lamports: a.lamports, executable: a.executable, data }
                };
                taken = before.iter().map(left).collect();
            }
            Ok(next)
        });
        if results.is_empty() {
            return Err(walked.err().unwrap_or_else(|| "did not execute a deployed program".into()));
        }
        let mut runs = results.into_iter();
        let first = runs.next().expect("nonempty");
        let walked = if lawful {
            walked?
        } else {
            evidence::Walked { after: taken, ports: Vec::new(), fee: 5000, exits: Vec::new(), marks: aside.marks.clone(), gone: Vec::new(), most: Vec::new(), units: first.io.cu_used }
        };
        let suffix = if let Some(cursors) = pair {
            // The fee step in evidence::walk uses wrapping arithmetic until
            // its ports are checked, as in PostedPair::append.
            crate::solana_slot::partial_zk::check_conservation_steps(&walked.ports)?;
            let second = runs.next().ok_or("missing second invocation")?;
            if first.accounts.len() != keys.len() || second.accounts.len() != keys.len() {
                return Err("missing pair account".into());
            }
            let mut net = first.accounts.clone();
            for (a, b) in net.iter_mut().zip(&second.accounts) {
                if a.cells.len() != b.cells.len() || a.mark != b.mark || a.later || b.later
                    || a.cells[10][0] != a.cells[10][1] || b.cells[10][0] != b.cells[10][1]
                    || b.cells[9][1] == 0
                {
                    return Err("expected live, fixed-length pair accounts".into());
                }
                // The net account region bounds the endpoints. The join
                // applies the same bound to the intermediate balance.
                if [a.cells[9][0], a.cells[9][1], b.cells[9][1]].into_iter().any(|n| n >= 1 << 57) {
                    return Err("pair balance outside the book's range".into());
                }
                // The original length is an invocation-local field in the
                // upper half of the flags word. Re-serialization clears it.
                let flags = a.cells[0][0];
                let len = a.cells[10][0];
                let full = flags | (len << 32);
                if flags >> 32 != 0 || len >= (1 << 23) || flags != b.cells[0][0]
                    || ![flags, full].contains(&a.cells[0][1]) || ![flags, full].contains(&b.cells[0][1])
                {
                    return Err("unexpected pair flags or original data length".into());
                }
                a.cells[0][1] = flags;
                for (j, (x, y)) in a.cells.iter_mut().zip(&b.cells).enumerate().skip(1) {
                    if x[1] != y[0] || (j < 9 && (x[0] != x[1] || y[0] != y[1])) {
                        return Err("pair account metadata or intermediate cell mismatch".into());
                    }
                    x[1] = y[1];
                }
            }
            let indices_at = cursors.map(|c| c.accounts as u64 + 8);
            Some(Box::new(Suffix { second, indices_at, net }))
        } else {
            None
        };
        if runs.next().is_some() {
            return Err("unconsumed invocation".into());
        }
        let mut order: Vec<u64> = (0..keys.len() as u64).collect();
        order.sort_unstable_by_key(|&i| dg(&keys[i as usize]));
        let ran = Ran { first, suffix, order, failure };
        if ran.failure.is_some() {
            // Keep the actual replay for the proof. A failed call has no writes,
            // no successful transaction that Batch::call could accept, and no fee.
            return Ok(Self {
                instance, transaction: Transaction::default(), after: vec![], items: vec![],
                message: msg.to_vec(), act: Act::Run(Box::new(ran)),
            });
        }
        Self::claimed(instance, msg, before, aside, walked, Act::Run(Box::new(ran)))
    }

    /// The transaction and the claim of what a message did.
    fn claimed(instance: Root, msg: &[u8], before: &[Image], aside: &Aside, walked: evidence::Walked, act: Act) -> Result<Self, String> {
        if walked.fee != 5000 || walked.after.len() != before.len() || walked.marks != aside.marks || !walked.exits.is_empty() {
            return Err("unexpected effects".into());
        }
        let mut items = vec![EvItem::Posted];
        let mut transaction = Transaction {
            salt: dg(&inbox_payload_hash_v3(&HostKeccak256, msg)),
            fee: walked.fee,
            ..Default::default()
        };
        for (a, b) in before.iter().zip(&walked.after) {
            if a.pubkey != b.pubkey {
                return Err("account order".into());
            }
            let key = dg(&a.pubkey);
            let old = Some(evidence::step_account_of(a, &aside.marks)?);
            let new = evidence::step_account_of(b, &walked.marks)?;
            transaction.writes.push((key, new.clone()));
            items.push(EvItem::Write { key, old, new });
        }
        Ok(Self { instance, transaction, items, after: walked.after, message: msg.to_vec(), act })
    }

    /// The addresses in the message of programs that were deployed on the ledger.
    fn deployed_here(&self) -> Vec<Root> {
        match &self.act {
            Act::Run(r) => r.first.accounts.iter().filter(|a| a.later).map(Account::key).collect(),
            Act::Assign { to, .. } => vec![*to],
        }
    }

    fn region(&self) -> u64 {
        if matches!(self.act, Act::Run(_)) { RUN } else { ASSIGN }
    }

    /// Lay the run's advice out behind `arena`, `later` being the deployed programs that it speaks of. Where its cells are, which word of them is the region of the
    /// next message. Record every sparse base for the shared opcode tables.
    fn lay(&self, arena: &mut Vec<u64>, slot: u64, later: &[Root], bases: &mut Vec<(usize, SbpfVersion)>) -> (usize, usize) {
        let number = |k: &Root| later.iter().position(|x| x == k).map_or(0, |i| i as u64 + 1);
        let message = put(arena, words(&[&b"SSQPLD01"[..], &self.message].concat()));
        let tx = self.failure().map_or_else(|| self.transaction.digest(), |f| f.lay(arena));
        let run = match &self.act {
            Act::Run(r) => r,
            Act::Assign { to, entry } => {
                let at = put(arena, [self.after[0].lamports, 0, slot, *entry, message, number(to), 0, 0].into_iter().chain(tx)) as usize;
                return (at, 2 * at + 6);
            }
        };
        let table = |arena: &mut Vec<u64>, accounts: &[Account]| {
            let cells: Vec<u64> = accounts.iter().map(|a| put(arena, a.cells.iter().flatten().copied())).collect();
            let points: Vec<u64> = accounts.iter().map(|a| a.point.as_ref().map_or(0, |p| put(arena, p.iter().copied()))).collect();
            let keys = accounts.iter().zip(&cells).zip(&points);
            let keys = put(arena, keys.flat_map(|((a, &c), &p)| [c, a.first, a.mark.unwrap_or(0), a.mark.is_some().into(), a.entry, p, if a.later { number(&a.key()) } else { 0 }, 0]).collect::<Vec<_>>());
            (cells, keys)
        };
        let layout = |arena: &mut Vec<u64>, run: &Invocation| {
            let (cells, keys) = table(arena, &run.accounts);
            let last_words = put(arena, run.last_words.iter().flat_map(|&w| [w, 0]).collect::<Vec<_>>());
            let mut start = 1;
            let mut segments = vec![0, 1, 0, run.indices.len() as u64];
            for (i, &a) in run.indices.iter().enumerate() {
                let account = &run.accounts[usize::from(a)];
                if account.first == i as u64 {
                    let end = start + account.cells[10][0].div_ceil(8) + 11 + 1280 + 1;
                    segments.extend([start, end, account.cells.len() as u64, cells[usize::from(a)]]);
                    start = end;
                } else {
                    segments.extend([start, start + 1, 0, account.first]);
                    start += 1;
                }
            }
            segments.extend([start, 1 << 29, run.last_words.len() as u64 | 1 << 32, last_words]);
            let segments = put(arena, segments);
            (keys, segments, last_words)
        };
        let order = |arena: &mut Vec<u64>| put(arena, run.order.iter().flat_map(|&i| [i, 0]).collect::<Vec<_>>());
        if let Some(Suffix { second, indices_at, net }) = run.suffix.as_deref() {
            let mut invoke = |call: &Invocation, at| {
                let (keys, segments, last) = layout(arena, call);
                let base = put(arena, call.sparse.iter().copied());
                bases.push((base as usize, call.io.version));
                put(arena, [base, call.io.cu_used, call.program_entry, at, message, last, keys, segments])
            };
            let a = invoke(&run.first, indices_at[0]);
            let b = invoke(second, indices_at[1]);
            let (_, keys) = table(arena, net);
            let order = order(arena);
            let at = put(arena, [a, 0, slot, b, message, self.message.len() as u64, keys, order]
                .into_iter().chain(tx).chain([0, 0])) as usize;
            return (at, 2 * at + 12);
        }
        let (keys, segments, last_words) = layout(arena, &run.first);
        let run = &run.first;
        let order = order(arena);
        let base = put(arena, run.sparse.iter().copied());
        let at = put(
            arena,
            [base, 0, slot, run.io.cu_used, message, self.message.len() as u64, keys, segments, last_words, order, run.program_entry, run.later.as_ref().map_or(0, number)]
                .into_iter()
                .chain(tx)
                .chain([0, run.io.exit_code]),
        ) as usize;
        bases.push((base as usize, run.io.version));
        (at, 2 * at + 16)
    }

    pub fn check_capture(&self, cu: u64, exit: u64, after: &[Image]) -> Result<(), StepError> {
        let (units, code) = match &self.act {
            Act::Run(r) => (r.first.io.cu_used + r.suffix.as_ref().map_or(0, |s| s.second.io.cu_used), r.first.io.exit_code),
            Act::Assign { .. } => (SYSTEM_UNITS, 0),
        };
        if units != cu || code != exit || self.after != after {
            return Err(StepError::Shape("execution capture disagrees with replay"));
        }
        Ok(())
    }

    pub fn transaction(&self) -> &Transaction {
        &self.transaction
    }
    pub fn after(&self) -> &[Image] {
        &self.after
    }
    /// A single sparse machine's public I/O. Assign has none, and
    /// paired invocations have two distinct statements.
    pub fn io(&self) -> Option<&SparsePublicIo> {
        if let Act::Run(r) = &self.act && r.suffix.is_none() { Some(&r.first.io) } else { None }
    }

    /// Compute units of the two successful invocations, in message order.
    pub fn pair_units(&self) -> Option<[u64; 2]> {
        let Act::Run(r) = &self.act else { return None };
        Some([r.first.io.cu_used, r.suffix.as_ref()?.second.io.cu_used])
    }

    pub fn claim(&self, slot: u64) -> Claim {
        if let Some(f) = self.failure() {
            return f.claim();
        }
        Claim::Evidence {
            tx: self.transaction.digest(),
            slot,
            fee: self.transaction.fee,
            items: self.items.clone(),
        }
    }
}

/// The outputs of the book.
pub fn outs(count: u64, first: &Root) -> Vec<u64> {
    [&[count][..], first].concat()
}

pub struct Stretch {
    instance: Root,
    first: Root,
    before: Root,
    after: Root,
    count: u64,
    arena: Vec<u64>,
}

impl Stretch {
    /// Match each replay with one exact batch claim. The claim chain prefix
    /// is the caller's accumulation, including any non-execution claims.
    ///
    /// `first` is the ledger that the batch to be closed begins with, or for a fold its first batch. A program that was deployed after the chain's name was made is found there: one that this very
    /// batch deploys is called from the next on.
    pub fn new(
        chain: &Chain,
        first: &Ledger,
        before: Root,
        runs: &[PostedRun],
        claims: &[Claim],
    ) -> Result<Self, StepError> {
        let roots = [first.acc.root(), first.done.root(), first.registry.root()];
        let counters = [first.vault, first.fees, first.inbox, first.slot, first.bond_pool];
        Self::build(chain, first.root(), roots, counters, |k| Some((first.get(k)?, first.open(k))), before, runs, claims)
    }

    /// The same advice on a worker that has only the initial state header
    /// and the checked records for this batch. One stretch can use a subset.
    #[cfg(feature = "sbpf-loader")]
    pub fn from_programs(
        first: &super::program_witness::Programs, before: Root, runs: &[PostedRun], claims: &[Claim],
    ) -> Result<Self, StepError> {
        Self::build(first.chain(), first.root(), first.roots(), first.counters(),
            |k| first.get(k).map(|(a, path)| (a, path.clone())), before, runs, claims)
    }

    fn build<'a>(
        chain: &Chain, first: Root, [acc, done, registry]: [Root; 3], [vault, fees, inbox, slot, bond]: [u64; 5],
        lookup: impl Fn(&Root) -> Option<(&'a Kept, super::settle::Opening)>,
        before: Root, runs: &[PostedRun], claims: &[Claim],
    ) -> Result<Self, StepError> {
        if !(1..=64).contains(&runs.len()) || claims.len() != runs.len() {
            return Err(StepError::Shape("need 1..64 runs and one claim per run"));
        }
        let opening = opening(chain)?;
        let instance = opening.instance();
        let count = runs.len() as u64;
        // The cells that all runs share, then what they name.
        let mut arena = vec![count, 0];
        arena.extend(words(&opening.id));
        arena.extend(words(&opening.chain));
        arena.extend(words(step_book().book_digest()));
        assert_eq!(arena.len(), 22);
        arena.resize(32, 0);
        arena.extend([first, done, registry].as_flattened());
        arena.extend([fees, inbox, vault, slot, bond, 0]);
        arena.extend(acc);
        arena.extend([runs[0].region(), 0]);
        let image = |(key, program): &(Address, Program)| {
            let e = ProgramEntry::of(program);
            [&[dg(key), e.shape(), e.code_root, e.ro_root].concat()[..], &[e.stack_len, e.text_vaddr]].concat()
        };
        let images = put(&mut arena, named(chain).flat_map(image).collect::<Vec<_>>());
        // The programs deployed later that these runs speak of, each with what shows it.
        let mut later: Vec<Root> = Vec::new();
        for k in runs.iter().flat_map(PostedRun::deployed_here) {
            if !later.contains(&k) {
                later.push(k);
            }
        }
        let mut table = Vec::new();
        for k in &later {
            let program = chain.programs.deployed.iter().find(|p| dg(&p.0) == *k).ok_or(StepError::Shape("a deployed program that the chain has not"))?;
            let Some((a @ Kept::Vk(v), path)) = lookup(k) else {
                return Err(StepError::Shape("a program that was not deployed when the batch began"));
            };
            if short(&v.vk) != dsig_solana_wire::deployed::vk() || v.floor.is_some() || short(&v.commitment) != short(&ProgramEntry::of(&program.1).digest(&[0; 32])) {
                return Err(StepError::Shape("the ledger has another program at that address"));
            }
            let record = record(k, a).ok_or(StepError::Shape("an account"))?;
            // Ledger::open already stores the last tree first.
            let sibs = put(&mut arena, path.siblings.iter().flat_map(|t| t.as_flattened().iter().copied()).collect::<Vec<_>>());
            let at = put(&mut arena, image(program));
            table.extend([at, sibs, record[2][1], path.siblings.len() as u64]);
            table.extend(record[5]);
        }
        let table = put(&mut arena, table);
        let mut entries = vec![0; 6];
        for (key, i) in directory(chain) {
            entries.extend(key);
            entries.extend([images + 9 * i as u64, i as u64]);
        }
        entries.extend([u64::MAX, u64::MAX, u64::MAX, u64::MAX, 0, 0]);
        let entries = put(&mut arena, entries);
        let name = put(&mut arena, words(&chain.name_text()));
        arena[22..28].copy_from_slice(&[u64::from(chain.profile.id()), 0, named(chain).count() as u64, images, entries, name]);
        arena[30..32].copy_from_slice(&[later.len() as u64, table]);
        let mut after = before;
        let mut link = 1;
        let mut bases: Vec<(usize, SbpfVersion)> = Vec::with_capacity(runs.len());
        for (i, (run, c)) in runs.iter().zip(claims).enumerate() {
            let slot = match (c, run.failure()) {
                (Claim::Evidence { slot, .. }, None) => *slot,
                (Claim::Stuck { .. }, Some(f)) if count == 1 => f.slot,
                _ => return Err(StepError::Shape("expected successful executions or a single failed call")),
            };
            if run.instance != instance || *c != run.claim(slot) {
                return Err(StepError::Shape(
                    "other instance, transaction or account changes",
                ));
            }
            after = h(
                after,
                c.digest(&instance)
                    .ok_or(StepError::Shape("invalid evidence"))?,
            );
            let (at, next) = run.lay(&mut arena, slot, &later, &mut bases);
            arena[link] = at as u64;
            link = 2 * at + 1;
            arena[next] = runs.get(i + 1).map_or(0, PostedRun::region);
        }
        // The machine finds the table of its version behind its own cells.
        let mut table = |v| Ok::<_, StepError>(put(&mut arena, op_table(v)?.into_iter().flat_map(|c| [c, 0]).collect::<Vec<_>>()));
        let tables = [table(SbpfVersion::V0)?, table(SbpfVersion::V3)?];
        arena[28..30].copy_from_slice(&tables);
        for (base, version) in bases {
            arena[2 * base + 25] = tables[usize::from(version == SbpfVersion::V3)] - base as u64;
        }
        // A lane reads a whole block, of which the last may be behind the end.
        arena.resize(arena.len() + 40, 0);
        Ok(Self {
            instance,
            first,
            before,
            after,
            count,
            arena,
        })
    }

    pub fn execute(self, program: &SemVmProgram) -> Result<SemExecution, StepError> {
        if program.state_abi() != Some(ABI) {
            return Err(StepError::Shape("wrong execution ABI"));
        }
        let exec = program.execute_with_args(
            24,
            0,
            0,
            &self.instance,
            1 << 29,
            self.before,
            self.arena,
        )?;
        let s = &exec.statement;
        if s.outcome != SemOutcome::Ok || s.settled_root != self.after || s.outs != outs(self.count, &self.first) {
            return Err(StepError::Refused);
        }
        Ok(exec)
    }

    pub fn prove(
        self,
        program: &'static SemVmProgram,
        room: &SemTileCounts,
        entropy: [u8; 32],
    ) -> Result<LastWireProof, StepError> {
        let exec = self.execute(program)?;
        Ok(LastWireProof::of(
            program,
            exec,
            LastOpening::ROOM,
            room,
            entropy,
        )?)
    }

    /// Prove this stretch in [`room`] using the emitted [`sbpf_evidence_book`].
    pub fn prove_default(self, entropy: [u8; 32]) -> Result<LastWireProof, StepError> {
        self.prove(sbpf_evidence_book(), &room(), entropy)
    }
}

/// Minimal self-contained run of [`sbpf_evidence_book`] used to record the
/// verifier shape of [`room`] without reading external ELF binaries.
/// Real v3 `crossing_counter.so`, v0 `spl_token.so`, and paired stretches are
/// verified against the resulting descriptor in `tests/sbpf_evidence_book.rs`.
fn full(vm: &SemVmProgram) -> Result<SemExecution, StepError> {
    use sbpf::insn;
    // sBPF v3: ldx8 r2,[r1+128]; add64 r2,7; stx8 [r1+128],r2; mov64 r0,0; exit
    let counter_prog = Program::new(
        SbpfVersion::V3,
        vec![
            insn::ldxdw(SbpfVersion::V3, 2, 1, 128),
            insn::add64_imm(2, 7),
            insn::stxdw(SbpfVersion::V3, 1, 2, 128),
            insn::mov64_imm(0, 0),
            insn::exit(),
        ],
        0,
        vec![],
    );
    let spl_prog = Program::new(
        SbpfVersion::V0,
        vec![insn::mov64_imm(0, 0), insn::exit()],
        0,
        vec![],
    );
    let prog_key = [0xc0u8; 32];
    let counter_key = [0xc1u8; 32];
    let holder = ed25519_dalek::SigningKey::from_bytes(&[0x61; 32])
        .verifying_key()
        .to_bytes();
    let chain = Chain {
        id: [0x42; 50],
        assets: Default::default(),
        bridged: Default::default(),
        profile: BinZkProfile::Common128,
        programs: Programs {
            deployed: vec![(prog_key, counter_prog), (TOKEN, spl_prog)],
            token: TOKEN,
            rent: RENT,
            reserved: Reserved::runtime(),
        },
    }
    .with_sparse_programs();
    let old = Image {
        pubkey: counter_key,
        owner: prog_key,
        data: [&holder[..], &40u64.to_le_bytes()].concat(),
        lamports: 5_000_000,
        executable: false,
    };
    let payer = Image {
        pubkey: holder,
        owner: [0; 32],
        data: vec![],
        lamports: 5_000_000,
        executable: false,
    };
    let aside = Aside::from([(counter_key, 1u64)].into_iter().collect::<evidence::Marks>());
    let ix = evidence::Instruction {
        program: prog_key,
        accounts: vec![(counter_key, false, true), (holder, true, false)],
        data: vec![7],
    };
    let msg = evidence::message(&chain, 1, &holder, &[ix]);
    let run = PostedRun::replay(&chain, &msg, &[payer, old.clone()], &aside, 0).map_err(|e| {
        eprintln!("sbpf_evidence_book::full replay error: {e}");
        StepError::Shape("synthetic sizing run failed")
    })?;
    let ledger = Ledger::genesis_with(Default::default(), &[], &[])?;
    let inst = Opening {
        id: chain.id,
        chain: chain.digest(),
    }
    .instance();
    let mut batch = Batch::new(inst, &ledger);
    batch.arrive(
        dg(&counter_key),
        old.lamports,
        dg(&holder),
        marked(1, &prog_key, &old.data),
    )?;
    batch.call(dg(&holder), 5_000_000, dg(&holder), run.transaction())?;
    let claims = batch.claims().to_vec();
    Stretch::new(&chain, &ledger, [0; 4], &[run], &claims)?.execute(vm)
}

/// What Lean's `panzk-verifier-emit --descriptor` reads of [`room`]'s proof shape.
pub fn shape_files() -> Result<Vec<(&'static str, String)>, StepError> {
    let vm = sbpf_evidence_book();
    Ok(LastWireProof::of(vm, full(vm)?, LastOpening::ROOM, &room(), [0; 32])?.files()?)
}

/// Separate proof shape for the two-instruction rehearsal. No production
/// key or room selects it. The counts cover the two counter invocations
/// and retain the other limits of the one-instruction book.
pub fn pair_room() -> SemTileCounts {
    let mut cap = room();
    for (region, needed) in [(1, 200), (5, 120), (8, 144)] {
        cap.activations[region] = cap.activations[region].max(needed);
    }
    cap.activations.extend([1, 2, 3, 5]);
    cap
}

/// Record from a singleton executed in the alternate book. The independent
/// two-instruction test has to prove a different trace under this descriptor.
pub fn pair_shape_files(vm: &'static SemVmProgram) -> Result<Vec<(&'static str, String)>, StepError> {
    if vm.regions().len() != 49 || vm.state_abi() != Some(ABI) {
        return Err(StepError::Shape("expected the separate pair book"));
    }
    Ok(LastWireProof::of(vm, full(vm)?, LastOpening::ROOM, &pair_room(), [0; 32])?.files()?)
}
