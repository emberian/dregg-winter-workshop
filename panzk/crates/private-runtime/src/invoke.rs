// SPDX-License-Identifier: AGPL-3.0-or-later
//! The transaction's accounts and its stack of instructions, who may change what, and an invocation by its record
//! (`Svm.Spec.Runtime`, `Svm.Sys.invokeSignedCore`; Lean `SolanaLift.Cpi.join`).

use alloc::vec::Vec;

use dsig_solana_wire::claim_run::{RENT, RENT_ID, dg};
use dsig_solana_wire::crossing::{SYSTEM_UNITS, System};
use sha2::{Digest, Sha256};

use crate::data::{Data, MAX_INCREASE, MAX_LEN};
use crate::wire::{Bytes, Tape};
use crate::{Dg, Refused, Res, SYSTEM, ZERO, curve, sure};

const INVOKE_C: u32 = 0xa22b_9c85;
const INVOKE_RUST: u32 = 0xd744_9092;
const GET_RENT: u32 = 0xbf71_88f6;
const GET_SYSVAR: u32 = 0x13c1_b505;
const CREATE_ADDRESS: u32 = 0x9377_323c;
const FIND_ADDRESS: u32 = 0x4850_4a38;
const ADDRESS_UNITS: u64 = 1_500;

pub const INPUT: u64 = 4 << 32;
const STACK: u64 = 2 << 32;
const MAX_STACK: usize = 5;
const MAX_TRACE: usize = 64;
const MAX_GROWTH: i64 = 20 << 20;

#[derive(Clone, Debug)]
pub struct Account {
    pub owner: Dg,
    pub lamports: u64,
    pub executable: bool,
    pub data: Data,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Named {
    pub index: usize,
    pub writable: bool,
    pub signer: bool,
}

#[derive(Clone, Debug)]
pub struct Instr<'a> {
    pub program: usize,
    pub accounts: Vec<Named>,
    pub data: Bytes<'a>,
}

struct Frame {
    program: usize,
    /// Each account once.
    accounts: Vec<usize>,
    lamports: u64,
}

/// The accounts of a transaction while it runs.
pub struct Txn<'a> {
    pub keys: &'a [Dg],
    pub accounts: Vec<Account>,
    stack: Vec<Frame>,
    trace: usize,
    growth: i64,
}

impl<'a> Txn<'a> {
    pub fn new(keys: &'a [Dg], accounts: Vec<Account>) -> Self {
        Txn { keys, accounts, stack: Vec::new(), trace: 0, growth: 0 }
    }

    pub fn height(&self) -> u64 {
        self.stack.len() as u64
    }

    fn sum(&self, of: &[usize]) -> Res<u64> {
        of.iter().try_fold(0u64, |s, &i| s.checked_add(self.accounts[i].lamports)).ok_or(Refused::Amount)
    }

    pub fn push(&mut self, ix: &Instr<'_>) -> Res {
        self.trace += 1;
        if let Some(top) = self.stack.last() {
            sure(top.program == ix.program || self.stack.iter().all(|f| f.program != ix.program), Refused::Limit)?;
            sure(self.sum(&top.accounts)? == top.lamports, Refused::Unbalanced)?;
        }
        sure(self.trace <= MAX_TRACE && self.stack.len() < MAX_STACK, Refused::Limit)?;
        let mut accounts: Vec<usize> = Vec::with_capacity(ix.accounts.len());
        for a in &ix.accounts {
            if !accounts.contains(&a.index) {
                accounts.push(a.index);
            }
        }
        let lamports = self.sum(&accounts)?;
        self.stack.push(Frame { program: ix.program, accounts, lamports });
        Ok(())
    }

    pub fn pop(&mut self) -> Res {
        let top = self.stack.pop().ok_or(Refused::Limit)?;
        sure(self.sum(&top.accounts)? == top.lamports, Refused::Unbalanced)
    }

    fn owned(&self, ix: &Instr<'_>, i: usize) -> bool {
        self.keys[ix.program] == self.accounts[i].owner
    }

    pub fn set_lamports(&mut self, ix: &Instr<'_>, a: Named, lamports: u64) -> Res {
        let had = self.accounts[a.index].lamports;
        if had != lamports {
            sure(a.writable && (lamports > had || self.owned(ix, a.index)), Refused::Rule)?;
            self.accounts[a.index].lamports = lamports;
        }
        Ok(())
    }

    /// `limits` are the runtime's of an instruction; a rule of the System program has its own.
    pub fn put_data(&mut self, ix: &Instr<'_>, a: Named, data: Data) -> Res {
        let had = &self.accounts[a.index].data;
        if had.is(&data)? {
            return Ok(());
        }
        let more = data.len() as i64 - had.len() as i64;
        sure(data.len() <= MAX_LEN && self.growth + more <= MAX_GROWTH, Refused::Limit)?;
        sure(a.writable && self.owned(ix, a.index), Refused::Rule)?;
        self.growth += more;
        self.accounts[a.index].data = data;
        Ok(())
    }

    pub fn put_owner(&mut self, ix: &Instr<'_>, a: Named, owner: Dg) -> Res {
        let had = &self.accounts[a.index];
        if had.owner != owner {
            sure(a.writable && self.owned(ix, a.index) && had.data.is_zero()?, Refused::Rule)?;
            self.accounts[a.index].owner = owner;
        }
        Ok(())
    }

    /// An instruction of the System program, on top of the stack: a transfer from an account of its own without data, or an account
    /// made at an empty address that signs. The units it takes.
    pub fn system(&mut self, ix: &Instr<'_>, units: u64) -> Res<u64> {
        sure(units >= SYSTEM_UNITS, Refused::Units)?;
        let words = ix.data.to_words();
        let bytes: Vec<u8> = words.iter().flat_map(|w| w.to_le_bytes()).take(ix.data.len).collect();
        let at = |i: usize| ix.accounts.get(i).copied().ok_or(Refused::Account);
        match System::read(&bytes).ok_or(Refused::Message)? {
            System::Transfer(n) => self.transfer(at(0)?, at(1)?, n)?,
            System::Allocate(space) => self.allocate(ix, at(0)?, space)?,
            System::Assign(owner) => self.assign(ix, at(0)?, dg(owner))?,
            System::Create { lamports, space, owner, funded } => {
                let (to, from) = if funded { (0, 1) } else { (1, 0) };
                let a = at(to)?;
                sure(funded || self.accounts[a.index].lamports == 0, Refused::Rule)?;
                self.allocate(ix, a, space)?;
                self.assign(ix, a, dg(owner))?;
                if !funded || lamports != 0 {
                    self.transfer(at(from)?, a, lamports)?;
                }
            }
        }
        Ok(SYSTEM_UNITS)
    }

    fn transfer(&mut self, f: Named, t: Named, n: u64) -> Res {
        let a = &self.accounts[f.index];
        sure(f.signer && f.writable && t.writable && a.data.is_empty() && a.owner == SYSTEM && f.index != t.index, Refused::Rule)?;
        let left = a.lamports.checked_sub(n).ok_or(Refused::Amount)?;
        let more = self.accounts[t.index].lamports.checked_add(n).ok_or(Refused::Amount)?;
        (self.accounts[f.index].lamports, self.accounts[t.index].lamports) = (left, more);
        Ok(())
    }

    fn allocate(&mut self, ix: &Instr<'_>, r: Named, space: u64) -> Res {
        let a = &self.accounts[r.index];
        sure(r.signer && a.data.is_empty() && a.owner == SYSTEM, Refused::Rule)?;
        let mut data = Data::empty();
        sure(space <= MAX_LEN, Refused::Limit)?;
        data.resize(space)?;
        self.put_data(ix, r, data)
    }

    fn assign(&mut self, ix: &Instr<'_>, r: Named, owner: Dg) -> Res {
        sure(self.accounts[r.index].owner == owner || r.signer, Refused::Rule)?;
        self.put_owner(ix, r, owner)
    }
}

// --- Records ---

struct Chunk<'a> {
    va: u64,
    bytes: Bytes<'a>,
}

/// One syscall that the run states and does not compute (Lean `CallRecord`).
pub struct Record<'a> {
    pub number: u32,
    pub spent: u64,
    units: u64,
    args: [u64; 5],
    reads: Vec<Chunk<'a>>,
    writes: Vec<Chunk<'a>>,
    r0: u64,
}

impl<'a> Record<'a> {
    /// The next record of a run's cells, `None` at their end.
    pub fn next(t: &mut Tape<'a>) -> Res<Option<Self>> {
        let &[number, spent] = t.words()?;
        if t.0.is_empty() {
            return sure([number, spent] == [0; 2], Refused::Shape).map(|()| None);
        }
        let &[units, a, b, c, d, e] = t.words()?;
        let mut r = Record {
            number: u32::try_from(number).map_err(|_| Refused::Shape)?,
            spent,
            units,
            args: [a, b, c, d, e],
            reads: Vec::new(),
            writes: Vec::new(),
            r0: 0,
        };
        loop {
            let &[va, tag] = t.words()?;
            let len = tag & (u64::MAX >> 2);
            let side = match tag >> 62 {
                0 if tag == 0 => {
                    r.r0 = va;
                    return Ok(Some(r));
                }
                1 => &mut r.reads,
                2 => &mut r.writes,
                _ => return Err(Refused::Shape),
            };
            sure(len != 0 && len < 1 << 32 && va.checked_add(len).is_some(), Refused::Shape)?;
            let words = t.take(2 * (len as usize).div_ceil(16))?;
            // The last cell of the bytes ends in zeros: another has the digest of no record.
            let bytes = Bytes { words, at: 0, len: len as usize };
            let (last, over) = (words[words.len() - 1], words[words.len() - 2]);
            sure(
                match len % 16 {
                    0 => true,
                    n @ 1..=8 => last == 0 && (n == 8 || over >> (8 * n) == 0),
                    n => last >> (8 * (n - 8)) == 0,
                },
                Refused::Shape,
            )?;
            side.push(Chunk { va, bytes });
        }
    }

    pub fn invokes(&self) -> bool {
        matches!(self.number, INVOKE_C | INVOKE_RUST)
    }

    /// Whether the record is what the runtime answers to a question about the rent, or for an address of a program.
    pub fn answered(&self, roots: &mut Tape<'a>) -> Res {
        match self.number {
            GET_RENT | GET_SYSVAR => self.answers_rent(),
            CREATE_ADDRESS | FIND_ADDRESS => self.answers_address(roots),
            _ => Err(Refused::Record),
        }
    }

    fn answers_rent(&self) -> Res {
        let [a, b, from, n, _] = self.args;
        let [write] = &self.writes[..] else { return Err(Refused::Record) };
        let (units, to, from, n) = if self.number == GET_RENT {
            sure(a % 8 == 0 && self.reads.is_empty(), Refused::Record)?;
            (124, a, 0, 24)
        } else {
            sure(from.checked_add(n).is_some_and(|e| n != 0 && e <= RENT.len() as u64), Refused::Record)?;
            let [id] = &self.reads[..] else { return Err(Refused::Record) };
            sure(id.va == a && id.bytes.len == 32 && id.bytes.key(0) == dg(&RENT_ID), Refused::Record)?;
            (100 + (n / 250).max(10), b, from as usize, n as usize)
        };
        let same = (0..n).all(|i| write.bytes.byte(i) == RENT.get(from + i).copied().unwrap_or(0));
        sure(self.units == units && self.r0 == 0 && write.va == to && write.bytes.len == n && same, Refused::Record)
    }

    /// `sol_create_program_address` and `sol_try_find_program_address`: the slices they read, each in a chunk of its own in their
    /// order, and what they write.
    fn answers_address(&self, roots: &mut Tape<'a>) -> Res {
        let [descs, count, program, out, bump_out] = self.args;
        let find = self.number == FIND_ADDRESS;
        sure(count <= if find { 15 } else { 16 } && (count == 0 || descs % 8 == 0), Refused::Record)?;
        let mut left = self.reads.iter();
        let mut next = |va: u64, n: u64| -> Res<Bytes<'a>> {
            if n == 0 {
                return Ok(Bytes::EMPTY);
            }
            let c = left.next().ok_or(Refused::Record)?;
            sure(c.va == va && c.bytes.len as u64 == n, Refused::Record)?;
            Ok(c.bytes)
        };
        let d = next(descs, 16 * count)?;
        let mut seeds = Vec::with_capacity(count as usize + 1);
        for i in 0..count as usize {
            let (at, n) = (d.word(16 * i), d.word(16 * i + 8));
            sure(n <= 32, Refused::Record)?;
            seeds.push(next(at, n)?);
        }
        let program = next(program, 32)?.key(0);
        sure(left.next().is_none(), Refused::Record)?;
        let wrote = |i: usize, va: u64, n: usize| self.writes.get(i).filter(|w| w.va == va && w.bytes.len == n).ok_or(Refused::Record);
        if !find {
            sure(self.units == ADDRESS_UNITS, Refused::Record)?;
            let h = derive(&seeds, None, &program);
            return if on_curve(&h, roots)? {
                sure(self.r0 == 1 && self.writes.is_empty(), Refused::Address)
            } else {
                sure(self.r0 == 0 && self.writes.len() == 1 && wrote(0, out, 32)?.bytes.key(0) == h, Refused::Address)
            };
        }
        for bump in (1..=255u8).rev() {
            let h = derive(&seeds, Some(bump), &program);
            if on_curve(&h, roots)? {
                continue;
            }
            sure(self.r0 == 0 && self.units == ADDRESS_UNITS * (256 - bump as u64), Refused::Record)?;
            // The runtime compares the offsets in their regions, whatever the regions.
            let (o, b) = (out as u32 as u64, bump_out as u32 as u64);
            sure(b < o || o + 32 <= b, Refused::Record)?;
            return sure(
                self.writes.len() == 2 && wrote(0, out, 32)?.bytes.key(0) == h && wrote(1, bump_out, 1)?.bytes.byte(0) == bump,
                Refused::Address,
            );
        }
        Err(Refused::Address)
    }

    /// The slice `[va, va + n)`, in a chunk that the record read. `near` is where the last was.
    fn slice(&self, va: u64, n: u64, align: u64, near: &mut usize) -> Res<Bytes<'a>> {
        if n == 0 {
            return Ok(Bytes::EMPTY);
        }
        sure(va % align == 0, Refused::Pointer)?;
        let end = va.checked_add(n).ok_or(Refused::Pointer)?;
        for k in 0..self.reads.len() {
            // The next chunk first: that is where a slice is that was not read before.
            let i = (*near + 1 + k) % self.reads.len();
            let c = &self.reads[i];
            if c.va <= va && end <= c.va + c.bytes.len as u64 {
                *near = i;
                return c.bytes.part((va - c.va) as usize, n as usize);
            }
        }
        Err(Refused::Record)
    }
}

fn derive(seeds: &[Bytes<'_>], bump: Option<u8>, program: &Dg) -> Dg {
    let mut h = Sha256::new();
    for s in seeds {
        for i in (0..s.len).step_by(8) {
            h.update(&s.word(i).to_le_bytes()[..(s.len - i).min(8)]);
        }
    }
    if let Some(b) = bump {
        h.update([b]);
    }
    program.iter().for_each(|w| h.update(w.to_le_bytes()));
    h.update(b"ProgramDerivedAddress");
    dg(&<[u8; 32]>::from(h.finalize()))
}

fn on_curve(h: &Dg, roots: &mut Tape<'_>) -> Res<bool> {
    curve::shows(h, roots.words()?).ok_or(Refused::Address)
}

// --- An invocation ---

/// Where an account is in the caller's input.
#[derive(Clone, Copy, Debug)]
pub struct Place {
    pub key: u64,
    pub len: u64,
}

impl Place {
    fn owner(&self) -> u64 {
        self.key + 32
    }
    fn lamports(&self) -> u64 {
        self.key + 64
    }
    fn data(&self) -> u64 {
        self.key + 80
    }
}

struct Seen {
    pos: usize,
    writable: bool,
    len_at: u64,
    claimed: u64,
}

fn charge(left: &mut u64, n: u64) -> Res {
    *left = left.checked_sub(n).ok_or(Refused::Units)?;
    Ok(())
}

/// The invocation that the record of the instruction `ix` states, when the runtime makes it. `places` are the caller's accounts in its
/// input, `left` the units it has, and `callee` runs the instruction it asks for, which is on top of the stack then.
pub fn invoke<'a>(
    txn: &mut Txn<'a>, ix: &Instr<'a>, places: &[Place], r: &Record<'a>, mut left: u64, roots: &mut Tape<'a>,
    callee: &mut dyn FnMut(&mut Txn<'a>, &Instr<'a>, u64) -> Res<u64>,
) -> Res {
    let c = r.number == INVOKE_C;
    let had = left;
    let near = &mut r.reads.len().saturating_sub(1);
    let [instr_va, infos_va, infos, seeds_va, seeds] = r.args;
    charge(&mut left, 946)?;

    // The instruction.
    let h = r.slice(instr_va, if c { 40 } else { 80 }, 8, near)?;
    let w = |i: usize| h.word(8 * i);
    let (program, metas, data) = if c {
        (r.slice(w(0), 32, 1, near)?.key(0), (w(1), w(2)), (w(3), w(4)))
    } else {
        (h.key(48), (w(0), w(2)), (w(3), w(5)))
    };
    let (size, align) = if c { (16, 8) } else { (34, 1) };
    sure(metas.1 <= 255 && data.1 <= 10 * 1024, Refused::Limit)?;
    charge(&mut left, data.1 / 250 + metas.1 * 34 / 250)?;
    let raw = r.slice(metas.0, metas.1 * size, align, near)?;
    let mut asked: Vec<Named> = Vec::with_capacity(metas.1 as usize);
    let find = |k: &Dg| txn.keys.iter().position(|x| x == k).ok_or(Refused::Account);
    for i in 0..metas.1 as usize {
        let at = size as usize * i;
        let (signer, writable) = if c { (raw.byte(at + 9), raw.byte(at + 8)) } else { (raw.byte(at + 32), raw.byte(at + 33)) };
        sure(signer <= 1 && writable <= 1, Refused::Record)?;
        let key = if c { r.slice(raw.word(at), 32, 1, near)?.key(0) } else { raw.key(at) };
        asked.push(Named { index: find(&key)?, writable: writable == 1, signer: signer == 1 });
    }
    let data = r.slice(data.0, data.1, 1, near)?;

    // Who signs beside the caller's signers: the addresses that seeds derive of the caller.
    let mut signers = Vec::new();
    sure(seeds <= 16, Refused::Limit)?;
    let all = r.slice(seeds_va, 16 * seeds, 8, near)?;
    for i in 0..seeds as usize {
        let (at, n) = (all.word(16 * i), all.word(16 * i + 8));
        sure(n <= 16, Refused::Limit)?;
        let descs = r.slice(at, 16 * n, 8, near)?;
        let mut parts = Vec::with_capacity(n as usize);
        for j in 0..n as usize {
            let (p, k) = (descs.word(16 * j), descs.word(16 * j + 8));
            sure(k <= 32, Refused::Limit)?;
            parts.push(r.slice(p, k, 1, near)?);
        }
        let a = derive(&parts, None, &txn.keys[ix.program]);
        sure(!on_curve(&a, roots)?, Refused::Address)?;
        signers.push(a);
    }

    // With no more than the caller's privileges.
    let program = find(&program)?;
    let mut accounts: Vec<Named> = Vec::with_capacity(asked.len());
    let mut in_caller = Vec::with_capacity(asked.len());
    for a in &asked {
        let mut a = *a;
        for b in asked.iter().filter(|b| b.index == a.index) {
            a.writable |= b.writable;
            a.signer |= b.signer;
        }
        let pos = ix.accounts.iter().position(|x| x.index == a.index).ok_or(Refused::Account)?;
        let have = ix.accounts[pos];
        sure(!a.writable || have.writable, Refused::Privilege)?;
        sure(!a.signer || have.signer || signers.contains(&txn.keys[a.index]), Refused::Privilege)?;
        accounts.push(a);
        in_caller.push(pos);
    }
    sure(ix.accounts.iter().any(|a| a.index == program), Refused::Account)?;
    let next = Instr { program, accounts, data };

    // The caller's copies of the accounts.
    let size: u64 = if c { 56 } else { 48 };
    sure(infos <= 255, Refused::Limit)?;
    sure(infos_va.saturating_add(infos * size) < INPUT, Refused::Pointer)?;
    charge(&mut left, infos * 80 / 250)?;
    let raw = r.slice(infos_va, infos * size, 8, near)?;
    let mut keys = Vec::with_capacity(infos as usize);
    for i in 0..infos as usize {
        keys.push(r.slice(raw.word(size as usize * i), 32, 1, near)?.key(0));
    }
    let mut seen: Vec<Seen> = Vec::new();
    for (i, a) in next.accounts.iter().enumerate() {
        if next.accounts[..i].iter().any(|e| e.index == a.index) {
            continue;
        }
        if txn.accounts[a.index].executable {
            charge(&mut left, txn.accounts[a.index].data.len() / 250)?;
            continue;
        }
        let j = keys.iter().position(|k| *k == txn.keys[a.index]).ok_or(Refused::Account)?;
        let p = &places[in_caller[i]];
        let info = infos_va + j as u64 * size;
        let w = |k: usize| raw.word(size as usize * j + 8 * k);
        let outside = |va: u64| sure(va < INPUT, Refused::Pointer);
        let cell = |rc: u64| rc.wrapping_add(24);
        sure(w(0) == p.key && w(if c { 4 } else { 3 }) == p.owner(), Refused::Pointer)?;
        let lamports = if c {
            w(1)
        } else {
            outside(cell(w(1)))?;
            r.slice(cell(w(1)), 8, 8, near)?.word(0)
        };
        sure(lamports == p.lamports(), Refused::Pointer)?;
        // They are in the input, which is writable, and in the record.
        r.slice(lamports, 8, 8, near)?;
        r.slice(p.owner(), 32, 1, near)?;
        let (data, len_at) = if c {
            (w(3), info + 16)
        } else {
            outside(cell(w(2)))?;
            (r.slice(cell(w(2)), 16, 8, near)?.word(0), cell(w(2)).saturating_add(8))
        };
        sure(data == p.data(), Refused::Pointer)?;
        outside(len_at)?;
        sure(len_at >= STACK, Refused::Pointer)?;
        let claimed = r.slice(len_at, 8, 1, near)?.word(0);
        sure(claimed <= p.len + MAX_INCREASE, Refused::Limit)?;
        r.slice(data, claimed, 1, near)?;
        charge(&mut left, claimed / 250)?;
        seen.push(Seen { pos: in_caller[i], writable: a.writable, len_at, claimed });
    }

    // What the caller changed, under its own rights.
    for s in &seen {
        let (p, a) = (&places[s.pos], ix.accounts[s.pos]);
        txn.set_lamports(ix, a, r.slice(p.lamports(), 8, 1, near)?.word(0))?;
        let data = r.slice(p.data(), s.claimed, 1, near)?;
        let words = data.aligned().ok_or(Refused::Pointer)?;
        if !txn.accounts[a.index].data.equals(s.claimed, words)? {
            txn.put_data(ix, a, Data::whole(s.claimed, words))?;
        }
        txn.put_owner(ix, a, r.slice(p.owner(), 32, 1, near)?.key(0))?;
    }
    txn.push(&next)?;
    let used = callee(txn, &next, left)?;
    charge(&mut left, used)?;
    txn.pop()?;

    // What the callee changed, in the order in which the runtime writes it back.
    let mut writes = r.writes.iter();
    let mut wrote = |va: u64, len: u64| {
        let w = writes.next().ok_or(Refused::Record)?;
        sure(w.va == va && w.bytes.len as u64 == len, Refused::Record)?;
        Ok(w.bytes)
    };
    for s in seen.iter().filter(|s| s.writable) {
        let (p, a) = (&places[s.pos], &txn.accounts[ix.accounts[s.pos].index]);
        sure(wrote(p.lamports(), 8)?.word(0) == a.lamports, Refused::Record)?;
        sure(wrote(p.owner(), 32)?.key(0) == a.owner, Refused::Record)?;
        let post = a.data.len();
        sure(post <= p.len + MAX_INCREASE, Refused::Limit)?;
        if s.claimed != post {
            if post < s.claimed {
                let cut = wrote(p.data() + post, s.claimed - post)?;
                sure((0..cut.len).step_by(8).all(|i| cut.word(i) == 0), Refused::Record)?;
            }
            r.slice(p.data(), post, 1, near)?;
            sure(wrote(s.len_at, 8)?.word(0) == post, Refused::Record)?;
            sure(wrote(p.data() - 8, 8)?.word(0) == post, Refused::Record)?;
        }
        if post != 0 {
            let words = wrote(p.data(), post)?.aligned().ok_or(Refused::Pointer)?;
            sure(a.data.equals(post, words)?, Refused::Record)?;
        }
    }
    sure(writes.next().is_none() && r.r0 == 0 && r.units == had - left, Refused::Record)
}

/// What a program's account is to the programs of a transaction.
pub fn program_account(owner: Dg) -> Account {
    Account { owner, lamports: 1, executable: true, data: Data::empty() }
}

pub fn wallet(lamports: u64) -> Account {
    Account { owner: ZERO, lamports, executable: false, data: Data::empty() }
}
