// SPDX-License-Identifier: AGPL-3.0-or-later
//! What a private child's operator keeps and runs: its accounts whole, its programs, and the transactions of its users.
//!
//! [`Message`] is what a user signs, by the leg of their account in the transaction: which accounts it names, who signs, and the instructions. [`perform`] carries it out on
//! the accounts as `sbpf_zk_exec::cpi` runs programs, invocations and all, and keeps what the proofs are of. [`transcript`] writes that for the runtime.

use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use dsig_solana_wire::ledger_run::{Crossing, LIMIT};
use private_runtime::data::{Data, PAGE, commitment, pages_of};
pub use private_runtime::{EXIT, SYSTEM};
use private_runtime::{UNITS, wire};

use super::super::shielded_amm::bytes;
use super::super::step::{Moves, Root, short, wide};
use super::super::{Account, solana_key};
use crate::sbpf_zk_exec::cpi::{self, CpiError, Instr, InstrAccount, Program, RENT, Reserved, SbpfCallRecord, Txn};
use crate::sbpf_zk_exec::{SBPF_MM_INPUT_START, SbpfShardInput, SbpfZkError, SparsePublicIo, address, host, recorded_calls, trace_run};

/// The runtime's host outside the book.
pub(crate) struct Native;

impl private_runtime::Host for Native {
    fn chain(&self, state: &Root, blocks: &[Root]) -> Root {
        host::chain(state, blocks)
    }
}

/// An address as four words.
pub fn root_of(address: &[u8; 32]) -> Root {
    short(&solana_key(address))
}

/// A program of the child: sBPF, at the address that its code has.
#[derive(Clone, Debug)]
pub struct App {
    pub program: Program,
    address: Root,
}

impl App {
    pub fn new(program: Program) -> Self {
        let version = program.version();
        let layout = crate::sbpf_zk_exec::SbpfLayout::for_version(version, 0);
        let address = private_runtime::address_of(&Native, &program.sparse_image().digest(&layout), version.as_u64());
        App { program, address }
    }

    /// A program as `cargo build-sbf --arch v3` writes it.
    pub fn from_elf(elf: &[u8]) -> Option<Self> {
        Program::from_elf(elf).map(Self::new)
    }

    pub fn address(&self) -> Root {
        self.address
    }

    fn image(&self) -> Root {
        self.program.sparse_image().digest(&crate::sbpf_zk_exec::SbpfLayout::for_version(self.program.version(), 0))
    }
}

/// A Solana account of the child, whole.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Held {
    pub owner: Root,
    pub lamports: u64,
    pub data: Vec<u8>,
}

impl Held {
    fn pages(&self) -> Data {
        let word = |c: &[u8]| {
            let mut b = [0; 8];
            b[..c.len()].copy_from_slice(c);
            u64::from_le_bytes(b)
        };
        Data::whole(self.data.len() as u64, &self.data.chunks(8).map(word).collect::<Vec<_>>())
    }

    /// The account as the child's ledger has it: its lamports, and the digest of its owner and data.
    pub fn account(&self) -> Account {
        let d = self.pages();
        let root = || d.digest(&Native, private_runtime::data::depth_of(d.len()), 0);
        let data = commitment(&Native, &self.owner, &d, root).expect("all of the account is there");
        Account::Svm { lamports: self.lamports, token: None, data: wide(&data) }
    }
}

#[derive(Clone, Debug)]
pub struct Meta {
    pub key: Root,
    pub signer: bool,
    pub writable: bool,
}

/// An instruction over the message's accounts, by their places.
#[derive(Clone, Debug)]
pub struct Ix {
    pub program: usize,
    pub accounts: Vec<u8>,
    pub data: Vec<u8>,
}

/// What a user signs. The salt is theirs, and keeps the message's digest from telling what is in it.
#[derive(Clone, Debug)]
pub struct Message {
    pub salt: Root,
    pub fee: u64,
    pub accounts: Vec<Meta>,
    pub instructions: Vec<Ix>,
}

fn packed(b: &[u8]) -> impl Iterator<Item = u64> + '_ {
    b.chunks(8).map(|c| {
        let mut w = [0; 8];
        w[..c.len()].copy_from_slice(c);
        u64::from_le_bytes(w)
    })
}

impl Message {
    fn blocks(&self) -> Vec<Root> {
        let bits = |f: fn(&Meta) -> bool| self.accounts.iter().enumerate().map(|(i, a)| (f(a) as u64) << i).sum::<u64>();
        let mut w = self.salt.to_vec();
        w.extend([self.accounts.len() as u64 | (self.instructions.len() as u64) << 32, bits(|a| a.signer), bits(|a| a.writable), self.fee]);
        w.extend(self.accounts.iter().flat_map(|a| a.key));
        for i in &self.instructions {
            w.extend([i.program as u64 | (i.accounts.len() as u64) << 32, i.data.len() as u64]);
            w.extend(packed(&i.accounts).chain(packed(&i.data)));
        }
        w.resize(w.len().next_multiple_of(4), 0);
        w.as_chunks::<4>().0.to_vec()
    }

    /// The salt of the ledger's transaction.
    pub fn digest(&self) -> Root {
        private_runtime::message_digest(&Native, &self.blocks())
    }
}

/// A run of a program, as its proof is of it, and what the runtime is shown of it.
#[derive(Clone, Debug)]
pub struct RunOf {
    pub input: SbpfShardInput,
    pub program: Program,
    words: Vec<Root>,
    tape: Vec<SbpfCallRecord>,
    /// A root for each digest that the run's invocations and searches derive.
    curve: Vec<Root>,
}

enum Shown {
    Absent,
    Held { was: Held, pages: BTreeSet<u32> },
    Leg { commitment: Root, offered: u64 },
    Program(usize),
    Rule,
}

/// A transaction carried out.
pub struct Performed {
    message: Message,
    shown: Vec<Shown>,
    images: Vec<(Root, u64)>,
    pub runs: Vec<RunOf>,
    /// The accounts it writes, in the message's order, as they are after.
    pub writes: Vec<(Root, Held)>,
    /// The accounts of keys that it names, and what each gains.
    pub legs: Vec<(Root, Moves)>,
    pub exits: Vec<Crossing>,
}

impl Performed {
    /// The writes as the ledger's transaction has them.
    pub fn ledger_writes(&self) -> Vec<(Root, Account)> {
        self.writes.iter().map(|(k, h)| (*k, h.account())).collect()
    }
}

struct Runner<'a> {
    apps: &'a [App],
    runs: Vec<Option<RunOf>>,
    /// The pages of each account that a run touches, and the accounts that are opened whole.
    pages: BTreeMap<usize, BTreeSet<u32>>,
    whole: BTreeSet<usize>,
}

fn why(e: impl std::fmt::Debug) -> String {
    format!("{e:?}")
}

impl Runner<'_> {
    /// Run the instruction on top of the stack. It stays there.
    fn run(&mut self, txn: &Txn, instr: &Instr, units: u64) -> Result<(Txn, u64), SbpfZkError> {
        let key = txn.keys[instr.program];
        let app = self.apps.iter().find(|a| bytes(&a.address) == key).ok_or(SbpfZkError::Cpi(CpiError::Callee("unknown program")))?.clone();
        let place = self.runs.len();
        self.runs.push(None);
        let mut callee = |t: &Txn, i: &Instr, u: u64| {
            self.whole.extend(i.accounts.iter().filter(|a| !t.accounts[a.index].executable).map(|a| a.index));
            if t.keys[i.program] == cpi::SYSTEM_PROGRAM {
                return cpi::rule(t, i, u);
            }
            self.run(t, i, u).map_err(|e| match e {
                SbpfZkError::Cpi(e) => e,
                _ => CpiError::Callee("its run fails"),
            })
        };
        let (input, after, used) = cpi::run_program(&app.program, txn, instr, units, (&Reserved::runtime(), Some(&RENT)), &mut callee)?;
        let trace = trace_run(&input)?;
        let tape = recorded_calls(&trace);
        let mut curve = Vec::new();
        for r in &tape {
            if cpi::asks_address(r.number) {
                let roots = address::roots(&input, r).ok_or(SbpfZkError::InvalidBytecode("a search that finds no address"))?;
                curve.extend(roots.iter().map(root_of));
            } else if !cpi::asks_sysvar(r.number) {
                for k in cpi::signers_of(r, &key).map_err(SbpfZkError::Cpi)? {
                    curve.push(root_of(&address::shown_by(&k).ok_or(SbpfZkError::InvalidBytecode("a digest without a root"))?));
                }
            }
        }
        // The pages of data that the run touches.
        let places = cpi::serialize(txn, instr).map_err(SbpfZkError::Cpi)?.places;
        for (a, p) in instr.accounts.iter().zip(&places) {
            let end = p.data + (p.len as u64).next_multiple_of(8);
            let touched = trace.slots.iter().filter(|s| (p.data..end).contains(&s.addr)).map(|s| ((s.addr - p.data) / (8 * PAGE as u64)) as u32);
            self.pages.entry(a.index).or_default().extend(touched);
        }
        debug_assert!(places.iter().all(|p| p.key >= SBPF_MM_INPUT_START));
        let words = trace.slots.iter().enumerate().map(|(i, s)| [s.addr, s.pre_val, s.post_val, i as u64]).collect();
        self.runs[place] = Some(RunOf { input, program: app.program, words, tape, curve });
        Ok((after, used))
    }
}

/// Carry out `message` on the accounts `held`, by the programs `apps`. `legs` are the accounts of keys that it names: the commitment of each, and the lamports
/// that its holder offers, of which the programs see no more.
pub fn perform(message: Message, held: &BTreeMap<Root, Held>, legs: &BTreeMap<Root, (Root, u64)>, apps: &[App]) -> Result<Performed, String> {
    let keys: Vec<Root> = message.accounts.iter().map(|a| a.key).collect();
    let program = |owner: [u8; 32]| cpi::Account { lamports: 1, data: vec![], owner, executable: true };
    let wallet = |lamports| cpi::Account { lamports, data: vec![], owner: cpi::SYSTEM_PROGRAM, executable: false };
    let (mut shown, mut accounts) = (Vec::new(), Vec::new());
    for k in &keys {
        let (s, a) = if *k == SYSTEM || *k == EXIT {
            (Shown::Rule, program([2; 32]))
        } else if let Some(i) = apps.iter().position(|a| a.address == *k) {
            (Shown::Program(i), program([2; 32]))
        } else if let Some((commitment, offered)) = legs.get(k) {
            (Shown::Leg { commitment: *commitment, offered: *offered }, wallet(*offered))
        } else if let Some(h) = held.get(k) {
            let a = cpi::Account { lamports: h.lamports, data: h.data.clone(), owner: bytes(&h.owner), executable: false };
            (Shown::Held { was: h.clone(), pages: BTreeSet::new() }, a)
        } else {
            (Shown::Absent, wallet(0))
        };
        shown.push(s);
        accounts.push(a);
    }
    let payer = shown.iter().position(|s| matches!(s, Shown::Leg { .. })).ok_or("nobody who signs")?;
    let take = |a: &mut cpi::Account, n: u64| {
        a.lamports = a.lamports.checked_sub(n).ok_or("more lamports than are offered")?;
        Ok::<_, String>(())
    };
    take(&mut accounts[payer], message.fee)?;
    let mut txn = Txn { keys: keys.iter().map(bytes).collect(), accounts, stack: vec![], trace: 0, resize: 0, came: None };
    let mut r = Runner { apps, runs: vec![], pages: BTreeMap::new(), whole: BTreeSet::new() };
    let mut exits = Vec::new();
    for ix in &message.instructions {
        let named = |i: &u8| {
            let m = message.accounts.get(*i as usize).ok_or("an instruction names an account that the message does not")?;
            Ok::<_, String>(InstrAccount { index: *i as usize, writable: m.writable, signer: m.signer })
        };
        let accounts = ix.accounts.iter().map(named).collect::<Result<Vec<_>, _>>()?;
        if keys.get(ix.program) == Some(&EXIT) {
            let (from, w) = (accounts.first().ok_or("an exit of nobody's")?.index, packed(&ix.data).collect::<Vec<_>>());
            let &[a, b, c, d, n] = &w[..] else { return Err("an exit of another form".into()) };
            take(&mut txn.accounts[from], n)?;
            exits.push(Crossing::value([a, b, c, d], n));
            continue;
        }
        let instr = Instr { program: ix.program, accounts, data: ix.data.clone() };
        txn.push(&instr).map_err(why)?;
        txn = if keys[ix.program] == SYSTEM { cpi::rule(&txn, &instr, UNITS).map_err(why)?.0 } else { r.run(&txn, &instr, UNITS).map_err(why)?.0 };
        txn.pop().map_err(why)?;
    }

    let (mut writes, mut moved) = (Vec::new(), Vec::new());
    for (i, (s, a)) in shown.iter_mut().zip(&txn.accounts).enumerate() {
        let mut now = Held { owner: root_of(&a.owner), lamports: a.lamports, data: a.data.clone() };
        if now.lamports == 0 {
            now = Held::default();
        }
        match s {
            Shown::Absent => writes.push((keys[i], now)),
            Shown::Held { was, pages } => {
                let n = pages_of(was.data.len() as u64);
                if r.whole.contains(&i) || (was.owner, was.data.len()) != (now.owner, now.data.len()) {
                    pages.extend(0..n);
                } else {
                    pages.extend(r.pages.remove(&i).unwrap_or_default());
                }
                writes.push((keys[i], now));
            }
            Shown::Leg { offered, .. } => {
                if a.owner != cpi::SYSTEM_PROGRAM || !a.data.is_empty() || a.lamports.max(*offered) >= LIMIT {
                    return Err("an account under a key that a program took".into());
                }
                moved.push((keys[i], Moves { lamports: a.lamports.wrapping_sub(*offered) as i64, ..Moves::default() }));
            }
            Shown::Program(_) | Shown::Rule => {}
        }
    }
    let images = apps.iter().map(|a| (a.image(), a.program.version().as_u64())).collect();
    let runs = r.runs.into_iter().map(|r| r.expect("a run that ended")).collect();
    Ok(Performed { message, shown, images, runs, writes, legs: moved, exits })
}

/// What the runtime is given of `performed`, whose runs have the roots of `ios`, and those past them (`private_runtime::run`).
pub(super) fn transcript(inst: &Root, slot: u64, performed: &[Performed], ios: &[SparsePublicIo]) -> Vec<u64> {
    // The programs of all, each once.
    let mut images: Vec<(Root, u64)> = Vec::new();
    let mut place = |x: (Root, u64)| {
        images.iter().position(|y| *y == x).unwrap_or_else(|| {
            images.push(x);
            images.len() - 1
        }) as u64
    };
    let mut body: Vec<u64> = Vec::new();
    let mut left = ios.iter();
    for p in performed {
        let m = p.message.blocks();
        body.push(m.len() as u64);
        body.extend(m.as_flattened());
        for s in &p.shown {
            match s {
                Shown::Absent => body.push(wire::ABSENT),
                Shown::Rule => body.push(wire::RULE),
                Shown::Program(i) => body.extend([wire::PROGRAM, place(p.images[*i])]),
                Shown::Leg { commitment, offered } => {
                    body.push(wire::LEG);
                    body.extend(commitment);
                    body.push(*offered);
                }
                Shown::Held { was, pages } => {
                    body.push(wire::HELD);
                    body.extend(was.owner);
                    let all = was.pages();
                    let page = |i: u32| Rc::new(std::array::from_fn(|w| all.word(i as usize * PAGE + w, &mut 0).expect("all of it is there")));
                    let open: Vec<(u32, Rc<[u64; PAGE]>)> = pages.iter().map(|i| (*i, page(*i))).collect();
                    let some = Data::new(all.len(), open.clone()).expect("pages of the account");
                    let bare = was.owner == SYSTEM && was.data.is_empty();
                    let beside = if bare { vec![] } else { some.root(&Native, &mut |l, i| all.digest(&Native, l, i)).expect("all of it is there").1 };
                    body.extend([was.lamports, all.len(), open.len() as u64, beside.len() as u64]);
                    for (i, p) in &open {
                        body.push(*i as u64);
                        body.extend(p.iter());
                    }
                    body.extend(beside.iter().flat_map(|b| b.2));
                }
            }
        }
        for (r, io) in p.runs.iter().zip(left.by_ref()) {
            let cells = cpi::tape_cells(&r.tape);
            body.extend([io.cu_used, r.words.len() as u64, cells.len() as u64, r.curve.len() as u64]);
            body.extend(io.salt);
            body.extend(r.words.as_flattened());
            body.extend(cells.as_flattened());
            body.resize(body.len() + 2 * (cells.len() % 2), 0);
            body.extend(r.curve.as_flattened());
        }
    }
    let mut t = vec![wire::MAGIC, ios.len() as u64, images.len() as u64, performed.len() as u64, slot, 0, 0, 0];
    t.extend(inst);
    t.extend(ios.iter().flat_map(SparsePublicIo::settled_root));
    t.extend(images.iter().flat_map(|(d, v)| [d[0], d[1], d[2], d[3], *v, 0, 0, 0]));
    t.extend(body);
    t
}
