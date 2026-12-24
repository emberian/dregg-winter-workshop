// SPDX-License-Identifier: AGPL-3.0-or-later
//! The transactions of a transcript, one after another, and what is published of them.

use alloc::rc::Rc;
use alloc::vec::Vec;

use dsig_solana_wire::ledger_run::{Crossing, LIMIT, VALUE};

use crate::data::{Beside, Data, PAGE, commitment};
use crate::invoke::{Account, INPUT, Instr, Named, Place, Record, Txn, invoke, program_account, wallet};
use crate::wire::{ABSENT, Bytes, HELD, LEG, MAGIC, PROGRAM, RULE, Tape};
use crate::{Dg, EXIT, Host, LOADER, Refused, Res, SYSTEM, UNITS, ZERO, address_of, message_digest, sure};

/// `"SBPFSPRS"`, `"SBPFREGS"` and `"SBPFCALL"`, the tags of a run's root.
const DOM_SPARSE: u64 = 0x5342_5046_5350_5253;
const DOM_REGS: u64 = 0x5342_5046_5245_4753;
const DOM_CALLS: u64 = 0x5342_5046_4341_4C4C;
const STACK_TOP: u64 = 2 << 32;
const FRAME: u64 = 4_096;
/// Accounts a message may name.
const MAX_ACCOUNTS: usize = 64;

/// A program of the transcript.
struct Program {
    image: Dg,
    version: u64,
    address: Dg,
}

struct Batch<'a, H> {
    h: &'a H,
    programs: Vec<Program>,
    /// The roots that no run had yet.
    roots: &'a [Dg],
}

/// Check the transcript and give the digest of the instance's name, of its claims and of the runs' roots. The roots are as many as are
/// published; those past the last run may be of any runs.
pub fn run(h: &impl Host, transcript: &[u64]) -> Res<Dg> {
    let mut t = Tape(transcript);
    sure(t.word()? == MAGIC, Refused::Shape)?;
    let (roots, programs, transactions, slot) = (t.count()?, t.count()?, t.count()?, t.word()?);
    sure(t.take(3)?.iter().all(|w| *w == 0), Refused::Shape)?;
    let inst = *t.words::<4>()?;
    let roots = t.blocks(roots)?;
    let mut b = Batch { h, programs: Vec::with_capacity(programs), roots };
    for _ in 0..programs {
        let (image, &[version, _, _, _]) = (*t.words::<4>()?, t.words::<4>()?);
        sure(version < 4, Refused::Start)?;
        b.programs.push(Program { image, version, address: address_of(h, &image, version) });
    }
    let mut claims = ZERO;
    for _ in 0..transactions {
        let c = b.transaction(&mut t, slot)?;
        claims = h.join(&claims, &c);
    }
    sure(t.0.is_empty(), Refused::Shape)?;
    let head = h.chain(&ZERO, &[inst, claims]);
    Ok(if roots.is_empty() { head } else { h.chain(&head, roots) })
}

/// An account of the message, as the ledger has it before.
struct Before {
    kind: u64,
    commitment: Dg,
    beside: Beside,
    /// The lamports it has, or that its holder offers.
    lamports: u64,
}

impl<H: Host> Batch<'_, H> {
    /// The digest of the claim that a transaction leaves in the ledger (`Claim::Evidence`).
    fn transaction<'a>(&mut self, t: &mut Tape<'a>, slot: u64) -> Res<Dg> {
        let h = self.h;
        let blocks = t.count()?;
        let message = t.blocks(blocks)?;
        let tx_salt = message_digest(h, message);
        // Past its signer's salt: the numbers of accounts and instructions, who signs, what is written, the fee.
        let mut m = Tape(message.as_flattened());
        m.words::<4>()?;
        let &[head, signs, writes, fee] = m.words()?;
        let (n, count) = ((head & 0xFFFF_FFFF) as usize, (head >> 32) as usize);
        sure(n <= MAX_ACCOUNTS, Refused::Message)?;
        let keys = m.blocks(n)?;
        for (i, k) in keys.iter().enumerate() {
            sure(!keys[..i].contains(k), Refused::Message)?;
        }

        let mut before = Vec::with_capacity(n);
        let mut accounts = Vec::with_capacity(n);
        for (i, k) in keys.iter().enumerate() {
            let (signer, writable) = (signs >> i & 1 == 1, writes >> i & 1 == 1);
            let (b, a) = self.account(t, k)?;
            // Whose key is the ledger's to check, and what nothing may change.
            sure(signer == (b.kind == LEG) && (b.kind < PROGRAM || !writable), Refused::Privilege)?;
            before.push(b);
            accounts.push(a);
        }
        let mut txn = Txn::new(keys, accounts);
        // The first who signs pays the fee.
        let payer = before.iter().position(|b| b.kind == LEG).ok_or(Refused::Message)?;
        take(&mut txn.accounts[payer], fee)?;

        let mut exits = Vec::new();
        for _ in 0..count {
            let &[head, len] = m.words()?;
            let (program, named) = ((head & 0xFFFF_FFFF) as usize, (head >> 32) as usize);
            sure(program < n && named <= 255 && len <= 10 * 1024, Refused::Message)?;
            let of = Bytes { words: m.take(named.div_ceil(8))?, at: 0, len: named };
            let mut accounts = Vec::with_capacity(named);
            for i in 0..named {
                let index = of.byte(i) as usize;
                sure(index < n, Refused::Message)?;
                accounts.push(Named { index, writable: writes >> index & 1 == 1, signer: signs >> index & 1 == 1 });
            }
            let len = len as usize;
            let ix = Instr { program, accounts, data: Bytes { words: m.take(len.div_ceil(8))?, at: 0, len } };
            if keys[program] == EXIT {
                // The lamports of who signs, or of nobody.
                let from = *ix.accounts.first().ok_or(Refused::Message)?;
                sure(from.signer && from.writable && len == 40, Refused::Message)?;
                let (to, n) = (ix.data.key(0), ix.data.word(32));
                take(&mut txn.accounts[from.index], n)?;
                exits.push(Crossing::value(to, n));
                continue;
            }
            txn.push(&ix)?;
            self.instruction(t, &mut txn, &ix, UNITS)?;
            txn.pop()?;
        }
        sure(m.0.len() < 4 && m.0.iter().all(|w| *w == 0), Refused::Message)?;

        self.claim(keys, before, txn, &tx_salt, &exits, fee, slot)
    }

    fn account<'a>(&self, t: &mut Tape<'a>, key: &Dg) -> Res<(Before, Account)> {
        let h = self.h;
        let kind = t.word()?;
        let mut b = Before { kind, commitment: ZERO, beside: Beside::new(), lamports: 0 };
        let a = match kind {
            ABSENT => wallet(0),
            HELD => {
                let owner = *t.words::<4>()?;
                let &[lamports, len] = t.words()?;
                let (pages, mut beside) = (t.count()?, t.count()?);
                let mut shown = Vec::with_capacity(pages);
                for _ in 0..pages {
                    let i = u32::try_from(t.word()?).map_err(|_| Refused::Shape)?;
                    shown.push((i, Rc::new(*t.words::<PAGE>()?)));
                }
                let data = Data::new(len, shown)?;
                let mut kept = Beside::new();
                b.commitment = commitment(h, &owner, &data, || {
                    let mut next = |_, _| {
                        beside = beside.checked_sub(1).ok_or(Refused::Shape)?;
                        t.words::<4>().copied()
                    };
                    let (root, beside) = data.root(h, &mut next)?;
                    kept = beside;
                    Ok(root)
                })?;
                sure(beside == 0, Refused::Shape)?;
                b.beside = kept;
                b.lamports = lamports;
                Account { owner, lamports, executable: false, data }
            }
            LEG => {
                b.commitment = *t.words::<4>()?;
                b.lamports = t.word()?;
                wallet(b.lamports)
            }
            PROGRAM => {
                let p = self.programs.get(t.word()? as usize).ok_or(Refused::Shape)?;
                sure(p.address == *key, Refused::Account)?;
                program_account(LOADER)
            }
            RULE => {
                sure(*key == SYSTEM || *key == EXIT, Refused::Account)?;
                program_account(LOADER)
            }
            _ => return Err(Refused::Shape),
        };
        // An address is a program's exactly when it is shown as one.
        sure((*key != SYSTEM && *key != EXIT) || kind == RULE, Refused::Account)?;
        Ok((b, a))
    }

    /// The instruction on top of the stack. The units it takes.
    fn instruction<'a>(&mut self, t: &mut Tape<'a>, txn: &mut Txn<'a>, ix: &Instr<'a>, units: u64) -> Res<u64> {
        let key = txn.keys[ix.program];
        if key == SYSTEM {
            return txn.system(ix, units);
        }
        sure(txn.accounts[ix.program].executable, Refused::Account)?;
        let p = self.programs.iter().find(|p| p.address == key).ok_or(Refused::Account)?;
        let (image, version) = (p.image, p.version);
        let (&root, rest) = self.roots.split_first().ok_or(Refused::Root)?;
        self.roots = rest;

        // What the run's root is of.
        let &[cu, words, cells, curve] = t.words()?;
        sure(cu <= units, Refused::Units)?;
        let salt = *t.words::<4>()?;
        sure([words, cells, curve].iter().all(|n| *n <= t.0.len() as u64), Refused::Shape)?;
        let words = t.blocks(words as usize)?;
        let tape = t.blocks((cells as usize).div_ceil(2))?;
        let roots = t.take(4 * curve as usize)?;
        let tape_words = tape.as_flattened();
        sure(cells % 2 == 0 || tape_words[tape_words.len() - 2..] == [0; 2], Refused::Shape)?;
        let input = Input::new(txn, ix)?;
        sure(self.root(&image, version, input.len(), txn.height(), cu, words, tape, cells, &salt) == root, Refused::Root)?;

        // It began with the runtime's input, and left this in it.
        let after = input.after(txn, ix, words)?;
        let (mut tape, mut roots) = (Tape(&tape_words[..2 * cells as usize]), Tape(roots));
        while let Some(r) = Record::next(&mut tape)? {
            if !r.invokes() {
                r.answered(&mut roots)?;
                continue;
            }
            let left = units.checked_sub(r.spent).ok_or(Refused::Units)?;
            invoke(txn, ix, &input.places, &r, left, &mut roots, &mut |txn, ix, units| self.instruction(t, txn, ix, units))?;
        }
        sure(roots.0.is_empty(), Refused::Shape)?;
        for (i, end) in after {
            let a = ix.accounts[i];
            txn.set_lamports(ix, a, end.lamports)?;
            sure(end.data.len() <= input.places[i].len + crate::data::MAX_INCREASE, Refused::Limit)?;
            txn.put_data(ix, a, end.data)?;
            txn.put_owner(ix, a, end.owner)?;
        }
        Ok(cu)
    }

    /// The root of a run that ended well (Lean `sparseRoot`).
    #[allow(clippy::too_many_arguments)]
    fn root(&self, image: &Dg, version: u64, input: u64, height: u64, cu: u64, words: &[Dg], tape: &[Dg], cells: u64, salt: &Dg) -> Dg {
        let h = self.h;
        let top = STACK_TOP + if version == 1 || version == 2 { 64 * FRAME } else { FRAME };
        let regs = [[0; 4], [0, 0, top, 0], [64 * FRAME, 32 * 1024, input, height]];
        let regs = h.chain(&[DOM_REGS, INPUT, 0, 0], &regs);
        let touched = if words.is_empty() { ZERO } else { h.chain(&ZERO, words) };
        let calls = h.chain(&[DOM_CALLS, 0, 0, 0], tape);
        let calls = h.join(&calls, &[cells, DOM_CALLS, 0, 0]);
        let (run, world) = (h.join(image, &regs), h.join(&touched, &calls));
        h.chain(&run, &[world, [DOM_SPARSE, 0, cu, words.len() as u64], *salt])
    }

    #[allow(clippy::too_many_arguments)]
    fn claim(&self, keys: &[Dg], before: Vec<Before>, txn: Txn<'_>, salt: &Dg, exits: &[Crossing], fee: u64, slot: u64) -> Res<Dg> {
        let h = self.h;
        let held = |k: u64| k == HELD || k == ABSENT;
        let mut names = Vec::with_capacity(keys.len() + 1);
        // `owed` of the ledger.
        let owed = exits.iter().rfold(ZERO, |rest, x| h.join(&x.to, &h.join(&x.data, &h.join(&[8, x.n, x.kind, 0], &rest))));
        names.push(h.join(salt, &owed));
        for of in [held as fn(u64) -> bool, |k| k == LEG] {
            names.extend(keys.iter().zip(&before).filter(|(_, b)| of(b.kind)).map(|(k, _)| *k));
        }
        let tx = h.chain(&ZERO, &names);
        let leaf = |k: &Dg, x: Dg, lamports: u64| h.chain(&ZERO, &[*k, x, [1, lamports, 0, 0], ZERO, ZERO, ZERO]);

        let (mut writes, mut calls) = (Vec::new(), Vec::new());
        for ((k, b), a) in keys.iter().zip(&before).zip(&txn.accounts) {
            if held(b.kind) {
                let gone = a.lamports == 0;
                let (owner, none) = (if gone { SYSTEM } else { a.owner }, Data::empty());
                let data = if gone { &none } else { &a.data };
                sure(a.lamports < LIMIT, Refused::Amount)?;
                let x = commitment(h, &owner, data, || data.root_after(h, &b.beside))?;
                let old = if b.kind == ABSENT { ZERO } else { leaf(k, b.commitment, b.lamports) };
                writes.extend([[6, 0, 0, 0], h.chain(&ZERO, &[old, leaf(k, x, a.lamports)])]);
            } else if b.kind == LEG {
                sure(a.owner == SYSTEM && a.data.is_empty() && a.lamports < LIMIT && b.lamports < LIMIT, Refused::Rule)?;
                let moved = a.lamports.wrapping_sub(b.lamports);
                calls.extend([[7, 0, 0, 0], h.chain(&ZERO, &[tx, *k, b.commitment, [moved, 0, 0, 0]])]);
            }
        }
        let mut all = Vec::with_capacity(writes.len() + calls.len() + 3 * exits.len() + 2);
        all.push(tx);
        all.append(&mut writes);
        all.append(&mut calls);
        for x in exits {
            sure(x.kind == VALUE && x.n < LIMIT, Refused::Amount)?;
            all.extend([[8, x.n, x.kind, 0], x.to, x.data]);
        }
        all.push([9, fee, slot, 0]);
        Ok(h.chain(&ZERO, &all))
    }
}

fn take(a: &mut Account, n: u64) -> Res {
    a.lamports = a.lamports.checked_sub(n).ok_or(Refused::Amount)?;
    Ok(())
}

// --- The input of a run (`Svm.Spec.Runtime.Serialize`, ABI v1, one region) ---

/// An account's part of the input, or what stands for one that was named before.
struct Span {
    end: u64,
    /// The account's position, and the position it repeats.
    pos: usize,
    again: Option<usize>,
}

struct Input {
    places: Vec<Place>,
    spans: Vec<Span>,
    /// Where the instruction's data is, and what comes from there on.
    tail: u64,
    rest: Vec<u64>,
    len: u64,
}

/// What a run leaves of an account.
struct End {
    lamports: u64,
    owner: Dg,
    data: Data,
}

impl Input {
    fn new(txn: &Txn<'_>, ix: &Instr<'_>) -> Res<Self> {
        let (mut places, mut spans): (Vec<Place>, Vec<Span>) = (Vec::with_capacity(ix.accounts.len()), Vec::with_capacity(ix.accounts.len()));
        let mut at = 8;
        for (pos, a) in ix.accounts.iter().enumerate() {
            if let Some(j) = ix.accounts[..pos].iter().position(|e| e.index == a.index) {
                places.push(places[j]);
                at += 8;
                spans.push(Span { end: at, pos, again: Some(j) });
                continue;
            }
            let len = txn.accounts[a.index].data.len();
            places.push(Place { key: INPUT + at + 8, len });
            at += 96 + len.next_multiple_of(8) + crate::data::MAX_INCREASE;
            spans.push(Span { end: at, pos, again: None });
        }
        // The data's length, the data, and the program's address where it ends.
        let (d, k) = (&ix.data, &txn.keys[ix.program]);
        let mut rest = Vec::with_capacity(d.len / 8 + 6);
        rest.push(d.len as u64);
        rest.extend(d.to_words());
        let s = 8 * (d.len % 8);
        if s == 0 {
            rest.extend(k);
        } else {
            for w in k {
                *rest.last_mut().ok_or(Refused::Shape)? |= w << s;
                rest.push(w >> (64 - s));
            }
        }
        Ok(Input { places, spans, tail: at, rest, len: at + 8 + d.len as u64 + 32 })
    }

    fn len(&self) -> u64 {
        self.len
    }

    /// The run touched `words`, each an address, what was there and what is, by address. What was there is the runtime's input, and zero on
    /// the stack and the heap. What is there is given for each account that the run may have changed, by its position.
    fn after(&self, txn: &Txn<'_>, ix: &Instr<'_>, words: &[Dg]) -> Res<Vec<(usize, End)>> {
        let mut out: Vec<(usize, End)> = Vec::with_capacity(self.spans.len());
        let end = |a: &Account| End { lamports: a.lamports, owner: a.owner, data: a.data.clone() };
        for (pos, a) in self.spans.iter().filter(|s| s.again.is_none()).map(|s| (s.pos, ix.accounts[s.pos])) {
            if !txn.accounts[a.index].executable {
                out.push((pos, end(&txn.accounts[a.index])));
            }
        }
        // The span at hand, where it begins, and its account's place in `out`.
        let (mut k, mut from, mut o) = (0, 8, 0);
        let (mut near, mut near_end) = (0, 0);
        for &[at, was, now, _] in words {
            if at < INPUT {
                sure(was == 0, Refused::Start)?;
                continue;
            }
            let off = at - INPUT;
            if off == 0 {
                sure(was == ix.accounts.len() as u64, Refused::Start)?;
                continue;
            }
            if off >= self.tail {
                sure(self.rest.get(((off - self.tail) / 8) as usize) == Some(&was), Refused::Start)?;
                continue;
            }
            while off >= self.spans[k].end {
                from = self.spans[k].end;
                k += 1;
                (near, near_end) = (0, 0);
            }
            let s = &self.spans[k];
            if let Some(j) = s.again {
                sure(was == j as u64, Refused::Start)?;
                continue;
            }
            let named = ix.accounts[s.pos];
            let a = &txn.accounts[named.index];
            while out.get(o).is_some_and(|x| x.0 < s.pos) {
                o += 1;
            }
            let e = out.get_mut(o).filter(|x| x.0 == s.pos).map(|x| &mut x.1);
            let w = ((off - from) / 8) as usize;
            let had = match w {
                0 => 0xff | (named.signer as u64) << 8 | (named.writable as u64) << 16 | (a.executable as u64) << 24,
                1..5 => txn.keys[named.index][w - 1],
                5..9 => a.owner[w - 5],
                9 => a.lamports,
                10 => a.data.len(),
                _ if off + 8 == s.end => u64::MAX,
                _ if w - 11 < a.data.len().div_ceil(8) as usize => a.data.word(w - 11, &mut near)?,
                _ => 0,
            };
            sure(was == had, Refused::Start)?;
            if was == now {
                continue;
            }
            let Some(e) = e else {
                // The runtime reads nothing back of a program's account but takes no change of it.
                sure(!matches!(w, 5..11), Refused::Rule)?;
                continue;
            };
            match w {
                5..9 => e.owner[w - 5] = now,
                9 => e.lamports = now,
                10 => {
                    sure(now <= a.data.len() + crate::data::MAX_INCREASE, Refused::Limit)?;
                    e.data.resize(now)?;
                }
                _ if off + 8 != s.end && w >= 11 => {
                    // What is past the end is no data.
                    let (w, len) = (w - 11, e.data.len());
                    if (8 * w as u64) < len {
                        let over = 8 * (w as u64 + 1);
                        let keep = if over > len { (1 << (8 * (len % 8))) - 1 } else { u64::MAX };
                        e.data.set(w, now & keep, &mut near_end)?;
                    }
                }
                _ => {}
            }
        }
        Ok(out)
    }
}
