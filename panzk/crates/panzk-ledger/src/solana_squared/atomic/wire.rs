// SPDX-License-Identifier: AGPL-3.0-or-later
//! One encoding of everything here, by which a step has its name and legs are sent. What is read is what was written and nothing else reads as it.

use std::collections::BTreeMap;

use dsig_solana_wire::bridge_vault::{HEADER_BYTES, Header};
use dsig_solana_wire::finality::{FINAL_BYTES, Final};

use super::audit::{Conviction, Fault};
use super::book::{Entry, Outcome, Path, Place, Record};
use super::line::{Instance, Line, Rule, Said, Shown, Sight, Step, Turn};
use super::panel::{Certificate, PanelLeg, PanelMove, PanelTerms, Sealers};
use super::{Act, Agreed, Arbiter, BookLeg, BookMove, LaneKey, LaneLeg, LaneState, Move, Own, Panel, Party, Reached, Terms, Voice, Word};
use crate::solana_squared::Account;
use crate::solana_squared::certified::{Certified, NAMED_BYTES, Weights};
use crate::solana_squared::step::settle::Opening;
use crate::solana_squared::step::{Root, Signature};

pub trait Wire: Sized {
    fn put(&self, out: &mut Vec<u8>);
    fn get(b: &mut &[u8]) -> Option<Self>;

    fn to_bytes(&self) -> Vec<u8> {
        let mut out = vec![];
        self.put(&mut out);
        out
    }

    /// All of `b`.
    fn from_bytes(mut b: &[u8]) -> Option<Self> {
        let x = Self::get(&mut b)?;
        b.is_empty().then_some(x)
    }
}

fn split<'a>(b: &mut &'a [u8], n: usize) -> Option<&'a [u8]> {
    let (x, rest) = b.split_at_checked(n)?;
    *b = rest;
    Some(x)
}

impl<const N: usize> Wire for [u8; N] {
    fn put(&self, out: &mut Vec<u8>) {
        out.extend(self);
    }
    fn get(b: &mut &[u8]) -> Option<Self> {
        split(b, N)?.try_into().ok()
    }
}

macro_rules! numbers {
    ($($t:ty)*) => {$(
        impl Wire for $t {
            fn put(&self, out: &mut Vec<u8>) {
                out.extend(self.to_le_bytes());
            }
            fn get(b: &mut &[u8]) -> Option<Self> {
                Some(<$t>::from_le_bytes(Wire::get(b)?))
            }
        }
    )*};
}
numbers!(u32 u64);

impl Wire for [u64; 4] {
    fn put(&self, out: &mut Vec<u8>) {
        self.iter().for_each(|w| w.put(out));
    }
    fn get(b: &mut &[u8]) -> Option<Self> {
        Some([Wire::get(b)?, Wire::get(b)?, Wire::get(b)?, Wire::get(b)?])
    }
}

/// A value of one of `n` kinds.
fn kind(b: &mut &[u8], n: u8) -> Option<u8> {
    let [k] = Wire::get(b)?;
    (k < n).then_some(k)
}

impl Wire for bool {
    fn put(&self, out: &mut Vec<u8>) {
        out.push(*self as u8);
    }
    fn get(b: &mut &[u8]) -> Option<Self> {
        Some(kind(b, 2)? == 1)
    }
}

impl<T: Wire> Wire for Option<T> {
    fn put(&self, out: &mut Vec<u8>) {
        self.is_some().put(out);
        self.iter().for_each(|x| x.put(out));
    }
    fn get(b: &mut &[u8]) -> Option<Self> {
        if bool::get(b)? { Some(Some(T::get(b)?)) } else { Some(None) }
    }
}

impl<T: Wire> Wire for Box<T> {
    fn put(&self, out: &mut Vec<u8>) {
        (**self).put(out);
    }
    fn get(b: &mut &[u8]) -> Option<Self> {
        T::get(b).map(Box::new)
    }
}

impl<T: Wire> Wire for Vec<T> {
    fn put(&self, out: &mut Vec<u8>) {
        (self.len() as u32).put(out);
        self.iter().for_each(|x| x.put(out));
    }
    fn get(b: &mut &[u8]) -> Option<Self> {
        // Everything takes a byte at least, so no more room is asked for than was sent.
        let n = Some(u32::get(b)? as usize).filter(|n| *n <= b.len())?;
        (0..n).map(|_| T::get(b)).collect()
    }
}

macro_rules! fields {
    ($($t:ident { $($f:ident),* })*) => {$(
        impl Wire for $t {
            fn put(&self, out: &mut Vec<u8>) {
                $(self.$f.put(out);)*
            }
            fn get(b: &mut &[u8]) -> Option<Self> {
                Some($t { $($f: Wire::get(b)?),* })
            }
        }
    )*};
}
fields! {
    Path { there, beside }
    Record { entry, slot }
    Rule { num, den }
    Instance { vault, ledger, last, table, rule }
    Sight { header, opening, key, account }
    Step { certified, book }
    Turn { epoch, path, table }
    Line { steps, turns }
    Shown { line, sight }
    Said { line, since, record, paths }
    Conviction { line, fault }
    Party { vault, payer, payee, asset, amount, follows, trees }
    Arbiter { vault, deadline, seals }
    Panel { arbiters, answers, patience }
    Terms { parties, panel, passes_convicted, instances }
    Voice { arbiter, word }
    Own { place, record, path }
    Reached { times, instance, path }
    Agreed { terms, signatures }
    LaneKey { step, party }
    LaneLeg { key, before, reached, agreed, action }
    BookLeg { path, action }
    Sealers { answers, trees }
    Certificate { sealers, view, outcome, seals }
    PanelTerms { root, step, payee, payer, lamports, asset, amount }
    PanelLeg { terms, action }
}

impl Wire for [Root; 2] {
    fn put(&self, out: &mut Vec<u8>) {
        self.iter().for_each(|r| r.put(out));
    }
    fn get(b: &mut &[u8]) -> Option<Self> {
        Some([Wire::get(b)?, Wire::get(b)?])
    }
}

impl Wire for Signature {
    fn put(&self, out: &mut Vec<u8>) {
        out.extend(Signature::to_bytes(self));
    }
    fn get(b: &mut &[u8]) -> Option<Self> {
        Signature::from_bytes(split(b, Signature::BYTES)?)
    }
}

impl Wire for (u32, Signature) {
    fn put(&self, out: &mut Vec<u8>) {
        self.0.put(out);
        self.1.put(out);
    }
    fn get(b: &mut &[u8]) -> Option<Self> {
        Some((Wire::get(b)?, Wire::get(b)?))
    }
}

impl Wire for PanelMove {
    fn put(&self, out: &mut Vec<u8>) {
        match self {
            PanelMove::Fund => out.push(0),
            PanelMove::Take { certificate, signature } => {
                out.push(1);
                certificate.put(out);
                signature.put(out);
            }
            PanelMove::Rest { signature } => {
                out.push(2);
                signature.put(out);
            }
        }
    }
    fn get(b: &mut &[u8]) -> Option<Self> {
        Some(match kind(b, 3)? {
            0 => PanelMove::Fund,
            1 => PanelMove::Take { certificate: Wire::get(b)?, signature: Wire::get(b)? },
            _ => PanelMove::Rest { signature: Wire::get(b)? },
        })
    }
}

impl Wire for Outcome {
    fn put(&self, out: &mut Vec<u8>) {
        (*self == Outcome::Fail).put(out);
    }
    fn get(b: &mut &[u8]) -> Option<Self> {
        Some(if bool::get(b)? { Outcome::Fail } else { Outcome::Commit })
    }
}

impl Wire for Place {
    fn put(&self, out: &mut Vec<u8>) {
        let (k, v) = match self {
            Place::Enter(v) => (0, v),
            Place::Prepare(v) => (1, v),
            Place::Accept(v) => (2, v),
        };
        out.push(k);
        v.put(out);
    }
    fn get(b: &mut &[u8]) -> Option<Self> {
        Some([Place::Enter, Place::Prepare, Place::Accept][usize::from(kind(b, 3)?)](Wire::get(b)?))
    }
}

impl Wire for (u32, Outcome) {
    fn put(&self, out: &mut Vec<u8>) {
        self.0.put(out);
        self.1.put(out);
    }
    fn get(b: &mut &[u8]) -> Option<Self> {
        Some((Wire::get(b)?, Wire::get(b)?))
    }
}

impl Wire for (u32, Vec<Voice>) {
    fn put(&self, out: &mut Vec<u8>) {
        self.0.put(out);
        self.1.put(out);
    }
    fn get(b: &mut &[u8]) -> Option<Self> {
        Some((Wire::get(b)?, Wire::get(b)?))
    }
}

impl Wire for Entry {
    fn put(&self, out: &mut Vec<u8>) {
        match self {
            Entry::Lock(k) => {
                out.push(0);
                k.put(out);
            }
            Entry::Vote(o) => {
                out.push(1);
                o.put(out);
            }
        }
    }
    fn get(b: &mut &[u8]) -> Option<Self> {
        Some(if kind(b, 2)? == 0 { Entry::Lock(Wire::get(b)?) } else { Entry::Vote(Wire::get(b)?) })
    }
}

impl Wire for LaneState {
    fn put(&self, out: &mut Vec<u8>) {
        out.push(*self as u8);
    }
    fn get(b: &mut &[u8]) -> Option<Self> {
        Some([LaneState::Locked, LaneState::Confirmed, LaneState::Done][usize::from(kind(b, 3)?)])
    }
}

impl Wire for Final {
    fn put(&self, out: &mut Vec<u8>) {
        Final::to_bytes(self).put(out);
    }
    fn get(b: &mut &[u8]) -> Option<Self> {
        Final::from_bytes(split(b, FINAL_BYTES)?)
    }
}

impl Wire for Header {
    fn put(&self, out: &mut Vec<u8>) {
        Header::to_bytes(self).put(out);
    }
    fn get(b: &mut &[u8]) -> Option<Self> {
        Some(Header::from_bytes(split(b, HEADER_BYTES)?.try_into().ok()?))
    }
}

impl Wire for Opening {
    fn put(&self, out: &mut Vec<u8>) {
        out.extend(Opening::to_bytes(self));
    }
    fn get(b: &mut &[u8]) -> Option<Self> {
        Opening::from_bytes(split(b, Opening::BYTES)?)
    }
}

impl Wire for Account {
    fn put(&self, out: &mut Vec<u8>) {
        out.extend(Account::to_bytes(self));
    }
    fn get(b: &mut &[u8]) -> Option<Self> {
        Account::read(b)
    }
}

impl Wire for Certified {
    fn put(&self, out: &mut Vec<u8>) {
        out.extend(Certified::to_bytes(self));
    }
    fn get(b: &mut &[u8]) -> Option<Self> {
        let n = u32::from_le_bytes(b.get(NAMED_BYTES..NAMED_BYTES + 4)?.try_into().ok()?) as usize;
        Certified::from_bytes(split(b, n.checked_mul(96)?.checked_add(NAMED_BYTES + 4)?)?)
    }
}

impl Wire for Weights {
    fn put(&self, out: &mut Vec<u8>) {
        out.extend(Weights::to_bytes(self));
    }
    fn get(b: &mut &[u8]) -> Option<Self> {
        let total = Wire::get(b)?;
        let n = Some(u32::get(b)? as usize).filter(|n| *n <= b.len() / 40)?;
        let mut of = BTreeMap::new();
        for _ in 0..n {
            let (k, s): ([u8; 32], u64) = (Wire::get(b)?, Wire::get(b)?);
            // In their order, each once: another order would be another encoding.
            if of.last_key_value().is_some_and(|l| *l.0 >= k) {
                return None;
            }
            of.insert(k, s);
        }
        Some(Weights { total, of })
    }
}

impl Wire for Fault {
    fn put(&self, out: &mut Vec<u8>) {
        match self {
            Fault::Twice { a, b, head } => {
                out.push(0);
                a.put(out);
                b.put(out);
                head.put(out);
            }
            Fault::Altered { step, place, since, was, now, paths: [first, before], after } => {
                out.push(1);
                step.put(out);
                place.put(out);
                since.put(out);
                was.put(out);
                now.put(out);
                first.put(out);
                before.put(out);
                after.put(out);
            }
            Fault::Late { step, place, record, before, after } => {
                out.push(2);
                step.put(out);
                place.put(out);
                record.put(out);
                before.put(out);
                after.put(out);
            }
        }
    }
    fn get(b: &mut &[u8]) -> Option<Self> {
        Some(match kind(b, 3)? {
            0 => Fault::Twice { a: Wire::get(b)?, b: Wire::get(b)?, head: Wire::get(b)? },
            1 => Fault::Altered {
                step: Wire::get(b)?,
                place: Wire::get(b)?,
                since: Wire::get(b)?,
                was: Wire::get(b)?,
                now: Wire::get(b)?,
                paths: [Wire::get(b)?, Wire::get(b)?],
                after: Wire::get(b)?,
            },
            _ => Fault::Late { step: Wire::get(b)?, place: Wire::get(b)?, record: Wire::get(b)?, before: Wire::get(b)?, after: Wire::get(b)? },
        })
    }
}

impl Wire for Word {
    fn put(&self, out: &mut Vec<u8>) {
        match self {
            Word::Said(s) => {
                out.push(0);
                s.put(out);
            }
            Word::Convicted(c) => {
                out.push(1);
                c.put(out);
            }
        }
    }
    fn get(b: &mut &[u8]) -> Option<Self> {
        Some(if kind(b, 2)? == 0 { Word::Said(Wire::get(b)?) } else { Word::Convicted(Wire::get(b)?) })
    }
}

impl Wire for Move {
    fn put(&self, out: &mut Vec<u8>) {
        match self {
            Move::Fund => out.push(0),
            Move::Confirm { shown } => {
                out.push(1);
                shown.put(out);
            }
            Move::Take { outcome, view, words, signature } => {
                out.push(2);
                outcome.put(out);
                view.put(out);
                words.put(out);
                signature.put(out);
            }
            Move::Rest { signature } => {
                out.push(3);
                signature.put(out);
            }
            Move::Follow { vault, line } => {
                out.push(4);
                vault.put(out);
                line.put(out);
            }
        }
    }
    fn get(b: &mut &[u8]) -> Option<Self> {
        Some(match kind(b, 5)? {
            0 => Move::Fund,
            1 => Move::Confirm { shown: Wire::get(b)? },
            2 => Move::Take { outcome: Wire::get(b)?, view: Wire::get(b)?, words: Wire::get(b)?, signature: Wire::get(b)? },
            3 => Move::Rest { signature: Wire::get(b)? },
            _ => Move::Follow { vault: Wire::get(b)?, line: Wire::get(b)? },
        })
    }
}

impl Wire for Act {
    fn put(&self, out: &mut Vec<u8>) {
        match self {
            Act::Commit { shown } => {
                out.push(0);
                shown.put(out);
            }
            Act::Enter { view, words, behind } => {
                out.push(1);
                view.put(out);
                words.put(out);
                behind.put(out);
            }
            Act::Prepare { view, outcome, entered, lock, first } => {
                out.push(2);
                view.put(out);
                outcome.put(out);
                entered.put(out);
                lock.put(out);
                first.put(out);
            }
            Act::Accept { view, outcome, prepared } => {
                out.push(3);
                view.put(out);
                outcome.put(out);
                prepared.put(out);
            }
        }
    }
    fn get(b: &mut &[u8]) -> Option<Self> {
        Some(match kind(b, 4)? {
            0 => Act::Commit { shown: Wire::get(b)? },
            1 => Act::Enter { view: Wire::get(b)?, words: Wire::get(b)?, behind: Wire::get(b)? },
            2 => Act::Prepare { view: Wire::get(b)?, outcome: Wire::get(b)?, entered: Wire::get(b)?, lock: Wire::get(b)?, first: Wire::get(b)? },
            _ => Act::Accept { view: Wire::get(b)?, outcome: Wire::get(b)?, prepared: Wire::get(b)? },
        })
    }
}

impl Wire for BookMove {
    fn put(&self, out: &mut Vec<u8>) {
        match self {
            BookMove::Table { epoch, table } => {
                out.push(0);
                epoch.put(out);
                table.put(out);
            }
            BookMove::Arbitrate { agreed, own, reached, act } => {
                out.push(1);
                agreed.put(out);
                own.put(out);
                reached.put(out);
                act.put(out);
            }
            BookMove::Follow { agreed, vault, before, line } => {
                out.push(2);
                agreed.put(out);
                vault.put(out);
                before.put(out);
                line.put(out);
            }
        }
    }
    fn get(b: &mut &[u8]) -> Option<Self> {
        Some(match kind(b, 3)? {
            0 => BookMove::Table { epoch: Wire::get(b)?, table: Wire::get(b)? },
            1 => BookMove::Arbitrate { agreed: Wire::get(b)?, own: Wire::get(b)?, reached: Wire::get(b)?, act: Wire::get(b)? },
            _ => BookMove::Follow { agreed: Wire::get(b)?, vault: Wire::get(b)?, before: Wire::get(b)?, line: Wire::get(b)? },
        })
    }
}
