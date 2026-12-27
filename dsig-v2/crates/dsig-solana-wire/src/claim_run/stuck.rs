// SPDX-License-Identifier: AGPL-3.0-or-later
//! That an entry of the queue does not stay in the ledger: a call that does not run, or an account that cannot be let in (Lean `stuckOf`, `Meaning.stuck`).
//!
//! A batch that gives a call back leaves this claim, of the state it is in there: its root, whom the call is for, the salt of its message, its lamports. So
//! who makes a batch cannot give back a call that runs, and what the queue does to the ledger is nobody's choice (Lean `Mempool.took_is_replay`).
//!
//! What a message does is what this program does with it: it carries the message out, on the accounts that paths open under the root, and comes to
//! something the ledger does not let it do. Or no run is needed to see it ([`Why`]). A refusal that is about what the caller gave, too little memory or the
//! wrong program, shows nothing and is only refused ([`Refused::is_the_messages`]).
//!
//! A message that has a leg of an account of a key needs that key's holder beside the message, so by itself it does not run
//! ([`BLOCKED`]).

use super::*;
use crate::bridge_vault::message_salt;
use crate::ledger_run::EMPTY_DATA;
use crate::places::element;
use crate::wind_out::under;

// Why a call does not run.
/// It has no message: a sealed entry that opened to none ([`crate::sealed`]).
pub const NO_MESSAGE: u8 = 0;
/// The ledger runs no Solana programs.
pub const NO_PROGRAMS: u8 = 1;
/// The message is not one for this ledger, or not of a form it carries out.
pub const NOT_OURS: u8 = 2;
/// The place of an account that it writes has an account of another address, or of a key.
pub const BLOCKED: u8 = 3;
/// It ran before.
pub const DONE: u8 = 4;
/// It is carried out here, and stops.
pub const STOPS: u8 = 5;
/// It is an account, and at its place is something else than lamports at its address.
pub const TAKEN: u8 = 6;
/// It is an account, and the ledger runs no Solana programs: no message there uses it or sends it home.
pub const NO_ACCOUNTS: u8 = 7;

/// The call in question, while its message is carried out.
#[derive(Clone, Copy, Default)]
#[repr(C)]
pub(super) struct Stuck {
    on: u64,
    root: Dg,
    /// The root of the ledger's accounts.
    acc: Dg,
    to: Dg,
    what: Dg,
    lamports: u64,
    kind: u64,
}

impl Stuck {
    /// Lean `stuckOf`.
    fn blocks(&self) -> [Dg; 4] {
        blocks(&self.root, &self.to, &self.what, self.lamports, self.kind)
    }

    pub(super) fn is_on(&self) -> bool {
        self.on == 1
    }
}

pub fn blocks(root: &Dg, to: &Dg, what: &Dg, lamports: u64, kind: u64) -> [Dg; 4] {
    [*root, *to, *what, [11, lamports, kind, 0]]
}

impl Refused {
    /// Whether it is the message that is refused, whoever carries it out and whatever they give.
    pub(super) fn is_the_messages(self) -> bool {
        matches!(self, Refused::Message | Refused::Account | Refused::Amount | Refused::Fault | Refused::Syscall | Refused::Rule)
    }
}

fn record_of(r: &mut Reader<'_>) -> Res<[Dg; 6]> {
    let b = r.take(6 * 32)?;
    Ok(core::array::from_fn(|i| dg(&b[32 * i..])))
}

/// Say that a call does not run, or begin to show it. Data: the state's roots of accounts, of done transactions and of the registry; its vault, fees, inbox, slot
/// and bond pool; whom the call is for, its lamports, its message's salt; why ([`NO_MESSAGE`] and on), and by that, with nothing more for
/// [`NO_MESSAGE`], [`NO_PROGRAMS`] and [`NO_ACCOUNTS`]:
/// * [`NOT_OURS`]: the message's bytes (`u16`), which are written at the front of the memory, as for all below;
/// * [`BLOCKED`]: the same, the account's place in the message (one byte), its record, a key's, and what shows it;
/// * [`DONE`]: the same, what shows its transaction among the done ones;
/// * [`TAKEN`]: no message; the record at the address, and what shows it;
/// * [`STOPS`]: the data of [`begin`], with no legs. The accounts are opened next ([`opened`]), and then [`Tx::go`] carries it out.
pub fn stuck(h: &mut Head, m: &mut [u8], data: &[u8]) -> Res {
    h.idle()?;
    let mut r = Reader(data);
    let (acc, done, reg) = (r.dg()?, r.dg()?, r.dg()?);
    let (vault, fees, inbox, slot, bond) = (r.u64()?, r.u64()?, r.u64()?, r.u64()?, r.u64()?);
    let root = chain(&[chain(&[acc, done, [fees, inbox, 0, 0]]), reg, [vault, slot, bond, 0]]);
    let (to, lamports, what) = (r.dg()?, r.u64()?, r.dg()?);
    let why = r.u8()?;
    let kind = if matches!(why, TAKEN | NO_ACCOUNTS) { ACCOUNT } else { CALL };
    let call = Stuck { on: 0, root, acc, to, what, lamports, kind };
    if why == TAKEN {
        let rec = record_of(&mut r)?;
        let room = rec[0] == to && rec[1] == EMPTY_DATA && matches!(rec[2], [1, l, 0, 0] if l.checked_add(lamports).is_some_and(|l| l < LIMIT));
        if room || rec[0] != to || under(&to, chain(&rec), &mut r)? != acc || !r.0.is_empty() {
            return Err(Refused::Runs);
        }
        h.holds(&call.blocks());
        return Ok(());
    }
    if matches!(why, NO_MESSAGE | NO_PROGRAMS | NO_ACCOUNTS) {
        if !r.0.is_empty() {
            return Err(Refused::Shape);
        }
        if if why == NO_MESSAGE { what != ZERO } else { h.solana == 1 } {
            return Err(Refused::Runs);
        }
        h.holds(&call.blocks());
        return Ok(());
    }
    if h.solana != 1 {
        return Err(Refused::Chain);
    }
    let n = u16::from_le_bytes(r.0.get(..2).ok_or(Refused::Shape)?.try_into().expect("2 bytes")) as usize;
    let b = m.get(..n).filter(|_| n <= MESSAGE).ok_or(Refused::Shape)?;
    if message_salt(b) != what {
        return Err(Refused::Message);
    }
    if why == STOPS {
        begin(h, m, r.0, None::<fn(&Key, &[u8]) -> bool>)?;
        let first = dg(Message::read(&m[..n])?.key(0)?);
        if h.calls != 0 || h.slot != slot || first != to {
            h.phase = IDLE;
            return Err(Refused::Shape);
        }
        h.stuck = Stuck { on: 1, ..call };
        h.phase = OPENS;
        return Ok(());
    }
    r.take(2)?;
    let ours = plan(h, b, 0);
    match why {
        NOT_OURS => {
            if ours.is_ok() {
                return Err(Refused::Runs);
            }
        }
        BLOCKED => {
            let (msg, programs, _) = ours?;
            let i = r.u8()? as usize;
            let key = dg(msg.key(i)?);
            let rec = record_of(&mut r)?;
            let own = rec[0] != key || matches!(rec[2][0], 1..=3);
            if own || !written(h, &programs, i, &key) || under(&key, chain(&rec), &mut r)? != acc {
                return Err(Refused::Account);
            }
        }
        DONE => {
            let (msg, programs, _) = ours?;
            let mut owed = ZERO;
            for i in (0..exits(b, &msg)?.0).rev() {
                owed = owe(&exit_at(b, &msg, i)?, &owed);
            }
            let mut tx = compress(&ZERO, &compress(&what, &owed));
            for (i, k) in msg.keys.iter().enumerate() {
                let k = dg(k);
                if written(h, &programs, i, &k) {
                    tx = compress(&tx, &k);
                }
            }
            if under(&tx, element(&tx), &mut r)? != done {
                return Err(Refused::Account);
            }
        }
        _ => return Err(Refused::Shape),
    }
    if !r.0.is_empty() {
        return Err(Refused::Shape);
    }
    h.holds(&call.blocks());
    Ok(())
}

/// Open the next account of the message under the state's root: that it is as it was written into the memory, or that nothing is there. Data: for the last, whether another address has the leaf over
/// it alone (one byte), and that one's record; then what shows the account's place ([`crate::wind_out`]).
/// After the last one the call's lamports go to the account that pays for the message.
pub fn opened(h: &mut Head, m: &[u8], data: &[u8]) -> Res {
    if h.magic != MAGIC || h.phase != OPENS {
        return Err(Refused::State);
    }
    let b = &m[..h.message as usize];
    let j = h.at as usize;
    let i = *h.image[..h.images as usize].get(j).ok_or(Refused::State)?;
    let key = dg(Message::read(b)?.key(i.index as usize)?);
    let v = if i.there == 1 { leaf(m, &key, &i)? } else { ZERO };
    let mut r = Reader(data);
    // Where nothing is, a record of another address may be alone.
    let v = if v == ZERO && r.u8()? == 1 {
        let rec = record_of(&mut r)?;
        if rec[0] == key {
            return Err(Refused::Account);
        }
        chain(&rec)
    } else {
        v
    };
    if under(&key, v, &mut r)? != h.stuck.acc || !r.0.is_empty() {
        return Err(Refused::Account);
    }
    h.at += 1;
    if h.at < h.images {
        return Ok(());
    }
    // The first account pays, and `plan` has it among those written.
    let payer = &mut h.image[0];
    let lamports = payer.lamports.checked_add(h.stuck.lamports).filter(|l| *l < LIMIT);
    // The message begins with them, so what it may leave is judged from there.
    (payer.there, payer.lamports) = (1, lamports.unwrap_or(0));
    payer.was[1] = payer.lamports;
    if lamports.is_none() {
        stops(h);
    } else {
        // As it is after the leaves are read, which the paths have seen to.
        h.phase = BEFORE;
    }
    Ok(())
}

/// The message under way does not run.
pub(super) fn stops(h: &mut Head) {
    let b = h.stuck.blocks();
    h.holds(&b);
    (h.stuck, h.phase) = (Stuck::default(), IDLE);
}
