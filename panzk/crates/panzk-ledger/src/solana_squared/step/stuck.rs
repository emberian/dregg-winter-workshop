// SPDX-License-Identifier: AGPL-3.0-or-later
//! That a call which a batch gave back does not run (Lean `stuckOf`).
//!
//! There is one program that says so, [`dsig_solana_wire::claim_run::stuck`], and it is the one L1 runs. A member that checks the claim runs it here on the
//! same bytes ([`StuckProof`]), so what a message does is one thing on both sides.

use dsig_solana_wire::claim_run::{self as l1, Head, IMAGE_HEAD, Prog, Refused, Tx, stuck};
use dsig_solana_wire::crossing;

use super::super::evidence::{Chain, Marks, ledger_accounts};
use super::super::solana_key;
use super::claims::message_salt;
use super::{Ledger, Root, ZERO, record, short, tx_of};
use crate::sbpf_zk_exec::cpi::{derive_address, on_curve};
use crate::solana_slot::account_proof::AccountInfoSnapshot;

/// What shows that a call does not run: the data of `CLAIMS_STUCK`, and where the message has to be carried out, that, its accounts as they were, and
/// the data of `CLAIMS_OPENED` for each.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct StuckProof {
    pub data: Vec<u8>,
    pub message: Vec<u8>,
    pub accounts: Vec<u8>,
    pub paths: Vec<Vec<u8>>,
    /// Bytes for the longest input of an instruction.
    pub input: usize,
}

fn le(l: &[Root]) -> Vec<u8> {
    l.as_flattened().iter().flat_map(|w| w.to_le_bytes()).collect()
}

impl StuckProof {
    /// Establish it in an account of claims with nothing under way.
    pub fn run(&self, h: &mut Head, m: &mut [u8], accounts_at: usize, progs: &[Prog<'_>]) -> Result<(), Refused> {
        l1::write(h, m, 0, &self.message)?;
        l1::write(h, m, accounts_at, &self.accounts)?;
        stuck::stuck(h, m, &self.data)?;
        for p in &self.paths {
            stuck::opened(h, m, p)?;
        }
        while h.phase != l1::IDLE {
            let mut tx = Tx::of(h, m, |seeds, program| derive_address(&seeds.iter().map(|s| s.to_vec()).collect::<Vec<_>>(), program), on_curve);
            let p = tx.wants();
            tx.go(p.map(|i| &progs[i]), 1_300_000)?;
        }
        Ok(())
    }
}

fn shows(words: &[u64]) -> Vec<u8> {
    words.iter().flat_map(|w| w.to_le_bytes()).collect()
}

/// The data of `CLAIMS_STUCK` up to what depends on why.
fn front(ledger: &Ledger, to: &Root, lamports: u64, what: &Root, why: u8) -> Vec<u8> {
    let state = [ledger.acc.root(), ledger.done.root(), ledger.registry.root()];
    let counters = [ledger.vault, ledger.fees, ledger.inbox, ledger.slot, ledger.bond_pool].map(u64::to_le_bytes).concat();
    [&le(&state)[..], &counters, &le(&[*to]), &lamports.to_le_bytes(), &le(&[*what]), &[why]].concat()
}

/// For a ledger that runs no Solana programs: that is why no call runs in it. `what` is the salt of the call's message.
pub fn no_programs(ledger: &Ledger, to: &Root, lamports: u64, what: &Root) -> StuckProof {
    let why = if *what == ZERO { stuck::NO_MESSAGE } else { stuck::NO_PROGRAMS };
    StuckProof { data: front(ledger, to, lamports, what, why), ..Default::default() }
}

/// For an account that comes down to a ledger that runs no Solana programs, whatever is at `to`: nothing there could use it or send it home.
pub fn no_accounts(ledger: &Ledger, to: &Root, lamports: u64, what: &Root) -> StuckProof {
    StuckProof { data: front(ledger, to, lamports, what, stuck::NO_ACCOUNTS), ..Default::default() }
}

/// For an account that comes down to `to`, where something is already; `None` where nothing is.
pub fn taken(ledger: &Ledger, to: &Root, lamports: u64, what: &Root) -> Option<StuckProof> {
    let a = ledger.get(to)?;
    let data = [&front(ledger, to, lamports, what, stuck::TAKEN)[..], &le(&record(to, a)?), &shows(&ledger.acc.way(to).words())].concat();
    Some(StuckProof { data, ..Default::default() })
}

/// Bytes that each account may grow by while a message is carried out, to be tried in turn while it stops for want of them alone: what the bridge writes before an
/// account's data, what one instruction may add, and at last all that an account may have.
pub(super) const ROOMS: [usize; 4] = [crossing::SEALED, 10_240, 1 << 17, MOST];
const MOST: usize = (10 << 20) + crossing::SEALED;

/// The ways in which the call of `lamports` for `to` with the message `message` may be seen not to run in the state `ledger`, the cheapest first, without a `room`;
/// and with one, that it is carried out. One of them holds or it runs. `before` are the Solana accounts there that the message names.
pub(super) fn ways(
    chain_: Option<&Chain>, ledger: &Ledger, to: &Root, lamports: u64, message: Option<&[u8]>, before: &[AccountInfoSnapshot], marks: &Marks, room: Option<usize>,
) -> Vec<StuckProof> {
    let what = message.map_or(ZERO, message_salt);
    let front = |why: u8| front(ledger, to, lamports, &what, why);
    let (Some(message), Some(c)) = (message, chain_) else {
        let why = if message.is_none() { stuck::NO_MESSAGE } else { stuck::NO_PROGRAMS };
        return if room.is_none() { vec![StuckProof { data: front(why), ..Default::default() }] } else { vec![] };
    };
    let len = (message.len() as u16).to_le_bytes();
    let of = |why: u8, rest: Vec<u8>| StuckProof { data: [&front(why)[..], &len, &rest].concat(), message: message.to_vec(), ..Default::default() };
    let mut all = vec![of(stuck::NOT_OURS, vec![])];
    let Ok(written) = ledger_accounts(c, message, &[]) else {
        return if room.is_none() { all } else { vec![] };
    };
    let keys: Vec<Root> = written.iter().map(|k| short(&solana_key(k))).collect();
    let named = message[4..].as_chunks::<32>().0;
    // An account in the way.
    for (k, address) in keys.iter().zip(&written).filter(|_| room.is_none()) {
        if let Some(a) = ledger.get(k).filter(|a| a.as_vk().is_some()) {
            let at = named.iter().position(|n| n == address).expect("an account of the message") as u8;
            let rec = record(k, a).expect("an account the ledger keeps");
            all.push(of(stuck::BLOCKED, [&[at][..], &le(&rec), &shows(&ledger.acc.way(k).words())].concat()));
        }
    }
    // One with an instruction for the bridge that is none asks for no exits. It never ran, and stops where it is carried out.
    if let Ok(exits) = super::super::evidence::exits_of(message) {
        let owed: Vec<_> = exits.iter().map(|e| e.crossing()).collect();
        let tx = tx_of(&what, &owed, keys.iter().copied());
        if ledger.is_done(&tx) {
            all.push(of(stuck::DONE, shows(&ledger.done.way(&tx).words())));
        }
    }
    let Some(room) = room else { return all };
    // Carried out.
    let paths: Vec<_> = keys.iter().map(|k| {
        let mut way = ledger.acc.way(k);
        if ledger.get(k).is_some() {
            return shows(&way.words());
        }
        // Nothing is there: the last leaf over the key is empty, or another's alone, in the tree before the first that the two would get.
        let mut front = vec![0];
        if let Some((from, rec)) = way.other.take() {
            way.trees.truncate(from);
            front = [&[1][..], &le(&rec)].concat();
        }
        [front, shows(&way.words())].concat()
    }).collect();
    let mut accounts = Vec::new();
    for k in &written {
        let was = before.iter().find(|a| a.pubkey == *k);
        let mark = was.and_then(|a| marks.get(&a.pubkey)).map_or(0, |m| m + 1);
        let (len, cap) = was.map_or((0, room), |a| (a.data.len(), (a.data.len() + room).min(MOST).next_multiple_of(8)));
        let words = [was.is_some() as u64, was.map_or(0, |a| a.lamports)].map(u64::to_le_bytes).concat();
        let from = accounts.len();
        accounts.extend([&words[..], &was.map_or([0; 32], |a| a.owner), &(len as u64).to_le_bytes(), &(cap as u64).to_le_bytes(), &mark.to_le_bytes()].concat());
        accounts.extend(was.map_or(&[][..], |a| &a.data));
        accounts.resize(from + IMAGE_HEAD + cap, 0);
    }
    let size = |k: &[u8; 32]| before.iter().find(|a| a.pubkey == *k).map_or(0, |a| a.data.len()).saturating_add(room).min(MOST);
    let input = 1_400 + named.iter().take(message[3] as usize).map(|k| 104 + 10_240 + size(k)).sum::<usize>();
    let rest = [&(accounts.len() as u32).to_le_bytes()[..], &ledger.slot.to_le_bytes()].concat();
    vec![StuckProof { accounts, paths, input, ..of(stuck::STOPS, rest) }]
}
