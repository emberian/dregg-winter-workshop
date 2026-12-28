// SPDX-License-Identifier: AGPL-3.0-or-later
//! What a batch did, by its published data: the tape that the ledger's program ran on (`panzk_zkvm::solana_squared::step`), read into what a person asks of it.
//! The web app reads the same tape after it has checked it (`dreggference/web/src/batch.ts`), and both write an item the same way.

use dsig_solana_wire::bridge_vault::SETTLER;
use dsig_solana_wire::ledger_run::{GENERATION, home_of, update_of};
use serde::{Deserialize, Serialize};

/// A root or an address, in hex.
type Name = String;

/// What an account has: lamports, the number of its other asset, and how much of that.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Holds {
    pub lamports: String,
    pub asset: String,
    pub tokens: String,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "is", rename_all = "lowercase")]
pub enum Item {
    /// An entry of L1's queue for an account, which it may have made.
    Deposit { to: Name, lamports: String, made: bool },
    /// One that could not be taken in.
    Returned { lamports: String },
    /// Tokens that came down for `to`, where they could not stay: all of them go back, to `back`.
    Tokens { to: Name, back: Name, mint: Name, amount: String, decimals: u8 },
    /// Tokens that came down and are in the balance of `to`.
    Brought { to: Name, mint: Name, amount: String, decimals: u8 },
    /// Tokens that a transaction sends up, where L1 pays them from the mint's reserve.
    Sent { to: Name, mint: Name, amount: String, decimals: u8 },
    /// A Solana account that came down.
    Arrival { account: Name, lamports: String },
    /// A message that somebody put into L1's queue.
    Call { from: Name, lamports: String },
    /// A Solana account before and after a message.
    Account { account: Name, was: Option<Holds>, now: Option<Holds> },
    /// An account under a key, moved by an update of its holder's, for this nonce.
    Leg { account: Name, key: Name, floor: Option<Name>, nonce: String, lamports: String, asset: String, amount: String, signed: bool },
    Exit { to: Name, lamports: String },
    Fee { lamports: String },
    /// Fees of the ledger, for whoever settles the batch: `to` is the name that L1 has for them.
    Drawn { to: Name, lamports: String },
    /// An account under a key. Of one made with a floor, another state or another number the address is not known here.
    Created { account: Option<Name>, key: Name, floor: Option<Name> },
    Upgrade { account: Name, from: Name, to: Name, floor: Option<Name>, nonce: String },
}

impl Item {
    /// The account of the ledger that it is about.
    pub fn account(&self) -> Option<&str> {
        match self {
            Item::Deposit { to: a, .. } | Item::Arrival { account: a, .. } | Item::Call { from: a, .. } | Item::Account { account: a, .. } | Item::Leg { account: a, .. } | Item::Upgrade { account: a, .. } => Some(a),
            Item::Created { account, .. } => account.as_deref(),
            Item::Brought { to, .. } => Some(to),
            Item::Exit { .. } | Item::Returned { .. } | Item::Tokens { .. } | Item::Sent { .. } | Item::Fee { .. } | Item::Drawn { .. } => None,
        }
    }

    /// The lamports that L1 pays for it, and to whom. One that goes back has its payee in L1's queue. Tokens are an exit of no lamports.
    pub fn pays(&self) -> Option<(Option<&str>, &str)> {
        match self {
            Item::Exit { to, lamports } | Item::Drawn { to, lamports } => Some((Some(to), lamports)),
            Item::Returned { lamports } => Some((None, lamports)),
            Item::Tokens { back, .. } => Some((Some(back), "0")),
            Item::Sent { to, .. } => Some((Some(to), "0")),
            _ => None,
        }
    }
}

/// One transaction, or what the ledger did outside of any.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Step {
    pub digest: Option<Name>,
    pub items: Vec<Item>,
}

/// Words of the header's cells, which come first.
const HEAD: usize = 20;

/// `None` for data that is no batch's, or that has an item of a kind not known here.
pub fn steps(data: &[u8]) -> Option<Vec<Step>> {
    let words: Vec<u64> = data.as_chunks::<8>().0.iter().map(|c| u64::from_le_bytes(*c)).collect();
    decode(&words, None)
}

/// Read exactly one transaction with this digest on a tape the caller has already
/// checked and run. Limit its legs to plain accounts, before and after.
pub fn plain_transaction(words: &[u64], tx: &str) -> Option<Vec<Item>> {
    // The step book starts where cell 8 says. Do not show a prefix it skipped.
    if *words.get(17)? != (HEAD / 2) as u64 {
        return None;
    }
    let mut found = decode(words, Some(tx))?.into_iter().filter(|s| s.digest.as_deref() == Some(tx));
    let one = found.next()?;
    found.next().is_none().then_some(one.items)
}

fn decode(words: &[u64], plain: Option<&str>) -> Option<Vec<Step>> {
    let (mut t, mut out, mut open) = (HEAD, Vec::<Step>::new(), false);
    loop {
        // A tag has a block of its own.
        let [tag, ..] = *words.get(t..t + 4)? else { return None };
        let at = t + 4;
        let w = |i: usize| words.get(at + i).copied();
        let raw = |i: usize| -> Option<[u64; 4]> { words.get(at + i..at + i + 4)?.try_into().ok() };
        let root = |i: usize| raw(i).map(|r| hex::encode(r.map(u64::to_le_bytes).as_flattened()));
        let named = |i: usize| raw(i).map(|r| (r != [0; 4]).then(|| hex::encode(r.map(u64::to_le_bytes).as_flattened())));
        let n = |i: usize| w(i).map(|x| x.to_string());
        let signed = |i: usize| w(i).map(|x| x.cast_signed().to_string());
        let holds = |i: usize| -> Option<Option<Holds>> { Some(if w(i)? == 0 { None } else { Some(Holds { lamports: n(i + 1)?, asset: n(i + 2)?, tokens: n(i + 3)? }) }) };
        // The word that says how an update is authorized: whether by a signature in the proof, and how many of the account's nonces it leaves out.
        let count = || {
            // A leg also packs the slot distance above the skip (ledger_run::leg_how).
            let how = w(31)? >> 1;
            update_of(w(9)?, if tag == 8 { how % GENERATION } else { how }).map(|x| x.to_string())
        };
        let (item, len) = match tag {
            3 => return Some(out),
            4 => (None, 0),
            5 => (Some(Item::Deposit { to: root(0)?, lamports: n(24)?, made: false }), 32),
            6 => {
                out.push(Step { digest: Some(root(0)?), items: vec![] });
                open = true;
                (None, 12)
            }
            7 => (Some(Item::Account { account: root(0)?, was: if w(21)? == 0 { None } else { holds(8)? }, now: holds(16)? }), 24),
            8 => {
                if open && plain.is_some() && out.last()?.digest.as_deref() == plain
                    && (w(8)? != 5 || raw(16)? != crate::book::PLAIN || raw(24)? != crate::book::PLAIN)
                {
                    return None;
                }
                let leg = Item::Leg { account: root(0)?, key: root(4)?, floor: named(12)?, nonce: count()?, lamports: signed(28)?, asset: n(29)?, amount: signed(30)?, signed: w(31)? & 1 == 1 };
                (Some(leg), 36)
            }
            9 => (Some(Item::Exit { to: root(0)?, lamports: n(12)? }), 16),
            10 => (Some(Item::Fee { lamports: n(0)? }), 4),
            11 => (Some(Item::Upgrade { account: root(0)?, from: root(4)?, to: root(24)?, floor: named(12)?, nonce: count()? }), 36),
            12 => (Some(Item::Deposit { to: root(0)?, lamports: n(12)?, made: w(14)? == 0 }), 20),
            13 => (Some(Item::Arrival { account: root(0)?, lamports: n(4)? }), 16),
            14 => {
                // As a wallet makes it: with no floor, the number zero and a plain commitment.
                let plain = w(14)? == 0 && w(15)? == 0 && raw(8)? == [1, 0, 0, 0];
                let account = plain.then(|| raw(0)).flatten().map(|key| hex::encode(home_of(&key, None, &[1, 0, 0, 0], 0).map(u64::to_le_bytes).as_flattened()));
                (Some(Item::Created { account, key: root(0)?, floor: if w(14)? == 0 { None } else { named(4)? } }), 20)
            }
            15 => (None, 8),
            16 => {
                out.push(Step { digest: Some(root(24)?), items: vec![Item::Call { from: root(0)?, lamports: n(12)? }] });
                open = true;
                (None, 32)
            }
            17 => (Some(Item::Returned { lamports: n(12)? }), 16),
            18 => {
                let (amount, decimals) = (n(32)?, u8::try_from(w(33)? >> 8).ok()?);
                (Some(Item::Tokens { to: root(0)?, back: root(24)?, mint: root(28)?, amount, decimals }), 44)
            }
            19 => (Some(Item::Brought { to: root(0)?, mint: root(28)?, amount: n(32)?, decimals: u8::try_from(w(33)? >> 8).ok()? }), 36),
            20 => (Some(Item::Sent { to: root(0)?, mint: root(8)?, amount: n(12)?, decimals: u8::try_from(w(13)? >> 8).ok()? }), 16),
            21 => (Some(Item::Drawn { to: hex::encode(SETTLER), lamports: n(0)? }), 4),
            _ => return None,
        };
        if let Some(item) = item {
            match out.last_mut().filter(|_| open) {
                Some(s) => s.items.push(item),
                None => out.push(Step { digest: None, items: vec![item] }),
            }
        }
        // A fee ends its transaction.
        open &= tag != 10;
        t = at + len;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn put(tape: &mut Vec<u64>, tag: u64, len: usize, cells: &[(usize, u64)]) {
        tape.extend([tag, 0, 0, 0]);
        let at = tape.len();
        tape.resize(at + len, 0);
        cells.iter().for_each(|(i, x)| tape[at + i] = *x);
    }

    fn bytes(tape: &[u64]) -> Vec<u8> {
        tape.iter().flat_map(|w| w.to_le_bytes()).collect()
    }

    #[test]
    fn what_is_outside_a_transaction_is_a_step_of_its_own() {
        let mut t = vec![0; HEAD];
        put(&mut t, 12, 20, &[(0, 7), (12, 500), (14, 0)]);
        put(&mut t, 6, 12, &[(0, 9)]);
        put(&mut t, 8, 36, &[(0, 7), (9, 4), (28, (-300i64).cast_unsigned()), (31, (64 * GENERATION + 2) << 1 | 1)]);
        put(&mut t, 9, 16, &[(0, 8), (12, 295)]);
        put(&mut t, 10, 4, &[(0, 5)]);
        put(&mut t, 17, 16, &[(12, 11)]);
        put(&mut t, 18, 44, &[(0, 1), (24, 2), (28, 3), (32, 40), (33, 5 | 6 << 8)]);
        put(&mut t, 19, 36, &[(0, 1), (24, 2), (28, 3), (32, 50), (33, 5 | 6 << 8)]);
        put(&mut t, 20, 16, &[(0, 2), (8, 3), (12, 60), (13, 5 | 6 << 8)]);
        put(&mut t, 11, 36, &[(0, 7), (9, 7), (31, 1)]);
        put(&mut t, 21, 4, &[(0, 2_000_000)]);
        put(&mut t, 3, 0, &[]);
        let s = steps(&bytes(&t)).unwrap();
        let name = |n: u8| format!("{n:02x}{}", "0".repeat(62));
        assert_eq!(s.len(), 8);
        assert_eq!((&s[7].digest, s[7].items[0].pays(), s[7].items[0].account()), (&None, Some((Some(hex::encode(SETTLER).as_str()), "2000000")), None));
        assert_eq!(s[0].items, [Item::Deposit { to: name(7), lamports: "500".into(), made: true }]);
        assert_eq!((&s[1].digest, s[1].items.len()), (&Some(name(9)), 3));
        assert!(matches!(&s[1].items[0], Item::Leg { lamports, signed: true, floor: None, nonce, .. } if lamports == "-300" && nonce == "6"));
        assert_eq!(s[3].items, [Item::Tokens { to: name(1), back: name(2), mint: name(3), amount: "40".into(), decimals: 6 }]);
        assert_eq!(s[3].items[0].pays(), Some((Some(name(2).as_str()), "0")));
        assert_eq!(s[4].items, [Item::Brought { to: name(1), mint: name(3), amount: "50".into(), decimals: 6 }]);
        assert_eq!(s[5].items, [Item::Sent { to: name(2), mint: name(3), amount: "60".into(), decimals: 6 }]);
        assert!(matches!(&s[6].items[0], Item::Upgrade { nonce, .. } if nonce == "7"));
        assert_eq!(s[1].items[1].pays(), Some((Some(name(8).as_str()), "295")));
        assert_eq!((&s[2].digest, s[2].items[0].pays()), (&None, Some((None, "11"))));
        // Cut anywhere, or with a kind that is not known, it is no batch's.
        assert!((0..t.len()).all(|n| steps(&bytes(&t[..n])).is_none()));
        let at = t.len() - 4;
        t[at] = 99;
        assert!(steps(&bytes(&t)).is_none());
    }
}
