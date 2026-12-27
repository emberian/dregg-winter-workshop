// SPDX-License-Identifier: AGPL-3.0-or-later
//! A queue on an EVM chain that a Solana vault has to take from, and entries that anybody may carry to Solana (Lean `Dreggference.Evm.ForcedInclusionInbox`).
//!
//! A holder whom nobody on Solana serves sends what it wants done to the inbox, a contract on Ethereum, Base or Robinhood Chain. [`CrossL1ForcedInboxVerifier`] is the rule on the
//! vault's batches: each opens the inbox in a final block that is no older than `lag`, takes entries by their chain in the contract's storage, and leaves none behind that is over its
//! `window` ([`CrossL1ForcedInboxVerifier::advance`], Lean `Settles`). So from `max(lag, window)` after its time an entry is taken by every batch that settles.
//!
//! * The receiver has the state roots of the chain in [`Seen`], and the hash of the block that a batch opens: a header is read by its hash alone, and the block's time is in it.
//! * **What it costs.** A chain that has no recent final block stops the vault's batches. A block of a rollup is final on Ethereum after days, so its `lag` has to be longer than that.
//! * **It is not in the deployed vault program**, which looks at no other chain. This is the check that a program or a circuit has to make.
//!
//! [`RelayedSeal`] is an entry for the vault's sealed queue that its signers signed whole, lamports and who has them back among it. Who pays for it and through which program it goes is no
//! part of it. **The deployed `SEAL` is another thing**: there the signers sign the instruction, and a program between them and the vault can post what it likes in their name.

use dreggference_wire::solana_fill::evidence::state::{header, storage_word};
use dsig_solana_wire::keccak::{HostKeccak256, Keccak256Oracle};
use dsig_solana_wire::sealed::envelope_digest;
use ed25519_dalek::{Signature, Signer as _, SigningKey, VerifyingKey};

use super::market_evidence::{BlockAnchor, Seen};

type Word = [u8; 32];
/// The nodes of a trie from its root down, as `eth_getProof` gives them.
pub type Nodes = Vec<Vec<u8>>;

/// Ethereum, Base and Robinhood Chain.
pub const INBOX_CHAINS: [u64; 3] = [1, 8_453, 4_663];
/// `force(uint256,address,bytes)` (Lean `Sel.force`).
pub const FORCE: [u8; 4] = [0xb3, 0xc3, 0x4f, 0x3d];
/// The longest payload, in bytes, is one less.
pub const PAYLOAD_LIMIT: usize = 1 << 16;
/// Where the contract has the number of its entries.
const LEN: Word = small(4);

const fn small(n: u64) -> Word {
    let (mut w, b, mut i) = ([0; 32], n.to_be_bytes(), 0);
    while i < 8 {
        w[24 + i] = b[i];
        i += 1;
    }
    w
}

fn keccak(b: &[u8]) -> Word {
    HostKeccak256.keccak256(b)
}

/// The word `j` of the row after `n` entries (Lean `cell`).
fn cell(n: u64, j: u8) -> Word {
    let mut w = [0; 32];
    w[16..].copy_from_slice(&(8 * u128::from(n) + u128::from(j)).to_be_bytes());
    w
}

fn number(w: &Word) -> Option<u64> {
    (w[..24] == [0; 24]).then(|| u64::from_be_bytes(w[24..].try_into().expect("8 bytes")))
}

// --- Entries ---

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum ForcedKind {
    /// The payload is a message of the ledger.
    Trade = 1,
    /// The payload is the terms of an order on the inbox's chain, which the pocket is to fill; its maker's ether goes to the recipient (Lean `exit_pays_the_recipient`).
    PocketExit = 2,
}

/// An entry of the inbox (Lean `Entry`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ForcedEntry {
    pub kind: ForcedKind,
    /// Who is paid on the inbox's chain.
    pub recipient: [u8; 20],
    /// The hash of the payload, which is in the call that made the entry.
    pub digest: Word,
    /// The time it waits from.
    pub time: u64,
}

impl ForcedEntry {
    /// The entry that has this payload.
    pub fn of(kind: ForcedKind, recipient: [u8; 20], payload: &[u8], time: u64) -> Self {
        ForcedEntry { kind, recipient, digest: keccak(payload), time }
    }

    fn who(&self) -> Word {
        let mut w = [0; 32];
        w[11] = self.kind as u8;
        w[12..].copy_from_slice(&self.recipient);
        w
    }

    /// The chain after this entry, number `n`, from the one before it (Lean `link`).
    pub fn link(&self, before: &Word, n: u64) -> Word {
        keccak([*before, small(n), self.who(), self.digest, small(self.time)].as_flattened())
    }

    /// The contract would have made it.
    fn fits(&self) -> bool {
        self.recipient != [0; 20]
    }
}

/// The call that sends an entry.
pub fn force_call(kind: ForcedKind, recipient: &[u8; 20], payload: &[u8]) -> Result<Vec<u8>, String> {
    if payload.is_empty() || payload.len() >= PAYLOAD_LIMIT {
        return Err("a payload that the inbox does not take".into());
    }
    if *recipient == [0; 20] {
        return Err("an entry for nobody".into());
    }
    let mut to = [0; 32];
    to[12..].copy_from_slice(recipient);
    let mut b = [&FORCE[..], &small(kind as u64), &to, &small(96), &small(payload.len() as u64), payload].concat();
    b.resize(4 + (b.len() - 4).next_multiple_of(32), 0);
    Ok(b)
}

/// How far a vault has taken the inbox's entries: how many, and their chain.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Cursor {
    pub taken: u64,
    pub chain: Word,
}

impl Cursor {
    /// After the next entries.
    pub fn after(&self, entries: &[ForcedEntry]) -> Option<Cursor> {
        entries.iter().try_fold(*self, |c, e| Some(Cursor { chain: e.link(&c.chain, c.taken), taken: c.taken.checked_add(1)? }))
    }
}

// --- The rule on batches ---

/// The inbox opened in a block.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InboxOpening {
    /// The block's header, which has its number, its state and its time.
    pub header: Vec<u8>,
    /// The inbox's account, and the paths in its storage to the number of entries and to the chain after the last one taken.
    pub account: Nodes,
    pub len: Nodes,
    pub chain: Nodes,
    /// The path to the time of the first entry left behind, if there is one.
    pub left: Option<Nodes>,
}

/// One entry of the inbox, shown to somebody who takes no others.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EntryOpening {
    pub account: Nodes,
    /// The paths to its chain, its time, its kind and recipient, and its payload's hash.
    pub row: [Nodes; 4],
}

/// The inbox of a vault, and the vault's rule on it (Lean `Tie`). Times are in seconds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CrossL1ForcedInboxVerifier {
    chain: u64,
    inbox: [u8; 20],
    lag: u64,
    window: u64,
}

impl CrossL1ForcedInboxVerifier {
    /// `max_cross_chain_lag`: how old the block may be that a batch opens. `window`: how long an entry may wait.
    pub fn new(chain: u64, inbox: [u8; 20], max_cross_chain_lag: u64, window: u64) -> Result<Self, String> {
        if !INBOX_CHAINS.contains(&chain) {
            return Err("a chain that no inbox is on".into());
        }
        Ok(CrossL1ForcedInboxVerifier { chain, inbox, lag: max_cross_chain_lag, window })
    }

    /// From when on every batch that settles has taken an entry with this time (Lean `no_batch_leaves_it_behind`).
    pub fn deadline(&self, time: u64) -> u64 {
        time.saturating_add(self.lag.max(self.window))
    }

    fn block_anchor<'a>(&self, seen: &'a Seen, block: u64) -> Result<&'a BlockAnchor, String> {
        seen.evm.get(&self.chain).and_then(|b| b.block(block)).ok_or_else(|| "a block that this receiver does not have".into())
    }

    fn state<'a>(&self, seen: &'a Seen, block: u64) -> Result<&'a Word, String> {
        self.block_anchor(seen, block).map(|a| &a.state_root)
    }

    /// Where a batch at `now` leaves the cursor, if it takes `entries` and opens the inbox in the block with the hash `block`. The receiver authenticates `(block_number, block_hash, state_root)`
    /// in `seen`, so mutating any header field (such as `timestamp`) on an ancient block fails authentication.
    pub fn advance(&self, seen: &Seen, block: &Word, now: u64, from: &Cursor, entries: &[ForcedEntry], opening: &InboxOpening) -> Result<Cursor, String> {
        let h = header(&opening.header, block)?;
        let anchor = self.block_anchor(seen, h.number)?;
        if anchor.hash != *block || anchor.state_root != h.state {
            return Err("a header of another chain".into());
        }
        let state = &anchor.state_root;
        if now > h.timestamp.saturating_add(self.lag) {
            return Err("the block is older than the lag allows".into());
        }
        let word = |slot: Word, path: &Nodes| storage_word(state, &self.inbox, &slot, &opening.account, path).map_err(String::from);
        let len = number(&word(LEN, &opening.len)?).ok_or("not an inbox")?;
        if !entries.iter().all(ForcedEntry::fits) {
            return Err("an entry that no inbox has".into());
        }
        let to = from.after(entries).filter(|c| c.taken <= len).ok_or("more entries than the inbox has")?;
        if word(cell(to.taken, 0), &opening.chain)? != to.chain {
            return Err("other entries than the inbox has".into());
        }
        match (&opening.left, to.taken < len) {
            (None, false) => {}
            (Some(path), true) => {
                let time = number(&word(cell(to.taken + 1, 1), path)?).ok_or("not an inbox")?;
                if now > time.saturating_add(self.window) {
                    return Err("an entry left behind is over its time".into());
                }
            }
            (None, true) => return Err("entries are left behind and none is shown".into()),
            (Some(_), false) => return Err("nothing is left behind".into()),
        }
        Ok(to)
    }

    /// The entry `n` is in the inbox after the block `block`, with this chain after it: what a holder shows of its own entry. It is there in every later block.
    pub fn entry(&self, seen: &Seen, block: u64, n: u64, e: &ForcedEntry, chain: &Word, opening: &EntryOpening) -> Result<(), String> {
        let state = self.state(seen, block)?;
        let row = n.checked_add(1).ok_or("no such entry")?;
        let want = [*chain, small(e.time), e.who(), e.digest];
        for ((j, w), path) in (0..).zip(&want).zip(&opening.row) {
            if !e.fits() || storage_word(state, &self.inbox, &cell(row, j), &opening.account, path)? != *w {
                return Err("not the entry that the inbox has".into());
            }
        }
        Ok(())
    }
}

// --- Entries that anybody carries ---

/// `SSQRELAY/v1`, on the left of a word (Lean `relayTag`).
const RELAY: Word = {
    let (mut w, t, mut i) = ([0; 32], b"SSQRELAY/v1", 0);
    while i < t.len() {
        w[i] = t[i];
        i += 1;
    }
    w
};
/// The longest envelope that goes to Solana in the transaction that posts it.
pub const MAX_ENVELOPE: usize = 2_496;
/// The most signers a relayed entry has.
pub const MAX_SIGNERS: usize = 8;

/// A sealed entry, as its signers mean it (Lean `Sealed`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SealOrder {
    /// Lamports for the account that pays for the message, from whoever sends the entry.
    pub amount: u64,
    /// Who has them back if the message is not run.
    pub back: Word,
    /// [`dsig_solana_wire::sealed::commitment`], of the vault, the signers, a key and the message.
    pub commitment: Word,
    pub envelope: Vec<u8>,
    /// Who signs the message, in its order.
    pub signers: Vec<Word>,
}

impl SealOrder {
    /// What the signers sign, for one vault (Lean `orderOf`).
    pub fn digest(&self, vault: &Word) -> Word {
        let head = [RELAY, *vault, small(self.amount), self.back, self.commitment, envelope_digest(&HostKeccak256, &self.envelope)];
        HostKeccak256.keccak256_slices(&[head.as_flattened(), self.signers.as_flattened()])
    }

    /// Signed by `keys`, which are the signers' in their order.
    pub fn sign(self, vault: &Word, keys: &[SigningKey]) -> Result<RelayedSeal, String> {
        let digest = self.digest(vault);
        let s = RelayedSeal { signatures: keys.iter().map(|k| k.sign(&digest).to_bytes()).collect(), order: self };
        s.check(vault)?;
        Ok(s)
    }
}

/// An entry that goes in by whoever sends it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RelayedSeal {
    pub order: SealOrder,
    pub signatures: Vec<[u8; 64]>,
}

/// An entry on its way: who pays, the program that is called, and the call's data, which is the same through every program.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Carried {
    pub payer: Word,
    pub program: Word,
    pub data: Vec<u8>,
}

impl RelayedSeal {
    /// Its signers signed all of it, for this vault (Lean `relay`).
    pub fn check(&self, vault: &Word) -> Result<(), String> {
        let o = &self.order;
        if o.signers.is_empty() || o.signers.len() > MAX_SIGNERS || self.signatures.len() != o.signers.len() {
            return Err("not a signature for each signer".into());
        }
        if o.envelope.is_empty() || o.envelope.len() > MAX_ENVELOPE {
            return Err("an envelope that one transaction does not hold".into());
        }
        let digest = o.digest(vault);
        for (k, s) in o.signers.iter().zip(&self.signatures) {
            let key = VerifyingKey::from_bytes(k).map_err(|_| "a signer that is no key")?;
            key.verify_strict(&digest, &Signature::from_bytes(s)).map_err(|_| "the signers did not sign this")?;
        }
        Ok(())
    }

    /// Through any program, paid by anybody.
    pub fn through(&self, program: Word, payer: Word) -> Carried {
        let o = &self.order;
        let mut data = vec![o.signers.len() as u8];
        data.extend(o.signers.as_flattened());
        data.extend(self.signatures.as_flattened());
        data.extend(o.amount.to_le_bytes());
        data.extend([o.back, o.commitment].as_flattened());
        data.extend(&o.envelope);
        Carried { payer, program, data }
    }
}

impl Carried {
    /// The entry that arrives at `vault`, whoever carried it.
    pub fn arrives(&self, vault: &Word) -> Result<RelayedSeal, String> {
        fn take<'a>(b: &mut &'a [u8], n: usize) -> Result<&'a [u8], String> {
            let (x, rest) = b.split_at_checked(n).ok_or("an entry cut short")?;
            *b = rest;
            Ok(x)
        }
        let b = &mut &self.data[..];
        let n = usize::from(take(b, 1)?[0]);
        let signers = take(b, 32 * n)?.as_chunks::<32>().0.to_vec();
        let signatures = take(b, 64 * n)?.as_chunks::<64>().0.to_vec();
        let amount = u64::from_le_bytes(take(b, 8)?.try_into().expect("8 bytes"));
        let back = take(b, 32)?.try_into().expect("32 bytes");
        let commitment = take(b, 32)?.try_into().expect("32 bytes");
        let s = RelayedSeal { order: SealOrder { amount, back, commitment, envelope: b.to_vec(), signers }, signatures };
        s.check(vault)?;
        Ok(s)
    }
}

#[cfg(test)]
#[path = "forced_inbox_tests.rs"]
mod tests;
