// SPDX-License-Identifier: AGPL-3.0-or-later
//! The ledger after a batch, from the ledger before it and the batch's published data, without the program.
//!
//! The data is the tape that the run read ([`super::settle`]), and it has every record that the batch wrote or what it was made of. So whoever has a ledger goes on
//! from batch to batch with the data alone: no step book, no proof, no signature. Nothing here says that the batch was allowed. What says so is whoever took its
//! header, which has the root after it: a ledger that comes out with that root is the one that was meant, whatever the tape is, since no two ledgers have one root
//! (Lean `SolanaSquaredBook.Follow`).

use dsig_solana_wire::ledger_run::{EMPTY_DATA, GENERATION, next_first, update_of};

use super::super::bump;
use super::{Account, LIMIT, Ledger, NATIVE, Root, StepError, VkAccount, ZERO, chain, home_of, narrow, wide};
use super::state::{decimals_of, l1_asset};

/// Words of a tape before its first item, and of the block that an item's tag is in.
const HEADER: usize = 20;
const TAG: usize = 4;

const SHORT: StepError = StepError::Shape("a tape cut short");
const AMOUNT: StepError = StepError::Shape("an amount");
const NONCE: StepError = StepError::Shape("a nonce");

/// The words of an item.
struct Item<'a>(&'a [u64]);

impl Item<'_> {
    fn root(&self, at: usize) -> Root {
        self.0[at..at + 4].try_into().expect("four words")
    }
}

/// How many words each kind of item has after its tag.
fn words_of(tag: u64) -> Option<usize> {
    Some(match tag {
        3 | 4 => 0,
        5 | 16 => 32,
        6 => 12,
        7 => 24,
        8 | 11 | 19 => 36,
        9 | 13 | 17 | 20 => 16,
        18 => 44,
        10 | 21 => 4,
        12 | 14 => 20,
        15 => 8,
        _ => return None,
    })
}

/// The nonce that a leg or a change of key of `v` is for, by the word `how` of its item: how many nonces it leaves out, over a bit that says whether it is signed.
fn signed_for(v: &VkAccount, how: u64) -> Result<u64, StepError> {
    update_of(v.nonce, how >> 1).ok_or(NONCE)
}

/// The same for a leg, whose word has above the nonces left out how far off the slot is that its signature names ([`dsig_solana_wire::ledger_run::leg_how`]).
fn leg_for(v: &VkAccount, how: u64) -> Result<u64, StepError> {
    update_of(v.nonce, (how >> 1) % GENERATION).ok_or(NONCE)
}

fn sum(a: u64, b: u64) -> Result<u64, StepError> {
    a.checked_add(b).filter(|n| *n < LIMIT).ok_or(AMOUNT)
}

impl Ledger {
    /// Go on by the batch whose published data is `data`. After an error the ledger is somewhere inside the batch, and good for nothing.
    pub fn replay(&mut self, data: &[u8]) -> Result<(), StepError> {
        let words: Vec<u64> = data.as_chunks::<8>().0.iter().map(|c| u64::from_le_bytes(*c)).collect();
        let (header, mut t) = words.split_at_checked(HEADER).ok_or(SHORT)?;
        let mine = [self.acc.root(), self.done.root(), self.registry.root()].concat();
        if header[..12] != mine[..] || header[12..17] != [self.vault, self.fees, self.inbox, self.slot, self.bond_pool] {
            return Err(StepError::Shape("a tape that begins in another ledger"));
        }
        // The digest of the transaction that runs.
        let mut tx = ZERO;
        loop {
            let tag = *t.first().ok_or(SHORT)?;
            let len = words_of(tag).ok_or(StepError::Shape("an item of a kind that this program does not know"))?;
            let w = Item(t.get(TAG..TAG + len).ok_or(SHORT)?);
            t = &t[TAG + len..];
            match tag {
                3 => return Ok(()),
                4 => self.slot += 1,
                5 => self.credit(w.root(0), w.0[24])?,
                12 => self.credit(w.root(0), w.0[12])?,
                16 => {
                    self.credit(w.root(0), w.0[12])?;
                    tx = w.root(24);
                }
                // An entry that goes back is taken in and paid at once.
                17 | 18 => self.inbox = self.next_inbox()?,
                // Tokens for an account of a key. The vault's count is of lamports.
                19 => {
                    let key = w.root(0);
                    let mut v = self.of_key(&key)?;
                    let asset = l1_asset(&w.root(28), decimals_of(w.0[33]).ok_or(StepError::Shape("a kind that is not of tokens"))?);
                    bump(&mut v.port, asset, i128::from(w.0[32]));
                    self.put(key, Account::Vk(v))?;
                    self.inbox = self.next_inbox()?;
                }
                // What a transaction sends its legs have given up.
                20 => {}
                13 => {
                    let (to, lamports) = (w.root(0), w.0[4]);
                    let was = match self.get(&to) {
                        None => 0,
                        Some(Account::Svm { lamports, token: None, .. }) => *lamports,
                        Some(_) => return Err(StepError::Place),
                    };
                    self.put(to, Account::Svm { lamports: sum(was, lamports)?, token: None, data: wide(&w.root(12)) })?;
                    self.took(lamports)?;
                }
                6 => tx = w.root(0),
                7 => {
                    let (data, [kind, lamports, asset, n]) = (wide(&w.root(12)), w.root(16));
                    let new = match kind {
                        1 => Account::Svm { lamports, token: None, data },
                        2 => Account::Svm { lamports, token: Some((asset, n)), data },
                        3 => Account::Mint { lamports, asset, supply: n, data },
                        _ => return Err(StepError::Shape("an account")),
                    };
                    self.put(w.root(0), new)?;
                }
                8 => {
                    let key = w.root(0);
                    let mut v = self.of_key(&key)?;
                    bump(&mut v.port, NATIVE, i128::from(w.0[28] as i64));
                    if w.0[29] != NATIVE {
                        bump(&mut v.port, w.0[29], i128::from(w.0[30] as i64));
                    }
                    (v.commitment, v.nonce) = (wide(&w.root(24)), leg_for(&v, w.0[31])? + 1);
                    self.put(key, Account::Vk(v))?;
                }
                9 => self.vault = self.vault.checked_sub(w.0[12]).ok_or(AMOUNT)?,
                21 => (self.fees, self.vault) = (self.fees.checked_sub(w.0[0]).ok_or(AMOUNT)?, self.vault.checked_sub(w.0[0]).ok_or(AMOUNT)?),
                10 => {
                    self.fees = self.fees.checked_add(w.0[0]).ok_or(AMOUNT)?;
                    Self::mark(&mut self.done, tx, ZERO)?;
                }
                11 => {
                    let (key, next) = (w.root(0), w.root(24));
                    let mut v = self.of_key(&key)?;
                    let nonce = signed_for(&v, w.0[31])?;
                    Self::mark(&mut self.done, chain(&[key, next, [3, nonce, 0, 0]]), ZERO)?;
                    (v.vk, v.nonce) = (wide(&next), next_first(nonce).ok_or(NONCE)?);
                    self.put(key, Account::Vk(v))?;
                }
                14 => {
                    let (vk, commitment) = (w.root(0), w.root(8));
                    let floor = (w.0[14] == 1).then(|| w.root(4));
                    let port = if w.0[16] == 1 { vec![(NATIVE, i128::from(w.0[17]))] } else { vec![] };
                    let key = home_of(&vk, floor.as_ref(), &commitment, w.0[15]);
                    self.put(key, Account::Vk(VkAccount { vk: wide(&vk), floor: floor.as_ref().map(wide), commitment: wide(&commitment), port, nonce: 0 }))?;
                }
                _ if w.0[5] & 1 == 1 => drop(self.mark_mint(&w.root(0))?),
                _ if w.0[5] & 2 == 2 => {
                    let decimals = decimals_of(w.0[5] >> 8).ok_or(StepError::Shape("a kind that is not of tokens"))?;
                    drop(self.mark_bridge(&w.root(0), decimals)?)
                }
                _ => drop(self.mark_vk(w.root(0))?),
            }
        }
    }

    /// One more entry of L1's queue, whose lamports are here now.
    fn took(&mut self, lamports: u64) -> Result<(), StepError> {
        (self.vault, self.inbox) = (sum(self.vault, lamports)?, self.next_inbox()?);
        Ok(())
    }

    fn credit(&mut self, to: Root, lamports: u64) -> Result<(), StepError> {
        let mut new = self.get(&to).cloned().unwrap_or(Account::Svm { lamports: 0, token: None, data: wide(&EMPTY_DATA) });
        match &mut new {
            Account::Svm { lamports: l, .. } | Account::Mint { lamports: l, .. } => *l = sum(*l, lamports)?,
            Account::Vk(v) => bump(&mut v.port, NATIVE, i128::from(lamports)),
        }
        self.put(to, new)?;
        self.took(lamports)
    }

    fn of_key(&self, key: &Root) -> Result<VkAccount, StepError> {
        self.get(key).and_then(Account::as_vk).cloned().ok_or(StepError::NoAccount)
    }

    /// The digest of the data of the Solana account at `k`, where one is that has any.
    pub fn data_of(&self, k: &Root) -> Option<Root> {
        match self.get(k)? {
            Account::Svm { data, .. } => narrow(data).filter(|d| *d != EMPTY_DATA),
            _ => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::super::{Batch, Keys, Moves, StepLeg, Transaction, account};
    use super::super::Auth;
    use super::*;
    use dsig_solana_wire::ledger_run::{ACCOUNT, CALL, Crossing, VALUE};

    const DATA: Root = [9, 9, 9, 9];

    /// A batch with every kind of item, by whoever makes it and by whoever has its data alone: one ledger. The tape is the one that the program runs.
    #[test]
    fn the_data_of_a_batch_makes_its_ledger() {
        let keys = Keys::new([3; 32]);
        let (vk, com) = (keys.vk(), [1, 0, 0, 0]);
        let (sol, other, key) = ([11, 1, 1, 1], [12, 1, 1, 1], [13, 1, 1, 1]);
        let mint = [14, 1, 1, 1];
        // Only the last byte of each pair differs.
        let like = [11, 1, 1, 1 | (1 << 56)];
        let beside = [12, 1, 1, 1 | (1 << 56)];
        let pre = Ledger::genesis(vec![(key, account(&vk, &com))], &[vk]).unwrap();
        let mut b = Batch::new([5; 4], &pre);
        b.tick();
        b.deposit(sol, 1_000).unwrap();
        b.deposit(key, 5_000).unwrap();
        b.deposit(like, 70).unwrap();
        b.arrive(other, 40, sol, DATA).unwrap();
        // Occupied at `other` does not mean occupied at `beside`. Both arrive and neither goes back.
        let before = (b.tape.len(), b.ledger().inbox);
        b.arrive(beside, 41, sol, [7; 4]).unwrap();
        assert_eq!((b.tape[before.0], b.ledger().inbox, b.exits.len()), (13, before.1 + 1, 0));
        assert_eq!(b.arrive(other, 41, sol, [7; 4]), Err(StepError::Place));
        b.send_back(sol, 30, other, DATA).unwrap();
        b.bounce(sol, 20, other, [8; 4]).unwrap();
        assert!(!b.tokens(key, u64::MAX, other, [9; 4], 6).unwrap());
        b.register_bridge([9; 4], 6).unwrap();
        assert!(b.tokens(key, 90, other, [9; 4], 6).unwrap());
        b.register_mint(mint).unwrap();
        let next = Keys::new([4; 32]).vk();
        b.register(next).unwrap();
        let made = b.create(vk, None, com, 7).unwrap();
        b.deposit(made, 600).unwrap();
        let svm = |lamports, data: Root| Account::Svm { lamports, token: None, data: wide(&data) };
        let l1 = l1_asset(&[9; 4], 6);
        let leg = |key, lamports, auth| StepLeg { key, commitment: [2, 0, 0, 0], moves: Moves::lamports(lamports), auth };
        let t = Transaction {
            salt: [6; 4],
            writes: vec![(sol, svm(900, DATA)), (mint, Account::Mint { lamports: 60, asset: super::super::asset_of(&mint), supply: 0, data: wide(&DATA) })],
            // The first leaves some nonces out, as one that is signed again does.
            legs: vec![StepLeg { moves: Moves { lamports: -140, asset: l1, amount: -60 }, ..leg(key, 0, Auth::ClaimedFor(5)) }, leg(made, 100, Auth::Claimed)],
            exits: vec![Crossing { to: other, n: 50, kind: VALUE, data: ZERO }, Crossing::token_back(other, 60, 6, [9; 4])],
            fee: 30,
        };
        b.transaction(&t).unwrap();
        b.call(sol, 10, other, &Transaction { salt: [7; 4], writes: vec![(sol, svm(910, EMPTY_DATA))], exits: vec![], fee: 0, legs: vec![] }).unwrap();
        b.upgrade(key, next, Auth::ClaimedFor(9)).unwrap();
        assert_eq!(b.ledger().get(&key).unwrap().as_vk().unwrap().nonce, 1 << super::super::KEY_DEPTH);
        assert_eq!(b.deposits.iter().map(|d| d.kind).filter(|k| *k == ACCOUNT || *k == CALL).count(), 5);
        let tags: std::collections::BTreeSet<u64> = {
            let (mut t, mut seen) = (&b.tape[HEADER..], std::collections::BTreeSet::new());
            while let Some(&tag) = t.first() {
                seen.insert(tag);
                t = &t[TAG + words_of(tag).unwrap()..];
            }
            seen
        };
        assert_eq!(tags, (4..=20).collect(), "every kind of item but the end is in this tape");
        let mut l = pre.clone();
        l.replay(&b.published()).unwrap();
        assert_eq!((l.root(), l.accounts().collect::<Vec<_>>()), (b.ledger().root(), b.ledger().accounts().collect()));
        assert_eq!(l.data_of(&beside), Some([7; 4]));
        assert_eq!((l.inbox, l.vault), (b.ledger().inbox, b.ledger().vault));
        // From another ledger, and cut short, it is none.
        assert!(l.clone().replay(&b.published()).is_err());
        assert!(pre.clone().replay(&b.published()[..8 * 40]).is_err());
        assert_eq!((l.data_of(&other), l.data_of(&sol), l.data_of(&like)), (Some(DATA), None, None));
    }
}
