// SPDX-License-Identifier: AGPL-3.0-or-later
//! A batch and the checks of what it claims, in one run (Lean `SolanaSquaredBook/Closed`).
//!
//! The step book leaves a digest of claims, and a receiver needs what shows each of them; L1 carries every claimed transaction out
//! ([`super::l1_claims`]). The [`closed_book`] has the step book's regions, a new entry, and a region that checks a claim: the entry runs the
//! step, walks the claims, and returns the step's outputs with zero where their digest was. So its proof is one of a batch without claims.
//! The statement has the step's form, and L1 checks it by its program for the step's proofs under another key.
//!
//! What it checks is an [`Order`]: a message its signer signed above, when it was posted ([`Batch::call`]), of one System transfer, or of one `Transfer` of the SPL Token
//! program by the owner of the account. The second is the program's deployed bytecode run, by proof (Lean `paid_is_execution`). [`Closed::new`] names the first claim
//! that is of neither; such a batch is settled with its claims.

use std::sync::OnceLock;

use super::claims::{Claim, EvItem, message_salt};
use super::l1::{L1Proof, Opening1};
use super::{Batch, FUEL, Ledger, Root, StepError, ZERO, narrow, tx_of, wide};
use crate::sem_vm::{SemExecution, SemOutcome, SemTileCounts, SemVmProgram, StateAbi};
use crate::bushel_host::digest50;
use crate::solana_slot::account_proof::AccountInfoSnapshot;
use crate::solana_slot::partial_zk::SPL_TOKEN_PROGRAM_ID;
use crate::solana_squared::evidence::{StepChain, step_account};
use crate::solana_squared::{Account, Digest};

const CLOSED_SEMSTATE: &[u8] = include_bytes!("../../../artifacts/sem_vm/solana_squared_closed_step.semstate");

/// The program, as Lean emits it.
pub fn closed_book() -> &'static SemVmProgram {
    static BOOK: OnceLock<SemVmProgram> = OnceLock::new();
    BOOK.get_or_init(|| {
        let b = SemVmProgram::from_lean_state_book_bytes(CLOSED_SEMSTATE).expect("the emitted closed step book loads");
        assert_eq!(b.state_abi(), Some(StateAbi { nargs: 4, nouts: 13 }));
        b
    })
}

/// Lean `feeW`.
pub const FEE: u64 = 5_000;
/// Lean `rEnd`, `rSent`, `rPaid`.
const END: u64 = 20;
const SENT: u64 = 21;
const PAID: u64 = 22;
/// The words of the header that have where the claims' tape is and where the instance's opening: cell `9`.
const CLAIMS_AT: usize = 18;
const NAMES_AT: usize = 19;

/// A legacy message of one System transfer, which its payer signs alone (Lean `Sent`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Transfer {
    pub src: Root,
    pub dst: Root,
    /// What it has in place of a recent blockhash.
    pub life: Root,
    pub lamports: u64,
}

impl Transfer {
    /// Its bytes.
    pub fn message(&self) -> Vec<u8> {
        let mut m = vec![1, 0, 1, 3];
        [self.src, self.dst, ZERO, self.life].as_flattened().iter().for_each(|w| m.extend(w.to_le_bytes()));
        m.extend([1, 2, 2, 0, 1, 12, 2, 0, 0, 0]);
        m.extend(self.lamports.to_le_bytes());
        m
    }

    /// The transfer that `message` is, if it is one.
    pub fn read(message: &[u8]) -> Option<Self> {
        let w = |at: usize| Some(u64::from_le_bytes(message.get(at..at + 8)?.try_into().ok()?));
        let r = |at: usize| Some([w(at)?, w(at + 8)?, w(at + 16)?, w(at + 24)?]);
        let t = Transfer { src: r(4)?, dst: r(36)?, life: r(100)?, lamports: w(142)? };
        (t.message() == message).then_some(t)
    }
}

/// A legacy message of one `Transfer` of the Token program, which the owner of the first account pays for and signs alone (Lean `Paid`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TokenTransfer {
    pub payer: Root,
    pub src: Root,
    pub dst: Root,
    pub life: Root,
    pub amount: u64,
}

fn words_of(b: &[u8]) -> Vec<u64> {
    b.chunks(8).map(|c| c.iter().rev().fold(0, |w, b| w << 8 | u64::from(*b))).collect()
}

fn root_at(message: &[u8], at: usize) -> Option<Root> {
    words_of(message.get(at..at + 32)?).try_into().ok()
}

impl TokenTransfer {
    pub fn message(&self) -> Vec<u8> {
        let mut m = vec![1, 0, 1, 4];
        let program = words_of(&SPL_TOKEN_PROGRAM_ID).try_into().expect("32 bytes");
        [self.payer, self.src, self.dst, program, self.life].as_flattened().iter().for_each(|w| m.extend(w.to_le_bytes()));
        m.extend([1, 3, 3, 1, 2, 0, 9, 3]);
        m.extend(self.amount.to_le_bytes());
        m
    }

    pub fn read(message: &[u8]) -> Option<Self> {
        let amount = u64::from_le_bytes(message.get(172..180)?.try_into().ok()?);
        let t = TokenTransfer { payer: root_at(message, 4)?, src: root_at(message, 36)?, dst: root_at(message, 68)?, life: root_at(message, 132)?, amount };
        (t.message() == message).then_some(t)
    }
}

/// A message that an entry of the queue ordered, and for a transfer of tokens the two accounts as they were: the ledger has the digests of their data.
#[derive(Clone, Debug, Default)]
pub struct Order {
    pub message: Vec<u8>,
    pub accounts: Vec<AccountInfoSnapshot>,
}

/// What an instance's digest is made of ([`super::super::evidence::StepChain::instance`]): its identity above, and the digest of the configuration by which its
/// messages name it. A ledger whose instance names a checker of floors has another form, which the program does not open.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Opening {
    pub id: Digest,
    pub chain: Digest,
}

impl Opening {
    pub fn of(chain: &StepChain) -> Option<Self> {
        chain.floors.is_none().then_some(Opening { id: chain.id, chain: chain.solana? })
    }

    pub fn instance(&self) -> Root {
        super::instance_of(&digest50(b"solana-squared.step-solana/v1", &[&self.id, &self.chain]))
    }

    /// The lifetime of the message number `nonce` of this instance.
    pub fn life(&self, nonce: u64) -> Root {
        let [a, b, c, _] = super::short(&self.chain);
        [a, b, c, nonce]
    }

    fn words(&self) -> Vec<u64> {
        [words_of(&self.id), words_of(&self.chain), words_of(super::step_book().book_digest())].concat()
    }
}

/// A batch whose every claim the program checks.
#[derive(Clone)]
pub struct Closed {
    batch: Batch,
    names: Opening,
    /// The claims' tape, for a batch whose own ends at a multiple of two cells.
    tape: Vec<u64>,
}

/// Lamports of an account of the System program without data.
fn wallet(a: &Account) -> Option<u64> {
    match a {
        Account::Svm { lamports, token: None, data } if narrow(data)? == super::EMPTY_DATA => Some(*lamports),
        _ => None,
    }
}

/// What the lane of `claim` reads, when it is the evidence of the message `message`.
fn sent(claim: &Claim, message: &[u8], names: &Opening) -> Option<Vec<u64>> {
    let t = Transfer::read(message)?;
    let Claim::Evidence { tx, slot, fee: FEE, items } = claim else { return None };
    let [EvItem::Posted, EvItem::Write { key: k, old: Some(a), new: a_ }, EvItem::Write { key: j, old: b, new: b_ }] = &items[..] else { return None };
    let (l, l_, m_) = (wallet(a)?, wallet(a_)?, wallet(b_)?);
    let m = b.as_ref().map_or(Some(0), wallet)?;
    let ran = names.life(t.life[3]) == t.life
        && *tx == tx_of(&message_salt(message), &[], [*k, *j].into_iter())
        && (*k, *j) == (t.src, t.dst)
        && l.checked_sub(FEE).and_then(|l| l.checked_sub(t.lamports)) == Some(l_)
        && m.checked_add(t.lamports) == Some(m_);
    ran.then(|| [&[SENT, 0, 0, 0][..], &t.src, &t.dst, &t.life, &[t.lamports, l, m, b.is_some() as u64, *slot, 0, 0, 0]].concat())
}

/// Tokens of one asset in an account, its lamports and the digest of its data.
fn tokens(a: &Account) -> Option<(u64, u64, u64, Root)> {
    match a {
        Account::Svm { lamports, token: Some((asset, n)), data } => Some((*lamports, *asset, *n, narrow(data)?)),
        _ => None,
    }
}

/// What the lane of a transfer of tokens reads.
fn paid(claim: &Claim, o: &Order, names: &Opening) -> Option<Vec<u64>> {
    let t = TokenTransfer::read(&o.message)?;
    let Claim::Evidence { tx, slot, fee: FEE, items } = claim else { return None };
    let [EvItem::Posted, EvItem::Write { key: p, old: Some(l), new: l_ }, EvItem::Write { key: k, old: Some(a), new: a_ }, EvItem::Write { key: j, old: Some(b), new: b_ }] = &items[..]
    else {
        return None;
    };
    let (l, l_, a, a_, b, b_) = (wallet(l)?, wallet(l_)?, tokens(a)?, tokens(a_)?, tokens(b)?, tokens(b_)?);
    // The data the digests are of.
    let data = |k: &Root, was: (u64, u64, u64, Root)| {
        let s = o.accounts.iter().find(|s| s.pubkey[..] == wide(k)[..32])?;
        (tokens(&step_account(s).ok()?) == Some(was)).then(|| words_of(&s.data))
    };
    let (own, other) = (data(k, a)?, data(j, b)?);
    let ran = names.life(t.life[3]) == t.life
        && *tx == tx_of(&message_salt(&o.message), &[], [*p, *k, *j].into_iter())
        && (*p, *k, *j) == (t.payer, t.src, t.dst)
        && own[4..8] == t.payer
        && own[..4] == other[..4]
        && l.checked_sub(FEE) == Some(l_)
        && a.2.checked_sub(t.amount).map(|n| (a.0, a.1, n, a.3)) == Some(a_)
        && b.2.checked_add(t.amount).map(|n| (b.0, b.1, n, b.3)) == Some(b_);
    let amounts = [t.amount, l, a.2, a.0, b.2, b.0, *slot, 0];
    ran.then(|| [&[PAID, 0, 0, 0][..], &t.payer, &t.src, &t.dst, &t.life, &amounts, &own[..4], &own[9..], &other[4..8], &other[9..]].concat())
}

impl Closed {
    /// `orders` has the message of each claim of `batch`, and `names` opens its instance.
    pub fn new(batch: Batch, names: Opening, orders: &[Order]) -> Result<Self, String> {
        if names.instance() != batch.inst {
            return Err("a batch of another instance".into());
        }
        if batch.claims.len() != orders.len() {
            return Err(format!("{} orders of {} claims", orders.len(), batch.claims.len()));
        }
        let mut tape = Vec::new();
        for (i, (c, o)) in batch.claims.iter().zip(orders).enumerate() {
            let lane = sent(c, &o.message, &names).or_else(|| paid(c, o, &names));
            tape.extend(lane.ok_or_else(|| format!("claim {i} is not one that the program checks: a transfer that the queue ordered"))?);
        }
        tape.extend([END, 0, 0, 0]);
        Ok(Closed { batch, names, tape })
    }

    pub fn ledger(&self) -> &Ledger {
        self.batch.ledger()
    }

    pub fn batch(&self) -> &Batch {
        &self.batch
    }

    fn arena(&self) -> Vec<u64> {
        let mut a = self.batch.arena();
        a.resize(a.len().next_multiple_of(4), 0);
        a[NAMES_AT] = a.len() as u64 / 2;
        a.extend(self.names.words());
        a[CLAIMS_AT] = a.len() as u64 / 2;
        a.extend(&self.tape);
        a
    }

    fn execute(&self, arena: Vec<u64>) -> Result<SemExecution, StepError> {
        let exec = closed_book().execute_with_args(0, 0, 0, &self.batch.inst, FUEL, self.batch.pre, arena)?;
        if exec.statement.outcome != SemOutcome::Ok {
            return Err(StepError::Refused);
        }
        Ok(exec)
    }

    /// Run the program: the step, and its claims.
    pub fn run(&self) -> Result<SemExecution, StepError> {
        let exec = self.execute(self.arena())?;
        if exec.statement.settled_root != self.batch.ledger.root() {
            return Err(StepError::Shape("a ledger that is not the one the program leaves"));
        }
        Ok(exec)
    }

    /// Close the batch with a proof for L1 in a room of the counts `room`, and the ledger after it. The proof names no claim.
    pub fn prove_l1(self, opening: Opening1, room: &SemTileCounts, entropy: [u8; 32]) -> Result<(L1Proof, Ledger), StepError> {
        Ok((L1Proof::of(closed_book(), self.run()?, opening, room, entropy)?, self.batch.ledger))
    }
}

/// The room's name: where its shape and its programs are, beside the batches'.
pub const ROOM: &str = "closed";

/// How many items of each kind the room of closed batches has.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Room {
    pub ticks: usize,
    /// Deposits to Solana accounts and free addresses.
    pub credits: usize,
    /// Orders of lamports, and of tokens.
    pub lamports: usize,
    pub tokens: usize,
}

pub const CLOSED: Room = Room { ticks: 4, credits: 8, lamports: 8, tokens: 8 };

impl Room {
    /// A batch that fills it.
    fn full(&self) -> Result<Closed, StepError> {
        // The payer, whose account at 1 has tokens of the mint 3, as another's at 2 has.
        let (payer, mint) = ([1 << 20, 0, 0, 0], [3, 0, 0, 0]);
        let accounts = [([1 << 21, 0, 0, 0], payer), ([1 << 22, 0, 0, 0], [9, 0, 0, 0])].map(|(k, owner)| token_account(&k, &mint, &owner, 1, 1_000));
        let genesis = accounts.iter().map(|a| Ok((root_at(&a.pubkey, 0).expect("32 bytes"), empty(step_account(a).map_err(|_| StepError::Shape("a token account"))?)))).collect::<Result<_, StepError>>()?;
        let names = Opening { id: [1; 50], chain: [2; 50] };
        let mut b = Batch::new(names.instance(), &Ledger::genesis(genesis, &[])?);
        (0..self.ticks).for_each(|_| b.tick());
        let [src, dst] = accounts.each_ref().map(|a| root_at(&a.pubkey, 0).expect("32 bytes"));
        [src, dst].into_iter().chain((2..self.credits).map(|_| payer)).try_for_each(|k| b.deposit(k, 1))?;
        let mut orders = Vec::new();
        for i in 0..self.lamports as u64 {
            let t = Transfer { src: payer, dst: [1 << 23 | i, 0, 0, 0], life: names.life(i), lamports: 1 };
            order(&mut b, &t, FEE + 1)?;
            orders.push(Order { message: t.message(), accounts: vec![] });
        }
        for i in 0..self.tokens as u64 {
            let t = TokenTransfer { payer, src, dst, life: names.life(1 << 32 | i), amount: 1 };
            order_tokens(&mut b, &t, FEE)?;
            let accounts = vec![token_account(&src, &mint, &payer, 1, 1_000 - i), token_account(&dst, &mint, &[9, 0, 0, 0], 1, 1_000 + i)];
            orders.push(Order { message: t.message(), accounts });
        }
        Closed::new(b, names, &orders).map_err(|_| StepError::Shape("a room"))
    }

    /// The counts of every proof in this room.
    pub fn counts(&self) -> Result<SemTileCounts, StepError> {
        Ok(SemTileCounts::of(&self.full()?.run()?))
    }

    /// What `ssq-l1-emit` reads of the room ([`super::l1::Room::shape_files`]).
    pub fn shape_files(&self) -> Result<Vec<(&'static str, String)>, StepError> {
        let exec = self.full()?.run()?;
        let counts = SemTileCounts::of(&exec);
        super::l1::shape_files_of_run(closed_book(), exec, &counts)
    }
}

/// An account of the Token program at `key`: initialized, of `mint`, with `amount` for `owner`, and with no delegate.
fn token_account(key: &Root, mint: &Root, owner: &Root, lamports: u64, amount: u64) -> AccountInfoSnapshot {
    let b = |r: &Root| -> [u8; 32] { wide(r)[..32].try_into().expect("32 bytes") };
    let mut data = [&b(mint)[..], &b(owner), &amount.to_le_bytes(), &[0; 93]].concat();
    data[108] = 1;
    AccountInfoSnapshot { pubkey: b(key), lamports, owner: SPL_TOKEN_PROGRAM_ID, executable: false, data }
}

/// The account without its lamports, as a ledger begins with it.
fn empty(mut a: Account) -> Account {
    if let Account::Svm { lamports, .. } = &mut a {
        *lamports = 0;
    }
    a
}

/// Take in the entry of the queue that ordered `t` with `with` lamports for its payer, and run it.
pub fn order_tokens(b: &mut Batch, t: &TokenTransfer, with: u64) -> Result<(), StepError> {
    let shape = StepError::Shape("a transfer of tokens that does not run");
    let left = b.ledger().get(&t.payer).map_or(Some(0), wallet).and_then(|l| l.checked_add(with)?.checked_sub(FEE));
    let moved = |k: &Root, f: &dyn Fn(u64) -> Option<u64>| match b.ledger().get(k) {
        Some(Account::Svm { lamports, token: Some((a, n)), data }) => f(*n).map(|n| Account::Svm { lamports: *lamports, token: Some((*a, n)), data: *data }),
        _ => None,
    };
    let (from, to) = (moved(&t.src, &|n| n.checked_sub(t.amount)), moved(&t.dst, &|n| n.checked_add(t.amount)));
    let (Some(left), Some(from), Some(to)) = (left, from, to) else { return Err(shape) };
    let left = Account::Svm { lamports: left, token: None, data: wide(&super::EMPTY_DATA) };
    let writes = vec![(t.payer, left), (t.src, from), (t.dst, to)];
    b.call(t.payer, with, t.payer, &super::Transaction { salt: message_salt(&t.message()), writes, fee: FEE, ..Default::default() })
}

/// Take in the entry of the queue that ordered `t` with `with` lamports for its payer, and run it.
pub fn order(b: &mut Batch, t: &Transfer, with: u64) -> Result<(), StepError> {
    let lamports = |k: &Root| b.ledger().get(k).map_or(Some(0), wallet).ok_or(StepError::Shape("an account that is not a wallet"));
    let short = StepError::Shape("a payer without what it sends");
    let left = lamports(&t.src)?.checked_add(with).and_then(|l| l.checked_sub(FEE.checked_add(t.lamports)?)).ok_or(short)?;
    let more = lamports(&t.dst)?.checked_add(t.lamports).ok_or(StepError::Shape("an amount"))?;
    let of = |n| Account::Svm { lamports: n, token: None, data: wide(&super::EMPTY_DATA) };
    let writes = vec![(t.src, of(left)), (t.dst, of(more))];
    b.call(t.src, with, t.src, &super::Transaction { salt: message_salt(&t.message()), writes, fee: FEE, ..Default::default() })
}

#[cfg(test)]
#[path = "closed_tests.rs"]
mod tests;
