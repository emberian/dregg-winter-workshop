// SPDX-License-Identifier: AGPL-3.0-or-later
//! A batch's proof as L1 checks it.
//!
//! The proof is transparent and hashes with Keccak-256. [`L1Proof::words`] writes it down as the words its transcript absorbs and the
//! openings of its trees, which is what `dsig_solana_wire::semvm` reads. The words the claim batch absorbs first, the number of
//! claims and each claim's value, are not among them: L1 has computed them when the transcript comes to them, and lays its own
//! (Lean `PanZk.Zkvm.TransparentClosingLaid`). A batch is proved in a [`Room`], a number of items of each
//! kind it may have, and all proofs of one room are checked by one key ([`L1Proof::key`]), made from the verifier
//! `ssq-l1-emit` writes for the room ([`Room::shape_files`], Lean `PanZk.Zkvm.SolanaSquared.L1`). The challenge field is
//! `GF(2^192)`, whose values are three words.
//!
//! Such a proof hides nothing: an L1 vault's batches are public, and whoever settles one publishes what it did.

use std::sync::OnceLock;

use dsig_solana_wire::ledger_run::Crossing;
use dsig_binfield::transcript::{ChainEvent, with_chain_tap};
use dsig_binfield::{BinExt192, BinTarget, ChallengeField};
use dsig_solana_wire::semvm::key::{self, Event, Form, Opening, make};

use super::fold::shape_files_of;
use crate::transparent_child::TransparentChild;
use super::super::Account;
use super::{Auth, Batch, Keys, Ledger, Moves, Root, StepError, StepLeg, Transaction, ZERO, account, asset_of, step_book, tx_of};
use crate::sem_vm::{ChainOpening, SemBinPcsPolicy, SemExecution, SemVmProgram, SemProveInput, SemProveOptions, SemTileCounts, SemVmBinPcsProof, SemVmError, SemVmStatement};

/// The opening of a proof for L1: its target, and its shape.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Opening1 {
    pub target: BinTarget,
    pub shape: ChainOpening,
}

impl Opening1 {
    /// Everyday80 at rate `2^-4`.
    pub const EVERYDAY: Self = Self { target: BinTarget::Everyday80, shape: ChainOpening::EVEN };
    /// Common128 at rate `2^-4`.
    pub const COMMON: Self = Self { target: BinTarget::Common128, shape: ChainOpening::EVEN };

    /// Common128 at the rate a room is proved at for L1 ([`Self::of_room_at`]).
    pub fn of_room(name: &str) -> Self {
        Self::of_room_at(BinTarget::Common128, name)
    }

    /// `target` at the rate a room is proved at for L1. Bytes of proof are what L1 charges for, in transactions: a code of lower rate has
    /// fewer queries (at Common128 38 at `2^-6` where 58 are at `2^-4`), and its prover a codeword four times as long. The rooms of one
    /// batch are proved in seconds either way; the larger ones, and the certificates', stay at `2^-4`.
    pub fn of_room_at(target: BinTarget, name: &str) -> Self {
        let even = ChainOpening::EVEN;
        let log_inv_rate = if matches!(name, "small" | "large" | "open" | "claims" | "closed" | "keyed" | "panel") { 6 } else { even.log_inv_rate };
        Self { target, shape: ChainOpening { log_inv_rate, ..even } }
    }

    pub fn policy(&self) -> SemBinPcsPolicy {
        SemBinPcsPolicy::keccak_shaped(self.target, self.shape)
    }
}

pub fn policy() -> SemBinPcsPolicy {
    Opening1::EVERYDAY.policy()
}

/// How many items of each kind a batch has at most.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Room {
    pub ticks: usize,
    /// Deposits to accounts of keys, and to Solana accounts and free addresses.
    pub deposits: usize,
    pub credits: usize,
    /// Deposits to an address that shares the first digit of its place with another ([`dsig_solana_wire::places`]). A batch that touches such an account fits no room without: each time takes a tree more, and the
    /// first time, when the two get it, one that is hashed.
    pub shared: usize,
    /// Accounts that come down, and calls or accounts given back.
    pub arrivals: usize,
    pub bounces: usize,
    /// Entries of tokens, which go back.
    pub tokens: usize,
    /// Calls that run. In a room without transactions they have the exits and the writes between them, else one write each.
    pub calls: usize,
    pub registers: usize,
    /// No more than one when nothing is registered.
    pub creates: usize,
    pub transactions: usize,
    /// Of all transactions together, each of which has one or more. A leg that leaves a claim takes the room of one that is signed.
    pub legs: usize,
    pub exits: usize,
    /// Solana accounts written, and how many of them may be mints.
    pub writes: usize,
    pub mints: usize,
    /// Of `creates`, accounts with a floor; and changes of key, of those at most, each of which is signed. One that leaves a claim takes the room of one that is signed.
    pub floors: usize,
    pub upgrades: usize,
}

const NONE: Room = Room { ticks: 0, deposits: 0, credits: 0, shared: 0, arrivals: 0, bounces: 0, tokens: 0, calls: 0, registers: 0, creates: 0, transactions: 0, legs: 0, exits: 0, writes: 0, mints: 0, floors: 0, upgrades: 0 };

/// The rooms with programs beside the crate, the smallest first. `large` is the largest whose tables are no longer than `2^13` lanes,
/// and `huge` the largest at `2^15`: a hundred transactions of 127 signed legs between them.
///
/// Each kind of item a room has costs every check in it, so these three have none that makes or registers an account. `open` is
/// `large` with every kind of item L1 takes: a vault names its key beside the others', and then no deposit, wherever it goes, is
/// one that its proofs cannot take in, and no account's change of key either. `claims` has room for what leaves claims too: Solana transactions, legs under keys the program
/// does not read, floors and changes of key. L1 settles a batch of it with an account of the claims ([`super::l1_claims`]). `span`
/// is for many batches at once ([`super::span`]): a thousand transactions, its tables no longer than `2^18` lanes. `queue` is of a vault that takes entries
/// alone ([`super::super::mempool`]): what an entry can do, and nothing else.
pub const ROOMS: [(&str, Room); 7] = [
    ("small", Room { ticks: 1, deposits: 1, transactions: 2, legs: 3, exits: 1, ..NONE }),
    ("large", Room { ticks: 4, deposits: 4, transactions: 20, legs: 31, exits: 16, ..NONE }),
    ("huge", Room { ticks: 4, deposits: 4, transactions: 100, legs: 127, exits: 64, ..NONE }),
    ("open", Room { ticks: 4, deposits: 4, credits: 4, shared: 4, arrivals: 4, bounces: 4, tokens: 4, registers: 2, creates: 2, upgrades: 2, transactions: 20, legs: 31, exits: 16, ..NONE }),
    ("claims", Room {
        ticks: 4, deposits: 4, credits: 4, shared: 4, arrivals: 4, bounces: 4, tokens: 4, calls: 4, registers: 4, creates: 4, transactions: 8, legs: 15, exits: 8, writes: 16, mints: 2,
        floors: 2, upgrades: 2,
    }),
    ("span", Room { ticks: 16, deposits: 16, transactions: 1_000, legs: 1_023, exits: 128, ..NONE }),
    ("queue", Room { deposits: 2, credits: 8, shared: 2, arrivals: 2, bounces: 8, tokens: 2, calls: 8, exits: 16, writes: 32, ..NONE }),
];

/// What the keys of a room are made of.
pub struct Programs {
    /// The verifier that Lean emits for the room's proofs.
    pub programs: Vec<u8>,
    /// The rows of the circuits those run over. The rooms of one book share them: L1 holds them once.
    pub book: Vec<u64>,
    /// The words of the header that verifier was written for ([`L1Proof::streams`]).
    pub header: Vec<u64>,
}

impl Programs {
    /// Those of the room `name`, from the directory of all rooms (`artifacts/sem_vm/solana_squared_l1`).
    pub fn read(rooms: &std::path::Path, name: &str) -> Result<Self, String> {
        let of = |name: &str| {
            let path = rooms.join(name).join("verifier.vops");
            std::fs::read(&path).map_err(|e| format!("{}: {e} (scripts/emit-all panzk/solana-squared-l1)", path.display()))
        };
        let path = rooms.join(name).join("header.txt");
        let header = std::fs::read_to_string(&path).map_err(|e| format!("{}: {e}", path.display()))?;
        // A line is a place and the word there, in hex.
        let word = |l: &str| l.split_once(" 0x").and_then(|(_, w)| u64::from_str_radix(w, 16).ok()).ok_or_else(|| format!("{}: {l}", path.display()));
        let header = header.lines().filter(|l| !l.starts_with('#')).map(word).collect::<Result<_, _>>()?;
        Ok(Self { programs: of(name)?, book: key::book(&of(Self::whole(name))?)?, header })
    }

    /// The room of the book of `name` that has every circuit any of the book's rooms has.
    fn whole(name: &str) -> &str {
        match name {
            super::l1_floor::ROOM | super::fold::ROOT | super::l1_wallet::ROOM => name,
            "panel" => name,
            _ if super::closed::ROOMS.iter().any(|r| r.0 == name) => "keyed",
            _ => "claims",
        }
    }

    /// The files that [`Self::read`] reads for the room `name`, in the directory of all rooms.
    pub fn files(name: &str) -> Vec<String> {
        let mut all = vec![format!("{name}/header.txt"), format!("{name}/verifier.vops"), format!("{}/verifier.vops", Self::whole(name))];
        all.dedup();
        all
    }
}

/// The same pair as ClosedWorld.Ends.sharingTooth, sharing digit zero alone.
pub(super) const SHARING: (Root, Root) = ([1231, 0, 0, 0], [37303, 0, 0, 0]);

/// Both books use the same tree regions. The sizing batch splits one digit on the first deposit
/// and follows the nested paths on subsequent accesses. Allow all these paths to go the full
/// eight digits. Each extra digit repeats treeProg, nestProg and the 32-level climb, plus loneProg
/// only when splitting. Measure those costs separately, changing just the presence of a neighbour.
pub(super) fn counts_with_splits(exec: &SemExecution, shared: usize) -> Result<SemTileCounts, StepError> {
    use dsig_solana_wire::places::TREES;
    let mut room = SemTileCounts::of(exec);
    if shared == 0 {
        return Ok(room);
    }
    let measure = |neighbour: bool, existing: bool| -> Result<SemTileCounts, StepError> {
        let accounts = [neighbour.then_some(SHARING.0), existing.then_some(SHARING.1)].into_iter().flatten().map(|k| (k, account(&[1; 4], &ZERO))).collect();
        let mut b = Batch::new([1; 4], &Ledger::genesis(accounts, &[])?);
        b.deposit(SHARING.1, 1)?;
        Ok(SemTileCounts::of(&b.run()?))
    };
    let (empty, split) = (measure(false, false)?, measure(true, false)?);
    let (single, nested) = (measure(false, true)?, measure(true, true)?);
    // Each activation of rNest in the fixture is one shared digit. Only the first is a split.
    let updates = room.activations[20].checked_sub(1).ok_or(StepError::Shape("no nested path in the sizing batch"))?;
    let extra = |a: usize, b: usize, c: usize, d: usize| (TREES - 2) * ((b - a) + updates * (d - c));
    for i in 0..empty.activations.len() {
        room.activations[i] += extra(empty.activations[i], split.activations[i], single.activations[i], nested.activations[i]);
    }
    room.arena_words += extra(empty.arena_words, split.arena_words, single.arena_words, nested.arena_words);
    room.hash_ops += extra(empty.hash_ops, split.hash_ops, single.hash_ops, nested.hash_ops);
    Ok(room)
}

/// Only named rooms have a cache slot. Serialize their first measurements so two full
/// sizing runs do not overlap. Warm lookups only copy the counts.
pub(super) fn room_counts<R: PartialEq, const N: usize>(
    room: &R, rooms: &[(&str, R); N], cache: &[OnceLock<Result<SemTileCounts, StepError>>; N], measure: impl FnOnce() -> Result<SemTileCounts, StepError>,
) -> Result<SemTileCounts, StepError> {
    static MEASURING: std::sync::Mutex<()> = std::sync::Mutex::new(());
    let Some(i) = rooms.iter().position(|(_, r)| r == room) else {
        return measure();
    };
    cache[i].get_or_init(|| {
        let _guard = MEASURING.lock().unwrap_or_else(|e| e.into_inner());
        measure()
    }).clone()
}

impl Room {
    /// A batch that fills it.
    pub fn full(&self) -> Result<Batch, StepError> {
        let keys = Keys::sizing();
        // One transaction has the legs the others leave, each of its own account.
        let most = (self.legs + 1).checked_sub(self.transactions).filter(|n| *n > 0).ok_or(StepError::Shape("a transaction without a leg"))?;
        let who = |i: usize| -> Root { [i as u64 + 1, 0, 0, 0] };
        let mint = |i: usize| -> Root { [1 << 22 | i as u64, 0, 0, 0] };
        let mints: Vec<Root> = (0..self.mints).map(mint).collect();
        let (one, other) = SHARING;
        let accounts = (0..most).map(|i| (who(i), account(&keys.vk(), &ZERO))).chain((self.shared > 0).then(|| (one, account(&keys.vk(), &ZERO))));
        let ledger = Ledger::genesis_with(accounts.collect(), &[], &mints)?;
        let mut b = Batch::new([1; 4], &ledger);
        (0..self.ticks).for_each(|_| b.tick());
        (0..self.deposits).try_for_each(|_| b.deposit(who(0), self.exits as u64))?;
        // To an address nobody has: the first of them, where some may, is one that shares a digit with an account's, so that the two get a tree.
        let to = if self.shared > 0 { other } else { [u32::MAX as u64, 0, 0, 0] };
        (0..self.credits + self.shared).try_for_each(|_| b.deposit(to, 1))?;
        (0..self.arrivals as u64).try_for_each(|i| b.arrive([1 << 24 | i, 0, 0, 0], 1, ZERO, [5; 4]))?;
        (0..self.bounces).try_for_each(|_| b.send_back([1 << 24, 0, 0, 0], 1, ZERO, [5; 4]))?;
        (0..self.tokens).try_for_each(|_| b.tokens_back(who(0), 1, ZERO, [5; 4], 6))?;
        for i in 0..self.calls {
            let alone = self.transactions == 0;
            let (n, exits) = (if alone { self.writes / self.calls } else { 1 }, if alone && i == 0 { self.exits } else { 0 });
            // The payer first, which has what it came with or pays it all above, and then accounts of nothing.
            let at = |j: usize| -> Root { [1 << 25 | (i * n + j) as u64, 0, 0, 0] };
            let kept = |j: usize| if j == 0 && exits == 0 { 1 } else { 0 };
            let writes = (0..n).map(|j| (at(j), Account::Svm { lamports: kept(j), token: None, data: [0; 50] })).collect();
            let t = Transaction { salt: [i as u64, 1, 0, 0], writes, exits: vec![Crossing::value(who(0), 1); exits], ..Transaction::default() };
            b.call(at(0), exits.max(1) as u64, ZERO, &t)?;
        }
        // The key the accounts are made with, and then those that some of them change to.
        (0..self.registers as u64).try_for_each(|i| b.register(if i == 0 { keys.vk() } else { [1 << 20 | i, 1, 0, 0] }))?;
        let made = (0..self.creates as u64)
            .map(|i| b.create(keys.vk(), (i < self.floors as u64).then_some([9; 4]), ZERO, i))
            .collect::<Result<Vec<Root>, StepError>>()?;
        let next = [1 << 20 | 1, 1, 0, 0];
        for k in &made[..self.upgrades] {
            let by = keys.changes(k, &next, 0, &[1; 4]).ok_or(StepError::Shape("a change of key without one"))?;
            b.upgrade(*k, next, Auth::Signed(by))?;
        }
        for t in 0..self.transactions {
            let (n, exits) = if t == 0 { (most, self.exits) } else { (1, 0) };
            let salt = [t as u64, 0, 0, 0];
            let paid = vec![Crossing::value(who(0), 1); exits];
            // Accounts of nothing, made in the first.
            let writes: Vec<(Root, Account)> = (0..if t == 0 { self.writes } else { 0 })
                .map(|i| match i.checked_sub(self.mints) {
                    None => (mint(i), Account::Mint { lamports: 0, asset: asset_of(&mint(i)), supply: 0, data: [0; 50] }),
                    Some(i) => ([1 << 23 | i as u64, 0, 0, 0], Account::Svm { lamports: 0, token: None, data: [0; 50] }),
                })
                .collect();
            let tx = tx_of(&salt, &paid, writes.iter().map(|w| w.0).chain((0..n).map(who)));
            let legs = (0..n)
                .map(|i| {
                    let (key, moves) = (who(i), Moves::lamports(if i == 0 { -(exits as i64) } else { 0 }));
                    let nonce = b.ledger().get(&key).and_then(|a| a.as_vk()).ok_or(StepError::NoAccount)?.nonce;
                    let m = b.leg_digest(&tx, &key, &ZERO, &moves).ok_or(StepError::NoAccount)?;
                    let auth = Auth::Signed(keys.sign(nonce, &m).ok_or(StepError::Shape("more legs than keys"))?);
                    Ok(StepLeg { key, commitment: ZERO, moves, auth })
                })
                .collect::<Result<_, StepError>>()?;
            b.transaction(&Transaction { salt, writes, legs, exits: paid, ..Transaction::default() })?;
        }
        Ok(b)
    }

    /// The counts of every proof in this room.
    pub fn counts(&self) -> Result<SemTileCounts, StepError> {
        static COUNTS: [OnceLock<Result<SemTileCounts, StepError>>; ROOMS.len()] = [const { OnceLock::new() }; ROOMS.len()];
        room_counts(self, &ROOMS, &COUNTS, || counts_with_splits(&self.full()?.run()?, self.shared))
    }

    /// What `ssq-l1-emit` reads of the room: the shape of a proof in it, `(name, text)`. The programs are of the coprocessors and the
    /// claim batch, which are the same under either hash; the emitter reads the transcript of the kind recursion uses.
    pub fn shape_files(&self) -> Result<Vec<(&'static str, String)>, StepError> {
        let exec = self.full()?.run()?;
        let counts = counts_with_splits(&exec, self.shared)?;
        shape_files_of_run(step_book(), exec, &counts)
    }
}

/// A run proved for L1, a batch's or a certificate's ([`super::l1_floor`]).
#[derive(Clone, Debug)]
pub struct L1Proof {
    /// The book the run is of.
    pub program: &'static SemVmProgram,
    pub statement: SemVmStatement,
    pub proof: SemVmBinPcsProof<BinExt192>,
    /// The opening it was proved with, which its key is of.
    pub opening: Opening1,
}

impl Batch {
    /// Close the batch with a proof for L1 in a room of the counts `room`, and the ledger after it. The proof names the claims the
    /// batch leaves, and L1 settles by it only when it has established them itself: [`super::l1_claims::script`] of [`Batch::claims`]
    /// says how, or which claim it cannot.
    pub fn prove_l1(self, opening: Opening1, room: &SemTileCounts, entropy: [u8; 32]) -> Result<(L1Proof, Ledger), StepError> {
        Ok((L1Proof::of(step_book(), self.run()?, opening, room, entropy)?, self.ledger))
    }
}

/// The files `ssq-l1-emit` reads of the form of the runs of `program` in `room`, from one of them.
pub(super) fn shape_files_of_run(program: &'static SemVmProgram, exec: SemExecution, room: &SemTileCounts) -> Result<Vec<(&'static str, String)>, StepError> {
    let (statement, table) = program.assemble_owned_with_room(exec, room)?;
    let policy = super::fold::policy().over::<BinExt192>();
    let proof = program.prove(SemProveInput::PlainTable { statement: &statement, table }, &SemProveOptions::new(policy, [0; 32]))?;
    Ok(shape_files_of(&TransparentChild { program, statement, policy, proof })?)
}

impl L1Proof {
    /// Prove the run `exec` of `program` in a room of the counts `room`.
    pub fn of(program: &'static SemVmProgram, exec: SemExecution, opening: Opening1, room: &SemTileCounts, entropy: [u8; 32]) -> Result<Self, SemVmError> {
        let (statement, table) = program.assemble_owned_with_room(exec, room)?;
        let options = SemProveOptions::new(opening.policy().over::<BinExt192>(), entropy);
        let proof = program.prove(SemProveInput::PlainTable { statement: &statement, table }, &options)?;
        Ok(L1Proof { program, statement, proof, opening })
    }

    /// The receiver's policy.
    pub fn policy(&self) -> SemBinPcsPolicy<BinExt192> {
        self.opening.policy().over::<BinExt192>()
    }

    /// The native verifier's check of the proof.
    pub fn verify(&self) -> Result<(), SemVmError> {
        #[cfg(test)]
        tests::VERIFICATIONS.set(tests::VERIFICATIONS.get() + 1);
        self.program.verify(&self.statement, &self.proof, &self.policy())
    }

    /// The transcript, and which of the words it absorbs L1 lays itself, the first of them and one past the last: those from where
    /// the claim batch starts to its first draw, the number of claims and the value of each.
    fn absorbed(&self) -> Result<(Vec<ChainEvent>, core::ops::Range<usize>), SemVmError> {
        let ((r, marks), t) = with_chain_tap(|| crate::transparent_child::with_marks(|| self.verify()));
        r?;
        let start = marks.iter().find(|m| m.0 == "end").ok_or_else(|| SemVmError::Opening("a proof without a claim batch".into()))?.1;
        let words = |e: &[ChainEvent]| e.iter().filter(|e| matches!(e, ChainEvent::Absorb(_))).count();
        let first = words(&t[..start]);
        let n = t[start..].iter().take_while(|e| matches!(e, ChainEvent::Absorb(_))).count();
        Ok((t, first..first + n))
    }

    /// Which of the words the transcript absorbs L1 lays itself: no word of [`Self::words`], which has those after them as many
    /// places earlier.
    pub fn laid(&self) -> Result<core::ops::Range<usize>, SemVmError> {
        Ok(self.absorbed()?.1)
    }

    /// The words L1 is given.
    pub fn words(&self) -> Result<Vec<u64>, SemVmError> {
        let (t, laid) = self.absorbed()?;
        let mut words = Vec::new();
        self.append_words(&t, laid, &mut words);
        Ok(words)
    }

    fn append_words(&self, t: &[ChainEvent], laid: core::ops::Range<usize>, out: &mut Vec<u64>) {
        let all = t.iter().filter_map(|e| if let ChainEvent::Absorb(w) = e { Some(*w) } else { None });
        out.extend(all.enumerate().filter(|(i, _)| !laid.contains(i)).map(|w| w.1));
        for o in &self.proof.opening.pcs.openings {
            out.extend(o.base_fibers.iter().map(|x| x.0));
            out.extend(o.ext_fibers.iter().flat_map(|x: &BinExt192| x.words().iter().map(|l| l.0)));
            out.extend(o.siblings.iter().flat_map(|d| d[..32].chunks_exact(8)).map(|w| u64::from_le_bytes(w.try_into().expect("8 bytes"))));
        }
    }

    /// The three streams of words that the programs of its room's verifier read (`dsig_solana_wire::semvm::key::streams`), which the last proof's rows are over.
    /// The check L1 runs is run here, for what its transcript draws.
    pub fn streams(&self, programs: &Programs) -> Result<[Vec<u64>; 3], SemVmError> {
        use dsig_solana_wire::keccak::HostKeccak256;
        use dsig_solana_wire::semvm::machine::{self, CHECK_MAGIC, PROGRAM, c, k};
        const UNITS: u64 = 1_300_000;
        let refused = |e: machine::Refused| SemVmError::Opening(format!("L1's check: {e:?}"));
        let (t, laid) = self.absorbed()?;
        let events = events(&t);
        let key = self.key_from(programs, &t, &events)?;
        let state = machine::state_words(&key).ok_or_else(|| SemVmError::Opening("no key".into()))?;
        let mut check = vec![0; state];
        self.append_words(&t, laid, &mut check);
        let words = (check.len() - state) as u64;
        (check[c::MAGIC], check[c::PHASE], check[c::PROOF]) = (CHECK_MAGIC, PROGRAM, words);
        // What is drawn is kept until the runs are done.
        while check[c::PHASE] == PROGRAM {
            machine::crank(&HostKeccak256, &key, &programs.book, &mut check, UNITS, words).map_err(refused)?;
        }
        let word = |i: usize| key[i] as usize;
        let drawn = &check[c::LEN..c::LEN + word(k::DRAWS)];
        // The streams are of the transcript, which absorbs what L1 lays where a proof has nothing.
        let absorbed: Vec<u64> = t.iter().filter_map(|e| if let ChainEvent::Absorb(w) = e { Some(*w) } else { None }).collect();
        key::streams(&programs.programs, &programs.header, &events, word(k::HEADER), &absorbed, drawn).map_err(SemVmError::Opening)
    }

    /// Whether the opening is a row that Lean proves of its target (`Dsig.ConcreteSecurity.ShapedRows`), and not a shape that a survey sized.
    pub fn opening_is_a_row(&self) -> Result<bool, SemVmError> {
        Ok(self.program.keccak_form(&self.statement, &self.policy(), &self.proof)?.0.is_row())
    }

    /// The key of the proofs in this one's room, which `programs` is of.
    pub fn key(&self, programs: &Programs) -> Result<Vec<u64>, SemVmError> {
        let (t, _) = self.absorbed()?;
        self.key_from(programs, &t, &events(&t))
    }

    fn key_from(&self, programs: &Programs, t: &[ChainEvent], events: &[Event]) -> Result<Vec<u64>, SemVmError> {
        let (p, statement, root) = self.program.keccak_form(&self.statement, &self.policy(), &self.proof)?;
        let header: Vec<u64> = t.iter().map_while(|e| if let ChainEvent::Absorb(w) = e { Some(*w) } else { None }).take(root + 4).collect();
        let steps = p.word_vars + 1;
        let subspaces = p.subspaces(steps);
        let opening = Opening {
            word_vars: p.word_vars,
            log_inv_rate: p.log_inv_rate,
            folds: p.fold_schedule.clone(),
            final_vars: p.final_vars,
            queries: p.queries,
            grinding: p.pow_bits,
            steps: (0..steps).map(|s| [subspaces.twiddle(s, 0).0].into_iter().chain(subspaces.step_basis(s).iter().map(|x| x.0)).collect()).collect(),
        };
        make(&Form { programs: &programs.programs, book: &programs.book, events, header: &header, statement, root, opening }).map_err(SemVmError::Opening)
    }
}

/// What a verifier does to its transcript, without the words.
fn events(t: &[ChainEvent]) -> Vec<Event> {
    t.iter()
        .map(|e| match e {
            ChainEvent::Absorb(_) => Event::Absorb,
            ChainEvent::Draw => Event::Draw,
            ChainEvent::Align => Event::Align,
        })
        .collect()
}

/// A stretch of a proof's transcript, and the messages in it: the words the proof gives between two draws, in order.
#[derive(Clone, Debug)]
pub struct Stretch {
    /// `header`, a coprocessor's run, `claim_batch`, `opening`.
    pub name: String,
    pub messages: Vec<usize>,
}

/// What a tree of the opening has in a proof, in words: fibers of the table's words, fibers of folded values, and digests.
#[derive(Clone, Copy, Debug)]
pub struct Opened {
    pub base: usize,
    pub ext: usize,
    pub siblings: usize,
}

/// A segment of the table, in bits: what it has in the logical table and in the committed one, and how much of that is not padding.
#[derive(Clone, Debug)]
pub struct Held {
    pub name: String,
    pub logical: u64,
    pub committed: u64,
    pub live: u64,
}

/// The size of a proof by what it is made of.
#[derive(Clone, Debug)]
pub struct Account1 {
    /// The transcript, in the order L1 reads it: the words of the proof that it absorbs.
    pub transcript: Vec<Stretch>,
    /// Words the transcript absorbs that are none of the proof's: the claim batch's count and values, which L1 lays.
    pub laid: usize,
    /// The trees, the table's first.
    pub trees: Vec<Opened>,
    pub queries: usize,
    pub log_inv_rate: usize,
    pub folds: Vec<usize>,
    /// Variables of the committed table.
    pub committed_vars: usize,
    pub table: Vec<Held>,
}

impl L1Proof {
    /// What the proof's words for L1 are of ([`Self::words`] is as many), and its table by segment.
    pub fn account(&self) -> Result<Account1, SemVmError> {
        let ((r, marks), events) = with_chain_tap(|| crate::transparent_child::with_marks(|| self.verify()));
        r?;
        let names = ["header".to_string()].into_iter().chain(marks.iter().map(|m| match m.0.as_str() {
            "end" => "claim_batch".into(),
            "opening_start" => "opening".into(),
            name => name.to_string(),
        }));
        let ends = marks.iter().map(|m| m.1).chain([events.len()]);
        let (mut transcript, mut from) = (Vec::new(), 0);
        for (name, to) in names.zip(ends) {
            let (mut messages, mut run) = (Vec::new(), 0);
            for e in &events[from..to] {
                match e {
                    ChainEvent::Absorb(_) => run += 1,
                    ChainEvent::Draw | ChainEvent::Align => messages.extend((run > 0).then(|| core::mem::take(&mut run))),
                }
            }
            messages.extend((run > 0).then_some(run));
            transcript.push(Stretch { name, messages });
            from = to;
        }
        // What the claim batch absorbs before its first draw is what L1 lays.
        let laid = transcript.iter_mut().find(|s| s.name == "claim_batch" && !s.messages.is_empty()).map_or(0, |s| s.messages.remove(0));
        let trees = self.proof.opening.pcs.openings.iter().map(|o| Opened { base: o.base_fibers.len(), ext: 3 * o.ext_fibers.len(), siblings: 4 * o.siblings.len() }).collect();
        let (p, _, _) = self.program.keccak_form(&self.statement, &self.policy(), &self.proof)?;
        let layout = self.program.build_plain_layout(&self.proof.trace_shape)?;
        let table = (0..layout.segments().len())
            .map(|s| {
                let id = dsig_slab::SegId(s);
                let live = layout.parts(id).iter().map(|axes| {
                    axes.iter().fold(64u64, |n, a| {
                        n * match a.pad {
                            dsig_slab::Pad::Zero => a.live as u64,
                            dsig_slab::Pad::Repeat => (a.live as u64 + 1).min(1 << a.vars),
                            dsig_slab::Pad::Only => 1,
                        }
                    })
                });
                Held { name: layout.segment(id).name.clone(), logical: 1 << layout.segment(id).vars, committed: layout.segment_data_bits(id) as u64, live: live.sum() }
            })
            .collect();
        Ok(Account1 { transcript, laid, trees, queries: p.queries, log_inv_rate: p.log_inv_rate, folds: p.fold_schedule.clone(), committed_vars: layout.committed_vars(), table })
    }
}

/// Where the shape and the programs of the room `name` are.
#[cfg(test)]
fn room_at(name: &str) -> std::path::PathBuf {
    let base = std::env::var_os("SSQ_L1_DIR").map_or_else(|| concat!(env!("CARGO_MANIFEST_DIR"), "/artifacts/sem_vm/solana_squared_l1").into(), std::path::PathBuf::from);
    base.join(name)
}

/// The files the emitter read of the room `name` are `files`.
#[cfg(test)]
pub(super) fn shape_is(name: &str, files: Vec<(&'static str, String)>) {
    for (file, text) in files {
        let path = room_at(name).join(file);
        let emitted = std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
        assert!(emitted == text, "{}: scripts/emit-all panzk/solana-squared-l1", path.display());
    }
}

/// The proof the emitter read of the room `name` was of the form of the runs of `program` in `room`, of which `exec` is the one it
/// recorded: the table's layout, the opening's numbers and the statement. No proof is made, so this is for rooms whose proofs are
/// large. What a verifier of that form reads and draws is recorded again for the smaller rooms ([`shape_is`]), and L1's check of a
/// proof in the room itself fails when a word is not where the emitter saw it.
#[cfg(test)]
pub(super) fn form_is(name: &str, program: &'static SemVmProgram, exec: &SemExecution, room: &SemTileCounts) {
    let read = |file: &str| {
        let path = room_at(name).join(file);
        std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()))
    };
    let form = crate::transparent_child::Form::of(program, &super::fold::policy().over::<BinExt192>(), &exec.statement, &program.shape_in_room(room)).unwrap();
    let text = read("shape.txt");
    let [first, after, last] = &form.shape;
    let rest = text.split_once('\n').expect("a comment").1.strip_prefix(first.as_str()).expect("the first lines of shape.txt");
    assert!(rest.contains(&format!("\n{after}")) && rest.ends_with(&format!("\n{last}")), "{name}/shape.txt: scripts/emit-all panzk/solana-squared-l1");
    let (from, words) = &form.header;
    let header = read("header.txt");
    let emitted = header.lines().skip(1 + from).take(words.len()).map(|l| u64::from_str_radix(l.split_once(" 0x").unwrap().1, 16).unwrap());
    assert!(emitted.eq(words.iter().copied()), "{name}/header.txt: scripts/emit-all panzk/solana-squared-l1");
}

#[cfg(test)]
#[path = "l1_tests.rs"]
pub(super) mod tests;
