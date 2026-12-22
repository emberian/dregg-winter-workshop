// SPDX-License-Identifier: AGPL-3.0-or-later
//! A ledger of accounts under their own keys whose batches are one proof.
//!
//! The program is Lean's `solanaSquaredStepBook` (`PanZk.Zkvm.SolanaSquaredBook`), loaded from the bytes it
//! emits. A [`BatchZk`] says that some actions of the kernel ([`State::apply`]) take the ledger under one
//! root to the ledger under another, taking in deposits and paying exits whose digests it names. Its
//! receiver ([`verify_batch_zk`]) compares digests and verifies one proof: it sees no action, no account
//! and no signature, and its work does not grow with the number of actions but for the logarithm in the
//! proof's size. Lean `settles` is what it learns.
//!
//! * [`Ledger`] is the state as its operator holds it, committed by trees of [`DEPTH`] levels in which a
//!   record's place is the low bits of its key (Lean `rootOf`). Two keys with one place cannot both be
//!   there: the operator refuses the second.
//! * [`Keys`] are the account keys the program checks itself: a tree of one-time keys made of hashes,
//!   one an update, chosen by the account's nonce (Lean `SigOk`). An owner signs [`Batch::leg_digest`]. A key
//!   that signs two statements at one nonce gives itself away.
//! * What the program cannot check it leaves as claims: a digest of a statement that somebody else must
//!   check (Lean `Meaning`). [`BatchZk::claims`] lists them. A child instance settles in its parent only
//!   without any.
//!
//! * [`fold`] makes one proof of two consecutive batches.
//! * [`l1`] makes a proof L1 checks, at a cost that hardly grows with the batch. A short batch is cheaper run there
//!   ([`dsig_solana_wire::ledger_run`]): [`Batch::l1_items`] is the tape in the form it reads.
//!
//! The digests here are 32 bytes; as the engine's 50-byte digests they end in 18 zeros ([`wide`]).

pub mod fold;
pub mod l1;

use std::collections::{BTreeMap, HashMap};
use std::sync::OnceLock;

use dsig_binfield::{BinZkProfile, Destination};
use dsig_field::rng::XofRng;

use super::{Account, Balances, Digest, NATIVE, VkAccount};
use crate::bushel_host::digest50;
use crate::sem_vm::{HashSpongeKind, SemExecution, SemHidingPolicy, SemOutcome, SemProveOptions, SemVmError, SemVmProgram, SemVmStatement, SemVmZkProof, StateAbi};

/// Lean `Dg`: four words.
pub type Root = [u64; 4];

const ZERO: Root = [0; 4];
/// Lean `depth`.
pub const DEPTH: usize = 32;
/// Lean `keyDepth`: a key signs `2^KEY_DEPTH` updates.
pub const KEY_DEPTH: usize = 10;
/// Amounts are below this (Lean `lim`).
pub const LIMIT: u64 = 1 << 62;
/// Steps a run may take, far more than its lanes: a receiver takes a statement with this limit alone.
const FUEL: u64 = 1 << 32;

const STEP_SEMSTATE: &[u8] = include_bytes!("../../artifacts/sem_vm/solana_squared_step.semstate");

/// The program, as Lean emits it.
pub fn step_book() -> &'static SemVmProgram {
    static BOOK: OnceLock<SemVmProgram> = OnceLock::new();
    BOOK.get_or_init(|| {
        let b = SemVmProgram::from_lean_state_book_bytes(STEP_SEMSTATE).expect("the emitted step book loads");
        assert_eq!(b.state_abi(), Some(StateAbi { nargs: 4, nouts: 13 }));
        b
    })
}

fn h(a: Root, b: Root) -> Root {
    HashSpongeKind::TurboShake12.hash64([a[0], a[1], a[2], a[3], b[0], b[1], b[2], b[3]])
}

/// Lean `chainFrom`.
fn chain_from(x: Root, l: &[Root]) -> Root {
    l.iter().fold(x, |x, y| h(x, *y))
}

/// Lean `chain`.
pub fn chain(l: &[Root]) -> Root {
    chain_from(ZERO, l)
}

/// The engine's digest of 50 bytes that these four words are (Lean `wide`).
pub fn wide(x: &Root) -> Digest {
    let mut d = [0; 50];
    x.iter().zip(d.chunks_mut(8)).for_each(|(w, c)| c.copy_from_slice(&w.to_le_bytes()));
    d
}

/// Back, for a digest whose last 18 bytes are zero.
pub fn narrow(d: &Digest) -> Option<Root> {
    let x = std::array::from_fn(|i| u64::from_le_bytes(d[8 * i..8 * i + 8].try_into().expect("8 bytes")));
    (wide(&x) == *d).then_some(x)
}

fn place(k: &Root) -> u64 {
    k[0] & ((1 << DEPTH) - 1)
}

// --- Trees ---

/// A tree of [`DEPTH`] levels, all but the nodes over its leaves the empty tree's.
#[derive(Clone, Debug, Default)]
struct Tree {
    nodes: HashMap<(u8, u64), Root>,
}

/// The roots of empty trees of `0..=DEPTH` levels.
fn empty(level: usize) -> Root {
    static E: OnceLock<Vec<Root>> = OnceLock::new();
    E.get_or_init(|| std::iter::successors(Some(ZERO), |x| Some(h(*x, *x))).take(DEPTH + 1).collect())[level]
}

impl Tree {
    fn node(&self, level: usize, i: u64) -> Root {
        self.nodes.get(&(level as u8, i)).copied().unwrap_or_else(|| empty(level))
    }

    fn root(&self) -> Root {
        self.node(DEPTH, 0)
    }

    fn siblings(&self, i: u64) -> Vec<Root> {
        (0..DEPTH).map(|l| self.node(l, (i >> l) ^ 1)).collect()
    }

    /// Set leaf `i`, and return the siblings on its path.
    fn put(&mut self, i: u64, v: Root) -> Vec<Root> {
        let sibs = self.siblings(i);
        let mut x = v;
        for (l, s) in sibs.iter().enumerate() {
            self.nodes.insert((l as u8, i >> l), x);
            x = if i >> l & 1 == 1 { h(*s, x) } else { h(x, *s) };
        }
        self.nodes.insert((DEPTH as u8, 0), x);
        sibs
    }
}

// --- Keys ---

/// The one-time keys of an account.
#[derive(Clone)]
pub struct Keys {
    seed: [u8; 32],
    /// The tree over the one-time keys, level by level.
    levels: Vec<Vec<Root>>,
}

/// A one-time signature: for each bit of the message the preimage of one hash of a pair and the other
/// hash, then the siblings of the one-time key.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Signature {
    pub pairs: Vec<(Root, Root)>,
    pub path: Vec<Root>,
}

fn bit(m: &Root, i: usize) -> bool {
    m[i / 64] >> (i % 64) & 1 == 1
}

impl Keys {
    pub fn new(seed: [u8; 32]) -> Self {
        let mut keys = Keys { seed, levels: Vec::new() };
        let mut level: Vec<Root> = (0..1 << KEY_DEPTH)
            .map(|n| {
                keys.secrets(n).chunks_exact(2).fold(ZERO, |acc, s| h(h(acc, h(s[0], ZERO)), h(s[1], ZERO)))
            })
            .collect();
        while level.len() > 1 {
            let next = level.chunks_exact(2).map(|c| h(c[0], c[1])).collect();
            keys.levels.push(std::mem::replace(&mut level, next));
        }
        keys.levels.push(level);
        keys
    }

    /// The 512 secrets of one-time key `n`, two a bit.
    fn secrets(&self, n: u64) -> Vec<Root> {
        let mut rng = XofRng::bound(self.seed, b"solana-squared/one-time-key/v1", &[&n.to_le_bytes()], &[]);
        (0..512).map(|_| std::array::from_fn(|_| rng.next_u64())).collect()
    }

    /// The account's verifier key.
    pub fn vk(&self) -> Root {
        self.levels[KEY_DEPTH][0]
    }

    /// Sign `m` with key `nonce`; `None` once the keys are used up.
    pub fn sign(&self, nonce: u64, m: &Root) -> Option<Signature> {
        if nonce >> KEY_DEPTH != 0 {
            return None;
        }
        let secrets = self.secrets(nonce);
        let pairs = (0..256)
            .map(|i| {
                let b = bit(m, i) as usize;
                (secrets[2 * i + b], h(secrets[2 * i + 1 - b], ZERO))
            })
            .collect();
        Some(Signature { pairs, path: (0..KEY_DEPTH).map(|l| self.levels[l][(nonce as usize >> l) ^ 1]).collect() })
    }
}

/// Lean `SigOk`.
pub fn sig_ok(vk: &Root, nonce: u64, m: &Root, s: &Signature) -> bool {
    if s.pairs.len() != 256 || s.path.len() != KEY_DEPTH || nonce >> KEY_DEPTH != 0 {
        return false;
    }
    let key = s.pairs.iter().enumerate().fold(ZERO, |acc, (i, (x, y))| {
        let x = h(*x, ZERO);
        if bit(m, i) { h(h(acc, *y), x) } else { h(h(acc, x), *y) }
    });
    s.path.iter().enumerate().fold(key, |v, (l, sib)| if nonce >> l & 1 == 1 { h(*sib, v) } else { h(v, *sib) }) == *vk
}

// --- Records ---

/// Lean `portW`, of balances the program keeps: lamports first, and one other asset at most.
fn port_words(p: &Balances) -> Option<Root> {
    let amount = |n: i128| u64::try_from(n).ok().filter(|n| *n < LIMIT);
    match p[..] {
        [] => Some(ZERO),
        [(NATIVE, n)] => Some([1, amount(n)?, 0, 0]),
        [(NATIVE, n), (a, m)] if a != NATIVE => Some([2, amount(n)?, a, amount(m)?]),
        _ => None,
    }
}

/// Lean `enc`: the six blocks of an account, or `None` for one the program does not keep.
fn record(k: &Root, a: &Account) -> Option<[Root; 6]> {
    let sol = |tag, l: u64, a: u64, n: u64, data: &Digest| {
        (l < LIMIT && n < LIMIT && (tag == 1) == (a == NATIVE)).then_some([*k, narrow(data)?, [tag, l, a, n], ZERO, ZERO, ZERO])
    };
    match a {
        Account::Svm { lamports, token: None, data } => sol(1, *lamports, 0, 0, data),
        Account::Svm { lamports, token: Some((a, n)), data } => sol(2, *lamports, *a, *n, data),
        Account::Mint { lamports, asset, supply, data } => sol(3, *lamports, *asset, *supply, data),
        Account::Vk(v) => {
            let floor = v.floor.as_ref().map_or(Some(ZERO), narrow)?;
            let tag = if v.floor.is_some() { 6 } else { 5 };
            Some([*k, narrow(&v.vk)?, [tag, v.nonce, 0, 0], floor, narrow(&v.commitment)?, port_words(&v.port)?])
        }
    }
}

/// The ledger, as its operator holds it.
#[derive(Clone, Debug, Default)]
pub struct Ledger {
    accounts: BTreeMap<Root, Account>,
    acc: Tree,
    done: Tree,
    registry: Tree,
    /// Lamports the parent holds for this ledger.
    pub vault: u64,
    pub fees: u64,
    pub inbox: u64,
    pub slot: u64,
    pub bond_pool: u64,
}

/// Why the operator cannot make a batch.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StepError {
    /// No account is at the key.
    NoAccount,
    /// The account, amount or key is not one the program keeps.
    Shape(&'static str),
    /// Another record is at the key's place in its tree.
    Place,
    /// The program does not accept the batch.
    Refused,
    Vm(SemVmError),
}

impl From<SemVmError> for StepError {
    fn from(e: SemVmError) -> Self {
        StepError::Vm(e)
    }
}

impl Ledger {
    pub fn get(&self, k: &Root) -> Option<&Account> {
        self.accounts.get(k)
    }

    pub fn accounts(&self) -> impl Iterator<Item = (&Root, &Account)> {
        self.accounts.iter()
    }

    /// Whether the transaction is done.
    pub fn is_done(&self, tx: &Root) -> bool {
        self.done.node(0, place(tx)) == *tx
    }

    /// Set the account at `k`; its path's siblings, and the leaf before.
    fn put(&mut self, k: Root, a: Account) -> Result<(Vec<Root>, Root), StepError> {
        let leaf = chain(&record(&k, &a).ok_or(StepError::Shape("an account"))?);
        let old = self.acc.node(0, place(&k));
        if old != ZERO && !self.accounts.contains_key(&k) {
            return Err(StepError::Place);
        }
        self.accounts.insert(k, a);
        Ok((self.acc.put(place(&k), leaf), old))
    }

    fn mark(tree: &mut Tree, x: Root) -> Result<Vec<Root>, StepError> {
        if tree.node(0, place(&x)) != ZERO || x == ZERO {
            return Err(StepError::Place);
        }
        Ok(tree.put(place(&x), x))
    }

    /// A ledger's first accounts and registered keys. Batches change it after that.
    pub fn genesis(accounts: Vec<(Root, Account)>, registry: &[Root]) -> Result<Self, StepError> {
        let mut l = Ledger::default();
        for (k, a) in accounts {
            if super::net(&a.holds(), NATIVE) != 0 {
                return Err(StepError::Shape("an account that holds what no deposit brought"));
            }
            if l.accounts.contains_key(&k) {
                return Err(StepError::Place);
            }
            l.put(k, a)?;
        }
        for r in registry {
            Self::mark(&mut l.registry, *r)?;
        }
        Ok(l)
    }

    /// Lean `rootOf`.
    pub fn root(&self) -> Root {
        let a = chain(&[self.acc.root(), self.done.root(), [self.fees, self.inbox, 0, 0]]);
        chain(&[a, self.registry.root(), [self.vault, self.slot, self.bond_pool, 0]])
    }

    /// What a run of the next batch on L1 begins with ([`dsig_solana_wire::bridge_vault::RUN_OPEN`]).
    pub fn l1_opening(&self) -> Vec<u8> {
        let words = [self.acc.root(), self.done.root(), self.registry.root(), [self.vault, self.fees, self.slot, self.bond_pool]];
        words.as_flattened().iter().flat_map(|w| w.to_le_bytes()).collect()
    }

    /// The root as the engine's commitment.
    pub fn commitment(&self) -> Digest {
        wide(&self.root())
    }
}

/// An empty account of the verifier key `vk`.
pub fn account(vk: &Root, commitment: &Root) -> Account {
    Account::Vk(VkAccount { vk: wide(vk), floor: None, commitment: wide(commitment), port: Vec::new(), nonce: 0 })
}

// --- A batch ---

/// What moves into an account: lamports, and one other asset when its id is not zero.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Moves {
    pub lamports: i64,
    pub asset: u64,
    pub amount: i64,
}

impl Moves {
    pub fn lamports(lamports: i64) -> Self {
        Moves { lamports, ..Self::default() }
    }

    fn words(&self) -> Root {
        [self.lamports as u64, self.asset, self.amount as u64, 0]
    }
}

/// How a leg is authorized: a signature the program checks, or a claim.
#[derive(Clone, Debug)]
pub enum Auth {
    Signed(Signature),
    Claimed,
}

#[derive(Clone, Debug)]
pub struct StepLeg {
    pub key: Root,
    pub commitment: Root,
    pub moves: Moves,
    pub auth: Auth,
}

/// A transaction: of the accounts it touches, in order, and a salt that tells apart equal ones.
#[derive(Clone, Debug, Default)]
pub struct Transaction {
    pub salt: Root,
    /// Solana accounts it leaves. What established them is claimed.
    pub writes: Vec<(Root, Account)>,
    pub legs: Vec<StepLeg>,
    /// Recipient above, and lamports.
    pub exits: Vec<(Root, u64)>,
    pub fee: u64,
}

impl Transaction {
    /// The digest it is done under, which its salt and accounts fix.
    pub fn digest(&self) -> Root {
        tx_of(&self.salt, self.writes.iter().map(|w| w.0).chain(self.legs.iter().map(|g| g.key)))
    }
}

/// The digest of the transaction that touches `keys` in order.
pub fn tx_of(salt: &Root, keys: impl Iterator<Item = Root>) -> Root {
    chain(&std::iter::once(*salt).chain(keys).collect::<Vec<_>>())
}

/// The instance's name inside the program, from its identity above.
pub fn instance_of(id: &Digest) -> Root {
    let d = digest50(b"solana-squared.step-instance/v1", &[id, step_book().book_digest()]);
    std::array::from_fn(|i| u64::from_le_bytes(d[8 * i..8 * i + 8].try_into().expect("8 bytes")))
}

/// The blocks of a leg's statement (Lean `legOf`).
fn leg_blocks(tx: &Root, inst: &Root, slot: u64, key: &Root, v: &[Root; 6], com: &Root, m: &Moves) -> [Root; 8] {
    [*tx, *key, *com, m.words(), v[4], v[1], *inst, [1, v[2][1], slot, 0]]
}

/// A batch being made: the run's advice, item by item, and the ledger it leaves.
pub struct Batch {
    inst: Root,
    pre: Root,
    ledger: Ledger,
    /// The header's cells and the tape, then the siblings and signatures its items point to.
    tape: Vec<u64>,
    far: Vec<Root>,
    /// Words of the tape that hold an index into `far`.
    refs: Vec<usize>,
    claims: Vec<Vec<Root>>,
    deposits: Vec<(Root, u64)>,
    exits: Vec<(Root, u64)>,
    acts: u64,
}

impl Batch {
    pub fn new(inst: Root, ledger: &Ledger) -> Self {
        let l = ledger;
        let mut tape = [l.acc.root(), l.done.root(), l.registry.root()].concat();
        // The tape starts at cell 10.
        tape.extend([l.vault, l.fees, l.inbox, l.slot, l.bond_pool, 10, 0, 0]);
        Batch {
            inst,
            pre: l.root(),
            ledger: l.clone(),
            tape,
            far: Vec::new(),
            refs: Vec::new(),
            claims: Vec::new(),
            deposits: Vec::new(),
            exits: Vec::new(),
            acts: 0,
        }
    }

    pub fn ledger(&self) -> &Ledger {
        &self.ledger
    }

    fn tag(&mut self, t: u64) {
        self.tape.extend([t, 0, 0, 0]);
    }

    /// Words of the tape: a word, or a pointer to digests kept beside it.
    fn far(&mut self, l: impl IntoIterator<Item = Root>) {
        self.refs.push(self.tape.len());
        self.tape.push(self.far.len() as u64);
        self.far.extend(l);
    }

    /// The digest the owner of the account at `key` signs: that in the transaction `tx`, as the ledger now
    /// is, its commitment becomes `com` and `m` moves in.
    pub fn leg_digest(&self, tx: &Root, key: &Root, com: &Root, m: &Moves) -> Option<Root> {
        let v = self.ledger.get(key)?;
        v.as_vk()?;
        Some(chain(&leg_blocks(tx, &self.inst, self.ledger.slot, key, &record(key, v)?, com, m)))
    }

    pub fn tick(&mut self) {
        self.tag(4);
        self.ledger.slot += 1;
        self.acts += 1;
    }

    /// Take in a deposit made above, to an account of a key.
    pub fn deposit(&mut self, to: Root, lamports: u64) -> Result<(), StepError> {
        let old = self.ledger.get(&to).ok_or(StepError::NoAccount)?;
        let mut v = old.as_vk().ok_or(StepError::Shape("a deposit goes to a key's account"))?.clone();
        let rec = record(&to, old).ok_or(StepError::Shape("an account"))?;
        super::bump(&mut v.port, NATIVE, lamports as i128);
        let vault = self.ledger.vault.checked_add(lamports).filter(|v| *v < LIMIT).ok_or(StepError::Shape("an amount"))?;
        let (sibs, _) = self.ledger.put(to, Account::Vk(v))?;
        self.tag(5);
        self.tape.extend(rec.concat());
        self.tape.push(lamports);
        self.far(sibs);
        self.tape.extend([0, 0]);
        self.ledger.vault = vault;
        self.ledger.inbox += 1;
        self.deposits.push((to, lamports));
        self.acts += 1;
        Ok(())
    }

    /// Give the account at `key` the registered key `next`. That its present key agrees, and that `next`
    /// refines its floor, are claims.
    pub fn upgrade(&mut self, key: Root, next: Root) -> Result<(), StepError> {
        let old = self.ledger.get(&key).ok_or(StepError::NoAccount)?;
        let mut v = old.as_vk().ok_or(StepError::NoAccount)?.clone();
        let rec = record(&key, old).ok_or(StepError::Shape("an account"))?;
        let nonce = v.nonce;
        let floor = v.floor.as_ref().and_then(narrow);
        (v.vk, v.nonce) = (wide(&next), nonce + 1);
        if self.ledger.registry.node(0, place(&next)) != next {
            return Err(StepError::Shape("a key that is not registered"));
        }
        let known = self.ledger.registry.siblings(place(&next));
        let u = chain(&[key, next, [3, nonce, 0, 0]]);
        let done = Ledger::mark(&mut self.ledger.done, u)?;
        let (sibs, _) = self.ledger.put(key, Account::Vk(v))?;
        self.tag(11);
        self.tape.extend(rec.concat());
        self.tape.extend(next);
        self.far(sibs);
        self.far(known);
        self.far(done);
        self.tape.push(0);
        self.claims.push(vec![rec[1], u, [4, 0, 0, 0]]);
        self.claims.extend(floor.map(|f| vec![f, next, [5, 0, 0, 0]]));
        self.acts += 1;
        Ok(())
    }

    /// Run a transaction. What the program would refuse is refused when the batch is proved; here the
    /// ledger has only to be able to hold what the transaction leaves.
    pub fn transaction(&mut self, t: &Transaction) -> Result<(), StepError> {
        let tx = t.digest();
        self.tag(6);
        self.tape.extend(tx);
        self.tape.extend(t.salt);
        let mut ev = h(ZERO, tx);
        let mut evidence = vec![tx];
        let mut item = |tag: Root, x: Root| {
            evidence.extend([tag, x]);
            ev = h(h(ev, tag), x);
        };
        for (k, a) in &t.writes {
            let was = self.ledger.get(k).map(|a| record(k, a).ok_or(StepError::Shape("an account"))).transpose()?;
            let new = record(k, a).ok_or(StepError::Shape("an account"))?;
            let (sibs, old) = self.ledger.put(*k, a.clone())?;
            self.tag(7);
            self.tape.extend(k);
            let w = was.unwrap_or([ZERO; 6]);
            [w[1], w[2], new[1], new[2]].iter().for_each(|b| self.tape.extend(b));
            self.far(sibs);
            self.tape.extend([was.is_some() as u64, 0, 0]);
            item([6, 0, 0, 0], chain(&[old, chain(&new)]));
            if new[2][0] == 3 {
                self.claims.push(vec![*k, [2, new[2][2], 0, 0]]);
            }
        }
        for g in &t.legs {
            let old = self.ledger.get(&g.key).ok_or(StepError::NoAccount)?;
            let mut v = old.as_vk().ok_or(StepError::NoAccount)?.clone();
            let rec = record(&g.key, old).ok_or(StepError::Shape("an account"))?;
            let blocks = leg_blocks(&tx, &self.inst, self.ledger.slot, &g.key, &rec, &g.commitment, &g.moves);
            super::bump(&mut v.port, NATIVE, g.moves.lamports as i128);
            if g.moves.asset != NATIVE {
                super::bump(&mut v.port, g.moves.asset, g.moves.amount as i128);
            }
            v.commitment = wide(&g.commitment);
            v.nonce += 1;
            let (sibs, _) = self.ledger.put(g.key, Account::Vk(v))?;
            self.tag(8);
            self.tape.extend(rec.concat());
            self.tape.extend(g.commitment);
            self.tape.extend(&g.moves.words()[..3]);
            match &g.auth {
                Auth::Signed(s) => {
                    self.tape.push(1);
                    self.far(sibs);
                    self.far(s.pairs.iter().flat_map(|(x, y)| [*x, *y]));
                    self.far(s.path.iter().copied());
                    self.tape.push(0);
                }
                Auth::Claimed => {
                    self.tape.push(0);
                    self.far(sibs);
                    self.tape.extend([0; 3]);
                    self.claims.push(blocks.to_vec());
                }
            }
            item([7, 0, 0, 0], chain(&blocks[..4]));
        }
        for (to, n) in &t.exits {
            self.tag(9);
            self.tape.extend(to);
            self.tape.extend([*n, 0, 0, 0]);
            self.ledger.vault = self.ledger.vault.checked_sub(*n).ok_or(StepError::Refused)?;
            self.exits.push((*to, *n));
            item([8, *n, 0, 0], ZERO);
        }
        let done = Ledger::mark(&mut self.ledger.done, tx)?;
        self.tag(10);
        self.tape.push(t.fee);
        self.far(done);
        self.tape.extend([0, 0]);
        self.ledger.fees = self.ledger.fees.checked_add(t.fee).ok_or(StepError::Shape("an amount"))?;
        if !t.writes.is_empty() {
            evidence.push([9, t.fee, self.ledger.slot, 0]);
            self.claims.push(evidence);
        }
        self.acts += 1;
        Ok(())
    }

    /// The tape as the L1 program reads it, item by item: [`ledger_run`]'s bytes, a signature in as many items
    /// as `pairs` at a time make. `None` when the batch leaves a claim, which L1 has nobody to check for it.
    pub fn l1_items(&self, pairs: usize) -> Option<Vec<Vec<u8>>> {
        use dsig_solana_wire::ledger_run as l1;
        let le = |w: &[u64]| w.iter().flat_map(|w| w.to_le_bytes()).collect::<Vec<u8>>();
        let far = |at: u64, n: usize| self.far[at as usize..at as usize + n].as_flattened();
        let item = |tag: u8, parts: &[&[u64]]| [&[tag][..], &le(&parts.concat())].concat();
        // Past the header's cells.
        let (mut t, mut out) = (&self.tape[20..], Vec::new());
        while let Some(&tag) = t.first() {
            let (words, body) = (&t[4..], tag as u8);
            let len = match body {
                l1::TICK => {
                    out.push(vec![l1::TICK]);
                    0
                }
                l1::DEPOSIT => {
                    out.push(item(l1::DEPOSIT, &[&words[..25], far(words[25], DEPTH)]));
                    28
                }
                l1::BEGIN => {
                    out.push(item(l1::BEGIN, &[&words[..8]]));
                    8
                }
                l1::LEG if words[31] == 1 => {
                    out.push(item(l1::LEG, &[&words[..31], far(words[32], DEPTH)]));
                    for some in far(words[33], 512).chunks(8 * pairs) {
                        out.push([&[l1::PAIRS, (some.len() / 8) as u8][..], &le(some)].concat());
                    }
                    out.push(item(l1::KEY_PATH, &[far(words[34], KEY_DEPTH)]));
                    36
                }
                l1::EXIT => {
                    out.push(item(l1::EXIT, &[&words[..5]]));
                    8
                }
                l1::END => {
                    out.push(item(l1::END, &[&words[..1], far(words[1], DEPTH)]));
                    4
                }
                _ => return None,
            };
            t = &words[len..];
        }
        Some(out)
    }

    /// The run's arena: every pointer is to a cell after the tape.
    fn arena(&self) -> Vec<u64> {
        let mut a = self.tape.clone();
        a.extend([3, 0, 0, 0]);
        let base = a.len() as u64 / 2;
        self.refs.iter().for_each(|&i| a[i] = base + 2 * a[i]);
        a.extend(self.far.as_flattened());
        a
    }

    /// Run the program on the batch.
    fn run(&self) -> Result<SemExecution, StepError> {
        let exec = step_book().execute_with_args(0, 0, 0, &self.inst, FUEL, self.pre, self.arena())?;
        let s = &exec.statement;
        if s.outcome != SemOutcome::Ok {
            return Err(StepError::Refused);
        }
        if s.settled_root != self.ledger.root() {
            return Err(StepError::Shape("a ledger that is not the one the program leaves"));
        }
        Ok(exec)
    }

    /// Close the batch: its proof and the ledger after it.
    pub fn prove(self, profile: BinZkProfile, entropy: [u8; 32]) -> Result<(BatchZk, Ledger), StepError> {
        let exec = self.run()?;
        let s = &exec.statement;
        let proof = step_book().prove(&exec, &SemProveOptions::new(SemHidingPolicy::new(profile, Destination::Offchain), entropy))?;
        let b = BatchZk { post: s.settled_root, acts: self.acts, claims: self.claims, ret0: s.ret0, fuel_out: s.fuel_out, proof };
        debug_assert_eq!(b.statement(&self.inst, &self.pre, &self.deposits, &self.exits), *s);
        Ok((b, self.ledger))
    }
}

/// Lean `inBlocks` and `outBlocks`, chained.
fn flows(kind: u64, l: &[(Root, u64)]) -> Root {
    chain(&l.iter().flat_map(|(k, n)| [*k, [kind, *n, 0, 0]]).collect::<Vec<_>>())
}

/// A proved batch.
#[derive(Clone, Debug)]
pub struct BatchZk {
    /// The ledger's root after.
    pub post: Root,
    /// How many actions it has.
    pub acts: u64,
    /// The blocks of each statement it leaves to be checked (Lean `Meaning`).
    pub claims: Vec<Vec<Root>>,
    pub ret0: u64,
    pub fuel_out: u64,
    pub proof: SemVmZkProof,
}

impl BatchZk {
    fn statement(&self, inst: &Root, pre: &Root, deposits: &[(Root, u64)], exits: &[(Root, u64)]) -> SemVmStatement {
        let claims = chain(&self.claims.iter().map(|c| chain(c)).collect::<Vec<_>>());
        SemVmStatement {
            entry_region: 0,
            arg0: 0,
            arg1: 0,
            fuel_limit: FUEL,
            pre_root: *pre,
            ret0: self.ret0,
            fuel_out: self.fuel_out,
            outcome: SemOutcome::Ok,
            settled_root: self.post,
            args: inst.to_vec(),
            outs: [&[self.acts][..], &claims, &flows(1, deposits), &flows(2, exits)].concat(),
        }
    }
}

/// Check that a batch of the instance `inst` takes the ledger under `pre` to one under `b.post`, taking in
/// `deposits` and paying `exits`, in order. The caller has still to check [`BatchZk::claims`]; with none,
/// nothing is left.
pub fn verify_batch_zk(
    inst: &Root, pre: &Root, deposits: &[(Root, u64)], exits: &[(Root, u64)], profile: BinZkProfile, b: &BatchZk,
) -> Result<(), SemVmError> {
    if deposits.iter().chain(exits).any(|x| x.1 >= LIMIT) {
        return Err(SemVmError::InvalidStatement("an amount the program does not take".into()));
    }
    step_book().verify(&b.statement(inst, pre, deposits, exits), &b.proof, &SemHidingPolicy::new(profile, Destination::Offchain))
}

#[cfg(test)]
#[path = "step_tests.rs"]
mod tests;
