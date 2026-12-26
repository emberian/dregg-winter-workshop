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
//! * [`Ledger`] is the state as its operator holds it, committed by three maps in which no two keys share
//!   a place ([`dsig_solana_wire::places`]; Lean `rootOf`).
//! * [`Keys`] are the account keys the program checks itself: a tree of one-time keys made of hash chains,
//!   one an update, chosen by the account's nonce (Lean `SigOk`). A change of key ([`Batch::upgrade`]) starts a new tree of them, so an account never runs out. An owner signs [`Batch::leg_digest`]. A key
//!   that signs two statements at one nonce shows, in each signature, a value the other kept (Lean `sig_once`).
//! * What the program cannot check it leaves as [`claims`]: a digest of a statement that somebody else must
//!   check (Lean `Meaning`). [`BatchZk::claims`] lists them, and a [`claims::ClaimBundle`] shows them to a receiver: the
//!   evidence of a Solana transaction, the proof of a leg under a key the program does not read, a consent, a floor.
//! * A deposit always has a place: a key's account, a Solana account, or a new one ([`Batch::deposit`]; Lean `deposit_never_blocks`). No address is ever in another's way
//!   ([`dsig_solana_wire::places`]; Lean `no_address_squatting`).
//! * Tokens from the layer above go back whole ([`Batch::tokens_back`]).
//! * A transaction's digest names its exits ([`tx_of`]), so whoever signs a leg of it signs who is paid (Lean `step_pays`).
//! * A mint is registered by its address ([`Batch::register_mint`]), and kept by the id of its asset ([`asset_of`]), so no two mints share one (Lean `one_mint_an_asset`).
//!
//! * [`fold`] makes one proof of two consecutive batches.
//! * [`l1`] makes a proof L1 checks, at a cost that hardly grows with the batch, and [`l1_claims`] what L1 establishes the batch's
//!   claims from, a treasury's floor among them by a certificate it checks itself ([`l1_floor`]). A short batch is cheaper run there
//!   ([`dsig_solana_wire::ledger_run`]): [`Batch::l1_items`] is the tape in the form it reads.
//! * [`closed`] checks a batch's claims in its own run, so that its proof leaves none.
//! * [`span`] settles many batches there by one such proof.
//! * [`child`] settles the batches of a ledger inside this one, by a proof of their own.
//! * [`last_wire`] makes the proof that a last proof, checked on L1 in place of it, is of.
//!
//! * [`settle`] is what the committee, L1 and a light client take of a proved batch, and [`Ledger::replay`] the ledger after it for whoever has its published data.
//!
//! The digests here are 32 bytes; as the engine's 50-byte digests they end in 18 zeros ([`wide`]).

pub mod approval;
pub mod bearer_venues;
pub mod child;
pub mod claims;
pub mod closed;
pub mod closing;
pub mod fold;
mod keys;
pub mod l1;
pub mod l1_claims;
pub mod l1_floor;
pub mod l1_wallet;
pub mod last_wire;
pub mod orders;
mod replay;
mod room;
pub mod rights;
pub use rights::{OwingPort, StepRightsBook};
pub mod settle;
pub mod span;
pub mod stuck;
mod tree;

use std::collections::BTreeMap;
use std::sync::{Arc, OnceLock};

use dsig_binfield::{BinZkProfile, Destination};
pub use dsig_solana_wire::ledger_run::home_of;
use dsig_solana_wire::ledger_run::{self as wire, Crossing, EMPTY_DATA, carried, owed};

use claims::{Claim, EvItem};
pub use keys::{CHANGE_FROM, CHANGE_PLACES, CHOICES, JUMP, Keys, Plan, Signature, due, plan, plan_shared, seed_in, sig_ok};
use tree::{Map, Record, Way};

use super::{Account, Balances, Digest, NATIVE, VkAccount};
use crate::bushel_host::digest50;
use crate::sem_vm::{CondSClkEnvelope, HashSpongeKind, SemExecution, SemHidingPolicy, SemOutcome, SemProveOptions, SemVmError, SemVmProgram, SemVmStatement, SemVmZkProof, StateAbi};

/// Lean `Dg`: four words.
pub type Root = [u64; 4];

pub(crate) const ZERO: Root = [0; 4];
/// The levels of a tree over one digit of a place.
pub const DEPTH: usize = dsig_solana_wire::places::LEVELS;
/// Lean `keyDepth`: a key has `2^KEY_DEPTH` one-time keys, and an account a new key before they are used up.
pub const KEY_DEPTH: usize = wire::KEY_DEPTH;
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

pub(super) fn h(a: Root, b: Root) -> Root {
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

/// The first 32 bytes of a digest: how a step ledger, whose digests have no more, names what the engine does.
pub fn short(d: &Digest) -> Root {
    std::array::from_fn(|i| u64::from_le_bytes(d[8 * i..8 * i + 8].try_into().expect("8 bytes")))
}

/// The digest a mint is registered by (Lean `mintOf`).
pub fn mint_entry(mint: &Root) -> Root {
    chain(&[*mint, [2, 0, 0, 0]])
}

/// The id of a mint's asset: the first word of its entry.
pub fn asset_of(mint: &Root) -> u64 {
    mint_entry(mint)[0]
}

/// An element of the registry as the engine names it (Lean `mintReg`): a mint's digest with a bit beside its four words, which no key has.
pub fn mint_digest(mint: &Root) -> Digest {
    let mut d = wide(&mint_entry(mint));
    d[32] = 1;
    d
}

/// What an element of a set is kept with: zero, or a mint's digest (Lean `elemL`, `mintL`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct Kept(Root);

impl Record for Kept {
    fn blocks(&self, key: &Root) -> Vec<Root> {
        vec![*key, self.0]
    }
}

impl Record for Account {
    fn blocks(&self, key: &Root) -> Vec<Root> {
        record(key, self).expect("an account the program keeps").to_vec()
    }
}

/// By what the mint whose digest is `m` is kept in the registry: the id of its asset (Lean `idKey`), so that one id is one mint's.
fn id_key(m: &Root) -> Root {
    [0, m[0], 0, 0]
}

// --- Records ---

/// Lean `portW` for the ordinary port. Signed bearer balances are VK
/// commitments in the same accounts tree (see [`StepRightsBook`]).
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
    /// The accounts by their addresses, the transactions done, and the registry: keys by themselves, mints by the ids of their assets.
    acc: Map<Account>,
    done: Map<Kept>,
    registry: Map<Kept>,
    /// Derived, never committed. None at an asset means more than one VK names it.
    /// Snapshots start cold and ledger clones share the index until a registration.
    issuers: OnceLock<Arc<BTreeMap<u64, Option<Root>>>>,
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
    /// What is at the key is something else, or there already.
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
    /// All entries advance the inbox once, including ones given back (Lean `takeM`).
    fn next_inbox(&self) -> Result<u64, StepError> {
        self.inbox.checked_add(1).ok_or(StepError::Shape("a full inbox"))
    }

    pub fn get(&self, k: &Root) -> Option<&Account> {
        self.acc.get(k)
    }

    /// The accounts in the order of their keys.
    pub fn accounts(&self) -> impl Iterator<Item = (&Root, &Account)> {
        let mut l = self.acc.entries();
        l.sort_unstable_by_key(|e| e.0);
        l.into_iter()
    }

    /// Whether the transaction is done.
    pub fn is_done(&self, tx: &Root) -> bool {
        self.done.get(tx).is_some()
    }

    /// Whether the verifier key is registered.
    pub fn is_registered(&self, vk: &Root) -> bool {
        vk[0] != NATIVE && self.registry.get(vk).is_some()
    }

    /// Set the account at `k`; what showed what was there.
    fn put(&mut self, k: Root, a: Account) -> Result<Way, StepError> {
        record(&k, &a).ok_or(StepError::Shape("an account"))?;
        Ok(self.acc.put(k, a))
    }

    fn mark(set: &mut Map<Kept>, key: Root, kept: Root) -> Result<Way, StepError> {
        if set.get(&key).is_some() || key == ZERO {
            return Err(StepError::Place);
        }
        Ok(set.put(key, Kept(kept)))
    }

    fn mark_vk(&mut self, vk: Root) -> Result<Way, StepError> {
        let way = Self::mark(&mut self.registry, vk, ZERO)?;
        // A private warm index can absorb the registration in logarithmic time.
        // When a draft shares it with another ledger, leave that copy intact.
        if let Some(index) = self.issuers.get_mut().and_then(Arc::get_mut) {
            index.entry(vk[0]).and_modify(|v| *v = None).or_insert(Some(vk));
        } else {
            self.issuers.take();
        }
        Ok(way)
    }

    /// Register the mint at `mint`, whose asset nobody else's may be.
    fn mark_mint(&mut self, mint: &Root) -> Result<Way, StepError> {
        let m = mint_entry(mint);
        if m[0] == NATIVE {
            return Err(StepError::Shape("an entry of lamports"));
        }
        Self::mark(&mut self.registry, id_key(&m), m)
    }

    fn is_minted(&self, mint: &Root) -> bool {
        let m = mint_entry(mint);
        self.registry.get(&id_key(&m)) == Some(&Kept(m))
    }

    /// A ledger's first accounts and registered keys. Batches change it after that.
    pub fn genesis(accounts: Vec<(Root, Account)>, keys: &[Root]) -> Result<Self, StepError> {
        Self::genesis_with(accounts, keys, &[])
    }

    /// The same with the addresses of its first mints.
    pub fn genesis_with(accounts: Vec<(Root, Account)>, keys: &[Root], mints: &[Root]) -> Result<Self, StepError> {
        let mut l = Ledger::default();
        mints.iter().try_for_each(|m| l.mark_mint(m).map(drop))?;
        for (k, a) in accounts {
            if super::net(&a.holds(), NATIVE) != 0 {
                return Err(StepError::Shape("an account that holds what no deposit brought"));
            }
            if l.get(&k).is_some() {
                return Err(StepError::Place);
            }
            if let Account::Mint { asset, .. } = &a {
                if *asset != asset_of(&k) || !l.is_minted(&k) {
                    return Err(StepError::Shape("a mint that is not registered"));
                }
            }
            l.put(k, a)?;
        }
        for k in keys {
            if k[0] == NATIVE {
                return Err(StepError::Shape("a key whose first word is zero"));
            }
            l.mark_vk(*k)?;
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

    /// What opens the record of the account at `k` under the ledger's state ([`dsig_solana_wire::wind_out::account`]).
    pub(super) fn opening(&self, k: &Root) -> Option<Vec<u8>> {
        let rec = record(k, self.get(k)?)?;
        let state = [self.done.root(), self.registry.root(), [self.vault, self.fees, self.slot, self.bond_pool]];
        let words = [[&state[..], &rec].concat().as_flattened(), &self.acc.way(k).words()].concat();
        Some(words.iter().flat_map(|w| w.to_le_bytes()).collect())
    }

    /// The data with which the account at `k` leaves a frozen vault ([`dsig_solana_wire::wind_out::Escape::read`]), its recipient
    /// known by `by`.
    pub fn escape(&self, k: &Root, by: u8) -> Option<Vec<u8>> {
        Some([&[by][..], &self.opening(k)?].concat())
    }

    /// What this ledger gives, as one below a frozen vault's, for the account at `k` to leave that `way` leads to: each ledger on the way, by its account in the one before, where it stands. The account is this ledger's own
    /// where there is none. How many entries the ledger has taken in, then what opens the next, or [`Self::escape`]'s ([`dsig_solana_wire::wind_out::Way`]).
    pub fn escape_from_below(&self, way: &[(Root, &Ledger)], k: &Root, by: u8) -> Option<Vec<u8>> {
        let there = match way {
            [] => self.escape(k, by)?,
            [(at, inside), rest @ ..] => [self.opening(at)?, inside.escape_from_below(rest, k, by)?].concat(),
        };
        Some([&self.inbox.to_le_bytes()[..], &there].concat())
    }

    /// The data with which the account at `k` leaves a frozen vault whose ledger this is, where it is in the ledger that `way` leads to (`ESCAPE_BELOW`): the first of them where it stands, in the state its account here
    /// commits to or where its proofs moved it since the freeze, and each other in the state that the one before has of it. What a holder there signs names that ledger ([`dsig_solana_wire::crossing::name_along`]).
    pub fn escape_below(&self, way: &[(Root, &Ledger)], k: &Root, by: u8) -> Option<Vec<u8>> {
        let ((at, first), rest) = way.split_first()?;
        Some([&[way.len() as u8][..], &self.opening(at)?, &first.escape_from_below(rest, k, by)?].concat())
    }

    /// The root as the engine's commitment.
    pub fn commitment(&self) -> Digest {
        wide(&self.root())
    }

    /// Deterministic binary snapshot of the full step [`Ledger`], verified against [`Self::root`] on decode.
    pub fn to_snapshot_bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(b"SSQLED02");
        let put_root = |out: &mut Vec<u8>, r: &Root| out.extend(r.iter().flat_map(|w| w.to_le_bytes()));
        put_root(&mut out, &self.root());
        for v in [self.vault, self.fees, self.inbox, self.slot, self.bond_pool] {
            out.extend(v.to_le_bytes());
        }
        let accounts: Vec<_> = self.accounts().collect();
        out.extend((accounts.len() as u32).to_le_bytes());
        for (k, a) in accounts {
            put_root(&mut out, k);
            let ab = a.to_bytes();
            out.extend((ab.len() as u32).to_le_bytes());
            out.extend(ab);
        }
        for tree in [&self.done, &self.registry] {
            let mut all = tree.entries();
            all.sort_unstable_by_key(|e| e.0);
            out.extend((all.len() as u32).to_le_bytes());
            for (key, Kept(second)) in all {
                put_root(&mut out, key);
                put_root(&mut out, second);
            }
        }
        out
    }

    /// Restore a step [`Ledger`] from [`Self::to_snapshot_bytes`], checking the reconstructed root matches.
    pub fn from_snapshot_bytes(mut b: &[u8]) -> Option<Self> {
        b = b.strip_prefix(b"SSQLED02")?;
        fn take_u32(b: &mut &[u8]) -> Option<u32> {
            let (c, rest) = b.split_first_chunk::<4>()?;
            *b = rest;
            Some(u32::from_le_bytes(*c))
        }
        fn take_u64(b: &mut &[u8]) -> Option<u64> {
            let (c, rest) = b.split_first_chunk::<8>()?;
            *b = rest;
            Some(u64::from_le_bytes(*c))
        }
        fn take_root(b: &mut &[u8]) -> Option<Root> {
            Some([take_u64(b)?, take_u64(b)?, take_u64(b)?, take_u64(b)?])
        }
        let expected_root = take_root(&mut b)?;
        let (vault, fees, inbox, slot, bond_pool) =
            (take_u64(&mut b)?, take_u64(&mut b)?, take_u64(&mut b)?, take_u64(&mut b)?, take_u64(&mut b)?);
        let mut l = Ledger { vault, fees, inbox, slot, bond_pool, ..Ledger::default() };
        let n_acc = take_u32(&mut b)? as usize;
        for _ in 0..n_acc {
            let k = take_root(&mut b)?;
            let alen = take_u32(&mut b)? as usize;
            let (mut ab, rest) = b.split_at_checked(alen)?;
            b = rest;
            let acc = Account::read(&mut ab)?;
            if !ab.is_empty() {
                return None;
            }
            l.put(k, acc).ok()?;
        }
        for tree in [&mut l.done, &mut l.registry] {
            let n_leaves = take_u32(&mut b)? as usize;
            for _ in 0..n_leaves {
                let (key, second) = (take_root(&mut b)?, take_root(&mut b)?);
                Self::mark(tree, key, second).ok()?;
            }
        }
        (b.is_empty() && l.root() == expected_root).then_some(l)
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

/// How a leg or a change of key is authorized: a signature the program checks, or a claim. It says which nonce of the account it is for: the one the account has come to, or a later
/// one of the same generation, and then those between are void.
///
/// The statement of a leg names a slot. What is claimed names the batch's own, since a key that is a program may read the time there, and so does a signature made for the batch it goes into
/// ([`Auth::Signed`]). Whoever signs outside does not know which batch will take the leg, and a one-time key signs once: such a signature names the last slot that it is good in
/// ([`Auth::SignedUntil`], Lean `GoodIn`). The account's nonce goes on with the leg, so it is taken once, in whichever of those slots.
#[derive(Clone, Debug)]
pub enum Auth {
    Signed(Signature),
    /// A signature of a leg that names this slot, the batch's or a later one. No change of key has one: that names no slot.
    SignedUntil(Signature, u64),
    /// For the nonce the account has.
    Claimed,
    /// For this one.
    ClaimedFor(u64),
}

impl Auth {
    /// The one-time signature of a leg as an action carries it: [`Signature::to_bytes`], or [`Signature::to_bytes_until`] where it names the last slot that it is good in.
    pub fn signed_from(b: &[u8]) -> Option<Auth> {
        match b.len().checked_sub(Signature::BYTES)? {
            0 => Signature::from_bytes(b).map(Auth::Signed),
            8 => {
                let (s, last) = b.split_at(Signature::BYTES);
                Some(Auth::SignedUntil(Signature::from_bytes(s)?, u64::from_le_bytes(last.try_into().ok()?)))
            }
            _ => None,
        }
    }

    /// The signature, where it is one.
    pub fn signature(&self) -> Option<&Signature> {
        match self {
            Auth::Signed(s) | Auth::SignedUntil(s, _) => Some(s),
            Auth::Claimed | Auth::ClaimedFor(_) => None,
        }
    }

    /// The nonce it is for, of an account with the nonce `now`.
    fn nonce(&self, now: u64) -> Result<u64, StepError> {
        let n = match self {
            Auth::Signed(s) | Auth::SignedUntil(s, _) => s.nonce,
            Auth::Claimed => now,
            Auth::ClaimedFor(n) => *n,
        };
        n.checked_sub(now).and_then(|skip| wire::update_of(now, skip)).ok_or(StepError::Shape("a nonce that the account has gone past, or one that its key does not have"))
    }

    /// The slot that the statement of a leg names in a batch of the slot `now`: the batch's, or the one that its signature names when that is not over.
    pub fn slot(&self, now: u64) -> Result<u64, StepError> {
        match self {
            Auth::SignedUntil(_, last) if *last < now => Err(StepError::Shape("a signature of a slot that is over")),
            Auth::SignedUntil(_, last) => Ok(*last),
            Auth::Signed(_) | Auth::Claimed | Auth::ClaimedFor(_) => Ok(now),
        }
    }

    /// The word of the tape of a change of key: whether it is signed, and how many nonces it leaves out.
    fn word(&self, now: u64) -> Result<u64, StepError> {
        if matches!(self, Auth::SignedUntil(..)) {
            return Err(StepError::Shape("a change of key names no slot"));
        }
        Ok((self.nonce(now)? - now) << 1 | self.signature().is_some() as u64)
    }

    /// The word of the tape of a leg ([`wire::leg_how`]) of an account with the nonce `now`, in a batch of the slot `slot`: whether it is signed, how many nonces it leaves out, and how many
    /// slots after the batch's the slot is that its signature names.
    fn leg_word(&self, now: u64, slot: u64) -> Result<u64, StepError> {
        let how = wire::leg_how(self.nonce(now)? - now, self.slot(slot)? - slot).ok_or(StepError::Shape("a signature of a slot too far off"))?;
        Ok(how << 1 | self.signature().is_some() as u64)
    }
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
    /// What leaves above.
    pub exits: Vec<Crossing>,
    pub fee: u64,
}

impl Transaction {
    /// The digest it is done under, which its salt, exits and accounts fix.
    pub fn digest(&self) -> Root {
        self.digest_with_owed(owed(&self.exits))
    }

    fn digest_with_owed(&self, due: Root) -> Root {
        tx_with_owed(&self.salt, due, self.writes.iter().map(|w| w.0).chain(self.legs.iter().map(|g| g.key)))
    }
}

/// The digest of the transaction that pays `exits` and touches `keys`, both in order.
pub fn tx_of(salt: &Root, exits: &[Crossing], keys: impl Iterator<Item = Root>) -> Root {
    tx_with_owed(salt, owed(exits), keys)
}

fn tx_with_owed(salt: &Root, due: Root, keys: impl Iterator<Item = Root>) -> Root {
    keys.fold(h(ZERO, h(*salt, due)), h)
}

/// The instance's name inside the program, from its identity above.
pub fn instance_of(id: &Digest) -> Root {
    let d = digest50(b"solana-squared.step-instance/v1", &[id, step_book().book_digest()]);
    std::array::from_fn(|i| u64::from_le_bytes(d[8 * i..8 * i + 8].try_into().expect("8 bytes")))
}

/// The statement of a leg of the account whose record is `v`, for its nonce `nonce`.
fn leg_claim(tx: &Root, slot: u64, key: &Root, v: &[Root; 6], com: &Root, m: &Moves, nonce: u64) -> Claim {
    Claim::Leg { tx: *tx, key: *key, commitment: *com, moves: *m, before: v[4], vk: v[1], nonce, slot }
}

/// What shows a key to a run on L1 ([`dsig_solana_wire::ledger_run`]): how many trees; the first that two keys get, zero where none; the other's record, by how many blocks; then of each tree, the last
/// first, which siblings are not an empty tree's, and those.
fn l1_way(w: &Way) -> Vec<u8> {
    let le = |r: &Root| r.iter().flat_map(|w| w.to_le_bytes()).collect::<Vec<u8>>();
    let mut out = vec![w.trees.len() as u8, w.other.as_ref().map_or(0, |o| o.0 as u8)];
    if let Some((_, r)) = &w.other {
        out.push(r.len() as u8);
        r.iter().for_each(|b| out.extend(le(b)));
    }
    for t in w.trees.iter().rev() {
        let some = |l: &usize| t[*l] != dsig_solana_wire::places::EMPTY[*l];
        out.extend((0..DEPTH).filter(some).fold(0u32, |m, l| m | 1 << l).to_le_bytes());
        (0..DEPTH).filter(some).for_each(|l| out.extend(le(&t[l])));
    }
    out
}

/// The words that a run begins with: the tape and its end, then the digests that it points to, each pointer a cell.
fn arena(tape: &[u64], far: &[Root], refs: &[usize], far_refs: &[usize]) -> Vec<u64> {
    let mut a = Vec::with_capacity(tape.len() + 4 + far.as_flattened().len());
    a.extend_from_slice(tape);
    a.extend([3, 0, 0, 0]);
    let at = a.len();
    let base = at as u64 / 2;
    a.extend_from_slice(far.as_flattened());
    refs.iter().copied().chain(far_refs.iter().map(|i| at + i)).for_each(|i| a[i] = base + 2 * a[i]);
    a
}

/// A batch being made: the run's advice, item by item, and the ledger it leaves.
#[derive(Clone)]
pub struct Batch {
    inst: Root,
    pre: Root,
    ledger: Ledger,
    /// The header's cells and the tape, then the siblings and signatures its items point to.
    tape: Vec<u64>,
    far: Vec<Root>,
    /// Words of the tape that hold an index into `far`, and words of `far` that do.
    refs: Vec<usize>,
    far_refs: Vec<usize>,
    /// The ways kept in `far`, by where.
    ways: BTreeMap<u64, Way>,
    claims: Vec<Claim>,
    deposits: Vec<Crossing>,
    exits: Vec<Crossing>,
    acts: u64,
    measured: Option<Arc<room::Prefix>>,
}

impl Batch {
    pub fn new(inst: Root, ledger: &Ledger) -> Self {
        let l = ledger;
        let mut tape = Vec::with_capacity(ProvingTape::HEADER);
        tape.extend_from_slice([l.acc.root(), l.done.root(), l.registry.root()].as_flattened());
        // The tape starts at cell 10.
        tape.extend([l.vault, l.fees, l.inbox, l.slot, l.bond_pool, 10, 0, 0]);
        Batch {
            inst,
            pre: l.root(),
            ledger: l.clone(),
            tape,
            far: Vec::new(),
            refs: Vec::new(),
            far_refs: Vec::new(),
            ways: BTreeMap::new(),
            claims: Vec::new(),
            deposits: Vec::new(),
            exits: Vec::new(),
            acts: 0,
            measured: None,
        }
    }

    pub fn ledger(&self) -> &Ledger {
        &self.ledger
    }

    /// The name of the ledger that its accounts sign for.
    pub fn instance(&self) -> &Root {
        &self.inst
    }

    /// The claims so far, in order: what [`claims::discharge`] will ask a proof of each of.
    pub fn exits(&self) -> &[Crossing] {
        &self.exits
    }

    pub fn claims(&self) -> &[Claim] {
        &self.claims
    }

    /// Try appending items and checking the resulting prefix. On error restore the
    /// persistent ledger roots and discard all appended advice and outputs.
    /// The closure must use the batch's append operations, never replace the batch.
    pub fn try_append<E>(&mut self, append: impl FnOnce(&mut Self) -> Result<(), E>) -> Result<(), E> {
        let (ledger, acts) = (self.ledger.clone(), self.acts);
        let measured = self.measured.clone();
        let (tape, far, refs) = (self.tape.len(), self.far.len(), self.refs.len());
        let far_refs = self.far_refs.len();
        let (claims, deposits, exits) = (self.claims.len(), self.deposits.len(), self.exits.len());
        if let Err(e) = append(self) {
            self.ledger = ledger;
            self.acts = acts;
            self.measured = measured;
            self.tape.truncate(tape);
            self.far.truncate(far);
            self.refs.truncate(refs);
            self.far_refs.truncate(far_refs);
            // A way starts at the first digest it appended, including its nested pointers.
            self.ways.split_off(&(far as u64));
            self.claims.truncate(claims);
            self.deposits.truncate(deposits);
            self.exits.truncate(exits);
            return Err(e);
        }
        Ok(())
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

    /// A pointer to what shows a key, as the program's regions of the trees read it (Lean `treeProg`, `nestProg`): of each tree its siblings, whether there is a tree under its leaf, where that one is, and
    /// the record of the other key where it is alone there.
    fn way(&mut self, w: Way) {
        self.refs.push(self.tape.len());
        let first = self.far.len() as u64;
        self.tape.push(first);
        let n = w.trees.len();
        for (q, sibs) in w.trees.iter().enumerate() {
            let at = self.far.len() as u64;
            let mut point = |far: &mut Vec<Root>, to: u64, word: u64| {
                self.far_refs.push(4 * far.len());
                far.push([to, word, 0, 0]);
            };
            if q + 1 == n {
                point(&mut self.far, at + 1, 0);
            } else {
                // Eight digests, and the siblings after them.
                point(&mut self.far, at + 8, 1);
                let other = w.other.as_ref().filter(|(from, _)| q + 1 >= *from).map(|o| &o.1);
                point(&mut self.far, at + 8 + DEPTH as u64, other.map_or(0, |r| 1 | ((r.len() == 6) as u64) << 1));
                self.far.extend((0..6).map(|i| other.and_then(|r| r.get(i)).copied().unwrap_or(ZERO)));
            }
            self.far.extend(sibs);
        }
        self.ways.insert(first, w);
    }

    /// The digest the owner of the account at `key` signs: that in the transaction `tx`, as the ledger now
    /// is, its commitment becomes `com` and `m` moves in.
    pub fn leg_digest(&self, tx: &Root, key: &Root, com: &Root, m: &Moves) -> Option<Root> {
        self.leg_digest_for(tx, key, com, m, self.ledger.get(key)?.as_vk()?.nonce)
    }

    /// The same for the nonce `nonce`, which may be a later one than the account's.
    pub fn leg_digest_for(&self, tx: &Root, key: &Root, com: &Root, m: &Moves, nonce: u64) -> Option<Root> {
        self.leg_digest_until(tx, key, com, m, nonce, self.ledger.slot)
    }

    /// The same, naming the slot `last` and not the ledger's: what a one-time key signs that is good in every batch up to that slot ([`Auth::SignedUntil`]).
    pub fn leg_digest_until(&self, tx: &Root, key: &Root, com: &Root, m: &Moves, nonce: u64, last: u64) -> Option<Root> {
        let v = self.ledger.get(key)?;
        v.as_vk()?;
        leg_claim(tx, last, key, &record(key, v)?, com, m, nonce).digest(&self.inst)
    }

    pub fn tick(&mut self) {
        self.tag(4);
        self.ledger.slot += 1;
        self.acts += 1;
    }

    /// Take in the next entry made above: `lamports` for `to`, wherever they go: to the account of a key, to a Solana account or a mint, or to a new
    /// account where the address has none. `back` is whom the entry names to have it back.
    pub fn deposit_back(&mut self, to: Root, lamports: u64, back: Root) -> Result<(), StepError> {
        let inbox = self.ledger.next_inbox()?;
        let amount = StepError::Shape("an amount");
        let data = carried(&back, &ZERO);
        if lamports >= LIMIT {
            return Err(amount);
        }
        let old = self.ledger.get(&to).cloned();
        let vault = self.ledger.vault.checked_add(lamports).filter(|v| *v < LIMIT).ok_or(amount)?;
        let was = old.as_ref().map(|a| record(&to, a).ok_or(StepError::Shape("an account"))).transpose()?;
        let mut new = old.unwrap_or(Account::Svm { lamports: 0, token: None, data: wide(&EMPTY_DATA) });
        match &mut new {
            Account::Svm { lamports: l, .. } | Account::Mint { lamports: l, .. } => *l += lamports,
            Account::Vk(v) => super::bump(&mut v.port, NATIVE, lamports as i128),
        }
        let keyed = new.as_vk().is_some();
        let way = self.ledger.put(to, new)?;
        if keyed {
            self.tag(5);
            self.tape.extend_from_slice(was.expect("a key's account is there").as_flattened());
            self.tape.push(lamports);
            self.way(way);
            self.tape.extend([0, 0]);
            self.tape.extend(data);
        } else {
            self.tag(12);
            let r = was.unwrap_or([ZERO; 6]);
            self.tape.extend_from_slice([to, r[1], r[2]].as_flattened());
            self.tape.push(lamports);
            self.way(way);
            self.tape.extend([was.is_some() as u64, 0]);
            self.tape.extend(data);
        }
        self.ledger.vault = vault;
        self.ledger.inbox = inbox;
        self.deposits.push(Crossing { to, n: lamports, kind: wire::VALUE, data });
        self.acts += 1;
        Ok(())
    }

    /// The same for an entry that names nobody else to have it back.
    pub fn deposit(&mut self, to: Root, lamports: u64) -> Result<(), StepError> {
        self.deposit_back(to, lamports, to)
    }

    /// Take in the next entry made above, a call, and give it back: its message is not run. That it does not run in the state the batch is in here is a claim
    /// ([`stuck`]), so a call that runs cannot be given back.
    pub fn bounce(&mut self, to: Root, lamports: u64, back: Root, salt: Root) -> Result<(), StepError> {
        self.turn_back(to, lamports, back, salt, wire::CALL)
    }

    /// The lamports at `key`, where a wallet's account or nothing may be.
    fn wallet_at(&self, key: &Root) -> Result<Option<u64>, StepError> {
        match self.ledger.get(key) {
            Some(Account::Svm { lamports, token: None, data }) if *data == wide(&EMPTY_DATA) => Ok(Some(*lamports)),
            None => Ok(None),
            _ => Err(StepError::Place),
        }
    }

    /// Take in the next entry made above, an account that came down ([`dsig_solana_wire::crossing`]): put it at its address `to`, where nothing
    /// is or lamports alone, with the digest `what` of its owner and data (Lean `account_arrives`). Where something else is, [`StepError::Place`], and
    /// [`Self::send_back`] is what is left.
    pub fn arrive(&mut self, to: Root, lamports: u64, back: Root, what: Root) -> Result<(), StepError> {
        let inbox = self.ledger.next_inbox()?;
        let amount = StepError::Shape("an amount");
        let was = self.wallet_at(&to)?;
        let total = was.unwrap_or(0).checked_add(lamports).filter(|n| *n < LIMIT).ok_or(amount.clone())?;
        self.ledger.vault = self.ledger.vault.checked_add(lamports).filter(|v| *v < LIMIT).ok_or(amount)?;
        let way = self.ledger.put(to, Account::Svm { lamports: total, token: None, data: wide(&what) })?;
        self.tag(13);
        self.tape.extend(to);
        self.tape.push(lamports);
        self.way(way);
        self.tape.extend([was.is_some() as u64, was.unwrap_or(0)]);
        self.tape.extend_from_slice([back, what].as_flattened());
        self.ledger.inbox = inbox;
        self.deposits.push(Crossing { to, n: lamports, kind: wire::ACCOUNT, data: carried(&back, &what) });
        self.acts += 1;
        Ok(())
    }

    /// Take in the next entry made above, an account that came down, and give it back.
    pub fn send_back(&mut self, to: Root, lamports: u64, back: Root, what: Root) -> Result<(), StepError> {
        self.turn_back(to, lamports, back, what, wire::ACCOUNT)
    }

    fn turn_back(&mut self, to: Root, lamports: u64, back: Root, what: Root, kind: u64) -> Result<(), StepError> {
        let inbox = self.ledger.next_inbox()?;
        if lamports >= LIMIT || self.exits.len() >= dsig_solana_wire::bridge_vault::MAX_EXITS {
            return Err(StepError::Shape("an amount, or more exits than a settlement records"));
        }
        self.tag(17);
        self.tape.extend_from_slice([to, back, what].as_flattened());
        self.tape.extend([lamports, kind, 0, 0]);
        self.claims.push(Claim::Stuck { root: self.ledger.root(), to, what, lamports, kind });
        self.exits.push(Crossing::given_back(back, lamports, self.ledger.inbox));
        self.ledger.inbox = inbox;
        self.deposits.push(Crossing { to, n: lamports, kind, data: carried(&back, &what) });
        self.acts += 1;
        Ok(())
    }

    /// Take in the next entry made above, `amount` tokens of the mint at `mint` for `to`, and give them back whole to `back`. Nothing is asked of the accounts here and nothing is
    /// claimed, so no such entry holds up the queue (Lean `Step.tokens`, `tokens_never_block`). `to` is whom the entry names; it may have an account here or none.
    pub fn tokens_back(&mut self, to: Root, amount: u64, back: Root, mint: Root, decimals: u8) -> Result<(), StepError> {
        let inbox = self.ledger.next_inbox()?;
        if self.exits.len() >= dsig_solana_wire::bridge_vault::MAX_EXITS {
            return Err(StepError::Shape("more exits than a settlement records"));
        }
        let x = Crossing::token_back(back, amount, decimals, mint);
        self.tag(18);
        self.tape.extend_from_slice([to, back, mint].as_flattened());
        self.tape.extend([amount, x.kind, 0, 0]);
        self.exits.push(x);
        self.ledger.inbox = inbox;
        self.deposits.push(Crossing { to, data: carried(&back, &mint), ..x });
        self.acts += 1;
        Ok(())
    }

    /// Take in the next entry made above, a call: its lamports go to `to`, which pays for the message, and the message's transaction `t` runs.
    /// On an error the batch is as it was.
    pub fn call(&mut self, to: Root, lamports: u64, back: Root, t: &Transaction) -> Result<(), StepError> {
        if t.writes.is_empty() {
            return Err(StepError::Shape("a call that writes nothing"));
        }
        self.try_append(|next| {
            next.credited(to, lamports)?;
            let data = carried(&back, &t.salt);
            next.tape.extend_from_slice([back, t.salt].as_flattened());
            next.deposits.push(Crossing { to, n: lamports, kind: wire::CALL, data });
            next.acts += 1;
            next.perform(t, true)
        })
    }

    /// The part of a call that is a deposit to a Solana account.
    fn credited(&mut self, to: Root, lamports: u64) -> Result<(), StepError> {
        let inbox = self.ledger.next_inbox()?;
        let amount = StepError::Shape("an amount");
        let old = self.ledger.get(&to).cloned();
        let was = old.as_ref().map(|a| record(&to, a).ok_or(StepError::Shape("an account"))).transpose()?;
        let mut new = old.unwrap_or(Account::Svm { lamports: 0, token: None, data: wide(&EMPTY_DATA) });
        match &mut new {
            Account::Svm { lamports: l, .. } | Account::Mint { lamports: l, .. } => *l = l.checked_add(lamports).filter(|v| *v < LIMIT).ok_or(amount)?,
            Account::Vk(_) => return Err(StepError::Shape("a call paid for by an account of a key")),
        }
        if lamports >= LIMIT {
            return Err(StepError::Shape("an amount"));
        }
        self.ledger.vault = self.ledger.vault.checked_add(lamports).filter(|v| *v < LIMIT).ok_or(StepError::Shape("an amount"))?;
        let way = self.ledger.put(to, new)?;
        self.tag(16);
        let r = was.unwrap_or([ZERO; 6]);
        self.tape.extend_from_slice([to, r[1], r[2]].as_flattened());
        self.tape.push(lamports);
        self.way(way);
        self.tape.extend([was.is_some() as u64, 0]);
        self.ledger.inbox = inbox;
        Ok(())
    }

    /// Register a verifier key. Anyone may. All checks precede the write to the registry.
    pub fn register(&mut self, vk: Root) -> Result<(), StepError> {
        if vk[0] == NATIVE {
            return Err(StepError::Shape("a key whose first word is zero"));
        }
        let way = self.ledger.mark_vk(vk)?;
        self.registered(vk, way, false);
        Ok(())
    }

    /// Register the mint at the address `mint`. Anyone may; the id of its asset is then no other mint's.
    pub fn register_mint(&mut self, mint: Root) -> Result<(), StepError> {
        let way = self.ledger.mark_mint(&mint)?;
        self.registered(mint, way, true);
        Ok(())
    }

    fn registered(&mut self, x: Root, way: Way, mint: bool) {
        self.tag(15);
        self.tape.extend(x);
        self.way(way);
        self.tape.extend([mint as u64, 0, 0]);
        self.acts += 1;
    }

    /// Make an account under the registered key `vk`, and return its address, which is [`home_of`] what it is made of. It has the lamports that came there
    /// before it. That `vk` refines `floor` is a claim.
    pub fn create(&mut self, vk: Root, floor: Option<Root>, commitment: Root, number: u64) -> Result<Root, StepError> {
        let key = home_of(&vk, floor.as_ref(), &commitment, number);
        let was = self.wallet_at(&key)?;
        if !self.ledger.is_registered(&vk) {
            return Err(StepError::Shape("a key that is not registered"));
        }
        let known = self.ledger.registry.way(&vk);
        let port = was.map(|n| (NATIVE, i128::from(n))).into_iter().collect();
        let v = VkAccount { vk: wide(&vk), floor: floor.as_ref().map(wide), commitment: wide(&commitment), port, nonce: 0 };
        let way = self.ledger.put(key, Account::Vk(v))?;
        self.tag(14);
        self.tape.extend_from_slice([vk, floor.unwrap_or(ZERO), commitment].as_flattened());
        self.way(way);
        self.way(known);
        self.tape.extend([floor.is_some() as u64, number, was.is_some() as u64, was.unwrap_or(0), 0, 0]);
        self.claims.extend(floor.map(|floor| Claim::Floor { floor, vk }));
        self.acts += 1;
        Ok(key)
    }

    /// Whether the account at `key` can have the key `next` now, by a change for its nonce `nonce`, which was not done.
    pub fn may_change(&self, key: &Root, next: &Root, nonce: u64) -> bool {
        let u = chain(&[*key, *next, [3, nonce, 0, 0]]);
        self.ledger.get(key).and_then(Account::as_vk).is_some_and(|v| v.nonce <= nonce) && next[0] != NATIVE && !self.ledger.is_done(&u)
    }

    /// Give the account at `key` another key on its holder's one-time signature ([`Keys::changes`]), and register that key if nobody did.
    pub fn change_key(&mut self, key: Root, next: Root, by: Signature) -> Result<(), StepError> {
        if !self.may_change(&key, &next, by.nonce) {
            return Err(StepError::Place);
        }
        self.try_append(|b| {
            if !b.ledger.is_registered(&next) {
                b.register(next)?;
            }
            b.upgrade(key, next, Auth::Signed(by))
        })
    }

    /// Give the account at `key` the registered key `next`, and the first nonce of the next generation. That its present key agrees is a one-time signature
    /// ([`Keys::changes`]) or a claim, and that `next` refines its floor is a claim.
    pub fn upgrade(&mut self, key: Root, next: Root, auth: Auth) -> Result<(), StepError> {
        let old = self.ledger.get(&key).ok_or(StepError::NoAccount)?;
        let mut v = old.as_vk().ok_or(StepError::NoAccount)?.clone();
        let rec = record(&key, old).ok_or(StepError::Shape("an account"))?;
        let (nonce, how) = (auth.nonce(v.nonce)?, auth.word(v.nonce)?);
        let floor = v.floor.as_ref().and_then(narrow);
        (v.vk, v.nonce) = (wide(&next), wire::next_first(nonce).ok_or(StepError::Shape("an account that has counted to its end"))?);
        if !self.ledger.is_registered(&next) {
            return Err(StepError::Shape("a key that is not registered"));
        }
        let known = self.ledger.registry.way(&next);
        let u = chain(&[key, next, [3, nonce, 0, 0]]);
        let done = Ledger::mark(&mut self.ledger.done, u, ZERO)?;
        let way = self.ledger.put(key, Account::Vk(v))?;
        self.tag(11);
        self.tape.extend_from_slice(rec.as_flattened());
        self.tape.extend(next);
        self.way(way);
        self.way(known);
        self.way(done);
        self.tape.push(how);
        match auth.signature() {
            Some(s) => {
                self.far(s.shown.iter().copied());
                self.far(s.path.iter().copied());
                self.tape.extend([s.salt, 0]);
            }
            None => {
                self.tape.extend([0; 4]);
                self.claims.push(Claim::Consent { vk: rec[1], key, next, nonce });
            }
        }
        self.claims.extend(floor.map(|floor| Claim::Floor { floor, vk: next }));
        self.acts += 1;
        Ok(())
    }

    /// Run a transaction. What the program would refuse is refused when the batch is proved; here the
    /// ledger has only to be able to hold what the transaction leaves.
    pub fn transaction(&mut self, t: &Transaction) -> Result<(), StepError> {
        self.perform(t, false)
    }

    /// `ordered`: the item of the call that ordered it is written, but for the transaction's digest and what it owes.
    fn perform(&mut self, t: &Transaction, ordered: bool) -> Result<(), StepError> {
        if self.exits.len().saturating_add(t.exits.len()) > dsig_solana_wire::bridge_vault::MAX_EXITS {
            return Err(StepError::Shape("more exits than a settlement records"));
        }
        // More than a payment is beside evidence, and an entry's return and tokens are no transaction's to pay (Lean `Step.exit`: `told`, `own`, `plain`).
        if t.exits.iter().any(|x| x.kind == wire::BACK || x.is_token() || (x.kind != wire::VALUE && t.writes.is_empty())) {
            return Err(StepError::Shape("an exit that is not a transaction's to make"));
        }
        self.lay(t, ordered)
    }

    /// The items of [`Self::perform`], whatever kinds the exits are of.
    fn lay(&mut self, t: &Transaction, ordered: bool) -> Result<(), StepError> {
        // What is owed before each exit, then nothing. Keep the full digest
        // for both the transaction and its header.
        let mut suffix = vec![ZERO; t.exits.len() + 1];
        for i in (0..t.exits.len()).rev() {
            suffix[i] = wire::owe(&t.exits[i], &suffix[i + 1]);
        }
        let tx = t.digest_with_owed(suffix[0]);
        let mut items = Vec::new();
        if ordered {
            self.tape.extend(tx);
            items.push(EvItem::Posted);
        } else {
            self.tag(6);
            self.tape.extend(tx);
            self.tape.extend(t.salt);
        }
        self.tape.extend(suffix[0]);
        for (k, a) in &t.writes {
            let was = self.ledger.get(k).map(|a| record(k, a).ok_or(StepError::Shape("an account"))).transpose()?;
            let new = record(k, a).ok_or(StepError::Shape("an account"))?;
            let old = self.ledger.get(k).cloned();
            let way = self.ledger.put(*k, a.clone())?;
            self.tag(7);
            self.tape.extend(k);
            let w = was.unwrap_or([ZERO; 6]);
            [w[1], w[2], new[1], new[2]].iter().for_each(|b| self.tape.extend(b));
            self.way(way);
            self.tape.push(was.is_some() as u64);
            // A mint shows its registration.
            if new[2][0] == 3 {
                let known = self.ledger.registry.way(&id_key(&mint_entry(k)));
                self.way(known);
            } else {
                self.tape.push(0);
            }
            self.tape.push(0);
            items.push(EvItem::Write { key: *k, old, new: a.clone() });
        }
        for g in &t.legs {
            let old = self.ledger.get(&g.key).ok_or(StepError::NoAccount)?;
            let mut v = old.as_vk().ok_or(StepError::NoAccount)?.clone();
            let rec = record(&g.key, old).ok_or(StepError::Shape("an account"))?;
            let (nonce, how) = (g.auth.nonce(v.nonce)?, g.auth.leg_word(v.nonce, self.ledger.slot)?);
            let claim = leg_claim(&tx, self.ledger.slot, &g.key, &rec, &g.commitment, &g.moves, nonce);
            super::bump(&mut v.port, NATIVE, g.moves.lamports as i128);
            if g.moves.asset != NATIVE {
                super::bump(&mut v.port, g.moves.asset, g.moves.amount as i128);
            }
            if v.port.iter().any(|(_, n)| *n < 0) {
                return Err(StepError::Shape("more than the account has"));
            }
            v.commitment = wide(&g.commitment);
            v.nonce = nonce + 1;
            let way = self.ledger.put(g.key, Account::Vk(v))?;
            self.tag(8);
            self.tape.extend_from_slice(rec.as_flattened());
            self.tape.extend(g.commitment);
            self.tape.extend(&g.moves.words()[..3]);
            self.tape.push(how);
            match g.auth.signature() {
                Some(s) => {
                    self.way(way);
                    self.far(s.shown.iter().copied());
                    self.far(s.path.iter().copied());
                    self.tape.push(s.salt);
                }
                None => {
                    self.way(way);
                    self.tape.extend([0; 3]);
                    self.claims.push(claim);
                }
            }
            items.push(EvItem::Call { key: g.key, commitment: g.commitment, moves: g.moves });
        }
        for (i, x) in t.exits.iter().enumerate() {
            self.tag(9);
            self.tape.extend(x.to);
            self.tape.extend(suffix[i + 1]);
            self.tape.extend(x.data);
            self.tape.extend([x.n, x.kind, 0, 0]);
            self.ledger.vault = self.ledger.vault.checked_sub(x.n).ok_or(StepError::Refused)?;
            self.exits.push(*x);
            items.push(EvItem::Exit(*x));
        }
        let done = Ledger::mark(&mut self.ledger.done, tx, ZERO)?;
        self.tag(10);
        self.tape.push(t.fee);
        self.way(done);
        self.tape.extend([0, 0]);
        self.ledger.fees = self.ledger.fees.checked_add(t.fee).ok_or(StepError::Shape("an amount"))?;
        if !t.writes.is_empty() {
            self.claims.push(Claim::Evidence { tx, slot: self.ledger.slot, fee: t.fee, items });
        }
        self.acts += 1;
        Ok(())
    }

    /// The tape as the L1 program reads it, item by item: [`ledger_run`]'s bytes, a signature in as many items
    /// as `shown` values at a time make. `None` when the batch leaves a claim, which L1 has nobody to check for it, or takes in tokens: a vault that settles by such runs has no
    /// entry of them.
    pub fn l1_items(&self, shown: usize) -> Option<Vec<Vec<u8>>> {
        use dsig_solana_wire::ledger_run as l1;
        let le = |w: &[u64]| w.iter().flat_map(|w| w.to_le_bytes()).collect::<Vec<u8>>();
        let far = |at: u64, n: usize| self.far[at as usize..at as usize + n].as_flattened();
        let item = |tag: u8, parts: &[&[u64]]| [&[tag][..], &le(&parts.concat())].concat();
        let way = |at: u64| l1_way(&self.ways[&at]);
        let signature = |values: u64, path: u64| {
            let mut items: Vec<Vec<u8>> = far(values, l1::SIG_CHAINS).chunks(4 * shown).map(|some| [&[l1::SHOWN, (some.len() / 4) as u8][..], &le(some)].concat()).collect();
            items.push(item(l1::KEY_PATH, &[far(path, KEY_DEPTH)]));
            items
        };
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
                    out.push([item(l1::DEPOSIT, &[&words[..25]]), way(words[25]), le(&words[28..32])].concat());
                    32
                }
                l1::BEGIN => {
                    out.push(item(l1::BEGIN, &[&words[..12]]));
                    12
                }
                l1::LEG if words[31] & 1 == 1 => {
                    out.push([item(l1::LEG, &[&words[..31], &[words[31] >> 1]]), way(words[32]), le(&words[35..36])].concat());
                    out.extend(signature(words[33], words[34]));
                    36
                }
                // The record, the next key, three paths and how; then the signature's values, its path and its salt. A record without a floor.
                l1::UPGRADE if words[31] & 1 == 1 && words[8] == 5 => {
                    out.push([item(l1::UPGRADE, &[&words[..28], &[words[31] >> 1]]), way(words[28]), way(words[29]), way(words[30]), le(&words[34..35])].concat());
                    out.extend(signature(words[32], words[33]));
                    36
                }
                l1::EXIT if words[13] == l1::VALUE => {
                    out.push(item(l1::EXIT, &[&words[..8], &words[12..13]]));
                    16
                }
                l1::CREDIT => {
                    out.push([item(l1::CREDIT, &[&words[..13], &words[14..15]]), way(words[13]), le(&words[16..20])].concat());
                    20
                }
                l1::BOUNCE => {
                    out.push(item(l1::BOUNCE, &[&words[..4], &words[12..14], &words[4..12]]));
                    16
                }
                l1::ARRIVE => {
                    out.push([item(l1::ARRIVE, &[&words[..5], &words[6..16]]), way(words[5])].concat());
                    16
                }
                l1::CREATE if words[14] == 0 => {
                    out.push([item(l1::CREATE, &[&words[..4], &words[8..12], &words[15..18]]), way(words[12]), way(words[13])].concat());
                    20
                }
                l1::REGISTER => {
                    out.push([item(l1::REGISTER, &[&words[..4], &words[5..6]]), way(words[4])].concat());
                    8
                }
                l1::END => {
                    out.push([item(l1::END, &[&words[..1]]), way(words[1])].concat());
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
        arena(&self.tape, &self.far, &self.refs, &self.far_refs)
    }

    /// Whether the program takes the batch, without a proof of it.
    #[cfg(test)]
    pub(super) fn runs(&self) -> Result<(), StepError> {
        self.run().map(drop)
    }

    /// Run the program on the batch.
    pub fn run(&self) -> Result<SemExecution, StepError> {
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

    /// Ticks, until the batch has `actions` of them, so that their number tells nothing.
    pub fn pad(&mut self, actions: u64) -> Result<(), StepError> {
        if self.acts > actions {
            return Err(StepError::Shape("more actions than are allowed"));
        }
        while self.acts < actions {
            self.tick();
        }
        Ok(())
    }

    /// The batch's run in `room`.
    pub fn execute_in(&self, room: &CondSClkEnvelope) -> Result<SemExecution, StepError> {
        let exec = step_book().execute_in(room, &self.inst, self.pre, self.arena())?;
        if exec.statement.outcome != SemOutcome::Ok {
            return Err(StepError::Refused);
        }
        if exec.statement.settled_root != self.ledger.root() {
            return Err(StepError::Shape("a ledger that is not the one the program leaves"));
        }
        Ok(exec)
    }

    /// Close the batch by a proof that shows its size to be `room`, whatever it has.
    pub fn prove_in(self, room: &CondSClkEnvelope, profile: BinZkProfile, entropy: [u8; 32]) -> Result<(BatchZk, Ledger), StepError> {
        let exec = self.execute_in(room)?;
        let proof = step_book().prove(&exec, &SemProveOptions::new(SemHidingPolicy::oblivious(profile, Destination::Offchain, room), entropy))?;
        let s = room.quantize_statement(step_book(), &exec.statement);
        Ok((BatchZk { post: s.settled_root, acts: self.acts, claims: self.claims, ret0: s.ret0, fuel_out: s.fuel_out, proof }, self.ledger))
    }

    /// Close the batch: its proof and the ledger after it.
    pub fn prove(self, profile: BinZkProfile, entropy: [u8; 32]) -> Result<(BatchZk, Ledger), StepError> {
        let exec = self.run()?;
        let s = &exec.statement;
        let proof = step_book().prove(&exec, &SemProveOptions::new(SemHidingPolicy::new(profile, Destination::Offchain), entropy))?;
        let b = BatchZk { post: s.settled_root, acts: self.acts, claims: self.claims, ret0: s.ret0, fuel_out: s.fuel_out, proof };
        debug_assert_eq!(b.statement(&self.inst, &self.pre, &self.deposits, &self.exits).as_ref(), Some(s));
        Ok((b, self.ledger))
    }

    /// Extract a self-contained [`ProvingTape`] for dispatching this batch (or concatenating a multi-batch span)
    /// to a remote prover worker without shipping the full [`Ledger`].
    pub fn proving_tape(&self) -> ProvingTape {
        ProvingTape {
            inst: self.inst,
            pre: self.pre,
            post: self.ledger.root(),
            tape: self.tape.clone(),
            far: self.far.clone(),
            refs: self.refs.clone(),
            far_refs: self.far_refs.clone(),
            claims: self.claims.clone(),
            deposits: self.deposits.clone(),
            exits: self.exits.clone(),
            acts: self.acts,
        }
    }
}

/// Self-contained proving payload for one step batch or a concatenated span of consecutive batches,
/// suitable for dispatching over the network to stateless horizontal prover workers.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProvingTape {
    pub inst: Root,
    pub pre: Root,
    pub post: Root,
    pub tape: Vec<u64>,
    pub far: Vec<Root>,
    /// Words of `tape`, and of `far`, that hold an index into `far`.
    pub refs: Vec<usize>,
    pub far_refs: Vec<usize>,
    pub claims: Vec<Claim>,
    pub deposits: Vec<Crossing>,
    pub exits: Vec<Crossing>,
    pub acts: u64,
}

impl ProvingTape {
    /// Words of a tape before its first item: the header's cells.
    const HEADER: usize = 20;

    /// Concatenate `next` onto this tape as one consecutive span run (`SolanaSquaredBook/BatchSpan`).
    pub fn push(&mut self, mut next: ProvingTape) -> Result<(), StepError> {
        if next.inst != self.inst {
            return Err(StepError::Shape("a batch of another instance"));
        }
        if next.pre != self.post {
            return Err(StepError::Shape("a batch that does not begin where the last one ends"));
        }
        if self.exits.len() + next.exits.len() > dsig_solana_wire::bridge_vault::MAX_EXITS {
            return Err(StepError::Shape("more exits than a settlement records"));
        }
        if next.tape.len() < Self::HEADER {
            return Err(StepError::Shape("a tape shorter than the header"));
        }
        // Relocate the incoming tape first. A bad reference, even to the last
        // nested tree, must leave the accepted span ready for another append.
        let (cells, digests) = (self.tape.len(), self.far.len() as u64);
        let outside = StepError::Shape("a far pointer outside the tape");
        let acts = self.acts.checked_add(next.acts).ok_or(StepError::Shape("too many actions"))?;
        for i in &mut next.refs {
            if *i < Self::HEADER {
                return Err(outside);
            }
            let v = next.tape.get_mut(*i).ok_or_else(|| outside.clone())?;
            *v = v.checked_add(digests).ok_or_else(|| outside.clone())?;
            *i = *i - Self::HEADER + cells;
        }
        let words = 4 * self.far.len();
        for i in &mut next.far_refs {
            let v = next.far.as_flattened_mut().get_mut(*i).ok_or_else(|| outside.clone())?;
            *v = v.checked_add(digests).ok_or_else(|| outside.clone())?;
            *i += words;
        }
        self.tape.extend(&next.tape[Self::HEADER..]);
        self.refs.extend(next.refs);
        self.far.extend(next.far);
        self.far_refs.extend(next.far_refs);
        self.claims.extend(next.claims);
        self.deposits.extend(next.deposits);
        self.exits.extend(next.exits);
        self.acts = acts;
        self.post = next.post;
        Ok(())
    }

    /// The run's arena words.
    pub fn arena(&self) -> Vec<u64> {
        arena(&self.tape, &self.far, &self.refs, &self.far_refs)
    }

    /// The published ZODA data bytes ([`Batch::published`]).
    pub fn published(&self) -> Vec<u8> {
        self.arena().iter().flat_map(|w| w.to_le_bytes()).collect()
    }

    /// Execute `solanaSquaredStepBook` on this tape and check its post-root matches `self.post`.
    pub fn run(&self) -> Result<SemExecution, StepError> {
        if self.refs.iter().any(|&i| i >= self.tape.len()) || self.far_refs.iter().any(|&i| i >= 4 * self.far.len()) {
            return Err(StepError::Shape("a far pointer outside the tape"));
        }
        let exec = step_book().execute_with_args(0, 0, 0, &self.inst, FUEL, self.pre, self.arena())?;
        if exec.statement.outcome != SemOutcome::Ok {
            return Err(StepError::Refused);
        }
        if exec.statement.settled_root != self.post {
            return Err(StepError::Shape("a ledger that is not the one the program leaves"));
        }
        Ok(exec)
    }

    /// Generate the hiding off-chain [`BatchZk`] proof for committee verification.
    pub fn prove_offchain(&self, profile: BinZkProfile, entropy: [u8; 32]) -> Result<BatchZk, StepError> {
        let exec = self.run()?;
        let s = &exec.statement;
        let proof = step_book().prove(&exec, &SemProveOptions::new(SemHidingPolicy::new(profile, Destination::Offchain), entropy))?;
        Ok(BatchZk { post: s.settled_root, acts: self.acts, claims: self.claims.clone(), ret0: s.ret0, fuel_out: s.fuel_out, proof })
    }

    /// Generate the transparent L1 [`l1::L1Proof`] in `room`.
    pub fn prove_l1(
        &self,
        opening: l1::Opening1,
        room: &crate::sem_vm::SemTileCounts,
        entropy: [u8; 32],
    ) -> Result<l1::L1Proof, StepError> {
        if self.exits.len() > dsig_solana_wire::bridge_vault::MAX_EXITS {
            return Err(StepError::Shape("more exits than a settlement records"));
        }
        Ok(l1::L1Proof::of(step_book(), self.run()?, opening, room, entropy)?)
    }
}

/// Prove a batch from the bytes that were published of it (`published`), as anybody can who has them: nothing else of whoever made the batch goes in.
pub fn prove_published_da_l1(
    inst: &Root,
    pre: &Root,
    published: &[u8],
    opening: l1::Opening1,
    room: &crate::sem_vm::SemTileCounts,
    entropy: [u8; 32],
) -> Result<l1::L1Proof, StepError> {
    if published.len() % 8 != 0 {
        return Err(StepError::Shape("published data is not 64-bit words"));
    }
    let words: Vec<u64> = published.chunks_exact(8).map(|c| u64::from_le_bytes(c.try_into().expect("8 bytes"))).collect();
    let exec = step_book().execute_with_args(0, 0, 0, inst, FUEL, *pre, words)?;
    if exec.statement.outcome != SemOutcome::Ok {
        return Err(StepError::Refused);
    }
    Ok(l1::L1Proof::of(step_book(), exec, opening, room, entropy)?)
}

/// Lean `inBlocks` and `outBlocks`, chained.
fn flows(kind: u64, l: &[Crossing]) -> Root {
    chain(&l.iter().flat_map(|x| x.blocks(kind)).collect::<Vec<_>>())
}

/// A proved batch.
#[derive(Clone, Debug)]
pub struct BatchZk {
    /// The ledger's root after.
    pub post: Root,
    /// How many actions it has.
    pub acts: u64,
    /// The statements it leaves to be checked, in order (Lean `Meaning`).
    pub claims: Vec<Claim>,
    pub ret0: u64,
    pub fuel_out: u64,
    pub proof: SemVmZkProof,
}

impl BatchZk {
    /// What its proof is of; `None` when a claim is of an account the program does not keep.
    fn statement(&self, inst: &Root, pre: &Root, deposits: &[Crossing], exits: &[Crossing]) -> Option<SemVmStatement> {
        let claims = self.claims_digest(inst)?;
        Some(batch_statement(inst, pre, &self.post, self.acts, &claims, [deposits, exits], [FUEL, self.ret0, self.fuel_out]))
    }

    fn claims_digest(&self, inst: &Root) -> Option<Root> {
        Some(chain(&self.claims.iter().map(|c| c.digest(inst)).collect::<Option<Vec<_>>>()?))
    }

    /// The batch with its claims' digest in their place, and without what its room says ([`Batch::prove_in`]).
    pub fn hide(self, inst: &Root) -> Option<HiddenBatch> {
        let claims = self.claims_digest(inst)?;
        Some(HiddenBatch { post: self.post, claims, proof: self.proof })
    }
}

/// What a batch's proof states: the digest of its claims, its flows in and out, and the run's fuel, result and fuel left.
fn batch_statement(
    inst: &Root, pre: &Root, post: &Root, acts: u64, claims: &Root, [deposits, exits]: [&[Crossing]; 2],
    [fuel_limit, ret0, fuel_out]: [u64; 3],
) -> SemVmStatement {
    SemVmStatement {
        entry_region: 0,
        arg0: 0,
        arg1: 0,
        fuel_limit,
        pre_root: *pre,
        ret0,
        fuel_out,
        outcome: SemOutcome::Ok,
        settled_root: *post,
        args: inst.to_vec(),
        outs: [&[acts][..], claims, &flows(1, deposits), &flows(2, exits)].concat(),
    }
}

/// A batch proved in a room, whose claims its receiver does not see ([`super::private_l3`]).
#[derive(Clone, Debug)]
pub struct HiddenBatch {
    pub post: Root,
    /// The digest of the claims' digests.
    pub claims: Root,
    pub proof: SemVmZkProof,
}

impl HiddenBatch {
    /// [`verify_batch_zk`] of a batch of `actions` proved in `room`. The caller has still to be shown what the claims are answered by.
    #[allow(clippy::too_many_arguments)]
    pub fn verify_in(
        &self, room: &'static CondSClkEnvelope, actions: u64, inst: &Root, pre: &Root, deposits: &[Crossing], exits: &[Crossing], profile: BinZkProfile,
    ) -> Result<(), SemVmError> {
        if deposits.iter().chain(exits).any(|x| x.lamports() >= LIMIT) {
            return Err(SemVmError::InvalidStatement("an amount the program does not take".into()));
        }
        let fuel = room.resolved_fuel_bucket(step_book()).fuel_envelope;
        let last = super::private_l3::tier::last_cell(room);
        let st = batch_statement(inst, pre, &self.post, actions, &self.claims, [deposits, exits], [fuel, last, 0]);
        crate::checked::vm(step_book(), &st, &self.proof, profile, Some(room))
    }
}

/// Check that a batch of the instance `inst` takes the ledger under `pre` to one under `b.post`, taking in
/// `deposits` and paying `exits`, in order. The caller has still to check [`BatchZk::claims`] ([`claims::discharge`]); with
/// none, nothing is left.
pub fn verify_batch_zk(
    inst: &Root, pre: &Root, deposits: &[Crossing], exits: &[Crossing], profile: BinZkProfile, b: &BatchZk,
) -> Result<(), SemVmError> {
    if deposits.iter().chain(exits).any(|x| x.lamports() >= LIMIT) {
        return Err(SemVmError::InvalidStatement("an amount the program does not take".into()));
    }
    let statement = b.statement(inst, pre, deposits, exits).ok_or(SemVmError::InvalidStatement("a claim the program does not make".into()))?;
    crate::checked::vm(step_book(), &statement, &b.proof, profile, None)
}

#[test]
fn calls_reuse_the_prefix_and_restore_it_on_late_refusal() {
    let payer = [7; 4];
    let mut b = Batch::new([1; 4], &Ledger::default());
    b.deposit(payer, 20).unwrap();
    let call = |b: &mut Batch, salt, lamports| {
        let account = Account::Svm { lamports, token: None, data: wide(&EMPTY_DATA) };
        b.call(payer, 10, payer, &Transaction {
            salt, writes: vec![(payer, account)], exits: vec![Crossing::value([2; 4], 3)], ..Transaction::default()
        })
    };

    // With room to append, a successful call must keep both allocations.
    b.tape.reserve(256);
    b.far.reserve(256);
    let buffers = (b.tape.as_ptr(), b.far.as_ptr());
    call(&mut b, [3; 4], 27).unwrap();
    assert_eq!((b.tape.as_ptr(), b.far.as_ptr()), buffers);

    // A repeated transaction fails only after the credit, write and exit.
    let mut control = b.clone();
    assert_eq!(call(&mut b, [3; 4], 34), Err(StepError::Place));
    assert_eq!(b.proving_tape(), control.proving_tape());
    assert_eq!(b.ways, control.ways);
    call(&mut b, [4; 4], 34).unwrap();
    call(&mut control, [4; 4], 34).unwrap();
    assert_eq!(b.proving_tape(), control.proving_tape());
    assert_eq!(b.ways, control.ways);
}

#[test]
fn exit_suffixes_match_the_original_digest_and_proving_tape() {
    for count in [0, 1, 2, 64, 256] {
        let exits = (0..count).map(|i| Crossing::value([i, 9, 8, 7], i + 1)).collect();
        let t = Transaction { salt: [4, 3, 2, 1], exits, fee: 7, ..Transaction::default() };
        let first = h(t.salt, owed(&t.exits));
        let tx = chain(&[first]);
        assert_eq!(t.digest(), tx);
        let keys = [[11; 4], [12; 4]];
        assert_eq!(tx_of(&t.salt, &t.exits, keys.into_iter()), chain(&[first, keys[0], keys[1]]));

        // Build the former tape independently for both transaction headers.
        let ledger = Ledger { vault: 100_000, ..Ledger::default() };
        for ordered in [false, true] {
            let mut old = Batch::new([5; 4], &ledger);
            if ordered {
                old.tape.extend(tx);
            } else {
                old.tag(6);
                old.tape.extend(tx);
                old.tape.extend(t.salt);
            }
            old.tape.extend(owed(&t.exits));
            for (i, x) in t.exits.iter().enumerate() {
                old.tag(9);
                old.tape.extend([x.to, owed(&t.exits[i + 1..]), x.data].concat());
                old.tape.extend([x.n, x.kind, 0, 0]);
                old.ledger.vault -= x.n;
                old.exits.push(*x);
            }
            let done = Ledger::mark(&mut old.ledger.done, tx, ZERO).unwrap();
            old.tag(10);
            old.tape.push(t.fee);
            old.way(done);
            old.tape.extend([0, 0]);
            old.ledger.fees += t.fee;
            old.acts += 1;
            let mut batch = Batch::new([5; 4], &ledger);
            batch.perform(&t, ordered).unwrap();
            assert_eq!(batch.proving_tape(), old.proving_tape(), "{count} exits, ordered={ordered}");
        }
    }
}

#[cfg(test)]
#[path = "step_tests.rs"]
mod tests;
