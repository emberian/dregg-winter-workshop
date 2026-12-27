// SPDX-License-Identifier: AGPL-3.0-or-later
//! Accounts whose verifier can be replaced, and whose identity cannot (Lean `PanZk.ZkLean.AgileVerifier`, `AgileVerifierChain`).
//!
//! The key of such an account is its [`Terms`]: the ports, the way out and the assumptions it permits ([`Identity`]), which assets its ports are, and who
//! sees its state ([`Store`]). No program, layout or proof system is in it. Its commitment is of a [`Held`]: the verifier in force and the root of the state in
//! that verifier's layout; and, outside the root, a bounty, what was paid in and waits, and the stewards. A leg is one [`Move`]:
//!
//! * [`Move::Step`]: the verifier in force takes a proof from the root held to a new one;
//! * [`Move::Replace`]: the holders of all the keys put another verifier in force, on a `.zolean` proof of `AdmitsVerifier` for this identity, one of
//!   `Migrates` for the verifier of the change of layout, and a proof that this verifier takes, from the root in the old layout to the one in the new. The
//!   new verifier may do something else within the floor. It earns nothing;
//! * [`Move::Improve`]: anybody puts another verifier in force, for a prize, on a proof of `AdmitsVerifier` and one of `ParetoEquiv`;
//! * [`Move::Defer`]: the same for a committed account, by somebody who does not have its state. The root stays in the layout it is in
//!   ([`Held::written`]). [`PrivateWallet::prepare`] folds the change of layout into the next step;
//! * [`Move::Fund`]: anybody adds to the bounty;
//! * [`Move::Deposit`]: anybody pays in. It waits in the inbox until a step takes it.
//!
//! What follows for any run of these is Lean `genealogy_chain_sound` and `asset_conserved`. [`Held::holds`] is the sum that a reader checks.
//!
//! **Why an improvement asks for more.** An admission says that the way out has a proof, and not that anybody can find it: a verifier that asks for two factors
//! of a number is admitted if the number has them, and a certificate hides them. `ParetoEquiv` is about programs that are in the move
//! ([`Translation`]): whoever has a proof for the verifier in force makes one for the new verifier by running them, with the signatures of the same
//! holders ([`translated`]). The ledger runs the first of them itself, on the state that the root opens to, and the state it computes is the account's. The
//! statement is about verifiers of one message, so no other is improved on or is an improvement.
//!
//! **Who is paid.** The goal of an improvement's certificate names its finder ([`crate::named_goal`]), and the transaction of the leg pays that finder and nobody else ([`Payee`]). Whoever hands in
//! somebody's certificate, before them or in their place, has the prize sent to them.
//!
//! **What a statement about numbers does not say.** That a run fits a machine. So the ledger puts no verifier in force that has a run without
//! [room](Impl::has_room): one that multiplies past the machine takes a step in Lean and never one here.
//!
//! **An improvement that nobody shows the state for** (Lean `AgileVerifierPending`). Whoever improves on the verifier of a committed account from outside
//! cannot compute the new root. So the new verifier comes in force and the root waits: until the stewards move it, with the verifier of the change of layout
//! that came with the improvement or another that is shown to carry, steps are taken by the verifier that the root is written for. Every step that the holders
//! could take they still can, so nothing that the improver keeps to himself holds them (`deferred_way_out`), and a history with deferrals is a history without
//! them (`run'_run`). A hidden wallet step settles and executes atomically. Explicit replacement is also possible for legacy roots.
//!
//! **What the ledger adds.** Two things that the statements do not have:
//!
//! * What the context of a step is (Lean `dig`). It is the digest of the ledger's leg ([`context`]): the account and its count, the slot, and the transaction
//!   with everybody that it pays. So the signature that a verifier asks for is for these recipients, and good once.
//! * The root of a step opens to *some* state within the floor. A stranger who pays in could keep that state to himself, and the holder could never make
//!   another step. In an [opened](Store::Opened) account a move has the state that its root opens to, and it is public. In a
//!   [committed](Store::Committed) one a move has the root alone, and the [stewards](Held::stewards) sign it: those that there are, and those that there will be.
//!   So nobody is a steward of a root that he did not sign. The way out of a committed account takes all of them.
//!
//! **What a committed account does not hide.** What comes in and goes out is public, and so the balance of a port of an asset is. The rest of the state is as
//! private as the commitment and the proofs of its verifier make it: those of one message that opens the state, like the ones in
//! [`chain`] and [`tree`], show it to whoever reads the step. Use [`PrivateWallet`] to hide the opening, migration
//! and subsequent steps. The wallet retains the nonce off chain. Public port flows and the steward are still public.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use ed25519_dalek::{Signer as _, SigningKey};

use super::bounty::{KernelPayout, pays_finder};
use super::operator::signed_by;
use super::self_upgrade::read;
use super::step::Root;
use super::{Digest, LegStatement, NATIVE};
use crate::agile_verifier::{AgileNames, Bits, Cell, Code, Fm, Identity, Impl, Interp, Lbls, Machine, Mig, Overflow, Production, SIGNATURE_STEPS, Statement};
use crate::agile_verifier::{Tapes, Tm, Translation, Verdict, Way, look, root};
use crate::bushel_host::digest50;
use crate::floor_checker::{CodeTerm, FLOOR_PROFILE, ZkLeanFace};
use crate::named_goal::GoalNames;
use crate::vk_registry::{check_certificate, id_of};
use crate::zolean::HolographicEnv;
use crate::zolean_statement::term_hash;

/// The kinds of port (Lean `kindAt`).
pub const ASSET: u64 = 1;
pub const ACTION: u64 = 2;
pub const GUARD: u64 = 3;

/// The deepest nesting of a program that is read, and the most words of a state, a message or a list of terms.
const DEEPEST: usize = 64;
const MOST_WORDS: usize = 256;

/// Who sees an account's state.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Store {
    /// Everybody: each move has it.
    Opened,
    /// Whoever its stewards show it to. The ledger has its root.
    Committed,
}

/// What an account of this kind is, for good.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Terms {
    pub identity: Identity,
    /// What each port of kind [`ASSET`] is of, in the order of the ports.
    pub assets: Vec<u64>,
    pub store: Store,
    /// Lamports for each step fewer that a verifier takes. With none there are no improvements, and only the holders of the keys replace a verifier.
    pub reward: u64,
    /// What the statements are here: [`Statements::digest`].
    pub statements: Digest,
    /// The commitment that the account began with ([`First`]). It binds nothing that comes later: with it an account's address says that it began under an
    /// admitted verifier and with nothing in it.
    pub first: Digest,
    /// Accounts with the same terms are told apart by it.
    pub number: u64,
}

impl Terms {
    /// `None` if the ports and the assets do not go together.
    pub fn new(identity: Identity, assets: Vec<u64>, store: Store, reward: u64, statements: Digest, first: Digest, number: u64) -> Option<Self> {
        let n = identity.ports.iter().filter(|p| p.0 == ASSET).count();
        let apart = assets.iter().collect::<BTreeSet<_>>().len() == assets.len();
        (n == assets.len() && apart).then_some(Terms { identity, assets, store, reward, statements, first, number })
    }

    /// The account as it begins under `by` in `state`, and these terms with its commitment in them.
    pub fn beginning(mut self, by: Impl, state: &[Cell]) -> Result<(Self, Held), String> {
        let held = Held::first(&self, by, state)?;
        self.first = held.commitment();
        Ok((self, held))
    }

    fn digest_as(&self, what: &[u8]) -> Digest {
        let mut w = Vec::new();
        self.write(&mut w);
        digest50(what, &[&w])
    }

    pub fn digest(&self) -> Digest {
        self.digest_as(b"solana-squared.vk.agile/v1")
    }

    /// The floor the account is under in the ledger.
    pub fn floor_digest(&self) -> Digest {
        self.digest_as(b"solana-squared.agile-floor/v1")
    }

    pub fn write(&self, w: &mut Vec<u8>) {
        w.extend((self.identity.ports.len() as u16).to_le_bytes());
        for (kind, cap) in &self.identity.ports {
            w.extend(kind.to_le_bytes());
            write_bits(w, cap);
        }
        w.extend(self.identity.exit.to_le_bytes());
        write_lbls(w, &self.identity.permitted);
        w.extend((self.assets.len() as u16).to_le_bytes());
        self.assets.iter().for_each(|n| w.extend(n.to_le_bytes()));
        w.push(match self.store {
            Store::Opened => 0,
            Store::Committed => 1,
        });
        w.extend(self.reward.to_le_bytes());
        w.extend(self.statements);
        w.extend(self.first);
        w.extend(self.number.to_le_bytes());
    }

    pub fn read(r: &mut &[u8]) -> Option<Self> {
        let ports = many(r, |r| Some((number(r)?, read_bits(r)?)))?;
        let exit = number(r)?;
        let (permitted, assets) = (read_lbls(r)?, many(r, number)?);
        let store = match take::<1>(r)?[0] {
            0 => Store::Opened,
            1 => Store::Committed,
            _ => return None,
        };
        let (reward, statements, first, no) = (number(r)?, take(r)?, take(r)?, number(r)?);
        Terms::new(Identity { ports, exit, permitted }, assets, store, reward, statements, first, no)
    }

    /// The ports of keys, by their places.
    pub fn keyed(&self) -> impl Iterator<Item = (usize, u64)> + '_ {
        self.identity.ports.iter().enumerate().filter(|(_, p)| matches!(p.0, ACTION | GUARD)).map(|(i, p)| (i, p.0))
    }

    /// The ports of assets, by their places, each with its asset.
    pub fn assets(&self) -> impl Iterator<Item = (usize, u64)> + '_ {
        self.identity.ports.iter().enumerate().filter(|(_, p)| p.0 == ASSET).map(|(i, _)| i).zip(self.assets.iter().copied())
    }
}

/* ------------------------------------------ programs as bytes ------------------------------------------ */

fn take<const N: usize>(r: &mut &[u8]) -> Option<[u8; N]> {
    let (a, rest) = r.split_first_chunk::<N>()?;
    *r = rest;
    Some(*a)
}

fn number(r: &mut &[u8]) -> Option<u64> {
    take(r).map(u64::from_le_bytes)
}

/// A list of at most [`MOST_WORDS`].
fn many<T>(r: &mut &[u8], mut one: impl FnMut(&mut &[u8]) -> Option<T>) -> Option<Vec<T>> {
    let n = u16::from_le_bytes(take(r)?) as usize;
    (n <= MOST_WORDS).then_some(())?;
    (0..n).map(|_| one(r)).collect()
}

fn write_bits(w: &mut Vec<u8>, b: &Bits) {
    w.extend((b.0.len() as u16).to_le_bytes());
    w.extend(b.0.chunks(8).map(|c| c.iter().enumerate().fold(0, |a, (i, b)| a | (*b as u8) << i)));
}

fn read_bits(r: &mut &[u8]) -> Option<Bits> {
    let n = u16::from_le_bytes(take(r)?) as usize;
    (n <= 256 && r.len() >= n.div_ceil(8)).then_some(())?;
    let (b, rest) = r.split_at(n.div_ceil(8));
    *r = rest;
    // One string has one encoding.
    (n % 8 == 0 || b[n / 8] >> (n % 8) == 0).then_some(())?;
    Some(Bits((0..n).map(|i| b[i / 8] >> (i % 8) & 1 == 1).collect()))
}

pub fn write_words(w: &mut Vec<u8>, l: &[Cell]) {
    w.extend((l.len() as u16).to_le_bytes());
    l.iter().for_each(|c| w.extend(c.to_be_bytes()));
}

pub fn read_words(r: &mut &[u8]) -> Option<Vec<Cell>> {
    many(r, |r| take(r).map(|b| Cell::from_be_bytes(&b)))
}

fn write_tm(w: &mut Vec<u8>, t: &Tm) {
    let mut node = |tag: u8, l: &[&Tm]| {
        w.push(tag);
        l.iter().for_each(|t| write_tm(w, t));
    };
    match t {
        Tm::Lit(b) => {
            w.push(0);
            write_bits(w, b);
        }
        Tm::Reg(n) | Tm::Ext(n) => {
            w.push(if matches!(t, Tm::Reg(_)) { 1 } else { 8 });
            w.extend(n.to_le_bytes());
        }
        Tm::Rd(a, b) => node(2, &[a, b]),
        Tm::Hash(a, b) => node(3, &[a, b]),
        Tm::Add(a, b) => node(4, &[a, b]),
        Tm::Mul(a, b) => node(5, &[a, b]),
        Tm::Op(o, a, b) => {
            w.push(6);
            write_bits(w, o);
            write_tm(w, a);
            write_tm(w, b);
        }
        Tm::Sig(a, b, c, d) => node(7, &[a, b, c, d]),
    }
}

fn read_tm(r: &mut &[u8], deep: usize) -> Option<Tm> {
    let deep = deep.checked_sub(1)?;
    let sub = |r: &mut &[u8]| read_tm(r, deep).map(Box::new);
    Some(match take::<1>(r)?[0] {
        0 => Tm::Lit(read_bits(r)?),
        1 => Tm::Reg(number(r)?),
        2 => Tm::Rd(sub(r)?, sub(r)?),
        3 => Tm::Hash(sub(r)?, sub(r)?),
        4 => Tm::Add(sub(r)?, sub(r)?),
        5 => Tm::Mul(sub(r)?, sub(r)?),
        6 => Tm::Op(read_bits(r)?, sub(r)?, sub(r)?),
        7 => Tm::Sig(sub(r)?, sub(r)?, sub(r)?, sub(r)?),
        8 => Tm::Ext(number(r)?),
        _ => return None,
    })
}

fn write_fm(w: &mut Vec<u8>, f: &Fm) {
    match f {
        Fm::Tt => w.push(0),
        Fm::Eq(a, b) => {
            w.push(1);
            write_tm(w, a);
            write_tm(w, b);
        }
        Fm::And(f, g) => {
            w.push(2);
            write_fm(w, f);
            write_fm(w, g);
        }
        Fm::Or(f, g) => {
            w.push(3);
            write_fm(w, f);
            write_fm(w, g);
        }
    }
}

fn read_fm(r: &mut &[u8], deep: usize) -> Option<Fm> {
    let deep = deep.checked_sub(1)?;
    let sub = |r: &mut &[u8]| read_fm(r, deep).map(Box::new);
    Some(match take::<1>(r)?[0] {
        0 => Fm::Tt,
        1 => Fm::Eq(read_tm(r, deep)?, read_tm(r, deep)?),
        2 => Fm::And(sub(r)?, sub(r)?),
        3 => Fm::Or(sub(r)?, sub(r)?),
        _ => return None,
    })
}

fn write_code(w: &mut Vec<u8>, c: &Code) {
    match c {
        Code::Set(t) => {
            w.push(0);
            write_tm(w, t);
        }
        Code::Assert(f) => {
            w.push(1);
            write_fm(w, f);
        }
        Code::Seq(c, d) => {
            w.push(2);
            write_code(w, c);
            write_code(w, d);
        }
        Code::Loop(n, c) => {
            w.push(3);
            write_bits(w, n);
            write_code(w, c);
        }
    }
}

fn read_code(r: &mut &[u8], deep: usize) -> Option<Code> {
    let deep = deep.checked_sub(1)?;
    let sub = |r: &mut &[u8]| read_code(r, deep).map(Box::new);
    Some(match take::<1>(r)?[0] {
        0 => Code::Set(read_tm(r, deep)?),
        1 => Code::Assert(read_fm(r, deep)?),
        2 => Code::Seq(sub(r)?, sub(r)?),
        3 => Code::Loop(read_bits(r)?, sub(r)?),
        _ => return None,
    })
}

fn write_tms(w: &mut Vec<u8>, l: &[Tm]) {
    w.extend((l.len() as u16).to_le_bytes());
    l.iter().for_each(|t| write_tm(w, t));
}

fn read_tms(r: &mut &[u8]) -> Option<Vec<Tm>> {
    many(r, |r| read_tm(r, DEEPEST))
}

fn write_lbls(w: &mut Vec<u8>, l: &Lbls) {
    w.extend((l.len() as u16).to_le_bytes());
    for (k, c) in l {
        w.extend(k.to_le_bytes());
        write_code(w, c);
    }
}

fn read_lbls(r: &mut &[u8]) -> Option<Lbls> {
    many(r, |r| Some((number(r)?, read_code(r, DEEPEST)?)))
}

pub fn write_impl(w: &mut Vec<u8>, i: &Impl) {
    write_code(w, &i.code);
    write_tms(w, &i.vk);
    w.extend(i.rounds.to_le_bytes());
    write_bits(w, &i.bound);
    write_tm(w, &i.com);
    write_tms(w, &i.view);
    write_fm(w, &i.inv);
    write_lbls(w, &i.labels);
}

pub fn read_impl(r: &mut &[u8]) -> Option<Impl> {
    let (code, vk, rounds, bound) = (read_code(r, DEEPEST)?, read_tms(r)?, number(r)?, read_bits(r)?);
    let (com, view, inv) = (read_tm(r, DEEPEST)?, read_tms(r)?, read_fm(r, DEEPEST)?);
    let labels = read_lbls(r)?;
    // A run has a tape for each message, and a kernel term writes the rounds in unary.
    (rounds <= MOST_WORDS as u64).then_some(Impl { code, vk, rounds, bound, com, view, inv, labels })
}

pub fn write_mig(w: &mut Vec<u8>, m: &Mig) {
    write_code(w, &m.code);
    write_tms(w, &m.vk);
    w.extend(m.rounds.to_le_bytes());
    write_bits(w, &m.bound);
}

pub fn read_mig(r: &mut &[u8]) -> Option<Mig> {
    let m = Mig { code: read_code(r, DEEPEST)?, vk: read_tms(r)?, rounds: number(r)?, bound: read_bits(r)? };
    (m.rounds <= MOST_WORDS as u64).then_some(m)
}

fn write_translation(w: &mut Vec<u8>, t: &Translation) {
    [&t.there, &t.back].into_iter().flat_map(|t| [&t.to, &t.nxt, &t.wit]).for_each(|l| write_tms(w, l));
}

fn read_translation(r: &mut &[u8]) -> Option<Translation> {
    let mut way = || Some(Way { to: read_tms(r)?, nxt: read_tms(r)?, wit: read_tms(r)? });
    Some(Translation { there: way()?, back: way()? })
}

pub fn translation_bytes(t: &Translation) -> Vec<u8> {
    let mut w = Vec::new();
    write_translation(&mut w, t);
    w
}

pub fn translation_of(mut b: &[u8]) -> Option<Translation> {
    read_translation(&mut b).filter(|_| b.is_empty())
}

pub fn impl_bytes(i: &Impl) -> Vec<u8> {
    let mut w = Vec::new();
    write_impl(&mut w, i);
    w
}

/// The verifier with these bytes and no more.
pub fn impl_of(mut b: &[u8]) -> Option<Impl> {
    read_impl(&mut b).filter(|_| b.is_empty())
}

pub fn mig_bytes(m: &Mig) -> Vec<u8> {
    let mut w = Vec::new();
    write_mig(&mut w, m);
    w
}

pub fn mig_of(mut b: &[u8]) -> Option<Mig> {
    read_mig(&mut b).filter(|_| b.is_empty())
}

/// The name of a verifier with everything that it has.
pub fn impl_digest(i: &Impl) -> Digest {
    digest50(b"solana-squared.agile.impl/v1", &[&impl_bytes(i)])
}

/* ------------------------------------------ what a verifier costs ------------------------------------------ */

fn tm_steps(t: &Tm) -> u128 {
    1 + match t {
        Tm::Lit(_) | Tm::Reg(_) | Tm::Ext(_) => 0,
        Tm::Rd(a, b) | Tm::Hash(a, b) | Tm::Add(a, b) | Tm::Mul(a, b) | Tm::Op(_, a, b) => tm_steps(a) + tm_steps(b),
        Tm::Sig(a, b, c, d) => SIGNATURE_STEPS as u128 + [a, b, c, d].iter().map(|t| tm_steps(t)).sum::<u128>(),
    }
}

fn fm_steps(f: &Fm) -> u128 {
    1 + match f {
        Fm::Tt => 0,
        Fm::Eq(a, b) => tm_steps(a) + tm_steps(b),
        Fm::And(f, g) | Fm::Or(f, g) => fm_steps(f) + fm_steps(g),
    }
}

fn code_steps(c: &Code) -> u128 {
    let body = match c {
        Code::Set(t) => tm_steps(t),
        Code::Assert(f) => fm_steps(f),
        Code::Seq(c, d) => code_steps(c).saturating_add(code_steps(d)),
        Code::Loop(n, c) => {
            let n = n.value().ok().and_then(|n| n.as_u64()).map_or(u128::MAX, u128::from);
            n.saturating_mul(code_steps(c))
        }
    };
    body.saturating_add(1)
}

/// The most steps of the machine that a run of this program takes, whatever is on the tapes. The machine counts the same nodes and leaves out what a
/// decided formula does not need.
pub fn steps(code: &Code) -> u128 {
    code_steps(code)
}

/// The steps that a ledger takes beside the program's: the verifier's key, and the commitment, the ports and the invariant of a state.
pub fn steps_beside(i: &Impl) -> u128 {
    i.vk.iter().chain(&i.view).chain([&i.com]).map(tm_steps).sum::<u128>() + fm_steps(&i.inv)
}

/* ------------------------------------------ the account ------------------------------------------ */

/// What the commitment is of.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Held {
    pub by: Impl,
    pub root: Cell,
    pub bounty: u64,
    /// What was paid in and no step has taken yet, of each of [`Terms::assets`].
    pub inbox: Vec<u64>,
    /// In a committed account the keys without whose signatures the root does not move, each once. In an opened one there are none.
    pub stewards: Vec<Cell>,
    /// The verifier whose layout the root is in, if that is not [`Self::by`]: a better one came in force from somebody who could not write the root anew.
    pub written: Option<Box<Impl>>,
}

/// A signature over the ledger's leg, with the place of its key: the port, or the place among the stewards (see [`After::needs`]).
pub type Holder = (u16, [u8; 64]);

/// Where a move takes the root to.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Lands {
    /// The root of this state, which everybody sees.
    State(Vec<Cell>),
    /// This root. Whoever signed for it can open it.
    Root(Cell),
}

/// Whoever found an improvement, and how the prize gets to them: the leg's transaction is the one with this salt that pays them ([`pays_finder`]).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Payee {
    pub finder: [u8; 32],
    pub salt: Root,
    pub payout: KernelPayout,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Move {
    Fund { bounty: u64 },
    /// `swept` is how much of `inn` comes out of the inbox, of each of [`Terms::assets`]. `stewards` are those after the step.
    Step { inn: Vec<Cell>, out: Vec<Cell>, swept: Vec<u64>, to: Lands, stewards: Vec<Cell>, proof: Vec<Vec<Cell>>, holders: Vec<Holder> },
    Replace { next: Box<Impl>, by: Mig, to: Lands, proof: Vec<Vec<Cell>>, admits: Vec<u8>, carries: Vec<u8>, holders: Vec<Holder> },
    /// `by` takes states and proofs of the verifier in force to `next`, and back, and `same` is the certificate that it does, by the finder of `to`.
    Improve { next: Box<Impl>, by: Box<Translation>, admits: Vec<u8>, same: Vec<u8>, to: Payee },
    /// An improvement on the verifier that the root is written for, without the state: the root stays. `moves` is a verifier of the change of layout, which
    /// the stewards may use, and `carries` the certificate that it is one.
    /// Under a sealed policy ([Statements::sealed_deferrals]), a leading SLBC magic in `admits`
    /// selects the fixed replay rule of the canonical wallet migration. The three fields then carry the exact
    /// exit circuit, finder-bound explanation plus one closed SlbcAdmits proof, and SLRN schedule.
    Defer { next: Box<Impl>, by: Box<Translation>, moves: Mig, admits: Vec<u8>, same: Vec<u8>, carries: Vec<u8>, to: Payee },
    /// So much of each of [`Terms::assets`].
    Deposit { amounts: Vec<u64> },
}

/// The account after a move, its state if that is public, what the account gains of each asset, and the signatures that the ledger asks for: each a key and its
/// place. In an opened account that is the key's port. In a committed one it is the place among the stewards before, followed by the new ones among those after.
/// What a verifier asks its holders to sign is its own to look at.
pub struct After {
    pub held: Held,
    pub state: Option<Vec<Cell>>,
    pub gains: Vec<(u64, i128)>,
    pub needs: Vec<(u16, Cell)>,
}

fn over(_: Overflow) -> String {
    "a run that has no room in the machine".into()
}

fn taken(v: Verdict, what: &str) -> Result<(), String> {
    match v {
        Verdict::Accept => Ok(()),
        Verdict::Reject => Err(format!("{what} does not take the proof")),
        Verdict::Overflow => Err(over(Overflow)),
    }
}

/// The context of the leg whose digest `signed` is: what its holder would sign of it in another account.
pub fn context(signed: &Digest) -> Cell {
    Cell::from_be_bytes(signed[..32].try_into().expect("32 bytes"))
}

/// The digest of a step: its context, its two roots and what comes in and goes out at each of `ports` ports (Lean `dig`). A verifier's challenges begin
/// from it.
pub fn dig(ctx: &Cell, roots: [Cell; 2], ports: usize, inn: &[Cell], out: &[Cell]) -> Cell {
    let at = |l: &[Cell], i: usize| l.get(i).copied().unwrap_or_default();
    let h = |a: &Cell, b: &Cell| Production.h(&(*a).into(), &(*b).into());
    let flows = (0..ports).rev().fold(Cell::ZERO, |r, i| h(&at(inn, i), &h(&at(out, i), &r)));
    h(ctx, &h(&roots[0], &h(&roots[1], &flows)))
}

/// Whether `state` has the invariant of `by`.
fn keeps(by: &Impl, state: &[Cell]) -> Result<(), String> {
    let own = Tapes::Own(state.to_vec());
    if Machine::new(&Production, &own).check(&by.inv).map_err(over)? { Ok(()) } else { Err("a state without the verifier's invariant".into()) }
}

/// The readings of a state at each port of `t`.
pub fn readings(t: &Terms, by: &Impl, state: &[Cell]) -> Result<Vec<Cell>, String> {
    let mut l = look(&Production, &by.view, state).map_err(over)?;
    l.resize(t.identity.ports.len(), Cell::ZERO);
    Ok(l)
}

/// `ok`, or that `what` cannot be run on every tape.
fn runs(ok: bool, what: &str) -> Result<(), String> {
    if ok { Ok(()) } else { Err(format!("{what} has runs with no room in the machine")) }
}

/// The root that a move lands on under `by`, and its state if that is public.
fn landing(t: &Terms, by: &Impl, to: &Lands) -> Result<(Cell, Option<Vec<Cell>>), String> {
    match (t.store, to) {
        (Store::Opened, Lands::State(s)) => {
            keeps(by, s)?;
            Ok((root(&Production, &by.com, s).map_err(over)?, Some(s.clone())))
        }
        (Store::Committed, Lands::Root(r)) => Ok((*r, None)),
        (Store::Opened, Lands::Root(_)) => Err("a root without its state, in an account that is open".into()),
        (Store::Committed, Lands::State(_)) => Err("the state of an account that has only its root public".into()),
    }
}

/// `a` and then what `b` has beside, each once.
fn once(a: &[Cell], b: &[Cell]) -> Vec<Cell> {
    let mut l = Vec::with_capacity(a.len() + b.len());
    for k in a.iter().chain(b) {
        if !l.contains(k) {
            l.push(*k);
        }
    }
    l
}

impl Held {
    pub fn commitment(&self) -> Digest {
        let mut open = Vec::new();
        self.write_open(&mut open);
        let written = self.written.as_deref().map(impl_digest);
        digest50(b"solana-squared.agile/v1", &[&impl_digest(&self.by), &open, written.as_ref().map_or(&[], |d| &d[..])])
    }

    /// The verifier whose layout the root is in, and which takes the steps from it.
    pub fn layout(&self) -> &Impl {
        self.written.as_deref().unwrap_or(&self.by)
    }

    /// The account of the terms `t` as it begins: under `by`, in `state`, with nothing in it. The stewards of a committed one are the keys that the state has.
    fn first(t: &Terms, by: Impl, state: &[Cell]) -> Result<Self, String> {
        runs(by.has_room(), "the verifier")?;
        keeps(&by, state)?;
        let l = readings(t, &by, state)?;
        if t.assets().any(|(i, _)| l[i] != Cell::ZERO) {
            return Err("an account that begins with something in it".into());
        }
        let stewards = match t.store {
            Store::Opened => vec![],
            Store::Committed => once(&t.keyed().map(|(i, _)| l[i]).collect::<Vec<_>>(), &[]),
        };
        let held = Held { root: root(&Production, &by.com, state).map_err(over)?, by, bounty: 0, inbox: vec![0; t.assets.len()], stewards, written: None };
        held.fits(t).map(|()| held)
    }

    /// Whether these are the open parts of an account with the terms `t`.
    fn fits(&self, t: &Terms) -> Result<(), String> {
        let stewards = match t.store {
            Store::Opened => self.stewards.is_empty(),
            Store::Committed => !self.stewards.is_empty() && self.stewards.len() <= MOST_WORDS && once(&self.stewards, &[]) == self.stewards,
        };
        if self.inbox.len() != t.assets.len() {
            return Err("not a count for each asset that waits".into());
        }
        if self.written.as_deref().is_some_and(|w| t.store == Store::Opened || *w == self.by) {
            return Err("a root that waits for a layout it could be in".into());
        }
        stewards.then_some(()).ok_or_else(|| match t.store {
            Store::Opened => "stewards of an account that is open".into(),
            Store::Committed => "an account that only its stewards open has some, each once".into(),
        })
    }

    /// **What the ledger has of each asset for this account**, whose root opens to `state`: what the asset's port reads, what waits in the inbox and, of lamports,
    /// the bounty.
    pub fn holds(&self, t: &Terms, state: &[Cell]) -> Result<BTreeMap<u64, u128>, String> {
        let l = readings(t, self.layout(), state)?;
        let mut all = BTreeMap::from([(NATIVE, self.bounty as u128)]);
        for ((i, asset), waits) in t.assets().zip(&self.inbox) {
            *all.entry(asset).or_default() += l[i].as_u64().ok_or("more of an asset than there is")? as u128 + *waits as u128;
        }
        Ok(all)
    }

    /// The prize for `next` in place of the verifier in force.
    pub fn prize(&self, t: &Terms, next: &Impl) -> u64 {
        let saved = steps(&self.by.code).saturating_sub(steps(&next.code));
        (t.reward as u128).saturating_mul(saved).min(self.bounty as u128) as u64
    }

    /// The state that a move is from, if it has one: `shown`, which the root has to open to. Every move of an opened account has it, and of a committed one
    /// an improvement alone.
    fn from<'a>(&self, t: &Terms, shown: Option<&'a [Cell]>, m: &Move) -> Result<Option<&'a [Cell]>, String> {
        match (t.store, m, shown) {
            (Store::Opened, _, Some(s)) | (Store::Committed, Move::Improve { .. }, Some(s)) => {
                if root(&Production, &self.layout().com, s).map_err(over)? == self.root { Ok(Some(s)) } else { Err("not the state that the root opens to".into()) }
            }
            (Store::Opened, _, None) | (Store::Committed, Move::Improve { .. }, None) => Err("without the state that the root opens to".into()),
            (Store::Committed, _, Some(_)) => Err("the state of an account that has only its root public".into()),
            (Store::Committed, _, None) => Ok(None),
        }
    }

    /// The account after `m`, where `shown` is what the root held opens to, if the move has to have it. Whether a verifier takes the step is
    /// [`Self::takes`]. Signatures and certificates are not looked at.
    pub fn after(&self, t: &Terms, shown: Option<&[Cell]>, m: &Move) -> Result<After, String> {
        self.fits(t)?;
        let state = self.from(t, shown, m)?;
        let public = state.filter(|_| t.store == Store::Opened).map(<[_]>::to_vec);
        let place = |l: Vec<Cell>| l.into_iter().enumerate().map(|(i, k)| (i as u16, k)).collect::<Vec<_>>();
        let more = |a: u64, b: u64| a.checked_add(b).ok_or("more of an asset than there is");
        let after = match m {
            Move::Fund { bounty } => {
                let held = Held { bounty: more(self.bounty, *bounty)?, ..self.clone() };
                After { held, state: public, gains: vec![(NATIVE, *bounty as i128)], needs: vec![] }
            }
            Move::Deposit { amounts } => {
                if amounts.len() != t.assets.len() {
                    return Err("not an amount for each asset".into());
                }
                let inbox = self.inbox.iter().zip(amounts).map(|(a, b)| more(*a, *b)).collect::<Result<_, _>>()?;
                let gains = t.assets.iter().zip(amounts).map(|(a, n)| (*a, *n as i128)).collect();
                After { held: Held { inbox, ..self.clone() }, state: public, gains, needs: vec![] }
            }
            Move::Step { inn, out, swept, to, stewards, proof, .. } => {
                let ports = t.identity.ports.len();
                if inn.len() != ports || out.len() != ports || swept.len() != t.assets.len() {
                    return Err("not an amount for each port".into());
                }
                let (mut gains, mut inbox) = (vec![], self.inbox.clone());
                for (((i, asset), taken), waits) in t.assets().zip(swept).zip(&mut inbox) {
                    let amount = |c: &Cell| c.as_u64().ok_or("more of an asset than there is");
                    // What waited was moved when it was paid in.
                    let moved = amount(&inn[i])?.checked_sub(*taken).ok_or("a sweep of more than comes in")?;
                    *waits = waits.checked_sub(*taken).ok_or("a sweep of more than waits")?;
                    gains.push((asset, moved as i128 - amount(&out[i])? as i128));
                }
                let private = self.layout().rounds == 0 && hidden::marked(proof);
                if private && (t.store != Store::Committed || t.identity != wallet() || !hidden::supported(self) || stewards != &self.stewards) {
                    return Err("hidden step requires a committed wallet with its existing guard".into());
                }
                let settle = private && hidden::migrates(self);
                let (root, state) = landing(t, if settle { &self.by } else { self.layout() }, to)?;
                let needs = place(once(&self.stewards, stewards));
                let written = if settle { None } else { self.written.clone() };
                After { held: Held { root, inbox, stewards: stewards.clone(), written, ..self.clone() }, state, gains, needs }
            }
            Move::Replace { next, by, to, proof, .. } => {
                runs(next.has_room(), "the verifier")?;
                runs(by.has_room(), "the verifier of the change of layout")?;
                let (root, moved) = landing(t, next, to)?;
                let roots = [self.root, root];
                taken(by.accepts(&Production, roots, dig(&Cell::ZERO, roots, 0, &[], &[]), proof), "the verifier of the change of layout")?;
                let needs = match state {
                    Some(s) => {
                        let l = readings(t, self.layout(), s)?;
                        t.keyed().map(|(i, _)| (i as u16, l[i])).collect()
                    }
                    None => place(self.stewards.clone()),
                };
                if needs.is_empty() {
                    return Err("an account with no key has nobody to sign for another verifier".into());
                }
                After { held: Held { by: (**next).clone(), root, written: None, ..self.clone() }, state: moved, gains: vec![], needs }
            }
            Move::Improve { next, by, .. } => {
                self.betters(t, next, by)?;
                let state = state.ok_or("without the state that the root opens to")?;
                keeps(self.layout(), state)?;
                let moved = by.there.state(&Production, state).map_err(over)?;
                keeps(next, &moved)?;
                let (root, prize) = (root(&Production, &next.com, &moved).map_err(over)?, self.prize(t, next));
                let held = Held { by: (**next).clone(), root, bounty: self.bounty - prize, written: None, ..self.clone() };
                After { held, state: public.map(|_| moved), gains: vec![(NATIVE, -(prize as i128))], needs: vec![] }
            }
            Move::Defer { next, by, moves, .. } => {
                if t.store == Store::Opened {
                    return Err("an account whose state is there to be moved".into());
                }
                self.betters(t, next, by)?;
                if self.layout() == &chain() && **next == tree() && (**by != chain_to_tree() || *moves != to_tree()) {
                    return Err("noncanonical wallet migration".into());
                }
                runs(moves.has_room(), "the verifier of the change of layout")?;
                let prize = self.prize(t, next);
                let written = (**next != *self.layout()).then(|| Box::new(self.layout().clone()));
                let held = Held { by: (**next).clone(), bounty: self.bounty - prize, written, ..self.clone() };
                After { held, state: None, gains: vec![(NATIVE, -(prize as i128))], needs: vec![] }
            }
        };
        after.held.fits(t).map(|()| after)
    }

    /// Whether `next` may come in force for a prize: it takes fewer steps than the verifier in force, and one message, as the one does that the root is
    /// written for.
    fn betters(&self, t: &Terms, next: &Impl, by: &Translation) -> Result<(), String> {
        if t.reward == 0 {
            return Err("terms with no reward for a verifier of fewer steps".into());
        }
        if self.layout().rounds != 0 || next.rounds != 0 {
            return Err("an improvement is of one verifier of one message to another".into());
        }
        if steps(&next.code) >= steps(&self.by.code) || steps_beside(next) > steps_beside(&self.by) {
            return Err("the verifier does not take fewer steps".into());
        }
        runs(next.has_room(), "the verifier")?;
        runs(by.there.has_room(), "the translator")
    }

    /// Whether the verifier that the root is written for takes the step `m` to `root` in the context `ctx`. Other moves have none to take.
    pub fn takes(&self, m: &Move, root: Cell, ctx: Cell) -> Result<(), String> {
        let Move::Step { inn, out, proof, .. } = m else { return Ok(()) };
        if self.layout().rounds == 0 && hidden::marked(proof) {
            return hidden::verify(self, m, root, ctx);
        }
        let roots = [self.root, root];
        let st = Statement { roots, ctx, inn, out, seed: dig(&ctx, roots, inn.len(), inn, out) };
        taken(self.layout().accepts(&Production, &st, proof), "the verifier in force")
    }
}

/// **A step of one verifier as a step of another**, by the programs of an improvement that anybody has: `m`, which `was` takes from `state` in the context
/// `ctx`, as the move that `is` takes from the state in its layout, which is also returned. `sign` gives the signature of the key at a port over the new digest,
/// of each holder who signed the old one.
pub fn translated(
    t: &Terms, way: &Way, [was, is]: [&Impl; 2], state: &[Cell], m: &Move, ctx: Cell, sign: &dyn Fn(usize, &Cell) -> Option<[Cell; 2]>,
) -> Result<(Vec<Cell>, Move), String> {
    let Move::Step { inn, out, swept, to, stewards, proof, holders } = m else { return Err("only a step has a proof".into()) };
    let post = match to {
        Lands::State(s) => root(&Production, &was.com, s).map_err(over)?,
        Lands::Root(r) => *r,
    };
    let st = Statement { roots: [root(&Production, &was.com, state).map_err(over)?, post], ctx, inn, out, seed: Cell::ZERO };
    let message = proof.first().map_or(&[][..], Vec::as_slice);
    let (here, landed) = (way.state(&Production, state).map_err(over)?, way.landed(&Production, state, &st, message).map_err(over)?);
    let of = |s: &[Cell]| root(&Production, &is.com, s).map_err(over);
    let roots = [of(&here)?, of(&landed)?];
    let digest = dig(&ctx, roots, t.identity.ports.len(), inn, out);
    let mut given = vec![Cell::ZERO; 2 * t.identity.ports.len()];
    for (i, _) in t.keyed() {
        if let Some(s) = sign(i, &digest) {
            given[2 * i..2 * i + 2].copy_from_slice(&s);
        }
    }
    let proof = vec![way.message(&Production, state, &st, &given, message).map_err(over)?];
    let to = match to {
        Lands::State(_) => Lands::State(landed),
        Lands::Root(_) => Lands::Root(roots[1]),
    };
    Ok((here, Move::Step { inn: inn.clone(), out: out.clone(), swept: swept.clone(), to, stewards: stewards.clone(), proof, holders: holders.clone() }))
}

/// A leg of such an account. `state` is what the root before it opens to: in an opened account every leg has it, and in a committed one an improvement alone.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AgileLeg {
    pub terms: Terms,
    pub before: Held,
    pub state: Option<Vec<Cell>>,
    pub action: Move,
}

impl AgileLeg {
    /// Whether the leg `st` of an account with these terms is this move; `signed` is what a holder signs of it, and `name` how the ledger names a digest.
    pub fn check(&self, statements: Option<&mut Statements>, name: &dyn Fn(&Digest) -> Digest, st: &LegStatement, signed: &Digest) -> Result<(), String> {
        let mut statements = statements;
        if matches!(self.action, Move::Defer { .. })
            && let Some(s) = statements.as_deref_mut()
            && let Some(policy) = &mut s.sealed
        {
            if !policy.consume(self, st) {
                return Err("a sealed deferral is required".into());
            }
            // This single-use delivery cannot be deferred to a second pass.
            return crate::checked::here(|| self.check_opened(Some(s), name, st, signed));
        }
        self.check_opened(statements, name, st, signed)
    }

    fn check_opened(&self, statements: Option<&mut Statements>, name: &dyn Fn(&Digest) -> Digest, st: &LegStatement, signed: &Digest) -> Result<(), String> {
        if name(&self.before.commitment()) != st.before {
            return Err("not the account as it is now".into());
        }
        let After { held, gains, needs, .. } = self.before.after(&self.terms, self.state.as_deref(), &self.action)?;
        if name(&held.commitment()) != st.after {
            return Err("the account after it is another".into());
        }
        let moved = |a: u64| st.deltas.iter().filter(|d| d.asset == a).map(|d| d.delta as i128).sum::<i128>();
        let gained = |a: u64| gains.iter().filter(|g| g.0 == a).map(|g| g.1).sum::<i128>();
        if st.deltas.iter().map(|d| d.asset).chain(gains.iter().map(|g| g.0)).any(|a| moved(a) != gained(a)) {
            return Err("the leg does not move what the account does".into());
        }
        self.before.takes(&self.action, held.root, context(signed))?;
        let holders = self.action.holders();
        for (place, key) in needs {
            let ok = holders.iter().any(|(p, s)| *p == place && signed_by(&key.to_be_bytes(), signed, s));
            ok.then_some(()).ok_or_else(|| match self.terms.store {
                Store::Opened => format!("the signature of the holder of the key at port {place}"),
                Store::Committed => format!("the signature of steward {place}"),
            })?;
        }
        let (Move::Replace { next, admits, .. } | Move::Improve { next, admits, .. } | Move::Defer { next, admits, .. }) = &self.action else { return Ok(()) };
        let s = statements.ok_or("no statements about verifiers")?;
        if s.digest() != self.terms.statements {
            return Err("other statements than the account's terms name".into());
        }
        if let Move::Improve { to, .. } | Move::Defer { to, .. } = &self.action {
            pays_finder(&to.salt, to.payout, st, &to.finder, self.before.prize(&self.terms, next))?;
        }
        if s.sealed.is_some() && matches!(self.action, Move::Defer { .. }) && admits.starts_with(b"SLBC") {
            return escrow::verify(self);
        }
        s.admits(&self.terms.identity, next, admits)?;
        match &self.action {
            Move::Replace { by, carries, .. } => s.carries(by, self.before.layout(), next, carries),
            Move::Improve { by, same, to, .. } => s.equivalent(&self.terms.identity, self.before.layout(), next, by, &to.finder, same),
            Move::Defer { by, moves, same, carries, to, .. } => {
                s.equivalent(&self.terms.identity, self.before.layout(), next, by, &to.finder, same)?;
                s.carries(moves, self.before.layout(), next, carries)
            }
            _ => Ok(()),
        }
    }
}

/// How an account began: its first verifier, the state it started from and the certificate that this verifier is admitted for the identity.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct First {
    pub terms: Terms,
    pub by: Impl,
    pub state: Vec<Cell>,
    pub admits: Vec<u8>,
}

impl First {
    /// The account as it begins. An error if its commitment is not the one in the terms, or if a port says that something is there already.
    pub fn held(&self) -> Result<Held, String> {
        let held = Held::first(&self.terms, self.by.clone(), &self.state)?;
        if held.commitment() != self.terms.first { Err("not how the terms say that the account began".into()) } else { Ok(held) }
    }

    pub fn check(&self, s: &mut Statements) -> Result<(), String> {
        self.held()?;
        if s.digest() != self.terms.statements {
            return Err("terms with other statements than this receiver has".into());
        }
        s.admits(&self.terms.identity, &self.by, &self.admits)
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Vec::new();
        self.terms.write(&mut w);
        write_impl(&mut w, &self.by);
        write_words(&mut w, &self.state);
        write_blob(&mut w, &self.admits);
        w
    }

    pub fn from_bytes(mut b: &[u8]) -> Option<Self> {
        let r = &mut b;
        let f = First { terms: Terms::read(r)?, by: read_impl(r)?, state: read_words(r)?, admits: read_blob(r)? };
        r.is_empty().then_some(f)
    }
}

fn write_blob(w: &mut Vec<u8>, b: &[u8]) {
    w.extend((b.len() as u32).to_le_bytes());
    w.extend(b);
}

fn read_blob(r: &mut &[u8]) -> Option<Vec<u8>> {
    let n = u32::from_le_bytes(take(r)?) as usize;
    let (b, rest) = r.split_at_checked(n)?;
    *r = rest;
    Some(b.to_vec())
}

fn write_counts(w: &mut Vec<u8>, l: &[u64]) {
    w.extend((l.len() as u16).to_le_bytes());
    l.iter().for_each(|n| w.extend(n.to_le_bytes()));
}

fn read_counts(r: &mut &[u8]) -> Option<Vec<u64>> {
    many(r, number)
}

impl Held {
    /// All but the verifier.
    fn write_open(&self, w: &mut Vec<u8>) {
        w.extend(self.root.to_be_bytes());
        w.extend(self.bounty.to_le_bytes());
        write_counts(w, &self.inbox);
        write_words(w, &self.stewards);
    }

    pub fn write(&self, w: &mut Vec<u8>) {
        write_impl(w, &self.by);
        self.write_open(w);
        w.push(self.written.is_some() as u8);
        if let Some(i) = &self.written {
            write_impl(w, i);
        }
    }

    pub fn read(r: &mut &[u8]) -> Option<Self> {
        Some(Held { by: read_impl(r)?, root: Cell::from_be_bytes(&take(r)?), bounty: number(r)?, inbox: read_counts(r)?, stewards: read_words(r)?, written: match take::<1>(r)?[0] {
            0 => None,
            1 => Some(Box::new(read_impl(r)?)),
            _ => return None,
        } })
    }
}

impl Lands {
    fn write(&self, w: &mut Vec<u8>) {
        match self {
            Lands::State(s) => {
                w.push(0);
                write_words(w, s);
            }
            Lands::Root(r) => {
                w.push(1);
                w.extend(r.to_be_bytes());
            }
        }
    }

    fn read(r: &mut &[u8]) -> Option<Self> {
        Some(match take::<1>(r)?[0] {
            0 => Lands::State(read_words(r)?),
            1 => Lands::Root(Cell::from_be_bytes(&take(r)?)),
            _ => return None,
        })
    }
}

/// A state that a leg may have.
pub fn write_shown(w: &mut Vec<u8>, s: Option<&[Cell]>) {
    w.push(s.is_some() as u8);
    if let Some(s) = s {
        write_words(w, s);
    }
}

pub fn read_shown(r: &mut &[u8]) -> Option<Option<Vec<Cell>>> {
    match take::<1>(r)?[0] {
        0 => Some(None),
        1 => read_words(r).map(Some),
        _ => None,
    }
}

impl Payee {
    fn write(&self, w: &mut Vec<u8>) {
        w.extend(self.finder);
        self.salt.iter().for_each(|n| w.extend(n.to_le_bytes()));
        match &self.payout {
            KernelPayout::Above => w.push(0),
            KernelPayout::Here(k) => {
                w.push(1);
                k.iter().for_each(|n| w.extend(n.to_le_bytes()));
            }
        }
    }

    fn read(r: &mut &[u8]) -> Option<Self> {
        let root = |r: &mut &[u8]| Some([number(r)?, number(r)?, number(r)?, number(r)?]);
        let (finder, salt) = (take(r)?, root(r)?);
        let payout = match take::<1>(r)?[0] {
            0 => KernelPayout::Above,
            1 => KernelPayout::Here(root(r)?),
            _ => return None,
        };
        Some(Payee { finder, salt, payout })
    }
}

impl Move {
    /// The improvement as `payee` is paid for it. Its certificate has to be of the same finder.
    pub fn paying(mut self, payee: Payee) -> Self {
        if let Move::Improve { to, .. } | Move::Defer { to, .. } = &mut self {
            *to = payee;
        }
        self
    }

    pub fn write(&self, w: &mut Vec<u8>) {
        let signed = |w: &mut Vec<u8>, l: &[Holder]| {
            w.extend((l.len() as u16).to_le_bytes());
            for (port, s) in l {
                w.extend(port.to_le_bytes());
                w.extend(s);
            }
        };
        let told = |w: &mut Vec<u8>, l: &[Vec<Cell>]| {
            w.extend((l.len() as u16).to_le_bytes());
            l.iter().for_each(|m| write_words(w, m));
        };
        match self {
            Move::Fund { bounty } => {
                w.push(0);
                w.extend(bounty.to_le_bytes());
            }
            Move::Step { inn, out, swept, to, stewards, proof, holders } => {
                w.push(1);
                write_words(w, inn);
                write_words(w, out);
                write_counts(w, swept);
                to.write(w);
                write_words(w, stewards);
                told(w, proof);
                signed(w, holders);
            }
            Move::Replace { next, by, to, proof, admits, carries, holders } => {
                w.push(2);
                write_impl(w, next);
                write_mig(w, by);
                to.write(w);
                told(w, proof);
                write_blob(w, admits);
                write_blob(w, carries);
                signed(w, holders);
            }
            Move::Improve { next, by, admits, same, to } => {
                w.push(3);
                write_impl(w, next);
                write_translation(w, by);
                write_blob(w, admits);
                write_blob(w, same);
                to.write(w);
            }
            Move::Deposit { amounts } => {
                w.push(4);
                write_counts(w, amounts);
            }
            Move::Defer { next, by, moves, admits, same, carries, to } => {
                w.push(5);
                write_impl(w, next);
                write_translation(w, by);
                write_mig(w, moves);
                [admits, same, carries].into_iter().for_each(|b| write_blob(w, b));
                to.write(w);
            }
        }
    }

    pub fn read(r: &mut &[u8]) -> Option<Self> {
        let signed = |r: &mut &[u8]| many(r, |r| Some((u16::from_le_bytes(take(r)?), take(r)?)));
        Some(match take::<1>(r)?[0] {
            0 => Move::Fund { bounty: number(r)? },
            1 => Move::Step {
                inn: read_words(r)?,
                out: read_words(r)?,
                swept: read_counts(r)?,
                to: Lands::read(r)?,
                stewards: read_words(r)?,
                proof: many(r, read_words)?,
                holders: signed(r)?,
            },
            2 => Move::Replace {
                next: Box::new(read_impl(r)?),
                by: read_mig(r)?,
                to: Lands::read(r)?,
                proof: many(r, read_words)?,
                admits: read_blob(r)?,
                carries: read_blob(r)?,
                holders: signed(r)?,
            },
            3 => Move::Improve { next: Box::new(read_impl(r)?), by: Box::new(read_translation(r)?), admits: read_blob(r)?, same: read_blob(r)?, to: Payee::read(r)? },
            4 => Move::Deposit { amounts: read_counts(r)? },
            5 => Move::Defer {
                next: Box::new(read_impl(r)?),
                by: Box::new(read_translation(r)?),
                moves: read_mig(r)?,
                admits: read_blob(r)?,
                same: read_blob(r)?,
                carries: read_blob(r)?,
                to: Payee::read(r)?,
            },
            _ => return None,
        })
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Vec::new();
        self.write(&mut w);
        w
    }

    pub fn from_bytes(mut b: &[u8]) -> Option<Self> {
        Move::read(&mut b).filter(|_| b.is_empty())
    }

    fn holders(&self) -> &[Holder] {
        match self {
            Move::Fund { .. } | Move::Improve { .. } | Move::Defer { .. } | Move::Deposit { .. } => &[],
            Move::Step { holders, .. } | Move::Replace { holders, .. } => holders,
        }
    }

    /// The move with these signatures of the ledger's leg, if it is one that has any.
    pub fn signed(mut self, by: Vec<Holder>) -> Self {
        if let Move::Step { holders, .. } | Move::Replace { holders, .. } = &mut self {
            *holders = by;
        }
        self
    }

    /// The move as an account of `t` has it, whose stewards are `stewards`: with the root in place of the state if the account is committed. `by` is the
    /// verifier whose layout the state is in.
    pub fn stored(mut self, t: &Terms, by: &Impl, stewards: &[Cell]) -> Result<Self, String> {
        if let Move::Step { stewards: after, .. } = &mut self {
            *after = stewards.to_vec();
        }
        if let (Store::Committed, Move::Step { to, .. } | Move::Replace { to, .. }) = (t.store, &mut self) {
            if let Lands::State(s) = &*to {
                *to = Lands::Root(root(&Production, &by.com, s).map_err(over)?);
            }
        }
        Ok(self)
    }

    /// The step with `amounts` of what comes in taken out of the inbox.
    pub fn sweeping(mut self, amounts: Vec<u64>) -> Self {
        if let Move::Step { swept, .. } = &mut self {
            *swept = amounts;
        }
        self
    }
}

impl AgileLeg {
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Vec::new();
        self.terms.write(&mut w);
        self.before.write(&mut w);
        write_shown(&mut w, self.state.as_deref());
        self.action.write(&mut w);
        w
    }

    pub fn from_bytes(mut b: &[u8]) -> Option<Self> {
        let r = &mut b;
        let l = AgileLeg { terms: Terms::read(r)?, before: Held::read(r)?, state: read_shown(r)?, action: Move::read(r)? };
        r.is_empty().then_some(l)
    }
}

/* ------------------------------------------ certificates ------------------------------------------ */

/// The constants that the three statements are made of.
struct Formers {
    names: AgileNames,
    goals: GoalNames,
    admits: u64,
    migrates: u64,
    pareto: u64,
}

/// The three statements as a receiver holds them, and the certificates it has checked.
pub struct Statements {
    env: HolographicEnv,
    of: Formers,
    digest: Digest,
    /// Of a statement and the bytes of a certificate of it.
    checked: BTreeSet<Digest>,
    sealed: Option<sealed::Policy>,
}

impl Statements {
    /// Of the `ZLFACE` texts of `AdmitsVerifier`, `Migrates` and `ParetoEquiv` and the `ZLNAMES` text of all.
    pub fn new(admits: &str, migrates: &str, pareto: &str, names: &str) -> Result<Self, String> {
        let face = |text: &str, of: &str| -> Result<(ZkLeanFace, HolographicEnv), String> {
            let f = ZkLeanFace::parse(text).map_err(|e| format!("{e:?}"))?;
            if id_of(names, &format!("PanZk.ZkLean.AgileVerifier.{of}")) != Some(f.head) {
                return Err(format!("the head of an interface is not {of}"));
            }
            let env = f.genesis_env("agile", &BTreeSet::new()).map_err(|e| format!("{e:?}"))?;
            Ok((f, env))
        };
        let ((a, env), (m, of_m), (p, of_p)) = (face(admits, "AdmitsVerifier")?, face(migrates, "Migrates")?, face(pareto, "ParetoEquiv")?);
        if env.env_root != of_m.env_root || env.env_root != of_p.env_root {
            return Err("the statements are not of one environment".into());
        }
        let texts = [admits, migrates, pareto, names].map(str::as_bytes);
        let digest = digest50(b"solana-squared.agile.statements/v1", &[&env.env_root, texts[0], texts[1], texts[2], texts[3]]);
        let (names, goals) = (AgileNames::parse(names).map_err(|e| e.to_string())?, GoalNames::parse(names)?);
        Ok(Statements { env, of: Formers { names, goals, admits: a.head, migrates: m.head, pareto: p.head }, digest, checked: BTreeSet::new(), sealed: None })
    }

    /// Those that `scripts/emit-all panzk/zklean-agile` leaves in `dir`.
    pub fn read(dir: &Path) -> Result<Self, String> {
        let face = |of: &str| read(dir, &format!("zklean_agile{of}.zlface"));
        Self::new(&face("")?, &face("_migrates")?, &face("_pareto")?, &read(dir, "zklean_agile.zlnames")?)
    }

    pub fn digest(&self) -> Digest {
        self.digest
    }

    pub fn env(&self) -> &HolographicEnv {
        &self.env
    }

    fn shown(&mut self, goal: &CodeTerm, cert: &[u8], what: &str) -> Result<(), String> {
        let goal = term_hash(goal, &BTreeSet::new());
        let this = digest50(b"solana-squared.agile.checked/v1", &[&goal, cert]);
        if !self.checked.contains(&this)
            && check_certificate(&self.env.env_root, &goal, cert, true, FLOOR_PROFILE).map_err(|e| format!("{what}: the certificate is no proof of this statement ({e:?})"))?
        {
            self.checked.insert(this);
        }
        Ok(())
    }

    /// Whether `cert` proves `AdmitsVerifier` of the verifier `i` for `id`.
    pub fn admits(&mut self, id: &Identity, i: &Impl, cert: &[u8]) -> Result<(), String> {
        let goal = self.of.admits(id, i)?;
        self.shown(&goal, cert, "AdmitsVerifier")
    }

    /// Whether `cert` proves `Migrates` of `m` from the layout of `a` to that of `b`.
    pub fn carries(&mut self, m: &Mig, a: &Impl, b: &Impl, cert: &[u8]) -> Result<(), String> {
        let goal = self.of.migrates(m, a, b)?;
        self.shown(&goal, cert, "Migrates")
    }

    /// Whether `cert` is `finder`'s proof of `ParetoEquiv` of the verifiers `a` and `b` of one message at the ports of `id`, by the programs `by`. The statement does not name
    /// the rounds of a verifier: that there are none is the caller's to see.
    pub fn equivalent(&mut self, id: &Identity, a: &Impl, b: &Impl, by: &Translation, finder: &[u8; 32], cert: &[u8]) -> Result<(), String> {
        let goal = self.of.goals.named(self.of.pareto(id, a, b, by)?, finder);
        self.shown(&goal, cert, "ParetoEquiv")
    }
}

/// `head` at `args`.
fn applied(head: u64, args: Vec<CodeTerm>) -> CodeTerm {
    args.into_iter().fold(CodeTerm::Const(head, vec![]), |f, a| CodeTerm::App(Box::new(f), Box::new(a)))
}

impl Formers {
    fn admits(&self, id: &Identity, i: &Impl) -> Result<CodeTerm, String> {
        written(id.ports.iter().map(|p| p.0).chain([id.exit, i.rounds]).all(small) && lbls_written(&id.permitted) && writable(i))?;
        let n = &self.names;
        Ok(applied(self.admits, vec![
            n.encode_ports(&id.ports), n.encode_nat(id.exit), n.encode_lbls(&id.permitted), n.encode_code(&i.code), n.encode_tms(&i.vk), n.encode_nat(i.rounds),
            n.encode_bits(&i.bound), n.encode_tm(&i.com), n.encode_tms(&i.view), n.encode_fm(&i.inv), n.encode_lbls(&i.labels),
        ]))
    }

    fn migrates(&self, m: &Mig, a: &Impl, b: &Impl) -> Result<CodeTerm, String> {
        written(small(m.rounds) && code_written(&m.code) && m.vk.iter().all(tm_written) && writable(a) && writable(b))?;
        let n = &self.names;
        Ok(applied(self.migrates, vec![
            n.encode_code(&m.code), n.encode_tms(&m.vk), n.encode_nat(m.rounds), n.encode_bits(&m.bound), n.encode_tm(&a.com), n.encode_tms(&a.view),
            n.encode_fm(&a.inv), n.encode_tm(&b.com), n.encode_tms(&b.view), n.encode_fm(&b.inv),
        ]))
    }

    fn pareto(&self, id: &Identity, a: &Impl, b: &Impl, by: &Translation) -> Result<CodeTerm, String> {
        let programs = [&by.there, &by.back].into_iter().flat_map(|w| [&w.to, &w.nxt, &w.wit]);
        written(id.ports.iter().map(|p| p.0).all(small) && writable(a) && writable(b) && programs.clone().flatten().all(tm_written))?;
        let n = &self.names;
        let mut args = vec![n.encode_ports(&id.ports)];
        for i in [a, b] {
            args.extend([n.encode_code(&i.code), n.encode_tms(&i.vk), n.encode_tm(&i.com), n.encode_tms(&i.view), n.encode_fm(&i.inv)]);
        }
        args.extend(programs.map(|l| n.encode_tms(l)));
        Ok(applied(self.pareto, args))
    }
}

/// A kernel term writes these numbers in unary, up to a bound.
fn small(n: u64) -> bool {
    n <= crate::agile_verifier::MAX_NUMERAL
}

fn written(ok: bool) -> Result<(), String> {
    if ok { Ok(()) } else { Err("a program with a number that no statement has".into()) }
}

fn tm_written(t: &Tm) -> bool {
    match t {
        Tm::Lit(_) => true,
        Tm::Reg(n) | Tm::Ext(n) => small(*n),
        Tm::Rd(a, b) | Tm::Hash(a, b) | Tm::Add(a, b) | Tm::Mul(a, b) | Tm::Op(_, a, b) => tm_written(a) && tm_written(b),
        Tm::Sig(a, b, c, d) => [a, b, c, d].iter().all(|t| tm_written(t)),
    }
}

fn fm_written(f: &Fm) -> bool {
    match f {
        Fm::Tt => true,
        Fm::Eq(a, b) => tm_written(a) && tm_written(b),
        Fm::And(f, g) | Fm::Or(f, g) => fm_written(f) && fm_written(g),
    }
}

fn code_written(c: &Code) -> bool {
    match c {
        Code::Set(t) => tm_written(t),
        Code::Assert(f) => fm_written(f),
        Code::Seq(c, d) => code_written(c) && code_written(d),
        Code::Loop(_, c) => code_written(c),
    }
}

fn lbls_written(l: &Lbls) -> bool {
    l.iter().all(|(k, c)| small(*k) && code_written(c))
}

/// Whether every register and label that a verifier names can be written.
pub fn writable(i: &Impl) -> bool {
    code_written(&i.code) && i.vk.iter().chain(&i.view).chain([&i.com]).all(tm_written) && fm_written(&i.inv) && lbls_written(&i.labels)
}

mod escrow;
mod family;
mod hidden;
pub use hidden::{PrivateStep, PrivateWallet};
mod offers;
mod probe;
mod sealed;
pub use sealed::{LockedDeferral, OpenedDeferral};
#[cfg(test)]
mod tests;

pub use family::{Backdoor, Wallet, backdoors, chain, chain_to_tree, defer, fold, improve, locked, stay, to_chain, to_tree, tree, tree_to_chain, wallet};
pub use offers::{Offer, Offers};
pub use probe::{Obligation, improvement, obligations};

/// The signature that a holder gives over the 32 bytes of `m`, as the two words that a verifier reads.
pub fn sign_words(by: &SigningKey, m: &Cell) -> [Cell; 2] {
    let s = by.sign(&m.to_be_bytes()).to_bytes();
    [0, 32].map(|i| Cell::from_be_bytes(s[i..i + 32].try_into().expect("32 bytes")))
}
