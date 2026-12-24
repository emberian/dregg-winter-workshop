// SPDX-License-Identifier: AGPL-3.0-or-later
//! Accounts whose verifier can be replaced, and whose identity cannot (Lean `PanZk.ZkLean.AgileVerifier`, `AgileVerifierChain`).
//!
//! The key of such an account is its [`Terms`]: the ports, the way out and the assumptions it permits ([`Identity`]), and which assets its ports are. No
//! program, layout or proof system is in it. Its commitment is of a [`Held`]: the verifier in force, the root of the state in that verifier's layout, and a
//! bounty. A leg is one [`Move`]:
//!
//! * [`Move::Step`]: the verifier in force takes a proof from the root held to a new one;
//! * [`Move::Replace`]: another verifier is put in force, on a `.zolean` proof of `AdmitsVerifier` for this identity, one of `Migrates` for the verifier of
//!   the change of layout, and a proof that this verifier takes, from the root in the old layout to the one in the new;
//! * [`Move::Fund`]: anybody adds to the bounty.
//!
//! What follows for any run of these is Lean `genealogy_chain_sound` and `asset_conserved`.
//!
//! **What the ledger adds.** Two things that the statement does not have:
//!
//! * What the context of a step is (Lean `dig`). It is the digest of the ledger's leg ([`context`]): the account and its count, the slot, and the transaction
//!   with everybody that it pays. So the signature that a verifier asks for is for these recipients, and good once.
//! * The root of a step opens to *some* state within the floor. A stranger who pays in could keep that state to himself, and the holder could never make
//!   another step. So a move has the state that its root opens to, and it is public.
//!
//! **What an admission does not say.** That a proof of the way out is easy to find: it says that there is one. So the holders of an account's keys sign a
//! replacement, unless the terms offer a reward ([`Terms::reward`]). Then anybody may put a verifier of fewer [`steps`] in force, and is paid for them.

use std::collections::BTreeSet;
use std::path::Path;

use ed25519_dalek::{Signer as _, SigningKey};

use super::operator::signed_by;
use super::self_upgrade::read;
use super::{Digest, LegStatement, NATIVE};
use crate::agile_verifier::{AgileNames, Bits, Cell, Code, Fm, Identity, Impl, Interp, Lbls, Mig, Overflow, Production, SIGNATURE_STEPS, Statement, Tapes, Tm, Verdict};
use crate::agile_verifier::{Machine, look, root};
use crate::bushel_host::digest50;
use crate::floor_checker::{CodeTerm, FLOOR_PROFILE, ZkLeanFace};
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

/// What an account of this kind is, for good.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Terms {
    pub identity: Identity,
    /// What each port of kind [`ASSET`] is of, in the order of the ports.
    pub assets: Vec<u64>,
    /// Lamports for each step fewer that a verifier takes. With none, the holders of the keys sign every replacement.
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
    pub fn new(identity: Identity, assets: Vec<u64>, reward: u64, statements: Digest, first: Digest, number: u64) -> Option<Self> {
        let n = identity.ports.iter().filter(|p| p.0 == ASSET).count();
        let apart = assets.iter().collect::<BTreeSet<_>>().len() == assets.len();
        (n == assets.len() && apart).then_some(Terms { identity, assets, reward, statements, first, number })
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
        w.extend(self.reward.to_le_bytes());
        w.extend(self.statements);
        w.extend(self.first);
        w.extend(self.number.to_le_bytes());
    }

    pub fn read(r: &mut &[u8]) -> Option<Self> {
        let ports = many(r, |r| Some((number(r)?, read_bits(r)?)))?;
        let exit = number(r)?;
        let (permitted, assets) = (read_lbls(r)?, many(r, number)?);
        let (reward, statements, first, no) = (number(r)?, take(r)?, take(r)?, number(r)?);
        Terms::new(Identity { ports, exit, permitted }, assets, reward, statements, first, no)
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
    1 + match c {
        Code::Set(t) => tm_steps(t),
        Code::Assert(f) => fm_steps(f),
        Code::Seq(c, d) => code_steps(c).saturating_add(code_steps(d)),
        Code::Loop(n, c) => {
            let n = n.value().ok().and_then(|n| n.as_u64()).map_or(u128::MAX, u128::from);
            n.saturating_mul(code_steps(c))
        }
    }
}

/// The most steps of the machine that a run of this program takes, whatever is on the tapes. The machine counts the same nodes and leaves out what a
/// decided formula does not need.
pub fn steps(code: &Code) -> u128 {
    code_steps(code)
}

/* ------------------------------------------ the account ------------------------------------------ */

/// What the commitment is of.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Held {
    pub by: Impl,
    pub root: Cell,
    pub bounty: u64,
}

/// A signature of the holder of the key at a port over the ledger's leg.
pub type Holder = (u16, [u8; 64]);

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Move {
    Fund { bounty: u64 },
    Step { inn: Vec<Cell>, out: Vec<Cell>, state: Vec<Cell>, proof: Vec<Vec<Cell>> },
    Replace { next: Box<Impl>, by: Mig, state: Vec<Cell>, proof: Vec<Vec<Cell>>, admits: Vec<u8>, carries: Vec<u8>, holders: Vec<Holder> },
}

/// The account after a move, what it gains of each asset, and the holders whose signatures the ledger asks for. A step's are its verifier's to ask for.
pub struct After {
    pub held: Held,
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
    let h = |a: &Cell, b: &Cell| Production.h(a, b);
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

impl Held {
    pub fn commitment(&self) -> Digest {
        digest50(b"solana-squared.agile/v1", &[&impl_digest(&self.by), &self.root.to_be_bytes(), &self.bounty.to_le_bytes()])
    }

    /// The prize for `next` in place of the verifier in force.
    pub fn prize(&self, t: &Terms, next: &Impl) -> u64 {
        let saved = steps(&self.by.code).saturating_sub(steps(&next.code));
        (t.reward as u128).saturating_mul(saved).min(self.bounty as u128) as u64
    }

    /// The account after `m`, where `state` is what the root held opens to. Whether a verifier takes the step is [`Self::takes`]. Signatures and certificates
    /// are not looked at.
    pub fn after(&self, t: &Terms, state: &[Cell], m: &Move) -> Result<After, String> {
        if root(&Production, &self.by.com, state).map_err(over)? != self.root {
            return Err("not the state that the root opens to".into());
        }
        let ports = t.identity.ports.len();
        let all = |held: &[Cell]| t.keyed().map(|(i, _)| (i as u16, held[i])).collect::<Vec<_>>();
        match m {
            Move::Fund { bounty } => {
                let bounty_ = self.bounty.checked_add(*bounty).ok_or("more lamports than there are")?;
                Ok(After { held: Held { bounty: bounty_, ..self.clone() }, gains: vec![(NATIVE, *bounty as i128)], needs: vec![] })
            }
            Move::Step { inn, out, state: next, .. } => {
                if inn.len() != ports || out.len() != ports {
                    return Err("not an amount for each port".into());
                }
                let roots = [self.root, root(&Production, &self.by.com, next).map_err(over)?];
                keeps(&self.by, next)?;
                let amount = |c: &Cell| c.as_u64().map(i128::from).ok_or("more of an asset than there is");
                let gains = t.assets().map(|(i, a)| Ok((a, amount(&inn[i])? - amount(&out[i])?))).collect::<Result<Vec<_>, String>>()?;
                Ok(After { held: Held { root: roots[1], ..self.clone() }, gains, needs: vec![] })
            }
            Move::Replace { next, by, state: moved, proof, .. } => {
                let roots = [self.root, root(&Production, &next.com, moved).map_err(over)?];
                keeps(next, moved)?;
                taken(by.accepts(&Production, roots, dig(&Cell::ZERO, roots, 0, &[], &[]), proof), "the verifier of the change of layout")?;
                let (cheaper, prize) = (steps(&next.code) < steps(&self.by.code), self.prize(t, next));
                let needs = if t.reward > 0 && cheaper { vec![] } else { all(&readings(t, &self.by, state)?) };
                Ok(After { held: Held { by: (**next).clone(), root: roots[1], bounty: self.bounty - prize }, gains: vec![(NATIVE, -(prize as i128))], needs })
            }
        }
    }
}

impl Held {
    /// Whether the verifier in force takes the step `m` to `root` in the context `ctx`. Other moves have none to take.
    pub fn takes(&self, m: &Move, root: Cell, ctx: Cell) -> Result<(), String> {
        let Move::Step { inn, out, proof, .. } = m else { return Ok(()) };
        let roots = [self.root, root];
        let st = Statement { roots, ctx, inn, out, seed: dig(&ctx, roots, inn.len(), inn, out) };
        taken(self.by.accepts(&Production, &st, proof), "the verifier in force")
    }
}

/// A leg of such an account. `state` is what the root before it opens to.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AgileLeg {
    pub terms: Terms,
    pub before: Held,
    pub state: Vec<Cell>,
    pub action: Move,
}

impl AgileLeg {
    /// Whether the leg `st` of an account with these terms is this move; `signed` is what a holder signs of it, and `name` how the ledger names a digest.
    pub fn check(&self, statements: Option<&mut Statements>, name: &dyn Fn(&Digest) -> Digest, st: &LegStatement, signed: &Digest) -> Result<(), String> {
        if name(&self.before.commitment()) != st.before {
            return Err("not the account as it is now".into());
        }
        let After { held, gains, needs } = self.before.after(&self.terms, &self.state, &self.action)?;
        if name(&held.commitment()) != st.after {
            return Err("the account after it is another".into());
        }
        let moved = |a: u64| st.deltas.iter().filter(|d| d.asset == a).map(|d| d.delta as i128).sum::<i128>();
        let gained = |a: u64| gains.iter().filter(|g| g.0 == a).map(|g| g.1).sum::<i128>();
        if st.deltas.iter().map(|d| d.asset).chain(gains.iter().map(|g| g.0)).any(|a| moved(a) != gained(a)) {
            return Err("the leg does not move what the account does".into());
        }
        let holders: &[Holder] = match &self.action {
            Move::Fund { .. } | Move::Step { .. } => &[],
            Move::Replace { holders, .. } => holders,
        };
        self.before.takes(&self.action, held.root, context(signed))?;
        for (port, key) in needs {
            let ok = holders.iter().any(|(p, s)| *p == port && signed_by(&key.to_be_bytes(), signed, s));
            ok.then_some(()).ok_or_else(|| format!("the signature of the holder of the key at port {port}"))?;
        }
        if let Move::Replace { next, by, admits, carries, .. } = &self.action {
            let s = statements.ok_or("no statements about verifiers")?;
            if s.digest() != self.terms.statements {
                return Err("other statements than the account's terms name".into());
            }
            s.admits(&self.terms.identity, next, admits)?;
            s.carries(by, &self.before.by, next, carries)?;
        }
        Ok(())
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
        let held = Held { root: root(&Production, &self.by.com, &self.state).map_err(over)?, by: self.by.clone(), bounty: 0 };
        keeps(&held.by, &self.state)?;
        let l = readings(&self.terms, &held.by, &self.state)?;
        if self.terms.assets().any(|(i, _)| l[i] != Cell::ZERO) {
            return Err("an account that begins with something in it".into());
        }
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

impl Held {
    pub fn write(&self, w: &mut Vec<u8>) {
        write_impl(w, &self.by);
        w.extend(self.root.to_be_bytes());
        w.extend(self.bounty.to_le_bytes());
    }

    pub fn read(r: &mut &[u8]) -> Option<Self> {
        Some(Held { by: read_impl(r)?, root: Cell::from_be_bytes(&take(r)?), bounty: number(r)? })
    }
}

impl Move {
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
            Move::Step { inn, out, state, proof } => {
                w.push(1);
                [inn, out, state].into_iter().for_each(|l| write_words(w, l));
                told(w, proof);
            }
            Move::Replace { next, by, state, proof, admits, carries, holders } => {
                w.push(2);
                write_impl(w, next);
                write_mig(w, by);
                write_words(w, state);
                told(w, proof);
                write_blob(w, admits);
                write_blob(w, carries);
                signed(w, holders);
            }
        }
    }

    pub fn read(r: &mut &[u8]) -> Option<Self> {
        let signed = |r: &mut &[u8]| many(r, |r| Some((u16::from_le_bytes(take(r)?), take(r)?)));
        Some(match take::<1>(r)?[0] {
            0 => Move::Fund { bounty: number(r)? },
            1 => Move::Step { inn: read_words(r)?, out: read_words(r)?, state: read_words(r)?, proof: many(r, read_words)? },
            2 => Move::Replace {
                next: Box::new(read_impl(r)?),
                by: read_mig(r)?,
                state: read_words(r)?,
                proof: many(r, read_words)?,
                admits: read_blob(r)?,
                carries: read_blob(r)?,
                holders: signed(r)?,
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

    /// The state that the root after it opens to, if the root moves.
    pub fn leaves(&self) -> Option<&[Cell]> {
        match self {
            Move::Fund { .. } => None,
            Move::Step { state, .. } | Move::Replace { state, .. } => Some(state),
        }
    }
}

impl AgileLeg {
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Vec::new();
        self.terms.write(&mut w);
        self.before.write(&mut w);
        write_words(&mut w, &self.state);
        self.action.write(&mut w);
        w
    }

    pub fn from_bytes(mut b: &[u8]) -> Option<Self> {
        let r = &mut b;
        let l = AgileLeg { terms: Terms::read(r)?, before: Held::read(r)?, state: read_words(r)?, action: Move::read(r)? };
        r.is_empty().then_some(l)
    }
}

/* ------------------------------------------ certificates ------------------------------------------ */

/// The two statements as a receiver holds them, and the certificates it has checked.
pub struct Statements {
    env: HolographicEnv,
    names: AgileNames,
    admits: u64,
    migrates: u64,
    digest: Digest,
    /// Of a statement and the bytes of a certificate of it.
    checked: BTreeSet<Digest>,
}

impl Statements {
    /// Of the `ZLFACE` texts of `AdmitsVerifier` and `Migrates` and the `ZLNAMES` text of both.
    pub fn new(admits: &str, migrates: &str, names: &str) -> Result<Self, String> {
        let face = |text: &str, of: &str| -> Result<(ZkLeanFace, HolographicEnv), String> {
            let f = ZkLeanFace::parse(text).map_err(|e| format!("{e:?}"))?;
            if id_of(names, &format!("PanZk.ZkLean.AgileVerifier.{of}")) != Some(f.head) {
                return Err(format!("the head of an interface is not {of}"));
            }
            let env = f.genesis_env("agile", &BTreeSet::new()).map_err(|e| format!("{e:?}"))?;
            Ok((f, env))
        };
        let ((a, env), (m, other)) = (face(admits, "AdmitsVerifier")?, face(migrates, "Migrates")?);
        if env.env_root != other.env_root {
            return Err("the two statements are of two environments".into());
        }
        let digest = digest50(b"solana-squared.agile.statements/v1", &[&env.env_root, admits.as_bytes(), migrates.as_bytes(), names.as_bytes()]);
        let names = AgileNames::parse(names).map_err(|e| e.to_string())?;
        Ok(Statements { env, names, admits: a.head, migrates: m.head, digest, checked: BTreeSet::new() })
    }

    /// Those that `scripts/emit-all panzk/zklean-agile` leaves in `dir`.
    pub fn read(dir: &Path) -> Result<Self, String> {
        Self::new(&read(dir, "zklean_agile.zlface")?, &read(dir, "zklean_agile_migrates.zlface")?, &read(dir, "zklean_agile.zlnames")?)
    }

    pub fn digest(&self) -> Digest {
        self.digest
    }

    pub fn env(&self) -> &HolographicEnv {
        &self.env
    }

    fn shown(&mut self, head: u64, args: Vec<CodeTerm>, cert: &[u8], what: &str) -> Result<(), String> {
        let goal = args.into_iter().fold(CodeTerm::Const(head, vec![]), |f, a| CodeTerm::App(Box::new(f), Box::new(a)));
        let goal = term_hash(&goal, &BTreeSet::new());
        let this = digest50(b"solana-squared.agile.checked/v1", &[&goal, cert]);
        if !self.checked.contains(&this) {
            check_certificate(&self.env.env_root, &goal, cert, true, FLOOR_PROFILE).map_err(|e| format!("{what}: the certificate is no proof of this statement ({e:?})"))?;
            self.checked.insert(this);
        }
        Ok(())
    }

    /// Whether `cert` proves `AdmitsVerifier` of the verifier `i` for `id`.
    pub fn admits(&mut self, id: &Identity, i: &Impl, cert: &[u8]) -> Result<(), String> {
        small(i.rounds.max(id.exit).max(id.permitted.iter().map(|l| &l.0).chain(id.ports.iter().map(|p| &p.0)).chain(i.labels.iter().map(|l| &l.0)).copied().max().unwrap_or(0)))?;
        let n = &self.names;
        let args = vec![
            n.encode_ports(&id.ports), n.encode_nat(id.exit), n.encode_lbls(&id.permitted), n.encode_code(&i.code), n.encode_tms(&i.vk), n.encode_nat(i.rounds),
            n.encode_bits(&i.bound), n.encode_tm(&i.com), n.encode_tms(&i.view), n.encode_fm(&i.inv), n.encode_lbls(&i.labels),
        ];
        self.shown(self.admits, args, cert, "AdmitsVerifier")
    }

    /// Whether `cert` proves `Migrates` of `m` from the layout of `a` to that of `b`.
    pub fn carries(&mut self, m: &Mig, a: &Impl, b: &Impl, cert: &[u8]) -> Result<(), String> {
        small(m.rounds)?;
        let n = &self.names;
        let args = vec![
            n.encode_code(&m.code), n.encode_tms(&m.vk), n.encode_nat(m.rounds), n.encode_bits(&m.bound), n.encode_tm(&a.com), n.encode_tms(&a.view),
            n.encode_fm(&a.inv), n.encode_tm(&b.com), n.encode_tms(&b.view), n.encode_fm(&b.inv),
        ];
        self.shown(self.migrates, args, cert, "Migrates")
    }
}

/// A kernel term writes these numbers in unary, up to a bound.
fn small(n: u64) -> Result<(), String> {
    if n <= crate::agile_verifier::MAX_NUMERAL { Ok(()) } else { Err(format!("{n} is a number that no statement has")) }
}

/// Whether every register and label that a program names can be written.
pub fn writable(i: &Impl) -> bool {
    fn tm(t: &Tm) -> bool {
        match t {
            Tm::Lit(_) => true,
            Tm::Reg(n) | Tm::Ext(n) => small(*n).is_ok(),
            Tm::Rd(a, b) | Tm::Hash(a, b) | Tm::Add(a, b) | Tm::Mul(a, b) | Tm::Op(_, a, b) => tm(a) && tm(b),
            Tm::Sig(a, b, c, d) => [a, b, c, d].iter().all(|t| tm(t)),
        }
    }
    fn fm(f: &Fm) -> bool {
        match f {
            Fm::Tt => true,
            Fm::Eq(a, b) => tm(a) && tm(b),
            Fm::And(f, g) | Fm::Or(f, g) => fm(f) && fm(g),
        }
    }
    fn code(c: &Code) -> bool {
        match c {
            Code::Set(t) => tm(t),
            Code::Assert(f) => fm(f),
            Code::Seq(c, d) => code(c) && code(d),
            Code::Loop(_, c) => code(c),
        }
    }
    code(&i.code) && i.vk.iter().chain(&i.view).all(tm) && tm(&i.com) && fm(&i.inv) && i.labels.iter().all(|l| code(&l.1))
}

mod family;
mod offers;
mod probe;
#[cfg(test)]
mod tests;

pub use family::{Backdoor, Wallet, backdoors, chain, fold, stay, to_chain, to_tree, tree, wallet};
pub use offers::{Offer, Offers};
pub use probe::{Obligation, obligations};

/// The signature that a holder gives over the 32 bytes of `m`, as the two words that a verifier reads.
pub fn sign_words(by: &SigningKey, m: &Cell) -> [Cell; 2] {
    let s = by.sign(&m.to_be_bytes()).to_bytes();
    [0, 32].map(|i| Cell::from_be_bytes(s[i..i + 32].try_into().expect("32 bytes")))
}
