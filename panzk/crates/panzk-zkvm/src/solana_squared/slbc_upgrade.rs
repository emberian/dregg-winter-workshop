// SPDX-License-Identifier: AGPL-3.0-or-later
//! A kernel put in force because it keeps a floor for less, whatever else it does.
//!
//! A bounty of [`super::word_ratchet`] takes a circuit that does the same as the one before it. An account of this kind has an identity ([`Ident`]): a floor between its public words, and the requests
//! that every kernel in force must serve. A `.zolean` certificate of Lean `PanZk.ZkLean.SlbcUpgradeFloor.SlbcAdmits` shows both of a new kernel, with fewer rows than the one in force, and that every word
//! of it follows from the given ones. It names the finder ([`crate::named_goal`]).
//!
//! What the certificate says is of a list of gates. [`read`] takes the list from a circuit (`SLBC`) and its order (`SLRN`), writes both again from the list as Lean `SlbcUpgrade.circuit` does, and
//! refuses them if one byte differs. So the theorems of `PanZk.ZkLean.SlbcUpgrade` are about the circuit that is put in force: `keeps`, `serves`, `one_way`.
//!
//! Nobody's signature is asked for. The first kernel is its maker's choice, and no certificate is of it; what holds of every later one is `Line.admitted`.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use std::sync::OnceLock;
use std::time::Duration;

use dsig_binfield::BinDigest;
use dsig_slab::word_ops::ShiftOp;

use super::bounty::{KernelContract, KernelLeg, KernelMove, KernelTerms, pays_finder};
use super::bounty_hunter::{Circuit, Def, Form, Kind, Mul, Order, Row, run_ok};
use super::self_upgrade::read as text;
use super::{Digest, LegStatement, NATIVE};
use crate::bushel_host::digest50;
use crate::floor_checker::{CodeTerm, FLOOR_PROFILE, ZkLeanFace};
use crate::named_goal::{GoalNames, name_theorem};
use crate::vk_refine::zlnames;
use crate::vk_registry::check_certificate;
use crate::zolean::kept::sharded_cert;
use crate::zolean::{HolographicEnv, ZoleanWitness};
use crate::zolean_export::{HolographicExportEnv, LeanExportFile, ZoleanDerivationCompiler};
use crate::zolean_statement::{env_root, term_hash};

const NS: &str = "PanZk.ZkLean.SlbcUpgradeFloor";
const BITS: &str = "PanZk.ZkLean.VaultFloor.Bits";
const NAMES: &str = include_str!("../../artifacts/zklean_slbc_upgrade.zlnames");
/// The most bytes that an identity is written in, and how deep it goes.
pub const MOST_IDENT: usize = 4096;
const DEEPEST: usize = 64;
/// Every place, and the count of rows, is written in unary.
const MOST: u32 = 256;

/// A number made of the public words, the given ones first (Lean `Poly`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Poly {
    At(u32),
    Num(u64),
    Add(Box<Poly>, Box<Poly>),
    Mul(Box<Poly>, Box<Poly>),
}

/// A relation between the public words, as numbers without a bound (Lean `Rel`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Rel {
    True,
    Eq(Poly, Poly),
    Le(Poly, Poly),
    And(Box<Rel>, Box<Rel>),
    Or(Box<Rel>, Box<Rel>),
}

/// What stays when the kernel is replaced (Lean `Ident`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Ident {
    pub request: Rel,
    pub floor: Rel,
}

/// A withdrawal of at most `cap` whose fee is at most a hundredth of it (Lean `SlbcUpgrade.withdrawal`). The public words are the balance, the amount, what is paid, the fee and the balance after.
pub fn withdrawal(cap: u64) -> Ident {
    use Poly::{At, Num};
    let and = |l: Rel, r: Rel| Rel::And(Box::new(l), Box::new(r));
    let sum = |a, b, c| Rel::Eq(Poly::Add(Box::new(At(a)), Box::new(At(b))), At(c));
    let capped = || Rel::Le(At(1), Num(cap));
    let fee = Rel::Le(Poly::Mul(Box::new(Num(100)), Box::new(At(3))), At(1));
    Ident { request: and(Rel::Le(At(1), At(0)), capped()), floor: and(sum(3, 2, 1), and(sum(1, 4, 0), and(capped(), fee))) }
}

/// A gate by the places of its words (Lean `Gate`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Gate {
    /// `s = a + b` without the carry.
    Add { a: u32, b: u32, s: u32 },
    /// `a * b = lo + 2^64 hi`.
    Mul { a: u32, b: u32, lo: u32, hi: u32 },
    /// `a + b = c`, and `c` is computed.
    Tot { a: u32, b: u32, c: u32 },
    /// `a + b = c`, and `b` is computed.
    Diff { a: u32, b: u32, c: u32 },
    Lit { i: u32, n: u64 },
}

/// A kernel as the statement has it (Lean `Offer`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Offer {
    pub given: Vec<u32>,
    pub outs: Vec<u32>,
    pub words: u32,
    pub gates: Vec<Gate>,
}

fn form(k: u64, terms: &[(u32, ShiftOp)]) -> Form {
    Form { k, terms: terms.to_vec() }
}

impl Gate {
    /// Lean `gateAnds`, term by term.
    fn rows(self) -> Vec<Row> {
        let (id, up, top) = (ShiftOp::Id, ShiftOp::Sll(1), ShiftOp::Srl(63));
        let sum = |a, b, c| Row([form(0, &[(b, up), (c, up)]), form(0, &[(a, up), (c, up)]), form(0, &[(a, up), (b, up), (c, up), (a, id), (b, id), (c, id)])]);
        let no_carry = |a, b, c| Row([form(0, &[(b, top), (c, top)]), form(0, &[(a, top), (c, top)]), form(0, &[(a, top), (b, top), (c, top)])]);
        match self {
            Gate::Add { a, b, s } => vec![sum(a, b, s)],
            Gate::Mul { .. } => vec![],
            Gate::Tot { a, b, c } => vec![sum(a, b, c), no_carry(a, b, c)],
            Gate::Diff { a, b, c } => {
                let d = Row([form(!1, &[(a, up), (b, up)]), form(0, &[(c, up), (b, up)]), form(0, &[(c, up), (a, up), (b, up), (c, id), (a, id), (b, id)])]);
                vec![d, no_carry(a, b, c)]
            }
            Gate::Lit { i, n } => vec![Row([form(0, &[]), form(0, &[]), form(n, &[(i, id)])])],
        }
    }
}

impl Offer {
    /// The circuit (Lean `SlbcUpgrade.circuit`) and the order in which its words are computed.
    pub fn write(&self) -> (Circuit, Order) {
        let nothing: Vec<u8> = b"SLBC".iter().copied().chain([1, self.words, 0, 0, 0, 0, 0].into_iter().flat_map(u32::to_le_bytes)).collect();
        let mut c = Circuit::decode(&nothing).expect("a circuit without rows");
        c.public = self.given.iter().chain(&self.outs).copied().collect();
        let mut defs = vec![];
        for g in &self.gates {
            let row = c.rows.len() as u32;
            defs.push(match *g {
                Gate::Mul { a, b, lo, hi } => {
                    c.muls.push(Mul([a, b, lo, hi].map(|w| form(0, &[(w, ShiftOp::Id)]))));
                    Def::Mul { row: c.muls.len() as u32 - 1 }
                }
                Gate::Lit { i, .. } => Def::Word { kind: Kind::Row, x: i, row },
                Gate::Add { s: x, .. } | Gate::Tot { c: x, .. } | Gate::Diff { b: x, .. } => Def::Word { kind: Kind::Sum, x, row },
            });
            c.rows.extend(g.rows());
        }
        (c, Order { inputs: self.given.iter().copied().zip(0..).collect(), defs })
    }

    /// The rows of the circuit, sums and products alike (Lean `rowCount`).
    pub fn rows(&self) -> usize {
        self.gates.iter().map(|g| g.rows().len() + usize::from(matches!(g, Gate::Mul { .. }))).sum()
    }
}

/// The kernel's gates. An error unless [`Offer::write`] of them is this circuit in this order.
pub fn read(c: &Circuit, o: &Order, given: usize) -> Result<Offer, String> {
    let (at, outs) = c.public.split_at_checked(given).ok_or("more given words than public ones")?;
    if c.words > MOST || o.defs.len() > MOST as usize {
        return Err("more words or gates than a statement has".into());
    }
    let mut row = 0;
    let gates = o.defs.iter().map(|d| {
        let g = match *d {
            Def::Mul { row } => {
                let m = c.muls.get(row as usize).ok_or("a product that is not there")?;
                let w = |i: usize| m.0[i].terms.first().map(|t| t.0).ok_or("a product that is not of words");
                Gate::Mul { a: w(0)?, b: w(1)?, lo: w(2)?, hi: w(3)? }
            }
            Def::Word { kind: Kind::Row, x, .. } => Gate::Lit { i: x, n: c.rows.get(row).ok_or("a row that is not there")?.0[2].k },
            Def::Word { kind: Kind::Sum, x, .. } => {
                // The first terms of the first two sides are the operands' doubles.
                let [p, q, _] = &c.rows.get(row).ok_or("a row that is not there")?.0;
                let first = |f: &Form| f.terms.first().map(|t| t.0).ok_or("a sum of nothing");
                let (p0, q0) = (first(p)?, first(q)?);
                if p.k != 0 {
                    Gate::Diff { a: p0, b: x, c: q0 }
                } else {
                    let tot = Gate::Tot { a: q0, b: p0, c: x };
                    if c.rows.get(row + 1) == tot.rows().get(1) { tot } else { Gate::Add { a: q0, b: p0, s: x } }
                }
            }
            _ => return Err("a definition that is no gate"),
        };
        row += g.rows().len();
        Ok(g)
    });
    let offer = Offer { given: at.to_vec(), outs: outs.to_vec(), words: c.words, gates: gates.collect::<Result<_, _>>()? };
    let (circuit, order) = offer.write();
    if circuit == *c && order == *o { Ok(offer) } else { Err("a kernel that is not written as its gates are".into()) }
}

/// The statement as a receiver holds it.
struct Statement {
    root: BinDigest,
    names: GoalNames,
    ids: BTreeMap<&'static str, u64>,
}

type Term = Result<CodeTerm, String>;

impl Statement {
    fn get() -> Result<&'static Self, String> {
        static S: OnceLock<Result<Statement, String>> = OnceLock::new();
        S.get_or_init(|| {
            let root = env_root("slbc_upgrade", &BTreeSet::new()).ok_or("Lean computed no root of the statement about a floor for less")?;
            Ok(Statement { root, names: GoalNames::parse(NAMES)?, ids: zlnames(NAMES).map_err(|e| e.to_string())? })
        })
        .as_ref()
        .map_err(Clone::clone)
    }

    fn named(&self, full: &str, args: impl IntoIterator<Item = CodeTerm>) -> Term {
        let id = self.ids.get(full).ok_or_else(|| format!("the interface has no {full}"))?;
        Ok(args.into_iter().fold(CodeTerm::Const(*id, vec![]), |f, a| CodeTerm::App(Box::new(f), Box::new(a))))
    }

    fn at(&self, name: &str, args: impl IntoIterator<Item = CodeTerm>) -> Term {
        self.named(&format!("{NS}.{name}"), args)
    }

    fn place(&self, n: u32) -> Term {
        if n > MOST {
            return Err("a place past the words of a statement".into());
        }
        (0..n).try_fold(self.named("Nat.zero", [])?, |t, _| self.named("Nat.succ", [t]))
    }

    /// Lean `VaultFloor.bitsOf`.
    fn bits(&self, n: u64) -> Term {
        (0..64 - n.leading_zeros()).rev().try_fold(self.named(&format!("{BITS}.nil"), [])?, |t, i| self.named(&format!("{BITS}.b{}", n >> i & 1), [t]))
    }

    fn poly(&self, p: &Poly) -> Term {
        match p {
            Poly::At(i) => self.at("Poly.at", [self.place(*i)?]),
            Poly::Num(n) => self.at("Poly.num", [self.bits(*n)?]),
            Poly::Add(a, b) => self.at("Poly.add", [self.poly(a)?, self.poly(b)?]),
            Poly::Mul(a, b) => self.at("Poly.mul", [self.poly(a)?, self.poly(b)?]),
        }
    }

    fn rel(&self, r: &Rel) -> Term {
        match r {
            Rel::True => self.at("Rel.tt", []),
            Rel::Eq(a, b) => self.at("Rel.eq", [self.poly(a)?, self.poly(b)?]),
            Rel::Le(a, b) => self.at("Rel.le", [self.poly(a)?, self.poly(b)?]),
            Rel::And(p, q) => self.at("Rel.and", [self.rel(p)?, self.rel(q)?]),
            Rel::Or(p, q) => self.at("Rel.or", [self.rel(p)?, self.rel(q)?]),
        }
    }

    fn pins(&self, l: &[u32]) -> Term {
        l.iter().rev().try_fold(self.at("Pins.nil", [])?, |t, i| self.at("Pins.cons", [self.place(*i)?, t]))
    }

    fn gate(&self, g: Gate) -> Term {
        let of = |name: &str, ws: &[u32]| self.at(name, ws.iter().map(|w| self.place(*w)).collect::<Result<Vec<_>, _>>()?);
        match g {
            Gate::Add { a, b, s } => of("Gate.add", &[a, b, s]),
            Gate::Mul { a, b, lo, hi } => of("Gate.mul", &[a, b, lo, hi]),
            Gate::Tot { a, b, c } => of("Gate.tot", &[a, b, c]),
            Gate::Diff { a, b, c } => of("Gate.diff", &[a, b, c]),
            Gate::Lit { i, n } => self.at("Gate.lit", [self.place(i)?, self.bits(n)?]),
        }
    }

    /// `SlbcAdmits` of the identity, the count of rows in force and the offer.
    fn goal(&self, ident: &Ident, rows: usize, o: &Offer) -> Term {
        let rows = u32::try_from(rows).ok().filter(|n| *n <= MOST).ok_or("more rows in force than a statement has")?;
        let gates = o.gates.iter().rev().try_fold(self.at("Gates.nil", [])?, |t, g| self.at("Gates.cons", [self.gate(*g)?, t]))?;
        let ident = self.at("Ident.mk", [self.rel(&ident.request)?, self.rel(&ident.floor)?])?;
        let offer = self.at("Offer.mk", [self.pins(&o.given)?, self.pins(&o.outs)?, self.place(o.words)?, gates])?;
        self.at("SlbcAdmits", [self.at("Claim.mk", [ident, self.place(rows)?, offer])?])
    }
}

/// The goal that a certificate by `finder` proves, of `offer` in the place of a circuit of `rows` rows.
pub fn goal(ident: &Ident, rows: usize, offer: &Offer, finder: &[u8; 32]) -> Result<BinDigest, String> {
    let s = Statement::get()?;
    Ok(term_hash(&s.names.named(s.goal(ident, rows, offer)?, finder), &BTreeSet::new()))
}

/// What an account of this kind is, for good.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FloorTerms {
    pub kernel: KernelTerms,
    pub ident: Ident,
}

impl Poly {
    fn put(&self, out: &mut Vec<u8>) {
        match self {
            Poly::At(i) => {
                out.push(0);
                out.extend(i.to_le_bytes());
            }
            Poly::Num(n) => {
                out.push(1);
                out.extend(n.to_le_bytes());
            }
            Poly::Add(a, b) | Poly::Mul(a, b) => {
                out.push(if matches!(self, Poly::Add(..)) { 2 } else { 3 });
                a.put(out);
                b.put(out);
            }
        }
    }

    fn take(b: &mut &[u8], deep: usize) -> Option<Self> {
        let deep = deep.checked_sub(1)?;
        let (tag, rest) = b.split_first()?;
        *b = rest;
        Some(match tag {
            0 => {
                let (n, rest) = b.split_first_chunk()?;
                *b = rest;
                Poly::At(Some(u32::from_le_bytes(*n)).filter(|i| *i < MOST)?)
            }
            1 => {
                let (n, rest) = b.split_first_chunk()?;
                *b = rest;
                Poly::Num(u64::from_le_bytes(*n))
            }
            2 => Poly::Add(Box::new(Poly::take(b, deep)?), Box::new(Poly::take(b, deep)?)),
            3 => Poly::Mul(Box::new(Poly::take(b, deep)?), Box::new(Poly::take(b, deep)?)),
            _ => return None,
        })
    }
}

impl Rel {
    /// Prefix notation: no two relations have the same bytes, and none is the beginning of another.
    fn put(&self, out: &mut Vec<u8>) {
        match self {
            Rel::True => out.push(0),
            Rel::Eq(a, b) | Rel::Le(a, b) => {
                out.push(if matches!(self, Rel::Eq(..)) { 1 } else { 2 });
                a.put(out);
                b.put(out);
            }
            Rel::And(p, q) | Rel::Or(p, q) => {
                out.push(if matches!(self, Rel::And(..)) { 3 } else { 4 });
                p.put(out);
                q.put(out);
            }
        }
    }

    fn take(b: &mut &[u8], deep: usize) -> Option<Self> {
        let deep = deep.checked_sub(1)?;
        let (tag, rest) = b.split_first()?;
        *b = rest;
        Some(match tag {
            0 => Rel::True,
            1 => Rel::Eq(Poly::take(b, deep)?, Poly::take(b, deep)?),
            2 => Rel::Le(Poly::take(b, deep)?, Poly::take(b, deep)?),
            3 => Rel::And(Box::new(Rel::take(b, deep)?), Box::new(Rel::take(b, deep)?)),
            4 => Rel::Or(Box::new(Rel::take(b, deep)?), Box::new(Rel::take(b, deep)?)),
            _ => return None,
        })
    }
}

impl Ident {
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = vec![];
        self.request.put(&mut out);
        self.floor.put(&mut out);
        out
    }

    pub fn from_bytes(mut b: &[u8]) -> Option<Self> {
        let ident = Ident { request: Rel::take(&mut b, DEEPEST)?, floor: Rel::take(&mut b, DEEPEST)? };
        b.is_empty().then_some(ident)
    }
}

impl FloorTerms {
    fn digest_as(&self, what: &[u8]) -> Digest {
        digest50(what, &[&self.kernel.digest(), &self.ident.to_bytes()])
    }

    pub fn digest(&self) -> Digest {
        self.digest_as(b"solana-squared.vk.kernel-floor/v1")
    }

    /// The floor the account is under in the ledger.
    pub fn floor_digest(&self) -> Digest {
        self.digest_as(b"solana-squared.kernel-floor/v1")
    }

    /// The contract after another kernel is put in force, and the finder's prize.
    ///
    /// The certificate is of this identity, of the count of rows in force, of the new kernel and of the finder. The terms' weights count too: a kernel that has fewer rows and weighs no less earns nothing
    /// and is refused.
    pub fn improved(&self, was: &KernelContract, slbc: &[u8], slrn: &[u8], certificate: &[u8], finder: &[u8; 32]) -> Result<(KernelContract, u64), String> {
        let t = &self.kernel;
        let given = usize::try_from(t.given).map_err(|_| "more given words than a kernel has")?;
        let decode = |b: &[u8]| Circuit::decode(b).map_err(|e| format!("{e:?}"));
        let (old, c, o) = (decode(&was.slbc)?, decode(slbc)?, Order::decode(slrn).map_err(|e| format!("{e:?}"))?);
        // The contract commits to these bytes, so there is one way to write a kernel.
        if slbc != c.encode() || slrn != o.encode(&c) {
            return Err("a kernel that is not written in the one way there is".into());
        }
        // The identity reads a public word that is not there as zero.
        if c.public.len() != old.public.len() {
            return Err("another count of public words".into());
        }
        let offer = read(&c, &o, given)?;
        if !run_ok(&c, &o) {
            return Err("its order does not compute every word".into());
        }
        if o.defs.len() as u64 > t.max_steps || c.nodes(&o) > t.max_nodes {
            return Err("a larger kernel than the terms allow".into());
        }
        let cost = old.cost();
        if cost.shout_lookups != 0 {
            return Err("the kernel in force has table reads, which are no rows".into());
        }
        let [before, after] = [cost, c.cost()].map(|c| c.weigh(&t.weights));
        if after >= before {
            return Err("it weighs no less".into());
        }
        let goal = goal(&self.ident, (cost.and_rows + cost.mul_rows) as usize, &offer, finder)?;
        check_certificate(&Statement::get()?.root, &goal, certificate, true, FLOOR_PROFILE)
            .map_err(|e| format!("the certificate is no proof that this kernel keeps the floor for less, by this finder: {e:?}"))?;
        let prize = u128::from(t.reward).saturating_mul(before - after).min(u128::from(was.bounty)) as u64;
        Ok((KernelContract { slbc: slbc.to_vec(), slrn: slrn.to_vec(), principal: was.principal, bounty: was.bounty - prize }, prize))
    }
}

/// A leg of an account of this kind. Whoever funds it, pays out of it or takes back what no prize can reach does so as with a [`KernelLeg`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FloorLeg {
    pub ident: Ident,
    pub leg: KernelLeg,
}

impl FloorLeg {
    pub fn terms(&self) -> FloorTerms {
        FloorTerms { kernel: self.leg.terms, ident: self.ident.clone() }
    }

    /// Whether the leg `st` of an account with these terms is this move.
    pub fn check(&self, name: &dyn Fn(&Digest) -> Digest, st: &LegStatement, signed: &Digest) -> Result<(), String> {
        let KernelMove::Improve { slbc, slrn, certificate, finder } = &self.leg.action else { return self.leg.check(name, st, signed) };
        let (t, was) = (&self.leg.terms, &self.leg.before);
        if !t.fits() {
            return Err("invalid kernel terms".into());
        }
        if name(&was.commitment(t)?) != st.before {
            return Err("not the kernel contract as it is now".into());
        }
        let (next, prize) = self.terms().improved(was, slbc, slrn, certificate, finder)?;
        if name(&next.commitment(t)?) != st.after {
            return Err("the kernel contract after it is another".into());
        }
        if st.deltas.iter().any(|d| d.asset != NATIVE && d.delta != 0) || st.deltas.iter().map(|d| d.delta as i128).sum::<i128>() != -i128::from(prize) {
            return Err("the leg does not move what the kernel contract does".into());
        }
        pays_finder(&self.leg.salt, self.leg.payout, st, finder, prize)
    }
}

/// The kernel's steps that show, for `finder`, that the withdrawal without a fee is admitted in the place of nine rows (Lean `Proofs.feeless`), from what
/// `scripts/emit-all panzk/zklean-slbc-upgrade` leaves in `dir`; and the environment that they are in.
fn feeless_steps(dir: &Path, finder: &[u8; 32]) -> Result<(ZoleanWitness, HolographicEnv), String> {
    let why = |e| format!("{e:?}");
    let face = ZkLeanFace::parse(&text(dir, "zklean_slbc_upgrade.zlface")?).map_err(|e| format!("{e:?}"))?.genesis_env("slbc_upgrade", &BTreeSet::new()).map_err(why)?;
    let mut file = LeanExportFile::parse(&text(dir, "zklean_slbc_upgrade_proofs.export")?).map_err(why)?;
    let env = HolographicExportEnv::from_zlface_and_export(&face, &text(dir, "zklean_slbc_upgrade.zlnames")?, &file).map_err(why)?;
    let name = name_theorem(&mut file, &format!("{NS}.Export.feeless"), finder)?;
    Ok((ZoleanDerivationCompiler::compile_sharded_theorem(&env, &file, &name, &[], None, true).map_err(why)?.witness, face))
}

/// The certificate of it, which hides the steps.
pub fn prove_feeless(dir: &Path, kept: Option<&Path>, finder: &[u8; 32]) -> Result<(Vec<u8>, Option<Duration>), String> {
    let (wit, face) = feeless_steps(dir, finder)?;
    let seed = crate::fresh_zk_seed(b"solana-squared/slbc-upgrade/v1", [0; 32]).map_err(|e| e.to_string())?;
    sharded_cert(kept, "zklean_slbc_upgrade_feeless", &[text(dir, "zklean_slbc_upgrade_proofs.export")?.as_bytes(), finder], wit, &face, FLOOR_PROFILE, true, seed)
}

#[cfg(test)]
#[path = "slbc_upgrade_tests.rs"]
mod tests;
