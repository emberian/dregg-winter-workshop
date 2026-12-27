// SPDX-License-Identifier: AGPL-3.0-or-later
//! A `.zolean` certificate that a circuit of 64-bit words does what another does, for less, and that anybody runs it from the words that are given.
//!
//! The statement is Lean `PanZk.ZkLean.WordRatchetFloor.WordRatchets`. It is about lists of gates in the order in which a prover computes their words, and the receiver writes both lists itself: [`read`]
//! takes a circuit (`SLBC`) with its order (`SLRN`) apart, and refuses one that has a row which is no sum of two words. The goal names the finder ([`crate::named_goal`]).
//!
//! [`improvement`] is what a bounty asks of an offer, whichever of the two reasons comes with it: a list of passes, which every receiver replays ([`bounty_hunter::check`]), or such a certificate, which
//! shows no reason at all. What a circuit weighs and whether its order runs is looked at here in both cases.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use std::sync::OnceLock;
use std::time::Duration;

use dsig_binfield::BinDigest;

use super::bounty_hunter::{Circuit, Def, Form, KernelInput, Kind, Measurements, Mul, Order, Row, Weights, check_measured, run_ok};
use super::self_upgrade::read as text;
use crate::floor_checker::{CodeTerm, FLOOR_PROFILE, ZkLeanFace};
use crate::named_goal::{GoalNames, name_theorem};
use crate::vk_refine::zlnames;
use crate::vk_registry::check_certificate;
use crate::zolean::kept::sharded_cert;
use crate::zolean::{HolographicEnv, ZoleanWitness};
use crate::zolean_export::{HolographicExportEnv, LeanExportFile, ZoleanDerivationCompiler};
use crate::zolean_statement::{env_root, term_hash};

const NS: &str = "PanZk.ZkLean.WordRatchetFloor";
const NAMES: &str = include_str!("../../../panzk-zkvm/artifacts/zklean_word_ratchet.zlnames");
/// Every numeral of a statement is written in unary.
const MOST_WORDS: u32 = 256;

/// A gate by the places of its words (Lean `WGate`): `a + b = s` without the carry, and `a * b = lo + 2^64 hi`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Gate {
    Add { a: u32, b: u32, s: u32 },
    Mul { a: u32, b: u32, lo: u32, hi: u32 },
}

/// A circuit as the statement has it: its gates in the order in which their words are computed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Listed {
    pub words: u32,
    pub public: Vec<u32>,
    pub gates: Vec<Gate>,
}

/// Which bits of which words a form adds up.
fn bits(terms: impl IntoIterator<Item = (u32, bool)>) -> BTreeSet<(u32, Vec<Option<usize>>)> {
    let mut set = BTreeSet::new();
    for (w, doubled) in terms {
        toggle(&mut set, (w, (0..64).map(|i: usize| if doubled { i.checked_sub(1) } else { Some(i) }).collect()));
    }
    set
}

fn toggle<T: Ord>(set: &mut BTreeSet<T>, x: T) {
    if let Some(x) = set.take(&x) {
        drop(x);
    } else {
        set.insert(x);
    }
}

fn bits_of(f: &Form) -> BTreeSet<(u32, Vec<Option<usize>>)> {
    let mut set = BTreeSet::new();
    for (w, op) in &f.terms {
        toggle(&mut set, (*w, (0..64).map(|i| op.src_bit(i)).collect()));
    }
    set
}

/// Whether the row is `s = a + b` (Lean `Slab.sumRow`), however its terms are written.
fn adds(r: &Row, a: u32, b: u32, s: u32) -> bool {
    let want = [vec![(b, true), (s, true)], vec![(a, true), (s, true)], vec![(a, true), (b, true), (a, false), (b, false), (s, true), (s, false)]];
    r.0.iter().zip(want).all(|(f, w)| f.k == 0 && bits_of(f) == bits(w))
}

fn word(f: &Form) -> Option<u32> {
    match f.terms[..] {
        [(w, op)] if f.k == 0 && (0..64).all(|i| op.src_bit(i) == Some(i)) => Some(w),
        _ => None,
    }
}

/// The gates of a circuit in its order. An error if it has something else than sums of two words and products, or a row that its order does not use.
pub fn read(c: &Circuit, o: &Order) -> Result<Listed, String> {
    if c.words > MOST_WORDS || c.cost().shout_lookups != 0 {
        return Err("a circuit with table reads, or with more words than a statement has".into());
    }
    let (mut rows, mut muls) = (BTreeSet::new(), BTreeSet::new());
    let gates = o
        .defs
        .iter()
        .map(|d| match *d {
            Def::Word { kind: Kind::Sum, x, row } => {
                let r = c.rows.get(row as usize).filter(|_| rows.insert(row)).ok_or("a row that is not there, or twice")?;
                let read: BTreeSet<u32> = r.0.iter().flat_map(|f| &f.terms).map(|t| t.0).filter(|w| *w != x).collect();
                let read: Vec<u32> = read.into_iter().collect();
                let (a, b) = match read[..] {
                    [a, b] => (a, b),
                    _ => return Err("a row that is no sum of two words"),
                };
                if adds(r, a, b, x) {
                    Ok(Gate::Add { a, b, s: x })
                } else if adds(r, b, a, x) {
                    Ok(Gate::Add { a: b, b: a, s: x })
                } else {
                    Err("a row that is no sum of two words")
                }
            }
            Def::Mul { row } => {
                let Mul(m) = c.muls.get(row as usize).filter(|_| muls.insert(row)).ok_or("a product that is not there, or twice")?;
                let [a, b, lo, hi] = m.each_ref().map(word);
                match (a, b, lo, hi) {
                    (Some(a), Some(b), Some(lo), Some(hi)) => Ok(Gate::Mul { a, b, lo, hi }),
                    _ => Err("a product that is not of words"),
                }
            }
            _ => Err("a definition that is neither a sum nor a product"),
        })
        .collect::<Result<_, _>>()?;
    if rows.len() != c.rows.len() || muls.len() != c.muls.len() {
        return Err("a row that the order does not use".into());
    }
    Ok(Listed { words: c.words, public: c.public.clone(), gates })
}

/// The statement as a receiver holds it.
struct Statement {
    root: BinDigest,
    names: GoalNames,
    ids: BTreeMap<&'static str, u64>,
}

impl Statement {
    fn get() -> Result<&'static Self, String> {
        static S: OnceLock<Result<Statement, String>> = OnceLock::new();
        S.get_or_init(|| {
            let root = env_root("word_ratchet", &BTreeSet::new()).ok_or("Lean computed no root of the statement about circuits of words")?;
            Ok(Statement { root, names: GoalNames::parse(NAMES)?, ids: zlnames(NAMES).map_err(|e| e.to_string())? })
        })
        .as_ref()
        .map_err(Clone::clone)
    }

    fn at(&self, name: &str, args: impl IntoIterator<Item = CodeTerm>) -> Result<CodeTerm, String> {
        let full = if name.starts_with("Nat.") { name.into() } else { format!("{NS}.{name}") };
        let id = self.ids.get(full.as_str()).ok_or_else(|| format!("the interface has no {full}"))?;
        Ok(args.into_iter().fold(CodeTerm::Const(*id, vec![]), |f, a| CodeTerm::App(Box::new(f), Box::new(a))))
    }

    fn number(&self, n: u32) -> Result<CodeTerm, String> {
        (0..n).try_fold(self.at("Nat.zero", [])?, |t, _| self.at("Nat.succ", [t]))
    }

    fn pairs(&self, l: &[(u32, u32)]) -> Result<CodeTerm, String> {
        l.iter().rev().try_fold(self.at("Pairs.nil", [])?, |t, (i, j)| self.at("Pairs.cons", [self.number(*i)?, self.number(*j)?, t]))
    }

    fn gates(&self, l: &[Gate]) -> Result<CodeTerm, String> {
        let n = |ws: &[u32]| ws.iter().map(|w| self.number(*w)).collect::<Result<Vec<_>, _>>();
        l.iter().rev().try_fold(self.at("WGates.nil", [])?, |t, g| {
            let g = match *g {
                Gate::Add { a, b, s } => self.at("WGate.add", n(&[a, b, s])?)?,
                Gate::Mul { a, b, lo, hi } => self.at("WGate.mul", n(&[a, b, lo, hi])?)?,
            };
            self.at("WGates.cons", [g, t])
        })
    }

    /// `WordRatchets` of the two circuits, of whose public words the first `given` are given.
    fn goal(&self, old: &Listed, new: &Listed, given: usize) -> Result<CodeTerm, String> {
        if old.public.len() != new.public.len() || given > old.public.len() {
            return Err("circuits with different public words".into());
        }
        let both: Vec<(u32, u32)> = old.public.iter().copied().zip(new.public.iter().copied()).collect();
        let (inputs, outputs) = both.split_at(given);
        let step = self.at("WStep.mk", [
            self.pairs(inputs)?, self.pairs(outputs)?, self.number(old.words)?, self.gates(&old.gates)?, self.number(new.words)?, self.gates(&new.gates)?,
        ])?;
        self.at("WordRatchets", [step])
    }
}

/// A circuit and its order as bytes.
pub type Parts<'a> = (&'a [u8], &'a [u8]);

fn listed((slbc, slrn): Parts<'_>) -> Result<Listed, String> {
    read(&Circuit::decode(slbc).map_err(|e| format!("{e:?}"))?, &Order::decode(slrn).map_err(|e| format!("{e:?}"))?)
}

/// The goal that a certificate of this improvement by `finder` proves.
pub fn goal(old: Parts<'_>, new: Parts<'_>, given: usize, finder: &[u8; 32]) -> Result<BinDigest, String> {
    let s = Statement::get()?;
    Ok(term_hash(&s.names.named(s.goal(&listed(old)?, &listed(new)?, given)?, finder), &BTreeSet::new()))
}

/// What a bounty asks of an offer of `new` in place of `old`, with what the terms bound of it. The certificate is a list of passes or a `.zolean` proof, and is of these two circuits and of `finder`.
pub(super) fn measured(old: &KernelInput<'_>, was: Parts<'_>, new: Parts<'_>, certificate: &[u8], finder: &[u8; 32], weights: &Weights, given: usize) -> Result<Measurements, String> {
    if certificate.starts_with(b"SLPASS") {
        return check_measured(old, new, certificate, finder, weights, given).map_err(|e| format!("no improvement: {e:?}"));
    }
    let read = |b: Parts<'_>| -> Result<(Circuit, Order), String> { Ok((Circuit::decode(b.0).map_err(|e| format!("{e:?}"))?, Order::decode(b.1).map_err(|e| format!("{e:?}"))?)) };
    let ((a, was_order), (b, order)) = (read(was)?, read(new)?);
    if !run_ok(&b, &order) {
        return Err("no improvement: its order does not compute every word".into());
    }
    if !order.inputs.iter().all(|(w, at)| (*at as usize) < given && b.public.get(*at as usize) == Some(w)) {
        return Err("no improvement: an input that is not of the prompt".into());
    }
    let w = [old.weight(weights)?, b.cost().weigh(weights)];
    if w[1] >= w[0] || b.words > a.words {
        return Err("no improvement: it is no cheaper".into());
    }
    let s = Statement::get()?;
    let goal = goal(was, new, given, finder)?;
    check_certificate(&s.root, &goal, certificate, true, FLOOR_PROFILE).map_err(|e| format!("the certificate is no proof of this improvement by this finder: {e:?}"))?;
    Ok(Measurements { weights: w, definitions: [was_order.defs.len(), order.defs.len()], new_nodes: b.nodes(&order) })
}

/// [`measured`], for whoever asks for the weights before and after alone.
pub fn improvement(old: Parts<'_>, new: Parts<'_>, certificate: &[u8], finder: &[u8; 32], weights: &Weights, given: usize) -> Result<[u128; 2], String> {
    Ok(measured(&KernelInput::new(old.0, old.1), old, new, certificate, finder, weights, given)?.weights)
}

/// The kernel's steps that show, for `finder`, that two lots at one price are paid with one product as with two (Lean `Proofs.two_lots`), from what `scripts/emit-all panzk/zklean-word-ratchet` leaves in
/// `dir`; and the environment that they are in.
fn two_lots_steps(dir: &Path, finder: &[u8; 32]) -> Result<(ZoleanWitness, HolographicEnv), String> {
    let why = |e| format!("{e:?}");
    let src = text(dir, "zklean_word_ratchet_proofs.export")?;
    let face = ZkLeanFace::parse(&text(dir, "zklean_word_ratchet.zlface")?).map_err(|e| format!("{e:?}"))?.genesis_env("word_ratchet", &BTreeSet::new()).map_err(why)?;
    let mut file = LeanExportFile::parse(&src).map_err(why)?;
    let env = HolographicExportEnv::from_zlface_and_export(&face, &text(dir, "zklean_word_ratchet.zlnames")?, &file).map_err(why)?;
    let name = name_theorem(&mut file, &format!("{NS}.Export.two_lots"), finder)?;
    Ok((ZoleanDerivationCompiler::compile_sharded_theorem(&env, &file, &name, &[], None, true).map_err(why)?.witness, face))
}

/// The certificate of it, which hides the steps. An error if the two circuits are not these.
pub fn prove_two_lots(dir: &Path, kept: Option<&Path>, old: Parts<'_>, new: Parts<'_>, finder: &[u8; 32]) -> Result<(Vec<u8>, Option<Duration>), String> {
    let why = |e| format!("{e:?}");
    let (wit, face) = two_lots_steps(dir, finder)?;
    if wit.compute_goal_hash().map_err(why)? != goal(old, new, 3, finder)? {
        return Err("the theorem is of other circuits".into());
    }
    let seed = crate::fresh_zk_seed(b"solana-squared/word-ratchet/v1", [0; 32]).map_err(|e| e.to_string())?;
    sharded_cert(kept, "zklean_word_ratchet_two_lots", &[text(dir, "zklean_word_ratchet_proofs.export")?.as_bytes(), finder], wit, &face, FLOOR_PROFILE, true, seed)
}

#[cfg(test)]
#[path = "word_ratchet_tests.rs"]
mod tests;
