// SPDX-License-Identifier: AGPL-3.0-or-later
//! The statement a receiver of a `.zolean` proof holds: the environment root it pins and the hash of the goal it asks for.
//!
//! This is all the hashing a receiver does before [`ZoleanCert::verify_closed`](crate::zolean::ZoleanCert::verify_closed), and nothing here
//! reads a witness, an interface file or an export.
//!
//! * **Environment roots** are not computed in Rust. `zolean-genesis-emit` computes them in Lean from environments whose every declaration
//!   `PanZk.ZkLean.checkDecl` admitted, and writes [`GENESIS`]; `PanZk.ZkLean.HolographicEnv.receiver_sound` is what an accepted proof against
//!   such a root says. `scripts/zolean-genesis-external-check.sh` has `con-ron` and `nanoda` check the same environments.
//! * **Goal hashes** are of a statement former applied to a closed constructor term, which the receiver builds from its own data:
//!   [`goal_hash`] is Lean `holographicGoalHash` on that fragment. The vectors that Lean writes beside the roots compare the two.
//!
//! A prover's side of the same statement ([`HolographicEnv`](crate::zolean::HolographicEnv), [`crate::zolean_export`]) is untrusted: a root it
//! builds is only of use if it is the pinned one ([`ZkLeanFace::genesis_env`](crate::floor_checker::ZkLeanFace::genesis_env)).

use std::collections::BTreeSet;

use dsig_binfield::BinDigest;

use crate::floor_checker::CodeTerm;
use crate::ts12;
use crate::zolean::{DOM_EXPR_NODE, DOM_LVL_NODE, expr_hash_to_digest48};

/// `ZLGENESIS` v1: `env NAME MARKED DEPTH COUNT ROOT48` and `goal NAME MARKED LABEL HASH48`, where `MARKED` lists the constants whose
/// constructor bit the hashes carry, or is `-`.
pub const GENESIS: &str = include_str!("../../panzk-zkvm/artifacts/zolean/zolean_genesis.txt");

fn marks(ctors: &BTreeSet<u64>) -> String {
    if ctors.is_empty() { "-".into() } else { ctors.iter().map(u64::to_string).collect::<Vec<_>>().join(",") }
}

/// Whether a `MARKED` field lists `ctors`.
fn marked(field: &str, ctors: &BTreeSet<u64>) -> bool {
    let listed: Option<BTreeSet<u64>> = if field == "-" { Some(BTreeSet::new()) } else { field.split(',').map(|c| c.parse().ok()).collect() };
    listed.as_ref() == Some(ctors)
}

fn digest(hex: &str) -> Option<BinDigest> {
    let mut out = [0; 48];
    if hex.len() != 2 * out.len() || !hex.is_ascii() {
        return None;
    }
    for (b, h) in out.iter_mut().zip(hex.as_bytes().chunks_exact(2)) {
        *b = u8::from_str_radix(std::str::from_utf8(h).ok()?, 16).ok()?;
    }
    Some(out)
}

/// The environment root of the interface `name` with the constructors `ctors` marked, as Lean computed it.
pub fn env_root(name: &str, ctors: &BTreeSet<u64>) -> Option<BinDigest> {
    GENESIS.lines().find_map(|l| match l.split(' ').collect::<Vec<_>>()[..] {
        ["env", n, m, _, _, root] if n == name && marked(m, ctors) => digest(root),
        _ => None,
    })
}

type Hash = [u64; 4];

fn pair(a: Hash, b: Hash) -> Hash {
    ts12([a[0], a[1], a[2], a[3], b[0], b[1], b[2], b[3]])
}

fn node(domain: u64, tag: u64, h: Hash) -> Hash {
    ts12([domain, tag, h[0], h[1], h[2], h[3], 0, 0])
}

/// `lvlHash` of the numeral `n`.
fn level(n: u64) -> Hash {
    (0..n).fold(ts12([DOM_LVL_NODE, 0, 0, 0, 0, 0, 0, 0]), |h, _| node(DOM_LVL_NODE, 1, h))
}

/// `lvlListHash`.
fn levels(us: &[u64]) -> Hash {
    us.iter().rev().fold(ts12([DOM_LVL_NODE, 5, 0, 0, 0, 0, 0, 0]), |t, &u| node(DOM_LVL_NODE, 6, pair(level(u), t)))
}

/// `exprHash` of `t`, and whether it is a constructor normal form over the constructors `ctors`.
fn term(t: &CodeTerm, ctors: &BTreeSet<u64>) -> (Hash, bool) {
    match t {
        CodeTerm::Const(c, us) => {
            let normal = us.is_empty() && ctors.contains(c);
            let l = levels(us);
            (ts12([DOM_EXPR_NODE, 3 | u64::from(normal) << 10, *c, us.len() as u64, l[0], l[1], l[2], l[3]]), normal)
        }
        CodeTerm::App(f, a) => {
            let ((f, nf), (a, na)) = (term(f, ctors), term(a, ctors));
            (node(DOM_EXPR_NODE, 4 | u64::from(nf && na) << 10, pair(f, a)), nf && na)
        }
    }
}

/// The digest of the closed term `goal`, the constructors `ctors` marked.
pub fn term_hash(goal: &CodeTerm, ctors: &BTreeSet<u64>) -> BinDigest {
    expr_hash_to_digest48(term(goal, ctors).0)
}

/// The digest of the goal `head code`.
pub fn goal_hash(head: u64, code: &CodeTerm, ctors: &BTreeSet<u64>) -> BinDigest {
    term_hash(&CodeTerm::App(Box::new(CodeTerm::Const(head, Vec::new())), Box::new(code.clone())), ctors)
}

/// The refusal of an interface whose root is not the pinned one, naming the entry it was compared with.
pub(crate) fn not_genesis(name: &str, ctors: &BTreeSet<u64>) -> String {
    format!("the interface is not the environment `{name}` (marked {}) whose root Lean computed", marks(ctors))
}
