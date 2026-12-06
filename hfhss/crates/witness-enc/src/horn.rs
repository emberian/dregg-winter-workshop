//! Horn relations (positive Datalog, dsig-v2 `Dsig.Datalog.Positive`) with committed secret
//! facts, as Boolean quadratic systems.
//!
//! With a public database, derivability is decidable and witness encryption to it would be
//! "publish if true". The statement here has a secret part:
//!
//! > there are `S` facts of the allowed relations whose canonical encoding has SHA-256 `c`,
//! > such that the goal is in the least model of the program over the public facts and them.
//!
//! The witness is the secret facts and a derivation of at most `T` steps. Step `t` fires one
//! rule under one environment. Each body atom of that rule equals an earlier fact (public,
//! secret, or derived by an earlier step), and the step's fact is the rule's head. The goal
//! equals one of the steps' facts.
//!
//! Encoding (every value is below `2^B`, `B <= 32`, so each equation holds over `F_q` exactly
//! when it holds over the integers):
//!
//! * a value is `B` fresh bits; a fact is a relation id and `width` values;
//! * step `t` has a one-hot rule selector `s_{t,r}` and environment values `env_{t,v}`;
//! * body slot `k` of step `t` has a one-hot selector `sigma_{t,k,j}` over the earlier facts
//!   and a selected fact `sel_{t,k}`, whose every coordinate `x` satisfies
//!   `sum_j sigma_{t,k,j} fact_j.x = sel_{t,k}.x` (one constraint with one product per
//!   candidate, `F` of them);
//! * for every rule `r` and every body atom `k` of `r`: `s_{t,r} (sel_{t,k}.x - atom_{r,k}.x) = 0`
//!   per coordinate, where `atom_{r,k}.x` is a constant or an environment value;
//! * the step's fact: `sum_r s_{t,r} head_r.x = fact_t.x` per coordinate;
//! * the goal: a one-hot selector over the steps picks a fact equal to the goal.
//!
//! One-hot means Boolean entries (from the QAP) summing to 1 (a linear constraint).

use crate::bqs::Bqs;
use crate::circuit::{Builder, Lin};
use crate::sha256;
use anyhow::{bail, ensure, Result};
use sha2::{Digest, Sha256};
use std::collections::BTreeSet;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Term {
    Const(u32),
    Var(usize),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Atom {
    pub rel: u32,
    pub args: Vec<Term>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Rule {
    pub head: Atom,
    pub body: Vec<Atom>,
}

/// A fact: a relation id and exactly `width` arguments.
pub type Fact = (u32, Vec<u32>);

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Program {
    pub width: usize,
    pub rules: Vec<Rule>,
}

impl Atom {
    fn ground(&self, width: usize, env: &[u32]) -> Fact {
        (self.rel, (0..width).map(|j| match self.args.get(j).copied().unwrap_or(Term::Const(0)) {
            Term::Const(c) => c,
            Term::Var(v) => env[v],
        }).collect())
    }
}

impl Program {
    pub fn vars(&self) -> usize {
        self.rules
            .iter()
            .flat_map(|r| std::iter::once(&r.head).chain(&r.body))
            .flat_map(|a| &a.args)
            .filter_map(|t| if let Term::Var(v) = t { Some(v + 1) } else { None })
            .max()
            .unwrap_or(0)
    }
    pub fn max_body(&self) -> usize {
        self.rules.iter().map(|r| r.body.len()).max().unwrap_or(0)
    }
    /// The least model over `edb`, by naive iteration, with every value below `2^bits`
    /// (environments range over the values present, so the model is finite).
    pub fn least_model(&self, edb: &[Fact]) -> BTreeSet<Fact> {
        let mut m: BTreeSet<Fact> = edb.iter().cloned().collect();
        loop {
            let mut new = vec![];
            for r in &self.rules {
                let nv = self.vars();
                let mut envs: Vec<Vec<Option<u32>>> = vec![vec![None; nv]];
                for a in &r.body {
                    let mut next = vec![];
                    for env in &envs {
                        for (rel, args) in &m {
                            if *rel != a.rel {
                                continue;
                            }
                            let mut e = env.clone();
                            let ok = (0..self.width).all(|j| match a.args.get(j).copied().unwrap_or(Term::Const(0)) {
                                Term::Const(c) => args[j] == c,
                                Term::Var(v) => match e[v] {
                                    Some(x) => x == args[j],
                                    None => {
                                        e[v] = Some(args[j]);
                                        true
                                    }
                                },
                            });
                            if ok {
                                next.push(e);
                            }
                        }
                    }
                    envs = next;
                }
                for env in envs {
                    // Head variables not bound by the body are refused by dsig's parser; here
                    // they are refused by `validate`.
                    let env: Vec<u32> = env.iter().map(|x| x.unwrap_or(0)).collect();
                    let f = r.head.ground(self.width, &env);
                    if !m.contains(&f) {
                        new.push(f);
                    }
                }
            }
            if new.is_empty() {
                return m;
            }
            m.extend(new);
        }
    }
    pub fn validate(&self) -> Result<()> {
        for (i, r) in self.rules.iter().enumerate() {
            let bound: BTreeSet<usize> = r.body.iter().flat_map(|a| &a.args).filter_map(|t| if let Term::Var(v) = t { Some(*v) } else { None }).collect();
            for t in &r.head.args {
                if let Term::Var(v) = t {
                    ensure!(bound.contains(v), "rule {i}: head variable {v} is not bound by the body");
                }
            }
            for a in std::iter::once(&r.head).chain(&r.body) {
                ensure!(a.args.len() <= self.width, "rule {i}: an atom has more than width arguments");
            }
        }
        Ok(())
    }
}

/// One derivation step: the rule fired, its environment, and for each body atom the index of
/// the earlier fact it matches (public facts first, then secret facts, then steps).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Step {
    pub rule: usize,
    pub env: Vec<u32>,
    pub uses: Vec<usize>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Statement {
    pub program: Program,
    pub public: Vec<Fact>,
    /// The relations secret facts may belong to.
    pub secret_rels: Vec<u32>,
    pub secret_count: usize,
    /// SHA-256 of the secret facts' encoding ([`encode_secret`]).
    pub commitment: [u8; 32],
    pub steps: usize,
    pub goal: Fact,
    /// Every value and relation id is below `2^bits`.
    pub bits: usize,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Evidence {
    pub secret: Vec<Fact>,
    pub derivation: Vec<Step>,
    /// The step whose fact is the goal.
    pub goal_step: usize,
}

/// Each secret fact as its relation id then its arguments, each a 32-bit big-endian word.
pub fn encode_secret(width: usize, facts: &[Fact]) -> Vec<u8> {
    let mut v = vec![];
    for (rel, args) in facts {
        v.extend(rel.to_be_bytes());
        for &arg in args.iter().take(width) {
            v.extend(arg.to_be_bytes());
        }
    }
    v
}

pub fn commit(width: usize, facts: &[Fact]) -> [u8; 32] {
    Sha256::digest(encode_secret(width, facts)).into()
}

/// Whether `ev` is a witness of `st`, natively.
pub fn holds(st: &Statement, ev: &Evidence) -> Result<bool> {
    let p = &st.program;
    if ev.secret.len() != st.secret_count || ev.derivation.len() != st.steps || ev.goal_step >= st.steps {
        return Ok(false);
    }
    let small = |x: u32| st.bits >= 32 || x < (1 << st.bits);
    for (rel, args) in &ev.secret {
        if !st.secret_rels.contains(rel) || args.len() != p.width || !small(*rel) || !args.iter().all(|a| small(*a)) {
            return Ok(false);
        }
    }
    if commit(p.width, &ev.secret) != st.commitment {
        return Ok(false);
    }
    let mut facts: Vec<Fact> = st.public.iter().chain(&ev.secret).cloned().collect();
    for s in &ev.derivation {
        let Some(r) = p.rules.get(s.rule) else { return Ok(false) };
        if s.env.len() != p.vars() || !s.env.iter().all(|x| small(*x)) || s.uses.len() != p.max_body() {
            return Ok(false);
        }
        for (k, a) in r.body.iter().enumerate() {
            if s.uses[k] >= facts.len() || facts[s.uses[k]] != a.ground(p.width, &s.env) {
                return Ok(false);
            }
        }
        facts.push(r.head.ground(p.width, &s.env));
    }
    Ok(facts[st.public.len() + st.secret_count + ev.goal_step] == st.goal)
}

fn value(b: &mut Builder, bits: usize, v: Option<u32>) -> Lin {
    (0..bits).fold(Lin::default(), |acc, i| {
        let x = b.fresh(v.map(|v| (v >> i) & 1 == 1));
        acc.add(&x.scale(1 << i))
    })
}

/// A one-hot selector of `n` entries with entry `pick` set.
fn one_hot(b: &mut Builder, n: usize, pick: Option<usize>) -> Vec<Lin> {
    let s: Vec<Lin> = (0..n).map(|j| b.fresh(pick.map(|p| p == j))).collect();
    let sum = s.iter().fold(Lin::default(), |acc, x| acc.add(x));
    b.linear(sum, Lin::constant(1));
    s
}

/// `sum_j sel_j * x_j` as a fresh value of `bits` bits, for a one-hot `sel` and values `x_j`.
fn select(b: &mut Builder, bits: usize, sel: &[Lin], xs: &[Lin]) -> Lin {
    let v = b.val(&sel.iter().zip(xs).fold(Lin::default(), |acc, (s, x)| {
        // Only for the honest value: the selected entry.
        acc.add(&if b.val(s) == Some(1) { x.clone() } else { Lin::default() })
    }));
    let out = value(b, bits, v.map(|v| v as u32));
    let prods: Vec<(Lin, Lin)> = sel.iter().zip(xs).map(|(s, x)| (s.clone(), x.clone())).collect();
    b.quadratic(prods, out.clone());
    out
}

fn term(t: &Term, env: &[Lin]) -> Lin {
    match t {
        Term::Const(c) => Lin::constant(*c as i128),
        Term::Var(v) => env[*v].clone(),
    }
}

/// The statement as a system, with the witness when `ev` is given.
pub fn build(st: &Statement, ev: Option<&Evidence>) -> Result<(Bqs, Option<Vec<u8>>)> {
    let p = &st.program;
    p.validate()?;
    ensure!(st.bits >= 1 && st.bits <= 32, "bits must be in 1..=32");
    ensure!(st.steps >= 1 && !p.rules.is_empty(), "need a step and a rule");
    let fits = |x: u32| st.bits == 32 || x < (1 << st.bits);
    for (rel, args) in st.public.iter().chain(std::iter::once(&st.goal)) {
        ensure!(args.len() == p.width && fits(*rel) && args.iter().all(|a| fits(*a)), "a public fact or the goal is malformed");
    }
    for r in &p.rules {
        for a in std::iter::once(&r.head).chain(&r.body) {
            ensure!(fits(a.rel) && a.args.iter().all(|t| !matches!(t, Term::Const(c) if !fits(*c))), "a rule constant exceeds the value width");
        }
    }
    ensure!(!st.secret_rels.is_empty() || st.secret_count == 0, "secret facts need allowed relations");
    ensure!(st.secret_rels.iter().all(|r| fits(*r)), "a secret relation id exceeds the value width");
    // With no secret facts the system has nothing to hash, so the commitment must be the one of
    // the empty encoding; otherwise the system would accept what `holds` refuses.
    ensure!(st.secret_count > 0 || st.commitment == commit(p.width, &[]), "no secret facts, but the commitment is not that of the empty encoding");
    ensure!(p.max_body() == 0 || st.public.len() + st.secret_count > 0, "body atoms need at least one public or secret fact");
    if let Some(ev) = ev {
        if !holds(st, ev)? {
            bail!("the evidence is not a witness of the statement");
        }
    }
    let mut b = Builder::new(ev.is_some());
    let w = p.width;
    let bits = st.bits;
    // Facts as coordinate forms: relation id, then the width arguments.
    let mut facts: Vec<Vec<Lin>> = st
        .public
        .iter()
        .map(|(rel, args)| std::iter::once(*rel).chain(args.iter().copied()).map(|x| Lin::constant(x as i128)).collect())
        .collect();
    // Secret facts: a one-hot choice of allowed relation, values, and the commitment.
    let mut secret_bits: Vec<Lin> = vec![];
    for i in 0..st.secret_count {
        let fact = ev.map(|e| &e.secret[i]);
        let pick = fact.map(|(rel, _)| st.secret_rels.iter().position(|r| r == rel).unwrap());
        let sel = one_hot(&mut b, st.secret_rels.len(), pick);
        let rel = sel.iter().zip(&st.secret_rels).fold(Lin::default(), |acc, (s, r)| acc.add(&s.scale(*r as i128)));
        let mut coords = vec![rel.clone()];
        // The relation id as 32 bits for the commitment: a constant combination of selectors.
        for k in (0..32).rev() {
            let bit = sel.iter().zip(&st.secret_rels).fold(Lin::default(), |acc, (s, r)| if (r >> k) & 1 == 1 { acc.add(s) } else { acc });
            secret_bits.push(bit);
        }
        for j in 0..w {
            let raw: Vec<Lin> = (0..32).map(|k| if k < bits { b.fresh(fact.map(|(_, a)| (a[j] >> k) & 1 == 1)) } else { Lin::default() }).collect();
            secret_bits.extend(raw.iter().rev().cloned());
            coords.push(raw.iter().enumerate().fold(Lin::default(), |acc, (k, x)| acc.add(&x.scale(1 << k))));
        }
        facts.push(coords);
    }
    if st.secret_count > 0 {
        sha256::digest_eq(&mut b, &secret_bits, &st.commitment);
    }
    let nv = p.vars();
    let kmax = p.max_body();
    let mut step_facts: Vec<Vec<Lin>> = vec![];
    for t in 0..st.steps {
        let step = ev.map(|e| &e.derivation[t]);
        let s = one_hot(&mut b, p.rules.len(), step.map(|x| x.rule));
        let env: Vec<Lin> = (0..nv).map(|v| value(&mut b, bits, step.map(|x| x.env[v]))).collect();
        // Body slots: each selects one earlier fact.
        let earlier: Vec<Vec<Lin>> = facts.iter().chain(&step_facts).cloned().collect();
        let mut sel_facts = vec![];
        for k in 0..kmax {
            let pick = step.and_then(|x| (k < p.rules[x.rule].body.len()).then_some(x.uses[k])).or(step.map(|_| 0));
            let sigma = one_hot(&mut b, earlier.len(), pick);
            let coords: Vec<Lin> = (0..=w)
                .map(|x| {
                    let col: Vec<Lin> = earlier.iter().map(|f| f[x].clone()).collect();
                    select(&mut b, bits, &sigma, &col)
                })
                .collect();
            sel_facts.push(coords);
        }
        // Each rule, when selected, matches its body atoms.
        for (r, rule) in p.rules.iter().enumerate() {
            for (k, a) in rule.body.iter().enumerate() {
                let want: Vec<Lin> = std::iter::once(Lin::constant(a.rel as i128))
                    .chain((0..w).map(|j| term(&a.args.get(j).copied().unwrap_or(Term::Const(0)), &env)))
                    .collect();
                for x in 0..=w {
                    b.quadratic(vec![(s[r].clone(), sel_facts[k][x].sub(&want[x]))], Lin::default());
                }
            }
        }
        // The step's fact is the selected rule's head.
        let mut fact = vec![];
        for x in 0..=w {
            let heads: Vec<Lin> = p
                .rules
                .iter()
                .map(|rule| if x == 0 { Lin::constant(rule.head.rel as i128) } else { term(&rule.head.args.get(x - 1).copied().unwrap_or(Term::Const(0)), &env) })
                .collect();
            fact.push(select(&mut b, bits, &s, &heads));
        }
        step_facts.push(fact);
    }
    // The goal is one of the steps' facts.
    let g = one_hot(&mut b, st.steps, ev.map(|e| e.goal_step));
    let goal: Vec<i128> = std::iter::once(st.goal.0).chain(st.goal.1.iter().copied()).map(|x| x as i128).collect();
    for x in 0..=w {
        let col: Vec<Lin> = step_facts.iter().map(|f| f[x].clone()).collect();
        let picked = select(&mut b, bits, &g, &col);
        b.linear(picked, Lin::constant(goal[x]));
    }
    Ok(b.finish())
}
