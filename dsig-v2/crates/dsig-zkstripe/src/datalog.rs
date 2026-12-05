//! A small stratified Datalog evaluator and the call tree's authorization program.
//!
//! Rules are range-restricted (every variable of a head, a negated atom or a comparison occurs in
//! a positive body atom) and stratified (a predicate negated in a rule lives in a strictly lower
//! stratum than the rule's head); [`Program::new`] refuses anything else. Each stratum is
//! evaluated to its least fixpoint, lowest first, so negation reads a completed relation.
//!
//! [`authorization_program`] is evaluated over public facts only: the clear Hop-1 fields, the
//! Hop-2 manifest values and the public action. The one premise about private bytes,
//! `no_secret_window`, is asserted by the verifier only after the Hop-3 `exfil` proof verifies.

use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Value {
    Int(u64),
    Text(Vec<u8>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Term {
    Var(&'static str),
    Val(Value),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Atom {
    pub pred: &'static str,
    pub args: Vec<Term>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Literal {
    Pos(Atom),
    Neg(Atom),
    /// Integer `a <= b`.
    Le(Term, Term),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Rule {
    pub head: Atom,
    pub body: Vec<Literal>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DatalogError {
    /// A variable of the head, a negation or a comparison is not bound by a positive atom.
    Unsafe { rule: usize, var: &'static str },
    /// A predicate depends negatively on itself through a cycle.
    NotStratifiable { pred: &'static str },
    Arity { pred: &'static str },
}

pub type Tuple = Vec<Value>;
pub type Facts = BTreeMap<&'static str, BTreeSet<Tuple>>;

pub struct Program {
    rules: Vec<Rule>,
    strata: Vec<Vec<usize>>,
}

fn vars_of(t: &Term) -> Option<&'static str> {
    match t {
        Term::Var(v) => Some(v),
        Term::Val(_) => None,
    }
}

impl Program {
    pub fn new(rules: Vec<Rule>) -> Result<Self, DatalogError> {
        let mut arity: BTreeMap<&'static str, usize> = BTreeMap::new();
        for (i, r) in rules.iter().enumerate() {
            let bound: BTreeSet<&'static str> = r
                .body
                .iter()
                .filter_map(|l| if let Literal::Pos(a) = l { Some(a) } else { None })
                .flat_map(|a| a.args.iter().filter_map(vars_of))
                .collect();
            let mut need: Vec<&'static str> = r.head.args.iter().filter_map(vars_of).collect();
            for l in &r.body {
                match l {
                    Literal::Neg(a) => need.extend(a.args.iter().filter_map(vars_of)),
                    Literal::Le(a, b) => need.extend([a, b].into_iter().filter_map(vars_of)),
                    Literal::Pos(_) => {}
                }
            }
            if let Some(v) = need.into_iter().find(|v| !bound.contains(v)) {
                return Err(DatalogError::Unsafe { rule: i, var: v });
            }
            let atoms = core::iter::once(&r.head).chain(r.body.iter().filter_map(|l| match l {
                Literal::Pos(a) | Literal::Neg(a) => Some(a),
                Literal::Le(..) => None,
            }));
            for a in atoms {
                if *arity.entry(a.pred).or_insert(a.args.len()) != a.args.len() {
                    return Err(DatalogError::Arity { pred: a.pred });
                }
            }
        }
        // stratum(head) >= stratum(pos dep), > stratum(neg dep); iterate to a fixpoint, bounded
        // by the number of predicates (a longer climb means a negative cycle).
        let preds: BTreeSet<&'static str> = arity.keys().copied().collect();
        let mut stratum: BTreeMap<&'static str, usize> = preds.iter().map(|p| (*p, 0)).collect();
        loop {
            let mut changed = false;
            for r in &rules {
                for l in &r.body {
                    let (dep, strict) = match l {
                        Literal::Pos(a) => (a.pred, false),
                        Literal::Neg(a) => (a.pred, true),
                        Literal::Le(..) => continue,
                    };
                    let need = stratum[dep] + strict as usize;
                    if stratum[r.head.pred] < need {
                        if need > preds.len() {
                            return Err(DatalogError::NotStratifiable { pred: r.head.pred });
                        }
                        stratum.insert(r.head.pred, need);
                        changed = true;
                    }
                }
            }
            if !changed {
                break;
            }
        }
        let top = stratum.values().copied().max().unwrap_or(0);
        let strata = (0..=top).map(|s| (0..rules.len()).filter(|&i| stratum[rules[i].head.pred] == s).collect()).collect();
        Ok(Self { rules, strata })
    }

    /// The least model of the program over `edb`, stratum by stratum.
    pub fn evaluate(&self, mut facts: Facts) -> Facts {
        for stratum in &self.strata {
            loop {
                let mut new: Vec<(&'static str, Tuple)> = Vec::new();
                for &i in stratum {
                    let r = &self.rules[i];
                    for env in solve(&r.body, &facts, BTreeMap::new()) {
                        let t: Tuple = r.head.args.iter().map(|a| ground(a, &env)).collect();
                        if !facts.get(r.head.pred).is_some_and(|s| s.contains(&t)) {
                            new.push((r.head.pred, t));
                        }
                    }
                }
                if new.is_empty() {
                    break;
                }
                for (p, t) in new {
                    facts.entry(p).or_default().insert(t);
                }
            }
        }
        facts
    }
}

type Env = BTreeMap<&'static str, Value>;

fn ground(t: &Term, env: &Env) -> Value {
    match t {
        Term::Var(v) => env[v].clone(),
        Term::Val(x) => x.clone(),
    }
}

fn unify(args: &[Term], tuple: &[Value], mut env: Env) -> Option<Env> {
    for (a, v) in args.iter().zip(tuple) {
        match a {
            Term::Val(x) if x != v => return None,
            Term::Val(_) => {}
            Term::Var(n) => match env.get(n) {
                Some(x) if x != v => return None,
                Some(_) => {}
                None => {
                    env.insert(n, v.clone());
                }
            },
        }
    }
    Some(env)
}

/// Positive atoms first (they bind), then negations and comparisons on the bound environment.
fn solve(body: &[Literal], facts: &Facts, env: Env) -> Vec<Env> {
    let empty = BTreeSet::new();
    let mut envs = vec![env];
    for l in body.iter().filter(|l| matches!(l, Literal::Pos(_))) {
        let Literal::Pos(a) = l else { unreachable!() };
        let rel = facts.get(a.pred).unwrap_or(&empty);
        envs = envs.into_iter().flat_map(|e| rel.iter().filter_map(move |t| unify(&a.args, t, e.clone()))).collect();
    }
    envs.retain(|e| {
        body.iter().all(|l| match l {
            Literal::Pos(_) => true,
            Literal::Neg(a) => {
                let t: Tuple = a.args.iter().map(|x| ground(x, e)).collect();
                !facts.get(a.pred).is_some_and(|s| s.contains(&t))
            }
            Literal::Le(a, b) => matches!((ground(a, e), ground(b, e)), (Value::Int(x), Value::Int(y)) if x <= y),
        })
    });
    envs
}

fn v(n: &'static str) -> Term {
    Term::Var(n)
}

fn text(s: &[u8]) -> Term {
    Term::Val(Value::Text(s.to_vec()))
}

fn atom(pred: &'static str, args: Vec<Term>) -> Atom {
    Atom { pred, args }
}

fn pos(pred: &'static str, args: Vec<Term>) -> Literal {
    Literal::Pos(atom(pred, args))
}

/// The authorization program. EDB predicates:
/// `resp_text(key, text)`, `resp_uint(key, n)` (clear top-level Hop-1 fields),
/// `policy_cap(n)`, `policy_kind(kind)` (Hop 2), `action(kind, amount, recipient, charge)`,
/// `outbound(call)` and `no_secret_window(call)` (Hop 3; the latter only once the `exfil` proof
/// verified).
pub fn authorization_program() -> Program {
    let action = || pos("action", vec![v("K"), v("N"), v("R"), v("C")]);
    let rules = vec![
        Rule { head: atom("charge_amount", vec![v("A")]), body: vec![pos("resp_uint", vec![text(b"amount"), v("A")])] },
        Rule { head: atom("charge_id", vec![v("C")]), body: vec![pos("resp_text", vec![text(b"charge"), v("C")])] },
        Rule { head: atom("customer", vec![v("R")]), body: vec![pos("resp_text", vec![text(b"customer"), v("R")])] },
        Rule {
            head: atom("dispute_open", vec![]),
            body: vec![pos("resp_text", vec![text(b"status"), text(b"needs_response")])],
        },
        Rule {
            head: atom("within_cap", vec![v("N")]),
            body: vec![action(), pos("policy_cap", vec![v("Cap")]), Literal::Le(v("N"), v("Cap"))],
        },
        Rule {
            head: atom("within_charge", vec![v("N")]),
            body: vec![action(), pos("charge_amount", vec![v("A")]), Literal::Le(v("N"), v("A"))],
        },
        Rule { head: atom("leaks", vec![v("X")]), body: vec![pos("outbound", vec![v("X")]), Literal::Neg(atom("no_secret_window", vec![v("X")]))] },
        Rule {
            head: atom("authorized", vec![v("K"), v("N"), v("R"), v("C")]),
            body: vec![
                action(),
                pos("policy_kind", vec![v("K")]),
                pos("within_cap", vec![v("N")]),
                pos("within_charge", vec![v("N")]),
                pos("customer", vec![v("R")]),
                pos("charge_id", vec![v("C")]),
                pos("dispute_open", vec![]),
                pos("outbound", vec![v("X")]),
                Literal::Neg(atom("leaks", vec![v("X")])),
            ],
        },
    ];
    Program::new(rules).expect("authorization program is safe and stratified")
}

/// The premises of `authorized` that fail for an action, by name (for refusal messages).
pub fn missing_premises(facts: &Facts) -> Vec<&'static str> {
    ["within_cap", "within_charge", "customer", "charge_id", "dispute_open", "policy_kind", "action", "outbound"]
        .into_iter()
        .filter(|p| facts.get(p).is_none_or(|s| s.is_empty()))
        .chain(facts.get("leaks").is_some_and(|s| !s.is_empty()).then_some("not leaks"))
        .collect()
}
