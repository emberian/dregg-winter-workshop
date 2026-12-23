//! A run of a linear Horn program, proved in zero knowledge, and the heap machine on top of it.
//!
//! **Relation** (`Dsig.Horn.Linear.Reaches`): linear rules (persistent premises read from a public
//! EDB, linear premises consumed, conclusions produced) take a public initial multiset of facts to
//! exactly a public final one. **Descriptor** (`Dsig.Horn.Linear.compileLinearDescriptor`, sound
//! by `Dsig.Horn.Linear.linearDescriptor_sound`): one step table, one LinMem bus `lin` carrying
//! `(fact, birth)` tokens, a before-bound per consumed slot that keeps births at most the step,
//! and LogUp lookups of persistent premises into the public `edb` table. The run stays private.
//!
//! [`HeapCertificate`] is the heap machine of `Dsig.Horn.Heap` through that descriptor
//! (`Dsig.Horn.Heap.heapDescriptor_sound`): the statement is a program and two machine states, the
//! claim is that the program runs from one to the other with every heap access on an allocated
//! cell.
//!
//! The program comes from the manifest Lean writes next to the descriptor
//! (`lean/scripts/LinearFixtures.lean`, `<name>.lprog`), loaded under its pin.

use crate::datalog::{Atom, Columns, Fact, Term, edb_rows};
use crate::pinned::load_user;
use dsig_field::keccak::turboshake256;
use dsig_field::rng::XofRng;
use dsig_field::{Fp, Transcript};
use dsig_field::dcbor::{self, Cbor};
use std::collections::{HashMap, HashSet};
use dsig_piop::{PiopDescriptor, PublicInputs, Witness, ZkPiopProof, ZkVerifyError, prove_zk, verify_zk_closed};

pub const PROTOCOL: &[u8] = b"dsig-certs/linear";

/// TurboSHAKE256 domain of the manifest pin (`Dsig.Horn.Linear.linearManifestPinDomain`).
pub const MANIFEST_PIN_DOMAIN: u8 = 0x24;

pub fn manifest_pin(manifest: &str) -> [u8; 32] {
    let mut out = [0u8; 32];
    turboshake256(manifest.as_bytes(), MANIFEST_PIN_DOMAIN, &mut out);
    out
}

const P: u64 = dsig_field::fp::P;

/// `Dsig.Horn.Linear.LRule`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LRule {
    pub pers: Vec<Atom>,
    pub cons: Vec<Atom>,
    pub prod: Vec<Atom>,
}

/// A linear program and its circuit dimensions (`Dsig.Horn.Linear.LinearCircuit`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LinearProgram {
    pub width: usize,
    pub vars: usize,
    pub pers_slots: usize,
    pub cons_slots: usize,
    pub prod_slots: usize,
    pub log_steps: u32,
    pub log_io: u32,
    pub log_edb: u32,
    pub log_range: u32,
    pub rules: Vec<LRule>,
}

fn num<T: std::str::FromStr>(w: Option<&str>, what: &str) -> Result<T, String> {
    w.ok_or_else(|| format!("missing {what}"))?.parse().map_err(|_| format!("bad {what}"))
}

fn term(s: &str) -> Result<Term, String> {
    match s.split_at_checked(1) {
        Some(("v", n)) => n.parse().map(Term::Var).map_err(|_| format!("bad term {s}")),
        Some(("c", n)) => n.parse().map(Term::Const).map_err(|_| format!("bad term {s}")),
        _ => Err(format!("bad term {s}")),
    }
}

impl LinearProgram {
    /// Parses `Dsig.Horn.Linear.linearManifest`.
    pub fn from_manifest(text: &str) -> Result<Self, String> {
        let mut lines = text.lines();
        if lines.next() != Some("linear v1") {
            return Err("not a linear v1 manifest".into());
        }
        let mut field = |name: &str, n: usize| -> Result<Vec<String>, String> {
            let l = lines.next().ok_or_else(|| format!("missing {name}"))?;
            let mut w = l.split(' ');
            if w.next() != Some(name) {
                return Err(format!("expected {name}"));
            }
            let v: Vec<String> = w.map(String::from).collect();
            if v.len() != n {
                return Err(format!("{name} takes {n} numbers"));
            }
            Ok(v)
        };
        let width: usize = num(field("width", 1)?.first().map(String::as_str), "width")?;
        let vars: usize = num(field("vars", 1)?.first().map(String::as_str), "vars")?;
        let s = field("slots", 3)?;
        let g = |v: &Vec<String>, i: usize, what: &str| num::<u64>(v.get(i).map(String::as_str), what);
        let (pers_slots, cons_slots, prod_slots) =
            (g(&s, 0, "slots")? as usize, g(&s, 1, "slots")? as usize, g(&s, 2, "slots")? as usize);
        let l = field("logs", 4)?;
        let (log_steps, log_io, log_edb, log_range) =
            (g(&l, 0, "logs")? as u32, g(&l, 1, "logs")? as u32, g(&l, 2, "logs")? as u32, g(&l, 3, "logs")? as u32);
        let mut rules: Vec<LRule> = Vec::new();
        for line in lines {
            let mut w = line.split_whitespace();
            let kind = w.next().ok_or("empty line")?;
            if line == "rule" {
                rules.push(LRule { pers: vec![], cons: vec![], prod: vec![] });
                continue;
            }
            let r = rules.last_mut().ok_or("atom before any rule")?;
            let rel: u64 = num(w.next(), "relation")?;
            let args = w.map(term).collect::<Result<Vec<_>, _>>()?;
            let a = Atom { rel, args };
            match kind {
                "pers" => r.pers.push(a),
                "cons" => r.cons.push(a),
                "prod" => r.prod.push(a),
                _ => return Err(format!("unknown line {kind}")),
            }
        }
        let p = Self { width, vars, pers_slots, cons_slots, prod_slots, log_steps, log_io, log_edb, log_range, rules };
        p.check()?;
        Ok(p)
    }

    /// `LinearCircuit.wf`. [`Self::from_manifest`] checks it; every function taking a program
    /// checks it again, since the fields are public.
    pub fn check(&self) -> Result<(), String> {
        if self.rules.len() as u64 >= P {
            return Err("too many rules".into());
        }
        let logs = [self.log_steps, self.log_io, self.log_edb, self.log_range];
        if logs.iter().any(|&l| !(1..=24).contains(&l)) {
            return Err("table sizes out of range".into());
        }
        for r in &self.rules {
            if r.pers.len() > self.pers_slots || r.cons.len() > self.cons_slots || r.prod.len() > self.prod_slots {
                return Err("a rule has more atoms than slots".into());
            }
            for a in r.pers.iter().chain(&r.cons).chain(&r.prod) {
                if a.rel >= P || a.args.len() > self.width {
                    return Err("atom out of range".into());
                }
                for t in &a.args {
                    match *t {
                        Term::Var(v) if v >= self.vars => return Err("variable out of range".into()),
                        Term::Const(c) if c >= P => return Err("constant out of range".into()),
                        _ => {}
                    }
                }
            }
        }
        Ok(())
    }

    /// `Atom.ground width env`.
    pub fn ground(&self, a: &Atom, env: &[u64]) -> Fact {
        let args = (0..self.width)
            .map(|j| match a.args.get(j).copied().unwrap_or(Term::Const(0)) {
                Term::Const(c) => c,
                Term::Var(v) => env[v],
            })
            .collect();
        Fact { rel: a.rel, args }
    }

    fn check_fact(&self, f: &Fact) -> Result<(), String> {
        if f.args.len() != self.width || f.rel >= P || f.args.iter().any(|&x| x >= P) {
            return Err(format!("fact {f:?} does not fit the circuit"));
        }
        Ok(())
    }
}

/// One step of a run: a rule and the values of its variables.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Firing {
    pub rule: usize,
    pub env: Vec<u64>,
}

/// A step's row with the births of the tokens it consumes, slot by slot.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Row {
    pub firing: Firing,
    pub births: Vec<u64>,
}

/// Replays `firings` on `init` as multiset rewriting with births (initial tokens at `0`, step
/// `t`'s products at `t + 1`): each consumed fact takes a live token, each persistent premise must
/// be in `edb`, and the tokens left must be exactly `fin`. Returns the rows and, for each final
/// fact in order, the birth of the token it takes.
pub fn replay(p: &LinearProgram, edb: &[Fact], init: &[Fact], fin: &[Fact], firings: &[Firing])
    -> Result<(Vec<Row>, Vec<u64>), String> {
    p.check()?;
    if firings.len() > 1 << p.log_steps {
        return Err(format!("{} steps, the circuit has {}", firings.len(), 1u64 << p.log_steps));
    }
    fn take(live: &mut HashMap<Fact, Vec<u64>>, g: &Fact) -> Option<u64> {
        let v = live.get_mut(g)?;
        let b = v.pop();
        if v.is_empty() {
            live.remove(g);
        }
        b
    }
    let edb: HashSet<&Fact> = edb.iter().collect();
    // live tokens: fact -> births of its live copies
    let mut live: HashMap<Fact, Vec<u64>> = HashMap::new();
    for f in init {
        live.entry(f.clone()).or_default().push(0);
    }
    let mut rows = Vec::new();
    for (t, f) in firings.iter().enumerate() {
        let r = p.rules.get(f.rule).ok_or("no such rule")?;
        if f.env.len() != p.vars || f.env.iter().any(|&x| x >= P) {
            return Err("environment does not fit the circuit".into());
        }
        for a in &r.pers {
            let g = p.ground(a, &f.env);
            if !edb.contains(&g) {
                return Err(format!("step {t}: persistent premise {g:?} is not in the EDB"));
            }
        }
        let mut births = Vec::new();
        for a in &r.cons {
            let g = p.ground(a, &f.env);
            let b = take(&mut live, &g).ok_or_else(|| format!("step {t}: no live {g:?} to consume"))?;
            // the `born` bound: `t - b` must lie in the range table
            if t as u64 - b >= 1 << p.log_range {
                return Err(format!("step {t}: consumes a token born at {b}, past the range table"));
            }
            births.push(b);
        }
        for a in &r.prod {
            live.entry(p.ground(a, &f.env)).or_default().push(t as u64 + 1);
        }
        rows.push(Row { firing: f.clone(), births });
    }
    let mut fin_births = Vec::new();
    for g in fin {
        fin_births.push(take(&mut live, g).ok_or_else(|| format!("the run does not end with {g:?}"))?);
    }
    let left: usize = live.values().map(Vec::len).sum();
    if left > 0 {
        return Err(format!("the run ends with {left} facts the final state does not list"));
    }
    Ok((rows, fin_births))
}

/// The public columns: they depend only on the EDB, the initial and the final facts (in order).
pub fn public_columns(p: &LinearProgram, edb: &[Fact], init: &[Fact], fin: &[Fact]) -> Result<Columns, String> {
    p.check()?;
    let w = p.width;
    let io = 1usize << p.log_io;
    let ne = 1usize << p.log_edb;
    if init.len() > io || fin.len() > io {
        return Err(format!("{} initial and {} final facts, the circuit has {io} rows", init.len(), fin.len()));
    }
    if edb.len() > ne {
        return Err(format!("{} EDB facts, the circuit has {ne} rows", edb.len()));
    }
    for f in edb.iter().chain(init).chain(fin) {
        p.check_fact(f)?;
    }
    let mut out: Columns = Vec::new();
    let mut table = |t: &str, flag: &str, rel: &str, arg: &str, facts: &[Fact], n: usize| {
        let at = |r: usize, f: &dyn Fn(&Fact) -> u64| facts.get(r).map_or(0, f);
        out.push((t.into(), flag.into(), (0..n).map(|r| at(r, &|_| 1)).collect()));
        out.push((t.into(), rel.into(), (0..n).map(|r| at(r, &|f| f.rel)).collect()));
        for j in 0..w {
            out.push((t.into(), format!("{arg}{j}"), (0..n).map(|r| at(r, &|f| f.args[j])).collect()));
        }
    };
    table("init", "iv", "irel", "ia", init, io);
    table("final", "fv", "frel", "fa", fin, io);
    table("edb", "dv", "drel", "da", edb, ne);
    Ok(out)
}

/// The committed columns of `rows` (steps in order, then idle rows) and the final births. Lays
/// out whatever it is given, including rows that are not a run (a birth after its step or past the
/// range table is left out of the range counts, so the proof will not verify): [`replay`] is what
/// makes the rows a run.
pub fn assemble(p: &LinearProgram, edb: &[Fact], rows: &[Row], fin_births: &[u64]) -> Result<Columns, String> {
    p.check()?;
    let w = p.width;
    let t_rows = 1usize << p.log_steps;
    let io = 1usize << p.log_io;
    let ne = 1usize << p.log_edb;
    let rt = 1usize << p.log_range;
    if rows.len() > t_rows || fin_births.len() > io {
        return Err("too many rows".into());
    }
    for (t, r) in rows.iter().enumerate() {
        let rule = p.rules.get(r.firing.rule).ok_or_else(|| format!("row {t}: no such rule"))?;
        if r.firing.env.len() != p.vars || r.births.len() != rule.cons.len() {
            return Err(format!("row {t}: environment or births do not fit the rule"));
        }
    }
    let row = |t: usize| rows.get(t);
    let rule = |t: usize| row(t).map(|r| &p.rules[r.firing.rule]);
    let col = |f: &dyn Fn(usize) -> u64| (0..t_rows).map(f).collect::<Vec<_>>();
    let slot = |t: usize, pick: fn(&LRule) -> &Vec<Atom>, k: usize| -> Option<Fact> {
        let r = row(t)?;
        pick(rule(t)?).get(k).map(|a| p.ground(a, &r.firing.env))
    };
    let mut out: Columns = Vec::new();
    let mut push = |t: &str, c: String, v: Vec<u64>| out.push((t.into(), c, v));
    for i in 0..p.rules.len() {
        push("step", format!("r{i}"), col(&|t| row(t).is_some_and(|r| r.firing.rule == i) as u64));
    }
    for v in 0..p.vars {
        push("step", format!("x{v}"), col(&|t| row(t).map_or(0, |r| r.firing.env[v])));
    }
    let families: [(&str, &str, &str, fn(&LRule) -> &Vec<Atom>, usize); 3] = [
        ("e", "er", "ea", |r| &r.pers, p.pers_slots),
        ("c", "cr", "ca", |r| &r.cons, p.cons_slots),
        ("p", "pr", "pa", |r| &r.prod, p.prod_slots),
    ];
    for (flag, rel, arg, pick, n) in families {
        for k in 0..n {
            push("step", format!("{flag}{k}"), col(&|t| slot(t, pick, k).is_some() as u64));
            push("step", format!("{rel}{k}"), col(&|t| slot(t, pick, k).map_or(0, |f| f.rel)));
            for j in 0..w {
                push("step", format!("{arg}{k}_{j}"), col(&|t| slot(t, pick, k).map_or(0, |f| f.args[j])));
            }
        }
    }
    for k in 0..p.cons_slots {
        push("step", format!("cq{k}"), col(&|t| row(t).and_then(|r| r.births.get(k).copied()).unwrap_or(0)));
    }
    let mut q = vec![0u64; io];
    q[..fin_births.len()].copy_from_slice(fin_births);
    push("final", "q".into(), q);
    let edb_row = edb_rows(edb);
    for k in 0..p.pers_slots {
        let mut m = vec![0u64; ne];
        for t in 0..rows.len() {
            if let Some(f) = slot(t, |r| &r.pers, k) {
                let j = *edb_row.get(&f).ok_or("a persistent premise is not in the EDB")?;
                m[j] += 1;
            }
        }
        push("edb", format!("m{k}"), m);
    }
    for k in 0..p.cons_slots {
        let mut n = vec![0u64; rt];
        for (t, r) in rows.iter().enumerate() {
            if let Some(&b) = r.births.get(k) {
                // `t + 1 - b - 1`: in range exactly when the token was born no later than the step
                if let Some(gap) = (t as u64).checked_sub(b).filter(|&g| (g as usize) < rt) {
                    n[gap as usize] += 1;
                }
            }
        }
        push("rng", format!("n{k}"), n);
    }
    Ok(out)
}

// ---- the descriptor, recompiled from the manifest ----

fn txt(s: &str) -> Cbor {
    Cbor::Text(s.as_bytes().to_vec())
}

fn map(kvs: Vec<(&str, Cbor)>) -> Cbor {
    Cbor::Map(kvs.into_iter().map(|(k, v)| (txt(k), v)).collect())
}

fn col(n: &str) -> Cbor {
    Cbor::Array(vec![txt("col"), txt(n)])
}

fn cnst(c: u64) -> Cbor {
    Cbor::Array(vec![txt("const"), Cbor::Uint(c)])
}

fn op(name: &str, xs: Vec<Cbor>) -> Cbor {
    let mut v = vec![txt(name)];
    v.extend(xs);
    Cbor::Array(v)
}

fn sub(a: Cbor, b: Cbor) -> Cbor {
    op("sub", vec![a, b])
}

/// `Dsig.Emit.Datalog.sumE`.
fn sum_e(mut xs: Vec<Cbor>) -> Cbor {
    match xs.len() {
        0 => cnst(0),
        1 => xs.remove(0),
        _ => op("add", xs),
    }
}

fn gate(name: &str, table: &str, expr: Cbor) -> Cbor {
    map(vec![("expr", expr), ("name", txt(name)), ("table", txt(table))])
}

fn bool_gate(name: &str, table: &str, c: &str) -> Cbor {
    gate(name, table, op("mul", vec![col(c), sub(cnst(1), col(c))]))
}

/// `guarded`: `sel · e = 0` on the step table.
fn guarded(name: &str, sel: &str, e: Cbor) -> Cbor {
    gate(name, "step", op("mul", vec![col(sel), e]))
}

fn column(kind: &str, name: &str) -> Cbor {
    match kind {
        "index" => map(vec![("kind", txt("preprocessed")), ("name", txt(name)), ("values", txt("index"))]),
        k => map(vec![("kind", txt(k)), ("name", txt(name))]),
    }
}

fn table(name: &str, log_rows: u32, columns: Vec<Cbor>) -> Cbor {
    map(vec![("name", txt(name)), ("columns", Cbor::Array(columns)), ("log_rows", Cbor::Uint(log_rows as u64))])
}

/// `tup rel arg w last`.
fn tup(rel: &str, arg: &dyn Fn(usize) -> String, w: usize, last: Vec<Cbor>) -> Vec<Cbor> {
    let mut v = vec![col(rel)];
    v.extend((0..w).map(|j| col(&arg(j))));
    v.extend(last);
    v
}

fn term_expr(t: Term) -> Cbor {
    match t {
        Term::Const(c) => cnst(c),
        Term::Var(v) => col(&format!("x{v}")),
    }
}

fn canon(c: Cbor) -> Cbor {
    match c {
        Cbor::Array(xs) => Cbor::Array(xs.into_iter().map(canon).collect()),
        Cbor::Map(kvs) => {
            let mut pairs: Vec<(Vec<u8>, Cbor, Cbor)> = kvs
                .into_iter()
                .map(|(k, v)| {
                    let k = canon(k);
                    let mut kb = Vec::new();
                    dcbor::encode(&k, &mut kb);
                    (kb, k, canon(v))
                })
                .collect();
            pairs.sort_by(|a, b| a.0.cmp(&b.0));
            Cbor::Map(pairs.into_iter().map(|(_, k, v)| (k, v)).collect())
        }
        other => other,
    }
}

/// `Dsig.Horn.Linear.compileLinearDescriptor`, rebuilt from the manifest: canonical dCBOR bytes
/// and the descriptor pin (`TurboSHAKE256`, domain `0x21`). [`LinearCircuit::load`] requires the
/// loaded descriptor's pin to be this one, so the program the manifest states is the program the
/// descriptor checks.
pub fn compile_descriptor(p: &LinearProgram) -> Result<(Vec<u8>, [u8; 32]), String> {
    p.check()?;
    let w = p.width;
    let nr = p.rules.len();
    let cc = |f: &dyn Fn(usize) -> String, n: usize| (0..n).map(|j| column("committed", &f(j))).collect::<Vec<_>>();
    let pc = |f: &dyn Fn(usize) -> String, n: usize| (0..n).map(|j| column("public", &f(j))).collect::<Vec<_>>();
    let mut step = vec![column("index", "t")];
    step.extend(cc(&|i| format!("r{i}"), nr));
    step.extend(cc(&|v| format!("x{v}"), p.vars));
    for k in 0..p.pers_slots {
        step.extend([column("committed", &format!("e{k}")), column("committed", &format!("er{k}"))]);
        step.extend(cc(&|j| format!("ea{k}_{j}"), w));
    }
    for k in 0..p.cons_slots {
        step.extend([column("committed", &format!("c{k}")), column("committed", &format!("cr{k}")), column("committed", &format!("cq{k}"))]);
        step.extend(cc(&|j| format!("ca{k}_{j}"), w));
    }
    for k in 0..p.prod_slots {
        step.extend([column("committed", &format!("p{k}")), column("committed", &format!("pr{k}"))]);
        step.extend(cc(&|j| format!("pa{k}_{j}"), w));
    }
    let mut init = vec![column("public", "iv"), column("public", "irel")];
    init.extend(pc(&|j| format!("ia{j}"), w));
    let mut fin = vec![column("public", "fv"), column("public", "frel")];
    fin.extend(pc(&|j| format!("fa{j}"), w));
    fin.push(column("committed", "q"));
    let mut edb = vec![column("public", "dv"), column("public", "drel")];
    edb.extend(pc(&|j| format!("da{j}"), w));
    edb.extend(cc(&|k| format!("m{k}"), p.pers_slots));
    let mut rng = vec![column("index", "v")];
    rng.extend(cc(&|k| format!("n{k}"), p.cons_slots));
    let tables = vec![
        table("step", p.log_steps, step),
        table("init", p.log_io, init),
        table("final", p.log_io, fin),
        table("edb", p.log_edb, edb),
        table("rng", p.log_range, rng),
    ];

    let fams: [(&str, fn(&LRule) -> &Vec<Atom>, usize, &str, &str); 3] = [
        ("e", |r| &r.pers, p.pers_slots, "er", "ea"),
        ("c", |r| &r.cons, p.cons_slots, "cr", "ca"),
        ("p", |r| &r.prod, p.prod_slots, "pr", "pa"),
    ];
    let mut gates = Vec::new();
    gates.extend((0..nr).map(|i| bool_gate(&format!("bool_r{i}"), "step", &format!("r{i}"))));
    for (f, _, n, _, _) in fams {
        gates.extend((0..n).map(|k| bool_gate(&format!("bool_{f}{k}"), "step", &format!("{f}{k}"))));
    }
    gates.push(bool_gate("bool_iv", "init", "iv"));
    gates.push(bool_gate("bool_fv", "final", "fv"));
    gates.push(bool_gate("bool_dv", "edb", "dv"));
    let sel_sum = || sum_e((0..nr).map(|i| col(&format!("r{i}"))).collect());
    for (f, _, n, _, _) in fams {
        for k in 0..n {
            gates.push(gate(&format!("idle_{f}{k}"), "step", op("mul", vec![sub(cnst(1), sel_sum()), col(&format!("{f}{k}"))])));
        }
    }
    for (i, r) in p.rules.iter().enumerate() {
        for (f, pick, n, _, _) in fams {
            for k in 0..n {
                let used = (k < pick(r).len()) as u64;
                gates.push(guarded(&format!("g{i}_{f}{k}"), &format!("r{i}"), sub(col(&format!("{f}{k}")), cnst(used))));
            }
        }
    }
    for (i, r) in p.rules.iter().enumerate() {
        for (f, pick, _, rel, arg) in fams {
            for (k, a) in pick(r).iter().enumerate() {
                let sel = format!("r{i}");
                gates.push(guarded(&format!("g{i}_{f}{k}r"), &sel, sub(col(&format!("{rel}{k}")), cnst(a.rel))));
                for j in 0..w {
                    let t = a.args.get(j).copied().unwrap_or(Term::Const(0));
                    gates.push(guarded(&format!("g{i}_{f}{k}a{j}"), &sel, sub(col(&format!("{arg}{k}_{j}")), term_expr(t))));
                }
            }
        }
    }

    let pulls = (0..p.pers_slots)
        .map(|k| {
            let mut st = vec![cnst(1)];
            st.extend(tup(&format!("er{k}"), &|j| format!("ea{k}_{j}"), w, vec![]));
            let mut tt = vec![col("dv")];
            tt.extend(tup("drel", &|j| format!("da{j}"), w, vec![]));
            map(vec![
                ("name", txt(&format!("pers{k}"))),
                ("source", txt("step")),
                ("target", txt("edb")),
                ("selector", col(&format!("e{k}"))),
                ("multiplicity", txt(&format!("m{k}"))),
                ("source_tuple", Cbor::Array(st)),
                ("target_tuple", Cbor::Array(tt)),
            ])
        })
        .collect();
    let term = |opn: &str, tbl: &str, mult: Cbor, tuple: Vec<Cbor>| {
        map(vec![("op", txt(opn)), ("table", txt(tbl)), ("tuple", Cbor::Array(tuple)), ("multiplicity", mult)])
    };
    let birth = || op("add", vec![col("t"), cnst(1)]);
    let mut terms = vec![term("push", "init", col("iv"), tup("irel", &|j| format!("ia{j}"), w, vec![cnst(0)]))];
    for k in 0..p.prod_slots {
        terms.push(term("push", "step", col(&format!("p{k}")), tup(&format!("pr{k}"), &|j| format!("pa{k}_{j}"), w, vec![birth()])));
    }
    for k in 0..p.cons_slots {
        terms.push(term("pop", "step", col(&format!("c{k}")), tup(&format!("cr{k}"), &|j| format!("ca{k}_{j}"), w, vec![col(&format!("cq{k}"))])));
    }
    terms.push(term("pop", "final", col("fv"), tup("frel", &|j| format!("fa{j}"), w, vec![col("q")])));
    let bus = map(vec![("name", txt("lin")), ("terms", Cbor::Array(terms))]);
    let bounds = (0..p.cons_slots)
        .map(|k| {
            map(vec![
                ("name", txt(&format!("born{k}"))),
                ("lower", col(&format!("cq{k}"))),
                ("range", map(vec![("table", txt("rng")), ("column", txt("v"))])),
                ("table", txt("step")),
                ("upper", birth()),
                ("selector", col(&format!("c{k}"))),
                ("multiplicity", txt(&format!("n{k}"))),
            ])
        })
        .collect();
    let desc = map(vec![
        ("tables", Cbor::Array(tables)),
        ("version", Cbor::Uint(1)),
        ("poly_gates", Cbor::Array(gates)),
        ("logup_pulls", Cbor::Array(pulls)),
        ("linmem_buses", Cbor::Array(vec![bus])),
        ("before_bounds", Cbor::Array(bounds)),
        ("keccak_gkr_calls", Cbor::Array(vec![])),
    ]);
    let mut bytes = Vec::new();
    dcbor::encode(&canon(desc), &mut bytes);
    let mut pin = [0u8; 32];
    turboshake256(&bytes, DESCRIPTOR_PIN_DOMAIN, &mut pin);
    Ok((bytes, pin))
}

/// The descriptor pin's TurboSHAKE256 domain (`Dsig.Emit.pinDomain`).
pub const DESCRIPTOR_PIN_DOMAIN: u8 = 0x21;

fn fps(v: &[u64]) -> Vec<Fp> {
    v.iter().map(|&x| Fp::new(x)).collect()
}

fn hex32(hex: &str) -> Result<[u8; 32], String> {
    if hex.len() != 64 {
        return Err("bad pin".into());
    }
    let mut out = [0u8; 32];
    for (i, o) in out.iter_mut().enumerate() {
        *o = u8::from_str_radix(&hex[2 * i..2 * i + 2], 16).map_err(|_| "bad pin")?;
    }
    Ok(out)
}

#[derive(Debug)]
pub enum LinearVerifyError {
    /// The statement does not fit the circuit's dimensions.
    Instance(String),
    Proof(ZkVerifyError),
}

/// A Lean-emitted linear descriptor together with the program it was compiled from.
pub struct LinearCircuit {
    desc: PiopDescriptor,
    prog: LinearProgram,
}

impl LinearCircuit {
    /// Loads a descriptor and its manifest under the pins Lean printed (`<name>.pins`: descriptor
    /// pin, manifest pin). The manifest is checked against its pin, then compiled here
    /// ([`compile_descriptor`]); the descriptor bytes must be exactly that compilation, under the
    /// stated descriptor pin. So the program the manifest states is the one the descriptor checks,
    /// including the birth bounds and every bus term.
    pub fn load(cbor: &[u8], manifest: &str, pins: &str) -> Result<Self, String> {
        let mut it = pins.split_whitespace();
        let dpin = hex32(it.next().ok_or("missing descriptor pin")?)?;
        let mpin = hex32(it.next().ok_or("missing manifest pin")?)?;
        if manifest_pin(manifest) != mpin {
            return Err("manifest does not match its pin".into());
        }
        let prog = LinearProgram::from_manifest(manifest)?;
        let (bytes, pin) = compile_descriptor(&prog)?;
        if pin != dpin || bytes != cbor {
            return Err("the descriptor is not the compilation of the manifest's program".into());
        }
        let desc = load_user(cbor, &dpin).map_err(|e| format!("{e:?}"))?;
        Ok(Self { desc, prog })
    }

    pub fn descriptor(&self) -> &PiopDescriptor {
        &self.desc
    }

    pub fn program(&self) -> &LinearProgram {
        &self.prog
    }

    /// A witness from rows already laid out (used by tests to reach the constraints with rows
    /// that are not a run).
    pub fn witness_from_rows(&self, edb: &[Fact], init: &[Fact], fin: &[Fact], rows: &[Row], fin_births: &[u64])
        -> Result<Witness<'_>, String> {
        let public = public_columns(&self.prog, edb, init, fin)?;
        let wit = assemble(&self.prog, edb, rows, fin_births)?;
        let mut w = Witness::new(&self.desc);
        for (t, c, v) in public.into_iter().chain(wit) {
            w.set(&t, &c, fps(&v)).map_err(|e| format!("{e:?}"))?;
        }
        Ok(w)
    }

    /// The witness of the run `firings` from `init` to `fin`.
    pub fn witness(&self, edb: &[Fact], init: &[Fact], fin: &[Fact], firings: &[Firing]) -> Result<Witness<'_>, String> {
        let (rows, fin_births) = replay(&self.prog, edb, init, fin, firings)?;
        self.witness_from_rows(edb, init, fin, &rows, &fin_births)
    }

    /// HVZK proof that the program takes `init` to `fin` over `edb`, by the run `firings`.
    pub fn prove(&self, edb: &[Fact], init: &[Fact], fin: &[Fact], firings: &[Firing], rng: &mut XofRng)
        -> Result<ZkPiopProof, String> {
        prove_witness(&self.witness(edb, init, fin, firings)?, rng)
    }

    pub fn verify(&self, edb: &[Fact], init: &[Fact], fin: &[Fact], proof: &ZkPiopProof) -> Result<(), LinearVerifyError> {
        let public = public_columns(&self.prog, edb, init, fin).map_err(LinearVerifyError::Instance)?;
        let mut p = PublicInputs::new(&self.desc);
        for (t, c, v) in public {
            p.set(&t, &c, fps(&v)).map_err(|e| LinearVerifyError::Proof(ZkVerifyError::PublicInputs(e)))?;
        }
        verify_zk_closed(&p, proof, &mut Transcript::new(PROTOCOL)).map_err(LinearVerifyError::Proof)
    }
}

/// Proves a laid-out witness (the prover does not check satisfaction; the verifier does).
pub fn prove_witness(w: &Witness<'_>, rng: &mut XofRng) -> Result<ZkPiopProof, String> {
    let (proof, keccak) = prove_zk(w, rng, &mut Transcript::new(PROTOCOL)).map_err(|e| format!("{e:?}"))?;
    if !keccak.is_empty() {
        return Err("the linear descriptor has no Keccak calls".into());
    }
    Ok(proof)
}

// ---- the heap machine (`Dsig.Horn.Heap`) ----

/// `Dsig.Horn.Heap.Instr`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Instr {
    Alloc(u64),
    Free(u64),
    Load(u64, u64),
    Store(u64, u64),
    Goto(u64),
    Halt,
}

/// `Dsig.Horn.Heap.Mach`: a program counter, registers, and cells (`None` is free).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Mach {
    pub pc: u64,
    pub regs: Vec<u64>,
    pub heap: Vec<Option<u64>>,
}

/// `Dsig.Horn.Heap.W`.
pub const HEAP_WIDTH: usize = 5;
const PC: u64 = 1;
const REG: u64 = 2;
const PT: u64 = 3;
const FREE: u64 = 4;
const INS: u64 = 5;

/// `Dsig.Horn.Heap.mk`.
pub fn mk(rel: u64, args: &[u64]) -> Fact {
    Fact { rel, args: (0..HEAP_WIDTH).map(|j| args.get(j).copied().unwrap_or(0)).collect() }
}

/// `Dsig.Horn.Heap.enc`: one fact per key, pc first, then registers, then cells.
pub fn enc(m: &Mach) -> Vec<Fact> {
    let mut out = vec![mk(PC, &[m.pc])];
    out.extend(m.regs.iter().enumerate().map(|(r, &v)| mk(REG, &[r as u64, v])));
    out.extend(m.heap.iter().enumerate().map(|(l, c)| match *c {
        Some(v) => mk(PT, &[l as u64, v]),
        None => mk(FREE, &[l as u64]),
    }));
    out
}

/// `Dsig.Horn.Heap.progEdb`.
pub fn prog_edb(prog: &[Instr]) -> Vec<Fact> {
    prog.iter()
        .enumerate()
        .map(|(pc, i)| {
            let pc = pc as u64;
            match *i {
                Instr::Alloc(rd) => mk(INS, &[pc, 1, rd, 0, pc + 1]),
                Instr::Free(rs) => mk(INS, &[pc, 2, rs, 0, pc + 1]),
                Instr::Load(rd, rs) => mk(INS, &[pc, 3, rd, rs, pc + 1]),
                Instr::Store(ra, rv) => mk(INS, &[pc, 4, ra, rv, pc + 1]),
                Instr::Goto(t) => mk(INS, &[pc, 5, 0, 0, t]),
                Instr::Halt => mk(INS, &[pc, 6, 0, 0, 0]),
            }
        })
        .collect()
}

/// Runs the machine until `halt` (at most `fuel` steps), returning the firings of `heapProg`'s
/// rules (`allocRule .. gotoRule, loadSelfRule, storeSelfRule`, variables `K N A B L V X`) and
/// the final state. `alloc` takes the lowest free cell. Errors on any access to a cell that is not
/// allocated.
pub fn heap_run(prog: &[Instr], start: &Mach, fuel: usize) -> Result<(Vec<Firing>, Mach), String> {
    let mut m = start.clone();
    let mut out = Vec::new();
    let reg = |m: &Mach, r: u64| m.regs.get(r as usize).copied().ok_or_else(|| format!("no register {r}"));
    let cell = |m: &Mach, l: u64| match m.heap.get(l as usize) {
        Some(Some(v)) => Ok(*v),
        Some(None) => Err(format!("pc {}: cell {l} is free", m.pc)),
        None => Err(format!("pc {}: no cell {l}", m.pc)),
    };
    loop {
        let pc = m.pc;
        let i = *prog.get(pc as usize).ok_or_else(|| format!("pc {pc} is outside the program"))?;
        let f = |rule: usize, env: [u64; 7]| Firing { rule, env: env.to_vec() };
        if i == Instr::Halt {
            return Ok((out, m));
        }
        if out.len() == fuel {
            return Err("out of fuel".into());
        }
        match i {
            Instr::Halt => unreachable!("handled above"),
            Instr::Alloc(rd) => {
                let x = reg(&m, rd)?;
                let l = m.heap.iter().position(Option::is_none).ok_or("no free cell")? as u64;
                out.push(f(0, [pc, pc + 1, rd, 0, l, 0, x]));
                m.heap[l as usize] = Some(0);
                m.regs[rd as usize] = l;
            }
            Instr::Free(rs) => {
                let l = reg(&m, rs)?;
                let v = cell(&m, l)?;
                out.push(f(1, [pc, pc + 1, rs, 0, l, v, 0]));
                m.heap[l as usize] = None;
            }
            Instr::Load(rd, rs) if rd == rs => {
                let l = reg(&m, rs)?;
                let v = cell(&m, l)?;
                out.push(f(5, [pc, pc + 1, rd, 0, l, v, 0]));
                m.regs[rd as usize] = v;
            }
            Instr::Load(rd, rs) => {
                let (x, l) = (reg(&m, rd)?, reg(&m, rs)?);
                let v = cell(&m, l)?;
                out.push(f(2, [pc, pc + 1, rd, rs, l, v, x]));
                m.regs[rd as usize] = v;
            }
            Instr::Store(ra, rv) if ra == rv => {
                let l = reg(&m, ra)?;
                let x = cell(&m, l)?;
                out.push(f(6, [pc, pc + 1, ra, 0, l, 0, x]));
                m.heap[l as usize] = Some(l);
            }
            Instr::Store(ra, rv) => {
                let (l, v) = (reg(&m, ra)?, reg(&m, rv)?);
                let x = cell(&m, l)?;
                out.push(f(3, [pc, pc + 1, ra, rv, l, v, x]));
                m.heap[l as usize] = Some(v);
            }
            Instr::Goto(t) => out.push(f(4, [pc, t, 0, 0, 0, 0, 0])),
        }
        m.pc = if let Instr::Goto(t) = i { t } else { pc + 1 };
    }
}

/// Memory-safety certificates for heap programs: the statement is `(prog, start, end)`, the claim
/// that `prog` runs from `start` to `end` touching only allocated cells. The verifier builds the
/// public tables itself ([`Self::statement`]).
pub struct HeapCertificate {
    c: LinearCircuit,
}

impl HeapCertificate {
    /// `c` must compile `heapProg` (its rules and width); [`heap_run`] numbers its firings by
    /// `heapProg`'s rule order. Table sizes may differ from the fixture's.
    pub fn new(c: LinearCircuit) -> Result<Self, String> {
        let heap = LinearProgram::from_manifest(include_str!("../tests/kat/horn_linear_heap.lprog"))?;
        let p = c.program();
        if p.rules != heap.rules || p.width != heap.width || p.vars != heap.vars {
            return Err("the circuit's program is not heapProg".into());
        }
        Ok(Self { c })
    }

    /// The pinned fixture `horn_linear_heap` (`Dsig.Horn.Heap.heapCircuit`).
    pub fn fixture() -> Self {
        let pins = include_str!("../tests/kat/horn_linear_heap.pins");
        const PIN: &str = "30a47ebd015cdbcaba51d0d26b77df361312661d6584bbcc9dd2c9240237861c";
        assert!(pins.starts_with(PIN));
        Self::new(
            LinearCircuit::load(
                include_bytes!("../tests/kat/horn_linear_heap.dsig.cbor"),
                include_str!("../tests/kat/horn_linear_heap.lprog"),
                pins,
            )
            .expect("pinned horn_linear_heap"),
        )
        .expect("the fixture is heapProg")
    }

    pub fn circuit(&self) -> &LinearCircuit {
        &self.c
    }

    /// The public tables: program text, `enc start`, `enc end`.
    pub fn statement(prog: &[Instr], start: &Mach, end: &Mach) -> (Vec<Fact>, Vec<Fact>, Vec<Fact>) {
        (prog_edb(prog), enc(start), enc(end))
    }

    /// Runs `prog` from `start` and proves the run; returns the state it ends in.
    pub fn prove(&self, prog: &[Instr], start: &Mach, rng: &mut XofRng) -> Result<(Mach, ZkPiopProof), String> {
        let (firings, end) = heap_run(prog, start, 1 << self.c.prog.log_steps)?;
        let (edb, init, fin) = Self::statement(prog, start, &end);
        Ok((end, self.c.prove(&edb, &init, &fin, &firings, rng)?))
    }

    pub fn verify(&self, prog: &[Instr], start: &Mach, end: &Mach, proof: &ZkPiopProof) -> Result<(), LinearVerifyError> {
        let (edb, init, fin) = Self::statement(prog, start, end);
        self.c.verify(&edb, &init, &fin, proof)
    }
}
