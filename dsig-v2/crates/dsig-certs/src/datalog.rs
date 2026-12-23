//! A goal fact is in the least model of a positive Datalog program over a public EDB, proved in
//! zero knowledge.
//!
//! **Relation** (`Dsig.Datalog.Positive.Derives`): finite derivation trees from the EDB under the
//! program's rules. **Descriptor** (`Dsig.Emit.Datalog.compileDatalogDescriptor`, sound by
//! `Dsig.Emit.Datalog.Sound.compileDatalogDescriptor_sound`): one fact table whose rows are EDB
//! rows, rule applications and inactive rows; body slots are pulled from rows of strictly smaller
//! rank. The EDB and the goal are public; the derivation stays private.
//!
//! The program comes from the manifest `dsig-emit datalog SPEC OUT` writes next to the descriptor
//! (`OUT.dlprog`); the `.dl` parser exists only in Lean. [`build_witness`] is the canonical
//! witness of `Dsig.Emit.Datalog.buildDatalogWitness`, reproduced step for step: the KAT tests
//! compare every column with the Lean emitter's.

use crate::pinned;
use dsig_field::keccak::turboshake256;
use dsig_field::rng::XofRng;
use dsig_field::{Fp, Transcript};
use dsig_piop::{PiopDescriptor, PublicInputs, Witness, ZkPiopProof, ZkVerifyError, prove_zk, verify_zk_closed};
use std::collections::{HashMap, HashSet};

pub const PROTOCOL: &[u8] = b"dsig-certs/datalog";

/// TurboSHAKE256 domain of the manifest pin (`Dsig.Emit.Datalog.manifestPinDomain`); the descriptor
/// pin uses `0x21`.
pub const MANIFEST_PIN_DOMAIN: u8 = 0x23;

/// The pin `dsig-emit datalog` prints for a manifest (`manifest_pin=`).
pub fn manifest_pin(manifest: &str) -> [u8; 32] {
    let mut out = [0u8; 32];
    turboshake256(manifest.as_bytes(), MANIFEST_PIN_DOMAIN, &mut out);
    out
}

const P: u64 = dsig_field::fp::P;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Term {
    Const(u64),
    Var(usize),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Atom {
    pub rel: u64,
    pub args: Vec<Term>,
}

impl Atom {
    /// `Atom.termAt`: the `j`-th argument, `0` past the arity.
    fn term_at(&self, j: usize) -> Term {
        self.args.get(j).copied().unwrap_or(Term::Const(0))
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Rule {
    pub head: Atom,
    pub body: Vec<Atom>,
}

/// A fact: a relation number and exactly `width` arguments.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Fact {
    pub rel: u64,
    pub args: Vec<u64>,
}

/// A program and its circuit dimensions, read from a `dlprog v1` manifest.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Program {
    pub width: usize,
    pub vars: usize,
    pub slots: usize,
    pub log_rows: u32,
    pub log_range: u32,
    /// Declared relations in number order (`1, 2, ..`) with their arities.
    pub relations: Vec<(String, usize)>,
    pub rules: Vec<Rule>,
}

fn num<T: std::str::FromStr>(w: Option<&str>, what: &str) -> Result<T, String> {
    w.ok_or_else(|| format!("missing {what}"))?.parse().map_err(|_| format!("bad {what}"))
}

impl Program {
    pub fn from_manifest(text: &str) -> Result<Self, String> {
        let mut lines = text.lines().filter(|l| !l.trim().is_empty());
        if lines.next() != Some("dlprog v1") {
            return Err("first line must be `dlprog v1`".into());
        }
        let dims: Vec<&str> = lines.next().ok_or("missing dimensions")?.split_whitespace().collect();
        let [_, w, _, v, _, s, _, lr, _, lg] = dims[..] else { return Err("bad dimensions line".into()) };
        if dims[0] != "width" || dims[2] != "vars" || dims[4] != "slots" || dims[6] != "log_rows" || dims[8] != "log_range" {
            return Err("bad dimensions line".into());
        }
        let mut p = Program {
            width: num(Some(w), "width")?,
            vars: num(Some(v), "vars")?,
            slots: num(Some(s), "slots")?,
            log_rows: num(Some(lr), "log_rows")?,
            log_range: num(Some(lg), "log_range")?,
            relations: Vec::new(),
            rules: Vec::new(),
        };
        for line in lines {
            let mut ws = line.split_whitespace();
            match ws.next() {
                Some("rel") => {
                    let id: usize = num(ws.next(), "relation id")?;
                    if id != p.relations.len() + 1 {
                        return Err("relations must be numbered 1, 2, ..".into());
                    }
                    let name = ws.next().ok_or("missing relation name")?.to_string();
                    p.relations.push((name, num(ws.next(), "arity")?));
                }
                Some("rule") => {
                    let nbody: usize = num(ws.next(), "body length")?;
                    let mut atom = || -> Result<Atom, String> {
                        let rel = num(ws.next(), "atom relation")?;
                        let n: usize = num(ws.next(), "atom arity")?;
                        let args = (0..n)
                            .map(|_| {
                                let t = ws.next().ok_or("missing term")?;
                                match t.split_at(1) {
                                    ("c", n) => n.parse().map(Term::Const).map_err(|_| "bad constant".to_string()),
                                    ("v", n) => n.parse().map(Term::Var).map_err(|_| "bad variable".to_string()),
                                    _ => Err(format!("bad term {t}")),
                                }
                            })
                            .collect::<Result<_, _>>()?;
                        Ok(Atom { rel, args })
                    };
                    let head = atom()?;
                    let body = (0..nbody).map(|_| atom()).collect::<Result<_, _>>()?;
                    p.rules.push(Rule { head, body });
                }
                _ => return Err(format!("unrecognised line: {line}")),
            }
            if ws.next().is_some() {
                return Err(format!("trailing words: {line}"));
            }
        }
        p.validate()?;
        Ok(p)
    }

    /// What `DatalogCircuit.wf` and the descriptor's shape require of the program.
    fn validate(&self) -> Result<(), String> {
        if !(1..=24).contains(&self.log_rows) || !(1..=24).contains(&self.log_range) {
            return Err("log_rows and log_range must be in 1..=24".into());
        }
        if self.relations.iter().any(|(_, a)| *a > self.width) {
            return Err("a relation is wider than the width".into());
        }
        for r in &self.rules {
            if r.body.len() > self.slots {
                return Err("a rule has more body atoms than slots".into());
            }
            for a in std::iter::once(&r.head).chain(&r.body) {
                let Some((_, arity)) = self.relations.get((a.rel as usize).wrapping_sub(1)) else {
                    return Err(format!("undeclared relation {}", a.rel));
                };
                if a.args.len() != *arity {
                    return Err(format!("relation {} has arity {arity}", a.rel));
                }
                for t in &a.args {
                    match *t {
                        Term::Const(c) if c >= P => return Err(format!("constant {c} is not below p61")),
                        Term::Var(v) if v >= self.vars => return Err(format!("variable {v} out of range")),
                        _ => {}
                    }
                }
            }
        }
        Ok(())
    }

    /// A fact the circuit can carry: a declared relation, `width` arguments below `p61`, zero past
    /// the relation's arity. The circuit reads values in the field, so a value at or above `p61`
    /// would denote a different fact. This is stricter than Lean's `buildDatalogWitness`, which
    /// has no relation table and checks only the width, `1 ≤ rel < p61` and values below `p61`:
    /// facts of undeclared relations, or with nonzero padding, cannot be named through the
    /// program and are refused here.
    pub fn check_fact(&self, f: &Fact) -> Result<(), String> {
        let Some((name, arity)) = self.relations.get((f.rel as usize).wrapping_sub(1)) else {
            return Err(format!("undeclared relation {}", f.rel));
        };
        if f.args.len() != self.width {
            return Err(format!("{name}: facts carry {} arguments", self.width));
        }
        if f.args.iter().any(|&x| x >= P) {
            return Err(format!("{name}: arguments must be below p61"));
        }
        if f.args[*arity..].iter().any(|&x| x != 0) {
            return Err(format!("{name}: arguments past its arity must be 0"));
        }
        Ok(())
    }

    /// The fact `name(args)`, padded to the program's width.
    pub fn fact(&self, name: &str, args: &[u64]) -> Result<Fact, String> {
        let i = self.relations.iter().position(|(n, _)| n == name).ok_or_else(|| format!("unknown relation {name}"))?;
        if self.relations[i].1 != args.len() {
            return Err(format!("{name} has arity {}", self.relations[i].1));
        }
        let mut a = args.to_vec();
        a.resize(self.width, 0);
        let f = Fact { rel: i as u64 + 1, args: a };
        self.check_fact(&f)?;
        Ok(f)
    }

    fn ground(&self, a: &Atom, vals: &[u64]) -> Fact {
        let args = (0..self.width)
            .map(|j| match a.term_at(j) {
                Term::Const(n) => n,
                Term::Var(v) => vals.get(v).copied().unwrap_or(0),
            })
            .collect();
        Fact { rel: a.rel, args }
    }
}

/// `Dsig.Emit.Datalog.Known`.
struct Known {
    fact: Fact,
    rank: u64,
    /// Rule number, variable values, known-fact indices of the body.
    just: Option<(usize, Vec<u64>, Vec<usize>)>,
}

/// `matchAtom`.
fn match_atom(width: usize, a: &Atom, f: &Fact, mut env: Vec<Option<u64>>) -> Option<Vec<Option<u64>>> {
    if f.rel != a.rel {
        return None;
    }
    for j in 0..width {
        let x = f.args.get(j).copied().unwrap_or(0);
        match a.term_at(j) {
            Term::Const(n) => {
                if x != n {
                    return None;
                }
            }
            Term::Var(v) => match env.get(v).copied().flatten() {
                Some(y) => {
                    if x != y {
                        return None;
                    }
                }
                None => {
                    if v < env.len() {
                        env[v] = Some(x);
                    }
                }
            },
        }
    }
    Some(env)
}

/// Known-fact indices of each relation, ascending.
type ByRel = HashMap<u64, Vec<usize>>;

/// `bindings`: every way to match the body atoms in order against the known facts. Only facts of
/// the atom's relation can match, so walking `by_rel` visits the same indices, in the same order,
/// as walking every known fact.
fn bindings(width: usize, known: &[Fact], by_rel: &ByRel, body: &[Atom], env: Vec<Option<u64>>) -> Vec<(Vec<Option<u64>>, Vec<usize>)> {
    let mut out = Vec::new();
    bindings_into(width, known, by_rel, body, env, &mut Vec::with_capacity(body.len()), &mut out);
    out
}

/// Depth-first over the body atoms; `path` holds the indices matched so far, in body order.
fn bindings_into(
    width: usize,
    known: &[Fact],
    by_rel: &ByRel,
    body: &[Atom],
    env: Vec<Option<u64>>,
    path: &mut Vec<usize>,
    out: &mut Vec<(Vec<Option<u64>>, Vec<usize>)>,
) {
    let Some((a, rest)) = body.split_first() else {
        out.push((env, path.clone()));
        return;
    };
    for &idx in by_rel.get(&a.rel).map_or(&[][..], |v| &v[..]) {
        if let Some(env2) = match_atom(width, a, &known[idx], env.clone()) {
            path.push(idx);
            bindings_into(width, known, by_rel, rest, env2, path, out);
            path.pop();
        }
    }
}

/// `deriveRound`.
fn derive_round(p: &Program, known: &mut Vec<Known>, seen: &mut HashSet<Fact>, t: u64) {
    let snap: Vec<Fact> = known.iter().map(|k| k.fact.clone()).collect();
    let mut by_rel = ByRel::new();
    for (i, f) in snap.iter().enumerate() {
        by_rel.entry(f.rel).or_default().push(i);
    }
    for (i, r) in p.rules.iter().enumerate() {
        for (env, idxs) in bindings(p.width, &snap, &by_rel, &r.body, vec![None; p.vars]) {
            let vals: Vec<u64> = env.iter().map(|x| x.unwrap_or(0)).collect();
            let head = p.ground(&r.head, &vals);
            if seen.insert(head.clone()) {
                known.push(Known { fact: head, rank: t, just: Some((i, vals, idxs)) });
            }
        }
    }
}

/// The row of each EDB fact: its first position in `edb`.
pub(crate) fn edb_rows(edb: &[Fact]) -> HashMap<&Fact, usize> {
    let mut rows = HashMap::with_capacity(edb.len());
    for (i, f) in edb.iter().enumerate() {
        rows.entry(f).or_insert(i);
    }
    rows
}

/// One table's public and committed columns, as canonical values.
pub type Columns = Vec<(String, String, Vec<u64>)>;

/// The canonical `(public, witness)` assignment (`buildDatalogWitness`).
pub fn build_witness(p: &Program, edb: &[Fact], goal: &Fact) -> Result<(Columns, Columns), String> {
    let w = p.width;
    let t_rows = 1usize << p.log_rows;
    let rt = 1usize << p.log_range;
    for f in edb.iter().chain(std::iter::once(goal)) {
        p.check_fact(f)?;
    }
    let mut known: Vec<Known> = Vec::new();
    let mut seen: HashSet<Fact> = HashSet::new();
    for f in edb {
        if seen.insert(f.clone()) {
            known.push(Known { fact: f.clone(), rank: 0, just: None });
        }
    }
    // deriveUntil with fuel `T + 1`, rounds from 1
    let mut derived = false;
    for t in 1..=(t_rows as u64 + 1) {
        if seen.contains(goal) {
            derived = true;
            break;
        }
        let before = known.len();
        derive_round(p, &mut known, &mut seen, t);
        if known.len() == before {
            break;
        }
    }
    if !derived {
        return Err("goal not derivable within the row budget".into());
    }
    let goal_idx = known.iter().position(|k| &k.fact == goal).expect("goal is known");
    // neededDerived
    let mut mark = vec![false; known.len()];
    let mut stack = vec![goal_idx];
    while let Some(i) = stack.pop() {
        if mark[i] {
            continue;
        }
        if let Some((_, _, body)) = &known[i].just {
            mark[i] = true;
            stack.extend(body.iter().rev());
        }
    }
    let needed: Vec<usize> = (0..known.len()).filter(|&i| mark[i]).collect();
    let e = edb.len();
    if e + needed.len() > t_rows {
        return Err(format!("needs {} rows, the circuit has {t_rows}", e + needed.len()));
    }
    // Rows of the EDB facts and of the needed facts, by known-fact index.
    let edb_row = edb_rows(edb);
    let mut row_of: Vec<usize> = known.iter().map(|k| edb_row.get(&k.fact).copied().unwrap_or(0)).collect();
    for (r, &i) in needed.iter().enumerate() {
        row_of[i] = e + r;
    }
    struct Slot {
        rel: u64,
        args: Vec<u64>,
        rank: u64,
        row: usize,
    }
    struct Row {
        rule: Option<(usize, Vec<u64>)>,
        fact: Fact,
        rank: u64,
        slots: Vec<Slot>,
    }
    let zero = Fact { rel: 0, args: vec![0; w] };
    let mut rows: Vec<Row> = edb.iter().map(|f| Row { rule: None, fact: f.clone(), rank: 0, slots: Vec::new() }).collect();
    for &i in &needed {
        let k = &known[i];
        let (ri, vals, body) = k.just.as_ref().expect("derived");
        let slots = body
            .iter()
            .map(|&b| Slot { rel: known[b].fact.rel, args: known[b].fact.args.clone(), rank: known[b].rank, row: row_of[b] })
            .collect();
        rows.push(Row { rule: Some((*ri, vals.clone())), fact: k.fact.clone(), rank: k.rank, slots });
    }
    while rows.len() < t_rows {
        rows.push(Row { rule: None, fact: zero.clone(), rank: 0, slots: Vec::new() });
    }
    if rows.iter().any(|r| r.rank as usize >= rt) {
        return Err("a rank exceeds the range table".into());
    }
    let goal_row = row_of[goal_idx];
    let col = |f: &dyn Fn(usize, &Row) -> u64| -> Vec<u64> { rows.iter().enumerate().map(|(r, row)| f(r, row)).collect() };
    let s = |t: &str, c: String, v: Vec<u64>| (t.to_string(), c, v);

    let public = public_columns(p, edb, goal)?;

    let mut wit: Columns = Vec::new();
    for i in 0..p.rules.len() {
        wit.push(s("fact", format!("r{i}"), col(&|_, row| matches!(&row.rule, Some((ri, _)) if *ri == i) as u64)));
    }
    for v in 0..p.vars {
        wit.push(s(
            "fact",
            format!("x{v}"),
            col(&|_, row| row.rule.as_ref().and_then(|(_, vals)| vals.get(v).copied()).unwrap_or(0)),
        ));
    }
    wit.push(s("fact", "hr".into(), col(&|_, row| row.fact.rel)));
    wit.push(s("fact", "rank".into(), col(&|_, row| row.rank)));
    wit.push(s("fact", "mg".into(), col(&|r, _| (r == goal_row) as u64)));
    for j in 0..w {
        wit.push(s("fact", format!("h{j}"), col(&|_, row| row.fact.args[j])));
    }
    for k in 0..p.slots {
        wit.push(s("fact", format!("b{k}"), col(&|_, row| row.slots.get(k).is_some() as u64)));
        wit.push(s("fact", format!("br{k}"), col(&|_, row| row.slots.get(k).map_or(0, |x| x.rel))));
        wit.push(s("fact", format!("q{k}"), col(&|_, row| row.slots.get(k).map_or(0, |x| x.rank))));
        let mut m = vec![0u64; t_rows];
        for row in &rows {
            if let Some(x) = row.slots.get(k) {
                m[x.row] += 1;
            }
        }
        wit.push(s("fact", format!("m{k}"), m));
        for j in 0..w {
            wit.push(s("fact", format!("ba{k}_{j}"), col(&|_, row| row.slots.get(k).map_or(0, |x| x.args.get(j).copied().unwrap_or(0)))));
        }
    }
    wit.push(s("goal", "inv".into(), vec![Fp::new(goal.rel).inverse().value(), 0]));
    let mut nr = vec![0u64; rt];
    for row in &rows {
        nr[row.rank as usize] += 1;
    }
    wit.push(s("rng", "nr".into(), nr));
    for k in 0..p.slots {
        let mut nl = vec![0u64; rt];
        for row in &rows {
            if let Some(x) = row.slots.get(k) {
                if let Some(gap) = row.rank.checked_sub(x.rank + 1) {
                    nl[gap as usize] += 1;
                }
            }
        }
        wit.push(s("rng", format!("nl{k}"), nl));
    }
    Ok((public, wit))
}

fn hex32(hex: &str) -> [u8; 32] {
    core::array::from_fn(|i| u8::from_str_radix(&hex[2 * i..2 * i + 2], 16).expect("hex pin"))
}

fn fps(v: &[u64]) -> Vec<Fp> {
    v.iter().map(|&x| Fp::new(x)).collect()
}

#[derive(Debug)]
pub enum DatalogVerifyError {
    /// The EDB or goal does not fit the circuit's dimensions.
    Instance(String),
    Proof(ZkVerifyError),
}

/// A Lean-emitted datalog descriptor together with the program it was compiled from.
pub struct DatalogCircuit {
    desc: PiopDescriptor,
    prog: Program,
}

impl DatalogCircuit {
    /// `datalog_path`: reachability over `edge`.
    pub fn path() -> Self {
        Self::load(
            pinned::Pinned::DatalogPath.load(),
            include_str!("../tests/kat/datalog_path.dlprog"),
            &hex32("297c75ab7f43339fc8965b27d27edd9700d82952046607dbfc0662296dee9b10"),
        )
        .expect("pinned datalog_path")
    }

    /// `datalog_rbac`: `allow(user, action)` through roles and role inheritance.
    pub fn rbac() -> Self {
        Self::load(
            pinned::Pinned::DatalogRbac.load(),
            include_str!("../tests/kat/datalog_rbac.dlprog"),
            &hex32("e172152e16a177b702230ef33e0e964158e9f4ed7afe19cf72bf1749ed68dbf5"),
        )
        .expect("pinned datalog_rbac")
    }

    /// A descriptor (loaded under its pin, e.g. with [`pinned::load_user`]) and the manifest
    /// `dsig-emit datalog` wrote next to it, loaded under the manifest pin it printed. Trusting the
    /// two pins as a pair from one emission binds the program [`Self::program`] reports (relation
    /// names and numbers, rules) to the `.dl` file the descriptor was compiled from. The shape
    /// check only catches a manifest whose dimensions differ from the descriptor's; it does not
    /// compare rules with gates, so a mismatched pair under each one's own pin is not detected.
    pub fn load(desc: PiopDescriptor, manifest: &str, pin: &[u8; 32]) -> Result<Self, String> {
        if &manifest_pin(manifest) != pin {
            return Err("manifest does not match its pin".into());
        }
        let prog = Program::from_manifest(manifest)?;
        let (_, fact) = desc.table("fact").ok_or("no fact table")?;
        let (_, rng) = desc.table("rng").ok_or("no rng table")?;
        let has = |c: String| fact.column(&c).is_some();
        let edge = |pre: &str, n: usize| (n == 0 || has(format!("{pre}{}", n - 1))) && !has(format!("{pre}{n}"));
        let (_, goal) = desc.table("goal").ok_or("no goal table")?;
        let shape = fact.rows() == 1 << prog.log_rows
            && rng.rows() == 1 << prog.log_range
            && goal.rows() == 2
            && edge("r", prog.rules.len())
            && edge("x", prog.vars)
            && edge("h", prog.width)
            && edge("ea", prog.width)
            && edge("b", prog.slots)
            && (0..prog.width).all(|j| goal.column(&format!("ga{j}")).is_some())
            && (0..prog.slots).all(|k| (0..prog.width).all(|j| has(format!("ba{k}_{j}"))));
        if !shape {
            return Err("descriptor shape does not match the manifest".into());
        }
        Ok(Self { desc, prog })
    }

    pub fn descriptor(&self) -> &PiopDescriptor {
        &self.desc
    }

    pub fn program(&self) -> &Program {
        &self.prog
    }

    fn public_inputs(&self, edb: &[Fact], goal: &Fact) -> Result<PublicInputs<'_>, DatalogVerifyError> {
        let public = public_columns(&self.prog, edb, goal).map_err(DatalogVerifyError::Instance)?;
        let mut p = PublicInputs::new(&self.desc);
        for (t, c, v) in public {
            p.set(&t, &c, fps(&v)).map_err(|e| DatalogVerifyError::Proof(ZkVerifyError::PublicInputs(e)))?;
        }
        Ok(p)
    }

    /// The canonical witness for `goal` from `edb`.
    pub fn witness(&self, edb: &[Fact], goal: &Fact) -> Result<Witness<'_>, String> {
        let (public, wit) = build_witness(&self.prog, edb, goal)?;
        let mut w = Witness::new(&self.desc);
        for (t, c, v) in public.into_iter().chain(wit) {
            w.set(&t, &c, fps(&v)).map_err(|e| format!("{e:?}"))?;
        }
        Ok(w)
    }

    /// HVZK proof that `goal` is derivable from `edb`.
    pub fn prove(&self, edb: &[Fact], goal: &Fact, rng: &mut XofRng) -> Result<ZkPiopProof, String> {
        let (proof, keccak) = prove_zk(&self.witness(edb, goal)?, rng, &mut Transcript::new(PROTOCOL))
            .map_err(|e| format!("{e:?}"))?;
        debug_assert!(keccak.is_empty());
        Ok(proof)
    }

    pub fn verify(&self, edb: &[Fact], goal: &Fact, proof: &ZkPiopProof) -> Result<(), DatalogVerifyError> {
        let p = self.public_inputs(edb, goal)?;
        verify_zk_closed(&p, proof, &mut Transcript::new(PROTOCOL)).map_err(DatalogVerifyError::Proof)
    }
}

/// The public columns alone: they depend only on the EDB (in order) and the goal.
pub fn public_columns(p: &Program, edb: &[Fact], goal: &Fact) -> Result<Columns, String> {
    let w = p.width;
    let t_rows = 1usize << p.log_rows;
    if edb.len() > t_rows {
        return Err(format!("{} EDB facts, the circuit has {t_rows} rows", edb.len()));
    }
    for f in edb.iter().chain(std::iter::once(goal)) {
        p.check_fact(f)?;
    }
    let at = |r: usize, f: &dyn Fn(&Fact) -> u64| edb.get(r).map_or(0, f);
    let col = |f: &dyn Fn(&Fact) -> u64| (0..t_rows).map(|r| at(r, f)).collect::<Vec<_>>();
    let mut public: Columns = vec![
        ("fact".into(), "edb".into(), col(&|_| 1)),
        ("fact".into(), "erel".into(), col(&|f| f.rel)),
    ];
    for j in 0..w {
        public.push(("fact".into(), format!("ea{j}"), col(&|f| f.args[j])));
    }
    public.push(("goal".into(), "grel".into(), vec![goal.rel, 0]));
    for j in 0..w {
        public.push(("goal".into(), format!("ga{j}"), vec![goal.args[j], 0]));
    }
    Ok(public)
}
