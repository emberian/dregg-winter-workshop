//! A goal fact is in the perfect model of a stratified Datalog program with negation, over a
//! public EDB and the domain `[0, N)`, proved in zero knowledge.
//!
//! **Relation** (`Dsig.Datalog.Strat.perfectModel`): the stratified evaluation of the program
//! grounded over the domain, with the EDB as bodiless rules. **Descriptor**
//! (`Dsig.Emit.Strat.compileStratDescriptor`, sound by
//! `Dsig.Emit.Strat.Sound.compileStratDescriptor_sound`): one row per fact of the Herbrand base
//! (model bit, rank) and one per ground instance (head, premises, fire chain, support). The EDB
//! and the goal are public; the model and the derivation stay private.
//!
//! The program comes from the manifest `dsig-emit stratified SPEC OUT` writes (`OUT.slprog`),
//! loaded under the manifest pin it prints; the `.dl` parser and the stratification check exist
//! only in Lean. [`build_witness`] reproduces `Dsig.Emit.Strat.buildStratWitness` step for step.

use crate::datalog::{Columns, Fact, MANIFEST_PIN_DOMAIN, Term};
use crate::pinned;
use dsig_field::keccak::turboshake256;
use dsig_field::rng::XofRng;
use dsig_field::{Fp, Transcript};
use dsig_piop::{PiopDescriptor, PublicInputs, Witness, ZkPiopProof, ZkVerifyError, prove_zk, verify_zk_closed};
use std::collections::HashMap;

pub const PROTOCOL: &[u8] = b"dsig-certs/stratified";

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Atom {
    pub rel: u64,
    pub args: Vec<Term>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Clause {
    pub nvars: usize,
    pub head: Atom,
    pub pos: Vec<Atom>,
    pub neg: Vec<Atom>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Relation {
    pub name: String,
    pub arity: usize,
    pub stratum: usize,
}

/// A stratified program and its circuit dimensions, from a `slprog v1` manifest.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Program {
    pub width: usize,
    pub domain: u64,
    pub pslots: usize,
    pub nslots: usize,
    pub log_h: u32,
    pub log_g: u32,
    pub log_range: u32,
    pub relations: Vec<Relation>,
    pub clauses: Vec<Clause>,
    /// Named constants (`const` lines; written by `dsig-emit policy`).
    pub constants: Vec<(String, u64)>,
}

fn num<T: std::str::FromStr>(w: Option<&str>, what: &str) -> Result<T, String> {
    w.ok_or_else(|| format!("missing {what}"))?.parse().map_err(|_| format!("bad {what}"))
}

/// All lists of length `n` over `[0, N)`, first entry most significant (`Dsig.Datalog.Strat.tuples`).
fn tuples(n_dom: u64, n: usize) -> Vec<Vec<u64>> {
    let mut out = vec![Vec::new()];
    for _ in 0..n {
        out = (0..n_dom).flat_map(|v| out.iter().map(move |t| std::iter::once(v).chain(t.iter().copied()).collect())).collect();
    }
    out
}

impl Program {
    pub fn from_manifest(text: &str) -> Result<Self, String> {
        let mut lines = text.lines().filter(|l| !l.trim().is_empty());
        if lines.next() != Some("slprog v1") {
            return Err("first line must be `slprog v1`".into());
        }
        let d: Vec<&str> = lines.next().ok_or("missing dimensions")?.split_whitespace().collect();
        let keys = ["width", "domain", "pslots", "nslots", "log_h", "log_g", "log_range"];
        if d.len() != 14 || (0..7).any(|i| d[2 * i] != keys[i]) {
            return Err("bad dimensions line".into());
        }
        let mut p = Program {
            width: num(Some(d[1]), "width")?,
            domain: num(Some(d[3]), "domain")?,
            pslots: num(Some(d[5]), "pslots")?,
            nslots: num(Some(d[7]), "nslots")?,
            log_h: num(Some(d[9]), "log_h")?,
            log_g: num(Some(d[11]), "log_g")?,
            log_range: num(Some(d[13]), "log_range")?,
            relations: Vec::new(),
            clauses: Vec::new(),
            constants: Vec::new(),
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
                    p.relations.push(Relation { name, arity: num(ws.next(), "arity")?, stratum: num(ws.next(), "stratum")? });
                }
                Some("clause") => {
                    let nvars: usize = num(ws.next(), "nvars")?;
                    let npos: usize = num(ws.next(), "npos")?;
                    let nneg: usize = num(ws.next(), "nneg")?;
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
                    let pos = (0..npos).map(|_| atom()).collect::<Result<_, _>>()?;
                    let neg = (0..nneg).map(|_| atom()).collect::<Result<_, _>>()?;
                    p.clauses.push(Clause { nvars, head, pos, neg });
                }
                Some("const") => {
                    let name = ws.next().ok_or("missing constant name")?.to_string();
                    p.constants.push((name, num(ws.next(), "constant value")?));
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

    /// What `StratCircuit.wf` requires and the enumeration relies on.
    fn validate(&self) -> Result<(), String> {
        let ok = |n: u32| (1..=24).contains(&n);
        if !ok(self.log_h) || !ok(self.log_g) || !ok(self.log_range) || self.domain == 0 {
            return Err("table sizes must be in 1..=24 and the domain nonempty".into());
        }
        if self.relations.iter().any(|r| r.arity > self.width) {
            return Err("a relation is wider than the width".into());
        }
        for c in &self.clauses {
            if c.pos.len() > self.pslots || c.neg.len() > self.nslots {
                return Err("a clause has more premises than slots".into());
            }
            for a in std::iter::once(&c.head).chain(&c.pos).chain(&c.neg) {
                let Some(r) = self.relations.get((a.rel as usize).wrapping_sub(1)) else {
                    return Err(format!("undeclared relation {}", a.rel));
                };
                if a.args.len() != r.arity {
                    return Err(format!("relation {} has arity {}", a.rel, r.arity));
                }
                for t in &a.args {
                    match *t {
                        Term::Const(v) if v >= self.domain => return Err(format!("constant {v} outside the domain")),
                        Term::Var(v) if v >= c.nvars => return Err(format!("variable {v} out of range")),
                        _ => {}
                    }
                }
            }
        }
        // `Program.stratOk`: positive premises at most the head's stratum, negated ones below it
        let st = |r: u64| self.relations[r as usize - 1].stratum;
        for c in &self.clauses {
            let h = st(c.head.rel);
            if c.pos.iter().any(|a| st(a.rel) > h) || c.neg.iter().any(|a| st(a.rel) >= h) {
                return Err("the manifest's strata do not stratify the program".into());
            }
        }
        if self.constants.iter().any(|(_, v)| *v >= self.domain) {
            return Err("a named constant lies outside the domain".into());
        }
        if self.herbrand().len() > 1 << self.log_h || self.instances().len() > 1 << self.log_g {
            return Err("the tables are smaller than the Herbrand base or the instances".into());
        }
        Ok(())
    }

    /// The value of a named constant.
    pub fn constant(&self, name: &str) -> Option<u64> {
        self.constants.iter().find(|(n, _)| n == name).map(|&(_, v)| v)
    }

    /// The fact `name(args)`, padded to the width; values must lie in the domain.
    pub fn fact(&self, name: &str, args: &[u64]) -> Result<Fact, String> {
        let i = self.relations.iter().position(|r| r.name == name).ok_or_else(|| format!("unknown relation {name}"))?;
        if self.relations[i].arity != args.len() {
            return Err(format!("{name} has arity {}", self.relations[i].arity));
        }
        if args.iter().any(|&x| x >= self.domain) {
            return Err(format!("{name}: arguments must lie in [0, {})", self.domain));
        }
        let mut a = args.to_vec();
        a.resize(self.width, 0);
        Ok(Fact { rel: i as u64 + 1, args: a })
    }

    /// `Dsig.Datalog.Strat.herbrand`: relation by relation, argument tuples in `tuples` order.
    pub fn herbrand(&self) -> Vec<Fact> {
        self.relations
            .iter()
            .enumerate()
            .flat_map(|(i, r)| {
                tuples(self.domain, r.arity).into_iter().map(move |mut xs| {
                    xs.resize(self.width, 0);
                    Fact { rel: i as u64 + 1, args: xs }
                })
            })
            .collect()
    }

    /// `Dsig.Datalog.Strat.instances`: clause by clause, environments in `tuples` order.
    pub fn instances(&self) -> Vec<(usize, Vec<u64>)> {
        self.clauses.iter().enumerate().flat_map(|(i, c)| tuples(self.domain, c.nvars).into_iter().map(move |e| (i, e))).collect()
    }

    fn ground(&self, a: &Atom, env: &[u64]) -> Fact {
        let args = (0..self.width)
            .map(|j| match a.args.get(j) {
                Some(Term::Const(v)) => *v,
                Some(Term::Var(v)) => env.get(*v).copied().unwrap_or(0),
                None => 0,
            })
            .collect();
        Fact { rel: a.rel, args }
    }
}

/// `Dsig.Emit.Strat.InstData`: keys of one ground instance and its head's stratum.
struct Inst {
    head: usize,
    pos: Vec<usize>,
    neg: Vec<usize>,
    stratum: usize,
}

struct Keys {
    key: HashMap<Fact, usize>,
}

struct Ground {
    herbrand: Vec<Fact>,
    key: HashMap<Fact, usize>,
    insts: Vec<Inst>,
}

fn ground(p: &Program) -> Ground {
    let herbrand = p.herbrand();
    let key: HashMap<Fact, usize> = herbrand.iter().enumerate().map(|(i, f)| (f.clone(), i)).collect();
    let k = |f: Fact| key[&f];
    let insts = p
        .instances()
        .into_iter()
        .map(|(i, env)| {
            let c = &p.clauses[i];
            Inst {
                head: k(p.ground(&c.head, &env)),
                pos: c.pos.iter().map(|a| k(p.ground(a, &env))).collect(),
                neg: c.neg.iter().map(|a| k(p.ground(a, &env))).collect(),
                stratum: p.relations[c.head.rel as usize - 1].stratum,
            }
        })
        .collect();
    Ground { herbrand, key, insts }
}

/// The public columns: the EDB bit of every Herbrand row and the goal key.
pub fn public_columns(p: &Program, edb: &[Fact], goal: &Fact) -> Result<Columns, String> {
    // keys come from the Herbrand base alone; the ground instances are not needed here
    let key: HashMap<Fact, usize> = p.herbrand().into_iter().enumerate().map(|(i, f)| (f, i)).collect();
    let g = Keys { key };
    let th = 1usize << p.log_h;
    let mut e = vec![0u64; th];
    for f in edb {
        if p.clauses.iter().any(|c| c.head.rel == f.rel) {
            return Err("an EDB fact belongs to a relation the program defines".into());
        }
        e[*g.key.get(f).ok_or("an EDB fact lies outside the Herbrand base")?] = 1;
    }
    let gk = *g.key.get(goal).ok_or("the goal lies outside the Herbrand base")?;
    Ok(vec![("h".into(), "e".into(), e), ("goal".into(), "gk".into(), vec![gk as u64, 0])])
}

/// The canonical `(public, witness)` assignment (`buildStratWitness`).
pub fn build_witness(p: &Program, edb: &[Fact], goal: &Fact) -> Result<(Columns, Columns), String> {
    let g = ground(p);
    let kh = g.herbrand.len();
    let th = 1usize << p.log_h;
    let tg = 1usize << p.log_g;
    let rt = 1usize << p.log_range;
    let public = public_columns(p, edb, goal)?;
    let edb_keys: Vec<usize> = edb.iter().map(|f| g.key[f]).collect();
    let mut is_edb = vec![false; th];
    for &k in &edb_keys {
        is_edb[k] = true;
    }
    // perfectWitness
    let mut m = vec![false; kh];
    let mut rank = vec![0u64; kh];
    let mut sup: Vec<Option<usize>> = vec![None; kh];
    for &k in &edb_keys {
        m[k] = true;
    }
    let max_stratum = p.relations.iter().map(|r| r.stratum).fold(0, usize::max);
    let mut t = 1u64;
    let mut is_fresh = vec![false; kh];
    for s in 0..=max_stratum {
        for _ in 0..=kh {
            let mut fresh: Vec<(usize, usize)> = Vec::new();
            for (r, d) in g.insts.iter().enumerate() {
                if d.stratum == s
                    && !m[d.head]
                    && !is_fresh[d.head]
                    && d.pos.iter().all(|&k| m[k])
                    && d.neg.iter().all(|&k| !m[k])
                {
                    is_fresh[d.head] = true;
                    fresh.push((d.head, r));
                }
            }
            if fresh.is_empty() {
                break;
            }
            for (k, r) in fresh {
                m[k] = true;
                rank[k] = t;
                sup[k] = Some(r);
            }
            t += 1;
        }
    }
    let gk = g.key[goal];
    if !m[gk] {
        return Err("the goal is not in the perfect model".into());
    }
    let mb = |k: usize| k < kh && m[k];
    let rk = |k: usize| if k < kh { rank[k] } else { 0 };
    let inst = |r: usize| g.insts.get(r);
    let sup_row = |r: usize| inst(r).is_some_and(|d| !is_edb[d.head] && sup[d.head] == Some(r));
    let lit = |r: usize, t: usize| match inst(r) {
        None => false,
        Some(d) => {
            if t < p.pslots {
                d.pos.get(t).is_none_or(|&k| mb(k))
            } else {
                d.neg.get(t - p.pslots).is_none_or(|&k| !mb(k))
            }
        }
    };
    let l = p.pslots + p.nslots;
    let chain = |r: usize, t: usize| inst(r).is_some() && (0..=t).all(|u| lit(r, u));
    let fire = |r: usize| inst(r).is_some() && (0..l).all(|u| lit(r, u));
    let bit = |x: bool| x as u64;
    let hcol = |f: &dyn Fn(usize) -> u64| (0..th).map(f).collect::<Vec<_>>();
    let gcol = |f: &dyn Fn(usize) -> u64| (0..tg).map(f).collect::<Vec<_>>();
    let mut hc = vec![0u64; th];
    let mut hp = vec![vec![0u64; th]; p.pslots];
    let mut hn = vec![vec![0u64; th]; p.nslots];
    for r in 0..tg {
        if let Some(d) = inst(r) {
            if fire(r) {
                hc[d.head] += 1;
            }
            for (s, &k) in d.pos.iter().enumerate() {
                hp[s][k] += 1;
            }
            for (s, &k) in d.neg.iter().enumerate() {
                hn[s][k] += 1;
            }
        }
    }
    let s = |t: &str, c: String, v: Vec<u64>| (t.to_string(), c, v);
    let mut wit: Columns = vec![
        s("h", "m".into(), hcol(&|k| bit(mb(k)))),
        s("h", "rank".into(), hcol(&|k| rk(k))),
        s("h", "need".into(), hcol(&|k| bit(mb(k) && !is_edb[k]))),
        s("h", "hc".into(), hc),
        s("h", "hg".into(), hcol(&|k| bit(k == gk))),
    ];
    for (i, v) in hp.into_iter().enumerate() {
        wit.push(s("h", format!("hp{i}"), v));
    }
    for (i, v) in hn.into_iter().enumerate() {
        wit.push(s("h", format!("hn{i}"), v));
    }
    wit.push(s("g", "fire".into(), gcol(&|r| bit(fire(r)))));
    wit.push(s("g", "sup".into(), gcol(&|r| bit(sup_row(r)))));
    wit.push(s("g", "hrank".into(), gcol(&|r| if sup_row(r) { inst(r).map_or(0, |d| rk(d.head)) } else { 0 })));
    wit.push(s("g", "ms".into(), gcol(&|r| bit(sup_row(r)))));
    for i in 0..p.pslots {
        let pos = |r: usize| inst(r).and_then(|d| d.pos.get(i).copied());
        wit.push(s("g", format!("mb{i}"), gcol(&|r| bit(pos(r).is_some_and(mb)))));
        wit.push(s("g", format!("qr{i}"), gcol(&|r| pos(r).map_or(0, rk))));
        wit.push(s("g", format!("sp{i}"), gcol(&|r| bit(sup_row(r) && pos(r).is_some()))));
    }
    for i in 0..p.nslots {
        wit.push(s("g", format!("nb{i}"), gcol(&|r| bit(inst(r).and_then(|d| d.neg.get(i).copied()).is_some_and(mb)))));
    }
    for t in 0..l {
        wit.push(s("g", format!("cj{t}"), gcol(&|r| bit(chain(r, t)))));
    }
    let mut nr = vec![0u64; rt];
    for k in 0..th {
        let v = rk(k) as usize;
        if v >= rt {
            return Err("a rank exceeds the range table".into());
        }
        nr[v] += 1;
    }
    wit.push(s("rng", "nr".into(), nr));
    for i in 0..p.pslots {
        let mut nl = vec![0u64; rt];
        for r in 0..tg {
            if sup_row(r) {
                let d = inst(r).expect("supporting rows are live");
                if let Some(&k) = d.pos.get(i) {
                    if let Some(gap) = rk(d.head).checked_sub(rk(k) + 1) {
                        nl[gap as usize] += 1;
                    }
                }
            }
        }
        wit.push(s("rng", format!("nl{i}"), nl));
    }
    Ok((public, wit))
}

/// The pin `dsig-emit stratified` prints for a manifest (`manifest_pin=`).
pub fn manifest_pin(manifest: &str) -> [u8; 32] {
    let mut out = [0u8; 32];
    turboshake256(manifest.as_bytes(), MANIFEST_PIN_DOMAIN, &mut out);
    out
}

fn fps(v: &[u64]) -> Vec<Fp> {
    v.iter().map(|&x| Fp::new(x)).collect()
}

fn hex32(hex: &str) -> [u8; 32] {
    core::array::from_fn(|i| u8::from_str_radix(&hex[2 * i..2 * i + 2], 16).expect("hex pin"))
}

#[derive(Debug)]
pub enum StratVerifyError {
    /// The EDB or goal lies outside the Herbrand base.
    Instance(String),
    Proof(ZkVerifyError),
}

/// A Lean-emitted stratified descriptor together with the program it was compiled from.
pub struct StratCircuit {
    desc: PiopDescriptor,
    prog: Program,
}

impl StratCircuit {
    /// `strat_guard`: allow unless a deny rule fires.
    pub fn guard() -> Self {
        Self::load(
            pinned::Pinned::StratGuard.load(),
            include_str!("../tests/kat/strat_guard.slprog"),
            &hex32("e0c9dfa6dc0cc2c5976ff6a0a8b7a6c1db988472321155d1e71d47dbad6e3cce"),
        )
        .expect("pinned strat_guard")
    }

    /// `policy_tool`: the agent tool-call guardrail (`Dsig.Policy.Agent.toolPolicyText`).
    pub fn policy_tool() -> Self {
        Self::load(
            pinned::Pinned::PolicyTool.load(),
            include_str!("../tests/kat/policy_tool.slprog"),
            &hex32("ea2eee49315d4ac943414e58fb4b03639e615118b3aba66a99e8f84eb69ba3a7"),
        )
        .expect("pinned policy_tool")
    }

    /// A descriptor loaded under its pin and the manifest `dsig-emit stratified` wrote next to it,
    /// under the manifest pin it printed. The two pins are trusted as a pair from one emission; the
    /// shape check only catches a manifest whose dimensions differ from the descriptor's.
    pub fn load(desc: PiopDescriptor, manifest: &str, pin: &[u8; 32]) -> Result<Self, String> {
        if &manifest_pin(manifest) != pin {
            return Err("manifest does not match its pin".into());
        }
        let prog = Program::from_manifest(manifest)?;
        let (_, h) = desc.table("h").ok_or("no h table")?;
        let (_, g) = desc.table("g").ok_or("no g table")?;
        let (_, rng) = desc.table("rng").ok_or("no rng table")?;
        let edge = |t: &dsig_piop::ir::Table, pre: &str, n: usize| {
            (n == 0 || t.column(&format!("{pre}{}", n - 1)).is_some()) && t.column(&format!("{pre}{n}")).is_none()
        };
        let shape = h.rows() == 1 << prog.log_h
            && g.rows() == 1 << prog.log_g
            && rng.rows() == 1 << prog.log_range
            && edge(g, "pk", prog.pslots)
            && edge(g, "nk", prog.nslots)
            && edge(g, "cj", prog.pslots + prog.nslots);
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

    pub fn witness(&self, edb: &[Fact], goal: &Fact) -> Result<Witness<'_>, String> {
        let (public, wit) = build_witness(&self.prog, edb, goal)?;
        let mut w = Witness::new(&self.desc);
        for (t, c, v) in public.into_iter().chain(wit) {
            w.set(&t, &c, fps(&v)).map_err(|e| format!("{e:?}"))?;
        }
        Ok(w)
    }

    /// HVZK proof that `goal` is in the perfect model over `edb`.
    pub fn prove(&self, edb: &[Fact], goal: &Fact, rng: &mut XofRng) -> Result<ZkPiopProof, String> {
        let (proof, keccak) =
            prove_zk(&self.witness(edb, goal)?, rng, &mut Transcript::new(PROTOCOL)).map_err(|e| format!("{e:?}"))?;
        debug_assert!(keccak.is_empty());
        Ok(proof)
    }

    pub fn verify(&self, edb: &[Fact], goal: &Fact, proof: &ZkPiopProof) -> Result<(), StratVerifyError> {
        let public = public_columns(&self.prog, edb, goal).map_err(StratVerifyError::Instance)?;
        let mut p = PublicInputs::new(&self.desc);
        for (t, c, v) in public {
            p.set(&t, &c, fps(&v)).map_err(|e| StratVerifyError::Proof(ZkVerifyError::PublicInputs(e)))?;
        }
        verify_zk_closed(&p, proof, &mut Transcript::new(PROTOCOL)).map_err(StratVerifyError::Proof)
    }
}
