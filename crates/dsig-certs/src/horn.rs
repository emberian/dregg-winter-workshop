//! The Horn layer (`lean/Dsig/Horn`): parse, CTL and e-graph certificates through the generic
//! [`datalog`](crate::datalog) circuit, with the public EDB built here from the statement.
//!
//! Each Lean theorem (`cfgDescriptor_sound`, `ctlDescriptor_sound`, `egraphDescriptor_sound`)
//! assumes the public EDB rows lie in the honest encoding of the statement (`wordEdb`,
//! `kripkeEdb`, `dagEdb`) and the public goal is the one the statement names. These types never
//! take facts from the caller: they build that encoding from the word, the Kripke structure or the
//! term DAG, so a verifier using them discharges the hypothesis by construction. They also refuse
//! what the encoding cannot carry (values at or above `p61`) and, for e-graphs, what the theorem's
//! `dagWfB` check refuses (a child that does not precede its parent) and ids outside the DAG.
//!
//! The greatest-fixpoint layer (`Dsig.Horn.Gfp`, `Dsig.Horn.CtlNu`) has no rank bounds and a
//! different witness: [`build_gfp_witness`] lays out a committed invariant from [`greatest_model`].
//!
//! Parity games ([`ParityCertificate`], `Dsig.Horn.Parity`) reuse the same builder: the greatest
//! model of the progress-measure program contains a ranking whenever Eve wins with ranks below the
//! comparison table's bound.
//!
//! The fixtures (`brackets`, `ctl_fixture`, `nu_fixture`, `parity d1/d2`, `ring`) are the circuits `lean/scripts/HornFixtures.lean`
//! emits, loaded under the pins it wrote.

use crate::datalog::{Columns, DatalogCircuit, DatalogVerifyError, Fact, PROTOCOL, Program, Term, public_columns};
use crate::pinned::load_user;
use dsig_field::rng::XofRng;
use dsig_field::{Fp, Transcript};
use dsig_piop::{Witness, ZkPiopProof, prove_zk};
use std::collections::{BTreeSet, HashMap, HashSet};

fn hex32(s: &str) -> Result<[u8; 32], String> {
    if s.len() != 64 {
        return Err("a pin is 64 hex digits".into());
    }
    let mut out = [0u8; 32];
    for (i, b) in out.iter_mut().enumerate() {
        *b = u8::from_str_radix(&s[2 * i..2 * i + 2], 16).map_err(|_| "a pin is hex")?;
    }
    Ok(out)
}

/// A descriptor, its manifest and the `<descriptor pin> <manifest pin>` line `HornFixtures` wrote.
pub fn load(cbor: &[u8], manifest: &str, pins: &str) -> Result<DatalogCircuit, String> {
    let mut it = pins.split_whitespace();
    let dpin = hex32(it.next().ok_or("missing descriptor pin")?)?;
    let mpin = hex32(it.next().ok_or("missing manifest pin")?)?;
    let desc = load_user(cbor, &dpin).map_err(|e| format!("{e:?}"))?;
    DatalogCircuit::load(desc, manifest, &mpin)
}

fn relation_is(c: &DatalogCircuit, i: usize, name: &str, arity: usize) -> bool {
    c.program().relations.get(i).is_some_and(|(n, a)| n == name && *a == arity)
}

fn instance(e: String) -> DatalogVerifyError {
    DatalogVerifyError::Instance(e)
}

// ---- context-free parsing ----

/// Parse certificates for one grammar: the statement is a word, the claim `word ∈ L(G)`.
pub struct CfgCertificate {
    c: DatalogCircuit,
    start: String,
}

impl CfgCertificate {
    /// `S → ε | ( S ) S` with `( = 1`, `) = 2` (`Dsig.Horn.Cfg.bracketGrammar`).
    pub fn brackets() -> Self {
        const PIN: &str = "8a789a787e3a004aa2168fd8edc6ec743e75c5927bc4a9213a2d79e0aad69d45";
        let pins = include_str!("../tests/kat/horn_cfg_brackets.pins");
        assert!(pins.starts_with(PIN));
        let c = load(
            include_bytes!("../tests/kat/horn_cfg_brackets.dsig.cbor"),
            include_str!("../tests/kat/horn_cfg_brackets.dlprog"),
            pins,
        )
        .expect("pinned horn_cfg_brackets");
        Self::new(c, 0).expect("bracket grammar layout")
    }

    /// A circuit `cfgCircuit G` with relations `tok/3`, `pos/1`, `n0/2`, … (`cfgNames G`). Not
    /// public: the layout does not identify `cfgProgram G` (a weakened grammar program has the same
    /// relations); the pins do, so only pinned circuits are offered.
    pub(crate) fn new(c: DatalogCircuit, start: u64) -> Result<Self, String> {
        let start = format!("n{start}");
        let ok = relation_is(&c, 0, "tok", 3)
            && relation_is(&c, 1, "pos", 1)
            && c.program().relations.iter().any(|(n, a)| *n == start && *a == 2);
        if !ok {
            return Err("not a cfgCircuit relation layout".into());
        }
        Ok(Self { c, start })
    }

    pub fn circuit(&self) -> &DatalogCircuit {
        &self.c
    }

    /// `wordEdb word` and the goal `n_start(0, |word|)`.
    pub fn statement(&self, word: &[u64]) -> Result<(Vec<Fact>, Fact), String> {
        let p = self.c.program();
        let n = word.len() as u64;
        let mut edb = Vec::with_capacity(2 * word.len() + 1);
        for (i, &a) in word.iter().enumerate() {
            edb.push(p.fact("tok", &[i as u64, a, i as u64 + 1])?);
        }
        for i in 0..=n {
            edb.push(p.fact("pos", &[i])?);
        }
        Ok((edb, p.fact(&self.start, &[0, n])?))
    }

    pub fn prove(&self, word: &[u64], rng: &mut XofRng) -> Result<ZkPiopProof, String> {
        let (edb, goal) = self.statement(word)?;
        self.c.prove(&edb, &goal, rng)
    }

    pub fn verify(&self, word: &[u64], proof: &ZkPiopProof) -> Result<(), DatalogVerifyError> {
        let (edb, goal) = self.statement(word).map_err(instance)?;
        self.c.verify(&edb, &goal, proof)
    }
}

// ---- CTL ----

/// A finite Kripke structure: world `w` has successors `succs[w]` (in order) and proposition `p`
/// holds at `w` iff `label[w][p]`. Every world labels the same number of propositions.
pub struct Kripke {
    pub succs: Vec<Vec<u64>>,
    pub label: Vec<Vec<bool>>,
}

/// CTL certificates for the subformulas of one formula: the statement is a structure, a world and
/// a subformula index (its position in `Dsig.Horn.Ctl.subs φ`).
pub struct CtlCertificate {
    c: DatalogCircuit,
}

impl CtlCertificate {
    /// `(E[p U q] ∧ AX ¬q ∧ EX ⊤) ∨ A[p U q]` (`Dsig.Horn.Ctl.ctlFixture`).
    pub fn ctl_fixture() -> Self {
        const PIN: &str = "d27d979678407f2c0a86baacebfddefffeb2713a3688a3cba90c0eac106cae17";
        let pins = include_str!("../tests/kat/horn_ctl.pins");
        assert!(pins.starts_with(PIN));
        let c = load(
            include_bytes!("../tests/kat/horn_ctl.dsig.cbor"),
            include_str!("../tests/kat/horn_ctl.dlprog"),
            pins,
        )
        .expect("pinned horn_ctl");
        Self::new(c).expect("ctl layout")
    }

    /// A circuit `ctlCircuit φ` with relations `lab/2`, `nlab/2`, `edge/4`, `deg/2`, `s0/1`, `c0/2`,
    /// … (`ctlNames φ`), whose descriptor is the rank-bounded one. Refuses a rank-free descriptor.
    /// Not public: a weakened CTL program (`ctl_ax_lowered_as_ex_accepts_false_ax`) has the same
    /// layout; only the pins identify `ctlProgram φ`.
    pub(crate) fn new(c: DatalogCircuit) -> Result<Self, String> {
        kripke_layout(&c)?;
        if !rank_bounded(&c) {
            return Err("a CTL (least-fixpoint) certificate needs the rank-bounded descriptor".into());
        }
        Ok(Self { c })
    }

    pub fn circuit(&self) -> &DatalogCircuit {
        &self.c
    }

    /// `kripkeEdb m` and the goal `s{subformula}(world)`.
    pub fn statement(&self, m: &Kripke, subformula: usize, world: u64) -> Result<(Vec<Fact>, Fact), String> {
        kripke_statement(&self.c, m, subformula, world)
    }

    pub fn prove(&self, m: &Kripke, subformula: usize, world: u64, rng: &mut XofRng) -> Result<ZkPiopProof, String> {
        let (edb, goal) = self.statement(m, subformula, world)?;
        self.c.prove(&edb, &goal, rng)
    }

    pub fn verify(&self, m: &Kripke, subformula: usize, world: u64, proof: &ZkPiopProof) -> Result<(), DatalogVerifyError> {
        let (edb, goal) = self.statement(m, subformula, world).map_err(instance)?;
        self.c.verify(&edb, &goal, proof)
    }
}

/// `kripkeEdb m` and the goal `s{subformula}(world)` for a `ctlCircuit` or a `nuCircuit`.
fn kripke_statement(c: &DatalogCircuit, m: &Kripke, subformula: usize, world: u64) -> Result<(Vec<Fact>, Fact), String> {
    if m.succs.len() != m.label.len() {
        return Err("succs and label cover different worlds".into());
    }
    let props = m.label.first().map_or(0, Vec::len);
    if m.label.iter().any(|l| l.len() != props) {
        return Err("every world labels the same propositions".into());
    }
    let n = m.succs.len() as u64;
    if world >= n || m.succs.iter().flatten().any(|&u| u >= n) {
        return Err("a world or successor id is not a world of the structure".into());
    }
    let p = c.program();
    let mut edb = Vec::new();
    for (w, ss) in m.succs.iter().enumerate() {
        let w = w as u64;
        for (q, &b) in m.label[w as usize].iter().enumerate() {
            edb.push(p.fact(if b { "lab" } else { "nlab" }, &[w, q as u64])?);
        }
        for (k, &u) in ss.iter().enumerate() {
            edb.push(p.fact("edge", &[w, k as u64, k as u64 + 1, u])?);
        }
        edb.push(p.fact("deg", &[w, ss.len() as u64])?);
    }
    Ok((edb, p.fact(&format!("s{subformula}"), &[world])?))
}

/// The least-fixpoint (`compileDatalogDescriptor`) and greatest-fixpoint (`gfpDescriptor`)
/// descriptors differ only in their before-bounds: the first has `1 + slots` (rank range and one
/// strict descent per slot), the second none.
fn rank_bounded(c: &DatalogCircuit) -> bool {
    c.descriptor().before_bounds().len() == 1 + c.program().slots
}

fn rank_free(c: &DatalogCircuit) -> bool {
    c.descriptor().before_bounds().is_empty()
}

fn kripke_layout(c: &DatalogCircuit) -> Result<(), String> {
    let ok = relation_is(c, 0, "lab", 2) && relation_is(c, 1, "nlab", 2) && relation_is(c, 2, "edge", 4) && relation_is(c, 3, "deg", 2);
    if ok { Ok(()) } else { Err("not a ctlCircuit/nuCircuit relation layout".into()) }
}

// ---- invariants: the greatest-fixpoint layer ----

/// A ground rule instance: the rule's index, its variable values, its body facts.
type Instance = (usize, Vec<u64>, Vec<Fact>);

/// Every ground instance of `p`'s rules whose body lies in `set`, with its head, in an order that
/// depends on `set`'s contents only (facts by relation, then arguments), so that the supporting
/// instance [`greatest_model`] keeps, and the witness built from it, are the same on every run.
fn instances(p: &Program, set: &HashSet<Fact>) -> Vec<(Fact, Instance)> {
    let mut sorted: Vec<&Fact> = set.iter().collect();
    sorted.sort_by(|x, y| (x.rel, &x.args).cmp(&(y.rel, &y.args)));
    let mut out = Vec::new();
    for (ri, r) in p.rules.iter().enumerate() {
        let mut partial: Vec<(Vec<Option<u64>>, Vec<Fact>)> = vec![(vec![None; p.vars], Vec::new())];
        for a in &r.body {
            let mut next = Vec::new();
            for (env, body) in &partial {
                'facts: for f in sorted.iter().copied().filter(|f| f.rel == a.rel) {
                    let mut e = env.clone();
                    for j in 0..p.width {
                        match a.args.get(j).copied().unwrap_or(Term::Const(0)) {
                            Term::Const(c) if f.args[j] != c => continue 'facts,
                            Term::Const(_) => {}
                            Term::Var(v) => match e[v] {
                                Some(x) if x != f.args[j] => continue 'facts,
                                Some(_) => {}
                                None => e[v] = Some(f.args[j]),
                            },
                        }
                    }
                    let mut b = body.clone();
                    b.push(f.clone());
                    next.push((e, b));
                }
            }
            partial = next;
        }
        for (env, body) in partial {
            let Some(args) = (0..p.width)
                .map(|j| match r.head.args.get(j).copied().unwrap_or(Term::Const(0)) {
                    Term::Const(c) => Some(c),
                    Term::Var(v) => env[v],
                })
                .collect::<Option<Vec<u64>>>()
            else {
                unreachable!("validate_program refuses rules that do not bind their head variables")
            };
            let vals = env.iter().map(|x| x.unwrap_or(0)).collect();
            out.push((Fact { rel: r.head.rel, args }, (ri, vals, body)));
        }
    }
    out
}

/// Facts `greatest_model` may enumerate before giving up.
const MAX_CANDIDATES: usize = 1 << 20;

/// A caller-built [`Program`] has public fields; refuse what would index out of bounds.
fn validate_program(p: &Program) -> Result<(), String> {
    if !(1..=24).contains(&p.log_rows) || !(1..=24).contains(&p.log_range) {
        return Err("log_rows and log_range must be in 1..=24".into());
    }
    for r in &p.rules {
        for a in std::iter::once(&r.head).chain(&r.body) {
            if a.rel == 0 || a.rel as usize > p.relations.len() || a.args.len() > p.width {
                return Err(format!("a rule names relation {} with {} arguments", a.rel, a.args.len()));
            }
            if a.args.iter().any(|t| matches!(t, Term::Var(v) if *v >= p.vars)) {
                return Err("a rule variable is out of range".into());
            }
        }
        if r.body.len() > p.slots {
            return Err("a rule has more body atoms than slots".into());
        }
        let bound: HashSet<usize> =
            r.body.iter().flat_map(|a| a.args.iter()).filter_map(|t| if let Term::Var(v) = t { Some(*v) } else { None }).collect();
        if r.head.args.iter().any(|t| matches!(t, Term::Var(v) if !bound.contains(v))) {
            // `Derives` and `GfpDerives` would read such a rule for every value of the variable;
            // the `.dl` parser refuses it, and so does this builder rather than skip its instances.
            return Err("a head variable the body does not bind (rules must be range-restricted)".into());
        }
    }
    Ok(())
}

/// The greatest model of `p` over `edb` **over a finite domain**: the values of the EDB, the
/// program's constants, `0` and `extra` (the goal's values). It starts from every fact over that
/// domain and drops unsupported ones until nothing changes, recording one supporting instance per
/// derived fact.
///
/// This is `Dsig.Horn.GfpDerives` restricted to the domain, not all of it. A rule like
/// `p(x) :- p(x)` supports `p(n)` for every `n`; only the values in the domain are found. For the
/// translations in `lean/Dsig/Horn` every recursive rule binds its head variables through an EDB
/// atom (`edge`), so their greatest models lie over the EDB's values and nothing is missed. In
/// general a refused goal may still be true (incompleteness); a returned witness is always checked
/// by the verifier. Refuses (`Err`) a candidate set above `2^20` facts.
pub fn greatest_model(p: &Program, edb: &[Fact], extra: &[u64]) -> Result<HashMap<Fact, Option<Instance>>, String> {
    validate_program(p)?;
    for f in edb {
        p.check_fact(f)?;
    }
    let mut dom: BTreeSet<u64> = edb.iter().flat_map(|f| f.args.iter().copied()).collect();
    dom.insert(0);
    dom.extend(extra.iter().copied());
    for r in &p.rules {
        for a in std::iter::once(&r.head).chain(&r.body) {
            for t in &a.args {
                if let Term::Const(c) = t {
                    dom.insert(*c);
                }
            }
        }
    }
    let dom: Vec<u64> = dom.into_iter().collect();
    let heads: BTreeSet<u64> = p.rules.iter().map(|r| r.head.rel).collect();
    let mut set: HashSet<Fact> = edb.iter().cloned().collect();
    let mut candidates = 0usize;
    for &rel in &heads {
        let arity = p.relations[rel as usize - 1].1;
        candidates = dom.len().checked_pow(arity as u32).and_then(|n| n.checked_add(candidates)).unwrap_or(usize::MAX);
        if candidates > MAX_CANDIDATES {
            return Err(format!("more than {MAX_CANDIDATES} candidate facts over a domain of {}", dom.len()));
        }
        let mut tuples: Vec<Vec<u64>> = vec![Vec::new()];
        for _ in 0..arity {
            tuples = tuples.iter().flat_map(|t| dom.iter().map(move |&x| [t.as_slice(), &[x]].concat())).collect();
        }
        for mut t in tuples {
            t.resize(p.width, 0);
            set.insert(Fact { rel, args: t });
        }
    }
    let edb_set: HashSet<Fact> = edb.iter().cloned().collect();
    loop {
        let mut support: HashMap<Fact, Option<Instance>> = edb.iter().map(|f| (f.clone(), None)).collect();
        for (head, inst) in instances(p, &set) {
            if !edb_set.contains(&head) {
                support.entry(head).or_insert(Some(inst));
            }
        }
        if support.len() == set.len() {
            return Ok(support);
        }
        set = support.keys().cloned().collect();
    }
}

/// A witness of `gfpDescriptor`: the EDB rows, then the derived facts the goal's support reaches,
/// each with its supporting instance; rows may support each other in a cycle. Ranks are `0` (the
/// descriptor has no rank bounds).
pub fn build_gfp_witness(p: &Program, edb: &[Fact], goal: &Fact) -> Result<(Columns, Columns), String> {
    validate_program(p)?;
    for f in edb.iter().chain(std::iter::once(goal)) {
        p.check_fact(f)?;
    }
    let w = p.width;
    let t_rows = 1usize << p.log_rows;
    let rt = 1usize << p.log_range;
    if edb.len() > t_rows {
        return Err(format!("{} EDB facts, the circuit has {t_rows} rows", edb.len()));
    }
    let model = greatest_model(p, edb, &goal.args)?;
    if !model.contains_key(goal) {
        return Err("goal not in the greatest model".into());
    }
    // the derived facts reachable from the goal through supports
    let mut order: Vec<Fact> = Vec::new();
    let mut seen: HashSet<Fact> = HashSet::new();
    let mut stack = vec![goal.clone()];
    while let Some(f) = stack.pop() {
        if !seen.insert(f.clone()) {
            continue;
        }
        if let Some(Some((_, _, body))) = model.get(&f) {
            order.push(f.clone());
            stack.extend(body.iter().rev().cloned());
        }
    }
    let e = edb.len();
    if e + order.len() > t_rows {
        return Err(format!("needs {} rows, the circuit has {t_rows}", e + order.len()));
    }
    let row_of = |f: &Fact| -> usize {
        match edb.iter().position(|g| g == f) {
            Some(r) => r,
            None => e + order.iter().position(|g| g == f).expect("support closure"),
        }
    };
    // per row: rule and values, fact, body slots (fact, row)
    let mut rows: Vec<(Option<(usize, Vec<u64>)>, Fact, Vec<(Fact, usize)>)> =
        edb.iter().map(|f| (None, f.clone(), Vec::new())).collect();
    for f in &order {
        let Some(Some((ri, vals, body))) = model.get(f) else { unreachable!() };
        rows.push((Some((*ri, vals.clone())), f.clone(), body.iter().map(|b| (b.clone(), row_of(b))).collect()));
    }
    let zero = Fact { rel: 0, args: vec![0; w] };
    while rows.len() < t_rows {
        rows.push((None, zero.clone(), Vec::new()));
    }
    let goal_row = row_of(goal);
    let col = |f: &dyn Fn(usize) -> u64| -> Vec<u64> { (0..t_rows).map(f).collect() };
    let s = |t: &str, c: String, v: Vec<u64>| (t.to_string(), c, v);
    let public = public_columns(p, edb, goal)?;
    let mut wit: Columns = Vec::new();
    for i in 0..p.rules.len() {
        wit.push(s("fact", format!("r{i}"), col(&|r| matches!(&rows[r].0, Some((ri, _)) if *ri == i) as u64)));
    }
    for v in 0..p.vars {
        wit.push(s("fact", format!("x{v}"), col(&|r| rows[r].0.as_ref().map_or(0, |(_, vals)| vals[v]))));
    }
    wit.push(s("fact", "hr".into(), col(&|r| rows[r].1.rel)));
    wit.push(s("fact", "rank".into(), vec![0; t_rows]));
    wit.push(s("fact", "mg".into(), col(&|r| (r == goal_row) as u64)));
    for j in 0..w {
        wit.push(s("fact", format!("h{j}"), col(&|r| rows[r].1.args[j])));
    }
    for k in 0..p.slots {
        wit.push(s("fact", format!("b{k}"), col(&|r| (k < rows[r].2.len()) as u64)));
        wit.push(s("fact", format!("br{k}"), col(&|r| rows[r].2.get(k).map_or(0, |(f, _)| f.rel))));
        wit.push(s("fact", format!("q{k}"), vec![0; t_rows]));
        let mut m = vec![0u64; t_rows];
        for row in &rows {
            if let Some((_, target)) = row.2.get(k) {
                m[*target] += 1;
            }
        }
        wit.push(s("fact", format!("m{k}"), m));
        for j in 0..w {
            wit.push(s("fact", format!("ba{k}_{j}"), col(&|r| rows[r].2.get(k).map_or(0, |(f, _)| f.args[j]))));
        }
    }
    wit.push(s("goal", "inv".into(), vec![Fp::new(goal.rel).inverse().value(), 0]));
    let mut nr = vec![0u64; rt];
    nr[0] = t_rows as u64;
    wit.push(s("rng", "nr".into(), nr));
    for k in 0..p.slots {
        wit.push(s("rng", format!("nl{k}"), vec![0; rt]));
    }
    Ok((public, wit))
}

/// Invariant certificates (`EG`, `AG`, …) for the subformulas of one `ν`-formula, through
/// `gfpDescriptor (nuCircuit φ)` (`Dsig.Horn.CtlNu.nuCtlDescriptor_sound`). The statement is as for
/// [`CtlCertificate`].
pub struct NuCtlCertificate {
    c: DatalogCircuit,
}

impl NuCtlCertificate {
    /// `AG (p ∨ q) ∧ EG p ∧ AX ⊤` (`Dsig.Horn.CtlNu.nuFixture`).
    pub fn nu_fixture() -> Self {
        const PIN: &str = "c0eb705dbae21c4ad00476dc77042a9b9465f4d0f118e0ac7ba9dbc0a9dd9b2b";
        let pins = include_str!("../tests/kat/horn_ctl_nu.pins");
        assert!(pins.starts_with(PIN));
        let c = load(
            include_bytes!("../tests/kat/horn_ctl_nu.dsig.cbor"),
            include_str!("../tests/kat/horn_ctl_nu.dlprog"),
            pins,
        )
        .expect("pinned horn_ctl_nu");
        Self::new(c).expect("nu layout")
    }

    /// A circuit whose descriptor is `gfpDescriptor (nuCircuit φ)`. This checks the relation layout
    /// and that the descriptor is rank-free; it cannot check that the program is a `ν`-program.
    /// Least-fixpoint rules read coinductively mean something else (the `E[p U q]` rules become
    /// weak until: `rank_free_descriptor_accepts_unfounded_eu_rank_bounded_rejects`), and that circuit's
    /// descriptor passes both checks. So this is not public: invariant certificates come only
    /// from circuits pinned here ([`Self::nu_fixture`]), as `HornFixtures` emitted them.
    pub(crate) fn new(c: DatalogCircuit) -> Result<Self, String> {
        kripke_layout(&c)?;
        if !rank_free(&c) {
            return Err("an invariant certificate needs the rank-free descriptor (gfpDescriptor)".into());
        }
        Ok(Self { c })
    }

    pub fn circuit(&self) -> &DatalogCircuit {
        &self.c
    }

    pub fn statement(&self, m: &Kripke, subformula: usize, world: u64) -> Result<(Vec<Fact>, Fact), String> {
        kripke_statement(&self.c, m, subformula, world)
    }

    /// The witness [`build_gfp_witness`] lays out for the statement.
    pub fn witness(&self, m: &Kripke, subformula: usize, world: u64) -> Result<Witness<'_>, String> {
        let (edb, goal) = self.statement(m, subformula, world)?;
        let (public, wit) = build_gfp_witness(self.c.program(), &edb, &goal)?;
        let mut w = Witness::new(self.c.descriptor());
        for (t, c, v) in public.into_iter().chain(wit) {
            w.set(&t, &c, v.iter().map(|&x| Fp::new(x)).collect()).map_err(|e| format!("{e:?}"))?;
        }
        Ok(w)
    }

    pub fn prove(&self, m: &Kripke, subformula: usize, world: u64, rng: &mut XofRng) -> Result<ZkPiopProof, String> {
        let w = self.witness(m, subformula, world)?;
        let (proof, keccak) = prove_zk(&w, rng, &mut Transcript::new(PROTOCOL)).map_err(|e| format!("{e:?}"))?;
        debug_assert!(keccak.is_empty());
        Ok(proof)
    }

    pub fn verify(&self, m: &Kripke, subformula: usize, world: u64, proof: &ZkPiopProof) -> Result<(), DatalogVerifyError> {
        let (edb, goal) = self.statement(m, subformula, world).map_err(instance)?;
        self.c.verify(&edb, &goal, proof)
    }
}

// ---- parity games: progress measures through the greatest-fixpoint layer ----

/// A finite game: position `v` is Eve's iff `eve[v]`, has priority `prio[v]` and successors
/// `succs[v]` in order (`Dsig.Horn.Parity.Game`).
pub struct Game {
    pub eve: Vec<bool>,
    pub prio: Vec<u64>,
    pub succs: Vec<Vec<u64>>,
}

/// Parity-game certificates (`Dsig.Horn.Parity.parityDescriptor_sound`): the statement is a game,
/// the bound `n_ranks` of the public comparison table and a position, the claim that Eve wins
/// from it. The witness is a progress measure, found by [`greatest_model`].
pub struct ParityCertificate {
    c: DatalogCircuit,
    d: usize,
}

impl ParityCertificate {
    /// `gfpDescriptor (parityCircuit 1 7 6)`: priorities 0, 1, 2 (Büchi and co-Büchi).
    pub fn d1() -> Self {
        const PIN: &str = "9e36344facaefe5727eea0fcc8c49e65e1f000cf5ba2c2656e457c8bf3c84176";
        let pins = include_str!("../tests/kat/horn_parity_d1.pins");
        assert!(pins.starts_with(PIN));
        let c = load(
            include_bytes!("../tests/kat/horn_parity_d1.dsig.cbor"),
            include_str!("../tests/kat/horn_parity_d1.dlprog"),
            pins,
        )
        .expect("pinned horn_parity_d1");
        Self::new(c, 1).expect("parity layout")
    }

    /// `gfpDescriptor (parityCircuit 2 7 6)`: priorities 0 to 4.
    pub fn d2() -> Self {
        const PIN: &str = "b5bf25fb472d8ae46202986871e233e8faaae0f27cb529f5c1a2584cc667ecd0";
        let pins = include_str!("../tests/kat/horn_parity_d2.pins");
        assert!(pins.starts_with(PIN));
        let c = load(
            include_bytes!("../tests/kat/horn_parity_d2.dsig.cbor"),
            include_str!("../tests/kat/horn_parity_d2.dlprog"),
            pins,
        )
        .expect("pinned horn_parity_d2");
        Self::new(c, 2).expect("parity layout")
    }

    /// Not public for the reason `NuCtlCertificate::new` is not: the layout and the absence of rank
    /// bounds do not identify `parityProgram d`; the pins do.
    pub(crate) fn new(c: DatalogCircuit, d: usize) -> Result<Self, String> {
        let names = [("pos", 3), ("move", 4), ("deg", 2), ("lt", 2), ("num", 1), ("eve_wins", 1), ("win", d + 1)];
        let ok = c.program().relations.len() == 8 + 2 * d
            && names.iter().enumerate().all(|(i, (n, a))| relation_is(&c, i, n, *a))
            && (0..=2 * d).all(|p| relation_is(&c, 7 + p, &format!("c{p}"), d + 2));
        if !ok {
            return Err("not a parityCircuit relation layout".into());
        }
        if !rank_free(&c) {
            return Err("a parity certificate needs the rank-free descriptor (gfpDescriptor)".into());
        }
        Ok(Self { c, d })
    }

    pub fn circuit(&self) -> &DatalogCircuit {
        &self.c
    }

    /// `gameEdb d G N` and the goal `eve_wins(v0)`.
    pub fn statement(&self, g: &Game, n_ranks: u64, v0: u64) -> Result<(Vec<Fact>, Fact), String> {
        let n = g.eve.len();
        if g.prio.len() != n || g.succs.len() != n {
            return Err("eve, prio and succs cover different positions".into());
        }
        if g.prio.iter().any(|&p| p > 2 * self.d as u64) {
            return Err(format!("priorities above {} have no rules in this circuit", 2 * self.d));
        }
        if v0 >= n as u64 || g.succs.iter().flatten().any(|&u| u >= n as u64) {
            return Err("a position or successor id is not a position of the game".into());
        }
        let rows = 1u64 << self.c.program().log_rows;
        if n_ranks.saturating_mul(n_ranks.saturating_add(1)) / 2 > rows {
            return Err(format!("a comparison table up to {n_ranks} has more rows than the circuit"));
        }
        let p = self.c.program();
        let mut edb = Vec::new();
        for v in 0..n {
            let vv = v as u64;
            edb.push(p.fact("pos", &[vv, g.eve[v] as u64, g.prio[v]])?);
            for (k, &u) in g.succs[v].iter().enumerate() {
                edb.push(p.fact("move", &[vv, k as u64, k as u64 + 1, u])?);
            }
            edb.push(p.fact("deg", &[vv, g.succs[v].len() as u64])?);
        }
        for b in 0..n_ranks {
            for a in 0..b {
                edb.push(p.fact("lt", &[a, b])?);
            }
        }
        for a in 0..n_ranks {
            edb.push(p.fact("num", &[a])?);
        }
        Ok((edb, p.fact("eve_wins", &[v0])?))
    }

    pub fn witness(&self, g: &Game, n_ranks: u64, v0: u64) -> Result<Witness<'_>, String> {
        let (edb, goal) = self.statement(g, n_ranks, v0)?;
        let (public, wit) = build_gfp_witness(self.c.program(), &edb, &goal)?;
        let mut w = Witness::new(self.c.descriptor());
        for (t, c, v) in public.into_iter().chain(wit) {
            w.set(&t, &c, v.iter().map(|&x| Fp::new(x)).collect()).map_err(|e| format!("{e:?}"))?;
        }
        Ok(w)
    }

    pub fn prove(&self, g: &Game, n_ranks: u64, v0: u64, rng: &mut XofRng) -> Result<ZkPiopProof, String> {
        let w = self.witness(g, n_ranks, v0)?;
        let (proof, keccak) = prove_zk(&w, rng, &mut Transcript::new(PROTOCOL)).map_err(|e| format!("{e:?}"))?;
        debug_assert!(keccak.is_empty());
        Ok(proof)
    }

    pub fn verify(&self, g: &Game, n_ranks: u64, v0: u64, proof: &ZkPiopProof) -> Result<(), DatalogVerifyError> {
        let (edb, goal) = self.statement(g, n_ranks, v0).map_err(instance)?;
        self.c.verify(&edb, &goal, proof)
    }
}

/// A deterministic parity automaton (`Dsig.Horn.Omega.Dpa`): `step[q][a]` and `prio[q]`.
pub struct Dpa {
    pub init: u64,
    pub step: Vec<Vec<u64>>,
    pub prio: Vec<u64>,
}

/// A nondeterministic Büchi automaton (`Dsig.Horn.Omega.Nba`): `step[q][a]` lists successors.
pub struct Nba {
    pub init: u64,
    pub step: Vec<Vec<Vec<u64>>>,
    pub accepting: Vec<bool>,
}

/// `Dsig.Horn.Omega.enc`: `w * Q + q`, refusing a world outside the structure (whose position could
/// otherwise wrap onto a real one; Lean's `enc` does not wrap).
fn product_pos(worlds: usize, q: usize, u: u64, st: u64) -> Result<u64, String> {
    if u as usize >= worlds || u >= worlds as u64 {
        return Err(format!("successor {u} is not a world of the structure"));
    }
    u.checked_mul(q as u64).and_then(|x| x.checked_add(st)).ok_or_else(|| "product position overflows".into())
}

/// `Dsig.Horn.Omega.dpaProduct`: Adam moves along the structure, the automaton follows on the letter
/// of the world left; position `w * Q + q`. Eve winning from `w0 * Q + init` means every infinite
/// path from `w0` is accepted (`allPaths_accepted_of_eveWins`).
pub fn dpa_product(succs: &[Vec<u64>], letter: &[u64], d: &Dpa) -> Result<Game, String> {
    let q = d.prio.len();
    if d.step.len() != q || d.step.iter().flatten().any(|&x| x as usize >= q) || d.init as usize >= q {
        return Err("the automaton's transitions leave its states".into());
    }
    let mut g = Game { eve: Vec::new(), prio: Vec::new(), succs: Vec::new() };
    for (w, ss) in succs.iter().enumerate() {
        let a = *letter.get(w).ok_or("a world has no letter")? as usize;
        for st in 0..q {
            let next = *d.step[st].get(a).ok_or("a letter outside the automaton's alphabet")?;
            g.eve.push(false);
            g.prio.push(d.prio[st]);
            g.succs.push(ss.iter().map(|&u| product_pos(succs.len(), q, u, next)).collect::<Result<_, _>>()?);
        }
    }
    Ok(g)
}

/// `Dsig.Horn.Omega.nbaProduct`: Eve moves along the structure and picks the automaton's transition;
/// priority 2 at accepting states. Eve winning from `w0 * Q + init` means some path from `w0` has an
/// accepting run (`somePath_accepted_of_eveWins`).
pub fn nba_product(succs: &[Vec<u64>], letter: &[u64], b: &Nba) -> Result<Game, String> {
    let q = b.accepting.len();
    if b.step.len() != q || b.step.iter().flatten().flatten().any(|&x| x as usize >= q) || b.init as usize >= q {
        return Err("the automaton's transitions leave its states".into());
    }
    let mut g = Game { eve: Vec::new(), prio: Vec::new(), succs: Vec::new() };
    for (w, ss) in succs.iter().enumerate() {
        let a = *letter.get(w).ok_or("a world has no letter")? as usize;
        for st in 0..q {
            let nexts = b.step[st].get(a).ok_or("a letter outside the automaton's alphabet")?;
            g.eve.push(true);
            g.prio.push(if b.accepting[st] { 2 } else { 1 });
            let mut out = Vec::new();
            for &u in ss {
                for &n in nexts {
                    out.push(product_pos(succs.len(), q, u, n)?);
                }
            }
            g.succs.push(out);
        }
    }
    Ok(g)
}

// ---- e-graphs ----

/// An e-node of a term DAG; e-node `i` may only name children `< i`.
#[derive(Clone, Copy, Debug)]
pub enum ENode {
    Leaf(u64),
    Node { op: u64, a: u64, b: u64 },
}

/// E-graph certificates for one rewrite system: the statement is a term DAG and two of its ids,
/// the claim that the terms they denote are equal modulo the system.
pub struct EgraphCertificate {
    c: DatalogCircuit,
}

impl EgraphCertificate {
    /// `x + 0 = x`, `x · 1 = x`, `x + y = y + x`, `x · (y + z) = x · y + x · z` with `+ = 1`,
    /// `· = 2`, leaves `0` and `1` the constants (`Dsig.Horn.Congruence.ringRules`).
    pub fn ring() -> Self {
        const PIN: &str = "110640554932a1aed8369a27e0ec79798655a71bd58cda8af649fbe78d6362f8";
        let pins = include_str!("../tests/kat/horn_egraph_ring.pins");
        assert!(pins.starts_with(PIN));
        let c = load(
            include_bytes!("../tests/kat/horn_egraph_ring.dsig.cbor"),
            include_str!("../tests/kat/horn_egraph_ring.dlprog"),
            pins,
        )
        .expect("pinned horn_egraph_ring");
        Self::new(c).expect("egraph layout")
    }

    /// A circuit `eqCircuit R` with relations `leaf/2`, `node/4`, `eq/2` (`eqNames`). Not public:
    /// a weakened rewrite program has the same layout; only the pins identify `eqProgram R`.
    pub(crate) fn new(c: DatalogCircuit) -> Result<Self, String> {
        let ok = relation_is(&c, 0, "leaf", 2) && relation_is(&c, 1, "node", 4) && relation_is(&c, 2, "eq", 2);
        if !ok {
            return Err("not an eqCircuit relation layout".into());
        }
        Ok(Self { c })
    }

    pub fn circuit(&self) -> &DatalogCircuit {
        &self.c
    }

    /// `dagEdb dag` and the goal `eq(x, y)`, refusing a DAG `dagWfB` refuses and ids outside it.
    pub fn statement(&self, dag: &[ENode], x: u64, y: u64) -> Result<(Vec<Fact>, Fact), String> {
        let n = dag.len() as u64;
        if x >= n || y >= n {
            return Err("the claimed ids are not e-nodes of the DAG".into());
        }
        let p = self.c.program();
        let mut edb = Vec::with_capacity(dag.len());
        for (i, e) in dag.iter().enumerate() {
            let i = i as u64;
            edb.push(match *e {
                ENode::Leaf(v) => p.fact("leaf", &[i, v])?,
                ENode::Node { op, a, b } => {
                    if a >= i || b >= i {
                        return Err(format!("e-node {i} names a child that does not precede it"));
                    }
                    p.fact("node", &[i, op, a, b])?
                }
            });
        }
        Ok((edb, p.fact("eq", &[x, y])?))
    }

    pub fn prove(&self, dag: &[ENode], x: u64, y: u64, rng: &mut XofRng) -> Result<ZkPiopProof, String> {
        let (edb, goal) = self.statement(dag, x, y)?;
        self.c.prove(&edb, &goal, rng)
    }

    pub fn verify(&self, dag: &[ENode], x: u64, y: u64, proof: &ZkPiopProof) -> Result<(), DatalogVerifyError> {
        let (edb, goal) = self.statement(dag, x, y).map_err(instance)?;
        self.c.verify(&edb, &goal, proof)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn reload(cbor: &[u8], manifest: &str, pins: &str) -> DatalogCircuit {
        load(cbor, manifest, pins).unwrap()
    }

    /// The constructors refuse a descriptor of the other fixpoint kind. The `horn_ctl_lfp_rules_rank_free` circuit (a
    /// least-fixpoint program under the rank-free descriptor) passes `NuCtlCertificate::new`'s
    /// checks, which is why that constructor is not public.
    #[test]
    fn constructors_check_the_fixpoint_kind() {
        let ctl = || {
            const PIN: &str = "d27d979678407f2c0a86baacebfddefffeb2713a3688a3cba90c0eac106cae17";
            let pins = include_str!("../tests/kat/horn_ctl.pins");
            assert!(pins.starts_with(PIN));
            reload(
                include_bytes!("../tests/kat/horn_ctl.dsig.cbor"),
                include_str!("../tests/kat/horn_ctl.dlprog"),
                pins,
            )
        };
        let nu = || {
            const PIN: &str = "c0eb705dbae21c4ad00476dc77042a9b9465f4d0f118e0ac7ba9dbc0a9dd9b2b";
            let pins = include_str!("../tests/kat/horn_ctl_nu.pins");
            assert!(pins.starts_with(PIN));
            reload(
                include_bytes!("../tests/kat/horn_ctl_nu.dsig.cbor"),
                include_str!("../tests/kat/horn_ctl_nu.dlprog"),
                pins,
            )
        };
        const LFP_PIN: &str = "72d972fb4b1ec0966f07639ca84b7faea4fa091981b6eeeafe133eaa834ce978";
        let lfp_pins = include_str!("../tests/kat/horn_ctl_lfp_rules_rank_free.pins");
        assert!(lfp_pins.starts_with(LFP_PIN));
        let lfp_rules = reload(
            include_bytes!("../tests/kat/horn_ctl_lfp_rules_rank_free.dsig.cbor"),
            include_str!("../tests/kat/horn_ctl_lfp_rules_rank_free.dlprog"),
            lfp_pins,
        );
        assert!(NuCtlCertificate::new(ctl()).is_err());
        assert!(CtlCertificate::new(nu()).is_err());
        assert!(CtlCertificate::new(ctl()).is_ok() && NuCtlCertificate::new(nu()).is_ok());
        assert!(NuCtlCertificate::new(lfp_rules).is_ok(), "only the pins tell least-fixpoint rules from a nu-program");
    }

    #[test]
    fn unbound_head_variable_is_refused() {
        let p = Program {
            width: 1,
            vars: 1,
            slots: 1,
            log_rows: 2,
            log_range: 2,
            relations: vec![("e".into(), 1), ("p".into(), 1)],
            rules: vec![crate::datalog::Rule {
                head: crate::datalog::Atom { rel: 2, args: vec![Term::Var(0)] },
                body: vec![crate::datalog::Atom { rel: 1, args: vec![Term::Const(1)] }],
            }],
        };
        let e = greatest_model(&p, &[Fact { rel: 1, args: vec![1] }], &[]).err().expect("refused");
        assert!(e.contains("range-restricted"), "{e}");
    }
}
