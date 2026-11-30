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
//! The fixtures (`brackets`, `ctl_fixture`, `ring`) are the circuits `lean/scripts/HornFixtures.lean`
//! emits, loaded under the pins it wrote.

use crate::datalog::{DatalogCircuit, DatalogVerifyError, Fact};
use crate::pinned::load_user;
use dsig_field::rng::XofRng;
use dsig_piop::ZkPiopProof;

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
        let c = load(
            include_bytes!("../tests/kat/horn_cfg_brackets.dsig.cbor"),
            include_str!("../tests/kat/horn_cfg_brackets.dlprog"),
            include_str!("../tests/kat/horn_cfg_brackets.pins"),
        )
        .expect("pinned horn_cfg_brackets");
        Self::new(c, 0).expect("bracket grammar layout")
    }

    /// A circuit `cfgCircuit G` with relations `tok/3`, `pos/1`, `n0/2`, … (`cfgNames G`).
    pub fn new(c: DatalogCircuit, start: u64) -> Result<Self, String> {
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
        let c = load(
            include_bytes!("../tests/kat/horn_ctl.dsig.cbor"),
            include_str!("../tests/kat/horn_ctl.dlprog"),
            include_str!("../tests/kat/horn_ctl.pins"),
        )
        .expect("pinned horn_ctl");
        Self::new(c).expect("ctl layout")
    }

    /// A circuit `ctlCircuit φ` with relations `lab/2`, `nlab/2`, `edge/4`, `deg/2`, `s0/1`, `c0/2`,
    /// … (`ctlNames φ`).
    pub fn new(c: DatalogCircuit) -> Result<Self, String> {
        let ok = relation_is(&c, 0, "lab", 2)
            && relation_is(&c, 1, "nlab", 2)
            && relation_is(&c, 2, "edge", 4)
            && relation_is(&c, 3, "deg", 2);
        if !ok {
            return Err("not a ctlCircuit relation layout".into());
        }
        Ok(Self { c })
    }

    pub fn circuit(&self) -> &DatalogCircuit {
        &self.c
    }

    /// `kripkeEdb m` and the goal `s{subformula}(world)`.
    pub fn statement(&self, m: &Kripke, subformula: usize, world: u64) -> Result<(Vec<Fact>, Fact), String> {
        if m.succs.len() != m.label.len() {
            return Err("succs and label cover different worlds".into());
        }
        let props = m.label.first().map_or(0, Vec::len);
        if m.label.iter().any(|l| l.len() != props) {
            return Err("every world labels the same propositions".into());
        }
        let p = self.c.program();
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

    pub fn prove(&self, m: &Kripke, subformula: usize, world: u64, rng: &mut XofRng) -> Result<ZkPiopProof, String> {
        let (edb, goal) = self.statement(m, subformula, world)?;
        self.c.prove(&edb, &goal, rng)
    }

    pub fn verify(&self, m: &Kripke, subformula: usize, world: u64, proof: &ZkPiopProof) -> Result<(), DatalogVerifyError> {
        let (edb, goal) = self.statement(m, subformula, world).map_err(instance)?;
        self.c.verify(&edb, &goal, proof)
    }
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
        let c = load(
            include_bytes!("../tests/kat/horn_egraph_ring.dsig.cbor"),
            include_str!("../tests/kat/horn_egraph_ring.dlprog"),
            include_str!("../tests/kat/horn_egraph_ring.pins"),
        )
        .expect("pinned horn_egraph_ring");
        Self::new(c).expect("egraph layout")
    }

    /// A circuit `eqCircuit R` with relations `leaf/2`, `node/4`, `eq/2` (`eqNames`).
    pub fn new(c: DatalogCircuit) -> Result<Self, String> {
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
