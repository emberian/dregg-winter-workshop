//! ZkLean: a zero-knowledge proof that a private Lean kernel term inhabits a public type.
//!
//! **Circuit.** `PanZk.ZkLean.SlabEmit.zkLeanSlabCircuit` (Lean) lays out three write-once
//! tables (levels, expressions, facts) and compiles the local rule of each table once with the
//! verified row-program compiler `PanZk.ZkLean.SlabDsl`, as the template of one `UniformRowBlock`
//! per table (entry `h` of the table is instance `h`). The compiled rows are AND rows and lookups
//! only: no integer multiplication. Its `SLBC` v2 bytes are emitted by Lean
//! (`panzk/lean/ZkLeanSlabEmit.lean`) and checked in as `artifacts/zklean_default.slbc`, pinned by
//! SHA-256; [`dsig_slab::slab_circuit`] proves and verifies it, with the `CosetBaseFold`
//! commitment. No constraint is written here.
//!
//! **Soundness** (Lean, `zkLeanSlabCircuit_sat_implies_hasType`): if the public statement passes
//! `statementOk` and some trace satisfies the circuit, then
//! `∃ pf, HasType ⟨env, []⟩ [] pf (decodedGoalTy sh pubIo)`. The fact rows cover the typing
//! rules (`fvar`, `sort`, constants, `app`, `λ`, `Π`, `let`, conversion), the conversion rules
//! (refl, symm, trans, β, ζ of `let` and of let-bound variables, δ, ι, congruence through
//! application / `λ` / `Π` / projection, sort equivalence, η, proof irrelevance), and the
//! substitution, lifting, abstraction, context and lookup steps they use.
//!
//! **This file** is untrusted: [`fill_zklean_slab_witness`] turns flat tables (written by the
//! Lean prover `PanZk.ZkLean.SlabEmit.Prover.flatten` as `ZLWIT` v1) into the circuit's word
//! trace, following the row programs Lean emits alongside the circuit (`ZLPROG` v2). A wrong
//! filler only produces a trace the circuit rejects.
//!
//! **What is public:** the shape (table sizes and public prefix lengths), the public prefixes
//! (the goal type, and the constants' types, definition unfoldings and recursor rules the proof
//! may use, with the expressions and levels they mention). Hidden: the proof term and every
//! intermediate expression, context, substitution step and rule choice.
//!
//! **Trust in the statement.** The pinned public words were checked by Lean's `statementOk`
//! against the environment when the artifacts were emitted; a verifier for another statement must
//! run `statementOk` on it.

use dsig_binfield::BinZkProfile;
use dsig_compress::{
    SecurityTier, SlabCircuitSlbzError, SlabCircuitSlbzProof, prove_slab_circuit_slbz_v2,
    verify_slab_circuit_slbz_v2,
};
use dsig_field::rng::XofRng;
use dsig_realcrypto::sha256::sha256;
use dsig_slab::slab_circuit::{LoadedSlabCircuit, SlabCircuitError, SlabCircuitProof, prove_slab_circuit, verify_slab_circuit};
use dsig_slab::zk::ZkPcsMode;

/// Context bound into the transcript after the circuit digest.
const CONTEXT: &[u8] = b"panzk-zklean/slab-v1";
/// The profile of [`ZkLeanCircuit::prove`] and [`ZkLeanCircuit::verify`].
const PROFILE: BinZkProfile = BinZkProfile::Standard128;
const PCS_MODE: ZkPcsMode = ZkPcsMode::CosetBaseFold;

/// `SLBC` v2 bytes of `zkLeanSlabCircuit` for the shape of the default statement.
pub const DEFAULT_SLBC: &[u8] = include_bytes!("../artifacts/zklean_default.slbc");
/// `ZLPROG` v2: the layout and row programs of the same circuit.
pub const DEFAULT_PROG: &str = include_str!("../artifacts/zklean_default.zlprog");
/// `ZLWIT` v1: the flat tables of `fun n => @Eq.refl.{1} Nat n` proving
/// `∀ n : Nat, @Eq.{1} Nat (Nat.rec.{1} (fun _ => Nat) n (fun _ ih => Nat.succ ih) Nat.zero) n`.
pub const DEFAULT_WIT: &str = include_str!("../artifacts/zklean_default.zlwit");
pub const DEFAULT_SLBC_SHA256: &str = "9bf17068a1fab56b041420c765256d273b0a5e75a0a324bcbb8fe33231f96051";
pub const DEFAULT_PROG_SHA256: &str = "ef62be5e6eb29067ec4a3350c69cebbf5288ed8d61fd76d67427224c4be1fae6";
pub const DEFAULT_WIT_SHA256: &str = "5cb7d0b0ff0eed61632a8febc9652d120ae78a187aced02d2a95c630a88430d2";

/// `ZLFACE` v1: the public prefix of every statement over the bushel upgrade floor of
/// `PanZk.ZkLean.UpgradeFloor` (its interface: the reference transition, `Refines`, `Live`,
/// `Code` and its interpreter `evalStep`), and the id of the statement former `FloorStatement`.
pub const FLOOR_FACE: &str = include_str!("../artifacts/zklean_floor.zlface");
pub const FLOOR_FACE_SHA256: &str = "f390f0ea06a54f33a3e3ad183331b4ce1ee56ebf8e125e2b4f650ab83e140d59";

/// `SLBC` v2 bytes of `zkLeanSlabCircuit` for the upgrade to the new code,
/// `FloorStatement newCode` (`Refines (evalStep newCode) ∧ Live (evalStep newCode)`), emitted by
/// `panzk/lean/ZkLeanUpgradeEmit.lean` from the declarations the Lean kernel checked.
pub const UPGRADE_SLBC: &[u8] = include_bytes!("../artifacts/zklean_upgrade.slbc");
/// `ZLPROG` v2 of the same circuit.
pub const UPGRADE_PROG: &str = include_str!("../artifacts/zklean_upgrade.zlprog");
/// `ZLPUB` v1: the public words of the statement (the floor's interface and the goal), checked by
/// Lean's `statementOk` when emitted.
pub const UPGRADE_PUB: &str = include_str!("../artifacts/zklean_upgrade.zlpub");
pub const UPGRADE_SLBC_SHA256: &str = "c61b223f76f3e69dc931df6af2637b9edbea8ae49d1ff62eca70233de4312e52";
pub const UPGRADE_PROG_SHA256: &str = "7a06cd54eaa839282f338bbe3ff6f3674eea8f4777f3b022699b9cbedc4a2719";
pub const UPGRADE_PUB_SHA256: &str = "abb81eb14a1838b3651f6c90e4d1841eec36c5bcd8568cfddc3dfe764be38bfb";

/// The same for `FloorStatement floorCode`, the floor's own behaviour as code (`floor_self`).
pub const FLOORREF_SLBC: &[u8] = include_bytes!("../artifacts/zklean_upgrade_floorref.slbc");
pub const FLOORREF_PROG: &str = include_str!("../artifacts/zklean_upgrade_floorref.zlprog");
pub const FLOORREF_PUB: &str = include_str!("../artifacts/zklean_upgrade_floorref.zlpub");
pub const FLOORREF_SLBC_SHA256: &str = "a1c066e55b22358f1b000387225fc7fbf12e881fcb8ec520b743e335578c653d";
pub const FLOORREF_PROG_SHA256: &str = "52eaaa79f39628215e368bb9b80675b648c21a33abdc1604a36e62bb61905a1a";
pub const FLOORREF_PUB_SHA256: &str = "78714bb09cd9081e0bb43d472aa67a2e8e1ea44a5bc14c79eb6b5538371a80f3";

/// Tuple widths of the level, expression and fact tables.
const TW: [usize; 3] = [4, 10, 17];

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ZkLeanError {
    /// A `ZLPROG` / `ZLWIT` text is malformed.
    Parse(String),
    /// An artifact does not match its pin, or the tables do not fit the program.
    Artifact(&'static str),
    Circuit(SlabCircuitError),
    Slbz(SlabCircuitSlbzError),
}

pub(crate) fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

// ------------------------------------------------------------------------------------------------
// Row programs (`PanZk.ZkLean.SlabDsl.Prog`)
// ------------------------------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Sym {
    F(usize),
    Rd(usize, usize),
    Ra(usize),
    C(u64),
    /// The entry's own index (`Sym.me`).
    Me,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Atom {
    Eq(Sym, Sym),
    Le(Sym, Sym),
    Lt(Sym, Sym),
    Add(Sym, Sym, Sym),
}

impl Atom {
    /// Temporaries of a common atom (`Atom.need`): one carry word, none for an equality.
    fn need(&self) -> usize {
        match self {
            Atom::Eq(..) => 0,
            _ => 1,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Prog {
    reads: Vec<(usize, Sym)>,
    nra: usize,
    common: Vec<Atom>,
    kinds: Vec<Vec<Atom>>,
}

impl Prog {
    fn rd_off(&self, k: usize) -> usize {
        self.reads[..k].iter().map(|&(t, _)| TW[t]).sum()
    }
}

/// The layout and programs of one ZkLean circuit (`ZLPROG` v2).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZkLeanProgram {
    /// `bitsL bitsE bitsF pubL pubE pubF`.
    pub shape: [usize; 6],
    /// `offE offF auxL auxE auxF awL awE awF numWords`.
    pub layout: [usize; 9],
    lvl: Prog,
    expr: Prog,
    fact: Prog,
    goal: Prog,
}

struct Toks<'a> {
    it: core::iter::Peekable<core::str::SplitWhitespace<'a>>,
}

impl<'a> Toks<'a> {
    fn new(s: &'a str) -> Self {
        Toks { it: s.split_whitespace().peekable() }
    }
    fn word(&mut self) -> Result<&'a str, ZkLeanError> {
        self.it.next().ok_or_else(|| ZkLeanError::Parse("unexpected end".into()))
    }
    fn expect(&mut self, w: &str) -> Result<(), ZkLeanError> {
        let got = self.word()?;
        if got == w { Ok(()) } else { Err(ZkLeanError::Parse(format!("expected {w}, got {got}"))) }
    }
    fn num(&mut self) -> Result<u64, ZkLeanError> {
        let w = self.word()?;
        w.parse().map_err(|_| ZkLeanError::Parse(format!("not a number: {w}")))
    }
    fn usize(&mut self) -> Result<usize, ZkLeanError> {
        Ok(self.num()? as usize)
    }
    fn sym(&mut self) -> Result<Sym, ZkLeanError> {
        Ok(match self.word()? {
            "f" => Sym::F(self.usize()?),
            "rd" => Sym::Rd(self.usize()?, self.usize()?),
            "ra" => Sym::Ra(self.usize()?),
            "c" => Sym::C(self.num()?),
            "me" => Sym::Me,
            w => return Err(ZkLeanError::Parse(format!("bad symbol {w}"))),
        })
    }
    fn atom(&mut self) -> Result<Atom, ZkLeanError> {
        self.expect("atom")?;
        Ok(match self.word()? {
            "eq" => Atom::Eq(self.sym()?, self.sym()?),
            "le" => Atom::Le(self.sym()?, self.sym()?),
            "lt" => Atom::Lt(self.sym()?, self.sym()?),
            "add" => Atom::Add(self.sym()?, self.sym()?, self.sym()?),
            w => return Err(ZkLeanError::Parse(format!("bad atom {w}"))),
        })
    }
    fn prog(&mut self, name: &str) -> Result<Prog, ZkLeanError> {
        self.expect("prog")?;
        self.expect(name)?;
        let (nreads, nra, ncommon, nkinds) = (self.usize()?, self.usize()?, self.usize()?, self.usize()?);
        let mut reads = Vec::with_capacity(nreads);
        for _ in 0..nreads {
            self.expect("read")?;
            let t = self.usize()?;
            if t >= TW.len() {
                return Err(ZkLeanError::Parse("bad table".into()));
            }
            reads.push((t, self.sym()?));
        }
        let common = (0..ncommon).map(|_| self.atom()).collect::<Result<_, _>>()?;
        let mut kinds = Vec::with_capacity(nkinds);
        for _ in 0..nkinds {
            self.expect("kind")?;
            let n = self.usize()?;
            kinds.push((0..n).map(|_| self.atom()).collect::<Result<_, _>>()?);
        }
        Ok(Prog { reads, nra, common, kinds })
    }
}

impl ZkLeanProgram {
    pub fn parse(s: &str) -> Result<Self, ZkLeanError> {
        let mut t = Toks::new(s);
        t.expect("ZLPROG")?;
        t.expect("2")?;
        t.expect("shape")?;
        let mut shape = [0; 6];
        for x in &mut shape {
            *x = t.usize()?;
        }
        t.expect("layout")?;
        let mut layout = [0; 9];
        for x in &mut layout {
            *x = t.usize()?;
        }
        let lvl = t.prog("lvl")?;
        let expr = t.prog("expr")?;
        let fact = t.prog("fact")?;
        let goal = t.prog("goal")?;
        Ok(ZkLeanProgram { shape, layout, lvl, expr, fact, goal })
    }

    fn cap(&self, t: usize) -> usize {
        1 << self.shape[t]
    }

    fn num_words(&self) -> usize {
        self.layout[8]
    }

    fn table_off(&self, t: usize) -> usize {
        [0, self.layout[0], self.layout[1]][t]
    }
}

// ------------------------------------------------------------------------------------------------
// Flat tables (`ZLWIT` v1)
// ------------------------------------------------------------------------------------------------

/// The flat tables of one certificate: each entry with the index of the kind it satisfies
/// (`None` for a public fact row).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZkLeanTables {
    pub pub_io: Vec<u64>,
    pub tables: [Vec<(Option<usize>, Vec<u64>)>; 3],
}

impl ZkLeanTables {
    pub fn parse(s: &str) -> Result<Self, ZkLeanError> {
        let mut t = Toks::new(s);
        t.expect("ZLWIT")?;
        t.expect("1")?;
        t.expect("pubio")?;
        let n = t.usize()?;
        let pub_io = (0..n).map(|_| t.num()).collect::<Result<_, _>>()?;
        let mut tables: [Vec<(Option<usize>, Vec<u64>)>; 3] = Default::default();
        for (i, name) in ["L", "E", "F"].iter().enumerate() {
            t.expect(name)?;
            let rows = t.usize()?;
            for _ in 0..rows {
                let k = match t.word()? {
                    "p" => None,
                    w => Some(w.parse().map_err(|_| ZkLeanError::Parse(format!("bad kind {w}")))?),
                };
                let vals = (0..TW[i]).map(|_| t.num()).collect::<Result<_, _>>()?;
                tables[i].push((k, vals));
            }
        }
        Ok(ZkLeanTables { pub_io, tables })
    }
}

/// The public words of a statement (`ZLPUB` v1).
pub fn parse_zlpub(s: &str) -> Result<Vec<u64>, ZkLeanError> {
    let mut t = Toks::new(s);
    t.expect("ZLPUB")?;
    t.expect("1")?;
    t.expect("pubio")?;
    let n = t.usize()?;
    let words = (0..n).map(|_| t.num()).collect::<Result<_, _>>()?;
    if t.it.next().is_some() {
        return Err(ZkLeanError::Parse("trailing words".into()));
    }
    Ok(words)
}

// ------------------------------------------------------------------------------------------------
// The witness filler
// ------------------------------------------------------------------------------------------------

/// One program instance: its fields, auxiliary words and own index.
struct Inst<'a> {
    prog: &'a Prog,
    field: usize,
    aux: usize,
    me: u64,
}

/// Carry word of `a + b + cin` (`cin` is `0` or `1`): bit `i` is the carry out of bit `i`, the
/// word `SlabDsl.carryRow` constrains.
fn carries(a: u64, b: u64, cin: u64) -> u64 {
    let carry_in = a ^ b ^ a.wrapping_add(b).wrapping_add(cin);
    (a & b) | ((a ^ b) & carry_in)
}

/// Carry word of `SlabDsl.Atom.lt a b` (`a + !b + 1`).
fn lt_carries(a: u64, b: u64) -> u64 {
    carries(a, !b, 1)
}

/// Carry word of `SlabDsl.Atom.le a b` (`b + !a + 1`).
fn le_carries(a: u64, b: u64) -> u64 {
    carries(b, !a, 1)
}

/// Gadget class of an atom (`Atom.cls`): `0` lt, `1` le, `2` add.
fn class(a: &Atom) -> Option<usize> {
    match a {
        Atom::Lt(..) => Some(0),
        Atom::Le(..) => Some(1),
        Atom::Add(..) => Some(2),
        Atom::Eq(..) => None,
    }
}

impl Prog {
    /// Shared gadget slots of each class (`Prog.nslot`).
    fn nslot(&self, tau: usize) -> usize {
        self.kinds.iter().map(|k| k.iter().filter(|a| class(a) == Some(tau)).count()).max().unwrap_or(0)
    }
}

impl Inst<'_> {
    /// First word after the selectors and the kind word (`Place.base`).
    fn base(&self) -> usize {
        self.aux + self.prog.kinds.len() + 1
    }

    fn pos(&self, s: Sym) -> Option<usize> {
        match s {
            Sym::F(j) => Some(self.field + j),
            Sym::Rd(k, j) => Some(self.base() + self.prog.nra + self.prog.rd_off(k) + j),
            Sym::Ra(k) => Some(self.base() + k),
            Sym::C(_) | Sym::Me => None,
        }
    }

    fn val(&self, w: &[u64], s: Sym) -> u64 {
        match s {
            Sym::C(n) => n,
            Sym::Me => self.me,
            _ => w[self.pos(s).unwrap()],
        }
    }

    /// First temporary of the common atoms (`Place.cbase`).
    fn cbase(&self) -> usize {
        self.base() + self.prog.nra + self.prog.rd_off(self.prog.reads.len())
    }

    /// Word `t` of slot `m` of class `tau` (`Place.slotWord`); every slot is three words.
    fn slot(&self, tau: usize, m: usize, t: usize) -> usize {
        let b = self.cbase() + self.prog.common.iter().map(Atom::need).sum::<usize>();
        let before: usize = (0..tau).map(|c| self.prog.nslot(c)).sum();
        b + (before + m) * 3 + t
    }

    /// Slot `m` of class `tau` holding `x`, `y` and the third word (`lt`/`le`: the carry word,
    /// `add`: the sum).
    fn set_slot(&self, w: &mut [u64], tau: usize, m: usize, x: u64, y: u64) {
        let third = match tau {
            0 => lt_carries(x, y),
            1 => le_carries(x, y),
            _ => x.wrapping_add(y),
        };
        for (t, v) in [x, y, third].into_iter().enumerate() {
            w[self.slot(tau, m, t)] = v;
        }
    }

    fn fill_read(&self, p: &ZkLeanProgram, w: &mut [u64], k: usize) {
        let (t, addr) = self.prog.reads[k];
        let a = self.val(w, addr) as usize;
        let a = if a < p.cap(t) { a } else { 0 };
        for j in 0..TW[t] {
            w[self.pos(Sym::Rd(k, j)).unwrap()] = w[p.table_off(t) + a * TW[t] + j];
        }
    }

    /// Selectors, kind word, read addresses and values, common temporaries and gadget slots for
    /// kind `kind`.
    fn fill(&self, p: &ZkLeanProgram, w: &mut [u64], kind: usize) -> Result<(), ZkLeanError> {
        let prog = self.prog;
        let nk = prog.kinds.len();
        if kind >= nk {
            return Err(ZkLeanError::Artifact("kind index out of range"));
        }
        for i in 0..nk {
            w[self.aux + i] = if i == kind { u64::MAX } else { 0 };
        }
        w[self.aux + nk] = kind as u64;
        for k in 0..prog.nra {
            w[self.base() + k] = 0;
        }
        for k in 0..prog.reads.len() {
            self.fill_read(p, w, k);
        }
        // the selected kind pins its free words, in order (an address by `eq`, a sum by `add`)
        for atom in &prog.kinds[kind] {
            let pinned = match *atom {
                Atom::Eq(Sym::Ra(k), s) => Some((k, self.val(w, s))),
                Atom::Add(a, b, Sym::Ra(k)) => Some((k, self.val(w, a).wrapping_add(self.val(w, b)))),
                _ => None,
            };
            if let Some((k, x)) = pinned {
                w[self.base() + k] = x;
                for slot in 0..prog.reads.len() {
                    if prog.reads[slot].1 == Sym::Ra(k) {
                        self.fill_read(p, w, slot);
                    }
                }
            }
        }
        // the common atoms, each with its carry word
        let mut off = self.cbase();
        for atom in &prog.common {
            match *atom {
                Atom::Eq(..) => {}
                Atom::Add(a, b, _) => w[off] = carries(self.val(w, a), self.val(w, b), 0),
                Atom::Le(a, b) => w[off] = le_carries(self.val(w, a), self.val(w, b)),
                Atom::Lt(a, b) => w[off] = lt_carries(self.val(w, a), self.val(w, b)),
            }
            off += atom.need();
        }
        // idle slots satisfy their gadgets trivially: 0 < 1, 0 <= 0, 0 + 0 = 0
        for tau in 0..3 {
            for m in 0..prog.nslot(tau) {
                self.set_slot(w, tau, m, 0, u64::from(tau == 0));
            }
        }
        // the selected kind's comparisons and sums route their operands into the slots, in order
        let mut used = [0usize; 3];
        for atom in &prog.kinds[kind] {
            let Some(tau) = class(atom) else { continue };
            let m = used[tau];
            used[tau] += 1;
            match *atom {
                Atom::Lt(a, b) | Atom::Le(a, b) | Atom::Add(a, b, _) => {
                    let (va, vb) = (self.val(w, a), self.val(w, b));
                    self.set_slot(w, tau, m, va, vb);
                }
                Atom::Eq(..) => {}
            }
        }
        Ok(())
    }
}

/// The circuit's word trace for flat tables `tab` (untrusted: the circuit checks it).
pub fn fill_zklean_slab_witness(p: &ZkLeanProgram, tab: &ZkLeanTables) -> Result<Vec<u64>, ZkLeanError> {
    let mut w = vec![0u64; p.num_words()];
    for t in 0..3 {
        if tab.tables[t].len() != p.cap(t) {
            return Err(ZkLeanError::Artifact("table size is not the circuit's"));
        }
        for (i, (_, vals)) in tab.tables[t].iter().enumerate() {
            w[p.table_off(t) + i * TW[t]..][..TW[t]].copy_from_slice(vals);
        }
    }
    let [_, _, _, _, _, pub_f] = p.shape;
    let [_, _, aux_l, aux_e, aux_f, aw_l, aw_e, aw_f, _] = p.layout;
    let cap_f = p.cap(2);
    for (t, prog, aux, aw) in [(0, &p.lvl, aux_l, aw_l), (1, &p.expr, aux_e, aw_e)] {
        for (h, (k, _)) in tab.tables[t].iter().enumerate() {
            let k = k.ok_or(ZkLeanError::Artifact("level or expression entry without a kind"))?;
            Inst { prog, field: p.table_off(t) + h * TW[t], aux: aux + h * aw, me: h as u64 }.fill(p, &mut w, k)?;
        }
    }
    for (r, (k, _)) in tab.tables[2].iter().enumerate() {
        if r < pub_f {
            continue;
        }
        let k = k.ok_or(ZkLeanError::Artifact("private fact row without a kind"))?;
        let prog = if r + 1 == cap_f { &p.goal } else { &p.fact };
        Inst { prog, field: p.table_off(2) + r * TW[2], aux: aux_f + r * aw_f, me: r as u64 }.fill(p, &mut w, k)?;
    }
    Ok(w)
}

// ------------------------------------------------------------------------------------------------
// The pinned circuit, prover and verifier
// ------------------------------------------------------------------------------------------------

/// A Lean-emitted ZkLean circuit with its row programs.
pub struct ZkLeanCircuit {
    pub program: ZkLeanProgram,
    circuit: LoadedSlabCircuit,
}

impl ZkLeanCircuit {
    /// The circuit from its `SLBC` and `ZLPROG` bytes, checked against SHA-256 pins.
    pub fn pinned(slbc: &[u8], prog: &str, slbc_sha: &str, prog_sha: &str) -> Result<Self, ZkLeanError> {
        if hex(&sha256(slbc)) != slbc_sha || hex(&sha256(prog.as_bytes())) != prog_sha {
            return Err(ZkLeanError::Artifact("artifact hash"));
        }
        let program = ZkLeanProgram::parse(prog)?;
        let circuit = LoadedSlabCircuit::from_slbc_bytes(slbc).map_err(ZkLeanError::Circuit)?;
        if circuit.num_words() != program.num_words() {
            return Err(ZkLeanError::Artifact("program layout is not the circuit's"));
        }
        Ok(ZkLeanCircuit { program, circuit })
    }

    pub fn default_pinned() -> Result<Self, ZkLeanError> {
        Self::pinned(DEFAULT_SLBC, DEFAULT_PROG, DEFAULT_SLBC_SHA256, DEFAULT_PROG_SHA256)
    }

    /// The upgrade-gate circuit with its pinned public statement.
    pub fn upgrade_pinned() -> Result<(Self, Vec<u64>), ZkLeanError> {
        if hex(&sha256(UPGRADE_PUB.as_bytes())) != UPGRADE_PUB_SHA256 {
            return Err(ZkLeanError::Artifact("artifact hash"));
        }
        let c = Self::pinned(UPGRADE_SLBC, UPGRADE_PROG, UPGRADE_SLBC_SHA256, UPGRADE_PROG_SHA256)?;
        Ok((c, parse_zlpub(UPGRADE_PUB)?))
    }

    /// The pinned statement about the floor's own code, with its public words.
    pub fn floorref_pinned() -> Result<(Self, Vec<u64>), ZkLeanError> {
        if hex(&sha256(FLOORREF_PUB.as_bytes())) != FLOORREF_PUB_SHA256 {
            return Err(ZkLeanError::Artifact("artifact hash"));
        }
        let c = Self::pinned(FLOORREF_SLBC, FLOORREF_PROG, FLOORREF_SLBC_SHA256, FLOORREF_PROG_SHA256)?;
        Ok((c, parse_zlpub(FLOORREF_PUB)?))
    }

    pub fn num_words(&self) -> usize {
        self.circuit.num_words()
    }

    /// Underlying Lean-emitted `SLBC` v2 circuit.
    pub fn circuit(&self) -> &LoadedSlabCircuit {
        &self.circuit
    }

    pub fn witness(&self, tab: &ZkLeanTables) -> Result<Vec<u64>, ZkLeanError> {
        fill_zklean_slab_witness(&self.program, tab)
    }

    /// Check a word trace against the circuit and the public words.
    pub fn check(&self, pub_io: &[u64], words: &[u64]) -> Result<(), ZkLeanError> {
        self.circuit.check_witness(pub_io, words).map_err(ZkLeanError::Circuit)
    }

    /// Prove, in zero knowledge of the tables, that the statement `tab.pub_io` holds.
    pub fn prove(&self, tab: &ZkLeanTables, seed: [u8; 32]) -> Result<SlabCircuitProof, ZkLeanError> {
        self.prove_in(CONTEXT, tab, seed)
    }

    /// Verify a proof of statement `pub_io`.
    pub fn verify(&self, pub_io: &[u64], proof: &SlabCircuitProof) -> Result<(), ZkLeanError> {
        self.verify_in(CONTEXT, pub_io, proof)
    }

    /// [`Self::prove`] with the transcript bound to `context` instead of the default context.
    pub fn prove_in(&self, context: &[u8], tab: &ZkLeanTables, seed: [u8; 32]) -> Result<SlabCircuitProof, ZkLeanError> {
        self.prove_with(context, PROFILE, tab, seed)
    }

    /// [`Self::verify`] for a proof bound to `context`.
    pub fn verify_in(&self, context: &[u8], pub_io: &[u64], proof: &SlabCircuitProof) -> Result<(), ZkLeanError> {
        self.verify_with(context, PROFILE, pub_io, proof)
    }

    /// [`Self::prove_in`] at the security profile `profile`.
    pub fn prove_with(
        &self,
        context: &[u8],
        profile: BinZkProfile,
        tab: &ZkLeanTables,
        seed: [u8; 32],
    ) -> Result<SlabCircuitProof, ZkLeanError> {
        let words = self.witness(tab)?;
        let mut rng = XofRng::from_seed(seed);
        prove_slab_circuit(&self.circuit, &tab.pub_io, &words, context, profile, PCS_MODE, &mut rng).map_err(ZkLeanError::Circuit)
    }

    /// [`Self::verify_in`] at the security profile `profile`: a proof made at another profile is
    /// rejected.
    pub fn verify_with(
        &self,
        context: &[u8],
        profile: BinZkProfile,
        pub_io: &[u64],
        proof: &SlabCircuitProof,
    ) -> Result<(), ZkLeanError> {
        verify_slab_circuit(&self.circuit, pub_io, context, profile, PCS_MODE, proof).map_err(ZkLeanError::Circuit)
    }

    /// Prove, in end-to-end zero knowledge under `SLBZ` v2 (`Ring243` Tier-0 + `Ring71` `LNP-Lite`
    /// + `OuterLab`), that the statement `tab.pub_io` holds.
    pub fn prove_slbz_v2(
        &self,
        tab: &ZkLeanTables,
        tier: SecurityTier,
        seed: [u8; 32],
    ) -> Result<SlabCircuitSlbzProof, ZkLeanError> {
        self.prove_slbz_v2_in(CONTEXT, tab, tier, seed)
    }

    /// Verify an `SLBZ` v2 proof of statement `pub_io` at `tier`.
    pub fn verify_slbz_v2(
        &self,
        pub_io: &[u64],
        tier: SecurityTier,
        proof: &SlabCircuitSlbzProof,
    ) -> Result<(), ZkLeanError> {
        self.verify_slbz_v2_in(CONTEXT, pub_io, tier, proof)
    }

    /// [`Self::prove_slbz_v2`] bound to an explicit transcript `context`.
    pub fn prove_slbz_v2_in(
        &self,
        context: &[u8],
        tab: &ZkLeanTables,
        tier: SecurityTier,
        seed: [u8; 32],
    ) -> Result<SlabCircuitSlbzProof, ZkLeanError> {
        let words = self.witness(tab)?;
        let mut rng = XofRng::from_seed(seed);
        prove_slab_circuit_slbz_v2(&self.circuit, &tab.pub_io, &words, context, tier, &mut rng)
            .map_err(ZkLeanError::Slbz)
    }

    /// [`Self::verify_slbz_v2`] bound to an explicit transcript `context`.
    pub fn verify_slbz_v2_in(
        &self,
        context: &[u8],
        pub_io: &[u64],
        tier: SecurityTier,
        proof: &SlabCircuitSlbzProof,
    ) -> Result<(), ZkLeanError> {
        verify_slab_circuit_slbz_v2(&self.circuit, pub_io, context, tier, proof).map_err(ZkLeanError::Slbz)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::Instant;

    // Kind indices of `PanZk.ZkLean.Flat.factKinds`.
    const K_CONG_APP: usize = 6;
    const K_IOTA: usize = 14;
    const K_TY_APP: usize = 18;
    const K_TY_LAM: usize = 19;
    const K_I_PRE_SEL: usize = 47;

    fn setup() -> (ZkLeanCircuit, ZkLeanTables) {
        assert_eq!(hex(&sha256(DEFAULT_WIT.as_bytes())), DEFAULT_WIT_SHA256);
        let c = ZkLeanCircuit::default_pinned().expect("pinned circuit");
        let tab = ZkLeanTables::parse(DEFAULT_WIT).expect("tables");
        (c, tab)
    }

    fn row_of(tab: &ZkLeanTables, kind: usize) -> usize {
        tab.tables[2].iter().position(|(k, _)| *k == Some(kind)).expect("a row of the kind")
    }

    /// The trace of `tab` is rejected by the circuit.
    fn refused(c: &ZkLeanCircuit, tab: &ZkLeanTables) -> bool {
        match c.witness(tab) {
            Ok(w) => c.check(&tab.pub_io, &w).is_err(),
            Err(_) => true,
        }
    }

    #[test]
    fn zklean_artifacts_pinned_and_honest_trace_satisfies() {
        let (c, tab) = setup();
        assert_eq!(c.program.shape, [1, 7, 7, 2, 38, 3]);
        let w = c.witness(&tab).unwrap();
        c.check(&tab.pub_io, &w).unwrap();
        // the example uses a recursor rule, a λ and a Π
        for k in [K_IOTA, K_TY_LAM, K_TY_APP, K_I_PRE_SEL] {
            row_of(&tab, k);
        }
    }

    #[test]
    fn zklean_tampered_tycert_rejected() {
        let (c, tab) = setup();
        // λ typing row: claim a different body type
        let mut t = tab.clone();
        let r = row_of(&t, K_TY_LAM);
        t.tables[2][r].1[10] = t.tables[2][r].1[9];
        assert!(refused(&c, &t));
        // application typing row: claim the result is the argument
        let mut t = tab.clone();
        let r = row_of(&t, K_TY_APP);
        t.tables[2][r].1[10] = t.tables[2][r].1[9];
        assert!(refused(&c, &t));
    }

    #[test]
    fn zklean_tampered_convcert_rejected() {
        let (c, tab) = setup();
        let mut t = tab.clone();
        let r = row_of(&t, K_CONG_APP);
        let (a, b) = (t.tables[2][r].1[9], t.tables[2][r].1[10]);
        t.tables[2][r].1[9] = b;
        t.tables[2][r].1[10] = a;
        assert!(a == b || refused(&c, &t));
        // a congruence row relabelled as reflexivity of different terms
        let mut t = tab.clone();
        let r = (0..t.tables[2].len())
            .find(|&r| t.tables[2][r].0 == Some(K_CONG_APP) && t.tables[2][r].1[9] != t.tables[2][r].1[10])
            .expect("a congruence of different terms");
        t.tables[2][r].0 = Some(0);
        assert!(refused(&c, &t));
    }

    #[test]
    fn zklean_tampered_iota_rejected() {
        let (c, tab) = setup();
        // the ι row: claim the redex reduces to its own left-hand side
        let mut t = tab.clone();
        let r = row_of(&t, K_IOTA);
        t.tables[2][r].1[10] = t.tables[2][r].1[9];
        assert!(refused(&c, &t));
        // a selected-argument walk step that drops the argument from the right-hand side
        let mut t = tab.clone();
        let r = row_of(&t, K_I_PRE_SEL);
        let prev = t.tables[2][r].1[3] as usize;
        t.tables[2][r].1[10] = t.tables[2][prev].1[10];
        assert!(refused(&c, &t));
    }

    #[test]
    fn zklean_wrong_statement_rejected() {
        let (c, tab) = setup();
        let w = c.witness(&tab).unwrap();
        // another public goal handle
        let mut pub_io = tab.pub_io.clone();
        let g = pub_io.len() - 1;
        pub_io[g] = (pub_io[g] + 1) % 38;
        assert!(c.check(&pub_io, &w).is_err());
    }

    #[test]
    fn zklean_honest_prove_verify() {
        let (c, tab) = setup();
        let t0 = Instant::now();
        let fast = BinZkProfile::Everyday80;
        let proof = c.prove_with(CONTEXT, fast, &tab, [7; 32]).unwrap();
        let tp = t0.elapsed();
        let t1 = Instant::now();
        c.verify_with(CONTEXT, fast, &tab.pub_io, &proof).unwrap();
        assert!(c.verify(&tab.pub_io, &proof).is_err(), "the default verifier is at Standard128");
        let tv = t1.elapsed();
        println!("zklean: {} words, proof {} B, prove {tp:?}, verify {tv:?}", c.num_words(), proof.byte_len());
        let shout: usize = proof.shout_proofs.iter().map(|p| p.byte_len()).sum();
        println!(
            "zklean proof: and {} B, shout {} B ({} columns), wiring {} B, opening {} B",
            proof.and_proof.byte_len(),
            shout,
            proof.shout_proofs.len(),
            proof.wiring_proof.byte_len(),
            proof.opening.byte_len()
        );
        assert!(proof.mul_proof.is_none(), "the ZkLean circuit has no multiplication rows");
        let mut pub_io = tab.pub_io.clone();
        let g = pub_io.len() - 1;
        pub_io[g] = (pub_io[g] + 1) % 38;
        assert!(c.verify_with(CONTEXT, fast, &pub_io, &proof).is_err());
    }

    #[test]
    fn zklean_slbz_v2_prove_verify_and_measure() {
        let (c, tab) = setup();
        let tier = SecurityTier::Everyday80;
        // Warm up transparent CRS cache before timing prove & verify.
        let params = dsig_compress::slab_circuit_slbz_params(c.circuit(), &tab.pub_io, tier).unwrap();

        let t0 = Instant::now();
        let proof = c.prove_slbz_v2(&tab, tier, [0x57; 32]).unwrap();
        let prove_ms = t0.elapsed().as_secs_f64() * 1e3;

        let wire = proof.to_bytes(&params);
        let decoded = SlabCircuitSlbzProof::from_bytes(&params, &wire).unwrap();
        assert_eq!(decoded, proof);

        let t1 = Instant::now();
        c.verify_slbz_v2(&tab.pub_io, tier, &decoded).unwrap();
        let verify_ms = t1.elapsed().as_secs_f64() * 1e3;

        let sizes = proof.bytes(&params);
        let open_sizes = proof.opening.bytes(&params);
        eprintln!(
            "zklean SLBZ v2 [Everyday80]: words={} bit_vars={} cop_bits={} | total={} B ({:.2} KiB) | \
             wire={} B ({:.2} KiB) | and={} B shout={} B ({} tables) wiring={} B slbz_opening={} B ({:.2} KiB) | \
             prove={:.1} ms verify={:.1} ms | slbz_parts={:?}",
            c.num_words(),
            params.bit_vars,
            params.shape.cop_bits_len,
            sizes.total(),
            sizes.total() as f64 / 1024.0,
            sizes.wire_total,
            sizes.wire_total as f64 / 1024.0,
            sizes.and_proof,
            sizes.shout_proofs,
            proof.shout_proofs.len(),
            sizes.wiring_proof,
            sizes.slbz_opening,
            sizes.slbz_opening as f64 / 1024.0,
            prove_ms,
            verify_ms,
            open_sizes,
        );
        assert!(proof.mul_proof.is_none());

        let mut bad_pub = tab.pub_io.clone();
        let g = bad_pub.len() - 1;
        bad_pub[g] = (bad_pub[g] + 1) % 38;
        assert!(c.verify_slbz_v2(&bad_pub, tier, &proof).is_err());
        assert!(c.verify_slbz_v2_in(b"other-ctx", &tab.pub_io, tier, &proof).is_err());
        assert!(c.verify_slbz_v2(&tab.pub_io, SecurityTier::Standard128, &proof).is_err());
        let mut bad = proof.clone();
        bad.opening.blinded_parity[0] += 1;
        assert!(c.verify_slbz_v2(&tab.pub_io, tier, &bad).is_err());
    }
}
