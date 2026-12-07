//! The HOL proof-DAG checker as a zero-knowledge `ZkSlab` proof.
//!
//! **Statement.** For public name tables, public axioms and a public target sequent (both
//! given as a small public term arena, [`PubArena`]): there is a proof DAG ([`Dag`]) that
//! [`check_dag`] accepts and one of whose steps is the target. By
//! `PanZk.ZkHol.zkHolDag_sound_implies_deriv` the target is then derivable from the axioms in
//! the HOL proof system (`PanZk.HolMeta.Deriv`).
//!
//! **Proof.** One `ZkSlab` commitment with five coprocessors:
//!
//! * `ckt` ([`WordAndZkCo`]): every check of `checkDag` as 64-bit word-AND rows. One block of
//!   rows per arena row (`rowOk`, `absCovered`), memo row (`memoOk`), environment entry
//!   (`envsOk`), step (`stepOk`), embedded public term row, and pair of arena rows with the same
//!   tag (`tablesOk`: the arena is duplicate free). `x < y` is the borrow out of `x + !y + 1`
//!   (one carry word, one row); `x ≠ y` ORs the bits of `x ⊕ y` together (six folds).
//! * `nodes`, `memo`, `steps` ([`SelfShoutZkCo`]): the arena (each [`Node`] as two words), the
//!   memo table (`kind | cut << 32`, `src | env << 32`, `dst`) and the step sequents
//!   (`hyps | concl << 32`) as committed write-once tables; every read at a private handle or
//!   pointer is a lookup. Padding rows carry tag/kind `0xff`, which no check accepts.
//! * wiring: each table entry is the checking row's own words; each lookup's address bits are
//!   the bits of the handle field it reads and its value is a word of `ckt`.
//!
//! **What is public.** The tables, the public terms, the sizes of the arena, memo table, steps
//! and environments, and the *tape*: the tag of every arena row and of every node a check reads,
//! the kind of every memo row, the branch each check takes (for example which `rng` is the
//! larger, or whether a type variable is found in its environment), the rule of every step, the
//! environment a substitution row uses and the axiom an axiom step uses. What is hidden: every
//! handle and pointer, every name and type a row refers to, every memo result, and therefore the
//! terms of every intermediate sequent. The tape fixes the shape of the circuit, so prover and
//! verifier build the same constraint system from it.
//!
//! The correspondence between these constraints and `PanZk.ZkHol.checkDag` is by construction
//! (each block mirrors one Lean definition) and tested, not proved. Arena distinctness is checked
//! pairwise within each tag, quadratic in the size of a tag class.

use crate::zkhol::*;
use dsig_binfield::{BinTranscript, BinZkProfile};
use dsig_field::keccak::turboshake256;
use dsig_field::rng::XofRng;
use dsig_slab::Layout;
use dsig_slab::self_shout::{SelfShoutZkCo, SelfShoutZkProof, ShoutDigitBase};
use dsig_slab::wiring::{Wiring, WiringZk, WiringZkProof};
use dsig_slab::word_ops::{ShiftOp, WordAndZkCo, WordAndZkProof, WordLin, WordSystem};
use dsig_slab::zk::{ZkCoProver, ZkOpening, ZkSlabProver, ZkSlabVerifier};

const PROTOCOL: &[u8] = b"panzk-zkhol/dag-v1";
/// Domain byte of the statement digest.
const DOMAIN_ZKHOL_STATEMENT: u8 = 0x4B;

const TAB_NODE: usize = 0;
const TAB_MEMO: usize = 1;
const TAB_STEP: usize = 2;

const TY_TAGS: &[u8] = &[T_TYVAR, T_TYOP0, T_TYOP1, T_TYOP2];
const TM_TAGS: &[u8] = &[T_CONST, T_FVAR, T_BVAR, T_APP, T_ABS];
const LIST_TAGS: &[u8] = &[T_HNIL, T_HCONS];
const MASK32: u64 = 0xffff_ffff;

#[derive(Debug)]
pub enum ZkHolError {
    /// The DAG does not check.
    Check(String),
    /// The witness violates a circuit row (index).
    Constraint(usize),
    /// The public statement is malformed or its tape does not replay.
    Statement(&'static str),
    Layout(String),
    Prove(String),
    Verify(String),
}

// ------------------------------------------------------------------------------------------------
// The public statement
// ------------------------------------------------------------------------------------------------

/// A field of a public row: a literal (name or string handle, de Bruijn index) or an earlier
/// public row.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PubField {
    Lit(u32),
    Row(u32),
}

/// A public arena row: the same fields as a [`Node`], with child handles replaced by indices of
/// earlier public rows.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PubRow {
    pub tag: u8,
    pub rng: u16,
    pub a: PubField,
    pub b: PubField,
    pub c: PubField,
}

/// The public terms: the axioms and the target sequent.
#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct PubArena {
    pub rows: Vec<PubRow>,
}

/// The public statement.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Statement {
    pub tb: Tables,
    pub terms: PubArena,
    /// Each axiom as (hypothesis list row, conclusion row) of `terms`.
    pub axioms: Vec<(u32, u32)>,
    /// The exported step and its sequent as rows of `terms`.
    pub target_step: u32,
    pub target_hyps: u32,
    pub target_concl: u32,
    pub n_nodes: u32,
    pub n_memo: u32,
    pub n_steps: u32,
    pub ty_env_lens: Vec<u32>,
    pub fv_env_lens: Vec<u32>,
    pub tape: Vec<u32>,
}

fn put_u32(out: &mut Vec<u8>, x: u32) {
    out.extend_from_slice(&x.to_le_bytes());
}

fn put_str(out: &mut Vec<u8>, s: &str) {
    put_u32(out, s.len() as u32);
    out.extend_from_slice(s.as_bytes());
}

impl Statement {
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut o = Vec::new();
        o.extend_from_slice(PROTOCOL);
        put_u32(&mut o, self.tb.names.len() as u32);
        for n in &self.tb.names {
            put_u32(&mut o, n.len() as u32);
            for c in n {
                put_str(&mut o, c);
            }
        }
        put_u32(&mut o, self.tb.strs.len() as u32);
        for s in &self.tb.strs {
            put_str(&mut o, s);
        }
        put_u32(&mut o, self.terms.rows.len() as u32);
        for r in &self.terms.rows {
            o.push(r.tag);
            o.extend_from_slice(&r.rng.to_le_bytes());
            for f in [r.a, r.b, r.c] {
                match f {
                    PubField::Lit(x) => {
                        o.push(0);
                        put_u32(&mut o, x);
                    }
                    PubField::Row(x) => {
                        o.push(1);
                        put_u32(&mut o, x);
                    }
                }
            }
        }
        put_u32(&mut o, self.axioms.len() as u32);
        for &(h, c) in &self.axioms {
            put_u32(&mut o, h);
            put_u32(&mut o, c);
        }
        for x in [self.target_step, self.target_hyps, self.target_concl, self.n_nodes, self.n_memo, self.n_steps] {
            put_u32(&mut o, x);
        }
        for v in [&self.ty_env_lens, &self.fv_env_lens, &self.tape] {
            put_u32(&mut o, v.len() as u32);
            for &x in v.iter() {
                put_u32(&mut o, x);
            }
        }
        o
    }

    /// `TurboSHAKE256` (12 rounds) of [`Statement::to_bytes`], 400 bits.
    pub fn digest(&self) -> [u8; 50] {
        let mut out = [0u8; 50];
        turboshake256(&self.to_bytes(), DOMAIN_ZKHOL_STATEMENT, &mut out);
        out
    }

    /// The checks `tablesOk` makes of the public tables.
    fn tables_ok(&self) -> bool {
        let n = &self.tb.names;
        let want = |i: usize, s: &str| n.get(i).is_some_and(|c| c.len() == 1 && c[0] == s);
        let mut seen = std::collections::HashSet::new();
        let mut seen_s = std::collections::HashSet::new();
        want(0, "=")
            && want(1, "->")
            && want(2, "bool")
            && n.iter().all(|x| seen.insert(x.clone()))
            && self.tb.strs.iter().all(|x| seen_s.insert(x.clone()))
    }
}

/// Copy the arena rows reachable from `roots` into a public arena; returns it and the public
/// index of each root.
fn public_terms(w: &Witness, roots: &[u32]) -> (PubArena, HashMapU32) {
    let mut map = HashMapU32::new();
    let mut pa = PubArena::default();
    fn go(w: &Witness, h: u32, map: &mut HashMapU32, pa: &mut PubArena) -> u32 {
        if let Some(&i) = map.get(&h) {
            return i;
        }
        let n = w.ar[h as usize];
        let kid = |x: u32, map: &mut HashMapU32, pa: &mut PubArena| PubField::Row(go(w, x, map, pa));
        let (a, b, c) = match n.view() {
            View::TyVar(s) => (PubField::Lit(s), PubField::Lit(0), PubField::Lit(0)),
            View::TyOp0(nm) => (PubField::Lit(nm), PubField::Lit(0), PubField::Lit(0)),
            View::TyOp1(nm, x) => (PubField::Lit(nm), kid(x, map, pa), PubField::Lit(0)),
            View::TyOp2(nm, x, y) => {
                let bx = kid(x, map, pa);
                (PubField::Lit(nm), bx, kid(y, map, pa))
            }
            View::Const(nm, ty) | View::Fvar(nm, ty) => (PubField::Lit(nm), kid(ty, map, pa), PubField::Lit(0)),
            View::Bvar(i, ty) => (PubField::Lit(i), kid(ty, map, pa), PubField::Lit(0)),
            View::App(f, x, ty) | View::Abs(f, x, ty) => {
                let fa = kid(f, map, pa);
                let xb = kid(x, map, pa);
                (fa, xb, kid(ty, map, pa))
            }
            View::HNil => (PubField::Lit(0), PubField::Lit(0), PubField::Lit(0)),
            View::HCons(hd, tl) => {
                let ha = kid(hd, map, pa);
                (ha, kid(tl, map, pa), PubField::Lit(0))
            }
            View::Bad => panic!("public term reaches a bad row"),
        };
        let i = pa.rows.len() as u32;
        pa.rows.push(PubRow { tag: n.tag, rng: n.rng, a, b, c });
        map.insert(h, i);
        i
    }
    for &r in roots {
        go(w, r, &mut map, &mut pa);
    }
    (pa, map)
}

type HashMapU32 = std::collections::HashMap<u32, u32>;

// ------------------------------------------------------------------------------------------------
// The constraint builder
// ------------------------------------------------------------------------------------------------

/// A 32-bit handle held in a word: its low half, its high half, a whole cell, or a constant.
#[derive(Clone, Copy, Debug)]
enum H {
    Lo(usize),
    Hi(usize),
    Cell(usize),
    Const(u64),
}

/// The `cut` a pointed memo row must carry.
#[derive(Clone, Copy, Debug)]
enum Cut {
    Eq(H),
    Plus1(H),
}

#[derive(Clone, Copy, Debug)]
struct NodeR {
    w0: usize,
    w1: usize,
    tag: u8,
}

impl NodeR {
    fn a(&self) -> H {
        H::Hi(self.w0)
    }
    fn b(&self) -> H {
        H::Lo(self.w1)
    }
    fn c(&self) -> H {
        H::Hi(self.w1)
    }
    fn ty(&self) -> H {
        match self.tag {
            T_APP | T_ABS => self.c(),
            _ => self.b(),
        }
    }
}

struct Query {
    tab: usize,
    /// The handle's word and bit offset, or a constant handle.
    src: Result<(usize, usize), u64>,
    /// Address `handle << shift | low`.
    shift: usize,
    low: u64,
    val: usize,
}

struct Ckt<'a> {
    wit: Option<&'a Dag>,
    tape: Vec<u32>,
    pos: usize,
    ok: bool,
    vals: Vec<u64>,
    cons: Vec<(WordLin, WordLin, WordLin)>,
    queries: Vec<Query>,
    tables: [Vec<u64>; 3],
    log_k: [usize; 3],
    /// `(table, entry, word)`: the entry is the word.
    own: Vec<(usize, usize, usize)>,
    /// `(table, entry, value)`: the entry is fixed.
    fixed: Vec<(usize, usize, u64)>,
    lookups: [usize; 3],
    /// The public tag of each arena row, in order.
    row_tags: Vec<u8>,
}

fn even_log(n: usize) -> usize {
    let mut k = 2;
    while (1usize << k) < n {
        k += 2;
    }
    k
}

fn lin(h: H) -> WordLin {
    match h {
        H::Lo(w) | H::Cell(w) => WordLin::word(w),
        H::Hi(w) => WordLin::shifted(w, ShiftOp::Srl(32)),
        H::Const(v) => WordLin::from_const(v),
    }
}

impl<'a> Ckt<'a> {
    fn new(wit: Option<&'a Dag>, tape: Vec<u32>, sizes: [usize; 3]) -> Self {
        let log_k = [even_log(2 * sizes[0].max(1)), even_log(4 * sizes[1].max(1)), even_log(sizes[2].max(1))];
        let mut tables = [vec![0u64; 1 << log_k[0]], vec![0u64; 1 << log_k[1]], vec![0u64; 1 << log_k[2]]];
        if let Some(d) = wit {
            for (h, n) in d.w.ar.iter().enumerate() {
                let p = n.pack();
                tables[TAB_NODE][2 * h] = p[0];
                tables[TAB_NODE][2 * h + 1] = p[1];
            }
            for (j, m) in d.w.memo.iter().enumerate() {
                tables[TAB_MEMO][4 * j] = u64::from(m.kind) | (u64::from(m.cut) << 32);
                tables[TAB_MEMO][4 * j + 1] = u64::from(m.src) | (u64::from(m.env) << 32);
                tables[TAB_MEMO][4 * j + 2] = u64::from(m.dst);
            }
            for (k, s) in d.steps.iter().enumerate() {
                tables[TAB_STEP][k] = u64::from(s.hyps) | (u64::from(s.concl) << 32);
            }
        }
        let mut c = Ckt {
            wit,
            tape,
            pos: 0,
            ok: true,
            vals: Vec::new(),
            cons: Vec::new(),
            queries: Vec::new(),
            tables,
            log_k,
            own: Vec::new(),
            fixed: Vec::new(),
            lookups: [0; 3],
            row_tags: Vec::new(),
        };
        for e in 2 * sizes[0]..1 << log_k[0] {
            let v = if e % 2 == 0 { 0xff } else { 0 };
            c.tables[TAB_NODE][e] = v;
            c.fixed.push((TAB_NODE, e, v));
        }
        for e in 4 * sizes[1]..1 << log_k[1] {
            let v = if e % 4 == 0 { 0xff } else { 0 };
            c.tables[TAB_MEMO][e] = v;
            c.fixed.push((TAB_MEMO, e, v));
        }
        c
    }

    /// Record (prover) or replay (verifier) one public tape entry.
    fn tp(&mut self, v: Option<u32>) -> u32 {
        if self.wit.is_some() {
            let v = v.expect("prover tape value");
            self.tape.push(v);
            v
        } else if let Some(&v) = self.tape.get(self.pos) {
            self.pos += 1;
            v
        } else {
            self.ok = false;
            0
        }
    }

    fn need(&mut self, cond: bool) {
        if !cond {
            self.ok = false;
        }
    }

    fn cell(&mut self, v: u64) -> usize {
        self.vals.push(v);
        self.vals.len() - 1
    }

    fn input(&mut self, v: Option<u64>) -> usize {
        self.cell(v.unwrap_or(0))
    }

    fn eval(&self, l: &WordLin) -> u64 {
        l.eval(&self.vals)
    }

    fn push(&mut self, a: WordLin, b: WordLin, c: WordLin) {
        self.cons.push((a, b, c));
    }

    fn hv(&self, h: H) -> u64 {
        match h {
            H::Lo(w) => self.vals[w] & MASK32,
            H::Hi(w) => self.vals[w] >> 32,
            H::Cell(w) => self.vals[w],
            H::Const(v) => v,
        }
    }

    /// `c = a & b`.
    fn and_cell(&mut self, a: WordLin, b: WordLin) -> usize {
        let v = self.eval(&a) & self.eval(&b);
        let c = self.cell(v);
        self.push(a, b, WordLin::word(c));
        c
    }

    /// `c = l`.
    fn lin_cell(&mut self, l: WordLin) -> usize {
        let v = self.eval(&l);
        let c = self.cell(v);
        self.push(WordLin::zero(), WordLin::zero(), l.xor_with(&WordLin::word(c)));
        c
    }

    /// The exact 32-bit value of a handle.
    fn exact(&mut self, h: H) -> WordLin {
        match h {
            H::Lo(w) => WordLin::word(self.and_cell(WordLin::word(w), WordLin::from_const(MASK32))),
            _ => lin(h),
        }
    }

    /// `x == y` on 32 bits.
    fn eq(&mut self, x: H, y: H) {
        self.push(lin(x).xor_with(&lin(y)), WordLin::from_const(MASK32), WordLin::zero());
    }

    /// `x == y` on 64 bits.
    fn eq64(&mut self, x: WordLin, y: WordLin) {
        self.push(WordLin::zero(), WordLin::zero(), x.xor_with(&y));
    }

    /// The carry word of `a + b + cin`.
    fn carry(&mut self, a: WordLin, b: WordLin, cin: bool) -> usize {
        let (av, bv) = (self.eval(&a), self.eval(&b));
        let mut c = 0u64;
        let mut prev = cin as u64;
        for i in 0..64 {
            let (ai, bi) = ((av >> i) & 1, (bv >> i) & 1);
            let ci = (ai & bi) | (prev & (ai ^ bi));
            c |= ci << i;
            prev = ci;
        }
        let w = self.cell(c);
        let cin_l = WordLin::shifted(w, ShiftOp::Sll(1)).xor_with(&WordLin::from_const(cin as u64));
        self.push(a.xor_with(&cin_l), b.xor_with(&cin_l), WordLin::word(w).xor_with(&cin_l));
        w
    }

    /// `x < y` (`want`) or `x ≥ y` (`!want`) on 32-bit values.
    fn cmp(&mut self, x: H, y: H, want_lt: bool) {
        let (xl, yl) = (self.exact(x), self.exact(y));
        let c = self.carry(xl, yl.xor_with(&WordLin::from_const(!0)), true);
        self.push(WordLin::shifted(c, ShiftOp::Srl(63)), WordLin::from_const(1), WordLin::from_const(u64::from(!want_lt)));
    }

    fn lt(&mut self, x: H, y: H) {
        self.cmp(x, y, true);
    }

    fn le(&mut self, x: H, y: H) {
        self.cmp(y, x, false);
    }

    /// `z == x + k`.
    fn add_eq(&mut self, x: H, k: u64, z: H) {
        let xl = self.exact(x);
        let c = self.carry(xl.clone(), WordLin::from_const(k), false);
        let sum = xl.xor_with(&WordLin::from_const(k)).xor_with(&WordLin::shifted(c, ShiftOp::Sll(1)));
        let zl = self.exact(z);
        self.eq64(sum, zl);
    }

    /// `l ≠ 0`.
    fn nonzero(&mut self, l: WordLin) {
        let mut z = self.lin_cell(l);
        for s in [32u8, 16, 8, 4, 2, 1] {
            let t = self.and_cell(WordLin::word(z), WordLin::shifted(z, ShiftOp::Srl(s)));
            z = self.lin_cell(WordLin::word(z).xor_with(&WordLin::shifted(z, ShiftOp::Srl(s))).xor_with(&WordLin::word(t)));
        }
        self.push(WordLin::word(z), WordLin::from_const(1), WordLin::from_const(1));
    }

    /// `x ≠ y` on 32 bits.
    fn ne(&mut self, x: H, y: H) {
        let d = self.and_cell(lin(x).xor_with(&lin(y)), WordLin::from_const(MASK32));
        self.nonzero(WordLin::word(d));
    }

    /// The handle's bits at and above `bits` are zero.
    fn bound(&mut self, h: H, bits: usize) {
        match h {
            H::Const(v) => self.need(v >> bits == 0),
            H::Lo(_) | H::Hi(_) => {
                let mask = MASK32 & !((1u64 << bits) - 1);
                self.push(lin(h), WordLin::from_const(mask), WordLin::zero());
            }
            H::Cell(_) => {
                let mask = !((1u64 << bits) - 1);
                self.push(lin(h), WordLin::from_const(mask), WordLin::zero());
            }
        }
    }

    fn lookup(&mut self, tab: usize, h: H, shift: usize, low: u64) -> usize {
        let addr = ((self.hv(h) << shift) | low) as usize;
        let v = self.tables[tab].get(addr).copied().unwrap_or(0);
        let val = self.cell(v);
        let src = match h {
            H::Lo(w) | H::Cell(w) => Ok((w, 0)),
            H::Hi(w) => Ok((w, 32)),
            H::Const(c) => Err(c),
        };
        self.queries.push(Query { tab, src, shift, low, val });
        val
    }

    /// Read node `h`, whose tag must be one of `tags` (public, on the tape).
    fn node(&mut self, h: H, tags: &[u8]) -> NodeR {
        let hv = self.hv(h) as usize;
        let d = self.wit;
        let tag = self.tp(d.map(|d| u32::from(d.w.ar.get(hv).map_or(0xff, |n| n.tag)))) as u8;
        self.need(tags.contains(&tag));
        let bits = self.log_k[TAB_NODE] - 1;
        self.bound(h, bits);
        self.lookups[TAB_NODE] += 1;
        let w0 = self.lookup(TAB_NODE, h, 1, 0);
        let w1 = self.lookup(TAB_NODE, h, 1, 1);
        self.push(WordLin::word(w0).xor_with(&WordLin::from_const(u64::from(tag))), WordLin::from_const(0xff), WordLin::zero());
        NodeR { w0, w1, tag }
    }

    /// The 16-bit `rng` of a node, as a cell.
    fn rng(&mut self, n: NodeR) -> H {
        H::Cell(self.and_cell(WordLin::shifted(n.w0, ShiftOp::Srl(8)), WordLin::from_const(0xffff)))
    }

    fn rng_zero(&mut self, n: NodeR) {
        self.push(WordLin::shifted(n.w0, ShiftOp::Srl(8)), WordLin::from_const(0xffff), WordLin::zero());
    }

    /// Read memo row `p`: `(kind | cut << 32, src | env << 32, dst)`.
    fn memo(&mut self, p: H) -> [usize; 3] {
        let bits = self.log_k[TAB_MEMO] - 2;
        self.bound(p, bits);
        self.lookups[TAB_MEMO] += 1;
        [self.lookup(TAB_MEMO, p, 2, 0), self.lookup(TAB_MEMO, p, 2, 1), self.lookup(TAB_MEMO, p, 2, 2)]
    }

    /// Memo row `p` has this kind, key and (optionally) result; returns its result.
    fn memo_is(&mut self, p: H, kind: u8, src: H, env: H, cut: Cut, dst: Option<H>) -> H {
        let [e0, e1, e2] = self.memo(p);
        self.push(WordLin::word(e0).xor_with(&WordLin::from_const(u64::from(kind))), WordLin::from_const(0xff), WordLin::zero());
        match cut {
            Cut::Eq(c) => self.eq(H::Hi(e0), c),
            Cut::Plus1(c) => self.add_eq(c, 1, H::Hi(e0)),
        }
        self.eq(H::Lo(e1), src);
        self.eq(H::Hi(e1), env);
        if let Some(d) = dst {
            self.eq(H::Lo(e2), d);
        }
        H::Lo(e2)
    }

    /// `ptrOk`: an older memo row (`p < j`) with this kind and key; returns its result.
    fn ptr(&mut self, j: u32, p: H, kind: u8, src: H, env: H, cut: Cut) -> H {
        self.lt(p, H::Const(u64::from(j)));
        self.memo_is(p, kind, src, env, cut, None)
    }

    /// Read step `p`'s sequent `hyps | concl << 32`.
    fn step(&mut self, p: H) -> usize {
        let bits = self.log_k[TAB_STEP];
        self.bound(p, bits);
        self.lookups[TAB_STEP] += 1;
        self.lookup(TAB_STEP, p, 0, 0)
    }

    // --------------------------------------------------------------------------------------------
    // `rowOk`, `absCovered`
    // --------------------------------------------------------------------------------------------

    fn arena_row(&mut self, h: u32, nn: u64, ns: u64) {
        let d = self.wit;
        let node = d.map(|d| d.w.ar[h as usize]);
        let tag = self.tp(node.map(|n| u32::from(n.tag))) as u8;
        self.need(tag <= T_HCONS);
        self.row_tags.push(tag);
        let p = node.map(|n| n.pack());
        let w0 = self.input(p.map(|p| p[0]));
        let w1 = self.input(p.map(|p| p[1]));
        self.own.push((TAB_NODE, 2 * h as usize, w0));
        self.own.push((TAB_NODE, 2 * h as usize + 1, w1));
        let me = NodeR { w0, w1, tag };
        self.push(WordLin::word(w0).xor_with(&WordLin::from_const(u64::from(tag))), WordLin::from_const(0xff), WordLin::zero());
        self.push(WordLin::word(w0), WordLin::from_const(0xff00_0000), WordLin::zero());
        let hh = H::Const(u64::from(h));
        let (a, b, c) = (me.a(), me.b(), me.c());
        match tag {
            T_TYVAR | T_TYOP0 => {
                self.lt(a, H::Const(if tag == T_TYVAR { ns } else { nn }));
                self.rng_zero(me);
                self.eq64(WordLin::word(w1), WordLin::zero());
            }
            T_TYOP1 => {
                self.lt(a, H::Const(nn));
                self.lt(b, hh);
                self.node(b, TY_TAGS);
                self.rng_zero(me);
                self.eq(c, H::Const(0));
            }
            T_TYOP2 => {
                self.lt(a, H::Const(nn));
                self.lt(b, hh);
                self.lt(c, hh);
                self.node(b, TY_TAGS);
                self.node(c, TY_TAGS);
                self.rng_zero(me);
            }
            T_CONST | T_FVAR => {
                self.lt(a, H::Const(nn));
                self.lt(b, hh);
                self.node(b, TY_TAGS);
                self.rng_zero(me);
                self.eq(c, H::Const(0));
            }
            T_BVAR => {
                self.lt(b, hh);
                self.node(b, TY_TAGS);
                let r = self.rng(me);
                self.add_eq(a, 1, r);
                self.eq(c, H::Const(0));
            }
            T_APP => {
                self.lt(a, hh);
                self.lt(b, hh);
                self.lt(c, hh);
                let nf = self.node(a, TM_TAGS);
                let nx = self.node(b, TM_TAGS);
                self.node(c, TY_TAGS);
                let nt = self.node(nf.ty(), &[T_TYOP2]);
                self.eq(nt.a(), H::Const(u64::from(NAME_ARROW)));
                self.eq(nt.b(), nx.ty());
                self.eq(nt.c(), c);
                let (rf, rx, r) = (self.rng(nf), self.rng(nx), self.rng(me));
                let br = self.tp(d.map(|d| {
                    let (f, x) = (d.w.rng_at(node.unwrap().a), d.w.rng_at(node.unwrap().b));
                    u32::from(f < x)
                }));
                if br == 0 {
                    self.le(rx, rf);
                    self.eq(r, rf);
                } else {
                    self.lt(rf, rx);
                    self.eq(r, rx);
                }
            }
            T_ABS => {
                self.lt(a, hh);
                self.lt(b, hh);
                self.lt(c, hh);
                self.node(a, TY_TAGS);
                let nb = self.node(b, TM_TAGS);
                let nt = self.node(c, &[T_TYOP2]);
                self.eq(nt.a(), H::Const(u64::from(NAME_ARROW)));
                self.eq(nt.b(), a);
                self.eq(nt.c(), nb.ty());
                let (rb, r) = (self.rng(nb), self.rng(me));
                let br = self.tp(d.map(|d| u32::from(d.w.rng_at(node.unwrap().b) != 0)));
                if br == 0 {
                    self.eq(rb, H::Const(0));
                    self.eq(r, H::Const(0));
                } else {
                    self.add_eq(r, 1, rb);
                }
                // `absCovered`: a binder row for the body at the binder type.
                let q = d.map(|d| {
                    let n = node.unwrap();
                    d.w.memo
                        .iter()
                        .position(|q| q.kind == K_BVOK && q.src == n.b && q.env == n.a && q.cut == 0)
                        .expect("abstraction without binder row") as u64
                });
                let pq = self.input(q);
                self.memo_is(H::Cell(pq), K_BVOK, b, a, Cut::Eq(H::Const(0)), None);
            }
            T_HNIL => {
                self.eq64(WordLin::word(w0), WordLin::from_const(u64::from(T_HNIL)));
                self.eq64(WordLin::word(w1), WordLin::zero());
            }
            T_HCONS => {
                self.lt(a, hh);
                self.lt(b, hh);
                let nh = self.node(a, TM_TAGS);
                self.node(b, LIST_TAGS);
                let nt = self.node(nh.ty(), &[T_TYOP0]);
                self.eq(nt.a(), H::Const(u64::from(NAME_BOOL)));
                self.rng_zero(nh);
                self.rng_zero(me);
                self.eq(c, H::Const(0));
            }
            _ => {}
        }
    }

    // --------------------------------------------------------------------------------------------
    // `envsOk`
    // --------------------------------------------------------------------------------------------

    fn envs(&mut self, ty_lens: &[u32], fv_lens: &[u32], ns: u64) -> (Vec<Vec<(usize, usize)>>, Vec<Vec<(usize, usize)>>) {
        let d = self.wit;
        let mut tys = Vec::new();
        for (e, &len) in ty_lens.iter().enumerate() {
            let mut env = Vec::new();
            for i in 0..len as usize {
                let p = d.map(|d| d.w.ty_envs[e][i]);
                let k = self.input(p.map(|p| u64::from(p.0)));
                let v = self.input(p.map(|p| u64::from(p.1)));
                self.lt(H::Cell(k), H::Const(ns));
                self.node(H::Cell(v), TY_TAGS);
                env.push((k, v));
            }
            for i in 0..env.len() {
                for i2 in i + 1..env.len() {
                    self.ne(H::Cell(env[i].0), H::Cell(env[i2].0));
                }
            }
            tys.push(env);
        }
        let mut fvs = Vec::new();
        for (e, &len) in fv_lens.iter().enumerate() {
            let mut env = Vec::new();
            for i in 0..len as usize {
                let p = d.map(|d| d.w.fv_envs[e][i]);
                let k = self.input(p.map(|p| u64::from(p.0)));
                let v = self.input(p.map(|p| u64::from(p.1)));
                let nk = self.node(H::Cell(k), &[T_FVAR]);
                let nv = self.node(H::Cell(v), TM_TAGS);
                self.eq(nv.ty(), nk.b());
                self.rng_zero(nv);
                env.push((k, v));
            }
            for i in 0..env.len() {
                for i2 in i + 1..env.len() {
                    self.ne(H::Cell(env[i].0), H::Cell(env[i2].0));
                }
            }
            fvs.push(env);
        }
        (tys, fvs)
    }

    /// An environment lookup: `found` at the public index, or absent.
    fn env_look(&mut self, env: &[(usize, usize)], key: H, dst: H, src: H, found: u32) {
        if found == 0 {
            for &(k, _) in env {
                self.ne(key, H::Cell(k));
            }
            self.eq(dst, src);
        } else if let Some(&(k, v)) = env.get(found as usize - 1) {
            self.eq(key, H::Cell(k));
            self.eq(dst, H::Cell(v));
        } else {
            self.ok = false;
        }
    }

    // --------------------------------------------------------------------------------------------
    // `memoOk`
    // --------------------------------------------------------------------------------------------

    fn memo_row(&mut self, j: u32, tys: &[Vec<(usize, usize)>], fvs: &[Vec<(usize, usize)>]) {
        let d = self.wit;
        let m = d.map(|d| d.w.memo[j as usize]);
        let kind = self.tp(m.map(|m| u32::from(m.kind))) as u8;
        self.need(kind <= K_MAPSUB);
        let e0 = self.input(m.map(|m| u64::from(m.kind) | (u64::from(m.cut) << 32)));
        let e1 = self.input(m.map(|m| u64::from(m.src) | (u64::from(m.env) << 32)));
        let e2 = self.input(m.map(|m| u64::from(m.dst)));
        let p1 = self.input(m.map(|m| u64::from(m.m1)));
        let p2 = self.input(m.map(|m| u64::from(m.m2)));
        let p3 = self.input(m.map(|m| u64::from(m.m3)));
        for t in 0..3 {
            self.own.push((TAB_MEMO, 4 * j as usize + t, [e0, e1, e2][t]));
        }
        self.push(WordLin::word(e0).xor_with(&WordLin::from_const(u64::from(kind))), WordLin::from_const(MASK32), WordLin::zero());
        self.eq(H::Hi(e2), H::Const(0));
        let (src, env, cut, dst) = (H::Lo(e1), H::Hi(e1), H::Hi(e0), H::Lo(e2));
        let (p1, p2, p3) = (H::Cell(p1), H::Cell(p2), H::Cell(p3));
        let w = d.map(|d| &d.w);
        let zero = Cut::Eq(H::Const(0));
        let tag_of = |h: u32| w.map(|w| w.view_at(h));
        match kind {
            K_TSUB => {
                let ns = self.node(src, TM_TAGS);
                self.node(env, TM_TAGS);
                let rs = self.rng(ns);
                let br = self.tp(m.map(|m| {
                    let w = w.unwrap();
                    if w.rng_at(m.src) <= m.cut {
                        0
                    } else {
                        match w.view_at(m.src) {
                            View::Bvar(i, _) if i == m.cut => 1,
                            View::Bvar(i, _) if m.cut < i => 2,
                            View::Bvar(..) => 3,
                            _ => 4,
                        }
                    }
                }));
                if br == 0 {
                    self.le(rs, cut);
                    self.eq(dst, src);
                    return;
                }
                self.lt(cut, rs);
                match ns.tag {
                    T_BVAR => match br {
                        1 => {
                            self.eq(ns.a(), cut);
                            self.eq(dst, env);
                        }
                        2 => {
                            self.lt(cut, ns.a());
                            let nd = self.node(dst, &[T_BVAR]);
                            self.add_eq(nd.a(), 1, ns.a());
                            self.eq(nd.b(), ns.b());
                        }
                        3 => {
                            self.lt(ns.a(), cut);
                            self.eq(dst, src);
                        }
                        _ => self.ok = false,
                    },
                    T_APP => {
                        self.need(br == 4);
                        let d1 = self.ptr(j, p1, K_TSUB, ns.a(), env, Cut::Eq(cut));
                        let d2 = self.ptr(j, p2, K_TSUB, ns.b(), env, Cut::Eq(cut));
                        let nd = self.node(dst, &[T_APP]);
                        self.eq(nd.a(), d1);
                        self.eq(nd.b(), d2);
                        self.eq(nd.c(), ns.c());
                    }
                    T_ABS => {
                        self.need(br == 4);
                        let d1 = self.ptr(j, p1, K_TSUB, ns.b(), env, Cut::Plus1(cut));
                        let nd = self.node(dst, &[T_ABS]);
                        self.eq(nd.a(), ns.a());
                        self.eq(nd.b(), d1);
                        self.eq(nd.c(), ns.c());
                    }
                    _ => {
                        self.need(br == 4);
                        self.eq(dst, src);
                    }
                }
            }
            K_CLOSE => {
                let nv = self.node(env, &[T_FVAR]);
                let ns = self.node(src, TM_TAGS);
                match ns.tag {
                    T_FVAR => {
                        let br = self.tp(m.map(|m| u32::from(tag_of(m.src) == tag_of(m.env))));
                        if br == 1 {
                            self.eq(ns.a(), nv.a());
                            self.eq(ns.b(), nv.b());
                            let nd = self.node(dst, &[T_BVAR]);
                            self.eq(nd.a(), cut);
                            self.eq(nd.b(), nv.b());
                        } else {
                            self.ne(src, env);
                            self.eq(dst, src);
                        }
                    }
                    T_APP => {
                        let d1 = self.ptr(j, p1, K_CLOSE, ns.a(), env, Cut::Eq(cut));
                        let d2 = self.ptr(j, p2, K_CLOSE, ns.b(), env, Cut::Eq(cut));
                        let nd = self.node(dst, &[T_APP]);
                        self.eq(nd.a(), d1);
                        self.eq(nd.b(), d2);
                        self.eq(nd.c(), ns.c());
                    }
                    T_ABS => {
                        let d1 = self.ptr(j, p1, K_CLOSE, ns.b(), env, Cut::Plus1(cut));
                        let nd = self.node(dst, &[T_ABS]);
                        self.eq(nd.a(), ns.a());
                        self.eq(nd.b(), d1);
                        self.eq(nd.c(), ns.c());
                    }
                    _ => self.eq(dst, src),
                }
            }
            K_NFREE => {
                self.node(env, &[T_FVAR]);
                let ns = self.node(src, TM_TAGS);
                match ns.tag {
                    T_FVAR => self.ne(src, env),
                    T_APP => {
                        self.ptr(j, p1, K_NFREE, ns.a(), env, zero);
                        self.ptr(j, p2, K_NFREE, ns.b(), env, zero);
                    }
                    T_ABS => {
                        self.ptr(j, p1, K_NFREE, ns.b(), env, zero);
                    }
                    _ => {}
                }
            }
            K_BVOK => {
                let ns = self.node(src, TM_TAGS);
                let rs = self.rng(ns);
                let br = self.tp(m.map(|m| {
                    let w = w.unwrap();
                    if w.rng_at(m.src) <= m.cut {
                        0
                    } else {
                        match w.view_at(m.src) {
                            View::Bvar(i, _) if i != m.cut => 1,
                            View::Bvar(..) => 2,
                            _ => 3,
                        }
                    }
                }));
                if br == 0 {
                    self.le(rs, cut);
                    return;
                }
                self.lt(cut, rs);
                match ns.tag {
                    T_BVAR => match br {
                        1 => self.ne(ns.a(), cut),
                        2 => self.eq(ns.b(), env),
                        _ => self.ok = false,
                    },
                    T_APP => {
                        self.need(br == 3);
                        self.ptr(j, p1, K_BVOK, ns.a(), env, Cut::Eq(cut));
                        self.ptr(j, p2, K_BVOK, ns.b(), env, Cut::Eq(cut));
                    }
                    T_ABS => {
                        self.need(br == 3);
                        self.ptr(j, p1, K_BVOK, ns.b(), env, Cut::Plus1(cut));
                    }
                    _ => self.need(br == 3),
                }
            }
            K_TYINST => {
                let e = self.tp(m.map(|m| m.env));
                self.eq(env, H::Const(u64::from(e)));
                let Some(envc) = tys.get(e as usize).cloned() else {
                    self.ok = false;
                    return;
                };
                let ns = self.node(src, TY_TAGS);
                match ns.tag {
                    T_TYVAR => {
                        let found = self.tp(m.map(|m| {
                            let w = w.unwrap();
                            let View::TyVar(s) = w.view_at(m.src) else { unreachable!() };
                            w.ty_envs[m.env as usize].iter().position(|p| p.0 == s).map_or(0, |i| i as u32 + 1)
                        }));
                        self.env_look(&envc, ns.a(), dst, src, found);
                    }
                    T_TYOP0 => self.eq(dst, src),
                    T_TYOP1 => {
                        let d1 = self.ptr(j, p1, K_TYINST, ns.b(), env, zero);
                        let nd = self.node(dst, &[T_TYOP1]);
                        self.eq(nd.a(), ns.a());
                        self.eq(nd.b(), d1);
                    }
                    _ => {
                        let d1 = self.ptr(j, p1, K_TYINST, ns.b(), env, zero);
                        let d2 = self.ptr(j, p2, K_TYINST, ns.c(), env, zero);
                        let nd = self.node(dst, &[T_TYOP2]);
                        self.eq(nd.a(), ns.a());
                        self.eq(nd.b(), d1);
                        self.eq(nd.c(), d2);
                    }
                }
            }
            K_TMINST => {
                let e = self.tp(m.map(|m| m.env));
                self.eq(env, H::Const(u64::from(e)));
                self.need((e as usize) < tys.len());
                let ns = self.node(src, TM_TAGS);
                match ns.tag {
                    T_CONST | T_FVAR | T_BVAR => {
                        let d1 = self.ptr(j, p1, K_TYINST, ns.b(), env, zero);
                        let nd = self.node(dst, &[ns.tag]);
                        self.eq(nd.a(), ns.a());
                        self.eq(nd.b(), d1);
                    }
                    T_APP => {
                        let d1 = self.ptr(j, p1, K_TMINST, ns.a(), env, zero);
                        let d2 = self.ptr(j, p2, K_TMINST, ns.b(), env, zero);
                        let d3 = self.ptr(j, p3, K_TYINST, ns.c(), env, zero);
                        let nd = self.node(dst, &[T_APP]);
                        self.eq(nd.a(), d1);
                        self.eq(nd.b(), d2);
                        self.eq(nd.c(), d3);
                    }
                    _ => {
                        let d1 = self.ptr(j, p1, K_TYINST, ns.a(), env, zero);
                        let d2 = self.ptr(j, p2, K_TMINST, ns.b(), env, zero);
                        let d3 = self.ptr(j, p3, K_TYINST, ns.c(), env, zero);
                        let nd = self.node(dst, &[T_ABS]);
                        self.eq(nd.a(), d1);
                        self.eq(nd.b(), d2);
                        self.eq(nd.c(), d3);
                    }
                }
            }
            K_FSUB => {
                let e = self.tp(m.map(|m| m.env));
                self.eq(env, H::Const(u64::from(e)));
                let Some(envc) = fvs.get(e as usize).cloned() else {
                    self.ok = false;
                    return;
                };
                let ns = self.node(src, TM_TAGS);
                match ns.tag {
                    T_FVAR => {
                        let found = self.tp(m.map(|m| {
                            let w = w.unwrap();
                            w.fv_envs[m.env as usize].iter().position(|p| p.0 == m.src).map_or(0, |i| i as u32 + 1)
                        }));
                        self.env_look(&envc, src, dst, src, found);
                    }
                    T_APP => {
                        let d1 = self.ptr(j, p1, K_FSUB, ns.a(), env, zero);
                        let d2 = self.ptr(j, p2, K_FSUB, ns.b(), env, zero);
                        let nd = self.node(dst, &[T_APP]);
                        self.eq(nd.a(), d1);
                        self.eq(nd.b(), d2);
                        self.eq(nd.c(), ns.c());
                    }
                    T_ABS => {
                        let d1 = self.ptr(j, p1, K_FSUB, ns.b(), env, zero);
                        let nd = self.node(dst, &[T_ABS]);
                        self.eq(nd.a(), ns.a());
                        self.eq(nd.b(), d1);
                        self.eq(nd.c(), ns.c());
                    }
                    _ => self.eq(dst, src),
                }
            }
            K_MEM => {
                let ns = self.node(src, &[T_HCONS]);
                let br = self.tp(m.map(|m| {
                    let View::HCons(hd, _) = w.unwrap().view_at(m.src) else { unreachable!() };
                    u32::from(m.env != hd)
                }));
                if br == 0 {
                    self.eq(env, ns.a());
                } else {
                    self.ptr(j, p1, K_MEM, ns.b(), env, zero);
                }
            }
            K_SUB => {
                let ns = self.node(src, LIST_TAGS);
                if ns.tag == T_HCONS {
                    let br = self.tp(m.map(|m| {
                        let View::HCons(hd, _) = w.unwrap().view_at(m.src) else { unreachable!() };
                        u32::from(!(m.cut != 0 && hd == m.cut - 1))
                    }));
                    if br == 0 {
                        self.add_eq(ns.a(), 1, cut);
                    } else {
                        self.ptr(j, p1, K_MEM, env, ns.a(), zero);
                    }
                    self.ptr(j, p2, K_SUB, ns.b(), env, Cut::Eq(cut));
                }
            }
            K_NFREEL => {
                let ns = self.node(src, LIST_TAGS);
                if ns.tag == T_HCONS {
                    self.ptr(j, p1, K_NFREE, ns.a(), env, zero);
                    self.ptr(j, p2, K_NFREEL, ns.b(), env, zero);
                }
            }
            K_MAPSUB => {
                let e = self.tp(m.map(|m| m.env));
                self.eq(env, H::Const(u64::from(e)));
                let mode = self.tp(m.map(|m| m.cut));
                self.eq(cut, H::Const(u64::from(mode)));
                self.need((e as usize) < if mode == 0 { fvs.len() } else { tys.len() });
                let ns = self.node(src, LIST_TAGS);
                if ns.tag == T_HCONS {
                    let k = if mode == 0 { K_FSUB } else { K_TMINST };
                    let d1 = self.ptr(j, p1, k, ns.a(), env, zero);
                    self.ptr(j, p2, K_MEM, dst, d1, zero);
                    let d3 = self.ptr(j, p3, K_MAPSUB, ns.b(), env, Cut::Eq(cut));
                    self.eq(d3, dst);
                }
            }
            _ => {}
        }
    }

    // --------------------------------------------------------------------------------------------
    // `stepOk`
    // --------------------------------------------------------------------------------------------

    /// `eqParts c`: `(l, r, α)`.
    fn eq_parts(&mut self, c: H) -> (H, H, H) {
        let nc = self.node(c, &[T_APP]);
        let n1 = self.node(nc.a(), &[T_APP]);
        let ne = self.node(n1.a(), &[T_CONST]);
        let na1 = self.node(n1.c(), &[T_TYOP2]);
        let neq = self.node(ne.b(), &[T_TYOP2]);
        self.eq(ne.a(), H::Const(u64::from(NAME_EQ)));
        self.eq(na1.a(), H::Const(u64::from(NAME_ARROW)));
        self.eq(neq.a(), H::Const(u64::from(NAME_ARROW)));
        self.eq(neq.b(), na1.b());
        self.eq(neq.c(), n1.c());
        let nb = self.node(na1.c(), &[T_TYOP0]);
        self.eq(nb.a(), H::Const(u64::from(NAME_BOOL)));
        let ntb = self.node(nc.c(), &[T_TYOP0]);
        self.eq(ntb.a(), H::Const(u64::from(NAME_BOOL)));
        (n1.b(), nc.b(), na1.b())
    }

    fn premise(&mut self, k: u32, p: H) -> (H, H) {
        self.lt(p, H::Const(u64::from(k)));
        let e = self.step(p);
        (H::Lo(e), H::Hi(e))
    }

    fn step_row(&mut self, k: u32, axioms: &[(H, H)]) -> usize {
        let d = self.wit;
        let s = d.map(|d| d.steps[k as usize]);
        let rule = self.tp(s.map(|s| u32::from(s.rule))) as u8;
        self.need(rule <= R_AXIOM);
        let e = self.input(s.map(|s| u64::from(s.hyps) | (u64::from(s.concl) << 32)));
        self.own.push((TAB_STEP, k as usize, e));
        let f = |g: fn(&Step) -> u32| s.map(|s| u64::from(g(&s)));
        let (p0, p1, aux) = (self.input(f(|s| s.p0)), self.input(f(|s| s.p1)), self.input(f(|s| s.aux)));
        let (o1, o2, o3, o4) =
            (self.input(f(|s| s.o1)), self.input(f(|s| s.o2)), self.input(f(|s| s.o3)), self.input(f(|s| s.o4)));
        let (p0, p1, aux) = (H::Cell(p0), H::Cell(p1), H::Cell(aux));
        let (o1, o2, o3, o4) = (H::Cell(o1), H::Cell(o2), H::Cell(o3), H::Cell(o4));
        let (hyps, concl) = (H::Lo(e), H::Hi(e));
        let nc = self.node(concl, TM_TAGS);
        let nt = self.node(nc.ty(), &[T_TYOP0]);
        self.eq(nt.a(), H::Const(u64::from(NAME_BOOL)));
        self.rng_zero(nc);
        self.node(hyps, LIST_TAGS);
        let zero = Cut::Eq(H::Const(0));
        match rule {
            R_REFL => {
                let (l, r, _) = self.eq_parts(concl);
                self.eq(l, r);
            }
            R_TRANS => {
                let (h0, c0) = self.premise(k, p0);
                let (h1, c1) = self.premise(k, p1);
                let (l, mid, al) = self.eq_parts(c0);
                let (mid2, r, al2) = self.eq_parts(c1);
                let (l3, r3, al3) = self.eq_parts(concl);
                self.eq(mid, mid2);
                self.eq(al, al2);
                self.eq(l3, l);
                self.eq(r3, r);
                self.eq(al3, al);
                self.memo_is(o1, K_SUB, h0, hyps, zero, None);
                self.memo_is(o2, K_SUB, h1, hyps, zero, None);
            }
            R_APP => {
                let (h0, c0) = self.premise(k, p0);
                let (h1, c1) = self.premise(k, p1);
                let (fh, gh, phi) = self.eq_parts(c0);
                let (xh, yh, a2) = self.eq_parts(c1);
                let (ll, rr, b2) = self.eq_parts(concl);
                let np = self.node(phi, &[T_TYOP2]);
                self.eq(np.a(), H::Const(u64::from(NAME_ARROW)));
                self.eq(a2, np.b());
                self.eq(b2, np.c());
                let nl = self.node(ll, &[T_APP]);
                self.eq(nl.a(), fh);
                self.eq(nl.b(), xh);
                self.eq(nl.c(), np.c());
                let nr = self.node(rr, &[T_APP]);
                self.eq(nr.a(), gh);
                self.eq(nr.b(), yh);
                self.eq(nr.c(), np.c());
                self.memo_is(o1, K_SUB, h0, hyps, zero, None);
                self.memo_is(o2, K_SUB, h1, hyps, zero, None);
            }
            R_ABS => {
                let (h0, c0) = self.premise(k, p0);
                let nv = self.node(aux, &[T_FVAR]);
                let (l, r, al) = self.eq_parts(c0);
                let (ll, rr, be) = self.eq_parts(concl);
                let nl = self.node(ll, &[T_ABS]);
                let nr = self.node(rr, &[T_ABS]);
                let nbe = self.node(be, &[T_TYOP2]);
                self.eq(nbe.a(), H::Const(u64::from(NAME_ARROW)));
                self.eq(nbe.b(), nv.b());
                self.eq(nbe.c(), al);
                self.eq(nl.a(), nv.b());
                self.eq(nr.a(), nv.b());
                self.eq(nl.c(), be);
                self.eq(nr.c(), be);
                self.memo_is(o1, K_CLOSE, l, aux, zero, Some(nl.b()));
                self.memo_is(o2, K_CLOSE, r, aux, zero, Some(nr.b()));
                self.memo_is(o3, K_NFREEL, h0, aux, zero, None);
                self.memo_is(o4, K_SUB, h0, hyps, zero, None);
            }
            R_BETA => {
                let (ll, res, cod) = self.eq_parts(concl);
                let nl = self.node(ll, &[T_APP]);
                self.eq(nl.c(), cod);
                let nab = self.node(nl.a(), &[T_ABS]);
                let nphi = self.node(nab.c(), &[T_TYOP2]);
                self.eq(nphi.a(), H::Const(u64::from(NAME_ARROW)));
                self.eq(nphi.b(), nab.a());
                self.eq(nphi.c(), cod);
                self.memo_is(o1, K_TSUB, nab.b(), nl.b(), zero, Some(res));
            }
            R_ASSUME => {
                self.memo_is(o1, K_MEM, hyps, concl, zero, None);
            }
            R_EQMP => {
                let (h0, c0) = self.premise(k, p0);
                let (h1, c1) = self.premise(k, p1);
                let (l, r, al) = self.eq_parts(c0);
                let na = self.node(al, &[T_TYOP0]);
                self.eq(na.a(), H::Const(u64::from(NAME_BOOL)));
                self.eq(l, c1);
                self.eq(r, concl);
                self.memo_is(o1, K_SUB, h0, hyps, zero, None);
                self.memo_is(o2, K_SUB, h1, hyps, zero, None);
            }
            R_DEDUCT => {
                let (h0, c0) = self.premise(k, p0);
                let (h1, c1) = self.premise(k, p1);
                let (t, u, be) = self.eq_parts(concl);
                self.eq(t, c0);
                self.eq(u, c1);
                let nb = self.node(be, &[T_TYOP0]);
                self.eq(nb.a(), H::Const(u64::from(NAME_BOOL)));
                self.memo_is(o1, K_SUB, h0, hyps, Cut::Plus1(c1), None);
                self.memo_is(o2, K_SUB, h1, hyps, Cut::Plus1(c0), None);
            }
            R_SUBST | R_INST => {
                let (h0, c0) = self.premise(k, p0);
                let (kind, mode) = if rule == R_SUBST { (K_FSUB, 0) } else { (K_TMINST, 1) };
                self.memo_is(o1, kind, c0, aux, zero, Some(concl));
                self.memo_is(o2, K_MAPSUB, h0, aux, Cut::Eq(H::Const(mode)), Some(hyps));
            }
            R_AXIOM => {
                let i = self.tp(s.map(|s| s.aux));
                self.eq(aux, H::Const(u64::from(i)));
                match axioms.get(i as usize).copied() {
                    Some((ah, ac)) => {
                        self.eq(ac, concl);
                        self.memo_is(o1, K_SUB, ah, hyps, zero, None);
                    }
                    None => self.ok = false,
                }
            }
            _ => {}
        }
        e
    }

    // --------------------------------------------------------------------------------------------
    // Public terms and distinctness
    // --------------------------------------------------------------------------------------------

    /// Each public row is the arena row at a private handle; returns the handles.
    fn embed(&mut self, terms: &PubArena, handles: Option<&HashMapU32>) -> Vec<H> {
        let inv: Option<Vec<u32>> = handles.map(|m| {
            let mut v = vec![0; terms.rows.len()];
            for (&h, &i) in m {
                v[i as usize] = h;
            }
            v
        });
        let mut hs: Vec<H> = Vec::new();
        for (i, r) in terms.rows.iter().enumerate() {
            let hc = self.input(inv.as_ref().map(|v| u64::from(v[i])));
            let n = self.node(H::Cell(hc), &[r.tag]);
            let field = |c: &mut Self, got: H, f: PubField| match f {
                PubField::Lit(x) => c.eq(got, H::Const(u64::from(x))),
                PubField::Row(x) => match hs.get(x as usize) {
                    Some(&hx) => c.eq(got, hx),
                    None => c.ok = false,
                },
            };
            field(self, n.a(), r.a);
            field(self, n.b(), r.b);
            field(self, n.c(), r.c);
            self.push(
                WordLin::shifted(n.w0, ShiftOp::Srl(8)).xor_with(&WordLin::from_const(u64::from(r.rng))),
                WordLin::from_const(0xffff),
                WordLin::zero(),
            );
            hs.push(H::Cell(hc));
        }
        hs
    }

    /// Arena rows with one tag are pairwise distinct (rows of different tags differ in the tag).
    fn distinct(&mut self, rows: &[(u8, usize, usize)]) {
        for i in 0..rows.len() {
            for i2 in i + 1..rows.len() {
                if rows[i].0 != rows[i2].0 {
                    continue;
                }
                let z0 = WordLin::word(rows[i].1).xor_with(&WordLin::word(rows[i2].1));
                let z1 = WordLin::word(rows[i].2).xor_with(&WordLin::word(rows[i2].2));
                let t = self.and_cell(z0.clone(), z1.clone());
                self.nonzero(z0.xor_with(&z1).xor_with(&WordLin::word(t)));
            }
        }
    }
}

/// The built circuit: constraints, cell values, lookups, wiring and the tape.
struct Built {
    sys: WordSystem,
    cons: Vec<(WordLin, WordLin, WordLin)>,
    vals: Vec<u64>,
    queries: Vec<Query>,
    tables: [Vec<u64>; 3],
    log_k: [usize; 3],
    own: Vec<(usize, usize, usize)>,
    fixed: Vec<(usize, usize, u64)>,
    tape: Vec<u32>,
    lookups: [usize; 3],
    ok: bool,
}

/// Build the circuit for `st` (verifier: `wit = None`, tape replayed) or for a DAG (prover:
/// the tape is recorded into the returned value).
fn build(st: &Statement, wit: Option<(&Dag, &HashMapU32)>) -> Built {
    let tape = if wit.is_some() { Vec::new() } else { st.tape.clone() };
    let sizes = [st.n_nodes as usize, st.n_memo as usize, st.n_steps as usize];
    let mut c = Ckt::new(wit.map(|w| w.0), tape, sizes);
    let (nn, ns) = (st.tb.names.len() as u64, st.tb.strs.len() as u64);
    let hs = c.embed(&st.terms, wit.map(|w| w.1));
    let axioms: Vec<(H, H)> = st
        .axioms
        .iter()
        .map(|&(h, cc)| match (hs.get(h as usize), hs.get(cc as usize)) {
            (Some(&a), Some(&b)) => (a, b),
            _ => (H::Const(0), H::Const(0)),
        })
        .collect();
    c.need(st.axioms.iter().all(|&(h, cc)| (h as usize) < hs.len() && (cc as usize) < hs.len()));
    let mut rows = Vec::new();
    for h in 0..st.n_nodes {
        let before = c.own.len();
        c.arena_row(h, nn, ns);
        rows.push((c.own[before].2, c.own[before + 1].2));
    }
    let (tys, fvs) = c.envs(&st.ty_env_lens, &st.fv_env_lens, ns);
    for j in 0..st.n_memo {
        c.memo_row(j, &tys, &fvs);
    }
    let mut step_words = Vec::new();
    for k in 0..st.n_steps {
        step_words.push(c.step_row(k, &axioms));
    }
    match (step_words.get(st.target_step as usize), hs.get(st.target_hyps as usize), hs.get(st.target_concl as usize)) {
        (Some(&e), Some(&th), Some(&tc)) => {
            c.eq(H::Lo(e), th);
            c.eq(H::Hi(e), tc);
        }
        _ => c.ok = false,
    }
    let triples: Vec<(u8, usize, usize)> = rows.iter().zip(&c.row_tags).map(|(&(a, b), &t)| (t, a, b)).collect();
    c.distinct(&triples);
    let mut sys = WordSystem::new(c.vals.len().max(1));
    for (a, b, cc) in &c.cons {
        sys.push_lin(a, b, cc);
    }
    let ok = c.ok && (wit.is_some() || c.pos == c.tape.len());
    Built {
        sys,
        cons: c.cons,
        vals: c.vals,
        queries: c.queries,
        tables: c.tables,
        log_k: c.log_k,
        own: c.own,
        fixed: c.fixed,
        tape: c.tape,
        lookups: c.lookups,
        ok,
    }
}


// ------------------------------------------------------------------------------------------------
// Prover and verifier
// ------------------------------------------------------------------------------------------------

/// The proof: one opening and one proof per coprocessor.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZkHolProof {
    pub opening: ZkOpening,
    pub ckt: WordAndZkProof,
    pub nodes: SelfShoutZkProof,
    pub memo: SelfShoutZkProof,
    pub steps: SelfShoutZkProof,
    pub wiring: WiringZkProof,
}

impl ZkHolProof {
    pub fn byte_len(&self) -> usize {
        self.opening.byte_len()
            + self.ckt.byte_len()
            + self.nodes.byte_len()
            + self.memo.byte_len()
            + self.steps.byte_len()
            + self.wiring.byte_len()
    }
}

/// Sizes of one proof.
#[derive(Clone, Debug, Default)]
pub struct ZkHolStats {
    pub arena_rows: usize,
    pub memo_rows: usize,
    pub steps: usize,
    pub word_and_rows: usize,
    pub words: usize,
    /// Lookups into the node, memo and step tables (a node lookup reads two entries, a memo
    /// lookup three).
    pub lookups: [usize; 3],
    pub table_log_k: [usize; 3],
    pub tape_len: usize,
    pub proof_bytes: usize,
}

const TABS: [(&str, &str); 3] = [("nodes_t", "nodes_q"), ("memo_t", "memo_q"), ("steps_t", "steps_q")];

fn log_n(count: usize) -> usize {
    let mut k = 1;
    while (1usize << k) < count {
        k += 1;
    }
    k
}

struct Plan<'s> {
    layout: Layout,
    ckt: WordAndZkCo<'s>,
    shouts: Vec<SelfShoutZkCo>,
    wiring: Wiring,
    per_tab: [Vec<usize>; 3],
    log_n: [usize; 3],
}

fn plan(b: &Built) -> Result<Plan<'_>, ZkHolError> {
    let mut per_tab: [Vec<usize>; 3] = [Vec::new(), Vec::new(), Vec::new()];
    for (i, q) in b.queries.iter().enumerate() {
        per_tab[q.tab].push(i);
    }
    let ln = [log_n(per_tab[0].len()), log_n(per_tab[1].len()), log_n(per_tab[2].len())];
    let mut segs: Vec<(&str, usize)> = vec![("ckt", b.sys.segment_vars())];
    for t in 0..3 {
        segs.push((TABS[t].0, SelfShoutZkCo::arena_vars(b.log_k[t], 6)));
        segs.push((TABS[t].1, SelfShoutZkCo::query_vars(b.log_k[t], ln[t], 6, ShoutDigitBase::Base4)));
    }
    let layout = Layout::new(&segs).map_err(|e| ZkHolError::Layout(format!("{e:?}")))?;
    let ckt = WordAndZkCo::new(&layout, "ckt", &b.sys).map_err(|e| ZkHolError::Layout(format!("{e:?}")))?;
    let mut shouts = Vec::new();
    for t in 0..3 {
        shouts.push(
            SelfShoutZkCo::new(&layout, TABS[t].0, TABS[t].1, b.log_k[t], ln[t], 6, ShoutDigitBase::Base4)
                .map_err(|e| ZkHolError::Layout(format!("{e:?}")))?,
        );
    }
    let mut w = Wiring::default();
    for &(t, entry, word) in &b.own {
        w.equal_run(ckt.bit_position(&layout, word, 0), shouts[t].arena_bit_position(&layout, entry, 0), 64);
    }
    for &(t, entry, v) in &b.fixed {
        w.fix_word(shouts[t].arena_bit_position(&layout, entry, 0), v, 64);
    }
    for t in 0..3 {
        for (i, &qi) in per_tab[t].iter().enumerate() {
            let q = &b.queries[qi];
            for bit in 0..b.log_k[t] {
                let pos = shouts[t].addr_bit_position(&layout, i, bit);
                if bit < q.shift {
                    w.fix(pos, (q.low >> bit) & 1 == 1);
                } else {
                    let hb = bit - q.shift;
                    match q.src {
                        Ok((word, off)) => w.equal(ckt.bit_position(&layout, word, off + hb), pos),
                        Err(c) => w.fix(pos, (c >> hb) & 1 == 1),
                    }
                }
            }
            w.equal_run(ckt.bit_position(&layout, q.val, 0), shouts[t].val_bit_position(&layout, i, 0), 64);
        }
    }
    Ok(Plan { layout, ckt, shouts, wiring: w, per_tab, log_n: ln })
}

fn shapes(p: &Plan<'_>, wz: &WiringZk<'_>) -> Vec<Vec<Vec<usize>>> {
    let mut v = vec![p.ckt.mask_degrees(&p.layout)];
    for s in &p.shouts {
        v.push(s.mask_degrees(&p.layout));
    }
    v.push(ZkCoProver::mask_degrees(wz, &p.layout));
    v
}

/// The public statement for exporting step `target` of `d`, and the arena handle of each
/// public row.
pub fn statement_for(d: &Dag, target: u32) -> (Statement, HashMapU32) {
    let s = d.steps[target as usize];
    let mut roots: Vec<u32> = Vec::new();
    for &(h, c) in &d.axs {
        roots.push(h);
        roots.push(c);
    }
    roots.push(s.hyps);
    roots.push(s.concl);
    let (terms, map) = public_terms(&d.w, &roots);
    let st = Statement {
        tb: d.w.tb.clone(),
        axioms: d.axs.iter().map(|&(h, c)| (map[&h], map[&c])).collect(),
        target_step: target,
        target_hyps: map[&s.hyps],
        target_concl: map[&s.concl],
        terms,
        n_nodes: d.w.ar.len() as u32,
        n_memo: d.w.memo.len() as u32,
        n_steps: d.steps.len() as u32,
        ty_env_lens: d.w.ty_envs.iter().map(|e| e.len() as u32).collect(),
        fv_env_lens: d.w.fv_envs.iter().map(|e| e.len() as u32).collect(),
        tape: Vec::new(),
    };
    let map = map.into_iter().map(|(h, i)| (h, i)).collect();
    (st, map)
}

/// Prove that step `target` of `d` is derivable, in zero knowledge of the DAG.
pub fn prove(d: &Dag, target: u32, seed: [u8; 32]) -> Result<(Statement, ZkHolProof, ZkHolStats), ZkHolError> {
    check_dag(d).map_err(ZkHolError::Check)?;
    prove_inner(d, target, seed, false)
}

fn prove_inner(
    d: &Dag,
    target: u32,
    seed: [u8; 32],
    force: bool,
) -> Result<(Statement, ZkHolProof, ZkHolStats), ZkHolError> {
    let (mut st, map) = statement_for(d, target);
    let b = build(&st, Some((d, &map)));
    st.tape = b.tape.clone();
    if !force {
        if !b.ok {
            return Err(ZkHolError::Statement("the witness does not follow its tape"));
        }
        if let Some(r) = b.first_failing() {
            return Err(ZkHolError::Constraint(r));
        }
    }
    let p = plan(&b)?;
    let wz = WiringZk(&p.wiring);
    let mut rng = XofRng::from_seed(seed);
    let mut data = vec![0u64; p.layout.words()];
    p.ckt.fill(&p.layout, &b.vals, &mut data, &mut rng);
    for t in 0..3 {
        p.shouts[t].fill_arena(&p.layout, &b.tables[t], &mut data, &mut rng);
        let mut qs: Vec<(usize, u64)> = p.per_tab[t]
            .iter()
            .map(|&qi| {
                let q = &b.queries[qi];
                (((b.vals_handle(q)) << q.shift | q.low as usize), b.vals[q.val])
            })
            .collect();
        qs.resize(1 << p.log_n[t], (0, b.tables[t][0]));
        p.shouts[t].fill_queries(&p.layout, &qs, &mut data, &mut rng);
    }
    let digest = st.digest();
    let sh = shapes(&p, &wz);
    let mut tr = BinTranscript::new(PROTOCOL);
    let e = |x: String| ZkHolError::Prove(x);
    let mut sp = ZkSlabProver::commit_with_profile(
        p.layout.clone(),
        &data,
        &sh,
        &digest,
        BinZkProfile::Everyday80,
        &mut rng,
        &mut tr,
    )
    .map_err(|x| e(format!("{x:?}")))?;
    let ckt = sp.run(&p.ckt, &mut rng, &mut tr).map_err(|x| e(format!("ckt {x:?}")))?;
    let nodes = sp.run(&p.shouts[0], &mut rng, &mut tr).map_err(|x| e(format!("nodes {x:?}")))?;
    let memo = sp.run(&p.shouts[1], &mut rng, &mut tr).map_err(|x| e(format!("memo {x:?}")))?;
    let steps = sp.run(&p.shouts[2], &mut rng, &mut tr).map_err(|x| e(format!("steps {x:?}")))?;
    let wiring = sp.run(&wz, &mut rng, &mut tr).map_err(|x| e(format!("wiring {x:?}")))?;
    let opening = sp.open(&mut tr).map_err(|x| e(format!("{x:?}")))?;
    let proof = ZkHolProof { opening, ckt, nodes, memo, steps, wiring };
    let stats = ZkHolStats {
        arena_rows: d.w.ar.len(),
        memo_rows: d.w.memo.len(),
        steps: d.steps.len(),
        word_and_rows: b.cons.len(),
        words: b.vals.len(),
        lookups: b.lookups,
        table_log_k: b.log_k,
        tape_len: st.tape.len(),
        proof_bytes: proof.byte_len(),
    };
    Ok((st, proof, stats))
}

impl Built {
    /// The first row `a & b = c` the cell values violate.
    fn first_failing(&self) -> Option<usize> {
        self.cons.iter().position(|(a, b, c)| a.eval(&self.vals) & b.eval(&self.vals) != c.eval(&self.vals))
    }

    /// The handle value a query reads.
    fn vals_handle(&self, q: &Query) -> usize {
        match q.src {
            Ok((w, off)) => ((self.vals[w] >> off) & MASK32) as usize,
            Err(c) => c as usize,
        }
    }
}

/// Verify a proof against its public statement.
pub fn verify(st: &Statement, proof: &ZkHolProof) -> Result<(), ZkHolError> {
    if !st.tables_ok() {
        return Err(ZkHolError::Statement("tables"));
    }
    let b = build(st, None);
    if !b.ok {
        return Err(ZkHolError::Statement("the tape does not replay"));
    }
    let p = plan(&b)?;
    let wz = WiringZk(&p.wiring);
    let digest = st.digest();
    let sh = shapes(&p, &wz);
    let mut tr = BinTranscript::new(PROTOCOL);
    let e = |x: String| ZkHolError::Verify(x);
    let mut sv = ZkSlabVerifier::new_with_profile(
        p.layout.clone(),
        &sh,
        &proof.opening,
        &digest,
        BinZkProfile::Everyday80,
        &mut tr,
    )
    .map_err(|x| e(format!("{x:?}")))?;
    sv.run(&p.ckt, &proof.ckt, &mut tr).map_err(|x| e(format!("ckt {x:?}")))?;
    sv.run(&p.shouts[0], &proof.nodes, &mut tr).map_err(|x| e(format!("nodes {x:?}")))?;
    sv.run(&p.shouts[1], &proof.memo, &mut tr).map_err(|x| e(format!("memo {x:?}")))?;
    sv.run(&p.shouts[2], &proof.steps, &mut tr).map_err(|x| e(format!("steps {x:?}")))?;
    sv.run(&wz, &proof.wiring, &mut tr).map_err(|x| e(format!("wiring {x:?}")))?;
    sv.finish(&proof.opening, &mut tr).map_err(|x| e(format!("{x:?}")))
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::Instant;

    #[test]
    fn zkhol_zk_prove_verify_and_tamper() {
        let (d, last) = sample_dag();
        let t0 = Instant::now();
        let (st, proof, stats) = prove(&d, last, [7; 32]).unwrap();
        let prove_ms = t0.elapsed().as_millis();
        let t1 = Instant::now();
        verify(&st, &proof).unwrap();
        let verify_ms = t1.elapsed().as_millis();
        eprintln!(
            "zkhol: arena rows {} memo rows {} steps {} | WordAnd rows {} words {} | lookups node {} memo {} step {} | \
             table log_k {:?} | tape {} | proof {} B ({:.1} KiB) | prove {} ms verify {} ms",
            stats.arena_rows,
            stats.memo_rows,
            stats.steps,
            stats.word_and_rows,
            stats.words,
            stats.lookups[0],
            stats.lookups[1],
            stats.lookups[2],
            stats.table_log_k,
            stats.tape_len,
            stats.proof_bytes,
            stats.proof_bytes as f64 / 1024.0,
            prove_ms,
            verify_ms
        );

        // One flipped bit of the opening, at several positions: each is refused by the decoder or
        // by the verifier.
        let bytes = proof.opening.to_bytes();
        let (mut decoded_bad, mut verify_bad) = (0, 0);
        for pos in [bytes.len() / 3, bytes.len() / 2, (2 * bytes.len()) / 3, bytes.len() - 1] {
            let mut b2 = bytes.clone();
            b2[pos] ^= 1;
            match ZkOpening::from_bytes(&b2) {
                None => decoded_bad += 1,
                Some(op) => {
                    let mut bad = proof.clone();
                    bad.opening = op;
                    assert!(verify(&st, &bad).is_err(), "a flipped opening bit at {pos} is rejected");
                    verify_bad += 1;
                }
            }
        }
        eprintln!("zkhol: flipped opening bits: {decoded_bad} refused by the decoder, {verify_bad} by the verifier");

        // One flipped bit inside the word-AND proof.
        let mut bad = proof.clone();
        bad.ckt = flip_ckt(&proof.ckt);
        assert!(verify(&st, &bad).is_err(), "a flipped word-AND proof bit is rejected");

        // A different public target.
        let mut st2 = st.clone();
        st2.target_concl = st2.axioms[0].1;
        assert!(verify(&st2, &proof).is_err(), "another target is rejected");

        // One flipped bit of the public tape.
        let mut st3 = st.clone();
        let i = st3.tape.len() / 2;
        st3.tape[i] ^= 1;
        assert!(verify(&st3, &proof).is_err(), "a flipped tape bit is rejected");

        // A DAG with one flipped bit in a memo result: the circuit has a failing row, and a proof
        // forced through anyway does not verify.
        let mut bad = d.clone();
        let j = bad.w.memo.iter().position(|m| m.kind == K_TSUB && m.dst != m.src).unwrap();
        bad.w.memo[j].dst ^= 1;
        assert!(check_dag(&bad).is_err());
        let (stb, _) = statement_for(&bad, last);
        let (map_st, map) = (stb, statement_for(&bad, last).1);
        let built = build(&map_st, Some((&bad, &map)));
        assert!(!built.ok || built.first_failing().is_some(), "the circuit catches it");
        match prove_inner(&bad, last, [9; 32], true) {
            Ok((stf, pf, _)) => {
                assert!(verify(&stf, &pf).is_err(), "a forced proof of a bad DAG is rejected");
                eprintln!("zkhol: forced proof of the bad DAG produced and rejected by the verifier");
            }
            Err(e) => eprintln!("zkhol: forced proof of the bad DAG refused by the prover: {e:?}"),
        }
    }

    /// The word-AND proof with one bit of its final segment evaluation flipped.
    fn flip_ckt(p: &WordAndZkProof) -> WordAndZkProof {
        let mut q = p.clone();
        q.seg_val ^= dsig_binfield::BinExt::ONE;
        q
    }
}
