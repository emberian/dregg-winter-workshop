//! The HOL proof-DAG checker as a zero-knowledge `ZkSlab` proof of a Lean-authored circuit.
//!
//! **Circuit.** `PanZk.ZkHol.Slab.zkHolSlabCircuit` (Lean) maps a public *shape* — the name and
//! string tables, the public axioms and target sequent as a small public term arena, the table
//! capacities and a structured tape of tags, memo kinds, branches and rules — to a `SlabCircuit`.
//! `zkHolSlabCircuit_sat_implies_deriv` proves that every word trace satisfying it derives the
//! public target from the public axioms in the HOL proof system (`PanZk.HolMeta.Deriv`). The
//! circuit's `SLBC` v1 bytes are emitted by Lean from the shape's `ZHSH` v1 bytes and checked in
//! (`artifacts/zkhol_default.{zhsh,slbc}`, pinned by SHA-256); [`dsig_slab::slab_circuit`] proves
//! and verifies them. This file builds no constraint.
//!
//! **This file** is the untrusted prover side: [`shape_for`] computes the public shape of a DAG,
//! and [`fill_zkhol_slab_witness`] writes the DAG into the primary word regions of the circuit's
//! layout (arena, memo and step tables, the sorted arena, pointers, environments, public-row
//! handles). Every other word (lookup results, masks, carries) is completed by unique propagation
//! over the circuit's own rows and reads ([`solve`]). A wrong witness only fails to satisfy the
//! circuit; soundness rests on the Lean theorem and the interpreter.
//!
//! **What is public:** the shape. Hidden: every handle and pointer, every name and type a row
//! refers to, every memo result, and so every intermediate term of the proof.

use crate::zkhol::*;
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
const CONTEXT: &[u8] = b"panzk-zkhol/slab-v1";
/// The profile of [`ZkHolCircuit::prove`] and [`ZkHolCircuit::verify`].
const PROFILE: BinZkProfile = BinZkProfile::Standard128;
const PCS_MODE: ZkPcsMode = ZkPcsMode::Ligero;

/// `ZHSH` v1 bytes of the shape of [`sample_dag`], exporting its last step.
pub const DEFAULT_SHAPE: &[u8] = include_bytes!("../artifacts/zkhol_default.zhsh");
/// `SLBC` v1 bytes Lean emits for [`DEFAULT_SHAPE`].
pub const DEFAULT_SLBC: &[u8] = include_bytes!("../artifacts/zkhol_default.slbc");
/// SHA-256 of [`DEFAULT_SHAPE`].
pub const DEFAULT_SHAPE_SHA256: &str = "38187c51ecfdf4a0817072dd7fb86c13ab019dcacf034c72adfb3228df9fed40";
/// SHA-256 of [`DEFAULT_SLBC`].
pub const DEFAULT_SLBC_SHA256: &str = "6c6c281721b883488a934b2eb9fdfbcf100e3ddcf745c32e6cc61d3131ef87c0";

#[derive(Debug)]
pub enum ZkHolError {
    /// The DAG does not check.
    Check(String),
    /// The pinned artifacts do not match their hashes, or the DAG's shape is not the circuit's.
    Artifact(&'static str),
    /// The witness could not be completed or does not satisfy the circuit.
    Witness(String),
    Circuit(SlabCircuitError),
    Slbz(SlabCircuitSlbzError),
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

// ------------------------------------------------------------------------------------------------
// The public shape (`PanZk.ZkHol.Slab.ZkHolShape`)
// ------------------------------------------------------------------------------------------------

/// A field of a public row: a literal (name or string handle, de Bruijn index) or an earlier
/// public row.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PubField {
    Lit(u32),
    Row(u32),
}

/// A public arena row: the fields of a [`Node`], with child handles replaced by indices of
/// earlier public rows.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PubRow {
    pub tag: u8,
    pub a: PubField,
    pub b: PubField,
    pub c: PubField,
}

/// Public tape of one memo row (`PanZk.ZkHol.Slab.MemoT`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub struct MemoTape {
    pub kind: u32,
    pub stag: u32,
    pub br: u32,
    pub env: u32,
    pub found: u32,
}

/// The public statement and the shape of the circuit (`PanZk.ZkHol.Slab.ZkHolShape`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Shape {
    pub tb: Tables,
    pub arena_log_k: u32,
    pub memo_log_k: u32,
    pub step_log_k: u32,
    /// `(tag, branch)` of each arena row.
    pub rows: Vec<(u32, u32)>,
    pub memo: Vec<MemoTape>,
    /// `(rule, axiom index)` of each step.
    pub steps: Vec<(u32, u32)>,
    pub ty_env_lens: Vec<u32>,
    pub fv_env_lens: Vec<u32>,
    pub pub_rows: Vec<PubRow>,
    /// Each axiom as `(hypothesis list, conclusion)` public rows.
    pub axioms: Vec<(u32, u32)>,
    /// `(step, hypothesis list, conclusion)`.
    pub target: (u32, u32, u32),
}

fn put_u32(out: &mut Vec<u8>, x: u32) {
    out.extend_from_slice(&x.to_le_bytes());
}

fn put_str(out: &mut Vec<u8>, s: &str) {
    put_u32(out, s.len() as u32);
    out.extend_from_slice(s.as_bytes());
}

impl Shape {
    /// `ZHSH` v1 bytes, read by `PanZk.ZkHol.Slab.decodeShape`.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut o = Vec::new();
        o.extend_from_slice(b"ZHSH");
        put_u32(&mut o, 1);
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
        for x in [self.arena_log_k, self.memo_log_k, self.step_log_k] {
            put_u32(&mut o, x);
        }
        put_u32(&mut o, self.rows.len() as u32);
        for &(t, br) in &self.rows {
            put_u32(&mut o, t);
            put_u32(&mut o, br);
        }
        put_u32(&mut o, self.memo.len() as u32);
        for m in &self.memo {
            for x in [m.kind, m.stag, m.br, m.env, m.found] {
                put_u32(&mut o, x);
            }
        }
        put_u32(&mut o, self.steps.len() as u32);
        for &(r, ax) in &self.steps {
            put_u32(&mut o, r);
            put_u32(&mut o, ax);
        }
        for lens in [&self.ty_env_lens, &self.fv_env_lens] {
            put_u32(&mut o, lens.len() as u32);
            for &l in lens.iter() {
                put_u32(&mut o, l);
            }
        }
        put_u32(&mut o, self.pub_rows.len() as u32);
        for r in &self.pub_rows {
            put_u32(&mut o, u32::from(r.tag));
            for f in [r.a, r.b, r.c] {
                let (k, v) = match f {
                    PubField::Lit(x) => (0, x),
                    PubField::Row(x) => (1, x),
                };
                put_u32(&mut o, k);
                put_u32(&mut o, v);
            }
        }
        put_u32(&mut o, self.axioms.len() as u32);
        for &(h, c) in &self.axioms {
            put_u32(&mut o, h);
            put_u32(&mut o, c);
        }
        for x in [self.target.0, self.target.1, self.target.2] {
            put_u32(&mut o, x);
        }
        o
    }
}

type HashMapU32 = std::collections::HashMap<u32, u32>;

/// Copy the arena rows reachable from `roots` into public rows; returns them and the public
/// index of each copied arena handle.
fn public_terms(w: &Witness, roots: &[u32]) -> (Vec<PubRow>, HashMapU32) {
    fn go(w: &Witness, h: u32, map: &mut HashMapU32, rows: &mut Vec<PubRow>) -> u32 {
        if let Some(&i) = map.get(&h) {
            return i;
        }
        let n = w.ar[h as usize];
        let mut kid = |x: u32| PubField::Row(go(w, x, map, rows));
        let (a, b, c) = match n.view() {
            View::TyVar(s) => (PubField::Lit(s), PubField::Lit(0), PubField::Lit(0)),
            View::TyOp0(nm) => (PubField::Lit(nm), PubField::Lit(0), PubField::Lit(0)),
            View::TyOp1(nm, x) => (PubField::Lit(nm), kid(x), PubField::Lit(0)),
            View::TyOp2(nm, x, y) => {
                let bx = kid(x);
                (PubField::Lit(nm), bx, kid(y))
            }
            View::Const(nm, ty) | View::Fvar(nm, ty) => (PubField::Lit(nm), kid(ty), PubField::Lit(0)),
            View::Bvar(i, ty) => (PubField::Lit(i), kid(ty), PubField::Lit(0)),
            View::App(f, x, ty) | View::Abs(f, x, ty) => {
                let fa = kid(f);
                let xb = kid(x);
                (fa, xb, kid(ty))
            }
            View::HNil => (PubField::Lit(0), PubField::Lit(0), PubField::Lit(0)),
            View::HCons(hd, tl) => {
                let ha = kid(hd);
                (ha, kid(tl), PubField::Lit(0))
            }
            View::Bad => panic!("public term reaches a bad row"),
        };
        let i = rows.len() as u32;
        rows.push(PubRow { tag: n.tag, a, b, c });
        map.insert(h, i);
        i
    }
    let (mut map, mut rows) = (HashMapU32::new(), Vec::new());
    for &r in roots {
        go(w, r, &mut map, &mut rows);
    }
    (rows, map)
}

/// The least `k ≥ 1` with `2^k ≥ n`.
fn log_k(n: usize) -> u32 {
    let mut k = 1;
    while (1usize << k) < n {
        k += 1;
    }
    k
}

/// The memo tape entry of row `m`: which branch of `memoOk` it takes.
fn memo_tape(w: &Witness, m: &MRow) -> MemoTape {
    let src = w.view_at(m.src);
    let stag = w.ar.get(m.src as usize).map_or(255, |n| u32::from(n.tag));
    let rng_le = w.rng_at(m.src) <= m.cut;
    let (mut br, mut env, mut found) = (0, 0, 0);
    match m.kind {
        K_TSUB => {
            br = match src {
                _ if rng_le => 0,
                View::Bvar(i, _) if i == m.cut => 1,
                View::Bvar(i, _) if m.cut < i => 2,
                View::Bvar(..) => 3,
                _ => 4,
            }
        }
        K_CLOSE => br = u32::from(matches!(src, View::Fvar(..)) && src == w.view_at(m.env)),
        K_BVOK => {
            br = match src {
                _ if rng_le => 0,
                View::Bvar(i, _) if i != m.cut => 1,
                View::Bvar(..) => 2,
                _ => 3,
            }
        }
        K_TYINST => {
            if let View::TyVar(s) = src {
                env = m.env;
                let e = w.ty_envs.get(m.env as usize).map_or(&[][..], |v| &v[..]);
                found = e.iter().position(|p| p.0 == s).map_or(0, |i| i as u32 + 1);
            }
        }
        K_FSUB => {
            if let View::Fvar(..) = src {
                env = m.env;
                let e = w.fv_envs.get(m.env as usize).map_or(&[][..], |v| &v[..]);
                found = e.iter().position(|p| w.view_at(p.0) == src).map_or(0, |i| i as u32 + 1);
            }
        }
        K_MEM => {
            if let View::HCons(hd, _) = src {
                br = u32::from(m.env != hd);
            }
        }
        K_SUB => {
            if let View::HCons(hd, _) = src {
                br = u32::from(!(m.cut != 0 && hd == m.cut - 1));
            }
        }
        K_MAPSUB => br = u32::from(m.cut != 0),
        _ => {}
    }
    MemoTape { kind: u32::from(m.kind), stag, br, env, found }
}

/// The public shape for exporting step `target` of `d`, and the public row of each copied arena
/// handle.
pub fn shape_for(d: &Dag, target: u32) -> (Shape, HashMapU32) {
    let w = &d.w;
    let s = d.steps[target as usize];
    let mut roots: Vec<u32> = Vec::new();
    for &(h, c) in &d.axs {
        roots.push(h);
        roots.push(c);
    }
    roots.push(s.hyps);
    roots.push(s.concl);
    let (pub_rows, map) = public_terms(w, &roots);
    let rows = w
        .ar
        .iter()
        .map(|n| {
            let br = match n.view() {
                View::App(f, x, _) => u32::from(w.rng_at(f) < w.rng_at(x)),
                View::Abs(_, body, _) => u32::from(w.rng_at(body) != 0),
                _ => 0,
            };
            (u32::from(n.tag), br)
        })
        .collect();
    let shape = Shape {
        tb: w.tb.clone(),
        arena_log_k: log_k(w.ar.len()),
        memo_log_k: log_k(w.memo.len()),
        step_log_k: log_k(d.steps.len()),
        rows,
        memo: w.memo.iter().map(|m| memo_tape(w, m)).collect(),
        steps: d.steps.iter().map(|s| (u32::from(s.rule), if s.rule == R_AXIOM { s.aux } else { 0 })).collect(),
        ty_env_lens: w.ty_envs.iter().map(|e| e.len() as u32).collect(),
        fv_env_lens: w.fv_envs.iter().map(|e| e.len() as u32).collect(),
        pub_rows,
        axioms: d.axs.iter().map(|&(h, c)| (map[&h], map[&c])).collect(),
        target: (target, map[&s.hyps], map[&s.concl]),
    };
    (shape, map)
}

// ------------------------------------------------------------------------------------------------
// The word layout (`PanZk.ZkHol.Slab.oNode` …) and the primary words
// ------------------------------------------------------------------------------------------------

/// Offsets of the primary word regions, as `PanZk.ZkHol.Slab` lays them out.
struct Layout {
    nk: usize,
    mk: usize,
    sk: usize,
    o_memo: usize,
    o_step: usize,
    o_sort: usize,
    o_arx: usize,
    o_stx: usize,
    o_env: usize,
    o_emb: usize,
    o_blk: usize,
}

impl Layout {
    fn of(sh: &Shape) -> Self {
        let (nk, mk, sk) = (1usize << sh.arena_log_k, 1usize << sh.memo_log_k, 1usize << sh.step_log_k);
        let n_env: usize = sh.ty_env_lens.iter().chain(&sh.fv_env_lens).map(|&l| l as usize).sum();
        let o_memo = 2 * nk;
        let o_step = o_memo + 4 * mk;
        let o_sort = o_step + sk;
        let o_arx = o_sort + 4 * nk;
        let o_stx = o_arx + sh.rows.len();
        let o_env = o_stx + 4 * sh.steps.len();
        let o_emb = o_env + n_env;
        let o_blk = o_emb + sh.pub_rows.len();
        Layout { nk, mk, sk, o_memo, o_step, o_sort, o_arx, o_stx, o_env, o_emb, o_blk }
    }
}

fn pair(lo: u32, hi: u32) -> u64 {
    u64::from(lo) | (u64::from(hi) << 32)
}

/// The word trace of `d` for the circuit of `sh`: the primary regions from the DAG, the rest by
/// [`solve::complete`]. `map` is the public row of each copied arena handle ([`shape_for`]).
pub fn fill_zkhol_slab_witness(
    d: &Dag,
    sh: &Shape,
    map: &HashMapU32,
    slbc: &[u8],
) -> Result<Vec<u64>, ZkHolError> {
    let raw = solve::Raw::parse(slbc).map_err(|e| ZkHolError::Witness(e.to_string()))?;
    let lay = Layout::of(sh);
    let w = &d.w;
    if w.ar.len() > lay.nk || w.memo.len() > lay.mk || d.steps.len() > lay.sk || raw.num_words < lay.o_blk {
        return Err(ZkHolError::Witness("the DAG does not fit the circuit".into()));
    }
    let mut words = vec![0u64; raw.num_words];
    let mut known = vec![false; raw.num_words];
    let mut set = |i: usize, v: u64, words: &mut Vec<u64>| {
        words[i] = v;
        known[i] = true;
    };
    for h in 0..lay.nk {
        let p = w.ar.get(h).map_or([0xff, 0], Node::pack);
        set(2 * h, p[0], &mut words);
        set(2 * h + 1, p[1], &mut words);
    }
    for j in 0..lay.mk {
        let e = match w.memo.get(j) {
            Some(m) => [pair(u32::from(m.kind), m.cut), pair(m.src, m.env), pair(m.dst, m.m1), pair(m.m2, m.m3)],
            None => [0xff, 0, 0, 0],
        };
        for (t, &v) in e.iter().enumerate() {
            set(lay.o_memo + 4 * j + t, v, &mut words);
        }
    }
    for k in 0..lay.sk {
        let v = d.steps.get(k).map_or(0, |s| pair(s.hyps, s.concl));
        set(lay.o_step + k, v, &mut words);
    }
    // The sorted arena: keys `(word0, word1)` strictly increasing, padding keys above every row.
    let mut order: Vec<usize> = (0..w.ar.len()).collect();
    order.sort_by_key(|&h| w.ar[h].pack());
    let mut pos = vec![0u32; w.ar.len()];
    for i in 0..lay.nk {
        let e = match order.get(i) {
            Some(&h) => {
                pos[h] = i as u32;
                let p = w.ar[h].pack();
                [p[0], p[1], h as u64, 0]
            }
            None => [u64::MAX, i as u64, 0, 0],
        };
        for (t, &v) in e.iter().enumerate() {
            set(lay.o_sort + 4 * i + t, v, &mut words);
        }
    }
    for (h, n) in w.ar.iter().enumerate() {
        let binder = match n.view() {
            View::Abs(bty, body, _) => w
                .memo
                .iter()
                .position(|q| q.kind == K_BVOK && q.src == body && q.env == bty && q.cut == 0)
                .map_or(0, |p| p as u32),
            _ => 0,
        };
        set(lay.o_arx + h, pair(binder, pos[h]), &mut words);
    }
    for (k, s) in d.steps.iter().enumerate() {
        let x = lay.o_stx + 4 * k;
        set(x, pair(s.p0, s.p1), &mut words);
        set(x + 1, pair(s.aux, s.o1), &mut words);
        set(x + 2, pair(s.o2, s.o3), &mut words);
        set(x + 3, u64::from(s.o4), &mut words);
    }
    let mut g = lay.o_env;
    for env in w.ty_envs.iter().chain(&w.fv_envs) {
        for &(key, val) in env {
            set(g, pair(key, val), &mut words);
            g += 1;
        }
    }
    let mut handle = vec![0u32; sh.pub_rows.len()];
    for (&h, &i) in map {
        handle[i as usize] = h;
    }
    for (i, &h) in handle.iter().enumerate() {
        set(lay.o_emb + i, u64::from(h), &mut words);
    }
    raw.complete(&mut words, &mut known);
    Ok(words)
}

// ------------------------------------------------------------------------------------------------
// Completing a witness over the circuit's own rows
// ------------------------------------------------------------------------------------------------

/// Generic completion of an `SLBC` v1 word trace: a lookup whose address is known fills its
/// value words, and a row whose only unknown word enters through unshifted or left-shifted terms
/// fixes that word bit by bit when every bit is forced. Words nothing forces stay zero.
pub mod solve {
    /// A linear form: constant and `(word, shift tag, amount)` terms.
    #[derive(Clone, Debug)]
    pub struct Lin {
        pub c: u64,
        pub terms: Vec<(usize, u8, u8)>,
    }

    /// `Dsig.Compiler.SlabCircuit.SlabShiftOp.eval`.
    fn shift(tag: u8, s: u8, x: u64) -> u64 {
        let s32 = |f: fn(u32, u32) -> u32, s: u32| {
            let (lo, hi) = (x as u32, (x >> 32) as u32);
            u64::from(f(lo, s)) | (u64::from(f(hi, s)) << 32)
        };
        let s = u32::from(s);
        match tag {
            0 => x,
            1 => x.checked_shl(s).unwrap_or(0),
            2 => x.checked_shr(s).unwrap_or(0),
            3 => ((x as i64) >> s.min(63)) as u64,
            4 => s32(|v, r| v.rotate_right(r), s % 32),
            5 => x.rotate_right(s % 64),
            6 => {
                if s >= 32 {
                    0
                } else {
                    s32(|v, r| v << r, s)
                }
            }
            _ => {
                if s >= 32 {
                    0
                } else {
                    s32(|v, r| v >> r, s)
                }
            }
        }
    }

    impl Lin {
        pub fn eval(&self, w: &[u64]) -> u64 {
            self.terms.iter().fold(self.c, |acc, &(i, t, s)| acc ^ shift(t, s, w[i]))
        }
        fn single(&self) -> Option<usize> {
            match self.terms[..] {
                [(i, 0, _)] if self.c == 0 => Some(i),
                _ => None,
            }
        }
    }

    pub enum Source {
        Public(Vec<u64>),
        Slice(usize),
    }

    pub struct Table {
        pub addr_bits: usize,
        pub tuple: usize,
        pub source: Source,
    }

    pub struct Raw {
        pub num_words: usize,
        pub ands: Vec<[Lin; 3]>,
        pub tables: Vec<Table>,
        pub reads: Vec<(usize, Lin, Vec<Lin>)>,
    }

    struct Rd<'a> {
        b: &'a [u8],
        p: usize,
    }

    impl Rd<'_> {
        fn u8(&mut self) -> Result<u8, &'static str> {
            let v = *self.b.get(self.p).ok_or("slbc: truncated")?;
            self.p += 1;
            Ok(v)
        }
        fn u32(&mut self) -> Result<usize, &'static str> {
            let s = self.b.get(self.p..self.p + 4).ok_or("slbc: truncated")?;
            self.p += 4;
            Ok(u32::from_le_bytes([s[0], s[1], s[2], s[3]]) as usize)
        }
        fn u64(&mut self) -> Result<u64, &'static str> {
            let lo = self.u32()? as u64;
            Ok(lo | ((self.u32()? as u64) << 32))
        }
        fn lin(&mut self, n: usize) -> Result<Lin, &'static str> {
            let c = self.u64()?;
            let k = self.u32()?;
            let mut terms = Vec::with_capacity(k);
            for _ in 0..k {
                let i = self.u32()?;
                if i >= n {
                    return Err("slbc: word index out of range");
                }
                terms.push((i, self.u8()?, self.u8()?));
            }
            Ok(Lin { c, terms })
        }
    }

    impl Raw {
        pub fn parse(b: &[u8]) -> Result<Self, &'static str> {
            let mut r = Rd { b, p: 0 };
            if b.get(..4) != Some(&b"SLBC"[..]) {
                return Err("slbc: magic");
            }
            r.p = 4;
            if r.u32()? != 1 {
                return Err("slbc: version");
            }
            let n = r.u32()?;
            let [n_pub, n_and, n_mul, n_tab, n_rd] = [r.u32()?, r.u32()?, r.u32()?, r.u32()?, r.u32()?];
            for _ in 0..n_pub {
                r.u32()?;
            }
            let mut ands = Vec::with_capacity(n_and);
            for _ in 0..n_and {
                ands.push([r.lin(n)?, r.lin(n)?, r.lin(n)?]);
            }
            for _ in 0..n_mul {
                for _ in 0..4 {
                    r.lin(n)?;
                }
            }
            let mut tables = Vec::with_capacity(n_tab);
            for _ in 0..n_tab {
                let (addr_bits, tuple) = (r.u32()?, r.u32()?);
                let source = match r.u8()? {
                    0 => {
                        let len = (1usize << addr_bits) * tuple;
                        Source::Public((0..len).map(|_| r.u64()).collect::<Result<_, _>>()?)
                    }
                    _ => Source::Slice(r.u32()?),
                };
                tables.push(Table { addr_bits, tuple, source });
            }
            let mut reads = Vec::with_capacity(n_rd);
            for _ in 0..n_rd {
                let (t, k) = (r.u32()?, r.u32()?);
                let addr = r.lin(n)?;
                let vals = (0..k).map(|_| r.lin(n)).collect::<Result<_, _>>()?;
                reads.push((t, addr, vals));
            }
            Ok(Raw { num_words: n, ands, tables, reads })
        }

        /// The only unknown word of a row, if it is unique and enters unshifted or shifted left.
        fn lone_unknown(row: &[Lin; 3], known: &[bool]) -> Option<Option<usize>> {
            let mut x = None;
            for l in row {
                for &(i, t, _) in &l.terms {
                    if known[i] {
                        continue;
                    }
                    if t > 1 || x.is_some_and(|y| y != i) {
                        return Some(None);
                    }
                    x = Some(i);
                }
            }
            x.map(Some)
        }

        /// Fix word `x` bit by bit so that `(a & b) ^ c = 0`, when every bit is forced.
        fn force(row: &[Lin; 3], x: usize, w: &mut [u64]) -> bool {
            let mut v = 0u64;
            for bit in 0..64 {
                let mut ok = [false; 2];
                for (b, okb) in ok.iter_mut().enumerate() {
                    w[x] = v | ((b as u64) << bit);
                    let r = (row[0].eval(w) & row[1].eval(w)) ^ row[2].eval(w);
                    *okb = (r >> bit) & 1 == 0;
                }
                match ok {
                    [true, false] => {}
                    [false, true] => v |= 1 << bit,
                    _ => {
                        w[x] = 0;
                        return false;
                    }
                }
            }
            w[x] = v;
            true
        }

        /// Complete `w` (words flagged in `known` are given). Returns the number of words left
        /// unforced (set to zero).
        pub fn complete(&self, w: &mut [u64], known: &mut [bool]) -> usize {
            let mut row_done = vec![false; self.ands.len()];
            let mut read_done = vec![false; self.reads.len()];
            loop {
                let mut progress = false;
                for (k, (t, addr, vals)) in self.reads.iter().enumerate() {
                    if read_done[k] || !addr.terms.iter().all(|&(i, _, _)| known[i]) {
                        continue;
                    }
                    let Some(tab) = self.tables.get(*t) else { continue };
                    let a = addr.eval(w) as usize;
                    if a >> tab.addr_bits != 0 {
                        read_done[k] = true;
                        continue;
                    }
                    let mut all = true;
                    for (j, v) in vals.iter().enumerate() {
                        let entry = match &tab.source {
                            Source::Public(rows) => Some(rows[a * tab.tuple + j]),
                            Source::Slice(off) => {
                                let i = off + a * tab.tuple + j;
                                known.get(i).copied().unwrap_or(false).then(|| w[i])
                            }
                        };
                        match (v.single(), entry) {
                            (Some(i), Some(e)) if !known[i] => {
                                w[i] = e;
                                known[i] = true;
                                progress = true;
                            }
                            (Some(i), _) if known[i] => {}
                            _ => all = false,
                        }
                    }
                    read_done[k] = all;
                }
                for (k, row) in self.ands.iter().enumerate() {
                    if row_done[k] {
                        continue;
                    }
                    match Self::lone_unknown(row, known) {
                        None => row_done[k] = true,
                        Some(Some(x)) => {
                            if Self::force(row, x, w) {
                                known[x] = true;
                                row_done[k] = true;
                                progress = true;
                            }
                        }
                        Some(None) => {}
                    }
                }
                if !progress {
                    break;
                }
            }
            known.iter().filter(|&&k| !k).count()
        }
    }
}

// ------------------------------------------------------------------------------------------------
// The pinned circuit, prover and verifier
// ------------------------------------------------------------------------------------------------

/// A Lean-emitted zkHOL circuit with its public shape.
pub struct ZkHolCircuit {
    pub shape: Shape,
    shape_bytes: Vec<u8>,
    slbc: Vec<u8>,
    circuit: LoadedSlabCircuit,
}

impl ZkHolCircuit {
    /// The circuit of a shape from its `ZHSH` and `SLBC` bytes, checked against SHA-256 pins.
    pub fn pinned(shape: Shape, shape_bytes: &[u8], slbc: &[u8], shape_sha: &str, slbc_sha: &str) -> Result<Self, ZkHolError> {
        if hex(&sha256(shape_bytes)) != shape_sha || hex(&sha256(slbc)) != slbc_sha {
            return Err(ZkHolError::Artifact("artifact hash"));
        }
        if shape.to_bytes() != shape_bytes {
            return Err(ZkHolError::Artifact("shape bytes"));
        }
        let circuit = LoadedSlabCircuit::from_slbc_bytes(slbc).map_err(ZkHolError::Circuit)?;
        Ok(ZkHolCircuit { shape, shape_bytes: shape_bytes.to_vec(), slbc: slbc.to_vec(), circuit })
    }

    /// The circuit of [`sample_dag`] exporting its last step ([`DEFAULT_SHAPE`], [`DEFAULT_SLBC`]).
    pub fn default_pinned() -> Result<Self, ZkHolError> {
        let (d, last) = sample_dag();
        let (shape, _) = shape_for(&d, last);
        Self::pinned(shape, DEFAULT_SHAPE, DEFAULT_SLBC, DEFAULT_SHAPE_SHA256, DEFAULT_SLBC_SHA256)
    }

    pub fn num_words(&self) -> usize {
        self.circuit.num_words()
    }

    /// Underlying Lean-emitted `SLBC` circuit.
    pub fn circuit(&self) -> &LoadedSlabCircuit {
        &self.circuit
    }

    /// The word trace of `d` exporting step `target`, which must have this circuit's shape.
    pub fn witness(&self, d: &Dag, target: u32) -> Result<Vec<u64>, ZkHolError> {
        let (shape, map) = shape_for(d, target);
        if shape.to_bytes() != self.shape_bytes {
            return Err(ZkHolError::Artifact("the DAG's shape is not the circuit's"));
        }
        fill_zkhol_slab_witness(d, &shape, &map, &self.slbc)
    }

    /// Check a word trace against the circuit.
    pub fn check(&self, words: &[u64]) -> Result<(), ZkHolError> {
        self.circuit.check_witness(&[], words).map_err(ZkHolError::Circuit)
    }

    /// Prove that step `target` of `d` is derivable, in zero knowledge of the DAG.
    pub fn prove(&self, d: &Dag, target: u32, seed: [u8; 32]) -> Result<SlabCircuitProof, ZkHolError> {
        self.prove_in(CONTEXT, d, target, seed)
    }

    /// Verify a proof against this circuit's public shape.
    pub fn verify(&self, proof: &SlabCircuitProof) -> Result<(), ZkHolError> {
        self.verify_in(CONTEXT, proof)
    }

    /// [`Self::prove`] with the transcript bound to `context` instead of the default context.
    pub fn prove_in(&self, context: &[u8], d: &Dag, target: u32, seed: [u8; 32]) -> Result<SlabCircuitProof, ZkHolError> {
        self.prove_with(context, PROFILE, d, target, seed)
    }

    /// [`Self::verify`] for a proof bound to `context`.
    pub fn verify_in(&self, context: &[u8], proof: &SlabCircuitProof) -> Result<(), ZkHolError> {
        self.verify_with(context, PROFILE, proof)
    }

    /// [`Self::prove_in`] at the security profile `profile`.
    pub fn prove_with(
        &self,
        context: &[u8],
        profile: BinZkProfile,
        d: &Dag,
        target: u32,
        seed: [u8; 32],
    ) -> Result<SlabCircuitProof, ZkHolError> {
        check_dag(d).map_err(ZkHolError::Check)?;
        let words = self.witness(d, target)?;
        let mut rng = XofRng::from_seed(seed);
        prove_slab_circuit(&self.circuit, &[], &words, context, profile, PCS_MODE, &mut rng).map_err(ZkHolError::Circuit)
    }

    /// [`Self::verify_in`] at the security profile `profile`: a proof made at another profile is
    /// rejected.
    pub fn verify_with(&self, context: &[u8], profile: BinZkProfile, proof: &SlabCircuitProof) -> Result<(), ZkHolError> {
        verify_slab_circuit(&self.circuit, &[], context, profile, PCS_MODE, proof).map_err(ZkHolError::Circuit)
    }

    /// The `SLBC` and `ZHSH` bytes the circuit was pinned from.
    pub fn artifacts(&self) -> (&[u8], &[u8]) {
        (&self.slbc, &self.shape_bytes)
    }

    /// Prove that step `target` of `d` is derivable, in end-to-end zero knowledge under `SLBZ` v2
    /// (`Ring243` Tier-0 + `Ring71` `LNP-Lite` + `OuterLab`).
    pub fn prove_slbz_v2(
        &self,
        d: &Dag,
        target: u32,
        tier: SecurityTier,
        seed: [u8; 32],
    ) -> Result<SlabCircuitSlbzProof, ZkHolError> {
        check_dag(d).map_err(ZkHolError::Check)?;
        let words = self.witness(d, target)?;
        let mut rng = XofRng::from_seed(seed);
        prove_slab_circuit_slbz_v2(&self.circuit, &[], &words, CONTEXT, tier, &mut rng).map_err(ZkHolError::Slbz)
    }

    /// Verify an `SLBZ` v2 proof against this circuit's public shape at `tier`.
    pub fn verify_slbz_v2(&self, tier: SecurityTier, proof: &SlabCircuitSlbzProof) -> Result<(), ZkHolError> {
        verify_slab_circuit_slbz_v2(&self.circuit, &[], CONTEXT, tier, proof).map_err(ZkHolError::Slbz)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::Instant;

    /// Writes the `ZHSH` bytes of the default shape to `$ZKHOL_SHAPE_OUT`, the input of the Lean
    /// emitter for [`DEFAULT_SLBC`].
    #[test]
    #[ignore]
    fn zkhol_write_default_shape() {
        let (d, last) = sample_dag();
        let out = std::env::var("ZKHOL_SHAPE_OUT").expect("ZKHOL_SHAPE_OUT");
        std::fs::write(out, shape_for(&d, last).0.to_bytes()).unwrap();
    }

    #[test]
    fn zkhol_slab_artifacts_pinned() {
        let (d, last) = sample_dag();
        assert_eq!(shape_for(&d, last).0.to_bytes(), DEFAULT_SHAPE, "the default shape is the sample DAG's");
        assert_eq!(hex(&sha256(DEFAULT_SHAPE)), DEFAULT_SHAPE_SHA256);
        assert_eq!(hex(&sha256(DEFAULT_SLBC)), DEFAULT_SLBC_SHA256);
        let c = ZkHolCircuit::default_pinned().unwrap();
        assert!(c.num_words() > 0);
        let mut bad = DEFAULT_SLBC.to_vec();
        bad[40] ^= 1;
        assert!(ZkHolCircuit::pinned(c.shape.clone(), DEFAULT_SHAPE, &bad, DEFAULT_SHAPE_SHA256, DEFAULT_SLBC_SHA256).is_err());
    }

    #[test]
    fn zkhol_slab_prove_verify_and_tamper() {
        let (d, last) = sample_dag();
        let c = ZkHolCircuit::default_pinned().unwrap();
        let words = c.witness(&d, last).unwrap();
        c.check(&words).unwrap();
        let t0 = Instant::now();
        let fast = BinZkProfile::Everyday80;
        let proof = c.prove_with(CONTEXT, fast, &d, last, [7; 32]).unwrap();
        let prove_ms = t0.elapsed().as_millis();
        let t1 = Instant::now();
        c.verify_with(CONTEXT, fast, &proof).unwrap();
        assert!(c.verify(&proof).is_err(), "the default verifier is at Standard128");
        let verify_ms = t1.elapsed().as_millis();
        let raw = solve::Raw::parse(DEFAULT_SLBC).unwrap();
        eprintln!(
            "zkhol slab: arena rows {} memo rows {} steps {} | words {} and-rows {} reads {} | proof {} B ({:.1} KiB) | \
             prove {} ms verify {} ms",
            d.w.ar.len(),
            d.w.memo.len(),
            d.steps.len(),
            raw.num_words,
            raw.ands.len(),
            raw.reads.len(),
            proof.byte_len(),
            proof.byte_len() as f64 / 1024.0,
            prove_ms,
            verify_ms
        );

        let mut bad = proof.clone();
        bad.and_proof.seg_val ^= dsig_binfield::BinExt::ONE;
        assert!(c.verify_with(CONTEXT, fast, &bad).is_err(), "a flipped word-AND proof bit is rejected");
        let mut bad = proof.clone();
        bad.and_proof.finals[0] ^= dsig_binfield::BinExt::ONE;
        assert!(c.verify_with(CONTEXT, fast, &bad).is_err(), "a flipped word-AND final evaluation is rejected");
        let mut bad = proof.clone();
        bad.shout_proofs.pop();
        assert!(c.verify_with(CONTEXT, fast, &bad).is_err(), "a missing lookup proof is rejected");
        assert!(
            verify_slab_circuit(&c.circuit, &[], b"another context", fast, PCS_MODE, &proof).is_err(),
            "another context is rejected"
        );
    }

    #[test]
    fn zkhol_slab_slbz_v2_prove_verify_and_measure() {
        let (d, last) = sample_dag();
        let c = ZkHolCircuit::default_pinned().unwrap();
        let tier = SecurityTier::Everyday80;
        // Warm up transparent CRS cache before timing prove & verify.
        let params = dsig_compress::slab_circuit_slbz_params(c.circuit(), &[], tier).unwrap();

        let t0 = Instant::now();
        let proof = c.prove_slbz_v2(&d, last, tier, [0x47; 32]).unwrap();
        let prove_ms = t0.elapsed().as_secs_f64() * 1e3;

        let wire = proof.to_bytes(&params);
        let decoded = SlabCircuitSlbzProof::from_bytes(&params, &wire).unwrap();
        assert_eq!(decoded, proof);

        let t1 = Instant::now();
        c.verify_slbz_v2(tier, &decoded).unwrap();
        let verify_ms = t1.elapsed().as_secs_f64() * 1e3;

        let sizes = proof.bytes(&params);
        let open_sizes = proof.opening.bytes(&params);
        eprintln!(
            "zkhol SLBZ v2 [Everyday80]: bit_vars={} cop_bits={} | total={} B ({:.2} KiB) | wire={} B ({:.2} KiB) | \
             and={} B shout={} B ({} tables) wiring={} B slbz_opening={} B ({:.2} KiB) | prove={:.1} ms verify={:.1} ms | \
             slbz_parts={:?}",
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

        let mut bad = proof.clone();
        bad.and_proof.seg_val ^= dsig_binfield::BinExt::ONE;
        assert!(c.verify_slbz_v2(tier, &bad).is_err());
        let mut bad = proof.clone();
        bad.opening.blinded_parity[0] += 1;
        assert!(c.verify_slbz_v2(tier, &bad).is_err());
        assert!(c.verify_slbz_v2(SecurityTier::Standard128, &proof).is_err());
        assert!(verify_slab_circuit_slbz_v2(c.circuit(), &[], b"other-ctx", tier, &proof).is_err());
    }

    /// Each corrupted DAG, written with the honest shape, leaves the circuit unsatisfied.
    #[test]
    fn zkhol_slab_bad_dags_rejected() {
        let (d, last) = sample_dag();
        let c = ZkHolCircuit::default_pinned().unwrap();
        let (shape, map) = shape_for(&d, last);
        let unsat = |bad: &Dag| {
            let words = fill_zkhol_slab_witness(bad, &shape, &map, DEFAULT_SLBC).unwrap();
            c.check(&words).is_err()
        };
        // A memo result with one bit flipped.
        let mut bad = d.clone();
        let j = bad.w.memo.iter().position(|m| m.kind == K_TSUB && m.dst != m.src).unwrap();
        bad.w.memo[j].dst ^= 1;
        assert!(check_dag(&bad).is_err());
        assert!(unsat(&bad), "a flipped memo result");
        // A premise that is not earlier.
        let mut bad = d.clone();
        let k = bad.steps.iter().position(|s| s.rule == R_EQMP).unwrap();
        bad.steps[k].p0 = k as u32;
        assert!(unsat(&bad), "a cyclic premise");
        // A bound variable whose stored range is spoofed.
        let mut bad = d.clone();
        let h = bad.w.ar.iter().position(|n| n.tag == T_BVAR).unwrap();
        bad.w.ar[h].rng = 0;
        assert!(unsat(&bad), "a spoofed range");
        // A conclusion rewritten to another row.
        let mut bad = d.clone();
        let s = bad.steps[last as usize];
        bad.steps[last as usize].concl = bad.steps[0].concl;
        assert!(s.concl != bad.steps[0].concl);
        assert!(unsat(&bad), "a rewritten conclusion");
        // The honest witness with one flipped word anywhere in the primary regions.
        let words = fill_zkhol_slab_witness(&d, &shape, &map, DEFAULT_SLBC).unwrap();
        c.check(&words).unwrap();
        // One flipped bit in an arena row, a padding row and a sorted-arena key.
        let lay = Layout::of(&shape);
        for (i, bit) in [(0, 33), (2 * (lay.nk - 1), 0), (lay.o_sort + 4, 33)] {
            let mut w2 = words.clone();
            w2[i] ^= 1 << bit;
            assert!(c.check(&w2).is_err(), "a flipped bit of word {i}");
        }
    }
}
