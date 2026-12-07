//! A certificate-guided Lean kernel checker over `dsig-slab`: the flat certificate tables of
//! `PanZk.ZkLean` (`Syntax.lean`, `ConvCert.lean`) and a hiding proof that they satisfy their local
//! rules.
//!
//! # Data model (mirrors `PanZk.ZkLean.Syntax`)
//!
//! [`Level`], [`Expr`] (no metavariables), [`Row`] (`Row.pack`: `w0 = tag | fv << 8 | range << 16 |
//! a << 32`, `w1 = b | c << 32`, full 32-bit handles), the level arena (`decodeLevelRow`) and the
//! expression arena (`shape` / `decodeExprRow` / `decodeArena`). [`ArenaBuilder`] interns a tree
//! into rows in topological order. [`SubstTables`] runs `instAt` / `liftLoose` and records one row
//! per call:
//!
//! * a substitution row `(src, cutoff, arg, dst)` denotes `dst = instAt cutoff arg src`;
//! * a lift row `(src, cutoff, d, dst)` denotes `dst = liftLoose cutoff d src`.
//!
//! Both pack as `w0 = src | cutoff << 32`, `w1 = arg_or_d | dst << 32`.
//!
//! # Conversion rows
//!
//! A [`ConvRow`] `(lhs, rhs)` with a rule claims `lhs ≡ rhs`; the table value is
//! `w0 = lhs | rhs << 32`, `w1 = rule`. Premise rows are strictly earlier; the last row of the
//! table is the public goal. The flat rules are the context-free constructors of
//! `ConvCert.checkConv`:
//!
//! | rule | conclusion | premises |
//! |---|---|---|
//! | `refl` | `e ≡ e` | |
//! | `symm` | `b ≡ a` | conv `a ≡ b` |
//! | `trans` | `a ≡ c` | conv `a ≡ b`, conv `b ≡ c` |
//! | `beta` | `app (lam ty b) a ≡ r` | subst row `(b, 0, a, r)` |
//! | `zetaLet` | `letE ty v b ≡ r` | subst row `(b, 0, v, r)` |
//! | `congApp` | `app f a ≡ app f' a'` | conv `f ≡ f'`, conv `a ≡ a'` |
//! | `congLam` / `congForall` | `lam A b ≡ lam A' b'` | conv `A ≡ A'`, conv `b ≡ b'` |
//! | `congProj` | `proj s i e ≡ proj s i e'` | conv `e ≡ e'` |
//! | `delta` | `const c [] ≡ v` | public definition `(c, v)` with no universe parameters |
//! | `natLitZero` | `lit 0 ≡ const z []` | `natIds` |
//! | `natLitSucc` | `lit (n+1) ≡ app (const sc []) (lit n)` | `natIds` |
//!
//! `congLam` / `congForall` here are the de Bruijn forms: the body premise relates the two binder
//! bodies as open terms. `ConvCert.congLam` is the locally nameless form (a fresh `x`, the body
//! premise under `cdecl x A`, the conclusion through `abstractAt x 0`); the correspondence between
//! the two is not proved in this crate. `iota`, `projStruct`, polymorphic `delta`, `zetaFVar`,
//! `sortEq`, `constLevels`, `etaLam` and `proofIrrel` have no flat row: [`check_conv`] checks the
//! first six natively on the tree certificate; `etaLam` and `proofIrrel` need `checkTy` and are not
//! mirrored.
//!
//! # The proof ([`ZkLeanCertProver`] / [`ZkLeanCertVerifier`])
//!
//! One hiding [`ZkSlabProver`] table holds six write-once arenas (level, expression, substitution,
//! lift, conversion, public definitions), each read by a [`SelfShoutZkCo`] (64-bit entries, two per
//! row), one [`WordAndZkCo`] word system that carries every rule, and [`WiringZk`], which ties the
//! word system's words bit by bit to arena entries and to the values and addresses of the reads.
//! Every child or premise handle is resolved by a read into the committed arena; the read address
//! is wired to the handle bits of the row that names it, so the value the rule inspects is the row
//! at that handle.
//!
//! Enforced in-circuit, for every row of every table (padding included):
//!
//! * **level rows** (`decodeLevelRow`): bits 3..31 of `w0` and `c` are zero, `tag ≤ 6`, the per-tag
//!   zero fields, children strictly earlier, the kind (`lvl` / `lst`) of each child entry.
//! * **expression rows** (`shape`, `decodeExprRow`): padding and high tag bits zero, `tag ≤ 9`, the
//!   per-tag zero fields, expression children strictly earlier, the stored `bvarRange` equal to
//!   the local rule (`a + 1`, `max`, `binderRange`) with no 16-bit overflow, the stored `hasFVar`
//!   equal to the local `OR`, `sort` naming a `lvl` entry and `const` a `lst` entry.
//! * **substitution and lift rows** (`substRowOk` / `liftRowOk` under `checkSubstTable` /
//!   `checkLiftTable`): if `bvarRange src ≤ cutoff` (read from the arena) then `dst = src`;
//!   otherwise the case selected by the tag of `src`: `bvar i` (substitution: `i = cutoff` needs a
//!   lift row `(arg, 0, cutoff, dst)`, else `dst` is `bvar (i - 1)`; lift: `dst` is `bvar (i + d)`),
//!   `app` / `lam` / `forallE` / `letE` / `proj` (`dst` has the same tag, `proj` keeps `s` and `i`,
//!   and each child has a premise row of the same table at an **earlier** index, with the cutoff
//!   raised by one under a binder); `fvar`, `sort`, `const`, `lit` are rejected. Handles `src`,
//!   `dst` (and `arg` of a substitution row) are below the arena capacity. These are exactly the
//!   local rules of `Syntax.lean`, so `checkLiftTable_sound` / `checkSubstTable_sound` give that
//!   every row denotes `liftLoose` / `instAt`.
//! * **conversion rows**: the twelve rules of the table above, the rule's premises strictly
//!   earlier, and the last row equal to the public goal.
//!
//! Public input: [`ZkLeanPublic`], bound through its [`Digest50`] into the transcript: the public
//! prefix of the level and expression arenas (environment rows and the rows of the goal), the
//! monomorphic definitions, `natIds`, the goal handles and the table capacities. The prefix rows
//! are fixed by the wiring. Everything else (the private arena rows, all substitution, lift and
//! conversion rows and the premise links) is hidden.
//!
//! **Not in the circuit:** typing (`TyCert`, `checkTy`): the proof shows `goal_lhs ≡ goal_rhs`,
//! not that some term has type `goal_rhs`. The circuit does not compare stored expressions for
//! structural equality beyond handle equality, so `trans` and `refl` need hash-consed handles
//! (which [`ArenaBuilder`] produces).

use std::collections::{HashMap, HashSet};

use dsig_binfield::{BinTranscript, BinZkProfile};
use dsig_field::keccak::hash_leaf;
use dsig_field::rng::XofRng;
use dsig_slab::Layout;
use dsig_slab::self_shout::{SelfShoutZkCo, SelfShoutZkProof, ShoutDigitBase};
use dsig_slab::wiring::{Wiring, WiringZk, WiringZkProof};
use dsig_slab::word_ops::{BitAndEntry, ShiftOp, WordAndZkCo, WordAndZkProof, WordLin, WordSystem};
use dsig_slab::zk::{ZkCoProver, ZkOpening, ZkSlabProver, ZkSlabVerifier};

/// 400-bit `TurboShake` digest.
pub type Digest50 = dsig_field::keccak::Digest;

/// A malformed certificate or statement, or a failed proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ZkLeanError {
    /// The certificate does not satisfy the native rules (or cannot be built).
    Cert(String),
    /// The statement is malformed.
    Statement(String),
    /// The proof system rejected (or could not produce) the proof.
    Proof(String),
}

fn cert_err<T>(msg: impl Into<String>) -> Result<T, ZkLeanError> {
    Err(ZkLeanError::Cert(msg.into()))
}

// ================================================================================================
// Levels and expressions (`PanZk.ZkLean.Syntax`)
// ================================================================================================

/// `PanZk.ZkLean.Level`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Level {
    Zero,
    Succ(Box<Level>),
    Max(Box<Level>, Box<Level>),
    IMax(Box<Level>, Box<Level>),
    Param(u32),
}

impl Level {
    pub fn succ(l: Level) -> Level {
        Level::Succ(Box::new(l))
    }

    /// `Level.instParams`.
    pub fn inst_params(&self, ps: &[u32], us: &[Level]) -> Level {
        match self {
            Level::Zero => Level::Zero,
            Level::Succ(l) => Level::succ(l.inst_params(ps, us)),
            Level::Max(a, b) => Level::Max(Box::new(a.inst_params(ps, us)), Box::new(b.inst_params(ps, us))),
            Level::IMax(a, b) => Level::IMax(Box::new(a.inst_params(ps, us)), Box::new(b.inst_params(ps, us))),
            Level::Param(n) => ps.iter().zip(us).find(|(p, _)| *p == n).map_or(Level::Param(*n), |(_, u)| u.clone()),
        }
    }

    /// `Level.params`.
    pub fn params(&self) -> Vec<u32> {
        match self {
            Level::Zero => vec![],
            Level::Succ(l) => l.params(),
            Level::Max(a, b) | Level::IMax(a, b) => {
                let mut v = a.params();
                v.extend(b.params());
                v
            }
            Level::Param(n) => vec![*n],
        }
    }

    /// `Level.norm` (`LevelNorm`): `(c, [(p, k)])` standing for `max c (τ p + k) …`.
    fn norm(&self, z: &[u32]) -> (u64, Vec<(u32, u64)>) {
        match self {
            Level::Zero => (0, vec![]),
            Level::Succ(l) => {
                let (c, xs) = l.norm(z);
                (c + 1, xs.into_iter().map(|(p, k)| (p, k + 1)).collect())
            }
            Level::Max(a, b) => {
                let (ca, mut xa) = a.norm(z);
                let (cb, xb) = b.norm(z);
                xa.extend(xb);
                (ca.max(cb), xa)
            }
            Level::IMax(a, b) => {
                let (ca, mut xa) = a.norm(z);
                let (cb, xb) = b.norm(z);
                if cb == 0 && xb.is_empty() {
                    (0, vec![])
                } else {
                    xa.extend(xb);
                    (ca.max(cb), xa)
                }
            }
            Level::Param(p) => {
                if z.contains(p) {
                    (0, vec![])
                } else {
                    (0, vec![(*p, 1)])
                }
            }
        }
    }

    /// `Level.leq` (`LevelNorm`): `nfLeq` of the normal forms under every zero set.
    pub fn leq(&self, v: &Level) -> bool {
        let mut ps = self.params();
        ps.extend(v.params());
        // `dedup` keeps the last occurrence of each parameter; only the set matters for `subsets`.
        let mut dd: Vec<u32> = Vec::new();
        for (i, p) in ps.iter().enumerate() {
            if !ps[i + 1..].contains(p) {
                dd.push(*p);
            }
        }
        let mut subsets: Vec<Vec<u32>> = vec![vec![]];
        for x in dd.iter().rev() {
            let extra: Vec<Vec<u32>> = subsets.iter().map(|s| std::iter::once(*x).chain(s.iter().copied()).collect()).collect();
            subsets.extend(extra);
        }
        subsets.iter().all(|z| {
            let (ac, axs) = self.norm(z);
            let (bc, bxs) = v.norm(z);
            let b_at_zero = bxs.iter().fold(bc, |m, &(_, k)| m.max(k));
            ac <= b_at_zero && axs.iter().all(|&(p, k)| bxs.iter().any(|&(q, l)| q == p && k <= l))
        })
    }

    /// `Level.equiv`.
    pub fn equiv(&self, v: &Level) -> bool {
        self.leq(v) && v.leq(self)
    }
}

/// `Level.equivList`.
pub fn level_equiv_list(us: &[Level], vs: &[Level]) -> bool {
    us.len() == vs.len() && us.iter().zip(vs).all(|(u, v)| u.equiv(v))
}

/// `PanZk.ZkLean.Expr` (names interned as `u32`, the `natVal` literal as `u64`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Expr {
    BVar(u64),
    FVar(u32),
    Sort(Level),
    Const(u32, Vec<Level>),
    App(Box<Expr>, Box<Expr>),
    Lam(Box<Expr>, Box<Expr>),
    ForallE(Box<Expr>, Box<Expr>),
    LetE(Box<Expr>, Box<Expr>, Box<Expr>),
    Lit(u64),
    Proj(u32, u32, Box<Expr>),
}

impl Expr {
    pub fn app(f: Expr, a: Expr) -> Expr {
        Expr::App(Box::new(f), Box::new(a))
    }
    pub fn lam(t: Expr, b: Expr) -> Expr {
        Expr::Lam(Box::new(t), Box::new(b))
    }
    pub fn pi(t: Expr, b: Expr) -> Expr {
        Expr::ForallE(Box::new(t), Box::new(b))
    }
    pub fn let_e(t: Expr, v: Expr, b: Expr) -> Expr {
        Expr::LetE(Box::new(t), Box::new(v), Box::new(b))
    }
    pub fn cnst(c: u32, us: Vec<Level>) -> Expr {
        Expr::Const(c, us)
    }

    /// `Expr.bvarRange`.
    pub fn bvar_range(&self) -> u64 {
        match self {
            Expr::BVar(i) => i + 1,
            Expr::FVar(_) | Expr::Sort(_) | Expr::Const(..) | Expr::Lit(_) => 0,
            Expr::App(f, a) => f.bvar_range().max(a.bvar_range()),
            Expr::Lam(t, b) | Expr::ForallE(t, b) => binder_range(t.bvar_range(), b.bvar_range()),
            Expr::LetE(t, v, b) => binder_range(t.bvar_range().max(v.bvar_range()), b.bvar_range()),
            Expr::Proj(_, _, e) => e.bvar_range(),
        }
    }

    /// `Expr.hasFVar`.
    pub fn has_fvar(&self) -> bool {
        match self {
            Expr::FVar(_) => true,
            Expr::BVar(_) | Expr::Sort(_) | Expr::Const(..) | Expr::Lit(_) => false,
            Expr::App(f, a) | Expr::Lam(f, a) | Expr::ForallE(f, a) => f.has_fvar() || a.has_fvar(),
            Expr::LetE(t, v, b) => t.has_fvar() || v.has_fvar() || b.has_fvar(),
            Expr::Proj(_, _, e) => e.has_fvar(),
        }
    }

    fn map3(&self, f: &mut dyn FnMut(&Expr, u64) -> Expr, c: u64) -> Expr {
        match self {
            Expr::App(g, a) => Expr::app(f(g, c), f(a, c)),
            Expr::Lam(t, b) => Expr::lam(f(t, c), f(b, c + 1)),
            Expr::ForallE(t, b) => Expr::pi(f(t, c), f(b, c + 1)),
            Expr::LetE(t, v, b) => Expr::let_e(f(t, c), f(v, c), f(b, c + 1)),
            Expr::Proj(s, i, e) => Expr::Proj(*s, *i, Box::new(f(e, c))),
            e => e.clone(),
        }
    }

    /// `Expr.liftLoose c d`.
    pub fn lift_loose(&self, c: u64, d: u64) -> Expr {
        match self {
            Expr::BVar(i) => Expr::BVar(if *i < c { *i } else { i + d }),
            e => e.map3(&mut |x, c2| x.lift_loose(c2, d), c),
        }
    }

    /// `Expr.instAt c v`.
    pub fn inst_at(&self, c: u64, v: &Expr) -> Expr {
        match self {
            Expr::BVar(i) => {
                if *i < c {
                    Expr::BVar(*i)
                } else if *i == c {
                    v.lift_loose(0, c)
                } else {
                    Expr::BVar(i - 1)
                }
            }
            e => e.map3(&mut |x, c2| x.inst_at(c2, v), c),
        }
    }

    /// `Expr.inst1 body v = instAt 0 v body`.
    pub fn inst1(&self, v: &Expr) -> Expr {
        self.inst_at(0, v)
    }

    /// `Expr.abstractAt x c`.
    pub fn abstract_at(&self, x: u32, c: u64) -> Expr {
        match self {
            Expr::FVar(y) if *y == x => Expr::BVar(c),
            e => e.map3(&mut |y, c2| y.abstract_at(x, c2), c),
        }
    }

    /// `Expr.instLevels`.
    pub fn inst_levels(&self, ps: &[u32], us: &[Level]) -> Expr {
        match self {
            Expr::Sort(u) => Expr::Sort(u.inst_params(ps, us)),
            Expr::Const(n, vs) => Expr::Const(*n, vs.iter().map(|v| v.inst_params(ps, us)).collect()),
            e => e.map3(&mut |y, _| y.inst_levels(ps, us), 0),
        }
    }

    /// `Expr.mkApps`.
    pub fn mk_apps(f: Expr, args: &[Expr]) -> Expr {
        args.iter().fold(f, |acc, a| Expr::app(acc, a.clone()))
    }
}

/// `binderRange ty body = max ty (body - 1)` (natural subtraction).
pub fn binder_range(ty: u64, body: u64) -> u64 {
    ty.max(body.saturating_sub(1))
}

// ================================================================================================
// Rows (`Row.pack`) and the arenas (`decodeLevelRow`, `shape`, `decodeExprRow`, `decodeArena`)
// ================================================================================================

/// `PanZk.ZkLean.Row`: two 64-bit words.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct Row {
    pub w0: u64,
    pub w1: u64,
}

impl Row {
    /// `Row.pack` (`UInt64.ofNat` reduces modulo `2^64`).
    pub fn pack(tag: u64, fv: u64, range: u64, a: u64, b: u64, c: u64) -> Row {
        let w0 = (tag as u128) + 256 * (fv as u128) + 65536 * (range as u128) + ((a as u128) << 32);
        let w1 = (b as u128) + ((c as u128) << 32);
        Row { w0: w0 as u64, w1: w1 as u64 }
    }
    pub fn tag(&self) -> u64 {
        self.w0 % 256
    }
    pub fn fv(&self) -> u64 {
        self.w0 / 256 % 2
    }
    pub fn range(&self) -> u64 {
        self.w0 / 65536 % 65536
    }
    pub fn a(&self) -> u64 {
        self.w0 >> 32
    }
    pub fn b(&self) -> u64 {
        self.w1 % (1 << 32)
    }
    pub fn c(&self) -> u64 {
        self.w1 >> 32
    }
    /// `Row.pad`: bits 9..15 of `w0`.
    pub fn pad(&self) -> u64 {
        self.w0 / 512 % 128
    }
}

/// Expression arena tags.
pub mod tag {
    pub const BVAR: u64 = 0;
    pub const FVAR: u64 = 1;
    pub const SORT: u64 = 2;
    pub const CONST: u64 = 3;
    pub const APP: u64 = 4;
    pub const LAM: u64 = 5;
    pub const FORALL: u64 = 6;
    pub const LET: u64 = 7;
    pub const LIT: u64 = 8;
    pub const PROJ: u64 = 9;
}

/// `PanZk.ZkLean.LEntry`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LEntry {
    Lvl(Level),
    Lst(Vec<Level>),
}

/// `decodeLevelRow`.
pub fn decode_level_row(done: &[LEntry], r: Row) -> Option<LEntry> {
    if r.fv() != 0 || r.range() != 0 || r.pad() != 0 {
        return None;
    }
    let lvl = |h: u64| match done.get(usize::try_from(h).ok()?) {
        Some(LEntry::Lvl(l)) => Some(l.clone()),
        _ => None,
    };
    match r.tag() {
        0 => (r.a() == 0 && r.b() == 0 && r.c() == 0).then_some(LEntry::Lvl(Level::Zero)),
        1 => {
            if !(r.b() == 0 && r.c() == 0) {
                return None;
            }
            Some(LEntry::Lvl(Level::succ(lvl(r.a())?)))
        }
        2 | 3 => {
            if r.c() != 0 {
                return None;
            }
            let (x, y) = (Box::new(lvl(r.a())?), Box::new(lvl(r.b())?));
            Some(LEntry::Lvl(if r.tag() == 2 { Level::Max(x, y) } else { Level::IMax(x, y) }))
        }
        4 => (r.b() == 0 && r.c() == 0).then(|| LEntry::Lvl(Level::Param(r.a() as u32))),
        5 => (r.a() == 0 && r.b() == 0 && r.c() == 0).then_some(LEntry::Lst(vec![])),
        6 => {
            if r.c() != 0 {
                return None;
            }
            let x = lvl(r.a())?;
            match done.get(usize::try_from(r.b()).ok()?) {
                Some(LEntry::Lst(xs)) => {
                    let mut v = vec![x];
                    v.extend(xs.iter().cloned());
                    Some(LEntry::Lst(v))
                }
                _ => None,
            }
        }
        _ => None,
    }
}

/// `decodeLevels`.
pub fn decode_levels(rows: &[Row]) -> Option<Vec<LEntry>> {
    let mut done = Vec::with_capacity(rows.len());
    for &r in rows {
        let e = decode_level_row(&done, r)?;
        done.push(e);
    }
    Some(done)
}

/// `PanZk.ZkLean.ADecoded`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ADecoded {
    pub e: Expr,
    pub range: u64,
    pub fv: bool,
}

/// `shape`: the node a row denotes, with summaries recomputed from the children's stored ones.
pub fn shape(lv: &[LEntry], done: &[ADecoded], r: Row) -> Option<ADecoded> {
    let get = |h: u64| done.get(usize::try_from(h).ok()?);
    let ad = |e, range, fv| Some(ADecoded { e, range, fv });
    match r.tag() {
        0 => (r.b() == 0 && r.c() == 0).then(|| ADecoded { e: Expr::BVar(r.a()), range: r.a() + 1, fv: false }),
        1 => (r.b() == 0 && r.c() == 0).then(|| ADecoded { e: Expr::FVar(r.a() as u32), range: 0, fv: true }),
        2 => {
            if !(r.b() == 0 && r.c() == 0) {
                return None;
            }
            match lv.get(usize::try_from(r.a()).ok()?) {
                Some(LEntry::Lvl(u)) => ad(Expr::Sort(u.clone()), 0, false),
                _ => None,
            }
        }
        3 => {
            if r.c() != 0 {
                return None;
            }
            match lv.get(usize::try_from(r.b()).ok()?) {
                Some(LEntry::Lst(us)) => ad(Expr::Const(r.a() as u32, us.clone()), 0, false),
                _ => None,
            }
        }
        4 | 5 | 6 => {
            if r.c() != 0 {
                return None;
            }
            let (f, x) = (get(r.a())?, get(r.b())?);
            match r.tag() {
                4 => ad(Expr::app(f.e.clone(), x.e.clone()), f.range.max(x.range), f.fv || x.fv),
                5 => ad(Expr::lam(f.e.clone(), x.e.clone()), binder_range(f.range, x.range), f.fv || x.fv),
                _ => ad(Expr::pi(f.e.clone(), x.e.clone()), binder_range(f.range, x.range), f.fv || x.fv),
            }
        }
        7 => {
            let (t, v, b) = (get(r.a())?, get(r.b())?, get(r.c())?);
            ad(
                Expr::let_e(t.e.clone(), v.e.clone(), b.e.clone()),
                binder_range(t.range.max(v.range), b.range),
                t.fv || v.fv || b.fv,
            )
        }
        8 => (r.c() == 0).then(|| ADecoded { e: Expr::Lit(r.a() + (r.b() << 32)), range: 0, fv: false }),
        9 => {
            let x = get(r.c())?;
            ad(Expr::Proj(r.a() as u32, r.b() as u32, Box::new(x.e.clone())), x.range, x.fv)
        }
        _ => None,
    }
}

/// `decodeExprRow`: the shape, with the stored summaries equal to the recomputed ones and the range
/// below `2^16`.
pub fn decode_expr_row(lv: &[LEntry], done: &[ADecoded], r: Row) -> Option<ADecoded> {
    if r.pad() != 0 {
        return None;
    }
    let d = shape(lv, done, r)?;
    (d.range < 65536 && r.range() == d.range && (r.fv() == 1) == d.fv).then_some(d)
}

/// `decodeArena`.
pub fn decode_arena(lv: &[LEntry], rows: &[Row]) -> Option<Vec<ADecoded>> {
    let mut done = Vec::with_capacity(rows.len());
    for &r in rows {
        let d = decode_expr_row(lv, &done, r)?;
        done.push(d);
    }
    Some(done)
}

// ================================================================================================
// Interning
// ================================================================================================

/// Interns levels and expressions into the two arenas in topological order (children first),
/// hash-consing equal rows to one handle.
#[derive(Clone, Debug, Default)]
pub struct ArenaBuilder {
    pub levels: Vec<Row>,
    pub exprs: Vec<Row>,
    lmemo: HashMap<Row, u32>,
    ememo: HashMap<Row, u32>,
}

impl ArenaBuilder {
    pub fn new() -> Self {
        Self::default()
    }

    fn push_level(&mut self, r: Row) -> u32 {
        if let Some(&h) = self.lmemo.get(&r) {
            return h;
        }
        let h = self.levels.len() as u32;
        self.levels.push(r);
        self.lmemo.insert(r, h);
        h
    }

    /// The handle of a `lvl` entry for `l`.
    pub fn level(&mut self, l: &Level) -> u32 {
        let r = match l {
            Level::Zero => Row::pack(0, 0, 0, 0, 0, 0),
            Level::Succ(x) => {
                let a = self.level(x);
                Row::pack(1, 0, 0, a as u64, 0, 0)
            }
            Level::Max(x, y) | Level::IMax(x, y) => {
                let (a, b) = (self.level(x), self.level(y));
                Row::pack(if matches!(l, Level::Max(..)) { 2 } else { 3 }, 0, 0, a as u64, b as u64, 0)
            }
            Level::Param(n) => Row::pack(4, 0, 0, *n as u64, 0, 0),
        };
        self.push_level(r)
    }

    /// The handle of a `lst` entry for `us`.
    pub fn level_list(&mut self, us: &[Level]) -> u32 {
        let mut h = self.push_level(Row::pack(5, 0, 0, 0, 0, 0));
        for u in us.iter().rev() {
            let x = self.level(u);
            h = self.push_level(Row::pack(6, 0, 0, x as u64, h as u64, 0));
        }
        h
    }

    /// Stored `bvarRange` of handle `h`.
    pub fn range_of(&self, h: u32) -> u64 {
        self.exprs[h as usize].range()
    }

    pub fn row(&self, h: u32) -> Row {
        self.exprs[h as usize]
    }

    /// Intern the node `(tag, a, b, c)`, computing its summaries by the local rules of `shape`.
    pub fn node(&mut self, t: u64, a: u64, b: u64, c: u64) -> Result<u32, ZkLeanError> {
        let n = self.exprs.len() as u64;
        let ch = |h: u64| -> Result<Row, ZkLeanError> {
            if h < n { Ok(self.exprs[h as usize]) } else { cert_err(format!("child handle {h} not yet interned")) }
        };
        let (range, fv) = match t {
            tag::BVAR => (a + 1, false),
            tag::FVAR => (0, true),
            tag::SORT | tag::CONST | tag::LIT => (0, false),
            tag::APP => {
                let (x, y) = (ch(a)?, ch(b)?);
                (x.range().max(y.range()), x.fv() | y.fv() == 1)
            }
            tag::LAM | tag::FORALL => {
                let (x, y) = (ch(a)?, ch(b)?);
                (binder_range(x.range(), y.range()), x.fv() | y.fv() == 1)
            }
            tag::LET => {
                let (x, y, z) = (ch(a)?, ch(b)?, ch(c)?);
                (binder_range(x.range().max(y.range()), z.range()), x.fv() | y.fv() | z.fv() == 1)
            }
            tag::PROJ => {
                let x = ch(c)?;
                (x.range(), x.fv() == 1)
            }
            _ => return cert_err(format!("bad tag {t}")),
        };
        if range >= 65536 {
            return cert_err(format!("bvarRange {range} does not fit 16 bits"));
        }
        if a >= 1 << 32 || b >= 1 << 32 || c >= 1 << 32 {
            return cert_err("field does not fit 32 bits");
        }
        let r = Row::pack(t, fv as u64, range, a, b, c);
        if let Some(&h) = self.ememo.get(&r) {
            return Ok(h);
        }
        if self.exprs.len() >= 1 << 31 {
            return cert_err("arena full");
        }
        let h = self.exprs.len() as u32;
        self.exprs.push(r);
        self.ememo.insert(r, h);
        Ok(h)
    }

    /// Intern an expression.
    pub fn expr(&mut self, e: &Expr) -> Result<u32, ZkLeanError> {
        match e {
            Expr::BVar(i) => self.node(tag::BVAR, *i, 0, 0),
            Expr::FVar(x) => self.node(tag::FVAR, *x as u64, 0, 0),
            Expr::Sort(u) => {
                let h = self.level(u);
                self.node(tag::SORT, h as u64, 0, 0)
            }
            Expr::Const(c, us) => {
                let h = self.level_list(us);
                self.node(tag::CONST, *c as u64, h as u64, 0)
            }
            Expr::App(f, a) => {
                let (x, y) = (self.expr(f)?, self.expr(a)?);
                self.node(tag::APP, x as u64, y as u64, 0)
            }
            Expr::Lam(t, b) | Expr::ForallE(t, b) => {
                let (x, y) = (self.expr(t)?, self.expr(b)?);
                self.node(if matches!(e, Expr::Lam(..)) { tag::LAM } else { tag::FORALL }, x as u64, y as u64, 0)
            }
            Expr::LetE(t, v, b) => {
                let (x, y, z) = (self.expr(t)?, self.expr(v)?, self.expr(b)?);
                self.node(tag::LET, x as u64, y as u64, z as u64)
            }
            Expr::Lit(n) => self.node(tag::LIT, n & 0xFFFF_FFFF, n >> 32, 0),
            Expr::Proj(s, i, x) => {
                let y = self.expr(x)?;
                self.node(tag::PROJ, *s as u64, *i as u64, y as u64)
            }
        }
    }
}

// ================================================================================================
// Substitution and lift tables
// ================================================================================================

/// A substitution row `(src, cutoff, arg, dst)` (`dst = instAt cutoff arg src`) or a lift row
/// `(src, cutoff, d, dst)` (`dst = liftLoose cutoff d src`); `arg` holds `d` in a lift row.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct SubstRow {
    pub src: u32,
    pub cut: u32,
    pub arg: u32,
    pub dst: u32,
}

impl SubstRow {
    pub fn pack(&self) -> Row {
        Row { w0: self.src as u64 | (self.cut as u64) << 32, w1: self.arg as u64 | (self.dst as u64) << 32 }
    }
}

/// The prover's private links of one substitution or lift row.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct SubstWitness {
    /// `bvarRange src ≤ cutoff` (then `dst = src`); the circuit forces this choice to agree with
    /// the comparison in both directions.
    pub bypass: bool,
    /// (Substitution rows only) the `bvar cutoff` case: index of the lift row `(arg, 0, cutoff, dst)`.
    pub eq_lift: Option<u32>,
    /// Premise rows (same table, earlier index) for the children `a`, `b`, `c`.
    pub prem: [Option<u32>; 3],
}

/// The substitution and lift tables of a certificate.
#[derive(Clone, Debug, Default)]
pub struct SubstTables {
    pub subst: Vec<SubstRow>,
    pub subst_wit: Vec<SubstWitness>,
    pub lift: Vec<SubstRow>,
    pub lift_wit: Vec<SubstWitness>,
    smemo: HashMap<(u32, u32, u32), u32>,
    lmemo: HashMap<(u32, u32, u32), u32>,
}

impl SubstTables {
    /// Run `instAt cut (arg) (src)`, recording one row per call; returns the row index.
    pub fn inst(&mut self, ab: &mut ArenaBuilder, cut: u32, arg: u32, src: u32) -> Result<u32, ZkLeanError> {
        self.walk(ab, false, cut, arg, src)
    }

    /// Run `liftLoose cut d (src)`, recording one row per call; returns the row index.
    pub fn lift(&mut self, ab: &mut ArenaBuilder, cut: u32, d: u32, src: u32) -> Result<u32, ZkLeanError> {
        self.walk(ab, true, cut, d, src)
    }

    fn table(&self, is_lift: bool) -> &Vec<SubstRow> {
        if is_lift { &self.lift } else { &self.subst }
    }

    fn walk(&mut self, ab: &mut ArenaBuilder, is_lift: bool, cut: u32, arg: u32, src: u32) -> Result<u32, ZkLeanError> {
        let key = (src, cut, arg);
        let memo = if is_lift { &self.lmemo } else { &self.smemo };
        if let Some(&i) = memo.get(&key) {
            return Ok(i);
        }
        let r = ab.row(src);
        let mut w = SubstWitness::default();
        let dst = if r.range() <= cut as u64 {
            w.bypass = true;
            src
        } else {
            let up = |c: u32| c.checked_add(1).ok_or_else(|| ZkLeanError::Cert("cutoff overflow".into()));
            let (a, b, c) = (r.a() as u32, r.b() as u32, r.c() as u32);
            match r.tag() {
                tag::BVAR => {
                    let i = r.a();
                    if is_lift {
                        ab.node(tag::BVAR, i + arg as u64, 0, 0)?
                    } else if i == cut as u64 {
                        let li = self.walk(ab, true, 0, cut, arg)?;
                        w.eq_lift = Some(li);
                        self.lift[li as usize].dst
                    } else {
                        ab.node(tag::BVAR, i - 1, 0, 0)?
                    }
                }
                tag::APP | tag::LAM | tag::FORALL => {
                    let p1 = self.walk(ab, is_lift, cut, arg, a)?;
                    let cb = if r.tag() == tag::APP { cut } else { up(cut)? };
                    let p2 = self.walk(ab, is_lift, cb, arg, b)?;
                    w.prem = [Some(p1), Some(p2), None];
                    let (d1, d2) = (self.table(is_lift)[p1 as usize].dst, self.table(is_lift)[p2 as usize].dst);
                    ab.node(r.tag(), d1 as u64, d2 as u64, 0)?
                }
                tag::LET => {
                    let p1 = self.walk(ab, is_lift, cut, arg, a)?;
                    let p2 = self.walk(ab, is_lift, cut, arg, b)?;
                    let p3 = self.walk(ab, is_lift, up(cut)?, arg, c)?;
                    w.prem = [Some(p1), Some(p2), Some(p3)];
                    let t = self.table(is_lift);
                    let (d1, d2, d3) = (t[p1 as usize].dst, t[p2 as usize].dst, t[p3 as usize].dst);
                    ab.node(tag::LET, d1 as u64, d2 as u64, d3 as u64)?
                }
                tag::PROJ => {
                    let p3 = self.walk(ab, is_lift, cut, arg, c)?;
                    w.prem = [None, None, Some(p3)];
                    let d3 = self.table(is_lift)[p3 as usize].dst;
                    ab.node(tag::PROJ, a as u64, b as u64, d3 as u64)?
                }
                t => return cert_err(format!("tag {t} with positive bvarRange")),
            }
        };
        let row = SubstRow { src, cut, arg, dst };
        let (tab, wit, memo) =
            if is_lift { (&mut self.lift, &mut self.lift_wit, &mut self.lmemo) } else { (&mut self.subst, &mut self.subst_wit, &mut self.smemo) };
        let i = tab.len() as u32;
        tab.push(row);
        wit.push(w);
        memo.insert(key, i);
        Ok(i)
    }
}

/// `substRowOk` (`is_lift = false`, `aux` = the lift table) / `liftRowOk` (`is_lift = true`,
/// `arg` = `delta`): `prior` are the earlier rows of the same table. `exprs` must be an accepted
/// arena (its stored ranges are then `bvarRange`, `decodeArena_range`).
fn row_ok(exprs: &[Row], lifts: &HashSet<SubstRow>, prior: &HashSet<SubstRow>, w: SubstRow, is_lift: bool) -> bool {
    let n = exprs.len() as u64;
    if w.src as u64 >= n || w.dst as u64 >= n || (!is_lift && w.arg as u64 >= n) {
        return false;
    }
    let (rs, rd) = (exprs[w.src as usize], exprs[w.dst as usize]);
    let cut = w.cut as u64;
    if rs.range() <= cut {
        return w.dst == w.src;
    }
    let has = |src: u64, cut: u64, dst: u64| {
        cut < 1 << 32 && prior.contains(&SubstRow { src: src as u32, cut: cut as u32, arg: w.arg, dst: dst as u32 })
    };
    match rs.tag() {
        tag::BVAR => {
            if is_lift {
                rd.tag() == tag::BVAR && rd.a() == rs.a() + w.arg as u64
            } else if rs.a() == cut {
                lifts.contains(&SubstRow { src: w.arg, cut: 0, arg: w.cut, dst: w.dst })
            } else {
                rd.tag() == tag::BVAR && rd.a() + 1 == rs.a()
            }
        }
        tag::APP => rd.tag() == tag::APP && has(rs.a(), cut, rd.a()) && has(rs.b(), cut, rd.b()),
        tag::LAM | tag::FORALL => rd.tag() == rs.tag() && has(rs.a(), cut, rd.a()) && has(rs.b(), cut + 1, rd.b()),
        tag::LET => rd.tag() == tag::LET && has(rs.a(), cut, rd.a()) && has(rs.b(), cut, rd.b()) && has(rs.c(), cut + 1, rd.c()),
        tag::PROJ => rd.tag() == tag::PROJ && rd.a() == rs.a() && rd.b() == rs.b() && has(rs.c(), cut, rd.c()),
        _ => false,
    }
}

/// `checkLiftTable rows out [] lift` and `checkSubstTable rows out lift [] subst`: every row
/// passes `liftRowOk` / `substRowOk` against the rows before it. By `checkLiftTable_sound` and
/// `checkSubstTable_sound` every row then denotes `liftLoose` / `instAt`.
pub fn check_subst_tables(exprs: &[Row], subst: &[SubstRow], lift: &[SubstRow]) -> Result<(), ZkLeanError> {
    let lifts: HashSet<SubstRow> = lift.iter().copied().collect();
    let mut prior = HashSet::new();
    for (i, &r) in lift.iter().enumerate() {
        if !row_ok(exprs, &lifts, &prior, r, true) {
            return cert_err(format!("lift row {i} {r:?} fails liftRowOk"));
        }
        prior.insert(r);
    }
    let mut prior = HashSet::new();
    for (i, &r) in subst.iter().enumerate() {
        if !row_ok(exprs, &lifts, &prior, r, false) {
            return cert_err(format!("substitution row {i} {r:?} fails substRowOk"));
        }
        prior.insert(r);
    }
    Ok(())
}

// ================================================================================================
// Flat conversion rows
// ================================================================================================

/// Rule of a flat [`ConvRow`] (the in-circuit subset of `ConvCert`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum ConvRule {
    Refl = 0,
    Symm = 1,
    Trans = 2,
    Beta = 3,
    ZetaLet = 4,
    CongApp = 5,
    CongLam = 6,
    CongForall = 7,
    CongProj = 8,
    Delta = 9,
    NatLitZero = 10,
    NatLitSucc = 11,
}

const N_CONV_RULES: usize = 12;

/// One conversion row `lhs ≡ rhs`. `p`, `q` are premise conversion rows, `aux` the substitution
/// row (`beta`, `zetaLet`) or definition index (`delta`); none of them is part of the table value.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ConvRow {
    pub lhs: u32,
    pub rhs: u32,
    pub rule: ConvRule,
    pub p: u32,
    pub q: u32,
    pub aux: u32,
}

impl ConvRow {
    pub fn refl(e: u32) -> Self {
        ConvRow { lhs: e, rhs: e, rule: ConvRule::Refl, p: 0, q: 0, aux: 0 }
    }
    pub fn pack(&self) -> Row {
        Row { w0: self.lhs as u64 | (self.rhs as u64) << 32, w1: self.rule as u64 }
    }
}

/// The public constants the conversion rows consult.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ConvEnv {
    /// Monomorphic definitions `(name, value handle)` (`Env.defnVal? c = some ([], v)`).
    pub defs: Vec<(u32, u32)>,
    /// `Env.natIds = some (Nat, Nat.zero, Nat.succ)`.
    pub nat_ids: Option<(u32, u32, u32)>,
}

/// Check every conversion row natively: the rule the circuit enforces per row.
pub fn check_conv_table(
    levels: &[Row],
    exprs: &[Row],
    subst: &[SubstRow],
    env: &ConvEnv,
    conv: &[ConvRow],
) -> Result<(), ZkLeanError> {
    let ex = |h: u32| exprs.get(h as usize).copied();
    let nil = |h: u64| levels.get(h as usize).is_some_and(|r| r.tag() == 5);
    for (k, row) in conv.iter().enumerate() {
        let bad = || cert_err(format!("conversion row {k} {row:?} fails its rule"));
        let (Some(l), Some(r)) = (ex(row.lhs), ex(row.rhs)) else { return bad() };
        let prem = |i: u32| -> Option<ConvRow> { ((i as usize) < k).then(|| conv[i as usize]) };
        let ok = match row.rule {
            ConvRule::Refl => row.lhs == row.rhs,
            ConvRule::Symm => prem(row.p).is_some_and(|p| p.lhs == row.rhs && p.rhs == row.lhs),
            ConvRule::Trans => match (prem(row.p), prem(row.q)) {
                (Some(p), Some(q)) => p.lhs == row.lhs && q.rhs == row.rhs && p.rhs == q.lhs,
                _ => false,
            },
            ConvRule::Beta => {
                let x = ex(l.a() as u32);
                l.tag() == tag::APP
                    && x.is_some_and(|x| {
                        x.tag() == tag::LAM
                            && subst.get(row.aux as usize)
                                == Some(&SubstRow { src: x.b() as u32, cut: 0, arg: l.b() as u32, dst: row.rhs })
                    })
            }
            ConvRule::ZetaLet => {
                l.tag() == tag::LET
                    && subst.get(row.aux as usize) == Some(&SubstRow { src: l.c() as u32, cut: 0, arg: l.b() as u32, dst: row.rhs })
            }
            ConvRule::CongApp | ConvRule::CongLam | ConvRule::CongForall => {
                let t = match row.rule {
                    ConvRule::CongApp => tag::APP,
                    ConvRule::CongLam => tag::LAM,
                    _ => tag::FORALL,
                };
                l.tag() == t
                    && r.tag() == t
                    && prem(row.p).is_some_and(|p| p.lhs as u64 == l.a() && p.rhs as u64 == r.a())
                    && prem(row.q).is_some_and(|q| q.lhs as u64 == l.b() && q.rhs as u64 == r.b())
            }
            ConvRule::CongProj => {
                l.tag() == tag::PROJ
                    && r.tag() == tag::PROJ
                    && l.a() == r.a()
                    && l.b() == r.b()
                    && prem(row.p).is_some_and(|p| p.lhs as u64 == l.c() && p.rhs as u64 == r.c())
            }
            ConvRule::Delta => {
                l.tag() == tag::CONST && nil(l.b()) && env.defs.get(row.aux as usize) == Some(&(l.a() as u32, row.rhs))
            }
            ConvRule::NatLitZero => env.nat_ids.is_some_and(|(_, z, _)| {
                l.tag() == tag::LIT && l.a() == 0 && l.b() == 0 && r.tag() == tag::CONST && r.a() == z as u64 && nil(r.b())
            }),
            ConvRule::NatLitSucc => env.nat_ids.is_some_and(|(_, _, sc)| {
                let (Some(c), Some(n)) = (ex(r.a() as u32), ex(r.b() as u32)) else { return false };
                let (vl, vn) = (l.a() + (l.b() << 32), n.a() + (n.b() << 32));
                l.tag() == tag::LIT
                    && r.tag() == tag::APP
                    && c.tag() == tag::CONST
                    && c.a() == sc as u64
                    && nil(c.b())
                    && n.tag() == tag::LIT
                    && vn.checked_add(1) == Some(vl)
            }),
        };
        if !ok {
            return bad();
        }
    }
    Ok(())
}

// ================================================================================================
// Tree certificates (`ConvCert.checkConv`) and environments (`InductiveSynth.Env`)
// ================================================================================================

/// `RecRule`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RecRule {
    pub ctor: u32,
    pub nfields: usize,
    pub rhs: Expr,
}

/// `RecInfo`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RecInfo {
    pub ind: u32,
    pub nparams: usize,
    pub nmotives: usize,
    pub nminors: usize,
    pub nindices: usize,
    pub rules: Vec<RecRule>,
    pub large_elim: bool,
}

/// `IndInfo`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IndInfo {
    pub nparams: usize,
    pub nindices: usize,
    pub ctors: Vec<u32>,
    pub block: Vec<u32>,
    pub is_rec: bool,
    pub result_level: Level,
    pub field_prop: Vec<bool>,
}

/// `ConstKind`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ConstKind {
    Defn(Expr),
    Thm(Expr),
    Induct(IndInfo),
    Ctor { ind: u32, cidx: usize, nparams: usize, nfields: usize },
    Recursor(RecInfo),
}

/// `ConstInfo`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConstInfo {
    pub name: u32,
    pub lparams: Vec<u32>,
    pub ty: Expr,
    pub kind: ConstKind,
}

/// `InductiveSynth.Env`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Env {
    pub consts: Vec<ConstInfo>,
    pub nat_ids: Option<(u32, u32, u32)>,
}

impl Env {
    /// `Env.find?`.
    pub fn find(&self, c: u32) -> Option<&ConstInfo> {
        self.consts.iter().find(|ci| ci.name == c)
    }
    /// `Env.defnVal?`.
    pub fn defn_val(&self, c: u32) -> Option<(&[u32], &Expr)> {
        match self.find(c) {
            Some(ConstInfo { lparams, kind: ConstKind::Defn(v), .. }) => Some((lparams, v)),
            _ => None,
        }
    }
    /// `Env.recInfo?`.
    pub fn rec_info(&self, c: u32) -> Option<(&[u32], &RecInfo)> {
        match self.find(c) {
            Some(ConstInfo { lparams, kind: ConstKind::Recursor(r), .. }) => Some((lparams, r)),
            _ => None,
        }
    }
    /// `Env.structInfo?`.
    pub fn struct_info(&self, s: u32) -> Option<(&IndInfo, u32)> {
        match self.find(s) {
            Some(ConstInfo { kind: ConstKind::Induct(i), .. }) => match i.ctors.as_slice() {
                [k] if i.nindices == 0 && !i.is_rec => Some((i, *k)),
                _ => None,
            },
            _ => None,
        }
    }
}

/// `LDecl`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LDecl {
    CDecl(u32, Expr),
    LDecl(u32, Expr, Expr),
}

impl LDecl {
    fn id(&self) -> u32 {
        match self {
            LDecl::CDecl(x, _) | LDecl::LDecl(x, _, _) => *x,
        }
    }
}

/// `ConvCert` without `etaLam` and `proofIrrel` (which carry `TyCert` typing premises).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ConvCert {
    Refl(Expr),
    Symm(Box<ConvCert>),
    Trans(Box<ConvCert>, Box<ConvCert>),
    Beta(Expr, Expr, Expr),
    Delta(u32, Vec<Level>),
    ZetaLet(Expr, Expr, Expr),
    ZetaFVar(u32),
    Iota { r: u32, us: Vec<Level>, pre: Vec<Expr>, ctor: u32, cus: Vec<Level>, cargs: Vec<Expr>, extra: Vec<Expr> },
    ProjStruct { s: u32, i: u32, ctor: u32, cus: Vec<Level>, cargs: Vec<Expr> },
    NatLitSucc(u64),
    NatLitZero,
    SortEq(Level, Level),
    ConstLevels(u32, Vec<Level>, Vec<Level>),
    CongApp(Box<ConvCert>, Box<ConvCert>),
    CongLam(u32, Box<ConvCert>, Box<ConvCert>),
    CongForall(u32, Box<ConvCert>, Box<ConvCert>),
    CongProj(u32, u32, Box<ConvCert>),
}

/// `ConvCert.checkConv` (`ctx` newest first, as `LCtx`). `natLitSucc n` with `n + 1 ≥ 2^64` is
/// refused (the Rust literal is `u64`).
pub fn check_conv(env: &Env, ctx: &[LDecl], c: &ConvCert) -> Option<(Expr, Expr)> {
    let fresh = |x: u32| ctx.iter().all(|d| d.id() != x);
    match c {
        ConvCert::Refl(e) => Some((e.clone(), e.clone())),
        ConvCert::Symm(c) => check_conv(env, ctx, c).map(|(a, b)| (b, a)),
        ConvCert::Trans(c1, c2) => {
            let p = check_conv(env, ctx, c1)?;
            let q = check_conv(env, ctx, c2)?;
            (p.1 == q.0).then_some((p.0, q.1))
        }
        ConvCert::Beta(ty, b, a) => Some((Expr::app(Expr::lam(ty.clone(), b.clone()), a.clone()), b.inst1(a))),
        ConvCert::Delta(cn, us) => {
            let (lps, v) = env.defn_val(*cn)?;
            (us.len() == lps.len()).then(|| (Expr::Const(*cn, us.clone()), v.inst_levels(lps, us)))
        }
        ConvCert::ZetaLet(ty, v, b) => Some((Expr::let_e(ty.clone(), v.clone(), b.clone()), b.inst1(v))),
        ConvCert::ZetaFVar(x) => match ctx.iter().find(|d| d.id() == *x) {
            Some(LDecl::LDecl(y, _, v)) if y == x => Some((Expr::FVar(*x), v.clone())),
            _ => None,
        },
        ConvCert::Iota { r, us, pre, ctor, cus, cargs, extra } => {
            let (lps, ri) = env.rec_info(*r)?;
            let rule = ri.rules.iter().find(|rr| rr.ctor == *ctor)?;
            let ok = us.len() == lps.len()
                && pre.len() == ri.nparams + ri.nmotives + ri.nminors + ri.nindices
                && cargs.len() == ri.nparams + rule.nfields;
            if !ok {
                return None;
            }
            let mut largs = pre.clone();
            largs.push(Expr::mk_apps(Expr::Const(*ctor, cus.clone()), cargs));
            largs.extend(extra.iter().cloned());
            let mut rargs: Vec<Expr> = pre[..ri.nparams + ri.nmotives + ri.nminors].to_vec();
            rargs.extend(cargs[ri.nparams..].iter().cloned());
            rargs.extend(extra.iter().cloned());
            Some((Expr::mk_apps(Expr::Const(*r, us.clone()), &largs), Expr::mk_apps(rule.rhs.inst_levels(lps, us), &rargs)))
        }
        ConvCert::ProjStruct { s, i, ctor, cus, cargs } => {
            let (info, k) = env.struct_info(*s)?;
            if k != *ctor {
                return None;
            }
            let f = cargs.get(info.nparams + *i as usize)?;
            Some((Expr::Proj(*s, *i, Box::new(Expr::mk_apps(Expr::Const(*ctor, cus.clone()), cargs))), f.clone()))
        }
        ConvCert::NatLitSucc(n) => {
            let (_, _, sc) = env.nat_ids?;
            Some((Expr::Lit(n.checked_add(1)?), Expr::app(Expr::Const(sc, vec![]), Expr::Lit(*n))))
        }
        ConvCert::NatLitZero => {
            let (_, z, _) = env.nat_ids?;
            Some((Expr::Lit(0), Expr::Const(z, vec![])))
        }
        ConvCert::SortEq(u, v) => u.equiv(v).then(|| (Expr::Sort(u.clone()), Expr::Sort(v.clone()))),
        ConvCert::ConstLevels(cn, us, vs) => {
            level_equiv_list(us, vs).then(|| (Expr::Const(*cn, us.clone()), Expr::Const(*cn, vs.clone())))
        }
        ConvCert::CongApp(c1, c2) => {
            let p = check_conv(env, ctx, c1)?;
            let q = check_conv(env, ctx, c2)?;
            Some((Expr::app(p.0, q.0), Expr::app(p.1, q.1)))
        }
        ConvCert::CongLam(x, c1, c2) | ConvCert::CongForall(x, c1, c2) => {
            let p = check_conv(env, ctx, c1)?;
            let mut ctx2 = vec![LDecl::CDecl(*x, p.0.clone())];
            ctx2.extend(ctx.iter().cloned());
            let q = check_conv(env, &ctx2, c2)?;
            if !fresh(*x) {
                return None;
            }
            let (b, b2) = (q.0.abstract_at(*x, 0), q.1.abstract_at(*x, 0));
            Some(if matches!(c, ConvCert::CongLam(..)) {
                (Expr::lam(p.0, b), Expr::lam(p.1, b2))
            } else {
                (Expr::pi(p.0, b), Expr::pi(p.1, b2))
            })
        }
        ConvCert::CongProj(s, i, c) => {
            check_conv(env, ctx, c).map(|(a, b)| (Expr::Proj(*s, *i, Box::new(a)), Expr::Proj(*s, *i, Box::new(b))))
        }
    }
}

// ================================================================================================
// Certificate builder
// ================================================================================================

/// A complete certificate: both arenas (public prefix first), the substitution and lift tables
/// with their links, and the conversion rows (the last one is the goal).
#[derive(Clone, Debug, Default)]
pub struct ZkLeanCert {
    pub levels: Vec<Row>,
    pub exprs: Vec<Row>,
    pub subst: Vec<SubstRow>,
    pub subst_wit: Vec<SubstWitness>,
    pub lift: Vec<SubstRow>,
    pub lift_wit: Vec<SubstWitness>,
    pub conv: Vec<ConvRow>,
}

/// Builds a [`ZkLeanCert`] and its [`ZkLeanPublic`].
#[derive(Clone, Debug, Default)]
pub struct CertBuilder {
    pub arena: ArenaBuilder,
    pub st: SubstTables,
    pub conv: Vec<ConvRow>,
    pub env: ConvEnv,
    public_levels: usize,
    public_exprs: usize,
}

impl CertBuilder {
    pub fn new(env: ConvEnv) -> Self {
        Self { env, ..Self::default() }
    }

    /// Everything interned so far is the public prefix.
    pub fn seal_public(&mut self) {
        self.public_levels = self.arena.levels.len();
        self.public_exprs = self.arena.exprs.len();
    }

    fn push(&mut self, r: ConvRow) -> usize {
        self.conv.push(r);
        self.conv.len() - 1
    }

    fn get(&self, i: usize) -> Result<ConvRow, ZkLeanError> {
        self.conv.get(i).copied().ok_or_else(|| ZkLeanError::Cert(format!("no conversion row {i}")))
    }

    pub fn refl(&mut self, e: u32) -> usize {
        self.push(ConvRow::refl(e))
    }

    pub fn symm(&mut self, p: usize) -> Result<usize, ZkLeanError> {
        let pr = self.get(p)?;
        Ok(self.push(ConvRow { lhs: pr.rhs, rhs: pr.lhs, rule: ConvRule::Symm, p: p as u32, q: 0, aux: 0 }))
    }

    pub fn trans(&mut self, p: usize, q: usize) -> Result<usize, ZkLeanError> {
        let (pr, qr) = (self.get(p)?, self.get(q)?);
        if pr.rhs != qr.lhs {
            return cert_err("trans: middle terms differ");
        }
        Ok(self.push(ConvRow { lhs: pr.lhs, rhs: qr.rhs, rule: ConvRule::Trans, p: p as u32, q: q as u32, aux: 0 }))
    }

    /// `beta` at the handle `lhs = app (lam ty b) a`.
    pub fn beta(&mut self, lhs: u32) -> Result<usize, ZkLeanError> {
        let l = self.arena.row(lhs);
        let x = self.arena.row(l.a() as u32);
        if l.tag() != tag::APP || x.tag() != tag::LAM {
            return cert_err("beta: not a redex");
        }
        let s = self.st.inst(&mut self.arena, 0, l.b() as u32, x.b() as u32)?;
        let rhs = self.st.subst[s as usize].dst;
        Ok(self.push(ConvRow { lhs, rhs, rule: ConvRule::Beta, p: 0, q: 0, aux: s }))
    }

    /// `zetaLet` at the handle `lhs = letE ty v b`.
    pub fn zeta_let(&mut self, lhs: u32) -> Result<usize, ZkLeanError> {
        let l = self.arena.row(lhs);
        if l.tag() != tag::LET {
            return cert_err("zetaLet: not a let");
        }
        let s = self.st.inst(&mut self.arena, 0, l.b() as u32, l.c() as u32)?;
        let rhs = self.st.subst[s as usize].dst;
        Ok(self.push(ConvRow { lhs, rhs, rule: ConvRule::ZetaLet, p: 0, q: 0, aux: s }))
    }

    /// `congApp` / `congLam` / `congForall` from premises `p` (function or domain) and `q`.
    pub fn cong(&mut self, rule: ConvRule, p: usize, q: usize) -> Result<usize, ZkLeanError> {
        let t = match rule {
            ConvRule::CongApp => tag::APP,
            ConvRule::CongLam => tag::LAM,
            ConvRule::CongForall => tag::FORALL,
            _ => return cert_err("cong: not a congruence rule"),
        };
        let (pr, qr) = (self.get(p)?, self.get(q)?);
        let lhs = self.arena.node(t, pr.lhs as u64, qr.lhs as u64, 0)?;
        let rhs = self.arena.node(t, pr.rhs as u64, qr.rhs as u64, 0)?;
        Ok(self.push(ConvRow { lhs, rhs, rule, p: p as u32, q: q as u32, aux: 0 }))
    }

    pub fn cong_proj(&mut self, s: u32, i: u32, p: usize) -> Result<usize, ZkLeanError> {
        let pr = self.get(p)?;
        let lhs = self.arena.node(tag::PROJ, s as u64, i as u64, pr.lhs as u64)?;
        let rhs = self.arena.node(tag::PROJ, s as u64, i as u64, pr.rhs as u64)?;
        Ok(self.push(ConvRow { lhs, rhs, rule: ConvRule::CongProj, p: p as u32, q: 0, aux: 0 }))
    }

    /// `delta` of the monomorphic definition `c` (its value must be interned and listed in
    /// [`ConvEnv::defs`]).
    pub fn delta(&mut self, c: u32) -> Result<usize, ZkLeanError> {
        let Some(i) = self.env.defs.iter().position(|d| d.0 == c) else { return cert_err("delta: no monomorphic definition") };
        let lhs = self.arena.expr(&Expr::Const(c, vec![]))?;
        let rhs = self.env.defs[i].1;
        Ok(self.push(ConvRow { lhs, rhs, rule: ConvRule::Delta, p: 0, q: 0, aux: i as u32 }))
    }

    pub fn nat_lit_zero(&mut self) -> Result<usize, ZkLeanError> {
        let Some((_, z, _)) = self.env.nat_ids else { return cert_err("no natIds") };
        let lhs = self.arena.expr(&Expr::Lit(0))?;
        let rhs = self.arena.expr(&Expr::Const(z, vec![]))?;
        Ok(self.push(ConvRow { lhs, rhs, rule: ConvRule::NatLitZero, p: 0, q: 0, aux: 0 }))
    }

    pub fn nat_lit_succ(&mut self, n: u64) -> Result<usize, ZkLeanError> {
        let Some((_, _, sc)) = self.env.nat_ids else { return cert_err("no natIds") };
        let Some(n1) = n.checked_add(1) else { return cert_err("literal overflow") };
        let lhs = self.arena.expr(&Expr::Lit(n1))?;
        let rhs = self.arena.expr(&Expr::app(Expr::Const(sc, vec![]), Expr::Lit(n)))?;
        Ok(self.push(ConvRow { lhs, rhs, rule: ConvRule::NatLitSucc, p: 0, q: 0, aux: 0 }))
    }

    /// Flatten a tree certificate of the in-circuit subset into conversion rows; the returned row
    /// has the `(lhs, rhs)` of `check_conv` on the tree (interned).
    pub fn flatten(&mut self, c: &ConvCert) -> Result<usize, ZkLeanError> {
        match c {
            ConvCert::Refl(e) => {
                let h = self.arena.expr(e)?;
                Ok(self.refl(h))
            }
            ConvCert::Symm(c) => {
                let p = self.flatten(c)?;
                self.symm(p)
            }
            ConvCert::Trans(c1, c2) => {
                let (p, q) = (self.flatten(c1)?, self.flatten(c2)?);
                self.trans(p, q)
            }
            ConvCert::Beta(ty, b, a) => {
                let h = self.arena.expr(&Expr::app(Expr::lam(ty.clone(), b.clone()), a.clone()))?;
                self.beta(h)
            }
            ConvCert::ZetaLet(ty, v, b) => {
                let h = self.arena.expr(&Expr::let_e(ty.clone(), v.clone(), b.clone()))?;
                self.zeta_let(h)
            }
            ConvCert::Delta(cn, us) if us.is_empty() => self.delta(*cn),
            ConvCert::NatLitZero => self.nat_lit_zero(),
            ConvCert::NatLitSucc(n) => self.nat_lit_succ(*n),
            ConvCert::CongApp(c1, c2) => {
                let (p, q) = (self.flatten(c1)?, self.flatten(c2)?);
                self.cong(ConvRule::CongApp, p, q)
            }
            ConvCert::CongProj(s, i, c) => {
                let p = self.flatten(c)?;
                self.cong_proj(*s, *i, p)
            }
            other => cert_err(format!("no flat in-circuit row for {other:?}")),
        }
    }

    /// The certificate and statement with conversion row `goal` as the goal. The goal row is moved
    /// to the end of the table by [`ZkLeanCertProver`] (rows are only referenced by later rows).
    pub fn finish(mut self, goal: usize) -> Result<(ZkLeanPublic, ZkLeanCert), ZkLeanError> {
        if goal + 1 != self.conv.len() {
            // Every row is referenced only by later rows, so the rows after the goal are dropped.
            self.conv.truncate(goal + 1);
        }
        let g = self.conv[goal];
        if g.lhs as usize >= self.public_exprs || g.rhs as usize >= self.public_exprs {
            return cert_err("goal handles must be in the public prefix");
        }
        let cert = ZkLeanCert {
            levels: self.arena.levels.clone(),
            exprs: self.arena.exprs.clone(),
            subst: self.st.subst.clone(),
            subst_wit: self.st.subst_wit.clone(),
            lift: self.st.lift.clone(),
            lift_wit: self.st.lift_wit.clone(),
            conv: self.conv.clone(),
        };
        let public = ZkLeanPublic {
            level_rows: self.arena.levels[..self.public_levels].to_vec(),
            expr_rows: self.arena.exprs[..self.public_exprs].to_vec(),
            env: self.env.clone(),
            goal_lhs: g.lhs,
            goal_rhs: g.rhs,
            shape: ZkLeanShape::fit(&cert),
        };
        Ok((public, cert))
    }
}

/// Check a whole certificate natively against its statement: arenas (`decodeLevels`,
/// `decodeArena`), public prefix, substitution / lift / conversion rows, goal.
pub fn check_cert(public: &ZkLeanPublic, cert: &ZkLeanCert) -> Result<(), ZkLeanError> {
    let lv = decode_levels(&cert.levels).ok_or_else(|| ZkLeanError::Cert("level arena rejected".into()))?;
    decode_arena(&lv, &cert.exprs).ok_or_else(|| ZkLeanError::Cert("expression arena rejected".into()))?;
    if !cert.levels.starts_with(&public.level_rows) || !cert.exprs.starts_with(&public.expr_rows) {
        return cert_err("public prefix mismatch");
    }
    check_subst_tables(&cert.exprs, &cert.subst, &cert.lift)?;
    check_conv_table(&cert.levels, &cert.exprs, &cert.subst, &public.env, &cert.conv)?;
    match cert.conv.last() {
        Some(g) if g.lhs == public.goal_lhs && g.rhs == public.goal_rhs => Ok(()),
        _ => cert_err("last conversion row is not the goal"),
    }
}

// ================================================================================================
// Statement
// ================================================================================================

const N_TAB: usize = 6;
const TAB_NAMES: [&str; N_TAB] = ["lvl", "expr", "subst", "lift", "conv", "defs"];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(usize)]
enum Tab {
    Lvl = 0,
    Expr = 1,
    Subst = 2,
    Lift = 3,
    Conv = 4,
    Defs = 5,
}

/// Table capacities: table `t` has `2^log_rows[t]` rows (`2^(log_rows[t] + 1)` arena entries) for
/// level, expression, substitution, lift and conversion rows.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ZkLeanShape {
    pub log_rows: [u8; 5],
}

fn ceil_log2(n: usize) -> u8 {
    n.max(1).next_power_of_two().trailing_zeros() as u8
}

impl ZkLeanShape {
    /// The smallest capacities holding `cert`.
    pub fn fit(cert: &ZkLeanCert) -> Self {
        ZkLeanShape {
            log_rows: [
                ceil_log2(cert.levels.len()),
                ceil_log2(cert.exprs.len()),
                ceil_log2(cert.subst.len()),
                ceil_log2(cert.lift.len()),
                ceil_log2(cert.conv.len()),
            ],
        }
    }
}

/// The public statement: `goal_lhs ≡ goal_rhs` in the environment whose rows are the public
/// prefixes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZkLeanPublic {
    /// Public prefix of the level arena.
    pub level_rows: Vec<Row>,
    /// Public prefix of the expression arena (environment rows and the rows of both goal sides).
    pub expr_rows: Vec<Row>,
    pub env: ConvEnv,
    pub goal_lhs: u32,
    /// The theorem type `T`.
    pub goal_rhs: u32,
    pub shape: ZkLeanShape,
}

const STATEMENT_TAG: &[u8] = b"panzk-zklean/statement/v1";

impl ZkLeanPublic {
    /// Canonical encoding.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = STATEMENT_TAG.to_vec();
        let u64s = |out: &mut Vec<u8>, xs: &mut dyn Iterator<Item = u64>| {
            for x in xs {
                out.extend_from_slice(&x.to_le_bytes());
            }
        };
        u64s(&mut out, &mut [self.level_rows.len() as u64, self.expr_rows.len() as u64, self.env.defs.len() as u64].into_iter());
        u64s(&mut out, &mut self.level_rows.iter().flat_map(|r| [r.w0, r.w1]));
        u64s(&mut out, &mut self.expr_rows.iter().flat_map(|r| [r.w0, r.w1]));
        u64s(&mut out, &mut self.env.defs.iter().map(|&(c, v)| c as u64 | (v as u64) << 32));
        match self.env.nat_ids {
            Some((a, b, c)) => {
                out.push(1);
                u64s(&mut out, &mut [a as u64, b as u64, c as u64].into_iter());
            }
            None => out.push(0),
        }
        u64s(&mut out, &mut [self.goal_lhs as u64, self.goal_rhs as u64].into_iter());
        out.extend_from_slice(&self.shape.log_rows);
        out
    }

    /// The [`Digest50`] commitment to the statement (bound into the proof transcript).
    pub fn digest(&self) -> Digest50 {
        hash_leaf(&self.to_bytes())
    }

    fn log_rows(&self, t: Tab) -> usize {
        match t {
            Tab::Defs => ceil_log2(self.env.defs.len()) as usize,
            _ => self.shape.log_rows[t as usize] as usize,
        }
    }

    fn validate(&self) -> Result<(), ZkLeanError> {
        let bad = |m: &str| Err(ZkLeanError::Statement(m.into()));
        if self.shape.log_rows.iter().any(|&l| l > 24) {
            return bad("capacity too large");
        }
        if self.level_rows.len() > 1 << self.log_rows(Tab::Lvl) || self.expr_rows.len() > 1 << self.log_rows(Tab::Expr) {
            return bad("public prefix exceeds capacity");
        }
        if self.goal_lhs as usize >= self.expr_rows.len() || self.goal_rhs as usize >= self.expr_rows.len() {
            return bad("goal handles outside the public prefix");
        }
        if self.env.defs.iter().any(|&(_, v)| v as usize >= self.expr_rows.len()) {
            return bad("definition value outside the public prefix");
        }
        Ok(())
    }
}

// ================================================================================================
// The circuit
// ================================================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Pos {
    /// Bit of a word-system word.
    Word(usize, u8),
    /// Bit of an arena entry.
    Arena(Tab, usize, u8),
    /// Bit of the value of a read.
    QVal(Tab, usize, u8),
    /// Bit of the address of a read.
    QAddr(Tab, usize, u8),
}

enum Addr {
    /// Handle bits (least significant first), wired to the address.
    Bits(Vec<Pos>),
    /// A private handle, not wired.
    Free(u64),
    /// The same handle as an earlier read of the same table.
    Same(usize),
}

fn wl(w: usize) -> WordLin {
    WordLin::word(w)
}
fn kc(c: u64) -> WordLin {
    WordLin::from_const(c)
}
fn xr(a: WordLin, b: WordLin) -> WordLin {
    a.xor_with(&b)
}
fn xs(parts: &[WordLin]) -> WordLin {
    parts.iter().fold(WordLin::zero(), |acc, p| acc.xor_with(p))
}
fn nt(a: WordLin) -> WordLin {
    xr(a, kc(!0))
}
/// Apply `op` to a form whose terms are unshifted words.
fn sh(a: &WordLin, op: ShiftOp) -> WordLin {
    WordLin {
        terms: a
            .terms
            .iter()
            .map(|&(w, o)| {
                assert_eq!(o, ShiftOp::Id, "shift of a shifted term");
                (w, op)
            })
            .collect(),
        constant: op.apply(a.constant),
    }
}
fn lo(a: WordLin) -> WordLin {
    sh(&a, ShiftOp::Srl(32))
}
fn hi(a: WordLin) -> WordLin {
    sh(&a, ShiftOp::Sll(32))
}
/// Two 0/1 masks packed into the low and high 32-bit halves.
fn halves(a: WordLin, b: WordLin) -> WordLin {
    xr(lo(a), hi(b))
}

fn ab(t: Tab, e: usize, from: u8, to: u8) -> Vec<Pos> {
    (from..to).map(|b| Pos::Arena(t, e, b)).collect()
}
fn qv(t: Tab, q: usize, from: u8, to: u8) -> Vec<Pos> {
    (from..to).map(|b| Pos::QVal(t, q, b)).collect()
}
fn wb(w: usize, from: u8, to: u8) -> Vec<Pos> {
    (from..to).map(|b| Pos::Word(w, b)).collect()
}

/// Circuit under construction. In the verifier the arenas are zero and the witness words carry
/// no meaning; the structure (rows, words, wires, reads) depends only on the statement.
struct Cb {
    log_k: [usize; N_TAB],
    ent: Vec<Vec<u64>>,
    qaddr: Vec<Vec<usize>>,
    vals: Vec<u64>,
    rows: Vec<BitAndEntry>,
    labels: Vec<(&'static str, usize)>,
    eqs: Vec<(Pos, Pos)>,
    fixes: Vec<(Pos, bool)>,
    label: (&'static str, usize),
}

impl Cb {
    fn hb(&self, t: Tab) -> usize {
        self.log_k[t as usize] - 1
    }

    fn bit(&self, p: Pos) -> bool {
        match p {
            Pos::Word(w, b) => (self.vals[w] >> b) & 1 == 1,
            Pos::Arena(t, e, b) => (self.ent[t as usize][e] >> b) & 1 == 1,
            Pos::QVal(t, q, b) => (self.ent[t as usize][self.qaddr[t as usize][q]] >> b) & 1 == 1,
            Pos::QAddr(t, q, b) => (self.qaddr[t as usize][q] >> b) & 1 == 1,
        }
    }

    fn fix(&mut self, p: Pos, v: bool) {
        self.fixes.push((p, v));
    }

    fn new_word(&mut self, v: u64) -> usize {
        self.vals.push(v);
        self.vals.len() - 1
    }

    fn ev(&self, l: &WordLin) -> u64 {
        l.eval(&self.vals)
    }

    fn push(&mut self, a: WordLin, b: WordLin, c: WordLin) {
        self.rows.push(BitAndEntry { a, b, c });
        self.labels.push(self.label);
    }

    /// New word `a & b`.
    fn and(&mut self, a: WordLin, b: WordLin) -> usize {
        let v = self.ev(&a) & self.ev(&b);
        let w = self.new_word(v);
        self.push(a, b, wl(w));
        w
    }

    /// `a & b == c`.
    fn assert_and(&mut self, a: WordLin, b: WordLin, c: WordLin) {
        self.push(a, b, c);
    }

    /// `x & g == 0`: `x` vanishes where the mask `g` is set.
    fn gated_zero(&mut self, x: WordLin, g: WordLin) {
        self.push(x, g, WordLin::zero());
    }

    /// `l == 0`.
    fn assert_zero(&mut self, l: WordLin) {
        self.push(WordLin::zero(), WordLin::zero(), l);
    }

    /// A form with unshifted terms equal to `l`.
    fn plain(&mut self, l: WordLin) -> WordLin {
        if l.terms.iter().all(|&(_, op)| op == ShiftOp::Id) {
            return l;
        }
        let v = self.ev(&l);
        let w = self.new_word(v);
        self.assert_zero(xr(wl(w), l));
        wl(w)
    }

    /// One row forcing `s = x + y` (mod `2^64` for `Sll(1)`, per 32-bit half for `Sll32(1)`): with
    /// `cin = x ^ y ^ s`, `(x ^ cin) << 1 & (y ^ cin) << 1 == cin << 1 ^ cin` forces `cin` to be
    /// the carry vector of `x + y` (bit 0 of each half zero, `cin_{i+1} = maj(x_i, y_i, cin_i)`).
    fn add_row(&mut self, x: WordLin, y: WordLin, s: WordLin, op: ShiftOp) {
        let (x, y, s) = (self.plain(x), self.plain(y), self.plain(s));
        let cin = xs(&[x.clone(), y.clone(), s]);
        let a = sh(&xr(x, cin.clone()), op);
        let b = sh(&xr(y, cin.clone()), op);
        let c = xr(sh(&cin, op), cin);
        self.push(a, b, c);
    }

    fn add64(&mut self, x: WordLin, y: WordLin) -> usize {
        let v = self.ev(&x).wrapping_add(self.ev(&y));
        let s = self.new_word(v);
        self.add_row(x, y, wl(s), ShiftOp::Sll(1));
        s
    }

    fn assert_add64(&mut self, x: WordLin, y: WordLin, s: WordLin) {
        self.add_row(x, y, s, ShiftOp::Sll(1));
    }

    /// New word `d` with `x + d == s` (mod `2^64`).
    fn sub64(&mut self, x: WordLin, s: WordLin) -> usize {
        let v = self.ev(&s).wrapping_sub(self.ev(&x));
        let d = self.new_word(v);
        self.add_row(x, wl(d), s, ShiftOp::Sll(1));
        d
    }

    /// New word `d` with `x + d == s` per 32-bit half.
    fn sub32x2(&mut self, x: WordLin, s: WordLin) -> usize {
        let (xv, sv) = (self.ev(&x), self.ev(&s));
        let lo32 = (sv as u32).wrapping_sub(xv as u32) as u64;
        let hi32 = ((sv >> 32) as u32).wrapping_sub((xv >> 32) as u32) as u64;
        let d = self.new_word(lo32 | hi32 << 32);
        self.add_row(x, wl(d), s, ShiftOp::Sll32(1));
        d
    }

    /// `max(d, 0)` for `|d| < 2^63`.
    fn relu(&mut self, d: usize) -> usize {
        self.and(wl(d), nt(sh(&wl(d), ShiftOp::Sar(63))))
    }

    /// `max(x, y)` for `|x|, |y| < 2^62`: `x + relu(y - x)`.
    fn max2(&mut self, x: WordLin, y: WordLin) -> usize {
        let x = self.plain(x);
        let d = self.sub64(x.clone(), y);
        let r = self.relu(d);
        self.add64(x, wl(r))
    }

    /// A word whose low `src.len()` bits are wired to `src` and whose other bits are zero.
    fn field(&mut self, src: &[Pos]) -> usize {
        let v = src.iter().enumerate().fold(0u64, |acc, (i, &p)| acc | (self.bit(p) as u64) << i);
        let w = self.new_word(v);
        for (i, &p) in src.iter().enumerate() {
            self.eqs.push((Pos::Word(w, i as u8), p));
        }
        for i in src.len()..64 {
            self.fix(Pos::Word(w, i as u8), false);
        }
        w
    }

    /// A word all of whose 64 bits are wired to the bit `p` (`0` or `!0`).
    fn bcast(&mut self, p: Pos) -> usize {
        let w = self.new_word(if self.bit(p) { !0 } else { 0 });
        for i in 0..64 {
            self.eqs.push((Pos::Word(w, i), p));
        }
        w
    }

    /// A private `0` / `!0` mask (all bits equal).
    fn choice(&mut self, on: bool) -> usize {
        let w = self.new_word(if on { !0 } else { 0 });
        self.assert_zero(xr(wl(w), sh(&wl(w), ShiftOp::Rotr64(1))));
        w
    }

    /// A private word below `2^32`.
    fn clean32(&mut self, v: u32) -> usize {
        let w = self.new_word(v as u64);
        for i in 32..64 {
            self.fix(Pos::Word(w, i), false);
        }
        w
    }

    /// Read entry `2 h + sel` of table `t`, `h` given by `src`.
    fn read(&mut self, t: Tab, src: Addr, sel: usize) -> usize {
        let ti = t as usize;
        let hb = self.hb(t);
        let handle = match &src {
            Addr::Bits(ps) => {
                assert!(ps.len() >= hb);
                (0..hb).fold(0usize, |acc, i| acc | (self.bit(ps[i]) as usize) << i)
            }
            Addr::Free(h) => (*h as usize) & ((1usize << hb) - 1),
            Addr::Same(q) => self.qaddr[ti][*q] >> 1,
        };
        let q = self.qaddr[ti].len();
        self.qaddr[ti].push(handle << 1 | sel);
        self.fix(Pos::QAddr(t, q, 0), sel == 1);
        match src {
            Addr::Bits(ps) => (0..hb).for_each(|i| self.eqs.push((Pos::QAddr(t, q, i as u8 + 1), ps[i]))),
            Addr::Same(q2) => (0..hb).for_each(|i| self.eqs.push((Pos::QAddr(t, q, i as u8 + 1), Pos::QAddr(t, q2, i as u8 + 1)))),
            Addr::Free(_) => {}
        }
        q
    }

    /// `a ≤ k - 1` in both 32-bit halves of `g` (`k ≥ 1`, `k ≤ 2^31`): `g + d = (k-1, k-1)` per half
    /// with bits 31 and 63 of `g` and `d` zero, so no half wraps.
    fn halves_below(&mut self, g: usize, k: usize) {
        let t = (k as u64 - 1) * 0x1_0000_0001;
        let d = self.sub32x2(wl(g), kc(t));
        for w in [g, d] {
            self.fix(Pos::Word(w, 31), false);
            self.fix(Pos::Word(w, 63), false);
        }
    }
}

/// The level row `h` (`decodeLevelRow`).
fn level_row(cb: &mut Cb, h: usize) {
    cb.label = ("level", h);
    let (e0, e1) = (2 * h, 2 * h + 1);
    for b in 3..32 {
        cb.fix(Pos::Arena(Tab::Lvl, e0, b), false);
    }
    for b in 32..64 {
        cb.fix(Pos::Arena(Tab::Lvl, e1, b), false);
    }
    let t: Vec<usize> = (0..3).map(|i| cb.bcast(Pos::Arena(Tab::Lvl, e0, i))).collect();
    let a = cb.field(&ab(Tab::Lvl, e0, 32, 64));
    let b = cb.field(&ab(Tab::Lvl, e1, 0, 32));
    let qa = cb.read(Tab::Lvl, Addr::Bits(ab(Tab::Lvl, e0, 32, 64)), 0);
    let qb = cb.read(Tab::Lvl, Addr::Bits(ab(Tab::Lvl, e1, 0, 32)), 0);
    let ca: Vec<usize> = (0..3).map(|i| cb.bcast(Pos::QVal(Tab::Lvl, qa, i))).collect();
    let cbb: Vec<usize> = (0..3).map(|i| cb.bcast(Pos::QVal(Tab::Lvl, qb, i))).collect();
    let (t0, t1, t2) = (wl(t[0]), wl(t[1]), wl(t[2]));
    // tag ≤ 6
    let is_cons = cb.and(t2.clone(), t1.clone());
    cb.gated_zero(wl(is_cons), t0.clone());
    // a = 0 for zero / nil; b = 0 for zero, succ, param, nil
    let a_zero = cb.and(nt(t1.clone()), nt(xr(t2.clone(), t0.clone())));
    cb.gated_zero(xr(wl(a), hi(wl(b))), halves(wl(a_zero), nt(t1.clone())));
    // children: a for succ / max / imax / cons, b for max / imax / cons
    let q = cb.and(nt(t2), t0);
    let is_succ = cb.and(wl(q), nt(t1.clone()));
    let uses_a = xr(t1.clone(), wl(is_succ));
    let lst_a = cb.and(wl(ca[2]), xr(wl(ca[0]), wl(ca[1])));
    let lst_b = cb.and(wl(cbb[2]), xr(wl(cbb[0]), wl(cbb[1])));
    cb.gated_zero(halves(uses_a.clone(), t1.clone()), halves(wl(lst_a), xr(wl(lst_b), wl(is_cons))));
    if h == 0 {
        cb.assert_zero(uses_a);
        cb.assert_zero(t1);
    } else {
        let g = cb.and(xr(wl(a), hi(wl(b))), halves(uses_a, t1));
        cb.halves_below(g, h);
    }
}

/// The expression row `h` (`decodeExprRow`).
fn expr_row(cb: &mut Cb, h: usize) {
    cb.label = ("expr", h);
    let (e0, e1) = (2 * h, 2 * h + 1);
    for b in (4..8).chain(9..16) {
        cb.fix(Pos::Arena(Tab::Expr, e0, b), false);
    }
    let t: Vec<WordLin> = (0..4).map(|i| wl(cb.bcast(Pos::Arena(Tab::Expr, e0, i)))).collect();
    let fs = cb.bcast(Pos::Arena(Tab::Expr, e0, 8));
    let a = cb.field(&ab(Tab::Expr, e0, 32, 64));
    let b = cb.field(&ab(Tab::Expr, e1, 0, 32));
    let c = cb.field(&ab(Tab::Expr, e1, 32, 64));
    let rs = cb.field(&ab(Tab::Expr, e0, 16, 32));
    let child = |cb: &mut Cb, bits: Vec<Pos>| {
        let q = cb.read(Tab::Expr, Addr::Bits(bits), 0);
        (cb.field(&qv(Tab::Expr, q, 16, 32)), cb.bcast(Pos::QVal(Tab::Expr, q, 8)))
    };
    let (ra, fa) = child(cb, ab(Tab::Expr, e0, 32, 64));
    let (rb, fb) = child(cb, ab(Tab::Expr, e1, 0, 32));
    let (rc, fc) = child(cb, ab(Tab::Expr, e1, 32, 64));
    let lvl = |cb: &mut Cb, bits: Vec<Pos>| {
        let q = cb.read(Tab::Lvl, Addr::Bits(bits), 0);
        let m: Vec<usize> = (0..3).map(|i| cb.bcast(Pos::QVal(Tab::Lvl, q, i))).collect();
        cb.and(wl(m[2]), xr(wl(m[0]), wl(m[1])))
    };
    let lst_a = lvl(cb, ab(Tab::Expr, e0, 32, 64));
    let lst_b = lvl(cb, ab(Tab::Expr, e1, 0, 32));

    // tag ≤ 9
    cb.gated_zero(t[3].clone(), halves(t[2].clone(), t[1].clone()));
    let p01 = cb.and(t[1].clone(), t[0].clone());
    let is_let = cb.and(t[2].clone(), wl(p01));
    let dec_b = cb.and(t[2].clone(), xr(t[1].clone(), t[0].clone()));
    let is_proj = cb.and(t[3].clone(), t[0].clone());
    let u_c = xr(wl(is_let), wl(is_proj));
    let n23 = cb.and(nt(t[3].clone()), nt(t[2].clone()));
    let n231 = cb.and(wl(n23), nt(t[1].clone()));
    let is_bvar = cb.and(wl(n231), nt(t[0].clone()));
    let is_fvar = xr(wl(n231), wl(is_bvar));
    let is_const = cb.and(wl(n23), wl(p01));
    let is_sort = xs(&[wl(n23), wl(n231), wl(is_const)]);
    let b_zero = xr(wl(n231), is_sort.clone());
    // b = 0 for bvar / fvar / sort; c = 0 except letE / proj
    cb.gated_zero(xr(wl(b), hi(wl(c))), halves(b_zero, nt(u_c.clone())));
    // expression children strictly earlier
    if h == 0 {
        cb.assert_zero(t[2].clone());
        cb.assert_zero(u_c.clone());
    } else {
        let gab = cb.and(xr(wl(a), hi(wl(b))), t[2].clone());
        cb.halves_below(gab, h);
        let gc = cb.and(wl(c), u_c.clone());
        let dc = cb.sub64(wl(gc), kc(h as u64 - 1));
        cb.assert_zero(sh(&wl(dc), ShiftOp::Srl(32)));
    }
    // bvarRange: max(rA | a + 1, rB - [binder], rC - [let]) in two's complement, `= rs`
    let rag = cb.and(wl(ra), t[2].clone());
    let rbg = cb.and(wl(rb), t[2].clone());
    let rcg = cb.and(wl(rc), u_c.clone());
    let a1 = cb.add64(wl(a), kc(1));
    let a1g = cb.and(wl(a1), wl(is_bvar));
    let x2 = cb.add64(wl(rbg), wl(dec_b));
    let x3 = cb.add64(wl(rcg), wl(is_let));
    let m = cb.max2(xr(wl(rag), wl(a1g)), wl(x2));
    let d = cb.sub64(wl(m), wl(x3));
    let r = cb.relu(d);
    cb.assert_add64(wl(m), wl(r), wl(rs));
    // hasFVar: ¬fs = ¬(fA ∧ uA) ∧ ¬(fB ∧ uB) ∧ ¬(fC ∧ uC) ∧ ¬fvar
    let ga = cb.and(wl(fa), t[2].clone());
    let gb = cb.and(wl(fb), t[2].clone());
    let gc = cb.and(wl(fc), u_c);
    let no1 = cb.and(nt(wl(ga)), nt(wl(gb)));
    let no2 = cb.and(wl(no1), nt(wl(gc)));
    cb.assert_and(wl(no2), nt(is_fvar), nt(wl(fs)));
    // sort a: a `lvl` entry; const b: a `lst` entry; both handles inside the level arena
    let sel = halves(is_sort, wl(is_const));
    cb.gated_zero(sel.clone(), halves(wl(lst_a), nt(wl(lst_b))));
    let g = cb.and(xr(wl(a), hi(wl(b))), sel);
    let hm = !((1u64 << cb.hb(Tab::Lvl)) - 1) & 0xFFFF_FFFF;
    cb.gated_zero(wl(g), kc(hm | hm << 32));
}

/// Fields of an expression row read through two reads at the same handle.
struct ExprRead {
    tag: usize,
    a: usize,
    b: usize,
    c: usize,
    /// `(q0, q1)` read indices (entries `2 h`, `2 h + 1`).
    q: (usize, usize),
}

fn read_expr(cb: &mut Cb, src: Addr) -> ExprRead {
    let q0 = cb.read(Tab::Expr, src, 0);
    let q1 = cb.read(Tab::Expr, Addr::Same(q0), 1);
    ExprRead {
        tag: cb.field(&qv(Tab::Expr, q0, 0, 8)),
        a: cb.field(&qv(Tab::Expr, q0, 32, 64)),
        b: cb.field(&qv(Tab::Expr, q1, 0, 32)),
        c: cb.field(&qv(Tab::Expr, q1, 32, 64)),
        q: (q0, q1),
    }
}

/// Both words of a row of table `t` at a private handle.
fn read_pair(cb: &mut Cb, t: Tab, h: u64) -> (usize, usize) {
    let q0 = cb.read(t, Addr::Free(h), 0);
    let q1 = cb.read(t, Addr::Same(q0), 1);
    (cb.field(&qv(t, q0, 0, 64)), cb.field(&qv(t, q1, 0, 64)))
}

/// The substitution (`t = Subst`) or lift (`t = Lift`) row `j`.
fn subst_row(cb: &mut Cb, t: Tab, j: usize, w: &SubstWitness) {
    cb.label = (if t == Tab::Lift { "lift" } else { "subst" }, j);
    let is_lift = t == Tab::Lift;
    let (e0, e1) = (2 * j, 2 * j + 1);
    let hb = cb.hb(Tab::Expr) as u8;
    for b in hb..32 {
        cb.fix(Pos::Arena(t, e0, b), false);
        cb.fix(Pos::Arena(t, e1, 32 + b), false);
        if !is_lift {
            cb.fix(Pos::Arena(t, e1, b), false);
        }
    }
    let src = cb.field(&ab(t, e0, 0, 32));
    let cut = cb.field(&ab(t, e0, 32, 64));
    let arg = cb.field(&ab(t, e1, 0, 32));
    let dst = cb.field(&ab(t, e1, 32, 64));
    let s = read_expr(cb, Addr::Bits(ab(t, e0, 0, 32)));
    let st: Vec<WordLin> = (0..4).map(|i| wl(cb.bcast(Pos::QVal(Tab::Expr, s.q.0, i)))).collect();
    let rs = cb.field(&qv(Tab::Expr, s.q.0, 16, 32));
    let d = read_expr(cb, Addr::Bits(ab(t, e1, 32, 64)));
    let pw: Vec<usize> = (0..3).map(|i| cb.clean32(w.prem[i].unwrap_or(0))).collect();
    let prem: Vec<(usize, usize)> = pw
        .iter()
        .map(|&p| {
            let q0 = cb.read(t, Addr::Bits(wb(p, 0, 32)), 0);
            let q1 = cb.read(t, Addr::Same(q0), 1);
            (cb.field(&qv(t, q0, 0, 64)), cb.field(&qv(t, q1, 0, 64)))
        })
        .collect();
    let by = cb.choice(w.bypass);
    let nby = nt(wl(by));

    let p01 = cb.and(st[1].clone(), st[0].clone());
    let is_let = cb.and(st[2].clone(), wl(p01));
    let dec_b = cb.and(st[2].clone(), xr(st[1].clone(), st[0].clone()));
    let is_proj = cb.and(st[3].clone(), st[0].clone());
    let n23 = cb.and(nt(st[3].clone()), nt(st[2].clone()));
    let n231 = cb.and(wl(n23), nt(st[1].clone()));
    let is_bvar = cb.and(wl(n231), nt(st[0].clone()));
    let is_lit = cb.and(st[3].clone(), nt(st[0].clone()));
    // fvar / sort / const / lit take the bypass
    cb.gated_zero(xs(&[wl(n23), wl(is_bvar), wl(is_lit)]), nby.clone());
    // bypass: bvarRange src ≤ cutoff and dst = src
    let rsg = cb.and(wl(rs), wl(by));
    let dby = cb.sub64(wl(rsg), wl(cut));
    cb.assert_zero(sh(&wl(dby), ShiftOp::Srl(32)));
    cb.gated_zero(xr(wl(src), wl(dst)), wl(by));
    // otherwise bvarRange src > cutoff: (cutoff + 1) + d = bvarRange src
    let cp1 = cb.add64(wl(cut), kc(1));
    let cpg = cb.and(wl(cp1), nby.clone());
    let rsn = cb.and(wl(rs), nby.clone());
    let dnb = cb.sub64(wl(cpg), wl(rsn));
    cb.assert_zero(sh(&wl(dnb), ShiftOp::Srl(32)));
    // structural: same tag, one premise per child, each an earlier row of this table
    let u_ab = cb.and(st[2].clone(), nby.clone());
    let u_let = cb.and(wl(is_let), nby.clone());
    let u_proj = cb.and(wl(is_proj), nby.clone());
    let u_c = xr(wl(u_let), wl(u_proj));
    if j == 0 {
        cb.assert_zero(wl(u_ab));
        cb.assert_zero(u_c.clone());
    } else {
        let g = cb.and(xr(wl(pw[0]), hi(wl(pw[1]))), wl(u_ab));
        cb.halves_below(g, j);
        let g3 = cb.and(wl(pw[2]), u_c.clone());
        let d3 = cb.sub64(wl(g3), kc(j as u64 - 1));
        cb.assert_zero(sh(&wl(d3), ShiftOp::Srl(32)));
    }
    cb.gated_zero(xr(wl(s.tag), wl(d.tag)), xr(wl(u_ab), wl(u_proj)));
    let cut_b = cb.add64(wl(cut), sh(&wl(dec_b), ShiftOp::Srl(63)));
    let cut_c = cb.add64(wl(cut), sh(&wl(is_let), ShiftOp::Srl(63)));
    cb.fix(Pos::Word(cut_b, 32), false);
    cb.fix(Pos::Word(cut_c, 32), false);
    let expect = [(s.a, wl(cut), d.a, wl(u_ab)), (s.b, wl(cut_b), d.b, wl(u_ab)), (s.c, wl(cut_c), d.c, u_c)];
    for (i, (sx, cx, dx, g)) in expect.into_iter().enumerate() {
        let (p0, p1) = prem[i];
        cb.gated_zero(xs(&[wl(p0), wl(sx), hi(cx)]), g.clone());
        cb.gated_zero(xs(&[wl(p1), wl(arg), hi(wl(dx))]), g);
    }
    cb.gated_zero(xs(&[wl(d.a), wl(s.a), hi(xr(wl(d.b), wl(s.b)))]), wl(u_proj));
    // bvar i, structural
    let gbv = cb.and(wl(is_bvar), nby);
    if is_lift {
        // dst = bvar (i + d) (`i ≥ cutoff` follows from bvarRange src > cutoff)
        cb.gated_zero(wl(d.tag), wl(gbv));
        let sum = cb.add64(wl(s.a), wl(arg));
        cb.gated_zero(xr(wl(sum), wl(d.a)), wl(gbv));
    } else {
        let gi = cb.and(wl(s.a), wl(gbv));
        let gc = cb.and(wl(cut), wl(gbv));
        let lq = read_pair(cb, Tab::Lift, w.eq_lift.unwrap_or(0) as u64);
        let eq = cb.choice(w.eq_lift.is_some());
        cb.gated_zero(wl(eq), nt(wl(gbv)));
        let g2 = xr(wl(gbv), wl(eq));
        // i = cutoff + [i > cutoff] + di, di = 0 when i = cutoff
        let s1 = cb.add64(wl(gc), sh(&g2, ShiftOp::Srl(63)));
        let di = cb.sub64(wl(s1), wl(gi));
        cb.assert_zero(sh(&wl(di), ShiftOp::Srl(32)));
        cb.gated_zero(wl(di), wl(eq));
        // i = cutoff: lift row (arg, 0, cutoff, dst)
        cb.gated_zero(xr(wl(lq.0), wl(arg)), wl(eq));
        cb.gated_zero(xs(&[wl(lq.1), wl(cut), hi(wl(dst))]), wl(eq));
        // i > cutoff: dst = bvar (i - 1)
        cb.gated_zero(wl(d.tag), g2.clone());
        let dp1 = cb.add64(wl(d.a), kc(1));
        cb.gated_zero(xr(wl(dp1), wl(s.a)), g2);
    }
}

/// Tag check `field == want` packed per byte: `Σ (field_i ^ want_i) << 8 i`.
fn tags(parts: &[(usize, u64)]) -> WordLin {
    xs(&parts
        .iter()
        .enumerate()
        .map(|(i, &(f, want))| {
            let l = xr(wl(f), kc(want));
            if i == 0 { l } else { sh(&l, ShiftOp::Sll(8 * i as u8)) }
        })
        .collect::<Vec<_>>())
}

/// The conversion row `k`.
fn conv_row(cb: &mut Cb, k: usize, w: &ConvRow, env: &ConvEnv) {
    cb.label = ("conv", k);
    let (e0, e1) = (2 * k, 2 * k + 1);
    let hb = cb.hb(Tab::Expr) as u8;
    for b in hb..32 {
        cb.fix(Pos::Arena(Tab::Conv, e0, b), false);
        cb.fix(Pos::Arena(Tab::Conv, e0, 32 + b), false);
    }
    for b in 4..64 {
        cb.fix(Pos::Arena(Tab::Conv, e1, b), false);
    }
    let kb: Vec<WordLin> = (0..4).map(|i| wl(cb.bcast(Pos::Arena(Tab::Conv, e1, i)))).collect();
    let lhs = cb.field(&ab(Tab::Conv, e0, 0, 32));
    let rhs = cb.field(&ab(Tab::Conv, e0, 32, 64));
    let l = read_expr(cb, Addr::Bits(ab(Tab::Conv, e0, 0, 32)));
    let r = read_expr(cb, Addr::Bits(ab(Tab::Conv, e0, 32, 64)));
    let x = read_expr(cb, Addr::Bits(qv(Tab::Expr, l.q.0, 32, 64)));
    let y = read_expr(cb, Addr::Bits(qv(Tab::Expr, r.q.0, 32, 64)));
    let z = read_expr(cb, Addr::Bits(qv(Tab::Expr, r.q.1, 0, 32)));
    let lvl_tag = |cb: &mut Cb, bits: Vec<Pos>| {
        let q = cb.read(Tab::Lvl, Addr::Bits(bits), 0);
        cb.field(&qv(Tab::Lvl, q, 0, 8))
    };
    let lv_l = lvl_tag(cb, qv(Tab::Expr, l.q.1, 0, 32));
    let lv_r = lvl_tag(cb, qv(Tab::Expr, r.q.1, 0, 32));
    let lv_y = lvl_tag(cb, qv(Tab::Expr, y.q.1, 0, 32));
    let pa = cb.clean32(w.p);
    let qa = cb.clean32(w.q);
    let prem = |cb: &mut Cb, aw: usize| {
        let q = cb.read(Tab::Conv, Addr::Bits(wb(aw, 0, 32)), 0);
        (cb.field(&qv(Tab::Conv, q, 0, 32)), cb.field(&qv(Tab::Conv, q, 32, 64)))
    };
    let (pl, pr) = prem(cb, pa);
    let (ql, qr) = prem(cb, qa);
    let sv = read_pair(cb, Tab::Subst, w.aux as u64);
    let dv = read_pair(cb, Tab::Defs, w.aux as u64);

    // rule decode: r_i = lo2[i & 3] & hi2[i >> 2], rule < 12
    let l3 = cb.and(kb[1].clone(), kb[0].clone());
    let h3 = cb.and(kb[3].clone(), kb[2].clone());
    cb.assert_zero(wl(h3));
    let dec = |b0: &WordLin, b1: &WordLin, both: usize| {
        [xs(&[kc(!0), b0.clone(), b1.clone(), wl(both)]), xr(b0.clone(), wl(both)), xr(b1.clone(), wl(both)), wl(both)]
    };
    let lo2 = dec(&kb[0], &kb[1], l3);
    let hi2 = dec(&kb[2], &kb[3], h3);
    let rl: Vec<WordLin> = (0..N_CONV_RULES).map(|i| wl(cb.and(lo2[i & 3].clone(), hi2[i >> 2].clone()))).collect();
    let rule = |r: ConvRule| rl[r as usize].clone();
    let pack = |a: usize, b: usize| xr(wl(a), hi(wl(b)));

    // refl, symm, trans
    cb.gated_zero(xr(wl(lhs), wl(rhs)), rule(ConvRule::Refl));
    cb.gated_zero(xr(pack(pl, pr), pack(rhs, lhs)), rule(ConvRule::Symm));
    cb.gated_zero(xr(pack(pl, qr), pack(lhs, rhs)), rule(ConvRule::Trans));
    cb.gated_zero(xr(wl(pr), wl(ql)), rule(ConvRule::Trans));
    // beta: lhs = app X a, X = lam ty b, subst row (b, 0, a, rhs)
    cb.gated_zero(tags(&[(l.tag, tag::APP), (x.tag, tag::LAM)]), rule(ConvRule::Beta));
    cb.gated_zero(xr(wl(sv.0), wl(x.b)), rule(ConvRule::Beta));
    // zetaLet: lhs = letE ty v b, subst row (b, 0, v, rhs)
    cb.gated_zero(tags(&[(l.tag, tag::LET)]), rule(ConvRule::ZetaLet));
    cb.gated_zero(xr(wl(sv.0), wl(l.c)), rule(ConvRule::ZetaLet));
    cb.gated_zero(xr(wl(sv.1), pack(l.b, rhs)), xr(rule(ConvRule::Beta), rule(ConvRule::ZetaLet)));
    // congruences
    for (rr, t) in [(ConvRule::CongApp, tag::APP), (ConvRule::CongLam, tag::LAM), (ConvRule::CongForall, tag::FORALL)] {
        cb.gated_zero(tags(&[(l.tag, t), (r.tag, t)]), rule(rr));
    }
    let u_cong = xs(&[rule(ConvRule::CongApp), rule(ConvRule::CongLam), rule(ConvRule::CongForall)]);
    cb.gated_zero(xr(pack(pl, pr), pack(l.a, r.a)), u_cong.clone());
    cb.gated_zero(xr(pack(ql, qr), pack(l.b, r.b)), u_cong.clone());
    cb.gated_zero(tags(&[(l.tag, tag::PROJ), (r.tag, tag::PROJ)]), rule(ConvRule::CongProj));
    cb.gated_zero(xr(pack(l.a, l.b), pack(r.a, r.b)), rule(ConvRule::CongProj));
    cb.gated_zero(xr(pack(pl, pr), pack(l.c, r.c)), rule(ConvRule::CongProj));
    // delta: lhs = const c [], public definition (c, rhs)
    cb.gated_zero(tags(&[(l.tag, tag::CONST), (lv_l, 5)]), rule(ConvRule::Delta));
    cb.gated_zero(xr(wl(dv.0), pack(l.a, rhs)), rule(ConvRule::Delta));
    cb.gated_zero(xr(wl(dv.1), kc(1)), rule(ConvRule::Delta));
    // nat literals
    match env.nat_ids {
        None => {
            cb.assert_zero(rule(ConvRule::NatLitZero));
            cb.assert_zero(rule(ConvRule::NatLitSucc));
        }
        Some((_, zc, sc)) => {
            cb.gated_zero(tags(&[(l.tag, tag::LIT), (r.tag, tag::CONST), (lv_r, 5)]), rule(ConvRule::NatLitZero));
            cb.gated_zero(pack(l.a, l.b), rule(ConvRule::NatLitZero));
            cb.gated_zero(xr(wl(r.a), kc(zc as u64)), rule(ConvRule::NatLitZero));
            let rs_ = rule(ConvRule::NatLitSucc);
            cb.gated_zero(tags(&[(l.tag, tag::LIT), (r.tag, tag::APP), (y.tag, tag::CONST), (z.tag, tag::LIT), (lv_y, 5)]), rs_.clone());
            cb.gated_zero(xr(wl(y.a), kc(sc as u64)), rs_.clone());
            // value(lhs) = value(N) + 1 without overflow: low half with carry, then the high half
            let s_lo = cb.add64(wl(z.a), kc(1));
            // low 32 bits of `s_lo` (bit 32 is the carry) against `l.a`, compared in the high half
            cb.gated_zero(xr(hi(wl(l.a)), hi(wl(s_lo))), rs_.clone());
            let s_hi = cb.add64(wl(z.b), sh(&wl(s_lo), ShiftOp::Srl(32)));
            cb.gated_zero(xr(wl(s_hi), wl(l.b)), rs_);
        }
    }
    // premises strictly earlier
    let u_p = xs(&[rule(ConvRule::Symm), rule(ConvRule::Trans), u_cong.clone(), rule(ConvRule::CongProj)]);
    let u_q = xr(rule(ConvRule::Trans), u_cong);
    if k == 0 {
        cb.assert_zero(u_p);
        cb.assert_zero(u_q);
    } else {
        let g = cb.and(xr(wl(pa), hi(wl(qa))), halves(u_p, u_q));
        cb.halves_below(g, k);
    }
}

/// Table entries (two per row) and per-row links, padded to the capacities.
struct Filled {
    ent: Vec<Vec<u64>>,
    subst_wit: Vec<SubstWitness>,
    lift_wit: Vec<SubstWitness>,
    conv: Vec<ConvRow>,
}

fn rows_of(public: &ZkLeanPublic, t: Tab) -> usize {
    1 << public.log_rows(t)
}

fn defs_entries(public: &ZkLeanPublic) -> Vec<u64> {
    let mut e = vec![0u64; 2 * rows_of(public, Tab::Defs)];
    for (i, &(c, v)) in public.env.defs.iter().enumerate() {
        e[2 * i] = c as u64 | (v as u64) << 32;
        e[2 * i + 1] = 1;
    }
    e
}

fn fill(public: &ZkLeanPublic, cert: &ZkLeanCert) -> Result<Filled, ZkLeanError> {
    let cap = |t: Tab, n: usize| {
        if n > rows_of(public, t) { cert_err(format!("{} table has {n} rows, capacity {}", TAB_NAMES[t as usize], rows_of(public, t))) } else { Ok(()) }
    };
    cap(Tab::Lvl, cert.levels.len())?;
    cap(Tab::Expr, cert.exprs.len())?;
    cap(Tab::Subst, cert.subst.len())?;
    cap(Tab::Lift, cert.lift.len())?;
    cap(Tab::Conv, cert.conv.len())?;
    if cert.subst_wit.len() != cert.subst.len() || cert.lift_wit.len() != cert.lift.len() || cert.conv.is_empty() {
        return cert_err("malformed certificate");
    }
    let flat = |rows: &mut dyn Iterator<Item = Row>| rows.flat_map(|r| [r.w0, r.w1]).collect::<Vec<u64>>();
    let pad = |mut v: Vec<u64>, t: Tab, r: Row| {
        while v.len() < 2 * rows_of(public, t) {
            v.extend([r.w0, r.w1]);
        }
        v
    };
    let pad_sub = SubstRow { src: 0, cut: 0xFFFF, arg: 0, dst: 0 };
    let pad_wit = SubstWitness { bypass: true, ..SubstWitness::default() };
    let n_conv = rows_of(public, Tab::Conv);
    let mut conv: Vec<ConvRow> = cert.conv[..cert.conv.len() - 1].to_vec();
    conv.resize(n_conv - 1, ConvRow::refl(0));
    conv.push(*cert.conv.last().expect("non-empty"));
    let mut sw = cert.subst_wit.clone();
    sw.resize(rows_of(public, Tab::Subst), pad_wit);
    let mut lw = cert.lift_wit.clone();
    lw.resize(rows_of(public, Tab::Lift), pad_wit);
    let ent = vec![
        pad(flat(&mut cert.levels.iter().copied()), Tab::Lvl, Row::default()),
        pad(flat(&mut cert.exprs.iter().copied()), Tab::Expr, Row::pack(tag::LIT, 0, 0, 0, 0, 0)),
        pad(flat(&mut cert.subst.iter().map(|s| s.pack())), Tab::Subst, pad_sub.pack()),
        pad(flat(&mut cert.lift.iter().map(|s| s.pack())), Tab::Lift, pad_sub.pack()),
        flat(&mut conv.iter().map(|c| c.pack())),
        defs_entries(public),
    ];
    Ok(Filled { ent, subst_wit: sw, lift_wit: lw, conv })
}

/// The verifier's view: zero arenas and empty links of the right sizes.
fn blank(public: &ZkLeanPublic) -> Filled {
    let all = [Tab::Lvl, Tab::Expr, Tab::Subst, Tab::Lift, Tab::Conv, Tab::Defs];
    Filled {
        ent: all.iter().map(|&t| if t == Tab::Defs { defs_entries(public) } else { vec![0; 2 * rows_of(public, t)] }).collect(),
        subst_wit: vec![SubstWitness::default(); rows_of(public, Tab::Subst)],
        lift_wit: vec![SubstWitness::default(); rows_of(public, Tab::Lift)],
        conv: vec![ConvRow::refl(0); rows_of(public, Tab::Conv)],
    }
}

/// The circuit of a statement, with the witness words computed from `f`.
fn build(public: &ZkLeanPublic, f: Filled) -> Cb {
    let all = [Tab::Lvl, Tab::Expr, Tab::Subst, Tab::Lift, Tab::Conv, Tab::Defs];
    let mut cb = Cb {
        log_k: core::array::from_fn(|t| public.log_rows(all[t]) + 1),
        ent: f.ent,
        qaddr: vec![Vec::new(); N_TAB],
        vals: Vec::new(),
        rows: Vec::new(),
        labels: Vec::new(),
        eqs: Vec::new(),
        fixes: Vec::new(),
        label: ("", 0),
    };
    for h in 0..rows_of(public, Tab::Lvl) {
        level_row(&mut cb, h);
    }
    for h in 0..rows_of(public, Tab::Expr) {
        expr_row(&mut cb, h);
    }
    for j in 0..rows_of(public, Tab::Subst) {
        subst_row(&mut cb, Tab::Subst, j, &f.subst_wit[j]);
    }
    for j in 0..rows_of(public, Tab::Lift) {
        subst_row(&mut cb, Tab::Lift, j, &f.lift_wit[j]);
    }
    for k in 0..rows_of(public, Tab::Conv) {
        conv_row(&mut cb, k, &f.conv[k], &public.env);
    }
    // public prefixes, definitions and the goal
    let fix_entry = |cb: &mut Cb, t: Tab, e: usize, v: u64| {
        for b in 0..64 {
            cb.fix(Pos::Arena(t, e, b), (v >> b) & 1 == 1);
        }
    };
    for (i, r) in public.level_rows.iter().enumerate() {
        fix_entry(&mut cb, Tab::Lvl, 2 * i, r.w0);
        fix_entry(&mut cb, Tab::Lvl, 2 * i + 1, r.w1);
    }
    for (i, r) in public.expr_rows.iter().enumerate() {
        fix_entry(&mut cb, Tab::Expr, 2 * i, r.w0);
        fix_entry(&mut cb, Tab::Expr, 2 * i + 1, r.w1);
    }
    for (i, v) in defs_entries(public).into_iter().enumerate() {
        fix_entry(&mut cb, Tab::Defs, i, v);
    }
    let last = rows_of(public, Tab::Conv) - 1;
    fix_entry(&mut cb, Tab::Conv, 2 * last, public.goal_lhs as u64 | (public.goal_rhs as u64) << 32);
    cb
}

/// Measured sizes of one circuit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ZkLeanStats {
    /// Row capacities: level, expression, substitution, lift, conversion, definitions.
    pub capacity: [usize; N_TAB],
    /// Reads per table.
    pub reads: [usize; N_TAB],
    pub word_rows: usize,
    pub words: usize,
    pub wires: usize,
    pub table_bit_vars: usize,
}

/// Everything both sides derive from the statement.
struct Plan {
    sys: WordSystem,
    layout: Layout,
    names: Vec<String>,
    log_k: [usize; N_TAB],
    log_n: [usize; N_TAB],
    wiring: Wiring,
    stats: ZkLeanStats,
}

fn plan(cb: &Cb) -> Result<Plan, ZkLeanError> {
    let perr = |e: String| ZkLeanError::Proof(e);
    let sys = WordSystem::from_entries(cb.vals.len(), cb.rows.iter().cloned());
    let log_n: [usize; N_TAB] = core::array::from_fn(|t| (ceil_log2(cb.qaddr[t].len()) as usize).max(1));
    let mut names = vec!["zl_words".to_string()];
    let mut specs = vec![sys.segment_vars()];
    for t in 0..N_TAB {
        names.push(format!("zl_{}_a", TAB_NAMES[t]));
        specs.push(SelfShoutZkCo::arena_vars(cb.log_k[t], 6));
        names.push(format!("zl_{}_q", TAB_NAMES[t]));
        specs.push(SelfShoutZkCo::query_vars(cb.log_k[t], log_n[t], 6, ShoutDigitBase::Base2));
    }
    let seg: Vec<(&str, usize)> = names.iter().map(|s| s.as_str()).zip(specs).collect();
    let layout = Layout::new(&seg).map_err(|e| perr(format!("layout: {e:?}")))?;
    let words = WordAndZkCo::new(&layout, "zl_words", &sys).map_err(|e| perr(format!("words: {e:?}")))?;
    let shouts = shout_cos(&layout, &names, cb.log_k, log_n)?;
    let pos = |p: Pos| -> usize {
        match p {
            Pos::Word(w, b) => words.bit_position(&layout, w, b as usize),
            Pos::Arena(t, e, b) => shouts[t as usize].arena_bit_position(&layout, e, b as usize),
            Pos::QVal(t, q, b) => shouts[t as usize].val_bit_position(&layout, q, b as usize),
            Pos::QAddr(t, q, b) => shouts[t as usize].addr_bit_position(&layout, q, b as usize),
        }
    };
    let mut wiring = Wiring::default();
    for &(p, q) in &cb.eqs {
        wiring.equal(pos(p), pos(q));
    }
    for &(p, v) in &cb.fixes {
        wiring.fix(pos(p), v);
    }
    let stats = ZkLeanStats {
        capacity: core::array::from_fn(|t| 1 << (cb.log_k[t] - 1)),
        reads: core::array::from_fn(|t| cb.qaddr[t].len()),
        word_rows: sys.num_rows(),
        words: cb.vals.len(),
        wires: cb.eqs.len() + cb.fixes.len(),
        table_bit_vars: layout.bit_vars(),
    };
    Ok(Plan { sys, layout, names, log_k: cb.log_k, log_n, wiring, stats })
}

fn shout_cos(layout: &Layout, names: &[String], log_k: [usize; N_TAB], log_n: [usize; N_TAB]) -> Result<Vec<SelfShoutZkCo>, ZkLeanError> {
    (0..N_TAB)
        .map(|t| {
            SelfShoutZkCo::new(layout, &names[1 + 2 * t], &names[2 + 2 * t], log_k[t], log_n[t], 6, ShoutDigitBase::Base2)
                .map_err(|e| ZkLeanError::Proof(format!("read {}: {e:?}", TAB_NAMES[t])))
        })
        .collect()
}

// ================================================================================================
// Prover and verifier
// ================================================================================================

const TRANSCRIPT_TAG: &[u8] = b"panzk-zklean/cert/v1";

/// A hiding proof that a private certificate satisfies the local rules of every table and
/// concludes the public goal.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZkLeanCertProof {
    pub words: WordAndZkProof,
    pub reads: Vec<SelfShoutZkProof>,
    pub wiring: WiringZkProof,
    pub opening: ZkOpening,
}

impl ZkLeanCertProof {
    pub fn byte_len(&self) -> usize {
        self.words.byte_len()
            + self.reads.iter().map(|p| p.byte_len()).sum::<usize>()
            + self.wiring.byte_len()
            + self.opening.byte_len()
    }
}

fn statement_bytes(public: &ZkLeanPublic) -> Vec<u8> {
    public.digest().to_vec()
}

fn shapes(plan: &Plan, words: &WordAndZkCo<'_>, shouts: &[SelfShoutZkCo], wz: &WiringZk<'_>) -> Vec<Vec<Vec<usize>>> {
    let mut s = vec![ZkCoProver::mask_degrees(words, &plan.layout)];
    s.extend(shouts.iter().map(|c| ZkCoProver::mask_degrees(c, &plan.layout)));
    s.push(ZkCoProver::mask_degrees(wz, &plan.layout));
    s
}

/// The prover.
#[derive(Clone, Copy, Debug)]
pub struct ZkLeanCertProver {
    pub profile: BinZkProfile,
}

impl ZkLeanCertProver {
    pub fn new(profile: BinZkProfile) -> Self {
        Self { profile }
    }

    /// Check the certificate natively ([`check_cert`]) and against the circuit, then prove.
    pub fn prove(&self, public: &ZkLeanPublic, cert: &ZkLeanCert, seed: [u8; 32]) -> Result<(ZkLeanCertProof, ZkLeanStats), ZkLeanError> {
        check_cert(public, cert)?;
        self.prove_inner(public, cert, seed, true)
    }

    /// Prove without any check (for testing that the verifier rejects a bad certificate).
    pub fn prove_unchecked(&self, public: &ZkLeanPublic, cert: &ZkLeanCert, seed: [u8; 32]) -> Result<(ZkLeanCertProof, ZkLeanStats), ZkLeanError> {
        self.prove_inner(public, cert, seed, false)
    }

    fn prove_inner(&self, public: &ZkLeanPublic, cert: &ZkLeanCert, seed: [u8; 32], check: bool) -> Result<(ZkLeanCertProof, ZkLeanStats), ZkLeanError> {
        public.validate()?;
        let f = fill(public, cert)?;
        let cb = build(public, f);
        if check {
            if let Some(i) = (0..cb.rows.len()).find(|&i| !cb.rows[i].holds(&cb.vals)) {
                return cert_err(format!("word row {i} ({:?}) does not hold", cb.labels[i]));
            }
        }
        let p = plan(&cb)?;
        let perr = |e: String| ZkLeanError::Proof(e);
        let words = WordAndZkCo::new(&p.layout, "zl_words", &p.sys).map_err(|e| perr(format!("{e:?}")))?;
        let shouts = shout_cos(&p.layout, &p.names, p.log_k, p.log_n)?;
        let mut rng = XofRng::from_seed(seed);
        let mut data = vec![0u64; p.layout.words()];
        words.fill(&p.layout, &cb.vals, &mut data, &mut rng);
        for t in 0..N_TAB {
            shouts[t].fill_arena(&p.layout, &cb.ent[t], &mut data, &mut rng);
            let mut q: Vec<(usize, u64)> = cb.qaddr[t].iter().map(|&a| (a, cb.ent[t][a])).collect();
            q.resize(1 << p.log_n[t], (0, cb.ent[t][0]));
            shouts[t].fill_queries(&p.layout, &q, &mut data, &mut rng);
        }
        if check && !p.wiring.holds(&dsig_slab::Bits { layout: &p.layout, words: &data }) {
            return Err(perr("wiring does not hold on the honest table".into()));
        }
        let wz = WiringZk(&p.wiring);
        let shp = shapes(&p, &words, &shouts, &wz);
        let mut t = BinTranscript::new(TRANSCRIPT_TAG);
        let mut prover = ZkSlabProver::commit_with_profile(p.layout.clone(), &data, &shp, &statement_bytes(public), self.profile, &mut rng, &mut t)
            .map_err(|e| perr(format!("commit: {e:?}")))?;
        let wp = prover.run(&words, &mut rng, &mut t).map_err(|e| perr(format!("words: {e:?}")))?;
        let mut reads = Vec::with_capacity(N_TAB);
        for (i, co) in shouts.iter().enumerate() {
            reads.push(prover.run(co, &mut rng, &mut t).map_err(|e| perr(format!("read {}: {e:?}", TAB_NAMES[i])))?);
        }
        let wiring = prover.run(&wz, &mut rng, &mut t).map_err(|e| perr(format!("wiring: {e:?}")))?;
        let opening = prover.open(&mut t).map_err(|e| perr(format!("open: {e:?}")))?;
        Ok((ZkLeanCertProof { words: wp, reads, wiring, opening }, p.stats))
    }
}

/// The verifier.
#[derive(Clone, Copy, Debug)]
pub struct ZkLeanCertVerifier {
    pub profile: BinZkProfile,
}

impl ZkLeanCertVerifier {
    pub fn new(profile: BinZkProfile) -> Self {
        Self { profile }
    }

    pub fn verify(&self, public: &ZkLeanPublic, proof: &ZkLeanCertProof) -> Result<(), ZkLeanError> {
        public.validate()?;
        let cb = build(public, blank(public));
        let p = plan(&cb)?;
        let perr = |e: String| ZkLeanError::Proof(e);
        let words = WordAndZkCo::new(&p.layout, "zl_words", &p.sys).map_err(|e| perr(format!("{e:?}")))?;
        let shouts = shout_cos(&p.layout, &p.names, p.log_k, p.log_n)?;
        if proof.reads.len() != N_TAB {
            return Err(perr("proof shape".into()));
        }
        let wz = WiringZk(&p.wiring);
        let shp = shapes(&p, &words, &shouts, &wz);
        let mut t = BinTranscript::new(TRANSCRIPT_TAG);
        let mut v = ZkSlabVerifier::new_with_profile(p.layout.clone(), &shp, &proof.opening, &statement_bytes(public), self.profile, &mut t)
            .map_err(|e| perr(format!("commit: {e:?}")))?;
        v.run(&words, &proof.words, &mut t).map_err(|e| perr(format!("words: {e:?}")))?;
        for (i, co) in shouts.iter().enumerate() {
            v.run(co, &proof.reads[i], &mut t).map_err(|e| perr(format!("read {}: {e:?}", TAB_NAMES[i])))?;
        }
        v.run(&wz, &proof.wiring, &mut t).map_err(|e| perr(format!("wiring: {e:?}")))?;
        v.finish(&proof.opening, &mut t).map_err(|e| perr(format!("finish: {e:?}")))
    }
}

/// Does the circuit of `public` hold on `cert` (every word row; the reads and wires hold by
/// construction of the honest table)? `None` if the certificate does not fit the statement.
pub fn circuit_holds(public: &ZkLeanPublic, cert: &ZkLeanCert) -> Option<bool> {
    let f = fill(public, cert).ok()?;
    let cb = build(public, f);
    Some(cb.rows.iter().all(|r| r.holds(&cb.vals)))
}

// ================================================================================================
// Tests
// ================================================================================================

#[cfg(test)]
mod tests {
    use super::*;

    // Names.
    const NAT: u32 = 1;
    const NAT_ZERO: u32 = 2;
    const NAT_SUCC: u32 = 3;
    const EQ: u32 = 10;
    const NAT_REC: u32 = 4;
    const THREE: u32 = 70;

    fn nat() -> Expr {
        Expr::cnst(NAT, vec![])
    }
    fn one() -> Level {
        Level::succ(Level::Zero)
    }
    fn eq_app(a: Expr, b: Expr) -> Expr {
        Expr::mk_apps(Expr::cnst(EQ, vec![one()]), &[nat(), a, b])
    }

    struct Bench {
        public: ZkLeanPublic,
        cert: ZkLeanCert,
        beta_row: usize,
    }

    /// `T = (fun n : Nat => @Eq.{1} Nat n n) (let y : Nat := three; y)` and
    /// `I = @Eq.{1} Nat 3 3` (the type of `@Eq.refl.{1} Nat 3`), with `three := Nat.succ 2`.
    /// `I ≡ T` by `symm (trans beta (congApp (congApp (refl _) h) h))`,
    /// `h = trans zetaLet (trans delta (symm natLitSucc))`.
    fn bench_cert() -> Bench {
        let three_val = Expr::app(Expr::cnst(NAT_SUCC, vec![]), Expr::Lit(2));
        let env = ConvEnv { defs: vec![], nat_ids: Some((NAT, NAT_ZERO, NAT_SUCC)) };
        let mut cbd = CertBuilder::new(env);
        let vh = cbd.arena.expr(&three_val).unwrap();
        cbd.env.defs.push((THREE, vh));
        let body = eq_app(Expr::BVar(0), Expr::BVar(0));
        let arg = Expr::let_e(nat(), Expr::cnst(THREE, vec![]), Expr::BVar(0));
        let t_ty = Expr::app(Expr::lam(nat(), body.clone()), arg.clone());
        let i_ty = eq_app(Expr::Lit(3), Expr::Lit(3));
        let th = cbd.arena.expr(&t_ty).unwrap();
        let ih = cbd.arena.expr(&i_ty).unwrap();
        cbd.seal_public();

        let beta = cbd.beta(th).unwrap();
        let arg_h = cbd.arena.expr(&arg).unwrap();
        let z = cbd.zeta_let(arg_h).unwrap();
        let d = cbd.delta(THREE).unwrap();
        let ns = cbd.nat_lit_succ(2).unwrap();
        let ns_sym = cbd.symm(ns).unwrap();
        let t1 = cbd.trans(d, ns_sym).unwrap();
        let h = cbd.trans(z, t1).unwrap();
        let eq_nat = cbd.arena.expr(&Expr::app(Expr::cnst(EQ, vec![one()]), nat())).unwrap();
        let r = cbd.refl(eq_nat);
        let c1 = cbd.cong(ConvRule::CongApp, r, h).unwrap();
        let c2 = cbd.cong(ConvRule::CongApp, c1, h).unwrap();
        let tr = cbd.trans(beta, c2).unwrap();
        let goal = cbd.symm(tr).unwrap();
        assert_eq!(cbd.conv[goal].lhs, ih);
        assert_eq!(cbd.conv[goal].rhs, th);
        let (public, cert) = cbd.finish(goal).unwrap();
        Bench { public, cert, beta_row: beta }
    }

    #[test]
    fn zklean_row_handle_70000_roundtrips() {
        let r = Row::pack(tag::LET, 1, 65535, 70000, 70001, 4_294_967_295);
        assert_eq!((r.tag(), r.fv(), r.range(), r.a(), r.b(), r.c(), r.pad()), (7, 1, 65535, 70000, 70001, 4_294_967_295, 0));
        // An arena with more than 2^16 rows: an application at handles 70000 and 69999.
        let mut ab = ArenaBuilder::new();
        for i in 0..70001u64 {
            assert_eq!(ab.expr(&Expr::Lit(i)).unwrap(), i as u32);
        }
        let h = ab.node(tag::APP, 70000, 69999, 0).unwrap();
        let r = ab.row(h);
        assert_eq!((r.a(), r.b()), (70000, 69999));
        let lv = decode_levels(&ab.levels).unwrap();
        let dec = decode_arena(&lv, &ab.exprs).unwrap();
        assert_eq!(dec[h as usize].e, Expr::app(Expr::Lit(70000), Expr::Lit(69999)));
        // A forward reference past 2^16 is refused, not wrapped.
        let mut rows = ab.exprs.clone();
        rows.push(Row::pack(tag::APP, 0, 0, 70002 + 65536, 0, 0));
        assert!(decode_arena(&lv, &rows).is_none());
    }

    #[test]
    fn zklean_native_arena_subst_and_lift_denote_inst_at() {
        // fun x => let y := x; (fun z => z y (bvar 3)) applied, instantiated at several cutoffs.
        let e = Expr::lam(
            Expr::Sort(Level::Param(9)),
            Expr::let_e(
                nat(),
                Expr::BVar(0),
                Expr::app(
                    Expr::lam(nat(), Expr::mk_apps(Expr::BVar(0), &[Expr::BVar(1), Expr::BVar(3), Expr::Proj(5, 1, Box::new(Expr::BVar(4)))])),
                    Expr::FVar(11),
                ),
            ),
        );
        let v = Expr::app(Expr::BVar(0), Expr::cnst(NAT_SUCC, vec![Level::Param(9), one()]));
        let mut ab = ArenaBuilder::new();
        let mut st = SubstTables::default();
        let eh = ab.expr(&e).unwrap();
        let vh = ab.expr(&v).unwrap();
        let body = ab.row(eh).b() as u32;
        for cut in 0..4u32 {
            let i = st.inst(&mut ab, cut, vh, body).unwrap();
            let j = st.lift(&mut ab, cut, 3, body).unwrap();
            let lv = decode_levels(&ab.levels).unwrap();
            let dec = decode_arena(&lv, &ab.exprs).unwrap();
            let src = &dec[body as usize].e;
            assert_eq!(dec[st.subst[i as usize].dst as usize].e, src.inst_at(cut as u64, &v));
            assert_eq!(dec[st.lift[j as usize].dst as usize].e, src.lift_loose(cut as u64, 3));
        }
        let lv = decode_levels(&ab.levels).unwrap();
        let dec = decode_arena(&lv, &ab.exprs).unwrap();
        for x in &dec {
            assert_eq!((x.range, x.fv), (x.e.bvar_range(), x.e.has_fvar()));
        }
        check_subst_tables(&ab.exprs, &st.subst, &st.lift).unwrap();
        // Every row denotes its operation.
        for r in &st.subst {
            assert_eq!(dec[r.dst as usize].e, dec[r.src as usize].e.inst_at(r.cut as u64, &dec[r.arg as usize].e));
        }
        for r in &st.lift {
            assert_eq!(dec[r.dst as usize].e, dec[r.src as usize].e.lift_loose(r.cut as u64, r.arg as u64));
        }
        // A wrong destination fails the local rule.
        let mut bad = st.subst.clone();
        let k = bad.iter().position(|r| r.src != r.dst).unwrap();
        bad[k].dst = bad[k].src;
        assert!(check_subst_tables(&ab.exprs, &bad, &st.lift).is_err());
    }

    #[test]
    fn zklean_native_tree_checker_and_flattening() {
        let b = bench_cert();
        check_cert(&b.public, &b.cert).unwrap();
        // The same derivation as a tree, checked by `check_conv` and flattened.
        let three_val = Expr::app(Expr::cnst(NAT_SUCC, vec![]), Expr::Lit(2));
        let env = Env {
            consts: vec![ConstInfo { name: THREE, lparams: vec![], ty: nat(), kind: ConstKind::Defn(three_val.clone()) }],
            nat_ids: Some((NAT, NAT_ZERO, NAT_SUCC)),
        };
        let body = eq_app(Expr::BVar(0), Expr::BVar(0));
        let arg = Expr::let_e(nat(), Expr::cnst(THREE, vec![]), Expr::BVar(0));
        let h = ConvCert::Trans(
            Box::new(ConvCert::ZetaLet(nat(), Expr::cnst(THREE, vec![]), Expr::BVar(0))),
            Box::new(ConvCert::Trans(Box::new(ConvCert::Delta(THREE, vec![])), Box::new(ConvCert::Symm(Box::new(ConvCert::NatLitSucc(2)))))),
        );
        let eq_nat = Expr::app(Expr::cnst(EQ, vec![one()]), nat());
        let tree = ConvCert::Symm(Box::new(ConvCert::Trans(
            Box::new(ConvCert::Beta(nat(), body.clone(), arg.clone())),
            Box::new(ConvCert::CongApp(
                Box::new(ConvCert::CongApp(Box::new(ConvCert::Refl(eq_nat)), Box::new(h.clone()))),
                Box::new(h),
            )),
        )));
        let (l, r) = check_conv(&env, &[], &tree).unwrap();
        assert_eq!(l, eq_app(Expr::Lit(3), Expr::Lit(3)));
        assert_eq!(r, Expr::app(Expr::lam(nat(), body), arg));
        let mut cbd = CertBuilder::new(ConvEnv { defs: vec![], nat_ids: env.nat_ids });
        let vh = cbd.arena.expr(&three_val).unwrap();
        cbd.env.defs.push((THREE, vh));
        let lh = cbd.arena.expr(&l).unwrap();
        let rh = cbd.arena.expr(&r).unwrap();
        cbd.seal_public();
        let g = cbd.flatten(&tree).unwrap();
        assert_eq!((cbd.conv[g].lhs, cbd.conv[g].rhs), (lh, rh));
        let (public, cert) = cbd.finish(g).unwrap();
        check_cert(&public, &cert).unwrap();

        // Iota on `Nat.rec` at `Nat.succ n` (checked natively; no flat row).
        let u = Level::Param(20);
        let motive = Expr::lam(nat(), Expr::Sort(u.clone()));
        let rec_rhs = Expr::lam(
            Expr::Sort(Level::Zero),
            Expr::lam(
                Expr::Sort(Level::Zero),
                Expr::lam(
                    Expr::Sort(Level::Zero),
                    Expr::lam(
                        nat(),
                        Expr::app(
                            Expr::app(Expr::BVar(1), Expr::BVar(0)),
                            Expr::mk_apps(Expr::cnst(NAT_REC, vec![Level::Param(30)]), &[Expr::BVar(3), Expr::BVar(2), Expr::BVar(1), Expr::BVar(0)]),
                        ),
                    ),
                ),
            ),
        );
        let rec = RecInfo {
            ind: NAT,
            nparams: 0,
            nmotives: 1,
            nminors: 2,
            nindices: 0,
            rules: vec![RecRule { ctor: NAT_SUCC, nfields: 1, rhs: rec_rhs.clone() }],
            large_elim: true,
        };
        let env2 = Env {
            consts: vec![ConstInfo { name: NAT_REC, lparams: vec![30], ty: nat(), kind: ConstKind::Recursor(rec) }],
            nat_ids: env.nat_ids,
        };
        let (z, s, n) = (Expr::FVar(40), Expr::FVar(41), Expr::FVar(42));
        let iota = ConvCert::Iota {
            r: NAT_REC,
            us: vec![u.clone()],
            pre: vec![motive.clone(), z.clone(), s.clone()],
            ctor: NAT_SUCC,
            cus: vec![],
            cargs: vec![n.clone()],
            extra: vec![],
        };
        let (l, r) = check_conv(&env2, &[], &iota).unwrap();
        assert_eq!(l, Expr::mk_apps(Expr::cnst(NAT_REC, vec![u.clone()]), &[motive.clone(), z.clone(), s.clone(), Expr::app(Expr::cnst(NAT_SUCC, vec![]), n.clone())]));
        assert_eq!(r, Expr::mk_apps(rec_rhs.inst_levels(&[30], &[u]), &[motive, z, s, n]));
        assert!(CertBuilder::default().flatten(&iota).is_err());
        // Level equivalence used by `sortEq`.
        let (p, q) = (Level::Param(1), Level::Param(2));
        assert!(Level::Max(Box::new(p.clone()), Box::new(q.clone())).equiv(&Level::Max(Box::new(q.clone()), Box::new(p.clone()))));
        assert!(Level::IMax(Box::new(p.clone()), Box::new(Level::succ(q.clone()))).equiv(&Level::Max(Box::new(p.clone()), Box::new(Level::succ(q.clone())))));
        assert!(!p.equiv(&q));
        assert!(check_conv(&env2, &[], &ConvCert::SortEq(p.clone(), q)).is_none());
    }

    #[test]
    fn zklean_honest_prove_verify() {
        let b = bench_cert();
        assert_eq!(circuit_holds(&b.public, &b.cert), Some(true));
        let (proof, _) = ZkLeanCertProver::new(BinZkProfile::Everyday80).prove(&b.public, &b.cert, [7; 32]).unwrap();
        ZkLeanCertVerifier::new(BinZkProfile::Everyday80).verify(&b.public, &proof).unwrap();
        // Another goal is rejected.
        let mut other = b.public.clone();
        other.goal_rhs = other.goal_lhs;
        assert!(ZkLeanCertVerifier::new(BinZkProfile::Everyday80).verify(&other, &proof).is_err());
    }

    /// The native checker refuses, the circuit's word rows fail, the checked prover refuses, and a
    /// proof made without checks is rejected by the verifier on the word constraints.
    fn assert_rejected(public: &ZkLeanPublic, cert: &ZkLeanCert) {
        assert!(check_cert(public, cert).is_err(), "native checker accepted");
        assert_eq!(circuit_holds(public, cert), Some(false), "circuit rows hold");
        assert!(ZkLeanCertProver::new(BinZkProfile::Everyday80).prove(public, cert, [1; 32]).is_err());
        let (proof, _) = ZkLeanCertProver::new(BinZkProfile::Everyday80).prove_unchecked(public, cert, [2; 32]).unwrap();
        let err = ZkLeanCertVerifier::new(BinZkProfile::Everyday80).verify(public, &proof).unwrap_err();
        println!("rejected: {err:?}");
        assert!(matches!(&err, ZkLeanError::Proof(m) if m.starts_with("words:")), "{err:?}");
    }

    #[test]
    fn zklean_tampered_subst_rows_rejected() {
        let b = bench_cert();
        // (1) A structural row whose destination is not the substitution of its source.
        let mut cert = b.cert.clone();
        let k = cert.subst.iter().zip(&cert.subst_wit).position(|(r, w)| !w.bypass && r.dst != r.src).unwrap();
        let other = cert.subst.iter().map(|r| r.dst).find(|&d| d != cert.subst[k].dst).unwrap();
        cert.subst[k].dst = other;
        assert_rejected(&b.public, &cert);
        // (2) A bypass claimed for an open source (`bvarRange src > cutoff`), `dst = src`.
        let mut cert = b.cert.clone();
        let k = cert.subst.iter().zip(&cert.subst_wit).position(|(r, w)| !w.bypass && r.dst != r.src).unwrap();
        cert.subst[k].dst = cert.subst[k].src;
        cert.subst_wit[k] = SubstWitness { bypass: true, ..SubstWitness::default() };
        assert_rejected(&b.public, &cert);
    }

    #[test]
    fn zklean_nat_lit_zero_and_forgery() {
        let mk = |lhs: Expr, rhs: Expr| {
            let mut cbd = CertBuilder::new(ConvEnv { defs: vec![], nat_ids: Some((NAT, NAT_ZERO, NAT_SUCC)) });
            let (l, r) = (cbd.arena.expr(&lhs).unwrap(), cbd.arena.expr(&rhs).unwrap());
            cbd.seal_public();
            (cbd, l, r)
        };
        let (mut cbd, _, _) = mk(Expr::Lit(0), Expr::cnst(NAT_ZERO, vec![]));
        let g = cbd.nat_lit_zero().unwrap();
        let (public, cert) = cbd.finish(g).unwrap();
        let (proof, _) = ZkLeanCertProver::new(BinZkProfile::Everyday80).prove(&public, &cert, [4; 32]).unwrap();
        ZkLeanCertVerifier::new(BinZkProfile::Everyday80).verify(&public, &proof).unwrap();
        // `lit 1 ≡ const (zero ^ 1) []` claimed by natLitZero.
        let (mut cbd, l, r) = mk(Expr::Lit(1), Expr::cnst(NAT_ZERO ^ 1, vec![]));
        cbd.conv.push(ConvRow { lhs: l, rhs: r, rule: ConvRule::NatLitZero, p: 0, q: 0, aux: 0 });
        let (public, cert) = cbd.finish(0).unwrap();
        assert_rejected(&public, &cert);
    }

    #[test]
    fn zklean_tampered_beta_row_rejected() {
        let b = bench_cert();
        // The beta row claims a right side that is not the substitution: the zeta-reduced argument.
        let mut cert = b.cert.clone();
        let wrong = cert.conv.iter().find(|r| r.rule == ConvRule::ZetaLet).unwrap().rhs;
        assert_ne!(cert.conv[b.beta_row].rhs, wrong);
        cert.conv[b.beta_row].rhs = wrong;
        // Keep the chain consistent so that only the beta rule itself is violated.
        let tr = cert.conv.iter().position(|r| r.rule == ConvRule::Trans && r.p == b.beta_row as u32).unwrap();
        cert.conv[tr].lhs = wrong;
        let g = cert.conv.len() - 1;
        cert.conv[g].rhs = wrong;
        let mut public = b.public.clone();
        public.goal_rhs = wrong;
        if wrong as usize >= public.expr_rows.len() {
            public.expr_rows = cert.exprs[..=wrong as usize].to_vec();
        }
        assert_rejected(&public, &cert);
    }

    #[test]
    fn zklean_tampered_arena_summary_rejected() {
        let b = bench_cert();
        let mut cert = b.cert.clone();
        // A private row with loose bound variables, stored with range 0.
        let n_pub = b.public.expr_rows.len();
        let k = (n_pub..cert.exprs.len()).find(|&i| cert.exprs[i].range() > 0).or_else(|| (0..cert.exprs.len()).rev().find(|&i| cert.exprs[i].range() > 0 && i >= n_pub));
        let k = match k {
            Some(k) => k,
            None => {
                // Every open row is public: tamper the summary of the last private row instead.
                let k = cert.exprs.len() - 1;
                assert!(k >= n_pub);
                k
            }
        };
        let r = cert.exprs[k];
        cert.exprs[k] = Row::pack(r.tag(), r.fv(), r.range() ^ 1, r.a(), r.b(), r.c());
        assert_rejected(&b.public, &cert);
    }

    /// `cargo test -p panzk-zkvm --release --lib zklean_bench_eq_refl -- --ignored --nocapture`
    #[test]
    #[ignore]
    fn zklean_bench_eq_refl() {
        let b = bench_cert();
        let count = |r: ConvRule| b.cert.conv.iter().filter(|c| c.rule == r).count();
        println!(
            "zklean bench: level rows {} (public {}), expr rows {} (public {}), subst rows {}, lift rows {}, conv rows {} \
             (beta {}, zetaLet {}, delta {}, natLitSucc {}, congApp {}, symm {}, trans {}, refl {})",
            b.cert.levels.len(),
            b.public.level_rows.len(),
            b.cert.exprs.len(),
            b.public.expr_rows.len(),
            b.cert.subst.len(),
            b.cert.lift.len(),
            b.cert.conv.len(),
            count(ConvRule::Beta),
            count(ConvRule::ZetaLet),
            count(ConvRule::Delta),
            count(ConvRule::NatLitSucc),
            count(ConvRule::CongApp),
            count(ConvRule::Symm),
            count(ConvRule::Trans),
            count(ConvRule::Refl),
        );
        for profile in [BinZkProfile::Everyday80, BinZkProfile::Standard128] {
            let t0 = std::time::Instant::now();
            let (proof, stats) = ZkLeanCertProver::new(profile).prove(&b.public, &b.cert, [3; 32]).unwrap();
            let prove = t0.elapsed();
            let t1 = std::time::Instant::now();
            ZkLeanCertVerifier::new(profile).verify(&b.public, &proof).unwrap();
            let verify = t1.elapsed();
            println!(
                "zklean bench {profile:?}: capacities {:?}, reads {:?}, word rows {}, words {}, wires {}, table bit vars {}, \
                 proof {} B ({:.1} KiB: words {} B, reads {} B, wiring {} B, opening {} B), prove {:.1} ms, verify {:.1} ms",
                stats.capacity,
                stats.reads,
                stats.word_rows,
                stats.words,
                stats.wires,
                stats.table_bit_vars,
                proof.byte_len(),
                proof.byte_len() as f64 / 1024.0,
                proof.words.byte_len(),
                proof.reads.iter().map(|p| p.byte_len()).sum::<usize>(),
                proof.wiring.byte_len(),
                proof.opening.byte_len(),
                prove.as_secs_f64() * 1e3,
                verify.as_secs_f64() * 1e3,
            );
        }
    }
}
