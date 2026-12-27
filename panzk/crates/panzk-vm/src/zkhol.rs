//! Proof-DAG witnesses for HOL proofs, and their checker.
//!
//! This is the executable side of `lean/PanZk/ZkHol`: the same arena rows ([`Node`], 120 bits
//! packed into two 64-bit words), memo rows ([`MRow`]) and step rows ([`Step`]), and
//! [`check_dag`], a hand transliteration of `PanZk.ZkHol.checkDag`
//! (`rowOk`, `tablesOk`, `envsOk`, `memoOk`, `absCovered`, `stepOk`) that the prover runs as a
//! pre-check. By `PanZk.ZkHol.zkHolDag_sound_implies_deriv`, every step of a DAG that the Lean
//! `checkDag` accepts is a derivable sequent `Deriv axs hyps concl` of the HOL proof system, and
//! so true in every model of the axioms (`deriv_sound`); no theorem says [`check_dag`] agrees
//! with `checkDag`.
//!
//! [`Builder`] is the honest prover: it hash-conses terms into the arena, produces the memo rows
//! each rule needs (children before parents, so every memo pointer is backwards), and records
//! steps for the ten primitive rules and axioms.
//!
//! The universal rule-hiding `sem_vm` verifier that checks a DAG in zero knowledge lives in
//! [`crate::zolean`] (`zkhol_semvm.sembook`).

use std::collections::HashMap;

#[path = "zkhol/article.rs"]
pub mod article;
#[path = "zkhol/bundle.rs"]
mod bundle;
#[path = "zkhol/incremental.rs"]
mod incremental;
#[path = "zkhol/relations.rs"]
pub mod relations;
#[path = "zkhol/sharing.rs"]
mod sharing;
pub use incremental::CheckedDag;

pub const T_TYVAR: u8 = 0;
pub const T_TYOP0: u8 = 1;
pub const T_TYOP1: u8 = 2;
pub const T_TYOP2: u8 = 3;
pub const T_CONST: u8 = 4;
pub const T_FVAR: u8 = 5;
pub const T_BVAR: u8 = 6;
pub const T_APP: u8 = 7;
pub const T_ABS: u8 = 8;
pub const T_HNIL: u8 = 9;
pub const T_HCONS: u8 = 10;

pub const NAME_EQ: u32 = 0;
pub const NAME_ARROW: u32 = 1;
pub const NAME_BOOL: u32 = 2;

pub const K_TSUB: u8 = 0;
pub const K_CLOSE: u8 = 1;
pub const K_NFREE: u8 = 2;
pub const K_BVOK: u8 = 3;
pub const K_TYINST: u8 = 4;
pub const K_TMINST: u8 = 5;
pub const K_FSUB: u8 = 6;
pub const K_MEM: u8 = 7;
pub const K_SUB: u8 = 8;
pub const K_NFREEL: u8 = 9;
pub const K_MAPSUB: u8 = 10;

pub const R_REFL: u8 = 0;
pub const R_TRANS: u8 = 1;
pub const R_APP: u8 = 2;
pub const R_ABS: u8 = 3;
pub const R_BETA: u8 = 4;
pub const R_ASSUME: u8 = 5;
pub const R_EQMP: u8 = 6;
pub const R_DEDUCT: u8 = 7;
pub const R_SUBST: u8 = 8;
pub const R_INST: u8 = 9;
pub const R_AXIOM: u8 = 10;

/// One arena row (`PanZk.ZkHol.Node`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Node {
    pub tag: u8,
    pub rng: u16,
    pub a: u32,
    pub b: u32,
    pub c: u32,
}

impl Node {
    /// `word0 = tag | rng << 8 | a << 32`, `word1 = b | c << 32`.
    pub fn pack(&self) -> [u64; 2] {
        [
            u64::from(self.tag) | (u64::from(self.rng) << 8) | (u64::from(self.a) << 32),
            u64::from(self.b) | (u64::from(self.c) << 32),
        ]
    }

    /// The inverse of [`Node::pack`] on words whose bits 24..32 of `word0` are zero.
    pub fn unpack(w: [u64; 2]) -> Option<Node> {
        if (w[0] >> 24) & 0xff != 0 {
            return None;
        }
        Some(Node {
            tag: (w[0] & 0xff) as u8,
            rng: ((w[0] >> 8) & 0xffff) as u16,
            a: (w[0] >> 32) as u32,
            b: (w[1] & 0xffff_ffff) as u32,
            c: (w[1] >> 32) as u32,
        })
    }

    pub fn view(&self) -> View {
        let (a, b, c) = (self.a, self.b, self.c);
        match self.tag {
            T_TYVAR => View::TyVar(a),
            T_TYOP0 => View::TyOp0(a),
            T_TYOP1 => View::TyOp1(a, b),
            T_TYOP2 => View::TyOp2(a, b, c),
            T_CONST => View::Const(a, b),
            T_FVAR => View::Fvar(a, b),
            T_BVAR => View::Bvar(a, b),
            T_APP => View::App(a, b, c),
            T_ABS => View::Abs(a, b, c),
            T_HNIL => View::HNil,
            T_HCONS => View::HCons(a, b),
            _ => View::Bad,
        }
    }
}

/// `PanZk.ZkHol.View`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum View {
    TyVar(u32),
    TyOp0(u32),
    TyOp1(u32, u32),
    TyOp2(u32, u32, u32),
    Const(u32, u32),
    Fvar(u32, u32),
    Bvar(u32, u32),
    App(u32, u32, u32),
    Abs(u32, u32, u32),
    HNil,
    HCons(u32, u32),
    Bad,
}

impl View {
    pub fn is_ty(&self) -> bool {
        matches!(self, View::TyVar(_) | View::TyOp0(_) | View::TyOp1(..) | View::TyOp2(..))
    }
    pub fn is_tm(&self) -> bool {
        matches!(self, View::Const(..) | View::Fvar(..) | View::Bvar(..) | View::App(..) | View::Abs(..))
    }
    pub fn is_list(&self) -> bool {
        matches!(self, View::HNil | View::HCons(..))
    }
    pub fn ty(&self) -> u32 {
        match *self {
            View::Const(_, t) | View::Fvar(_, t) | View::Bvar(_, t) | View::App(_, _, t) | View::Abs(_, _, t) => t,
            _ => 0,
        }
    }
}

/// Public name tables (`PanZk.ZkHol.Tables`). Handles 0, 1, 2 of `names` are `=`, `->`, `bool`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Tables {
    pub names: Vec<Vec<String>>,
    pub strs: Vec<String>,
}

/// One memo row (`PanZk.ZkHol.MRow`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Default)]
pub struct MRow {
    pub kind: u8,
    pub src: u32,
    pub env: u32,
    pub cut: u32,
    pub dst: u32,
    pub m1: u32,
    pub m2: u32,
    pub m3: u32,
}

/// One step row (`PanZk.ZkHol.Step`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Default)]
pub struct Step {
    pub rule: u8,
    pub p0: u32,
    pub p1: u32,
    pub aux: u32,
    pub hyps: u32,
    pub concl: u32,
    pub o1: u32,
    pub o2: u32,
    pub o3: u32,
    pub o4: u32,
}

/// The private witness (`PanZk.ZkHol.Witness`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Witness {
    pub ar: Vec<Node>,
    pub tb: Tables,
    pub memo: Vec<MRow>,
    pub ty_envs: Vec<Vec<(u32, u32)>>,
    pub fv_envs: Vec<Vec<(u32, u32)>>,
}

/// A proof DAG (`PanZk.ZkHol.Dag`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Dag {
    pub w: Witness,
    pub axs: Vec<(u32, u32)>,
    pub steps: Vec<Step>,
}

// ------------------------------------------------------------------------------------------------
// The checker (`PanZk.ZkHol.checkDag`)
// ------------------------------------------------------------------------------------------------

impl Witness {
    pub fn view_at(&self, h: u32) -> View {
        self.ar.get(h as usize).map_or(View::Bad, Node::view)
    }
    pub fn rng_at(&self, h: u32) -> u32 {
        self.ar.get(h as usize).map_or(0, |n| u32::from(n.rng))
    }
    pub fn ty_at(&self, h: u32) -> u32 {
        self.view_at(h).ty()
    }
    fn dst_at(&self, p: u32) -> u32 {
        self.memo.get(p as usize).map_or(0, |q| q.dst)
    }
    fn ty_env_at(&self, e: u32) -> &[(u32, u32)] {
        self.ty_envs.get(e as usize).map_or(&[], Vec::as_slice)
    }
    fn fv_env_at(&self, e: u32) -> &[(u32, u32)] {
        self.fv_envs.get(e as usize).map_or(&[], Vec::as_slice)
    }
    fn look_ty(&self, e: u32, s: u32) -> Option<(u32, u32)> {
        self.ty_env_at(e).iter().copied().find(|p| p.0 == s)
    }
    fn look_fv(&self, e: u32, n: u32, ty: u32) -> Option<(u32, u32)> {
        self.fv_env_at(e).iter().copied().find(|p| self.view_at(p.0) == View::Fvar(n, ty))
    }
    fn ptr_ok(&self, j: u32, p: u32, kind: u8, src: u32, env: u32, cut: u64) -> bool {
        p < j
            && self
                .memo
                .get(p as usize)
                .is_some_and(|q| q.kind == kind && q.src == src && q.env == env && u64::from(q.cut) == cut)
    }

    /// `PanZk.ZkHol.rowOk`.
    pub fn row_ok(&self, h: u32) -> bool {
        let nn = self.tb.names.len() as u64;
        let ns = self.tb.strs.len() as u64;
        let lt = |x: u32| x < h;
        match self.view_at(h) {
            View::TyVar(s) => u64::from(s) < ns,
            View::TyOp0(n) => u64::from(n) < nn,
            View::TyOp1(n, x) => u64::from(n) < nn && lt(x) && self.view_at(x).is_ty(),
            View::TyOp2(n, x, y) => {
                u64::from(n) < nn && lt(x) && lt(y) && self.view_at(x).is_ty() && self.view_at(y).is_ty()
            }
            View::Const(n, ty) | View::Fvar(n, ty) => {
                u64::from(n) < nn && lt(ty) && self.view_at(ty).is_ty() && self.rng_at(h) == 0
            }
            View::Bvar(i, ty) => lt(ty) && self.view_at(ty).is_ty() && u64::from(self.rng_at(h)) == u64::from(i) + 1,
            View::App(f, x, ty) => {
                lt(f) && lt(x)
                    && lt(ty)
                    && self.view_at(f).is_tm()
                    && self.view_at(x).is_tm()
                    && self.view_at(ty).is_ty()
                    && self.view_at(self.ty_at(f)) == View::TyOp2(NAME_ARROW, self.ty_at(x), ty)
                    && self.rng_at(h) == self.rng_at(f).max(self.rng_at(x))
            }
            View::Abs(bty, body, ty) => {
                lt(bty)
                    && lt(body)
                    && lt(ty)
                    && self.view_at(bty).is_ty()
                    && self.view_at(body).is_tm()
                    && self.view_at(ty).is_ty()
                    && self.view_at(ty) == View::TyOp2(NAME_ARROW, bty, self.ty_at(body))
                    && self.rng_at(h) == self.rng_at(body).saturating_sub(1)
            }
            View::HNil => true,
            View::HCons(hd, tl) => {
                lt(hd)
                    && lt(tl)
                    && self.view_at(hd).is_tm()
                    && self.view_at(tl).is_list()
                    && self.view_at(self.ty_at(hd)) == View::TyOp0(NAME_BOOL)
                    && self.rng_at(hd) == 0
            }
            View::Bad => false,
        }
    }

    /// `PanZk.ZkHol.tablesOk`.
    pub fn tables_ok(&self) -> bool {
        let n = &self.tb.names;
        let want = |i: usize, s: &str| n.get(i).is_some_and(|c| c.len() == 1 && c[0] == s);
        let nodup_names = {
            let mut seen = std::collections::HashSet::new();
            n.iter().all(|x| seen.insert(x.clone()))
        };
        let nodup_strs = {
            let mut seen = std::collections::HashSet::new();
            self.tb.strs.iter().all(|x| seen.insert(x.clone()))
        };
        let nodup_views = {
            let mut seen = std::collections::HashSet::new();
            self.ar.iter().all(|x| seen.insert(x.view()))
        };
        want(0, "=") && want(1, "->") && want(2, "bool") && nodup_names && nodup_strs && nodup_views
    }

    /// `PanZk.ZkHol.envsOk`.
    pub fn envs_ok(&self) -> bool {
        self.ty_envs
            .iter()
            .all(|env| env.iter().all(|p| (p.0 as usize) < self.tb.strs.len() && self.view_at(p.1).is_ty()))
            && self.fv_envs.iter().all(|env| {
                env.iter().all(|p| match self.view_at(p.0) {
                    View::Fvar(_, ty) => self.view_at(p.1).is_tm() && self.ty_at(p.1) == ty && self.rng_at(p.1) == 0,
                    _ => false,
                })
            })
    }

    /// One entry per arena row. Abstractions need an exact binder witness;
    /// other rows use the book's zero placeholder. Keep the first matching
    /// index so witness packing agrees with the original linear search.
    pub(crate) fn binder_witnesses(&self) -> impl Iterator<Item = Option<usize>> + '_ {
        let mut first = HashMap::new();
        for (i, q) in self.memo.iter().enumerate() {
            if q.kind == K_BVOK && q.cut == 0 {
                first.entry((q.src, q.env)).or_insert(i);
            }
        }
        self.ar.iter().map(move |n| match n.view() {
            View::Abs(bty, body, _) => first.get(&(body, bty)).copied(),
            _ => Some(0),
        })
    }

    /// `PanZk.ZkHol.absCovered`.
    pub fn abs_covered(&self) -> bool {
        self.binder_witnesses().all(|i| i.is_some())
    }

    /// `PanZk.ZkHol.memoOk`.
    pub fn memo_ok(&self, j: u32, m: &MRow) -> bool {
        let (d1, d2, d3) = (self.dst_at(m.m1), self.dst_at(m.m2), self.dst_at(m.m3));
        let cut = u64::from(m.cut);
        let vd = self.view_at(m.dst);
        match m.kind {
            K_TSUB => {
                if !(self.view_at(m.src).is_tm() && self.view_at(m.env).is_tm()) {
                    return false;
                }
                if u64::from(self.rng_at(m.src)) <= cut {
                    return m.dst == m.src;
                }
                match self.view_at(m.src) {
                    View::Bvar(i, ty) => {
                        let i = u64::from(i);
                        if i == cut {
                            m.dst == m.env
                        } else if cut < i {
                            vd == View::Bvar((i - 1) as u32, ty)
                        } else {
                            m.dst == m.src
                        }
                    }
                    View::App(f, x, ty) => {
                        self.ptr_ok(j, m.m1, K_TSUB, f, m.env, cut)
                            && self.ptr_ok(j, m.m2, K_TSUB, x, m.env, cut)
                            && vd == View::App(d1, d2, ty)
                    }
                    View::Abs(bty, body, ty) => {
                        self.ptr_ok(j, m.m1, K_TSUB, body, m.env, cut + 1) && vd == View::Abs(bty, d1, ty)
                    }
                    View::Const(..) | View::Fvar(..) => m.dst == m.src,
                    _ => false,
                }
            }
            K_CLOSE => match self.view_at(m.env) {
                View::Fvar(vn, vty) => match self.view_at(m.src) {
                    View::Fvar(n, ty) => {
                        if n == vn && ty == vty {
                            vd == View::Bvar(m.cut, vty)
                        } else {
                            m.dst == m.src
                        }
                    }
                    View::Const(..) | View::Bvar(..) => m.dst == m.src,
                    View::App(f, x, ty) => {
                        self.ptr_ok(j, m.m1, K_CLOSE, f, m.env, cut)
                            && self.ptr_ok(j, m.m2, K_CLOSE, x, m.env, cut)
                            && vd == View::App(d1, d2, ty)
                    }
                    View::Abs(bty, body, ty) => {
                        self.ptr_ok(j, m.m1, K_CLOSE, body, m.env, cut + 1) && vd == View::Abs(bty, d1, ty)
                    }
                    _ => false,
                },
                _ => false,
            },
            K_NFREE => match self.view_at(m.env) {
                View::Fvar(vn, vty) => match self.view_at(m.src) {
                    View::Fvar(n, ty) => !(n == vn && ty == vty),
                    View::Const(..) | View::Bvar(..) => true,
                    View::App(f, x, _) => {
                        self.ptr_ok(j, m.m1, K_NFREE, f, m.env, 0) && self.ptr_ok(j, m.m2, K_NFREE, x, m.env, 0)
                    }
                    View::Abs(_, body, _) => self.ptr_ok(j, m.m1, K_NFREE, body, m.env, 0),
                    _ => false,
                },
                _ => false,
            },
            K_BVOK => {
                if !self.view_at(m.src).is_tm() {
                    return false;
                }
                if u64::from(self.rng_at(m.src)) <= cut {
                    return true;
                }
                match self.view_at(m.src) {
                    View::Bvar(i, ty) => u64::from(i) != cut || ty == m.env,
                    View::App(f, x, _) => {
                        self.ptr_ok(j, m.m1, K_BVOK, f, m.env, cut) && self.ptr_ok(j, m.m2, K_BVOK, x, m.env, cut)
                    }
                    View::Abs(_, body, _) => self.ptr_ok(j, m.m1, K_BVOK, body, m.env, cut + 1),
                    View::Const(..) | View::Fvar(..) => true,
                    _ => false,
                }
            }
            K_TYINST => match self.view_at(m.src) {
                View::TyVar(s) => match self.look_ty(m.env, s) {
                    Some(p) => m.dst == p.1,
                    None => m.dst == m.src,
                },
                View::TyOp0(_) => m.dst == m.src,
                View::TyOp1(n, x) => self.ptr_ok(j, m.m1, K_TYINST, x, m.env, 0) && vd == View::TyOp1(n, d1),
                View::TyOp2(n, x, y) => {
                    self.ptr_ok(j, m.m1, K_TYINST, x, m.env, 0)
                        && self.ptr_ok(j, m.m2, K_TYINST, y, m.env, 0)
                        && vd == View::TyOp2(n, d1, d2)
                }
                _ => false,
            },
            K_TMINST => match self.view_at(m.src) {
                View::Const(n, ty) => self.ptr_ok(j, m.m1, K_TYINST, ty, m.env, 0) && vd == View::Const(n, d1),
                View::Fvar(n, ty) => self.ptr_ok(j, m.m1, K_TYINST, ty, m.env, 0) && vd == View::Fvar(n, d1),
                View::Bvar(i, ty) => self.ptr_ok(j, m.m1, K_TYINST, ty, m.env, 0) && vd == View::Bvar(i, d1),
                View::App(f, x, ty) => {
                    self.ptr_ok(j, m.m1, K_TMINST, f, m.env, 0)
                        && self.ptr_ok(j, m.m2, K_TMINST, x, m.env, 0)
                        && self.ptr_ok(j, m.m3, K_TYINST, ty, m.env, 0)
                        && vd == View::App(d1, d2, d3)
                }
                View::Abs(bty, body, ty) => {
                    self.ptr_ok(j, m.m1, K_TYINST, bty, m.env, 0)
                        && self.ptr_ok(j, m.m2, K_TMINST, body, m.env, 0)
                        && self.ptr_ok(j, m.m3, K_TYINST, ty, m.env, 0)
                        && vd == View::Abs(d1, d2, d3)
                }
                _ => false,
            },
            K_FSUB => match self.view_at(m.src) {
                View::Fvar(n, ty) => match self.look_fv(m.env, n, ty) {
                    Some(p) => m.dst == p.1,
                    None => m.dst == m.src,
                },
                View::Const(..) | View::Bvar(..) => m.dst == m.src,
                View::App(f, x, ty) => {
                    self.ptr_ok(j, m.m1, K_FSUB, f, m.env, 0)
                        && self.ptr_ok(j, m.m2, K_FSUB, x, m.env, 0)
                        && vd == View::App(d1, d2, ty)
                }
                View::Abs(bty, body, ty) => {
                    self.ptr_ok(j, m.m1, K_FSUB, body, m.env, 0) && vd == View::Abs(bty, d1, ty)
                }
                _ => false,
            },
            K_MEM => match self.view_at(m.src) {
                View::HCons(hd, tl) => m.env == hd || self.ptr_ok(j, m.m1, K_MEM, tl, m.env, 0),
                _ => false,
            },
            K_SUB => match self.view_at(m.src) {
                View::HNil => true,
                View::HCons(hd, tl) => {
                    ((m.cut != 0 && u64::from(hd) == cut - 1) || self.ptr_ok(j, m.m1, K_MEM, m.env, hd, 0))
                        && self.ptr_ok(j, m.m2, K_SUB, tl, m.env, cut)
                }
                _ => false,
            },
            K_NFREEL => match self.view_at(m.src) {
                View::HNil => true,
                View::HCons(hd, tl) => {
                    self.ptr_ok(j, m.m1, K_NFREE, hd, m.env, 0) && self.ptr_ok(j, m.m2, K_NFREEL, tl, m.env, 0)
                }
                _ => false,
            },
            K_MAPSUB => match self.view_at(m.src) {
                View::HNil => true,
                View::HCons(hd, tl) => {
                    let k = if m.cut == 0 { K_FSUB } else { K_TMINST };
                    self.ptr_ok(j, m.m1, k, hd, m.env, 0)
                        && self.ptr_ok(j, m.m2, K_MEM, m.dst, d1, 0)
                        && self.ptr_ok(j, m.m3, K_MAPSUB, tl, m.env, cut)
                        && d3 == m.dst
                }
                _ => false,
            },
            _ => false,
        }
    }

    /// `PanZk.ZkHol.baseOk`.
    pub fn base_ok(&self) -> Result<(), String> {
        for h in 0..self.ar.len() as u32 {
            if !self.row_ok(h) {
                return Err(format!("arena row {h} ({:?}) is not well formed", self.ar[h as usize]));
            }
        }
        if !self.tables_ok() {
            return Err("tables".into());
        }
        if !self.envs_ok() {
            return Err("environments".into());
        }
        for (j, m) in self.memo.iter().enumerate() {
            if !self.memo_ok(j as u32, m) {
                return Err(format!("memo row {j} ({m:?}) does not check"));
            }
        }
        if !self.abs_covered() {
            return Err("an abstraction has no binder row".into());
        }
        Ok(())
    }
}

impl Dag {
    fn step_at(&self, k: u32) -> Step {
        self.steps.get(k as usize).copied().unwrap_or_default()
    }

    fn ob_d(&self, p: u32, kind: u8, src: u32, env: u32, cut: u64, dst: u32) -> bool {
        self.w.memo.get(p as usize).is_some_and(|q| {
            q.kind == kind && q.src == src && q.env == env && u64::from(q.cut) == cut && q.dst == dst
        })
    }

    fn ob_n(&self, p: u32, kind: u8, src: u32, env: u32, cut: u64) -> bool {
        self.w
            .memo
            .get(p as usize)
            .is_some_and(|q| q.kind == kind && q.src == src && q.env == env && u64::from(q.cut) == cut)
    }

    /// `PanZk.ZkHol.eqParts`.
    pub fn eq_parts(w: &Witness, c: u32) -> Option<(u32, u32, u32)> {
        Self::eq_parts_in(&w.ar, c)
    }

    fn eq_parts_in(ar: &[Node], c: u32) -> Option<(u32, u32, u32)> {
        let view = |h: u32| ar.get(h as usize).map_or(View::Bad, Node::view);
        let View::App(c1, r, tb) = view(c) else { return None };
        let View::App(e, l, a1) = view(c1) else { return None };
        let View::Const(n, eq_ty) = view(e) else { return None };
        let (View::TyOp2(n1, al, b), View::TyOp2(n2, al2, a1b)) = (view(a1), view(eq_ty)) else {
            return None;
        };
        (n == NAME_EQ
            && n1 == NAME_ARROW
            && n2 == NAME_ARROW
            && al2 == al
            && a1b == a1
            && view(b) == View::TyOp0(NAME_BOOL)
            && view(tb) == View::TyOp0(NAME_BOOL))
            .then_some((l, r, al))
    }

    /// `PanZk.ZkHol.ruleOk`.
    pub fn rule_ok(&self, k: u32, s: &Step) -> bool {
        let w = &self.w;
        let s0 = self.step_at(s.p0);
        let s1 = self.step_at(s.p1);
        let ep = |c| Self::eq_parts(w, c);
        match s.rule {
            R_REFL => ep(s.concl).is_some_and(|(l, r, _)| l == r),
            R_TRANS => {
                s.p0 < k
                    && s.p1 < k
                    && match (ep(s0.concl), ep(s1.concl), ep(s.concl)) {
                        (Some((l, m, a)), Some((m2, r, a2)), Some((l3, r3, a3))) => {
                            m == m2
                                && a == a2
                                && l3 == l
                                && r3 == r
                                && a3 == a
                                && self.ob_n(s.o1, K_SUB, s0.hyps, s.hyps, 0)
                                && self.ob_n(s.o2, K_SUB, s1.hyps, s.hyps, 0)
                        }
                        _ => false,
                    }
            }
            R_APP => {
                s.p0 < k
                    && s.p1 < k
                    && match (ep(s0.concl), ep(s1.concl), ep(s.concl)) {
                        (Some((f, g, phi)), Some((x, y, a2)), Some((ll, rr, b2))) => match w.view_at(phi) {
                            View::TyOp2(n, a, b) => {
                                n == NAME_ARROW
                                    && a2 == a
                                    && b2 == b
                                    && w.view_at(ll) == View::App(f, x, b)
                                    && w.view_at(rr) == View::App(g, y, b)
                                    && self.ob_n(s.o1, K_SUB, s0.hyps, s.hyps, 0)
                                    && self.ob_n(s.o2, K_SUB, s1.hyps, s.hyps, 0)
                            }
                            _ => false,
                        },
                        _ => false,
                    }
            }
            R_ABS => {
                s.p0 < k
                    && match (w.view_at(s.aux), ep(s0.concl), ep(s.concl)) {
                        (View::Fvar(_, vty), Some((l, r, al)), Some((ll, rr, be))) => {
                            match (w.view_at(ll), w.view_at(rr)) {
                                (View::Abs(t1, bl, b1), View::Abs(t2, br, b2)) => {
                                    w.view_at(be) == View::TyOp2(NAME_ARROW, vty, al)
                                        && t1 == vty
                                        && t2 == vty
                                        && b1 == be
                                        && b2 == be
                                        && self.ob_d(s.o1, K_CLOSE, l, s.aux, 0, bl)
                                        && self.ob_d(s.o2, K_CLOSE, r, s.aux, 0, br)
                                        && self.ob_n(s.o3, K_NFREEL, s0.hyps, s.aux, 0)
                                        && self.ob_n(s.o4, K_SUB, s0.hyps, s.hyps, 0)
                                }
                                _ => false,
                            }
                        }
                        _ => false,
                    }
            }
            R_BETA => match ep(s.concl) {
                Some((ll, res, cod)) => match w.view_at(ll) {
                    View::App(ab, arg, cod2) => match w.view_at(ab) {
                        View::Abs(bty, body, phi) => {
                            cod2 == cod
                                && w.view_at(phi) == View::TyOp2(NAME_ARROW, bty, cod)
                                && self.ob_d(s.o1, K_TSUB, body, arg, 0, res)
                        }
                        _ => false,
                    },
                    _ => false,
                },
                None => false,
            },
            R_ASSUME => self.ob_n(s.o1, K_MEM, s.hyps, s.concl, 0),
            R_EQMP => {
                s.p0 < k
                    && s.p1 < k
                    && match ep(s0.concl) {
                        Some((l, r, al)) => {
                            w.view_at(al) == View::TyOp0(NAME_BOOL)
                                && l == s1.concl
                                && r == s.concl
                                && self.ob_n(s.o1, K_SUB, s0.hyps, s.hyps, 0)
                                && self.ob_n(s.o2, K_SUB, s1.hyps, s.hyps, 0)
                        }
                        None => false,
                    }
            }
            R_DEDUCT => {
                s.p0 < k
                    && s.p1 < k
                    && match ep(s.concl) {
                        Some((t, u, be)) => {
                            t == s0.concl
                                && u == s1.concl
                                && w.view_at(be) == View::TyOp0(NAME_BOOL)
                                && self.ob_n(s.o1, K_SUB, s0.hyps, s.hyps, u64::from(s1.concl) + 1)
                                && self.ob_n(s.o2, K_SUB, s1.hyps, s.hyps, u64::from(s0.concl) + 1)
                        }
                        None => false,
                    }
            }
            R_SUBST => {
                s.p0 < k
                    && self.ob_d(s.o1, K_FSUB, s0.concl, s.aux, 0, s.concl)
                    && self.ob_d(s.o2, K_MAPSUB, s0.hyps, s.aux, 0, s.hyps)
            }
            R_INST => {
                s.p0 < k
                    && self.ob_d(s.o1, K_TMINST, s0.concl, s.aux, 0, s.concl)
                    && self.ob_d(s.o2, K_MAPSUB, s0.hyps, s.aux, 1, s.hyps)
            }
            R_AXIOM => match self.axs.get(s.aux as usize) {
                Some(&(ah, ac)) => ac == s.concl && self.ob_n(s.o1, K_SUB, ah, s.hyps, 0),
                None => false,
            },
            _ => false,
        }
    }

    /// `PanZk.ZkHol.stepOk`.
    pub fn step_ok(&self, k: u32, s: &Step) -> bool {
        self.sequent_ok(s) && self.rule_ok(k, s)
    }

    fn sequent_ok(&self, s: &Step) -> bool {
        let w = &self.w;
        w.view_at(s.concl).is_tm()
            && w.view_at(w.ty_at(s.concl)) == View::TyOp0(NAME_BOOL)
            && w.rng_at(s.concl) == 0
            && w.view_at(s.hyps).is_list()
    }

    /// `PanZk.ZkHol.exports`.
    pub fn exports(&self, hyps: u32, concl: u32) -> bool {
        check_dag(self).is_ok() && self.steps.iter().any(|s| s.hyps == hyps && s.concl == concl)
    }
}

/// `PanZk.ZkHol.checkDag`, with the first failing check named.
pub fn check_dag(d: &Dag) -> Result<(), String> {
    d.w.base_ok()?;
    incremental::check_steps(d, 0..d.steps.len())
}

// ------------------------------------------------------------------------------------------------
// The honest prover
// ------------------------------------------------------------------------------------------------

/// A sequent built by [`Builder`]: hypothesis term handles and the conclusion handle.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Seq {
    pub hyps: Vec<u32>,
    pub concl: u32,
}

/// Memo obligations are indexed by environment handle. Preserve order
/// and repeated keys because lookup uses the first matching binding.
#[derive(Default)]
struct Environments {
    rows: Vec<Vec<(u32, u32)>>,
    ids: HashMap<Vec<(u32, u32)>, u32>,
}

impl Environments {
    fn intern(&mut self, pairs: &[(u32, u32)]) -> u32 {
        if let Some(&id) = self.ids.get(pairs) {
            return id;
        }
        let id = self.rows.len() as u32;
        self.rows.push(pairs.to_vec());
        self.ids.insert(pairs.to_vec(), id);
        id
    }
}

/// Builds a hash-consed arena, its memo table and a proof DAG.
pub struct Builder {
    ar: Vec<Node>,
    index: HashMap<View, u32>,
    names: Vec<Vec<String>>,
    name_index: HashMap<Vec<String>, u32>,
    strs: Vec<String>,
    str_index: HashMap<String, u32>,
    memo: Vec<MRow>,
    memo_index: HashMap<(u8, u32, u32, u32, u32), u32>,
    ty_envs: Environments,
    fv_envs: Environments,
    axs: Vec<(u32, u32)>,
    steps: Vec<Step>,
    seqs: Vec<Seq>,
}

impl Default for Builder {
    fn default() -> Self {
        Self::new()
    }
}

impl Builder {
    pub fn new() -> Self {
        let mut b = Builder {
            ar: Vec::new(),
            index: HashMap::new(),
            names: Vec::new(),
            name_index: HashMap::new(),
            strs: Vec::new(),
            str_index: HashMap::new(),
            memo: Vec::new(),
            memo_index: HashMap::new(),
            ty_envs: Environments::default(),
            fv_envs: Environments::default(),
            axs: Vec::new(),
            steps: Vec::new(),
            seqs: Vec::new(),
        };
        b.name(&["="]);
        b.name(&["->"]);
        b.name(&["bool"]);
        b
    }

    pub fn name(&mut self, comps: &[&str]) -> u32 {
        let key: Vec<String> = comps.iter().map(|s| s.to_string()).collect();
        if let Some(&i) = self.name_index.get(&key) {
            return i;
        }
        let i = self.names.len() as u32;
        self.names.push(key.clone());
        self.name_index.insert(key, i);
        i
    }

    pub fn str_handle(&mut self, s: &str) -> u32 {
        if let Some(&i) = self.str_index.get(s) {
            return i;
        }
        let i = self.strs.len() as u32;
        self.strs.push(s.to_string());
        self.str_index.insert(s.to_string(), i);
        i
    }

    fn view_at(&self, h: u32) -> View {
        self.ar[h as usize].view()
    }

    /// The view of arena row `h`.
    pub fn view(&self, h: u32) -> View {
        self.view_at(h)
    }

    fn rng_at(&self, h: u32) -> u16 {
        self.ar[h as usize].rng
    }

    pub fn ty_of(&self, h: u32) -> u32 {
        self.view_at(h).ty()
    }

    fn node(&mut self, tag: u8, rng: u16, a: u32, b: u32, c: u32) -> u32 {
        let n = Node { tag, rng, a, b, c };
        let v = n.view();
        if let Some(&h) = self.index.get(&v) {
            assert_eq!(self.ar[h as usize], n, "one view, two rows");
            return h;
        }
        let h = self.ar.len() as u32;
        self.ar.push(n);
        self.index.insert(v, h);
        h
    }

    pub fn ty_var(&mut self, s: &str) -> u32 {
        let s = self.str_handle(s);
        self.node(T_TYVAR, 0, s, 0, 0)
    }
    pub fn ty_op0(&mut self, name: u32) -> u32 {
        self.node(T_TYOP0, 0, name, 0, 0)
    }
    pub fn ty_op1(&mut self, name: u32, x: u32) -> u32 {
        self.node(T_TYOP1, 0, name, x, 0)
    }
    pub fn ty_op2(&mut self, name: u32, x: u32, y: u32) -> u32 {
        self.node(T_TYOP2, 0, name, x, y)
    }
    pub fn bool_ty(&mut self) -> u32 {
        self.ty_op0(NAME_BOOL)
    }
    pub fn arrow(&mut self, x: u32, y: u32) -> u32 {
        self.ty_op2(NAME_ARROW, x, y)
    }
    pub fn konst(&mut self, name: u32, ty: u32) -> u32 {
        self.node(T_CONST, 0, name, ty, 0)
    }
    pub fn fvar(&mut self, name: u32, ty: u32) -> u32 {
        self.node(T_FVAR, 0, name, ty, 0)
    }
    pub fn bvar(&mut self, i: u32, ty: u32) -> u32 {
        let rng = u16::try_from(i + 1).expect("de Bruijn index below 65535");
        self.node(T_BVAR, rng, i, ty, 0)
    }
    pub fn app(&mut self, f: u32, x: u32) -> u32 {
        let View::TyOp2(NAME_ARROW, dom, cod) = self.view_at(self.ty_of(f)) else {
            panic!("application of a non-function")
        };
        assert_eq!(dom, self.ty_of(x), "argument type");
        let rng = self.rng_at(f).max(self.rng_at(x));
        self.node(T_APP, rng, f, x, cod)
    }
    pub fn abs(&mut self, bty: u32, body: u32) -> u32 {
        let ty = self.arrow(bty, self.ty_of(body));
        let rng = self.rng_at(body).saturating_sub(1);
        let h = self.node(T_ABS, rng, bty, body, ty);
        self.bvok(body, bty, 0);
        h
    }
    pub fn eq(&mut self, l: u32, r: u32) -> u32 {
        let al = self.ty_of(l);
        let bo = self.bool_ty();
        let a1 = self.arrow(al, bo);
        let eq_ty = self.arrow(al, a1);
        let e = self.konst(NAME_EQ, eq_ty);
        let c1 = self.app(e, l);
        self.app(c1, r)
    }
    pub fn hlist(&mut self, hs: &[u32]) -> u32 {
        let mut l = self.node(T_HNIL, 0, 0, 0, 0);
        for &h in hs.iter().rev() {
            l = self.node(T_HCONS, 0, h, l, 0);
        }
        l
    }

    fn push_memo(&mut self, m: MRow) -> u32 {
        let key = (m.kind, m.src, m.env, m.cut, if m.kind == K_MAPSUB { m.dst } else { 0 });
        if let Some(&i) = self.memo_index.get(&key) {
            return i;
        }
        let i = self.memo.len() as u32;
        self.memo.push(m);
        self.memo_index.insert(key, i);
        i
    }

    fn memo_hit(&self, kind: u8, src: u32, env: u32, cut: u32) -> Option<(u32, u32)> {
        self.memo_index.get(&(kind, src, env, cut, 0)).map(|&i| (i, self.memo[i as usize].dst))
    }

    fn row(kind: u8, src: u32, env: u32, cut: u32, dst: u32, ms: [u32; 3]) -> MRow {
        MRow { kind, src, env, cut, dst, m1: ms[0], m2: ms[1], m3: ms[2] }
    }

    /// `termSubst cut arg src`: memo index and result.
    pub fn tsub(&mut self, src: u32, arg: u32, cut: u32) -> (u32, u32) {
        if let Some(r) = self.memo_hit(K_TSUB, src, arg, cut) {
            return r;
        }
        let (dst, ms) = if u32::from(self.rng_at(src)) <= cut {
            (src, [0; 3])
        } else {
            match self.view_at(src) {
                View::Bvar(i, ty) => {
                    if i == cut {
                        (arg, [0; 3])
                    } else if cut < i {
                        (self.bvar(i - 1, ty), [0; 3])
                    } else {
                        (src, [0; 3])
                    }
                }
                View::App(f, x, ty) => {
                    let (m1, f2) = self.tsub(f, arg, cut);
                    let (m2, x2) = self.tsub(x, arg, cut);
                    (self.node_app_raw(f2, x2, ty), [m1, m2, 0])
                }
                View::Abs(bty, body, ty) => {
                    let (m1, b2) = self.tsub(body, arg, cut + 1);
                    (self.node_abs_raw(bty, b2, ty), [m1, 0, 0])
                }
                _ => (src, [0; 3]),
            }
        };
        let i = self.push_memo(Self::row(K_TSUB, src, arg, cut, dst, ms));
        (i, dst)
    }

    fn node_app_raw(&mut self, f: u32, x: u32, ty: u32) -> u32 {
        let rng = self.rng_at(f).max(self.rng_at(x));
        self.node(T_APP, rng, f, x, ty)
    }

    fn node_abs_raw(&mut self, bty: u32, body: u32, ty: u32) -> u32 {
        let rng = self.rng_at(body).saturating_sub(1);
        let h = self.node(T_ABS, rng, bty, body, ty);
        self.bvok(body, bty, 0);
        h
    }

    /// `closeFv cut v src`.
    pub fn close(&mut self, src: u32, v: u32, cut: u32) -> (u32, u32) {
        if let Some(r) = self.memo_hit(K_CLOSE, src, v, cut) {
            return r;
        }
        let View::Fvar(vn, vty) = self.view_at(v) else { panic!("close by a non-variable") };
        let (dst, ms) = match self.view_at(src) {
            View::Fvar(n, ty) if n == vn && ty == vty => (self.bvar(cut, vty), [0; 3]),
            View::App(f, x, ty) => {
                let (m1, f2) = self.close(f, v, cut);
                let (m2, x2) = self.close(x, v, cut);
                (self.node_app_raw(f2, x2, ty), [m1, m2, 0])
            }
            View::Abs(bty, body, ty) => {
                let (m1, b2) = self.close(body, v, cut + 1);
                (self.node_abs_raw(bty, b2, ty), [m1, 0, 0])
            }
            _ => (src, [0; 3]),
        };
        let i = self.push_memo(Self::row(K_CLOSE, src, v, cut, dst, ms));
        (i, dst)
    }

    /// `fvFree v src`.
    pub fn nfree(&mut self, src: u32, v: u32) -> u32 {
        if let Some((i, _)) = self.memo_hit(K_NFREE, src, v, 0) {
            return i;
        }
        let ms = match self.view_at(src) {
            View::Fvar(..) => {
                assert_ne!(src, v, "variable free in a hypothesis");
                [0; 3]
            }
            View::App(f, x, _) => [self.nfree(f, v), self.nfree(x, v), 0],
            View::Abs(_, body, _) => [self.nfree(body, v), 0, 0],
            _ => [0; 3],
        };
        self.push_memo(Self::row(K_NFREE, src, v, 0, 0, ms))
    }

    /// Loose `bvar cut` of `src` have type `b`.
    pub fn bvok(&mut self, src: u32, b: u32, cut: u32) -> u32 {
        if let Some((i, _)) = self.memo_hit(K_BVOK, src, b, cut) {
            return i;
        }
        let ms = if u32::from(self.rng_at(src)) <= cut {
            [0; 3]
        } else {
            match self.view_at(src) {
                View::App(f, x, _) => [self.bvok(f, b, cut), self.bvok(x, b, cut), 0],
                View::Abs(_, body, _) => [self.bvok(body, b, cut + 1), 0, 0],
                View::Bvar(i, ty) => {
                    assert!(i != cut || ty == b, "bound variable of the wrong type");
                    [0; 3]
                }
                _ => [0; 3],
            }
        };
        self.push_memo(Self::row(K_BVOK, src, b, cut, 0, ms))
    }

    fn ty_env(&self, e: u32) -> &[(u32, u32)] {
        &self.ty_envs.rows[e as usize]
    }

    /// `tySubst σ src`.
    pub fn tyinst(&mut self, src: u32, env: u32) -> (u32, u32) {
        if let Some(r) = self.memo_hit(K_TYINST, src, env, 0) {
            return r;
        }
        let (dst, ms) = match self.view_at(src) {
            View::TyVar(s) => (self.ty_env(env).iter().find(|p| p.0 == s).map_or(src, |p| p.1), [0; 3]),
            View::TyOp1(n, x) => {
                let (m1, x2) = self.tyinst(x, env);
                (self.ty_op1(n, x2), [m1, 0, 0])
            }
            View::TyOp2(n, x, y) => {
                let (m1, x2) = self.tyinst(x, env);
                let (m2, y2) = self.tyinst(y, env);
                (self.ty_op2(n, x2, y2), [m1, m2, 0])
            }
            _ => (src, [0; 3]),
        };
        let i = self.push_memo(Self::row(K_TYINST, src, env, 0, dst, ms));
        (i, dst)
    }

    /// `tmTySubst σ src`.
    pub fn tminst(&mut self, src: u32, env: u32) -> (u32, u32) {
        if let Some(r) = self.memo_hit(K_TMINST, src, env, 0) {
            return r;
        }
        let (dst, ms) = match self.view_at(src) {
            View::Const(n, ty) => {
                let (m1, t2) = self.tyinst(ty, env);
                (self.konst(n, t2), [m1, 0, 0])
            }
            View::Fvar(n, ty) => {
                let (m1, t2) = self.tyinst(ty, env);
                (self.fvar(n, t2), [m1, 0, 0])
            }
            View::Bvar(i, ty) => {
                let (m1, t2) = self.tyinst(ty, env);
                (self.bvar(i, t2), [m1, 0, 0])
            }
            View::App(f, x, ty) => {
                let (m1, f2) = self.tminst(f, env);
                let (m2, x2) = self.tminst(x, env);
                let (m3, t2) = self.tyinst(ty, env);
                (self.node_app_raw(f2, x2, t2), [m1, m2, m3])
            }
            View::Abs(bty, body, ty) => {
                let (m1, b2) = self.tyinst(bty, env);
                let (m2, body2) = self.tminst(body, env);
                let (m3, t2) = self.tyinst(ty, env);
                (self.node_abs_raw(b2, body2, t2), [m1, m2, m3])
            }
            _ => panic!("type instantiation of a non-term"),
        };
        let i = self.push_memo(Self::row(K_TMINST, src, env, 0, dst, ms));
        (i, dst)
    }

    /// `fvSubst θ src`.
    pub fn fsub(&mut self, src: u32, env: u32) -> (u32, u32) {
        if let Some(r) = self.memo_hit(K_FSUB, src, env, 0) {
            return r;
        }
        let (dst, ms) = match self.view_at(src) {
            View::Fvar(..) => {
                let found = self.fv_envs.rows[env as usize].iter().find(|p| self.view_at(p.0) == self.view_at(src));
                (found.map_or(src, |p| p.1), [0; 3])
            }
            View::App(f, x, ty) => {
                let (m1, f2) = self.fsub(f, env);
                let (m2, x2) = self.fsub(x, env);
                (self.node_app_raw(f2, x2, ty), [m1, m2, 0])
            }
            View::Abs(bty, body, ty) => {
                let (m1, b2) = self.fsub(body, env);
                (self.node_abs_raw(bty, b2, ty), [m1, 0, 0])
            }
            _ => (src, [0; 3]),
        };
        let i = self.push_memo(Self::row(K_FSUB, src, env, 0, dst, ms));
        (i, dst)
    }

    /// `x ∈ l`.
    pub fn mem(&mut self, l: u32, x: u32) -> u32 {
        if let Some((i, _)) = self.memo_hit(K_MEM, l, x, 0) {
            return i;
        }
        let View::HCons(hd, tl) = self.view_at(l) else { panic!("{x} not in the list") };
        let ms = if hd == x { [0; 3] } else { [self.mem(tl, x), 0, 0] };
        self.push_memo(Self::row(K_MEM, l, x, 0, 0, ms))
    }

    /// Every member of `l1` is in `l2` or is `cut - 1`.
    pub fn sub(&mut self, l1: u32, l2: u32, cut: u32) -> u32 {
        if let Some((i, _)) = self.memo_hit(K_SUB, l1, l2, cut) {
            return i;
        }
        let ms = match self.view_at(l1) {
            View::HCons(hd, tl) => {
                let m1 = if cut != 0 && hd == cut - 1 { 0 } else { self.mem(l2, hd) };
                [m1, self.sub(tl, l2, cut), 0]
            }
            _ => [0; 3],
        };
        self.push_memo(Self::row(K_SUB, l1, l2, cut, 0, ms))
    }

    /// `v` free in no member of `l`.
    pub fn nfreel(&mut self, l: u32, v: u32) -> u32 {
        if let Some((i, _)) = self.memo_hit(K_NFREEL, l, v, 0) {
            return i;
        }
        let ms = match self.view_at(l) {
            View::HCons(hd, tl) => [self.nfree(hd, v), self.nfreel(tl, v), 0],
            _ => [0; 3],
        };
        self.push_memo(Self::row(K_NFREEL, l, v, 0, 0, ms))
    }

    /// The image of every member of `l1` under environment `env` (mode 0 `fvSubst`, 1
    /// `tmTySubst`) is in `l2`.
    pub fn mapsub(&mut self, l1: u32, env: u32, mode: u32, l2: u32) -> u32 {
        if let Some(&i) = self.memo_index.get(&(K_MAPSUB, l1, env, mode, l2)) {
            return i;
        }
        let ms = match self.view_at(l1) {
            View::HCons(hd, tl) => {
                let (m1, d1) = if mode == 0 { self.fsub(hd, env) } else { self.tminst(hd, env) };
                let m2 = self.mem(l2, d1);
                let m3 = self.mapsub(tl, env, mode, l2);
                [m1, m2, m3]
            }
            _ => [0; 3],
        };
        self.push_memo(Self::row(K_MAPSUB, l1, env, mode, l2, ms))
    }

    // --------------------------------------------------------------------------------------------
    // Steps
    // --------------------------------------------------------------------------------------------

    pub fn sequents(&self) -> &[Seq] {
        &self.seqs
    }

    pub fn eq_parts(&self, c: u32) -> Option<(u32, u32, u32)> {
        Dag::eq_parts_in(&self.ar, c)
    }

    pub fn seq(&self, k: u32) -> &Seq {
        &self.seqs[k as usize]
    }

    fn union(a: &[u32], b: &[u32]) -> Vec<u32> {
        let mut out = a.to_vec();
        for &x in b {
            if !out.contains(&x) {
                out.push(x);
            }
        }
        out
    }

    fn push_step(&mut self, mut s: Step, hyps: Vec<u32>, concl: u32) -> u32 {
        s.concl = concl;
        s.hyps = self.hlist(&hyps);
        let k = self.steps.len() as u32;
        self.steps.push(s);
        self.seqs.push(Seq { hyps, concl });
        k
    }

    fn sub_into(&mut self, from: &[u32], to: u32) -> u32 {
        let l = self.hlist(from);
        self.sub(l, to, 0)
    }

    /// `⊢ t = t`.
    pub fn refl(&mut self, t: u32) -> u32 {
        let c = self.eq(t, t);
        self.push_step(Step { rule: R_REFL, ..Default::default() }, vec![], c)
    }

    /// From `l = m` and `m = r`, `l = r`.
    pub fn trans(&mut self, p0: u32, p1: u32) -> u32 {
        let (s0, s1) = (self.seq(p0).clone(), self.seq(p1).clone());
        let (l, _, _) = self.eq_parts(s0.concl).expect("trans: not an equation");
        let (_, r, _) = self.eq_parts(s1.concl).expect("trans: not an equation");
        let c = self.eq(l, r);
        let hyps = Self::union(&s0.hyps, &s1.hyps);
        let hl = self.hlist(&hyps);
        let o1 = self.sub_into(&s0.hyps, hl);
        let o2 = self.sub_into(&s1.hyps, hl);
        self.push_step(Step { rule: R_TRANS, p0, p1, o1, o2, ..Default::default() }, hyps, c)
    }

    /// From `f = g` and `x = y`, `f x = g y`.
    pub fn app_thm(&mut self, p0: u32, p1: u32) -> u32 {
        let (s0, s1) = (self.seq(p0).clone(), self.seq(p1).clone());
        let (f, g, _) = self.eq_parts(s0.concl).expect("appThm: not an equation");
        let (x, y, _) = self.eq_parts(s1.concl).expect("appThm: not an equation");
        let fx = self.app(f, x);
        let gy = self.app(g, y);
        let c = self.eq(fx, gy);
        let hyps = Self::union(&s0.hyps, &s1.hyps);
        let hl = self.hlist(&hyps);
        let o1 = self.sub_into(&s0.hyps, hl);
        let o2 = self.sub_into(&s1.hyps, hl);
        self.push_step(Step { rule: R_APP, p0, p1, o1, o2, ..Default::default() }, hyps, c)
    }

    /// From `l = r`, `(λv. l) = (λv. r)` for the free variable row `v`.
    pub fn abs_thm(&mut self, p0: u32, v: u32) -> u32 {
        let s0 = self.seq(p0).clone();
        let (l, r, _) = self.eq_parts(s0.concl).expect("absThm: not an equation");
        let View::Fvar(_, vty) = self.view_at(v) else { panic!("absThm: not a variable") };
        let (o1, bl) = self.close(l, v, 0);
        let (o2, br) = self.close(r, v, 0);
        let ll = self.abs(vty, bl);
        let rr = self.abs(vty, br);
        let c = self.eq(ll, rr);
        let h0 = self.hlist(&s0.hyps);
        let o3 = self.nfreel(h0, v);
        let o4 = self.sub(h0, h0, 0);
        self.push_step(Step { rule: R_ABS, p0, aux: v, o1, o2, o3, o4, ..Default::default() }, s0.hyps, c)
    }

    /// `⊢ (λx. body) arg = body[arg/x]` for the redex row `redex`.
    pub fn beta(&mut self, redex: u32) -> u32 {
        let View::App(ab, arg, _) = self.view_at(redex) else { panic!("beta: not an application") };
        let View::Abs(_, body, _) = self.view_at(ab) else { panic!("beta: not a redex") };
        let (o1, res) = self.tsub(body, arg, 0);
        let c = self.eq(redex, res);
        self.push_step(Step { rule: R_BETA, o1, ..Default::default() }, vec![], c)
    }

    /// `t ⊢ t`.
    pub fn assume(&mut self, t: u32) -> u32 {
        let hl = self.hlist(&[t]);
        let o1 = self.mem(hl, t);
        self.push_step(Step { rule: R_ASSUME, o1, ..Default::default() }, vec![t], t)
    }

    /// From `l = r` and `l`, `r`.
    pub fn eq_mp(&mut self, p0: u32, p1: u32) -> u32 {
        let (s0, s1) = (self.seq(p0).clone(), self.seq(p1).clone());
        let (_, r, _) = self.eq_parts(s0.concl).expect("eqMp: not an equation");
        let hyps = Self::union(&s0.hyps, &s1.hyps);
        let hl = self.hlist(&hyps);
        let o1 = self.sub_into(&s0.hyps, hl);
        let o2 = self.sub_into(&s1.hyps, hl);
        self.push_step(Step { rule: R_EQMP, p0, p1, o1, o2, ..Default::default() }, hyps, r)
    }

    /// From `t` and `u`, `t = u` with each discharged from the other's hypotheses.
    pub fn deduct(&mut self, p0: u32, p1: u32) -> u32 {
        let (s0, s1) = (self.seq(p0).clone(), self.seq(p1).clone());
        let c = self.eq(s0.concl, s1.concl);
        let a: Vec<u32> = s0.hyps.iter().copied().filter(|&h| h != s1.concl).collect();
        let b: Vec<u32> = s1.hyps.iter().copied().filter(|&h| h != s0.concl).collect();
        let hyps = Self::union(&a, &b);
        let hl = self.hlist(&hyps);
        let h0 = self.hlist(&s0.hyps);
        let h1 = self.hlist(&s1.hyps);
        let o1 = self.sub(h0, hl, s1.concl + 1);
        let o2 = self.sub(h1, hl, s0.concl + 1);
        self.push_step(Step { rule: R_DEDUCT, p0, p1, o1, o2, ..Default::default() }, hyps, c)
    }

    /// Substitute closed terms for free variables: `theta` pairs free variable rows with terms.
    pub fn subst(&mut self, p0: u32, theta: &[(u32, u32)]) -> u32 {
        let env = self.fv_envs.intern(theta);
        let s0 = self.seq(p0).clone();
        let (o1, c) = self.fsub(s0.concl, env);
        let mut hyps = Vec::new();
        for &h in &s0.hyps {
            let (_, h2) = self.fsub(h, env);
            if !hyps.contains(&h2) {
                hyps.push(h2);
            }
        }
        let hl = self.hlist(&hyps);
        let h0 = self.hlist(&s0.hyps);
        let o2 = self.mapsub(h0, env, 0, hl);
        self.push_step(Step { rule: R_SUBST, p0, aux: env, o1, o2, ..Default::default() }, hyps, c)
    }

    /// Instantiate type variables: `sigma` pairs type variable names with type rows.
    pub fn inst_type(&mut self, p0: u32, sigma: &[(&str, u32)]) -> u32 {
        let pairs: Vec<(u32, u32)> = sigma.iter().map(|&(s, t)| (self.str_handle(s), t)).collect();
        let env = self.ty_envs.intern(&pairs);
        let s0 = self.seq(p0).clone();
        let (o1, c) = self.tminst(s0.concl, env);
        let mut hyps = Vec::new();
        for &h in &s0.hyps {
            let (_, h2) = self.tminst(h, env);
            if !hyps.contains(&h2) {
                hyps.push(h2);
            }
        }
        let hl = self.hlist(&hyps);
        let h0 = self.hlist(&s0.hyps);
        let o2 = self.mapsub(h0, env, 1, hl);
        self.push_step(Step { rule: R_INST, p0, aux: env, o1, o2, ..Default::default() }, hyps, c)
    }

    /// Declare the axiom `hyps ⊢ concl`; returns its index.
    pub fn axiom(&mut self, hyps: &[u32], concl: u32) -> u32 {
        let hl = self.hlist(hyps);
        self.axs.push((hl, concl));
        self.axs.len() as u32 - 1
    }

    /// Use axiom `i`.
    pub fn use_axiom(&mut self, i: u32) -> u32 {
        let (ah, ac) = self.axs[i as usize];
        let o1 = self.sub(ah, ah, 0);
        let hyps = self.list_items(ah);
        self.push_step(Step { rule: R_AXIOM, aux: i, o1, ..Default::default() }, hyps, ac)
    }

    fn list_items(&self, mut l: u32) -> Vec<u32> {
        let mut out = Vec::new();
        while let View::HCons(hd, tl) = self.view_at(l) {
            out.push(hd);
            l = tl;
        }
        out
    }

    /// The current tables, arena and memo as a witness.
    pub fn peek(&self) -> Witness {
        Witness {
            ar: self.ar.clone(),
            tb: Tables { names: self.names.clone(), strs: self.strs.clone() },
            memo: self.memo.clone(),
            ty_envs: self.ty_envs.rows.clone(),
            fv_envs: self.fv_envs.rows.clone(),
        }
    }

    pub fn finish(self) -> Dag {
        let w = Witness {
            ar: self.ar,
            tb: Tables { names: self.names, strs: self.strs },
            memo: self.memo,
            ty_envs: self.ty_envs.rows,
            fv_envs: self.fv_envs.rows,
        };
        Dag { w, axs: self.axs, steps: self.steps }
    }
}

/// The multi-step test derivation: all ten primitive rules and one axiom, over a free type
/// variable `'a`, a free variable `x : 'a`, a constant `c : 'a`, a constant `p : bool` and an
/// axiom `⊢ q`. Returns the DAG and the index of its last step.
pub fn sample_dag() -> (Dag, u32) {
    let mut b = Builder::new();
    let ta = b.ty_var("a");
    let bo = b.bool_ty();
    let nx = b.name(&["x"]);
    let nc = b.name(&["c"]);
    let np = b.name(&["p"]);
    let nq = b.name(&["q"]);
    let x = b.fvar(nx, ta);
    let c = b.konst(nc, ta);
    let p = b.konst(np, bo);
    let q = b.konst(nq, bo);
    // (λy:'a. y) x
    let y0 = b.bvar(0, ta);
    let id_a = b.abs(ta, y0);
    let redex = b.app(id_a, x);
    let s0 = b.refl(x); //                       ⊢ x = x
    let s1 = b.beta(redex); //                   ⊢ (λy. y) x = x
    let s2 = b.trans(s1, s0); //                 ⊢ (λy. y) x = x
    let s3 = b.abs_thm(s2, x); //                ⊢ (λx. (λy. y) x) = (λx. x)
    let s4 = b.inst_type(s3, &[("a", bo)]); //   ⊢ (λx:bool. (λy. y) x) = (λx:bool. x)
    let _s5 = b.subst(s1, &[(x, c)]); //         ⊢ (λy. y) c = c
    let s6 = b.assume(p); //                     p ⊢ p
    let s7 = b.refl(p); //                       ⊢ p = p
    let s8 = b.app_thm(s4, s7); //               ⊢ F p = G p
    let gp = {
        let Some((_, gp, _)) = b.eq_parts(b.seq(s8).concl) else { unreachable!() };
        gp
    };
    let s9 = b.beta(gp); //                      ⊢ (λx. x) p = p
    let s10 = b.trans(s8, s9); //                ⊢ F p = p
    let fp = {
        let Some((fp, _, _)) = b.eq_parts(b.seq(s10).concl) else { unreachable!() };
        fp
    };
    let s11 = b.assume(fp); //                   F p ⊢ F p
    let s12 = b.eq_mp(s10, s11); //              F p ⊢ p
    let s13 = b.deduct(s12, s6); //              F p ⊢ p = p
    let ax = b.axiom(&[], q);
    let _s14 = b.use_axiom(ax); //               ⊢ q
    (b.finish(), s13)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn zkhol_env_sharing_preserves_first_match() {
        let mut b = Builder::new();
        let bo = b.bool_ty();
        let n = b.name(&["x"]);
        let x = b.fvar(n, bo);
        let n = b.name(&["p"]);
        let p = b.konst(n, bo);
        let n = b.name(&["q"]);
        let q = b.konst(n, bo);
        let s = b.assume(x);
        let a = b.subst(s, &[(x,p),(x,q)]);
        let memo = b.memo.len();
        let again = b.subst(s, &[(x,p),(x,q)]);
        assert_eq!(memo, b.memo.len());
        let other = b.subst(s, &[(x,q),(x,p)]);
        assert_eq!(b.seq(a), b.seq(again));
        assert_eq!(b.seq(a).concl, p);
        assert_eq!(b.seq(other).concl, q);
        let preview = b.peek();
        let d = b.finish();
        assert_eq!(preview, d.w);
        assert_eq!(d.w.fv_envs.len(), 2);
        check_dag(&d).unwrap();
    }

    #[test]
    fn binder_witnesses_match_first_position_and_require_exact_keys() {
        let (dag, _) = sample_dag();
        let mut w = dag.w;
        let reference = |w: &Witness| {
            w.ar.iter()
                .map(|n| match n.view() {
                    View::Abs(ty, body, _) => w.memo.iter().position(|m| {
                        m.kind == K_BVOK && m.cut == 0 && m.src == body && m.env == ty
                    }),
                    _ => Some(0),
                })
                .collect::<Vec<_>>()
        };
        let before = reference(&w);
        assert_eq!(w.binder_witnesses().collect::<Vec<_>>(), before);
        let i = w.ar.iter().position(|n| matches!(n.view(), View::Abs(..))).unwrap();
        let m = w.memo[before[i].unwrap()];
        w.memo.push(m);
        assert_eq!(w.binder_witnesses().collect::<Vec<_>>(), before);
        w.memo.retain(|q| !(q.kind == K_BVOK && q.cut == 0 && q.src == m.src && q.env == m.env));
        w.memo.extend([
            MRow { env: m.env ^ 1, ..m },
            MRow { src: m.src ^ 1, ..m },
            MRow { cut: 1, ..m },
            MRow { kind: K_CLOSE, ..m },
        ]);
        assert_eq!(w.binder_witnesses().collect::<Vec<_>>(), reference(&w));
        assert_eq!(w.binder_witnesses().nth(i), Some(None));
        assert!(!w.abs_covered());
        w.memo.insert(0, m);
        assert_eq!(w.binder_witnesses().nth(i), Some(Some(0)));
        assert!(w.abs_covered());
    }

    #[test]
    fn zkhol_pack_roundtrip() {
        let n = Node { tag: T_ABS, rng: 513, a: 0xDEAD_BEEF, b: 7, c: 0x8000_0001 };
        assert_eq!(Node::unpack(n.pack()), Some(n));
    }

    #[test]
    fn zkhol_sample_dag_checks() {
        let (d, last) = sample_dag();
        check_dag(&d).unwrap();
        let s = d.steps[last as usize];
        assert!(d.exports(s.hyps, s.concl));
        let rules: std::collections::BTreeSet<u8> = d.steps.iter().map(|s| s.rule).collect();
        assert_eq!(rules.len(), 11, "every rule tag is exercised");
    }

    #[test]
    fn zkhol_checker_teeth() {
        let (d, _) = sample_dag();
        // A premise that is not earlier.
        let mut bad = d.clone();
        let k = bad.steps.iter().position(|s| s.rule == R_EQMP).unwrap();
        bad.steps[k].p1 = k as u32;
        assert!(check_dag(&bad).is_err());
        // A spoofed bound-variable range.
        let mut bad = d.clone();
        let h = bad.w.ar.iter().position(|n| n.tag == T_BVAR).unwrap();
        bad.w.ar[h].rng = 0;
        assert!(check_dag(&bad).is_err());
        // `absThm` over a variable free in a hypothesis: a not-free row for `x` at `x`.
        let mut bad = d.clone();
        let v = bad.steps.iter().find(|s| s.rule == R_ABS).unwrap().aux;
        bad.w.memo.push(MRow { kind: K_NFREE, src: v, env: v, ..Default::default() });
        assert!(check_dag(&bad).is_err());
        // A rewritten conclusion.
        let mut bad = d.clone();
        let k = bad.steps.iter().position(|s| s.rule == R_BETA).unwrap();
        bad.steps[k].concl = bad.steps[0].concl;
        assert!(check_dag(&bad).is_err());
        // One flipped bit in a memo result.
        let mut bad = d;
        let j = bad.w.memo.iter().position(|m| m.kind == K_TSUB && m.dst != m.src).unwrap();
        bad.w.memo[j].dst ^= 1;
        assert!(check_dag(&bad).is_err());
    }
}
