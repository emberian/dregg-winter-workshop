import PanZk.ZkHol.Soundness
import PanZk.Bushel.HolExport
import Dsig.Tactics.StdAxioms

/-!
# Bushel laws as primitive-rule HOL derivations

`HolExport` emits a Bushel law as an OpenTheory article whose theorem is introduced by the
`axiom` command. This file handles the laws that are theorems of HOL with no axioms at all, that
is, true under every interpretation of the word constants, and produces for each a derivation
DAG over the ten primitive rules, checked by `PanZk.ZkHol.checkDag`.

* `Tm` is a typed, locally nameless term language over the HOL types of `HolExport` (`STy`), and
  `Tm.hol` its HOL term.
* `Prf` is a proof term: `refl`, `assume`, `sym`, `trans`, `congApp`, `abs`, `beta`, `eqMp`,
  `deduct`. `prove` compiles a proof term into arena rows, memo rows and steps, hash-consing
  every type, term and hypothesis list (`ATm` is a term with its rows attached). `sym` is not primitive: `mkSym` derives it from `refl`,
  `appThm` and `eqMp`.
* `BushelLaw` describes a law by how it is proved: commutativity of an equality test
  (`eqComm`), β-normalisation of both sides (`beta`), or a law under a binder (`lam`).
  `proveBushelEqDag` synthesises the DAG, together with the rows of the empty hypothesis list
  and of the law's statement.
* `denTm_sound` identifies a decoded arena row with an explicit `Tm`, so each exported
  conclusion is shown to be the intended law, and `law_of_checks` carries an accepted DAG to
  truth in every standard model through `zkHolDag_exports_true_pure`. `certifies` bundles the
  kernel-evaluated checks of one law.

The laws proved: the 64-bit word equality test is symmetric (`weqComm_pure`, the statement of
`HolExport.weq_comm`); `roll` on the tab escrow expiry is last-writer-wins (`rollLww_pure`), also
as an equation between functions of the old expiry (`rollLwwFn_pure`); and `revoke` unfolds to
`word_or` (`revokeUnfold_pure`). The teeth show that the DAGs synthesised for
`word_or x0 x1 = x0` and `x0 = x1` are rejected, and that an accepted DAG with one step altered
is rejected.

`importStrict` is the importer of exported laws: it accepts a DAG only when its axiom table is
empty (`importStrict_rejects_axioms`), and what it accepts is true in every standard model
(`importStrict_sound`). The gate is needed: `checkDag` implements the `axiom` rule, and
`admitByAxiom` is a DAG it accepts that exports `x0 = x1` from a one-row axiom table
(`axiomVar_exported`, `axiomVar_stmt`); `importStrict` refuses it (`axiomVar_strict_rejected`).
-/

namespace PanZk.Bushel.HolDerivExport

open PanZk.OpenTheory PanZk.HolMeta PanZk.ZkHol PanZk.Bushel.HolExport

deriving instance DecidableEq for STy

/-! ## Terms -/

/-- Typed locally nameless terms over the HOL types of the article exporter. -/
inductive Tm where
  | cn (n : OTName) (ty : STy)
  | fv (n : OTName) (ty : STy)
  | bv (i : Nat) (ty : STy)
  | app (f x : Tm)
  | lam (bty : STy) (body : Tm)
  deriving DecidableEq, Repr

/-- The codomain of an arrow type. -/
def cod : STy → STy
  | .arr _ b => b
  | _ => .bool

namespace Tm

def ty : Tm → STy
  | .cn _ t => t
  | .fv _ t => t
  | .bv _ t => t
  | .app f _ => cod f.ty
  | .lam b body => .arr b body.ty

/-- The HOL term, with identifiers `0` and undefined provenance. -/
def hol : Tm → Term
  | .cn n t => .mk 0 (.const n .undef t.hol)
  | .fv n t => .mk 0 (.fvar n t.hol)
  | .bv i t => .mk 0 (.bvar i t.hol)
  | .app f x => .mk 0 (.app f.hol x.hol (cod f.ty).hol)
  | .lam b body => .mk 0 (.abs b.hol body.hol (STy.arr b body.ty).hol)

/-- The equation `l = r` at the type of `l`. -/
def eqn (l r : Tm) : Tm := .app (.app (.cn eqName (eqTy l.ty)) l) r

/-- Substitute `arg` for de Bruijn index `cut`. -/
def subst (arg : Tm) : Tm → Nat → Tm
  | .bv i t, cut => if i = cut then arg else if cut < i then .bv (i - 1) t else .bv i t
  | .app f x, cut => .app (subst arg f cut) (subst arg x cut)
  | .lam b body, cut => .lam b (subst arg body (cut + 1))
  | t, _ => t

/-- Replace the free variable `vn : vty` by de Bruijn index `cut`. -/
def close (vn : OTName) (vty : STy) : Tm → Nat → Tm
  | .fv n t, cut => if n = vn ∧ t = vty then .bv cut vty else .fv n t
  | .app f x, cut => .app (close vn vty f cut) (close vn vty x cut)
  | .lam b body, cut => .lam b (close vn vty body (cut + 1))
  | t, _ => t

end Tm

/-! ## Proof terms -/

/-- Proof terms over the primitive rules, with symmetry as a derived form. -/
inductive Prf where
  | refl (t : Tm)
  | assume (t : Tm)
  | sym (p : Prf)
  | trans (p q : Prf)
  | congApp (p q : Prf)
  | abs (vn : OTName) (vty : STy) (p : Prf)
  | beta (t : Tm)
  | eqMp (p q : Prf)
  | deduct (p q : Prf)
  deriving Repr

/-! ## The builder -/

/-- Builder state: the name table, the arena rows with their keys and ranges, the memo table
and the steps. Every table is kept newest first, so the index of an entry is the length of the
list behind it. -/
structure St where
  names : List OTName
  keys : List Nat
  rows : List View
  rngs : List Nat
  memo : List MRow
  steps : List Step

def St.init : St := ⟨[boolName, arrowName, eqName], [], [], [], [], []⟩

def M (α : Type) : Type := St → α × St

instance : Monad M where
  pure a := fun s => (a, s)
  bind m f := fun s =>
    match m s with
    | (a, ⟨names, keys, rows, rngs, memo, steps⟩) => f a ⟨names, keys, rows, rngs, memo, steps⟩

/-- The index of the first match in a newest-first table. -/
def ixOf {α : Type} (p : α → Bool) : List α → Option Nat
  | [] => none
  | y :: l => if p y then some l.length else ixOf p l

def nameIx (n : OTName) : M Nat := fun s =>
  match ixOf (fun m => decide (m = n)) s.names with
  | some i => (i, s)
  | none => (s.names.length, { s with names := n :: s.names })

/-- A number identifying a row among rows whose fields are below `2 ^ 20`; the builder finds
an existing row by its key. -/
def key : View → Nat
  | .tyvar s => 16 * s
  | .tyop0 n => 1 + 16 * n
  | .tyop1 n x => 2 + 16 * (n + 1048576 * x)
  | .tyop2 n x y => 3 + 16 * (n + 1048576 * (x + 1048576 * y))
  | .const n t => 4 + 16 * (n + 1048576 * t)
  | .fvar n t => 5 + 16 * (n + 1048576 * t)
  | .bvar i t => 6 + 16 * (i + 1048576 * t)
  | .app f x t => 7 + 16 * (f + 1048576 * (x + 1048576 * t))
  | .abs b body t => 8 + 16 * (b + 1048576 * (body + 1048576 * t))
  | .hnil => 9
  | .hcons hd tl => 10 + 16 * (hd + 1048576 * tl)
  | .bad => 11

/-- The handle of a row, allocating it if it is new. -/
def addRow (v : View) (g : Nat) : M Nat := fun s =>
  match ixOf (Nat.beq (key v)) s.keys with
  | some i => (i, s)
  | none =>
    (s.rows.length,
      { s with keys := key v :: s.keys, rows := v :: s.rows, rngs := g :: s.rngs })

/-- The index of the memo row with this kind and key, allocating it if it is new. -/
def addMemo (r : MRow) : M Nat := fun s =>
  match ixOf (fun q => Nat.beq q.kind r.kind && Nat.beq q.src r.src && Nat.beq q.env r.env &&
      Nat.beq q.cut r.cut) s.memo with
  | some i => (i, s)
  | none => (s.memo.length, { s with memo := r :: s.memo })

def addStep (x : Step) : M Nat := fun s =>
  (s.steps.length, { s with steps := x :: s.steps })

def boolH : M Nat := addRow (.tyop0 NAME_BOOL) 0

def arrH (a b : Nat) : M Nat := addRow (.tyop2 NAME_ARROW a b) 0

/-- The codomain row of an arrow type row. -/
def codH (th : Nat) : M Nat := fun s =>
  match s.rows[s.rows.length - 1 - th]? with
  | some (.tyop2 _ _ b) => (b, s)
  | _ => (0, s)

def internTy : STy → M Nat
  | .bool => boolH
  | .arr a b => do
    let x ← internTy a
    let y ← internTy b
    arrH x y
  | .one => do
    let n ← nameIx nOne
    addRow (.tyop0 n) 0
  | .num => do
    let n ← nameIx nNum
    addRow (.tyop0 n) 0
  | .bit0 a => do
    let n ← nameIx nBit0Ty
    let x ← internTy a
    addRow (.tyop1 n x) 0
  | .cart a b => do
    let n ← nameIx nCart
    let x ← internTy a
    let y ← internTy b
    addRow (.tyop2 n x y) 0

/-- An interned term: every node carries its row `h` and type row `th`; applications and
abstractions carry their range `g`, abstractions the binder type row `bh`. -/
inductive ATm where
  | atom (h th : Nat)
  | bv (h th i : Nat)
  | app (h th g : Nat) (f x : ATm)
  | lam (h th g bh : Nat) (body : ATm)

namespace ATm

def h : ATm → Nat
  | .atom h _ => h
  | .bv h _ _ => h
  | .app h _ _ _ _ => h
  | .lam h _ _ _ _ => h

def th : ATm → Nat
  | .atom _ th => th
  | .bv _ th _ => th
  | .app _ th _ _ _ => th
  | .lam _ th _ _ _ => th

def g : ATm → Nat
  | .atom _ _ => 0
  | .bv _ _ i => i + 1
  | .app _ _ g _ _ => g
  | .lam _ _ g _ _ => g

def lhs : ATm → ATm
  | .app _ _ _ (.app _ _ _ _ l) _ => l
  | t => t

def rhs : ATm → ATm
  | .app _ _ _ (.app _ _ _ _ _) r => r
  | t => t

end ATm

def bvA (th i : Nat) : M ATm := do
  let h ← addRow (.bvar i th) (i + 1)
  pure (.bv h th i)

def appA (th : Nat) (f x : ATm) : M ATm := do
  let h ← addRow (.app f.h x.h th) (max f.g x.g)
  pure (.app h th (max f.g x.g) f x)

/-- Memo rows of kind 3: every loose index `cut` of the term has the type row `tyH`. -/
def bvOkA (tyH : Nat) : ATm → Nat → M Nat
  | .app h _ g f x, cut =>
    if g ≤ cut then addMemo ⟨3, h, tyH, cut, 0, 0, 0, 0⟩
    else do
      let m1 ← bvOkA tyH f cut
      let m2 ← bvOkA tyH x cut
      addMemo ⟨3, h, tyH, cut, 0, m1, m2, 0⟩
  | .lam h _ g _ body, cut =>
    if g ≤ cut then addMemo ⟨3, h, tyH, cut, 0, 0, 0, 0⟩
    else do
      let m1 ← bvOkA tyH body (cut + 1)
      addMemo ⟨3, h, tyH, cut, 0, m1, 0, 0⟩
  | t, cut => addMemo ⟨3, t.h, tyH, cut, 0, 0, 0, 0⟩

/-- An abstraction row, with its binder typing obligation. -/
def lamA (bh th : Nat) (body : ATm) : M ATm := do
  let h ← addRow (.abs bh body.h th) (body.g - 1)
  let _ ← bvOkA bh body 0
  pure (.lam h th (body.g - 1) bh body)

/-- The equation `l = r` at the type of `l`. -/
def eqnA (l r : ATm) : M ATm := do
  let bh ← boolH
  let a1 ← arrH l.th bh
  let et ← arrH l.th a1
  let e ← addRow (.const NAME_EQ et) 0
  let el ← appA a1 (.atom e et) l
  appA bh el r

/-- Intern a term, children first. -/
def annotate : Tm → M ATm
  | .cn n t => do
    let ni ← nameIx n
    let th ← internTy t
    let h ← addRow (.const ni th) 0
    pure (.atom h th)
  | .fv n t => do
    let ni ← nameIx n
    let th ← internTy t
    let h ← addRow (.fvar ni th) 0
    pure (.atom h th)
  | .bv i t => do
    let th ← internTy t
    bvA th i
  | .app f x => do
    let f' ← annotate f
    let x' ← annotate x
    let th ← codH f'.th
    appA th f' x'
  | .lam b body => do
    let b' ← annotate body
    let bh ← internTy b
    let th ← arrH bh b'.th
    lamA bh th b'

/-- Memo rows of kind 0 and the result: substitution of `arg` for index `cut`. -/
def substA (arg : ATm) : ATm → Nat → M (Nat × ATm)
  | .app h th g f x, cut =>
    if g ≤ cut then do
      let m ← addMemo ⟨0, h, arg.h, cut, h, 0, 0, 0⟩
      pure (m, .app h th g f x)
    else do
      let r1 ← substA arg f cut
      let r2 ← substA arg x cut
      let d ← appA th r1.2 r2.2
      let m ← addMemo ⟨0, h, arg.h, cut, d.h, r1.1, r2.1, 0⟩
      pure (m, d)
  | .lam h th g bh body, cut =>
    if g ≤ cut then do
      let m ← addMemo ⟨0, h, arg.h, cut, h, 0, 0, 0⟩
      pure (m, .lam h th g bh body)
    else do
      let r1 ← substA arg body (cut + 1)
      let d ← lamA bh th r1.2
      let m ← addMemo ⟨0, h, arg.h, cut, d.h, r1.1, 0, 0⟩
      pure (m, d)
  | .bv h th i, cut =>
    if i = cut then do
      let m ← addMemo ⟨0, h, arg.h, cut, arg.h, 0, 0, 0⟩
      pure (m, arg)
    else if cut < i then do
      let d ← bvA th (i - 1)
      let m ← addMemo ⟨0, h, arg.h, cut, d.h, 0, 0, 0⟩
      pure (m, d)
    else do
      let m ← addMemo ⟨0, h, arg.h, cut, h, 0, 0, 0⟩
      pure (m, .bv h th i)
  | .atom h th, cut => do
    let m ← addMemo ⟨0, h, arg.h, cut, h, 0, 0, 0⟩
    pure (m, .atom h th)

/-- Memo rows of kind 1 and the result: closing the free variable row `hv` of type row `vth`. -/
def closeA (hv vth : Nat) : ATm → Nat → M (Nat × ATm)
  | .app h th _ f x, cut => do
    let r1 ← closeA hv vth f cut
    let r2 ← closeA hv vth x cut
    let d ← appA th r1.2 r2.2
    let m ← addMemo ⟨1, h, hv, cut, d.h, r1.1, r2.1, 0⟩
    pure (m, d)
  | .lam h th _ bh body, cut => do
    let r1 ← closeA hv vth body (cut + 1)
    let d ← lamA bh th r1.2
    let m ← addMemo ⟨1, h, hv, cut, d.h, r1.1, 0, 0⟩
    pure (m, d)
  | .atom h th, cut =>
    if h = hv then do
      let d ← bvA vth cut
      let m ← addMemo ⟨1, h, hv, cut, d.h, 0, 0, 0⟩
      pure (m, d)
    else do
      let m ← addMemo ⟨1, h, hv, cut, h, 0, 0, 0⟩
      pure (m, .atom h th)
  | .bv h th i, cut => do
    let m ← addMemo ⟨1, h, hv, cut, h, 0, 0, 0⟩
    pure (m, .bv h th i)

/-- Memo rows of kind 2: the free variable row `hv` does not occur. -/
def nfreeA (hv : Nat) : ATm → M Nat
  | .app h _ _ f x => do
    let m1 ← nfreeA hv f
    let m2 ← nfreeA hv x
    addMemo ⟨2, h, hv, 0, 0, m1, m2, 0⟩
  | .lam h _ _ _ body => do
    let m1 ← nfreeA hv body
    addMemo ⟨2, h, hv, 0, 0, m1, 0, 0⟩
  | t => addMemo ⟨2, t.h, hv, 0, 0, 0, 0, 0⟩

/-- The row of a hypothesis list. -/
def internL : List Nat → M Nat
  | [] => addRow .hnil 0
  | h :: t => do
    let tl ← internL t
    addRow (.hcons h tl) 0

/-- Memo rows of kind 7: `x` is a member of the list. -/
def memM (x : Nat) : List Nat → M Nat
  | [] => pure 0
  | hd :: tl => do
    let hl ← internL (hd :: tl)
    if hd = x then addMemo ⟨7, hl, x, 0, 0, 0, 0, 0⟩
    else do
      let m1 ← memM x tl
      addMemo ⟨7, hl, x, 0, 0, m1, 0, 0⟩

/-- Memo rows of kind 8: every member of the list is in `env` or is the row `cut - 1`. -/
def subM (env : List Nat) (cut : Nat) : List Nat → M Nat
  | [] => do
    let hs ← internL []
    let he ← internL env
    addMemo ⟨8, hs, he, cut, 0, 0, 0, 0⟩
  | hd :: tl => do
    let hs ← internL (hd :: tl)
    let he ← internL env
    let m1 ← if cut ≠ 0 ∧ hd = cut - 1 then (pure 0 : M Nat) else memM hd env
    let m2 ← subM env cut tl
    addMemo ⟨8, hs, he, cut, 0, m1, m2, 0⟩

/-- A proved sequent: its step, hypotheses and conclusion. -/
structure Seq where
  step : Nat
  hyps : List ATm
  concl : ATm

def ids (l : List ATm) : List Nat := l.map ATm.h

def hUnion (a b : List ATm) : List ATm :=
  a ++ b.filter (fun p => !(ids a).contains p.h)

def hErase (a : List ATm) (h : Nat) : List ATm := a.filter (fun p => p.h != h)

/-- Memo rows of kind 9: the free variable row `hv` occurs in no hypothesis. -/
def nfreeL (hv : Nat) : List ATm → M Nat
  | [] => do
    let hs ← internL []
    addMemo ⟨9, hs, hv, 0, 0, 0, 0, 0⟩
  | p :: tl => do
    let hs ← internL (ids (p :: tl))
    let m1 ← nfreeA hv p
    let m2 ← nfreeL hv tl
    addMemo ⟨9, hs, hv, 0, 0, m1, m2, 0⟩

/-- Emit one step. -/
def finish (rule p0 p1 aux : Nat) (hyps : List ATm) (c : ATm) (o1 o2 o3 o4 : Nat) : M Seq := do
  let hl ← internL (ids hyps)
  let k ← addStep ⟨rule, p0, p1, aux, hl, c.h, o1, o2, o3, o4⟩
  pure ⟨k, hyps, c⟩

def mkRefl (t : ATm) : M Seq := do
  let c ← eqnA t t
  finish R_REFL 0 0 0 [] c 0 0 0 0

def mkAssume (t : ATm) : M Seq := do
  let o ← memM t.h [t.h]
  finish R_ASSUME 0 0 0 [t] t o 0 0 0

/-- A two-premise rule whose hypotheses are the union of the premises' hypotheses. -/
def mkBin (rule : Nat) (a b : Seq) (c : ATm) : M Seq := do
  let hy := hUnion a.hyps b.hyps
  let o1 ← subM (ids hy) 0 (ids a.hyps)
  let o2 ← subM (ids hy) 0 (ids b.hyps)
  finish rule a.step b.step 0 hy c o1 o2 0 0

def mkTrans (a b : Seq) : M Seq := do
  let c ← eqnA a.concl.lhs b.concl.rhs
  mkBin R_TRANS a b c

def mkApp (a b : Seq) : M Seq := do
  let th ← codH a.concl.lhs.th
  let l ← appA th a.concl.lhs b.concl.lhs
  let r ← appA th a.concl.rhs b.concl.rhs
  let c ← eqnA l r
  mkBin R_APP a b c

def mkEqMp (a b : Seq) : M Seq := mkBin R_EQMP a b a.concl.rhs

def mkBeta (t : ATm) : M Seq :=
  match t with
  | .app _ _ _ (.lam _ _ _ _ body) arg => do
    let r ← substA arg body 0
    let c ← eqnA t r.2
    finish R_BETA 0 0 0 [] c r.1 0 0 0
  | _ => do
    let c ← eqnA t t
    finish R_BETA 0 0 0 [] c 0 0 0 0

def mkDeduct (a b : Seq) : M Seq := do
  let hy := hUnion (hErase a.hyps b.concl.h) (hErase b.hyps a.concl.h)
  let o1 ← subM (ids hy) (b.concl.h + 1) (ids a.hyps)
  let o2 ← subM (ids hy) (a.concl.h + 1) (ids b.hyps)
  let c ← eqnA a.concl b.concl
  finish R_DEDUCT a.step b.step 0 hy c o1 o2 0 0

def mkAbs (v : ATm) (a : Seq) : M Seq := do
  let r1 ← closeA v.h v.th a.concl.lhs 0
  let r2 ← closeA v.h v.th a.concl.rhs 0
  let th ← arrH v.th a.concl.lhs.th
  let l ← lamA v.th th r1.2
  let r ← lamA v.th th r2.2
  let c ← eqnA l r
  let o3 ← nfreeL v.h a.hyps
  let o4 ← subM (ids a.hyps) 0 (ids a.hyps)
  finish R_ABS a.step 0 v.h a.hyps c r1.1 r2.1 o3 o4

/-- Symmetry from the primitive rules. From `Γ ⊢ l = r`: `⊢ (=) = (=)`, then
`Γ ⊢ (=) l = (=) r` and `Γ ⊢ (l = l) = (r = l)` by `appThm`, then `Γ ⊢ r = l` by `eqMp` with
`⊢ l = l`. -/
def mkSym (a : Seq) : M Seq := do
  let l := a.concl.lhs
  let bh ← boolH
  let a1 ← arrH l.th bh
  let et ← arrH l.th a1
  let e ← addRow (.const NAME_EQ et) 0
  let s1 ← mkRefl (.atom e et)
  let s2 ← mkApp s1 a
  let s3 ← mkRefl l
  let s4 ← mkApp s2 s3
  mkEqMp s4 s3

/-- Compile a proof term to rows and steps. -/
def prove : Prf → M Seq
  | .refl t => do
    let a ← annotate t
    mkRefl a
  | .assume t => do
    let a ← annotate t
    mkAssume a
  | .sym p => do
    let a ← prove p
    mkSym a
  | .trans p q => do
    let a ← prove p
    let b ← prove q
    mkTrans a b
  | .congApp p q => do
    let a ← prove p
    let b ← prove q
    mkApp a b
  | .abs vn vty p => do
    let a ← prove p
    let v ← annotate (.fv vn vty)
    mkAbs v a
  | .beta t => do
    let a ← annotate t
    mkBeta a
  | .eqMp p q => do
    let a ← prove p
    let b ← prove q
    mkEqMp a b
  | .deduct p q => do
    let a ← prove p
    let b ← prove q
    mkDeduct a b

/-! ## Laws and the synthesiser -/

def tr : Option Prf → Option Prf → Option Prf
  | none, q => q
  | p, none => p
  | some p, some q => some (.trans p q)

/-- Call-by-value β-normalisation outside binders: the normal form and, when the term moved, a
proof that it equals its normal form. -/
def norm : Nat → Tm → Option Prf × Tm
  | fuel + 1, .app f x =>
    let nf := norm fuel f
    let nx := norm fuel x
    let t' := Tm.app nf.2 nx.2
    let cong : Option Prf :=
      match nf.1, nx.1 with
      | none, none => none
      | pf, px => some (.congApp (pf.getD (.refl f)) (px.getD (.refl x)))
    match nf.2 with
    | .lam _ body =>
      let nu := norm fuel (Tm.subst nx.2 body 0)
      (tr cong (tr (some (.beta t')) nu.1), nu.2)
    | _ => (cong, t')
  | _, t => (none, t)

/-- `l = r` through the normal forms of both sides. The middle terms of the final `trans` are
the two normal forms; when they differ the checker rejects the step. -/
def betaPrf (fuel : Nat) (l r : Tm) : Prf :=
  .trans (((norm fuel l).1).getD (.refl l))
    (match (norm fuel r).1 with
     | none => .refl r
     | some q => .sym q)

/-- A law, described by the way it is proved. -/
inductive BushelLaw where
  /-- `(x = y) = (y = x)` -/
  | eqComm (x y : Tm)
  /-- `l = r`, both sides having one β-normal form -/
  | beta (fuel : Nat) (l r : Tm)
  /-- `(λv. l) = (λv. r)` from the law `l = r` -/
  | lam (vn : OTName) (vty : STy) (law : BushelLaw)

namespace BushelLaw

def lhs : BushelLaw → Tm
  | .eqComm x y => Tm.eqn x y
  | .beta _ l _ => l
  | .lam vn vty law => .lam vty (law.lhs.close vn vty 0)

def rhs : BushelLaw → Tm
  | .eqComm x y => Tm.eqn y x
  | .beta _ _ r => r
  | .lam vn vty law => .lam vty (law.rhs.close vn vty 0)

/-- The statement of the law. -/
def stmt (law : BushelLaw) : Tm := Tm.eqn law.lhs law.rhs

/-- The proof term of the law. -/
def prf : BushelLaw → Prf
  | .eqComm x y => .deduct (.sym (.assume (Tm.eqn y x))) (.sym (.assume (Tm.eqn x y)))
  | .beta fuel l r => betaPrf fuel l r
  | .lam vn vty law => .abs vn vty law.prf

end BushelLaw

def toNode (v : View) (g : Nat) : Node :=
  match v with
  | .tyvar s => ⟨0, g.toUInt16, s.toUInt32, 0, 0⟩
  | .tyop0 n => ⟨1, g.toUInt16, n.toUInt32, 0, 0⟩
  | .tyop1 n x => ⟨2, g.toUInt16, n.toUInt32, x.toUInt32, 0⟩
  | .tyop2 n x y => ⟨3, g.toUInt16, n.toUInt32, x.toUInt32, y.toUInt32⟩
  | .const n t => ⟨4, g.toUInt16, n.toUInt32, t.toUInt32, 0⟩
  | .fvar n t => ⟨5, g.toUInt16, n.toUInt32, t.toUInt32, 0⟩
  | .bvar i t => ⟨6, g.toUInt16, i.toUInt32, t.toUInt32, 0⟩
  | .app f x t => ⟨7, g.toUInt16, f.toUInt32, x.toUInt32, t.toUInt32⟩
  | .abs b body t => ⟨8, g.toUInt16, b.toUInt32, body.toUInt32, t.toUInt32⟩
  | .hnil => ⟨9, g.toUInt16, 0, 0, 0⟩
  | .hcons hd tl => ⟨10, g.toUInt16, hd.toUInt32, tl.toUInt32, 0⟩
  | .bad => ⟨255, 0, 0, 0, 0⟩

/-- A synthesised DAG with the rows of the hypothesis list and conclusion it claims. -/
structure Synth where
  dag : Dag
  hyps : Nat
  concl : Nat

/-- Compile the law's proof, then intern the empty hypothesis list and the law's statement. -/
def build (law : BushelLaw) : M (Nat × Nat) := do
  let _ ← prove law.prf
  let hl ← internL []
  let c ← annotate law.stmt
  pure (hl, c.h)

/-- The synthesiser: the derivation DAG of a law, claiming the sequent with no hypotheses whose
conclusion is the law's statement. The DAG has no axioms. -/
def proveBushelEqDag (law : BushelLaw) : Synth :=
  let r := build law St.init
  ⟨⟨⟨List.zipWith toNode r.2.rows.reverse r.2.rngs.reverse, ⟨r.2.names.reverse, []⟩,
      r.2.memo.reverse, [], []⟩, [], r.2.steps.reverse⟩, r.1.1, r.1.2⟩

theorem proveBushelEqDag_axs (law : BushelLaw) : (proveBushelEqDag law).dag.axs = [] := rfl

/-! ## Reading a row back as a term -/

/-- Row `h` denotes the type `s`. -/
def denTy (ar : List Node) (tb : Tables) : STy → Nat → Bool
  | .bool, h =>
    match viewAt ar h with
    | .tyop0 n => decide (nameAt tb n = boolName)
    | _ => false
  | .arr a b, h =>
    match viewAt ar h with
    | .tyop2 n x y =>
      decide (nameAt tb n = arrowName) && decide (x < h) && decide (y < h) &&
        denTy ar tb a x && denTy ar tb b y
    | _ => false
  | .one, h =>
    match viewAt ar h with
    | .tyop0 n => decide (nameAt tb n = nOne)
    | _ => false
  | .num, h =>
    match viewAt ar h with
    | .tyop0 n => decide (nameAt tb n = nNum)
    | _ => false
  | .bit0 a, h =>
    match viewAt ar h with
    | .tyop1 n x => decide (nameAt tb n = nBit0Ty) && decide (x < h) && denTy ar tb a x
    | _ => false
  | .cart a b, h =>
    match viewAt ar h with
    | .tyop2 n x y =>
      decide (nameAt tb n = nCart) && decide (x < h) && decide (y < h) &&
        denTy ar tb a x && denTy ar tb b y
    | _ => false

theorem denTy_sound {ar : List Node} {tb : Tables} :
    ∀ (s : STy) (h : Nat), denTy ar tb s h = true → decTy ar tb h = s.hol
  | .bool, h, hd => by
    simp only [denTy] at hd
    split at hd
    · next n hv =>
      simp only [decide_eq_true_eq] at hd
      rw [decTy_tyop0 hv, hd]
      rfl
    · contradiction
  | .arr a b, h, hd => by
    simp only [denTy] at hd
    split at hd
    · next n x y hv =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
      obtain ⟨⟨⟨⟨hn, hx⟩, hy⟩, ha⟩, hb⟩ := hd
      rw [decTy_tyop2 hv hx hy, hn, denTy_sound a x ha, denTy_sound b y hb]
      rfl
    · contradiction
  | .one, h, hd => by
    simp only [denTy] at hd
    split at hd
    · next n hv =>
      simp only [decide_eq_true_eq] at hd
      rw [decTy_tyop0 hv, hd]
      rfl
    · contradiction
  | .num, h, hd => by
    simp only [denTy] at hd
    split at hd
    · next n hv =>
      simp only [decide_eq_true_eq] at hd
      rw [decTy_tyop0 hv, hd]
      rfl
    · contradiction
  | .bit0 a, h, hd => by
    simp only [denTy] at hd
    split at hd
    · next n x hv =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
      obtain ⟨⟨hn, hx⟩, ha⟩ := hd
      rw [decTy_tyop1 hv hx, hn, denTy_sound a x ha]
      rfl
    · contradiction
  | .cart a b, h, hd => by
    simp only [denTy] at hd
    split at hd
    · next n x y hv =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
      obtain ⟨⟨⟨⟨hn, hx⟩, hy⟩, ha⟩, hb⟩ := hd
      rw [decTy_tyop2 hv hx hy, hn, denTy_sound a x ha, denTy_sound b y hb]
      rfl
    · contradiction

/-- Row `h` denotes the term `t`. -/
def denTm (ar : List Node) (tb : Tables) : Tm → Nat → Bool
  | .cn n t, h =>
    match viewAt ar h with
    | .const ni th => decide (nameAt tb ni = n) && denTy ar tb t th
    | _ => false
  | .fv n t, h =>
    match viewAt ar h with
    | .fvar ni th => decide (nameAt tb ni = n) && denTy ar tb t th
    | _ => false
  | .bv i t, h =>
    match viewAt ar h with
    | .bvar j th => decide (j = i) && denTy ar tb t th
    | _ => false
  | .app f x, h =>
    match viewAt ar h with
    | .app hf hx th =>
      decide (hf < h) && decide (hx < h) && denTm ar tb f hf && denTm ar tb x hx &&
        denTy ar tb (cod f.ty) th
    | _ => false
  | .lam b body, h =>
    match viewAt ar h with
    | .abs bh hb th =>
      decide (hb < h) && denTy ar tb b bh && denTm ar tb body hb &&
        denTy ar tb (.arr b body.ty) th
    | _ => false

/-- A row that passes `denTm` decodes to the HOL term of `t`. -/
theorem denTm_sound {ar : List Node} {tb : Tables} :
    ∀ (t : Tm) (h : Nat), denTm ar tb t h = true → decTm ar tb h = t.hol
  | .cn n t, h, hd => by
    simp only [denTm] at hd
    split at hd
    · next ni th hv =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
      rw [decTm_const hv, hd.1, denTy_sound t th hd.2]
      rfl
    · contradiction
  | .fv n t, h, hd => by
    simp only [denTm] at hd
    split at hd
    · next ni th hv =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
      rw [decTm_fvar hv, hd.1, denTy_sound t th hd.2]
      rfl
    · contradiction
  | .bv i t, h, hd => by
    simp only [denTm] at hd
    split at hd
    · next j th hv =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
      rw [decTm_bvar hv, hd.1, denTy_sound t th hd.2]
      rfl
    · contradiction
  | .app f x, h, hd => by
    simp only [denTm] at hd
    split at hd
    · next hf hx th hv =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
      obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hd
      rw [decTm_app hv h1 h2, denTm_sound f hf h3, denTm_sound x hx h4, denTy_sound _ th h5]
      rfl
    · contradiction
  | .lam b body, h, hd => by
    simp only [denTm] at hd
    split at hd
    · next bh hb th hv =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hd
      rw [decTm_abs hv h1, denTy_sound b bh h2, denTm_sound body hb h3, denTy_sound _ th h4]
      rfl
    · contradiction

/-- An accepted axiom-free DAG whose exported hypothesis row is the empty list and whose
exported conclusion row reads back as `t` makes `t` true in every standard model. -/
theorem law_of_checks {D : Dag} {hyps concl : Nat} {t : Tm} (hax : D.axs = [])
    (hx : exports D hyps concl = true) (hn : viewAt D.w.ar hyps = .hnil)
    (hd : denTm D.w.ar D.w.tb t concl = true) (M : Model) : SeqTrue M [] t.hol := by
  have h := zkHolDag_exports_true_pure hx hax M
  rw [decL_hnil hn, denTm_sound t concl hd] at h
  exact h

/-- The kernel-evaluated checks on the DAG synthesised for `law`, against the statement `t`: the
DAG is accepted and exports the claimed sequent, the claimed hypothesis row is the empty list,
and the claimed conclusion row reads back as `t`. -/
def certifies (law : BushelLaw) (t : Tm) : Bool :=
  exports (proveBushelEqDag law).dag (proveBushelEqDag law).hyps (proveBushelEqDag law).concl &&
    decide (viewAt (proveBushelEqDag law).dag.w.ar (proveBushelEqDag law).hyps = .hnil) &&
    denTm (proveBushelEqDag law).dag.w.ar (proveBushelEqDag law).dag.w.tb t
      (proveBushelEqDag law).concl

theorem certifies_parts {law : BushelLaw} {t : Tm} (h : certifies law t = true) :
    exports (proveBushelEqDag law).dag (proveBushelEqDag law).hyps
        (proveBushelEqDag law).concl = true ∧
      viewAt (proveBushelEqDag law).dag.w.ar (proveBushelEqDag law).hyps = .hnil ∧
      denTm (proveBushelEqDag law).dag.w.ar (proveBushelEqDag law).dag.w.tb t
        (proveBushelEqDag law).concl = true := by
  unfold certifies at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- A certified law is true in every standard model, with no hypotheses and no axioms. -/
theorem law_of_certifies {law : BushelLaw} {t : Tm} (h : certifies law t = true) (M : Model) :
    SeqTrue M [] t.hol :=
  law_of_checks (proveBushelEqDag_axs law) (certifies_parts h).1 (certifies_parts h).2.1
    (certifies_parts h).2.2 M

/-! ## The laws -/

def x0 : Tm := .fv (xName 0) .w64
def x1 : Tm := .fv (xName 1) .w64
def x2 : Tm := .fv (xName 2) .w64

/-- `word_or a b` -/
def wOr (a b : Tm) : Tm := .app (.app (.cn nWOr wBinTy) a) b

/-- `roll`: the expiry field after `roll e`, as a function of the new value and the old one,
`λe. λs. e`. -/
def rollTm : Tm := .lam .w64 (.lam .w64 (.bv 1 .w64))

def roll (e s : Tm) : Tm := .app (.app rollTm e) s

/-- `revoke`: the limb after joining a mask into it, `λs. λm. word_or s m`. -/
def revokeTm : Tm := .lam .w64 (.lam .w64 (wOr (.bv 1 .w64) (.bv 0 .w64)))

/-- `(x0 = x1) = (x1 = x0)` at the 64-bit word type. -/
def weqCommLaw : BushelLaw := .eqComm x0 x1

/-- `roll x2 (roll x1 x0) = roll x2 x0` -/
def rollLwwLaw : BushelLaw := .beta 8 (roll x2 (roll x1 x0)) (roll x2 x0)

/-- `(λs. roll x2 (roll x1 s)) = (λs. roll x2 s)` -/
def rollLwwFnLaw : BushelLaw := .lam (xName 0) .w64 rollLwwLaw

/-- `(λs. λm. word_or s m) x0 x1 = word_or x0 x1` -/
def revokeUnfoldLaw : BushelLaw := .beta 8 (.app (.app revokeTm x0) x1) (wOr x0 x1)

/-! ### The word equality test is symmetric -/

theorem weqComm_cert : certifies weqCommLaw weqCommLaw.stmt = true := by decide +kernel

theorem weqComm_axs : (proveBushelEqDag weqCommLaw).dag.axs = [] := rfl

theorem weqComm_exports :
    exports (proveBushelEqDag weqCommLaw).dag (proveBushelEqDag weqCommLaw).hyps
      (proveBushelEqDag weqCommLaw).concl = true := (certifies_parts weqComm_cert).1

theorem weqComm_hyps :
    decL (proveBushelEqDag weqCommLaw).dag.w.ar (proveBushelEqDag weqCommLaw).dag.w.tb
      (proveBushelEqDag weqCommLaw).hyps = [] := decL_hnil (certifies_parts weqComm_cert).2.1

/-- The exported conclusion row is the law. -/
theorem weqComm_concl :
    decTm (proveBushelEqDag weqCommLaw).dag.w.ar (proveBushelEqDag weqCommLaw).dag.w.tb
      (proveBushelEqDag weqCommLaw).concl = weqCommLaw.stmt.hol :=
  denTm_sound _ _ (certifies_parts weqComm_cert).2.2

/-- The law is the statement of the article exporter's `weq_comm`. -/
theorem weqComm_stmt : weqCommLaw.stmt.hol = (lawTm weq_comm).tm := rfl

/-- `⊢ (x0 = x1) = (x1 = x0)` in every standard model, with no axioms. -/
theorem weqComm_pure (M : Model) : SeqTrue M [] (lawTm weq_comm).tm := by
  rw [← weqComm_stmt]
  exact law_of_certifies weqComm_cert M

/-! ### `roll` is last-writer-wins -/

/-- `roll x2 (roll x1 x0) = roll x2 x0` -/
def rollLwwStmt : Tm := Tm.eqn (roll x2 (roll x1 x0)) (roll x2 x0)

theorem rollLww_cert : certifies rollLwwLaw rollLwwStmt = true := by decide +kernel

theorem rollLww_axs : (proveBushelEqDag rollLwwLaw).dag.axs = [] := rfl

theorem rollLww_exports :
    exports (proveBushelEqDag rollLwwLaw).dag (proveBushelEqDag rollLwwLaw).hyps
      (proveBushelEqDag rollLwwLaw).concl = true := (certifies_parts rollLww_cert).1

theorem rollLww_hyps :
    decL (proveBushelEqDag rollLwwLaw).dag.w.ar (proveBushelEqDag rollLwwLaw).dag.w.tb
      (proveBushelEqDag rollLwwLaw).hyps = [] := decL_hnil (certifies_parts rollLww_cert).2.1

/-- The exported conclusion row is the law. -/
theorem rollLww_concl :
    decTm (proveBushelEqDag rollLwwLaw).dag.w.ar (proveBushelEqDag rollLwwLaw).dag.w.tb
      (proveBushelEqDag rollLwwLaw).concl = rollLwwStmt.hol :=
  denTm_sound _ _ (certifies_parts rollLww_cert).2.2

/-- `⊢ roll x2 (roll x1 x0) = roll x2 x0` in every standard model, with no axioms. -/
theorem rollLww_pure (M : Model) :
    SeqTrue M [] (Tm.eqn (roll x2 (roll x1 x0)) (roll x2 x0)).hol :=
  law_of_certifies rollLww_cert M

/-! ### `roll` is last-writer-wins, as an equation between functions -/

/-- The law with its binders written out: `s` is de Bruijn index `0`. -/
def rollLwwFnStmt : Tm :=
  Tm.eqn (.lam .w64 (roll x2 (roll x1 (.bv 0 .w64)))) (.lam .w64 (roll x2 (.bv 0 .w64)))

theorem rollLwwFn_cert : certifies rollLwwFnLaw rollLwwFnStmt = true := by decide +kernel

theorem rollLwwFn_axs : (proveBushelEqDag rollLwwFnLaw).dag.axs = [] := rfl

theorem rollLwwFn_exports :
    exports (proveBushelEqDag rollLwwFnLaw).dag (proveBushelEqDag rollLwwFnLaw).hyps
      (proveBushelEqDag rollLwwFnLaw).concl = true := (certifies_parts rollLwwFn_cert).1

theorem rollLwwFn_hyps :
    decL (proveBushelEqDag rollLwwFnLaw).dag.w.ar (proveBushelEqDag rollLwwFnLaw).dag.w.tb
      (proveBushelEqDag rollLwwFnLaw).hyps = [] := decL_hnil (certifies_parts rollLwwFn_cert).2.1

/-- The exported conclusion row is the law. -/
theorem rollLwwFn_concl :
    decTm (proveBushelEqDag rollLwwFnLaw).dag.w.ar (proveBushelEqDag rollLwwFnLaw).dag.w.tb
      (proveBushelEqDag rollLwwFnLaw).concl = rollLwwFnStmt.hol :=
  denTm_sound _ _ (certifies_parts rollLwwFn_cert).2.2

/-- `⊢ (λs. roll x2 (roll x1 s)) = (λs. roll x2 s)` in every standard model, with no axioms. -/
theorem rollLwwFn_pure (M : Model) : SeqTrue M [] rollLwwFnStmt.hol :=
  law_of_certifies rollLwwFn_cert M

/-! ### `revoke` unfolds to `word_or` -/

/-- `(λs. λm. word_or s m) x0 x1 = word_or x0 x1` -/
def revokeUnfoldStmt : Tm := Tm.eqn (.app (.app revokeTm x0) x1) (wOr x0 x1)

theorem revokeUnfold_cert : certifies revokeUnfoldLaw revokeUnfoldStmt = true := by
  decide +kernel

theorem revokeUnfold_axs : (proveBushelEqDag revokeUnfoldLaw).dag.axs = [] := rfl

theorem revokeUnfold_exports :
    exports (proveBushelEqDag revokeUnfoldLaw).dag (proveBushelEqDag revokeUnfoldLaw).hyps
      (proveBushelEqDag revokeUnfoldLaw).concl = true := (certifies_parts revokeUnfold_cert).1

theorem revokeUnfold_hyps :
    decL (proveBushelEqDag revokeUnfoldLaw).dag.w.ar (proveBushelEqDag revokeUnfoldLaw).dag.w.tb
      (proveBushelEqDag revokeUnfoldLaw).hyps = [] :=
  decL_hnil (certifies_parts revokeUnfold_cert).2.1

/-- The exported conclusion row is the law. -/
theorem revokeUnfold_concl :
    decTm (proveBushelEqDag revokeUnfoldLaw).dag.w.ar (proveBushelEqDag revokeUnfoldLaw).dag.w.tb
      (proveBushelEqDag revokeUnfoldLaw).concl = revokeUnfoldStmt.hol :=
  denTm_sound _ _ (certifies_parts revokeUnfold_cert).2.2

/-- The right-hand side is the article exporter's `word_or x0 x1`. -/
theorem revokeUnfold_rhs : (wOr x0 x1).hol = (wHol (.or (.var 0) (.var 1))).tm := rfl

/-- `⊢ (λs. λm. word_or s m) x0 x1 = word_or x0 x1` in every standard model, with no axioms. -/
theorem revokeUnfold_pure (M : Model) :
    SeqTrue M [] (Tm.eqn (.app (.app revokeTm x0) x1) (wOr x0 x1)).hol :=
  law_of_certifies revokeUnfold_cert M

/-! ## Teeth -/

/-- `word_or x0 x1 = x0`: false when `word_or` is, say, the second projection. -/
def badOrLaw : BushelLaw := .beta 8 (wOr x0 x1) x0

/-- `x0 = x1` -/
def badVarLaw : BushelLaw := .beta 8 x0 x1

/-- The witness synthesised for `word_or x0 x1 = x0` is well formed: arena, tables and memo
rows all check. -/
theorem badOr_base : baseOk (proveBushelEqDag badOrLaw).dag.w = true := by decide +kernel

/-- Its DAG is rejected: the `trans` step joining `word_or x0 x1` to `x0` has two different
middle terms. -/
theorem badOr_rejected : checkDag (proveBushelEqDag badOrLaw).dag = false := by decide +kernel

theorem badOr_not_exported :
    exports (proveBushelEqDag badOrLaw).dag (proveBushelEqDag badOrLaw).hyps
      (proveBushelEqDag badOrLaw).concl = false := by decide +kernel

theorem badVar_rejected : checkDag (proveBushelEqDag badVarLaw).dag = false := by decide +kernel

theorem badVar_not_exported :
    exports (proveBushelEqDag badVarLaw).dag (proveBushelEqDag badVarLaw).hyps
      (proveBushelEqDag badVarLaw).concl = false := by decide +kernel

def mapAt {α : Type} (f : α → α) : Nat → List α → List α
  | _, [] => []
  | 0, a :: l => f a :: l
  | k + 1, a :: l => a :: mapAt f k l

/-- Alter step `k` of a DAG. -/
def tamper (D : Dag) (k : Nat) (f : Step → Step) : Dag := { D with steps := mapAt f k D.steps }

/-- The accepted DAG of `weqCommLaw` ends in its `deductAntisym` step. -/
theorem weqComm_last_rule :
    (stepAt (proveBushelEqDag weqCommLaw).dag
      ((proveBushelEqDag weqCommLaw).dag.steps.length - 1)).rule = R_DEDUCT := by decide +kernel

/-- Pointing the first premise of that step at its second premise is rejected. -/
theorem weqComm_wrong_premise_rejected :
    checkDag (tamper (proveBushelEqDag weqCommLaw).dag
      ((proveBushelEqDag weqCommLaw).dag.steps.length - 1)
      (fun s => { s with p0 := s.p1 })) = false := by decide +kernel

/-- Replacing the conclusion of that step by the conclusion row of step `0`, the assumption
`x1 = x0`, is rejected. -/
theorem weqComm_wrong_concl_rejected :
    checkDag (tamper (proveBushelEqDag weqCommLaw).dag
      ((proveBushelEqDag weqCommLaw).dag.steps.length - 1)
      (fun s => { s with concl := (stepAt (proveBushelEqDag weqCommLaw).dag 0).concl })) =
        false := by decide +kernel

/-- Step `0` of the accepted DAG of `rollLwwLaw` is a `betaConv` step. -/
theorem rollLww_first_rule : (stepAt (proveBushelEqDag rollLwwLaw).dag 0).rule = R_BETA := by
  decide +kernel

/-- Pointing that step at the next memo row instead of its substitution row is rejected. -/
theorem rollLww_wrong_memo_rejected :
    checkDag (tamper (proveBushelEqDag rollLwwLaw).dag 0 (fun s => { s with o1 := s.o1 + 1 })) =
      false := by decide +kernel

/-! ## The strict importer -/

/-- The importer of exported laws: the DAG carries no axiom, is accepted, and one of its steps
is the public sequent. -/
def importStrict (D : Dag) (hyps concl : Nat) : Bool := D.axs.isEmpty && exports D hyps concl

/-- **A DAG that carries an axiom is refused**, whatever its steps and whatever it exports. -/
theorem importStrict_rejects_axioms (D : Dag) (hyps concl : Nat) (h : D.axs ≠ []) :
    importStrict D hyps concl = false := by
  cases hax : D.axs with
  | nil => exact absurd hax h
  | cons a as => simp [importStrict, hax]

theorem importStrict_parts {D : Dag} {hyps concl : Nat} (h : importStrict D hyps concl = true) :
    D.axs = [] ∧ exports D hyps concl = true := by
  simp only [importStrict, Bool.and_eq_true, List.isEmpty_iff] at h
  exact h

/-- **What the strict importer accepts is true in every standard model**, under no assumption
about any constant. -/
theorem importStrict_sound {D : Dag} {hyps concl : Nat} (h : importStrict D hyps concl = true)
    (M : Model) : SeqTrue M (decL D.w.ar D.w.tb hyps) (decTm D.w.ar D.w.tb concl) :=
  zkHolDag_exports_true_pure (importStrict_parts h).2 (importStrict_parts h).1 M

/-- Every certified law passes the strict importer. -/
theorem certifies_importStrict {law : BushelLaw} {t : Tm} (h : certifies law t = true) :
    importStrict (proveBushelEqDag law).dag (proveBushelEqDag law).hyps
      (proveBushelEqDag law).concl = true := by
  simp [importStrict, proveBushelEqDag_axs, (certifies_parts h).1]

/-- The statement of `law` admitted by the `axiom` rule: the axiom table is the claimed sequent,
and the one step cites it. Nothing is derived. -/
def admitByAxiom (law : BushelLaw) : Synth :=
  let r := (do
    let hl ← internL []
    let c ← annotate law.stmt
    let m ← subM [] 0 []
    let _ ← addStep ⟨R_AXIOM, 0, 0, 0, hl, c.h, m, 0, 0, 0⟩
    pure (hl, c.h) : M (Nat × Nat)) St.init
  ⟨⟨⟨List.zipWith toNode r.2.rows.reverse r.2.rngs.reverse, ⟨r.2.names.reverse, []⟩,
      r.2.memo.reverse, [], []⟩, [(r.1.1, r.1.2)], r.2.steps.reverse⟩, r.1.1, r.1.2⟩

/-- **The plain checker admits a false law by axiom.** The DAG that states `x0 = x1` as an axiom
is accepted and exports it. -/
theorem axiomVar_exported :
    exports (admitByAxiom badVarLaw).dag (admitByAxiom badVarLaw).hyps
      (admitByAxiom badVarLaw).concl = true := by decide +kernel

theorem axiomVar_hyps :
    viewAt (admitByAxiom badVarLaw).dag.w.ar (admitByAxiom badVarLaw).hyps = .hnil := by
  decide +kernel

/-- The sequent it exports is `x0 = x1`, with no hypotheses. -/
theorem axiomVar_stmt :
    denTm (admitByAxiom badVarLaw).dag.w.ar (admitByAxiom badVarLaw).dag.w.tb badVarLaw.stmt
      (admitByAxiom badVarLaw).concl = true := by decide +kernel

/-- **The strict importer refuses it**, and the DAG that admits any law by axiom. -/
theorem admitByAxiom_strict_rejected (law : BushelLaw) (hyps concl : Nat) :
    importStrict (admitByAxiom law).dag hyps concl = false :=
  importStrict_rejects_axioms _ _ _ (by simp [admitByAxiom])

theorem axiomVar_strict_rejected :
    importStrict (admitByAxiom badVarLaw).dag (admitByAxiom badVarLaw).hyps
      (admitByAxiom badVarLaw).concl = false :=
  admitByAxiom_strict_rejected badVarLaw _ _

#assert_std_axioms importStrict_sound
#assert_std_axioms axiomVar_exported
#assert_std_axioms weqComm_pure
#assert_std_axioms rollLww_pure
#assert_std_axioms rollLwwFn_pure
#assert_std_axioms revokeUnfold_pure
#assert_std_axioms weqComm_concl
#assert_std_axioms badOr_rejected
#assert_std_axioms weqComm_wrong_premise_rejected

end PanZk.Bushel.HolDerivExport
