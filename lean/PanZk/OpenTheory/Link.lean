import PanZk.OpenTheory.Check

/-!
Linking checked articles by name.

Each OpenTheory article is checked on its own (`checkText`), and every
theorem it exports records the `axiom`s it was derived from. When the
articles are a theory and its ancestors, those axioms are meant to be
theorems that earlier articles export. `linkReports` checks that, article
by article in the given order:

* every axiom recorded by the exports of an article is, as a sequent, a
  theorem exported by an earlier article, or else it is listed as open;
* no constant or type operator is defined by two articles.

Sequents are compared by name: constants and type operators are identified
by their name (and constants also by their type), with the provenance the
checker gives them forgotten. An imported constant is `undef` in the article
that imports it and has a definition in the article that defines it, so
comparing with provenance would match nothing.

This is an executable check only. `checkText_sound` covers each article by
itself; that the theorems of a linked set hold together, with each imported
constant read as the constant its ancestor defines, needs a lemma that
re-interprets undefined constants and type operators in a model, which is
not proved here.
-/

namespace PanZk.OpenTheory.Link

open Std PanZk.OpenTheory

inductive NTy where
  | var (n : String)
  | op (name : OTName) (args : List Nat)
  deriving BEq, Hashable

inductive NTm where
  | const (name : OTName) (ty : Nat)
  | fvar (name : OTName) (ty : Nat)
  | bvar (i : Nat) (ty : Nat)
  | app (f a : Nat)
  | abs (bty body : Nat)
  deriving BEq, Hashable

/-- A sequent by name: sorted, duplicate-free hypothesis keys and the
conclusion key. -/
structure SeqKey where
  hyps : List Nat
  concl : Nat
  deriving BEq, Hashable

structure Tables where
  tys : HashMap NTy Nat := {}
  tms : HashMap NTm Nat := {}

/-- Per-article memo from the article's own type and term ids to shared keys.
Terms are hash-consed DAGs, so the walk must be memoised. -/
structure Memo where
  ty : HashMap Nat Nat := {}
  tm : HashMap Nat Nat := {}

abbrev LM := StateM (Tables × Memo)

def internNTy (k : NTy) : LM Nat := do
  let (t, m) ← get
  match t.tys.get? k with
  | some i => return i
  | none =>
    let i := t.tys.size
    set ({ t with tys := t.tys.insert k i }, m)
    return i

def internNTm (k : NTm) : LM Nat := do
  let (t, m) ← get
  match t.tms.get? k with
  | some i => return i
  | none =>
    let i := t.tms.size
    set ({ t with tms := t.tms.insert k i }, m)
    return i

partial def tyKeyOf (ty : HolType) : LM Nat := do
  match (← get).2.ty.get? ty.id with
  | some i => return i
  | none =>
    let k ← match ty.kind with
      | .var n => pure (NTy.var n)
      | .op name _ args => do
        let mut ks : Array Nat := #[]
        for a in args do
          ks := ks.push (← tyKeyOf a)
        pure (NTy.op name ks.toList)
    let i ← internNTy k
    modify fun (t, m) => (t, { m with ty := m.ty.insert ty.id i })
    return i

partial def tmKeyOf (tm : Term) : LM Nat := do
  match (← get).2.tm.get? tm.id with
  | some i => return i
  | none =>
    let k ← match tm.kind with
      | .const name _ ty => do pure (NTm.const name (← tyKeyOf ty))
      | .fvar name ty => do pure (NTm.fvar name (← tyKeyOf ty))
      | .bvar i ty => do pure (NTm.bvar i (← tyKeyOf ty))
      | .app f a _ => do pure (NTm.app (← tmKeyOf f) (← tmKeyOf a))
      | .abs bty body _ => do pure (NTm.abs (← tyKeyOf bty) (← tmKeyOf body))
    let i ← internNTm k
    modify fun (t, m) => (t, { m with tm := m.tm.insert tm.id i })
    return i

def insertSorted (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x < y then x :: y :: ys else if x == y then y :: ys else y :: insertSorted x ys

def seqKeyOf (hyps : List Term) (concl : Term) : LM SeqKey := do
  let mut hs : List Nat := []
  for h in hyps do
    hs := insertSorted (← tmKeyOf h) hs
  return { hyps := hs, concl := ← tmKeyOf concl }

/-- A name an article gives a definition to. -/
inductive Defined where
  | const (n : OTName)
  | tyop (n : OTName)
  deriving BEq, Hashable

def Defined.pp : Defined → String
  | .const n => s!"constant {n.pp}"
  | .tyop n => s!"type operator {n.pp}"

def defNames : DefTag → List Defined
  | .cdef n _ => [.const n]
  | .tdef n a r _ _ => [.tyop n, .const a, .const r]

structure LinkOptions where
  /-- Count every axiom as resolved. Used only to show that the sequent
  comparison is what leaves an unmatched axiom open. -/
  weakResolveAll : Bool := false
  /-- Allow a name to be defined by two articles. Used only to show that the
  check is what rejects a redefinition. -/
  weakAllowRedef : Bool := false

structure ArticleLink where
  name : String
  exports : Nat
  axioms : Nat
  resolved : Nat
  /-- Open axioms, as recorded by the checker. -/
  open_ : List Ax

structure State where
  tables : Tables := {}
  exported : HashSet SeqKey := {}
  defined : HashMap Defined String := {}

/-- Link already-checked articles, in order. Fails on a redefinition. -/
def linkReports (arts : List (String × Report)) (opt : LinkOptions := {}) :
    Except String (List ArticleLink) := do
  let mut st : State := {}
  let mut out : Array ArticleLink := #[]
  for (name, r) in arts do
    -- distinct axioms and definitions recorded by this article's exports
    let mut seenAx : HashSet SeqKey := {}
    let mut axs : Array (SeqKey × Ax) := #[]
    let mut defs : HashSet Defined := {}
    let mut expKeys : Array SeqKey := #[]
    let mut lm : Tables × Memo := (st.tables, {})
    for th in r.exports do
      let (k, lm') := (seqKeyOf th.hyps th.concl).run lm
      lm := lm'
      expKeys := expKeys.push k
      for a in th.axioms do
        let (ka, lm'') := (seqKeyOf a.hyps a.concl).run lm
        lm := lm''
        if !seenAx.contains ka then
          seenAx := seenAx.insert ka
          axs := axs.push (ka, a)
      for d in th.defs do
        for n in defNames d do
          defs := defs.insert n
    for n in defs do
      match st.defined.get? n with
      | some other =>
        if !opt.weakAllowRedef then
          throw s!"{name}: {n.pp} is already defined by {other}"
      | none => pure ()
    let mut opens : Array Ax := #[]
    for (ka, a) in axs do
      if !(opt.weakResolveAll || st.exported.contains ka) then
        opens := opens.push a
    out := out.push {
      name, exports := r.exports.length, axioms := axs.size,
      resolved := axs.size - opens.size, open_ := opens.toList }
    let mut defined := st.defined
    for n in defs do
      if !defined.contains n then defined := defined.insert n name
    let mut exported := st.exported
    for k in expKeys do
      exported := exported.insert k
    st := { tables := lm.1, exported, defined }
  return out.toList

/-- Check each article text and link the results. -/
def linkTexts (arts : List (String × String)) (opt : LinkOptions := {}) :
    Except String (List ArticleLink) := do
  let mut rs : Array (String × Report) := #[]
  for (name, text) in arts do
    match checkText text with
    | .ok r => rs := rs.push (name, r)
    | .error e => throw s!"{name}: {e}"
  linkReports rs.toList opt

end PanZk.OpenTheory.Link
