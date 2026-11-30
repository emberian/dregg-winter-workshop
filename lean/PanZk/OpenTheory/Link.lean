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
* a name never stands for two things: every defined constant or type
  operator met in an article's exported theorems and their axioms has one
  definition within the article, was not defined differently by an earlier
  article, and
  is not one of the primitives `=`, `bool`, `->` that the semantics fixes.

Sequents are compared by name: constants and type operators are identified
by their name (and constants also by their type), with the provenance the
checker gives them forgotten. An imported constant is `undef` in the article
that imports it and has a definition in the article that defines it, so
comparing with provenance would match nothing. Definitions are found by
walking the exported sequents and their axioms (including the definitions
inside provenance), so a definition no exported theorem mentions is not
seen; it cannot matter to any exported theorem.

This is an executable check only, and nothing is proved about it. The
verified check is `PanZk.HolMeta.linkValidate`: `linked_validated` proves
that when it succeeds, the theorems of a linked set hold together in the
model of definitions, with each imported constant read as the definition
its ancestor records, given the axioms it leaves open. It covers constant
definitions; this linker also checks type operators by name.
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

/-- A definition, by name: the keys of its right-hand side or predicate. -/
inductive NProv where
  | cdef (rhs : Nat)
  | tdef (pred : Nat) (vars : List String)
  | abs (tyName : OTName) (pred : Nat) (vars : List String)
  | rep (tyName : OTName) (pred : Nat) (vars : List String)
  deriving BEq, Hashable

/-- A sequent by name: sorted, duplicate-free hypothesis keys and the
conclusion key. -/
structure SeqKey where
  hyps : List Nat
  concl : Nat
  deriving BEq, Hashable

/-- A name an article gives a definition to. -/
inductive Defined where
  | const (n : OTName)
  | tyop (n : OTName)
  deriving BEq, Hashable

def Defined.pp : Defined → String
  | .const n => s!"constant {n.pp}"
  | .tyop n => s!"type operator {n.pp}"

def primitives : List Defined := [.const eqName, .tyop boolName, .tyop arrowName]

structure Tables where
  tys : HashMap NTy Nat := {}
  tms : HashMap NTm Nat := {}

/-- Per-article state: memo from the article's own ids to shared keys (terms
are hash-consed DAGs, so the walk must be memoised), and the definitions met. -/
structure Memo where
  ty : HashMap Nat Nat := {}
  tm : HashMap Nat Nat := {}
  defs : HashMap Defined NProv := {}
  /-- The first name met with two different definitions. -/
  clash : Option Defined := none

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

def noteDef (d : Defined) (p : NProv) : LM Unit :=
  modify fun (t, m) =>
    match m.defs.get? d with
    | some p' => if p' == p then (t, m)
                 else (t, { m with clash := m.clash <|> some d })
    | none => (t, { m with defs := m.defs.insert d p })

mutual
  partial def tyKeyOf (ty : HolType) : LM Nat := do
    match (← get).2.ty.get? ty.id with
    | some i => return i
    | none =>
      let k ← match ty.kind with
        | .var n => pure (NTy.var n)
        | .op name prov args => do
          match prov with
          | .undef => pure ()
          | .def pred vars => noteDef (.tyop name) (.tdef (← tmKeyOf pred) vars)
          let mut ks : Array Nat := #[]
          for a in args do
            ks := ks.push (← tyKeyOf a)
          pure (NTy.op name ks.toList)
      let i ← internNTy k
      modify fun (t, m) => (t, { m with ty := m.ty.insert ty.id i })
      return i

  partial def tyProvKey (tyName : OTName) : TyProv → LM (Option (Nat × List String))
    | .undef => pure none
    | .def pred vars => do
      let k ← tmKeyOf pred
      noteDef (.tyop tyName) (.tdef k vars)
      pure (some (k, vars))

  partial def tmKeyOf (tm : Term) : LM Nat := do
    match (← get).2.tm.get? tm.id with
    | some i => return i
    | none =>
      let k ← match tm.kind with
        | .const name prov ty => do
          match prov with
          | .undef => pure ()
          | .def rhs => noteDef (.const name) (.cdef (← tmKeyOf rhs))
          | .abs tyName tp =>
            match ← tyProvKey tyName tp with
            | some (p, vs) => noteDef (.const name) (.abs tyName p vs)
            | none => pure ()
          | .rep tyName tp =>
            match ← tyProvKey tyName tp with
            | some (p, vs) => noteDef (.const name) (.rep tyName p vs)
            | none => pure ()
          pure (NTm.const name (← tyKeyOf ty))
        | .fvar name ty => do pure (NTm.fvar name (← tyKeyOf ty))
        | .bvar i ty => do pure (NTm.bvar i (← tyKeyOf ty))
        | .app f a _ => do pure (NTm.app (← tmKeyOf f) (← tmKeyOf a))
        | .abs bty body _ => do pure (NTm.abs (← tyKeyOf bty) (← tmKeyOf body))
      let i ← internNTm k
      modify fun (t, m) => (t, { m with tm := m.tm.insert tm.id i })
      return i
end

def dedupSorted : List Nat → List Nat
  | x :: y :: rest => if x == y then dedupSorted (y :: rest) else x :: dedupSorted (y :: rest)
  | l => l

def seqKeyOf (hyps : List Term) (concl : Term) : LM SeqKey := do
  let mut hs : Array Nat := #[]
  for h in hyps do
    hs := hs.push (← tmKeyOf h)
  return { hyps := dedupSorted (hs.qsort (· < ·)).toList, concl := ← tmKeyOf concl }

/-- `DefTag`s name definitions too; walking them makes sure a definition a
theorem records is seen even when its constant does not occur in it. -/
def noteDefTag : DefTag → LM Unit
  | .cdef n rhs => do noteDef (.const n) (.cdef (← tmKeyOf rhs))
  | .tdef n a r vars pred _ _ _ => do
    let p ← tmKeyOf pred
    noteDef (.tyop n) (.tdef p vars)
    noteDef (.const a) (.abs n p vars)
    noteDef (.const r) (.rep n p vars)

structure LinkOptions where
  /-- Count every axiom as resolved. Used only to show that the sequent
  comparison is what leaves an unmatched axiom open. -/
  weakResolveAll : Bool := false
  /-- Skip every check on definitions. Used only to show that those checks
  are what reject a name standing for two things. -/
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
  /-- Each defined name, with the article that first defined it and the key
  of that definition. -/
  defined : HashMap Defined (String × NProv) := {}

/-- Link already-checked articles, in order. Fails when a name stands for two
things. -/
def linkReports (arts : List (String × Report)) (opt : LinkOptions := {}) :
    Except String (List ArticleLink) := do
  let mut st : State := {}
  let mut out : Array ArticleLink := #[]
  for (name, r) in arts do
    let mut seenAx : HashSet SeqKey := {}
    let mut axs : Array (SeqKey × Ax) := #[]
    let mut expKeys : Array SeqKey := #[]
    let mut lm : Tables × Memo := (st.tables, {})
    for th in r.exports do
      let (k, lm') := (seqKeyOf th.hyps th.concl).run lm
      lm := lm'
      expKeys := expKeys.push k
      for d in th.defs do
        lm := ((noteDefTag d).run lm).2
      for a in th.axioms do
        let (ka, lm'') := (seqKeyOf a.hyps a.concl).run lm
        lm := lm''
        if !seenAx.contains ka then
          seenAx := seenAx.insert ka
          axs := axs.push (ka, a)
    let defs := lm.2.defs
    if !opt.weakAllowRedef then
      if let some d := lm.2.clash then
        throw s!"{name}: {d.pp} has two different definitions"
      for (d, _) in defs do
        if primitives.contains d then
          throw s!"{name}: defines the primitive {d.pp}"
        if let some (other, p') := st.defined.get? d then
          -- the same definition again (OpenTheory gives every article its own
          -- Unwanted.id, for instance) means the same thing; another one does not
          if defs.get? d != some p' then
            throw s!"{name}: {d.pp} is already defined differently by {other}"
    let mut opens : Array Ax := #[]
    for (ka, a) in axs do
      if !(opt.weakResolveAll || st.exported.contains ka) then
        opens := opens.push a
    out := out.push {
      name, exports := r.exports.length, axioms := axs.size,
      resolved := axs.size - opens.size, open_ := opens.toList }
    let mut defined := st.defined
    for (d, p) in defs do
      if !defined.contains d then defined := defined.insert d (name, p)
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
