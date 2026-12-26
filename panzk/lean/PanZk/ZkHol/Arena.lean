import Dsig.Tactics.StdAxioms
import Std.Data.HashSet.Lemmas
import PanZk.HolMeta.Deriv

/-!
# Deduplicated HOL arena with 32-bit handles

A proof witness for the zero-knowledge HOL checker is a flat arena of fixed-width rows. Each row
is a `Node`: an 8-bit tag, a 16-bit `rng` field and three 32-bit handles, 120 bits, packed into
two 64-bit words as

```text
word0 = tag | rng << 8 | a << 32
word1 = b   | c << 32
```

The tags are

| tag | row                 | a        | b        | c      |
|-----|---------------------|----------|----------|--------|
| 0   | type variable       | string   |          |        |
| 1   | type operator, 0    | name     |          |        |
| 2   | type operator, 1    | name     | arg      |        |
| 3   | type operator, 2    | name     | arg      | arg    |
| 4   | constant            | name     | type     |        |
| 5   | free variable       | name     | type     |        |
| 6   | bound variable      | index    | type     |        |
| 7   | application         | function | argument | type   |
| 8   | abstraction         | bvar ty  | body     | type   |
| 9   | empty hypothesis list |        |          |        |
| 10  | hypothesis cons     | head     | tail     |        |

Children always have smaller handles than their parent (`rowOk`), so the arena is a DAG in
topological order and decodes by well-founded recursion on the handle. Every row decodes with
identifier `0`, so `semEqTerm`, `mkAppT` and `mkAbsT` are literally decodings of arena rows.

`rng` on a term row is the bound-variable range: one more than the largest loose de Bruijn
index, or `0` for a locally closed term (`rngT`). `rowOk` recomputes it from the children, so
`rngAt h ≤ k` certifies that the decoded term has no loose bound variable `≥ k`
(`rngAt_eq_rngT`).

Type operators carry at most two arguments and constants and type operators decode with
provenance `.undef`; a proof whose statement needs anything else cannot be written in this
arena.
-/

namespace PanZk.ZkHol

open PanZk.OpenTheory
open PanZk.HolMeta

/-- One 120-bit arena row. -/
structure Node where
  tag : UInt8
  rng : UInt16
  a : UInt32
  b : UInt32
  c : UInt32
  deriving DecidableEq, Repr

/-- The meaning of a row's fields, by tag. -/
inductive View where
  | tyvar (s : Nat)
  | tyop0 (n : Nat)
  | tyop1 (n x : Nat)
  | tyop2 (n x y : Nat)
  | const (n ty : Nat)
  | fvar (n ty : Nat)
  | bvar (i ty : Nat)
  | app (f x ty : Nat)
  | abs (bty body ty : Nat)
  | hnil
  | hcons (hd tl : Nat)
  | bad
  deriving DecidableEq, Repr, Hashable

def Node.view (r : Node) : View :=
  match r.tag.toNat with
  | 0 => .tyvar r.a.toNat
  | 1 => .tyop0 r.a.toNat
  | 2 => .tyop1 r.a.toNat r.b.toNat
  | 3 => .tyop2 r.a.toNat r.b.toNat r.c.toNat
  | 4 => .const r.a.toNat r.b.toNat
  | 5 => .fvar r.a.toNat r.b.toNat
  | 6 => .bvar r.a.toNat r.b.toNat
  | 7 => .app r.a.toNat r.b.toNat r.c.toNat
  | 8 => .abs r.a.toNat r.b.toNat r.c.toNat
  | 9 => .hnil
  | 10 => .hcons r.a.toNat r.b.toNat
  | _ => .bad

def View.isTy : View → Bool
  | .tyvar _ | .tyop0 _ | .tyop1 _ _ | .tyop2 _ _ _ => true
  | _ => false

def View.isTm : View → Bool
  | .const _ _ | .fvar _ _ | .bvar _ _ | .app _ _ _ | .abs _ _ _ => true
  | _ => false

def View.isList : View → Bool
  | .hnil | .hcons _ _ => true
  | _ => false

/-- The type field of a term row. -/
def View.ty : View → Nat
  | .const _ ty | .fvar _ ty | .bvar _ ty | .app _ _ ty | .abs _ _ ty => ty
  | _ => 0

/-- Public name tables. Handles `0`, `1` and `2` of `names` are `=`, `->` and `bool`. -/
structure Tables where
  names : List OTName
  strs : List String
  deriving Repr

def NAME_EQ : Nat := 0
def NAME_ARROW : Nat := 1
def NAME_BOOL : Nat := 2

section
variable (ar : List Node) (tb : Tables)

def viewAt (h : Nat) : View :=
  match ar[h]? with
  | some r => r.view
  | none => .bad

def rngAt (h : Nat) : Nat :=
  match ar[h]? with
  | some r => r.rng.toNat
  | none => 0

def tyAt (h : Nat) : Nat := (viewAt ar h).ty

def nameAt (n : Nat) : OTName := (tb.names[n]?).getD ⟨[]⟩

def strAt (n : Nat) : String := (tb.strs[n]?).getD ""

def junkTy : HolType := .mk 0 (.var "")

def junkTm : Term := .mk 0 (.bvar 0 junkTy)

/-- The type a type row denotes. -/
def decTy (h : Nat) : HolType :=
  match viewAt ar h with
  | .tyvar s => .mk 0 (.var (strAt tb s))
  | .tyop0 n => .mk 0 (.op (nameAt tb n) .undef [])
  | .tyop1 n x =>
    if _hx : x < h then .mk 0 (.op (nameAt tb n) .undef [decTy x]) else junkTy
  | .tyop2 n x y =>
    if _hx : x < h then
      if _hy : y < h then .mk 0 (.op (nameAt tb n) .undef [decTy x, decTy y]) else junkTy
    else junkTy
  | _ => junkTy
termination_by h

/-- The term a term row denotes. -/
def decTm (h : Nat) : Term :=
  match viewAt ar h with
  | .const n ty => .mk 0 (.const (nameAt tb n) .undef (decTy ar tb ty))
  | .fvar n ty => .mk 0 (.fvar (nameAt tb n) (decTy ar tb ty))
  | .bvar i ty => .mk 0 (.bvar i (decTy ar tb ty))
  | .app f x ty =>
    if _hf : f < h then
      if _hx : x < h then .mk 0 (.app (decTm f) (decTm x) (decTy ar tb ty)) else junkTm
    else junkTm
  | .abs bty body ty =>
    if _hb : body < h then .mk 0 (.abs (decTy ar tb bty) (decTm body) (decTy ar tb ty))
    else junkTm
  | _ => junkTm
termination_by h

/-- The hypothesis list a list row denotes. -/
def decL (h : Nat) : List Term :=
  match viewAt ar h with
  | .hcons hd tl => if _ht : tl < h then decTm ar tb hd :: decL tl else []
  | _ => []
termination_by h

/-- Specialize one shared row predicate at elaboration time. Unfolding the
list specification still exposes its original match to the soundness and
VM proofs. The kernel checks both specializations and their equality. -/
scoped elab "specializeRow% " t:term : term => do
  let e ← Lean.Elab.Term.elabTerm t none
  Lean.Meta.unfoldDefinition (← Lean.instantiateMVars e)

def arrayView (ar : Array Node) (h : Nat) : View :=
  match ar[h]? with
  | some r => r.view
  | none => .bad

def arrayRng (ar : Array Node) (h : Nat) : Nat :=
  match ar[h]? with
  | some r => r.rng.toNat
  | none => 0

def arrayTy (ar : Array Node) (h : Nat) := (arrayView ar h).ty

theorem arrayView_eq (xs : List Node) : arrayView xs.toArray = viewAt xs := by
  funext h
  simp [arrayView, viewAt]

theorem arrayRng_eq (xs : List Node) : arrayRng xs.toArray = rngAt xs := by
  funext h
  simp [arrayRng, rngAt]

theorem arrayTy_eq (xs : List Node) : arrayTy xs.toArray = tyAt xs := by
  funext h
  simp [arrayTy, tyAt, arrayView_eq]

private def rowWith (view : Nat → View) (rng tyOf : Nat → Nat) (names strs : Nat)
    (h : Nat) : Bool :=
  match view h with
  | .tyvar s => decide (s < strs)
  | .tyop0 n => decide (n < names)
  | .tyop1 n x => decide (n < names) && decide (x < h) && (view x).isTy
  | .tyop2 n x y =>
    decide (n < names) && decide (x < h) && decide (y < h) &&
      (view x).isTy && (view y).isTy
  | .const n ty =>
    decide (n < names) && decide (ty < h) && (view ty).isTy && rng h == 0
  | .fvar n ty =>
    decide (n < names) && decide (ty < h) && (view ty).isTy && rng h == 0
  | .bvar i ty => decide (ty < h) && (view ty).isTy && rng h == i + 1
  | .app f x ty =>
    decide (f < h) && decide (x < h) && decide (ty < h) && (view f).isTm &&
      (view x).isTm && (view ty).isTy &&
      view (tyOf f) == .tyop2 NAME_ARROW (tyOf x) ty &&
      rng h == max (rng f) (rng x)
  | .abs bty body ty =>
    decide (bty < h) && decide (body < h) && decide (ty < h) && (view bty).isTy &&
      (view body).isTm && (view ty).isTy &&
      view ty == .tyop2 NAME_ARROW bty (tyOf body) &&
      rng h == rng body - 1
  | .hnil => true
  | .hcons hd tl =>
    decide (hd < h) && decide (tl < h) && (view hd).isTm && (view tl).isList &&
      view (tyOf hd) == .tyop0 NAME_BOOL && rng hd == 0
  | .bad => false

/-- Local well-formedness of row `h`: children are older, kinds match, an application's
function has an arrow type from the argument's type, an abstraction's type is the arrow from its
binder type, a hypothesis is a closed boolean term, and `rng` is recomputed from the children. -/
def rowOk (h : Nat) : Bool :=
  specializeRow% rowWith (viewAt ar) (rngAt ar) (tyAt ar) tb.names.length tb.strs.length h

/-- Every row is locally well formed. -/
def arenaOk : Bool := (List.range ar.length).all (rowOk ar tb)

/-- The tables name `=`, `->` and `bool` at handles `0`, `1`, `2`; names, strings and row
views are each duplicate free. Distinct views make the arena hash-consed, so equal handles are
the only way two type rows can denote one type (`decTy_inj`). -/
def tablesOk : Bool :=
  decide (tb.names[NAME_EQ]? = some eqName) && decide (tb.names[NAME_ARROW]? = some arrowName) &&
    decide (tb.names[NAME_BOOL]? = some boolName) && decide tb.names.Nodup && decide tb.strs.Nodup &&
    decide (ar.map Node.view).Nodup

/-- Count public names and strings once per batch. -/
def arenaOkRows (rows : Array Node) (names : Tables) : Bool :=
  (List.range rows.size).all
    (rowWith (arrayView rows) (arrayRng rows) (arrayTy rows) names.names.length names.strs.length)

def arenaOkFast : Bool := arenaOkRows ar.toArray tb

@[csimp] theorem arenaOk_eq_fast : arenaOk = arenaOkFast := by
  funext ar tb
  simp only [arenaOkFast, arenaOkRows, List.size_toArray, arrayView_eq, arrayRng_eq, arrayTy_eq]
  rfl

/-- Right fold with a set for the suffix, including on rejected inputs. -/
private def distinctRows {α : Type} [BEq α] [Hashable α] (xs : List α) : Std.HashSet α × Bool :=
  xs.foldr (fun x s =>
    let r := s.1.containsThenInsert x
    (r.2, !r.1 && s.2)) (∅, true)

private theorem distinctRows_eq {α : Type} [BEq α] [Hashable α] [LawfulBEq α] (xs : List α) :
    (∀ x, (distinctRows xs).1.contains x = true ↔ x ∈ xs) ∧
    ((distinctRows xs).2 = true ↔ xs.Nodup) := by
  induction xs with
  | nil => simp [distinctRows]
  | cons x xs ih =>
    rw [distinctRows, List.foldr_cons, ← distinctRows.eq_def xs]
    simp only [Std.HashSet.containsThenInsert_fst, Std.HashSet.containsThenInsert_snd]
    simp only [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq, ih.1, List.mem_cons,
      Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, ih.2, List.nodup_cons]
    simp [eq_comm]

def tablesOkFast : Bool :=
  decide (tb.names[NAME_EQ]? = some eqName) && decide (tb.names[NAME_ARROW]? = some arrowName) &&
    decide (tb.names[NAME_BOOL]? = some boolName) && (distinctRows tb.names).2 &&
    (distinctRows tb.strs).2 && (distinctRows (ar.map Node.view)).2

@[csimp] theorem tablesOk_eq_fast : tablesOk = tablesOkFast := by
  funext ar tb
  rw [Bool.eq_iff_iff]
  simp [tablesOk, tablesOkFast, (distinctRows_eq _).2]

#assert_std_axioms arrayView_eq arrayRng_eq arrayTy_eq arenaOk_eq_fast tablesOk_eq_fast

end

/-- One more than the largest loose de Bruijn index; `0` when locally closed. -/
def rngT : Term → Nat
  | .mk _ (.bvar i _) => i + 1
  | .mk _ (.app f a _) => max (rngT f) (rngT a)
  | .mk _ (.abs _ body _) => rngT body - 1
  | .mk _ (.const _ _ _) => 0
  | .mk _ (.fvar _ _) => 0

/-!
## Facts about well-formed arenas
-/

theorem nodup_getElem?_inj {α : Type} : {l : List α} → l.Nodup → {i j : Nat} → {x : α} →
    l[i]? = some x → l[j]? = some x → i = j
  | [], _, _, _, _, hi, _ => by simp at hi
  | y :: l, hl, i, j, x, hi, hj => by
    rw [List.nodup_cons] at hl
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
        simp only [List.getElem?_cons_succ] at hj
        exact absurd (hi ▸ List.mem_of_getElem? hj) hl.1
    | succ i =>
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
        simp only [List.getElem?_cons_succ] at hi
        exact absurd (hj ▸ List.mem_of_getElem? hi) hl.1
      | succ j =>
        simp only [List.getElem?_cons_succ] at hi hj
        rw [nodup_getElem?_inj hl.2 hi hj]

section
variable {ar : List Node} {tb : Tables}

theorem arenaOk_row (hA : arenaOk ar tb = true) {h : Nat} (hh : h < ar.length) :
    rowOk ar tb h = true := by
  unfold arenaOk at hA
  rw [List.all_eq_true] at hA
  exact hA h (List.mem_range.mpr hh)

theorem viewAt_lt {h : Nat} (hv : viewAt ar h ≠ .bad) : h < ar.length := by
  unfold viewAt at hv
  cases hr : ar[h]? with
  | none => rw [hr] at hv; exact absurd rfl hv
  | some r => exact (List.getElem?_eq_some_iff.mp hr).1

theorem rowOk_of_view (hA : arenaOk ar tb = true) {h : Nat} (hv : viewAt ar h ≠ .bad) :
    rowOk ar tb h = true :=
  arenaOk_row hA (viewAt_lt hv)

theorem tablesOk_parts (hT : tablesOk ar tb = true) :
    nameAt tb NAME_EQ = eqName ∧ nameAt tb NAME_ARROW = arrowName ∧
      nameAt tb NAME_BOOL = boolName ∧ tb.names.Nodup ∧ tb.strs.Nodup ∧
      (ar.map Node.view).Nodup := by
  unfold tablesOk at hT
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hT
  obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := hT
  refine ⟨?_, ?_, ?_, h3, h4, h5⟩
  · simp [nameAt, h0]
  · simp [nameAt, h1]
  · simp [nameAt, h2]

theorem view_inj (hT : tablesOk ar tb = true) {i j : Nat} (hb : viewAt ar i ≠ .bad)
    (he : viewAt ar i = viewAt ar j) : i = j := by
  have hnd := (tablesOk_parts hT).2.2.2.2.2
  have hi : (ar.map Node.view)[i]? = some (viewAt ar i) := by
    unfold viewAt at hb ⊢
    rw [List.getElem?_map]
    cases hr : ar[i]? with
    | none => rw [hr] at hb; exact absurd rfl hb
    | some r => rfl
  have hj : (ar.map Node.view)[j]? = some (viewAt ar i) := by
    rw [he] at hb ⊢
    unfold viewAt at hb ⊢
    rw [List.getElem?_map]
    cases hr : ar[j]? with
    | none => rw [hr] at hb; exact absurd rfl hb
    | some r => rfl
  exact nodup_getElem?_inj hnd hi hj

theorem name_inj (hT : tablesOk ar tb = true) {n m : Nat} (hn : n < tb.names.length)
    (hm : m < tb.names.length) (he : nameAt tb n = nameAt tb m) : n = m := by
  have hnd := (tablesOk_parts hT).2.2.2.1
  have h1 : tb.names[n]? = some (nameAt tb n) := by
    simp [nameAt, List.getElem?_eq_getElem hn]
  have h2 : tb.names[m]? = some (nameAt tb n) := by
    rw [he]; simp [nameAt, List.getElem?_eq_getElem hm]
  exact nodup_getElem?_inj hnd h1 h2

theorem str_inj (hT : tablesOk ar tb = true) {n m : Nat} (hn : n < tb.strs.length)
    (hm : m < tb.strs.length) (he : strAt tb n = strAt tb m) : n = m := by
  have hnd := (tablesOk_parts hT).2.2.2.2.1
  have h1 : tb.strs[n]? = some (strAt tb n) := by
    simp [strAt, List.getElem?_eq_getElem hn]
  have h2 : tb.strs[m]? = some (strAt tb n) := by
    rw [he]; simp [strAt, List.getElem?_eq_getElem hm]
  exact nodup_getElem?_inj hnd h1 h2

/-!
### Unfolding the decoders at a row
-/

theorem decTy_tyvar {h s : Nat} (hv : viewAt ar h = .tyvar s) :
    decTy ar tb h = .mk 0 (.var (strAt tb s)) := by
  rw [decTy.eq_def]; simp [hv]

theorem decTy_tyop0 {h n : Nat} (hv : viewAt ar h = .tyop0 n) :
    decTy ar tb h = .mk 0 (.op (nameAt tb n) .undef []) := by
  rw [decTy.eq_def]; simp [hv]

theorem decTy_tyop1 {h n x : Nat} (hv : viewAt ar h = .tyop1 n x) (hx : x < h) :
    decTy ar tb h = .mk 0 (.op (nameAt tb n) .undef [decTy ar tb x]) := by
  rw [decTy.eq_def]; simp [hv, hx]

theorem decTy_tyop2 {h n x y : Nat} (hv : viewAt ar h = .tyop2 n x y) (hx : x < h)
    (hy : y < h) :
    decTy ar tb h = .mk 0 (.op (nameAt tb n) .undef [decTy ar tb x, decTy ar tb y]) := by
  rw [decTy.eq_def]; simp [hv, hx, hy]

theorem decTm_const {h n ty : Nat} (hv : viewAt ar h = .const n ty) :
    decTm ar tb h = .mk 0 (.const (nameAt tb n) .undef (decTy ar tb ty)) := by
  rw [decTm.eq_def]; simp [hv]

theorem decTm_fvar {h n ty : Nat} (hv : viewAt ar h = .fvar n ty) :
    decTm ar tb h = .mk 0 (.fvar (nameAt tb n) (decTy ar tb ty)) := by
  rw [decTm.eq_def]; simp [hv]

theorem decTm_bvar {h i ty : Nat} (hv : viewAt ar h = .bvar i ty) :
    decTm ar tb h = .mk 0 (.bvar i (decTy ar tb ty)) := by
  rw [decTm.eq_def]; simp [hv]

theorem decTm_app {h f x ty : Nat} (hv : viewAt ar h = .app f x ty) (hf : f < h) (hx : x < h) :
    decTm ar tb h = .mk 0 (.app (decTm ar tb f) (decTm ar tb x) (decTy ar tb ty)) := by
  rw [decTm.eq_def]; simp [hv, hf, hx]

theorem decTm_abs {h bty body ty : Nat} (hv : viewAt ar h = .abs bty body ty) (hb : body < h) :
    decTm ar tb h = .mk 0 (.abs (decTy ar tb bty) (decTm ar tb body) (decTy ar tb ty)) := by
  rw [decTm.eq_def]; simp [hv, hb]

theorem decL_hnil {h : Nat} (hv : viewAt ar h = .hnil) : decL ar tb h = [] := by
  rw [decL.eq_def]; simp [hv]

theorem decL_hcons {h hd tl : Nat} (hv : viewAt ar h = .hcons hd tl) (ht : tl < h) :
    decL ar tb h = decTm ar tb hd :: decL ar tb tl := by
  rw [decL.eq_def]; simp [hv, ht]

theorem decL_other {h : Nat} (hv : (viewAt ar h).isList = false) : decL ar tb h = [] := by
  rw [decL.eq_def]
  split
  · next hd tl heq => rw [heq] at hv; simp [View.isList] at hv
  · rfl

/-- A `bool` row denotes `bool`. -/
theorem decTy_bool (hT : tablesOk ar tb = true) {h : Nat} (hv : viewAt ar h = .tyop0 NAME_BOOL) :
    decTy ar tb h = boolAt 0 := by
  rw [decTy_tyop0 hv, (tablesOk_parts hT).2.2.1]
  rfl

/-- An arrow row denotes the arrow type of its two arguments. -/
theorem decTy_arrow (hA : arenaOk ar tb = true) (hT : tablesOk ar tb = true) {h x y : Nat}
    (hv : viewAt ar h = .tyop2 NAME_ARROW x y) :
    decTy ar tb h = arrowAt 0 (decTy ar tb x) (decTy ar tb y) := by
  have hr := rowOk_of_view hA (by rw [hv]; simp)
  simp only [rowOk, hv, Bool.and_eq_true, decide_eq_true_eq] at hr
  rw [decTy_tyop2 hv hr.1.1.1.2 hr.1.1.2, (tablesOk_parts hT).2.1]
  rfl

/-- The stored range of a term row is the range of the term it denotes. -/
theorem rngAt_eq_rngT (hA : arenaOk ar tb = true) :
    ∀ h, (viewAt ar h).isTm = true → rngAt ar h = rngT (decTm ar tb h) := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
    intro htm
    have hr := rowOk_of_view hA (h := h) (by intro hb; rw [hb] at htm; simp [View.isTm] at htm)
    match hv : viewAt ar h with
    | .const n ty =>
      rw [decTm_const hv]
      simp only [rowOk, hv, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hr
      simp [rngT, hr.2]
    | .fvar n ty =>
      rw [decTm_fvar hv]
      simp only [rowOk, hv, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hr
      simp [rngT, hr.2]
    | .bvar i ty =>
      rw [decTm_bvar hv]
      simp only [rowOk, hv, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hr
      simp [rngT, hr.2]
    | .app f x ty =>
      simp only [rowOk, hv, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hr
      obtain ⟨⟨⟨⟨⟨⟨⟨hf, hx⟩, _⟩, hfm⟩, hxm⟩, _⟩, _⟩, hrng⟩ := hr
      rw [decTm_app hv hf hx, hrng, ih f hf hfm, ih x hx hxm]
      rfl
    | .abs bty body ty =>
      simp only [rowOk, hv, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hr
      obtain ⟨⟨⟨⟨⟨⟨⟨_, hb⟩, _⟩, _⟩, hbm⟩, _⟩, _⟩, hrng⟩ := hr
      rw [decTm_abs hv hb, hrng, ih body hb hbm]
      rfl
    | .tyvar _ | .tyop0 _ | .tyop1 _ _ | .tyop2 _ _ _ | .hnil | .hcons _ _ | .bad =>
      first | (rw [hv] at htm; simp [View.isTm] at htm) | simp [View.isTm] at htm

/-- On a hash-consed arena, two type rows denoting one type are one row. -/
theorem decTy_inj (hA : arenaOk ar tb = true) (hT : tablesOk ar tb = true) :
    ∀ i j, (viewAt ar i).isTy = true → (viewAt ar j).isTy = true →
      decTy ar tb i = decTy ar tb j → i = j := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro j hi hj he
    have hbi : viewAt ar i ≠ .bad := by intro hb; rw [hb] at hi; simp [View.isTy] at hi
    have hbj : viewAt ar j ≠ .bad := by intro hb; rw [hb] at hj; simp [View.isTy] at hj
    have ri := rowOk_of_view hA hbi
    have rj := rowOk_of_view hA hbj
    apply view_inj hT hbi
    match hvi : viewAt ar i, hvj : viewAt ar j with
    | .tyvar s, .tyvar s' =>
      rw [decTy_tyvar hvi, decTy_tyvar hvj] at he
      simp only [rowOk, hvi, hvj, decide_eq_true_eq] at ri rj
      simp only [HolType.mk.injEq, TyKind.var.injEq, true_and] at he
      rw [str_inj hT ri rj he]
    | .tyop0 n, .tyop0 n' =>
      rw [decTy_tyop0 hvi, decTy_tyop0 hvj] at he
      simp only [rowOk, hvi, hvj, decide_eq_true_eq] at ri rj
      simp only [HolType.mk.injEq, TyKind.op.injEq, true_and, and_true] at he
      rw [name_inj hT ri rj he]
    | .tyop1 n x, .tyop1 n' x' =>
      simp only [rowOk, hvi, hvj, Bool.and_eq_true, decide_eq_true_eq] at ri rj
      rw [decTy_tyop1 hvi ri.1.2, decTy_tyop1 hvj rj.1.2] at he
      simp only [HolType.mk.injEq, TyKind.op.injEq, true_and, List.cons.injEq, and_true] at he
      rw [name_inj hT ri.1.1 rj.1.1 he.1, ih x ri.1.2 x' ri.2 rj.2 he.2]
    | .tyop2 n x y, .tyop2 n' x' y' =>
      simp only [rowOk, hvi, hvj, Bool.and_eq_true, decide_eq_true_eq] at ri rj
      rw [decTy_tyop2 hvi ri.1.1.1.2 ri.1.1.2, decTy_tyop2 hvj rj.1.1.1.2 rj.1.1.2] at he
      simp only [HolType.mk.injEq, TyKind.op.injEq, true_and, List.cons.injEq, and_true] at he
      rw [name_inj hT ri.1.1.1.1 rj.1.1.1.1 he.1, ih x ri.1.1.1.2 x' ri.1.2 rj.1.2 he.2.1,
        ih y ri.1.1.2 y' ri.2 rj.2 he.2.2]
    | .tyvar _, .tyop0 _ =>
      rw [decTy_tyvar hvi, decTy_tyop0 hvj] at he; simp at he
    | .tyvar _, .tyop1 _ x' =>
      simp only [rowOk, hvj, Bool.and_eq_true, decide_eq_true_eq] at rj
      rw [decTy_tyvar hvi, decTy_tyop1 hvj rj.1.2] at he; simp at he
    | .tyvar _, .tyop2 _ x' y' =>
      simp only [rowOk, hvj, Bool.and_eq_true, decide_eq_true_eq] at rj
      rw [decTy_tyvar hvi, decTy_tyop2 hvj rj.1.1.1.2 rj.1.1.2] at he; simp at he
    | .tyop0 _, .tyvar _ =>
      rw [decTy_tyop0 hvi, decTy_tyvar hvj] at he; simp at he
    | .tyop0 _, .tyop1 _ x' =>
      simp only [rowOk, hvj, Bool.and_eq_true, decide_eq_true_eq] at rj
      rw [decTy_tyop0 hvi, decTy_tyop1 hvj rj.1.2] at he; simp at he
    | .tyop0 _, .tyop2 _ x' y' =>
      simp only [rowOk, hvj, Bool.and_eq_true, decide_eq_true_eq] at rj
      rw [decTy_tyop0 hvi, decTy_tyop2 hvj rj.1.1.1.2 rj.1.1.2] at he; simp at he
    | .tyop1 _ x, .tyvar _ =>
      simp only [rowOk, hvi, Bool.and_eq_true, decide_eq_true_eq] at ri
      rw [decTy_tyop1 hvi ri.1.2, decTy_tyvar hvj] at he; simp at he
    | .tyop1 _ x, .tyop0 _ =>
      simp only [rowOk, hvi, Bool.and_eq_true, decide_eq_true_eq] at ri
      rw [decTy_tyop1 hvi ri.1.2, decTy_tyop0 hvj] at he; simp at he
    | .tyop1 _ x, .tyop2 _ x' y' =>
      simp only [rowOk, hvi, hvj, Bool.and_eq_true, decide_eq_true_eq] at ri rj
      rw [decTy_tyop1 hvi ri.1.2, decTy_tyop2 hvj rj.1.1.1.2 rj.1.1.2] at he; simp at he
    | .tyop2 _ x y, .tyvar _ =>
      simp only [rowOk, hvi, Bool.and_eq_true, decide_eq_true_eq] at ri
      rw [decTy_tyop2 hvi ri.1.1.1.2 ri.1.1.2, decTy_tyvar hvj] at he; simp at he
    | .tyop2 _ x y, .tyop0 _ =>
      simp only [rowOk, hvi, Bool.and_eq_true, decide_eq_true_eq] at ri
      rw [decTy_tyop2 hvi ri.1.1.1.2 ri.1.1.2, decTy_tyop0 hvj] at he; simp at he
    | .tyop2 _ x y, .tyop1 _ x' =>
      simp only [rowOk, hvi, hvj, Bool.and_eq_true, decide_eq_true_eq] at ri rj
      rw [decTy_tyop2 hvi ri.1.1.1.2 ri.1.1.2, decTy_tyop1 hvj rj.1.2] at he; simp at he
    | .const _ _, _ | .fvar _ _, _ | .bvar _ _, _ | .app _ _ _, _ | .abs _ _ _, _
    | .hnil, _ | .hcons _ _, _ | .bad, _ =>
      first | (rw [hvi] at hi; simp [View.isTy] at hi) | simp [View.isTy] at hi
    | _, .const _ _ | _, .fvar _ _ | _, .bvar _ _ | _, .app _ _ _ | _, .abs _ _ _
    | _, .hnil | _, .hcons _ _ | _, .bad =>
      first | (rw [hvj] at hj; simp [View.isTy] at hj) | simp [View.isTy] at hj

/-!
### Unfolding at a well-formed row
-/

theorem viewAt_ne_bad_of {h : Nat} {v : View} (hv : viewAt ar h = v) (hb : v ≠ .bad) :
    viewAt ar h ≠ .bad := by rw [hv]; exact hb

theorem decTy_tyop1_ok (hA : arenaOk ar tb = true) {h n x : Nat} (hv : viewAt ar h = .tyop1 n x) :
    decTy ar tb h = .mk 0 (.op (nameAt tb n) .undef [decTy ar tb x]) := by
  have hr := rowOk_of_view hA (viewAt_ne_bad_of hv (by simp))
  simp only [rowOk, hv, Bool.and_eq_true, decide_eq_true_eq] at hr
  exact decTy_tyop1 hv hr.1.2

theorem decTy_tyop2_ok (hA : arenaOk ar tb = true) {h n x y : Nat}
    (hv : viewAt ar h = .tyop2 n x y) :
    decTy ar tb h = .mk 0 (.op (nameAt tb n) .undef [decTy ar tb x, decTy ar tb y]) := by
  have hr := rowOk_of_view hA (viewAt_ne_bad_of hv (by simp))
  simp only [rowOk, hv, Bool.and_eq_true, decide_eq_true_eq] at hr
  exact decTy_tyop2 hv hr.1.1.1.2 hr.1.1.2

theorem decTm_app_ok (hA : arenaOk ar tb = true) {h f x ty : Nat}
    (hv : viewAt ar h = .app f x ty) :
    decTm ar tb h = .mk 0 (.app (decTm ar tb f) (decTm ar tb x) (decTy ar tb ty)) := by
  have hr := rowOk_of_view hA (viewAt_ne_bad_of hv (by simp))
  simp only [rowOk, hv, Bool.and_eq_true, decide_eq_true_eq] at hr
  exact decTm_app hv hr.1.1.1.1.1.1.1 hr.1.1.1.1.1.1.2

theorem decTm_abs_ok (hA : arenaOk ar tb = true) {h bty body ty : Nat}
    (hv : viewAt ar h = .abs bty body ty) :
    decTm ar tb h = .mk 0 (.abs (decTy ar tb bty) (decTm ar tb body) (decTy ar tb ty)) := by
  have hr := rowOk_of_view hA (viewAt_ne_bad_of hv (by simp))
  simp only [rowOk, hv, Bool.and_eq_true, decide_eq_true_eq] at hr
  exact decTm_abs hv hr.1.1.1.1.1.1.2

theorem decL_hcons_ok (hA : arenaOk ar tb = true) {h hd tl : Nat}
    (hv : viewAt ar h = .hcons hd tl) :
    decL ar tb h = decTm ar tb hd :: decL ar tb tl := by
  have hr := rowOk_of_view hA (viewAt_ne_bad_of hv (by simp))
  simp only [rowOk, hv, Bool.and_eq_true, decide_eq_true_eq] at hr
  exact decL_hcons hv hr.1.1.1.1.2

/-- The row facts about a row, as a proposition. -/
theorem rowOk_at (hA : arenaOk ar tb = true) {h : Nat} {v : View} (hv : viewAt ar h = v)
    (hb : v ≠ .bad) : rowOk ar tb h = true :=
  rowOk_of_view hA (viewAt_ne_bad_of hv hb)

/-- Two free-variable rows with different fields denote different variables. -/
theorem fvar_fields_ne (hA : arenaOk ar tb = true) (hT : tablesOk ar tb = true)
    {h h' n ty n' ty' : Nat} (hv : viewAt ar h = .fvar n ty) (hv' : viewAt ar h' = .fvar n' ty')
    (hne : ¬ (n = n' ∧ ty = ty')) :
    ¬ (nameAt tb n = nameAt tb n' ∧ decTy ar tb ty = decTy ar tb ty') := by
  have r := rowOk_at hA hv (by simp)
  have r' := rowOk_at hA hv' (by simp)
  simp only [rowOk, hv, hv', Bool.and_eq_true, decide_eq_true_eq] at r r'
  intro ⟨h1, h2⟩
  exact hne ⟨name_inj hT r.1.1.1 r'.1.1.1 h1, decTy_inj hA hT ty ty' r.1.2 r'.1.2 h2⟩

end

end PanZk.ZkHol
