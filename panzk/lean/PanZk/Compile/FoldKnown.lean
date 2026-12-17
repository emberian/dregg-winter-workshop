import PanZk.Compile.ProcToRegion
import Dsig.Tactics.StdAxioms

/-! # Branches on known conditions, resolved before the region is built

`lowerPanToRegion` turns every `ite` into a `gamma`, and the word circuit of a `gamma` computes
both branches and multiplexes every port of the environment. When the condition is fixed by
the code before it (a variable assigned a constant, then compared with a constant) one branch
is dead, and the circuit pays for it anyway.

That is how the translation of a procedure body reads and writes cells: `prep` and `trP` put
the address of a load or store in a temporary, and `loadCells` / `storeCells` compare it with
the address of every cell in turn. When the address is a constant, as in every load and store
of a compiled `BushelProg`, each comparison is between two constants and all but one branch of
the chain are dead.

`foldKnown` walks a pure statement, records which variables hold a constant (`Known`), and
replaces an `ite` whose condition it can evaluate by the branch the condition selects. A
variable assigned an expression whose variables are known becomes known; after an `ite` it
cannot resolve, a variable stays known when both branches leave it the same constant; after
a loop nothing is known.

* `foldKnown_eval`: the region of the folded statement computes what the region of the
  statement computes, on every environment that agrees with what is known;
* `foldKnown_stmtOk`: folding keeps constants and loop bounds words;
* `entryWordRegion`: the region a word circuit of an entry function is compiled from, the
  folded `entryRegion`; `entryWordRegion_eval_eq` (the two regions compute the same
  function), `entryWordRegion_eval_scope`, `entryWordRegion_isWord_scope`. -/

namespace PanZk.Compile

open PanZk.Pancake
open Dsig.Compiler.PanCatenaWeld
open Dsig.Category (appendVec fstVec sndVec)

set_option autoImplicit false

/-! ## What is known of an environment -/

/-- Entry `x` is `some c` when variable `x` is known to hold `c`. -/
abbrev Known := Array (Option Nat)

/-- What is known of variable `x`. -/
def Known.get (K : Known) (x : Nat) : Option Nat := K[x]?.getD none

/-- Every value `K` records is the one `v` holds. -/
def Known.Holds {k : Nat} (K : Known) (v : Fin k → Nat) : Prop :=
  ∀ (x : Fin k) (c : Nat), K.get x.val = some c → v x = c

/-- What both `K₁` and `K₂` know. -/
def Known.meet (K₁ K₂ : Known) : Known :=
  Array.zipWith (fun a b => if a = b then a else none) K₁ K₂

theorem Known.get_set (K : Known) (x y : Nat) (o : Option Nat) :
    Known.get (K.setIfInBounds x o) y = if x = y then (if x < K.size then o else none) else Known.get K y := by
  unfold Known.get
  rw [Array.getElem?_setIfInBounds]
  by_cases h : x = y
  · subst h
    by_cases hx : x < K.size <;> simp [hx]
  · simp [h]

theorem Known.get_replicate (n x : Nat) : Known.get (Array.replicate n (none : Option Nat)) x = none := by
  unfold Known.get
  rw [Array.getElem?_replicate]
  split <;> rfl

theorem Known.get_meet {K₁ K₂ : Known} {x c : Nat} (h : Known.get (Known.meet K₁ K₂) x = some c) :
    Known.get K₁ x = some c ∧ Known.get K₂ x = some c := by
  unfold Known.get Known.meet at *
  rw [Array.getElem?_zipWith] at h
  revert h
  cases K₁[x]? <;> cases K₂[x]? <;> simp only [Option.getD_none, Option.getD_some,
    reduceCtorEq, false_imp_iff]
  rename_i a b
  by_cases hab : a = b
  · subst hab; simp
  · simp [hab]

theorem Known.holds_replicate {k : Nat} (n : Nat) (v : Fin k → Nat) :
    Known.Holds (Array.replicate n (none : Option Nat)) v := fun x c h => by
  rw [Known.get_replicate] at h
  cases h

/-! ## Expressions -/

/-- The value of an expression, when every variable it reads is known. -/
def knownExp {k : Nat} (K : Known) : PureExp k → Option Nat
  | .const c => some c
  | .var x => Known.get K x.val
  | .bin op a b =>
    match knownExp K a, knownExp K b with
    | some x, some y => some (evalBOp op x y)
    | _, _ => none

theorem lowerExp_bin_eval {k : Nat} (op : BOp) (a b : PureExp k) (v : Fin k → Nat) :
    (lowerExp (.bin op a b)).eval v ⟨0, by decide⟩ =
      evalBOp op ((lowerExp a).eval v ⟨0, by decide⟩) ((lowerExp b).eval v ⟨0, by decide⟩) := by
  simp only [lowerExp, Region.eval, fst_dup, snd_dup]
  rfl

theorem knownExp_eval {k : Nat} (K : Known) (v : Fin k → Nat) (hK : Known.Holds K v) :
    ∀ (e : PureExp k) (c : Nat), knownExp K e = some c → (lowerExp e).eval v ⟨0, by decide⟩ = c
  | .const c', c, h => by
    simp only [knownExp, Option.some.injEq] at h
    exact h
  | .var x, c, h => hK x c h
  | .bin op a b, c, h => by
    rw [lowerExp_bin_eval]
    simp only [knownExp] at h
    revert h
    cases ha : knownExp K a <;> cases hb : knownExp K b <;>
      simp only [reduceCtorEq, false_imp_iff, Option.some.injEq]
    intro h
    rw [knownExp_eval K v hK a _ ha, knownExp_eval K v hK b _ hb, h]

/-! ## Statements -/

/-- Replace every `ite` whose condition is known by the branch it selects, given what `K` knows
on entry; also return what is known on exit. -/
def foldKnown {k : Nat} : PureStmt k → Known → PureStmt k × Known
  | .assign x e, K => (.assign x e, K.setIfInBounds x.val (knownExp K e))
  | .seq a b, K =>
    let ra := foldKnown a K
    let rb := foldKnown b ra.2
    (.seq ra.1 rb.1, rb.2)
  | .ite c t e, K =>
    match knownExp K c with
    | some n => if n = 0 then foldKnown e K else foldKnown t K
    | none =>
      let rt := foldKnown t K
      let re := foldKnown e K
      (.ite c rt.1 re.1, Known.meet rt.2 re.2)
  | .rep n b, K => (.rep n b, Array.replicate K.size none)

theorem lowerPan_assign_eval {k : Nat} (x : Fin k) (e : PureExp k) (v : Fin k → Nat) :
    (lowerPanToRegion (.assign x e)).eval v =
      fun j => if j = x then (lowerExp e).eval v ⟨0, by decide⟩ else v j := by
  funext y
  simp only [lowerPanToRegion, Region.eval, Region.idR, fst_dup, snd_dup, id]
  by_cases hy : y = x
  · subst hy
    simp only [↓reduceIte]
    rw [appendVec_last]
  · rw [ite_f hy, ite_f hy, appendVec_castSucc]

theorem lowerPan_ite_eval {k : Nat} (c : PureExp k) (t e : PureStmt k) (v : Fin k → Nat) :
    (lowerPanToRegion (.ite c t e)).eval v =
      if (lowerExp c).eval v ⟨0, by decide⟩ ≠ 0 then (lowerPanToRegion t).eval v
      else (lowerPanToRegion e).eval v := by
  simp only [lowerPanToRegion, Region.eval, Region.idR, fst_dup, snd_dup, id, appendVec_last,
    appendVec_castSucc]

/-- **Folding is exact.** On an environment that agrees with what `K` knows, the region of the
folded statement computes what the region of the statement computes, and what is known on exit
agrees with the result. -/
theorem foldKnown_eval {k : Nat} : ∀ (st : PureStmt k) (K : Known) (v : Fin k → Nat), Known.Holds K v →
    (lowerPanToRegion (foldKnown st K).1).eval v = (lowerPanToRegion st).eval v ∧
      Known.Holds (foldKnown st K).2 ((lowerPanToRegion st).eval v)
  | .assign x e, K, v, hK => by
    refine ⟨rfl, fun y c h => ?_⟩
    simp only [foldKnown] at h
    rw [Known.get_set] at h
    rw [lowerPan_assign_eval]
    by_cases hy : x.val = y.val
    · have hxy : y = x := Fin.ext hy.symm
      simp only [hy, ↓reduceIte] at h
      simp only [hxy, ↓reduceIte]
      split at h
      · exact knownExp_eval K v hK e c h
      · cases h
    · have hxy : y ≠ x := fun e => hy (congrArg Fin.val e).symm
      simp only [hy, ↓reduceIte] at h
      simp only [hxy, ↓reduceIte]
      exact hK y c h
  | .seq a b, K, v, hK => by
    obtain ⟨ea, ha⟩ := foldKnown_eval a K v hK
    obtain ⟨eb, hb⟩ := foldKnown_eval b (foldKnown a K).2 _ ha
    refine ⟨?_, hb⟩
    show (lowerPanToRegion (foldKnown b (foldKnown a K).2).1).eval
        ((lowerPanToRegion (foldKnown a K).1).eval v) =
      (lowerPanToRegion b).eval ((lowerPanToRegion a).eval v)
    rw [ea, eb]
  | .ite c t e, K, v, hK => by
    rw [lowerPan_ite_eval]
    cases hc : knownExp K c with
    | some n =>
      have hv := knownExp_eval K v hK c n hc
      by_cases hn : n = 0
      · have hf : foldKnown (.ite c t e) K = foldKnown e K := by
          simp only [foldKnown, hc, hn, ↓reduceIte]
        rw [hf, hv, hn]
        simpa using foldKnown_eval e K v hK
      · have hf : foldKnown (.ite c t e) K = foldKnown t K := by
          simp only [foldKnown, hc, hn, ↓reduceIte]
        rw [hf, hv]
        simpa [hn] using foldKnown_eval t K v hK
    | none =>
      have hf : foldKnown (.ite c t e) K =
          (.ite c (foldKnown t K).1 (foldKnown e K).1, Known.meet (foldKnown t K).2 (foldKnown e K).2) := by
        simp only [foldKnown, hc]
      obtain ⟨et, ht⟩ := foldKnown_eval t K v hK
      obtain ⟨ee, he⟩ := foldKnown_eval e K v hK
      rw [hf, lowerPan_ite_eval, et, ee]
      refine ⟨rfl, fun y x hy => ?_⟩
      obtain ⟨h1, h2⟩ := Known.get_meet hy
      split
      · exact ht y x h1
      · exact he y x h2
  | .rep n b, K, v, _ => ⟨rfl, Known.holds_replicate _ _⟩

/-- Folding keeps every constant and loop bound a word: the folded statement is made of pieces
of the statement. -/
theorem foldKnown_stmtOk {k : Nat} : ∀ (st : PureStmt k) (K : Known), Sim.stmtOk st →
    Sim.stmtOk (foldKnown st K).1
  | .assign _ _, _, h => h
  | .seq a b, K, h => ⟨foldKnown_stmtOk a K h.1, foldKnown_stmtOk b _ h.2⟩
  | .ite c t e, K, h => by
    cases hc : knownExp K c with
    | some n =>
      by_cases hn : n = 0
      · have hf : foldKnown (.ite c t e) K = foldKnown e K := by
          simp only [foldKnown, hc, hn, ↓reduceIte]
        rw [hf]
        exact foldKnown_stmtOk e K h.2.2
      · have hf : foldKnown (.ite c t e) K = foldKnown t K := by
          simp only [foldKnown, hc, hn, ↓reduceIte]
        rw [hf]
        exact foldKnown_stmtOk t K h.2.1
    | none =>
      have hf : foldKnown (.ite c t e) K =
          (.ite c (foldKnown t K).1 (foldKnown e K).1, Known.meet (foldKnown t K).2 (foldKnown e K).2) := by
        simp only [foldKnown, hc]
      rw [hf]
      exact ⟨h.1, foldKnown_stmtOk t K h.2.1, foldKnown_stmtOk e K h.2.2⟩
  | .rep _ _, _, h => h

/-! ## The region a word circuit is compiled from -/

namespace Proc

/-- `entryRegion` with every branch on a known condition resolved, starting from nothing known.
Every load and store at a constant address becomes a copy between the cell's port and a slot. -/
def entryWordRegion (L : Layout) (body : Stmt) : Region (nPortsP L) (nPortsP L) :=
  wrapP L body.bodyK
    (lowerPanToRegion
      (foldKnown (entryStmt L body) (Array.replicate (nPorts L + (4 + body.bodyK)) none)).1)

/-- **The folded region computes what `entryRegion` computes**, on every input. -/
theorem entryWordRegion_eval_eq (L : Layout) (body : Stmt) :
    (entryWordRegion L body).eval = (entryRegion L body).eval := by
  funext v
  have h := fun w => (foldKnown_eval (entryStmt L body)
    (Array.replicate (nPorts L + (4 + body.bodyK)) none) w (Known.holds_replicate _ w)).1
  simp only [entryWordRegion, entryRegion, wrapP, Region.eval, h]

theorem entryWordRegion_eval_scope (L : Layout) (scope : List Nat) (body : Stmt) (s : St)
    (hs : s.m.Shaped L) (hwf : body.WF L scope) (hb : body.BoundsWord) :
    (entryWordRegion L body).eval (encodeP L s) = encodeP L (execEntry L body s) := by
  rw [entryWordRegion_eval_eq]
  exact entryRegion_eval_scope L scope body s hs hwf hb

theorem entryWordRegion_isWord_scope (L : Layout) (scope : List Nat) (body : Stmt)
    (hwf : body.WF L scope) (hb : body.BoundsWord) : (entryWordRegion L body).IsWord :=
  wrapP_isWord L _ _
    (foldKnown_stmtOk _ _ (entryStmt_stmtOk L body (Stmt.WF.inLayout L body scope hwf) hb))

end Proc

#assert_std_axioms foldKnown_eval
#assert_std_axioms Proc.entryWordRegion_eval_eq
#assert_std_axioms Proc.entryWordRegion_isWord_scope

end PanZk.Compile
