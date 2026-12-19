import Dsig.Verifier.WordRowsCWords
import Dsig.Verifier.WordRowsBlocks

/-! # The compiled word rows compute the specification's values

`Dsig.Verifier.WordRowsC` at the model instance (`WordRowsCSound.instModel`: a field and a
list for the scratch), over the words `w` of a statement: what its entry points push is the value
`Dsig.Verifier.WordRowsSpec` defines for the word system `decode w`. This module holds what the
step weight's and the constant offset's theorems (`WordRowsCEvalW.weightAt_eq`,
`WordRowsCEvalC.constAt_eq`) share: coordinates read as slices of the point (`vec_slice`), a
template's rows code by code (`templ_rows_sum`), and an item's variables within the row space
(`vars_le_rowVars`).

Each hypothesis is one the receiver checks: `WordsOk w` the compiled `wordsOk`, `rowVarsOf < 64`
`WordRowsEval::new`, the point's coordinates the evaluator's methods (each refuses a slice of
the wrong length). -/

namespace Dsig.Verifier.WordRowsCEval

open Dsig.Verifier.WordRowsC hiding zero one
open Dsig.Verifier.WordRowsSpec
open Dsig.Verifier.WiringCSound (vec u_add u_sub u_ofNat u_shr vec_length)
open Dsig.Verifier.WordRowsCSound
open Dsig.Verifier.WordRowsCWords
open Dsig.Verifier.WiringSpec (ceilLog2 le_pow_ceilLog2 sumList)
open Dsig.Compiler.UniformRowBlockSound (eqVec)
open Dsig.Piop CommRingOps LawfulCommRing
open Dsig.Verifier.WiringCWords (ite_eq_left_of ite_eq_right_of_not)

theorem getD_lt {α : Type} (l : List α) (d : α) (k : Nat) (h : k < l.length) : l.getD k d = l[k] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

set_option autoImplicit false

variable {F : Type} [LawfulCommRing F] {env : Env F}

/-! ## Coordinates -/

theorem vec_eq (x : List F) (b n : UInt64) (h : b.toNat + n.toNat < 2 ^ 64) :
    vec x b n = (x.drop b.toNat).take n.toNat ++ List.replicate (n.toNat - (x.length - b.toNat)) zero := by
  apply List.ext_getElem
  · simp [vec_length]; omega
  · intro k h1 h2
    rw [WiringCSound.vec_getElem]
    have hk : k < n.toNat := by rw [vec_length] at h1; exact h1
    have hbk : (b + UInt64.ofNat k).toNat = b.toNat + k := by
      rw [u_add (by rw [u_ofNat (by omega)]; omega), u_ofNat (by omega)]
    rw [hbk, List.getElem_append]
    split
    · rename_i hl
      simp only [List.getElem_take, List.getElem_drop, List.getD_eq_getElem?_getD]
      simp at hl
      rw [List.getElem?_eq_getElem (by omega)]; rfl
    · rename_i hl
      simp at hl
      simp only [List.getElem_replicate, List.getD_eq_getElem?_getD]
      rw [List.getElem?_eq_none (by omega)]; rfl

/-- Coordinates inside the point are a slice of it. -/
theorem vec_slice (x : List F) (b n : UInt64) (h : b.toNat + n.toNat ≤ x.length) (h64 : x.length < 2 ^ 64) :
    vec x b n = (x.drop b.toNat).take n.toNat := by
  rw [vec_eq x b n (by omega)]
  simp [show n.toNat - (x.length - b.toNat) = 0 by omega]

/-! ## The row space -/

theorem sizeSum_mem (it : Item) : ∀ l : List Item, it ∈ l → 2 ^ it.vars ≤ sizeSum l
  | [], h => absurd h (by simp)
  | a :: l, h => by
    simp only [sizeSum]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · exact Nat.le_trans (sizeSum_mem it l h) (Nat.le_add_left _ _)

/-! ## A template's rows, code by code

`WordRowsCWords.decode` reads side `s` of a template's row `t` as the entries of that row and side,
code by code (`templSideAt`). A sum over the rows weighted by row and side is then the same sum
over the entries, code by code (`templ_rows_sum`): what lets the compiled code evaluate each code's
coefficient by one pass over that code's entries. -/

section templates

open Dsig.Compiler.UniformRowBlockSound (sumTo_unique)
open Dsig.Piop.Twist (sumTo sumTo_add sumTo_congr sumTo_eq_zero)

theorem sumList_zeros {α : Type} (l : List α) : sumList (l.map fun _ => (zero : F)) = zero := by
  induction l with
  | nil => rfl
  | cons a l ih => show add zero (sumList (l.map fun _ => (zero : F))) = zero; rw [ih, zero_add]

theorem sumList_sel_cons (t s : Nat) (x : Nat × Nat × Nat × Nat) (L : List (Nat × Nat × Nat × Nat))
    (f : Nat × Nat → F) :
    sumList (((x :: L).filterMap (selAt t s)).map f) =
      add (if x.2.1 = t ∧ x.2.2.1 = s then f (x.1, x.2.2.2) else zero)
        (sumList ((L.filterMap (selAt t s)).map f)) := by
  by_cases h : x.2.1 = t ∧ x.2.2.1 = s
  · have hs : selAt t s x = some (x.1, x.2.2.2) := by unfold selAt; rw [ite_eq_left_of h]
    rw [List.filterMap_cons_some hs, ite_eq_left_of h]; rfl
  · have hs : selAt t s x = none := by unfold selAt; rw [ite_eq_right_of_not h]
    rw [List.filterMap_cons_none hs, ite_eq_right_of_not h, zero_add]

/-- **A sum over rows and sides of the terms the entries give is the sum over the entries.** -/
theorem entries_sum (rT sides : List F) (f : Nat × Nat → F) (n : Nat) :
    ∀ (L : List (Nat × Nat × Nat × Nat)), (∀ x ∈ L, x.2.1 < n ∧ x.2.2.1 < 3) →
    sumTo (fun t => mul (eqVec rT t) (sumTo (fun s => mul (sideW sides s)
        (sumList ((L.filterMap (selAt t s)).map f))) 3)) n =
      sumList (L.map fun x => mul (eqVec rT x.2.1) (mul (sideW sides x.2.2.1) (f (x.1, x.2.2.2))))
  | [], _ => by
    refine sumTo_eq_zero n fun t _ => ?_
    rw [show sumTo (fun s => mul (sideW sides s) (sumList (((([] : List (Nat × Nat × Nat × Nat)).filterMap
      (selAt t s))).map f))) 3 = zero from sumTo_eq_zero 3 fun s _ => mul_zero _, mul_zero]
  | x :: L, hL => by
    have ih := entries_sum rT sides f n L fun y hy => hL y (List.mem_cons_of_mem _ hy)
    obtain ⟨hr, hs⟩ := hL x List.mem_cons_self
    simp only [sumList_sel_cons, left_distrib]
    rw [sumTo_congr n (fun t _ => by rw [sumTo_add, left_distrib]), sumTo_add, ih, List.map_cons]
    show _ = add _ _
    congr 1
    rw [sumTo_unique _ n x.2.1 hr, sumTo_unique _ 3 x.2.2.1 hs, ite_eq_left_of (show x.2.1 = x.2.1 ∧ x.2.2.1 = x.2.2.1 from ⟨rfl, rfl⟩)]
    · intro s _ hs'
      rw [ite_eq_right_of_not (fun h => hs' h.2.symm), mul_zero]
    · intro t _ ht
      rw [sumTo_eq_zero 3 fun s _ => by rw [ite_eq_right_of_not (fun h => ht h.1.symm), mul_zero], mul_zero]

/-- The entries of a template `TemplOk` admits lie in its rows and sides. -/
theorem templOk_entries {w : UInt64 → UInt64} {nOps N a n : Nat} (h : TemplOk w nOps N a n) :
    ∀ c < N, ∀ e ∈ groupAt w a c, e.1 < n ∧ e.2.1 < 3 := by
  intro c hc e he
  simp only [groupAt, List.mem_map, List.mem_range] at he
  obtain ⟨k, hk, rfl⟩ := he
  have := (h.2.2.2.2.2 c hc).2.2 k hk
  exact ⟨this.1, this.2.1⟩

theorem templAt_length (w : UInt64 → UInt64) (a n N : Nat) : (templAt w a n N).length = n := by
  simp [templAt]

/-- **A template's rows weighted by row and side, read code by code.** -/
theorem templ_rows_sum (w : UInt64 → UInt64) (a n N : Nat)
    (hE : ∀ c < N, ∀ e ∈ groupAt w a c, e.1 < n ∧ e.2.1 < 3) (rT sides : List F) (f : Nat × Nat → F) :
    sumTo (fun t => mul (eqVec rT t) (rowSum sides ((templAt w a n N).getD t {}) f)) n =
      sumTo (fun c => sumList ((groupAt w a c).map fun e =>
        mul (eqVec rT e.1) (mul (sideW sides e.2.1) (f (c, e.2.2))))) N := by
  have hL : ∀ x ∈ templEntries w a N, x.2.1 < n ∧ x.2.2.1 < 3 := by
    intro x hx
    simp only [templEntries, List.mem_flatMap, List.mem_range, List.mem_map] at hx
    obtain ⟨c, hc, e, he, rfl⟩ := hx
    exact hE c hc e he
  have hrow : ∀ t, t < n → rowSum sides ((templAt w a n N).getD t {}) f =
      sumTo (fun s => mul (sideW sides s) (sumList (((templEntries w a N).filterMap (selAt t s)).map f))) 3 := by
    intro t ht
    rw [show (templAt w a n N).getD t {} = templRowAt w a N t by simp [templAt, ht]]
    unfold rowSum
    exact sumTo_congr 3 fun s hs => by
      rw [show (templRowAt w a N t).side s = templSideAt w a N t s by
        rcases (show s = 0 ∨ s = 1 ∨ s = 2 by omega) with rfl | rfl | rfl <;> rfl]
      rfl
  have hsum : sumTo (fun t => mul (eqVec rT t) (rowSum sides ((templAt w a n N).getD t {}) f)) n =
      sumTo (fun t => mul (eqVec rT t) (sumTo (fun s => mul (sideW sides s)
        (sumList (((templEntries w a N).filterMap (selAt t s)).map f))) 3)) n :=
    sumTo_congr n fun t ht => by rw [hrow t ht]
  rw [hsum, entries_sum rT sides f n _ hL]
  simp only [templEntries, sumList_flatMap, List.map_map, Function.comp_def]
  rw [sumList_range]

end templates

/-- An item's variables are at most the row variables. -/
theorem vars_le_rowVars (k : Nat) (it : Item) (hk : k < 1 + wd env.w 3)
    (h : itemAt (decode env.w) k = some it) : it.vars ≤ (decode env.w).rowVars := by
  have hm : it ∈ (decode env.w).plan := (List.mergeSort_perm _ _).mem_iff.mpr (by
    rw [items_eq, List.mem_filterMap, decode_blocks_length]; exact ⟨k, List.mem_range.mpr hk, h⟩)
  have h1 := sizeSum_mem it _ hm
  have h2 := le_pow_ceilLog2 (sizeSum (decode env.w).plan)
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by unfold WordSys.rowVars; omega)

end Dsig.Verifier.WordRowsCEval
