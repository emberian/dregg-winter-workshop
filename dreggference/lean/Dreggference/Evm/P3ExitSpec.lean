-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.P3ExitTape
import Dreggference.Evm.P3ExitProgram
import Dreggference.Evm.P3OrdinarySums
import Dreggference.Evm.P3OrdinaryDag
import Dreggference.Evm.P3OrdinarySpec

/-!
# The ExitP ordinary tape's shape

`P3ExitTape.exitp` is the `P3OrdinaryTape.Shape` the ExitP ordinary tape is
compiled from. This file proves the two facts about it that the compiler's
theorems take:

* `exitp_ok`: the layout of its inputs (`Shape.Ok`), by `decide`;
* `exitp_bounded`: every side is below three, every row below 2^10 and every
  word below 2^14 (`Shape.Bounded`). The rows are the 724 of
  `P3ExitGraph.ordinary` (`length_ordinary`, proved from the definition);
  the words come from `P3ExitProgram.Layout`, since row `i` of `ordinary` is
  gate `ordinaryAt + i` of `P3ExitGraph.gates` (`mem_gates`).
-/
namespace Dreggference.Evm.P3ExitTape
set_option autoImplicit false
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Compiler.SlabCircuit
open Dreggference.Evm.P3OrdinaryTape Dreggference.Evm.P3ExitGraph Dreggference.Evm.P3ExitProgram

/-- The ExitP shape meets the facts the compiler's proof reads. -/
theorem exitp_ok : exitp.Ok :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Row `i` of `ordinary k` is gate `ordinaryAt + i`. -/
theorem mem_gates (k : Nat → BitVec 64) {i : Nat} (hi : i < (ordinary k).length) :
    (ordinaryAt + i, (ordinary k)[i]) ∈ gates k := by
  have h := List.getElem_mem (l := (ordinary k).zipIdx) (n := i) (by simpa using hi)
  rw [List.getElem_zipIdx] at h
  refine List.mem_append_right _ (List.mem_map.2 ⟨_, h, ?_⟩)
  simp

theorem length_rows : rows.length = 724 := length_ordinary _

/-- The three sides of a row that fits the table read words below 2^14. -/
theorem side_lt {r : SlabAndRow} (h : RowFits r) {side : Nat} (hs : side < (sides r).length) :
    ∀ x ∈ ((sides r)[side]'hs).terms, x.1 < 16384 := by
  match side, hs with
  | 0, _ => exact h.1
  | 1, _ => exact h.2.1
  | 2, _ => exact h.2.2

/-- **The ExitP shape's sides, rows and words fit its tables**, by
`P3ExitProgram.Layout`, which `P3ExitGraph.fits` evaluates on every build. -/
theorem exitp_bounded (lay : Layout) : exitp.Bounded := by
  refine ⟨fun e he => ?_, fun e he => ?_⟩
  · change e ∈ termEntries at he
    unfold termEntries at he
    obtain ⟨⟨row, i⟩, hri, he⟩ := List.mem_flatMap.1 he
    obtain ⟨⟨l, side⟩, hls, he⟩ := List.mem_flatMap.1 he
    obtain ⟨⟨w, op⟩, hw, rfl⟩ := List.mem_map.1 he
    obtain ⟨hi, hrow⟩ := List.mem_zipIdx' hri
    obtain ⟨hs, hl'⟩ := List.mem_zipIdx' hls
    rw [hl'] at hw
    have hl : (sides row).length = 3 := rfl
    have fit : RowFits row := hrow ▸ (lay.fits (mem_gates _ hi)).2
    refine ⟨show side < 3 by omega, ?_, side_lt fit hs _ hw⟩
    show i < 1024
    have := length_rows
    omega
  · change e ∈ litEntries at he
    unfold litEntries at he
    obtain ⟨⟨row, i⟩, hri, he⟩ := List.mem_flatMap.1 he
    obtain ⟨⟨l, side⟩, hls, he⟩ := List.mem_filterMap.1 he
    obtain ⟨hi, -⟩ := List.mem_zipIdx' hri
    obtain ⟨hs, -⟩ := List.mem_zipIdx' hls
    have hl : (sides row).length = 3 := rfl
    have := length_rows
    by_cases z : l.constWord = 0#64
    · simp [z] at he
    · simp only [z, ite_false, Option.some.injEq] at he
      subst he
      exact ⟨by omega, show i < 1024 by omega⟩

/-! ## Gates by index -/

/-- A lane of a Keccak state below the output of any port sits in a cell of
at most 479, below the ordinary gates. -/
theorem lane_lt {p r j : Nat} (hp : p < 24) (hr : r < roundsOf p) (hj : j < 25) :
    lane p r j < ordinaryAt := by
  have h1 : r < 24 := by unfold roundsOf at hr; split at hr <;> omega
  have h2 : 18 ≤ p → p < 22 → r < 12 := by
    intro a b
    unfold roundsOf short at hr
    simpa [a, b] using hr
  have h3 : r ≠ roundsOf p := Nat.ne_of_lt hr
  show lane p r j < 15360
  unfold lane state sparse
  by_cases a : p < 16
  · simp only [show p < 22 by omega, a, h1, ite_true]
    omega
  by_cases b : p < 22
  · simp only [b, a, h3, ite_true, ite_false]
    split <;> split <;> omega
  · simp only [b, ite_false, show r ≠ 24 by omega]
    omega

/-- Every Keccak round gate sits below the ordinary gates. -/
theorem roundGates_lt : ∀ g ∈ roundGates, g.1 < ordinaryAt := by
  intro g hg
  obtain ⟨x, hx, hg⟩ := List.mem_flatMap.1 hg
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hg
  obtain ⟨p, hp, hx⟩ := List.mem_flatMap.1 hx
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
  have hp : p < 24 := by
    simp only [List.mem_append, List.mem_cons, List.mem_range, List.not_mem_nil, or_false] at hp
    omega
  exact lane_lt hp (List.mem_range.1 hr) (List.mem_range.1 hj)

theorem find_zipIdx {α : Type} : ∀ (l : List α) (n i : Nat),
    (l.zipIdx n).find? (fun r => r.2 == n + i) = l[i]?.map fun x => (x, n + i)
  | [], _, _ => rfl
  | x :: xs, n, 0 => by simp [List.zipIdx_cons]
  | x :: xs, n, i + 1 => by
    have ih := find_zipIdx xs (n + 1) i
    rw [show n + 1 + i = n + (i + 1) by omega] at ih
    rw [List.zipIdx_cons, List.find?_cons, show (n == n + (i + 1)) = false by simp, ih]
    rfl

/-- **Gate `ordinaryAt + i` of the ExitP graph is row `i` of `ordinary`**, and
`zeroRow` past its 724 rows. -/
theorem rowAt_ordinary (k : Nat → BitVec 64) (i : Nat) :
    rowAt k (ordinaryAt + i) = (ordinary k).getD i zeroRow := by
  unfold rowAt gates
  rw [List.find?_append, List.find?_eq_none.2 (fun g hg => by
      have := roundGates_lt g hg
      simp only [beq_iff_eq]
      omega),
    Option.none_or, List.find?_map]
  have e : ((fun x : Nat × SlabAndRow => x.1 == ordinaryAt + i) ∘
      fun r : SlabAndRow × Nat => (ordinaryAt + r.2, r.1)) = fun r => r.2 == 0 + i := by
    funext r
    show (ordinaryAt + r.2 == ordinaryAt + i) = (r.2 == 0 + i)
    rw [Nat.zero_add, Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    omega
  rw [e, find_zipIdx, List.getD_eq_getElem?_getD]
  cases (ordinary k)[i]? <;> rfl

/-! ## The rows of the zero statement and the projection slots -/

theorem length_projSlots : projSlots.length = 724 := by
  simp only [projSlots, List.length_append, List.length_map, List.length_flatMap, length_levelRows,
    length_absorbSlots, length_outSlots]
  rfl

theorem outSlots_lt : outSlots.all (fun o => o.all (· < 20)) = true := by decide

/-- Every projection a row carries is one of the twenty. -/
theorem slot_lt {s : Nat} (h : some s ∈ projSlots) : s < 20 := by
  simp only [projSlots, absorbSlots, noteSlot, scopeSlot, List.mem_append, List.mem_map,
    List.mem_range] at h
  rcases h with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h
  all_goals first
    | (obtain ⟨_, _, h⟩ := h; cases h)
    | (obtain ⟨j, hj, h⟩ := h
       split at h
       · cases h; omega
       · cases h)
    | (have := List.all_eq_true.1 outSlots_lt _ h
       simpa using this)

/-- Row `i` of `ordinary k` is row `i` of the zero statement with its slot's
projection on the c side. -/
theorem row_proj (k : Nat → BitVec 64) (i : Nat) :
    (ordinary k).getD i zeroRow = withProj k (rows.getD i zeroRow) (projSlots.getD i none) := by
  rw [ordinary_proj k]
  show (List.zipWith (withProj k) rows projSlots).getD i zeroRow = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_zipWith, List.getD_eq_getElem?_getD,
    List.getD_eq_getElem?_getD]
  by_cases hi : i < 724
  · rw [List.getElem?_eq_getElem (by rw [length_rows]; exact hi),
      List.getElem?_eq_getElem (by rw [length_projSlots]; exact hi)]
    rfl
  · rw [List.getElem?_eq_none (by rw [length_rows]; omega),
      List.getElem?_eq_none (by rw [length_projSlots]; omega)]
    rfl

/-- The zero statement's rows carry zero where a projection goes. -/
theorem rows_c_zero {i s : Nat} (h : projSlots.getD i none = some s) :
    (rows.getD i zeroRow).c.constWord = 0#64 := by
  have e := row_proj (fun _ => 0#64) i
  rw [h] at e
  exact congrArg (fun r => r.c.constWord) e

theorem rowEntries_withProj (k : Nat → BitVec 64) (r : SlabAndRow) (s : Option Nat) (i : Nat) :
    rowEntries (withProj k r s) i = rowEntries r i := by
  cases s <;> rfl

section Ring
variable {R : Type} [LawfulIntegralDomain R]

theorem filterMap_total {α β : Type} (f : α → Option β) (F : β → R) :
    ∀ l : List α, total ((l.filterMap f).map F) = total ((l.flatMap fun x => (f x).toList).map F)
  | [] => rfl
  | x :: xs => by
    rw [List.filterMap_cons, List.flatMap_cons, List.map_append, total_append, ← filterMap_total f F xs]
    cases f x with
    | none => exact (zero_add _).symm
    | some b =>
      show add (F b) _ = add (add (F b) zero) _
      rw [add_zero]
      rfl

/-- `termEntries` row by row. -/
theorem termEntries_rows (E : Nat × SlabShiftOp × Nat × Nat → R) :
    total (termEntries.map E) = sumTo (fun i => total ((rowEntries (rows.getD i zeroRow) i).map E)) 724 := by
  unfold termEntries
  rw [total_zipIdx zeroRow, length_rows]
  apply sumTo_congr
  intro i _
  rw [Nat.zero_add]
  generalize rows.getD i zeroRow = r
  rfl

/-- `litEntries` row by row. -/
theorem litEntries_rows (inp : Nat → R) :
    total (litEntries.map (constVal exitp inp)) =
      sumTo (fun i => rowConst exitp inp i (rows.getD i zeroRow)) 724 := by
  unfold litEntries
  rw [total_zipIdx zeroRow, length_rows]
  apply sumTo_congr
  intro i _
  rw [Nat.zero_add]
  generalize rows.getD i zeroRow = r
  show total (([(r.a, 0), (r.b, 1), (r.c, 2)].filterMap fun (l, side) =>
      if l.constWord = 0#64 then none else some (side, l.constWord, i)).map (constVal exitp inp)) = _
  rw [total_constFilter]
  show add _ (add _ (add _ zero)) = _
  rw [add_zero]
  rfl

/-- `projEntries` row by row. -/
theorem projEntries_rows (F : Nat × Nat × Nat → R) :
    total (projEntries.map F) = sumTo (fun i => (projSlots.getD i none).elim zero fun s => F (2, s, i)) 724 := by
  unfold projEntries
  rw [filterMap_total, total_zipIdx none, length_projSlots]
  apply sumTo_congr
  intro i _
  rw [Nat.zero_add]
  generalize projSlots.getD i none = s
  cases s with
  | none => rfl
  | some s => exact add_zero _

theorem projEntries_bounds : ∀ e ∈ projEntries, e.1 = 2 ∧ e.2.1 < 20 ∧ e.2.2 < 724 := by
  intro e he
  unfold projEntries at he
  obtain ⟨⟨s, i⟩, hsi, he⟩ := List.mem_filterMap.1 he
  obtain ⟨hi, hs⟩ := List.mem_zipIdx' hsi
  cases s with
  | none => cases he
  | some s =>
    simp only [Option.map_some, Option.some.injEq] at he
    subst he
    refine ⟨rfl, slot_lt (by rw [hs]; exact List.getElem_mem hi), by rwa [length_projSlots] at hi⟩

/-! ## The projection constants -/

/-- **The projection part of the constant**: `projForm` is the sum over the
projection entries of the side's power of `gamma`, the row's weight and the
input that holds the projection. -/
theorem projForm_eval (two : ∀ x : R, add x x = zero) (inp : Nat → R) :
    projForm.eval (tableVal exitp inp) =
      total (projEntries.map fun e =>
        mul (P3OrdinaryTape.gPow exitp inp e.1) (mul (tab (rV exitp inp) e.2.2) (inp (projAt + e.2.1)))) := by
  have hkey : ∀ key ∈ projKeys, key.2 < 20 := by
    intro key hk
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 (List.mem_eraseDups.1 hk)
    exact (projEntries_bounds e he).2.1
  have hside : ∀ side : Nat,
      (Form.sum ((projKeys.filter (·.1 = side)).map fun key =>
        Form.mul (rowsForm ((projEntries.filter fun e => (e.1, e.2.1) = key).map (·.2.2)))
          (P3OrdinaryTape.inp (projAt + key.2)))).eval (tableVal exitp inp) =
        sideSum projEntries (fun e => (e.1, e.2.1))
          (fun e => mul (tab (rV exitp inp) e.2.2) (inp (projAt + e.2.1))) side := by
    intro side
    rw [eval_sum, List.map_map, sideSum, projKeys]
    apply total_map_congr
    intro key hk
    have h20 := hkey key (List.mem_filter.1 hk).1
    rw [Function.comp_apply, eval_mul_form, rowsForm_eval two exitp_ok inp _ (fun i hi => by
        obtain ⟨e, he, rfl⟩ := List.mem_map.1 hi
        have := (projEntries_bounds e (List.mem_filter.1 he).1).2.2
        show e.2.2 < 1024
        omega),
      show (P3OrdinaryTape.inp (projAt + key.2)).eval (tableVal exitp inp) = inp (projAt + key.2) from
        tableVal_input exitp_ok inp (show projAt + key.2 < 63 by unfold projAt; omega),
      List.map_map, ← total_map_mul_right]
    apply total_map_congr
    intro e he
    rw [← of_decide_eq_true (List.mem_filter.1 he).2]
    rfl
  have hr := horner_regroup (S := exitp) inp projEntries (fun e => (e.1, e.2.1))
    (fun e => mul (tab (rV exitp inp) e.2.2) (inp (projAt + e.2.1)))
    (fun e he => by rw [(projEntries_bounds e he).1]; decide)
  simp only [projForm, eval_add_form, eval_mul_form]
  rw [hside 0, hside 1, hside 2,
    show (P3OrdinaryTape.inp gammaIn).eval (tableVal exitp inp) = inp exitp.gammaNode from
      eval_gamma exitp_ok inp, hr]

end Ring

end Dreggference.Evm.P3ExitTape

open Dreggference.Evm.P3ExitTape in
#assert_std_axioms exitp_ok exitp_bounded mem_gates rowAt_ordinary row_proj projForm_eval
