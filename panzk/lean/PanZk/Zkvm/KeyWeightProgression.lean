import Dsig.Compiler.SlabKey
import PanZk.Zkvm.KeyWeightFast
import PanZk.Zkvm.KeyWeightSums

/-! # Strided routing at the widths actually read by KeyWeight

`monoEqAp` and `strided` are sums with multiplicity. For use as a router, check
the pair of basis indices before evaluation. In equality mode the coefficient
of each visited cell is then one, even in characteristic two. In monomial
mode different index pairs can still contribute to the same Boolean query.
-/

namespace PanZk.Zkvm.KeyWeightProgression

open Dsig.Compiler.SlabKey (Progression)
open PanZk.Zkvm.KeyWeight
open PanZk.Zkvm.LineFold (E)

set_option autoImplicit false

/-- The list is a specification. The admission decision only computes periods. -/
def cells (p : Progression) : List (Nat × Nat) := (List.range p.count).map p.cell

theorem check_iff_nodup (p : Progression) : p.check = true ↔ (cells p).Nodup := by
  rw [p.check_iff, List.nodup_iff_eq_of_getElem_eq]
  simp only [cells, List.length_map, List.length_range, List.getElem_map, List.getElem_range]
  exact ⟨fun h i j hi hj => h i hi j hj, fun h i hi j hj => h i j hi hj⟩

/-- Coefficient of a pair of indices before evaluating the two bases. -/
def incidence (p : Progression) (xy : Nat × Nat) : E :=
  sumMap (cells p) fun c => if c = xy then 1 else 0

theorem incidence_eq (p : Progression) (h : p.check = true) (xy : Nat × Nat) :
    incidence p xy = if xy ∈ cells p then 1 else 0 := by
  unfold incidence
  split
  · rename_i hit
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hit
    have hi' := List.mem_range.mp hi
    rw [cells, KeyWeightSums.sumMap_map]
    refine Eq.trans ?_ (KeyWeightSums.sumMap_range_ite' p.count i (fun _ => (1 : E)) hi')
    apply KeyWeightSums.sumMap_congr
    intro j hj
    have e : p.cell j = p.cell i ↔ j = i :=
      ⟨p.check_iff.mp h j (List.mem_range.mp hj) i hi', congrArg p.cell⟩
    simp only [e]
  · rename_i miss
    refine Eq.trans ?_ (KeyWeightSums.sumMap_zero (cells p))
    apply KeyWeightSums.sumMap_congr
    intro c hc
    have ne : c ≠ xy := fun he => miss (he ▸ hc)
    exact ite_eq_right ne

private theorem mono_mod (z : List E) (w i : Nat) : mono z w i = mono z w (i % 2 ^ w) := by
  induction w generalizing z i with
  | zero => rfl
  | succ w ih =>
    rw [KeyWeightFast.mono_step, KeyWeightFast.mono_step, Nat.pow_succ',
      Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self, ← ih]

/-- Both coordinates of the carry evaluator read precisely the truncated indices.
The left width is explicit and the right width is the length of the point. -/
theorem monoEqAp_cells (p : Progression) (z rho : List E) (hr : p.colBits = rho.length) :
    monoEqAp z p.rowBits rho p.off p.s1 p.base p.s2 p.count =
      sumMap (cells p) (fun xy => mono z p.rowBits xy.1 * eqIdx rho xy.2) := by
  rw [KeyWeightFast.monoEqAp_eq_sum, cells, KeyWeightSums.sumMap_map]
  apply KeyWeightSums.sumMap_congr
  intro i _
  simp only [Progression.cell, hr]
  rw [← mono_mod, ← KeyWeightSums.eqIdx_mod]

/-- Check the declared column width against the actual point before using the fast path. -/
def checkedMonoEqAp (p : Progression) (z rho : List E) : Option E :=
  if p.colBits = rho.length ∧ p.check = true then
    some (monoEqAp z p.rowBits rho p.off p.s1 p.base p.s2 p.count)
  else none

theorem checkedMonoEqAp_iff (p : Progression) (z rho : List E) (v : E) :
    checkedMonoEqAp p z rho = some v ↔ p.colBits = rho.length ∧ (cells p).Nodup ∧
      sumMap (cells p) (fun xy => mono z p.rowBits xy.1 * eqIdx rho xy.2) = v := by
  rw [← check_iff_nodup, checkedMonoEqAp]
  by_cases hr : p.colBits = rho.length
  · simp [hr, monoEqAp_cells p z rho hr]
  · simp [hr]

/-- The existing lane bound in `strided_eq` suffices for injectivity. The word
bounds are still needed to identify the carry kernel with the unrolled sum. -/
theorem strided_cells (tau rho : List E) (base stride count : Nat) (hs : stride ≤ rho.length)
    (hc : count ≤ 2 ^ tau.length) (hw : base / 2 ^ stride + count ≤ 2 ^ (rho.length - stride)) :
    let p := Progression.mk tau.length rho.length 0 base count 1 (2 ^ stride)
    p.check = true ∧ strided tau rho base stride count =
      sumMap (cells p) (fun xy => eqIdx tau xy.1 * eqIdx rho xy.2) := by
  dsimp only
  constructor
  · apply (Progression.check_iff _).mpr
    intro i hi j hj eq
    have e := congrArg Prod.fst eq
    simpa only [Progression.cell, Nat.mul_one, Nat.zero_add,
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hi hc), Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hj hc)] using e
  · rw [KeyWeightSums.strided_eq _ _ _ _ _ hs hc hw, cells, KeyWeightSums.sumMap_map]
    apply KeyWeightSums.sumMap_congr
    intro i _
    simp only [Progression.cell, Nat.mul_one, Nat.zero_add]
    rw [← KeyWeightSums.eqIdx_mod, ← KeyWeightSums.eqIdx_mod]

/-- The two-bit root fixture has three different cells even though both offsets wrap. -/
theorem root_cells (z : List E) (x y : E) :
    checkedMonoEqAp ⟨2, 2, 7, 2, 3, 3, 5⟩ z [x, y] =
      some (monoEqAp z 2 [x, y] 7 3 2 5 3) ∧
    incidence ⟨2, 2, 7, 2, 3, 3, 5⟩ (1, 0) = 1 := by
  constructor
  · rfl
  · rw [incidence_eq _ Progression.root_example]
    exact ite_eq_left (by decide)

theorem strided_example (x y u v : E) :
    strided [x] [y, u, v] 1 1 2 =
      sumMap [(0, 1), (1, 3)] (fun xy => eqIdx [x] xy.1 * eqIdx [y, u, v] xy.2) :=
  (strided_cells [x] [y, u, v] 1 1 2 (by simp) (by simp) (by simp)).2

/-- Nonzero strides, both equal to the address modulus. Two hits at the same
cell cancel in BinExt320, regardless of the evaluation point. -/
#tooth wrap_cancels : ∀ (z : List E) (x y : E),
    let p := Progression.mk 2 2 7 2 2 4 4
    checkedMonoEqAp p z [x, y] = none ∧ incidence p (3, 2) = 0 ∧
      monoEqAp z 2 [x, y] 7 4 2 4 2 = 0 := by
  intro z x y p
  have reject : p.check = false := by unfold p; decide
  have duplicate : cells p = [(3, 2), (3, 2)] := by unfold p; decide
  refine ⟨?_, ?_, ?_⟩
  · simp [checkedMonoEqAp, reject]
  · rw [incidence, duplicate]
    simp only [KeyWeightSums.sumMap_cons, KeyWeightSums.sumMap_nil, ↓reduceIte]
    grind
  · change monoEqAp z p.rowBits [x, y] p.off p.s1 p.base p.s2 p.count = 0
    rw [monoEqAp_cells p z [x, y] rfl, duplicate]
    simp only [KeyWeightSums.sumMap_cons, KeyWeightSums.sumMap_nil]
    grind

#assert_std_axioms check_iff_nodup incidence_eq monoEqAp_cells checkedMonoEqAp_iff
  strided_cells root_cells strided_example wrap_cancels

end PanZk.Zkvm.KeyWeightProgression
