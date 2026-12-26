-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Compiler.LoopSupercompile
import Dsig.Compiler.RvsdgSlab

/-! # `Dsig.Compiler.RvsdgLoops`: structured regions and code whose last loop is driven

`RvsdgSlab.ofRegion` and `ofCode` with `Loop.compileBest` in place of `Slab.compileOpt`. A tail-controlled loop at the end of a region
is one the driver takes (`WordRvsdg.roundW`); any other region compiles as before. The circuits say the same of the source
region (`ofRegion_sat_iff`, `ofCode_sat_iff`) and never have more rows of any kind (`ofRegion_rows_le`, `ofCode_rows_le`). -/

namespace Dsig.Compiler.RvsdgLoops

open Dsig.Piop
open Dsig.Compiler.SlabCircuit Dsig.Compiler.WRegion Dsig.Compiler.WordRvsdg Dsig.Compiler.RvsdgSlab

set_option autoImplicit false
attribute [local instance high] instBEqOfDecidableEq

def ofRegion (limit : Nat) (T : List (List Word64)) (pubIn : List Nat) (r : RvsdgRegion Word64) : Option SlabCircuit :=
  (toWRegion T r).bind (Loop.compileBest limit T pubIn)

theorem ofRegion_sat_iff {limit : Nat} {T : List (List Word64)} {pubIn : List Nat} {r : RvsdgRegion Word64} {c : SlabCircuit}
    (h : ofRegion limit T pubIn r = some c) (pub : List Word64) :
    (∃ w, c.Sat pub w) ↔ ∃ ins, ins.length = r.numInputs ∧ pub = pubOf pubIn ins (evalRegion (wordEnv T) r ins []).1 := by
  obtain ⟨g, hg, hc⟩ := Option.bind_eq_some_iff.mp h
  rw [Loop.compileBest_sat_iff hc]
  exact exists_congr fun ins => statement_iff hg ins pub

theorem ofRegion_rows_le {limit : Nat} {T : List (List Word64)} {pubIn : List Nat} {r : RvsdgRegion Word64} {a c : SlabCircuit}
    (ha : RvsdgSlab.ofRegion T pubIn r = some a) (h : ofRegion limit T pubIn r = some c) :
    c.andRows.length ≤ a.andRows.length ∧ c.mulRows.length ≤ a.mulRows.length ∧ c.shoutReads.length ≤ a.shoutReads.length := by
  obtain ⟨g, hg, hc⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨g', hg', ha⟩ := Option.bind_eq_some_iff.mp ha
  rw [hg] at hg'
  cases hg'
  exact Loop.compileBest_rows_le ha hc

/-- Code on `n` variables, variable 0 first. -/
def ofCode (limit : Nat) (T : List (List Word64)) (pubIn : List Nat) (n : Nat) (c : LcnfCode Word64) : Option SlabCircuit :=
  if c.wf then ofRegion limit T pubIn (lowerLcnfToRvsdg n c) else none

theorem ofCode_sat_iff {limit : Nat} {T : List (List Word64)} {pubIn : List Nat} {n : Nat} {code : LcnfCode Word64} {c : SlabCircuit}
    (h : ofCode limit T pubIn n code = some c) (pub : List Word64) :
    (∃ w, c.Sat pub w) ↔ ∃ vars, vars.length = n ∧ pub = pubOf pubIn vars [(evalLcnf (wordEnv T) vars [] code).1] := by
  unfold ofCode at h
  rw [Option.ite_none_right_eq_some] at h
  rw [ofRegion_sat_iff h.2]
  have hn : (lowerLcnfToRvsdg n code (R := Word64)).numInputs = n := by
    unfold lowerLcnfToRvsdg lowerLcnfSubregion; rfl
  rw [hn]
  refine exists_congr fun vars => and_congr_right fun hl => ?_
  subst hl
  rw [evalLcnf_eq_evalRvsdg (wordEnv T) code vars [] 0 h.1]

/-- Compile the driven region directly. No row comparison or fallback occurs here. -/
def drivenCode (limit : Nat) (T : List (List Word64)) (pubIn : List Nat) (n : Nat)
    (code : LcnfCode Word64) : Option SlabCircuit :=
  if code.wf then
    (toWRegion T (lowerLcnfToRvsdg n code)).bind fun g =>
      Slab.compileOpt T pubIn (Loop.superAll limit g)
  else none

/-- The driven candidate implements the source even when the selector discards it. -/
theorem drivenCode_sat_iff {limit : Nat} {T : List (List Word64)} {pubIn : List Nat} {n : Nat}
    {code : LcnfCode Word64} {c : SlabCircuit} (hc : drivenCode limit T pubIn n code = some c)
    (pub : List Word64) :
    (∃ w, c.Sat pub w) ↔ ∃ vars, vars.length = n ∧ pub = pubOf pubIn vars [(evalLcnf (wordEnv T) vars [] code).1] := by
  unfold drivenCode at hc
  rw [Option.ite_none_right_eq_some] at hc
  obtain ⟨g, hg, h⟩ := Option.bind_eq_some_iff.mp hc.2
  rw [Slab.compileOpt_sat_iff h]
  refine exists_congr fun vars => ?_
  rw [Loop.superAll_statement, statement_iff hg]
  have hn : (lowerLcnfToRvsdg n code (R := Word64)).numInputs = n := by unfold lowerLcnfToRvsdg lowerLcnfSubregion; rfl
  rw [hn]
  refine and_congr_right fun hl => ?_
  subst hl
  rw [evalLcnf_eq_evalRvsdg (wordEnv T) code vars [] 0 hc.1]

def NoMoreRows (c a : SlabCircuit) : Prop :=
  c.andRows.length ≤ a.andRows.length ∧ c.mulRows.length ≤ a.mulRows.length ∧
    c.shoutReads.length ≤ a.shoutReads.length

/-- The baseline alone suffices to establish success. The comparison below is exact,
including ties. If either circuit improves on a row count, we can tell whether the
driver produced the selected circuit and, on fallback, which count grew. -/
theorem ofCode_rows_le {limit : Nat} {T : List (List Word64)} {pubIn : List Nat} {n : Nat} {code : LcnfCode Word64}
    {a : SlabCircuit} (ha : RvsdgSlab.ofCode T pubIn n code = some a) :
    ∃ c, ofCode limit T pubIn n code = some c ∧ NoMoreRows c a ∧
      match drivenCode limit T pubIn n code with
      | none => c = a
      | some d => (c = d ∧ NoMoreRows d a) ∨ (c = a ∧
          (a.andRows.length < d.andRows.length ∨ a.mulRows.length < d.mulRows.length ∨
            a.shoutReads.length < d.shoutReads.length)) := by
  unfold RvsdgSlab.ofCode at ha
  rw [Option.ite_none_right_eq_some] at ha
  obtain ⟨g, hg, h⟩ := Option.bind_eq_some_iff.mp ha.2
  simp only [ofCode, drivenCode, ha.1, ↓reduceIte, ofRegion, hg, Option.bind_some,
    Loop.compileBest, h]
  have refl : NoMoreRows a a := ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
  cases hd : Slab.compileOpt T pubIn (Loop.superAll limit g) with
  | none => exact ⟨a, rfl, refl, rfl⟩
  | some d =>
    by_cases small : NoMoreRows d a
    · exact ⟨d, ite_eq_left small, small, Or.inl ⟨rfl, small⟩⟩
    · refine ⟨a, ite_eq_right small, refl, Or.inr ⟨rfl, ?_⟩⟩
      unfold NoMoreRows at small
      omega

/-- A strict win in any coordinate rules out fallback and bounds the raw candidate. -/
theorem drivenCode_of_improvement {limit : Nat} {T : List (List Word64)} {pubIn : List Nat} {n : Nat}
    {code : LcnfCode Word64} {a c : SlabCircuit} (ha : RvsdgSlab.ofCode T pubIn n code = some a)
    (hc : ofCode limit T pubIn n code = some c) (gain : Loop.rowsOf c ≠ Loop.rowsOf a) :
    drivenCode limit T pubIn n code = some c ∧ NoMoreRows c a := by
  obtain ⟨d, hd, le, sel⟩ := ofCode_rows_le (limit := limit) ha
  rw [hc] at hd
  cases hd
  refine ⟨?_, le⟩
  split at sel
  · exact False.elim (gain (congrArg _ sel))
  · rcases sel with ⟨rfl, _⟩ | ⟨e, _⟩
    · assumption
    · exact False.elim (gain (congrArg _ e))

#assert_std_axioms ofRegion_sat_iff ofRegion_rows_le ofCode_sat_iff drivenCode_sat_iff ofCode_rows_le drivenCode_of_improvement

end Dsig.Compiler.RvsdgLoops
