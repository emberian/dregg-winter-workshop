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

theorem ofCode_rows_le {limit : Nat} {T : List (List Word64)} {pubIn : List Nat} {n : Nat} {code : LcnfCode Word64}
    {a c : SlabCircuit} (ha : RvsdgSlab.ofCode T pubIn n code = some a) (h : ofCode limit T pubIn n code = some c) :
    c.andRows.length ≤ a.andRows.length ∧ c.mulRows.length ≤ a.mulRows.length ∧ c.shoutReads.length ≤ a.shoutReads.length := by
  unfold RvsdgSlab.ofCode at ha
  unfold ofCode at h
  rw [Option.ite_none_right_eq_some] at ha h
  exact ofRegion_rows_le ha.2 h.2

#assert_std_axioms ofRegion_sat_iff ofRegion_rows_le ofCode_sat_iff ofCode_rows_le

end Dsig.Compiler.RvsdgLoops
