-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Compiler.LcnfToRvsdg
import Dsig.Compiler.SlottedEgraph
import Dsig.Compiler.RvsdgWRegion
import Dsig.Compiler.WRegionSlab

/-! # `Dsig.Compiler.RvsdgSlab`: structured regions and code to slab circuits

Compositions of the proved steps, over 64-bit words with public tables `T`:

* `ofRegion`: `RvsdgRegion` to `WRegion` (`WordRvsdg.toWRegion`), simplified (`Opt.optimize`), to a circuit
  (`WRegion.Slab.compile`). `ofRegion_sat_iff`: a witness on `pub` exists exactly when some inputs agree with
  `pub` at the public positions and `evalRegion` gives the rest of `pub`.
* `ofCode`: the same from `LcnfCode` (`ofCode_sat_iff`).
* `ofPolicy`: a region specialized to its first inputs, then rewritten by an optimizer whose result is used only
  with an accepted certificate (`checkEqSatCert`). `ofPolicy_sat_iff` is about the source region. -/

namespace Dsig.Compiler.RvsdgSlab

open Dsig.Piop
open Dsig.Compiler.SlabCircuit Dsig.Compiler.WRegion Dsig.Compiler.WordRvsdg

set_option autoImplicit false
attribute [local instance high] instBEqOfDecidableEq

/-- The public words of a run: the inputs at `pubIn`, then `outs`. -/
def pubOf (pubIn : List Nat) (ins outs : List Word64) : List Word64 := pubIn.map (fun i => ins.getD i 0#64) ++ outs

def ofRegion (T : List (List Word64)) (pubIn : List Nat) (r : RvsdgRegion Word64) : Option SlabCircuit :=
  (toWRegion T r).bind (Slab.compileOpt T pubIn)

theorem statement_iff {T : List (List Word64)} {pubIn : List Nat} {r : RvsdgRegion Word64} {g : WRegion}
    (h : toWRegion T r = some g) (ins pub : List Word64) :
    Slab.Statement T pubIn g ins pub ↔
      ins.length = r.numInputs ∧ pub = pubOf pubIn ins (evalRegion (wordEnv T) r ins []).1 := by
  unfold Slab.Statement
  rw [toWRegion_inputs h]
  refine and_congr_right fun hl => ?_
  obtain ⟨w', _, he⟩ := toWRegion_eval h ins hl [] (w := WExecState.empty T) ⟨rfl, fun _ => rfl⟩
  rw [he]
  constructor
  · rintro ⟨outs, st, h1, h2⟩
    have := congrArg (fun o => o.map fun q : List WVal × WExecState => q.1.map WVal.asWord64) h1
    have : (evalRegion (wordEnv T) r ins []).1 = outs := by
      simpa [List.map_map, Function.comp_def, WVal.asWord64] using this
    rw [this]; exact h2
  · intro h
    exact ⟨_, w', rfl, h⟩

theorem ofRegion_sat_iff {T : List (List Word64)} {pubIn : List Nat} {r : RvsdgRegion Word64} {c : SlabCircuit}
    (h : ofRegion T pubIn r = some c) (pub : List Word64) :
    (∃ w, c.Sat pub w) ↔ ∃ ins, ins.length = r.numInputs ∧ pub = pubOf pubIn ins (evalRegion (wordEnv T) r ins []).1 := by
  obtain ⟨g, hg, hc⟩ := Option.bind_eq_some_iff.mp h
  rw [Slab.compileOpt_sat_iff hc]
  exact exists_congr fun ins => statement_iff hg ins pub

/-- The first words of a witness are inputs whose run it proves. -/
theorem ofRegion_sound {T : List (List Word64)} {pubIn : List Nat} {r : RvsdgRegion Word64} {c : SlabCircuit}
    (h : ofRegion T pubIn r = some c) {pub : List Word64} {w : Nat → BitVec 64} (hs : c.Sat pub w) :
    pub = pubOf pubIn ((List.range r.numInputs).map w)
      (evalRegion (wordEnv T) r ((List.range r.numInputs).map w) []).1 := by
  obtain ⟨g, hg, hc⟩ := Option.bind_eq_some_iff.mp h
  have := Slab.compileOpt_sound hc hs
  rw [toWRegion_inputs hg] at this
  exact ((statement_iff hg _ pub).mp this).2

theorem ofRegion_wf {T : List (List Word64)} {pubIn : List Nat} {r : RvsdgRegion Word64} {c : SlabCircuit}
    (h : ofRegion T pubIn r = some c) : c.WF := by
  obtain ⟨g, _, hc⟩ := Option.bind_eq_some_iff.mp h
  exact Slab.compileOpt_wf hc

/-- Code on `n` variables, variable 0 first. -/
def ofCode (T : List (List Word64)) (pubIn : List Nat) (n : Nat) (c : LcnfCode Word64) : Option SlabCircuit :=
  if c.wf then ofRegion T pubIn (lowerLcnfToRvsdg n c) else none

theorem ofCode_sat_iff {T : List (List Word64)} {pubIn : List Nat} {n : Nat} {code : LcnfCode Word64} {c : SlabCircuit}
    (h : ofCode T pubIn n code = some c) (pub : List Word64) :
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

/-- `r` specialized to `fixed`, with `opt`'s rewrite of it when its certificate is accepted. -/
def ofPolicy (T : List (List Word64)) (pubIn : List Nat) (r : RvsdgRegion Word64) (fixed : List Word64)
    (opt : RvsdgRegion Word64 → RvsdgRegion Word64 × EqSatCert Word64) : Option SlabCircuit :=
  ofRegion T pubIn (specializePubPolicyOnly (wordEnv T) r fixed opt)

theorem ofPolicy_sat_iff {T : List (List Word64)} {pubIn : List Nat} {r : RvsdgRegion Word64} {fixed : List Word64}
    {opt : RvsdgRegion Word64 → RvsdgRegion Word64 × EqSatCert Word64} {c : SlabCircuit}
    (h : ofPolicy T pubIn r fixed opt = some c) (pub : List Word64) :
    (∃ w, c.Sat pub w) ↔ ∃ ins, ins.length = (specializePubPolicyOnly (wordEnv T) r fixed opt).numInputs ∧
      pub = pubOf pubIn ins (evalRegion (wordEnv T) r (fixed ++ ins) []).1 := by
  rw [ofRegion_sat_iff h]
  refine exists_congr fun ins => and_congr_right fun _ => ?_
  have := specializePubPolicyOnly_eval_eq (wordEnv T) r fixed [] ins opt []
  simp only [List.nil_append, List.append_nil] at this
  rw [this]

#assert_std_axioms ofRegion_sat_iff ofRegion_sound ofRegion_wf ofCode_sat_iff ofPolicy_sat_iff

end Dsig.Compiler.RvsdgSlab
