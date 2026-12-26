-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Compiler.StructuredKernels
import PanZk.Zkvm.PolytopePortfolioVault

/-!
# A hidden ladder under posted sets, as a circuit

The program compares each hidden sale size with the posted sets. `bandCircuit_sat_iff` ties
these comparisons to a registered position through an opening of the same witness. The
`solana_squared::polytope_margin::bands` circuit supplies the comparison part.
-/

namespace PanZk.Zkvm.SolanaSquared.PolytopeVault

open Dsig.Compiler Dsig.Compiler.WRegion Dsig.Compiler.WordRvsdg Dsig.Compiler.SlabCircuit
open PanZk.Bushel.UnimodularClearing (sumGoods)
open PanZk.Zkvm.SolanaSquared.PartitionMarket

set_option autoImplicit false

def le_ (a b : Nat) : LcnfLetVal Word64 := .prim (WordPrim.cmp .ule).code [.bvar a, .bvar b]
def and_ (a b : Nat) : LcnfLetVal Word64 := .prim (WordPrim.bin .and).code [.bvar a, .bvar b]

/-- On the sets and the four sizes, in this order: `1` when no size is over the sets, and else `0`. Each binding is variable 0 of what follows. -/
def bandCode : LcnfCode Word64 :=
  .letValue (le_ 1 0) <| .letValue (le_ 3 1) <| .letValue (and_ 0 1) <| .letValue (le_ 6 3) <| .letValue (and_ 0 1) <| .letValue (le_ 9 5) <| .letValue (and_ 0 1) <|
    .ret (.bvar 0)

theorem bandCode_eval (sets a b c d : Word64) :
    (evalLcnf (wordEnv []) [sets, a, b, c, d] [] bandCode).1 = if a.toNat ≤ sets.toNat ∧ b.toNat ≤ sets.toNat ∧ c.toNat ≤ sets.toNat ∧ d.toNat ≤ sets.toNat then 1#64 else 0#64 := by
  have and' : ∀ p q : Prop, [Decidable p] → [Decidable q] → ((if p then 1#64 else 0#64) &&& (if q then 1#64 else 0#64)) = if q ∧ p then 1#64 else 0#64 := fun p q _ _ => by
    by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]
  simp only [bandCode, le_, and_, evalLcnf, evalLcnfLet, evalLcnfArg, wordEnv, WordPrim.ofCode?_code, Option.map_some, Option.getD_some, List.map_cons, List.map_nil,
    WordPrim.eval, WBinOp.eval, WCmpOp.eval, List.getElem?_cons_zero, List.getElem?_cons_succ, BitVec.ule, decide_eq_true_eq, and', and_assoc]

/-- The sets are public, and the sizes hidden. -/
def bandCircuit : Option SlabCircuit := RvsdgSlab.ofCode [] [0] 5 bandCode

/-- The opening and the margin calculation share the very same witness. The registered
commitment covers positions 1 through 4, in ladder order. A caller must verify the opening
alongside the slab statement. The two public words alone do not identify a sale. -/
def BandSat {α : Type} (c : SlabCircuit) (sets : Word64) (commit : List Word64 → α) (position : α) : Prop :=
  ∃ w, c.Sat [sets, 1#64] w ∧ commit [w 1, w 2, w 3, w 4] = position

/-- Fix a sale and a binding opening of its commitment. A proof with that opening exists
exactly when those four quantities are covered, including at the failure outcomes. -/
theorem bandCircuit_sat_iff {c : SlabCircuit} (h : bandCircuit = some c) (sets : Word64)
    {α : Type} (commit : List Word64 → α) (position : α) (q : Nat → Word64)
    (registered : commit [q 0, q 1, q 2, q 3] = position)
    (binding : ∀ a b x d, commit [a, b, x, d] = position → [a, b, x, d] = [q 0, q 1, q 2, q 3]) :
    BandSat c sets commit position ↔ ∀ ω, JointAttainable 4 ladder ω →
      0 ≤ ((sets.toNat * 100 : Nat) : Int) + sumGoods 4 fun m => rowAt (ladder m) (soldBands (fun m => (q m).toNat) m) (ω m) := by
  unfold bandCircuit RvsdgSlab.ofCode at h
  rw [Option.ite_none_right_eq_some] at h
  have hn : (lowerLcnfToRvsdg 5 bandCode).numInputs = 5 := by
    unfold lowerLcnfToRvsdg lowerLcnfSubregion
    rfl
  have five (w : Nat → Word64) : (List.range 5).map w = [w 0, w 1, w 2, w 3, w 4] := by
    rw [show List.range 5 = [0, 1, 2, 3, 4] by decide]
    rfl
  have eval (s a b x d : Word64) :
      RvsdgSlab.pubOf [0] [s, a, b, x, d]
        (evalRegion (wordEnv []) (lowerLcnfToRvsdg 5 bandCode) [s, a, b, x, d] []).1 =
      [s, if a.toNat ≤ s.toNat ∧ b.toNat ≤ s.toNat ∧ x.toNat ≤ s.toNat ∧ d.toNat ≤ s.toNat then 1#64 else 0#64] := by
    have e := evalLcnf_eq_evalRvsdg (wordEnv []) bandCode [s, a, b, x, d] [] 0 h.1
    change evalRegion _ (lowerLcnfToRvsdg 5 bandCode) _ _ = _ at e
    rw [e]
    simp only [bandCode_eval]
    rfl
  rw [← bands_covered_iff]
  constructor
  · rintro ⟨w, sat, opened⟩ m hm
    have eq := RvsdgSlab.ofRegion_sound h.2 sat
    rw [hn, five] at eq
    have bind := binding _ _ _ _ opened
    simp only [List.cons.injEq, and_true] at bind
    rw [eval, bind.1, bind.2.1, bind.2.2.1, bind.2.2.2] at eq
    simp only [List.cons.injEq, and_true] at eq
    rw [← eq.1] at eq
    split at eq
    · next ok =>
      match m, hm with
      | 0, _ => exact ok.1
      | 1, _ => exact ok.2.1
      | 2, _ => exact ok.2.2.1
      | 3, _ => exact ok.2.2.2
    · exact absurd eq.2 (by decide)
  · intro le
    obtain ⟨g, hg, hc⟩ := Option.bind_eq_some_iff.mp h.2
    have st : Slab.Statement [] [0] g [sets, q 0, q 1, q 2, q 3] [sets, 1#64] := by
      refine (RvsdgSlab.statement_iff hg _ _).2 ⟨hn.symm, ?_⟩
      rw [eval, ite_eq_left ⟨le 0 (by decide), le 1 (by decide), le 2 (by decide), le 3 (by decide)⟩]
    obtain ⟨w, inputs, sat⟩ := Slab.compileOpt_complete hc st
    rw [toWRegion_inputs hg, hn, five] at inputs
    exact ⟨w, sat, (congrArg commit (List.cons.inj inputs).2).trans registered⟩

/-- Four unit sales have a witness under one set. -/
theorem bandCircuit_admits_unit {c : SlabCircuit} (h : bandCircuit = some c) : ∃ w, c.Sat [1#64, 1#64] w := by
  obtain ⟨w, sat, _⟩ := (bandCircuit_sat_iff h 1#64 id [1#64, 1#64, 1#64, 1#64] (fun _ => 1#64)
    rfl (fun _ _ _ _ e => e)).2 ((bands_covered_iff _ _).1 fun _ _ => Nat.le_refl _)
  exact ⟨w, sat⟩

/-- Changing one of the four sales to two defeats the same one-set proof. -/
#tooth tooth_underposted_band : ∀ {c : SlabCircuit}, bandCircuit = some c →
    ¬ BandSat c 1#64 id [1#64, 1#64, 2#64, 1#64] := by
  intro c h sat
  have covered := (bandCircuit_sat_iff h 1#64 id _ (fun m => if m = 2 then 2#64 else 1#64)
    rfl (fun _ _ _ _ e => e)).1 sat
  exact absurd ((bands_covered_iff _ _).2 covered 2 (by decide)) (by decide)

/-- The circuit (`SLBC`), and the order in which its words are computed (`SLRN`), which `Circuit.runOkFast` accepted. -/
def bandArtifacts : List (String × ByteArray) := StructuredKernels.artifact "bands4" 5 bandCircuit

#guard bandArtifacts.length = 2

#assert_std_axioms bandCode_eval bandCircuit_sat_iff bandCircuit_admits_unit tooth_underposted_band

end PanZk.Zkvm.SolanaSquared.PolytopeVault
