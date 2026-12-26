-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Compiler.StructuredKernels
import PanZk.Zkvm.PolytopePortfolioVault

/-!
# A hidden ladder under posted sets, as a circuit

Whoever sold four neighbouring bands of one price shows that the sets posted are enough, and not how many of each it sold. The program compares each size with the sets; by
`bands_covered_iff` that is all there is to it. `bandCircuit_sat_iff`: the circuit has a witness on `[sets, 1]` exactly when there are such sizes.
`solana_squared::polytope_margin::bands` proves it.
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

theorem bandCircuit_sat_iff {c : SlabCircuit} (h : bandCircuit = some c) (sets : Word64) :
    (∃ w, c.Sat [sets, 1#64] w) ↔ ∃ q : Nat → Word64, ∀ ω, JointAttainable 4 ladder ω →
      0 ≤ ((sets.toNat * 100 : Nat) : Int) + sumGoods 4 fun m => rowAt (ladder m) (soldBands (fun m => (q m).toNat) m) (ω m) := by
  rw [show (∃ w, c.Sat [sets, 1#64] w) ↔ _ from RvsdgSlab.ofCode_sat_iff h _]
  constructor
  · rintro ⟨vars, len, e⟩
    match vars, len with
    | [s, a, b, x, d], _ =>
      simp only [RvsdgSlab.pubOf, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.cons.injEq, and_true, bandCode_eval] at e
      obtain ⟨rfl, e⟩ := e
      split at e
      · next ok =>
        refine ⟨fun m => [a, b, x, d].getD m 0#64, (bands_covered_iff _ _).1 fun m hm => ?_⟩
        match m, hm with
        | 0, _ => exact ok.1
        | 1, _ => exact ok.2.1
        | 2, _ => exact ok.2.2.1
        | 3, _ => exact ok.2.2.2
      · exact absurd e (by decide)
  · rintro ⟨q, h⟩
    have le := (bands_covered_iff _ _).2 h
    refine ⟨[sets, q 0, q 1, q 2, q 3], rfl, ?_⟩
    rw [bandCode_eval, ite_eq_left ⟨le 0 (by decide), le 1 (by decide), le 2 (by decide), le 3 (by decide)⟩]
    rfl

/-- The circuit (`SLBC`), and the order in which its words are computed (`SLRN`), which `Circuit.runOkFast` accepted. -/
def bandArtifacts : List (String × ByteArray) := StructuredKernels.artifact "bands4" 5 bandCircuit

#guard bandArtifacts.length = 2

#assert_std_axioms bandCode_eval bandCircuit_sat_iff

end PanZk.Zkvm.SolanaSquared.PolytopeVault
