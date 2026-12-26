-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SovereignMind

/-!
# A brain that pays for two lots at one price

A letter for it is a `5` and then the sizes of two lots and their price, `a b p`. The brain pays its sender `a * p + b * p`. That takes two products for each letter, and one is enough: whoever finds
the circuit with one is paid by the agent itself (`PanZk.ZkLean.AutonomousBountyLoop`). The brain does not know the agent's terms: they bound what it spends (`reserve_never_touched`).
-/

namespace PanZk.Zkvm.SolanaSquared.Sovereign

open Dsig.Compiler Dsig.Compiler.WRegion Dsig.Compiler.WordRvsdg Dsig.Compiler.SlabCircuit

set_option autoImplicit false

namespace Quote

open Net (B P add and cmp k letterAt node)

/-- One letter after another: whether it is a quote, for whom, and the lamports. The memory counts the letters that it read. -/
@[irreducible] def body : B (List P) := do
  let mut acts := []
  for i in List.range Brain.letters do
    let quote ← and (← cmp .ult (k i) (.input 23)) (← cmp .eq (letterAt i 9) (k 5))
    let first ← node (.simple (.mul (letterAt i 10) (letterAt i 12)))
    let second ← node (.simple (.mul (letterAt i 11) (letterAt i 12)))
    acts := acts ++ quote :: (List.range 7).map (letterAt i) ++ [← add first second, k 0]
  return [k 1, ← add (.input 15) (.input 23)] ++ List.replicate 7 (k 0) ++ acts

def region : RvsdgRegion Word64 := .mk inCount none (body.run #[]).2.toList (body.run #[]).1 none

theorem region_inputs : region.numInputs = inCount := rfl

/-- The circuit that a keeper proves. -/
def circuit : Option SlabCircuit := RvsdgSlab.ofRegion [] (List.range region.numInputs) region

end Quote

/-- It is a brain, with one thought on a prompt. -/
theorem quote_thinks {M : Type} {H : Host M} {d : Digest} {c : SlabCircuit} (made : Quote.circuit = some c) {p : Prompt M} {seed : Digest} {xs : List (Option Shown)}
    (sound : ∀ x, some x ∈ xs → H.verify d p seed x = true → ∃ i v, inWords p seed = some i ∧ c.Sat (i ++ x.words) v) : H.Thinks d (regionThinks [] Quote.region) p seed xs :=
  circuit_thinks Quote.region_inputs made sound

#assert_std_axioms quote_thinks

end PanZk.Zkvm.SolanaSquared.Sovereign
