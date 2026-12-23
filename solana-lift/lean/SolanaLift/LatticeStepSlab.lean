-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.LatticeStep
import PanZk.Zkvm.WordSlab

/-!
# The bytes of the lattice step

The lattice terms add with one row a word (`LatticePack.laneRow`), which reads masked shifts. A `WPRG` file
has two bytes for a shift and no place for a mask (`ShiftOp.InWprg`), so `latticeStep` is written in the slab
form, whose `SLBC` bytes carry one: `solana-lift-emit` writes `latticeSlab` as
`spl_token_transfer_lattice.slbc`. Its public words are the state before, the published words and the state after.
-/

namespace SolanaLift.Transfer
open PanZk.Zkvm.WordCompile PanZk.Zkvm.CycleSound PanZk.Zkvm.WordSlab Dsig.Compiler.SlabCircuit

set_option autoImplicit false

/-- `latticeStep` in the slab form, its ports public. -/
def latticeSlab : Option SlabCircuit := toSlab? latticeStep (portWords latticePorts [])

/-- The emitted circuit holds on `s ++ x ++ t` exactly when `s, x, t` is a step of the registered relation, of which
`lattice_relation` says what it does. Who discharges `h`: the emitter, which writes the circuit `latticeSlab` gives. -/
theorem latticeSlab_relation {c : SlabCircuit} (h : latticeSlab = some c) {s x t : List Word}
    (hs : s.length = 318) (hx : x.length = 6) (ht : t.length = 318) :
    Relation latticeStep latticePorts s x t ↔ ∃ w, c.Sat (s ++ x ++ t) w := by
  have ports (w : Nat → Word) := map_ports_eq (p := latticePorts) (extra := []) (w := w) (vals := [])
    (s := s) (x := x) (t := t) (by simpa [latticePorts] using hs) (by simpa [latticePorts] using hx)
    (by simpa [latticePorts] using ht)
  simp only [List.append_nil, List.map_nil, and_true] at ports
  have fixed : latticePorts.fixed = [] := rfl
  constructor
  · rintro ⟨w, hc, -, h1, h2, h3⟩
    exact ⟨w, (toSlab?_sat h _ w).2 ⟨hc, by simp, (ports w).2 ⟨h1, h2, h3⟩⟩⟩
  · rintro ⟨w, hw⟩
    obtain ⟨hc, -, hv⟩ := (toSlab?_sat h _ w).1 hw
    obtain ⟨h1, h2, h3⟩ := (ports w).1 hv
    exact ⟨w, hc, by simp [fixed], h1, h2, h3⟩

#assert_std_axioms latticeSlab_relation

end SolanaLift.Transfer
