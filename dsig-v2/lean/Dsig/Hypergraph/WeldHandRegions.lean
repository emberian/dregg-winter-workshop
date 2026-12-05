import Dsig.Hypergraph.WeldRegion

/-! # `Dsig.Hypergraph.WeldHandRegions`: the weld's hand-written test regions

Regions the weld's tests lower that no Pancake program gives: division and remainder by a wire
and by constants (and a constant divisor at the width limit), a `Gamma` merging arms of different widths, and `Box` nodes (a field netlist,
and a table lookup on an `Index` input, also returning that input). They are written here, in
the form `Region.term` renders (`WeldEmit.lean`), so the Rust test reads each one back from its
key in the pinned bundle (`region_of_lean_term`). The Pancake-derived regions are generated (`WeldRegions.lean`).
-/
namespace Dsig.Hypergraph.Weld

open Dsig.Piop
open Dsig.Hypergraph

/-- `a / b + a % b` and `a / 7 + a % 5`. -/
def weldDivrem : Region :=
  (Region.mk [.word, .word] [(.const 7), (.const 5), (.word .div (.inp 0) (.inp 1)), (.word .rem (.inp 0) (.inp 1)), (.word .div (.inp 0) (.out 0 0)), (.word .rem (.inp 0) (.out 1 0)), (.word (.bin .add) (.out 2 0) (.out 3 0)), (.word (.bin .add) (.out 4 0) (.out 5 0))] [(.out 6 0), (.out 7 0)])

/-- A `Gamma` whose arms narrow one field input to 4 and to 8 bits; the merge is 8 bits wide. -/
def weldGammaWidth : Region :=
  (Region.mk [.word, .field] [(.gamma (.inp 0) [(.inp 1)] (Region.mk [.field] [(.narrow 4 (.inp 0))] [(.out 0 0)]) (Region.mk [.field] [(.narrow 8 (.inp 0))] [(.out 0 0)])), (.shift .lsr (.out 0 0) 4)] [(.out 1 0)])

/-- `2 x^2` in a field netlist, on an embedded word. -/
def weldBoxSquare : Region :=
  (Region.mk [.word] [(.embed (.inp 0)), (.box ({ wires := [.field, .field, .field], edges := [⟨.mul, [], [0, 0], [1]⟩, ⟨(.scale (Fp61.ofNat 2)), [], [1], [2]⟩], inputs := [0], outputs := [2] } : Net) [(.out 0 0)]), (.narrow 20 (.out 1 0))] [(.out 2 0), (.out 1 0)])

/-- `[10, 20][i] + b`: a table lookup on an `Index` input inside a `Box`, beside range checks. -/
def weldBoxLookup : Region :=
  (Region.mk [.index, .word] [(.box ({ wires := [.index, .field], edges := [⟨(.lookup 2 0), [(Fp61.ofNat 10), (Fp61.ofNat 20)], [0], [1]⟩], inputs := [0], outputs := [1] } : Net) [(.inp 0)]), (.narrow 8 (.out 0 0)), (.word (.bin .add) (.out 1 0) (.inp 1))] [(.out 2 0)])

/-- A table lookup on an `Index` input returning, beside the looked-up field element, the index
and a word input: one output of each type (word, index, field). It has no range checks, so the
circuit reads one lookup table (`weldBoxLookup`, which has range checks beside its lookup, reads
two, and the Optic + Shout prover proves one shared table). -/
def weldIndexOut : Region :=
  (Region.mk [.index, .word] [(.box ({ wires := [.index, .field], edges := [⟨(.lookup 2 0), [(Fp61.ofNat 10), (Fp61.ofNat 20)], [0], [1]⟩], inputs := [0], outputs := [1] } : Net) [(.inp 0)])] [(.inp 1), (.inp 0), (.out 0 0)])

/-- `a / 65535`: a constant divisor. At 50 bits `q * 65535` stays below `p`; at 59 bits it does
not, and the lowering refuses the region (`falsifier_weld_width_refusals`). -/
def weldConstDiv : Region :=
  (Region.mk [.word] [(.const 65535), (.word .div (.inp 0) (.out 0 0))] [(.out 1 0)])

/-- A 16-entry table `t[i] = (37 i^2 + 5) mod 1009` read at an `Index` input and multiplied by a
field input: the lookup box of the weld's Pancake-emission test. -/
def weldLut16 : Region :=
  (Region.mk [.index, .field] [(.box ({ wires := [.index, .field, .field, .field], edges := [⟨(.lookup 16 0), [(Fp61.ofNat 5), (Fp61.ofNat 42), (Fp61.ofNat 153), (Fp61.ofNat 338), (Fp61.ofNat 597), (Fp61.ofNat 930), (Fp61.ofNat 328), (Fp61.ofNat 809), (Fp61.ofNat 355), (Fp61.ofNat 984), (Fp61.ofNat 678), (Fp61.ofNat 446), (Fp61.ofNat 288), (Fp61.ofNat 204), (Fp61.ofNat 194), (Fp61.ofNat 258)], [0], [2]⟩, ⟨.mul, [], [2, 1], [3]⟩], inputs := [0, 1], outputs := [3] } : Net) [(.inp 0), (.inp 1)])] [(.out 0 0)])

/-- `(name, region, input widths)`. -/
def weldHandRegions (_u : Unit := ()) : List (String × Region × List Nat) :=
  [("divrem", weldDivrem, [20, 12]), ("gamma_width", weldGammaWidth, [1, 0]),
   ("box_square", weldBoxSquare, [8]), ("box_lookup", weldBoxLookup, [0, 8]),
   ("index_out", weldIndexOut, [0, 8]), ("const_div", weldConstDiv, [50]),
   ("lut16", weldLut16, [0, 0])]

end Dsig.Hypergraph.Weld
