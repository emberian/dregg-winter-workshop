import SolanaLift.CheckedRows

/-!
# TransferChecked as lanes of one template

A block executes the same TransferChecked path many times. Instead of one
recursive step per execution, the executions are the lanes of one proof: every
lane is a word trace of the registered rows `checkedStep` (the bytes
`solana-lift-emit` writes, unchanged), and a link between neighbouring lanes
says that lane `i + 1` starts in the state lane `i` ends in. The Rust test
`panzk/crates/panzk-zkvm/tests/checked_lanes.rs` proves the lanes with
`dsig_slab::SimdWordAndCo` over the emitted rows and the links with
`dsig_slab::AdjacentLinkCo`.

`lanes_chain` is what such a proof means here: given every lane's rows and the
links, consecutive lanes are consecutive steps of `Relation checkedStep
checkedPorts`, so `checked_relation_executes` makes each one a run of the
certified program bytes.

The rows of one lane, counted below: 131 word rows over 180 words, of which 13
are a word AND of two non-constant sides (the six additions with carries, two
rows each, and the wrapping credit); the other 118 are linear (equalities,
frame copies, masks by constants).
-/

namespace SolanaLift
namespace Checked
open PanZk.Zkvm.WordCompile PanZk.Zkvm.CycleSound

set_option autoImplicit false

/-- A row whose two AND sides both read words: an AND that is not linear. -/
def WordAndRow.nonlinear (r : WordAndRow) : Bool :=
  !r.a.terms.isEmpty && !r.b.terms.isEmpty

#guard checkedRows.length = 131
#guard (checkedRows.filter WordAndRow.nonlinear).length = 13

/-- **Linked lanes are a chain of TransferChecked steps.** Lanes `0 .. n - 1`
    each satisfy the emitted rows, and for every lane but the last, its output
    state words equal the next lane's input state words. Then lane `i` is a
    step of the registered relation from its input state, publishing its
    instruction words, to the next lane's input state (the last lane: to its
    own output state).

    Who discharges the hypotheses: `sat` is the claim the SIMD word-AND proof
    over the emitted `checkedStep` rows makes of each lane; `link` is the claim
    the adjacent link makes of each lane whose link word is enabled, lanes
    `0 .. n - 2` (a public column the receiver supplies). -/
theorem lanes_chain {n : Nat} {w : Nat → Nat → Word}
    (sat : ∀ i, i < n → checkedStep.Sat (w i))
    (link : ∀ i, i + 1 < n → ∀ j, j < 83 → w (i + 1) j = w i (94 + j))
    (i : Nat) (hi : i < n) :
    Relation checkedStep checkedPorts (checkedPorts.stateIn.map (w i)) (checkedPorts.pub.map (w i))
      (if i + 1 < n then checkedPorts.stateIn.map (w (i + 1)) else checkedPorts.stateOut.map (w i)) := by
  refine ⟨w i, sat i hi, by simp [checkedPorts], rfl, rfl, ?_⟩
  split
  · rename_i next
    show List.map (w i) ((List.range 83).map (· + 94)) = (List.range 83).map (w (i + 1))
    rw [List.map_map]
    apply List.map_congr_left
    intro j hj
    simp only [Function.comp, List.mem_range] at hj ⊢
    rw [link i next j hj, Nat.add_comm]
  · rfl

#assert_std_axioms lanes_chain

end Checked
end SolanaLift
