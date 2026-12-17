import SolanaLift.CheckedRows
import PanZk.Zkvm.WordSlab
import PanZk.Zkvm.LaneBytes

/-!
# TransferChecked with its linear words eliminated

`checkedElim` is the registered TransferChecked step (`checkedStep`, 180 words, 131 rows) after
linear witness elimination (`PanZk.Zkvm.WordSlab.stepElim`, `Dsig.Compiler.SlabLinElim`) with
its ports and the constant-one word as public words: 86 words and 37 rows. The frame copies
are gone (an output word that only copies an input word is that input word), as are the
aliases among the inputs (the destination's mint field is the source's, the mint account's
address is the source's mint field), the solved helper `92 = authLen ⊕ 355`, and the linear
halves of the additions. What remains is the 13 AND rows of the additions with carries, the
masks by constants, and the rows the additions' sums are bound by.

Of the 86 words, 38 are read by a row; the other 48 are state words the step neither reads nor
writes, present only as ports.

`solana-lift-emit` writes it as `spl_token_transfer_checked_elim.slbc` (public words: input
state, published words, output state, then the constant one; entries repeat where ports are
one word) and `spl_token_transfer_checked_elim.keep` (u32 LE per word: the word of
`checkedStep` it is). `checkedElim_relation`: a satisfying witness of that circuit on
`s ++ x ++ t ++ [1]` exists exactly when `s, x, t` is a step of `Relation checkedStep
checkedPorts`.
-/

namespace SolanaLift
namespace Checked
open PanZk.Zkvm.WordCompile PanZk.Zkvm.CycleSound PanZk.Zkvm.WordSlab
open Dsig.Compiler.SlabCall Dsig.Compiler.SlabCircuit

set_option autoImplicit false

def checkedElim : Option (Circuit × Array Nat) := stepElim checkedStep checkedPorts [oneW]

#guard (checkedElim.map fun p => p.1.cost) =
  some { words := 86, andRows := 37, mulRows := 0, reads := 0, calls := [] }

theorem checkedStep_one {w : Nat → Word} (hc : checkedStep.Sat w) : w oneW = 1#64 := by
  have h0 : checkedRows[0]? = some (WordAndRow.eqLin (WordLin.word oneW) (WordLin.const 1#64)) :=
    rfl
  have := hc.1 _ (List.mem_of_getElem? h0)
  rw [WordAndRow.sat_eqLin_iff] at this
  simpa using this

/-- **The eliminated TransferChecked registers the same relation.** Who discharges `h`: the
emitter, which writes the circuit only when `checkedElim` is one. -/
theorem checkedElim_relation {c2 : Circuit} {kept : Array Nat}
    (h : checkedElim = some (c2, kept)) {s x t : List Word} (hs : s.length = 83)
    (hx : x.length = 7) (ht : t.length = 83) :
    Relation checkedStep checkedPorts s x t ↔ ∃ w, c2.Sat (s ++ x ++ t ++ [1#64]) w :=
  stepElim_relation (fun w hc => by simp [checkedStep_one hc]) h
    (by simpa [checkedPorts] using hs) (by simpa [checkedPorts] using hx)
    (by simpa [checkedPorts] using ht)

#assert_std_axioms checkedElim_relation

/-- The two artifacts `solana-lift-emit` writes: the circuit (`SLBC`) and its word map. -/
def checkedElimBytes : Option (ByteArray × ByteArray) :=
  checkedElim.map fun (c, kept) =>
    (encodeSlabCircuitSlbc c.base, PanZk.Zkvm.LaneBytes.keptBytes kept)

/-! ## The lane form

`checkedLanes` goes on: ports pinned to a constant (the program-id and flag words of the images,
the constant one) and ports no row reads (state words the step neither reads nor writes) are no
longer words. 23 words and 22 rows remain: the 13 AND rows of the additions with carries, the
masks by constants, and the rows binding the sums. Of the 174 port positions, 28 are words, 30
constants and 116 free values (a state word passed through unchanged: its input and output
positions name one free value). -/

open Dsig.Compiler.SlabLinElim (PortForm)

def checkedLanes : Option (Circuit × List PortForm × Array Nat) :=
  stepLanes checkedStep checkedPorts [oneW]

#guard (checkedLanes.map fun p => p.1.cost) =
  some { words := 23, andRows := 22, mulRows := 0, reads := 0, calls := [] }

/-- **The lane form of TransferChecked registers the same relation**: a step exactly when a
lane witness satisfies the 22 rows and some free values make every port form hold its value. -/
theorem checkedLanes_relation {c3 : Circuit} {forms : List PortForm} {kept : Array Nat}
    (h : checkedLanes = some (c3, forms, kept)) {s x t : List Word} (hs : s.length = 83)
    (hx : x.length = 7) (ht : t.length = 83) :
    Relation checkedStep checkedPorts s x t ↔
      ∃ w f, c3.Sat [] w ∧ s ++ x ++ t ++ [1#64] = forms.map (·.eval w f) :=
  stepLanes_relation (fun w hc => by simp [checkedStep_one hc]) h
    (by simpa [checkedPorts] using hs) (by simpa [checkedPorts] using hx)
    (by simpa [checkedPorts] using ht)

#assert_std_axioms checkedLanes_relation

open PanZk.Zkvm.WordSlab (formAt chainOk receiverOk boundary stepLanes_chain)

-- Every state position of the emitted forms is a word on both sides, one constant on both
-- sides, or one free value on both sides.
#guard (checkedLanes.map fun q => chainOk q.2.1 83 7) = some true

/-- **A chain of TransferChecked lanes in the lane form is a chain of TransferChecked steps.**
`xs.length` lanes, lane `u` publishing `xs[u]`, the receiver given the start state `start` and the
end state `stop`: lane `u` is a step of `Relation checkedStep checkedPorts` from `boundary u` to
`boundary (u + 1)`, `boundary 0 = start` and `boundary xs.length = stop`, so
`checked_relation_executes` makes each lane a run of the certified program bytes.

Who discharges each hypothesis (`PanZk.Zkvm.WordSlab.stepLanes_chain`): `h`, the emitter;
`shape` and `recv`, the receiver, evaluating `chainOk` and `receiverOk` on the emitted
`.forms` and its statement (`panzk-zkvm/tests/lane_kit/mod.rs`, `Template::new` and
`Template::receiver`);
`sat`, the SIMD word-AND proof of the 22 rows in every lane; `link`, `pubs`, `first`, `last`,
the adjacent links (lane to lane, the instruction table, the start row, the end row). -/
theorem checkedLanes_chain {c3 : Circuit} {forms : List PortForm} {kept : Array Nat}
    (h : checkedLanes = some (c3, forms, kept)) {start stop : List Word}
    {xs : List (List Word)} {w : Nat → Nat → Word}
    (shape : chainOk forms 83 7 = true) (recv : receiverOk forms 83 7 start stop xs = true)
    (hstart : start.length = 83) (hstop : stop.length = 83) (hxs : ∀ x ∈ xs, x.length = 7)
    (sat : ∀ u, u < xs.length → c3.Sat [] (w u))
    (link : ∀ u, u + 1 < xs.length → ∀ j, j < 83 → ∀ i o, formAt forms j = .word i →
      formAt forms (83 + 7 + j) = .word o → w (u + 1) i = w u o)
    (pubs : ∀ u (hu : u < xs.length), ∀ k, k < 7 → ∀ i, formAt forms (83 + k) = .word i →
      w u i = xs[u].getD k 0)
    (first : ∀ j, j < 83 → ∀ i, formAt forms j = .word i → w 0 i = start.getD j 0)
    (last : ∀ j, j < 83 → ∀ o, formAt forms (83 + 7 + j) = .word o →
      w (xs.length - 1) o = stop.getD j 0)
    (u : Nat) (hu : u < xs.length) :
    Relation checkedStep checkedPorts (boundary forms 83 7 xs.length start stop w u) xs[u]
      (boundary forms 83 7 xs.length start stop w (u + 1)) :=
  stepLanes_chain h (by simp [checkedPorts]) (by simp [checkedPorts]) (by simp [checkedPorts])
    shape recv hstart hstop hxs sat link pubs first last u hu

#assert_std_axioms checkedLanes_chain

/-- The lane form's three artifacts (`PanZk.Zkvm.LaneBytes.lanesBytes`): the circuit (`SLBC`, no
public words), its word map, and the port forms in port order (input state, published words,
output state, the constant one). -/
def checkedLanesBytes : Option (ByteArray × ByteArray × ByteArray) :=
  checkedLanes.map fun (c, forms, kept) => PanZk.Zkvm.LaneBytes.lanesBytes c forms kept

end Checked
end SolanaLift
