import SolanaLift.CheckedRows
import PanZk.Zkvm.WordSlab

/-!
# TransferChecked with its linear words eliminated

`checkedElim` is the registered TransferChecked step (`checkedStep`, 180 words, 131 rows) after
linear witness elimination (`PanZk.Zkvm.WordSlab.stepElim`, `Dsig.Compiler.SlabLinElim`) with
its ports and the constant-one word as public words: 87 words and 38 rows. The frame copies
are gone (an output word that only copies an input word is that input word), as are the
aliases among the inputs (the destination's mint field is the source's, the mint account's
address is the source's mint field), the solved helper `92 = authLen ⊕ 355`, and the linear
halves of the additions. What remains is the 13 AND rows of the additions with carries, the
masks by constants, and the rows the additions' sums are bound by.

Of the 87 words, 39 are read by a row; the other 48 are state words the step neither reads nor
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
  some { words := 87, andRows := 38, mulRows := 0, reads := 0, calls := [] }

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
  stepElim_relation rfl (fun w hc => by simp [checkedStep_one hc]) h
    (by simpa [checkedPorts] using hs) (by simpa [checkedPorts] using hx)
    (by simpa [checkedPorts] using ht)

#assert_std_axioms checkedElim_relation

/-- The two artifacts `solana-lift-emit` writes: the circuit (`SLBC`) and its word map. -/
def checkedElimBytes : Option (ByteArray × ByteArray) :=
  checkedElim.map fun (c, kept) =>
    (encodeSlabCircuitSlbc c.base, kept.foldl pushU32LE ByteArray.empty)

end Checked
end SolanaLift
