import SolanaLift.CheckedRows
import PanZk.Zkvm.WordSlab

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
    (encodeSlabCircuitSlbc c.base, kept.foldl pushU32LE ByteArray.empty)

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

/-- A port form as nine bytes: kind (`0` word, `1` constant, `2` free value) and a u64 LE
payload (the lane word, the constant, or the free value's number). -/
def encodeForm (b : ByteArray) : PortForm → ByteArray
  | .word i => pushU64LE (b.push 0) (BitVec.ofNat 64 i)
  | .const c => pushU64LE (b.push 1) c
  | .free v => pushU64LE (b.push 2) (BitVec.ofNat 64 v)

/-- The lane form's three artifacts: the circuit (`SLBC`, no public words), its word map, and
the port forms in port order (input state, published words, output state, the constant one). -/
def checkedLanesBytes : Option (ByteArray × ByteArray × ByteArray) :=
  checkedLanes.map fun (c, forms, kept) =>
    (encodeSlabCircuitSlbc c.base, kept.foldl pushU32LE ByteArray.empty,
      forms.foldl encodeForm ByteArray.empty)

end Checked
end SolanaLift
