import PanZk.Zkvm.WordCompile

/-!
Two transition relations for the Sheetpan recursive step. The state occupies
four words at offsets 0–3 before a step and 4–7 after it. Word 8 supplies an
independent message or selection mask at each step. The equations below
describe the public endpoints conditional on that advice.

Regenerate from panzk/lean with
`lake env lean -j2 --run PanZk/Zkvm/TransitionExamples.lean ../../dsig-v2/crates/dsig-sheetpan/descriptors`.
-/

namespace PanZk.Zkvm.TransitionExamples

open PanZk.Zkvm.WordCompile
open WordLin (word)

set_option autoImplicit false

private def transition (rows : List WordAndRow) : WordCircuit :=
  { numWords := 9, inputWords := 4, outputOffset := 4, outputWords := 4,
    andRows := rows, mulRows := [] }

private def copyWord (dst src : Nat) : WordAndRow :=
  WordAndRow.eqLin (word dst) (word src)

/-- Encode `dst = base XOR (a AND b)` in a single row. -/
private def update (dst : Nat) (base a b : WordLin) : WordAndRow :=
  ⟨a, b, base.xor (word dst)⟩

private theorem update_iff (dst : Nat) (base a b : WordLin) (w : Nat → BitVec 64) :
    (update dst base a b).Sat w ↔
      w dst = base.eval w ^^^ (a.eval w &&& b.eval w) := by
  rw [WordAndRow.sat_iff]
  simp only [update, WordLin.eval_xor, WordLin.eval_word]
  constructor
  · intro h
    rw [h, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
  · intro h
    rw [h, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

/-- Nonlinear feedback register driven by the message at word 8. -/
def mixer : WordCircuit := transition [
  copyWord 4 1, copyWord 5 2, copyWord 6 3,
  update 7 ((word 0).xor (word 8)) (word 1) (word 2)]

/-- Exchange selected bits of two registers and preserve the others. -/
def store : WordCircuit := transition [
  update 4 (word 0) ((word 0).xor (word 1)) (word 8),
  update 5 (word 1) ((word 0).xor (word 1)) (word 8),
  copyWord 6 2, copyWord 7 3]

theorem mixer_iff (w : Nat → BitVec 64) :
    mixer.Sat w ↔ w 4 = w 1 ∧ w 5 = w 2 ∧ w 6 = w 3 ∧
      w 7 = (w 0 ^^^ w 8) ^^^ (w 1 &&& w 2) := by
  simp [WordCircuit.Sat, mixer, transition, copyWord, WordAndRow.sat_eqLin_iff,
    update_iff, WordLin.eval_xor]

theorem store_iff (w : Nat → BitVec 64) :
    store.Sat w ↔
      w 4 = w 0 ^^^ ((w 0 ^^^ w 1) &&& w 8) ∧
      w 5 = w 1 ^^^ ((w 0 ^^^ w 1) &&& w 8) ∧ w 6 = w 2 ∧ w 7 = w 3 := by
  simp [WordCircuit.Sat, store, transition, copyWord, WordAndRow.sat_eqLin_iff,
    update_iff, WordLin.eval_xor]

theorem mixer_decode : decodeWordCircuitWprg (encodeWordCircuitWprg mixer) = .ok mixer := by
  apply decodeWordCircuitWprg_encode
  unfold WordCircuit.FitsU32
  decide +kernel

theorem store_decode : decodeWordCircuitWprg (encodeWordCircuitWprg store) = .ok store := by
  apply decodeWordCircuitWprg_encode
  unfold WordCircuit.FitsU32
  decide +kernel

#assert_std_axioms mixer_iff
#assert_std_axioms store_iff
#assert_std_axioms mixer_decode
#assert_std_axioms store_decode

end PanZk.Zkvm.TransitionExamples

open PanZk.Zkvm.TransitionExamples PanZk.Zkvm.WordCompile

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected descriptor directory")
  for (name, circuit) in [("mixer", mixer), ("store", store)] do
    IO.FS.writeBinFile s!"{dir}/transition_{name}.wprg" (encodeWordCircuitWprg circuit)
