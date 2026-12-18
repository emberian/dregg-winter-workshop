import PanZk.Zkvm.WordCompile

/-!
A deterministic 128-round transition on four 64-bit registers. Round i
reads [i, i+4) and writes i+4. Its three surviving registers become the
next input by sharing word indices. Each nonlinear round costs one AND row.

From panzk/lean, regenerate the descriptor with
`lake env lean -j2 --run PanZk/Zkvm/TransitionPermutation.lean ../../dsig-v2/crates/dsig-sheetpan/descriptors`.
-/

namespace PanZk.Zkvm.TransitionPermutation

open PanZk.Zkvm.WordCompile
open WordLin (word shift)

set_option autoImplicit false

abbrev Word := BitVec 64
abbrev State := Word × Word × Word × Word

def round (s : State) : State :=
  let (a,b,c,d) := s
  (b, c, d, a ^^^ (b &&& c.rotateRight 17) ^^^ d.rotateRight 41)

def undo (s : State) : State :=
  let (b,c,d,y) := s
  (y ^^^ d.rotateRight 41 ^^^ (b &&& c.rotateRight 17), b, c, d)

theorem undo_round (s : State) : undo (round s) = s := by
  rcases s with ⟨a,b,c,d⟩
  simp only [undo, round]
  rw [BitVec.xor_assoc (a ^^^ _) _ _, BitVec.xor_self, BitVec.xor_zero,
      BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

theorem round_undo (s : State) : round (undo s) = s := by
  rcases s with ⟨b,c,d,y⟩
  simp only [undo, round]
  rw [BitVec.xor_assoc (y ^^^ _) _ _, BitVec.xor_self, BitVec.xor_zero,
      BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

def gate (i : Nat) : WordAndRow :=
  ⟨word (i+1), shift (i+2) (.rotr64 17),
   ((word i).xor (shift (i+3) (.rotr64 41))).xor (word (i+4))⟩

def circuit (n : Nat) : WordCircuit :=
  { numWords := n+4, inputWords := 4, outputOffset := n, outputWords := 4,
    andRows := (List.range n).map gate, mulRows := [] }

def window (w : Nat → Word) (i : Nat) : State :=
  (w i, w (i+1), w (i+2), w (i+3))

private theorem gate_iff (w : Nat → Word) (i : Nat) :
    (gate i).Sat w ↔ window w (i+1) = round (window w i) := by
  simp only [WordAndRow.sat_iff, gate, WordLin.eval_xor, WordLin.eval_word, WordLin.eval_shift]
  change (w (i+1) &&& (w (i+2)).rotateRight 17) =
    (w i ^^^ (w (i+3)).rotateRight 41) ^^^ w (i+4) ↔ _
  simp only [window, round, Prod.mk.injEq, true_and]
  generalize w i = x
  generalize w (i+4) = y
  generalize (w (i+3)).rotateRight 41 = z
  generalize w (i+1) &&& (w (i+2)).rotateRight 17 = p
  rw [BitVec.xor_assoc x p z, BitVec.xor_comm p z, ← BitVec.xor_assoc x z p]
  constructor <;> intro h <;>
    rw [h, ← BitVec.xor_assoc (x ^^^ z), BitVec.xor_self, BitVec.zero_xor]

def run : Nat → State → State
  | 0, s => s
  | n + 1, s => round (run n s)

def rewind : Nat → State → State
  | 0, s => s
  | n + 1, s => rewind n (undo s)

theorem rewind_run (n : Nat) (s : State) : rewind n (run n s) = s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run, rewind, undo_round, ih]

theorem run_rewind (n : Nat) (s : State) : run n (rewind n s) = s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [run, rewind, ih, round_undo]

theorem circuit_iff (n : Nat) (w : Nat → Word) :
    (circuit n).Sat w ↔ ∀ i < n, window w (i+1) = round (window w i) := by
  simp [WordCircuit.Sat, circuit, gate_iff]

/-- Every intermediate window is fixed once the four inputs are known. -/
theorem window_eq {n : Nat} {w : Nat → Word} (h : (circuit n).Sat w)
    (i : Nat) (hi : i ≤ n) : window w i = run i (window w 0) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [(circuit_iff n w).mp h i hi, run, ih (Nat.le_of_succ_le hi)]

/-- A complete trace is given by the oldest register after i rounds. -/
def tape (s : State) (i : Nat) : Word := (run i s).1

theorem tape_window (s : State) (i : Nat) : window (tape s) i = run i s := by
  rfl

theorem tape_sat (s : State) (n : Nat) : (circuit n).Sat (tape s) := by
  rw [circuit_iff]
  intro i _
  rw [tape_window, tape_window, run]

theorem exact (n : Nat) (x y : State) :
    (∃ w, (circuit n).Sat w ∧ window w 0 = x ∧ window w n = y) ↔ y = run n x := by
  constructor
  · rintro ⟨w, h, rfl, rfl⟩
    exact window_eq h n (Nat.le_refl n)
  · rintro rfl
    exact ⟨tape x, tape_sat x n, tape_window x 0, tape_window x n⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem permutation_decode :
    decodeWordCircuitWprg (encodeWordCircuitWprg (circuit 128)) = .ok (circuit 128) := by
  apply decodeWordCircuitWprg_encode
  unfold WordCircuit.FitsU32
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_⟩ <;>
  intro lin hlin term hterm <;>
  simp only [circuit, WordCircuit.allLins, List.flatMap_nil, List.append_nil,
    List.mem_flatMap, List.mem_map, List.mem_range] at hlin <;>
  obtain ⟨row, ⟨i, hi, rfl⟩, hrow⟩ := hlin <;>
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow <;>
  rcases hrow with rfl | rfl | rfl <;>
    simp [gate, word, shift, WordLin.xor] at hterm <;>
  first
    | (subst term; first | omega | rfl)
    | (rcases hterm with rfl | rfl | rfl <;> first | omega | rfl)

#assert_std_axioms exact
#assert_std_axioms rewind_run
#assert_std_axioms run_rewind
#assert_std_axioms permutation_decode

end PanZk.Zkvm.TransitionPermutation

open PanZk.Zkvm.TransitionPermutation PanZk.Zkvm.WordCompile

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected descriptor directory")
  IO.FS.writeBinFile s!"{dir}/transition_permutation.wprg" (encodeWordCircuitWprg (circuit 128))
