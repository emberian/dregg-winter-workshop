import PanZk.Native.Words
import Dsig.Tactics.StdAxioms

namespace PanZk.Native

private theorem eight : List.range 8 = [0,1,2,3,4,5,6,7] := by decide

@[simp] theorem writeWord_size (b : ByteArray) (i : Nat) (v : UInt64) :
    (writeWord b i v).size = b.size := by
  unfold writeWord
  split <;> simp [eight]

private theorem byte_other (b : ByteArray) (i j : Nat) (v : UInt64)
    (ne : i ≠ j) (k : Nat) (hk : k < 8) :
    (writeWord b i v)[8*j+k]! = b[8*j+k]! := by
  unfold writeWord
  split
  · simp (disch := omega) only [eight, List.foldl_cons, List.foldl_nil,
      ByteArray.getElem!_set!_ne]
  · rfl

theorem readWord_other (b : ByteArray) (i j : Nat) (v : UInt64) (ne : i ≠ j) :
    readWord (writeWord b i v) j = readWord b j := by
  simp (disch := decide) only [readWord, writeWord_size, eight, List.foldl_cons,
    List.foldl_nil, byte_other b i j v ne]

theorem readWord_same (b : ByteArray) (i : Nat) (v : UInt64)
    (fits : (i + 1) * 8 ≤ b.size) : readWord (writeWord b i v) i = v := by
  simp only [readWord, writeWord_size, fits, ite_true]
  simp only [writeWord, fits, ite_true, eight,
    List.foldl_cons, List.foldl_nil]
  simp (disch := first | omega | (simp only [ByteArray.size_set!]; omega)) only [
    ByteArray.getElem!_set!_ne, ByteArray.getElem!_set!_self]
  -- Each OR appends the next byte above the low n bits already read.
  apply UInt64.eq_of_toBitVec_eq
  let low (n : Nat) := (v.toBitVec.extractLsb' 0 n).setWidth 64
  let byte (n : Nat) := (v.toBitVec.extractLsb' n 8).setWidth 64 <<< n
  have step (n : Nat) : low n ||| byte n = low (8 + n) := by
    unfold low byte
    rw [BitVec.or_comm, ← BitVec.setWidth_append_eq_shiftLeft_setWidth_or,
      BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (Nat.zero_add n).symm]
  change 0#64 ||| byte 0 ||| byte 8 ||| byte 16 ||| byte 24 |||
    byte 32 ||| byte 40 ||| byte 48 ||| byte 56 = v.toBitVec
  have start : 0#64 = low 0 := by simp [low]
  rw [start, step, step, step, step, step, step, step, step]
  change (v.toBitVec.extractLsb' 0 64).setWidth 64 = v.toBitVec
  simp

#assert_std_axioms readWord_same

end PanZk.Native
