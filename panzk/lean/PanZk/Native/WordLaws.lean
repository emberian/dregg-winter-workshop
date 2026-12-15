import PanZk.Native.Words
import Std.Tactic.BVDecide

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
  simp only [show (8 * 0).toUInt64 = (0 : UInt64) from rfl,
    show (8 * 1).toUInt64 = (8 : UInt64) from rfl,
    show (8 * 2).toUInt64 = (16 : UInt64) from rfl,
    show (8 * 3).toUInt64 = (24 : UInt64) from rfl,
    show (8 * 4).toUInt64 = (32 : UInt64) from rfl,
    show (8 * 5).toUInt64 = (40 : UInt64) from rfl,
    show (8 * 6).toUInt64 = (48 : UInt64) from rfl,
    show (8 * 7).toUInt64 = (56 : UInt64) from rfl]
  bv_decide

end PanZk.Native
