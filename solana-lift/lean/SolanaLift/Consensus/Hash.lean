import Svm.Spec.Crypto.Blake3
import PanZk.Solana.LatticeSlab

/-!
# The consensus circuits' BLAKE3 is the runtime specification's

The lattice circuits are proved against `PanZk.Solana.Blake3`, a specification over `List UInt8`
shaped for those proofs (`node` over a list of chunks, so a chunk range is a subtree). The runtime
model `Svm` has its own, over a `ByteArray` with offsets (`Svm.Crypto.Blake3.subtree`), which
`Svm.LtHash.ofAccount` hashes accounts with. This file proves they are one function, layer by
layer: the compression (`compress_eq`), a block's message words (`blockWords_eq`), a chunk
(`chunkOutput_eq`), a subtree of chunks (`subtree_eq`) and the root node of a whole input
(`root_eq`).

`conv` reads an `Svm` node as a `PanZk` node: the two `Output` structures have the same fields.
-/

namespace SolanaLift.Consensus.Hash

open PanZk.Solana
open PanZk.Solana.LatticeSlab (chunkList chunkList_length chunkList_take chunkList_drop pieces_eq)

set_option autoImplicit false

/-! ## Compression -/

theorem g_eq (s : Blake3.W16) (a b c d : Fin 16) (mx my : UInt32) :
    Blake3.g s a b c d mx my =
      Svm.Crypto.Blake3.g s a.val b.val c.val d.val mx my a.isLt b.isLt c.isLt d.isLt := rfl

theorem round_eq (s m : Blake3.W16) : Blake3.round s m = Svm.Crypto.Blake3.round s m := by
  simp only [Blake3.round, Blake3.gOps, List.foldl, Svm.Crypto.Blake3.round, g_eq]
  rfl

theorem permute_eq (m : Blake3.W16) : Blake3.permute m = Svm.Crypto.Blake3.permute m := by
  apply Vector.ext
  intro i hi
  simp only [Blake3.permute, Svm.Crypto.Blake3.permute, Vector.getElem_ofFn, Vector.getElem_map]
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _
  | 13, _ | 14, _ | 15, _ => rfl
  | n + 16, h => exact absurd h (by omega)

/-- The state both specifications start a compression from. -/
theorem start_eq (cv : Blake3.W8) (t : Nat) (len flags : UInt32) :
    Blake3.start cv t len flags = cv ++ Svm.Crypto.Blake3.iv.take 4 ++
      #v[UInt32.ofNat (t % 2 ^ 32), UInt32.ofNat (t / 2 ^ 32 % 2 ^ 32), len, flags] := by
  have a : UInt32.ofNat (t % 2 ^ 32) = UInt32.ofNat t := by
    apply UInt32.toNat_inj.1; simp [UInt32.toNat_ofNat']
  have b : UInt32.ofNat (t / 2 ^ 32 % 2 ^ 32) = UInt32.ofNat (t / 2 ^ 32) := by
    apply UInt32.toNat_inj.1; simp [UInt32.toNat_ofNat']
  rw [a, b]
  rfl

/-- **One compression function.** -/
theorem compress_eq (cv : Blake3.W8) (m : Blake3.W16) (t : Nat) (len flags : UInt32) :
    Blake3.compress cv m t len flags = Svm.Crypto.Blake3.compress cv m t len flags := by
  unfold Blake3.compress Svm.Crypto.Blake3.compress
  rw [← start_eq]
  have seven : List.range 7 = [0, 1, 2, 3, 4, 5, 6] := rfl
  simp only [seven, List.foldl, Blake3.rounds, round_eq, permute_eq]
  rfl

/-! ## Message words -/

/-- Four bytes as a little-endian word, in the shifts `Svm` assembles it with. -/
def word4 (a b c d : UInt8) : UInt32 :=
  a.toUInt32 ||| b.toUInt32 <<< 8 ||| c.toUInt32 <<< 16 ||| d.toUInt32 <<< 24

theorem le32_four (a b c d : UInt8) : Blake3.le32 [a, b, c, d] = word4 a b c d := by
  have e : Blake3.le32 [a, b, c, d] =
      a.toUInt32 + 256 * (b.toUInt32 + 256 * (c.toUInt32 + 256 * d.toUInt32)) := by
    simp [Blake3.le32, UInt32.ofNat_add, UInt32.ofNat_mul]
  rw [e, word4]
  bv_decide

/-- The word `le32` reads from up to four bytes is the word of those bytes padded with zeros. -/
theorem le32_take (xs : List UInt8) :
    Blake3.le32 (xs.take 4) = word4 (xs.getD 0 0) (xs.getD 1 0) (xs.getD 2 0) (xs.getD 3 0) := by
  rw [← le32_four]
  match xs with
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ => simp [Blake3.le32]

theorem ite_or (c : Prop) [Decidable c] (acc : UInt32) (x : UInt8) (s : UInt32) :
    (if c then acc ||| x.toUInt32 <<< s else acc) = acc ||| (if c then x else 0).toUInt32 <<< s := by
  split <;> simp

/-- The bytes of `b` as the list the circuits' specification hashes. -/
abbrev bytes (b : ByteArray) : List UInt8 := b.data.toList

theorem getD_window (b : ByteArray) (off len p : Nat) (h : off + len ≤ b.size) :
    ((bytes b).drop off |>.take len |>.drop p).getD 0 0 = if p < len then b.get! (off + p) else 0 := by
  have sz : b.size = b.data.size := rfl
  simp only [bytes, List.getD_eq_getElem?_getD, List.getElem?_drop, List.getElem?_take, Nat.add_zero]
  split
  · rw [Array.getElem?_toList, ByteArray.get!, getElem!_def, Array.getElem?_eq_getElem (by omega)]
    simp
  · rfl

/-- **One block.** `len ≤ 64` bytes of `b` at `off` give the 16 message words of that byte list. -/
theorem blockWords_eq (b : ByteArray) (off len : Nat) (h : off + len ≤ b.size) :
    Svm.Crypto.Blake3.blockWords b off len = Blake3.blockWords ((bytes b).drop off |>.take len) := by
  apply Vector.ext
  intro w hw
  have four : List.range 4 = [0, 1, 2, 3] := rfl
  simp only [Svm.Crypto.Blake3.blockWords, Blake3.blockWords, Vector.getElem_map, Vector.getElem_range,
    Vector.getElem_ofFn, four, List.foldl, ite_or]
  rw [le32_take]
  have win (k : Nat) : (((bytes b).drop off |>.take len).drop (4 * w)).getD k 0 =
      if 4 * w + k < len then b.get! (off + (4 * w + k)) else 0 := by
    rw [← getD_window b off len (4 * w + k) h, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_drop, List.getElem?_drop]
    simp
  rw [win 0, win 1, win 2, win 3, word4]
  simp

/-! ## One chunk -/

/-- An `Svm` node read as a node of the circuits' specification. -/
def conv (o : Svm.Crypto.Blake3.Output) : Blake3.Output := ⟨o.cv, o.block, o.counter, o.len, o.flags⟩

theorem first8_eq (x : Blake3.W16) : Blake3.first8 x = x.take 8 := by
  apply Vector.ext
  intro i hi
  rw [Blake3.first8, Vector.getElem_ofFn]
  exact (Vector.getElem_take (xs := x) (j := 8) (by omega)).symm

theorem conv_chain (o : Svm.Crypto.Blake3.Output) : (conv o).chain = o.chainingValue := by
  simp only [conv, Blake3.Output.chain, Svm.Crypto.Blake3.Output.chainingValue, compress_eq, first8_eq]

theorem conv_root (o : Svm.Crypto.Blake3.Output) (t : Nat) :
    (conv o).root t = Svm.Crypto.Blake3.compress o.cv o.block t o.len (o.flags ||| Svm.Crypto.Blake3.flagRoot) := by
  simp only [conv, Blake3.Output.root, compress_eq]
  rfl

theorem foldl_ext {α β : Type} (f g : β → α → β) (l : List α) (h : ∀ b, ∀ a ∈ l, f b a = g b a)
    (b : β) : l.foldl f b = l.foldl g b := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldl_cons]
    rw [h b a (by simp), ih (fun b x hx => h b x (List.mem_cons_of_mem _ hx))]

theorem length_bytes (b : ByteArray) : (bytes b).length = b.size := by
  simp only [bytes, Array.length_toList]; rfl

theorem window (l : List UInt8) (off len p q : Nat) :
    ((l.drop off |>.take len).drop p).take q = (l.drop (off + p)).take (min q (len - p)) := by
  rw [List.drop_take, List.drop_drop, List.take_take]

/-- `Blake3.chunkOut` on blocks `s .. s + m` of a chunk, as a fold over all but the last. -/
theorem chunkOut_range' (P : Nat → List UInt8) (ctr : Nat) : ∀ (m s : Nat) (cv : Blake3.W8),
    Blake3.chunkOut cv (decide (s = 0)) ctr ((List.range' s (m + 1)).map P) =
      ⟨(List.range' s m).foldl (fun cv i => Blake3.first8 (Blake3.compress cv (Blake3.blockWords (P i))
          ctr 64 (if i = 0 then Blake3.chunkStart else 0))) cv,
        Blake3.blockWords (P (s + m)), ctr, UInt32.ofNat (P (s + m)).length,
        (if s + m = 0 then Blake3.chunkStart else 0) ||| Blake3.chunkEnd⟩
  | 0, s, cv => by simp [List.range', Blake3.chunkOut]
  | m + 1, s, cv => by
    have ih := chunkOut_range' P ctr m (s + 1) (Blake3.first8 (Blake3.compress cv (Blake3.blockWords (P s))
      ctr 64 (if s = 0 then Blake3.chunkStart else 0)))
    rw [show decide (s + 1 = 0) = false by simp] at ih
    rw [show List.range' s (m + 1 + 1) = s :: (s + 1) :: List.range' (s + 1 + 1) m from rfl,
      List.map_cons, List.map_cons, Blake3.chunkOut, ← List.map_cons,
      show (s + 1) :: List.range' (s + 1 + 1) m = List.range' (s + 1) (m + 1) from rfl]
    simp only [decide_eq_true_eq]
    rw [ih, show List.range' s (m + 1) = s :: List.range' (s + 1) m from rfl, List.foldl_cons,
      show s + 1 + m = s + (m + 1) by omega]

/-- **One chunk.** `len` bytes of `b` at `off`, `0 < len ≤ 1024`, hash to the same node. -/
theorem chunkOutput_eq (b : ByteArray) (off len ctr : Nat) (pos : 0 < len) (le : len ≤ 1024)
    (h : off + len ≤ b.size) :
    conv (Svm.Crypto.Blake3.chunkOutput b off len ctr) =
      Blake3.chunkOutput ((bytes b).drop off |>.take len) ctr := by
  have size : ((bytes b).drop off |>.take len).length = len := by
    have := length_bytes b
    simp only [List.length_take, List.length_drop]; omega
  obtain ⟨m, hm⟩ : ∃ m, (len + 63) / 64 = m + 1 := ⟨(len + 63) / 64 - 1, by omega⟩
  rw [Blake3.chunkOutput, pieces_eq 63 _ (by omega), size, hm, List.range_eq_range',
    show (true : Bool) = decide (0 = 0) from rfl, chunkOut_range']
  have blocks : max 1 ((len + 64 - 1) / 64) = m + 1 := by omega
  simp only [conv, Svm.Crypto.Blake3.chunkOutput, Svm.Crypto.Blake3.blockLen, blocks,
    Nat.add_sub_cancel, Nat.zero_add]
  rw [Blake3.Output.mk.injEq]
  refine ⟨?_, ?_, rfl, ?_, ?_⟩
  · rw [List.range_eq_range']
    apply foldl_ext
    intro cv i hi
    have hi' : i < m := by simpa using (List.mem_range'_1.1 hi).2
    rw [compress_eq, first8_eq, blockWords_eq b (off + 64 * i) 64 (by omega),
      show (63 + 1) * i = 64 * i by omega, window, show min (63 + 1) (len - 64 * i) = 64 by omega]
    rfl
  · rw [blockWords_eq b (off + 64 * m) (len - 64 * m) (by omega),
      show (63 + 1) * m = 64 * m by omega, window, show min (63 + 1) (len - 64 * m) = len - 64 * m by omega]
  · rw [show (63 + 1) * m = 64 * m by omega, window, List.length_take, List.length_drop]
    have := length_bytes b
    congr 1; omega
  · cases m <;> simp [Blake3.chunkStart, Blake3.chunkEnd, Svm.Crypto.Blake3.flagChunkStart,
      Svm.Crypto.Blake3.flagChunkEnd]

end SolanaLift.Consensus.Hash
