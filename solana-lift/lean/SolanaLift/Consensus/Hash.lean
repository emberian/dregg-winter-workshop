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

theorem shl_toNat (x : UInt8) (s : UInt32) (h : s.toNat ≤ 24) :
    (x.toUInt32 <<< s).toNat = x.toNat <<< s.toNat := by
  have hx := x.toNat_lt
  have p : x.toNat <<< s.toNat < 2 ^ 32 := by
    rw [Nat.shiftLeft_eq]
    calc x.toNat * 2 ^ s.toNat < 2 ^ 8 * 2 ^ s.toNat := Nat.mul_lt_mul_of_pos_right hx (Nat.two_pow_pos _)
      _ = 2 ^ (8 + s.toNat) := (Nat.pow_add ..).symm
      _ ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) (by omega)
  rw [UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32, Nat.mod_eq_of_lt (show s.toNat < 32 by omega),
    Nat.mod_eq_of_lt p]

theorem le32_four (a b c d : UInt8) : Blake3.le32 [a, b, c, d] = word4 a b c d := by
  apply UInt32.toNat_inj.1
  have ha := a.toNat_lt; have hb := b.toNat_lt; have hc := c.toNat_lt; have hd := d.toNat_lt
  have e1 := Nat.shiftLeft_add_eq_or_of_lt (show a.toNat < 2 ^ 8 from ha) b.toNat
  have e2 := Nat.shiftLeft_add_eq_or_of_lt
    (show b.toNat <<< 8 + a.toNat < 2 ^ 16 by rw [Nat.shiftLeft_eq]; omega) c.toNat
  have e3 := Nat.shiftLeft_add_eq_or_of_lt
    (show c.toNat <<< 16 + (b.toNat <<< 8 + a.toNat) < 2 ^ 24 by simp only [Nat.shiftLeft_eq]; omega) d.toNat
  rw [word4, UInt32.toNat_or, UInt32.toNat_or, UInt32.toNat_or, shl_toNat b 8 (by decide),
    shl_toNat c 16 (by decide), shl_toNat d 24 (by decide), UInt8.toNat_toUInt32,
    show (8 : UInt32).toNat = 8 from rfl, show (16 : UInt32).toNat = 16 from rfl,
    show (24 : UInt32).toNat = 24 from rfl, Nat.or_comm (a.toNat ||| b.toNat <<< 8 ||| c.toNat <<< 16),
    Nat.or_comm (a.toNat ||| b.toNat <<< 8), Nat.or_comm a.toNat, ← e1, ← e2, ← e3]
  simp only [Blake3.le32, List.foldr, UInt32.toNat_ofNat', Nat.shiftLeft_eq]
  omega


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

/-! ## The chunk tree -/

/-- Chunk `a` of `b`, when it has a byte. -/
theorem chunk_eq (b : ByteArray) (a : Nat) (h : 1024 * a < b.size) :
    conv (Svm.Crypto.Blake3.chunkOutput b (1024 * a) (min (b.size - 1024 * a) 1024) a) =
      Blake3.node (chunkList (bytes b) a 1) a := by
  rw [chunkOutput_eq b _ _ a (by omega) (by omega) (by omega), Blake3.node]
  simp only [chunkList_length, Nat.le_refl, ↓reduceDIte]
  have hd : (chunkList (bytes b) a 1).headD [] = ((bytes b).drop (1024 * a)).take 1024 := by
    simp [chunkList]
  have len : ((bytes b).drop (1024 * a)).length = b.size - 1024 * a := by
    rw [List.length_drop, length_bytes]
  rw [hd, ← len, Nat.min_comm, ← List.take_take, List.take_length]

/-- **One subtree.** Chunks `a .. a + n - 1` of `b`, the last of which has a byte: `Svm`'s node
of those bytes (from offset `1024 a`, with chunk counter `a`) is `Blake3.node` of those chunks.
`fuel` is `Svm`'s bound on the tree depth; `hashXof` runs it at 64. -/
theorem subtree_eq (b : ByteArray) : ∀ (fuel a n : Nat), 1 ≤ n → n ≤ 2 ^ fuel →
    1024 * (a + n - 1) < b.size →
    conv (Svm.Crypto.Blake3.subtree fuel b (1024 * a) (min (b.size - 1024 * a) (1024 * n)) a) =
      Blake3.node (chunkList (bytes b) a n) a
  | 0, a, n, h1, h2, h3 => by
    have : n = 1 := by simp at h2; omega
    subst this
    rw [Svm.Crypto.Blake3.subtree, Svm.Crypto.Blake3.chunkLen,
      show min (min (b.size - 1024 * a) (1024 * 1)) 1024 = min (b.size - 1024 * a) 1024 by omega]
    exact chunk_eq b a (by omega)
  | fuel + 1, a, n, h1, h2, h3 => by
    obtain ⟨len, hlen⟩ : ∃ len, len = min (b.size - 1024 * a) (1024 * n) := ⟨_, rfl⟩
    rw [← hlen, Svm.Crypto.Blake3.subtree]
    by_cases one : n = 1
    · subst one
      rw [ite_eq_left (by simp only [Svm.Crypto.Blake3.chunkLen]; omega),
        show len = min (b.size - 1024 * a) 1024 by omega]
      exact chunk_eq b a (by omega)
    · have two : 2 ≤ n := by omega
      have kpos := Blake3.splitAt_pos n
      have klt := Blake3.splitAt_lt two
      obtain ⟨k, hk⟩ : ∃ k, k = Blake3.splitAt n := ⟨_, rfl⟩
      rw [← hk] at kpos klt
      have pow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [Nat.pow_succ]; omega
      have kle : k ≤ 2 ^ fuel := by
        rw [hk, Blake3.splitAt]
        exact Nat.pow_le_pow_right (by decide)
          (Nat.lt_succ_iff.1 ((Nat.log2_lt (by omega)).2 (by omega)))
      have half : n ≤ 2 * k := by
        have := Nat.lt_log2_self (n := n - 1)
        rw [hk, Blake3.splitAt]
        rw [Nat.pow_succ] at this
        omega
      have hl : Svm.Crypto.Blake3.leftLen len = 1024 * k := by
        rw [Svm.Crypto.Blake3.leftLen, Svm.Crypto.Blake3.chunkLen, hk, Blake3.splitAt,
          show (len - 1) / 1024 = n - 1 by omega]
      have L := subtree_eq b fuel a k (by omega) kle (by omega)
      have R := subtree_eq b fuel (a + k) (n - k) (by omega) (by omega) (by omega)
      rw [show min (b.size - 1024 * a) (1024 * k) = 1024 * k by omega] at L
      rw [show min (b.size - 1024 * (a + k)) (1024 * (n - k)) = len - 1024 * k by omega,
        show 1024 * (a + k) = 1024 * a + 1024 * k by omega] at R
      rw [ite_eq_right (by simp only [Svm.Crypto.Blake3.chunkLen]; omega), Blake3.node]
      simp only [hl, Svm.Crypto.Blake3.chunkLen, Nat.mul_div_cancel_left k (show 0 < 1024 by decide),
        chunkList_length, show ¬ n ≤ 1 by omega, ↓reduceDIte]
      rw [← hk, chunkList_take _ a n k (by omega), chunkList_drop, ← L, ← R, conv_chain, conv_chain]
      rfl

/-- **The root node of a whole input** of at least one byte and fewer than `2^74`. -/
theorem root_eq (b : ByteArray) (pos : 0 < b.size) (lt : b.size ≤ 1024 * 2 ^ 64) :
    conv (Svm.Crypto.Blake3.subtree 64 b 0 b.size 0) = Blake3.rootOutput (bytes b) := by
  have n := subtree_eq b 64 0 ((b.size + 1023) / 1024) (by omega) (by omega) (by omega)
  rw [show 1024 * 0 = 0 from rfl, show min (b.size - 0) (1024 * ((b.size + 1023) / 1024)) = b.size by omega]
    at n
  rw [n, LatticeSlab.rootOutput_chunks (bytes b) (by rw [length_bytes]; exact pos), length_bytes]
  rfl

/-! ## The extended output, byte by byte -/

theorem bytes_push (a : ByteArray) (x : UInt8) : bytes (a.push x) = bytes a ++ [x] := by
  simp [bytes, ByteArray.data_push]

theorem bytes_append (a b : ByteArray) : bytes (a ++ b) = bytes a ++ bytes b := by
  simp [bytes, ByteArray.data_append]

theorem get!_bytes (b : ByteArray) (p : Nat) : b.get! p = ((bytes b)[p]?).getD 0 := by
  rw [ByteArray.get!, getElem!_def, bytes, Array.getElem?_toList]
  cases b.data[p]? <;> rfl

theorem bytes_extract (b : ByteArray) (n : Nat) : bytes (b.extract 0 n) = (bytes b).take n := by
  simp [bytes, ByteArray.data_extract]

/-- Bytes of a concatenation of pieces of one length: piece `t`, byte `r`. -/
theorem getElem?_flatMap_uniform {α β : Type} (f : β → List α) (m : Nat) (hm : ∀ x, (f x).length = m) :
    ∀ (l : List β) (t r : Nat), r < m → (l.flatMap f)[m * t + r]? = (l[t]?).bind fun x => (f x)[r]?
  | [], t, r, _ => by simp
  | x :: l, 0, r, hr => by
    rw [List.flatMap_cons, Nat.mul_zero, Nat.zero_add, List.getElem?_append_left (by rw [hm]; exact hr)]
    rfl
  | x :: l, t + 1, r, hr => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hm, Nat.mul_succ]; omega), hm,
      show m * (t + 1) + r - m = m * t + r by rw [Nat.mul_succ]; omega,
      getElem?_flatMap_uniform f m hm l t r hr]
    rfl

theorem length_flatMap_uniform {α β : Type} (f : β → List α) (m : Nat) (hm : ∀ x, (f x).length = m)
    (l : List β) : (l.flatMap f).length = m * l.length := by
  induction l with
  | nil => simp
  | cons x l ih => rw [List.flatMap_cons, List.length_append, hm, ih, List.length_cons, Nat.mul_succ]; omega

theorem bytes_words (l : List UInt32) (acc : ByteArray) :
    bytes (l.foldl (fun acc (w : UInt32) =>
      (((acc.push w.toUInt8).push (w >>> 8).toUInt8).push (w >>> 16).toUInt8).push (w >>> 24).toUInt8) acc) =
      bytes acc ++ l.flatMap Blake3.wordBytes := by
  induction l generalizing acc with
  | nil => simp
  | cons w l ih => rw [List.foldl_cons, ih]; simp [bytes_push, Blake3.wordBytes]

theorem bytes_wordsToBytes (ws : Blake3.W16) :
    bytes (Svm.Crypto.Blake3.wordsToBytes ws) = ws.toList.flatMap Blake3.wordBytes := by
  rw [Svm.Crypto.Blake3.wordsToBytes, ← Vector.foldl_toList, bytes_words]
  rfl

theorem bytes_blocks (g : Nat → ByteArray) (l : List Nat) (acc : ByteArray) :
    bytes (l.foldl (fun acc i => acc ++ g i) acc) = bytes acc ++ l.flatMap fun i => bytes (g i) := by
  induction l generalizing acc with
  | nil => simp
  | cons i l ih => rw [List.foldl_cons, ih, bytes_append]; simp

/-- **Byte `p` of `n` bytes of extended output**: byte `p mod 4` of word `(p mod 64) / 4` of the
root compression with output counter `p / 64`. -/
theorem rootBytes_get (o : Svm.Crypto.Blake3.Output) (n p : Nat) (hp : p < n) :
    (o.rootBytes n).get! p =
      ((Blake3.wordBytes ((((conv o).root (p / 64)).toList)[p % 64 / 4]?.getD 0))[p % 64 % 4]?).getD 0 := by
  have len4 : ∀ x : UInt32, (Blake3.wordBytes x).length = 4 := fun _ => rfl
  have len64 : ∀ t : Nat, (((conv o).root t).toList.flatMap Blake3.wordBytes).length = 64 := by
    intro t; rw [length_flatMap_uniform _ 4 len4, Vector.length_toList]
  have outer := getElem?_flatMap_uniform (fun t => ((conv o).root t).toList.flatMap Blake3.wordBytes) 64
    len64 (List.range ((n + 64 - 1) / 64)) (p / 64) (p % 64) (Nat.mod_lt _ (by decide))
  have inner := getElem?_flatMap_uniform Blake3.wordBytes 4 len4 ((conv o).root (p / 64)).toList
    (p % 64 / 4) (p % 64 % 4) (Nat.mod_lt _ (by decide))
  rw [Nat.div_add_mod] at outer inner
  rw [get!_bytes, Svm.Crypto.Blake3.Output.rootBytes]
  simp only [Svm.Crypto.Blake3.blockLen, bytes_extract, bytes_blocks, bytes_wordsToBytes, ← conv_root]
  rw [List.getElem?_take_of_lt hp, show bytes ByteArray.empty = [] from rfl, List.nil_append, outer,
    List.getElem?_range (by omega), Option.bind_some, inner,
    List.getElem?_eq_getElem (by rw [Vector.length_toList]; omega)]
  rfl

/-- **The lattice hash is `Svm`'s.** Coordinate `i` of `Blake3.lattice`, the function the lattice
circuits are proved against, is the `i`-th little-endian `u16` of the 2048 bytes
`Svm.Crypto.Blake3.hashXof` gives for the same input: the lane `Svm.LtHash.ofAccount` adds for an
account whose hashed bytes are `b`. For every input of at least one byte. -/
theorem lattice_eq (b : ByteArray) (pos : 0 < b.size) (lt : b.size ≤ 1024 * 2 ^ 64) (i : Fin 1024) :
    (Blake3.lattice (bytes b) i).val =
      ((Svm.Crypto.Blake3.hashXof b 2048).get! (2 * i.val)).toNat +
        256 * ((Svm.Crypto.Blake3.hashXof b 2048).get! (2 * i.val + 1)).toNat := by
  obtain ⟨i, hi⟩ := i
  have hv : ∀ (v : Blake3.W16) (j : Nat) (h : j < 16), v.toList[j]?.getD 0 = v[j] := by
    intro v j h; simp [h]
  have d0 : 2 * i / 64 = i / 32 := by omega
  have d1 : (2 * i + 1) / 64 = i / 32 := by omega
  have w0 : 2 * i % 64 / 4 = i % 32 / 2 := by omega
  have w1 : (2 * i + 1) % 64 / 4 = i % 32 / 2 := by omega
  rw [Svm.Crypto.Blake3.hashXof, rootBytes_get _ 2048 (2 * i) (by omega),
    rootBytes_get _ 2048 (2 * i + 1) (by omega), root_eq b pos lt, d0, d1, w0, w1,
    hv _ _ (show i % 32 / 2 < 16 by omega)]
  simp only [Blake3.lattice, Blake3.xofBlock]
  generalize ((Blake3.rootOutput (bytes b)).root (i / 32))[i % 32 / 2] = x
  have hx := x.toNat_lt
  rcases Nat.mod_two_eq_zero_or_one i with h | h
  · rw [show 2 * i % 64 % 4 = 0 by omega, show (2 * i + 1) % 64 % 4 = 1 by omega, h]
    simp [Blake3.wordBytes, UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    omega
  · rw [show 2 * i % 64 % 4 = 2 by omega, show (2 * i + 1) % 64 % 4 = 3 by omega, h]
    simp [Blake3.wordBytes, UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    omega

end SolanaLift.Consensus.Hash
