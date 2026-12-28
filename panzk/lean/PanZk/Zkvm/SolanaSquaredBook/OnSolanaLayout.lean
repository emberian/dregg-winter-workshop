-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.OnSolanaPut
import PanZk.Zkvm.MlDsaBook.ShakeBridge

/-!
# The records in the sponge input are the ones the put reads

A hash read pairs a cell with its XOR neighbour. A sequential byte read
instead uses the next cell. They agree at even pointers, which the
12-cell record stride preserves. The four header blocks occupy eight
cells and all one-byte flags follow the final record.
-/

namespace PanZk.Zkvm.SolanaSquared.Book.Keep

open PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.MlDsaBook (arrBytes wd wordByte w64_add)

set_option autoImplicit false

theorem word_bytes (x : Word) :
    wordBytes x = (List.range 8).map (wordByte x) := by
  have h (n v : Nat) : leBytes n v = PanZk.Bushel.PqSmartWallet.le n v := by
    induction n generalizing v with
    | zero => rfl
    | succ n ih =>
      rw [leBytes, PanZk.Bushel.PqSmartWallet.le, ih]
      congr 1
      apply UInt8.toNat_inj.mp
      simp [UInt8.toNat_ofNat']
  rw [wordBytes, h]
  apply List.ext_getElem
  · simp [PanZk.Bushel.PqSmartWallet.le_length]
  intro i hi hj
  have small : i < 8 := by simpa using hj
  have eq := MlDsaBook.wordByte_le8 x i small
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at eq
  simpa only [List.getElem_map, List.getElem_range] using eq

private theorem cells_append (mem : Heap) (p : Word) (n k : Nat) :
    arrBytes mem p (16 * n + k) =
      arrBytes mem p (16 * n) ++ arrBytes mem (p + w64 n) k := by
  simp only [arrBytes, List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, wd,
    show (16 * n + i) % 8 = i % 8 by omega,
    show (16 * n + i) / 8 % 2 = i / 8 % 2 by omega,
    show (16 * n + i) / 8 / 2 = n + i / 8 / 2 by omega,
    w64_add, BitVec.add_assoc]

private theorem one_cell (mem : Heap) (p : Word) :
    arrBytes mem p 16 = wordBytes (mem p).1 ++ wordBytes (mem p).2 := by
  rw [word_bytes, word_bytes, arrBytes, show 16 = 8 + 8 from rfl, List.range_add, List.map_append, List.map_map]
  congr 1
  · apply List.map_congr_left
    intro i hi
    have small := List.mem_range.mp hi
    simp [wd, Nat.div_eq_of_lt small, Nat.mod_eq_of_lt small, w64]
  · apply List.map_congr_left
    intro i hi
    have small := List.mem_range.mp hi
    simp [wd, show (8 + i) / 8 = 1 by omega, show (8 + i) % 8 = i by omega, w64]

private theorem neighbour (p : Word) (even : p.toNat % 2 = 0) : p ^^^ 1#64 = p + 1#64 := by
  have hd : (p.toNat ^^^ 1) / 2 ^ 1 = p.toNat / 2 ^ 1 ^^^ 1 / 2 ^ 1 := Nat.xor_div_two_pow
  have hm : (p.toNat ^^^ 1) % 2 ^ 1 = p.toNat % 2 ^ 1 ^^^ 1 % 2 ^ 1 := Nat.xor_mod_two_pow
  rw [show 1 / 2 ^ 1 = 0 from rfl, Nat.xor_zero] at hd
  rw [show p.toNat % 2 ^ 1 = 0 from even, Nat.zero_xor] at hm
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_xor, BitVec.toNat_add, show (1#64).toNat = 1 from rfl]
  have := p.isLt
  omega

theorem block_bytes (mem : Heap) (p : Word) (even : p.toNat % 2 = 0) :
    arrBytes mem p 32 = dgBytes (recAt mem p) := by
  rw [show 32 = 16 * 1 + 16 from rfl, cells_append, Nat.mul_one, one_cell, one_cell]
  simp only [dgBytes, recAt, neighbour p even, Dg.words, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.append_assoc, show w64 1 = 1#64 from rfl]

private theorem advance (p : Word) (n : Nat) (even : p.toNat % 2 = 0) :
    (p + w64 (2 * n)).toNat % 2 = 0 := by
  simp only [BitVec.toNat_add, w64, BitVec.toNat_ofNat]
  omega

private theorem blocks_append (mem : Heap) (p : Word) (k : Nat) (even : p.toNat % 2 = 0) :
    arrBytes mem p (32 + k) = dgBytes (recAt mem p) ++ arrBytes mem (p + 2#64) k := by
  rw [show 32 = 16 * 2 from rfl, cells_append]
  rw [show 16 * 2 = 32 from rfl, block_bytes mem p even]
  rfl

theorem record_bytes (mem : Heap) (p : Word) (even : p.toNat % 2 = 0) :
    arrBytes mem p 192 = blocksBytes (vkRecordAt mem p) := by
  have next (q : Word) (h : q.toNat % 2 = 0) : (q + 2#64).toNat % 2 = 0 := advance q 1 h
  have h1 := next p even
  have h2 := next _ h1
  have h3 := next _ h2
  have h4 := next _ h3
  have h5 := next _ h4
  rw [show 192 = 32 + (32 + (32 + (32 + (32 + 32)))) from rfl,
    blocks_append _ _ _ even, blocks_append _ _ _ h1, blocks_append _ _ _ h2,
    blocks_append _ _ _ h3, blocks_append _ _ _ h4, block_bytes _ _ h5]
  simp only [blocksBytes, vkRecordAt, List.flatMap_cons, List.flatMap_nil, List.append_nil, BitVec.add_assoc]
  <;> rfl

/-- The put loop visits consecutive records, starting after the header. -/
def RowsAt (mem : Heap) : Word → List Entry → Prop
  | _, [] => True
  | p, e :: es => e.record = vkRecordAt mem p ∧ RowsAt mem (p + 12#64) es

private theorem RowsAt.section {mem : Heap} {p : Word} {es : List Entry} (h : RowsAt mem p es)
    (even : p.toNat % 2 = 0) :
    arrBytes mem p (192 * es.length) = es.flatMap (fun e => blocksBytes e.record) := by
  induction es generalizing p with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨eq, rest⟩ := h
    rw [List.length_cons, show 192 * (es.length + 1) = 16 * 12 + 192 * es.length by omega,
      cells_append, List.flatMap_cons, eq]
    have next : (p + 12#64).toNat % 2 = 0 := advance p 6 even
    rw [show 16 * 12 = 192 from rfl, record_bytes mem p even, show w64 12 = 12#64 from rfl, ih rest next]

/-- The flag tail begins after all the records. The header and rows use
the same base pointer as the sponge. No alignment premise on individual
row addresses is needed. -/
theorem stream_bytes {mem : Heap} {p : Word} {es : List Entry} (even : p.toNat % 2 = 0)
    (rows : RowsAt mem (p + 8#64) es)
    (flags : arrBytes mem (p + 8#64 + w64 (12 * es.length)) es.length = es.map (fun e => flagByte e.new)) :
    arrBytes mem p (128 + 193 * es.length) =
      keptBytes (recAt mem p) (recAt mem (p + 2#64)) (recAt mem (p + 4#64)) (recAt mem (p + 6#64)) es := by
  have next (q : Word) (h : q.toNat % 2 = 0) : (q + 2#64).toNat % 2 = 0 := advance q 1 h
  have h1 := next p even
  have h2 := next _ h1
  have h3 := next _ h2
  have head : arrBytes mem p (16 * 8) =
      blocksBytes [recAt mem p, recAt mem (p + 2#64), recAt mem (p + 4#64), recAt mem (p + 6#64)] := by
    rw [show 16 * 8 = 32 + (32 + (32 + 32)) from rfl, blocks_append _ _ _ even, blocks_append _ _ _ h1,
      blocks_append _ _ _ h2, block_bytes _ _ h3]
    simp only [blocksBytes, List.flatMap_cons, List.flatMap_nil, List.append_nil, BitVec.add_assoc]
    <;> rfl
  rw [show 128 + 193 * es.length = 16 * 8 + (16 * (12 * es.length) + es.length) by omega,
    cells_append, cells_append, head, show w64 8 = 8#64 from rfl, flags,
    show 16 * (12 * es.length) = 192 * es.length by omega, rows.section (advance p 4 even),
    keptBytes, List.append_assoc]

#assert_std_axioms word_bytes block_bytes record_bytes stream_bytes

end PanZk.Zkvm.SolanaSquared.Book.Keep
