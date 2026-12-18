-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.SymSteps
import Dreggference.Evm.SymWord
import Dreggference.Evm.MemoryBytes

/-!
# When a frame state is the symbolic state

`Match env σ s` says that the Jaune frame state `s` is the symbolic state `σ` read in `env`: the
stack is the stack of expressions evaluated, every memory byte is the byte of the symbolic
writes, the memory sizes agree, the recipient's storage is the symbolic store, and where the
lifter knows the return data it is the environment's.

A `Data` is a byte string whose length does not depend on the environment (`Data.length_bytes`);
`Data.cat` and `Data.slice` are concatenation and slicing of its bytes (`Data.cat_bytes`,
`Data.slice_bytes`). `readData_bytes` states that the lifter's read of any memory range is the
bytes of the symbolic memory there, and `read_of_match` that it is Jaune's read.
-/

namespace Dreggference.Evm.Sym
open Jaune
set_option autoImplicit false

/-! ## Byte strings -/

theorem takeD_eq_map {α : Type} (d : α) : ∀ (n : Nat) (xs : List α),
    xs.takeD n d = (List.range n).map (fun k => xs.getD k d)
  | 0, _ => rfl
  | n + 1, xs => by
    rw [List.takeD_succ, takeD_eq_map d n, List.range_succ_eq_map, List.map_cons, List.map_map]
    cases xs with
    | nil => simp
    | cons x xs => simp [Function.comp_def]

theorem sliceD_eq_map {α : Type} (xs : List α) (m n : Nat) (d : α) :
    Jaune.List.sliceD xs m n d = (List.range n).map (fun k => xs.getD (m + k) d) := by
  unfold Jaune.List.sliceD
  rw [takeD_eq_map]
  apply List.map_congr_left
  intro k _
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem sliceD_add {α : Type} (xs : List α) (s l l' : Nat) (d : α) :
    Jaune.List.sliceD xs s l d ++ Jaune.List.sliceD xs (s + l) l' d =
      Jaune.List.sliceD xs s (l + l') d := by
  rw [sliceD_eq_map, sliceD_eq_map, sliceD_eq_map, List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro k _
  simp only [Function.comp, Nat.add_assoc]

theorem sliceD_drop_base {α : Type} (xs : List α) (b c n : Nat) (d : α) :
    Jaune.List.sliceD (xs.drop b) c n d = Jaune.List.sliceD xs (b + c) n d := by
  rw [sliceD_eq_map, sliceD_eq_map]
  apply List.map_congr_left
  intro k _
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_assoc]

theorem map_getD_range (l : List UInt8) :
    (List.range l.length).map (fun k => l.getD k 0) = l := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem h2, Option.getD_some]

theorem sliceD_full (xs : List UInt8) {n : Nat} (h : xs.length = n) : Jaune.List.sliceD xs 0 n 0 = xs := by
  rw [sliceD_eq_map, ← h]
  simpa using map_getD_range xs

/-- The bytes from `a` on, `l` of them, of a list at least `a` long. -/
theorem take_drop_eq_sliceD {α : Type} (xs : List α) {a : Nat} (h : a ≤ xs.length) (l : Nat) (d : α) :
    (xs.drop a).take l = Jaune.List.sliceD xs a (min l (xs.length - a)) d := by
  rw [sliceD_eq_map]
  apply List.ext_getElem
  · simp [Nat.min_def]
  · intro i h1 h2
    simp only [List.length_take, List.length_drop] at h1
    simp only [List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show a + i < xs.length by omega),
      Option.getD_some]

theorem sliceD_drop_take {α : Type} (xs : List α) (s : Nat) {n a : Nat} (h : a ≤ n) (l : Nat) (d : α) :
    ((Jaune.List.sliceD xs s n d).drop a).take l = Jaune.List.sliceD xs (s + a) (min l (n - a)) d := by
  rw [sliceD_eq_map, sliceD_eq_map]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.length_take, List.length_drop, List.length_map, List.length_range] at h1
    simp only [List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range,
      Nat.add_assoc]

/-- The bytes `[a, a + l)` of a piece of `n` bytes followed by more. -/
theorem piece_drop_take {P Q : List UInt8} {n : Nat} (hP : P.length = n) (a l : Nat) :
    ((P ++ Q).drop a).take l =
      if n ≤ a then (Q.drop (a - n)).take l else (P.drop a).take l ++ Q.take (l - (n - a)) := by
  split
  · rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, hP]
  · rw [List.drop_append_of_le_length (by omega), List.take_append, List.length_drop, hP]

theorem Data.length_bytes (env : Env) : (d : Data) → (d.bytes env).length = d.size
  | .nil => rfl
  | .cons w ws => by
    show ((w.eval env).toBytes ++ ws.bytes env).length = 32 + ws.size
    rw [List.length_append, U256.length_toBytes, Data.length_bytes env ws]
  | .part e s l ws => by
    show (Jaune.List.sliceD _ s l 0 ++ ws.bytes env).length = l + ws.size
    rw [List.length_append, Jaune.List.sliceD, List.length_takeD, Data.length_bytes env ws]
  | .cd b o l ws => by
    show (Jaune.List.sliceD _ _ l 0 ++ ws.bytes env).length = l + ws.size
    rw [List.length_append, Jaune.List.sliceD, List.length_takeD, Data.length_bytes env ws]
  | .lit bs ws => by
    show (bs ++ ws.bytes env).length = bs.length + ws.size
    rw [List.length_append, Data.length_bytes env ws]
  | .rd j o l ws => by
    show (Jaune.List.sliceD _ o l 0 ++ ws.bytes env).length = l + ws.size
    rw [List.length_append, Jaune.List.sliceD, List.length_takeD, Data.length_bytes env ws]
  | .zeros l ws => by
    show (List.replicate l 0 ++ ws.bytes env).length = l + ws.size
    rw [List.length_append, List.length_replicate, Data.length_bytes env ws]
  | .mem h c o l ws => by
    show ((List.range l).map _ ++ ws.bytes env).length = l + ws.size
    rw [List.length_append, List.length_map, List.length_range, Data.length_bytes env ws]

theorem Data.wordPart_bytes (env : Env) (e : Expr) (s l : Nat) (ws : Data) :
    (Data.wordPart e s l ws).bytes env = Jaune.List.sliceD (e.eval env).toBytes s l 0 ++ ws.bytes env := by
  unfold Data.wordPart
  split
  · rename_i h
    obtain ⟨rfl, rfl⟩ := h
    show (e.eval env).toBytes ++ _ = _
    rw [sliceD_full _ (U256.length_toBytes _)]
  · rfl

theorem Data.mkPart_bytes (env : Env) (e : Expr) (s l : Nat) (ws : Data) :
    (Data.mkPart e s l ws).bytes env = Jaune.List.sliceD (e.eval env).toBytes s l 0 ++ ws.bytes env := by
  unfold Data.mkPart
  split
  · rename_i h
    subst h
    rw [sliceD_eq_map]
    rfl
  · split
    · rename_i e' s' l' ws'
      split
      · rename_i h
        obtain ⟨rfl, rfl⟩ := h
        rw [Data.wordPart_bytes, ← sliceD_add, List.append_assoc]
        rfl
      · exact Data.wordPart_bytes env e s l _
    · exact Data.wordPart_bytes env e s l _

theorem Data.mkCd_bytes (env : Env) (b : Expr) (o l : Nat) (ws : Data) :
    (Data.mkCd b o l ws).bytes env =
      env.ctx.calldata.sliceD ((b.eval env).toNat + o) l 0 ++ ws.bytes env := by
  unfold Data.mkCd
  split
  · rename_i h
    subst h
    rw [sliceD_eq_map]
    rfl
  · split
    · rename_i b' o' l' ws'
      split
      · rename_i h
        obtain ⟨rfl, rfl⟩ := h
        show Jaune.List.sliceD _ _ (l + l') 0 ++ _ = _ ++ (Jaune.List.sliceD _ (_ + (o + l)) l' 0 ++ _)
        rw [← Nat.add_assoc, ← sliceD_add, List.append_assoc]
      · rfl
    · rfl

theorem Data.mkRd_bytes (env : Env) (j o l : Nat) (ws : Data) :
    (Data.mkRd j o l ws).bytes env = (env.rd j).sliceD o l 0 ++ ws.bytes env := by
  unfold Data.mkRd
  split
  · rename_i h
    subst h
    rw [sliceD_eq_map]
    rfl
  · split
    · rename_i j' o' l' ws'
      split
      · rename_i h
        obtain ⟨rfl, rfl⟩ := h
        show Jaune.List.sliceD _ o (l + l') 0 ++ _ = _ ++ (Jaune.List.sliceD _ (o + l) l' 0 ++ _)
        rw [← sliceD_add, List.append_assoc]
      · rfl
    · rfl

theorem Data.mkLit_bytes (env : Env) (bs : List UInt8) (ws : Data) :
    (Data.mkLit bs ws).bytes env = bs ++ ws.bytes env := by
  unfold Data.mkLit
  split
  · rfl
  · split
    · show (_ ++ _) ++ _ = _ ++ (_ ++ _)
      rw [List.append_assoc]
    · rfl

theorem Data.mkMem_bytes (env : Env) (h : Mem) (c : Expr) (o l : Nat) (ws : Data) :
    (Data.mkMem h c o l ws).bytes env =
      (List.range l).map (fun k => h.byte env ((c.eval env).toNat + o + k)) ++ ws.bytes env := by
  unfold Data.mkMem
  split
  · rename_i h0
    subst h0
    rfl
  · rfl

/-- The bytes `[a, a + l)` of a list given by its byte function. -/
theorem map_range_drop_take {α : Type} (f : Nat → α) {n a : Nat} (h : a ≤ n) (l : Nat) :
    (((List.range n).map f).drop a).take l = (List.range (min l (n - a))).map (fun k => f (a + k)) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range]

theorem Data.mkZeros_bytes (env : Env) (l : Nat) (ws : Data) :
    (Data.mkZeros l ws).bytes env = List.replicate l 0 ++ ws.bytes env := by
  unfold Data.mkZeros
  split
  · rename_i h
    subst h
    rfl
  · split
    · show List.replicate _ _ ++ _ = _ ++ (_ ++ _)
      rw [List.replicate_add, List.append_assoc]
    · rfl

theorem Data.cat_bytes (env : Env) : (a b : Data) → (a.cat b).bytes env = a.bytes env ++ b.bytes env
  | .nil, _ => rfl
  | .cons w ws, b => by
    show (w.eval env).toBytes ++ (ws.cat b).bytes env = ((w.eval env).toBytes ++ ws.bytes env) ++ _
    rw [Data.cat_bytes env ws b, List.append_assoc]
  | .part e s l ws, b => by
    show (Data.mkPart e s l (ws.cat b)).bytes env = (_ ++ ws.bytes env) ++ _
    rw [Data.mkPart_bytes, Data.cat_bytes env ws b, List.append_assoc]
  | .cd c o l ws, b => by
    show (Data.mkCd c o l (ws.cat b)).bytes env = (_ ++ ws.bytes env) ++ _
    rw [Data.mkCd_bytes, Data.cat_bytes env ws b, List.append_assoc]
  | .lit bs ws, b => by
    show (Data.mkLit bs (ws.cat b)).bytes env = (_ ++ ws.bytes env) ++ _
    rw [Data.mkLit_bytes, Data.cat_bytes env ws b, List.append_assoc]
  | .rd j o l ws, b => by
    show (Data.mkRd j o l (ws.cat b)).bytes env = (_ ++ ws.bytes env) ++ _
    rw [Data.mkRd_bytes, Data.cat_bytes env ws b, List.append_assoc]
  | .zeros l ws, b => by
    show (Data.mkZeros l (ws.cat b)).bytes env = (_ ++ ws.bytes env) ++ _
    rw [Data.mkZeros_bytes, Data.cat_bytes env ws b, List.append_assoc]
  | .mem h c o l ws, b => by
    show (Data.mkMem h c o l (ws.cat b)).bytes env = (_ ++ ws.bytes env) ++ _
    rw [Data.mkMem_bytes, Data.cat_bytes env ws b, List.append_assoc]

theorem Data.slice_bytes (env : Env) : (d : Data) → (a l : Nat) →
    (d.slice a l).bytes env = ((d.bytes env).drop a).take l
  | .nil, a, l => by
    unfold Data.slice
    split <;> simp [Data.bytes]
  | .cons w ws, a, l => by
    by_cases hl : l = 0
    · subst hl; simp [Data.slice, Data.bytes]
    · unfold Data.slice
      rw [if_neg hl]
      dsimp only
      show _ = (((w.eval env).toBytes ++ ws.bytes env).drop a).take l
      rw [piece_drop_take (U256.length_toBytes _)]
      by_cases h : 32 ≤ a
      · simp only [h, ↓reduceIte]; rw [Data.slice_bytes env ws]
      · simp only [h, ↓reduceIte]
        split
        · rename_i h'
          obtain ⟨rfl, hl⟩ := h'
          show (w.eval env).toBytes ++ (ws.slice 0 (l - 32)).bytes env = _
          rw [Data.slice_bytes env ws, List.drop_zero, List.drop_zero,
            List.take_of_length_le (show ((w.eval env).toBytes).length ≤ l by
              rw [U256.length_toBytes]; exact hl)]
        · rw [Data.mkPart_bytes, Data.slice_bytes env ws, List.drop_zero,
            take_drop_eq_sliceD _ (by rw [U256.length_toBytes]; omega) l 0, U256.length_toBytes]
  | .part e s n ws, a, l => by
    by_cases hl : l = 0
    · subst hl; simp [Data.slice, Data.bytes]
    · unfold Data.slice
      rw [if_neg hl]
      dsimp only
      show _ = ((Jaune.List.sliceD (e.eval env).toBytes s n 0 ++ ws.bytes env).drop a).take l
      rw [piece_drop_take (by rw [Jaune.List.sliceD, List.length_takeD])]
      by_cases h : n ≤ a
      · simp only [h, ↓reduceIte]; rw [Data.slice_bytes env ws]
      · simp only [h, ↓reduceIte]
        rw [Data.mkPart_bytes, Data.slice_bytes env ws, List.drop_zero,
          sliceD_drop_take _ _ (by omega)]
  | .cd c o n ws, a, l => by
    by_cases hl : l = 0
    · subst hl; simp [Data.slice, Data.bytes]
    · unfold Data.slice
      rw [if_neg hl]
      dsimp only
      show _ = ((Jaune.List.sliceD env.ctx.calldata ((c.eval env).toNat + o) n 0 ++ ws.bytes env).drop a).take l
      rw [piece_drop_take (by rw [Jaune.List.sliceD, List.length_takeD])]
      by_cases h : n ≤ a
      · simp only [h, ↓reduceIte]; rw [Data.slice_bytes env ws]
      · simp only [h, ↓reduceIte]
        rw [Data.mkCd_bytes, Data.slice_bytes env ws, List.drop_zero, sliceD_drop_take _ _ (by omega),
          Nat.add_assoc]
  | .lit bs ws, a, l => by
    by_cases hl : l = 0
    · subst hl; simp [Data.slice, Data.bytes]
    · unfold Data.slice
      rw [if_neg hl]
      dsimp only
      show _ = ((bs ++ ws.bytes env).drop a).take l
      rw [piece_drop_take rfl]
      by_cases h : bs.length ≤ a
      · simp only [h, ↓reduceIte]; rw [Data.slice_bytes env ws]
      · simp only [h, ↓reduceIte]
        rw [Data.mkLit_bytes, Data.slice_bytes env ws, List.drop_zero]
  | .rd j o n ws, a, l => by
    by_cases hl : l = 0
    · subst hl; simp [Data.slice, Data.bytes]
    · unfold Data.slice
      rw [if_neg hl]
      dsimp only
      show _ = ((Jaune.List.sliceD (env.rd j) o n 0 ++ ws.bytes env).drop a).take l
      rw [piece_drop_take (by rw [Jaune.List.sliceD, List.length_takeD])]
      by_cases h : n ≤ a
      · simp only [h, ↓reduceIte]; rw [Data.slice_bytes env ws]
      · simp only [h, ↓reduceIte]
        rw [Data.mkRd_bytes, Data.slice_bytes env ws, List.drop_zero, sliceD_drop_take _ _ (by omega)]
  | .zeros n ws, a, l => by
    by_cases hl : l = 0
    · subst hl; simp [Data.slice, Data.bytes]
    · unfold Data.slice
      rw [if_neg hl]
      dsimp only
      show _ = ((List.replicate n 0 ++ ws.bytes env).drop a).take l
      rw [piece_drop_take List.length_replicate]
      by_cases h : n ≤ a
      · simp only [h, ↓reduceIte]; rw [Data.slice_bytes env ws]
      · simp only [h, ↓reduceIte]
        rw [Data.mkZeros_bytes, Data.slice_bytes env ws, List.drop_zero, List.drop_replicate,
          List.take_replicate]
  | .mem h c o n ws, a, l => by
    by_cases hl : l = 0
    · subst hl; simp [Data.slice, Data.bytes]
    · unfold Data.slice
      rw [if_neg hl]
      dsimp only
      show _ = (((List.range n).map (fun k => h.byte env ((c.eval env).toNat + o + k)) ++
        ws.bytes env).drop a).take l
      rw [piece_drop_take (by rw [List.length_map, List.length_range])]
      by_cases ha : n ≤ a
      · simp only [ha, ↓reduceIte]; rw [Data.slice_bytes env ws]
      · simp only [ha, ↓reduceIte]
        rw [Data.mkMem_bytes, Data.slice_bytes env ws, List.drop_zero, map_range_drop_take _ (by omega)]
        congr 1
        apply List.map_congr_left
        intro k _
        congr 1
        omega

theorem wordOf_eval (env : Env) (d : Data) : (wordOf d).eval env = Bytes.toU256 (d.bytes env) := by
  unfold wordOf
  split
  · show _ = Bytes.toU256 (_ ++ [])
    rw [List.append_nil, U256.toU256_toBytes]
  · show _ = Bytes.toU256 (_ ++ [])
    rw [List.append_nil]; rfl
  · rfl
  · rename_i bs
    split
    · rename_i h
      show _ = Bytes.toU256 (bs ++ [])
      rw [List.append_nil, Bytes.toU256_eq bs (by omega)]
      rfl
    · rfl
  · rfl

/-! ## The symbolic memory -/

/-- The bytes of a write at a literal offset over base zero. -/
theorem Mem.byte_write_zero (env : Env) (h : Mem) (o : Nat) (d : Data) (j : Nat) :
    (Mem.write h (.lit 0) o d).byte env j =
      if o ≤ j ∧ j < o + d.size then (d.bytes env).getD (j - o) 0 else h.byte env j := by
  simp only [Mem.byte, Expr.eval, toU256_zero_toNat, Nat.zero_add, Data.length_bytes]

/-- **The lifter's read at a literal offset is the bytes of the symbolic memory there.** -/
theorem readLit_bytes (env : Env) : ∀ (h : Mem) (off len : Nat),
    (readLit h off len).bytes env = (List.range len).map (fun k => h.byte env (off + k))
  | .zero, off, len => by
    show (Data.mkZeros len .nil).bytes env = _
    rw [Data.mkZeros_bytes]
    apply List.ext_getElem
    · simp [Data.bytes]
    · intro i h1 h2
      simp [Mem.byte, Data.bytes]
  | .entry b, off, len => by
    show (Data.mkMem _ _ off len .nil).bytes env = _
    rw [Data.mkMem_bytes]
    simp [Data.bytes, Expr.eval, toU256_zero_toNat]
  | .write h c o d, off, len => by
    unfold readLit
    split
    · split
      · rename_i hl
        subst hl
        rfl
      · rename_i hl
        split
        · rename_i hdis
          rw [readLit_bytes env h off len]
          apply List.map_congr_left
          intro k hk
          have hk' := List.mem_range.mp hk
          rw [Mem.byte_write_zero, if_neg (by omega)]
        · rename_i hov
          dsimp only
          rw [Data.cat_bytes, Data.cat_bytes, readLit_bytes env h, readLit_bytes env h,
            Data.slice_bytes, take_drop_eq_sliceD _ (by rw [Data.length_bytes]; omega), sliceD_eq_map,
            Data.length_bytes]
          have hsplit : len = (max off o - off) + ((min (off + len) (o + d.size) - max off o) +
              (off + len - min (off + len) (o + d.size))) := by omega
          conv => rhs; rw [hsplit]
          simp only [List.range_add, List.map_append, List.map_map]
          congr 1
          · apply List.map_congr_left
            intro k hk
            have hk' := List.mem_range.mp hk
            rw [Mem.byte_write_zero, if_neg (by omega)]
          congr 1
          · rw [show min (min (off + len) (o + d.size) - max off o) (d.size - (max off o - o)) =
              min (off + len) (o + d.size) - max off o by omega]
            apply List.map_congr_left
            intro k hk
            have hk' := List.mem_range.mp hk
            simp only [Function.comp]
            rw [Mem.byte_write_zero, if_pos (by omega)]
            congr 1
            omega
          · apply List.map_congr_left
            intro k hk
            have hk' := List.mem_range.mp hk
            simp only [Function.comp]
            rw [Mem.byte_write_zero, if_neg (by omega)]
            congr 1
            omega
    · rw [Data.mkMem_bytes]
      simp [Data.bytes, Expr.eval, toU256_zero_toNat]
  | .copy h c s o l, off, len => by
    show (Data.mkMem _ _ off len .nil).bytes env = _
    rw [Data.mkMem_bytes]
    simp [Data.bytes, Expr.eval, toU256_zero_toNat]

/-- The lifter's read at a computed offset is the bytes of the symbolic memory there. -/
theorem readSym_bytes (env : Env) (h : Mem) (x : Expr) (len : Nat) :
    (readSym h x len).bytes env = (List.range len).map (fun k => h.byte env ((x.eval env).toNat + k)) := by
  unfold readSym
  split
  · rw [Data.mkZeros_bytes]
    apply List.ext_getElem
    · simp [Data.bytes]
    · intro i h1 h2
      simp [Mem.byte, Data.bytes]
  · rename_i h' c d
    split
    · rename_i hc
      obtain ⟨rfl, hle⟩ := hc
      rw [Data.slice_bytes, List.drop_zero]
      have hlen := Data.length_bytes env d
      apply List.ext_getElem
      · simp; omega
      · intro i h1 h2
        simp only [List.length_map, List.length_range] at h2
        simp only [List.getElem_take, List.getElem_map, List.getElem_range, Mem.byte, Nat.add_zero]
        rw [if_pos (by omega), Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega), Option.getD_some]
    · rw [Data.mkMem_bytes]
      simp [Data.bytes]
  · rw [Data.mkMem_bytes]
    simp [Data.bytes]

/-- **The lifter's read of a memory range is the bytes of the symbolic memory there.** -/
theorem readAt_bytes (env : Env) (h : Mem) (x : Expr) (len : Nat) :
    (readAt h x len).bytes env = (List.range len).map (fun k => h.byte env ((x.eval env).toNat + k)) := by
  unfold readAt
  split
  · rw [readLit_bytes]
    simp only [Expr.eval, lit_toNat]
  · exact readSym_bytes env h _ len

theorem readAt_size (env : Env) (h : Mem) (x : Expr) (len : Nat) : (readAt h x len).size = len := by
  rw [← Data.length_bytes env, readAt_bytes, List.length_map, List.length_range]

theorem Size.eval_grow (env : Env) (s : Size) (x : Expr) (l : Nat) :
    (s.grow x l).eval env = memorySizeAfterAccess (s.eval env) (x.eval env).toNat l := by
  unfold Size.grow
  split
  · rename_i hl
    subst hl
    simp [memorySizeAfterAccess]
  · split
    · simp only [Size.eval, Expr.eval, lit_toNat]
    · rfl

theorem Size.eval_grows (env : Env) : ∀ (s : Size) (rs : List (Expr × Nat)),
    (s.grows rs).eval env = memorySizeAfterAccesses (s.eval env) (rs.map fun r => ((r.1.eval env).toNat, r.2))
  | _, [] => rfl
  | s, (x, l) :: rs => by
    show ((s.grow x l).grows rs).eval env = _
    rw [Size.eval_grows env _ rs, Size.eval_grow]
    rfl

theorem Size.eval_growR (env : Env) (s : Size) (x l : Expr) :
    (s.growR x l).eval env = memorySizeAfterAccess (s.eval env) (x.eval env).toNat (l.eval env).toNat := by
  unfold Size.growR
  split
  · rw [Size.eval_grow]; simp only [Expr.eval, lit_toNat]
  · rfl

/-- The range a memory read of a length word is: `Mem.range`. -/
theorem Mem.range_length (env : Env) (h : Mem) (x l : Expr) :
    (Mem.range env h x l).length = (l.eval env).toNat := by
  simp [Mem.range]

structure Match (env : Env) (σ : SymState) (s : Frame.State) : Prop where
  stack : s.machine.stack = σ.stack.map (Expr.eval env)
  len : σ.stack.length ≤ 1024
  mem : mb s.machine.memory = σ.mem.byte env
  size : s.machine.memory.size = σ.msize.eval env
  aligned : 32 ∣ σ.msize.eval env
  /-- Until a message call has run, the recipient's storage is the symbolic store. -/
  store : σ.called = false →
    ∀ k, (Jaune.State.get s.world.state env.ctx.recipient).storage.get k = σ.store.eval env k
  /-- Where the lifter knows the return data, it is the environment's, shorter than `W`. -/
  rd : ∀ j, σ.rd = some j → s.machine.returnData = env.rd j ∧ (env.rd j).length < W

/-- Every frame state that is `σ` runs from `σ`'s program counter as `k` does, wherever `k`
describes the run (`Res.Agrees`). -/
def Cont (env : Env) (σ : SymState) (k : Tree) : Prop :=
  ∀ s, Match env σ s → (Res.of (Frame.run ⟨σ.pc, env.ctx, s⟩)).Agrees (k.run env (strip s))

/-! ## One instruction as one node -/

/-- The node `f` ends the frame at `σ`'s instruction on `s`: whatever follows it, the node's run
is Jaune's run of the frame. -/
def Ends (env : Env) (σ : SymState) (f : Tree → Tree) (s : Frame.State) : Prop :=
  ∀ k, (f k).run env (strip s) = Res.of (Frame.run ⟨σ.pc, env.ctx, s⟩)

/-- **The node `f` is `σ`'s instruction, followed by `σ'`.** On every frame state that is `σ`,
either the node ends the frame as Jaune's run does, or the frame's next state (`frameNext`) is a
state `s'` at `σ'`'s program counter and: where `G s'` holds, `s'` is `σ'` and the node goes on as
its continuation does from `s'`; where it fails, the node does not describe the run. `G` is what
the node reads of the environment at the instruction's observations (for the instructions that
observe nothing, `True`). The backward statement `Lifts.cont` and the forward one (the frame's
next state is `σ'` wherever the environment's observations are the run's) are both read off it. -/
def Lifts (env : Env) (σ : SymState) (f : Tree → Tree) (σ' : SymState)
    (G : Frame.State → Prop := fun _ => True) : Prop :=
  ∀ s, Match env σ s → Ends env σ f s ∨
    ∃ s', frameNext ⟨σ.pc, env.ctx, s⟩ = some ⟨σ'.pc, env.ctx, s'⟩ ∧
      (G s' → Match env σ' s' ∧ ∀ k, (f k).run env (strip s) = k.run env (strip s')) ∧
      (¬ G s' → ∀ k, (f k).run env (strip s) = .off)

theorem Lifts.cont {env : Env} {σ σ' : SymState} {f : Tree → Tree} {G : Frame.State → Prop}
    (h : Lifts env σ f σ' G) {k : Tree} (hk : Cont env σ' k) : Cont env σ (f k) := by
  intro s hm
  rcases h s hm with he | ⟨s', hn, hg, hng⟩
  · exact Res.Agrees.of_eq (he k).symm
  · by_cases hG : G s'
    · obtain ⟨hm', heq⟩ := hg hG
      rw [heq k, frameNext_run hn]
      exact hk s' hm'
    · rw [hng hG k]
      exact .off _

/-- An instruction that observes nothing. -/
theorem Lifts.pure {env : Env} {σ σ' : SymState} {f : Tree → Tree}
    (h : ∀ s, Match env σ s → Ends env σ f s ∨
      ∃ s', frameNext ⟨σ.pc, env.ctx, s⟩ = some ⟨σ'.pc, env.ctx, s'⟩ ∧ Match env σ' s' ∧
        ∀ k, (f k).run env (strip s) = k.run env (strip s')) : Lifts env σ f σ' := by
  intro s hm
  rcases h s hm with he | ⟨s', hn, hm', heq⟩
  · exact Or.inl he
  · exact Or.inr ⟨s', hn, fun _ => ⟨hm', heq⟩, fun h => absurd trivial h⟩

/-- A leaf: on every frame state that is `σ` the tree's run is Jaune's run of the frame. -/
def Final (env : Env) (σ : SymState) (t : Tree) : Prop :=
  ∀ s, Match env σ s → t.run env (strip s) = Res.of (Frame.run ⟨σ.pc, env.ctx, s⟩)

theorem Final.cont {env : Env} {σ : SymState} {t : Tree} (h : Final env σ t) : Cont env σ t :=
  fun s hm => Res.Agrees.of_eq (h s hm).symm

/-- Guards before a node: the tree either does not describe the run, or `D` holds and the guards
are passed; and where `D` holds they are passed. -/
def Guarded (env : Env) (g : Tree → Tree) (D : Prop) : Prop :=
  ∀ k e, ((g k).run env e = .off ∨ (D ∧ (g k).run env e = k.run env e)) ∧
    (D → (g k).run env e = k.run env e)

theorem Guarded.id (env : Env) : Guarded env id True :=
  fun _ _ => ⟨Or.inr ⟨trivial, rfl⟩, fun _ => rfl⟩

theorem Guarded.cont {env : Env} {g : Tree → Tree} {D : Prop} (hg : Guarded env g D)
    {σ : SymState} {k : Tree} (hk : D → Cont env σ k) : Cont env σ (g k) := by
  intro s hm
  rcases (hg k (strip s)).1 with h | ⟨hD, h⟩
  · rw [h]; exact .off _
  · rw [h]; exact hk hD s hm

/-! ## Jaune's memory and the symbolic memory -/

/-- **Jaune's read of a memory range is the lifter's read** (`readAt`), for a memory whose
bytes are the symbolic memory's. -/
theorem read_of_match {env : Env} {σ : SymState} {m : Machine} (hm : mb m.memory = σ.mem.byte env)
    (x : Expr) (len : Nat) : (m.memory.read (x.eval env).toNat len).1 = (readAt σ.mem x len).bytes env := by
  rw [read_eq, hm, readAt_bytes]

/-- Jaune's read of a range, as the first `len` bytes of the words that cover it (`span`). -/
theorem read_of_match_span {env : Env} {σ : SymState} {m : Machine}
    (hm : mb m.memory = σ.mem.byte env) (x : Expr) (len : Nat) :
    (m.memory.read (x.eval env).toNat len).1 = ((readAt σ.mem x (span len)).bytes env).take len := by
  rw [read_eq, hm, readAt_bytes, ← List.map_take, List.take_range,
    Nat.min_eq_left (by unfold span; omega)]

/-- The same, as the array slice a frame's memory read is. -/
theorem sliceD_of_match {env : Env} {σ : SymState} {s : Frame.State} (hm : Match env σ s)
    (x : Expr) (len : Nat) :
    Jaune.Array.sliceD s.machine.memory.data (x.eval env).toNat len 0 = (readAt σ.mem x len).bytes env :=
  read_of_match hm.mem x len

/-- Writing a byte string's bytes at an offset word is writing it to the symbolic memory. -/
theorem mb_write_data {env : Env} {h : Mem} {m : Memory} (hm : mb m = h.byte env)
    (x : Expr) (d : Data) : mb (m.write (x.eval env).toNat (d.bytes env)) = (h.put x d).byte env := by
  funext j
  rw [mb_write, hm]
  simp only [Mem.put, Mem.byte, offBase_toNat]

/-- Jaune's read of a range of a length word is the symbolic memory's range (`Mem.range`). -/
theorem read_of_match_range {env : Env} {σ : SymState} {m : Machine}
    (hm : mb m.memory = σ.mem.byte env) (x l : Expr) :
    (m.memory.read (x.eval env).toNat (l.eval env).toNat).1 = Mem.range env σ.mem x l := by
  rw [read_eq, hm]; rfl

/-- **Writing a copy's bytes is the symbolic copy.** Jaune writes the byte string `bs` at the
destination word `c`; where `bs` has the source's count of bytes and its bytes are the source's
from the offset word `o` on, the memory's bytes are `Mem.copy`'s. -/
theorem mb_write_copy {env : Env} {h : Mem} {m : Memory} (hm : mb m = h.byte env)
    (c : Expr) (s : Src) (o l : Expr) (bs : Bytes)
    (hlen : bs.length = s.count env (l.eval env).toNat)
    (hbs : ∀ q, q < bs.length → bs.getD q 0 = s.byte env (h.byte env) ((o.eval env).toNat + q)) :
    mb (m.write (c.eval env).toNat bs) = (Mem.copy h c s o l).byte env := by
  funext j
  rw [mb_write, hm]
  simp only [Mem.byte, hlen]
  split
  · rename_i hj
    rw [hbs _ (by rw [hlen]; omega)]
  · rfl

/-! ## Stripped states -/

theorem strip_setGas_eq {s t : Frame.State} {g : Nat}
    (hw : t.world = s.world) (hs : t.substate = s.substate) (ht : t.trail = s.trail)
    (hg : t.machine.gasLeft = g) (hsg : t.machine.stateGas = s.machine.stateGas)
    (hrd : t.machine.returnData = s.machine.returnData) :
    strip t = setGas (strip s) g := by
  obtain ⟨⟨st, me, gl, sg, rd⟩, w, sub, tr⟩ := s
  obtain ⟨⟨st', me', gl', sg', rd'⟩, w', sub', tr'⟩ := t
  simp only at hw hs ht hg hsg hrd
  subst hw hs ht hg hsg hrd
  rfl

end Dreggference.Evm.Sym
