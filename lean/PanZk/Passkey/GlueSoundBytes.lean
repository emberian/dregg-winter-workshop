import PanZk.Passkey.GlueSoundRun

/-! # The glue's soundness theorem: bytes and words

The memory holds little-endian words; the relation reads byte strings. `byteN w j` is byte `j`
of `w`, and every byte string the theorem meets is read through `getD_wordsBytes` (byte `t` of
`wordsBytes ws` is byte `t % 8` of word `t / 8`) and `byteN_bytesWords` (byte `j` of word `i`
of `bytesWords bs` is byte `8 i + j` of `bs`). The rest are the word-level facts the checks of
`mismatch` need: the masks of the prefix check, the bits of the flags byte, the big-endian
counter and the five assembled message words. -/

namespace PanZk.Passkey.GlueSound

open PanZk.Pancake PanZk.Compile PanZk.Zkvm

set_option autoImplicit false

/-! ## Lists by `getD` -/

theorem getD_append_lt {α : Type} (l l' : List α) (t : Nat) (d : α) (h : t < l.length) :
    (l ++ l').getD t d = l.getD t d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_append_ge {α : Type} (l l' : List α) (t : Nat) (d : α) (h : l.length ≤ t) :
    (l ++ l').getD t d = l'.getD (t - l.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

theorem getD_take_lt {α : Type} (l : List α) (n t : Nat) (d : α) (h : t < n) :
    (l.take n).getD t d = l.getD t d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_take, h]

theorem getD_drop {α : Type} (l : List α) (n t : Nat) (d : α) :
    (l.drop n).getD t d = l.getD (n + t) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem getD_ge {α : Type} (l : List α) (t : Nat) (d : α) (h : l.length ≤ t) : l.getD t d = d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem getD_replicate {α : Type} (n t : Nat) (a : α) : (List.replicate n a).getD t a = a := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl

theorem ext_getD {α : Type} (l l' : List α) (d : α) (hl : l.length = l'.length)
    (h : ∀ t < l.length, l.getD t d = l'.getD t d) : l = l' := by
  apply List.ext_getElem hl
  intro t h1 h2
  have := h t h1
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
    List.getElem?_eq_getElem h2, Option.getD_some] at this
  exact this

theorem getD_pad (bs : List UInt8) (m t : Nat) : (bs ++ List.replicate m 0).getD t 0 = bs.getD t 0 := by
  by_cases h : t < bs.length
  · exact getD_append_lt _ _ _ _ h
  · rw [getD_append_ge _ _ _ _ (by omega), getD_replicate, getD_ge _ _ _ (by omega)]

/-! ## Bytes of words -/

/-- Byte `j` of a word, little-endian. -/
def byteN (w : Word) (j : Nat) : Nat := w.toNat / 256 ^ j % 256

theorem byteN_lt (w : Word) (j : Nat) : byteN w j < 256 := Nat.mod_lt _ (by omega)

theorem length_wordsBytes (ws : List Word) : (wordsBytes ws).length = 8 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [wordsBytes, List.flatMap_cons, List.length_append, List.length_map,
      List.length_range, List.length_cons] at ih ⊢
    rw [ih]
    omega

theorem wordsBytes_cons (w : Word) (ws : List Word) :
    wordsBytes (w :: ws) = (List.range 8).map (fun i => UInt8.ofNat (w.toNat / 256 ^ i % 256)) ++
      wordsBytes ws := by
  simp [wordsBytes, List.flatMap_cons]

theorem wordsBytes_append (ws ws' : List Word) :
    wordsBytes (ws ++ ws') = wordsBytes ws ++ wordsBytes ws' := by
  simp [wordsBytes, List.flatMap_append]

theorem getD_wordsBytes : ∀ (ws : List Word) (t : Nat),
    (wordsBytes ws).getD t 0 = UInt8.ofNat (byteN (ws.getD (t / 8) 0) (t % 8))
  | [], t => by simp [wordsBytes, byteN]
  | w :: ws, t => by
    rw [wordsBytes_cons]
    by_cases h : t < 8
    · rw [getD_append_lt _ _ _ _ (by simpa using h)]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h,
        Option.map_some, Option.getD_some, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h,
        List.getElem?_cons_zero, byteN]
    · rw [getD_append_ge _ _ _ _ (by simp; omega), getD_wordsBytes ws]
      simp only [List.length_map, List.length_range]
      obtain ⟨u, rfl⟩ : ∃ u, t = u + 8 := ⟨t - 8, by omega⟩
      rw [Nat.add_sub_cancel, show (u + 8) / 8 = u / 8 + 1 by omega,
        show (u + 8) % 8 = u % 8 by omega]
      rfl

/-- A little-endian base-256 numeral. -/
def horner : List Nat → Nat
  | [] => 0
  | b :: bs => b + 256 * horner bs

theorem horner_digit : ∀ (bs : List Nat), (∀ b ∈ bs, b < 256) → ∀ j, horner bs / 256 ^ j % 256 = bs.getD j 0
  | [], _, j => by simp [horner]
  | b :: bs, h, 0 => by
    have := h b List.mem_cons_self
    simp only [horner, Nat.pow_zero, Nat.div_one, List.getD_cons_zero]
    omega
  | b :: bs, h, j + 1 => by
    have hb := h b List.mem_cons_self
    have hd : (b + 256 * horner bs) / 256 = horner bs := by omega
    rw [horner, Nat.pow_succ', ← Nat.div_div_eq_div_mul, hd, List.getD_cons_succ]
    exact horner_digit bs (fun x hx => h x (List.mem_cons_of_mem b hx)) j

theorem horner_lt : ∀ (bs : List Nat), (∀ b ∈ bs, b < 256) → horner bs < 256 ^ bs.length
  | [], _ => by simp [horner]
  | b :: bs, h => by
    have hb := h b List.mem_cons_self
    have ih := horner_lt bs (fun x hx => h x (List.mem_cons_of_mem b hx))
    rw [horner, List.length_cons, Nat.pow_succ']
    have : 256 * horner bs + 256 ≤ 256 * 256 ^ bs.length := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ ih
    omega

theorem horner_snoc : ∀ (l : List Nat) (x : Nat), horner (l ++ [x]) = horner l + x * 256 ^ l.length
  | [], x => by simp [horner]
  | b :: l, x => by
    rw [List.cons_append, horner, horner, horner_snoc l x, List.length_cons, Nat.pow_succ,
      Nat.mul_add, Nat.add_assoc]
    congr 2
    rw [Nat.mul_comm 256, Nat.mul_assoc]

theorem foldl_horner (c : Nat → Nat) : ∀ n,
    (List.range n).foldl (fun acc k => acc + c k * 256 ^ k) 0 = horner ((List.range n).map c)
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.foldl_append, foldl_horner c n, List.map_append]
    simp only [List.foldl, List.map_cons, List.map_nil, horner_snoc, List.length_map, List.length_range]

theorem byteN_bytesWords (bs : List UInt8) (i j : Nat) (hj : j < 8) :
    byteN ((bytesWords bs).getD i 0) j = (bs.getD (8 * i + j) 0).toNat := by
  by_cases hi : i < (bs.length + 7) / 8
  · have : (bytesWords bs).getD i 0 = BitVec.ofNat 64
        ((List.range 8).foldl (fun acc k => acc + (bs.getD (8 * i + k) 0).toNat * 256 ^ k) 0) := by
      simp [bytesWords, List.getD_eq_getElem?_getD, List.getElem?_range hi]
    rw [this, foldl_horner]
    have hd : ∀ b ∈ (List.range 8).map (fun k => (bs.getD (8 * i + k) 0).toNat), b < 256 := by
      intro b hb
      simp only [List.mem_map] at hb
      obtain ⟨k, _, rfl⟩ := hb
      exact UInt8.toNat_lt _
    have hlt := horner_lt _ hd
    simp only [List.length_map, List.length_range] at hlt
    have hv : (BitVec.ofNat 64 (horner ((List.range 8).map fun k => (bs.getD (8 * i + k) 0).toNat))).toNat =
        horner ((List.range 8).map fun k => (bs.getD (8 * i + k) 0).toNat) := by
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by have : (256 : Nat) ^ 8 = 2 ^ 64 := rfl; omega)
    unfold byteN
    rw [hv, horner_digit _ hd j]
    simp [List.getD_eq_getElem?_getD, List.getElem?_range hj]
  · rw [getD_ge _ _ _ (by rw [length_bytesWords]; omega), getD_ge bs _ _ (by omega)]
    simp [byteN]

theorem byteN_wordsN (bs : List UInt8) (n i j : Nat) (hi : i < n) (hj : j < 8) :
    byteN ((wordsN bs n).getD i 0) j = (bs.getD (8 * i + j) 0).toNat := by
  rw [wordsN, getD_take_lt _ _ _ _ hi, byteN_bytesWords _ _ _ hj, getD_pad]

theorem length_wordsN (bs : List UInt8) (n : Nat) : (wordsN bs n).length = n := by
  simp only [wordsN, List.length_take, length_bytesWords, List.length_append, List.length_replicate]
  omega

/-- Byte `t` of the words of `bs`, read back. -/
theorem getD_wordsBytes_bytesWords (bs : List UInt8) (t : Nat) :
    (wordsBytes (bytesWords bs)).getD t 0 = bs.getD t 0 := by
  rw [getD_wordsBytes, byteN_bytesWords _ _ _ (Nat.mod_lt _ (by omega)),
    show 8 * (t / 8) + t % 8 = t by omega, UInt8.ofNat_toNat]

theorem getD_wordsBytes_wordsN (bs : List UInt8) (n t : Nat) (ht : t < 8 * n) :
    (wordsBytes (wordsN bs n)).getD t 0 = bs.getD t 0 := by
  rw [getD_wordsBytes, byteN_wordsN _ _ _ _ (by omega) (Nat.mod_lt _ (by omega)),
    show 8 * (t / 8) + t % 8 = t by omega, UInt8.ofNat_toNat]

/-- A 32-byte string through its four words. -/
theorem wordsBytes_bytesWords_32 (bs : List UInt8) (h : bs.length = 32) :
    wordsBytes (bytesWords bs) = bs := by
  apply ext_getD _ _ 0 (by rw [length_wordsBytes, length_bytesWords, h])
  intro t _
  exact getD_wordsBytes_bytesWords bs t

theorem wordsBytes_wordsN_32 (bs : List UInt8) (h : bs.length = 32) :
    wordsBytes (wordsN bs 4) = bs := by
  apply ext_getD _ _ 0 (by rw [length_wordsBytes, length_wordsN, h])
  intro t ht
  rw [length_wordsBytes, length_wordsN] at ht
  exact getD_wordsBytes_wordsN bs 4 t ht

end PanZk.Passkey.GlueSound
