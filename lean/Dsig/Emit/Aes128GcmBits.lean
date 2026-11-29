import Dsig.Emit.Aes128GcmDescriptor

/-! # Bit-level facts about the AES-128-GCM specification

Lemmas about `Dsig.Emit.Aes128Gcm`'s specification functions, used by
`Dsig.Emit.Aes128GcmSound`: bytes as eight bits (`byteVal`), `xtime` bit by bit, `sbox` stays a
byte, the bytes of a round (`aesRound_getD_mid`, `aesRound_getD_last`), the key schedule as the
unique solution of its byte recurrence (`eq_nextKey`), and Algorithm 1 bit by bit.
-/

namespace Dsig.Emit.Aes128Gcm

set_option autoImplicit false

/-! ## Bytes -/

theorem range8 : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide

theorem byteVal_eq (f : Nat → Bool) :
    byteVal f = (f 0).toNat + 2 * (f 1).toNat + 4 * (f 2).toNat + 8 * (f 3).toNat +
      16 * (f 4).toNat + 32 * (f 5).toNat + 64 * (f 6).toNat + 128 * (f 7).toNat := by
  simp only [byteVal, range8, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

theorem byteVal_lt (f : Nat → Bool) : byteVal f < 256 := by
  rw [byteVal_eq]
  have h := fun t => Bool.toNat_le (f t)
  have := h 0; have := h 1; have := h 2; have := h 3; have := h 4; have := h 5; have := h 6
  have := h 7
  omega

theorem byteVal_congr {f g : Nat → Bool} (h : ∀ t < 8, f t = g t) : byteVal f = byteVal g := by
  rw [byteVal_eq, byteVal_eq, h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide),
    h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide)]

theorem testBit_byteVal (f : Nat → Bool) (t : Nat) (ht : t < 8) : (byteVal f).testBit t = f t := by
  rw [byteVal_eq]
  have key : ∀ x0 x1 x2 x3 x4 x5 x6 x7 : Bool,
      ∀ t < 8, (x0.toNat + 2 * x1.toNat + 4 * x2.toNat + 8 * x3.toNat + 16 * x4.toNat +
        32 * x5.toNat + 64 * x6.toNat + 128 * x7.toNat).testBit t =
        [x0, x1, x2, x3, x4, x5, x6, x7].getD t false := by decide
  rw [key (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) t ht]
  have : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 := by omega
  rcases this with h | h | h | h | h | h | h | h <;> subst h <;> rfl

theorem byteVal_testBit : ∀ x < 256, byteVal x.testBit = x := by decide +kernel

theorem byte_ext {x y : Nat} (hx : x < 256) (hy : y < 256)
    (h : ∀ t < 8, x.testBit t = y.testBit t) : x = y := by
  rw [← byteVal_testBit x hx, ← byteVal_testBit y hy]
  exact byteVal_congr h

theorem eq_byteVal {x : Nat} {f : Nat → Bool} (hx : x < 256) (h : ∀ t < 8, x.testBit t = f t) :
    x = byteVal f :=
  byte_ext hx (byteVal_lt f) fun t ht => by rw [h t ht, testBit_byteVal f t ht]

theorem xor_lt256 {a b : Nat} (ha : a < 256) (hb : b < 256) : a ^^^ b < 256 :=
  Nat.xor_lt_two_pow (n := 8) ha hb

/-! ## `xtime`, `gmul`, `sbox` -/

theorem xtime_lt (a : Nat) : xtime a < 256 := by
  unfold xtime
  apply xor_lt256 (Nat.mod_lt _ (by decide))
  split <;> decide

theorem xtime_testBit : ∀ a < 256, ∀ t < 8, (xtime a).testBit t =
    ((t != 0 && a.testBit (t - 1)) ^^ (a.testBit 7 && (t == 0 || t == 1 || t == 3 || t == 4))) := by
  decide +kernel

theorem gmul_lt (a b : Nat) (ha : a < 256) : gmul a b < 256 := by
  unfold gmul
  suffices h : ∀ (l : List Nat) (acc : Nat × Nat), acc.1 < 256 → acc.2 < 256 →
      (l.foldl (fun (acc : Nat × Nat) i =>
        (if b.testBit i then acc.1 ^^^ acc.2 else acc.1, xtime acc.2)) acc).1 < 256 from
    h _ (0, a) (Nat.zero_lt_succ _) ha
  intro l
  induction l with
  | nil => intro acc h1 _; exact h1
  | cons i l ih =>
    intro acc h1 h2
    apply ih
    · show (if b.testBit i then acc.1 ^^^ acc.2 else acc.1) < 256
      split
      · exact xor_lt256 h1 h2
      · exact h1
    · exact xtime_lt _

theorem ginv_lt (a : Nat) : ginv a < 256 := by
  unfold ginv
  suffices h : ∀ (l : List Nat) (acc : Nat), acc < 256 → l.foldl gmul acc < 256 from h _ 1 (by decide)
  intro l
  induction l with
  | nil => intro acc h; exact h
  | cons x l ih => intro acc h; exact ih _ (gmul_lt acc x h)

theorem rotl8_lt (a k : Nat) : rotl8 a k < 256 := Nat.mod_lt _ (by decide)

theorem sbox_lt (a : Nat) : sbox a < 256 := by
  unfold sbox
  exact xor_lt256 (xor_lt256 (xor_lt256 (xor_lt256 (xor_lt256 (ginv_lt a) (rotl8_lt _ _))
    (rotl8_lt _ _)) (rotl8_lt _ _)) (rotl8_lt _ _)) (by decide)

theorem sboxTable_getD (x : Nat) (hx : x < 256) : sboxTable[x]?.getD 0 = sbox x := by
  simp [sboxTable, hx]

/-! ## Blocks -/

theorem mkBlock_length (f : Nat → Nat) : (mkBlock f).length = 16 := by simp [mkBlock]

theorem mkBlock_getD (f : Nat → Nat) (i : Nat) (hi : i < 16) : (mkBlock f).getD i 0 = f i := by
  simp [mkBlock, hi]

theorem mkBlock_congr {f g : Nat → Nat} (h : ∀ i < 16, f i = g i) : mkBlock f = mkBlock g :=
  List.map_congr_left fun i hi => h i (List.mem_range.mp hi)

theorem eq_mkBlock {l : List Nat} {f : Nat → Nat} (hl : l.length = 16)
    (h : ∀ i < 16, l.getD i 0 = f i) : l = mkBlock f := by
  apply List.ext_getElem (by rw [hl, mkBlock_length])
  intro i h1 h2
  have e1 : l.getD i 0 = l[i] := by simp [List.getD_eq_getElem?_getD, h1]
  have e2 := mkBlock_getD f i (by rw [hl] at h1; exact h1)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2] at e2
  rw [← e1, h i (by rw [hl] at h1; exact h1)]
  exact e2.symm

theorem xorBlock_getD (a b : List Nat) (i : Nat) (hi : i < 16) :
    (xorBlock a b).getD i 0 = a.getD i 0 ^^^ b.getD i 0 := mkBlock_getD _ i hi

theorem srIdx_lt (i : Nat) : srIdx i < 16 := Nat.mod_lt _ (by decide)

theorem colPos_lt (i q : Nat) (hi : i < 16) : colPos i q < 16 := by
  unfold colPos
  have := Nat.mod_lt (i % 4 + q) (show 4 > 0 by decide)
  omega

/-- The S-box output at the ShiftRows position of the byte `q` rows below `i`. -/
def roundIn (s : List Nat) (i q : Nat) : Nat := sbox (s.getD (srIdx (colPos i q)) 0)

theorem aesRound_getD_mid (s k : List Nat) (i : Nat) (hi : i < 16) :
    (aesRound false s k).getD i 0 =
      xtime (roundIn s i 0) ^^^ (xtime (roundIn s i 1) ^^^ roundIn s i 1) ^^^ roundIn s i 2 ^^^
        roundIn s i 3 ^^^ k.getD i 0 := by
  have e : ∀ q, (shiftRows (subBytes s)).getD (colPos i q) 0 = roundIn s i q := fun q => by
    rw [shiftRows, mkBlock_getD _ _ (colPos_lt i q hi), subBytes, mkBlock_getD _ _ (srIdx_lt _)]
    rfl
  simp only [aesRound, Bool.false_eq_true, ↓reduceIte]
  rw [xorBlock_getD _ _ i hi, mixColumns, mkBlock_getD _ _ hi,
    e 0, e 1, e 2, e 3]

theorem aesRound_getD_last (s k : List Nat) (i : Nat) (hi : i < 16) :
    (aesRound true s k).getD i 0 = sbox (s.getD (srIdx i) 0) ^^^ k.getD i 0 := by
  simp only [aesRound, ↓reduceIte]
  rw [xorBlock_getD _ _ i hi, shiftRows, mkBlock_getD _ _ hi, subBytes,
    mkBlock_getD _ _ (srIdx_lt _)]

/-! ## Key schedule -/

/-- The first `n` bytes of `nextKey k rc`. -/
def nkPre (k : List Nat) (rc n : Nat) : List Nat :=
  (List.range n).foldl (fun w i => w ++ [nextKeyByte k rc w i]) []

theorem nkPre_succ (k : List Nat) (rc n : Nat) :
    nkPre k rc (n + 1) = nkPre k rc n ++ [nextKeyByte k rc (nkPre k rc n) n] := by
  simp only [nkPre, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem nkPre_length (k : List Nat) (rc : Nat) : ∀ n, (nkPre k rc n).length = n
  | 0 => rfl
  | n + 1 => by rw [nkPre_succ, List.length_append, nkPre_length k rc n]; rfl

theorem nkPre_getD_succ (k : List Nat) (rc n j : Nat) (hj : j < n) :
    (nkPre k rc (n + 1)).getD j 0 = (nkPre k rc n).getD j 0 := by
  rw [nkPre_succ]
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by rw [nkPre_length]; exact hj)]

theorem nkPre_getD_mono (k : List Nat) (rc j n : Nat) (hj : j < n) :
    ∀ N, n ≤ N → (nkPre k rc N).getD j 0 = (nkPre k rc n).getD j 0
  | 0, h => absurd h (by omega)
  | N + 1, h => by
    by_cases hN : n = N + 1
    · rw [hN]
    · rw [nkPre_getD_succ k rc N j (by omega), nkPre_getD_mono k rc j n hj N (by omega)]

theorem nkPre_getD_self (k : List Nat) (rc i : Nat) :
    (nkPre k rc (i + 1)).getD i 0 = nextKeyByte k rc (nkPre k rc i) i := by
  rw [nkPre_succ]
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by rw [nkPre_length]; exact Nat.le_refl _), nkPre_length]
  simp

theorem nextKeyByte_congr (k : List Nat) (rc i : Nat) {w w' : List Nat}
    (h : ∀ j < i, w.getD j 0 = w'.getD j 0) : nextKeyByte k rc w i = nextKeyByte k rc w' i := by
  unfold nextKeyByte
  split
  · rfl
  · rw [h (i - 4) (by omega)]

theorem nextKey_eq_nkPre (k : List Nat) (rc : Nat) : nextKey k rc = nkPre k rc 16 := rfl

theorem nextKey_length (k : List Nat) (rc : Nat) : (nextKey k rc).length = 16 := nkPre_length k rc 16

theorem nextKey_getD (k : List Nat) (rc i : Nat) (hi : i < 16) :
    (nextKey k rc).getD i 0 = nextKeyByte k rc (nextKey k rc) i := by
  rw [nextKey_eq_nkPre, nkPre_getD_mono k rc i (i + 1) (by omega) 16 (by omega), nkPre_getD_self]
  exact nextKeyByte_congr k rc i fun j hj =>
    (nkPre_getD_mono k rc j i hj 16 (by omega)).symm

/-- A block satisfying the byte recurrence of the key schedule is the next round key. -/
theorem eq_nextKey {b k : List Nat} {rc : Nat} (hl : b.length = 16)
    (h : ∀ i < 16, b.getD i 0 = nextKeyByte k rc b i) : b = nextKey k rc := by
  have hall : ∀ n, ∀ i < n, i < 16 → b.getD i 0 = (nextKey k rc).getD i 0 := by
    intro n
    induction n with
    | zero => intro i hi; exact absurd hi (by omega)
    | succ n ih =>
      intro i hi hi16
      by_cases hin : i < n
      · exact ih i hin hi16
      · have : i = n := by omega
        subst this
        rw [h i hi16, nextKey_getD k rc i hi16]
        exact nextKeyByte_congr k rc i fun j hj => ih j hj (by omega)
  exact (eq_mkBlock hl fun i hi => hall 16 i hi hi).trans
    (eq_mkBlock (nextKey_length k rc) fun _ _ => rfl).symm

/-! ## GHASH -/

theorem blockBits_getD (b : List Nat) (k : Nat) (hk : k < 128) :
    (blockBits b).getD k false = (b.getD (k / 8) 0).testBit (7 - k % 8) := by
  simp [blockBits, hk]

theorem bitsBlock_getD (v : List Bool) (i : Nat) (hi : i < 16) :
    (bitsBlock v).getD i 0 = byteVal fun t => v.getD (8 * i + (7 - t)) false := mkBlock_getD _ i hi

theorem blockBits_bitsBlock (v : List Bool) (k : Nat) (hk : k < 128) :
    (blockBits (bitsBlock v)).getD k false = v.getD k false := by
  rw [blockBits_getD _ k hk, bitsBlock_getD _ _ (by omega),
    testBit_byteVal _ _ (by omega)]
  congr 1
  omega

theorem blockBits_xorBlock (a b : List Nat) (k : Nat) (hk : k < 128) :
    (blockBits (xorBlock a b)).getD k false =
      ((blockBits a).getD k false ^^ (blockBits b).getD k false) := by
  rw [blockBits_getD _ k hk, blockBits_getD _ k hk, blockBits_getD _ k hk,
    xorBlock_getD _ _ _ (by omega), Nat.testBit_xor]

theorem blockBits_zeroBlock (k : Nat) (hk : k < 128) : (blockBits zeroBlock).getD k false = false := by
  rw [blockBits_getD _ k hk, zeroBlock, mkBlock_getD _ _ (by omega)]
  exact Nat.zero_testBit _

theorem gfAdd_getD (x : Bool) (z v : List Bool) (k : Nat) (hk : k < 128) :
    (gfAdd x z v).getD k false = (z.getD k false ^^ (x && v.getD k false)) := by
  simp [gfAdd, hk]

theorem gfShift_getD (v : List Bool) (k : Nat) (hk : k < 128) :
    (gfShift v).getD k false =
      (((k != 0) && v.getD (k - 1) false) ^^ (v.getD 127 false && (k == 0 || k == 1 || k == 2 || k == 7))) := by
  simp [gfShift, hk]

theorem replicate_getD : ∀ n k : Nat, (List.replicate n false).getD k false = false
  | 0, _ => rfl
  | _ + 1, 0 => rfl
  | n + 1, k + 1 => replicate_getD n k

theorem gfState_succ (x y : List Bool) (i : Nat) :
    gfState x y (i + 1) = (gfAdd (x.getD i false) (gfState x y i).1 (gfState x y i).2,
      gfShift (gfState x y i).2) := rfl

theorem ghashY_succ (h xs : List Nat) (i : Nat) :
    ghashY h xs (i + 1) =
      bitsBlock (gfMul (blockBits (xorBlock (ghashY h xs i) (blockAt xs i))) (blockBits h)) := rfl

theorem ghashY_length (h xs : List Nat) : ∀ i, (ghashY h xs i).length = 16
  | 0 => mkBlock_length _
  | _ + 1 => mkBlock_length _

end Dsig.Emit.Aes128Gcm
