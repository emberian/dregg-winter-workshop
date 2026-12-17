import PanZk.Solana.FoldFinish

/-!
# Shifting a byte stream by a dynamic offset

The chunk part keeps the last 65 bytes of the image in progress (`Fold.St.absorb`'s `tail`). The
bytes it needs start at a dynamic offset into a stream of words: the old tail, then the chunk's
data. `barrel` selects 19 consecutive words from a dynamic word offset, one stage per bit of the
offset (stage `n` moves the window by `2 ^ n` words when its bit is set); the two lowest bits of
the byte offset then move each word by two bytes and by one byte (`shiftLin`).

`barrel_sound`: the words a satisfying trace's barrel outputs are the stream words from the
offset. `shift_byte`: byte `t` of a word shifted by `m` bytes is byte `t + m` of the word or byte
`t + m - 4` of the next one.
-/

namespace PanZk.Solana.FoldStep

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open PanZk.Solana.Blake3 PanZk.Solana.Fold

set_option autoImplicit false

local notation "W" => SlabLin.word

/-! ## Bytes of words, bit by bit -/

theorem byteOf_testBit (v : UInt32) (t i : Nat) :
    (byteOf v t).toNat.testBit i = (decide (i < 8) && v.toNat.testBit (8 * t + i)) := by
  rw [byteOf_toNat, show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul, Nat.testBit_mod_two_pow,
    Nat.testBit_div_two_pow, Nat.add_comm i]

theorem lo32_testBit (x : Word) (n : Nat) : (lo32 x).toNat.testBit n = (decide (n < 32) && x.getLsbD n) := by
  rw [lo32_toNat, Nat.testBit_mod_two_pow, BitVec.testBit_toNat]

theorem byteOf_ext {u v : UInt32} {t t' : Nat}
    (h : ∀ i, i < 8 → u.toNat.testBit (8 * t + i) = v.toNat.testBit (8 * t' + i)) :
    byteOf u t = byteOf v t' := by
  apply UInt8.toNat_inj.1
  apply Nat.eq_of_testBit_eq
  intro i
  rw [byteOf_testBit, byteOf_testBit]
  by_cases hi : i < 8
  · simp [hi, h i hi]
  · simp [hi]

theorem srl32_bit (s : Nat) (hs : s < 32) (x : Word) (i : Nat) (hi : i < 32) :
    ((SlabShiftOp.srl32 (UInt8.ofNat s)).eval x).getLsbD i = (decide (s + i < 32) && x.getLsbD (s + i)) :=
  PanZk.Passkey.Sha256Slab.shrOp_bit s hs x i hi

theorem sll32_bit (s : Nat) (hs : s < 32) (x : Word) (i : Nat) (hi : i < 32) :
    ((SlabShiftOp.sll32 (UInt8.ofNat s)).eval x).getLsbD i = (decide (s ≤ i) && x.getLsbD (i - s)) := by
  show (if (UInt8.ofNat s).toNat ≥ 32 then 0#64 else
    BitVec.append ((BitVec.extractLsb' 32 32 x) <<< (UInt8.ofNat s).toNat)
      ((BitVec.extractLsb' 0 32 x) <<< (UInt8.ofNat s).toNat)).getLsbD i = _
  rw [PanZk.Passkey.Sha256Slab.u8_toNat s (by omega)]
  simp only [show ¬ s ≥ 32 by omega, ↓reduceIte]
  show (((BitVec.extractLsb' 32 32 x) <<< s) ++ ((BitVec.extractLsb' 0 32 x) <<< s)).getLsbD i = _
  rw [BitVec.getLsbD_append]
  simp only [hi, ↓reduceIte, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_extractLsb']
  by_cases h : i < s
  · simp [h, show ¬ s ≤ i by omega]
  · simp [h, show s ≤ i by omega, show i - s < 32 by omega]

/-- The word `x` moved down by `m` bytes, the low bytes of `y` filling the top. -/
def shiftLin (x y m : Nat) : SlabLin :=
  (SlabLin.shift x (.srl32 (UInt8.ofNat (8 * m)))).xor (SlabLin.shift y (.sll32 (UInt8.ofNat (32 - 8 * m))))

theorem shift_byte (w : Nat → BitVec 64) (x y m t : Nat) (hm : 0 < m ∧ m < 4) (ht : t < 4) :
    byteOf (lo32 ((shiftLin x y m).eval w)) t =
      if t + m < 4 then byteOf (lo32 (w x)) (t + m) else byteOf (lo32 (w y)) (t + m - 4) := by
  split <;> rename_i c <;> apply byteOf_ext <;> intro i hi <;>
    rw [lo32_testBit, lo32_testBit, shiftLin, eval_xor, eval_shift, eval_shift, BitVec.getLsbD_xor,
      srl32_bit (8 * m) (by omega) _ _ (by omega), sll32_bit (32 - 8 * m) (by omega) _ _ (by omega)]
  · simp only [show 8 * t + i < 32 by omega, show 8 * m + (8 * t + i) < 32 by omega,
      show ¬ 32 - 8 * m ≤ 8 * t + i by omega, show 8 * (t + m) + i < 32 by omega, decide_true,
      decide_false, Bool.true_and, Bool.false_and, Bool.xor_false, show 8 * m + (8 * t + i) = 8 * (t + m) + i by omega]
  · simp only [show 8 * t + i < 32 by omega, show ¬ 8 * m + (8 * t + i) < 32 by omega,
      show 32 - 8 * m ≤ 8 * t + i by omega, show 8 * (t + m - 4) + i < 32 by omega, decide_true,
      decide_false, Bool.true_and, Bool.false_and, Bool.false_xor,
      show 8 * t + i - (32 - 8 * m) = 8 * (t + m - 4) + i by omega]

theorem sll24_byte (w : Nat → BitVec 64) (x t : Nat) (ht : t < 4) :
    byteOf (lo32 ((SlabLin.shift x (.sll32 (UInt8.ofNat 24))).eval w)) t =
      if t = 3 then byteOf (lo32 (w x)) 0 else 0 := by
  split
  · rename_i e; subst e
    apply byteOf_ext; intro i hi
    rw [lo32_testBit, lo32_testBit, eval_shift, sll32_bit 24 (by decide) _ _ (by omega)]
    simp [show 8 * 3 + i < 32 by omega, show 24 ≤ 8 * 3 + i by omega, show 8 * 3 + i - 24 = i by omega,
      show i < 32 by omega]
  · apply UInt8.toNat_inj.1
    apply Nat.eq_of_testBit_eq
    intro i
    rw [byteOf_testBit, lo32_testBit, eval_shift]
    by_cases hi : i < 8
    · rw [sll32_bit 24 (by decide) _ _ (by omega)]
      simp [hi, show ¬ 24 ≤ 8 * t + i by omega]
    · simp [hi]

/-! ## The barrel -/

/-- Stages `n - 1 .. 0`: stage `k` moves the window of `2 ^ k + 19` words from `src` by `2 ^ k`
when bit 63 of word `sbw k` is set. Returns the rows and where the final 19 words are. -/
def barrel (sbw : Nat → Nat) : Nat → (Nat → Nat) → Nat → List SlabAndRow × (Nat → Nat)
  | 0, src, _ => ([], src)
  | n + 1, src, base =>
    let rest := barrel sbw n (fun j => base + j) (base + 2 ^ n + 19)
    ((List.range (2 ^ n + 19)).map (fun j => selRow (msk (sbw n)) (W (src (j + 2 ^ n))) (src j) (base + j))
      ++ rest.1, rest.2)

/-- Words used by `barrel sbw n` from its base. -/
def barrelWords : Nat → Nat
  | 0 => 0
  | n + 1 => 2 ^ n + 19 + barrelWords n

theorem barrel_sound (w : Nat → BitVec 64) (sbw : Nat → Nat) (Yv : Nat → Word) (q : Nat) :
    ∀ n src base off, (∀ k, k < n → top (w (sbw k)) = q.testBit k) →
      (∀ j, j < 2 ^ n + 19 → w (src j) = Yv (off + j)) →
      (∀ r ∈ (barrel sbw n src base).1, r.Sat w) →
      ∀ j, j < 19 → w ((barrel sbw n src base).2 j) = Yv (off + q % 2 ^ n + j) := by
  intro n
  induction n with
  | zero =>
    intro src base off _ hs _ j hj
    simp only [barrel, Nat.pow_zero, Nat.mod_one, Nat.add_zero]
    exact hs j (by omega)
  | succ n ih =>
    intro src base off hbit hs h j hj
    have hp := Nat.two_pow_pos n
    simp only [barrel, List.mem_append] at h ⊢
    have stage : ∀ j, j < 2 ^ n + 19 →
        w (base + j) = Yv (off + 2 ^ n * (if q.testBit n then 1 else 0) + j) := by
      intro j hj
      have := selRow_sound (h _ (.inl (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩))) (msk_mask w (sbw n))
      rw [this, eval_word, hbit n (by omega)]
      cases q.testBit n
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Nat.add_zero]; exact hs j (by omega)
      · simp only [↓reduceIte, Nat.mul_one]
        rw [hs (j + 2 ^ n) (by rw [Nat.pow_succ]; omega)]
        congr 1; omega
    have r := ih (fun j => base + j) (base + 2 ^ n + 19) (off + 2 ^ n * (if q.testBit n then 1 else 0))
      (fun k hk => hbit k (by omega)) stage (fun r hr => h r (.inr hr)) j hj
    have tb := Nat.toNat_testBit q n
    rw [r, Nat.mod_pow_succ, ← tb]
    cases q.testBit n <;> simp only [Bool.toNat_true, Bool.toNat_false, Bool.false_eq_true, ↓reduceIte,
      Nat.mul_one, Nat.mul_zero] <;> congr 1 <;> omega

end PanZk.Solana.FoldStep
