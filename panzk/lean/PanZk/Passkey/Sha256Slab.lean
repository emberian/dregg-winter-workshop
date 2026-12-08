import Dsig.Compiler.SlabDsl
import PanZk.Zkvm.Sha256XorAnd

/-! # The SHA-256 compression function as `SlabCircuit` AND rows

A 32-bit value lives in the low half of a 64-bit witness word (`u`). The rotations and shifts of
SHA-256 are the half-word `SlabShiftOp`s `rotr32` and `srl32`, which act on the low half alone;
addition modulo `2^32` is the 64-bit carry row of `Dsig.Compiler.SlabDsl` (`carryRow`), whose sum
agrees with the 32-bit sum on the low half. Nothing constrains the high halves, and no statement
here mentions them.

One compression occupies `regionWords = 936` consecutive words from a base `b` and costs
`48 * 4 + 64 * 11 + 8 * 2 = 912` AND rows (`compressRows`):

| words | content |
|---|---|
| `b + t`, `t < 64` | message schedule `W_t`; the first 16 are the block |
| `b + 64 + 3 n + k` | the three carry words of schedule step `n < 48` |
| `b + 208 + j`, `j < 68` | `A_j`: round `t` has `a, b, c, d = A_(t+3), A_(t+2), A_(t+1), A_t` |
| `b + 276 + j`, `j < 68` | `E_j`: round `t` has `e, f, g, h = E_(t+3), E_(t+2), E_(t+1), E_t` |
| `b + 344 + 9 t + k` | round `t`: `e ∧ (f ⊕ g)`, `(a ⊕ b) ∧ (b ⊕ c)`, seven carry words |
| `b + 920 + i`, `i < 8` | the output chaining value |
| `b + 928 + i` | the carry word of output addition `i` |

`compressRows_sound`: when the rows hold, the output words are `sha256Compress` of the words
`sIdx b 0 i` (the input chaining value) and `b + j`, `j < 16` (the block). `sha256Compress` is
`Dsig.Emit.RealCrypto.sha256Compress`, the function `PanZk.Passkey.sha256` iterates. -/

namespace PanZk.Passkey.Sha256Slab

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open Dsig.Emit.RealCrypto (rotr bigSigma0 bigSigma1 smallSigma0 smallSigma1 chF majF shaK
  schedPrefix scheduleList roundStep roundState sha256Compress)
open PanZk.Zkvm.Sha256XorAnd (rotr_bit shr_bit chF_eq majF_eq schedPrefix_length getD_append_left
  getD_append_right getD_of_length_le)

set_option autoImplicit false

/-! ## The 32-bit value of a word -/

/-- The 32-bit value a witness word carries: its low half. -/
def u (x : BitVec 64) : UInt32 := UInt32.ofBitVec (x.setWidth 32)

theorem u_bit (x : BitVec 64) (i : Nat) (hi : i < 32) : (u x).toBitVec.getLsbD i = x.getLsbD i := by
  show (x.setWidth 32).getLsbD i = _
  rw [BitVec.getLsbD_setWidth, decide_eq_true hi, Bool.true_and]

theorem u32_ext {a b : UInt32} (h : ∀ i, i < 32 → a.toBitVec.getLsbD i = b.toBitVec.getLsbD i) :
    a = b :=
  UInt32.toBitVec_inj.1 (BitVec.eq_of_getLsbD_eq h)

theorem u_xor (x y : BitVec 64) : u (x ^^^ y) = u x ^^^ u y := by
  apply u32_ext
  intro i hi
  rw [UInt32.toBitVec_xor, BitVec.getLsbD_xor, u_bit _ _ hi, u_bit _ _ hi, u_bit _ _ hi,
    BitVec.getLsbD_xor]

theorem u_and (x y : BitVec 64) : u (x &&& y) = u x &&& u y := by
  apply u32_ext
  intro i hi
  rw [UInt32.toBitVec_and, BitVec.getLsbD_and, u_bit _ _ hi, u_bit _ _ hi, u_bit _ _ hi,
    BitVec.getLsbD_and]

theorem u_add (x y : BitVec 64) : u (x + y) = u x + u y := by
  apply UInt32.toBitVec_inj.1
  show (x + y).setWidth 32 = x.setWidth 32 + y.setWidth 32
  exact BitVec.setWidth_add x y (by decide)

theorem u_ofNat (k : Nat) : u (BitVec.ofNat 64 k) = UInt32.ofNat k := by
  apply UInt32.toBitVec_inj.1
  show (BitVec.ofNat 64 k).setWidth 32 = BitVec.ofNat 32 k
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-! ## Half-word rotation and shift -/

theorem u8_toNat (k : Nat) (hk : k < 256) : (UInt8.ofNat k).toNat = k := by
  show (BitVec.ofNat 8 k).toNat = k
  rw [BitVec.toNat_ofNat]
  omega

/-- Rotate each half right by `r`. -/
def rotOp (r : Nat) : SlabShiftOp := .rotr32 (UInt8.ofNat r)

/-- Shift each half right by `r`. -/
def shrOp (r : Nat) : SlabShiftOp := .srl32 (UInt8.ofNat r)

theorem rotOp_bit (r : Nat) (hr : r < 32) (x : BitVec 64) (i : Nat) (hi : i < 32) :
    ((rotOp r).eval x).getLsbD i = x.getLsbD ((i + r) % 32) := by
  show (BitVec.append ((BitVec.extractLsb' 32 32 x).rotateRight ((UInt8.ofNat r).toNat % 32))
    ((BitVec.extractLsb' 0 32 x).rotateRight ((UInt8.ofNat r).toNat % 32))).getLsbD i = _
  rw [u8_toNat r (by omega), Nat.mod_eq_of_lt hr]
  show (((BitVec.extractLsb' 32 32 x).rotateRight r) ++
    ((BitVec.extractLsb' 0 32 x).rotateRight r)).getLsbD i = _
  rw [BitVec.getLsbD_append]
  simp only [hi]
  rw [BitVec.getLsbD_rotateRight, Nat.mod_eq_of_lt hr]
  by_cases hc : i < 32 - r
  · simp only [hc, ↓reduceIte, BitVec.getLsbD_extractLsb']
    have h1 : r + i < 32 := by omega
    have h2 : (i + r) % 32 = r + i := by omega
    simp [h1, h2]
  · simp only [hc, ↓reduceIte, BitVec.getLsbD_extractLsb']
    have h1 : i - (32 - r) < 32 := by omega
    have h2 : (i + r) % 32 = i - (32 - r) := by omega
    simp [h1, h2, hi]

theorem rotOp_u (r : Nat) (hr : r < 32) (x : BitVec 64) :
    u ((rotOp r).eval x) = rotr (u x) (UInt32.ofNat r) := by
  apply u32_ext
  intro i hi
  rw [rotr_bit _ r hr i hi, u_bit _ _ hi, u_bit _ _ (Nat.mod_lt _ (by decide)), rotOp_bit r hr x i hi]

theorem shrOp_bit (r : Nat) (hr : r < 32) (x : BitVec 64) (i : Nat) (hi : i < 32) :
    ((shrOp r).eval x).getLsbD i = (decide (r + i < 32) && x.getLsbD (r + i)) := by
  show (if (UInt8.ofNat r).toNat ≥ 32 then 0#64 else
    BitVec.append ((BitVec.extractLsb' 32 32 x) >>> (UInt8.ofNat r).toNat)
      ((BitVec.extractLsb' 0 32 x) >>> (UInt8.ofNat r).toNat)).getLsbD i = _
  rw [u8_toNat r (by omega)]
  simp only [show ¬ r ≥ 32 by omega, ↓reduceIte]
  show (((BitVec.extractLsb' 32 32 x) >>> r) ++ ((BitVec.extractLsb' 0 32 x) >>> r)).getLsbD i = _
  rw [BitVec.getLsbD_append]
  simp only [hi]
  rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb']
  simp

theorem shrOp_u (r : Nat) (hr : r < 32) (x : BitVec 64) :
    u ((shrOp r).eval x) = u x >>> UInt32.ofNat r := by
  apply u32_ext
  intro i hi
  rw [shr_bit _ r hr i, u_bit _ _ hi, shrOp_bit r hr x i hi]
  show _ = (x.setWidth 32).getLsbD (r + i)
  rw [BitVec.getLsbD_setWidth]

/-! ## Linear forms -/

/-- Word `i`. -/
abbrev wd (i : Nat) : SlabLin := SlabLin.word i

/-- Word `i`, each half rotated right by `r`. -/
def rot (i r : Nat) : SlabLin := SlabLin.shift i (rotOp r)

/-- Word `i`, each half shifted right by `r`. -/
def shr (i r : Nat) : SlabLin := SlabLin.shift i (shrOp r)

theorem rot_u (w : Nat → BitVec 64) (i r : Nat) (hr : r < 32) :
    u ((rot i r).eval w) = rotr (u (w i)) (UInt32.ofNat r) := by
  rw [rot, eval_shift, rotOp_u r hr]

theorem shr_u (w : Nat → BitVec 64) (i r : Nat) (hr : r < 32) :
    u ((shr i r).eval w) = u (w i) >>> UInt32.ofNat r := by
  rw [shr, eval_shift, shrOp_u r hr]

def bigS0L (i : Nat) : SlabLin := ((rot i 2).xor (rot i 13)).xor (rot i 22)
def bigS1L (i : Nat) : SlabLin := ((rot i 6).xor (rot i 11)).xor (rot i 25)
def smallS0L (i : Nat) : SlabLin := ((rot i 7).xor (rot i 18)).xor (shr i 3)
def smallS1L (i : Nat) : SlabLin := ((rot i 17).xor (rot i 19)).xor (shr i 10)

theorem bigS0L_u (w : Nat → BitVec 64) (i : Nat) : u ((bigS0L i).eval w) = bigSigma0 (u (w i)) := by
  rw [bigS0L, eval_xor, eval_xor, u_xor, u_xor, rot_u w i 2 (by decide), rot_u w i 13 (by decide),
    rot_u w i 22 (by decide)]
  rfl

theorem bigS1L_u (w : Nat → BitVec 64) (i : Nat) : u ((bigS1L i).eval w) = bigSigma1 (u (w i)) := by
  rw [bigS1L, eval_xor, eval_xor, u_xor, u_xor, rot_u w i 6 (by decide), rot_u w i 11 (by decide),
    rot_u w i 25 (by decide)]
  rfl

theorem smallS0L_u (w : Nat → BitVec 64) (i : Nat) :
    u ((smallS0L i).eval w) = smallSigma0 (u (w i)) := by
  rw [smallS0L, eval_xor, eval_xor, u_xor, u_xor, rot_u w i 7 (by decide), rot_u w i 18 (by decide),
    shr_u w i 3 (by decide)]
  rfl

theorem smallS1L_u (w : Nat → BitVec 64) (i : Nat) :
    u ((smallS1L i).eval w) = smallSigma1 (u (w i)) := by
  rw [smallS1L, eval_xor, eval_xor, u_xor, u_xor, rot_u w i 17 (by decide), rot_u w i 19 (by decide),
    shr_u w i 10 (by decide)]
  rfl

/-! ## Addition modulo `2^32` -/

/-- Word `c` holds the carries of `a + b`. -/
def addRow (a b : SlabLin) (c : Nat) : SlabAndRow := carryRow a b SlabLin.zero c

/-- `a + b`, given the carry word `c` of `addRow a b c`. -/
def sumLin (a b : SlabLin) (c : Nat) : SlabLin := (a.xor b).xor (sl1 c)

theorem addRow_sum {a b : SlabLin} {c : Nat} {w : Nat → BitVec 64} (h : (addRow a b c).Sat w) :
    (sumLin a b c).eval w = a.eval w + b.eval w := by
  have hs := (carryRow_spec (cin := SlabLin.zero) (fun i hi => zero_bits i hi) h).2
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, sumLin, eval_xor, eval_xor, eval_sl1]
  simpa [eval_zero] using hs

theorem addRow_u {a b : SlabLin} {c : Nat} {w : Nat → BitVec 64} (h : (addRow a b c).Sat w) :
    u ((sumLin a b c).eval w) = u (a.eval w) + u (b.eval w) := by
  rw [addRow_sum h, u_add]

/-- A row `(x ∧ y) ⊕ z = 0` says `z = x ∧ y`. -/
theorem andRow_eq {x y z : SlabLin} {w : Nat → BitVec 64} (h : (SlabAndRow.mk x y z).Sat w) :
    z.eval w = x.eval w &&& y.eval w :=
  (BitVec.xor_eq_zero_iff.1 h).symm

/-! ## Layout of one compression -/

/-- Words one compression occupies. -/
def regionWords : Nat := 936

/-- Schedule word `W_t`. -/
def wIdx (b t : Nat) : Nat := b + t
/-- Carry word `k < 3` of schedule step `n < 48`. -/
def scIdx (b n k : Nat) : Nat := b + 64 + 3 * n + k
def aIdx (b j : Nat) : Nat := b + 208 + j
def eIdx (b j : Nat) : Nat := b + 276 + j
/-- Temporary `k < 9` of round `t < 64`. -/
def rtIdx (b t k : Nat) : Nat := b + 344 + 9 * t + k
/-- Output chaining word `i < 8`. -/
def oIdx (b i : Nat) : Nat := b + 920 + i
/-- Carry word of output addition `i < 8`. -/
def ocIdx (b i : Nat) : Nat := b + 928 + i

/-- Working variable `i` (`a .. h` are `0 .. 7`) entering round `t`. -/
def sIdx (b t : Nat) : Nat → Nat
  | 0 => aIdx b (t + 3)
  | 1 => aIdx b (t + 2)
  | 2 => aIdx b (t + 1)
  | 3 => aIdx b t
  | 4 => eIdx b (t + 3)
  | 5 => eIdx b (t + 2)
  | 6 => eIdx b (t + 1)
  | _ => eIdx b t

/-! ## Message schedule -/

def sched1 (b n : Nat) : SlabLin := sumLin (smallS1L (wIdx b (n + 14))) (wd (wIdx b (n + 9))) (scIdx b n 0)
def sched2 (b n : Nat) : SlabLin := sumLin (sched1 b n) (smallS0L (wIdx b (n + 1))) (scIdx b n 1)
def sched3 (b n : Nat) : SlabLin := sumLin (sched2 b n) (wd (wIdx b n)) (scIdx b n 2)

/-- `W_(n+16) = σ1(W_(n+14)) + W_(n+9) + σ0(W_(n+1)) + W_n`. -/
def schedRows (b n : Nat) : List SlabAndRow :=
  [addRow (smallS1L (wIdx b (n + 14))) (wd (wIdx b (n + 9))) (scIdx b n 0),
   addRow (sched1 b n) (smallS0L (wIdx b (n + 1))) (scIdx b n 1),
   addRow (sched2 b n) (wd (wIdx b n)) (scIdx b n 2),
   SlabAndRow.eqLin (wd (wIdx b (n + 16))) (sched3 b n)]

theorem schedRows_sound (b n : Nat) (w : Nat → BitVec 64) (h : ∀ r ∈ schedRows b n, r.Sat w) :
    u (w (wIdx b (n + 16))) =
      smallSigma1 (u (w (wIdx b (n + 14)))) + u (w (wIdx b (n + 9))) +
        smallSigma0 (u (w (wIdx b (n + 1)))) + u (w (wIdx b n)) := by
  have r1 := addRow_u (h (addRow (smallS1L (wIdx b (n + 14))) (wd (wIdx b (n + 9))) (scIdx b n 0))
    (by simp [schedRows]))
  have r2 := addRow_u (h (addRow (sched1 b n) (smallS0L (wIdx b (n + 1))) (scIdx b n 1))
    (by simp [schedRows]))
  have r3 := addRow_u (h (addRow (sched2 b n) (wd (wIdx b n)) (scIdx b n 2)) (by simp [schedRows]))
  have r4 := (eqLin_sat_iff w _ _).1
    (h (SlabAndRow.eqLin (wd (wIdx b (n + 16))) (sched3 b n)) (by simp [schedRows]))
  rw [eval_word] at r4
  rw [r4, sched3, r3, sched2, r2, sched1, r1, eval_word, eval_word, smallS1L_u, smallS0L_u]

/-- The schedule words are `schedPrefix` of the block. -/
theorem sched_sound (b : Nat) (w : Nat → BitVec 64) (M : Vector UInt32 16)
    (hM : ∀ (j : Nat) (h : j < 16), u (w (wIdx b j)) = M[j]) :
    ∀ n, (∀ m, m < n → ∀ r ∈ schedRows b m, r.Sat w) →
      ∀ j, j < 16 + n → u (w (wIdx b j)) = (schedPrefix M n).getD j 0
  | 0 => by
    intro _ j hj
    have := hM j (by omega)
    simpa [schedPrefix, List.getD_eq_getElem?_getD, hj] using this
  | n + 1 => by
    intro hrows j hj
    have ih := sched_sound b w M hM n (fun m hm => hrows m (by omega))
    have hlen := schedPrefix_length M n
    simp only [schedPrefix]
    by_cases hj' : j < 16 + n
    · rw [getD_append_left (by omega)]
      exact ih j hj'
    · have hj16 : j = n + 16 := by omega
      subst hj16
      rw [getD_append_right (by omega)]
      simp only [hlen, show n + 16 - (16 + n) = 0 by omega, List.getD_cons_zero]
      rw [schedRows_sound b n w (hrows n (by omega)), ih (n + 14) (by omega), ih (n + 9) (by omega),
        ih (n + 1) (by omega), ih n (by omega)]

/-! ## Rounds -/

/-- `Ch(e, f, g) = g ⊕ (e ∧ (f ⊕ g))`, the product in temporary 0. -/
def chL (b t : Nat) : SlabLin := (wd (rtIdx b t 0)).xor (wd (eIdx b (t + 1)))
/-- `Maj(a, b, c) = b ⊕ ((a ⊕ b) ∧ (b ⊕ c))`, the product in temporary 1. -/
def majL (b t : Nat) : SlabLin := (wd (rtIdx b t 1)).xor (wd (aIdx b (t + 2)))
/-- The round constant `K_t`. -/
def kL (t : Nat) : SlabLin := SlabLin.const (BitVec.ofNat 64 (shaK.getD t 0))

def rx1 (b t : Nat) : SlabLin := sumLin (wd (eIdx b t)) (bigS1L (eIdx b (t + 3))) (rtIdx b t 2)
def rx2 (b t : Nat) : SlabLin := sumLin (rx1 b t) (chL b t) (rtIdx b t 3)
def rx3 (b t : Nat) : SlabLin := sumLin (rx2 b t) (kL t) (rtIdx b t 4)
/-- `T1 = h + Σ1(e) + Ch(e, f, g) + K_t + W_t`. -/
def t1L (b t : Nat) : SlabLin := sumLin (rx3 b t) (wd (wIdx b t)) (rtIdx b t 5)
/-- `T2 = Σ0(a) + Maj(a, b, c)`. -/
def t2L (b t : Nat) : SlabLin := sumLin (bigS0L (aIdx b (t + 3))) (majL b t) (rtIdx b t 6)
def newAL (b t : Nat) : SlabLin := sumLin (t1L b t) (t2L b t) (rtIdx b t 7)
def newEL (b t : Nat) : SlabLin := sumLin (wd (aIdx b t)) (t1L b t) (rtIdx b t 8)

def chRow (b t : Nat) : SlabAndRow :=
  ⟨wd (eIdx b (t + 3)), (wd (eIdx b (t + 2))).xor (wd (eIdx b (t + 1))), wd (rtIdx b t 0)⟩
def majRow (b t : Nat) : SlabAndRow :=
  ⟨(wd (aIdx b (t + 3))).xor (wd (aIdx b (t + 2))), (wd (aIdx b (t + 2))).xor (wd (aIdx b (t + 1))),
    wd (rtIdx b t 1)⟩

/-- Round `t`: `A_(t+4) = T1 + T2` and `E_(t+4) = A_t + T1`. -/
def roundRows (b t : Nat) : List SlabAndRow :=
  [chRow b t, majRow b t,
   addRow (wd (eIdx b t)) (bigS1L (eIdx b (t + 3))) (rtIdx b t 2),
   addRow (rx1 b t) (chL b t) (rtIdx b t 3),
   addRow (rx2 b t) (kL t) (rtIdx b t 4),
   addRow (rx3 b t) (wd (wIdx b t)) (rtIdx b t 5),
   addRow (bigS0L (aIdx b (t + 3))) (majL b t) (rtIdx b t 6),
   addRow (t1L b t) (t2L b t) (rtIdx b t 7),
   addRow (wd (aIdx b t)) (t1L b t) (rtIdx b t 8),
   SlabAndRow.eqLin (wd (aIdx b (t + 4))) (newAL b t),
   SlabAndRow.eqLin (wd (eIdx b (t + 4))) (newEL b t)]

theorem chL_u (b t : Nat) (w : Nat → BitVec 64) (h : (chRow b t).Sat w) :
    u ((chL b t).eval w) =
      chF (u (w (eIdx b (t + 3)))) (u (w (eIdx b (t + 2)))) (u (w (eIdx b (t + 1)))) := by
  have hp := andRow_eq h
  rw [eval_word, eval_xor, eval_word, eval_word, eval_word] at hp
  rw [chL, eval_xor, eval_word, eval_word, hp, chF_eq, u_xor, u_and, u_xor, UInt32.xor_comm]

theorem majL_u (b t : Nat) (w : Nat → BitVec 64) (h : (majRow b t).Sat w) :
    u ((majL b t).eval w) =
      majF (u (w (aIdx b (t + 3)))) (u (w (aIdx b (t + 2)))) (u (w (aIdx b (t + 1)))) := by
  have hp := andRow_eq h
  rw [eval_word, eval_xor, eval_xor, eval_word, eval_word, eval_word] at hp
  rw [majL, eval_xor, eval_word, eval_word, hp, majF_eq, u_xor, u_and, u_xor, u_xor, UInt32.xor_comm]

/-- `T1` of round `t`. -/
def t1V (b t : Nat) (w : Nat → BitVec 64) : UInt32 :=
  u (w (eIdx b t)) + bigSigma1 (u (w (eIdx b (t + 3)))) +
    chF (u (w (eIdx b (t + 3)))) (u (w (eIdx b (t + 2)))) (u (w (eIdx b (t + 1)))) +
    UInt32.ofNat (shaK.getD t 0) + u (w (wIdx b t))

/-- `T2` of round `t`. -/
def t2V (b t : Nat) (w : Nat → BitVec 64) : UInt32 :=
  bigSigma0 (u (w (aIdx b (t + 3)))) +
    majF (u (w (aIdx b (t + 3)))) (u (w (aIdx b (t + 2)))) (u (w (aIdx b (t + 1))))

theorem roundRows_sound (b t : Nat) (w : Nat → BitVec 64) (h : ∀ r ∈ roundRows b t, r.Sat w) :
    u (w (aIdx b (t + 4))) = t1V b t w + t2V b t w ∧
    u (w (eIdx b (t + 4))) = u (w (aIdx b t)) + t1V b t w := by
  have hch := chL_u b t w (h (chRow b t) (by simp [roundRows]))
  have hmaj := majL_u b t w (h (majRow b t) (by simp [roundRows]))
  have r1 := addRow_u (h (addRow (wd (eIdx b t)) (bigS1L (eIdx b (t + 3))) (rtIdx b t 2))
    (by simp [roundRows]))
  have r2 := addRow_u (h (addRow (rx1 b t) (chL b t) (rtIdx b t 3)) (by simp [roundRows]))
  have r3 := addRow_u (h (addRow (rx2 b t) (kL t) (rtIdx b t 4)) (by simp [roundRows]))
  have r4 := addRow_u (h (addRow (rx3 b t) (wd (wIdx b t)) (rtIdx b t 5)) (by simp [roundRows]))
  have r5 := addRow_u (h (addRow (bigS0L (aIdx b (t + 3))) (majL b t) (rtIdx b t 6))
    (by simp [roundRows]))
  have r6 := addRow_u (h (addRow (t1L b t) (t2L b t) (rtIdx b t 7)) (by simp [roundRows]))
  have r7 := addRow_u (h (addRow (wd (aIdx b t)) (t1L b t) (rtIdx b t 8)) (by simp [roundRows]))
  have r8 := (eqLin_sat_iff w _ _).1
    (h (SlabAndRow.eqLin (wd (aIdx b (t + 4))) (newAL b t)) (by simp [roundRows]))
  have r9 := (eqLin_sat_iff w _ _).1
    (h (SlabAndRow.eqLin (wd (eIdx b (t + 4))) (newEL b t)) (by simp [roundRows]))
  rw [eval_word] at r8 r9
  have hk : u ((kL t).eval w) = UInt32.ofNat (shaK.getD t 0) := u_ofNat _
  have ht1 : u ((t1L b t).eval w) = t1V b t w := by
    rw [t1L, r4, rx3, r3, rx2, r2, rx1, r1, eval_word, eval_word, bigS1L_u, hch, hk]
    rfl
  have ht2 : u ((t2L b t).eval w) = t2V b t w := by
    rw [t2L, r5, bigS0L_u, hmaj]
    rfl
  constructor
  · rw [r8, newAL, r6, ht1, ht2]
  · rw [r9, newEL, r7, eval_word, ht1]

/-- The working variables follow `roundState`. -/
theorem rounds_sound (b : Nat) (w : Nat → BitVec 64) (H : Vector UInt32 8) (Ws : Nat → UInt32)
    (hH : ∀ (i : Nat) (h : i < 8), u (w (sIdx b 0 i)) = H[i]) :
    ∀ t, (∀ m, m < t → ∀ r ∈ roundRows b m, r.Sat w) → (∀ m, m < t → u (w (wIdx b m)) = Ws m) →
      ∀ (i : Nat) (h : i < 8), u (w (sIdx b t i)) = (roundState H Ws t)[i]
  | 0 => fun _ _ i hi => hH i hi
  | t + 1 => by
    intro hrows hws i hi
    have ih := rounds_sound b w H Ws hH t (fun m hm => hrows m (by omega)) (fun m hm => hws m (by omega))
    obtain ⟨hA, hE⟩ := roundRows_sound b t w (hrows t (by omega))
    have i0 : u (w (aIdx b (t + 3))) = (roundState H Ws t)[0] := ih 0 (by decide)
    have i1 : u (w (aIdx b (t + 2))) = (roundState H Ws t)[1] := ih 1 (by decide)
    have i2 : u (w (aIdx b (t + 1))) = (roundState H Ws t)[2] := ih 2 (by decide)
    have i3 : u (w (aIdx b t)) = (roundState H Ws t)[3] := ih 3 (by decide)
    have i4 : u (w (eIdx b (t + 3))) = (roundState H Ws t)[4] := ih 4 (by decide)
    have i5 : u (w (eIdx b (t + 2))) = (roundState H Ws t)[5] := ih 5 (by decide)
    have i6 : u (w (eIdx b (t + 1))) = (roundState H Ws t)[6] := ih 6 (by decide)
    have i7 : u (w (eIdx b t)) = (roundState H Ws t)[7] := ih 7 (by decide)
    rw [t1V, t2V, i0, i1, i2, i4, i5, i6, i7, hws t (by omega)] at hA
    rw [t1V, i3, i4, i5, i6, i7, hws t (by omega)] at hE
    match i, hi with
    | 0, _ => exact hA
    | 1, _ => exact i0
    | 2, _ => exact i1
    | 3, _ => exact i2
    | 4, _ => exact hE
    | 5, _ => exact i4
    | 6, _ => exact i5
    | 7, _ => exact i6

/-! ## Output and the whole compression -/

/-- Output word `i` is input word `i` plus working variable `i` after round 63. -/
def outRows (b i : Nat) : List SlabAndRow :=
  [addRow (wd (sIdx b 0 i)) (wd (sIdx b 64 i)) (ocIdx b i),
   SlabAndRow.eqLin (wd (oIdx b i)) (sumLin (wd (sIdx b 0 i)) (wd (sIdx b 64 i)) (ocIdx b i))]

theorem outRows_sound (b i : Nat) (w : Nat → BitVec 64) (h : ∀ r ∈ outRows b i, r.Sat w) :
    u (w (oIdx b i)) = u (w (sIdx b 0 i)) + u (w (sIdx b 64 i)) := by
  have r1 := addRow_u (h (addRow (wd (sIdx b 0 i)) (wd (sIdx b 64 i)) (ocIdx b i)) (by simp [outRows]))
  have r2 := (eqLin_sat_iff w _ _).1 (h (SlabAndRow.eqLin (wd (oIdx b i))
    (sumLin (wd (sIdx b 0 i)) (wd (sIdx b 64 i)) (ocIdx b i))) (by simp [outRows]))
  rw [eval_word] at r2
  rw [r2, r1, eval_word, eval_word]

/-- The 912 rows of one compression at base `b`. -/
def compressRows (b : Nat) : List SlabAndRow :=
  (List.range 48).flatMap (schedRows b) ++ (List.range 64).flatMap (roundRows b) ++
    (List.range 8).flatMap (outRows b)

theorem length_flatMap_range {α : Type} (f : Nat → List α) (c : Nat) (h : ∀ i, (f i).length = c) :
    ∀ n, ((List.range n).flatMap f).length = n * c
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, List.length_append, length_flatMap_range f c h n]
    simp [h, Nat.succ_mul]

theorem compressRows_length (b : Nat) : (compressRows b).length = 912 := by
  rw [compressRows, List.length_append, List.length_append,
    length_flatMap_range (schedRows b) 4 (fun _ => rfl), length_flatMap_range (roundRows b) 11 (fun _ => rfl),
    length_flatMap_range (outRows b) 2 (fun _ => rfl)]

/-- **Soundness of the compression rows.** With input chaining value `H` at the words
`sIdx b 0 i` and block `M` at the words `b + j`, the output words hold `sha256Compress H M`. -/
theorem compressRows_sound (b : Nat) (w : Nat → BitVec 64) (H : Vector UInt32 8)
    (M : Vector UInt32 16) (h : ∀ r ∈ compressRows b, r.Sat w)
    (hH : ∀ (i : Nat) (hi : i < 8), u (w (sIdx b 0 i)) = H[i])
    (hM : ∀ (j : Nat) (hj : j < 16), u (w (wIdx b j)) = M[j]) :
    ∀ (i : Nat) (hi : i < 8), u (w (oIdx b i)) = (sha256Compress H M)[i] := by
  have hs : ∀ m, m < 48 → ∀ r ∈ schedRows b m, r.Sat w := fun m hm r hr =>
    h r (List.mem_append_left _ (List.mem_append_left _
      (List.mem_flatMap.2 ⟨m, List.mem_range.2 hm, hr⟩)))
  have hr : ∀ m, m < 64 → ∀ r ∈ roundRows b m, r.Sat w := fun m hm r hr =>
    h r (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.2 ⟨m, List.mem_range.2 hm, hr⟩)))
  have ho : ∀ m, m < 8 → ∀ r ∈ outRows b m, r.Sat w := fun m hm r hr =>
    h r (List.mem_append_right _ (List.mem_flatMap.2 ⟨m, List.mem_range.2 hm, hr⟩))
  have hw : ∀ m, m < 64 → u (w (wIdx b m)) = (scheduleList M).getD m 0 := fun m hm =>
    sched_sound b w M hM 48 hs m (by omega)
  have hv := rounds_sound b w H (fun t => (scheduleList M).getD t 0) hH 64 hr hw
  intro i hi
  rw [outRows_sound b i w (ho i hi), hH i hi, hv i hi]
  simp [sha256Compress]

end PanZk.Passkey.Sha256Slab
