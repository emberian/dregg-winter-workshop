-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Moe.Mxfp4
import PanZk.Zkvm.WithdrawalScreen

/-!
# A block of `MXFP4` weights in 64-bit words

Sixteen codes are one word, the first in the low bits. The rows here take sixteen of them at a time to the sum of the weights whose
inputs are set, so a private weight costs about three rows (`Private`).

* `planes`: the magnitudes (twice an element is 0, 1, 2, 3, 4, 6, 8 or 12) and signs of sixteen codes, from ANDs of their bit planes.
* `halve`: the sum of a word's lanes, by adding the odd lanes to the even ones until one lane is left.
* `laneW_sound`: together, the word's part of the product.
-/

namespace Dreggference.Moe.Nibbles
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl PanZk.Zkvm.WithdrawalScreen
open Mxfp4 (twice)
set_option autoImplicit false

/-! ## Lanes of a number -/

/-- The sum of the first `k` lanes of `t` bits. -/
def lanes (t : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => n % 2 ^ t + lanes t k (n / 2 ^ t)

/-- Every other lane of `t` bits, `k` of them. -/
def comb (t : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => (2 ^ t - 1) + 2 ^ (2 * t) * comb t k

theorem and_split (s a b c d : Nat) (ha : a < 2 ^ s) (hc : c < 2 ^ s) :
    (a + 2 ^ s * b) &&& (c + 2 ^ s * d) = (a &&& c) + 2 ^ s * (b &&& d) := by
  have hac : a &&& c < 2 ^ s := Nat.lt_of_le_of_lt Nat.and_le_left ha
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.add_comm a, Nat.add_comm c, Nat.add_comm (a &&& c), Nat.testBit_two_pow_mul_add _ ha,
    Nat.testBit_two_pow_mul_add _ hc, Nat.testBit_two_pow_mul_add _ hac]
  split <;> simp

theorem and_comb (t : Nat) (k n : Nat) : n &&& comb t (k + 1) = n % 2 ^ t + 2 ^ (2 * t) * (n / 2 ^ (2 * t) &&& comb t k) := by
  have le : 2 ^ t ≤ 2 ^ (2 * t) := Nat.pow_le_pow_right (by decide) (by omega)
  have pos : 0 < 2 ^ t := Nat.two_pow_pos t
  conv => lhs; rw [← Nat.mod_add_div n (2 ^ (2 * t)), comb]
  rw [and_split _ _ _ _ _ (Nat.mod_lt _ (Nat.two_pow_pos _)) (by omega), Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd]
  exact Nat.pow_dvd_pow 2 (by omega)

/-- Odd lanes added to even ones: half as many lanes, twice as wide, with the same sum, and nothing carried out. -/
theorem halve (t : Nat) (ht : 0 < t) : ∀ k n : Nat,
    lanes (2 * t) k ((n &&& comb t k) + (n / 2 ^ t &&& comb t k)) = lanes t (2 * k) n ∧
    (n &&& comb t k) + (n / 2 ^ t &&& comb t k) < 2 ^ (2 * t * k)
  | 0, n => by simp [lanes, comb]
  | k + 1, n => by
    have ih := halve t ht k (n / 2 ^ (2 * t))
    have e : n / 2 ^ t / 2 ^ (2 * t) = n / 2 ^ (2 * t) / 2 ^ t := by rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm]
    have sq : 2 ^ (2 * t) = 2 ^ t * 2 ^ t := by rw [← Nat.pow_add]; congr 1; omega
    have two : 2 ≤ 2 ^ t := by have := Nat.pow_le_pow_right (n := 2) (by decide) ht; omega
    have h0 := Nat.mod_lt n (Nat.two_pow_pos t)
    have h1 := Nat.mod_lt (n / 2 ^ t) (Nat.two_pow_pos t)
    have small : n % 2 ^ t + n / 2 ^ t % 2 ^ t < 2 ^ (2 * t) := by
      rw [sq]
      have := Nat.mul_le_mul_right (2 ^ t) two
      omega
    have sum : (n &&& comb t (k + 1)) + (n / 2 ^ t &&& comb t (k + 1)) = (n % 2 ^ t + n / 2 ^ t % 2 ^ t) +
        2 ^ (2 * t) * ((n / 2 ^ (2 * t) &&& comb t k) + (n / 2 ^ (2 * t) / 2 ^ t &&& comb t k)) := by
      rw [and_comb, and_comb, e, Nat.mul_add]; omega
    rw [sum]
    constructor
    · rw [lanes, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt small, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
        Nat.div_eq_of_lt small, Nat.zero_add, ih.1, show 2 * (k + 1) = 2 * k + 1 + 1 by omega, lanes, lanes, Nat.div_div_eq_div_mul,
        ← sq, Nat.add_assoc]
    · have := Nat.mul_le_mul_left (2 ^ (2 * t)) (Nat.succ_le_of_lt ih.2)
      rw [show 2 * t * (k + 1) = 2 * t + 2 * t * k by rw [Nat.mul_succ]; omega, Nat.pow_add]
      rw [Nat.mul_succ] at this
      omega

/-! ## The sum of a word's lanes -/

def maskAt (t : Nat) (k : Nat) : BitVec 64 := BitVec.ofNat 64 (comb t k)

/-- One halving: three rows. -/
def halveW (t k : Nat) (x : WWord) : SlabM WWord := do
  let a ← andW x.lin (.const (maskAt t k))
  let b ← andW (x.shift (.srl (UInt8.ofNat t))) (.const (maskAt t k))
  addW (.word a) (.word b)

theorem halveW_sound (w : Nat → BitVec 64) (t k : Nat) (ht : 0 < t) (h64 : 2 * t * k = 64) (x : WWord) :
    SlabSound w (halveW t k x) (fun y => lanes (2 * t) k (y.val w).toNat = lanes t (2 * k) (x.val w).toNat) := by
  have hk : 0 < k := by rcases Nat.eq_zero_or_pos k with h | h <;> simp_all
  have t64 : t < 64 := by have := Nat.mul_le_mul_left (2 * t) hk; omega
  unfold halveW
  apply (andW_sound w _ _).step; intro a ha
  apply (andW_sound w _ _).step; intro b hb
  refine (addW_sound w _ _).weaken fun y hy => ?_
  rw [WWord.eval_lin, eval_const] at ha
  rw [WWord.eval_shift, eval_const] at hb
  have cs : comb t k < 2 ^ 64 := by
    have := (halve t ht k (2 ^ (2 * t * k) - 1)).2
    have e : ∀ k, comb t k < 2 ^ (2 * t * k) := by
      intro k
      induction k with
      | zero => simp [comb]
      | succ k ih =>
        have le : 2 ^ t ≤ 2 ^ (2 * t) := Nat.pow_le_pow_right (by decide) (by omega)
        have pos : 0 < 2 ^ t := Nat.two_pow_pos t
        have := Nat.mul_le_mul_left (2 ^ (2 * t)) (Nat.succ_le_of_lt ih)
        rw [Nat.mul_succ] at this
        rw [comb, show 2 * t * (k + 1) = 2 * t + 2 * t * k by rw [Nat.mul_succ]; omega, Nat.pow_add]
        omega
    exact h64 ▸ e k
  have ea : (a.val w).toNat = (x.val w).toNat &&& comb t k := by
    rw [ha, BitVec.toNat_and, maskAt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt cs]
  have u8 : (UInt8.ofNat t).toNat = t := by simp [UInt8.toNat_ofNat']; omega
  have eb : (b.val w).toNat = (x.val w).toNat / 2 ^ t &&& comb t k := by
    rw [hb, BitVec.toNat_and, maskAt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt cs]
    simp only [SlabShiftOp.eval, u8, show ¬t ≥ 64 by omega, ↓reduceIte, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have h := halve t ht k (x.val w).toNat
  rw [h64] at h
  rw [hy, Opd.val_word, Opd.val_word]
  simp only [Fin.val_zero, BitVec.shiftLeft_zero]
  rw [BitVec.toNat_add, ea, eb, Nat.mod_eq_of_lt h.2, h.1]

/-- The sum of sixteen lanes of four bits: twelve rows. -/
def sumW (x : WWord) : SlabM WWord := do
  let x ← halveW 4 8 x
  let x ← halveW 8 4 x
  let x ← halveW 16 2 x
  halveW 32 1 x

theorem sumW_sound (w : Nat → BitVec 64) (x : WWord) : SlabSound w (sumW x) (fun y => (y.val w).toNat = lanes 4 16 (x.val w).toNat) := by
  unfold sumW
  apply (halveW_sound w 4 8 (by decide) (by decide) x).step; intro a ha
  apply (halveW_sound w 8 4 (by decide) (by decide) a).step; intro b hb
  apply (halveW_sound w 16 2 (by decide) (by decide) b).step; intro c hc
  refine (halveW_sound w 32 1 (by decide) (by decide) c).weaken fun d hd => ?_
  have : lanes (2 * 32) 1 (d.val w).toNat = (d.val w).toNat := by
    rw [lanes, lanes, Nat.add_zero]; exact Nat.mod_eq_of_lt (d.val w).isLt
  rw [← this, hd, hc, hb, ha]

/-! ## Codes -/

/-- Lane `i` of a word. -/
def nib (x : BitVec 64) (i : Nat) : BitVec 4 := x.extractLsb' (4 * i) 4

theorem nib_toNat (x : BitVec 64) (i : Nat) : (nib x i).toNat = x.toNat / 2 ^ (4 * i) % 2 ^ 4 := by
  rw [nib, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

/-- `f i + f (i + 1) + …`, `k` terms. -/
def total (f : Nat → Int) : Nat → Nat → Int
  | 0, _ => 0
  | k + 1, i => f i + total f k (i + 1)

theorem lanes_total (x : BitVec 64) : ∀ k i : Nat, (lanes 4 k (x.toNat / 2 ^ (4 * i)) : Int) = total (fun i => ((nib x i).toNat : Int)) k i
  | 0, _ => rfl
  | k + 1, i => by
    rw [lanes, total, Nat.div_div_eq_div_mul, ← Nat.pow_add, show 4 * i + 4 = 4 * (i + 1) by omega, Int.natCast_add,
      lanes_total x k (i + 1), nib_toNat]

theorem total_congr {f g : Nat → Int} : ∀ k i : Nat, (∀ j, i ≤ j → j < i + k → f j = g j) → total f k i = total g k i
  | 0, _, _ => rfl
  | k + 1, i, h => by
    rw [total, total, h i (by omega) (by omega), total_congr k (i + 1) fun j h1 h2 => h j (by omega) (by omega)]

theorem total_sub (f g : Nat → Int) : ∀ k i : Nat, total (fun i => f i - g i) k i = total f k i - total g k i
  | 0, _ => rfl
  | k + 1, i => by simp only [total, total_sub f g k (i + 1)]; omega

def ones : BitVec 64 := 0x1111111111111111#64
def bit (b : Bool) : BitVec 4 := if b then 1#4 else 0#4

theorem ones_bit : ∀ i < 16, ∀ k < 4, ones.getLsbD (4 * i + k) = decide (k = 0) := by decide

theorem nib_plane (x : BitVec 64) (j i : Nat) (hj : j < 4) (hi : i < 16) : nib (x >>> j &&& ones) i = bit ((nib x i).getLsbD j) := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [nib, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, ones_bit i hi k hk, BitVec.getLsbD_ushiftRight, nib, BitVec.getLsbD_extractLsb']
  by_cases h : k = 0
  · subst h
    simp only [hj, hk, decide_true, Bool.true_and, Bool.and_true, Nat.add_zero, Nat.add_comm j]
    cases x.getLsbD (4 * i + j) <;> rfl
  · have : ∀ b, (bit b).getLsbD k = false := by
      have := (by decide : ∀ b, ∀ k < 4, k ≠ 0 → (bit b).getLsbD k = false)
      exact fun b => this b k hk h
    rw [this]; simp [h]

/-- Shifting a word of single bits stays inside its lanes. -/
theorem nib_shl (x : BitVec 64) (hx : ∀ i < 16, ∃ b, nib x i = bit b) (j i : Nat) (hj : j < 4) (hi : i < 16) : nib (x <<< j) i = nib x i <<< j := by
  have high : ∀ i < 16, ∀ k < 4, k ≠ 0 → x.getLsbD (4 * i + k) = false := by
    intro i hi k hk h0
    obtain ⟨b, hb⟩ := hx i hi
    have e : (nib x i).getLsbD k = x.getLsbD (4 * i + k) := by rw [nib, BitVec.getLsbD_extractLsb', decide_eq_true hk, Bool.true_and]
    rw [← e, hb]
    exact (by decide : ∀ b, ∀ k < 4, k ≠ 0 → (bit b).getLsbD k = false) b k hk h0
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [nib, BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft, nib, BitVec.getLsbD_extractLsb']
  simp only [hk, show 4 * i + k < 64 by omega, decide_true, Bool.true_and]
  by_cases h : k < j
  · simp only [h, decide_true, Bool.not_true, Bool.false_and]
    rcases Nat.eq_zero_or_pos i with rfl | pos
    · simp [h]
    · have := high (i - 1) (by omega) (4 + k - j) (by omega) (by omega)
      rw [show 4 * i + k - j = 4 * (i - 1) + (4 + k - j) by omega, this, Bool.and_false]
  · simp only [h, show ¬4 * i + k < j by omega, decide_false, Bool.not_false, Bool.true_and, show k - j < 4 by omega, decide_true,
      show 4 * i + k - j = 4 * i + (k - j) by omega]

theorem nib_xor (x y : BitVec 64) (i : Nat) : nib (x ^^^ y) i = nib x i ^^^ nib y i := BitVec.extractLsb'_xor
theorem nib_and (x y : BitVec 64) (i : Nat) : nib (x &&& y) i = nib x i &&& nib y i := BitVec.extractLsb'_and

/-! ## Rows -/

/-- A bit plane of a word of codes. -/
def planeW (x : WWord) (j : Fin 4) : SlabM WWord := andW (x.shift (shr j)) (.const ones)
where shr (j : Fin 4) : SlabShiftOp := if j.val = 0 then .id else .srl (UInt8.ofNat j.val)

/-- The lanes of the word are the bits `f`. -/
def Bits (w : Nat → BitVec 64) (x : WWord) (f : Nat → Bool) : Prop := ∀ i < 16, nib (x.val w) i = bit (f i)

/-- Read one bit plane from the actual shifted AND constraint. -/
theorem bits_of_plane_row (w : Nat → BitVec 64) (x p : WWord) (j : Fin 4)
    (row : (SlabAndRow.mk (x.shift (planeW.shr j)) (.const ones) p.lin).Sat w) :
    Bits w p (fun i => (nib (x.val w) i).getLsbD j.val) := by
  have hp := (PanZk.Keccak.Keccak256Slab.andRow_sat_iff w _ _ _).mp row
  rw [WWord.eval_lin] at hp
  intro i hi
  have e : (planeW.shr j).eval (x.val w) = x.val w >>> j.val := by
    obtain ⟨j, hj⟩ := j
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> simp [planeW.shr, SlabShiftOp.eval]
  rw [hp, WWord.eval_shift, eval_const, e]
  exact nib_plane _ _ _ j.isLt hi

theorem planeW_sound (w : Nat → BitVec 64) (x : WWord) (j : Fin 4) :
    SlabSound w (planeW x j) (fun p => Bits w p fun i => (nib (x.val w) i).getLsbD j.val) :=
  (defW_sound w (fun p => ⟨x.shift (planeW.shr j), .const ones, p.lin⟩)).weaken
    (Q := fun p => Bits w p fun i => (nib (x.val w) i).getLsbD j.val)
    (fun p row => bits_of_plane_row w x p j row)

theorem bitsAnd_sound (w : Nat → BitVec 64) (a b : WWord) (f g : Nat → Bool) (ha : Bits w a f) (hb : Bits w b g) :
    SlabSound w (andW a.lin b.lin) (fun p => Bits w p fun i => f i && g i) := by
  refine (andW_sound w _ _).weaken fun p hp i hi => ?_
  rw [hp, WWord.eval_lin, WWord.eval_lin, nib_and, ha i hi, hb i hi]
  exact (by decide : ∀ a b, bit a &&& bit b = bit (a && b)) _ _

/-- The word with its lanes' bits moved up by `j`. -/
def up (x : WWord) (j : Fin 4) : SlabLin := x.shift (shOp j.val)

theorem nib_up (w : Nat → BitVec 64) (x : WWord) (f : Nat → Bool) (hx : Bits w x f) (j : Fin 4) (i : Nat) (hi : i < 16) :
    nib ((up x j).eval w) i = bit (f i) <<< j.val := by
  rw [up, WWord.eval_shift, eval_shOp _ (by omega), nib_shl _ (fun i hi => ⟨_, hx i hi⟩) _ _ j.isLt hi, hx i hi]

def xors : List SlabLin → SlabLin
  | [] => .const 0
  | [a] => a
  | a :: l => a.xor (xors l)

/-- The magnitudes' positive and negative parts, of the codes whose inputs are set: ten rows. -/
def planesW (p x : SlabLin) : SlabM (WWord × WWord) := do
  let q ← andW p x
  let a ← planeW q 0
  let b ← planeW q 1
  let c ← planeW q 2
  let s ← planeW q 3
  let bc ← andW b.lin c.lin
  let ac ← andW a.lin c.lin
  let abc ← andW ac.lin b.lin
  let m := xors [up a 0, up ac 0, up b 1, up bc 1, up ac 1, up abc 1, up c 2, up bc 2, up abc 2, up bc 3]
  let neg ← andW m (xors [up s 0, up s 1, up s 2, up s 3])
  let pos ← linW (m.xor neg.lin)
  return (pos, neg)

def magnitude (a b c : Bool) : BitVec 4 :=
  let (bc, ac, abc) := (b && c, a && c, (a && c) && b)
  bit a <<< 0 ^^^ (bit ac <<< 0 ^^^ (bit b <<< 1 ^^^ (bit bc <<< 1 ^^^ (bit ac <<< 1 ^^^ (bit abc <<< 1 ^^^ (bit c <<< 2 ^^^
    (bit bc <<< 2 ^^^ (bit abc <<< 2 ^^^ bit bc <<< 3))))))))

def signs (s : Bool) : BitVec 4 := bit s <<< 0 ^^^ (bit s <<< 1 ^^^ (bit s <<< 2 ^^^ bit s <<< 3))

def codeOf (x : BitVec 4) : Fin 16 := x.toFin

/-- The planes' formula is the format's table. -/
theorem planes_twice : ∀ x : BitVec 4,
    let m := magnitude (x.getLsbD 0) (x.getLsbD 1) (x.getLsbD 2)
    let n := m &&& signs (x.getLsbD 3)
    ((m ^^^ n).toNat : Int) - (n.toNat : Int) = twice (codeOf x) := by decide

theorem planesW_sound (w : Nat → BitVec 64) (p x : SlabLin) : SlabSound w (planesW p x) (fun r =>
    ∀ i < 16, ((nib (r.1.val w) i).toNat : Int) - ((nib (r.2.val w) i).toNat : Int) = twice (codeOf (nib (p.eval w &&& x.eval w) i))) := by
  unfold planesW
  apply (andW_sound w _ _).step; intro q hq
  apply (planeW_sound w q 0).step; intro a ha
  apply (planeW_sound w q 1).step; intro b hb
  apply (planeW_sound w q 2).step; intro c hc
  apply (planeW_sound w q 3).step; intro s hs
  apply (bitsAnd_sound w b c _ _ hb hc).step; intro bc hbc
  apply (bitsAnd_sound w a c _ _ ha hc).step; intro ac hac
  apply (bitsAnd_sound w ac b _ _ hac hb).step; intro abc habc
  apply (andW_sound w _ _).step; intro neg hneg
  apply (linW_sound w _).step; intro pos hpos
  refine .pure w _ fun i hi => ?_
  have hm : nib ((xors [up a 0, up ac 0, up b 1, up bc 1, up ac 1, up abc 1, up c 2, up bc 2, up abc 2, up bc 3]).eval w) i =
      magnitude ((nib (q.val w) i).getLsbD 0) ((nib (q.val w) i).getLsbD 1) ((nib (q.val w) i).getLsbD 2) := by
    simp only [xors, eval_xor, nib_xor, nib_up w a _ ha _ i hi, nib_up w b _ hb _ i hi, nib_up w c _ hc _ i hi, nib_up w bc _ hbc _ i hi,
      nib_up w ac _ hac _ i hi, nib_up w abc _ habc _ i hi]
    rfl
  have hs' : nib ((xors [up s 0, up s 1, up s 2, up s 3]).eval w) i = signs ((nib (q.val w) i).getLsbD 3) := by
    simp only [xors, eval_xor, nib_xor, nib_up w s _ hs _ i hi]
    rfl
  simp only [hpos, eval_xor, WWord.eval_lin, hneg, nib_xor, nib_and, hm, hs', ← hq]
  exact planes_twice (nib (q.val w) i)

/-- Sixteen codes against sixteen inputs, each a lane that is all ones or zero. -/
def part (p x : BitVec 64) : Int := total (fun i => twice (codeOf (nib (p &&& x) i))) 16 0

/-- The sums of the positive and of the negative elements: thirty-four rows. -/
def laneW (p x : SlabLin) : SlabM (WWord × WWord) := do
  let (pos, neg) ← planesW p x
  let pos ← sumW pos
  let neg ← sumW neg
  return (pos, neg)

theorem laneW_sound (w : Nat → BitVec 64) (p x : SlabLin) : SlabSound w (laneW p x) (fun r =>
    ((r.1.val w).toNat : Int) - ((r.2.val w).toNat : Int) = part (p.eval w) (x.eval w)) := by
  unfold laneW
  apply (planesW_sound w p x).step; intro r hr
  apply (sumW_sound w r.1).step; intro a ha
  apply (sumW_sound w r.2).step; intro b hb
  refine .pure w _ ?_
  have e : ∀ y : BitVec 64, (lanes 4 16 y.toNat : Int) = total (fun i => ((nib y i).toNat : Int)) 16 0 := by
    intro y; have := lanes_total y 16 0; rwa [Nat.mul_zero, Nat.pow_zero, Nat.div_one] at this
  show ((a.val w).toNat : Int) - ((b.val w).toNat : Int) = _
  rw [ha, hb, e, e, ← total_sub]
  exact total_congr 16 0 fun i _ hi => hr i (by omega)

#assert_std_axioms halve sumW_sound planes_twice planesW_sound laneW_sound

end Dreggference.Moe.Nibbles
