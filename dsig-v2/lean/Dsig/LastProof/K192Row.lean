-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.LastProof.Arith
import Dsig.BinField.K192

/-!
# `Dsig.LastProof.K192Row` — a product of `GF(2^64)[Z] / (Z^3 + Z + 1)`, as three identities over the integers

The binary proofs before the last one are over `K192 = GF2_64[Z] / (Z^3 + Z + 1)`, with `GF2_64 = GF(2)[X] / (X^64 + X^4 + X^3 + X + 1)`.
A value is three words. Write each word as 64 small numbers, read modulo two. With `Z^3 = Z + 1` and `Z^4 = Z^2 + Z`, the product
`a b` has the words

    P_0 = a_0 b_0 + a_1 b_2 + a_2 b_1
    P_1 = a_0 b_1 + a_1 b_0 + a_1 b_2 + a_2 b_1 + a_2 b_2
    P_2 = a_0 b_2 + a_1 b_1 + a_2 b_0 + a_2 b_2

each a sum of products of `GF2_64`. So `v = a b + c` in `K192` exactly when, over the integers and for each word `e`,

    P_e(X) + q_e(X) m(X) + c_e(X) = v_e(X) + 2 h_e(X)                                                      (∗)

for some quotients `q_e` and carries `h_e`, `m = X^64 + X^4 + X^3 + X + 1`. Each side of each identity has degree below `127`, so the three
are one identity of polynomials of degree below `383`, word `e` at `X^(128 e)` (`kron`); it holds where it holds at one random point of the
prime field's extension, but for `383` points.

* `value_of_identities`: (∗) for the three words gives `v = a b + c` in `K192`.
* `row_pointsK`: where `v ≠ a b + c`, the two sides of the one identity agree at no more than `383` points, whatever `q` and `h` are.
-/

namespace Dsig.LastProof

set_option autoImplicit false

open Dsig.Piop Dsig.BinField Dsig.Crypto.DovetailBitLift
open CommRingOps LawfulCommRing

/-! ## Words and values by their digits -/

/-- The number whose bits are the digits modulo two, the first the lowest. -/
def bitsNat : List Nat → Nat
  | [] => 0
  | d :: l => d % 2 + 2 * bitsNat l

/-- The word of `GF2_64` a list of at most 64 digits is, read modulo two. -/
def limbOf (l : List Nat) : GF2_64 := GF2_64.ofNat (bitsNat (l.take 64))

/-- Three words' digits. -/
structure Limbs where
  l0 : List Nat
  l1 : List Nat
  l2 : List Nat

def Limbs.get (a : Limbs) : Nat → List Nat
  | 0 => a.l0
  | 1 => a.l1
  | _ => a.l2

/-- The value of `K192` three words' digits are. -/
def valueOf (a : Limbs) : K192 := K192.mk3 (limbOf a.l0) (limbOf a.l1) (limbOf a.l2)

theorem getD_beyond (l : List Nat) (n : Nat) (h : l.length ≤ n) : l.getD n 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]; rfl

theorem testBit_bitsNat : ∀ (l : List Nat) (i : Nat), (bitsNat l).testBit i = (l.getD i 0 % 2 == 1)
  | [], i => by simp [bitsNat]
  | d :: l, 0 => by
    rw [bitsNat, Nat.testBit_zero, List.getD_cons_zero, show (d % 2 + 2 * bitsNat l) % 2 = d % 2 by omega]
    rfl
  | d :: l, i + 1 => by
    rw [bitsNat, Nat.testBit_succ, List.getD_cons_succ, show (d % 2 + 2 * bitsNat l) / 2 = bitsNat l by omega,
      testBit_bitsNat l i]

/-- Bit `i` of a word is digit `i` modulo two. -/
theorem testBit_limbOf (l : List Nat) (i : Nat) : (limbOf l).val.testBit i = (decide (i < 64) && (l.getD i 0 % 2 == 1)) := by
  show (bitsNat (l.take 64) % 2 ^ 64).testBit i = _
  rw [Nat.testBit_mod_two_pow, testBit_bitsNat]
  by_cases hi : i < 64
  · rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi, ← List.getD_eq_getElem?_getD]
  · simp [hi]

theorem coeff_map_mod2 : ∀ (l : List Nat) (i : Nat), coeff (l.map mod2) i = mod2 (l.getD i 0)
  | [], i => by rw [List.map_nil, coeff_nil, List.getD_nil]; rfl
  | _ :: _, 0 => rfl
  | _ :: l, i + 1 => coeff_map_mod2 l i

/-- A polynomial with no more places than the modulus has degree is its own remainder. -/
theorem modg_peq {F : Type} [LawfulCommRing F] (m : Modulus F) (p : List F) (h : p.length ≤ m.low.length) :
    PEq (modg m.low p) p :=
  peq_of_div m (Pol.mk (quotg m.low p)) zero _ _ (Nat.le_of_eq (length_modg _ _)) h
    (by rw [← div_mod, mul_zero, zero_add])

/-- A word is its digits modulo two, as a remainder modulo `X^64 + X^4 + X^3 + X + 1`. -/
theorem toK_limbOf (l : List Nat) (h : l.length ≤ 64) : GF2_64.toK (limbOf l) = reduce2phi GF64.m64 l := by
  apply K.ext
  have hlen : (modg GF64.m64.low (l.map mod2)).length = (GF64.toVec (bitsNat (l.take 64) % 2 ^ 64)).length :=
    (length_modg _ _).trans ((GF64.length_toVec _).trans (GF64.length_toVec _).symm)
  refine (eq_of_peq_of_length_eq hlen (PEq.trans (modg_peq _ _ ?_) ?_)).symm
  · rw [List.length_map]; exact Nat.le_trans h (Nat.le_of_eq (GF64.length_toVec _).symm)
  · intro i
    show _ = coeff (GF64.toVec (bitsNat (l.take 64) % 2 ^ 64)) i
    rw [GF64.coeff_toVec, coeff_map_mod2, List.take_of_length_le h, Nat.testBit_mod_two_pow, testBit_bitsNat]
    by_cases hi : i < 64
    · simp only [hi, decide_true, Bool.true_and]; rfl
    · rw [getD_beyond _ _ (by omega)]; simp [hi]; rfl

theorem limbOf_nil : limbOf [] = zero := by
  rfl

/-- Digits added place by place are words added. -/
theorem limbOf_nAdd (l m : List Nat) (hl : l.length ≤ 64) (hm : m.length ≤ 64) : limbOf (nAdd l m) = add (limbOf l) (limbOf m) := by
  apply GF2_64.toK_inj
  rw [GF2_64.toK_add, toK_limbOf _ hl, toK_limbOf _ hm, toK_limbOf _ (by rw [length_nAdd]; omega), reduce2phi_eq_evN,
    reduce2phi_eq_evN, reduce2phi_eq_evN, evN_nAdd]

/-- The bits of a number below `2^64` are its word. -/
theorem limbOf_bits (n : Nat) : limbOf ((List.range 64).map fun u => (n.testBit u).toNat) = GF2_64.ofNat n := by
  refine GF2_64.ext (Nat.eq_of_testBit_eq fun i => ?_)
  show _ = (n % 2 ^ 64).testBit i
  rw [testBit_limbOf, Nat.testBit_mod_two_pow]
  by_cases hi : i < 64
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
    cases h : n.testBit i <;> simp [h]
  · simp [hi]

/-- Two lists that agree in their first 64 places are one word. -/
theorem limbOf_congr (l m : List Nat) (h : ∀ n, n < 64 → l.getD n 0 = m.getD n 0) : limbOf l = limbOf m := by
  refine GF2_64.ext (Nat.eq_of_testBit_eq fun i => ?_)
  rw [testBit_limbOf, testBit_limbOf]
  by_cases hi : i < 64
  · rw [h i hi]
  · simp [hi]

/-! ## The identities -/

/-- `P_e`: word `e` of the product, before any reduction modulo two or `m`. -/
def prodLimb (a b : Limbs) : Nat → List Nat
  | 0 => nAdd (nAdd (nMul a.l0 b.l0) (nMul a.l1 b.l2)) (nMul a.l2 b.l1)
  | 1 => nAdd (nAdd (nAdd (nAdd (nMul a.l0 b.l1) (nMul a.l1 b.l0)) (nMul a.l1 b.l2)) (nMul a.l2 b.l1)) (nMul a.l2 b.l2)
  | _ => nAdd (nAdd (nAdd (nMul a.l0 b.l2) (nMul a.l1 b.l1)) (nMul a.l2 b.l0)) (nMul a.l2 b.l2)

/-- The left side of (∗) for word `e`. -/
def lhsK (a b q c : Limbs) (e : Nat) : List Nat := nAdd (nAdd (prodLimb a b e) (nMul (q.get e) (modN GF64.m64))) (c.get e)

/-- The right side of (∗) for word `e`. -/
def rhsK (v h : Limbs) (e : Nat) : List Nat := nAdd (v.get e) (nScale 2 (h.get e))

/-- A word at the class of `X`. -/
theorem evN_eq_toK (l : List Nat) (h : l.length ≤ 64) : evN (K.X GF64.m64) l = GF2_64.toK (limbOf l) := by
  rw [toK_limbOf l h, reduce2phi_eq_evN]

/-- (∗) for one word, in `GF2_64`. -/
theorem limb_of_identity (a b q c v h : Limbs) (e : Nat) (hc : (c.get e).length ≤ 64) (hv : (v.get e).length ≤ 64)
    (hid : ∀ n, (lhsK a b q c e).getD n 0 = (rhsK v h e).getD n 0) :
    GF2_64.toK (limbOf (v.get e)) = add (evN (K.X GF64.m64) (prodLimb a b e)) (GF2_64.toK (limbOf (c.get e))) := by
  have h1 := evN_congr (K.X GF64.m64) _ _ hid
  have h2 : (natToRing 2 : K GF64.m64) = zero := by
    show add one (add one zero) = zero
    rw [add_zero, K_two_eq_zero]
  rw [lhsK, rhsK, evN_nAdd, evN_nAdd, evN_nAdd, evN_nMul, evN_nScale, evN_modN, h2, mul_zero, add_zero, zero_mul, add_zero,
    evN_eq_toK _ hc, evN_eq_toK _ hv] at h1
  exact h1.symm

section Cubic

variable {F : Type} [LawfulCommRing F]

private local instance cubicAddAssoc : Std.Associative (add (R := F)) := ⟨add_assoc⟩
private local instance cubicAddComm : Std.Commutative (add (R := F)) := ⟨add_comm⟩

/-- The product of two polynomials of three places modulo `Z^3 + Z + 1`, where `-1 = 1`. -/
theorem modg_cubic (hneg : ∀ x : F, neg x = x) (a0 a1 a2 b0 b1 b2 : F) :
    modg [one, one, zero] (pmul [a0, a1, a2] [b0, b1, b2]) =
      [add (add (mul a0 b0) (mul a1 b2)) (mul a2 b1),
       add (add (add (add (mul a0 b1) (mul a1 b0)) (mul a1 b2)) (mul a2 b1)) (mul a2 b2),
       add (add (add (mul a0 b2) (mul a1 b1)) (mul a2 b0)) (mul a2 b2)] := by
  simp only [pmul, psmul, padd, modg, mulXmod, addHead, List.length_cons, List.length_nil, List.replicate, List.dropLast,
    List.getLastD_cons, List.getLastD_nil, hneg, mul_zero, mul_one, add_zero, zero_add]
  congr 1
  · ac_rfl
  · congr 1
    · ac_rfl
    · congr 1
      ac_rfl

end Cubic

theorem mk3_mul (a0 a1 a2 b0 b1 b2 : GF2_64) :
    mul (K192.mk3 a0 a1 a2) (K192.mk3 b0 b1 b2) =
      K192.mk3 (add (add (mul a0 b0) (mul a1 b2)) (mul a2 b1))
        (add (add (add (add (mul a0 b1) (mul a1 b0)) (mul a1 b2)) (mul a2 b1)) (mul a2 b2))
        (add (add (add (mul a0 b2) (mul a1 b1)) (mul a2 b0)) (mul a2 b2)) :=
  K.ext (modg_cubic (fun _ => rfl) a0 a1 a2 b0 b1 b2)

theorem mk3_add (a0 a1 a2 b0 b1 b2 : GF2_64) :
    add (K192.mk3 a0 a1 a2) (K192.mk3 b0 b1 b2) = K192.mk3 (add a0 b0) (add a1 b1) (add a2 b2) := rfl

/-- (∗) for the three words, coefficient by coefficient, is the product in `K192`. -/
theorem value_of_identities (a b q c v h : Limbs)
    (ha : ∀ e, (a.get e).length ≤ 64) (hb : ∀ e, (b.get e).length ≤ 64) (hc : ∀ e, (c.get e).length ≤ 64)
    (hv : ∀ e, (v.get e).length ≤ 64)
    (hid : ∀ e, e < 3 → ∀ n, (lhsK a b q c e).getD n 0 = (rhsK v h e).getD n 0) :
    valueOf v = add (mul (valueOf a) (valueOf b)) (valueOf c) := by
  have h0 := limb_of_identity a b q c v h 0 (hc 0) (hv 0) (hid 0 (by omega))
  have h1 := limb_of_identity a b q c v h 1 (hc 1) (hv 1) (hid 1 (by omega))
  have h2 := limb_of_identity a b q c v h 2 (hc 2) (hv 2) (hid 2 (by omega))
  have a0 : evN (K.X GF64.m64) a.l0 = GF2_64.toK (limbOf a.l0) := evN_eq_toK _ (ha 0)
  have a1 : evN (K.X GF64.m64) a.l1 = GF2_64.toK (limbOf a.l1) := evN_eq_toK _ (ha 1)
  have a2 : evN (K.X GF64.m64) a.l2 = GF2_64.toK (limbOf a.l2) := evN_eq_toK _ (ha 2)
  have b0 : evN (K.X GF64.m64) b.l0 = GF2_64.toK (limbOf b.l0) := evN_eq_toK _ (hb 0)
  have b1 : evN (K.X GF64.m64) b.l1 = GF2_64.toK (limbOf b.l1) := evN_eq_toK _ (hb 1)
  have b2 : evN (K.X GF64.m64) b.l2 = GF2_64.toK (limbOf b.l2) := evN_eq_toK _ (hb 2)
  simp only [prodLimb, evN_nAdd, evN_nMul, a0, a1, a2, b0, b1, b2, ← GF2_64.toK_mul, ← GF2_64.toK_add] at h0 h1 h2
  have e0 := GF2_64.toK_inj _ _ h0
  have e1 := GF2_64.toK_inj _ _ h1
  have e2 := GF2_64.toK_inj _ _ h2
  simp only [Limbs.get] at e0 e1 e2
  rw [valueOf, valueOf, valueOf, valueOf, mk3_mul, mk3_add, e0, e1, e2]

/-! ## One identity, at a point -/

/-- Three polynomials of degree below `128`, the second at `X^128` and the third at `X^256`. -/
def kron (p : Nat → List Nat) : List Nat :=
  (p 0 ++ List.replicate (128 - (p 0).length) 0) ++ ((p 1 ++ List.replicate (128 - (p 1).length) 0) ++ p 2)

theorem getD_append_lt (l m : List Nat) (n : Nat) (h : n < l.length) : (l ++ m).getD n 0 = l.getD n 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left h, ← List.getD_eq_getElem?_getD]

theorem getD_append_ge (l m : List Nat) (n : Nat) (h : l.length ≤ n) : (l ++ m).getD n 0 = m.getD (n - l.length) 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right h, ← List.getD_eq_getElem?_getD]

/-- Zeros after a list change none of its places. -/
theorem getD_pad (l : List Nat) (k n : Nat) : (l ++ List.replicate k 0).getD n 0 = l.getD n 0 := by
  by_cases h : n < l.length
  · exact getD_append_lt _ _ _ h
  · rw [getD_append_ge _ _ _ (by omega), getD_beyond l _ (by omega), List.getD_eq_getElem?_getD,
      List.getElem?_replicate]
    split <;> rfl

theorem kron_getD (p : Nat → List Nat) (h0 : (p 0).length ≤ 128) (h1 : (p 1).length ≤ 128) (e n : Nat) (he : e < 3) (hn : n < 128) :
    (kron p).getD (128 * e + n) 0 = (p e).getD n 0 := by
  have l0 : (p 0 ++ List.replicate (128 - (p 0).length) 0).length = 128 := by
    rw [List.length_append, List.length_replicate]; omega
  have l1 : (p 1 ++ List.replicate (128 - (p 1).length) 0).length = 128 := by
    rw [List.length_append, List.length_replicate]; omega
  rw [kron]
  match e, he with
  | 0, _ => rw [getD_append_lt _ _ _ (by omega), getD_pad, Nat.mul_zero, Nat.zero_add]
  | 1, _ =>
    rw [getD_append_ge _ _ _ (by omega), l0, show 128 * 1 + n - 128 = n by omega, getD_append_lt _ _ _ (by omega), getD_pad]
  | 2, _ =>
    rw [getD_append_ge _ _ _ (by omega), l0, getD_append_ge _ _ _ (by omega), l1,
      show 128 * 2 + n - 128 - 128 = n by omega]

theorem ringPow_add {R : Type} [LawfulCommRing R] (x : R) (n : Nat) : ∀ m, ringPow x (m + n) = mul (ringPow x m) (ringPow x n)
  | 0 => by rw [Nat.zero_add, ringPow, one_mul]
  | m + 1 => by rw [Nat.succ_add, ringPow, ringPow, ringPow_add x n m, mul_assoc]

theorem evN_append {R : Type} [LawfulCommRing R] (x : R) (m : List Nat) :
    ∀ l : List Nat, evN x (l ++ m) = add (evN x l) (mul (ringPow x l.length) (evN x m))
  | [] => by rw [List.nil_append, evN_nil, zero_add, List.length_nil, ringPow, one_mul]
  | a :: l => by
    rw [List.cons_append, evN_cons, evN_cons, evN_append x m l, List.length_cons, ringPow, left_distrib, mul_assoc, add_assoc]

/-- `kron` at a point: the three, by `1`, `x^128` and `x^256`. -/
theorem evN_kron {R : Type} [LawfulCommRing R] (x : R) (p : Nat → List Nat) (h0 : (p 0).length ≤ 128) (h1 : (p 1).length ≤ 128) :
    evN x (kron p) = add (evN x (p 0)) (add (mul (ringPow x 128) (evN x (p 1))) (mul (ringPow x 256) (evN x (p 2)))) := by
  have l0 : (p 0 ++ List.replicate (128 - (p 0).length) 0).length = 128 := by
    rw [List.length_append, List.length_replicate]; omega
  have l1 : (p 1 ++ List.replicate (128 - (p 1).length) 0).length = 128 := by
    rw [List.length_append, List.length_replicate]; omega
  rw [kron, evN_append x _ (p 0 ++ _), evN_append x _ (p 1 ++ _), l0, l1,
    evN_congr x _ (p 0) (getD_pad _ _), evN_congr x _ (p 1) (getD_pad _ _),
    left_distrib, ← mul_assoc, ← ringPow_add x 128 128]

/-- What the columns of one row are allowed to hold: digits below five in the words of both factors, of the quotient and of the value,
at most `16` in the words of what is added (four reads at most), carries below `625`; and no more places than a block of the table has. -/
structure RowOkK (a b q c v h : Limbs) : Prop where
  a1 : ∀ e, ∀ x ∈ a.get e, x ≤ 4
  b1 : ∀ e, ∀ x ∈ b.get e, x ≤ 4
  q1 : ∀ e, ∀ x ∈ q.get e, x ≤ 4
  c1 : ∀ e, ∀ x ∈ c.get e, x ≤ 16
  v1 : ∀ e, ∀ x ∈ v.get e, x ≤ 4
  h1 : ∀ e, ∀ x ∈ h.get e, x ≤ 624
  al : ∀ e, (a.get e).length ≤ 64
  bl : ∀ e, (b.get e).length ≤ 64
  ql : ∀ e, (q.get e).length ≤ 64
  cl : ∀ e, (c.get e).length ≤ 64
  vl : ∀ e, (v.get e).length ≤ 64
  hl : ∀ e, (h.get e).length ≤ 128

/-- One product of two words: its places and its coefficients. -/
theorem word_mul_bounds {l m : List Nat} (hl : ∀ x ∈ l, x ≤ 4) (hm : ∀ x ∈ m, x ≤ 4) (ll : l.length ≤ 64)
    (lm : m.length ≤ 64) : (nMul l m).length ≤ 128 ∧ ∀ x ∈ nMul l m, x ≤ 1024 :=
  ⟨Nat.le_trans (length_nMul_le l m 64 63 ll lm) (by omega), fun x hx => by
    have := nMul_le_of l m 4 4 hl hm x hx
    omega⟩

theorem nAdd_bounds {l m : List Nat} {P Q : Nat} (hl : l.length ≤ 128 ∧ ∀ x ∈ l, x ≤ P)
    (hm : m.length ≤ 128 ∧ ∀ x ∈ m, x ≤ Q) : (nAdd l m).length ≤ 128 ∧ ∀ x ∈ nAdd l m, x ≤ P + Q :=
  ⟨by rw [length_nAdd]; exact Nat.max_le.mpr ⟨hl.1, hm.1⟩, nAdd_le _ _ _ _ hl.2 hm.2⟩

theorem prodLimb_bounds {a b q c v h : Limbs} (r : RowOkK a b q c v h) (e : Nat) :
    (prodLimb a b e).length ≤ 128 ∧ ∀ x ∈ prodLimb a b e, x ≤ 5120 := by
  have w : ∀ i j, (nMul (a.get i) (b.get j)).length ≤ 128 ∧ ∀ x ∈ nMul (a.get i) (b.get j), x ≤ 1024 :=
    fun i j => word_mul_bounds (r.a1 i) (r.b1 j) (r.al i) (r.bl j)
  match e with
  | 0 =>
    have := nAdd_bounds (nAdd_bounds (w 0 0) (w 1 2)) (w 2 1)
    exact ⟨this.1, fun x hx => Nat.le_trans (this.2 x hx) (by omega)⟩
  | 1 => exact nAdd_bounds (nAdd_bounds (nAdd_bounds (nAdd_bounds (w 0 1) (w 1 0)) (w 1 2)) (w 2 1)) (w 2 2)
  | _ + 2 =>
    have := nAdd_bounds (nAdd_bounds (nAdd_bounds (w 0 2) (w 1 1)) (w 2 0)) (w 2 2)
    exact ⟨this.1, fun x hx => Nat.le_trans (this.2 x hx) (by omega)⟩

theorem lhsK_bounds {a b q c v h : Limbs} (r : RowOkK a b q c v h) (e : Nat) :
    (lhsK a b q c e).length ≤ 128 ∧ ∀ x ∈ lhsK a b q c e, x ≤ 5392 := by
  have hm : (modN GF64.m64).length = 65 := by
    rw [length_modN]; exact congrArg (· + 1) (GF64.length_toVec _)
  have hq : (nMul (q.get e) (modN GF64.m64)).length ≤ 128 ∧ ∀ x ∈ nMul (q.get e) (modN GF64.m64), x ≤ 256 :=
    ⟨length_nMul_le _ _ 64 64 (r.ql e) (Nat.le_of_eq hm), fun x hx => by
      have := nMul_le_of _ _ 4 1 (r.q1 e) (modN_le _) x hx
      have := r.ql e
      omega⟩
  exact nAdd_bounds (nAdd_bounds (prodLimb_bounds r e) hq) ⟨Nat.le_trans (r.cl e) (by omega), r.c1 e⟩

theorem rhsK_bounds {a b q c v h : Limbs} (r : RowOkK a b q c v h) (e : Nat) :
    (rhsK v h e).length ≤ 128 ∧ ∀ x ∈ rhsK v h e, x ≤ 1252 :=
  nAdd_bounds ⟨Nat.le_trans (r.vl e) (by omega), r.v1 e⟩
    ⟨by rw [nScale, List.length_map]; exact r.hl e, nScale_le 2 624 _ (r.h1 e)⟩

theorem kron_bounds (p : Nat → List Nat) (B : Nat) (hl : ∀ e, (p e).length ≤ 128) (hB : ∀ e, ∀ x ∈ p e, x ≤ B) :
    (kron p).length ≤ 384 ∧ ∀ x ∈ kron p, x ≤ B := by
  constructor
  · have h0 := hl 0
    have h1 := hl 1
    have h2 := hl 2
    simp only [kron, List.length_append, List.length_replicate]
    omega
  · intro x hx
    simp only [kron, List.mem_append, List.mem_replicate] at hx
    rcases hx with (hx | hx) | (hx | hx) | hx
    · exact hB 0 x hx
    · omega
    · exact hB 1 x hx
    · omega
    · exact hB 2 x hx

section Points

variable {E : Type} [LawfulIntegralDomain E] [DecidableEq E]

/-- **One row.** Where `v` is not `a b + c` in `K192`, the two sides of the one identity agree at no more than `383` points. -/
theorem row_pointsK (p : Nat) (hp : 5400 < p)
    (hinj : ∀ a b : Nat, a < p → b < p → (natToRing a : E) = natToRing b → a = b)
    {a b q c v h : Limbs} (r : RowOkK a b q c v h)
    (hne : valueOf v ≠ add (mul (valueOf a) (valueOf b)) (valueOf c))
    (S : List E) (hS : S.Nodup) :
    (S.filter fun β => decide (evN β (kron (lhsK a b q c)) = evN β (kron (rhsK v h)))).length ≤ 383 := by
  have hl := lhsK_bounds r
  have hr := rhsK_bounds r
  have hL := kron_bounds (lhsK a b q c) 5392 (fun e => (hl e).1) fun e => (hl e).2
  have hR := kron_bounds (rhsK v h) 1252 (fun e => (hr e).1) fun e => (hr e).2
  refine evN_agree_le p 383 (by omega) hinj _ _ (fun x hx => by have := hL.2 x hx; omega)
    (fun x hx => by have := hR.2 x hx; omega) hL.1 hR.1 (fun hk => hne ?_) S hS
  refine value_of_identities a b q c v h r.al r.bl r.cl r.vl fun e he n => ?_
  by_cases hn : n < 128
  · rw [← kron_getD (lhsK a b q c) (hl 0).1 (hl 1).1 e n he hn, ← kron_getD (rhsK v h) (hr 0).1 (hr 1).1 e n he hn, hk]
  · have h1 := (hl e).1
    have h2 := (hr e).1
    rw [getD_beyond _ _ (by omega), getD_beyond _ _ (by omega)]

end Points

#assert_std_axioms toK_limbOf limbOf_nAdd limbOf_bits limbOf_congr value_of_identities kron_getD evN_kron row_pointsK

end Dsig.LastProof
