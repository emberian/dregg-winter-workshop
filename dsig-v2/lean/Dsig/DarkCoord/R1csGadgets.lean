import Dsig.DarkCoord.R1csBuilder

/-! # `Dsig.DarkCoord.R1csGadgets` — bit gadgets as rows

The bit gadgets of `crates/dsig-dark-coord/src/gadgets.rs` as generators over the tape builder
`R1csBuilder.TB`, each with what its rows force:

* `unpackBits n`: `n` boolean base wires and their recomposition `Σ 2^j b_j`
  (`unpackBits_sound`: booleans, and the recomposition is the canonical value `< 2^n`, `n ≤ 60`);
* `andBit`, `orBit`, `notBit`, `selectVal` (`*_sound`: the boolean meaning on boolean inputs;
  `selectVal` on any branch values);
* `isZeroFromBits` (`isZeroFromBits_sound`: on at most 63 boolean bits, the indicator is
  boolean and is `1` exactly when every bit is `0`);
* `ltBounded n` (`ltBounded_sound`: on values `< 2^n`, `n ≤ 59`, the indicator is boolean and is
  `1` exactly when `a < b`).

Base wires are allocated in the order `gadgets.rs` allocates them, so a witness filler that
follows the same order fills them.
-/

namespace Dsig.DarkCoord.R1csBuilder

open Dsig.Piop
open Dsig.DarkCoord

set_option autoImplicit false

/-! ## 1. Values of boolean forms -/

/-- `l` evaluates to `0` or `1`. -/
def IsBit (w : Nat → Fp61) (l : R1csLin) : Prop :=
  evalR1csLin l w = Fp61.ofNat 0 ∨ evalR1csLin l w = Fp61.ofNat 1

/-- Little-endian value of a list of forms read as bits. -/
def bitsNat (w : Nat → Fp61) : List R1csLin → Nat
  | [] => 0
  | x :: xs => (evalR1csLin x w).val + 2 * bitsNat w xs

/-- Sum of the values of a list of forms. -/
def sumNat (w : Nat → Fp61) : List R1csLin → Nat
  | [] => 0
  | x :: xs => (evalR1csLin x w).val + sumNat w xs

/-- `Σ 2^j x_j` in Horner form `x_0 + 2 (x_1 + 2 (…))`. -/
def packLin : List R1csLin → R1csLin
  | [] => R1csLin.zero
  | x :: xs => linAdd x (linScale (Fp61.ofNat 2) (packLin xs))

/-- `Σ x_j`. -/
def sumLin : List R1csLin → R1csLin
  | [] => R1csLin.zero
  | x :: xs => linAdd x (sumLin xs)

theorem p61_val : p61 = 2287828610704211969 := rfl

theorem ofNat_val_of_lt {n : Nat} (h : n < p61) : (Fp61.ofNat n).val = n := Nat.mod_eq_of_lt h

theorem fp_eq_ofNat_val (x : Fp61) : x = Fp61.ofNat x.val :=
  Fp61.ext (Nat.mod_eq_of_lt x.isLt).symm

theorem isBit_val {w : Nat → Fp61} {l : R1csLin} (h : IsBit w l) : (evalR1csLin l w).val ≤ 1 := by
  rcases h with h | h <;> rw [h] <;> decide

theorem bitsNat_lt {w : Nat → Fp61} :
    ∀ xs : List R1csLin, (∀ x ∈ xs, IsBit w x) → bitsNat w xs < 2 ^ xs.length
  | [], _ => by simp [bitsNat]
  | x :: xs, h => by
    have h1 := isBit_val (h x List.mem_cons_self)
    have h2 := bitsNat_lt xs (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp only [bitsNat, List.length_cons, Nat.pow_succ]
    omega

theorem sumNat_le {w : Nat → Fp61} :
    ∀ xs : List R1csLin, (∀ x ∈ xs, IsBit w x) → sumNat w xs ≤ xs.length
  | [], _ => Nat.le_refl 0
  | x :: xs, h => by
    have h1 := isBit_val (h x List.mem_cons_self)
    have h2 := sumNat_le xs (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp only [sumNat, List.length_cons]
    omega

theorem sumNat_eq_zero_iff {w : Nat → Fp61} :
    ∀ xs : List R1csLin, sumNat w xs = 0 ↔ bitsNat w xs = 0
  | [] => Iff.rfl
  | x :: xs => by
    have ih := sumNat_eq_zero_iff (w := w) xs
    simp only [sumNat, bitsNat]
    omega

theorem pow_le_p61 {n : Nat} (hn : n ≤ 60) : 2 ^ n < p61 := by
  have : 2 ^ n ≤ 2 ^ 60 := Nat.pow_le_pow_right (by decide) hn
  have h60 : 2 ^ 60 < p61 := by decide
  omega

theorem evalR1csLin_packLin {w : Nat → Fp61} :
    ∀ xs : List R1csLin, (∀ x ∈ xs, IsBit w x) →
      evalR1csLin (packLin xs) w = Fp61.ofNat (bitsNat w xs)
  | [], _ => evalR1csLin_zero w
  | x :: xs, h => by
    simp only [packLin, bitsNat, evalR1csLin_linAdd, evalR1csLin_linScale,
      evalR1csLin_packLin xs (fun y hy => h y (List.mem_cons_of_mem x hy))]
    apply Fp61.ext
    simp only [CommRingOps.add, CommRingOps.mul, Fp61.add_val, Fp61.mul_val, Fp61.ofNat]
    rw [Nat.mul_mod_mod, Nat.mod_mul_mod, Nat.add_mod_mod]

theorem evalR1csLin_sumLin {w : Nat → Fp61} :
    ∀ xs : List R1csLin, evalR1csLin (sumLin xs) w = Fp61.ofNat (sumNat w xs)
  | [] => evalR1csLin_zero w
  | x :: xs => by
    simp only [sumLin, sumNat, evalR1csLin_linAdd, evalR1csLin_sumLin xs]
    apply Fp61.ext
    simp only [CommRingOps.add, Fp61.add_val, Fp61.ofNat]
    rw [Nat.add_mod_mod]

/-! ## 2. Generators -/

/-- `n` boolean base wires, least significant first. -/
def allocBits : Nat → TB → List R1csLin × TB
  | 0, b => ([], b)
  | n + 1, b =>
    let r := allocBit b
    let rest := allocBits n r.2
    (r.1 :: rest.1, rest.2)

/-- `unpack_bits`: `n` boolean base wires and their recomposition. -/
def unpackBits (n : Nat) (b : TB) : (List R1csLin × R1csLin) × TB :=
  let r := allocBits n b
  ((r.1, packLin r.1), r.2)

def andBit (x y : R1csLin) (b : TB) : R1csLin × TB := mulW x y b

def orBit (x y : R1csLin) (b : TB) : R1csLin × TB :=
  let ab := mulW x y b
  (linSub (linAdd x y) ab.1, ab.2)

def notBit (x : R1csLin) : R1csLin := linSub R1csLin.one x

/-- `select_val`: `no + bit · (yes - no)`. -/
def selectVal (bit yes no : R1csLin) (b : TB) : R1csLin × TB :=
  let prod := mulW bit (linSub yes no) b
  (linAdd no prod.1, prod.2)

/-- `is_zero_from_bits`: a boolean `z` and six boolean bits of `u` with `64 z + Σ bits - 1 = u`. -/
def isZeroFromBits (bits : List R1csLin) (b : TB) : R1csLin × TB :=
  let z := allocBit b
  let u := unpackBits 6 z.2
  let lhs := linSub (linAdd (linScale (Fp61.ofNat 64) z.1) (sumLin bits)) R1csLin.one
  (z.1, linEq lhs u.1.2 u.2)

/-- `lt_bounded`: a boolean `lt` and `n` boolean bits of `rem` with
    `(2 lt - 1)(b - a) - lt = rem`. -/
def ltBounded (x y : R1csLin) (n : Nat) (b : TB) : R1csLin × TB :=
  let lt := allocBit b
  let rem := unpackBits n lt.2
  let prod := mulW (linSub (linScale (Fp61.ofNat 2) lt.1) R1csLin.one) (linSub y x) rem.2
  (lt.1, linEq (linSub prod.1 lt.1) rem.1.2 prod.2)

/-! ## 3. Keeps -/

theorem keeps_allocBits : ∀ (n : Nat) (b : TB), Keeps b (allocBits n b).2
  | 0, b => Keeps.refl b
  | n + 1, b => (keeps_allocBit b).trans (keeps_allocBits n _)

theorem keeps_unpackBits (n : Nat) (b : TB) : Keeps b (unpackBits n b).2 := keeps_allocBits n b

theorem keeps_andBit (x y : R1csLin) (b : TB) : Keeps b (andBit x y b).2 := keeps_mulW x y b

theorem keeps_orBit (x y : R1csLin) (b : TB) : Keeps b (orBit x y b).2 := keeps_mulW x y b

theorem keeps_selectVal (bit yes no : R1csLin) (b : TB) : Keeps b (selectVal bit yes no b).2 :=
  keeps_mulW _ _ b

theorem keeps_isZeroFromBits (bits : List R1csLin) (b : TB) :
    Keeps b (isZeroFromBits bits b).2 :=
  (keeps_allocBit b).trans ((keeps_unpackBits 6 _).trans (keeps_linEq _ _ _))

theorem keeps_ltBounded (x y : R1csLin) (n : Nat) (b : TB) : Keeps b (ltBounded x y n b).2 :=
  (keeps_allocBit b).trans ((keeps_unpackBits n _).trans ((keeps_mulW _ _ _).trans
    (keeps_linEq _ _ _)))

/-! ## 4. Soundness -/

theorem allocBits_sound {w : Nat → Fp61} :
    ∀ (n : Nat) (b : TB), Holds w (allocBits n b).2 →
      (allocBits n b).1.length = n ∧ ∀ x ∈ (allocBits n b).1, IsBit w x
  | 0, _, _ => ⟨rfl, fun _ h => nomatch h⟩
  | n + 1, b, h => by
    obtain ⟨hl, hb⟩ := allocBits_sound n (allocBit b).2 h
    refine ⟨by simp only [allocBits, List.length_cons, hl], ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact allocBit_sound (Holds.of_keeps (keeps_allocBits n _) h)
    · exact hb x hx'

/-- **`unpack_bits`**: the bits are boolean, there are `n` of them, and for `n ≤ 60` the
    recomposition is the canonical value `bitsNat < 2^n`. -/
theorem unpackBits_sound {w : Nat → Fp61} {n : Nat} {b : TB} (h : Holds w (unpackBits n b).2) :
    (unpackBits n b).1.1.length = n ∧ (∀ x ∈ (unpackBits n b).1.1, IsBit w x) ∧
    bitsNat w (unpackBits n b).1.1 < 2 ^ n ∧
    evalR1csLin (unpackBits n b).1.2 w = Fp61.ofNat (bitsNat w (unpackBits n b).1.1) := by
  obtain ⟨hl, hb⟩ := allocBits_sound n b h
  have hlt := bitsNat_lt (allocBits n b).1 hb
  rw [hl] at hlt
  exact ⟨hl, hb, hlt, evalR1csLin_packLin _ hb⟩

theorem unpackBits_val {w : Nat → Fp61} {n : Nat} {b : TB} (hn : n ≤ 60)
    (h : Holds w (unpackBits n b).2) :
    (evalR1csLin (unpackBits n b).1.2 w).val = bitsNat w (unpackBits n b).1.1 := by
  obtain ⟨_, _, hlt, heq⟩ := unpackBits_sound h
  rw [heq]
  exact ofNat_val_of_lt (Nat.lt_trans hlt (pow_le_p61 hn))

theorem notBit_sound {w : Nat → Fp61} {x : R1csLin} (hx : IsBit w x) :
    IsBit w (notBit x) ∧ (evalR1csLin (notBit x) w = Fp61.ofNat 1 ↔ evalR1csLin x w = Fp61.ofNat 0) := by
  simp only [notBit, evalR1csLin_linSub, evalR1csLin_one, IsBit]
  rcases hx with h | h <;> rw [h] <;> decide

/-- **`and_bit`**: on booleans, the product is the conjunction. -/
theorem andBit_sound {w : Nat → Fp61} {x y : R1csLin} {b : TB} (h : Holds w (andBit x y b).2)
    (hx : IsBit w x) (hy : IsBit w y) :
    IsBit w (andBit x y b).1 ∧
    (evalR1csLin (andBit x y b).1 w = Fp61.ofNat 1 ↔
      evalR1csLin x w = Fp61.ofNat 1 ∧ evalR1csLin y w = Fp61.ofNat 1) := by
  have hm := mulW_sound h
  simp only [andBit] at hm ⊢
  simp only [IsBit, hm]
  rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;> rw [h1, h2] <;> decide

/-- **`or_bit`**: on booleans, `x + y - x y` is the disjunction. -/
theorem orBit_sound {w : Nat → Fp61} {x y : R1csLin} {b : TB} (h : Holds w (orBit x y b).2)
    (hx : IsBit w x) (hy : IsBit w y) :
    IsBit w (orBit x y b).1 ∧
    (evalR1csLin (orBit x y b).1 w = Fp61.ofNat 1 ↔
      evalR1csLin x w = Fp61.ofNat 1 ∨ evalR1csLin y w = Fp61.ofNat 1) := by
  have hm := mulW_sound (x := x) (y := y) (b := b) h
  simp only [orBit, IsBit, evalR1csLin_linSub, evalR1csLin_linAdd, hm]
  rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;> rw [h1, h2] <;> decide

/-- **`select_val`**: on a boolean selector, the value of `yes` or of `no`. -/
theorem selectVal_sound {w : Nat → Fp61} {bit yes no : R1csLin} {b : TB}
    (h : Holds w (selectVal bit yes no b).2) (hb : IsBit w bit) :
    evalR1csLin (selectVal bit yes no b).1 w =
      if evalR1csLin bit w = Fp61.ofNat 1 then evalR1csLin yes w else evalR1csLin no w := by
  have hm := mulW_sound (x := bit) (y := linSub yes no) (b := b) h
  simp only [selectVal, evalR1csLin_linAdd, hm, evalR1csLin_linSub]
  rcases hb with h1 | h1 <;> rw [h1]
  · simp only [show (Fp61.ofNat 0 = Fp61.ofNat 1) = False from by decide, ite_false]
    rw [show Fp61.ofNat 0 = (CommRingOps.zero : Fp61) from rfl, LawfulCommRing.zero_mul,
      LawfulCommRing.add_zero]
  · simp only [ite_true]
    rw [show Fp61.ofNat 1 = (CommRingOps.one : Fp61) from rfl, LawfulCommRing.one_mul,
      LawfulCommRing.add_sub_cancel_left]

/-- **`is_zero_from_bits`**: on at most 63 boolean bits, `z` is boolean and `z = 1` exactly when
    the bits are all zero. -/
theorem isZeroFromBits_sound {w : Nat → Fp61} {bits : List R1csLin} {b : TB}
    (h : Holds w (isZeroFromBits bits b).2) (hb : ∀ x ∈ bits, IsBit w x) (hn : bits.length ≤ 63) :
    IsBit w (isZeroFromBits bits b).1 ∧
    (evalR1csLin (isZeroFromBits bits b).1 w = Fp61.ofNat 1 ↔ bitsNat w bits = 0) := by
  let z := allocBit b
  let u := unpackBits 6 z.2
  have hEq := linEq_sound (w := w) h
  have hU := unpackBits_sound (Holds.of_keeps (keeps_linEq _ _ _) h)
  have hUv := unpackBits_val (by decide) (Holds.of_keeps (keeps_linEq _ _ _) h)
  have hZ : IsBit w z.1 := allocBit_sound
    (Holds.of_keeps ((keeps_unpackBits 6 _).trans (keeps_linEq _ _ _)) h)
  have hS := sumNat_le bits hb
  have hSz := sumNat_eq_zero_iff (w := w) bits
  refine ⟨hZ, ?_⟩
  show evalR1csLin z.1 w = Fp61.ofNat 1 ↔ _
  rw [← hSz]
  have hUlt : bitsNat w u.1.1 < 64 := hU.2.2.1
  -- the linear equation, as residues
  have hV := congrArg Fp61.val hEq
  rw [hUv] at hV
  simp only [evalR1csLin_linSub, evalR1csLin_linAdd, evalR1csLin_linScale, evalR1csLin_sumLin,
    evalR1csLin_one] at hV
  rcases hZ with h0 | h1
  · rw [h0] at hV ⊢
    simp only [CommRingOps.sub, CommRingOps.add, CommRingOps.mul, Fp61.sub_val, Fp61.add_val,
      Fp61.mul_val, Fp61.ofNat, p61_val] at hV
    constructor
    · intro h; exact absurd h (by decide)
    · intro hs
      rw [hs] at hV
      simp at hV
      omega
  · rw [h1] at hV ⊢
    simp only [CommRingOps.sub, CommRingOps.add, CommRingOps.mul, Fp61.sub_val, Fp61.add_val,
      Fp61.mul_val, Fp61.ofNat, p61_val] at hV
    simp only [true_iff]
    have hSlt : sumNat w bits < 2287828610704211969 := by omega
    rw [Nat.mod_eq_of_lt hSlt] at hV
    omega

/-- **`lt_bounded`**: on values `a, b < 2^n` (`n ≤ 59`), `lt` is boolean and `lt = 1` exactly when
    `a < b`. -/
theorem ltBounded_sound {w : Nat → Fp61} {x y : R1csLin} {n : Nat} {b : TB} {A B : Nat}
    (h : Holds w (ltBounded x y n b).2) (hn : n ≤ 59)
    (hA : evalR1csLin x w = Fp61.ofNat A) (hB : evalR1csLin y w = Fp61.ofNat B)
    (hAl : A < 2 ^ n) (hBl : B < 2 ^ n) :
    IsBit w (ltBounded x y n b).1 ∧
    (evalR1csLin (ltBounded x y n b).1 w = Fp61.ofNat 1 ↔ A < B) := by
  let lt := allocBit b
  let rem := unpackBits n lt.2
  let prod := mulW (linSub (linScale (Fp61.ofNat 2) lt.1) R1csLin.one) (linSub y x) rem.2
  have hEq : evalR1csLin (linSub prod.1 lt.1) w = evalR1csLin rem.1.2 w := linEq_sound h
  have hP : Holds w prod.2 := Holds.of_keeps (keeps_linEq _ _ _) h
  have hM : evalR1csLin prod.1 w = CommRingOps.mul
      (evalR1csLin (linSub (linScale (Fp61.ofNat 2) lt.1) R1csLin.one) w)
      (evalR1csLin (linSub y x) w) := mulW_sound hP
  have hR : Holds w rem.2 := Holds.of_keeps (keeps_mulW _ _ _) hP
  have hRv : (evalR1csLin rem.1.2 w).val = bitsNat w rem.1.1 :=
    unpackBits_val (Nat.le_succ_of_le hn) hR
  have hRl : bitsNat w rem.1.1 < 2 ^ n := (unpackBits_sound hR).2.2.1
  have hL : IsBit w lt.1 := allocBit_sound (Holds.of_keeps (keeps_unpackBits n _) hR)
  have hpow : 2 ^ n ≤ 2 ^ 59 := Nat.pow_le_pow_right (by decide) hn
  have h59 : 2 ^ 59 = 576460752303423488 := by decide
  have hAv : (Fp61.ofNat A).val = A := ofNat_val_of_lt (by rw [p61_val]; omega)
  have hBv : (Fp61.ofNat B).val = B := ofNat_val_of_lt (by rw [p61_val]; omega)
  refine ⟨hL, ?_⟩
  show evalR1csLin lt.1 w = Fp61.ofNat 1 ↔ A < B
  rw [evalR1csLin_linSub, hM, evalR1csLin_linSub, evalR1csLin_linScale, evalR1csLin_one,
    evalR1csLin_linSub, hA, hB] at hEq
  have hV := congrArg Fp61.val hEq
  rw [hRv] at hV
  rcases hL with h0 | h1
  · rw [h0] at hV ⊢
    have hKey : CommRingOps.sub (CommRingOps.mul (CommRingOps.sub
        (CommRingOps.mul (Fp61.ofNat 2) (Fp61.ofNat 0)) (Fp61.ofNat 1))
        (CommRingOps.sub (Fp61.ofNat B) (Fp61.ofNat A))) (Fp61.ofNat 0) =
        CommRingOps.sub (Fp61.ofNat A) (Fp61.ofNat B) := by
      rw [show Fp61.ofNat 0 = (CommRingOps.zero : Fp61) from rfl,
        show Fp61.ofNat 1 = (CommRingOps.one : Fp61) from rfl, LawfulCommRing.mul_zero,
        LawfulCommRing.zero_sub, LawfulCommRing.neg_mul, LawfulCommRing.one_mul,
        LawfulCommRing.sub_zero, LawfulCommRing.sub_eq_add_neg, LawfulCommRing.neg_add,
        LawfulCommRing.neg_neg, LawfulCommRing.add_comm, ← LawfulCommRing.sub_eq_add_neg]
    rw [hKey] at hV
    simp only [CommRingOps.sub, Fp61.sub_val, hAv, hBv, p61_val] at hV
    simp only [show (Fp61.ofNat 0 = Fp61.ofNat 1) = False from by decide, false_iff, Nat.not_lt]
    omega
  · rw [h1] at hV ⊢
    simp only [CommRingOps.sub, CommRingOps.mul, Fp61.sub_val, Fp61.mul_val, hAv, hBv] at hV
    simp only [Fp61.ofNat, p61_val, Nat.reduceMod, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub,
      Nat.one_mul] at hV
    simp only [true_iff]
    omega

/-! ## 5. Falsifiers -/

/-- The `k` low bits of `v`, least significant first, as residues. -/
def bitsOf (k v : Nat) : List Nat := (List.range k).map fun j => (v >>> j) &&& 1

/-- `x` (wire 0) unpacked into four bits (wires `1..4`), recomposition equal to `x`. -/
def unpackDemoTape : R1csTape :=
  let x := allocBase TB.empty
  let u := unpackBits 4 x.2
  finish (linEq (R1csLin.wire x.1) u.1.2 u.2) 0 0

/-- `and`, `or`, `select(a, 7, 9)` and `not` over base bits `a = w0`, `b = w1`; results are
    pinned to base wires `2..5` by equations. -/
def boolDemoTape : R1csTape :=
  let ab := allocBases 6 TB.empty
  let a := ab.1.getD 0 R1csLin.zero
  let bb := ab.1.getD 1 R1csLin.zero
  let b0 := pushRow (mkR1csBoolRow 0) (pushRow (mkR1csBoolRow 1) ab.2)
  let x := andBit a bb b0
  let y := orBit a bb x.2
  let z := selectVal a (R1csLin.constNat 7) (R1csLin.constNat 9) y.2
  let b1 := linEq x.1 (ab.1.getD 2 R1csLin.zero) z.2
  let b2 := linEq y.1 (ab.1.getD 3 R1csLin.zero) b1
  let b3 := linEq z.1 (ab.1.getD 4 R1csLin.zero) b2
  finish (linEq (notBit a) (ab.1.getD 5 R1csLin.zero) b3) 0 0

/-- The is-zero indicator of three base bits (wires `0..2`); the indicator is wire `3`, the six
    bits of `u` wires `4..9`. -/
def isZeroDemoTape : R1csTape :=
  let bs := allocBits 3 TB.empty
  finish (isZeroFromBits bs.1 bs.2).2 0 0

/-- `lt(a, b)` for base wires `a = w0`, `b = w1` on four bits: `lt` is wire `2`, the bits of
    `rem` wires `3..6`. -/
def ltDemoTape : R1csTape :=
  let ab := allocBases 2 TB.empty
  finish (ltBounded (ab.1.getD 0 R1csLin.zero) (ab.1.getD 1 R1csLin.zero) 4 ab.2).2 0 0

def runDemo (t : R1csTape) (base : List Nat) : Bool :=
  evalR1csTape t (completeR1csWitness t (base.map Fp61.ofNat))

set_option maxRecDepth 100000 in
/-- Each gadget accepts its honest witness and rejects a forged one:
    * `unpack_bits`: `11` as its bits; `11` as `3 + 8` with a non-boolean low "bit"; and `27`
      (five bits) in four;
    * `and`/`or`/`select`/`not` on every input pair with the honest results, and each one result
      wrong on `a = b = 1`;
    * `is_zero`: honest on `000` and `101`; `z = 0` on `000` and `z = 1` on `101` fail for every
      choice of the six bits of `u`;
    * `lt` on four bits: honest on `(3, 5)`, `(5, 3)`, `(4, 4)`; the flipped indicator fails for
      every remainder. -/
theorem falsifier_gadgets_reject_forgeries :
    runDemo unpackDemoTape [11, 1, 1, 0, 1] = true ∧
    runDemo unpackDemoTape [11, 3, 0, 0, 1] = false ∧
    (∀ r < 16, runDemo unpackDemoTape (27 :: bitsOf 4 r) = false) ∧
    (∀ a < 2, ∀ b < 2, runDemo boolDemoTape
      [a, b, a * b, a + b - a * b, if a = 1 then 7 else 9, 1 - a] = true) ∧
    runDemo boolDemoTape [1, 1, 0, 1, 7, 0] = false ∧
    runDemo boolDemoTape [1, 1, 1, 0, 7, 0] = false ∧
    runDemo boolDemoTape [1, 1, 1, 1, 9, 0] = false ∧
    runDemo boolDemoTape [1, 1, 1, 1, 7, 1] = false ∧
    runDemo isZeroDemoTape ([0, 0, 0, 1] ++ bitsOf 6 63) = true ∧
    runDemo isZeroDemoTape ([1, 0, 1, 0] ++ bitsOf 6 1) = true ∧
    (∀ u < 64, runDemo isZeroDemoTape ([0, 0, 0, 0] ++ bitsOf 6 u) = false) ∧
    (∀ u < 64, runDemo isZeroDemoTape ([1, 0, 1, 1] ++ bitsOf 6 u) = false) ∧
    runDemo ltDemoTape ([3, 5, 1] ++ bitsOf 4 1) = true ∧
    runDemo ltDemoTape ([5, 3, 0] ++ bitsOf 4 2) = true ∧
    runDemo ltDemoTape ([4, 4, 0] ++ bitsOf 4 0) = true ∧
    (∀ r < 16, runDemo ltDemoTape ([3, 5, 0] ++ bitsOf 4 r) = false) ∧
    (∀ r < 16, runDemo ltDemoTape ([5, 3, 1] ++ bitsOf 4 r) = false) ∧
    (∀ r < 16, runDemo ltDemoTape ([4, 4, 1] ++ bitsOf 4 r) = false) := by
  decide +kernel

end Dsig.DarkCoord.R1csBuilder
