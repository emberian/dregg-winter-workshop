-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.BinField.K192

/-!
# The tower's words as elements of the proof system's field

`phi` reads a word of the tower `T_6` as an element of `GF2_64 = GF(2)[X]/(X^64 + X^4 + X^3 + X + 1)`, the field of
the verifier's specification: it is the map of `dsig-solana-wire`'s `from_tower`, linear over `GF(2)` with the columns
below. `phi_limbs` and the equations on `x3`, `x4`, `x5` and `omega` are what a product in the tower's basis needs to
know of it. `val3` reads three words as an element of `GF(2^192)`.
-/

namespace SolanaLift.Asm
open Dsig.BinField Dsig.Piop CommRingOps LawfulCommRing

set_option autoImplicit false

/-! ## `GF2_64` as a ring for `grind` -/

namespace GF

def nat (n : Nat) : GF2_64 := if n % 2 = 0 then zero else one
def int (n : Int) : GF2_64 := if n % 2 = 0 then zero else one

theorem add_self (a : GF2_64) : add a a = zero := GF2_64.ext (Nat.xor_self _)

theorem nat_succ (n : Nat) : nat (n + 1) = add (nat n) one := by
  unfold nat
  by_cases h : n % 2 = 0
  · have h1 : (n + 1) % 2 ≠ 0 := by omega
    simp [h, h1, LawfulCommRing.zero_add]
  · have h1 : (n + 1) % 2 = 0 := by omega
    simp [h, h1, add_self]

def pow (a : GF2_64) : Nat → GF2_64
  | 0 => one
  | n + 1 => mul (pow a n) a

theorem zero_mul (a : GF2_64) : mul zero a = zero := by
  have h := LawfulCommRing.right_distrib zero zero a
  rw [LawfulCommRing.zero_add] at h
  have := congrArg (add (mul zero a)) h
  rw [add_self, LawfulCommRing.add_zero] at this
  exact this.symm

end GF

instance : Lean.Grind.CommRing GF2_64 where
  add := add
  mul := mul
  neg a := a
  sub := add
  natCast := ⟨GF.nat⟩
  ofNat n := ⟨GF.nat n⟩
  nsmul := ⟨fun n a => mul (GF.nat n) a⟩
  npow := ⟨GF.pow⟩
  intCast := ⟨GF.int⟩
  zsmul := ⟨fun n a => mul (GF.int n) a⟩
  add_zero := LawfulCommRing.add_zero
  add_comm := LawfulCommRing.add_comm
  add_assoc := LawfulCommRing.add_assoc
  mul_assoc := LawfulCommRing.mul_assoc
  mul_comm := LawfulCommRing.mul_comm
  mul_one := LawfulCommRing.mul_one
  one_mul := LawfulCommRing.one_mul
  left_distrib := LawfulCommRing.left_distrib
  right_distrib := LawfulCommRing.right_distrib
  zero_mul := GF.zero_mul
  mul_zero a := by
    show mul a zero = zero
    rw [LawfulCommRing.mul_comm]; exact GF.zero_mul a
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ := GF.nat_succ
  ofNat_eq_natCast _ := rfl
  nsmul_eq_natCast_mul _ _ := rfl
  neg_add_cancel := GF.add_self
  sub_eq_add_neg _ _ := rfl
  neg_zsmul i a := by
    show mul (GF.int (-i)) a = mul (GF.int i) a
    unfold GF.int
    by_cases h : i % 2 = 0 <;> simp [h]
  zsmul_natCast_eq_nsmul n a := by
    show mul (GF.int n) a = mul (GF.nat n) a
    unfold GF.int GF.nat
    have e : ((n : Int) % 2 = 0) ↔ (n % 2 = 0) := by omega
    by_cases h : n % 2 = 0 <;> simp [h, e]
  intCast_ofNat n := by
    show GF.int n = GF.nat n
    unfold GF.int GF.nat
    have e : ((n : Int) % 2 = 0) ↔ (n % 2 = 0) := by omega
    by_cases h : n % 2 = 0 <;> simp [h, e]
  intCast_neg i := by
    show GF.int (-i) = GF.int i
    unfold GF.int
    by_cases h : i % 2 = 0 <;> simp [h]

instance : Lean.Grind.IsCharP GF2_64 2 where
  ofNat_ext_iff {x y} := by
    show GF.nat x = GF.nat y ↔ x % 2 = y % 2
    unfold GF.nat
    have hne : (zero : GF2_64) ≠ one := by decide
    by_cases hx : x % 2 = 0 <;> by_cases hy : y % 2 = 0 <;> simp [hx, hy, hne, Ne.symm hne] <;> omega

/-! ## The map -/

/-- The images of the bits. -/
def phiCols : List Nat :=
  [0x0000000000000001, 0x19c9369f278adc02, 0x447175c8e9f2810b, 0xe5f0921e86ad769f,
   0xff6c97771e353011, 0xfc507fc9c3fd9647, 0x0152de67dfc6c786, 0x48ef16a879587d0a,
   0xf513d4e179e832f1, 0x05a332ffb8733023, 0xfc1c4594213211f3, 0xa6223c4c7f993d3e,
   0x13ea4f306fb3495a, 0x4ecec0dd3a52915b, 0xb815e197eeb93777, 0xf26bc45b59b2b030,
   0xe33be838b98e03a4, 0xe3c3f8e805124cab, 0x4759b8c877e900bd, 0xb55b7a3f17d6da77,
   0x4326bea068f20fac, 0xfe2918aa229b5216, 0xbeb6edc0a3e417b1, 0xac653eb28dc1318c,
   0x593631e41ac53590, 0x5c9e760f2cd8b757, 0xefaff81e688dba87, 0x18155a662daf7084,
   0x5ef2ef45514c7fe5, 0x49e4374edf9cb871, 0xfc53d75d754c1a5c, 0xad974578ce8755ed,
   0x33ddd371543390bb, 0x7c967b58c60301b2, 0x959a55ef6c7dce64, 0x5318036607f5c68d,
   0x23acbd9700bbc338, 0xa3b40d53e17116f5, 0xc80f970abe696b90, 0x40587183d28f6df0,
   0x6f7218859d19b1b1, 0xf2789fe20426a99b, 0x7f84a1efcc97e584, 0xa1cae12450fa4f14,
   0xf092299cf8914eea, 0x9e94e6375d6bdc3d, 0x5a17c8716d8c7055, 0x9d26f129ee2db55a,
   0x666069692a76825f, 0xefcb852ecc4bb683, 0x7f71e7c17827f442, 0x4d6d338b5623fb8c,
   0xbf1ab56857056532, 0x633a5a46fa5095dd, 0x0b43593d15d89a5f, 0x2aece89b748f3630,
   0xc93694ef590838f2, 0x13d97d389cd5ce6a, 0x60b0d6d1cb9714af, 0x8ed4b67eda14f149,
   0xefdde0741d024fb5, 0x25e6709311152203, 0x397495a3eb6373ac, 0x50f0234029f6e29e]

def col (i : Nat) : GF2_64 := GF2_64.ofNat (phiCols.getD i 0)

/-- The sum of the first `n` columns whose bit of `x` is set. -/
def phiTo (f : Nat → GF2_64) (x : UInt64) : Nat → GF2_64
  | 0 => 0
  | n + 1 => phiTo f x n + if x.toBitVec.getLsbD n then f n else 0

def phi (x : UInt64) : GF2_64 := phiTo col x 64

theorem phiTo_xor (f : Nat → GF2_64) (x y : UInt64) : ∀ n, phiTo f (x ^^^ y) n = phiTo f x n + phiTo f y n
  | 0 => by simp only [phiTo]; grind
  | n + 1 => by
    simp only [phiTo, phiTo_xor f x y n, UInt64.toBitVec_xor, BitVec.getLsbD_xor]
    cases x.toBitVec.getLsbD n <;> cases y.toBitVec.getLsbD n <;> simp <;> grind

theorem phi_xor (x y : UInt64) : phi (x ^^^ y) = phi x + phi y := phiTo_xor _ _ _ _

theorem phi_zero : phi 0 = 0 := by decide +kernel

theorem phiTo_congr {f g : Nat → GF2_64} (x : UInt64) : ∀ n, (∀ i, i < n → f i = g i) → phiTo f x n = phiTo g x n
  | 0, _ => rfl
  | n + 1, h => by simp only [phiTo, phiTo_congr x n fun i hi => h i (by omega), h n (by omega)]

/-- A map that respects `xor` is the sum of its values on the bits. -/
theorem additive_eq (F : UInt64 → GF2_64) (h : ∀ x y, F (x ^^^ y) = F x + F y) (x : UInt64) :
    F x = phiTo (fun i => F (1 <<< UInt64.ofNat i)) x 64 := by
  have h0 : F 0 = 0 := by
    have := h 0 0
    rw [show (0 : UInt64) ^^^ 0 = 0 from rfl] at this
    grind
  have key : ∀ n, n ≤ 64 → F (UInt64.ofBitVec ((x.toBitVec.setWidth n).setWidth 64)) =
      phiTo (fun i => F (1 <<< UInt64.ofNat i)) x n := by
    intro n
    induction n with
    | zero =>
      intro _
      simp only [phiTo]
      rw [← h0]; congr 1
      apply UInt64.eq_of_toBitVec_eq
      ext i hi; simp
    | succ n ih =>
      intro hn
      simp only [phiTo, ← ih (by omega)]
      have hs : (1 <<< UInt64.ofNat n : UInt64).toBitVec = BitVec.twoPow 64 n := by
        rw [UInt64.toBitVec_shiftLeft]
        apply BitVec.eq_of_toNat_eq
        have : (UInt64.ofNat n).toBitVec.toNat = n := by
          show (UInt64.ofNat n).toNat = n
          rw [UInt64.toNat_ofNat']; omega
        simp only [BitVec.shiftLeft_eq', BitVec.toNat_umod, this]
        rw [show (64 : BitVec 64).toNat = 64 from rfl, Nat.mod_eq_of_lt (by omega)]
        simp [BitVec.toNat_twoPow, Nat.shiftLeft_eq]
      cases hb : x.toBitVec.getLsbD n with
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        rw [show ∀ a : GF2_64, a + 0 = a from fun a => by grind]
        congr 1
        apply UInt64.eq_of_toBitVec_eq
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        simp only [BitVec.getLsbD_setWidth]
        by_cases e : i = n
        · subst e; simp [hb]
        · have : (i < n + 1) ↔ (i < n) := by omega
          simp [this]
      | true =>
        simp only [ite_true]
        rw [← h]
        congr 1
        apply UInt64.eq_of_toBitVec_eq
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        rw [UInt64.toBitVec_xor, hs]
        simp only [BitVec.getLsbD_xor, BitVec.getLsbD_setWidth, BitVec.getLsbD_twoPow]
        by_cases e : i = n
        · subst e; simp [hb, hi]
        · have : (i < n + 1) ↔ (i < n) := by omega
          have e' : ¬ n = i := fun k => e k.symm
          simp [this, e']
  have := key 64 (Nat.le_refl _)
  simpa using this

/-- Two maps that respect `xor` and agree on the bits are one. -/
theorem additive_ext {F G : UInt64 → GF2_64} (hF : ∀ x y, F (x ^^^ y) = F x + F y) (hG : ∀ x y, G (x ^^^ y) = G x + G y)
    (h : ∀ i, i < 64 → F (1 <<< UInt64.ofNat i) = G (1 <<< UInt64.ofNat i)) (x : UInt64) : F x = G x := by
  rw [additive_eq F hF, additive_eq G hG]; exact phiTo_congr x 64 h

/-! ## The map is one-to-one -/

/-- The images of the bits under the inverse map. -/
def psiCols : List Nat :=
  [0x0000000000000001, 0x9b3d015ea4f228d4, 0xbda3d971fc0824ea, 0x07a0cc42c5907555,
   0x28ea359d67ea8d59, 0xcf944d50b44fe2f8, 0xd471b4b0996f62e6, 0x50a52fd89b5afe92,
   0x1790fe3cc63a2780, 0x8a1b551425942e20, 0x6117b49fa2624b9f, 0x7a90ea971813750d,
   0x562db84b4a0a71bd, 0x4cff8da00a978fbc, 0xc0c0c37e7b0fc498, 0x767b414c9a884bcd,
   0x8a7edf34e2cb704c, 0x42eed5959be4c188, 0x4506b9e5d1294b66, 0x845ef85584810148,
   0xcfcc2ba6787f28af, 0xde18732260f898f6, 0x27534e72b4866734, 0x6c9dfea59f486d67,
   0x92a3f3ded1645b09, 0xe3302ab59d58d483, 0xf62d361abb5a6a82, 0x6bd165b876c0f15c,
   0xadff255f313d8d1e, 0x9e35d638613649a4, 0x62868692c2f3b31f, 0xc85404bf4ae1e54d,
   0x9696dbe5acc6ef04, 0xefbbcf9dd7536aad, 0xaf7546ca26bbafbb, 0xed3a3bab03f274e7,
   0x18115c7aebb116fa, 0x69766937c9994782, 0xe5082835b300f787, 0x78f6cd903f160c2c,
   0x79015b9fe4ddfd0d, 0x0c3ccd9665e12590, 0xc659440b1ebdfe6b, 0x37cf181212362f72,
   0x2ff35dfcb3012dc5, 0x3f0e98b7ffd8c296, 0xbb58c85692b7b620, 0x4586461405a9e3c5,
   0xaa9dd211c3da4379, 0xe877b627e61c6f17, 0x78e94e3395e2a5b2, 0x3d4796287a20d2c4,
   0xf87e0937260a9471, 0x32de81402b711826, 0x522e4fe61974c525, 0x6c4ca76060df642d,
   0xaffe3a1989c158de, 0xbee5155a45a4a5a4, 0x589f3ef1d757b670, 0xba1111068ef45022,
   0xeec0bc86d9e9a165, 0x9b1d5fa92edb17f2, 0x26a26a2f709596ca, 0x21357b424764cf62]

/-- The word whose bits are an element's coefficients. -/
def word (a : GF2_64) : UInt64 := UInt64.ofNat a.val

theorem word_add (a b : GF2_64) : word (a + b) = word a ^^^ word b := by
  show UInt64.ofNat (a.val ^^^ b.val) = _
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_xor, word, word, UInt64.toNat_ofNat', UInt64.toNat_ofNat', UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt, Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (n := 64) a.isLt b.isLt)]

/-- The inverse map, read as an element. -/
def psi (a : GF2_64) : GF2_64 := phiTo (fun i => GF2_64.ofNat (psiCols.getD i 0)) (word a) 64

theorem ofNat_xor (x y : UInt64) : GF2_64.ofNat (x ^^^ y).toNat = GF2_64.ofNat x.toNat + GF2_64.ofNat y.toNat := by
  apply GF2_64.ext
  show (x ^^^ y).toNat % 2 ^ 64 = (x.toNat % 2 ^ 64) ^^^ (y.toNat % 2 ^ 64)
  rw [UInt64.toNat_xor, Nat.mod_eq_of_lt x.toNat_lt, Nat.mod_eq_of_lt y.toNat_lt,
    Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (n := 64) x.toNat_lt y.toNat_lt)]

/-- `psi` undoes `phi`. -/
theorem psi_phi (x : UInt64) : psi (phi x) = GF2_64.ofNat x.toNat := by
  refine additive_ext (F := fun x => psi (phi x)) (G := fun x => GF2_64.ofNat x.toNat) ?_ ofNat_xor ?_ x
  · intro x y
    show phiTo _ (word (phi (x ^^^ y))) 64 = _
    rw [phi_xor, word_add, phiTo_xor]; rfl
  · have : (List.range 64).all (fun i => decide (psi (phi (1 <<< UInt64.ofNat i)) =
        GF2_64.ofNat (1 <<< UInt64.ofNat i : UInt64).toNat)) = true := by decide +kernel
    exact fun i hi => of_decide_eq_true (List.all_eq_true.mp this i (List.mem_range.mpr hi))

/-- **Words that are read as one element are one word**: the reading of the tower's words is one-to-one, so what a
theorem says of `phi` of a word it says of the word. -/
theorem phi_inj {x y : UInt64} (h : phi x = phi y) : x = y := by
  have e := congrArg psi h
  rw [psi_phi, psi_phi] at e
  have v := congrArg GF2_64.val e
  have := x.toNat_lt
  have := y.toNat_lt
  apply UInt64.toNat_inj.mp
  have vx : (GF2_64.ofNat x.toNat).val = x.toNat % 2 ^ 64 := rfl
  have vy : (GF2_64.ofNat y.toNat).val = y.toNat % 2 ^ 64 := rfl
  rw [vx, vy] at v
  omega

/-! ## The generators -/

def x3 : GF2_64 := phi 0x100
def x4 : GF2_64 := phi 0x10000
def x5 : GF2_64 := phi 0x100000000
def omega : GF2_64 := phi 2

theorem x4_sq : x4 * x4 = 1 + x3 * x4 := by decide +kernel
theorem x5_sq : x5 * x5 = 1 + x4 * x5 := by decide +kernel
theorem omega_sq : omega * omega = omega + 1 := by decide +kernel
/-- The root of the modulus that `dsig-solana-wire` maps `X` to. -/
theorem phi_root : phi 0x9b3d015ea4f228d4 = GF2_64.ofNat 2 := by decide +kernel

theorem mask_xor (x y m : UInt64) : (x ^^^ y) &&& m = (x &&& m) ^^^ (y &&& m) :=
  UInt64.eq_of_toBitVec_eq (BitVec.eq_of_getLsbD_eq fun i _ => by
    simp only [UInt64.toBitVec_and, UInt64.toBitVec_xor, BitVec.getLsbD_and, BitVec.getLsbD_xor, Bool.and_xor_distrib_right])

/-- A word is its four limbs. -/
theorem phi_limbs (w : UInt64) :
    phi w = phi (w &&& 0xffff) + x4 * phi ((w >>> 16) &&& 0xffff) + x5 * phi ((w >>> 32) &&& 0xffff) +
      x4 * x5 * phi (w >>> 48) := by
  refine additive_ext (G := fun w => phi (w &&& 0xffff) + x4 * phi ((w >>> 16) &&& 0xffff) +
    x5 * phi ((w >>> 32) &&& 0xffff) + x4 * x5 * phi (w >>> 48)) phi_xor ?_ ?_ w
  · intro x y
    have e : ∀ s : UInt64, (x ^^^ y) >>> s = x >>> s ^^^ y >>> s := fun s => by
      apply UInt64.eq_of_toBitVec_eq
      simp [UInt64.toBitVec_shiftRight, BitVec.ushiftRight_xor_distrib]
    simp only [e, mask_xor, phi_xor]
    grind
  · have : (List.range 64).all (fun i => decide (phi (1 <<< UInt64.ofNat i) =
        phi ((1 <<< UInt64.ofNat i) &&& 0xffff) + x4 * phi (((1 <<< UInt64.ofNat i) >>> 16) &&& 0xffff) +
        x5 * phi (((1 <<< UInt64.ofNat i) >>> 32) &&& 0xffff) + x4 * x5 * phi ((1 <<< UInt64.ofNat i) >>> 48))) = true := by
      decide +kernel
    exact fun i hi => of_decide_eq_true (List.all_eq_true.mp this i (List.mem_range.mpr hi))

/-- What `timesX0` leaves: `lo + hi` where `hi` is the odd bits moved down, and `lo` both kinds, moved up. -/
def x0lo (w : UInt64) : UInt64 := ((w &&& 0x5555555555555555) ^^^ ((w >>> (1 : UInt64)) &&& 0x5555555555555555)) <<< (1 : UInt64)
def x0hi (w : UInt64) : UInt64 := (w >>> (1 : UInt64)) &&& 0x5555555555555555

theorem phi_x0 (w : UInt64) : phi (x0lo w) + phi (x0hi w) = omega * phi w := by
  refine additive_ext (F := fun w => phi (x0lo w) + phi (x0hi w)) (G := fun w => omega * phi w) ?_ ?_ ?_ w
  · intro x y
    have a : x0lo (x ^^^ y) = x0lo x ^^^ x0lo y := by
      simp only [x0lo, mask_xor, UInt64.shiftRight_xor, UInt64.shiftLeft_xor]; ac_rfl
    have b : x0hi (x ^^^ y) = x0hi x ^^^ x0hi y := by simp only [x0hi, mask_xor, UInt64.shiftRight_xor]
    simp only [a, b, phi_xor]; grind
  · intro x y; simp only [phi_xor]; grind
  · have : (List.range 64).all (fun i => decide (phi (x0lo (1 <<< UInt64.ofNat i)) + phi (x0hi (1 <<< UInt64.ofNat i)) =
        omega * phi (1 <<< UInt64.ofNat i))) = true := by decide +kernel
    exact fun i hi => of_decide_eq_true (List.all_eq_true.mp this i (List.mem_range.mpr hi))

/-! ## Limbs put together -/

theorem and_ffff {a : UInt64} (h : a < 65536) : a &&& 0xffff = a := by
  apply UInt64.toNat_inj.mp
  have := UInt64.lt_iff_toNat_lt.mp h
  rw [UInt64.toNat_and, show (0xffff : UInt64).toNat = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  simp only [UInt64.reduceToNat] at this; omega

theorem xor_lt {a b : UInt64} (ha : a < 65536) (hb : b < 65536) : a ^^^ b < 65536 := by
  rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_xor]
  exact Nat.xor_lt_two_pow (n := 16) (UInt64.lt_iff_toNat_lt.mp ha) (UInt64.lt_iff_toNat_lt.mp hb)

/-- A limb moved up by one limb, by two and by three. -/
theorem phi_up (w : UInt64) :
    phi ((w &&& 0xffff) <<< 16) = x4 * phi (w &&& 0xffff) ∧
    phi ((w &&& 0xffff) <<< 16 <<< 16) = x5 * phi (w &&& 0xffff) ∧
    phi ((w &&& 0xffff) <<< 16 <<< 16 <<< 16) = x4 * x5 * phi (w &&& 0xffff) := by
  refine ⟨?_, ?_, ?_⟩
  · refine additive_ext (F := fun w => phi ((w &&& 0xffff) <<< 16)) (G := fun w => x4 * phi (w &&& 0xffff)) ?_ ?_ ?_ w
    · intro x y; simp only [mask_xor, UInt64.shiftLeft_xor, phi_xor]
    · intro x y; simp only [mask_xor, phi_xor]; grind
    · have : (List.range 64).all (fun i => decide (phi (((1 <<< UInt64.ofNat i) &&& 0xffff) <<< 16) =
          x4 * phi ((1 <<< UInt64.ofNat i) &&& 0xffff))) = true := by decide +kernel
      exact fun i hi => of_decide_eq_true (List.all_eq_true.mp this i (List.mem_range.mpr hi))
  · refine additive_ext (F := fun w => phi ((w &&& 0xffff) <<< 16 <<< 16)) (G := fun w => x5 * phi (w &&& 0xffff)) ?_ ?_ ?_ w
    · intro x y; simp only [mask_xor, UInt64.shiftLeft_xor, phi_xor]
    · intro x y; simp only [mask_xor, phi_xor]; grind
    · have : (List.range 64).all (fun i => decide (phi (((1 <<< UInt64.ofNat i) &&& 0xffff) <<< 16 <<< 16) =
          x5 * phi ((1 <<< UInt64.ofNat i) &&& 0xffff))) = true := by decide +kernel
      exact fun i hi => of_decide_eq_true (List.all_eq_true.mp this i (List.mem_range.mpr hi))
  · refine additive_ext (F := fun w => phi ((w &&& 0xffff) <<< 16 <<< 16 <<< 16))
      (G := fun w => x4 * x5 * phi (w &&& 0xffff)) ?_ ?_ ?_ w
    · intro x y; simp only [mask_xor, UInt64.shiftLeft_xor, phi_xor]
    · intro x y; simp only [mask_xor, phi_xor]; grind
    · have : (List.range 64).all (fun i => decide (phi (((1 <<< UInt64.ofNat i) &&& 0xffff) <<< 16 <<< 16 <<< 16) =
          x4 * x5 * phi ((1 <<< UInt64.ofNat i) &&& 0xffff))) = true := by decide +kernel
      exact fun i hi => of_decide_eq_true (List.all_eq_true.mp this i (List.mem_range.mpr hi))

/-- Four limbs as a word, as `pack` shifts them together. -/
theorem phi_pack {l0 l1 l2 l3 : UInt64} (h1 : l1 < 65536) (h2 : l2 < 65536) (h3 : l3 < 65536) :
    phi (((l3 <<< 16 ^^^ l2) <<< 16 ^^^ l1) <<< 16 ^^^ l0) = phi l0 + x4 * phi l1 + x5 * phi l2 + x4 * x5 * phi l3 := by
  have e1 := (phi_up l1).1
  have e2 := (phi_up l2).2.1
  have e3 := (phi_up l3).2.2
  rw [and_ffff h1] at e1
  rw [and_ffff h2] at e2
  rw [and_ffff h3] at e3
  simp only [UInt64.shiftLeft_xor, phi_xor, e1, e2, e3]
  grind

/-! ## Three words -/

/-- The element of `GF(2^192)` whose coefficients the three words of the tower are. -/
def val3 (a b c : UInt64) : K192 := K192.mk3 (phi a) (phi b) (phi c)

theorem add_def (a b : GF2_64) : add a b = a + b := rfl
theorem mul_def (a b : GF2_64) : mul a b = a * b := rfl
theorem neg_def (a : GF2_64) : neg a = a := rfl
theorem zero_def : (zero : GF2_64) = 0 := rfl
theorem one_def : (one : GF2_64) = 1 := rfl

theorem mk3_mul (a b c d e f : GF2_64) :
    mul (K192.mk3 a b c) (K192.mk3 d e f) =
      K192.mk3 (a * d + b * f + c * e) (a * e + b * d + b * f + c * e + c * f) (a * f + b * e + c * d + c * f) := by
  apply K.ext
  show modg [one, one, zero] (pmul [a, b, c] [d, e, f]) = [_, _, _]
  simp only [pmul, padd, psmul, modg, mulXmod, addHead, List.replicate, List.length,
    List.dropLast, List.getLastD]
  simp only [add_def, mul_def, neg_def, zero_def, one_def, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_⟩ <;> grind

/-- Three words that are read as one element of `GF(2^192)` are the same three words. -/
theorem val3_inj {a b c a' b' c' : UInt64} (h : val3 a b c = val3 a' b' c') : a = a' ∧ b = b' ∧ c = c' := by
  have l : [phi a, phi b, phi c] = [phi a', phi b', phi c'] := congrArg (·.val) h
  simp only [List.cons.injEq, and_true] at l
  exact ⟨phi_inj l.1, phi_inj l.2.1, phi_inj l.2.2⟩

end SolanaLift.Asm
