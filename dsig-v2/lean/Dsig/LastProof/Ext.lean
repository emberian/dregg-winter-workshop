-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Piop.Ext5Field
import Dsig.Spine.PrimeField
import Dsig.Tactics.StdAxioms

/-!
# `Dsig.LastProof.Ext` — the last proof's challenge field `E = F_p[X]/(X^6 - 31)`, `p = 15 · 2^27 + 1`

The last proof (`SolanaLift.LastProof`) commits over `F_p` and draws its challenges in `E`, an element being six residues, the
coefficient of `X^i` at `i`. Here `E` is a `LawfulIntegralDomain`, so the checks of `Dsig.LastProof.Hashed` (`AcceptsH`) and their
soundness are stated over it.

* `p_prime`: `p` is prime (Pocklington over `2^27`, base `31`).
* `PField p` is a field (`fieldOfFinite`: the inverse is `a^(p-2)`).
* `irreducible_m6`: `X^6 - 31` is irreducible over `F_p`, by Ben-Or's criterion (`irreducible_of_benOr_card`) with the inverses of
  `X^(p^i) - X` for `i = 1, 2, 3`, checked by kernel evaluation. `X^p = 31^((p-1)/6) X`, so the certificates are monomials.
* `Ext`: six coefficients; the product is `Σ_i c_i X^i` acting on the second factor with `X · v = (31 v_5, v_0, …, v_4)`.
  `toK` into `K m6` is injective and preserves every operation, so the ring laws and the absence of zero divisors come from
  `K m6` (`lawfulOfInj`, `domainOfInj`, `K.domain`).
* `ofWords`: the element of six numbers, each read modulo `p`; `ofWords_mul`, `ofWords_add`, `ofWords_sub` give the operations on
  numbers, as a program computes them: coefficient `k` of a product is `mulNat` modulo `p`.
-/

namespace Dsig.LastProof.Ext

open Dsig.Piop Dsig.BinField Dsig.Spine.PrimeField CommRingOps LawfulCommRing

set_option autoImplicit false

/-! ## The prime -/

def p : Nat := 2013265921

/-- `p - 1 = 2^27 · 15` and `2^27 > √p`: Pocklington with base `31`, which is not a square modulo `p`. -/
def pCert : Dsig.Sidecar.Prime.Cert := ⟨p, [.trial 2, .pock p 31 [(2, 27)]]⟩

theorem p_prime : Dsig.Sidecar.Prime.IsPrime p :=
  Dsig.Sidecar.Prime.check_sound (c := pCert) (by decide +kernel)

instance : PrimeModulus p := ⟨p_prime⟩

abbrev Fp := PField p

/-! ## `F_p` is a field -/

/-- All `p` residues. Proofs use its shape; nothing evaluates it. -/
noncomputable def elems : List Fp := (List.range p).map PField.ofNat

theorem length_elems : elems.length = p := by simp [elems]

theorem nodup_elems : elems.Nodup :=
  GF2_64.nodup_map_range PField.ofNat _ fun a b ha hb h => by
    have := congrArg PField.val h
    simp only [PField.ofNat_val, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
    exact this

theorem mem_elems (x : Fp) : x ∈ elems :=
  List.mem_map.mpr ⟨x.val, List.mem_range.mpr x.isLt, PField.ext (Nat.mod_eq_of_lt x.isLt)⟩

/-- The field `F_p`, the inverse `a^(p-2)` of `fieldOfFinite` (whose list of elements only its proof reads). -/
instance instLawfulField : LawfulField Fp where
  toLawfulIntegralDomain := PField.instLawfulIntegralDomain
  inv a := if a = zero then zero else powBin a (p - 2)
  inv_zero := by simp only [↓reduceIte]
  mul_inv_cancel a ha :=
    (fieldOfFinite elems nodup_elems mem_elems (fun a => if a = zero then zero else powBin a (p - 2))
      (by simp only [↓reduceIte])
      (fun a ha => by simp only [ha, ↓reduceIte, length_elems]; exact powBin_eq _ _)).mul_inv_cancel a ha

/-! ## `X^6 - 31` is irreducible -/

/-- The low coefficients of `X^6 - 31`: `X^6 + (p - 31)`. -/
def low6 : List Fp := [PField.ofNat (p - 31), zero, zero, zero, zero, zero]

def m6 : Modulus Fp := ⟨low6, by decide⟩

namespace M6

def ofNats (c₀ c₁ c₂ c₃ c₄ c₅ : Nat) : K m6 :=
  ⟨[PField.ofNat c₀, PField.ofNat c₁, PField.ofNat c₂, PField.ofNat c₃, PField.ofNat c₄, PField.ofNat c₅], rfl⟩

/-- `X^p`. -/
def W₁ : K m6 := ofNats 0 1314723124 0 0 0 0
/-- `X^(p^2)`. -/
def W₂ : K m6 := ofNats 0 1314723123 0 0 0 0
/-- `X^(p^3)`. -/
def W₃ : K m6 := ofNats 0 2013265920 0 0 0 0
/-- `(X^(p^i) - X)⁻¹`. -/
def V₁ : K m6 := ofNats 0 0 0 0 0 1256470816
def V₂ : K m6 := ofNats 0 0 0 0 0 1068264225
def V₃ : K m6 := ofNats 0 0 0 0 0 1980793890

theorem X_pow_q : powBin (K.X m6) p = W₁ := by decide +kernel
theorem W₁_pow_q : powBin W₁ p = W₂ := by decide +kernel
theorem W₂_pow_q : powBin W₂ p = W₃ := by decide +kernel
theorem cert₁ : mul V₁ (sub W₁ (K.X m6)) = one := by decide +kernel
theorem cert₂ : mul V₂ (sub W₂ (K.X m6)) = one := by decide +kernel
theorem cert₃ : mul V₃ (sub W₃ (K.X m6)) = one := by decide +kernel

end M6

/-- `X^6 - 31` is irreducible over `F_p`. -/
theorem irreducible_m6 : Irreducible m6.low :=
  irreducible_of_benOr_card elems nodup_elems mem_elems p length_elems m6 fun i h1 h2 => by
    have h2' : 2 * i ≤ 6 := h2
    rcases (show i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl
    · refine ⟨M6.V₁, ?_⟩
      rw [Nat.pow_one, ← powBin_eq, M6.X_pow_q]
      exact M6.cert₁
    · refine ⟨M6.V₂, ?_⟩
      rw [Nat.pow_two, npow_mul_exp, ← powBin_eq (K.X m6) p, M6.X_pow_q, ← powBin_eq M6.W₁ p, M6.W₁_pow_q]
      exact M6.cert₂
    · refine ⟨M6.V₃, ?_⟩
      rw [show p ^ 3 = p * p * p by rw [Nat.pow_succ, Nat.pow_two], npow_mul_exp, npow_mul_exp,
        ← powBin_eq (K.X m6) p, M6.X_pow_q, ← powBin_eq M6.W₁ p, M6.W₁_pow_q, ← powBin_eq M6.W₂ p, M6.W₂_pow_q]
      exact M6.cert₃

/-! ## The field -/

/-- An element of `E`: the coefficients of `1, X, …, X^5`. -/
structure Ext where
  c0 : Fp
  c1 : Fp
  c2 : Fp
  c3 : Fp
  c4 : Fp
  c5 : Fp
  deriving DecidableEq

namespace Ext

theorem ext {a b : Ext} (h0 : a.c0 = b.c0) (h1 : a.c1 = b.c1) (h2 : a.c2 = b.c2) (h3 : a.c3 = b.c3)
    (h4 : a.c4 = b.c4) (h5 : a.c5 = b.c5) : a = b := by
  cases a; cases b; simp only at h0 h1 h2 h3 h4 h5; subst h0 h1 h2 h3 h4 h5; rfl

def zero : Ext := ⟨CommRingOps.zero, CommRingOps.zero, CommRingOps.zero, CommRingOps.zero, CommRingOps.zero, CommRingOps.zero⟩
def one : Ext := ⟨CommRingOps.one, CommRingOps.zero, CommRingOps.zero, CommRingOps.zero, CommRingOps.zero, CommRingOps.zero⟩
def add (a b : Ext) : Ext :=
  ⟨CommRingOps.add a.c0 b.c0, CommRingOps.add a.c1 b.c1, CommRingOps.add a.c2 b.c2, CommRingOps.add a.c3 b.c3,
    CommRingOps.add a.c4 b.c4, CommRingOps.add a.c5 b.c5⟩
def neg (a : Ext) : Ext :=
  ⟨CommRingOps.neg a.c0, CommRingOps.neg a.c1, CommRingOps.neg a.c2, CommRingOps.neg a.c3, CommRingOps.neg a.c4, CommRingOps.neg a.c5⟩
def sub (a b : Ext) : Ext := Ext.add a (Ext.neg b)
def scale (s : Fp) (a : Ext) : Ext :=
  ⟨CommRingOps.mul s a.c0, CommRingOps.mul s a.c1, CommRingOps.mul s a.c2, CommRingOps.mul s a.c3, CommRingOps.mul s a.c4,
    CommRingOps.mul s a.c5⟩
/-- `X · v`, with `X^6 = 31`. -/
def shiftX (a : Ext) : Ext := ⟨CommRingOps.mul (PField.ofNat 31) a.c5, a.c0, a.c1, a.c2, a.c3, a.c4⟩
/-- `(Σ cs_i X^i) · v`. -/
def actCoeffs : List Fp → Ext → Ext
  | [], _ => Ext.zero
  | c :: cs, v => Ext.add (Ext.scale c v) (actCoeffs cs (Ext.shiftX v))
def toCoeffs (a : Ext) : List Fp := [a.c0, a.c1, a.c2, a.c3, a.c4, a.c5]
def mul (a b : Ext) : Ext := actCoeffs (toCoeffs a) b

/-- Coefficient `i`, zero from `6` on. -/
def coeff (a : Ext) : Nat → Fp
  | 0 => a.c0
  | 1 => a.c1
  | 2 => a.c2
  | 3 => a.c3
  | 4 => a.c4
  | 5 => a.c5
  | _ => CommRingOps.zero

end Ext

instance instCommRingOps : CommRingOps Ext where
  zero := Ext.zero
  one := Ext.one
  add := Ext.add
  mul := Ext.mul
  neg := Ext.neg
  sub := Ext.sub

/-! ## `Ext` in `K m6` -/

def toK (a : Ext) : K m6 := ⟨[a.c0, a.c1, a.c2, a.c3, a.c4, a.c5], rfl⟩

theorem toK_inj (a b : Ext) (h : toK a = toK b) : a = b := by
  have h' := congrArg Subtype.val h
  simp only [toK, List.cons.injEq] at h'
  exact Ext.ext h'.1 h'.2.1 h'.2.2.1 h'.2.2.2.1 h'.2.2.2.2.1 h'.2.2.2.2.2.1

theorem toK_zero : toK Ext.zero = (zero : K m6) := by decide
theorem toK_one : toK Ext.one = (one : K m6) := by decide
theorem toK_add (a b : Ext) : toK (Ext.add a b) = add (toK a) (toK b) := rfl
theorem toK_neg (a : Ext) : toK (Ext.neg a) = neg (toK a) := rfl
theorem toK_sub (a b : Ext) : toK (Ext.sub a b) = sub (toK a) (toK b) := rfl
theorem toK_scale (s : Fp) (v : Ext) : toK (Ext.scale s v) = K.smul m6 s (toK v) := rfl

private theorem neg31 : (PField.ofNat (p - 31) : Fp) = neg (PField.ofNat 31) := by decide

theorem toK_shiftX (v : Ext) : toK (Ext.shiftX v) = K.mulX m6 (toK v) := by
  apply K.ext
  show [mul (PField.ofNat 31) v.c5, v.c0, v.c1, v.c2, v.c3, v.c4] =
    padd [zero, v.c0, v.c1, v.c2, v.c3, v.c4] (psmul (neg v.c5) low6)
  simp only [low6, psmul, padd, neg31, mul_neg, neg_mul, neg_neg, mul_zero, zero_add, add_zero, mul_comm v.c5]

theorem toK_actCoeffs : ∀ (cs : List Fp) (v : Ext),
    toK (Ext.actCoeffs cs v) = mul (red m6 (Pol.mk cs)) (toK v)
  | [], v => by
    show toK Ext.zero = mul (red m6 (Pol.mk [])) (toK v)
    rw [← Pol.zero_def, red_zero, zero_mul]
    exact toK_zero
  | c :: cs, v => by
    show toK (Ext.add (Ext.scale c v) (Ext.actCoeffs cs (Ext.shiftX v))) = _
    rw [toK_add, toK_scale, toK_actCoeffs cs, toK_shiftX, Pol.mk_cons, red_add, red_mul, right_distrib,
      K.C_mul, mul_assoc, ← K.X_mul, mul_comm (K.X m6), ← mul_assoc]
    exact congrArg (add _) (mul_comm _ _)

theorem toK_mul (a b : Ext) : toK (Ext.mul a b) = mul (toK a) (toK b) := by
  have ha : toK a = red m6 (Pol.mk (Ext.toCoeffs a)) := (red_mk_val m6 (toK a)).symm
  rw [ha]
  exact toK_actCoeffs (Ext.toCoeffs a) b

instance instLawfulCommRing : LawfulCommRing Ext :=
  lawfulOfInj toK toK_inj toK_add toK_mul toK_neg toK_sub toK_zero toK_one

/-- **`E` is an integral domain**: `X^6 - 31` is irreducible over `F_p`. -/
instance instLawfulIntegralDomain : LawfulIntegralDomain Ext :=
  @domainOfInj Ext (K m6) instLawfulCommRing (K.domain m6 irreducible_m6) toK toK_inj toK_mul toK_zero toK_one

/-! ## Elements from numbers -/

/-- The element whose coefficients are six numbers, each modulo `p`. -/
def ofWords (w : Nat → Nat) : Ext := ⟨.ofNat (w 0), .ofNat (w 1), .ofNat (w 2), .ofNat (w 3), .ofNat (w 4), .ofNat (w 5)⟩

theorem coeff_ofWords (w : Nat → Nat) (i : Nat) (hi : i < 6) : (ofWords w).coeff i = PField.ofNat (w i) := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Coefficient `k` of a product of the elements with coefficients `a` and `b`, before the reduction modulo `p`. -/
def mulNat (a b : Nat → Nat) (k : Nat) : Nat :=
  ((List.range (k + 1)).map fun i => a i * b (k - i)).sum +
  31 * (((List.range 6).filter fun i => k < i).map fun i => a i * b (k + 6 - i)).sum

theorem mulNat_0 (a b : Nat → Nat) : mulNat a b 0 =
    a 0 * b 0 + 0 + 31 * (a 1 * b 5 + (a 2 * b 4 + (a 3 * b 3 + (a 4 * b 2 + (a 5 * b 1 + 0))))) := rfl
theorem mulNat_1 (a b : Nat → Nat) : mulNat a b 1 =
    a 0 * b 1 + (a 1 * b 0 + 0) + 31 * (a 2 * b 5 + (a 3 * b 4 + (a 4 * b 3 + (a 5 * b 2 + 0)))) := rfl
theorem mulNat_2 (a b : Nat → Nat) : mulNat a b 2 =
    a 0 * b 2 + (a 1 * b 1 + (a 2 * b 0 + 0)) + 31 * (a 3 * b 5 + (a 4 * b 4 + (a 5 * b 3 + 0))) := rfl
theorem mulNat_3 (a b : Nat → Nat) : mulNat a b 3 =
    a 0 * b 3 + (a 1 * b 2 + (a 2 * b 1 + (a 3 * b 0 + 0))) + 31 * (a 4 * b 5 + (a 5 * b 4 + 0)) := rfl
theorem mulNat_4 (a b : Nat → Nat) : mulNat a b 4 =
    a 0 * b 4 + (a 1 * b 3 + (a 2 * b 2 + (a 3 * b 1 + (a 4 * b 0 + 0)))) + 31 * (a 5 * b 5 + 0) := rfl
theorem mulNat_5 (a b : Nat → Nat) : mulNat a b 5 =
    a 0 * b 5 + (a 1 * b 4 + (a 2 * b 3 + (a 3 * b 2 + (a 4 * b 1 + (a 5 * b 0 + 0))))) + 31 * 0 := rfl

private theorem zeroF : (CommRingOps.zero : Fp) = PField.ofNat 0 := rfl

theorem ofWords_mul (a b : Nat → Nat) : CommRingOps.mul (ofWords a) (ofWords b) = ofWords (mulNat a b) := by
  show Ext.mul (ofWords a) (ofWords b) = ofWords (mulNat a b)
  apply Ext.ext <;>
  simp only [Ext.mul, Ext.toCoeffs, Ext.actCoeffs, Ext.add, Ext.scale, Ext.shiftX, Ext.zero, ofWords, zeroF,
    ← PField.ofNat_add, ← PField.ofNat_mul, mulNat_0, mulNat_1, mulNat_2, mulNat_3, mulNat_4, mulNat_5] <;>
  refine congrArg PField.ofNat ?_ <;>
  simp only [Nat.add_zero, Nat.mul_zero, Nat.left_distrib] <;>
  first | ac_rfl | grind

theorem ofWords_add (a b : Nat → Nat) : CommRingOps.add (ofWords a) (ofWords b) = ofWords (fun i => a i + b i) := by
  show Ext.add (ofWords a) (ofWords b) = _
  apply Ext.ext <;> exact (PField.ofNat_add _ _).symm

private theorem sub_ofNat (x y : Nat) :
    CommRingOps.add (PField.ofNat x : Fp) (CommRingOps.neg (PField.ofNat y)) = PField.ofNat (x % p + p - y % p) := by
  apply PField.ext
  show (x % p + (p - y % p) % p) % p = (x % p + p - y % p) % p
  have hy : y % p < p := Nat.mod_lt _ (by decide)
  rw [show x % p + p - y % p = x % p + (p - y % p) by omega, Nat.add_mod_mod]

theorem ofWords_sub (a b : Nat → Nat) :
    CommRingOps.sub (ofWords a) (ofWords b) = ofWords (fun i => a i % p + p - b i % p) := by
  show Ext.add (ofWords a) (Ext.neg (ofWords b)) = _
  apply Ext.ext <;> exact sub_ofNat _ _

theorem ofWords_congr {a b : Nat → Nat} (h : ∀ i, i < 6 → a i % p = b i % p) : ofWords a = ofWords b :=
  Ext.ext ((PField.ofNat_eq_iff _ _).mpr (h 0 (by decide))) ((PField.ofNat_eq_iff _ _).mpr (h 1 (by decide)))
    ((PField.ofNat_eq_iff _ _).mpr (h 2 (by decide))) ((PField.ofNat_eq_iff _ _).mpr (h 3 (by decide)))
    ((PField.ofNat_eq_iff _ _).mpr (h 4 (by decide))) ((PField.ofNat_eq_iff _ _).mpr (h 5 (by decide)))

theorem ofWords_inj {a b : Nat → Nat} (ha : ∀ i, i < 6 → a i < p) (hb : ∀ i, i < 6 → b i < p)
    (h : ofWords a = ofWords b) : ∀ i, i < 6 → a i = b i := by
  intro i hi
  have h' := congrArg (fun e : Ext => (e.coeff i).val) h
  simp only [coeff_ofWords _ _ hi, PField.ofNat_val, Nat.mod_eq_of_lt (ha i hi), Nat.mod_eq_of_lt (hb i hi)] at h'
  exact h'

theorem ofWords_zero : ofWords (fun _ => 0) = CommRingOps.zero := by decide

theorem ofWords_one : ofWords (fun i => if i = 0 then 1 else 0) = CommRingOps.one := by decide

theorem natToRing_c0 : ∀ n : Nat, (natToRing n : Ext).c0 = PField.ofNat n
  | 0 => rfl
  | n + 1 => by
    show CommRingOps.add (CommRingOps.one : Fp) (natToRing n : Ext).c0 = PField.ofNat (n + 1)
    rw [natToRing_c0 n, Nat.add_comm n 1, PField.ofNat_add]
    rfl

/-- The numbers below `p` are distinct in `E`. -/
theorem natToRing_inj (a b : Nat) (ha : a < p) (hb : b < p) (h : (natToRing a : Ext) = natToRing b) : a = b := by
  have h' := congrArg (fun e : Ext => e.c0.val) h
  simp only [natToRing_c0, PField.ofNat_val, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h'
  exact h'

end Dsig.LastProof.Ext

#assert_std_axioms Dsig.LastProof.Ext.p_prime Dsig.LastProof.Ext.irreducible_m6 Dsig.LastProof.Ext.instLawfulField
  Dsig.LastProof.Ext.instLawfulCommRing Dsig.LastProof.Ext.instLawfulIntegralDomain Dsig.LastProof.Ext.ofWords_mul
  Dsig.LastProof.Ext.ofWords_add Dsig.LastProof.Ext.ofWords_sub Dsig.LastProof.Ext.ofWords_congr
  Dsig.LastProof.Ext.ofWords_inj Dsig.LastProof.Ext.ofWords_zero Dsig.LastProof.Ext.ofWords_one
  Dsig.LastProof.Ext.natToRing_inj
