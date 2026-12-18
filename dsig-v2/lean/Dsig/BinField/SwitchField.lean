import Dsig.BinField.BinExt
import Dsig.Piop.FieldSwitch

/-!
# `Dsig.BinField.SwitchField` — `GF(2^192)`, and the field `GF(2^960)` the switch runs in

* `K192 = GF(2^64)[Z] / (Z^3 + Z + 1)`, `|K192| = 2^192`, the field of the Keccak GKR's layers
  in the narrow prototype: `Z^3 + Z + 1` is irreducible over `GF2_64` (`irreducible_mK192`).
* `A = E[Z] / (Z^3 + Z + 1)` over `E = BinExt320`, `|A| = 2^960`: `Z^3 + Z + 1` stays irreducible
  over `E` (`irreducible_mA`; its roots generate `GF(8)`, which is not inside `GF(2^320)` as `3`
  does not divide `320`), so `A` is an integral domain and `Dsig.Piop.FieldSwitch` applies with
  `R = A`. Both by Ben-Or (`irreducible_of_benOr`): for a cubic only `i = 1` is checked, an
  inverse of `Z^q - Z` in the quotient. `Z` lies in `GF(8)`, so `Z^(2^k)` depends on `k mod 3`
  (`sqIter_period`): `Z^(2^64) = Z^2` and `Z^(2^320) = Z^4 = Z^2 + Z`, and the kernel evaluates
  two squarings, not 64 or 320.
* `ιE : E → A`, the constants, a ring map (`ιE_add`, `ιE_mul`, `ιE_sub`) and injective; the
  challenge set `SE = E.map ιE` has `2^320` distinct elements.
* `mle_map`: a multilinear extension commutes with a ring map, so a bit table's extension in `A`
  at `ιE`-images is the `ιE`-image of its extension in `E` (`mle_bits_ιE`): the switch's last
  value `t` is the opening's claim in `E`.
* `switch_sound_A`, `batch_sound_A`: the switch's soundness with challenges from `E`, error
  `2 n / 2^320` and `switchErrorNumerator n / 2^320`.

`K192`'s embedding into `A` (sending `Z` to `Z` and `GF(2^64)` into `E`) is not stated here:
the theorems quantify over every point of `A^n`, which contains the images of `K192^n`.
-/

namespace Dsig.BinField

set_option autoImplicit false

open Dsig.Piop Dsig.Piop.Twist Dsig.Piop.FieldSwitch CommRingOps LawfulCommRing

/-- `Z^(2^k)` depends on `k mod 3` once `Z^8 = Z`. -/
theorem sqIter_period {R : Type} [CommRingOps R] (a : R) (h : sqIter a 3 = a) :
    ∀ k j, sqIter a (3 * k + j) = sqIter a j
  | 0, j => by rw [Nat.mul_zero, Nat.zero_add]
  | k + 1, j => by
    rw [show 3 * (k + 1) + j = 3 + (3 * k + j) by omega, ← BinExt320.sqIter_add, h,
      sqIter_period a h k j]

section XIter

variable {F : Type} [LawfulCommRing F] (m : Modulus F)

/-- `n` multiplications by `X`: a shift and one reduction each, so the kernel evaluates
`deg m` products in `F` per step rather than a full product in `K m`. -/
def xmulIter : Nat → K m → K m
  | 0, v => v
  | n + 1, v => K.mulX m (xmulIter n v)

theorem mul_npow_X : ∀ (n : Nat) (v : K m), mul (npow (K.X m) n) v = xmulIter m n v
  | 0, v => one_mul v
  | n + 1, v => by
    show mul (mul (K.X m) (npow (K.X m) n)) v = K.mulX m (xmulIter m n v)
    rw [mul_assoc, mul_npow_X n v, K.X_mul]

theorem sqIter_X (k : Nat) : sqIter (K.X m) k = xmulIter m (2 ^ k) one := by
  rw [sqIter_eq, ← mul_npow_X, mul_one]

/-- `v (X^(2^k) - X) = X^(2^k) v - X v`, by shifts. -/
theorem mul_sqIter_X_sub (v : K m) (k : Nat) :
    mul v (sub (sqIter (K.X m) k) (K.X m)) = sub (xmulIter m (2 ^ k) v) (K.mulX m v) := by
  rw [mul_comm, LawfulCommRing.sub_mul, sqIter_eq, mul_npow_X, K.X_mul]

end XIter

/-! ## `GF(2^192)` -/

/-- `Z^3 + Z + 1` over `GF2_64`. -/
def mK192 : Modulus GF2_64 := ⟨[one, one, zero], by decide⟩

/-- `GF(2^192) = GF(2^64)[Z] / (Z^3 + Z + 1)`. -/
abbrev K192 : Type := K mK192

namespace K192

def Z : K192 := K.X mK192

/-- `a + b Z + c Z^2`. -/
def mk3 (a b c : GF2_64) : K192 := ⟨[a, b, c], rfl⟩

theorem Z_period : sqIter Z 3 = Z := by
  rw [Z, sqIter_X]; decide +kernel

/-- `(Z^2 - Z) (Z + 1) = 1`, with `Z^(2^64) = Z^2`. -/
theorem cert : mul (mk3 one one zero) (sub (sqIter Z 1) Z) = one := by
  rw [Z, mul_sqIter_X_sub]; decide +kernel

theorem irreducible_mK192 : Irreducible mK192.low :=
  irreducible_of_benOr GF2_64.elems GF2_64.nodup_elems GF2_64.mem_elems 64
    GF2_64.length_elems mK192 fun i h1 h2 => by
      have h2' : 2 * i ≤ 3 := h2
      obtain rfl : i = 1 := by omega
      refine ⟨mk3 one one zero, ?_⟩
      rw [show 64 * 1 = 3 * 21 + 1 from rfl, show K.X mK192 = Z from rfl, sqIter_period Z Z_period]
      exact cert

instance instLawfulIntegralDomain : LawfulIntegralDomain K192 := K.domain mK192 irreducible_mK192

noncomputable def elems : List K192 := K.elems mK192 GF2_64.elems

theorem length_elems : elems.length = 2 ^ 192 := by
  rw [elems, K.length_elems, GF2_64.length_elems, ← Nat.pow_mul]; rfl

theorem nodup_elems : elems.Nodup := K.nodup_elems mK192 GF2_64.nodup_elems

end K192

/-! ## `A = GF(2^960)` -/

/-- `Z^3 + Z + 1` over `E = BinExt320`. -/
def mA : Modulus BinExt320 := ⟨[one, one, zero], by decide⟩

/-- `A = E[Z] / (Z^3 + Z + 1)`. -/
abbrev SwitchA : Type := K mA

namespace SwitchA

def Z : SwitchA := K.X mA

/-- `a + b Z + c Z^2`. -/
def mk3 (a b c : BinExt320) : SwitchA := ⟨[a, b, c], rfl⟩

theorem Z_period : sqIter Z 3 = Z := by
  rw [Z, sqIter_X]; decide +kernel

/-- `Z^2 (Z^2 + Z + 1) = 1`, with `Z^(2^320) - Z = Z^4 - Z = Z^2`. -/
theorem cert : mul (mk3 one one one) (sub (sqIter Z 2) Z) = one := by
  rw [Z, mul_sqIter_X_sub]; decide +kernel

theorem irreducible_mA : Irreducible mA.low :=
  irreducible_of_benOr BinExt320.elems BinExt320.nodup_elems BinExt320.mem_elems 320
    BinExt320.length_elems mA fun i h1 h2 => by
      have h2' : 2 * i ≤ 3 := h2
      obtain rfl : i = 1 := by omega
      refine ⟨mk3 one one one, ?_⟩
      rw [show 320 * 1 = 3 * 106 + 2 from rfl, show K.X mA = Z from rfl, sqIter_period Z Z_period]
      exact cert

instance instLawfulIntegralDomain : LawfulIntegralDomain SwitchA := K.domain mA irreducible_mA

end SwitchA

/-! ## `E` inside `A` -/

/-- The constant `e` of `A`. -/
def ιE (e : BinExt320) : SwitchA := ⟨[e, zero, zero], rfl⟩

theorem ιE_inj (a b : BinExt320) (h : ιE a = ιE b) : a = b := by
  have := congrArg Subtype.val h
  simpa [ιE] using this

theorem ιE_eq_red (e : BinExt320) : ιE e = red mA (Pol.C e) := by
  have hp : Pol.C e = Pol.mk [e, zero, zero] := Pol.sound (fun n => by
    rcases n with _ | _ | _ | n <;> rfl)
  rw [hp, red_mk]
  exact K.ext (modg_self mA [e, zero, zero] rfl).symm

theorem ιE_add (a b : BinExt320) : ιE (add a b) = add (ιE a) (ιE b) := by
  rw [ιE_eq_red, ιE_eq_red, ιE_eq_red, Pol.C_add, red_add]

theorem ιE_mul (a b : BinExt320) : ιE (mul a b) = mul (ιE a) (ιE b) := by
  rw [ιE_eq_red, ιE_eq_red, ιE_eq_red, Pol.C_mul, red_mul]

theorem ιE_zero : ιE zero = zero := rfl

theorem ιE_one : ιE one = one := by
  rw [ιE_eq_red, Pol.C_one, red_one]

theorem ιE_neg (a : BinExt320) : ιE (neg a) = neg (ιE a) := by
  have h : add (ιE (neg a)) (ιE a) = zero := by
    rw [← ιE_add, add_left_neg, ιE_zero]
  calc ιE (neg a) = add (ιE (neg a)) (add (ιE a) (neg (ιE a))) := by
        rw [add_right_neg, add_zero]
    _ = neg (ιE a) := by rw [← add_assoc, h, zero_add]

theorem ιE_sub (a b : BinExt320) : ιE (sub a b) = sub (ιE a) (ιE b) := by
  rw [sub_eq_add_neg, sub_eq_add_neg, ιE_add, ιE_neg]

/-- The challenge set: the `2^320` elements of `E`, in `A`. -/
noncomputable def SE : List SwitchA := BinExt320.elems.map ιE

theorem length_SE : SE.length = 2 ^ 320 := by
  rw [SE, List.length_map, BinExt320.length_elems]

theorem nodup_map_ιE : ∀ l : List BinExt320, l.Nodup → (l.map ιE).Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, nodup_map_ιE l h.2⟩
    obtain ⟨b, hb, he⟩ := List.mem_map.mp hm
    exact h.1 (ιE_inj b a he ▸ hb)

theorem nodup_SE : SE.Nodup := nodup_map_ιE _ BinExt320.nodup_elems

/-! ## Multilinear extensions commute with a ring map -/

section Map

variable {R R' : Type} [LawfulCommRing R] [LawfulCommRing R'] (φ : R → R')
  (hadd : ∀ a b, φ (add a b) = add (φ a) (φ b)) (hmul : ∀ a b, φ (mul a b) = mul (φ a) (φ b))
  (hsub : ∀ a b, φ (sub a b) = sub (φ a) (φ b))
include hadd hmul hsub

theorem foldAll_map : ∀ (rs : List R) (v : Nat → R) (j : Nat),
    foldAll (fun i => φ (v i)) (rs.map φ) j = φ (foldAll v rs j)
  | [], _, _ => rfl
  | r :: rs, v, j => by
    have h : foldLow (fun i => φ (v i)) (φ r) = fun i => φ (foldLow v r i) := by
      funext i
      show add (φ (v (2 * i))) (mul (φ r) (sub (φ (v (2 * i + 1))) (φ (v (2 * i))))) = _
      rw [← hsub, ← hmul, ← hadd]
      rfl
    show foldAll (foldLow (fun i => φ (v i)) (φ r)) (rs.map φ) j = _
    rw [h, foldAll_map rs (foldLow v r) j]
    rfl

/-- **A multilinear extension commutes with a ring map.** -/
theorem mle_map (v : Nat → R) (rs : List R) :
    mle (fun i => φ (v i)) (rs.map φ) = φ (mle v rs) :=
  foldAll_map φ hadd hmul hsub rs v 0

end Map

/-- A bit table's extension in `A` at a point of `E^n` is its extension in `E` there. -/
theorem mle_bits_ιE (T : Nat → Bool) (rs : List BinExt320) :
    mle (fun i => (bitVal (T i) : SwitchA)) (rs.map ιE) = ιE (mle (fun i => bitVal (T i)) rs) := by
  have h : (fun i => (bitVal (T i) : SwitchA)) = fun i => ιE (bitVal (T i)) := by
    funext i
    cases T i
    · rfl
    · exact ιE_one.symm
  rw [h]
  exact mle_map ιE ιE_add ιE_mul ιE_sub _ rs

/-! ## The switch over `A` with challenges from `E` -/

/-- **The switch at `A = GF(2^960)` with challenges from `E = GF(2^320)`:** from a false claim on
a bit table, the run ends at `eq(z, r) · ιE (T~(r))` (`mle_bits_ιE`) on at most
`2 n (2^320)^(n-1)` of the `r ∈ SE^n`. -/
theorem switch_sound_A (z : List SwitchA) (T : Nat → Bool) (P : List SwitchA → UniPoly SwitchA)
    (claim : SwitchA) (hfalse : claim ≠ mle (fun i => bitVal (T i)) z) :
    ((tuples SE z.length).filter (fun rs => decide (scRun P (fun _ => 2) [] claim rs
        = some (mul (eqPoints z rs) (mle (fun i => bitVal (T i)) rs))))).length * 2 ^ 320
      ≤ (2 * z.length) * (2 ^ 320) ^ z.length := by
  have h := switch_sound SE nodup_SE z _ P claim hfalse
  rw [length_SE] at h
  exact h

/-- **The batched switch at `A` with challenges from `E`:** error
`switchErrorNumerator n / 2^320`. -/
theorem batch_sound_A (z0 z1 : List SwitchA) (hz : z1.length = z0.length) (T0 T1 : Nat → Bool)
    (P : SwitchA → List SwitchA → UniPoly SwitchA) (c0 c1 : SwitchA)
    (hfalse : c0 ≠ mle (fun i => bitVal (T0 i)) z0 ∨ c1 ≠ mle (fun i => bitVal (T1 i)) z1) :
    ((tuples SE (z0.length + 2)).filter
        (batchAccepts z0 z1 (fun i => bitVal (T0 i)) (fun i => bitVal (T1 i)) P c0 c1)).length
        * 2 ^ 320
      ≤ switchErrorNumerator z0.length * (2 ^ 320) ^ (z0.length + 2) := by
  have h := batch_sound SE nodup_SE z0 z1 hz _ _ P c0 c1 hfalse
  rw [length_SE] at h
  exact h

#assert_std_axioms sqIter_period K192.irreducible_mK192 K192.length_elems SwitchA.irreducible_mA
  ιE_inj ιE_add ιE_mul ιE_sub length_SE nodup_SE mle_map mle_bits_ιE switch_sound_A batch_sound_A

end Dsig.BinField
