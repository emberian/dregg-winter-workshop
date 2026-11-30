import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.NumberTheory.LucasPrimality
import Dsig.ConcreteSecurity.Whir

/-!
# The field `E = GF(p^5)` of the WHIR calculator

`p = 2^61 - 2^54 + 1` is prime by Lucas's test with witness `3` (`p - 1 = 2^54 * 127`); the
modular powers are computed by binary exponentiation (`powMod`, `powMod_eq`) and decided by the
kernel. The Mathlib of this package has no `Lucas` tactic, so the test is spelled out.
-/

open Dsig.ConcreteSecurity.Whir

namespace DsigArk

/-- `a^b % m` by binary exponentiation, with `fuel` bits of `b`. -/
def powMod (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % m
  | f + 1, a, b =>
    let r := powMod m f (a * a % m) (b / 2)
    if b % 2 = 1 then r * a % m else r

theorem powMod_eq (m : ℕ) : ∀ (f a b : ℕ), b < 2 ^ f → powMod m f a b = a ^ b % m
  | 0, a, b, h => by
    obtain rfl : b = 0 := by simpa using h
    simp [powMod]
  | f + 1, a, b, h => by
    have hb : b / 2 < 2 ^ f := by rw [pow_succ] at h; omega
    have ih := powMod_eq m f (a * a % m) (b / 2) hb
    have hsq : (a * a % m) ^ (b / 2) % m = a ^ (2 * (b / 2)) % m := by
      rw [← Nat.pow_mod, pow_mul, sq]
    simp only [powMod, ih, hsq]
    split
    · rename_i h1
      have : b = 2 * (b / 2) + 1 := by omega
      conv_rhs => rw [this, pow_succ, Nat.mul_mod]
      rw [Nat.mul_mod (a ^ (2 * (b / 2)) % m), Nat.mod_mod, Nat.mod_mod]
    · rename_i h1
      have : b = 2 * (b / 2) := by omega
      conv_rhs => rw [this]

theorem fieldP_sub_one : fieldP - 1 = 2 ^ 54 * 127 := by decide

theorem prime_dvd_fieldP_sub_one {q : ℕ} (hq : q.Prime) (h : q ∣ fieldP - 1) : q = 2 ∨ q = 127 := by
  rw [fieldP_sub_one] at h
  rcases (Nat.Prime.dvd_mul hq).mp h with h | h
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h))
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h)

/-- `(3 : ZMod p)^e` is the cast of `3^e % p`. -/
theorem three_pow_eq (e : ℕ) : (3 : ZMod fieldP) ^ e = ((3 ^ e % fieldP : ℕ) : ZMod fieldP) := by
  rw [ZMod.natCast_mod]; push_cast; rfl

theorem three_pow_ne_one {e : ℕ} (h : 3 ^ e % fieldP ≠ 1) (hlt : 3 ^ e % fieldP < fieldP) :
    (3 : ZMod fieldP) ^ e ≠ 1 := by
  rw [three_pow_eq]
  intro h1
  have := (ZMod.natCast_eq_natCast_iff' (3 ^ e % fieldP) 1 fieldP).mp (by rw [h1]; push_cast; rfl)
  rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by decide : 1 < fieldP)] at this
  exact h this

/-- `p = 2^61 - 2^54 + 1` is prime: Lucas's test with witness `3`. -/
theorem fieldP_prime : Nat.Prime fieldP := by
  refine lucas_primality fieldP 3 ?_ ?_
  · rw [three_pow_eq, ← powMod_eq fieldP 64 3 (fieldP - 1) (by decide)]
    have : powMod fieldP 64 3 (fieldP - 1) = 1 := by decide +kernel
    rw [this]; push_cast; rfl
  · intro q hq hdvd
    rcases prime_dvd_fieldP_sub_one hq hdvd with rfl | rfl
    all_goals
      refine three_pow_ne_one ?_ (Nat.mod_lt _ (by decide))
      rw [← powMod_eq fieldP 64 3 _ (by decide)]
      decide +kernel

instance : Fact (Nat.Prime fieldP) := ⟨fieldP_prime⟩

/-- `E = GF(p^5)`, the field the WHIR calculator's terms are over. -/
abbrev E : Type := GaloisField fieldP 5

noncomputable instance : Fintype E := Fintype.ofFinite E

theorem card_E : Fintype.card E = fieldE := by
  rw [← Nat.card_eq_fintype_card, GaloisField.card _ _ (by decide)]; rfl

end DsigArk
