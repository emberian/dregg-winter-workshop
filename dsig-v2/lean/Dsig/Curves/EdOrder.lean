import Dsig.Curves.EdGroup

/-!
# `Dsig.Curves.EdOrder` — the numbers the order of edwards25519 rests on, by kernel evaluation

What `DsigReal.EdGroup` needs of edwards25519 beyond the field, each a closed computation on
integers or on `Fin p` that the kernel evaluates with GMP:

* `d_euler`: `d^((p-1)/2) ≡ -1`, so `d` is not a square mod `p` (Euler's criterion);
* `sqrtm1_sq`: `i² ≡ -1` for `i = 2^((p-1)/4) mod p`;
* `base_onCurve`: `B = (bx, by)` is on the curve;
* `t8_onCurve`, `t8_sum`: `T₈ = (x₈, y₈)` is on the curve and `x₈² + y₈² = 0`, which makes it a point
  of order `8` (its double has `y = 0`);
* `base_ell`: `smulAux Bpt 253 ℓ`, the double-and-add of `ℓ` over the extended coordinates with the
  circuits' own `Edwards.edDbl` and `Edwards.edAdd`, is `(0 : c : c : 0)` with `c ≠ 0`, a
  representative of the identity.
-/

namespace Dsig.Curves.EdOrder

open Dsig.Curves Dsig.Curves.Fp25519 Dsig.Curves.Edwards Dsig.Curves.Verify Dsig.Curves.Ladder

set_option autoImplicit false

/-- Double-and-add over the extended coordinates: after `f` steps, the multiple by `n < 2^f`. -/
def smulAux (P : Pt) : Nat → Nat → Pt
  | 0, _ => identity
  | f + 1, n =>
    let Q := edDbl (smulAux P f (n / 2))
    if n % 2 = 1 then edAdd Q P else Q

/-- `P` has `X = 0`, `Y = Z ≠ 0` and `T = 0`. -/
def isIdent (P : Pt) : Bool :=
  P.X.val == 0 && P.Y.val == P.Z.val && P.Z.val != 0 && P.T.val == 0

theorem base_ell : isIdent (smulAux Bpt 253 ellNat) = true := by decide +kernel

theorem ell_lt : ellNat < 2 ^ 253 := by decide

theorem d_euler : Nat.powMod dNat ((p - 1) / 2) p = p - 1 := by decide +kernel

/-- A square root of `-1` modulo `p`. -/
def sqrtm1 : Nat := 19681161376707505956807079304988542015446066515923890162744021073123829784752

theorem sqrtm1_sq : sqrtm1 * sqrtm1 % p = p - 1 := by decide +kernel

theorem base_onCurve : OnCurve (Fin.ofNat p bxNat) (Fin.ofNat p byNat) := by
  unfold OnCurve; decide +kernel

/-- A point of order `8`. -/
def x8 : Nat := 14399317868200118260347934320527232580618823971194345261214217575416788799818
def y8 : Nat := 2707385501144840649318225287225658788936804267575313519463743609750303402022

theorem t8_onCurve : OnCurve (Fin.ofNat p x8) (Fin.ofNat p y8) := by
  unfold OnCurve; decide +kernel

theorem t8_sum : (x8 * x8 + y8 * y8) % p = 0 := by decide +kernel

theorem card_lt : 2 * p < 16 * ellNat := by decide

end Dsig.Curves.EdOrder
