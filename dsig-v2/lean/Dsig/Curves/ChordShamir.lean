import Dsig.Curves.ChordAffine

/-! # The affine Shamir ladder reads the indicated scalar bits -/
namespace Dsig.Curves.Chord
open Dsig.Emit.P256 Model
set_option autoImplicit false
attribute [local instance] finInv

def prefixValue (b : Nat → Bool) (K : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => 2 * prefixValue b K j + (b (K-1-j)).toNat

theorem prefix_eq {u K : Nat} (hu : u < 2^K) :
    ∀ j, j ≤ K → prefixValue u.testBit K j = u / 2^(K-j)
  | 0, _ => by simp [prefixValue, Nat.div_eq_of_lt hu]
  | j+1, hj => by
    rw [prefixValue, prefix_eq hu j (by omega), Nat.testBit_eq_decide_div_mod_eq,
      show K-j = (K-1-j)+1 by omega, show K-(j+1) = K-1-j by omega, Nat.pow_succ,
      ← Nat.div_div_eq_div_mul]
    generalize u / 2^(K-1-j) = t
    rcases Nat.mod_two_eq_zero_or_one t with h|h <;> simp [h] <;> omega

variable (C : Curve) [NeZero C.p] (E : Model (Fin C.p)) (ha : E.a = Fin.ofNat C.p C.a)
include ha

theorem add_toPt (P Q : E.Point) :
    C.pointAdd (toPt P.val) (toPt Q.val) = toPt (P+Q).val := pointAdd C E ha _ _

theorem shamir_prefix (K : Nat) (G Q : E.Point) (b c : Nat → Bool) :
    ∀ j, C.shamir K (toPt G.val) (toPt Q.val) (toPt (G+Q).val) b c j =
      toPt (mul (prefixValue b K j) G + mul (prefixValue c K j) Q).val
  | 0 => rfl
  | j+1 => by
    rw [Curve.shamir]
    dsimp only
    rw [shamir_prefix K G Q b c j, add_toPt C E ha]
    have hs : ∀ a d : Bool, Curve.shamirSel (toPt G.val) (toPt Q.val) (toPt (G+Q).val) a d =
        toPt (mul a.toNat G + mul d.toNat Q).val := by
      intro a d
      cases a <;> cases d <;> simp [Curve.shamirSel] <;> rfl
    rw [hs, add_toPt C E ha, prefixValue, prefixValue, Nat.two_mul, Nat.two_mul,
      sum_mul, sum_mul, sum_mul, sum_mul, pair (mul _ G) (mul _ Q), pair (_ + _) (_ + _)]

theorem shamir (K : Nat) (G Q : E.Point) {u v : Nat} (hu : u < 2^K) (hv : v < 2^K) :
    C.shamir K (toPt G.val) (toPt Q.val) (toPt (G+Q).val) u.testBit v.testBit K =
      toPt (mul u G + mul v Q).val := by
  rw [shamir_prefix C E ha, prefix_eq hu K (Nat.le_refl _), prefix_eq hv K (Nat.le_refl _),
    Nat.sub_self, Nat.pow_zero, Nat.div_one, Nat.div_one]

end Dsig.Curves.Chord
