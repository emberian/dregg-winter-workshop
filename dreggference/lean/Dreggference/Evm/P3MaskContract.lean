-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.P3MaskClosed

/-!
# The masks' closed form, contracted the way the AIR verifiers evaluate it

The AIR verifier contracts (`P3NativeAir`, `P3ExitAir`, `maskWeight`) do not sum the masks'
192 table bits field by field. They contract the bit coordinates once (`maskBasis`: the bit
basis against the six bit coordinates, the three limbs against the two limb coordinates, and the
high word coordinates, all one on the masks), expand the equality table of the seven coordinates
that number the fields (`expandMasks`), and run the round masks' rolling blind forward over the
contracted fields with the sumcheck round circuit. For a basis that is a product of a bit part
and a limb part (`basis k = bx (k % 64) · by (k / 64)`):

* `field_contract`: a field's extension `fieldAt` is the bit contraction `Σ_b bx b · tab V b`
  times the field's limb contraction `Σ_{l<3} by l · tab S (base + 4 f + l)`;
* `maskClosed_contract`: `maskClosed` is the bit contraction times
  `δ (F₀ + γ (F₁ + γ F₂)) + η · blind`, the round masks' rolling blind over the contracted fields
  `F` laid out as packets (`maskPacket`), started at zero;
* `field_layout`: with the masks' words at `base = 512 (2^k - 1)` and `9 + k` word coordinates,
  a field's limb contraction is the limb coordinates' contraction times the field's equality
  weight over the seven field coordinates times the high coordinates' all-ones weight.

So the masks' word of the AIR contracts is `maskClosed` once `maskBasis` leaves the bit, limb and
high contractions, `expandMasks` the seven-coordinate table and the round loop the blind.
-/

namespace Dreggference.Evm.P3MaskClosed
set_option autoImplicit false
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dreggference.Evm.NativePaymentSound Dreggference.Evm.P3OrdinaryTape

variable {R : Type} [LawfulIntegralDomain R]

/-- The bit contraction of a table point's six bit coordinates. -/
def bitPart (bx : Nat → R) (V : List R) : R := sumTo (fun b => mul (bx b) (tab V b)) 64

/-- The limb contraction of mask field `f`. -/
def limbPart (bl : Nat → R) (base : Nat) (S : List R) (f : Nat) : R :=
  sumTo (fun l => mul (bl l) (tab S (base + 4 * f + l))) 3

/-- The round masks as packets over field values: round 0 holds fields 3 to 7, round `i ≥ 1`
fields `5 + 3 i` to `7 + 3 i`. -/
def maskPacket (F : Nat → R) (i : Nat) : Packet R :=
  if i = 0 then ⟨F 3, [F 4, F 5, F 6, F 7]⟩ else ⟨F (5 + 3 * i), [F (6 + 3 * i), F (7 + 3 * i)]⟩

/-- **A field's extension, contracted**: the bit part times the field's limb part. -/
theorem field_contract (basis bx bl : Nat → R) (hb : ∀ k, k < 192 → basis k = mul (bx (k % 64)) (bl (k / 64)))
    (base f : Nat) (V S : List R) :
    fieldAt basis base V S f = mul (bitPart bx V) (limbPart bl base S f) := by
  unfold fieldAt bitPart limbPart
  rw [show (192 : Nat) = 64 * 3 from rfl, sumTo_mul_split _ 64 3, ← sumTo_mul_left]
  apply sumTo_congr
  intro hi hhi
  rw [mul_comm, ← sumTo_mul_left]
  apply sumTo_congr
  intro lo hlo
  rw [hb _ (by omega), show (lo + 64 * hi) % 64 = lo by omega, show (lo + 64 * hi) / 64 = hi by omega]
  ac_rfl

/-- **The masks' closed form, contracted**: the bit part times the endpoint masks' and the round
masks' combination of the contracted fields. -/
theorem maskClosed_contract (basis bx bl : Nat → R)
    (hb : ∀ k, k < 192 → basis k = mul (bx (k % 64)) (bl (k / 64))) (base n : Nat) (hn : 1 ≤ n)
    (u : List R) (hu : u.length = n) (g e : R) (V S : List R) :
    maskClosed basis base n u g e V S =
      mul (bitPart bx V)
        (add (add (mul (add (mul (u.headD zero) (u.headD zero)) (u.headD zero)) (limbPart bl base S 0))
            (mul g (add (mul (add (mul (u.headD zero) (u.headD zero)) (u.headD zero)) (limbPart bl base S 1))
              (mul g (mul (add (mul (u.headD zero) (u.headD zero)) (u.headD zero)) (limbPart bl base S 2))))))
          (mul e (blind (maskPacket (limbPart bl base S)) 0 zero u))) := by
  rw [weight_closed n hn u hu g e (limbPart bl base S) _ rfl
    (fun i h1 _ => by unfold maskPacket; rw [if_neg (by omega)]), ← sumTo_mul_left]
  unfold maskClosed
  apply sumTo_congr
  intro f _
  rw [field_contract basis bx bl hb]
  ac_rfl

/-- **A field's limb part, by coordinate**: with the masks' words at `base = 512 (2^k - 1)` and
`9 + k` word coordinates, the limb coordinates' contraction times the field's weight over the
seven field coordinates times the high coordinates' all-ones weight. -/
theorem field_layout (bl : Nat → R) (k : Nat) (S : List R) (hS : S.length = 9 + k) (f : Nat)
    (hf : f < 128) :
    limbPart bl (512 * (2 ^ k - 1)) S f =
      mul (mul (sumTo (fun l => mul (bl l) (tab (S.take 2) l)) 3) (tab ((S.drop 2).take 7) f))
        (tab (S.drop 9) (2 ^ k - 1)) := by
  unfold limbPart
  have h1 : ∀ l, l < 3 → tab S (512 * (2 ^ k - 1) + 4 * f + l) =
      mul (tab (S.take 2) l) (mul (tab ((S.drop 2).take 7) f) (tab (S.drop 9) (2 ^ k - 1))) := fun l hl => by
    rw [tab_split S 2 (by omega), show (512 * (2 ^ k - 1) + 4 * f + l) % 2 ^ 2 = l by omega,
      show (512 * (2 ^ k - 1) + 4 * f + l) / 2 ^ 2 = 128 * (2 ^ k - 1) + f by omega,
      tab_split (S.drop 2) 7 (by rw [List.length_drop, hS]; omega), show (128 * (2 ^ k - 1) + f) % 2 ^ 7 = f by omega,
      show (128 * (2 ^ k - 1) + f) / 2 ^ 7 = 2 ^ k - 1 by omega, List.drop_drop]
  rw [sumTo_congr 3 fun l hl => by rw [h1 l hl], mul_assoc, mul_comm (sumTo _ 3), ← sumTo_mul_left]
  apply sumTo_congr
  intro l _
  ac_rfl

end Dreggference.Evm.P3MaskClosed

open Dreggference.Evm.P3MaskClosed in
#assert_std_axioms field_contract maskClosed_contract field_layout
