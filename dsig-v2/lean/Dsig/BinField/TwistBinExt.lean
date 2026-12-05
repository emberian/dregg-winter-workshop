/-
# `Dsig.BinField.TwistBinExt` — Twist cycle sum-check soundness over the 320-bit field

`Dsig.Piop.Twist.twist_cycle_sumcheck_sound` holds over any `LawfulIntegralDomain` with
decidable equality and any duplicate-free list `S` of challenges.  At `R = BinExt320` and
`S` = all `2^320` elements, a false claim survives the round checks and the final check on at
most a `tau · (d + 2) / 2^320` fraction of the challenge tuples, `d` the number of digit tables.
-/
import Dsig.BinField.BinExt
import Dsig.Piop.TwistCycle

namespace Dsig.BinField

set_option autoImplicit false

open Dsig.Piop CommRingOps Dsig.Piop.Twist

/-- Twist cycle sum-check soundness with challenges drawn from all of `BinExt320`: the
accepting tuples number at most `tau · (d + 2) · (2^320)^tau / 2^320`. -/
theorem twist_cycle_sumcheck_sound_binExt (tau : Nat) (lt inc : Nat → BinExt320)
    (ws : List (Nat → BinExt320)) (P : List BinExt320 → UniPoly BinExt320) (claim : BinExt320)
    (hfalse : claim ≠ sumTo (fun j => mul (mul (prodTabs ws j) (inc j)) (lt j)) (2 ^ tau)) :
    ((tuples BinExt320.elems tau).filter (fun rs => decide
        (scRun P (fun _ => ws.length + 2) [] claim rs
          = some (mul (mul (prodMles ws rs) (mle inc rs)) (mle lt rs))))).length * 2 ^ 320
      ≤ tau * (ws.length + 2) * (2 ^ 320) ^ tau := by
  have h := twist_cycle_sumcheck_sound BinExt320.elems BinExt320.nodup_elems tau lt inc ws P
    claim hfalse
  rwa [BinExt320.length_elems] at h

theorem length_tuples {α : Type} (S : List α) : ∀ n, (tuples S n).length = S.length ^ n
  | 0 => rfl
  | n + 1 => by
    rw [tuples, length_flatMap_const _ ((tuples S n).length) (fun _ => List.length_map ..),
      length_tuples S n, Nat.pow_succ, Nat.mul_comm]

/-- The challenge tuples are all `(2^320)^tau` of them. -/
theorem length_tuples_binExt (tau : Nat) :
    (tuples BinExt320.elems tau).length = (2 ^ 320) ^ tau := by
  rw [length_tuples, BinExt320.length_elems]

end Dsig.BinField
