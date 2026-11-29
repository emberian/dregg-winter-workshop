/-
# `Dsig.Piop.TwistEndToEndBinExt` — the one-bit-digit Twist statement over the 320-bit field

`twist_one_bit_sound` at `R = BinExt320`, challenges drawn from all `2^320` elements, and the
Rust node map `domain_node(i) = GF2_64(i)` embedded as the constant coefficient.
-/
import Dsig.BinField.BinExt
import Dsig.Piop.TwistEndToEnd

namespace Dsig.Piop.Twist

set_option autoImplicit false

open Dsig.BinField CommRingOps

/-- `domain_node(i)`: the `GF(2^64)` element with bit pattern `i`, as an element of the
320-bit field. -/
def binNode (i : Nat) : BinExt320 := BinExt320.ofWords i 0 0 0 0

theorem binNode_zero : binNode 0 = zero := by decide +kernel

theorem binNode_one : binNode 1 = one := by decide +kernel

theorem binNode_inj {i j : Nat} (hi : i < 2 ^ 64) (hj : j < 2 ^ 64) (h : binNode i = binNode j) :
    i = j := by
  have h1 := congrArg (fun a : BinExt320 => (a.1.headD zero).val) h
  simp only [binNode, BinExt320.ofWords, List.headD_cons, GF2_64.ofNat] at h1
  rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h1

theorem binNode_distinct (n : Nat) (hn : n ≤ 2 ^ 64) : NodesDistinct binNode n :=
  fun i j hi hj e => binNode_inj (by omega) (by omega) e

open OneBit in
/-- **Soundness of the Twist verifier with one-bit digits over `GF(2^320)`.**  With challenges
drawn from all of `BinExt320` and the Rust node map, the accepting tuples on which every output
claim holds number at most `twistErrorNumerator kappa tau kappa 0 0 · (2^320)^n / 2^320`, for
any inconsistent trace and any prover strategy, as long as `kappa + 3 ≤ 2^64`. -/
theorem twist_one_bit_sound_binExt (I : TwistInst BinExt320) (hκ : I.κ + 3 ≤ 2 ^ 64)
    (hra : ∀ j, j < 2 ^ I.τ → I.ra j < 2 ^ I.κ) (hwa : ∀ j, j < 2 ^ I.τ → I.wa j < 2 ^ I.κ)
    (hlw : I.lw.length = 6) (P : TwistProver BinExt320)
    (hbad : ¬ (TrueInc I.init I.trace I.inc (2 ^ I.τ) ∧ Consistent I.init I.trace (2 ^ I.τ))) :
    ((tuples BinExt320.elems I.a5).filter
        (fun t => decide (Accepts I P binNode t ∧ ClaimsHold I P t))).length * 2 ^ 320
      ≤ twistErrorNumerator I.κ I.τ I.κ 0 0 * (2 ^ 320) ^ I.a5 := by
  have h := twist_one_bit_sound I BinExt320.elems BinExt320.nodup_elems binNode binNode_zero
    binNode_one (binNode_distinct _ hκ) hra hwa hlw P hbad
  rwa [BinExt320.length_elems] at h

end Dsig.Piop.Twist
