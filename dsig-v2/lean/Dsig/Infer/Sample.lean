import Dsig.Infer.Half

/-! # `Dsig.Infer.Sample`: the sampling rule of the reference computation

A token is drawn from the logits of `Dsig.Infer.Reference.step` (integers at `2^-16`) by
inverse CDF over integer weights, so a replay and a proof compute the same token from the same
64-bit draw:

* `mx` is the largest logit; each logit's weight is `exp` of `(l - mx) / T` read through the
  reference's `exp` table: the argument `(l - mx) · invT` (`invT`, the inverse temperature at
  `2^-16`) is rounded once to `binary16` (`ofScaled … 32`), and the weight is the table entry's
  value at `2^-24`, an integer in `[0, 2^24]`. The largest logit's weight is `2^24`.
* With `W` the sum of the weights, the draw `u` (a uniform 64-bit integer) selects the target
  `⌊u W / 2^64⌋ < W`, and the token is the least index whose cumulative weight exceeds it.

Against the softmax of the float logits this changes each weight by at most a relative `2^-11`
(the table entry's rounding), and drops tokens more than about `17.3 T` below the largest logit
(their weight rounds to zero; their probability is below `3e-8` each).
-/
namespace Dsig.Infer.Sample

set_option autoImplicit false

open Dsig.Infer.Half

/-- `invT = 2^16`: temperature one. -/
def unitInvT : Nat := 2 ^ 16

/-- The weight of each logit at `2^-24`. -/
def weights (T : Tables) (invT : Nat) (logits : Array Int) : Array Nat :=
  let mx := logits.foldl max (logits.getD 0 0)
  logits.map fun l => (toQ24 (T.exp.getD (ofScaled ((l - mx) * invT) 32).toNat 0)).toNat

/-- The least index whose cumulative weight exceeds `target` (the last index when none does). -/
def pick (w : Array Nat) (target : Nat) : Nat := Id.run do
  let mut acc := 0
  for i in [0:w.size] do
    acc := acc + w[i]!
    if acc > target then return i
  return w.size - 1

/-- The draw's target in `[0, W)`. -/
def target (W : Nat) (u : UInt64) : Nat := u.toNat * W / 2 ^ 64

/-- The token the draw `u` selects from `logits`. -/
def sample (T : Tables) (invT : Nat) (logits : Array Int) (u : UInt64) : Nat :=
  let w := weights T invT logits
  pick w (target (w.foldl (· + ·) 0) u)

theorem target_lt (W : Nat) (u : UInt64) (hW : 0 < W) : target W u < W := by
  unfold target
  have hu : u.toNat < 2 ^ 64 := u.toBitVec.isLt
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 64), Nat.mul_comm W]
  exact Nat.mul_lt_mul_of_pos_right hu hW

end Dsig.Infer.Sample
