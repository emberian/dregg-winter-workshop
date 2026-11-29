import Dsig.Crypto.ZkSumcheckChar2
import Dsig.Tooth

/-!
# `Dsig.Crypto.BitzZkLeaf`

The algebra of the blinding variable in the zero-knowledge leaf reductions of the BitZ bridge
(`crates/dsig-ring-switch/src/bitz_zk.rs`, §3). Each bit table gets a top variable `b`, and its
`b = 1` half holds uniform bits. The leaf sumcheck sums over `b` too, with every summand carrying
the factor `1 + b`. The same lemma covers the dummy variables that align the hat-leaf and
correction-leaf spaces in one batched sumcheck (weight `1 + z` on each).

* `cube_peel_last`: summing coordinates `lo, …, lo + m` is summing `lo, …, lo + m - 1` of the
  function with coordinate `lo + m` already summed.
* `weighted_coordinate_keeps_zero_slice`: in characteristic 2, summing a coordinate under the
  weight `1 + x` keeps exactly the `x = 0` slice. So `Σ_{x, b} (1 + b) w(x) T'(x, b) = Σ_x w(x) D(x)`
  for any contents of the blinding half: the relations the bridge proves (`<u, bits>`, the
  column sums, the grand products) are unchanged by the blinding rows.
* `tooth_unweighted_coordinate_reads_one_slice`: without the weight the `x = 1` slice (the
  blinding bits) is added in.
-/

namespace Dsig.Crypto.BitzZkLeaf

set_option autoImplicit false

open Lean.Grind
open Dsig.Crypto.ZkSumcheckChar2

variable {F : Type} [CommRing F]

theorem cube_congr (f g : (Nat → F) → F) (h : ∀ y, f y = g y) : ∀ (m lo : Nat) (x : Nat → F),
    cube f lo m x = cube g lo m x
  | 0, _, x => h x
  | m + 1, lo, x => by simp only [cube, cube_congr f g h m]

/-- Peel the last summed coordinate. -/
theorem cube_peel_last (f : (Nat → F) → F) : ∀ (m lo : Nat) (x : Nat → F),
    cube f lo (m + 1) x = cube (fun y => f (upd y (lo + m) 0) + f (upd y (lo + m) 1)) lo m x
  | 0, lo, x => by simp only [cube, Nat.add_zero]
  | m + 1, lo, x => by
      rw [show cube f lo (m + 1 + 1) x = cube f (lo + 1) (m + 1) (upd x lo 0) + cube f (lo + 1) (m + 1) (upd x lo 1)
        from rfl, cube_peel_last f m (lo + 1), cube_peel_last f m (lo + 1)]
      rw [show lo + 1 + m = lo + (m + 1) by omega]
      rfl

/-- **The blinding variable.** Summing coordinate `lo + m` under the weight `1 + x` keeps the
`x = 0` slice, whatever the function does on the `x = 1` slice. -/
theorem weighted_coordinate_keeps_zero_slice (h2 : (2 : F) = 0) (g : (Nat → F) → F)
    (m lo : Nat) (x : Nat → F) :
    cube (fun y => (1 + y (lo + m)) * g y) lo (m + 1) x = cube (fun y => g (upd y (lo + m) 0)) lo m x := by
  rw [cube_peel_last]
  apply cube_congr; intro y
  simp only [upd, ite_true]
  have : (1 : F) + 1 = 0 := by grind
  rw [this]; grind

#tooth tooth_unweighted_coordinate_reads_one_slice :
    ∀ {F : Type} [CommRing F] (g : (Nat → F) → F) (lo : Nat) (x : Nat → F),
      cube g lo 1 x = g (upd x lo 0) + g (upd x lo 1) := by
  intro F _ g lo x; rfl

end Dsig.Crypto.BitzZkLeaf
