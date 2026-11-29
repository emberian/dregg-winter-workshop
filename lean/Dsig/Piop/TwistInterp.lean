/-
# `Dsig.Piop.TwistInterp` — the Rust evaluation of a round polynomial is the Lagrange formula

`dsig_field::poly::interpolate_at` evaluates the interpolant through `(xs[i], evals[i])`,
`i < n`, at `r` with prefix products `pref[i] = Π_{j<i} (r - xs[j])`, denominators
`dens[i] = Π_{j≠i} (xs[i] - xs[j])`, their prefix products `d_pref`, a single `inverse()` of
`d_pref[n-1]`, and a backward loop that recovers each `dens[i]⁻¹` from the running inverse and
accumulates `evals[i] · dens[i]⁻¹ · (pref[i] · suff)` with a running suffix product `suff`.
`interpAt` (`Dsig.Piop.TwistNodes`) is the Lagrange formula itself.

1. `interpRust`: the Rust function, loop for loop; the vectors `pref`, `dens`, `d_pref` are their
   index functions and the backward loop is `backLoop`, recursion on the number of indices left.
-/
import Dsig.Piop.TwistNodes

namespace Dsig.Piop.Twist

set_option autoImplicit false

open CommRingOps LawfulCommRing

/-! ## 1. The Rust function -/

section Rust

variable {F : Type} [LawfulField F]

/-- `pref[i] = pref[i-1] * (r - xs[i-1])`, `pref[0] = 1`. -/
def prefRust (node : Nat → F) (r : F) : Nat → F
  | 0 => one
  | i + 1 => mul (prefRust node r i) (sub r (node i))

/-- The inner loop `for j in 0..m { if i != j { d *= xs[i] - xs[j] } }` from `d = 1`. -/
def denLoop (node : Nat → F) (i : Nat) : Nat → F
  | 0 => one
  | j + 1 => if i ≠ j then mul (denLoop node i j) (sub (node i) (node j)) else denLoop node i j

/-- `dens[i]`: the inner loop run over `j in 0..n`. -/
def densRust (node : Nat → F) (n i : Nat) : F := denLoop node i n

/-- `d_pref[0] = dens[0]`, `d_pref[i] = d_pref[i-1] * dens[i]`. -/
def dPrefRust (node : Nat → F) (n : Nat) : Nat → F
  | 0 => densRust node n 0
  | i + 1 => mul (dPrefRust node n i) (densRust node n (i + 1))

/-- The backward loop `for i in (0..k).rev()` with state `(inv_acc, suff, total)`. -/
def backLoop (node ys : Nat → F) (n : Nat) (r : F) : Nat → F → F → F → F
  | 0, _, _, total => total
  | i + 1, invAcc, suff, total =>
    let dInv := if i > 0 then mul invAcc (dPrefRust node n (i - 1)) else invAcc
    let invAcc' := mul invAcc (densRust node n i)
    let total' := add total (mul (mul (ys i) dInv) (mul (prefRust node r i) suff))
    let suff' := mul suff (sub r (node i))
    backLoop node ys n r i invAcc' suff' total'

/-- `interpolate_at` with `xs[i] = node i` and `evals[i] = ys i`, `i < n`. -/
def interpRust (node ys : Nat → F) (n : Nat) (r : F) : F :=
  if n = 0 then zero
  else if n = 1 then ys 0
  else backLoop node ys n r n (LawfulField.inv (dPrefRust node n (n - 1))) one zero

end Rust

end Dsig.Piop.Twist
