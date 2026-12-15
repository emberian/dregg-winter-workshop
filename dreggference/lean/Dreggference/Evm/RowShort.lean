-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Std

/-!
Parameter screen for an alternative GF192 opening only. See row-short.md.
Exact arithmetic on the proposed bounds, without invoking a Fiat–Shamir
reduction, rank theorem, or implementation correctness assumption.
-/
namespace Dreggference.Evm.RowShort
set_option autoImplicit false
set_option exponentiation.threshold 32768

def d : Nat := 511
def n : Nat := 3072
def a : Nat := 1462
def listSize := n * (a-d) / (a^2-n*d)
def sufficient (m : Nat) := (2*m+1)^2*d*n ≤ (2*m*a)^2

-- Five folds. Ring switch 191, ten for the quadratic rounds and two
-- for mixing. Also charge 260 bad points for the public reductions.
def scale := 3*d
def coeff := 5*7^3*n^2 + scale * (listSize*(191+10+2)+260)
def denom (q : Nat) := scale * 2^192 * n^q
def numer (q : Nat) := coeff * n^q + scale * 2^192 * (a-1)^q
def oracle := 2^40
def calls := oracle + 1024
def classical := 2^64

-- Cross multiplication, no logarithms or grinding credit.
def quantumCost (q : Nat) :=
  1016071 * (320 * (calls+1) * calls * numer q * 2^256 +
    6380 * oracle^3 * denom q) * 2^80

def target (q : Nat) := 1000000 * 2^256 * denom q

theorem hypotheses : n*d < a^2 ∧ sufficient 3 ∧ ¬ sufficient 2 ∧
    listSize = 5 ∧ a < n ∧ 7+19+6 = 32 ∧ 19*(512-176) ≥ 6176 ∧
    6*((512-176)/3) ≥ 578 ∧ 176-162 ≥ 2*3 := by
  unfold sufficient
  decide +kernel

theorem arithmetic :
    2^168 * numer 162 ≤ denom 162 ∧ denom 162 < 2^169 * numer 162 ∧
    quantumCost 162 ≤ target 162 ∧
    (classical * numer 162 * 2^256 + 4*classical^2 * denom 162) * 2^104 ≤
      denom 162 * 2^256 ∧
    target 159 < quantumCost 159 ∧ quantumCost 160 ≤ target 160 := by
  decide +kernel

-- Even setting the sampling contribution to zero cannot rescue the
-- original large-domain exception term at this width and query budget.
theorem old_exception :
    1000000 * (3*455)*2^192 <
      1016071 * 320 * oracle^2 * (5*7^3*(2^18)^2) * 2^80 := by
  decide +kernel

#print axioms arithmetic
#print axioms hypotheses
#print axioms old_exception
end Dreggference.Evm.RowShort
