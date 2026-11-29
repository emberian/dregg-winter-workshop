import Hfhss.ConcreteSecurity.LatticeModel

/-!
# Enclosures of the quantities the lattice checkers share (`ConcreteSecurity/LatticeAtoms.lean`)

* order and cast lemmas over the ordered field, and the AM-GM step `4 A L ≤ (d L + A/d)²` that removes
  the lattice dimension `d` (hence the sample count) from every bound;
* `ivLogPi`, `ivLogE`: enclosures of `log2 π`, `log2 e` from the 15-digit bounds of `RealLog`;
* `ivW β`: enclosure of `2 β (β - 1) · log2 δ(β)`, which is an integer combination of
  `log2 π`, `log2 e`, `log2 β`;
* `ivLogQ`, `ivLogVarS`, `ivLogVarE`: enclosures of the parameter logarithms.
-/

namespace Hfhss.ConcreteSecurity

open Lean.Grind Std

attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false

section Field

variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]

theorem intCast_le' {a b : Int} (h : a ≤ b) : ((a : Int) : K) ≤ (b : K) := by
  have := OrderedRing.nonneg_intCast_of_nonneg (R := K) (b - a) (by omega)
  rw [Ring.intCast_sub] at this; grind

theorem intCast_lt' {a b : Int} (h : a < b) : ((a : Int) : K) < (b : K) := by
  have := OrderedRing.pos_intCast_of_pos (R := K) (b - a) (by omega)
  rw [Ring.intCast_sub] at this; grind

theorem natCast_sub' {a b : Nat} (h : b ≤ a) : ((a - b : Nat) : K) = (a : K) - (b : K) := by
  have : ((a - b + b : Nat) : K) = (a : K) := by rw [Nat.sub_add_cancel h]
  rw [Semiring.natCast_add] at this; grind

theorem scale_pos : (0 : K) < (scale : K) := natCast_pos' (Nat.pow_pos (by decide))

theorem sq_le_sq' {a b : K} (ha : 0 ≤ a) (h : a ≤ b) : a * a ≤ b * b := by
  have h1 := OrderedRing.mul_le_mul_of_nonneg_left h ha
  have h2 := OrderedRing.mul_le_mul_of_nonneg_right h (show 0 ≤ b by grind)
  grind

theorem le_of_sq_le_sq {a b : K} (hb : 0 ≤ b) (h : a * a ≤ b * b) : a ≤ b := by
  rcases LinearOrder.trichotomy a b with h' | h' | h'
  · exact Preorder.le_of_lt h'
  · rw [h']; exact Std.le_refl _
  · have h1 : 0 < a := by grind
    have h2 := OrderedRing.mul_lt_mul_of_pos_left h' h1
    have h3 := OrderedRing.mul_le_mul_of_nonneg_right (Preorder.le_of_lt h') hb
    grind

theorem le_of_mul_le_mul_left' {s a b : K} (hs : 0 < s) (h : s * a ≤ s * b) : a ≤ b := by
  rcases LinearOrder.trichotomy a b with h' | h' | h'
  · exact Preorder.le_of_lt h'
  · rw [h']; exact Std.le_refl _
  · have := OrderedRing.mul_lt_mul_of_pos_left h' hs; grind

/-- AM-GM: for every positive `d`, `d L + A/d` is positive and its square is at least `4 A L`. -/
theorem amgm {d L A : K} (hd : 0 < d) (hL : 0 < L) (hA : 0 < A) :
    0 < d * L + A / d ∧ 4 * A * L ≤ (d * L + A / d) * (d * L + A / d) := by
  have hd0 : d ≠ 0 := by grind
  have h1 : 0 < d * L := OrderedRing.mul_pos hd hL
  have h2 : 0 < A / d := RealLog.div_pos' hA hd
  refine ⟨by grind, ?_⟩
  have h3 : (d * L + A / d) * (d * L + A / d) - 4 * A * L = (d * L - A / d) * (d * L - A / d) := by
    grind
  have h4 : 0 ≤ (d * L - A / d) * (d * L - A / d) := by
    have := OrderedRing.sq_nonneg (a := d * L - A / d)
    grind
  grind

/-- A positive lower endpoint makes the enclosed value positive. -/
theorem Iv.Encl.pos {i : Iv} {x : K} (h : i.Encl x) (hlo : 0 < i.lo) : 0 < x := by
  have h1 : (0 : K) < (i.lo : K) := OrderedRing.pos_intCast_of_pos _ hlo
  have h2 : (0 : K) < (scale : K) * x := Preorder.lt_of_lt_of_le h1 h.1
  rcases LinearOrder.trichotomy 0 x with h' | h' | h'
  · exact h'
  · rw [← h', Semiring.mul_zero] at h2; grind
  · have := OrderedRing.mul_neg_of_pos_of_neg (scale_pos (K := K)) h'; grind

/-- A nonpositive upper endpoint makes the enclosed value nonpositive. -/
theorem Iv.Encl.nonpos {i : Iv} {x : K} (h : i.Encl x) (hhi : i.hi ≤ 0) : x ≤ 0 := by
  have h1 : ((i.hi : Int) : K) ≤ 0 := OrderedRing.nonpos_intCast_of_nonpos _ hhi
  rcases LinearOrder.trichotomy 0 x with h' | h' | h'
  · have := OrderedRing.mul_pos (scale_pos (K := K)) h'
    have := h.2; grind
  · rw [← h']; exact Std.le_refl _
  · exact Preorder.le_of_lt h'

/-! ## `log2 π` and `log2 e` -/

/-- Enclosure of `log2 (num / 10^15)` for a value strictly between two such fractions. -/
def ivLogFrac (numLo numHi : Nat) : Iv :=
  ⟨(log2Lo numLo : Int) - log2Hi 1000000000000000, (log2Hi numHi : Int) - log2Lo 1000000000000000⟩

theorem ivLogFrac_encl (R : RealLog K) {numLo numHi : Nat} {x : K} (hlo : 0 < numLo) (hx : 0 < x)
    (h1 : ((numLo : Nat) : K) < ((1000000000000000 : Nat) : K) * x)
    (h2 : ((1000000000000000 : Nat) : K) * x < ((numHi : Nat) : K)) :
    (ivLogFrac numLo numHi).Encl (R.log2 x) := by
  have hT : (0 : K) < ((1000000000000000 : Nat) : K) := natCast_pos' (by decide)
  have hhi : 0 < numHi := by
    rcases Nat.eq_zero_or_pos numHi with h0 | h0
    · exfalso
      rw [h0] at h2
      have := OrderedRing.mul_pos hT hx
      have h00 : ((0 : Nat) : K) = 0 := by grind
      grind
    · exact h0
  have l1 := R.log2_lt _ _ (natCast_pos' hlo) h1
  have l2 := R.log2_lt _ _ (OrderedRing.mul_pos hT hx) h2
  rw [R.log2_mul _ _ hT hx] at l1 l2
  have eT := Iv.Encl.log2 R (K := K) (a := 1000000000000000) (by decide)
  have eLo := Iv.Encl.log2 R (K := K) hlo
  have eHi := Iv.Encl.log2 R (K := K) hhi
  unfold Iv.Encl Iv.log2 at eT eLo eHi
  simp only [Ring.intCast_natCast] at eT eLo eHi
  have hs := scale_pos (K := K)
  have m1 := OrderedRing.mul_lt_mul_of_pos_left l1 hs
  have m2 := OrderedRing.mul_lt_mul_of_pos_left l2 hs
  unfold Iv.Encl ivLogFrac
  simp only [Ring.intCast_sub, Ring.intCast_natCast]
  constructor <;> grind

def ivLogPi : Iv := ivLogFrac 3141592653589793 3141592653589794
def ivLogE : Iv := ivLogFrac 2718281828459045 2718281828459046

theorem ivLogPi_encl (R : RealLog K) : ivLogPi.Encl (R.log2 R.pi) :=
  ivLogFrac_encl R (by decide) R.pi_pos R.pi_gt R.pi_lt

theorem ivLogE_encl (R : RealLog K) : ivLogE.Encl (R.log2 R.e) :=
  ivLogFrac_encl R (by decide) R.e_pos R.e_gt R.e_lt

/-! ## `2 β (β - 1) · log2 δ(β)` -/

/-- Enclosure of `2 β (β - 1) · log2 δ(β) = log2 π + log2 β + β (log2 β - 1 - log2 π - log2 e)`. -/
def ivW (β : Nat) : Iv :=
  (ivLogPi.add (Iv.log2 β)).add (((((Iv.log2 β).sub (Iv.const 1)).sub ivLogPi).sub ivLogE).smul β)

theorem logDelta_scaled (R : RealLog K) {β : Nat} (hβ : 2 ≤ β) :
    2 * (β : K) * ((β : K) - 1) * Lattice.logDelta R β
      = R.log2 R.pi + R.log2 (β : K)
        + (β : K) * (R.log2 (β : K) - 1 - R.log2 R.pi - R.log2 R.e) := by
  have hb : (0 : K) < (β : K) := natCast_pos' (by omega)
  have hb1 : (0 : K) < (β : K) - 1 := by
    have := natCast_pos' (K := K) (a := β - 1) (by omega)
    rwa [natCast_sub' (by omega), show ((1 : Nat) : K) = 1 by grind] at this
  have h2pe : (0 : K) < 2 * R.pi * R.e :=
    OrderedRing.mul_pos (OrderedRing.mul_pos two_pos' R.pi_pos) R.e_pos
  unfold Lattice.logDelta
  rw [R.log2_mul _ _ R.pi_pos hb, R.log2_div hb h2pe, R.log2_mul _ _ (OrderedRing.mul_pos two_pos' R.pi_pos) R.e_pos,
    R.log2_mul _ _ two_pos' R.pi_pos, R.log2_two]
  have hb0 : (β : K) ≠ 0 := by grind
  have hb10 : (β : K) - 1 ≠ 0 := by grind
  grind

theorem ivW_encl (R : RealLog K) {β : Nat} (hβ : 2 ≤ β) :
    (ivW β).Encl (2 * (β : K) * ((β : K) - 1) * Lattice.logDelta R β) := by
  rw [logDelta_scaled R hβ]
  have hb := Iv.Encl.log2 R (K := K) (a := β) (by omega)
  have h1 : (Iv.const 1).Encl (1 : K) := by
    have := Iv.Encl.const (K := K) 1
    rwa [show ((1 : Int) : K) = 1 by grind] at this
  exact ((ivLogPi_encl R).add hb).add
    ((((hb.sub h1).sub (ivLogPi_encl R)).sub (ivLogE_encl R)).smul β)

/-- `log2 δ(β) > 0` whenever the enclosure of `2 β (β - 1) log2 δ(β)` is positive. -/
theorem logDelta_pos (R : RealLog K) {β : Nat} (hβ : 2 ≤ β) (h : 0 < (ivW β).lo) :
    0 < Lattice.logDelta R β := by
  have hW := (ivW_encl R hβ).pos h
  have hb : (0 : K) < (β : K) := natCast_pos' (by omega)
  have hb1 : (0 : K) < (β : K) - 1 := by
    have := natCast_pos' (K := K) (a := β - 1) (by omega)
    rwa [natCast_sub' (by omega), show ((1 : Nat) : K) = 1 by grind] at this
  have hc : (0 : K) < 2 * (β : K) * ((β : K) - 1) :=
    OrderedRing.mul_pos (OrderedRing.mul_pos two_pos' hb) hb1
  rcases LinearOrder.trichotomy 0 (Lattice.logDelta R β) with h' | h' | h'
  · exact h'
  · rw [← h', Semiring.mul_zero] at hW; grind
  · have := OrderedRing.mul_neg_of_pos_of_neg hc h'; grind

/-! ## Parameter logarithms -/

/-- The naturals whose logarithms are taken are positive. -/
def LweParams.WF (P : LweParams) : Prop :=
  0 < P.q ∧ 0 < P.ssNum ∧ 0 < P.ssDen ∧ 0 < P.seNum ∧ 0 < P.seDen

instance (P : LweParams) : Decidable P.WF := by unfold LweParams.WF; infer_instance

def ivLogQ (P : LweParams) : Iv := Iv.log2 P.q
def ivLogVarS (P : LweParams) : Iv := (Iv.log2 P.ssNum).sub (Iv.log2 P.ssDen)
def ivLogVarE (P : LweParams) : Iv := (Iv.log2 P.seNum).sub (Iv.log2 P.seDen)

theorem ivLogQ_encl (R : RealLog K) {P : LweParams} (h : P.WF) : (ivLogQ P).Encl (R.log2 (P.q : K)) :=
  Iv.Encl.log2 R h.1

theorem ivLogVarS_encl (R : RealLog K) {P : LweParams} (h : P.WF) :
    (ivLogVarS P).Encl (Lattice.logVarS R P) := by
  unfold Lattice.logVarS
  rw [R.log2_div (natCast_pos' h.2.1) (natCast_pos' h.2.2.1)]
  exact (Iv.Encl.log2 R h.2.1).sub (Iv.Encl.log2 R h.2.2.1)

theorem ivLogVarE_encl (R : RealLog K) {P : LweParams} (h : P.WF) :
    (ivLogVarE P).Encl (Lattice.logVarE R P) := by
  unfold Lattice.logVarE
  rw [R.log2_div (natCast_pos' h.2.2.2.1) (natCast_pos' h.2.2.2.2)]
  exact (Iv.Encl.log2 R h.2.2.2.1).sub (Iv.Encl.log2 R h.2.2.2.2)

end Field

end Hfhss.ConcreteSecurity
