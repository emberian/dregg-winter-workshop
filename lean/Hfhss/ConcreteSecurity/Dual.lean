import Hfhss.ConcreteSecurity.Primal

/-!
# Dual distinguisher: a lower bound on the cost (`ConcreteSecurity/Dual.lean`)

For a dual lattice of dimension `d` over `nr` secret coordinates,

  `log2 τ = (d - ζ) L + B / d + log2 σ_e - log2 q`,  `L = log2 δ(β)`,  `B = nr (log2 q + log2(σ_s/σ_e))`.

By AM-GM `d L + B / d ≥ 2 √(B L)` for every `d`, so `τ` is bounded below independently of the
dimension (hence of the sample count), and with it the advantage exponent `2π² τ² log2 e - c`.

`advLo P C nr β` computes, in integers, a lower bound for `2^40 · 2 · dualAdvBits` valid for every
`d`: an integer square root for `√(B L)`, the table of `RealLog.lean` for `2^(2 log2 τ)`, and the
rational lower bounds of `π²` and `log2 e`. `advLo_sound` proves it. `dualOK` compares the resulting
cost with a target `T = Tnum / Tden` at one block size, and `dual_cost_ge` is the statement
"`dualCost d β ≥ T` for every `d ≥ 1` and every `β ≥ 50`".
-/

namespace Hfhss.ConcreteSecurity

open Lean.Grind Std

attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false

/-- Newton iteration for the integer square root. -/
def isqrtAux (n : Nat) : Nat → Nat → Nat
  | 0, x => x
  | k + 1, x =>
    let y := (x + n / x) / 2
    if y < x then isqrtAux n k y else x

/-- A natural `r` with `r² ≤ n` (the floor of `√n` when the iteration converges; `0` otherwise). -/
def isqrt (n : Nat) : Nat :=
  let r := isqrtAux n 400 (2 ^ (n.log2 / 2 + 1))
  if r * r ≤ n then r else 0

theorem isqrt_sq_le (n : Nat) : isqrt n * isqrt n ≤ n := by
  unfold isqrt
  simp only
  split
  · assumption
  · exact Nat.zero_le _

/-- Numerator of the lower bound of `π`, over `10^15`. -/
def piLoNum : Nat := 3141592653589793

/-- `2 B = nr (2 log2 q + log2 σ_s² - log2 σ_e²)`. -/
def dualB2 (P : LweParams) (nr : Nat) : Iv :=
  ((((ivLogQ P).smul 2).add (ivLogVarS P)).sub (ivLogVarE P)).smul nr

/-- Lower bound for `2^40 · 2 · log2 τ`, valid for every lattice dimension. -/
def tauLo (P : LweParams) (C : CostModel) (nr β : Nat) : Int :=
  let D2 : Nat := 2 * β * (β - 1)
  let rs := isqrt (((dualB2 P nr).lo.toNat * (ivW β).lo.toNat) / (2 * D2))
  let t : Int := 2 * D2 * rs - C.zeta * (ivW β).hi + (β * (β - 1) : Nat) * (ivLogVarE P).lo
    - D2 * (ivLogQ P).hi
  (2 * t) / (D2 : Int)

/-- Lower bound for `2^40 · 2^(ys / 2^40)` as a fraction `num / den`. -/
def expLoNum (ys : Int) : Nat := expMant (ys % (scale : Int)).toNat * 2 ^ (ys / (scale : Int)).toNat
def expLoDen (ys : Int) : Nat := 2 ^ expBits * 2 ^ (-(ys / (scale : Int))).toNat

/-- Lower bound for `2^40 · 2 · dualAdvBits`, valid for every lattice dimension `d ≥ 1`. -/
def advLo (P : LweParams) (C : CostModel) (nr β : Nat) : Int :=
  if 0 < (ivW β).lo ∧ 0 < (dualB2 P nr).lo ∧ 0 < ivLogE.lo then
    let ys := tauLo P C nr β
    let num : Nat := 4 * piLoNum * piLoNum * ivLogE.lo.toNat * expLoNum ys
    let den : Nat := 1000000000000000 * 1000000000000000 * expLoDen ys
    max ((num / den : Nat) - 2 * C.epsConst * scale : Int) 0
  else 0

/-- One block size of the dual bound: `s β ≥ T` or `s β + X - v β ≥ T`, `T = Tnum / Tden`. -/
def dualOK (P : LweParams) (C : CostModel) (nr Tnum Tden β : Nat) : Bool :=
  decide (2000 * Tnum ≤ C.sieveNum * β * Tden) ||
    decide ((2000 * Tnum * scale : Int)
      ≤ ((C.sieveNum : Int) - C.vecNum) * β * scale * Tden + 2000 * advLo P C nr β * Tden)

section Field

variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]

/-- AM-GM with a certified square root: `2 r ≤ s (d L + B/d)` when `r² ≤ s² B L`. -/
theorem amgm_sqrt {s d L B r : K} (hs : 0 < s) (hd : 0 < d) (hL : 0 < L) (hB : 0 < B)
    (hr : r * r ≤ s * s * (B * L)) : 2 * r ≤ s * (d * L + B / d) := by
  obtain ⟨hT, hsq⟩ := amgm hd hL hB
  apply le_of_sq_le_sq (Preorder.le_of_lt (OrderedRing.mul_pos hs hT))
  have h1 := OrderedRing.mul_le_mul_of_nonneg_left hsq
    (show (0 : K) ≤ s * s from Preorder.le_of_lt (OrderedRing.mul_pos hs hs))
  grind

theorem le_of_mul_le_mul_left' {s a b : K} (hs : 0 < s) (h : s * a ≤ s * b) : a ≤ b := by
  rcases LinearOrder.trichotomy a b with h' | h' | h'
  · exact Preorder.le_of_lt h'
  · rw [h']; exact Std.le_refl _
  · have := OrderedRing.mul_lt_mul_of_pos_left h' hs; grind

theorem mul_le_mul'' {a b c d : K} (ha : 0 ≤ a) (hab : a ≤ b) (hc : 0 ≤ c) (hcd : c ≤ d) :
    a * c ≤ b * d := by
  have h1 := OrderedRing.mul_le_mul_of_nonneg_left hcd ha
  have h2 := OrderedRing.mul_le_mul_of_nonneg_right hab (show 0 ≤ d by grind)
  grind

theorem div_le_of_le_mul {a b c : K} (hc : 0 < c) (h : a ≤ b * c) : a / c ≤ b := by
  apply le_of_mul_le_mul_left' hc
  have : c ≠ 0 := by grind
  grind

theorem natCast_two_pow (k : Nat) : ((2 ^ k : Nat) : K) = (2 : K) ^ k := by
  rw [Semiring.natCast_pow]; congr 1; grind

/-- **Certified lower bound for `2^y`.** If `ys ≤ 2^40 y`, then
    `expLoNum ys / expLoDen ys ≤ exp2 y`. -/
theorem expLo_le (R : RealLog K) {y : K} {ys : Int} (h : (ys : K) ≤ (scale : K) * y) :
    ((expLoNum ys : Nat) : K) ≤ R.exp2 y * ((expLoDen ys : Nat) : K) := by
  obtain ⟨hM, hspec⟩ := R.expMant_spec (K := K) (ys % (scale : Int)).toNat
  have hsc : (0 : Int) < (scale : Int) := by decide
  have hdm := Int.mul_ediv_add_emod ys (scale : Int)
  have hf0 : 0 ≤ ys % (scale : Int) := Int.emod_nonneg _ (by decide)
  have hfc : (((ys % (scale : Int)).toNat : Nat) : K) = ((ys % (scale : Int) : Int) : K) := by
    rw [← Ring.intCast_natCast, Int.toNat_of_nonneg hf0]
  rw [hfc] at hspec
  have hdmK : ((scale : Int) : K) * ((ys / (scale : Int) : Int) : K) + ((ys % (scale : Int) : Int) : K)
      = (ys : K) := by
    rw [← Ring.intCast_mul, ← Ring.intCast_add, hdm]
  rw [Ring.intCast_natCast] at hdmK
  have hs := scale_pos (K := K)
  -- log2 of the mantissa is at most 60 + y - n
  have hlogM : R.log2 ((expMant (ys % (scale : Int)).toNat : Nat) : K)
      ≤ (expBits : K) + y - ((ys / (scale : Int) : Int) : K) := by
    apply le_of_mul_le_mul_left' hs
    grind
  have hMpos : 0 < expMant (ys % (scale : Int)).toNat := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hM
  have hnab : ((ys / (scale : Int) : Int) : K)
      = (((ys / (scale : Int)).toNat : Nat) : K) - (((-(ys / (scale : Int))).toNat : Nat) : K) := by
    rw [← Ring.intCast_natCast (α := K) (ys / (scale : Int)).toNat,
      ← Ring.intCast_natCast (α := K) (-(ys / (scale : Int))).toNat, ← Ring.intCast_sub]
    congr 1; omega
  have hden : 0 < expLoDen ys := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have hdenK : (0 : K) < ((expLoDen ys : Nat) : K) := natCast_pos' hden
  have hx : ((expLoNum ys : Nat) : K) / ((expLoDen ys : Nat) : K) ≤ R.exp2 y := by
    apply R.le_exp2_of_log2_le
    have hnum : 0 < expLoNum ys := Nat.mul_pos hMpos (Nat.pow_pos (by decide))
    rw [R.log2_div (natCast_pos' hnum) hdenK]
    unfold expLoNum expLoDen
    rw [R.log2_natMul hMpos (Nat.pow_pos (by decide)), R.log2_two_pow_nat,
      R.log2_natMul (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)), R.log2_two_pow_nat, R.log2_two_pow_nat]
    grind
  have := OrderedRing.mul_le_mul_of_nonneg_right hx (Preorder.le_of_lt hdenK)
  have hne : ((expLoDen ys : Nat) : K) ≠ 0 := by grind
  grind

theorem dualB2_encl (R : RealLog K) {P : LweParams} (hP : P.WF) (nr : Nat) :
    (dualB2 P nr).Encl ((nr : K) * (2 * R.log2 (P.q : K) + Lattice.logVarS R P - Lattice.logVarE R P)) := by
  have e := ((((ivLogQ_encl R hP).smul 2).add (ivLogVarS_encl R hP)).sub (ivLogVarE_encl R hP)).smul nr
  rwa [show ((2 : Nat) : K) = 2 by grind] at e

theorem natCast_D2 {β : Nat} (hβ : 1 ≤ β) :
    ((2 * β * (β - 1) : Nat) : K) = 2 * (β : K) * ((β : K) - 1) := by
  rw [Semiring.natCast_mul, Semiring.natCast_mul, natCast_sub' hβ]; grind

/-- **`τ` is bounded below for every lattice dimension.** -/
theorem tauLo_sound (R : RealLog K) {P : LweParams} (C : CostModel) (hP : P.WF) {nr' nr β : Nat}
    (hnr : nr' ≤ nr) (hβ : 2 ≤ β) (hw : 0 < (ivW β).lo) (hb : 0 < (dualB2 P nr').lo) {d : Nat}
    (hd : 0 < d) :
    ((tauLo P C nr' β : Int) : K) ≤ (scale : K) * (2 * Lattice.dualLogTau R P C nr d β) := by
  have hs := scale_pos (K := K)
  have hL := logDelta_pos R hβ hw
  have eW := ivW_encl R hβ
  have eB' := dualB2_encl R hP nr'
  have hB2' := eB'.pos hb
  have hnrK : ((nr' : Nat) : K) ≤ (nr : K) := OrderedRing.natCast_le_natCast_of_le _ _ hnr
  have hnr0 : (0 : K) ≤ ((nr' : Nat) : K) := OrderedRing.natCast_nonneg
  have hc : 0 < 2 * R.log2 (P.q : K) + Lattice.logVarS R P - Lattice.logVarE R P := by
    rcases LinearOrder.trichotomy 0 (2 * R.log2 (P.q : K) + Lattice.logVarS R P - Lattice.logVarE R P)
      with h' | h' | h'
    · exact h'
    · rw [← h', Semiring.mul_zero] at hB2'; grind
    · have := OrderedRing.mul_nonpos_of_nonneg_of_nonpos hnr0 (Preorder.le_of_lt h'); grind
  have hmono := OrderedRing.mul_le_mul_of_nonneg_right hnrK (Preorder.le_of_lt hc)
  have eB1 : ((dualB2 P nr').lo : K)
      ≤ (scale : K) * ((nr : K) * (2 * R.log2 (P.q : K) + Lattice.logVarS R P - Lattice.logVarE R P)) := by
    have := OrderedRing.mul_le_mul_of_nonneg_left hmono (Preorder.le_of_lt hs)
    have := eB'.1; grind
  have hB2 : 0 < (nr : K) * (2 * R.log2 (P.q : K) + Lattice.logVarS R P - Lattice.logVarE R P) := by grind
  clear eB' hB2' hmono hc hnrK hnr0
  have eE := ivLogVarE_encl R hP
  have eQ := ivLogQ_encl R hP
  have hD2pos : 0 < 2 * β * (β - 1) := Nat.mul_pos (by omega) (by omega)
  have hD2K : (0 : K) < ((2 * β * (β - 1) : Nat) : K) := natCast_pos' hD2pos
  have hD2eq := natCast_D2 (K := K) (β := β) (by omega)
  have hbb : ((β * (β - 1) : Nat) : K) * 2 = ((2 * β * (β - 1) : Nat) : K) := by
    rw [Semiring.natCast_mul, Semiring.natCast_mul, Semiring.natCast_mul]; grind
  have hdK : (0 : K) < (d : K) := natCast_pos' hd
  rw [← hD2eq] at eW
  unfold tauLo Lattice.dualLogTau
  simp only
  generalize Lattice.logDelta R β = L at *
  generalize hBdef : (nr : K) * (2 * R.log2 (P.q : K) + Lattice.logVarS R P - Lattice.logVarE R P) = B2 at *
  have hBn' : (nr : K) * (R.log2 (P.q : K) + (Lattice.logVarS R P - Lattice.logVarE R P) / 2) = B2 / 2 := by
    rw [← hBdef]; grind
  rw [hBn']
  generalize 2 * β * (β - 1) = D2n at *
  generalize β * (β - 1) = bbn at *
  generalize hD : ((D2n : Nat) : K) = D at *
  -- the integer square root
  have hrs := isqrt_sq_le (((dualB2 P nr').lo.toNat * (ivW β).lo.toNat) / (2 * D2n))
  generalize isqrt (((dualB2 P nr').lo.toNat * (ivW β).lo.toNat) / (2 * D2n)) = rs at *
  have hrs' : rs * rs * (2 * D2n) ≤ (dualB2 P nr').lo.toNat * (ivW β).lo.toNat :=
    (Nat.le_div_iff_mul_le (by omega)).mp hrs
  have hrsK : (rs : K) * (rs : K) * (2 * D) ≤ ((dualB2 P nr').lo : K) * ((ivW β).lo : K) := by
    have := OrderedRing.natCast_le_natCast_of_le (R := K) _ _ hrs'
    rw [Semiring.natCast_mul, Semiring.natCast_mul, Semiring.natCast_mul, Semiring.natCast_mul, hD,
      show ((2 : Nat) : K) = 2 by grind] at this
    rw [← Ring.intCast_natCast (α := K) (dualB2 P nr').lo.toNat, ← Ring.intCast_natCast (α := K) (ivW β).lo.toNat,
      Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)] at this
    exact this
  have hblo0 : (0 : K) ≤ ((dualB2 P nr').lo : K) := OrderedRing.nonneg_intCast_of_nonneg _ (by omega)
  have hsW : (0 : K) ≤ (scale : K) * (D * L) := by
    have h1 : (0 : K) < ((ivW β).lo : K) := OrderedRing.pos_intCast_of_pos _ hw
    have := eW.1; grind
  have hprod : ((dualB2 P nr').lo : K) * ((ivW β).lo : K) ≤ ((scale : K) * B2) * ((scale : K) * (D * L)) := by
    have p1 := OrderedRing.mul_le_mul_of_nonneg_left eW.1 hblo0
    have p2 := OrderedRing.mul_le_mul_of_nonneg_right eB1 hsW
    grind
  have hrsq : (rs : K) * (rs : K) ≤ (scale : K) * (scale : K) * (B2 / 2 * L) := by
    apply le_of_mul_le_mul_left' (show (0 : K) < 2 * D by grind)
    grind
  have hBn : (0 : K) < B2 / 2 := by grind
  have ham := amgm_sqrt hs hdK hL hBn hrsq
  -- assemble 2 t ≤ S · D · 2 log2 τ
  have hz : (0 : K) ≤ (C.zeta : K) := OrderedRing.natCast_nonneg
  have hDnn : (0 : K) ≤ D := Preorder.le_of_lt hD2K
  have q1 := OrderedRing.mul_le_mul_of_nonneg_left ham hDnn
  have q2 := OrderedRing.mul_le_mul_of_nonneg_left eW.2 hz
  have q3 := OrderedRing.mul_le_mul_of_nonneg_left eE.1 hDnn
  have q4 := OrderedRing.mul_le_mul_of_nonneg_left eQ.2 hDnn
  have hfloor := Int.ediv_mul_le (2 * (2 * (D2n : Int) * (rs : Int) - (C.zeta : Int) * (ivW β).hi
          + (bbn : Int) * (ivLogVarE P).lo - (D2n : Int) * (ivLogQ P).hi)) (b := (D2n : Int)) (by omega)
  generalize 2 * (2 * (D2n : Int) * (rs : Int) - (C.zeta : Int) * (ivW β).hi
          + (bbn : Int) * (ivLogVarE P).lo - (D2n : Int) * (ivLogQ P).hi) / (D2n : Int) = ys at hfloor ⊢
  have hfK := intCast_le' (K := K) hfloor
  simp only [Ring.intCast_mul, Ring.intCast_sub, Ring.intCast_add, Ring.intCast_natCast, hD] at hfK
  rw [show ((2 : Int) : K) = 2 by grind] at hfK
  apply le_of_mul_le_mul_left' hD2K
  generalize B2 / 2 / (d : K) = bd at *
  generalize ((bbn : Nat) : K) = bb at *
  generalize ((ys : Int) : K) = ysK at *
  have e1 : bb * ((ivLogVarE P).lo : K) * 2 = D * ((ivLogVarE P).lo : K) := by rw [← hbb]; grind
  clear hrsK hprod hrsq hsW hrs hrs' hfloor hBn hBn' hBdef eB1 eW eE eQ hD2eq hbb ham
  generalize ((ivLogVarE P).lo : K) = x1 at *
  generalize ((ivLogQ P).hi : K) = x2 at *
  generalize ((ivW β).hi : K) = x3 at *
  generalize (scale : K) = S at *
  generalize (C.zeta : K) = z at *
  generalize Lattice.logVarE R P = lE at *
  generalize R.log2 (P.q : K) = lq at *
  generalize (rs : K) = r at *
  generalize (d : K) = dd at *
  have t1 : D * (S * (2 * ((dd - z) * L + bd + lE / 2 - lq)))
      = 2 * (D * (S * (dd * L + bd))) - 2 * (z * (S * (D * L))) + D * (S * lE) - 2 * (D * (S * lq)) := by
    grind
  rw [t1]
  grind

/-- **The advantage exponent is bounded below for every lattice dimension.** -/
theorem advLo_sound (R : RealLog K) {P : LweParams} (C : CostModel) (hP : P.WF) {nr' nr β : Nat}
    (hnr : nr' ≤ nr) (hβ : 2 ≤ β) {d : Nat} (hd : 0 < d) :
    ((advLo P C nr' β : Int) : K) ≤ (scale : K) * (2 * Lattice.dualAdvBits R P C nr d β) := by
  have hs := scale_pos (K := K)
  have hadv0 : (0 : K) ≤ Lattice.dualAdvBits R P C nr d β := le_rmax_right _ _
  have hzero : ((0 : Int) : K) ≤ (scale : K) * (2 * Lattice.dualAdvBits R P C nr d β) := by
    have := OrderedRing.mul_nonneg (Preorder.le_of_lt hs) hadv0
    grind
  unfold advLo
  split
  · rename_i hg
    obtain ⟨hw, hb, he⟩ := hg
    simp only
    have htau := tauLo_sound R C hP hnr hβ hw hb hd
    have hexp := expLo_le R htau
    generalize tauLo P C nr' β = ys at *
    generalize hu : R.exp2 (2 * Lattice.dualLogTau R P C nr d β) = u at *
    have hupos : 0 < u := by rw [← hu]; exact R.exp2_pos _
    have hadv : 2 * R.pi ^ 2 * u * R.log2 R.e - (C.epsConst : K) ≤ Lattice.dualAdvBits R P C nr d β := by
      unfold Lattice.dualAdvBits; rw [hu]; exact le_rmax_left _ _
    generalize Lattice.dualAdvBits R P C nr d β = adv at *
    -- the floor of num / den
    have hfl := Nat.div_mul_le_self (4 * piLoNum * piLoNum * ivLogE.lo.toNat * expLoNum ys)
      (1000000000000000 * 1000000000000000 * expLoDen ys)
    generalize (4 * piLoNum * piLoNum * ivLogE.lo.toNat * expLoNum ys)
      / (1000000000000000 * 1000000000000000 * expLoDen ys) = qn at *
    have hflK := OrderedRing.natCast_le_natCast_of_le (R := K) _ _ hfl
    simp only [Semiring.natCast_mul] at hflK
    rw [← Ring.intCast_natCast (α := K) ivLogE.lo.toNat, Int.toNat_of_nonneg (by omega),
      show ((4 : Nat) : K) = 4 by grind] at hflK
    have hT : (0 : K) < ((1000000000000000 : Nat) : K) := natCast_pos' (by decide)
    have hpl0 : (0 : K) ≤ ((piLoNum : Nat) : K) := OrderedRing.natCast_nonneg
    have hpl : ((piLoNum : Nat) : K) ≤ ((1000000000000000 : Nat) : K) * R.pi := Preorder.le_of_lt R.pi_gt
    have hpp := sq_le_sq' hpl0 hpl
    have he0 : (0 : K) ≤ ((ivLogE.lo : Int) : K) := OrderedRing.nonneg_intCast_of_nonneg _ (by omega)
    have hel := (ivLogE_encl R).1
    have hn0 : (0 : K) ≤ ((expLoNum ys : Nat) : K) := OrderedRing.natCast_nonneg
    have hdenpos : (0 : K) < ((expLoDen ys : Nat) : K) :=
      natCast_pos' (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
    have hpp0 : (0 : K) ≤ ((piLoNum : Nat) : K) * ((piLoNum : Nat) : K) := OrderedRing.mul_nonneg hpl0 hpl0
    have m1 := mul_le_mul'' hpp0 hpp he0 hel
    have m2 := mul_le_mul'' (OrderedRing.mul_nonneg hpp0 he0) m1 hn0 hexp
    have hbig : (qn : K) ≤ (scale : K) * (2 * (2 * R.pi ^ 2 * u * R.log2 R.e)) := by
      apply le_of_mul_le_mul_left'
        (OrderedRing.mul_pos (OrderedRing.mul_pos hT hT) hdenpos)
      generalize ((piLoNum : Nat) : K) = pl at *
      generalize ((1000000000000000 : Nat) : K) = T at *
      generalize ((expLoNum ys : Nat) : K) = en at *
      generalize ((expLoDen ys : Nat) : K) = ed at *
      generalize ((ivLogE.lo : Int) : K) = el at *
      generalize R.log2 R.e = l2e at *
      generalize (scale : K) = S at *
      generalize R.pi = π at *
      generalize (qn : K) = q at *
      grind
    have hval : (((qn : Nat) : Int) - 2 * (C.epsConst : Int) * (scale : Int) : Int)
        ≤ max ((qn : Int) - 2 * (C.epsConst : Int) * (scale : Int)) 0 := Int.le_max_left _ _
    have hcases : max ((qn : Int) - 2 * (C.epsConst : Int) * (scale : Int)) 0
          = (qn : Int) - 2 * (C.epsConst : Int) * (scale : Int)
        ∨ max ((qn : Int) - 2 * (C.epsConst : Int) * (scale : Int)) 0 = 0 := by omega
    rcases hcases with hc | hc
    · rw [hc]
      simp only [Ring.intCast_sub, Ring.intCast_mul, Ring.intCast_natCast]
      rw [show ((2 : Int) : K) = 2 by grind]
      have := OrderedRing.mul_le_mul_of_nonneg_left hadv (Preorder.le_of_lt hs)
      grind
    · rw [hc]; exact hzero
  · exact hzero

/-- **One block size of the dual bound.** If `dualOK P C nr' Tnum Tden β` holds, then for every
    `nr ≥ nr'` and every lattice dimension `d ≥ 1` the lattice part `s β + max(0, 2 adv - v β)` is at least `Tnum / Tden`. -/
theorem dualOK_sound (R : RealLog K) {P : LweParams} (C : CostModel) (hP : P.WF) {nr' nr Tnum Tden β : Nat}
    (hnr : nr' ≤ nr) (hβ : 2 ≤ β) (hT : 0 < Tden) (h : dualOK P C nr' Tnum Tden β = true) {d : Nat} (hd : 0 < d) :
    (Tnum : K) / (Tden : K)
      ≤ Lattice.sieveBits C β + rmax 0 (2 * Lattice.dualAdvBits R P C nr d β - Lattice.vecBits C β) := by
  have hTK : (0 : K) < (Tden : K) := natCast_pos' hT
  have hT0 : (Tden : K) ≠ 0 := by grind
  have hs := scale_pos (K := K)
  have hs0 : (scale : K) ≠ 0 := by grind
  have h2000 : (0 : K) < 2000 := by grind
  unfold Lattice.sieveBits Lattice.vecBits
  simp only [dualOK, Bool.or_eq_true, decide_eq_true_eq] at h
  have hr0 := le_rmax_left (0 : K) (2 * Lattice.dualAdvBits R P C nr d β - (C.vecNum : K) * (β : K) / 2000)
  have hr1 := le_rmax_right (0 : K) (2 * Lattice.dualAdvBits R P C nr d β - (C.vecNum : K) * (β : K) / 2000)
  generalize rmax (0 : K) (2 * Lattice.dualAdvBits R P C nr d β - (C.vecNum : K) * (β : K) / 2000) = mx at *
  have hadv := advLo_sound R C hP hnr hβ hd
  generalize Lattice.dualAdvBits R P C nr d β = adv at *
  apply div_le_of_le_mul hTK
  rcases h with h | h
  · have hK := OrderedRing.natCast_le_natCast_of_le (R := K) _ _ h
    simp only [Semiring.natCast_mul] at hK
    rw [show ((2000 : Nat) : K) = 2000 by grind] at hK
    have : (Tnum : K) ≤ (C.sieveNum : K) * (β : K) / 2000 * (Tden : K) := by
      apply le_of_mul_le_mul_left' h2000; grind
    have := OrderedRing.mul_le_mul_of_nonneg_right hr0 (Preorder.le_of_lt hTK)
    grind
  · have hK := intCast_le' (K := K) h
    simp only [Ring.intCast_mul, Ring.intCast_add, Ring.intCast_sub, Ring.intCast_natCast] at hK
    rw [show ((2000 : Int) : K) = 2000 by grind] at hK
    have hadvT := OrderedRing.mul_le_mul_of_nonneg_right hadv (Preorder.le_of_lt hTK)
    have hmxT := OrderedRing.mul_le_mul_of_nonneg_right hr1 (Preorder.le_of_lt hTK)
    apply le_of_mul_le_mul_left' (OrderedRing.mul_pos h2000 hs)
    generalize ((advLo P C nr' β : Int) : K) = al at *
    generalize (scale : K) = S at *
    generalize (C.sieveNum : K) = sn at *
    generalize (C.vecNum : K) = vn at *
    generalize (β : K) = b at *
    generalize (Tden : K) = td at *
    generalize (Tnum : K) = tn at *
    have e1 : 2000 * S * ((sn * b / 2000 + mx) * td) = sn * b * S * td + 2000 * (S * (mx * td)) := by grind
    have e2 : S * ((2 * adv - vn * b / 2000) * td) * 2000 = 2000 * (S * (2 * adv) * td) - vn * b * S * td := by
      grind
    have hmx2 := OrderedRing.mul_le_mul_of_nonneg_left hmxT (Preorder.le_of_lt hs)
    have hmx3 := OrderedRing.mul_le_mul_of_nonneg_right hmx2 (Preorder.le_of_lt h2000)
    have hadv2 := OrderedRing.mul_le_mul_of_nonneg_left hadvT (Preorder.le_of_lt h2000)
    rw [e1]
    grind

/-- **Dual distinguisher cost bound.** If `dualOK` holds for every block size in `[50, βT)` and
    `s βT ≥ T`, then `dualCost d β ≥ T = Tnum / Tden` for every lattice dimension `d ≥ 1` (so for
    every sample count) and every block size `β ≥ 50`. -/
theorem dual_cost_ge (R : RealLog K) {P : LweParams} (C : CostModel) (hP : P.WF) {Tnum Tden βT : Nat}
    (hT : 0 < Tden) (hend : 2000 * Tnum ≤ C.sieveNum * βT * Tden)
    (h : allFrom (dualOK P C P.n Tnum Tden) 50 (βT - 50) = true)
    (d β : Nat) (hd : 0 < d) (hβ : 50 ≤ β) :
    (Tnum : K) / (Tden : K) ≤ Lattice.dualCost R P C d β := by
  unfold Lattice.dualCost
  rcases Nat.lt_or_ge β βT with hlt | hge
  · exact dualOK_sound R C hP (Nat.le_refl _) (by omega) hT (allFrom_spec h β hβ (by omega)) hd
  · have hok : dualOK P C P.n Tnum Tden β = true := by
      simp only [dualOK, Bool.or_eq_true, decide_eq_true_eq]
      left
      exact Nat.le_trans hend (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hge))
    exact dualOK_sound R C hP (Nat.le_refl _) (by omega) hT hok hd

end Field

end Hfhss.ConcreteSecurity
