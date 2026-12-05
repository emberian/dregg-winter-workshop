import Hfhss.ConcreteSecurity.LatticeAtoms

/-!
# Primal uSVP: a lower bound on the block size (`ConcreteSecurity/Primal.lean`)

`Lattice.primalSucceeds R P C m β` is the ADPS16 condition for BKZ-`β` with `m` samples. Writing
`d = n + m + 1`, `L = log2 δ(β)` and `A = (n+1) log2 q - n log2 ν - κ`, the condition is

  `d L + A / d ≤ 2 β L + log2 q - log2(σ_e √β)`.

By AM-GM the left side is at least `2 √(A L)` for every `d`, so the condition fails for every
sample count `m` as soon as the right side `S` is nonpositive or `S² < 4 A L`.
`primalExcluded P kannan β` evaluates that test on integer enclosures;
`primalExcluded_sound` proves that it rules out every `m`; `primal_needs_beta` is the resulting
statement "every successful block size in `[50, ∞)` is at least `X`".
-/

namespace Hfhss.ConcreteSecurity

open Lean.Grind Std

attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false

/-- `f s ∧ f (s+1) ∧ … ∧ f (s+k-1)`. -/
def allFrom (f : Nat → Bool) : Nat → Nat → Bool
  | _, 0 => true
  | s, k + 1 => f s && allFrom f (s + 1) k

theorem allFrom_spec {f : Nat → Bool} : ∀ {s k : Nat}, allFrom f s k = true →
    ∀ x, s ≤ x → x < s + k → f x = true
  | _, 0, _, x, h1, h2 => by omega
  | s, k + 1, h, x, h1, h2 => by
    simp only [allFrom, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact h.1
    · exact allFrom_spec h.2 x hlt (by omega)

/-- `2 A = 2 (n+1) log2 q - n (log2 σ_e² - log2 σ_s²) - [kannan] log2 σ_e²`. -/
def primalA2 (P : LweParams) (kannan : Bool) : Iv :=
  let a := ((ivLogQ P).smul (2 * (P.n + 1))).sub (((ivLogVarE P).sub (ivLogVarS P)).smul P.n)
  if kannan then a.sub (ivLogVarE P) else a

/-- `Y = 2 (β - 1) S = 2 W + (β - 1) (2 log2 q - log2 σ_e² - log2 β)`. -/
def primalY (P : LweParams) (β : Nat) : Iv :=
  ((ivW β).smul 2).add (((((ivLogQ P).smul 2).sub (ivLogVarE P)).sub (Iv.log2 β)).smul (β - 1))

/-- The test that rules out block size `β` for every sample count. -/
def primalExcluded (P : LweParams) (kannan : Bool) (β : Nat) : Bool :=
  decide (0 < (ivW β).lo) && decide (0 < (primalA2 P kannan).lo) &&
    (decide ((primalY P β).hi ≤ 0) ||
      decide ((β : Int) * (primalY P β).hi * (primalY P β).hi
        < 4 * ((β : Int) - 1) * (primalA2 P kannan).lo * (ivW β).lo))

section Field

variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]

theorem lt_of_mul_lt_mul_left' {s a b : K} (hs : 0 < s) (h : s * a < s * b) : a < b := by
  rcases LinearOrder.trichotomy a b with h' | h' | h'
  · exact h'
  · rw [h'] at h; grind
  · have := OrderedRing.mul_lt_mul_of_pos_left h' hs; grind

theorem div_split {d V x A : K} (hd : d ≠ 0) (h : V = d * x - A) : V / d = x - A / d := by
  subst h; grind

/-- The algebraic core: if the ADPS16 inequality held for some `d > 0`, the test would fail. -/
theorem primal_field {b d L A S : K} (hb : 0 < b) (hb1 : 0 < b - 1) (hd : 0 < d) (hL : 0 < L)
    (hA : 0 < A) (hsucc : d * L + A / d ≤ S)
    (hchk : 2 * (b - 1) * S ≤ 0 ∨
      b * (2 * (b - 1) * S) * (2 * (b - 1) * S) < 4 * (b - 1) * (2 * A) * (2 * b * (b - 1) * L)) :
    False := by
  obtain ⟨hT, hsq⟩ := amgm hd hL hA
  have hS : 0 < S := by grind
  have hTS := sq_le_sq' (Preorder.le_of_lt hT) hsucc
  have hpos : 0 < 2 * (b - 1) * S := OrderedRing.mul_pos (OrderedRing.mul_pos two_pos' hb1) hS
  rcases hchk with h | h
  · grind
  · have hk : (0 : K) ≤ 4 * b * ((b - 1) * (b - 1)) := by
      have := OrderedRing.mul_pos hb (OrderedRing.mul_pos hb1 hb1)
      grind
    have h1 : 4 * A * L ≤ S * S := by grind
    have h2 := OrderedRing.mul_le_mul_of_nonneg_left h1 hk
    grind

/-- Transfer of the integer test to the field. -/
theorem scaled_test {iy ia iw : Iv} {Y A2 W : K} {β : Nat} (hβ : 1 ≤ β)
    (eY : iy.Encl Y) (eA : ia.Encl A2) (eW : iw.Encl W) (ha : 0 < ia.lo) (hw : 0 < iw.lo)
    (h : iy.hi ≤ 0 ∨ (β : Int) * iy.hi * iy.hi < 4 * ((β : Int) - 1) * ia.lo * iw.lo) :
    Y ≤ 0 ∨ (β : K) * Y * Y < 4 * ((β : K) - 1) * A2 * W := by
  rcases h with h | h
  · exact Or.inl (eY.nonpos h)
  · rcases LinearOrder.trichotomy 0 Y with hY | hY | hY
    · right
      have hs := scale_pos (K := K)
      have hsY : 0 < (scale : K) * Y := OrderedRing.mul_pos hs hY
      have hsq := sq_le_sq' (Preorder.le_of_lt hsY) eY.2
      have hb : (0 : K) ≤ (β : K) := OrderedRing.natCast_nonneg
      have hb1 : (0 : K) ≤ (β : K) - 1 := by
        have := OrderedRing.natCast_nonneg (R := K) (a := β - 1)
        rwa [natCast_sub' hβ, show ((1 : Nat) : K) = 1 by grind] at this
      have h1 := OrderedRing.mul_le_mul_of_nonneg_left hsq hb
      have hc := intCast_lt' (K := K) h
      simp only [Ring.intCast_mul, Ring.intCast_sub, Ring.intCast_natCast] at hc
      have h4 : ((4 : Int) : K) = 4 := by grind
      have h1' : ((1 : Int) : K) = 1 := by grind
      rw [h4, h1'] at hc
      have ha0 : (0 : K) ≤ (ia.lo : K) := OrderedRing.nonneg_intCast_of_nonneg _ (by omega)
      have hw0 : (0 : K) < (iw.lo : K) := OrderedRing.pos_intCast_of_pos _ hw
      have hsW : (0 : K) ≤ (scale : K) * W := by have := eW.1; grind
      have p1 := OrderedRing.mul_le_mul_of_nonneg_left eW.1 ha0
      have p2 := OrderedRing.mul_le_mul_of_nonneg_right eA.1 hsW
      have p3 : (ia.lo : K) * (iw.lo : K) ≤ ((scale : K) * A2) * ((scale : K) * W) := by grind
      have p4 := OrderedRing.mul_le_mul_of_nonneg_left p3 (show (0 : K) ≤ 4 * ((β : K) - 1) by grind)
      apply lt_of_mul_lt_mul_left' (OrderedRing.mul_pos hs hs)
      grind
    · left; rw [← hY]; exact Std.le_refl _
    · left; exact Preorder.le_of_lt hY

theorem primalA2_encl (R : RealLog K) {P : LweParams} (hP : P.WF) (kannan : Bool) :
    (primalA2 P kannan).Encl
      (2 * ((P.n : K) + 1) * R.log2 (P.q : K) - (P.n : K) * (Lattice.logVarE R P - Lattice.logVarS R P)
        - (if kannan then Lattice.logVarE R P else 0)) := by
  have e1 := ((ivLogQ_encl R hP).smul (2 * (P.n + 1))).sub
    (((ivLogVarE_encl R hP).sub (ivLogVarS_encl R hP)).smul P.n)
  have hc : ((2 * (P.n + 1) : Nat) : K) = 2 * ((P.n : K) + 1) := by
    rw [Semiring.natCast_mul, Semiring.natCast_add]; grind
  rw [hc] at e1
  unfold primalA2
  cases kannan
  · simp only [Bool.false_eq_true, ite_false]
    rw [show ∀ x : K, x - 0 = x from fun x => by grind]
    exact e1
  · simpa using e1.sub (ivLogVarE_encl R hP)

theorem primalY_encl (R : RealLog K) {P : LweParams} (hP : P.WF) {β : Nat} (hβ : 2 ≤ β) :
    (primalY P β).Encl
      (2 * (2 * (β : K) * ((β : K) - 1) * Lattice.logDelta R β)
        + ((β : K) - 1) * (2 * R.log2 (P.q : K) - Lattice.logVarE R P - R.log2 (β : K))) := by
  have e := ((ivW_encl R hβ).smul 2).add
    (((((ivLogQ_encl R hP).smul 2).sub (ivLogVarE_encl R hP)).sub
      (Iv.Encl.log2 R (K := K) (a := β) (by omega))).smul (β - 1))
  rw [natCast_sub' (by omega), show ((1 : Nat) : K) = 1 by grind, show ((2 : Nat) : K) = 2 by grind] at e
  exact e

/-- **Soundness of the primal test.** If `primalExcluded P C.kannan β` holds, BKZ-`β` does not
    satisfy the ADPS16 condition for any number of samples. -/
theorem primalExcluded_sound (R : RealLog K) {P : LweParams} (C : CostModel) (hP : P.WF) {β : Nat}
    (hβ : 2 ≤ β) (h : primalExcluded P C.kannan β = true) (m : Nat) :
    ¬ Lattice.primalSucceeds R P C m β := by
  simp only [primalExcluded, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hw, ha⟩, hchk⟩ := h
  have hL := logDelta_pos R hβ hw
  have eA := primalA2_encl R hP C.kannan
  have hA2 := eA.pos ha
  have hchk' := scaled_test (K := K) (by omega) (primalY_encl R hP hβ) eA (ivW_encl R hβ) ha hw hchk
  intro hsucc
  unfold Lattice.primalSucceeds Lattice.primalLogVol at hsucc
  have hb : (0 : K) < (β : K) := natCast_pos' (by omega)
  have hb1 : (0 : K) < (β : K) - 1 := by
    have := natCast_pos' (K := K) (a := β - 1) (by omega)
    rwa [natCast_sub' (by omega), show ((1 : Nat) : K) = 1 by grind] at this
  have hd : (0 : K) < (P.n : K) + (m : K) + 1 := by
    have h1 : (0 : K) ≤ (P.n : K) := OrderedRing.natCast_nonneg
    have h2 : (0 : K) ≤ (m : K) := OrderedRing.natCast_nonneg
    grind
  have hd0 : (P.n : K) + (m : K) + 1 ≠ 0 := by grind
  generalize hκ : (if C.kannan then Lattice.logVarE R P else 0) = κ2 at eA hA2 hchk'
  have hκ' : (if C.kannan = true then Lattice.logVarE R P / 2 else 0) = κ2 / 2 := by
    rw [← hκ]; cases C.kannan <;> simp <;> grind
  rw [hκ'] at hsucc
  refine primal_field (b := (β : K)) (d := (P.n : K) + (m : K) + 1) (L := Lattice.logDelta R β)
    (A := (2 * ((P.n : K) + 1) * R.log2 (P.q : K)
      - (P.n : K) * (Lattice.logVarE R P - Lattice.logVarS R P) - κ2) / 2)
    (S := 2 * (β : K) * Lattice.logDelta R β + R.log2 (P.q : K)
      - (Lattice.logVarE R P + R.log2 (β : K)) / 2) hb hb1 hd hL (by grind) ?_ ?_
  · have hV : ((m : K) * R.log2 (P.q : K) + (P.n : K) * ((Lattice.logVarE R P - Lattice.logVarS R P) / 2)
          + κ2 / 2) / ((P.n : K) + (m : K) + 1)
        = R.log2 (P.q : K) - (2 * ((P.n : K) + 1) * R.log2 (P.q : K)
          - (P.n : K) * (Lattice.logVarE R P - Lattice.logVarS R P) - κ2) / 2 / ((P.n : K) + (m : K) + 1) :=
      div_split hd0 (by grind)
    rw [hV] at hsucc
    generalize (2 * ((P.n : K) + 1) * R.log2 (P.q : K)
      - (P.n : K) * (Lattice.logVarE R P - Lattice.logVarS R P) - κ2) / 2 / ((P.n : K) + (m : K) + 1) = t
      at hsucc ⊢
    grind
  · rcases hchk' with h1 | h1
    · left; grind
    · right; grind

/-- **Primal uSVP block-size bound.** If the test passes for every `β` in `[50, X)`, then any block
    size `β ≥ 50` for which some sample count satisfies the ADPS16 condition is at least `X`. -/
theorem primal_needs_beta (R : RealLog K) {P : LweParams} (C : CostModel) (hP : P.WF) {X : Nat}
    (h : allFrom (primalExcluded P C.kannan) 50 (X - 50) = true) (m β : Nat) (hβ : 50 ≤ β)
    (hs : Lattice.primalSucceeds R P C m β) : X ≤ β := by
  rcases Nat.lt_or_ge β X with hlt | hge
  · exact absurd hs (primalExcluded_sound R C hP (by omega) (allFrom_spec h β hβ (by omega)) m)
  · exact hge

end Field

/-! ## An explicit attack point

The other direction, used for controls: `primalWitness P kannan m β` certifies that BKZ-`β` with `m`
samples **does** satisfy the ADPS16 condition. After multiplying by `2 · 2β(β-1) · d`, the condition
reads `B ≤ A` with

  `A = 2β(β-1) (2 m log2 q + n (log2 σ_e² - log2 σ_s²) + [kannan] log2 σ_e²) + 4 d β W`,
  `B = 2 d² W + 2β(β-1) d (log2 σ_e² + log2 β)`,   `W = 2β(β-1) log2 δ(β)`,

and the test is `B.hi ≤ A.lo` on enclosures. -/

def witnessA (P : LweParams) (kannan : Bool) (m β : Nat) : Iv :=
  let D2 := 2 * β * (β - 1)
  let d := P.n + m + 1
  let a := (((ivLogQ P).smul (D2 * (2 * m))).add (((ivLogVarE P).sub (ivLogVarS P)).smul (D2 * P.n))).add
    ((ivW β).smul (4 * d * β))
  if kannan then a.add ((ivLogVarE P).smul D2) else a

def witnessB (P : LweParams) (m β : Nat) : Iv :=
  let D2 := 2 * β * (β - 1)
  let d := P.n + m + 1
  ((ivW β).smul (2 * d * d)).add (((ivLogVarE P).add (Iv.log2 β)).smul (D2 * d))

/-- BKZ-`β` with `m` samples satisfies the ADPS16 condition. -/
def primalWitness (P : LweParams) (kannan : Bool) (m β : Nat) : Bool :=
  decide ((witnessB P m β).hi ≤ (witnessA P kannan m β).lo)

section Field

variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]

theorem Iv.Encl.le_of_hi_le_lo {a b : Iv} {x y : K} (hb : b.Encl x) (ha : a.Encl y) (h : b.hi ≤ a.lo) :
    x ≤ y := by
  have hc := intCast_le' (K := K) h
  apply le_of_mul_le_mul_left' (scale_pos (K := K))
  have := hb.2; have := ha.1; grind

theorem le_of_mul_le_mul_right'' {s a b : K} (hs : 0 < s) (h : a * s ≤ b * s) : a ≤ b := by
  apply le_of_mul_le_mul_left' hs; grind

/-- **Soundness of the witness test.** -/
theorem primalWitness_sound (R : RealLog K) {P : LweParams} (C : CostModel) (hP : P.WF) {m β : Nat}
    (hβ : 2 ≤ β) (h : primalWitness P C.kannan m β = true) : Lattice.primalSucceeds R P C m β := by
  simp only [primalWitness, decide_eq_true_eq] at h
  have eW := ivW_encl R hβ
  have eQ := ivLogQ_encl R hP
  have eE := ivLogVarE_encl R hP
  have eS := ivLogVarS_encl R hP
  have eβ := Iv.Encl.log2 R (K := K) (a := β) (by omega)
  have eB : (witnessB P m β).Encl
      (((2 * (P.n + m + 1) * (P.n + m + 1) : Nat) : K) * (2 * (β : K) * ((β : K) - 1) * Lattice.logDelta R β)
        + ((2 * β * (β - 1) * (P.n + m + 1) : Nat) : K) * (Lattice.logVarE R P + R.log2 (β : K))) :=
    (eW.smul _).add ((eE.add eβ).smul _)
  have eA0 := (((eQ.smul (2 * β * (β - 1) * (2 * m))).add ((eE.sub eS).smul (2 * β * (β - 1) * P.n))).add
    (eW.smul (4 * (P.n + m + 1) * β)))
  have eA : (witnessA P C.kannan m β).Encl
      (((2 * β * (β - 1) * (2 * m) : Nat) : K) * R.log2 (P.q : K)
        + ((2 * β * (β - 1) * P.n : Nat) : K) * (Lattice.logVarE R P - Lattice.logVarS R P)
        + ((4 * (P.n + m + 1) * β : Nat) : K) * (2 * (β : K) * ((β : K) - 1) * Lattice.logDelta R β)
        + (if C.kannan then ((2 * β * (β - 1) : Nat) : K) * Lattice.logVarE R P else 0)) := by
    unfold witnessA
    cases C.kannan
    · simp only [Bool.false_eq_true, ite_false]
      rw [show ∀ x : K, x + 0 = x from fun x => by grind]
      exact eA0
    · simpa using eA0.add (eE.smul (2 * β * (β - 1)))
  have hle := eB.le_of_hi_le_lo eA h
  have hb : (0 : K) < (β : K) := natCast_pos' (by omega)
  have hb1 : (0 : K) < (β : K) - 1 := by
    have := natCast_pos' (K := K) (a := β - 1) (by omega)
    rwa [natCast_sub' (by omega), show ((1 : Nat) : K) = 1 by grind] at this
  have hd : (0 : K) < (P.n : K) + (m : K) + 1 := by
    have h1 : (0 : K) ≤ (P.n : K) := OrderedRing.natCast_nonneg
    have h2 : (0 : K) ≤ (m : K) := OrderedRing.natCast_nonneg
    grind
  have hd0 : (P.n : K) + (m : K) + 1 ≠ 0 := by grind
  simp only [Semiring.natCast_mul, Semiring.natCast_add, natCast_sub' (show 1 ≤ β by omega)] at hle
  rw [show ((2 : Nat) : K) = 2 by grind, show ((1 : Nat) : K) = 1 by grind, show ((4 : Nat) : K) = 4 by grind]
    at hle
  unfold Lattice.primalSucceeds Lattice.primalLogVol
  generalize hκ : (if C.kannan = true then 2 * (β : K) * ((β : K) - 1) * Lattice.logVarE R P else 0) = κ at hle
  have hκ' : (if C.kannan = true then Lattice.logVarE R P / 2 else 0)
      = κ / (2 * (2 * (β : K) * ((β : K) - 1))) := by
    rw [← hκ]
    have hb0 : (β : K) ≠ 0 := by grind
    have hb10 : (β : K) - 1 ≠ 0 := by grind
    cases C.kannan <;> simp <;> grind
  rw [hκ']
  have hs : (0 : K) < 2 * (2 * (β : K) * ((β : K) - 1)) * ((P.n : K) + (m : K) + 1) :=
    OrderedRing.mul_pos (OrderedRing.mul_pos two_pos' (OrderedRing.mul_pos (OrderedRing.mul_pos two_pos' hb) hb1)) hd
  apply le_of_mul_le_mul_right'' hs
  have hb0 : (β : K) ≠ 0 := by grind
  have hb10 : (β : K) - 1 ≠ 0 := by grind
  generalize Lattice.logDelta R β = L at *
  generalize Lattice.logVarE R P = lE at *
  generalize Lattice.logVarS R P = lS at *
  generalize R.log2 (P.q : K) = lq at *
  generalize R.log2 (β : K) = lb at *
  generalize (β : K) = b at *
  generalize (m : K) = mm at *
  generalize (P.n : K) = n at *
  have e1 : (lE + lb) / 2 * (2 * (2 * b * (b - 1)) * (n + mm + 1))
      = 2 * b * (b - 1) * (n + mm + 1) * (lE + lb) := by grind
  have e2 : ((2 * b - (n + mm + 1)) * L + (mm * lq + n * ((lE - lS) / 2) + κ / (2 * (2 * b * (b - 1)))) / (n + mm + 1))
        * (2 * (2 * b * (b - 1)) * (n + mm + 1))
      = 2 * b * (b - 1) * (2 * mm) * lq + 2 * b * (b - 1) * n * (lE - lS) + 4 * (n + mm + 1) * b * (2 * b * (b - 1) * L)
        + κ - 2 * (n + mm + 1) * (n + mm + 1) * (2 * b * (b - 1) * L) := by
    grind
  rw [e1, e2]
  grind

end Field

end Hfhss.ConcreteSecurity
