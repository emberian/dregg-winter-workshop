import Hfhss.ConcreteSecurity.HybridFast

/-!
# Custodian views and the per-row statement (`ConcreteSecurity/Rows.lean`)

**Views.** A secret coordinate of the Compact Matrix-LWE key is the sum of three custodian shares,
each `-1, 0, +1` with weights `1 : 4 : 1` (`keygen_3custodian`: `next_mod(6)`), and a noise coordinate
is the sum of three draws with weights `1 : 6 : 1` (`sample_noise`: nonzero with probability `1/4`).
An attacker holding `3 - k` custodians' shares subtracts them and faces the sum of `k` honest ones:
`shareSum share k` is that distribution, by convolution, and `VarianceIs` ties the variances in an
`LweParams` to it. `ViewOK` bundles the three facts for a row; each is closed by evaluation.

**Rows.** `RowBound P C w X Td Th` is the whole statement proved for a shipped row under one cost
model, for every `RealLog` structure:

1. primal uSVP: any block size `β ≥ 50` that succeeds with some number of samples is at least `X`;
2. dual: the cost is at least `Td` for every lattice dimension and every `β ≥ 50`;
3. hybrid: the cost is at least `Th` for every number of guessed coordinates, lattice dimension,
   `β ≥ 50` and candidate list over the per-coordinate weights `w`.

It is a statement about these three attack families under these cost definitions. It does not say
that no other attack exists, and it does not say that an attack meeting the model's cost exists.
-/

namespace Hfhss.ConcreteSecurity

open Lean.Grind Std

attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false

namespace Views

/-- Coefficientwise sum of two weight vectors. -/
def addW : List Nat → List Nat → List Nat
  | [], b => b
  | a, [] => a
  | x :: a, y :: b => (x + y) :: addW a b

/-- Convolution of two weight vectors (the distribution of a sum). -/
def conv : List Nat → List Nat → List Nat
  | [], _ => []
  | x :: a, b => addW (b.map (x * ·)) (0 :: conv a b)

/-- Weights of the sum of `k` independent shares. -/
def shareSum (share : List Nat) : Nat → List Nat
  | 0 => [1]
  | k + 1 => conv (shareSum share k) share

/-- `Σ_i w[i] · (i - c)²`, values indexed from `-c`. -/
def secondMoment (c : Int) : Int → List Nat → Int
  | _, [] => 0
  | i, x :: w => x * ((i - c) * (i - c)) + secondMoment c (i + 1) w

/-- The centred weight vector `w` (support `-c, …, c`, `2c + 1 = |w|`) has variance `num / den`. -/
def VarianceIs (w : List Nat) (num den : Nat) : Prop :=
  secondMoment ((w.length - 1) / 2 : Nat) 0 w * den = num * w.sum

instance (w : List Nat) (num den : Nat) : Decidable (VarianceIs w num den) := by
  unfold VarianceIs; infer_instance

/-- One custodian's secret share: `-1, 0, +1` with weights `1 : 4 : 1`. -/
def cmlweShare : List Nat := [1, 4, 1]

/-- One custodian's noise draw: `-1, 0, +1` with weights `1 : 6 : 1`. -/
def cmlweNoise : List Nat := [1, 6, 1]

/-- The weights and variances of a row are those of the sum of `honest` shares. -/
def ViewOK (P : LweParams) (w : List Nat) (honest : Nat) : Prop :=
  w = shareSum cmlweShare honest ∧ VarianceIs w P.ssNum P.ssDen ∧
    VarianceIs (shareSum cmlweNoise honest) P.seNum P.seDen

instance (P : LweParams) (w : List Nat) (honest : Nat) : Decidable (ViewOK P w honest) := by
  unfold ViewOK; infer_instance

/-- The secret weights and the error weights have the variances recorded in `P`. -/
def VarOK (P : LweParams) (w noise : List Nat) : Prop :=
  VarianceIs w P.ssNum P.ssDen ∧ VarianceIs noise P.seNum P.seDen

instance (P : LweParams) (w noise : List Nat) : Decidable (VarOK P w noise) := by
  unfold VarOK; infer_instance

theorem shareSum_one_corrupt : shareSum cmlweShare 2 = [1, 8, 18, 8, 1] := by decide
theorem shareSum_joint : shareSum cmlweShare 3 = [1, 12, 51, 88, 51, 12, 1] := by decide
theorem noiseSum_one_corrupt : shareSum cmlweNoise 2 = [1, 12, 38, 12, 1] := by decide

/-- Control: the one-corrupt variance is `2/3`, not the single-share `1/3` nor the joint `1`. -/
theorem rejects_variance_one_corrupt :
    VarianceIs (shareSum cmlweShare 2) 2 3 ∧ ¬ VarianceIs (shareSum cmlweShare 2) 1 3 ∧
      ¬ VarianceIs (shareSum cmlweShare 2) 1 1 := by decide

end Views

/-- The accounting of `spikes/compact_mlwe_lwe_estimate.py`, classical: `0.292 β`, `2^(0.2075 β)`
    vectors per sieve, dual vector `δ^(d-1) Vol^(1/d)`, advantage `4 exp(-2π²τ²)`. -/
def spikeClassical : CostModel := ⟨584, 415, 1, 2, false, false⟩

/-- The same with the quantum sieving exponent `0.265` and Grover over the candidate list. -/
def spikeQuantum : CostModel := ⟨530, 415, 1, 2, false, true⟩

/-- `spikeQuantum` with the quantum sieving exponent `0.257` of `validationQuantum` in place of
    `0.265`. The `Everyday80` rows are stated under both. -/
def spikeQuantum257 : CostModel := ⟨514, 415, 1, 2, false, true⟩

/-- The accounting of `validation/concrete_lattice_estimator.py`, classical: `0.292 β`, dual vector
    `δ^d Vol^(1/d)`, advantage `exp(-2π²τ²)`, the Kannan factor `σ_e` in the primal volume. -/
def validationClassical : CostModel := ⟨584, 415, 0, 0, true, false⟩

/-- The same with the quantum sieving exponent `0.257` and Grover over the candidate list. -/
def validationQuantum : CostModel := ⟨514, 415, 0, 0, true, true⟩

/-- The three lower bounds proved for one row under one cost model. -/
def RowBound (P : LweParams) (C : CostModel) (w : List Nat) (X : Nat) (Td Th : Nat × Nat) : Prop :=
  ∀ {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] (R : RealLog K),
    (∀ m β : Nat, 50 ≤ β → Lattice.primalSucceeds R P C m β → X ≤ β) ∧
    (∀ d β : Nat, 0 < d → 50 ≤ β → (Td.1 : K) / (Td.2 : K) ≤ Lattice.dualCost R P C d β) ∧
    (∀ (g d β N : Nat) (mass : K), 0 < d → 50 ≤ β → GuessList w g N mass →
      (Th.1 : K) / (Th.2 : K) ≤ Lattice.hybridCost R P C g d β N mass)

/-- The three thresholds of a `RowBound P C w X Td Th` are each at least `bits`: the primal sieving
    cost `C.sieveNum / 2000 · X` of the least block size, the dual threshold and the hybrid one. -/
def MeetsBits (C : CostModel) (X : Nat) (Td Th : Nat × Nat) (bits : Nat) : Prop :=
  2000 * bits ≤ C.sieveNum * X ∧ bits * Td.2 ≤ Td.1 ∧ bits * Th.2 ≤ Th.1

instance (C : CostModel) (X : Nat) (Td Th : Nat × Nat) (bits : Nat) : Decidable (MeetsBits C X Td Th bits) := by
  unfold MeetsBits; infer_instance

/-- A row bound whose three thresholds are each at least `bits`, under cost model `C`. -/
def RowBoundAtLeast (P : LweParams) (C : CostModel) (w : List Nat) (bits : Nat) : Prop :=
  ∃ (X : Nat) (Td Th : Nat × Nat), RowBound P C w X Td Th ∧ MeetsBits C X Td Th bits

/-- A row bound from the three evaluated checks. -/
theorem rowBound_of_checks {P : LweParams} {C : CostModel} {w : List Nat} {X : Nat} {Td Th : Nat × Nat}
    {βd βh nr0 β0 : Nat} {blocks : List Block} (hP : P.WF)
    (hprimal : allFrom (primalExcluded P C.kannan) 50 (X - 50) = true)
    (hTd : 0 < Td.2) (hdend : 2000 * Td.1 ≤ C.sieveNum * βd * Td.2)
    (hdual : allFrom (dualOK P C P.n Td.1 Td.2) 50 (βd - 50) = true)
    (hhyb : hybridOKFast P C 0 Th.1 Th.2 w βh nr0 β0 blocks = true) :
    RowBound P C w X Td Th := by
  intro K _ _ _ _ _ _ R
  exact ⟨fun m β hβ hs => primal_needs_beta R C hP hprimal m β hβ hs,
    fun d β hd hβ => dual_cost_ge R C hP hTd hdend hdual d β hd hβ,
    fun g d β N mass hd hβ hG => hybrid_cost_ge_fast R C hP hhyb g d β N mass hd hβ hG⟩

/-- `RowBound` for a ring row: the hybrid is `hybridCostAut` with the orbit credit `|Aut| = aut`. -/
def RowBoundAut (P : LweParams) (C : CostModel) (aut : Nat) (w : List Nat) (X : Nat) (Td Th : Nat × Nat) :
    Prop :=
  ∀ {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] (R : RealLog K),
    (∀ m β : Nat, 50 ≤ β → Lattice.primalSucceeds R P C m β → X ≤ β) ∧
    (∀ d β : Nat, 0 < d → 50 ≤ β → (Td.1 : K) / (Td.2 : K) ≤ Lattice.dualCost R P C d β) ∧
    (∀ (g d β N : Nat) (mass : K), 0 < d → 50 ≤ β → GuessList w g N mass →
      (Th.1 : K) / (Th.2 : K) ≤ Lattice.hybridCostAut R P C aut g d β N mass)

theorem rowBoundAut_of_checks {P : LweParams} {C : CostModel} {aut : Nat} {w : List Nat} {X : Nat}
    {Td Th : Nat × Nat} {βd βh nr0 β0 : Nat} {blocks : List Block} (hP : P.WF) (haut : 0 < aut)
    (hprimal : allFrom (primalExcluded P C.kannan) 50 (X - 50) = true)
    (hTd : 0 < Td.2) (hdend : 2000 * Td.1 ≤ C.sieveNum * βd * Td.2)
    (hdual : allFrom (dualOK P C P.n Td.1 Td.2) 50 (βd - 50) = true)
    (hhyb : hybridOKFast P C (log2Hi aut) Th.1 Th.2 w βh nr0 β0 blocks = true) :
    RowBoundAut P C aut w X Td Th := by
  intro K _ _ _ _ _ _ R
  exact ⟨fun m β hβ hs => primal_needs_beta R C hP hprimal m β hβ hs,
    fun d β hd hβ => dual_cost_ge R C hP hTd hdend hdual d β hd hβ,
    fun g d β N mass hd hβ hG => hybrid_cost_aut_ge_fast R C hP haut hhyb g d β N mass hd hβ hG⟩

/-- `rowBound_of_checks` with the hybrid check in pieces (`hybridOK_of_parts`): the prefilter and
    adjacency check `hpre`, and the per-block checks `hch`, which a row proves chunk by chunk with
    `hybridChunkOK_append` so that no single kernel evaluation covers every block. -/
theorem rowBound_of_parts {P : LweParams} {C : CostModel} {w : List Nat} {X : Nat} {Td Th : Nat × Nat}
    {βd βh nr0 β0 : Nat} {blocks : List Block} (hP : P.WF)
    (hprimal : allFrom (primalExcluded P C.kannan) 50 (X - 50) = true)
    (hTd : 0 < Td.2) (hdend : 2000 * Td.1 ≤ C.sieveNum * βd * Td.2)
    (hdual : allFrom (dualOK P C P.n Td.1 Td.2) 50 (βd - 50) = true)
    (hpre : hybridPreOK P C Th.1 Th.2 w βh nr0 β0 blocks = true)
    (hch : hybridChunkOK P C 0 Th.1 Th.2 w βh nr0 β0 blocks = true) :
    RowBound P C w X Td Th := by
  intro K _ _ _ _ _ _ R
  exact ⟨fun m β hβ hs => primal_needs_beta R C hP hprimal m β hβ hs,
    fun d β hd hβ => dual_cost_ge R C hP hTd hdend hdual d β hd hβ,
    fun g d β N mass hd hβ hG => hybrid_cost_ge R C hP (hybridOK_of_parts hpre hch) g d β N mass hd hβ hG⟩

/-- `rowBoundAut_of_checks` with the hybrid check in pieces. -/
theorem rowBoundAut_of_parts {P : LweParams} {C : CostModel} {aut : Nat} {w : List Nat} {X : Nat}
    {Td Th : Nat × Nat} {βd βh nr0 β0 : Nat} {blocks : List Block} (hP : P.WF) (haut : 0 < aut)
    (hprimal : allFrom (primalExcluded P C.kannan) 50 (X - 50) = true)
    (hTd : 0 < Td.2) (hdend : 2000 * Td.1 ≤ C.sieveNum * βd * Td.2)
    (hdual : allFrom (dualOK P C P.n Td.1 Td.2) 50 (βd - 50) = true)
    (hpre : hybridPreOK P C Th.1 Th.2 w βh nr0 β0 blocks = true)
    (hch : hybridChunkOK P C (log2Hi aut) Th.1 Th.2 w βh nr0 β0 blocks = true) :
    RowBoundAut P C aut w X Td Th := by
  intro K _ _ _ _ _ _ R
  exact ⟨fun m β hβ hs => primal_needs_beta R C hP hprimal m β hβ hs,
    fun d β hd hβ => dual_cost_ge R C hP hTd hdend hdual d β hd hβ,
    fun g d β N mass hd hβ hG =>
      hybrid_cost_aut_ge R C hP haut (hybridOK_of_parts hpre hch) g d β N mass hd hβ hG⟩

/-- `rowBound_of_parts` using `primalScanFast` and `dualScanFast` so `ivLogQ` is evaluated once. -/
theorem rowBound_of_fast_parts {P : LweParams} {C : CostModel} {w : List Nat} {X : Nat} {Td Th : Nat × Nat}
    {βd βh nr0 β0 : Nat} {blocks : List Block} (hP : P.WF)
    (hprimal : primalScanFast P C.kannan 50 (X - 50) = true)
    (hTd : 0 < Td.2) (hdend : 2000 * Td.1 ≤ C.sieveNum * βd * Td.2)
    (hdual : dualScanFast P C P.n Td.1 Td.2 50 (βd - 50) = true)
    (hpre : hybridPreOK P C Th.1 Th.2 w βh nr0 β0 blocks = true)
    (hch : hybridChunkOK P C 0 Th.1 Th.2 w βh nr0 β0 blocks = true) :
    RowBound P C w X Td Th :=
  rowBound_of_parts hP ((primalScanFast_eq P C.kannan 50 (X - 50)).symm ▸ hprimal)
    hTd hdend ((dualScanFast_eq P C P.n Td.1 Td.2 50 (βd - 50)).symm ▸ hdual) hpre hch

/-- `rowBoundAut_of_parts` using `primalScanFast` and `dualScanFast` so `ivLogQ` is evaluated once. -/
theorem rowBoundAut_of_fast_parts {P : LweParams} {C : CostModel} {aut : Nat} {w : List Nat} {X : Nat}
    {Td Th : Nat × Nat} {βd βh nr0 β0 : Nat} {blocks : List Block} (hP : P.WF) (haut : 0 < aut)
    (hprimal : primalScanFast P C.kannan 50 (X - 50) = true)
    (hTd : 0 < Td.2) (hdend : 2000 * Td.1 ≤ C.sieveNum * βd * Td.2)
    (hdual : dualScanFast P C P.n Td.1 Td.2 50 (βd - 50) = true)
    (hpre : hybridPreOK P C Th.1 Th.2 w βh nr0 β0 blocks = true)
    (hch : hybridChunkOK P C (log2Hi aut) Th.1 Th.2 w βh nr0 β0 blocks = true) :
    RowBoundAut P C aut w X Td Th :=
  rowBoundAut_of_parts hP haut ((primalScanFast_eq P C.kannan 50 (X - 50)).symm ▸ hprimal)
    hTd hdend ((dualScanFast_eq P C P.n Td.1 Td.2 50 (βd - 50)).symm ▸ hdual) hpre hch

/-- An explicit primal attack point of the model: block size `β ≥ 50`, `m` samples, sieving cost
    `s β` below `bits`. -/
def PrimalAttackBelow (P : LweParams) (C : CostModel) (bits : Nat) : Prop :=
  ∀ {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] (R : RealLog K),
    ∃ m β : Nat, 50 ≤ β ∧ Lattice.primalSucceeds R P C m β ∧ C.sieveNum * β < 2000 * bits

theorem primalAttackBelow_of_witness {P : LweParams} {C : CostModel} {bits : Nat} (hP : P.WF) (m β : Nat)
    (hβ : 50 ≤ β) (hw : primalWitness P C.kannan m β = true) (hb : C.sieveNum * β < 2000 * bits) :
    PrimalAttackBelow P C bits := by
  intro K _ _ _ _ _ _ R
  exact ⟨m, β, hβ, primalWitness_sound R C hP (by omega) hw, hb⟩

/-- The primal block-size bound `X` of a row is attained: BKZ-`X` succeeds with `m` samples. -/
def PrimalAttainedAt (P : LweParams) (C : CostModel) (m X : Nat) : Prop :=
  ∀ {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] (R : RealLog K),
    Lattice.primalSucceeds R P C m X

theorem primalAttainedAt_of_witness {P : LweParams} {C : CostModel} (hP : P.WF) (m X : Nat) (hX : 2 ≤ X)
    (hw : primalWitness P C.kannan m X = true) : PrimalAttainedAt P C m X := by
  intro K _ _ _ _ _ _ R
  exact primalWitness_sound R C hP hX hw

end Hfhss.ConcreteSecurity
