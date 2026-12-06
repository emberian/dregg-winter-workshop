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

/-- Uniform ternary secret share: `-1, 0, +1` with weights `1 : 1 : 1` (variance `2/3`). -/
def uniformTernary : List Nat := [1, 1, 1]

/-- Centred binomial distribution `CBD(η)`: sum of `η` independent bit-minus-bit draws `[1, 2, 1]`
    (support `-η, …, η`, binomial weights `C(2η, k)`, variance `η / 2`). -/
def cbdPmf (eta : Nat) : List Nat := shareSum [1, 2, 1] eta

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

/-- Uniform ternary `[1, 1, 1]` has exact variance `2 / 3`. -/
theorem variance_uniformTernary : VarianceIs [1, 1, 1] 2 3 := by decide

/-- Raw shifted second moment `Σ_k w[k] · (i + k)²`. -/
private def rawM2 (i : Int) : List Nat → Int
  | [] => 0
  | x :: w => (x : Int) * (i * i) + rawM2 (i + 1) w

private theorem secondMoment_eq_rawM2 (c : Int) : ∀ (i : Int) (w : List Nat),
    secondMoment c i w = rawM2 (i - c) w
  | _, [] => rfl
  | i, x :: w => by
    simp only [secondMoment, rawM2]
    have hshift : i + 1 - c = i - c + 1 := by omega
    rw [secondMoment_eq_rawM2 c (i + 1) w, hshift]

private theorem addW_sum : ∀ (a b : List Nat), (addW a b).sum = a.sum + b.sum
  | [], b => by simp [addW]
  | a, [] => by cases a <;> simp [addW]
  | x :: a, y :: b => by simp only [addW, List.sum_cons]; rw [addW_sum a b]; omega

private theorem addW_rawM2 : ∀ (i : Int) (a b : List Nat),
    rawM2 i (addW a b) = rawM2 i a + rawM2 i b
  | _, [], b => by simp [addW, rawM2]
  | _, a, [] => by cases a <;> simp [addW, rawM2]
  | i, x :: a, y :: b => by
    simp only [addW, rawM2, Int.natCast_add]
    rw [addW_rawM2 (i + 1) a b]
    grind

private theorem map_mul_sum (x : Nat) : ∀ (b : List Nat), (b.map (x * ·)).sum = x * b.sum
  | [] => by simp
  | y :: b => by simp only [List.map_cons, List.sum_cons, map_mul_sum x b, Nat.mul_add]

private theorem map_mul_rawM2 (x : Nat) : ∀ (i : Int) (b : List Nat),
    rawM2 i (b.map (x * ·)) = (x : Int) * rawM2 i b
  | _, [] => by simp [rawM2]
  | i, y :: b => by
    simp only [List.map_cons, rawM2, Int.natCast_mul]
    rw [map_mul_rawM2 x (i + 1) b]
    grind

private theorem addW_length : ∀ (a b : List Nat), (addW a b).length = max a.length b.length
  | [], b => by simp [addW]
  | a, [] => by cases a <;> simp [addW]
  | x :: a, y :: b => by simp only [addW, List.length_cons, addW_length a b]; omega

private theorem conv_cbd1_length : ∀ (a : List Nat), a ≠ [] → (conv a [1, 2, 1]).length = a.length + 2
  | [], h => absurd rfl h
  | [x], _ => by simp [conv, addW]
  | x :: y :: a, _ => by
    have ih := conv_cbd1_length (y :: a) (by simp)
    change (addW ([1, 2, 1].map (x * ·)) (0 :: conv (y :: a) [1, 2, 1])).length = (x :: y :: a).length + 2
    rw [addW_length]
    simp only [List.length_map, List.length_cons, List.length_nil] at ih ⊢
    omega

private theorem conv_cbd1_sum : ∀ (a : List Nat), (conv a [1, 2, 1]).sum = 4 * a.sum
  | [] => rfl
  | x :: a => by
    simp only [conv, addW_sum, map_mul_sum, List.sum_cons, List.sum_nil]
    rw [conv_cbd1_sum a]
    omega

private theorem conv_cbd1_rawM2 : ∀ (i : Int) (a : List Nat),
    rawM2 (i - 1) (conv a [1, 2, 1]) = 4 * rawM2 i a + 2 * (a.sum : Int)
  | _, [] => by simp [conv, rawM2]
  | i, x :: a => by
    simp only [conv, addW_rawM2, map_mul_rawM2, rawM2, List.sum_cons, Int.natCast_add,
      Int.natCast_zero, Int.zero_mul, Int.zero_add]
    have hshift : i - 1 + 1 = (i + 1) - 1 := by omega
    rw [hshift, conv_cbd1_rawM2 (i + 1) a]
    grind

private theorem cbdPmf_len_and_m2 : ∀ eta : Nat,
    (cbdPmf eta).length = 2 * eta + 1 ∧
    rawM2 (-(eta : Int)) (cbdPmf eta) * 2 = (eta : Int) * ((cbdPmf eta).sum : Int)
  | 0 => by decide
  | eta + 1 => by
    obtain ⟨hlen, hm2⟩ := cbdPmf_len_and_m2 eta
    have hne : cbdPmf eta ≠ [] := by intro h; rw [h] at hlen; simp at hlen
    change (conv (cbdPmf eta) [1, 2, 1]).length = 2 * (eta + 1) + 1 ∧
      rawM2 (-((eta + 1 : Nat) : Int)) (conv (cbdPmf eta) [1, 2, 1]) * 2 =
        ((eta + 1 : Nat) : Int) * ((conv (cbdPmf eta) [1, 2, 1]).sum : Int)
    rw [conv_cbd1_length (cbdPmf eta) hne, conv_cbd1_sum]
    have hneg : -((eta + 1 : Nat) : Int) = -(eta : Int) - 1 := by omega
    rw [hneg, conv_cbd1_rawM2]
    refine ⟨by omega, ?_⟩
    grind

/-- For every `eta : Nat`, `CBD(eta)` has exact variance `eta / 2` (`VarianceIs (cbdPmf eta) eta 2`). -/
theorem variance_cbdPmf (eta : Nat) : VarianceIs (cbdPmf eta) eta 2 := by
  unfold VarianceIs
  obtain ⟨hlen, hm2⟩ := cbdPmf_len_and_m2 eta
  rw [secondMoment_eq_rawM2, hlen]
  have hmid : (2 * eta + 1 - 1) / 2 = eta := by omega
  rw [hmid]
  simpa using hm2

/-- For every even `2 * k`, `CBD(2 * k)` has exact integer variance `k` (`VarianceIs (cbdPmf (2 * k)) k 1`). -/
theorem variance_cbdPmf_even (k : Nat) : VarianceIs (cbdPmf (2 * k)) k 1 := by
  have h := variance_cbdPmf (2 * k)
  unfold VarianceIs at h ⊢
  rw [Int.natCast_mul] at h
  change secondMoment (((cbdPmf (2 * k)).length - 1) / 2 : Nat) 0 (cbdPmf (2 * k)) * 2 =
    2 * (k : Int) * ((cbdPmf (2 * k)).sum : Int) at h
  rw [Int.mul_assoc 2 (k : Int)] at h
  omega

/-- `CBD(20)` (historical `StreamReinsPIRe` baseline) has exact variance `20 / 2 = 10`. -/
theorem variance_cbd20 : VarianceIs (cbdPmf 20) 10 1 := variance_cbdPmf_even 10

/-- `CBD(256)` (shipped 58-bit `StreamReinsPIRe` noise) has exact variance `256 / 2 = 128`. -/
theorem variance_cbd256 : VarianceIs (cbdPmf 256) 128 1 := variance_cbdPmf_even 128

/-- `CBD(512)` (flooded-noise 58-bit `Everyday80` variant) has exact variance `512 / 2 = 256`. -/
theorem variance_cbd512 : VarianceIs (cbdPmf 512) 256 1 := variance_cbdPmf_even 256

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

/-- A ring row bound (`|Aut| = aut`) whose primal, dual and hybrid thresholds are each at least `bits`. -/
def RowBoundAutAtLeast (P : LweParams) (C : CostModel) (aut : Nat) (w : List Nat) (bits : Nat) : Prop :=
  ∃ (X : Nat) (Td Th : Nat × Nat), RowBoundAut P C aut w X Td Th ∧ MeetsBits C X Td Th bits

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
