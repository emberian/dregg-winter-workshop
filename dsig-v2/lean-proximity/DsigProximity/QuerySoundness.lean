module

public import DsigProximity.Thm4_10
public import DsigProximity.AffineFold

/-!
# Multi-Round List-Decoding BaseFold Query-Phase Soundness

Proves the multi-round list-decoding BaseFold query-phase soundness theorem over characteristic-2
fields of size `2^320`, composing:

1. `DsigProximity.cwyz26_thm4_10` (`[CWYZ26]` Theorem 4.10 with floored Johnson factor at
   `levelBound`);
2. `DsigProximity.card_le_listBound` (`[CWYZ26]` Lemma 3.2 at `listBound?`);
3. `DsigProximity.AffineFold` (domain-halving novel-basis affine fold link `foldPair` ↔
   `f_e + (α + β Y) f_o`, exact even/odd polynomial decomposition `liftPoly` / `polyFoldStep`, and
   canonical length-`(2^finalVars + 1)` final encoding matching `5ec899a3`).

## Headline results

* `affineFold_pullback_step`: one backward MCA step pulling back a degree-`≤ d` candidate with miss
  set `B₁` on reached folded positions `R₁` (`#(R₁ \ B₁) ≥ A`) across a non-exceptional challenge
  `(α, β)` to a degree-`≤ 2 d` parent candidate folding to it with miss set `#B₀ ≤ 2 (#B₁ + 1)`.
* `tower_backward_extract`: `s`-round backward induction across an adaptive `AdaptiveProver` on any
  consistent `HalvingTower` (supporting both in-stage virtual folds and adaptive Merkle stage
  resets), propagating the `1`-point per-level agreement loss to `2^(s+1) - 2` at stage `0`.
* `card_isBadFold_le_sum`: adaptive multi-round exceptional challenge count
  `#BadFold * 2^640 ≤ (∑_{k < s} N_k) * (2^640)^s` via `cwyz26_thm4_10`.
* `basefold_list_query_soundness` & `basefold_joint_query_error`: conditioned on canonical final
  length `(finalCoeffs coins).length = 2^f + 1` (`5ec899a3`), off `BadFold` either the prover's
  final coefficient list equals `canonicalFinalCoeffs` of the `s`-fold polynomial of a stage-`0`
  Johnson list member (`#L ≤ l`), or `q` i.i.d. stage-`0` fiber draws pass with probability at most
  `(c / 2^20)^q` and at most `((A_0 + (2^(s+1) - 2)) / |D_0|)^q`.
* Concrete shipped-parameter theorems and teeth at `row13` (`1` fold, `q = 463`, error `< 2^-128`)
  and `row24` (`9` folds, `loss = 1022`, `q = 120`, error `< 2^-128`), honest satisfiability
  `honestProver_passes`, dishonest-final tooth `dishonest_constant_final_tooth`, and 1-fiber
  perturbation tooth `one_fiber_perturbation_tooth`.
-/

@[expose] public section

open Polynomial Finset

namespace DsigProximity

set_option exponentiation.threshold 16384

/-! ### Exact copies of `BinPcsAffine.mcaSum` and `BinPcsAffine.proximity` -/

/-- `Dsig.ConcreteSecurity.BinPcsAffine.mcaSum`, body unchanged: `∑_{j=1}^{w-f} N_j` when every
fold level's `levelBound` succeeds. -/
def mcaSum (w r f c m bigD : Nat) : Option Nat :=
  (List.range (w - f)).foldl
    (fun acc i => match acc, level w r f c (i + 1) with
      | some s, some (n, d, a) => (levelBound n d a m bigD).map (s + ·)
      | _, _ => none)
    (some 0)

/-- `Dsig.ConcreteSecurity.BinPcsAffine.proximity`, body unchanged. -/
def proximity (w r f c m bigD : Nat) : Option (Nat × Nat) :=
  if 2 ^ agreementBits < c ∨ f = 0 ∨ w ≤ f then none
  else match listBound? w r f c, mcaSum w r f c m bigD with
    | some l, some mca => some (l, mca)
    | _, _ => none

/-- Accumulated agreement loss `2^(s - j + 1) - 2` at level `j ≤ s`. -/
def levelLoss (s j : Nat) : Nat := 2 ^ (s - j + 1) - 2

theorem levelLoss_self (s : Nat) : levelLoss s s = 0 := by
  simp [levelLoss]

theorem levelLoss_step {s j : Nat} (hj : j < s) :
    2 * (levelLoss s (j + 1) + 1) = levelLoss s j := by
  unfold levelLoss
  have hsub : s - j = (s - (j + 1)) + 1 := by omega
  rw [hsub]
  set k := s - (j + 1)
  have hk : 2 ≤ 2 ^ (k + 1) := by
    have := Nat.two_pow_pos k
    simp [Nat.pow_succ]; omega
  have hpow : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by
    simp [Nat.pow_succ]; ring
  omega

theorem ceilDiv_le_of_lt_mul {x y k : Nat} (hy : 0 < y) (h : x < k * y) :
    ceilDiv x y ≤ k := by
  unfold ceilDiv
  have h1 : x + y - 1 < (k + 1) * y := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have h2 := (Nat.div_lt_iff_lt_mul hy).mpr h1
  omega

theorem le_ceilDiv_mul (x y : Nat) (hy : 0 < y) : x ≤ ceilDiv x y * y := by
  unfold ceilDiv
  have h1 := Nat.div_add_mod (x + y - 1) y
  have h2 := Nat.mod_lt (x + y - 1) hy
  rw [Nat.mul_comm]
  generalize y * ((x + y - 1) / y) = t at h1 ⊢
  omega

theorem proximity_spec {w r f c m bigD l mca : Nat}
    (h : proximity w r f c m bigD = some (l, mca)) :
    c ≤ 2 ^ agreementBits ∧ 0 < f ∧ f < w ∧
      listBound? w r f c = some l ∧ mcaSum w r f c m bigD = some mca := by
  unfold proximity at h
  split_ifs at h with hbad
  rcases hl : listBound? w r f c with _ | l'
  · simp [hl] at h
  rcases hm : mcaSum w r f c m bigD with _ | mca'
  · simp [hl, hm] at h
  simp only [hl, hm, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨by omega, by omega, by omega, rfl, rfl⟩

/-- `pow2Mul s n = 2^s * n` with definitional equations `pow2Mul 0 n = n` and
`pow2Mul (s + 1) n = 2 * pow2Mul s n`, avoiding dependent index casts along domain halvings. -/
def pow2Mul : ℕ → ℕ → ℕ
  | 0, n => n
  | s + 1, n => 2 * pow2Mul s n

theorem pow2Mul_eq (s n : ℕ) : pow2Mul s n = 2 ^ s * n := by
  induction s with
  | zero => simp [pow2Mul]
  | succ s ih => simp [pow2Mul, ih, Nat.pow_succ]; ring

theorem pow2Mul_pos {s n : ℕ} (hn : 0 < n) : 0 < pow2Mul s n := by
  rw [pow2Mul_eq]
  exact Nat.mul_pos (Nat.two_pow_pos s) hn

/-- Total threshold helper for `level w r f c (i + 1)`. -/
def levelThreshold (w r f c i : Nat) : Nat :=
  ceilDiv (c * 2 ^ (w - (i + 1) + r)) (2 ^ agreementBits) - (2 ^ (w - f - (i + 1) + 1) - 2)

/-- Abstract per-step combiner isolating `List.foldl` reasoning from `level` and `levelBound`. -/
def mcaStepGen (lv : Nat → Option (Nat × Nat × Nat))
    (lb : Nat → Nat → Nat → Option Nat) (acc : Option Nat) (i : Nat) : Option Nat :=
  match acc, lv i with
  | some s, some (n, d, a) => (lb n d a).map (s + ·)
  | _, _ => none

/-- Abstract per-level value extracted from `lv` and `lb`. -/
def levelMcaGen (lv : Nat → Option (Nat × Nat × Nat))
    (lb : Nat → Nat → Nat → Option Nat) (i : Nat) : Nat :=
  match lv i with
  | some (n, d, a) => (lb n d a).getD 0
  | none => 0

/-- Total per-level MCA numerator helper for `mcaSum`. -/
def levelMca (w r f c m bigD i : Nat) : Nat :=
  levelMcaGen (fun j => level w r f c (j + 1)) (fun n d a => levelBound n d a m bigD) i

/-- `mcaSum` with its level function and bound abstracted, sharing `mcaSum`'s matcher (so it is
public, like `mcaSum`). When the kernel compares two terms that match on `level w r f c (i + 1)`
and are not identical, it unfolds the matchers and reduces that discriminant, running `level`'s
`Nat` arithmetic with the literal `2 ^ agreementBits` on open terms (over two minutes and 12 GB
for `mcaSum_eq_foldl_mcaStepGen`). Through this definition `mcaSum` unfolds to an identical term,
and `mcaStepGen` is compared with `L` abstract. -/
def mcaSumGen (L : Nat → Option (Nat × Nat × Nat))
    (B : Nat → Nat → Nat → Nat → Nat → Option Nat) (m bigD k : Nat) : Option Nat :=
  (List.range k).foldl (fun acc i => match acc, L (i + 1) with
      | some s, some (n, d, a) => (B n d a m bigD).map (s + ·)
      | _, _ => none) (some 0)

theorem mcaSum_eq_gen (w r f c m bigD : Nat) :
    mcaSum w r f c m bigD = mcaSumGen (level w r f c) levelBound m bigD (w - f) := rfl

theorem mcaSumGen_eq (L : Nat → Option (Nat × Nat × Nat))
    (B : Nat → Nat → Nat → Nat → Nat → Option Nat) (m bigD k : Nat) :
    mcaSumGen L B m bigD k =
      (List.range k).foldl (mcaStepGen (fun j => L (j + 1)) (fun n d a => B n d a m bigD))
        (some 0) := rfl

theorem mcaSum_eq_foldl_mcaStepGen (w r f c m bigD : Nat) :
    mcaSum w r f c m bigD =
      (List.range (w - f)).foldl
        (mcaStepGen (fun j => level w r f c (j + 1))
          (fun n d a => levelBound n d a m bigD)) (some 0) :=
  (mcaSum_eq_gen w r f c m bigD).trans (mcaSumGen_eq (level w r f c) levelBound m bigD (w - f))

theorem level_eq_some_iff {w r f c j n d a : Nat} :
    level w r f c j = some (n, d, a) ↔
      2 ^ (w - f - j + 1) - 2 ≤ ceilDiv (c * 2 ^ (w - j + r)) (2 ^ agreementBits) ∧
      n = 2 ^ (w - j + r) ∧ d = 2 ^ (w - j) ∧
      a = ceilDiv (c * 2 ^ (w - j + r)) (2 ^ agreementBits) - (2 ^ (w - f - j + 1) - 2) := by
  change (if ceilDiv (c * 2 ^ (w - j + r)) (2 ^ agreementBits) < 2 ^ (w - f - j + 1) - 2
      then none
      else some (2 ^ (w - j + r), 2 ^ (w - j),
        ceilDiv (c * 2 ^ (w - j + r)) (2 ^ agreementBits) - (2 ^ (w - f - j + 1) - 2))) =
    some (n, d, a) ↔ _
  generalize ceilDiv (c * 2 ^ (w - j + r)) (2 ^ agreementBits) = a0
  generalize 2 ^ (w - f - j + 1) - 2 = loss
  split_ifs with h
  · constructor
    · intro hnone; cases hnone
    · intro hle; omega
  · rw [Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl, rfl⟩
      exact ⟨by omega, rfl, rfl, rfl⟩
    · rintro ⟨_, rfl, rfl, rfl⟩
      exact ⟨rfl, rfl, rfl⟩

private theorem mcaFold_prefix_gen (lv : Nat → Option (Nat × Nat × Nat))
    (lb : Nat → Nat → Nat → Option Nat) (k : Nat) :
    ∀ (total : Nat),
      (List.range k).foldl (mcaStepGen lv lb) (some 0) = some total →
        total = (∑ i ∈ range k, levelMcaGen lv lb i) ∧
        ∀ i < k, ∃ n d a,
          lv i = some (n, d, a) ∧ lb n d a = some (levelMcaGen lv lb i) := by
  induction k with
  | zero =>
    intro total h
    rw [List.range_zero, List.foldl_nil, Option.some.injEq] at h
    subst h
    exact ⟨by rw [range_zero, sum_empty], fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩
  | succ k ih =>
    intro total h
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at h
    rcases hprev : (List.range k).foldl (mcaStepGen lv lb) (some 0) with _ | sPrev
    · rw [hprev] at h
      unfold mcaStepGen at h
      rcases lv k with _ | ⟨n, d, a⟩ <;> cases h
    · rw [hprev] at h
      obtain ⟨hsumPrev, hlevelsPrev⟩ := ih sPrev hprev
      unfold mcaStepGen at h
      rcases hlev : lv k with _ | ⟨n, d, a⟩
      · rw [hlev] at h; cases h
      · rw [hlev] at h
        dsimp only at h
        rcases hbnd : lb n d a with _ | Nk
        · rw [hbnd] at h; cases h
        · rw [hbnd, Option.map_some, Option.some.injEq] at h
          have hMcaK : levelMcaGen lv lb k = Nk := by
            unfold levelMcaGen
            rw [hlev]
            dsimp only
            rw [hbnd]
            rfl
          refine ⟨?_, ?_⟩
          · rw [sum_range_succ, ← hsumPrev, hMcaK, h]
          · intro i hi
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hik | rfl
            · exact hlevelsPrev i hik
            · exact ⟨n, d, a, hlev, by rw [hMcaK]; exact hbnd⟩

theorem mcaSum_spec {w r f c m bigD mca : Nat} (h : mcaSum w r f c m bigD = some mca) :
    mca = (∑ i ∈ range (w - f), levelMca w r f c m bigD i) ∧
      ∀ i < w - f,
        2 ^ (w - f - (i + 1) + 1) - 2 ≤
          ceilDiv (c * 2 ^ (w - (i + 1) + r)) (2 ^ agreementBits) ∧
        levelBound (2 ^ (w - (i + 1) + r)) (2 ^ (w - (i + 1)))
          (levelThreshold w r f c i) m bigD =
          some (levelMca w r f c m bigD i) := by
  rw [mcaSum_eq_foldl_mcaStepGen] at h
  obtain ⟨hsum, hlevels⟩ :=
    mcaFold_prefix_gen (fun j => level w r f c (j + 1))
      (fun n d a => levelBound n d a m bigD) (w - f) mca h
  refine ⟨hsum, fun i hi => ?_⟩
  obtain ⟨n, d, a, hlev, hbnd⟩ := hlevels i hi
  obtain ⟨hloss, rfl, rfl, rfl⟩ := level_eq_some_iff.mp hlev
  exact ⟨hloss, hbnd⟩

/-! ### Canonical inverse `canonicalFinalCoeffs` for `novelFinalPoly` -/

section CanonicalCoeffs

variable {F : Type*} [Field F] [CharP F 2]

/-- Recursive inverse mapping a polynomial `P : F[X]` to its novel-basis coefficient stream at
depth `m`. Base case `m = 1` reads `P.coeff 0` and `P.coeff 1` directly (using no scale `a`). -/
noncomputable def canonicalNovelFn (a : ℕ → F) : ℕ → ℕ → F[X] → (ℕ → F)
  | _, 0, P => fun i => if i = 0 then P.coeff 0 else 0
  | _, 1, P => fun i => if i = 0 then P.coeff 0 else if i = 1 then P.coeff 1 else 0
  | step, m + 2, P =>
    let pair := evenOddSplit (a step) P
    fun i =>
      if i % 2 = 0 then canonicalNovelFn a (step + 1) (m + 1) pair.1 (i / 2)
      else canonicalNovelFn a (step + 1) (m + 1) pair.2 (i / 2)

/-- Canonical length-`(2^f + 1)` novel-basis coefficient list of `P : F[X]`. -/
noncomputable def canonicalFinalCoeffs (a : ℕ → F) (step f : ℕ) (P : F[X]) : List F :=
  (List.range (2 ^ f + 1)).map (canonicalNovelFn a step (f + 1) P)

theorem canonicalFinalCoeffs_length (a : ℕ → F) (step f : ℕ) (P : F[X]) :
    (canonicalFinalCoeffs a step f P).length = 2 ^ f + 1 := by
  simp [canonicalFinalCoeffs]

private theorem canonicalNovelFn_vanish_of_lt (a : ℕ → F) :
    ∀ (g step : ℕ), (∀ t < g, a (step + t) ≠ 0) →
      ∀ {P : F[X]}, P.natDegree < 2 ^ g →
        ∀ i, 2 ^ g ≤ i → canonicalNovelFn a step (g + 1) P i = 0
  | 0, step, _, P, hP, i, hi => by
    simp only [canonicalNovelFn]
    rcases eq_or_ne i 0 with rfl | hi0
    · simp at hi
    · simp only [hi0, ↓reduceIte]
      rcases eq_or_ne i 1 with rfl | hi1
      · simp only [↓reduceIte]
        exact coeff_eq_zero_of_natDegree_lt (by omega)
      · simp [hi1]
  | g + 1, step, ha, P, hP, i, hi => by
    have ha0 : a step ≠ 0 := by simpa using ha 0 (by omega)
    have ha' : ∀ t < g, a (step + 1 + t) ≠ 0 := fun t ht => by
      have := ha (t + 1) (by omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 t] using this
    set pair := evenOddSplit (a step) P
    have hsplit : liftPoly (a step) pair.1 pair.2 = P := liftPoly_evenOddSplit ha0 P
    have hpair_deg : pair.1.natDegree < 2 ^ g ∧ pair.2.natDegree < 2 ^ g := by
      rw [← hsplit] at hP
      have h2pow : 2 ^ (g + 1) = 2 * 2 ^ g := by simp [Nat.pow_succ]; ring
      unfold liftPoly at hP
      by_cases h2 : pair.2 = 0
      · simp only [h2, zero_comp, mul_zero, add_zero, natDegree_comp,
          subspaceStepPoly_natDegree ha0] at hP
        exact ⟨by omega, by simp [h2]⟩
      · have hComp := comp_subspaceStepPoly_ne_zero ha0 h2
        have hOdd : (X * pair.2.comp (subspaceStepPoly (a step))).natDegree =
            1 + 2 * pair.2.natDegree := by
          have h1 : (X * pair.2.comp (subspaceStepPoly (a step))).natDegree =
              1 + (pair.2.comp (subspaceStepPoly (a step))).natDegree := by
            simpa using natDegree_mul X_ne_zero hComp
          rw [h1, natDegree_comp, subspaceStepPoly_natDegree ha0]; ring
        by_cases h1 : pair.1 = 0
        · simp only [h1, zero_comp, zero_add, hOdd] at hP
          exact ⟨by simp [h1], by omega⟩
        · have hEven : (pair.1.comp (subspaceStepPoly (a step))).natDegree =
              2 * pair.1.natDegree := by
            rw [natDegree_comp, subspaceStepPoly_natDegree ha0]; ring
          have hne : (pair.1.comp (subspaceStepPoly (a step))).natDegree ≠
              (X * pair.2.comp (subspaceStepPoly (a step))).natDegree := by omega
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · rw [natDegree_add_eq_right_of_natDegree_lt hlt] at hP; omega
          · rw [natDegree_add_eq_left_of_natDegree_lt hgt] at hP; omega
    have hdiv : 2 ^ g ≤ i / 2 := by simp [Nat.pow_succ] at hi; omega
    simp only [canonicalNovelFn]
    split_ifs
    · exact canonicalNovelFn_vanish_of_lt a g (step + 1) ha' hpair_deg.1 (i / 2) hdiv
    · exact canonicalNovelFn_vanish_of_lt a g (step + 1) ha' hpair_deg.2 (i / 2) hdiv

private theorem novelListPoly_canonicalNovelFn (a : ℕ → F) :
    ∀ (f step : ℕ), (∀ t < f, a (step + t) ≠ 0) →
      ∀ {P : F[X]}, P.natDegree ≤ 2 ^ f →
        (∀ i, 2 ^ f < i → canonicalNovelFn a step (f + 1) P i = 0) ∧
        novelListPoly a step (f + 1) (canonicalNovelFn a step (f + 1) P) = P
  | 0, step, _, P, hP => by
    refine ⟨?_, ?_⟩
    · intro i hi
      simp only [canonicalNovelFn]
      have h0 : i ≠ 0 := by omega
      have h1 : i ≠ 1 := by omega
      simp [h0, h1]
    · rw [novelListPoly_one_layer]
      simp only [canonicalNovelFn, ↓reduceIte, Nat.one_ne_zero]
      ext k
      rcases k with _ | _ | k
      · simp
      · simp
      · have hlt : P.natDegree < k + 2 := by simp at hP; omega
        simp [coeff_eq_zero_of_natDegree_lt hlt]
  | f + 1, step, ha, P, hP => by
    have ha0 : a step ≠ 0 := by simpa using ha 0 (by omega)
    have ha' : ∀ t < f, a (step + 1 + t) ≠ 0 := fun t ht => by
      have := ha (t + 1) (by omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 t] using this
    set pair := evenOddSplit (a step) P
    have hsplit : liftPoly (a step) pair.1 pair.2 = P := liftPoly_evenOddSplit ha0 P
    have h2pow : 2 ^ (f + 1) = 2 * 2 ^ f := by simp [Nat.pow_succ]; ring
    have hdeg12 : pair.1.natDegree ≤ 2 ^ f ∧ pair.2.natDegree ≤ 2 ^ f - 1 := by
      refine (liftPoly_natDegree_le_iff ha0 (Nat.two_pow_pos f) pair.1 pair.2).mp ?_
      rw [hsplit, ← h2pow]; exact hP
    have hPo_lt : pair.2.natDegree < 2 ^ f := by
      have := Nat.two_pow_pos f; omega
    obtain ⟨hsupp1, heval1⟩ := novelListPoly_canonicalNovelFn a f (step + 1) ha' hdeg12.1
    obtain ⟨_, heval2⟩ := novelListPoly_canonicalNovelFn a f (step + 1) ha' hPo_lt.le
    refine ⟨?_, ?_⟩
    · intro i hi
      simp only [canonicalNovelFn]
      split_ifs with hmod
      · exact hsupp1 (i / 2) (by omega)
      · exact canonicalNovelFn_vanish_of_lt a f (step + 1) ha' hPo_lt (i / 2) (by omega)
    · rw [novelListPoly]
      have heven : (fun i => canonicalNovelFn a step (f + 2) P (2 * i)) =
          canonicalNovelFn a (step + 1) (f + 1) pair.1 := by
        funext i
        simp [canonicalNovelFn, pair]
      have hodd : (fun i => canonicalNovelFn a step (f + 2) P (2 * i + 1)) =
          canonicalNovelFn a (step + 1) (f + 1) pair.2 := by
        funext i
        have hmod : (2 * i + 1) % 2 = 1 := by omega
        have hdiv : (2 * i + 1) / 2 = i := by omega
        simp [canonicalNovelFn, hmod, hdiv, pair]
      rw [heven, hodd, heval1, heval2, hsplit]

/-- `novelFinalPoly` of `canonicalFinalCoeffs` recovers `P` whenever `P.natDegree ≤ 2^f`. -/
theorem novelFinalPoly_canonicalFinalCoeffs (a : ℕ → F) (step f : ℕ)
    (ha : ∀ t < f, a (step + t) ≠ 0) {P : F[X]} (hP : P.natDegree ≤ 2 ^ f) :
    novelFinalPoly a step f (canonicalFinalCoeffs a step f P) = P := by
  obtain ⟨hsupp, heval⟩ := novelListPoly_canonicalNovelFn a f step ha hP
  unfold novelFinalPoly
  have hfn : (fun i => (canonicalFinalCoeffs a step f P).getD i 0) =
      canonicalNovelFn a step (f + 1) P := by
    funext i
    by_cases hi : i < 2 ^ f + 1
    · have hlen : i < (canonicalFinalCoeffs a step f P).length := by
        rwa [canonicalFinalCoeffs_length]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]
      simp [canonicalFinalCoeffs]
    · rw [list_getD_eq_of_le _ 0 (by rw [canonicalFinalCoeffs_length]; omega),
        hsupp i (by omega)]
  rw [hfn, heval]

/-- On lists of exact length `2^f + 1`, `fc` equals `canonicalFinalCoeffs a step f P` (`deg P ≤ 2^f`)
if and only if `novelFinalPoly a step f fc = P`. -/
theorem eq_canonicalFinalCoeffs_iff (a : ℕ → F) (step f : ℕ)
    (ha : ∀ t < f, a (step + t) ≠ 0) {fc : List F} (hlen : fc.length = 2 ^ f + 1)
    {P : F[X]} (hP : P.natDegree ≤ 2 ^ f) :
    fc = canonicalFinalCoeffs a step f P ↔ novelFinalPoly a step f fc = P := by
  constructor
  · rintro rfl
    exact novelFinalPoly_canonicalFinalCoeffs a step f ha hP
  · intro heq
    refine novelFinalPoly_injective_of_length a step f ha hlen
      (canonicalFinalCoeffs_length a step f P) ?_
    rw [heq, novelFinalPoly_canonicalFinalCoeffs a step f ha hP]

end CanonicalCoeffs

/-! ### One-step MCA pullback across `HalvingStep` -/

section PullbackStep

variable {F : Type*} [Field F] [CharP F 2] [DecidableEq F]

/-- **One-step MCA pullback.** Off `Exceptional`, a degree-`≤ d` candidate `P₁` agreeing with the
folded word on `R₁ \ B₁` (`#(R₁ \ B₁) ≥ A`) lifts to a degree-`≤ 2 d` parent polynomial `P₀` folding
to `P₁`, with miss set `#B₀ ≤ 2 (#B₁ + 1)` covering both children of `B₁` and of the at-most-one
MCA loss point. -/
theorem affineFold_pullback_step {n d A : ℕ} (H : HalvingStep F n) (hd : 1 ≤ d)
    (w₀ : Fin (2 * n) → F) (w₁ : Fin n → F) (α β : F)
    (R₁ B₁ : Finset (Fin n)) (P₁ : F[X]) (hP₁ : P₁.natDegree ≤ d)
    (hfold : ∀ j ∈ R₁, w₁ j = foldWord w₀ H.dom₀ H.dom₁ α β j)
    (hagree : ∀ j ∈ R₁ \ B₁, P₁.eval (H.dom₁ j) = w₁ j)
    (hA : A ≤ #(R₁ \ B₁))
    (hnoEx : ¬ Exceptional H.dom₁ (recoverEven w₀ H.dom₀) (recoverOdd w₀) d A α β) :
    ∃ (P₀ : F[X]) (B₀ : Finset (Fin (2 * n))),
      P₀.natDegree ≤ 2 * d ∧
      polyFoldStep H.a α β P₀ = P₁ ∧
      #B₀ ≤ 2 * (#B₁ + 1) ∧
      ∀ i : Fin (2 * n), ⟨i.val / 2, by omega⟩ ∈ R₁ → i ∉ B₀ →
        P₀.eval (H.dom₀ i) = w₀ i := by
  set fe := recoverEven w₀ H.dom₀
  set fo := recoverOdd w₀
  have hsub : R₁ \ B₁ ⊆ affineAgree H.dom₁ fe fo α β P₁ := by
    intro j hj
    have hjR := (mem_sdiff.mp hj).1
    unfold affineAgree
    rw [mem_filter]
    refine ⟨mem_univ j, ?_⟩
    rw [hagree j hj, hfold j hjR, foldWord_eq_affineCombiner]
  have hcardA : A ≤ #(affineAgree H.dom₁ fe fo α β P₁) :=
    hA.trans (card_le_card hsub)
  have hadm : ∃ Fw G : F[X], Admissible H.dom₁ fe fo d 1 α β P₁ Fw G := by
    by_contra hno
    exact hnoEx ⟨P₁, hP₁, hcardA, hno⟩
  obtain ⟨Fw, G, hFw, hG, hP₁_eq, hloss⟩ := hadm
  set Loss := (affineAgree H.dom₁ fe fo α β P₁).filter
    fun j => Fw.eval (H.dom₁ j) ≠ fe j ∨ G.eval (H.dom₁ j) ≠ fo j
  set pairExpand : Fin n → Finset (Fin (2 * n)) :=
    fun j => {⟨2 * j.val, by omega⟩, ⟨2 * j.val + 1, by omega⟩}
  set B₀ : Finset (Fin (2 * n)) := (B₁ ∪ Loss).biUnion pairExpand
  refine ⟨liftPoly H.a Fw G, B₀,
    (liftPoly_natDegree_le_iff H.ha hd Fw G).mpr ⟨hFw, hG⟩,
    by rw [polyFoldStep_liftPoly H.ha α β Fw G]; exact hP₁_eq.symm, ?_, ?_⟩
  · calc #B₀ ≤ ∑ j ∈ B₁ ∪ Loss, #(pairExpand j) := card_biUnion_le
      _ ≤ ∑ _j ∈ B₁ ∪ Loss, 2 := sum_le_sum fun j _ => card_le_two
      _ = #(B₁ ∪ Loss) * 2 := by simp
      _ ≤ (#B₁ + #Loss) * 2 := Nat.mul_le_mul_right 2 (card_union_le B₁ Loss)
      _ ≤ (#B₁ + 1) * 2 := Nat.mul_le_mul_right 2 (Nat.add_le_add_left hloss #B₁)
      _ = 2 * (#B₁ + 1) := Nat.mul_comm _ _
  · intro i hiR hiB₀
    set j : Fin n := ⟨i.val / 2, by omega⟩
    have hj_not : j ∉ B₁ ∪ Loss := by
      intro hjU
      refine hiB₀ (mem_biUnion.mpr ⟨j, hjU, ?_⟩)
      simp only [pairExpand, mem_insert, mem_singleton]
      rcases Nat.mod_two_eq_zero_or_one i.val with h0 | h1
      · left; exact Fin.ext (by show i.val = 2 * (i.val / 2); omega)
      · right; exact Fin.ext (by show i.val = 2 * (i.val / 2) + 1; omega)
    have hjB₁ : j ∉ B₁ := fun h => hj_not (mem_union_left Loss h)
    have hjLoss : j ∉ Loss := fun h => hj_not (mem_union_right B₁ h)
    have hjAgree : j ∈ affineAgree H.dom₁ fe fo α β P₁ :=
      hsub (mem_sdiff.mpr ⟨hiR, hjB₁⟩)
    have hFG : Fw.eval (H.dom₁ j) = fe j ∧ G.eval (H.dom₁ j) = fo j := by
      by_contra hnot
      push Not at hnot
      refine hjLoss (mem_filter.mpr ⟨hjAgree, ?_⟩)
      by_cases h1 : Fw.eval (H.dom₁ j) = fe j
      · exact Or.inr (hnot h1)
      · exact Or.inl h1
    obtain ⟨hEven, hOdd⟩ :=
      (recover_eq_iff_pair_eq w₀ H.dom₀ H.hpair j (Fw.eval (H.dom₁ j)) (G.eval (H.dom₁ j))).mp
        ⟨hFG.1.symm, hFG.2.symm⟩
    rcases Nat.mod_two_eq_zero_or_one i.val with h0 | h1
    · have hi_eq : i = ⟨2 * j.val, by omega⟩ := Fin.ext (by show i.val = 2 * (i.val / 2); omega)
      rw [hi_eq, hEven, liftPoly_eval, ← H.hhalve j]
    · have hi_eq : i = ⟨2 * j.val + 1, by omega⟩ :=
        Fin.ext (by show i.val = 2 * (i.val / 2) + 1; omega)
      rw [hi_eq, hOdd, liftPoly_eval, ← H.dom₁_eq_odd j]

end PullbackStep

/-! ### Multi-round `HalvingTower` and `AdaptiveProver` -/

/-- `s`-round domain-halving tower ending at `nFinal` points (starting at `pow2Mul s nFinal`
points). Indexed uniformly by `s : ℕ` so dependent elimination is purely on `0` vs `s + 1`. -/
inductive HalvingTower (F : Type*) [Field F] (nFinal : ℕ) : ℕ → Type _ where
  | nil (dom : Fin nFinal → F) (hdom : Function.Injective dom) :
      HalvingTower F nFinal 0
  | cons {s : ℕ} (step : HalvingStep F (pow2Mul s nFinal))
      (rest : HalvingTower F nFinal s) :
      HalvingTower F nFinal (s + 1)

namespace HalvingTower

variable {F : Type*} [Field F] {nFinal : ℕ}

def startDom : {s : ℕ} → HalvingTower F nFinal s → (Fin (pow2Mul s nFinal) → F)
  | 0, .nil dom _ => dom
  | _ + 1, .cons step _ => step.dom₀

theorem startDom_injective : {s : ℕ} → (T : HalvingTower F nFinal s) →
    Function.Injective T.startDom
  | 0, .nil _ hdom => hdom
  | _ + 1, .cons step _ => step.hdom₀

def finalDom : {s : ℕ} → HalvingTower F nFinal s → (Fin nFinal → F)
  | 0, .nil dom _ => dom
  | _ + 1, .cons _ rest => rest.finalDom

/-- Each step's halved domain `step.dom₁` equals the next level's `startDom`. -/
def Consistent : {s : ℕ} → HalvingTower F nFinal s → Prop
  | 0, .nil _ _ => True
  | _ + 1, .cons step rest => step.dom₁ = rest.startDom ∧ rest.Consistent

/-- Iterated `s`-round polynomial fold `P ↦ P_s` along fold challenges `coins : Fin s → F × F`. -/
noncomputable def polyFold [CharP F 2] :
    {s : ℕ} → HalvingTower F nFinal s → (Fin s → F × F) → F[X] → F[X]
  | 0, .nil _ _, _, P => P
  | _ + 1, .cons step rest, coins, P =>
    rest.polyFold (coins ∘ Fin.succ)
      (polyFoldStep step.a (coins 0).1 (coins 0).2 P)

theorem natDegree_polyFold_le [CharP F 2] {dFinal : ℕ} (hd : 1 ≤ dFinal) :
    ∀ {s : ℕ} (T : HalvingTower F nFinal s) (coins : Fin s → F × F) {P : F[X]},
      P.natDegree ≤ pow2Mul s dFinal → (T.polyFold coins P).natDegree ≤ dFinal
  | 0, .nil _ _, _, _, hP => hP
  | _ + 1, .cons step rest, coins, _, hP => by
    refine natDegree_polyFold_le hd rest (coins ∘ Fin.succ) ?_
    exact natDegree_polyFoldStep_le step.ha (pow2Mul_pos (by omega)) (coins 0).1 (coins 0).2 hP

end HalvingTower

/-- Construct a concrete `s`-round `Consistent` `HalvingTower` from any `𝔽_2`-independent
normalized coset basis `v : Fin (s + (dF + 1)) → F` (`v 0 = 1`) and shift `c₀ : F`. -/
noncomputable def cosetHalvingTower {F : Type*} [Field F] [CharP F 2] :
    ∀ (s dF : ℕ) (c₀ : F) (v : Fin (s + (dF + 1)) → F),
      F2Independent v → v 0 = 1 →
      { T : HalvingTower F (2 ^ (dF + 1)) s //
          T.Consistent ∧
          T.startDom = fun i => cosetDomain c₀ v ⟨i.val,
            calc i.val < pow2Mul s (2 ^ (dF + 1)) := i.isLt
              _ = 2 ^ s * 2 ^ (dF + 1) := pow2Mul_eq _ _
              _ = 2 ^ (s + (dF + 1)) := (Nat.pow_add 2 s (dF + 1)).symm⟩ }
  | 0, dF, c₀, v, hv, _ => by
    let v0 : Fin (dF + 1) → F := fun k => v ⟨k.val, by omega⟩
    have hv0_eq : ∀ idx : Fin (2 ^ (dF + 1)),
        f2Sum v0 idx = f2Sum v ⟨idx.val, by simp⟩ := by
      intro idx
      unfold f2Sum
      refine Finset.sum_bij (fun (k : Fin (dF + 1)) _ => (⟨k.val, by omega⟩ : Fin (0 + (dF + 1))))
        (fun _ _ => mem_univ _) (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
        (fun k' _ => ⟨⟨k'.val, by omega⟩, mem_univ _, Fin.ext rfl⟩)
        (fun _ _ => rfl)
    have hv0_ind : F2Independent v0 := fun i j hij => by
      rw [hv0_eq i, hv0_eq j] at hij
      exact Fin.ext (Fin.mk.inj (hv hij))
    refine ⟨.nil (cosetDomain c₀ v0) (cosetDomain_injective c₀ hv0_ind), trivial, ?_⟩
    funext i
    show cosetDomain c₀ v0 i = cosetDomain c₀ v ⟨i.val, _⟩
    simp only [cosetDomain, add_right_inj]
    exact hv0_eq i
  | s + 1, dF, c₀, v, hv, hv0 => by
    have hlen : s + 1 + (dF + 1) = (s + dF) + 2 := by omega
    let vCast : Fin ((s + dF) + 2) → F := fun k => v ⟨k.val, by omega⟩
    have hvCast : F2Independent vCast := by
      intro i j hij
      have hf : ∀ idx : Fin (2 ^ ((s + dF) + 2)),
          f2Sum vCast idx = f2Sum v ⟨idx.val, by rw [hlen]; exact idx.isLt⟩ := by
        intro idx
        unfold f2Sum
        refine Finset.sum_bij (fun (k : Fin ((s + dF) + 2)) _ => (⟨k.val, by omega⟩ : Fin (s + 1 + (dF + 1))))
          (fun _ _ => mem_univ _) (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
          (fun k' _ => ⟨⟨k'.val, by omega⟩, mem_univ _, Fin.ext rfl⟩)
          (fun _ _ => rfl)
      rw [hf i, hf j] at hij
      exact Fin.ext (Fin.mk.inj (hv hij))
    have hvCast0 : vCast 0 = 1 := by simpa [vCast] using hv0
    let stepRaw := cosetHalvingStep c₀ vCast hvCast hvCast0
    obtain ⟨hv₁, hv₁0⟩ := cosetBasis_advance hvCast hvCast0
    let a := (vCast 1) ^ 2 + vCast 1
    let c₁ := subspaceStep a c₀
    let v₁ : Fin (s + (dF + 1)) → F := fun k =>
      subspaceStep a (vCast ⟨k.val + 1, by omega⟩)
    have hv₁' : F2Independent v₁ := by
      intro i j hij
      have hf : ∀ idx : Fin (2 ^ (s + (dF + 1))),
          f2Sum v₁ idx =
            f2Sum (fun k : Fin ((s + dF) + 1) => subspaceStep a (vCast k.succ))
              ⟨idx.val, by
                have e : s + (dF + 1) = (s + dF) + 1 := by omega
                rw [← e]; exact idx.isLt⟩ := by
        intro idx
        unfold f2Sum
        refine Finset.sum_bij (fun (k : Fin (s + (dF + 1))) _ => (⟨k.val, by omega⟩ : Fin ((s + dF) + 1)))
          (fun _ _ => mem_univ _) (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
          (fun k' _ => ⟨⟨k'.val, by omega⟩, mem_univ _, Fin.ext rfl⟩)
          (fun _ _ => rfl)
      rw [hf i, hf j] at hij
      exact Fin.ext (Fin.mk.inj (hv₁ hij))
    have hv₁0' : v₁ 0 = 1 := by simpa [v₁] using hv₁0
    obtain ⟨rest, hrestC, hrestDom⟩ := cosetHalvingTower s dF c₁ v₁ hv₁' hv₁0'
    have hN : pow2Mul s (2 ^ (dF + 1)) = 2 ^ ((s + dF) + 1) := by
      rw [pow2Mul_eq, ← Nat.pow_add]
      exact congrArg (2 ^ ·) (by omega)
    let step : HalvingStep F (pow2Mul s (2 ^ (dF + 1))) :=
      { dom₀ := fun i => stepRaw.dom₀ ⟨i.val, by omega⟩
        dom₁ := fun j => stepRaw.dom₁ ⟨j.val, by omega⟩
        a := stepRaw.a
        ha := stepRaw.ha
        hdom₀ := fun i₁ i₂ h => Fin.ext (Fin.mk.inj (stepRaw.hdom₀ h))
        hpair := fun j => stepRaw.hpair ⟨j.val, by omega⟩
        hhalve := fun j => stepRaw.hhalve ⟨j.val, by omega⟩ }
    refine ⟨.cons step rest, ⟨?_, hrestC⟩, ?_⟩
    · funext j
      rw [hrestDom]
      show cosetDomain c₁ (fun k : Fin ((s + dF) + 1) => subspaceStep a (vCast k.succ))
          ⟨j.val, by omega⟩ =
        cosetDomain c₁ v₁ ⟨j.val, _⟩
      simp only [cosetDomain, add_right_inj]
      unfold f2Sum
      refine Finset.sum_bij (fun (k : Fin ((s + dF) + 1)) _ => (⟨k.val, by omega⟩ : Fin (s + (dF + 1))))
        (fun _ _ => mem_univ _) (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
        (fun k' _ => ⟨⟨k'.val, by omega⟩, mem_univ _, Fin.ext rfl⟩)
        (fun _ _ => rfl)
    · funext i
      show cosetDomain c₀ vCast ⟨i.val, _⟩ = cosetDomain c₀ v ⟨i.val, _⟩
      simp only [cosetDomain, add_right_inj]
      unfold f2Sum
      refine Finset.sum_bij (fun (k : Fin ((s + dF) + 2)) _ => (⟨k.val, by omega⟩ : Fin (s + 1 + (dF + 1))))
        (fun _ _ => mem_univ _) (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
        (fun k' _ => ⟨⟨k'.val, by omega⟩, mem_univ _, Fin.ext rfl⟩)
        (fun _ _ => rfl)

/-- Adaptive prover tree for `s` fold rounds ending at `nFinal` points: at each fold round, `w₀` is
already fixed before the fold challenge pair `c₀ : F × F` is drawn, then `next c₀` adaptively
selects the continuation transcript, finishing with a sent coefficient list `fc : List F`. -/
inductive AdaptiveProver (F : Type*) (nFinal : ℕ) : ℕ → Type _ where
  | final (fc : List F) : AdaptiveProver F nFinal 0
  | round {s : ℕ} (w₀ : Fin (pow2Mul (s + 1) nFinal) → F)
      (next : F × F → AdaptiveProver F nFinal s) :
      AdaptiveProver F nFinal (s + 1)

namespace AdaptiveProver

section Ops

variable {F : Type*} [Field F] {nFinal : ℕ}

/-- Sent final coefficient list for fold challenge sequence `coins`. -/
def finalCoeffs : {s : ℕ} → AdaptiveProver F nFinal s → (Fin s → F × F) → List F
  | 0, .final fc, _ => fc
  | _ + 1, .round _ next, coins => (next (coins 0)).finalCoeffs (coins ∘ Fin.succ)

/-- Current level's oracle word (`w₀` at any fold round — independent of future coins! — and the
final codeword decoded by `novelFinalPoly` on `T.finalDom` at the bottom). -/
noncomputable def currentWord (aFinal : ℕ → F) (f : ℕ) :
    {s : ℕ} → HalvingTower F nFinal s → AdaptiveProver F nFinal s →
      (Fin s → F × F) → (Fin (pow2Mul s nFinal) → F)
  | 0, .nil dom _, .final fc, _ => fun j => (novelFinalPoly aFinal 0 f fc).eval (dom j)
  | _ + 1, .cons _ _, .round w₀ _, _ => w₀

/-- Committed stage-`0` word for positive fold count (`s + 1` rounds), completely independent of
fold challenges `coins`. -/
def committedWord {s : ℕ} : AdaptiveProver F nFinal (s + 1) → (Fin (pow2Mul (s + 1) nFinal) → F)
  | .round w₀ _ => w₀

theorem currentWord_eq_committedWord (aFinal : ℕ → F) (f : ℕ) {s : ℕ}
    (T : HalvingTower F nFinal (s + 1)) (tr : AdaptiveProver F nFinal (s + 1))
    (coins : Fin (s + 1) → F × F) :
    tr.currentWord aFinal f T coins = tr.committedWord := by
  cases T with | cons _ _ =>
  cases tr with | round _ _ =>
  rfl

/-- Local verifier consistency along the binary trajectory starting at level-`0` position `i`. -/
def posPasses (aFinal : ℕ → F) (f : ℕ) :
    {s : ℕ} → HalvingTower F nFinal s → AdaptiveProver F nFinal s →
      (Fin s → F × F) → Fin (pow2Mul s nFinal) → Prop
  | 0, .nil _ _, .final _, _, _ => True
  | _ + 1, .cons step rest, .round w₀ next, coins, i =>
    let j : Fin (pow2Mul _ nFinal) := ⟨i.val / 2, by
      have hi := i.isLt
      change i.val < 2 * pow2Mul _ nFinal at hi
      omega⟩
    foldWord w₀ step.dom₀ step.dom₁ (coins 0).1 (coins 0).2 j =
        (next (coins 0)).currentWord aFinal f rest (coins ∘ Fin.succ) j ∧
      (next (coins 0)).posPasses aFinal f rest (coins ∘ Fin.succ) j

/-- Whether `coins` hits an `[CWYZ26]` `Exceptional` challenge pair at some round of `tr`. -/
def IsBadFold [DecidableEq F] :
    {s : ℕ} → HalvingTower F nFinal s → AdaptiveProver F nFinal s →
      (dFinal : ℕ) → (ℕ → ℕ) → (Fin s → F × F) → Prop
  | 0, .nil _ _, .final _, _, _, _ => False
  | s' + 1, .cons step rest, .round w₀ next, dFinal, A_at, coins =>
    Exceptional step.dom₁ (recoverEven w₀ step.dom₀) (recoverOdd w₀)
        (pow2Mul s' dFinal) (A_at 0) (coins 0).1 (coins 0).2 ∨
      (next (coins 0)).IsBadFold rest dFinal (fun t => A_at (t + 1)) (coins ∘ Fin.succ)

/-- Honest prover for any polynomial `P` of degree `≤ pow2Mul s (2^f)` on `T`. -/
noncomputable def honestProver [CharP F 2] (aFinal : ℕ → F) (f : ℕ) :
    {s : ℕ} → HalvingTower F nFinal s → F[X] → AdaptiveProver F nFinal s
  | 0, .nil _ _, P => .final (canonicalFinalCoeffs aFinal 0 f P)
  | _ + 1, .cons step rest, P =>
    .round (fun i => P.eval (step.dom₀ i)) fun c₀ =>
      honestProver aFinal f rest (polyFoldStep step.a c₀.1 c₀.2 P)

end Ops

end AdaptiveProver

/-! ### Multi-round backward extraction and adaptive exceptional challenge counting -/

section TowerProofs

/-- Project a set of positions on `2 n` points to their parent indices on `n` points. -/
def projPairSet {n : ℕ} (R : Finset (Fin (2 * n))) : Finset (Fin n) :=
  R.image fun i => ⟨i.val / 2, by omega⟩

theorem card_le_two_mul_card_projPairSet {n : ℕ} (R : Finset (Fin (2 * n))) :
    #R ≤ 2 * #(projPairSet R) := by
  let pairOf (j : Fin n) : Finset (Fin (2 * n)) :=
    insert ⟨2 * j.val, by omega⟩ {⟨2 * j.val + 1, by omega⟩}
  have hsub : R ⊆ (projPairSet R).biUnion pairOf := by
    intro i hi
    refine mem_biUnion.mpr ⟨⟨i.val / 2, by omega⟩, mem_image_of_mem _ hi, ?_⟩
    rw [mem_insert, mem_singleton]
    rcases Nat.mod_two_eq_zero_or_one i.val with h0 | h1
    · left; exact Fin.ext (by show i.val = 2 * (i.val / 2); omega)
    · right; exact Fin.ext (by show i.val = 2 * (i.val / 2) + 1; omega)
  have hpair_le : ∀ j ∈ projPairSet R, #(pairOf j) ≤ 2 := fun _ _ =>
    (card_insert_le _ _).trans (by rw [card_singleton])
  calc #R ≤ #((projPairSet R).biUnion pairOf) := card_le_card hsub
    _ ≤ ∑ j ∈ projPairSet R, #(pairOf j) := card_biUnion_le
    _ ≤ ∑ _j ∈ projPairSet R, 2 := sum_le_sum hpair_le
    _ = 2 * #(projPairSet R) := by rw [sum_const, smul_eq_mul, Nat.mul_comm]

open Classical

/-- **Multi-round backward extraction (`s` levels, `1` lost point per level).**
Off `tr.IsBadFold`, if a set `R` of passing level-`0` positions has enough density at each projected
depth `k + 1` (`k < s`) to cover threshold `A_at k` plus accumulated loss `2^(s - k) - 2`, and the
sent final list has canonical length `2^f + 1` (`5ec899a3`), then there is a polynomial `P₀` of
degree `≤ 2^(s + f)` whose `s`-fold polynomial is `novelFinalPoly` of `finalCoeffs` and which misses
`tr.currentWord` on at most `2^(s + 1) - 2` positions of `R`. -/
theorem tower_backward_extract {F : Type*} [Field F] [CharP F 2] [DecidableEq F]
    {nFinal : ℕ} (aFinal : ℕ → F) (f : ℕ) (haFinal : ∀ t < f, aFinal t ≠ 0) :
    ∀ (s : ℕ) (T : HalvingTower F nFinal s), T.Consistent →
      ∀ (tr : AdaptiveProver F nFinal s) (A_at : ℕ → ℕ) (coins : Fin s → F × F)
        (R : Finset (Fin (pow2Mul s nFinal))),
        (tr.finalCoeffs coins).length = 2 ^ f + 1 →
        (∀ i ∈ R, tr.posPasses aFinal f T coins i) →
        (∀ k < s, ∀ m : ℕ, #R ≤ 2 ^ (k + 1) * m → A_at k + (2 ^ (s - k) - 2) ≤ m) →
        ¬ tr.IsBadFold T (2 ^ f) A_at coins →
        ∃ (P₀ : F[X]) (B₀ : Finset (Fin (pow2Mul s nFinal))),
          P₀.natDegree ≤ pow2Mul s (2 ^ f) ∧
          T.polyFold coins P₀ = novelFinalPoly aFinal 0 f (tr.finalCoeffs coins) ∧
          #B₀ ≤ 2 ^ (s + 1) - 2 ∧
          ∀ i ∈ R \ B₀, P₀.eval (T.startDom i) = tr.currentWord aFinal f T coins i := by
  intro s
  induction s with
  | zero =>
    intro T _ tr _ coins R hlen _ _ _
    cases T with | nil dom hdom =>
    cases tr with | final fc =>
    change fc.length = 2 ^ f + 1 at hlen
    refine ⟨novelFinalPoly aFinal 0 f fc, ∅,
      novelFinalPoly_natDegree_le aFinal 0 f (by simpa using haFinal) hlen,
      rfl, by simp, fun _ _ => rfl⟩
  | succ s' ih =>
    intro T hTC tr A_at coins R hlen hpass hthresh hgood
    cases T with | cons step rest =>
    cases tr with | round w₀ next =>
    obtain ⟨hmatch, hrestC⟩ := hTC
    have hnoEx : ¬ Exceptional step.dom₁ (recoverEven w₀ step.dom₀) (recoverOdd w₀)
        (pow2Mul s' (2 ^ f)) (A_at 0) (coins 0).1 (coins 0).2 :=
      fun h => hgood (Or.inl h)
    have hgoodRest : ¬ (next (coins 0)).IsBadFold rest (2 ^ f) (fun t => A_at (t + 1))
        (coins ∘ Fin.succ) :=
      fun h => hgood (Or.inr h)
    set R₁ : Finset (Fin (pow2Mul s' nFinal)) := projPairSet R
    have hR₁_card : #R ≤ 2 * #R₁ := card_le_two_mul_card_projPairSet R
    have hR₁_fold : ∀ j ∈ R₁,
        (next (coins 0)).currentWord aFinal f rest (coins ∘ Fin.succ) j =
          foldWord w₀ step.dom₀ step.dom₁ (coins 0).1 (coins 0).2 j := by
      intro j hj
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
      exact (hpass i hi).1.symm
    have hR₁_pass : ∀ j ∈ R₁, (next (coins 0)).posPasses aFinal f rest (coins ∘ Fin.succ) j := by
      intro j hj
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
      exact (hpass i hi).2
    have hthreshRest : ∀ k < s', ∀ m : ℕ, #R₁ ≤ 2 ^ (k + 1) * m →
        A_at (k + 1) + (2 ^ (s' - k) - 2) ≤ m := by
      intro k hk m hm
      have hmul : #R ≤ 2 ^ (k + 2) * m := by
        calc #R ≤ 2 * #R₁ := hR₁_card
          _ ≤ 2 * (2 ^ (k + 1) * m) := Nat.mul_le_mul_left 2 hm
          _ = 2 ^ (k + 2) * m := by simp [Nat.pow_succ]; ring
      have h0 := hthresh (k + 1) (by omega) m hmul
      have hsub : s' + 1 - (k + 1) = s' - k := by omega
      rwa [hsub] at h0
    have hlenRest : ((next (coins 0)).finalCoeffs (coins ∘ Fin.succ)).length = 2 ^ f + 1 := hlen
    obtain ⟨P₁, B₁, hP₁_deg, hP₁_fold, hB₁_card, hP₁_agree⟩ :=
      ih rest hrestC (next (coins 0)) (fun t => A_at (t + 1))
        (coins ∘ Fin.succ) R₁ hlenRest hR₁_pass hthreshRest hgoodRest
    have hA0_le : A_at 0 ≤ #(R₁ \ B₁) := by
      have hm := hthresh 0 (by omega) #R₁ (by simpa using hR₁_card)
      have hsdiff : #R₁ - #B₁ ≤ #(R₁ \ B₁) := le_card_sdiff B₁ R₁
      have hsub : s' + 1 - 0 = s' + 1 := by omega
      rw [hsub] at hm
      omega
    have hP₁_agree' : ∀ j ∈ R₁ \ B₁, P₁.eval (step.dom₁ j) =
        (next (coins 0)).currentWord aFinal f rest (coins ∘ Fin.succ) j := by
      intro j hj
      rw [hmatch]
      exact hP₁_agree j hj
    obtain ⟨P₀, B₀, hP₀_deg, hP₀_step, hB₀_card, hP₀_agree⟩ :=
      affineFold_pullback_step step (pow2Mul_pos (Nat.two_pow_pos f))
        w₀ ((next (coins 0)).currentWord aFinal f rest (coins ∘ Fin.succ))
        (coins 0).1 (coins 0).2 R₁ B₁ P₁ hP₁_deg hR₁_fold hP₁_agree' hA0_le hnoEx
    refine ⟨P₀, B₀, hP₀_deg, ?_, ?_, ?_⟩
    · show rest.polyFold (coins ∘ Fin.succ)
          (polyFoldStep step.a (coins 0).1 (coins 0).2 P₀) =
        novelFinalPoly aFinal 0 f ((next (coins 0)).finalCoeffs (coins ∘ Fin.succ))
      rw [hP₀_step, hP₁_fold]
    · calc #B₀ ≤ 2 * (#B₁ + 1) := hB₀_card
        _ ≤ 2 * ((2 ^ (s' + 1) - 2) + 1) :=
            Nat.mul_le_mul_left 2 (Nat.add_le_add_right hB₁_card 1)
        _ = 2 ^ (s' + 1 + 1) - 2 := by
            have := Nat.two_pow_pos s'
            rw [Nat.pow_succ 2 (s' + 1), Nat.pow_succ 2 s']
            omega
    · intro i hi
      obtain ⟨hiR, hiB₀⟩ := mem_sdiff.mp hi
      exact hP₀_agree i (mem_image_of_mem _ hiR) hiB₀

/-- **Adaptive multi-round exceptional challenge bound.** Summing `cwyz26_thm4_10` across all `s`
rounds of an adaptive prover `tr` yields
`#(badFoldSet tr) * 2^640 ≤ (∑_{k < s} N_k) * (2^640)^s`. -/
theorem card_isBadFold_le_sum {F : Type} [Field F] [CharP F 2] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F = 2 ^ logField) (nFinal dFinal m bigD : ℕ) :
    ∀ (s : ℕ) (T : HalvingTower F nFinal s) (tr : AdaptiveProver F nFinal s)
      (A_at N_at : ℕ → ℕ),
      (∀ k < s,
        levelBound (pow2Mul (s - 1 - k) nFinal) (pow2Mul (s - 1 - k) dFinal)
          (A_at k) m bigD = some (N_at k)) →
      #(univ.filter fun coins : Fin s → F × F => tr.IsBadFold T dFinal A_at coins) *
          (2 ^ logField) ^ 2 ≤
        (∑ k ∈ range s, N_at k) * ((2 ^ logField) ^ 2) ^ s := by
  intro s
  induction s with
  | zero =>
    intro T tr A_at _ _
    cases T with | nil dom hdom =>
    cases tr with | final fc =>
    have hempty : (univ.filter fun coins : Fin 0 → F × F =>
        (AdaptiveProver.final fc).IsBadFold (.nil dom hdom) dFinal A_at coins) = ∅ := by
      ext x; simp [AdaptiveProver.IsBadFold]
    rw [hempty, card_empty, Nat.zero_mul]
    exact Nat.zero_le _
  | succ s' ih =>
    intro T tr A_at N_at hbnd
    cases T with | cons step rest =>
    cases tr with | round w₀ next =>
    have hcardPair : Fintype.card (F × F) = (2 ^ logField) ^ 2 := by
      rw [Fintype.card_prod, hq, sq]
    have hcardTail : Fintype.card (Fin s' → F × F) = ((2 ^ logField) ^ 2) ^ s' := by
      rw [Fintype.card_fun, hcardPair, Fintype.card_fin]
    have hbnd0 : levelBound (Fintype.card (Fin (pow2Mul s' nFinal))) (pow2Mul s' dFinal)
        (A_at 0) m bigD = some (N_at 0) := by
      rw [Fintype.card_fin]
      simpa using hbnd 0 (by omega)
    set Ex₀ : Finset (F × F) :=
      univ.filter fun p : F × F =>
        Exceptional step.dom₁ (recoverEven w₀ step.dom₀) (recoverOdd w₀)
          (pow2Mul s' dFinal) (A_at 0) p.1 p.2
    have hEx₀ : #Ex₀ ≤ N_at 0 :=
      cwyz26_thm4_10 F hq (Fin (pow2Mul s' nFinal)) step.dom₁ step.dom₁_injective
        (pow2Mul s' dFinal) (A_at 0) m bigD (N_at 0) hbnd0 _ _
    set TailBad : (F × F) → Finset (Fin s' → F × F) := fun c₀ =>
      univ.filter fun tail : Fin s' → F × F =>
        (next c₀).IsBadFold rest dFinal (fun t => A_at (t + 1)) tail
    have hTail : ∀ c₀ : F × F,
        #(TailBad c₀) * (2 ^ logField) ^ 2 ≤
          (∑ k ∈ range s', N_at (k + 1)) * ((2 ^ logField) ^ 2) ^ s' := by
      intro c₀
      refine ih rest (next c₀) (fun t => A_at (t + 1)) (fun t => N_at (t + 1)) fun k hk => ?_
      have h1 := hbnd (k + 1) (by omega)
      have hsub : s' + 1 - 1 - (k + 1) = s' - 1 - k := by omega
      rwa [hsub] at h1
    let splitEmb : (Fin (s' + 1) → F × F) ↪ (F × F) × (Fin s' → F × F) :=
      ⟨fun coins => (coins 0, coins ∘ Fin.succ), fun f₁ f₂ h => by
        obtain ⟨h0, hsucc⟩ := Prod.mk.inj h
        funext idx
        refine Fin.cases h0 (fun j => congrFun hsucc j) idx⟩
    set Bad : Finset (Fin (s' + 1) → F × F) :=
      univ.filter fun coins : Fin (s' + 1) → F × F =>
        (AdaptiveProver.round w₀ next).IsBadFold (.cons step rest) dFinal A_at coins
    have hsub : Bad.map splitEmb ⊆
        (Ex₀ ×ˢ (univ : Finset (Fin s' → F × F))) ∪
          (univ : Finset (F × F)).biUnion (fun c₀ => ({c₀} : Finset (F × F)) ×ˢ TailBad c₀) := by
      intro p hp
      obtain ⟨coins, hcoins, rfl⟩ := mem_map.mp hp
      rcases (mem_filter.mp hcoins).2 with h1 | h2
      · exact mem_union_left _ (mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, h1⟩, mem_univ _⟩)
      · refine mem_union_right _ (mem_biUnion.mpr ⟨coins 0, mem_univ _, ?_⟩)
        exact mem_product.mpr ⟨mem_singleton_self _, mem_filter.mpr ⟨mem_univ _, h2⟩⟩
    have hcard1 : #(Ex₀ ×ˢ (univ : Finset (Fin s' → F × F))) * (2 ^ logField) ^ 2 ≤
        N_at 0 * ((2 ^ logField) ^ 2) ^ (s' + 1) := by
      rw [card_product, card_univ, hcardTail, pow_succ ((2 ^ logField) ^ 2) s']
      generalize (2 ^ logField) ^ 2 = Q2
      calc (#Ex₀ * Q2 ^ s') * Q2
          = #Ex₀ * (Q2 ^ s' * Q2) := by ring
        _ ≤ N_at 0 * (Q2 ^ s' * Q2) := Nat.mul_le_mul_right _ hEx₀
    have hcard2 : #((univ : Finset (F × F)).biUnion
          (fun c₀ => ({c₀} : Finset (F × F)) ×ˢ TailBad c₀)) * (2 ^ logField) ^ 2 ≤
        (∑ k ∈ range s', N_at (k + 1)) * ((2 ^ logField) ^ 2) ^ (s' + 1) := by
      calc #((univ : Finset (F × F)).biUnion
            (fun c₀ => ({c₀} : Finset (F × F)) ×ˢ TailBad c₀)) * (2 ^ logField) ^ 2
          ≤ (∑ c₀ : F × F, #(TailBad c₀)) * (2 ^ logField) ^ 2 := by
              refine Nat.mul_le_mul_right _ (card_biUnion_le.trans ?_)
              refine sum_le_sum fun c₀ _ => ?_
              rw [card_product, card_singleton, one_mul]
        _ = ∑ c₀ : F × F, (#(TailBad c₀) * (2 ^ logField) ^ 2) := sum_mul _ _ _
        _ ≤ ∑ _c₀ : F × F, ((∑ k ∈ range s', N_at (k + 1)) * ((2 ^ logField) ^ 2) ^ s') :=
              sum_le_sum fun c₀ _ => hTail c₀
        _ = Fintype.card (F × F) *
              ((∑ k ∈ range s', N_at (k + 1)) * ((2 ^ logField) ^ 2) ^ s') := by
              rw [sum_const, card_univ, smul_eq_mul]
        _ = (∑ k ∈ range s', N_at (k + 1)) * ((2 ^ logField) ^ 2) ^ (s' + 1) := by
              rw [hcardPair, pow_succ]
              generalize (2 ^ logField) ^ 2 = Q2
              ring
    have hsumRange : N_at 0 + (∑ k ∈ range s', N_at (k + 1)) =
        ∑ k ∈ range (s' + 1), N_at k := by
      rw [sum_range_succ', add_comm]
    calc #Bad * (2 ^ logField) ^ 2
        = #(Bad.map splitEmb) * (2 ^ logField) ^ 2 := by rw [card_map]
      _ ≤ (#(Ex₀ ×ˢ (univ : Finset (Fin s' → F × F))) +
            #((univ : Finset (F × F)).biUnion
              (fun c₀ => ({c₀} : Finset (F × F)) ×ˢ TailBad c₀))) * (2 ^ logField) ^ 2 :=
            Nat.mul_le_mul_right _ ((card_le_card hsub).trans (card_union_le _ _))
      _ = #(Ex₀ ×ˢ (univ : Finset (Fin s' → F × F))) * (2 ^ logField) ^ 2 +
            #((univ : Finset (F × F)).biUnion
              (fun c₀ => ({c₀} : Finset (F × F)) ×ˢ TailBad c₀)) * (2 ^ logField) ^ 2 :=
            Nat.add_mul _ _ _
      _ ≤ N_at 0 * ((2 ^ logField) ^ 2) ^ (s' + 1) +
            (∑ k ∈ range s', N_at (k + 1)) * ((2 ^ logField) ^ 2) ^ (s' + 1) :=
            Nat.add_le_add hcard1 hcard2
      _ = (N_at 0 + ∑ k ∈ range s', N_at (k + 1)) * ((2 ^ logField) ^ 2) ^ (s' + 1) :=
            (Nat.add_mul _ _ _).symm
      _ = (∑ k ∈ range (s' + 1), N_at k) * ((2 ^ logField) ^ 2) ^ (s' + 1) := by
            rw [hsumRange]

end TowerProofs

/-! ### Stage-`0` fibers, Johnson list, and multi-round BaseFold query-phase soundness -/

section BaseFoldQuerySoundness

open Classical

variable {F : Type} [Field F] [CharP F 2] [Fintype F] [DecidableEq F]

/-- Stage-`0` fiber `qFib` of width `2^k₀` passes when every one of its `2^k₀` symbols follows a
locally consistent fold trajectory down to `finalCoeffs`. -/
def fiberPasses (aFinal : ℕ → F) (f k₀ numFibers : ℕ)
    {nFinal s : ℕ} (hn₀ : numFibers * 2 ^ k₀ = pow2Mul s nFinal)
    (T : HalvingTower F nFinal s) (tr : AdaptiveProver F nFinal s)
    (coins : Fin s → F × F) (qFib : Fin numFibers) : Prop :=
  ∀ u : Fin (2 ^ k₀),
    tr.posPasses aFinal f T coins ⟨qFib.val * 2 ^ k₀ + u.val, by
      calc qFib.val * 2 ^ k₀ + u.val
          < qFib.val * 2 ^ k₀ + 2 ^ k₀ := Nat.add_lt_add_left u.isLt _
        _ = (qFib.val + 1) * 2 ^ k₀ := by ring
        _ ≤ numFibers * 2 ^ k₀ := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt qFib.isLt)
        _ = pow2Mul s nFinal := hn₀⟩

/-- The stage-`0` Johnson list `L ⊆ F[X]`: all polynomials of degree at most `2^w` agreeing with
the committed word `w₀` on at least `A_0 = listAgree w r f c` domain points. Fixed before any
verifier coins are drawn! -/
noncomputable def stage0JohnsonList {n₀ : ℕ} (dom₀ : Fin n₀ → F) (w₀ : Fin n₀ → F)
    (w r f c : ℕ) : Finset F[X] :=
  ((univ : Finset (Fin (2 ^ w + 1) → F)).image
    (fun coeffFn => ∑ k : Fin (2 ^ w + 1), C (coeffFn k) * X ^ k.val)).filter
    fun P => P.natDegree ≤ 2 ^ w ∧ listAgree w r f c ≤ #(agreeSet dom₀ w₀ P)

omit [CharP F 2] in
theorem mem_stage0JohnsonList_iff {n₀ : ℕ} (dom₀ : Fin n₀ → F) (w₀ : Fin n₀ → F)
    (w r f c : ℕ) (P : F[X]) :
    P ∈ stage0JohnsonList dom₀ w₀ w r f c ↔
      P.natDegree ≤ 2 ^ w ∧ listAgree w r f c ≤ #(agreeSet dom₀ w₀ P) := by
  unfold stage0JohnsonList
  rw [mem_filter]
  refine ⟨fun h => h.2, fun ⟨hdeg, hagree⟩ =>
    ⟨mem_image.mpr ⟨fun k => P.coeff k.val, mem_univ _, ?_⟩, hdeg, hagree⟩⟩
  ext m
  have hsum_coeff : ∀ (s : Finset (Fin (2 ^ w + 1))),
      (∑ k ∈ s, C (P.coeff k.val) * X ^ k.val).coeff m =
        ∑ k ∈ s, (C (P.coeff k.val) * X ^ k.val).coeff m := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s has ih => rw [sum_insert has, coeff_add, ih, sum_insert has]
  rw [hsum_coeff]
  by_cases hm : m < 2 ^ w + 1
  · rw [Finset.sum_eq_single ⟨m, hm⟩]
    · simp [coeff_C_mul, coeff_X_pow]
    · intro b _ hbm
      have hne : m ≠ b.val := fun h => hbm (Fin.ext h.symm)
      simp [coeff_C_mul, coeff_X_pow, hne]
    · intro h; exact False.elim (h (mem_univ _))
  · rw [Finset.sum_eq_zero]
    · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
    · intro b _
      have hne : m ≠ b.val := by have := b.isLt; omega
      simp [coeff_C_mul, coeff_X_pow, hne]

omit [CharP F 2] in
theorem card_stage0JohnsonList_le {n₀ w r f c l : ℕ} (hl : listBound? w r f c = some l)
    (hn₀ : n₀ = 2 ^ (w + r)) {dom₀ : Fin n₀ → F} (hdom₀ : Function.Injective dom₀)
    (w₀ : Fin n₀ → F) :
    #(stage0JohnsonList dom₀ w₀ w r f c) ≤ l := by
  refine card_le_listBound hl (by rw [Fintype.card_fin, hn₀]) hdom₀ w₀ _
    (fun P hP => ((mem_stage0JohnsonList_iff dom₀ w₀ w r f c P).mp hP).1)
    (fun P hP => ((mem_stage0JohnsonList_iff dom₀ w₀ w r f c P).mp hP).2)

/-- Number of ordered `q`-tuples `qs : Fin q → Fin numFibers` landing inside `G ⊆ Fin numFibers`
is `#G ^ q`. -/
theorem card_tuples_in_set_eq {numFibers q : ℕ} (G : Finset (Fin numFibers)) :
    #(univ.filter fun qs : Fin q → Fin numFibers => ∀ t : Fin q, qs t ∈ G) = #G ^ q := by
  let emb : (Fin q → {x // x ∈ G}) ↪ (Fin q → Fin numFibers) :=
    ⟨fun f t => (f t).1, fun f₁ f₂ h => funext fun t => Subtype.ext (congrFun h t)⟩
  have heq : (univ.filter fun qs : Fin q → Fin numFibers => ∀ t : Fin q, qs t ∈ G) =
      (univ : Finset (Fin q → {x // x ∈ G})).map emb := by
    ext qs
    simp only [mem_filter, mem_univ, true_and, mem_map]
    constructor
    · intro h
      exact ⟨fun t => ⟨qs t, h t⟩, rfl⟩
    · rintro ⟨f, rfl⟩ t
      exact (f t).2
  rw [heq, card_map, card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]

/-- **Headline Theorem: Multi-Round List-Decoding BaseFold Query-Phase Soundness.**
Over any characteristic-2 field `F` of size `2^320`, whenever `proximity w r f c m bigD = some (l, mca)`
(`s1 + 1 = w - f`), for any `Consistent` `HalvingTower F nFinal (s1 + 1)` (`nFinal = 2^(f + r)`),
any stage-`0` fiber width `2^k₀` (`numFibers * 2^k₀ = n₀ = 2^(w + r)`), and any adaptive prover `tr`:

1. **Johnson list bound:** `#L ≤ l` for `L = stage0JohnsonList T.startDom tr.committedWord w r f c`.
2. **Exceptional fold bound:** `#BadFold * 2^640 ≤ mca * (2^640)^(s1 + 1)`.
3. **Off-exceptional soundness dichotomy (under canonical final length `2^f + 1`, `5ec899a3`):**
   for every `coins ∉ BadFold` with `(tr.finalCoeffs coins).length = 2^f + 1`, either
   - `tr.finalCoeffs coins` equals `canonicalFinalCoeffs aFinal 0 f (T.polyFold coins P₀)` for some
     stage-`0` list member `P₀ ∈ L`, OR
   - the passing stage-`0` fiber set `G₀` satisfies `#G₀ * 2^20 ≤ c * numFibers` and
     `#G₀ * 2^k₀ ≤ listAgree w r f c + (2^(w - f + 1) - 2)`, so for every query count `q` the
     accepted i.i.d. query tuples `qs : Fin q → Fin numFibers` satisfy BOTH:
     * `#Accepted(coins) * (2^20)^q ≤ c^q * numFibers^q` (`Pr ≤ (c / 2^20)^q`), AND
     * `#Accepted(coins) * n₀^q ≤ (listAgree w r f c + (2^(w - f + 1) - 2))^q * numFibers^q`
       (`Pr ≤ ((A_0 + (2^(s+1) - 2)) / |D_0|)^q`). -/
theorem basefold_list_query_soundness (hq : Fintype.card F = 2 ^ logField)
    {w r f c m bigD l mca : ℕ} (hprox : proximity w r f c m bigD = some (l, mca))
    (aFinal : ℕ → F) (haFinal : ∀ t < f, aFinal t ≠ 0)
    {s1 nFinal k₀ numFibers : ℕ} (hs : s1 + 1 = w - f) (hFinal : nFinal = 2 ^ (f + r))
    (hnFib : numFibers * 2 ^ k₀ = pow2Mul (s1 + 1) nFinal)
    (T : HalvingTower F nFinal (s1 + 1)) (hTC : T.Consistent)
    (tr : AdaptiveProver F nFinal (s1 + 1)) :
    let L := stage0JohnsonList T.startDom tr.committedWord w r f c
    let BadFold := univ.filter fun coins : Fin (s1 + 1) → F × F =>
      tr.IsBadFold T (2 ^ f) (levelThreshold w r f c) coins
    #L ≤ l ∧
    #BadFold * 2 ^ 640 ≤ mca * (2 ^ 640) ^ (s1 + 1) ∧
    ∀ (coins : Fin (s1 + 1) → F × F),
      coins ∉ BadFold →
      (tr.finalCoeffs coins).length = 2 ^ f + 1 →
      (∃ P₀ ∈ L,
        tr.finalCoeffs coins = canonicalFinalCoeffs aFinal 0 f (T.polyFold coins P₀)) ∨
      (let G₀ := univ.filter (fiberPasses aFinal f k₀ numFibers hnFib T tr coins)
       #G₀ * 2 ^ agreementBits ≤ c * numFibers ∧
       #G₀ * 2 ^ k₀ ≤ listAgree w r f c + (2 ^ (w - f + 1) - 2) ∧
       ∀ q : ℕ,
         let Acc := univ.filter fun qs : Fin q → Fin numFibers =>
           ∀ t : Fin q, fiberPasses aFinal f k₀ numFibers hnFib T tr coins (qs t)
         #Acc * (2 ^ agreementBits) ^ q ≤ c ^ q * numFibers ^ q ∧
         #Acc * (pow2Mul (s1 + 1) nFinal) ^ q ≤
           (listAgree w r f c + (2 ^ (w - f + 1) - 2)) ^ q * numFibers ^ q) := by
  obtain ⟨hc_le, hf_pos, hfw, hlist, hmca⟩ := proximity_spec hprox
  obtain ⟨hmca_eq, hlevels⟩ := mcaSum_spec hmca
  set n₀ := pow2Mul (s1 + 1) nFinal
  have hn₀ : n₀ = 2 ^ (w + r) := by
    dsimp [n₀]
    rw [hFinal, pow2Mul_eq, ← Nat.pow_add]
    congr 1; omega
  intro L BadFold
  have hL_card : #L ≤ l :=
    card_stage0JohnsonList_le hlist hn₀ T.startDom_injective tr.committedWord
  have hBad_card : #BadFold * 2 ^ 640 ≤ mca * (2 ^ 640) ^ (s1 + 1) := by
    have h640 : (2 ^ logField) ^ 2 = 2 ^ 640 := by decide +kernel
    rw [← h640, hmca_eq, ← hs]
    refine card_isBadFold_le_sum hq nFinal (2 ^ f) m bigD (s1 + 1) T tr
      (levelThreshold w r f c) (levelMca w r f c m bigD) fun k hk => ?_
    have hk' : k < w - f := by omega
    have h1 : pow2Mul (s1 + 1 - 1 - k) nFinal = 2 ^ (w - (k + 1) + r) := by
      rw [hFinal, pow2Mul_eq, ← Nat.pow_add]
      congr 1; omega
    have h2 : pow2Mul (s1 + 1 - 1 - k) (2 ^ f) = 2 ^ (w - (k + 1)) := by
      rw [pow2Mul_eq, ← Nat.pow_add]
      congr 1; omega
    rw [h1, h2]
    exact (hlevels k hk').2
  refine ⟨hL_card, hBad_card, fun coins hnotBad hlen => ?_⟩
  set G₀ := univ.filter (fiberPasses aFinal f k₀ numFibers hnFib T tr coins)
  by_cases hcap : #G₀ * 2 ^ agreementBits ≤ c * numFibers
  · right
    have hloss_le_a0 : 2 ^ (w - f + 1) - 2 ≤ ceilDiv (c * 2 ^ (w + r)) (2 ^ agreementBits) := by
      by_contra hlt
      have hlt' : ceilDiv (c * 2 ^ (w + r)) (2 ^ agreementBits) < 2 ^ (w - f + 1) - 2 :=
        Nat.lt_of_not_le hlt
      have hnone : listBound? w r f c = none := by
        unfold listBound?
        exact ite_eq_left_iff.mpr fun h => False.elim (h hlt')
      rw [hnone] at hlist
      cases hlist
    have ha0_eq : listAgree w r f c + (2 ^ (w - f + 1) - 2) =
        ceilDiv (c * n₀) (2 ^ agreementBits) := by
      rw [hn₀]
      unfold listAgree
      omega
    have hG_raw : #G₀ * 2 ^ k₀ ≤ listAgree w r f c + (2 ^ (w - f + 1) - 2) := by
      rw [ha0_eq]
      have hmul1 : (#G₀ * 2 ^ k₀) * 2 ^ agreementBits ≤ c * n₀ := by
        calc (#G₀ * 2 ^ k₀) * 2 ^ agreementBits
            = (#G₀ * 2 ^ agreementBits) * 2 ^ k₀ := by ring
          _ ≤ (c * numFibers) * 2 ^ k₀ := Nat.mul_le_mul_right _ hcap
          _ = c * n₀ := by rw [Nat.mul_assoc, hnFib]
      have hmul2 : c * n₀ ≤ ceilDiv (c * n₀) (2 ^ agreementBits) * 2 ^ agreementBits :=
        le_ceilDiv_mul (c * n₀) (2 ^ agreementBits) (Nat.two_pow_pos _)
      exact Nat.le_of_mul_le_mul_right (hmul1.trans hmul2) (Nat.two_pow_pos _)
    refine ⟨hcap, hG_raw, fun q => ?_⟩
    intro Acc
    have hAcc_eq : #Acc = #G₀ ^ q := by
      have heq : Acc = univ.filter (fun qs : Fin q → Fin numFibers => ∀ t : Fin q, qs t ∈ G₀) := by
        ext qs; simp [Acc, G₀]
      rw [heq, card_tuples_in_set_eq]
    rw [hAcc_eq]
    refine ⟨?_, ?_⟩
    · calc #G₀ ^ q * (2 ^ agreementBits) ^ q
          = (#G₀ * 2 ^ agreementBits) ^ q := (Nat.mul_pow _ _ _).symm
        _ ≤ (c * numFibers) ^ q := Nat.pow_le_pow_left hcap q
        _ = c ^ q * numFibers ^ q := Nat.mul_pow _ _ _
    · calc #G₀ ^ q * n₀ ^ q
          = #G₀ ^ q * (numFibers * 2 ^ k₀) ^ q := by rw [← hnFib]
        _ = (#G₀ * 2 ^ k₀) ^ q * numFibers ^ q := by rw [Nat.mul_pow, ← Nat.mul_pow]; ring
        _ ≤ (listAgree w r f c + (2 ^ (w - f + 1) - 2)) ^ q * numFibers ^ q :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hG_raw q)
  · left
    push Not at hcap
    let blockEmb (qFib : Fin numFibers) : Fin (2 ^ k₀) → Fin n₀ :=
      fun u => ⟨qFib.val * 2 ^ k₀ + u.val, by
        calc qFib.val * 2 ^ k₀ + u.val
            < qFib.val * 2 ^ k₀ + 2 ^ k₀ := Nat.add_lt_add_left u.isLt _
          _ = (qFib.val + 1) * 2 ^ k₀ := by ring
          _ ≤ numFibers * 2 ^ k₀ := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt qFib.isLt)
          _ = n₀ := hnFib⟩
    set R₀ : Finset (Fin n₀) := G₀.biUnion fun qFib => univ.image (blockEmb qFib)
    have hR₀_card : #R₀ = #G₀ * 2 ^ k₀ := by
      rw [card_biUnion]
      · have hblock : ∀ qFib ∈ G₀, #(univ.image (blockEmb qFib)) = 2 ^ k₀ := by
          intro qFib _
          rw [card_image_of_injective]
          · simp
          · intro u₁ u₂ hu
            have hv := congrArg Fin.val hu
            dsimp [blockEmb] at hv
            exact Fin.ext (by omega)
        rw [sum_congr rfl hblock]
        simp
      · intro q₁ _ q₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro idx h1 h2
        obtain ⟨u₁, _, rfl⟩ := mem_image.mp h1
        obtain ⟨u₂, _, hu₂⟩ := mem_image.mp h2
        have hv := congrArg Fin.val hu₂
        dsimp [blockEmb] at hv
        have hpos : 0 < 2 ^ k₀ := Nat.two_pow_pos k₀
        have hdiv1 : (q₁.val * 2 ^ k₀ + u₁.val) / 2 ^ k₀ = q₁.val := by
          rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt u₁.isLt, add_zero]
        have hdiv2 : (q₂.val * 2 ^ k₀ + u₂.val) / 2 ^ k₀ = q₂.val := by
          rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt u₂.isLt, add_zero]
        have hqeq : q₁.val = q₂.val := by rw [← hdiv1, ← hdiv2, hv]
        exact hne (Fin.ext hqeq)
    have hR₀_gt : c * n₀ < #R₀ * 2 ^ agreementBits := by
      rw [hR₀_card, ← hnFib]
      calc c * (numFibers * 2 ^ k₀) = (c * numFibers) * 2 ^ k₀ := by ring
        _ < (#G₀ * 2 ^ agreementBits) * 2 ^ k₀ :=
            Nat.mul_lt_mul_of_pos_right hcap (Nat.two_pow_pos k₀)
        _ = (#G₀ * 2 ^ k₀) * 2 ^ agreementBits := by ring
    have hR₀_pass : ∀ i ∈ R₀, tr.posPasses aFinal f T coins i := by
      intro i hi
      obtain ⟨qFib, hqFib, hiB⟩ := mem_biUnion.mp hi
      obtain ⟨u, _, rfl⟩ := mem_image.mp hiB
      exact (mem_filter.mp hqFib).2 u
    have hthresh : ∀ k < s1 + 1, ∀ m' : ℕ, #R₀ ≤ 2 ^ (k + 1) * m' →
        levelThreshold w r f c k + (2 ^ (s1 + 1 - k) - 2) ≤ m' := by
      intro k hk m' hm'
      have hgt_k : c * 2 ^ (w - (k + 1) + r) < m' * 2 ^ agreementBits := by
        have hmul : 2 ^ (k + 1) * (c * 2 ^ (w - (k + 1) + r)) <
            2 ^ (k + 1) * (m' * 2 ^ agreementBits) := by
          have he1 : 2 ^ (k + 1) * (c * 2 ^ (w - (k + 1) + r)) = c * n₀ := by
            rw [hn₀]
            calc 2 ^ (k + 1) * (c * 2 ^ (w - (k + 1) + r))
                = c * (2 ^ (k + 1) * 2 ^ (w - (k + 1) + r)) := by ring
              _ = c * 2 ^ (w + r) := by rw [← Nat.pow_add]; congr 2; omega
          have he2 : 2 ^ (k + 1) * (m' * 2 ^ agreementBits) =
              (2 ^ (k + 1) * m') * 2 ^ agreementBits := by ring
          rw [he1, he2]
          exact hR₀_gt.trans_le (Nat.mul_le_mul_right _ hm')
        exact Nat.lt_of_mul_lt_mul_left hmul
      have hceil_le : ceilDiv (c * 2 ^ (w - (k + 1) + r)) (2 ^ agreementBits) ≤ m' :=
        ceilDiv_le_of_lt_mul (Nat.two_pow_pos _) hgt_k
      have hloss_k := (hlevels k (by omega)).1
      unfold levelThreshold
      have hsub : w - f - (k + 1) + 1 = s1 + 1 - k := by omega
      rw [hsub] at hloss_k ⊢
      omega
    have hnoBad : ¬ tr.IsBadFold T (2 ^ f) (levelThreshold w r f c) coins := by
      intro hb
      exact hnotBad (mem_filter.mpr ⟨mem_univ _, hb⟩)
    obtain ⟨P₀, B₀, hP₀_deg, hP₀_fold, hB₀_card, hP₀_agree⟩ :=
      tower_backward_extract aFinal f haFinal (s1 + 1) T hTC tr
        (levelThreshold w r f c) coins R₀ hlen hR₀_pass hthresh hnoBad
    have hP₀_deg' : P₀.natDegree ≤ 2 ^ w := by
      rw [pow2Mul_eq, ← Nat.pow_add] at hP₀_deg
      have hw : s1 + 1 + f = w := by omega
      rwa [hw] at hP₀_deg
    have hP₀_listAgree : listAgree w r f c ≤ #(agreeSet T.startDom tr.committedWord P₀) := by
      have hceil0 : ceilDiv (c * 2 ^ (w + r)) (2 ^ agreementBits) ≤ #R₀ := by
        rw [← hn₀]
        exact ceilDiv_le_of_lt_mul (Nat.two_pow_pos _) hR₀_gt
      have hsub : R₀ \ B₀ ⊆ agreeSet T.startDom tr.committedWord P₀ := by
        intro i hi
        unfold agreeSet
        rw [mem_filter]
        refine ⟨mem_univ _, ?_⟩
        rw [hP₀_agree i hi, tr.currentWord_eq_committedWord aFinal f T coins]
      have hsdiff : #R₀ - #B₀ ≤ #(R₀ \ B₀) := le_card_sdiff B₀ R₀
      have hcard := hsdiff.trans (card_le_card hsub)
      unfold listAgree
      have hsub2 : w - f + 1 = s1 + 1 + 1 := by omega
      rw [hsub2]
      omega
    have hP₀_mem : P₀ ∈ L :=
      (mem_stage0JohnsonList_iff T.startDom tr.committedWord w r f c P₀).mpr
        ⟨hP₀_deg', hP₀_listAgree⟩
    have hfold_deg : (T.polyFold coins P₀).natDegree ≤ 2 ^ f := by
      refine T.natDegree_polyFold_le (Nat.two_pow_pos f) coins ?_
      rw [pow2Mul_eq, ← Nat.pow_add]
      have hw : s1 + 1 + f = w := by omega
      rwa [hw]
    refine ⟨P₀, hP₀_mem, ?_⟩
    exact (eq_canonicalFinalCoeffs_iff aFinal 0 f (by simpa using haFinal) hlen hfold_deg).mpr
      hP₀_fold.symm

/-- **Joint Challenge-and-Query Off-List Error Bound.**
Over `(Fin (s1 + 1) → F × F) × (Fin q → Fin numFibers)`, the number of transcripts `(coins, qs)`
with canonical final length `2^f + 1` where every queried fiber passes AND `tr.finalCoeffs coins`
is not the canonical `s`-fold encoding of any stage-`0` list member `P₀ ∈ L` is bounded both by
`mca / 2^640 + (c / 2^20)^q` and by `mca / 2^640 + ((A_0 + (2^(s+1) - 2)) / |D_0|)^q` (cleared of
denominators). -/
theorem basefold_joint_query_error (hq : Fintype.card F = 2 ^ logField)
    {w r f c m bigD l mca : ℕ} (hprox : proximity w r f c m bigD = some (l, mca))
    (aFinal : ℕ → F) (haFinal : ∀ t < f, aFinal t ≠ 0)
    {s1 nFinal k₀ numFibers : ℕ} (hs : s1 + 1 = w - f) (hFinal : nFinal = 2 ^ (f + r))
    (hnFib : numFibers * 2 ^ k₀ = pow2Mul (s1 + 1) nFinal)
    (T : HalvingTower F nFinal (s1 + 1)) (hTC : T.Consistent)
    (tr : AdaptiveProver F nFinal (s1 + 1)) (q : ℕ) :
    let L := stage0JohnsonList T.startDom tr.committedWord w r f c
    let CheatAccept := univ.filter fun p : (Fin (s1 + 1) → F × F) × (Fin q → Fin numFibers) =>
      (tr.finalCoeffs p.1).length = 2 ^ f + 1 ∧
      (∀ P₀ ∈ L, tr.finalCoeffs p.1 ≠ canonicalFinalCoeffs aFinal 0 f (T.polyFold p.1 P₀)) ∧
      (∀ t : Fin q, fiberPasses aFinal f k₀ numFibers hnFib T tr p.1 (p.2 t))
    let totalSpace := (2 ^ 640) ^ (s1 + 1) * numFibers ^ q
    #CheatAccept * (2 ^ 640 * (2 ^ agreementBits) ^ q) ≤
        totalSpace * (mca * (2 ^ agreementBits) ^ q + c ^ q * 2 ^ 640) ∧
      #CheatAccept * (2 ^ 640 * (pow2Mul (s1 + 1) nFinal) ^ q) ≤
        totalSpace *
          (mca * (pow2Mul (s1 + 1) nFinal) ^ q +
            (listAgree w r f c + (2 ^ (w - f + 1) - 2)) ^ q * 2 ^ 640) := by
  obtain ⟨_, hBad, hdich⟩ :=
    basefold_list_query_soundness hq hprox aFinal haFinal hs hFinal hnFib T hTC tr
  intro L CheatAccept totalSpace
  set BadFold := univ.filter fun coins : Fin (s1 + 1) → F × F =>
    tr.IsBadFold T (2 ^ f) (levelThreshold w r f c) coins
  set GoodFold := (univ : Finset (Fin (s1 + 1) → F × F)) \ BadFold
  set AccOf : (Fin (s1 + 1) → F × F) → Finset (Fin q → Fin numFibers) := fun coins =>
    univ.filter fun qs : Fin q → Fin numFibers =>
      ∀ t : Fin q, fiberPasses aFinal f k₀ numFibers hnFib T tr coins (qs t)
  have hcardCoins : Fintype.card (Fin (s1 + 1) → F × F) = (2 ^ 640) ^ (s1 + 1) := by
    rw [Fintype.card_fun, Fintype.card_prod, hq, Fintype.card_fin]
    have h640 : 2 ^ logField * 2 ^ logField = 2 ^ 640 := by decide +kernel
    rw [h640]
  have hcardQs : Fintype.card (Fin q → Fin numFibers) = numFibers ^ q := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hsub : CheatAccept ⊆
      (BadFold ×ˢ (univ : Finset (Fin q → Fin numFibers))) ∪
        GoodFold.biUnion (fun coins =>
          if (tr.finalCoeffs coins).length = 2 ^ f + 1 ∧
             ∀ P₀ ∈ L, tr.finalCoeffs coins ≠ canonicalFinalCoeffs aFinal 0 f (T.polyFold coins P₀)
          then ({coins} : Finset _) ×ˢ AccOf coins
          else ∅) := by
    intro p hp
    obtain ⟨hlen, hnotL, hpass⟩ := (mem_filter.mp hp).2
    by_cases hb : p.1 ∈ BadFold
    · exact mem_union_left _ (mem_product.mpr ⟨hb, mem_univ _⟩)
    · refine mem_union_right _ (mem_biUnion.mpr ⟨p.1, mem_sdiff.mpr ⟨mem_univ _, hb⟩, ?_⟩)
      have hcond : (tr.finalCoeffs p.1).length = 2 ^ f + 1 ∧
          ∀ P₀ ∈ L, tr.finalCoeffs p.1 ≠ canonicalFinalCoeffs aFinal 0 f (T.polyFold p.1 P₀) :=
        ⟨hlen, hnotL⟩
      have hite : (if (tr.finalCoeffs p.1).length = 2 ^ f + 1 ∧
          ∀ P₀ ∈ L, tr.finalCoeffs p.1 ≠ canonicalFinalCoeffs aFinal 0 f (T.polyFold p.1 P₀)
          then ({p.1} : Finset _) ×ˢ AccOf p.1 else ∅) = ({p.1} : Finset _) ×ˢ AccOf p.1 :=
        ite_eq_left_iff.mpr fun h => False.elim (h hcond)
      rw [hite]
      exact mem_product.mpr ⟨mem_singleton_self _, mem_filter.mpr ⟨mem_univ _, hpass⟩⟩
  have hslice : ∀ coins ∈ GoodFold,
      ∀ (num den : ℕ),
        (∀ hlen : (tr.finalCoeffs coins).length = 2 ^ f + 1,
         (∀ P₀ ∈ L, tr.finalCoeffs coins ≠ canonicalFinalCoeffs aFinal 0 f (T.polyFold coins P₀)) →
         #(AccOf coins) * den ≤ num * numFibers ^ q) →
        #(if (tr.finalCoeffs coins).length = 2 ^ f + 1 ∧
             ∀ P₀ ∈ L, tr.finalCoeffs coins ≠ canonicalFinalCoeffs aFinal 0 f (T.polyFold coins P₀)
          then ({coins} : Finset _) ×ˢ AccOf coins else ∅) * den ≤ num * numFibers ^ q := by
    intro coins _ num den hbound
    split_ifs with hc
    · rw [card_product, card_singleton, one_mul]
      exact hbound hc.1 hc.2
    · rw [card_empty, Nat.zero_mul]; exact Nat.zero_le _
  have hGood_le : #GoodFold ≤ (2 ^ 640) ^ (s1 + 1) := by
    calc #GoodFold ≤ #(univ : Finset (Fin (s1 + 1) → F × F)) := card_le_card sdiff_subset
      _ = (2 ^ 640) ^ (s1 + 1) := by rw [card_univ, hcardCoins]
  have hmain : ∀ (num den : ℕ),
      (∀ coins ∈ GoodFold, (tr.finalCoeffs coins).length = 2 ^ f + 1 →
        (∀ P₀ ∈ L, tr.finalCoeffs coins ≠ canonicalFinalCoeffs aFinal 0 f (T.polyFold coins P₀)) →
        #(AccOf coins) * den ≤ num * numFibers ^ q) →
      #CheatAccept * (2 ^ 640 * den) ≤
        totalSpace * (mca * den + num * 2 ^ 640) := by
    intro num den hper
    set S₂ := GoodFold.biUnion (fun coins =>
      if (tr.finalCoeffs coins).length = 2 ^ f + 1 ∧
         ∀ P₀ ∈ L, tr.finalCoeffs coins ≠ canonicalFinalCoeffs aFinal 0 f (T.polyFold coins P₀)
      then ({coins} : Finset _) ×ˢ AccOf coins else ∅)
    have hS₁ : #(BadFold ×ˢ (univ : Finset (Fin q → Fin numFibers))) * (2 ^ 640 * den) ≤
        totalSpace * (mca * den) := by
      rw [card_product, card_univ, hcardQs]
      dsimp only [totalSpace]
      generalize (2 : ℕ) ^ 640 = Q2 at hBad ⊢
      calc (#BadFold * numFibers ^ q) * (Q2 * den)
          = (#BadFold * Q2) * (numFibers ^ q * den) := by ring
        _ ≤ (mca * Q2 ^ (s1 + 1)) * (numFibers ^ q * den) :=
            Nat.mul_le_mul_right _ hBad
        _ = (Q2 ^ (s1 + 1) * numFibers ^ q) * (mca * den) := by ring
    have hS₂ : #S₂ * den ≤ totalSpace * num := by
      calc #S₂ * den
          ≤ (∑ coins ∈ GoodFold,
              #(if (tr.finalCoeffs coins).length = 2 ^ f + 1 ∧
                   ∀ P₀ ∈ L, tr.finalCoeffs coins ≠
                     canonicalFinalCoeffs aFinal 0 f (T.polyFold coins P₀)
                then ({coins} : Finset _) ×ˢ AccOf coins else ∅)) * den :=
              Nat.mul_le_mul_right _ card_biUnion_le
        _ = ∑ coins ∈ GoodFold,
              (#(if (tr.finalCoeffs coins).length = 2 ^ f + 1 ∧
                    ∀ P₀ ∈ L, tr.finalCoeffs coins ≠
                      canonicalFinalCoeffs aFinal 0 f (T.polyFold coins P₀)
                 then ({coins} : Finset _) ×ˢ AccOf coins else ∅) * den) := sum_mul _ _ _
        _ ≤ ∑ _coins ∈ GoodFold, (num * numFibers ^ q) :=
              sum_le_sum fun coins hcoins => hslice coins hcoins num den (hper coins hcoins)
        _ = #GoodFold * (num * numFibers ^ q) := by rw [sum_const, smul_eq_mul]
        _ ≤ (2 ^ 640) ^ (s1 + 1) * (num * numFibers ^ q) :=
              Nat.mul_le_mul_right _ hGood_le
        _ = totalSpace * num := by
              dsimp only [totalSpace]
              generalize (2 : ℕ) ^ 640 = Q2
              ring
    have hS₂' : #S₂ * (2 ^ 640 * den) ≤ totalSpace * (num * 2 ^ 640) := by
      calc #S₂ * (2 ^ 640 * den)
          = (#S₂ * den) * 2 ^ 640 := by rw [Nat.mul_comm (2 ^ 640) den, ← Nat.mul_assoc]
        _ ≤ (totalSpace * num) * 2 ^ 640 := Nat.mul_le_mul_right _ hS₂
        _ = totalSpace * (num * 2 ^ 640) := Nat.mul_assoc _ _ _
    calc #CheatAccept * (2 ^ 640 * den)
        ≤ (#(BadFold ×ˢ (univ : Finset (Fin q → Fin numFibers))) + #S₂) * (2 ^ 640 * den) :=
            Nat.mul_le_mul_right _ ((card_le_card hsub).trans (card_union_le _ _))
      _ = #(BadFold ×ˢ (univ : Finset (Fin q → Fin numFibers))) * (2 ^ 640 * den) +
            #S₂ * (2 ^ 640 * den) := Nat.add_mul _ _ _
      _ ≤ totalSpace * (mca * den) + totalSpace * (num * 2 ^ 640) :=
            Nat.add_le_add hS₁ hS₂'
      _ = totalSpace * (mca * den + num * 2 ^ 640) := (Nat.mul_add _ _ _).symm
  refine ⟨hmain (c ^ q) ((2 ^ agreementBits) ^ q) ?_,
    hmain ((listAgree w r f c + (2 ^ (w - f + 1) - 2)) ^ q) ((pow2Mul (s1 + 1) nFinal) ^ q) ?_⟩
  · intro coins hcoins hlen hnotL
    rcases hdich coins (mem_sdiff.mp hcoins).2 hlen with ⟨P₀, hP₀, heq⟩ | ⟨_, _, hqBnd⟩
    · exact False.elim (hnotL P₀ hP₀ heq)
    · exact (hqBnd q).1
  · intro coins hcoins hlen hnotL
    rcases hdich coins (mem_sdiff.mp hcoins).2 hlen with ⟨P₀, hP₀, heq⟩ | ⟨_, _, hqBnd⟩
    · exact False.elim (hnotL P₀ hP₀ heq)
    · exact (hqBnd q).2

end BaseFoldQuerySoundness

/-! ### Honest satisfiability, teeth, and concrete shipped-parameter theorems (`row13`, `row24`) -/

section InstancesAndTeeth

open Classical

/-- **Honest prover satisfiability (`honestProver_passes`).** On any `Consistent` `HalvingTower`,
for any polynomial `P` of degree `≤ pow2Mul s (2^f)`, `honestProver` outputs a final list of exact
length `2^f + 1` equal to `canonicalFinalCoeffs` of `T.polyFold coins P` and passes every local fold
check at every position and for every challenge sequence `coins`! -/
theorem honestProver_passes {F : Type*} [Field F] [CharP F 2] {nFinal : ℕ}
    (aFinal : ℕ → F) (f : ℕ) (haFinal : ∀ t < f, aFinal t ≠ 0) :
    ∀ (s : ℕ) (T : HalvingTower F nFinal s), T.Consistent →
      ∀ {P : F[X]}, P.natDegree ≤ pow2Mul s (2 ^ f) →
        ∀ (coins : Fin s → F × F),
          ((AdaptiveProver.honestProver aFinal f T P).finalCoeffs coins).length = 2 ^ f + 1 ∧
          (AdaptiveProver.honestProver aFinal f T P).finalCoeffs coins =
            canonicalFinalCoeffs aFinal 0 f (T.polyFold coins P) ∧
          (∀ j : Fin (pow2Mul s nFinal),
            (AdaptiveProver.honestProver aFinal f T P).currentWord aFinal f T coins j =
              P.eval (T.startDom j)) ∧
          (∀ i : Fin (pow2Mul s nFinal),
            (AdaptiveProver.honestProver aFinal f T P).posPasses aFinal f T coins i) := by
  intro s
  induction s with
  | zero =>
    intro T _ P hP coins
    cases T with | nil dom hdom =>
    refine ⟨canonicalFinalCoeffs_length aFinal 0 f P, rfl, ?_, fun _ => trivial⟩
    intro j
    show (novelFinalPoly aFinal 0 f (canonicalFinalCoeffs aFinal 0 f P)).eval (dom j) =
      P.eval (dom j)
    rw [novelFinalPoly_canonicalFinalCoeffs aFinal 0 f (by simpa using haFinal) hP]
  | succ s' ih =>
    intro T hTC P hP coins
    cases T with | cons step rest =>
    obtain ⟨hmatch, hrestC⟩ := hTC
    have hP1 : (polyFoldStep step.a (coins 0).1 (coins 0).2 P).natDegree ≤ pow2Mul s' (2 ^ f) :=
      natDegree_polyFoldStep_le step.ha (pow2Mul_pos (Nat.two_pow_pos f))
        (coins 0).1 (coins 0).2 hP
    obtain ⟨hlen, hfc, hcur, hpass⟩ := ih rest hrestC hP1 (coins ∘ Fin.succ)
    refine ⟨hlen, hfc, fun _ => rfl, fun i => ?_⟩
    have hi_lt : i.val < 2 * pow2Mul s' nFinal := i.isLt
    set j : Fin (pow2Mul s' nFinal) := ⟨i.val / 2, by omega⟩
    refine ⟨?_, hpass j⟩
    rw [hcur j, ← hmatch]
    unfold foldWord
    dsimp only
    rw [step.hpair j, step.hhalve j]
    exact foldPair_eval_eq_polyFoldStep_eval step.ha P (step.dom₀ ⟨2 * j.val, by omega⟩)
      (coins 0).1 (coins 0).2

theorem polyFoldStep_zero {F : Type*} [Field F] [CharP F 2] {a : F} (ha : a ≠ 0) (α β : F) :
    polyFoldStep a α β 0 = 0 := by
  conv_lhs => rw [← liftPoly_zero a]
  rw [polyFoldStep_liftPoly ha]
  simp [affineFoldPoly]

theorem polyFold_zero {F : Type*} [Field F] [CharP F 2] {nFinal : ℕ} :
    ∀ (s : ℕ) (T : HalvingTower F nFinal s) (coins : Fin s → F × F),
      T.polyFold coins 0 = 0 := by
  intro s
  induction s with
  | zero => intro T _; cases T; rfl
  | succ s' ih =>
    intro T coins
    cases T with | cons step rest =>
    show rest.polyFold (coins ∘ Fin.succ) (polyFoldStep step.a (coins 0).1 (coins 0).2 0) = 0
    rw [polyFoldStep_zero step.ha, ih rest]

/-- **Dishonest-final tooth (`dishonest_constant_final_tooth`).** On a committed all-zero word
`w₀ = 0` at any valid `proximity w r f c m bigD = some (l, mca)` shape, `0` is the UNIQUE member of
`stage0JohnsonList` (`L = {0}`), its `s`-fold polynomial is `0`, and sending the nonzero constant
`P_final = 1` (`canonicalFinalCoeffs ... 1`, of valid length `2^f + 1`!) is NEVER in the list-member
fold branch (`∀ P₀ ∈ L, fc ≠ canonicalFinalCoeffs ... (T.polyFold coins P₀)`), so
`basefold_list_query_soundness` forces every non-exceptional challenge into the capped query-error
branch! -/
theorem dishonest_constant_final_tooth {F : Type} [Field F] [CharP F 2] [Fintype F]
    [DecidableEq F] (aFinal : ℕ → F) (haFinal : ∀ t, aFinal t ≠ 0)
    {w r f c m bigD l mca : ℕ} (hprox : proximity w r f c m bigD = some (l, mca))
    {s1 nFinal : ℕ} (hn₀ : pow2Mul (s1 + 1) nFinal = 2 ^ (w + r))
    (T : HalvingTower F nFinal (s1 + 1))
    (coins : Fin (s1 + 1) → F × F) :
    let L := stage0JohnsonList T.startDom (fun _ => (0 : F)) w r f c
    L = {0} ∧
      (canonicalFinalCoeffs aFinal 0 f (1 : F[X])).length = 2 ^ f + 1 ∧
      ∀ P₀ ∈ L,
        canonicalFinalCoeffs aFinal 0 f (1 : F[X]) ≠
          canonicalFinalCoeffs aFinal 0 f (T.polyFold coins P₀) := by
  obtain ⟨hc_le, _, _, hl, _⟩ := proximity_spec hprox
  have hlt : ¬ ceilDiv (c * 2 ^ (w + r)) (2 ^ agreementBits) < 2 ^ (w - f + 1) - 2 := by
    intro h
    simp only [listBound?, h, ↓reduceIte, reduceCtorEq] at hl
  have hl' := hl
  rw [listBound?_eq w r f c hlt] at hl'
  obtain ⟨hdA, _, _⟩ := johnsonList_spec hl'
  intro L
  have hL_eq : L = {0} := by
    ext P
    rw [mem_singleton, mem_stage0JohnsonList_iff]
    constructor
    · rintro ⟨hdeg, hagree⟩
      refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P
        ((agreeSet T.startDom (fun _ => (0 : F)) P).image T.startDom) ?_ ?_
      · intro x hx
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
        simpa [agreeSet] using hi
      · rw [card_image_of_injective _ T.startDom_injective]
        omega
    · rintro rfl
      refine ⟨by simp, ?_⟩
      have hall : agreeSet T.startDom (fun _ => (0 : F)) 0 = univ := by
        ext i; simp [agreeSet]
      rw [hall, card_univ, Fintype.card_fin, hn₀]
      unfold listAgree
      have hceil : ceilDiv (c * 2 ^ (w + r)) (2 ^ agreementBits) ≤ 2 ^ (w + r) := by
        unfold ceilDiv
        have hmul : c * 2 ^ (w + r) ≤ 2 ^ (w + r) * 2 ^ agreementBits := by
          rw [Nat.mul_comm (2 ^ (w + r))]
          exact Nat.mul_le_mul_right _ hc_le
        have hpos : 0 < 2 ^ agreementBits := Nat.two_pow_pos _
        have hdiv : c * 2 ^ (w + r) + 2 ^ agreementBits - 1 <
            (2 ^ (w + r) + 1) * 2 ^ agreementBits := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        have hlt_div := (Nat.div_lt_iff_lt_mul hpos).mpr hdiv
        omega
      omega
  refine ⟨hL_eq, canonicalFinalCoeffs_length aFinal 0 f 1, ?_⟩
  intro P₀ hP₀ heq
  rw [hL_eq, mem_singleton] at hP₀
  subst hP₀
  rw [polyFold_zero] at heq
  have hpoly := congrArg (novelFinalPoly aFinal 0 f) heq
  have hdeg1 : (1 : F[X]).natDegree ≤ 2 ^ f := by
    rw [natDegree_one]; exact Nat.zero_le _
  have hdeg0 : (0 : F[X]).natDegree ≤ 2 ^ f := by
    rw [natDegree_zero]; exact Nat.zero_le _
  rw [novelFinalPoly_canonicalFinalCoeffs aFinal 0 f (fun t _ => haFinal (0 + t)) hdeg1,
    novelFinalPoly_canonicalFinalCoeffs aFinal 0 f (fun t _ => haFinal (0 + t)) hdeg0] at hpoly
  exact one_ne_zero hpoly

/-- **1-fiber perturbation tooth (`one_fiber_perturbation_tooth`).**
If `w₀` is zero except for `w₀ 1 = 1` on fiber `0` (`n ≥ 1`, `A > d + 1`), then choosing the fold
challenge `(α, β) = (dom₀ 0, 0)` satisfies `¬ Exceptional` (since `(Fw, G) = (0, 0)` misses `(fe, fo)`
only at `j = 0`, within the `1`-point MCA loss allowance!), AND folds EVERY fiber (including the
perturbed fiber `0`!) to `0`. -/
theorem one_fiber_perturbation_tooth {F : Type*} [Field F] [CharP F 2] [DecidableEq F]
    {n d A : ℕ} (hn : 1 ≤ n) (hdA : d + 1 < A) (H : HalvingStep F n) :
    let w₀ : Fin (2 * n) → F := fun i => if i.val = 1 then 1 else 0
    let α : F := H.dom₀ ⟨0, by omega⟩
    let β : F := 0
    (∀ j : Fin n, foldWord w₀ H.dom₀ H.dom₁ α β j = 0) ∧
      w₀ ⟨1, by omega⟩ ≠ (0 : F[X]).eval (H.dom₀ ⟨1, by omega⟩) ∧
      ¬ Exceptional H.dom₁ (recoverEven w₀ H.dom₀) (recoverOdd w₀) d A α β := by
  intro w₀ α β
  have hfold0 : ∀ j : Fin n, foldWord w₀ H.dom₀ H.dom₁ α β j = 0 := by
    intro j
    unfold foldWord foldPair
    rcases eq_or_ne j.val 0 with hj0 | hj0
    · have hlo : w₀ ⟨2 * j.val, by omega⟩ = 0 := by simp [w₀, hj0]
      have hdom : H.dom₀ ⟨2 * j.val, by omega⟩ = α := by
        congr 1; exact Fin.ext (by simp [hj0])
      simp [hlo, hdom, β, charTwo_add_self]
    · have h0 : 2 * j.val ≠ 1 := by omega
      have h1 : 2 * j.val + 1 ≠ 1 := by omega
      have hlo : w₀ ⟨2 * j.val, by omega⟩ = 0 := by simp only [w₀, h0, ↓reduceIte]
      have hhi : w₀ ⟨2 * j.val + 1, by omega⟩ = 0 := by simp only [w₀, h1, ↓reduceIte]
      simp [hlo, hhi]
  refine ⟨hfold0, by simp [w₀], ?_⟩
  rintro ⟨P, hP_deg, hA_card, hnoAdm⟩
  have hall_zero : ∀ j ∈ affineAgree H.dom₁ (recoverEven w₀ H.dom₀) (recoverOdd w₀) α β P,
      P.eval (H.dom₁ j) = 0 := by
    intro j hj
    have heq := (mem_filter.mp hj).2
    rw [← foldWord_eq_affineCombiner w₀ H.dom₀ H.dom₁ α β j, hfold0 j] at heq
    exact heq
  have hP0 : P = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P
      ((affineAgree H.dom₁ (recoverEven w₀ H.dom₀) (recoverOdd w₀) α β P).image H.dom₁) ?_ ?_
    · intro y hy
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
      exact hall_zero j hj
    · rw [card_image_of_injective _ H.dom₁_injective]
      omega
  refine hnoAdm ⟨0, 0, by simp, by simp, by simp [hP0], ?_⟩
  set S := (affineAgree H.dom₁ (recoverEven w₀ H.dom₀) (recoverOdd w₀) α β P).filter
    fun j => (0 : F[X]).eval (H.dom₁ j) ≠ recoverEven w₀ H.dom₀ j ∨
      (0 : F[X]).eval (H.dom₁ j) ≠ recoverOdd w₀ j
  have hsub : S ⊆ {⟨0, by omega⟩} := by
    intro j hj
    rw [mem_singleton]
    by_contra hjne
    have hj0 : j.val ≠ 0 := fun h => hjne (Fin.ext h)
    have h0 : 2 * j.val ≠ 1 := by omega
    have h1 : 2 * j.val + 1 ≠ 1 := by omega
    have hlo : w₀ ⟨2 * j.val, by omega⟩ = 0 := ite_eq_right_iff.mpr fun h => False.elim (h0 h)
    have hhi : w₀ ⟨2 * j.val + 1, by omega⟩ = 0 := ite_eq_right_iff.mpr fun h => False.elim (h1 h)
    have hfe : recoverEven w₀ H.dom₀ j = 0 := by simp [recoverEven, hlo, hhi]
    have hfo : recoverOdd w₀ j = 0 := by simp [recoverOdd, hlo, hhi]
    rcases (mem_filter.mp hj).2 with hc1 | hc2
    · exact hc1 (by simp [hfe])
    · exact hc2 (by simp [hfo])
  exact (card_le_card hsub).trans (by simp)

/-! ### Concrete shipped-parameter verifications (`row13` and `row24`) -/

/-- Symbolic `2^-129 + 2^-129 = 2^-128` combiner avoiding multi-thousand-bit kernel powers. -/
theorem combine_two_129bit_halves {mca Q2 c q : ℕ}
    (hmca : mca * 2 ^ 129 < Q2) (hq : c ^ q * 2 ^ 129 ≤ (2 ^ 20) ^ q)
    (hpos : 0 < (2 ^ 20) ^ q) :
    (mca * (2 ^ 20) ^ q + c ^ q * Q2) * 2 ^ 128 < Q2 * (2 ^ 20) ^ q := by
  have h2pow : (2 : ℕ) ^ 129 = 2 * 2 ^ 128 := by decide +kernel
  have hmca' : (mca * 2 ^ 128) * 2 * (2 ^ 20) ^ q < Q2 * (2 ^ 20) ^ q := by
    have h1 : mca * (2 * 2 ^ 128) < Q2 := by rwa [← h2pow]
    have h2 : (mca * 2 ^ 128) * 2 = mca * (2 * 2 ^ 128) := by ring
    rw [h2]
    exact Nat.mul_lt_mul_of_pos_right h1 hpos
  have hq' : (c ^ q * 2 ^ 128) * 2 * Q2 ≤ (2 ^ 20) ^ q * Q2 := by
    have h1 : c ^ q * (2 * 2 ^ 128) ≤ (2 ^ 20) ^ q := by rwa [← h2pow]
    have h2 : (c ^ q * 2 ^ 128) * 2 = c ^ q * (2 * 2 ^ 128) := by ring
    rw [h2]
    exact Nat.mul_le_mul_right Q2 h1
  have hsum : ((mca * (2 ^ 20) ^ q + c ^ q * Q2) * 2 ^ 128) * 2 <
      (Q2 * (2 ^ 20) ^ q) * 2 := by
    have hL : ((mca * (2 ^ 20) ^ q + c ^ q * Q2) * 2 ^ 128) * 2 =
        (mca * 2 ^ 128) * 2 * (2 ^ 20) ^ q + (c ^ q * 2 ^ 128) * 2 * Q2 := by ring
    have hR : (Q2 * (2 ^ 20) ^ q) * 2 = Q2 * (2 ^ 20) ^ q + (2 ^ 20) ^ q * Q2 := by ring
    rw [hL, hR]
    exact Nat.add_lt_add_of_lt_of_le hmca' hq'
  exact Nat.lt_of_mul_lt_mul_right hsum

/-- Shipped `row13` (`bitVars = 13`, `w = 7`, `r = 1`, `f = 6`, `folds = [1]`, `c = 786433`,
`(m, D) = (18, 53)`, `q = 463`): `proximity` succeeds with list bound `4` and exact MCA numerator,
and the combined off-list challenge + query error is strictly below `2^-128` (`≈ 2^-192.16`). -/
theorem row13_proximity_and_128bit_security :
    let mca13 :=
      21359870359209100823950217061695521146027045223566527699470416078222197257806405501918094181796601
    proximity 7 1 6 786433 18 53 = some (4, mca13) ∧
      (mca13 * (2 ^ 20) ^ 463 + 786433 ^ 463 * 2 ^ 640) * 2 ^ 128 <
        2 ^ 640 * (2 ^ 20) ^ 463 := by
  intro mca13
  refine ⟨by decide +kernel, combine_two_129bit_halves (by decide +kernel) ?_
    (Nat.pow_pos (Nat.two_pow_pos 20))⟩
  have hcube : 786433 ^ 3 ≤ 2 ^ 59 := by decide +kernel
  have h1 : 786433 ≤ 2 ^ 20 := by decide +kernel
  have hpow154 : (786433 ^ 3) ^ 154 ≤ (2 ^ 59) ^ 154 := Nat.pow_le_pow_left hcube 154
  rw [← Nat.pow_mul, ← Nat.pow_mul] at hpow154
  calc 786433 ^ 463 * 2 ^ 129
      = 786433 ^ (3 * 154) * 786433 * 2 ^ 129 := by rw [← Nat.pow_succ]
    _ ≤ 2 ^ (59 * 154) * 2 ^ 20 * 2 ^ 129 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul hpow154 h1)
    _ = 2 ^ (59 * 154 + 20 + 129) := by rw [← Nat.pow_add, ← Nat.pow_add]
    _ ≤ 2 ^ (20 * 463) := Nat.pow_le_pow_right (Nat.succ_pos 1) (by decide +kernel)
    _ = (2 ^ 20) ^ 463 := by rw [Nat.pow_mul]

/-- Shipped `row24` (`bitVars = 24`, `w = 18`, `r = 3`, `f = 9`, `folds = [6, 3]`, `s = 9` levels,
`loss = 1022`, `c = 381697`, `(m, D) = (876, 19458)`, `q = 120`): `proximity` succeeds across all
`9` fold levels with list bound `33` and exact `9`-level `mcaSum`, and the combined off-list
challenge + query error is strictly below `2^-128` (`≈ 2^-174.95` even before PoW!). -/
theorem row24_proximity_and_128bit_security :
    let mca24 :=
      1253824390085574218365877741521527091271787554623355175958913423967591295663578156623310020549077689
    proximity 18 3 9 381697 876 19458 = some (33, mca24) ∧
      (mca24 * (2 ^ 20) ^ 120 + 381697 ^ 120 * 2 ^ 640) * 2 ^ 128 <
        2 ^ 640 * (2 ^ 20) ^ 120 := by
  intro mca24
  refine ⟨by decide +kernel, combine_two_129bit_halves (by decide +kernel) ?_
    (Nat.pow_pos (Nat.two_pow_pos 20))⟩
  have hcube : 381697 ^ 3 ≤ 2 ^ 56 := by decide +kernel
  have hpow40 : (381697 ^ 3) ^ 40 ≤ (2 ^ 56) ^ 40 := Nat.pow_le_pow_left hcube 40
  rw [← Nat.pow_mul, ← Nat.pow_mul] at hpow40
  calc 381697 ^ 120 * 2 ^ 129
      = 381697 ^ (3 * 40) * 2 ^ 129 := rfl
    _ ≤ 2 ^ (56 * 40) * 2 ^ 129 := Nat.mul_le_mul_right _ hpow40
    _ = 2 ^ (56 * 40 + 129) := by rw [← Nat.pow_add]
    _ ≤ 2 ^ (20 * 120) := Nat.pow_le_pow_right (Nat.succ_pos 1) (by decide +kernel)
    _ = (2 ^ 20) ^ 120 := by rw [Nat.pow_mul]

theorem security_lt_of_joint_error {CA totalSpace Q2 den mca cPow secInv : ℕ}
    (htot : 0 < totalSpace)
    (herr : CA * (Q2 * den) ≤ totalSpace * (mca * den + cPow * Q2))
    (hlt : (mca * den + cPow * Q2) * secInv < Q2 * den) :
    CA * secInv < totalSpace := by
  have hmul : (CA * secInv) * (Q2 * den) < totalSpace * (Q2 * den) := by
    calc (CA * secInv) * (Q2 * den)
        = (CA * (Q2 * den)) * secInv := by ring
      _ ≤ (totalSpace * (mca * den + cPow * Q2)) * secInv := Nat.mul_le_mul_right _ herr
      _ = totalSpace * ((mca * den + cPow * Q2) * secInv) := by ring
      _ < totalSpace * (Q2 * den) := Nat.mul_lt_mul_of_pos_left hlt htot
  exact Nat.lt_of_mul_lt_mul_right hmul

/-- **End-to-end 128-bit query-phase soundness at shipped `row13` (`1` fold, `128` stage-`0` fibers,
`q = 463` queries).** On any field `F` of characteristic `2` and cardinality `2^320` and any
`Consistent` `1`-round `HalvingTower F 128 1`, `#stage0JohnsonList ≤ 4` and the fraction of
`(coins, qs)` transcripts accepting an off-list canonical-length (`2^6 + 1 = 65`-element) final
polynomial is strictly less than `2^-128`! -/
theorem row13_basefold_128bit_sound {F : Type} [Field F] [CharP F 2] [Fintype F]
    [DecidableEq F] (hq : Fintype.card F = 2 ^ logField)
    (aFinal : ℕ → F) (haFinal : ∀ t < 6, aFinal t ≠ 0)
    (T : HalvingTower F 128 1) (hTC : T.Consistent)
    (tr : AdaptiveProver F 128 1) :
    let L := stage0JohnsonList T.startDom tr.committedWord 7 1 6 786433
    let CheatAccept := univ.filter fun p : (Fin 1 → F × F) × (Fin 463 → Fin 128) =>
      (tr.finalCoeffs p.1).length = 2 ^ 6 + 1 ∧
      (∀ P₀ ∈ L, tr.finalCoeffs p.1 ≠ canonicalFinalCoeffs aFinal 0 6 (T.polyFold p.1 P₀)) ∧
      (∀ t : Fin 463, fiberPasses aFinal 6 1 128 rfl T tr p.1 (p.2 t))
    #L ≤ 4 ∧ #CheatAccept * 2 ^ 128 < (2 ^ 640) ^ 1 * 128 ^ 463 := by
  obtain ⟨hprox, hlt128⟩ := row13_proximity_and_128bit_security
  obtain ⟨hL, _, _⟩ :=
    basefold_list_query_soundness hq hprox aFinal haFinal (s1 := 0) (k₀ := 1)
      (numFibers := 128) rfl rfl rfl T hTC tr
  obtain ⟨herr, _⟩ :=
    basefold_joint_query_error hq hprox aFinal haFinal (s1 := 0) (k₀ := 1)
      (numFibers := 128) rfl rfl rfl T hTC tr 463
  have htot : 0 < (2 ^ 640) ^ 1 * 128 ^ 463 :=
    Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos 640)) (Nat.pow_pos (Nat.succ_pos 127))
  exact ⟨hL, security_lt_of_joint_error htot herr hlt128⟩

/-- **End-to-end 128-bit query-phase soundness at shipped `row24` (`9` folds, `32768` stage-`0`
fibers of width `64`, `loss = 1022`, `q = 120` queries).** `#stage0JohnsonList ≤ 33` and the
fraction of `(coins, qs)` transcripts accepting an off-list canonical-length (`2^9 + 1 = 513`-element)
final polynomial is strictly less than `2^-128`! -/
theorem row24_basefold_128bit_sound {F : Type} [Field F] [CharP F 2] [Fintype F]
    [DecidableEq F] (hq : Fintype.card F = 2 ^ logField)
    (aFinal : ℕ → F) (haFinal : ∀ t < 9, aFinal t ≠ 0)
    (T : HalvingTower F 4096 9) (hTC : T.Consistent)
    (tr : AdaptiveProver F 4096 9) :
    let L := stage0JohnsonList T.startDom tr.committedWord 18 3 9 381697
    let CheatAccept := univ.filter fun p : (Fin 9 → F × F) × (Fin 120 → Fin 32768) =>
      (tr.finalCoeffs p.1).length = 2 ^ 9 + 1 ∧
      (∀ P₀ ∈ L, tr.finalCoeffs p.1 ≠ canonicalFinalCoeffs aFinal 0 9 (T.polyFold p.1 P₀)) ∧
      (∀ t : Fin 120, fiberPasses aFinal 9 6 32768 (by decide +kernel) T tr p.1 (p.2 t))
    #L ≤ 33 ∧ #CheatAccept * 2 ^ 128 < (2 ^ 640) ^ 9 * 32768 ^ 120 := by
  obtain ⟨hprox, hlt128⟩ := row24_proximity_and_128bit_security
  obtain ⟨hL, _, _⟩ :=
    basefold_list_query_soundness hq hprox aFinal haFinal (s1 := 8) (k₀ := 6)
      (numFibers := 32768) rfl (by decide +kernel) (by decide +kernel) T hTC tr
  obtain ⟨herr, _⟩ :=
    basefold_joint_query_error hq hprox aFinal haFinal (s1 := 8) (k₀ := 6)
      (numFibers := 32768) rfl (by decide +kernel) (by decide +kernel) T hTC tr 120
  have htot : 0 < (2 ^ 640) ^ 9 * 32768 ^ 120 :=
    Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos 640)) (Nat.pow_pos (Nat.succ_pos 32767))
  exact ⟨hL, security_lt_of_joint_error htot herr hlt128⟩

end InstancesAndTeeth

end DsigProximity
