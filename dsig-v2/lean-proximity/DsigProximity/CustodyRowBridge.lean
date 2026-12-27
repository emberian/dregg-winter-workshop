/-
SPDX-License-Identifier: AGPL-3.0-or-later
-/
module

public import DsigProximity.QuerySoundness

/-!
# `[CWYZ26]` Theorem 4.10 and the folds' query phase at any field width, and at one row's numbers

`DsigProximity.cwyz26_thm4_10`, `card_isBadFold_le_sum`, `basefold_list_query_soundness` and
`basefold_joint_query_error` are stated at `logField = 320`. Here they are at any width `logF`
(`levelBoundAt`, `mcaSumAt` and `proximityAt` below are copies of the definitions of those names in
`Dsig.ConcreteSecurity.BinPcsAffine` and `Dsig.Spine.BinPcsShape`, which this project does not import),
and then at the numbers `w = 20, r = 8, f = 6, c = 72449, m = 643, D = 37085` over any
characteristic-two field of `2^192` elements. Those are the numbers of the custody opening's row
(`Dsig.ConcreteSecurity.BinPcsPlan.lastWireRows[7]`, `bitVars = 26`, folds `[6, 4, 4]`, 29 queries)
and the size of its challenge field; nothing in this file ties them to that row or to `bin192`.

The query-phase statements are about a model: a prover's tree of words (`AdaptiveProver`) over a
tower of halved domains (`HalvingTower`). That the emitted query check is this model is not proved here.
-/

@[expose] public section

open Polynomial Finset ReedSolomon Polynomial.SymbolicInterpolation

namespace DsigProximity

set_option exponentiation.threshold 16384

/-! ### Exact copies of `BinPcsAffine.levelBoundAt` and `BinPcsAffine.mcaSumAt` -/

/-- `Dsig.ConcreteSecurity.BinPcsAffine.levelBoundAt`, body unchanged. -/
def levelBoundAt (logF n d a m bigD : Nat) : Option Nat := do
  let big ← levelBound n d a m bigD
  let lB ← johnsonList n (levelB n d a) (d + 1)
  return big - lB * 2 ^ logField + lB * max (2 ^ logF) (n * (n - 1) / 2)

/-- `Dsig.ConcreteSecurity.BinPcsAffine.mcaSumAt`, body unchanged. -/
def mcaSumAt (logF w r f c m bigD : Nat) : Option Nat :=
  (List.range (w - f)).foldl
    (fun acc i => match acc, level w r f c (i + 1) with
      | some s, some (n, d, a) => (levelBoundAt logF n d a m bigD).map (s + ·)
      | _, _ => none)
    (some 0)

/-- `Dsig.Spine.BinPcsShape.proximityAt`, matching `BinPcsAffine`. -/
def proximityAt (logF w r f c m bigD : Nat) : Option (Nat × Nat) :=
  match proximity w r f c m bigD with
  | none => none
  | some (l, _) => (mcaSumAt logF w r f c m bigD).map fun mca => (l, mca)

/-- Per-level MCA numerator at width `logF`. -/
def levelMcaAt (logF w r f c m bigD i : Nat) : Nat :=
  levelMcaGen (fun j => level w r f c (j + 1)) (fun n d a => levelBoundAt logF n d a m bigD) i

theorem mcaSumAt_eq_foldl_mcaStepGen (logF w r f c m bigD : Nat) :
    mcaSumAt logF w r f c m bigD =
      (List.range (w - f)).foldl
        (mcaStepGen (fun j => level w r f c (j + 1))
          (fun n d a => levelBoundAt logF n d a m bigD)) (some 0) :=
  rfl

private theorem mcaFoldAt_prefix_gen (lv : Nat → Option (Nat × Nat × Nat))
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
    · rw [hprev] at h; unfold mcaStepGen at h; rcases lv k with _ | ⟨n, d, a⟩ <;> cases h
    · rw [hprev] at h
      obtain ⟨hsumPrev, hlevelsPrev⟩ := ih sPrev hprev
      unfold mcaStepGen at h
      rcases hlev : lv k with _ | ⟨n, d, a⟩
      · rw [hlev] at h; cases h
      · rw [hlev] at h; dsimp only at h
        rcases hbnd : lb n d a with _ | Nk
        · rw [hbnd] at h; cases h
        · rw [hbnd, Option.map_some, Option.some.injEq] at h
          have hMcaK : levelMcaGen lv lb k = Nk := by
            unfold levelMcaGen; rw [hlev]; dsimp only; rw [hbnd]; rfl
          refine ⟨by rw [sum_range_succ, ← hsumPrev, hMcaK, h], fun i hi => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hik | rfl
          · exact hlevelsPrev i hik
          · exact ⟨n, d, a, hlev, by rw [hMcaK]; exact hbnd⟩

theorem mcaSumAt_spec {logF w r f c m bigD mca : Nat}
    (h : mcaSumAt logF w r f c m bigD = some mca) :
    mca = (∑ i ∈ range (w - f), levelMcaAt logF w r f c m bigD i) ∧
      ∀ i < w - f,
        2 ^ (w - f - (i + 1) + 1) - 2 ≤
          ceilDiv (c * 2 ^ (w - (i + 1) + r)) (2 ^ agreementBits) ∧
        levelBoundAt logF (2 ^ (w - (i + 1) + r)) (2 ^ (w - (i + 1)))
          (levelThreshold w r f c i) m bigD =
          some (levelMcaAt logF w r f c m bigD i) := by
  rw [mcaSumAt_eq_foldl_mcaStepGen] at h
  obtain ⟨hsum, hlevels⟩ :=
    mcaFoldAt_prefix_gen (fun j => level w r f c (j + 1))
      (fun n d a => levelBoundAt logF n d a m bigD) (w - f) mca h
  refine ⟨hsum, fun i hi => ?_⟩
  obtain ⟨n, d, a, hlev, hbnd⟩ := hlevels i hi
  obtain ⟨hloss, rfl, rfl, rfl⟩ := level_eq_some_iff.mp hlev
  exact ⟨hloss, hbnd⟩

/-! ### `[CWYZ26]` Theorem 4.10 at arbitrary field width `logF` -/

open Classical in
/-- **`[CWYZ26]` Theorem 4.10 at arbitrary challenge-field width `logF` (`levelBoundAt`).**
Over any finite field `F` of cardinality `2^logF` (including `bin192` and `bin320`), on any
injective domain of `n` points, whenever `levelBoundAt logF n d A m D = some N`, at most `N` of
the `(2^logF)^2` coefficient pairs are exceptional for any received words `f, g`. -/
theorem cwyz26_thm4_10_at (logF : Nat) :
    ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F], Fintype.card F = 2 ^ logF →
      ∀ (ι : Type) [Fintype ι] (dom : ι → F), Function.Injective dom →
        ∀ (d A m bigD N : Nat), levelBoundAt logF (Fintype.card ι) d A m bigD = some N →
          ∀ f g : ι → F, #(univ.filter fun p : F × F => Exceptional dom f g d A p.1 p.2) ≤ N := by
  intro F _ _ _ hq ι _ dom hdom d A m bigD N hN f g
  classical
  set n := Fintype.card ι with hn
  unfold levelBoundAt at hN
  rcases hbig : levelBound n d A m bigD with _ | big
  · simp [hbig, Option.bind_eq_bind] at hN
  rw [hbig] at hN
  simp only [Option.bind_eq_bind, Option.bind_some] at hN
  have hbig' := hbig
  unfold levelBound at hbig'
  dsimp only at hbig'
  split_ifs at hbig' with h1 h2 h3
  set b := levelB n d A with hb
  rcases hj : johnsonList n b (d + 1) with _ | lB
  · simp [hj] at hbig'
  rcases hi : interpolationHolds n d A m bigD with _ | M
  · simp [hj, hi] at hbig'
  simp only [hj, hi, Option.some.injEq] at hbig'
  rw [hj] at hN
  simp only [Option.bind_some, Option.pure_def, Option.some.injEq] at hN
  have hN_eq : N = lB * max (2 ^ logF) (n * (n - 1) / 2) + bigD * bigD +
      ceilDiv (4 * d * d * M * M * bigD ^ 3 * n * n) ((A - b) * (A - b)) := by
    rw [← hN, ← hbig']
    omega
  unfold johnsonList at hj
  split_ifs at hj with hj1 hj2
  have hj' : n * (b - (d + 1)) / (b * b - n * (d + 1)) = lB := by simpa using hj
  have hd : 1 ≤ d := one_le_of_interpolationHolds hi
  have hAn : A ≤ n := by omega
  have hden : n * (d + 1) < b * b := by omega
  have hdn : d < n := by
    have hbn : b < n := by omega
    have : b * b < n * n := Nat.mul_lt_mul'' hbn hbn
    nlinarith
  obtain ⟨Ex, hEx, hgood⟩ := exists_affineExceptional_finset_card_map_le_floor (K := F) (E := F)
    ⟨dom, hdom⟩ f g (Function.Embedding.refl F) (d := d) (A := A) (B := b) (m := m) (D := bigD)
    (M := M) hd h3.1.le h3.2 hAn hden (surplus_of_interpolationHolds hdn hi)
  have hsub : #(univ.filter fun p : F × F => Exceptional dom f g d A p.1 p.2) ≤ #Ex := by
    refine card_le_card fun p hp ↦ ?_
    by_contra hpEx
    obtain ⟨P, hP⟩ := isAffineExceptional_of_exceptional hdom hd (mem_filter.mp hp).2
    exact hgood p hpEx P hP
  have hchoose : n.choose 2 = n * (n - 1) / 2 := Nat.choose_two_right n
  rw [hq, hchoose, hj', ← hn] at hEx
  have hk : 0 < A - b := by omega
  have hceil := div_le_ceilDiv (4 * d * d * M * M * bigD ^ 3 * n * n) ((A - b) * (A - b))
    (Nat.mul_pos hk hk)
  have heq : 4 * (d : ℝ) ^ 2 * (M : ℝ) ^ 2 * (bigD : ℝ) ^ 3 * ((n : ℝ) / ((A - b : ℕ) : ℝ)) ^ 2 =
      ((4 * d * d * M * M * bigD ^ 3 * n * n : ℕ) : ℝ) / (((A - b) * (A - b) : ℕ) : ℝ) := by
    push_cast; field_simp
  have hreal : (#(univ.filter fun p : F × F => Exceptional dom f g d A p.1 p.2) : ℝ) ≤ N := by
    calc _ ≤ (#Ex : ℝ) := by exact_mod_cast hsub
      _ ≤ _ := hEx
      _ ≤ (N : ℝ) := by
          rw [hN_eq]
          push_cast at hceil heq ⊢
          have hsq : (bigD : ℝ) ^ 2 = bigD * bigD := sq _
          linarith [hceil, heq, hsq]
  exact_mod_cast hreal

/-! ### Multi-round adaptive BaseFold soundness at arbitrary field width `logF` -/

open Classical in
/-- Adaptive multi-round exceptional challenge bound at arbitrary field width `logF`:
`#(badFoldSet tr) * 2^(2*logF) ≤ (∑_{k < s} N_k) * (2^(2*logF))^s`. -/
theorem card_isBadFold_le_sum_at {F : Type} [Field F] [CharP F 2] [Fintype F] [DecidableEq F]
    (logF : Nat) (hq : Fintype.card F = 2 ^ logF) (nFinal dFinal m bigD : ℕ) :
    ∀ (s : ℕ) (T : HalvingTower F nFinal s) (tr : AdaptiveProver F nFinal s)
      (A_at N_at : ℕ → ℕ),
      (∀ k < s,
        levelBoundAt logF (pow2Mul (s - 1 - k) nFinal) (pow2Mul (s - 1 - k) dFinal)
          (A_at k) m bigD = some (N_at k)) →
      #(univ.filter fun coins : Fin s → F × F => tr.IsBadFold T dFinal A_at coins) *
          (2 ^ logF) ^ 2 ≤
        (∑ k ∈ range s, N_at k) * ((2 ^ logF) ^ 2) ^ s := by
  intro s
  induction s with
  | zero =>
    intro T tr A_at _ _
    cases T with | nil dom hdom =>
    cases tr with | final fc =>
    have hempty : (univ.filter fun coins : Fin 0 → F × F =>
        (AdaptiveProver.final fc).IsBadFold (.nil dom hdom) dFinal A_at coins) = ∅ := by
      ext x; simp [AdaptiveProver.IsBadFold]
    rw [hempty, card_empty, Nat.zero_mul]; exact Nat.zero_le _
  | succ s' ih =>
    intro T tr A_at N_at hbnd
    cases T with | cons step rest =>
    cases tr with | round w₀ next =>
    have hcardPair : Fintype.card (F × F) = (2 ^ logF) ^ 2 := by
      rw [Fintype.card_prod, hq, sq]
    have hcardTail : Fintype.card (Fin s' → F × F) = ((2 ^ logF) ^ 2) ^ s' := by
      rw [Fintype.card_fun, hcardPair, Fintype.card_fin]
    have hbnd0 : levelBoundAt logF (Fintype.card (Fin (pow2Mul s' nFinal))) (pow2Mul s' dFinal)
        (A_at 0) m bigD = some (N_at 0) := by
      rw [Fintype.card_fin]; simpa using hbnd 0 (by omega)
    set Ex₀ : Finset (F × F) :=
      univ.filter fun p : F × F =>
        Exceptional step.dom₁ (recoverEven w₀ step.dom₀) (recoverOdd w₀)
          (pow2Mul s' dFinal) (A_at 0) p.1 p.2
    have hEx₀ : #Ex₀ ≤ N_at 0 :=
      cwyz26_thm4_10_at logF F hq (Fin (pow2Mul s' nFinal)) step.dom₁ step.dom₁_injective
        (pow2Mul s' dFinal) (A_at 0) m bigD (N_at 0) hbnd0 _ _
    set TailBad : (F × F) → Finset (Fin s' → F × F) := fun c₀ =>
      univ.filter fun tail : Fin s' → F × F =>
        (next c₀).IsBadFold rest dFinal (fun t => A_at (t + 1)) tail
    have hTail : ∀ c₀ : F × F,
        #(TailBad c₀) * (2 ^ logF) ^ 2 ≤
          (∑ k ∈ range s', N_at (k + 1)) * ((2 ^ logF) ^ 2) ^ s' := by
      intro c₀
      refine ih rest (next c₀) (fun t => A_at (t + 1)) (fun t => N_at (t + 1)) fun k hk => ?_
      have h1 := hbnd (k + 1) (by omega)
      have hsub : s' + 1 - 1 - (k + 1) = s' - 1 - k := by omega
      rwa [hsub] at h1
    let splitEmb : (Fin (s' + 1) → F × F) ↪ (F × F) × (Fin s' → F × F) :=
      ⟨fun coins => (coins 0, coins ∘ Fin.succ), fun f₁ f₂ h => by
        obtain ⟨h0, hsucc⟩ := Prod.mk.inj h
        funext idx; refine Fin.cases h0 (fun j => congrFun hsucc j) idx⟩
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
    have hcard1 : #(Ex₀ ×ˢ (univ : Finset (Fin s' → F × F))) * (2 ^ logF) ^ 2 ≤
        N_at 0 * ((2 ^ logF) ^ 2) ^ (s' + 1) := by
      rw [card_product, card_univ, hcardTail, pow_succ ((2 ^ logF) ^ 2) s']
      generalize (2 ^ logF) ^ 2 = Q2
      calc (#Ex₀ * Q2 ^ s') * Q2 = #Ex₀ * (Q2 ^ s' * Q2) := by ring
        _ ≤ N_at 0 * (Q2 ^ s' * Q2) := Nat.mul_le_mul_right _ hEx₀
    have hcard2 : #((univ : Finset (F × F)).biUnion
          (fun c₀ => ({c₀} : Finset (F × F)) ×ˢ TailBad c₀)) * (2 ^ logF) ^ 2 ≤
        (∑ k ∈ range s', N_at (k + 1)) * ((2 ^ logF) ^ 2) ^ (s' + 1) := by
      calc _ ≤ (∑ c₀ : F × F, #(TailBad c₀)) * (2 ^ logF) ^ 2 := by
              refine Nat.mul_le_mul_right _ (card_biUnion_le.trans ?_)
              refine sum_le_sum fun c₀ _ => ?_
              rw [card_product, card_singleton, one_mul]
        _ = ∑ c₀ : F × F, (#(TailBad c₀) * (2 ^ logF) ^ 2) := sum_mul _ _ _
        _ ≤ ∑ _c₀ : F × F, ((∑ k ∈ range s', N_at (k + 1)) * ((2 ^ logF) ^ 2) ^ s') :=
              sum_le_sum fun c₀ _ => hTail c₀
        _ = Fintype.card (F × F) * ((∑ k ∈ range s', N_at (k + 1)) * ((2 ^ logF) ^ 2) ^ s') := by
              rw [sum_const, card_univ, smul_eq_mul]
        _ = (∑ k ∈ range s', N_at (k + 1)) * ((2 ^ logF) ^ 2) ^ (s' + 1) := by
              rw [hcardPair, pow_succ]; generalize (2 ^ logF) ^ 2 = Q2; ring
    have hsumRange : N_at 0 + (∑ k ∈ range s', N_at (k + 1)) = ∑ k ∈ range (s' + 1), N_at k := by
      rw [sum_range_succ', add_comm]
    calc #Bad * (2 ^ logF) ^ 2 = #(Bad.map splitEmb) * (2 ^ logF) ^ 2 := by rw [card_map]
      _ ≤ (#(Ex₀ ×ˢ (univ : Finset (Fin s' → F × F))) +
            #((univ : Finset (F × F)).biUnion
              (fun c₀ => ({c₀} : Finset (F × F)) ×ˢ TailBad c₀))) * (2 ^ logF) ^ 2 :=
            Nat.mul_le_mul_right _ ((card_le_card hsub).trans (card_union_le _ _))
      _ = _ := Nat.add_mul _ _ _
      _ ≤ _ := Nat.add_le_add hcard1 hcard2
      _ = (N_at 0 + ∑ k ∈ range s', N_at (k + 1)) * ((2 ^ logF) ^ 2) ^ (s' + 1) := (Nat.add_mul _ _ _).symm
      _ = _ := by rw [hsumRange]

open Classical in
/-- **Multi-Round List-Decoding BaseFold Query-Phase Soundness at arbitrary field width `logF`**
(in particular `logF = 192` for `bin192` / `CustodyOpening`, and `logF = 320` for `bin320`). -/
theorem basefold_list_query_soundness_at {F : Type} [Field F] [CharP F 2] [Fintype F]
    [DecidableEq F] (logF : Nat) (hq : Fintype.card F = 2 ^ logF)
    {w r f c m bigD l mca : ℕ} (hprox : proximityAt logF w r f c m bigD = some (l, mca))
    (aFinal : ℕ → F) (haFinal : ∀ t < f, aFinal t ≠ 0)
    {s1 nFinal k₀ numFibers : ℕ} (hs : s1 + 1 = w - f) (hFinal : nFinal = 2 ^ (f + r))
    (hnFib : numFibers * 2 ^ k₀ = pow2Mul (s1 + 1) nFinal)
    (T : HalvingTower F nFinal (s1 + 1)) (hTC : T.Consistent)
    (tr : AdaptiveProver F nFinal (s1 + 1)) :
    let L := stage0JohnsonList T.startDom tr.committedWord w r f c
    let BadFold := univ.filter fun coins : Fin (s1 + 1) → F × F =>
      tr.IsBadFold T (2 ^ f) (levelThreshold w r f c) coins
    #L ≤ l ∧
    #BadFold * 2 ^ (2 * logF) ≤ mca * (2 ^ (2 * logF)) ^ (s1 + 1) ∧
    ∀ (coins : Fin (s1 + 1) → F × F),
      coins ∉ BadFold →
      (tr.finalCoeffs coins).length = 2 ^ f + 1 →
      (∃ P₀ ∈ L,
        tr.finalCoeffs coins = canonicalFinalCoeffs aFinal 0 f (T.polyFold coins P₀)) ∨
      (let G₀ := univ.filter (fiberPasses aFinal f k₀ numFibers hnFib T tr coins)
       #G₀ * 2 ^ agreementBits ≤ c * numFibers) := by
  unfold proximityAt at hprox
  rcases hp0 : proximity w r f c m bigD with _ | ⟨l', mca0⟩
  · simp [hp0] at hprox
  rw [hp0] at hprox
  simp only [Option.map_eq_some_iff] at hprox
  obtain ⟨mca', hmcaAt, hpair⟩ := hprox
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair.symm
  obtain ⟨hc_le, hf_pos, hfw, hlist, _⟩ := proximity_spec hp0
  obtain ⟨hmca_eq, hlevels⟩ := mcaSumAt_spec hmcaAt
  set n₀ := pow2Mul (s1 + 1) nFinal
  have hn₀ : n₀ = 2 ^ (w + r) := by
    dsimp [n₀]; rw [hFinal, pow2Mul_eq, ← Nat.pow_add]; congr 1; omega
  intro L BadFold
  have hL_card : #L ≤ l :=
    card_stage0JohnsonList_le hlist hn₀ T.startDom_injective tr.committedWord
  have hBad_card : #BadFold * 2 ^ (2 * logF) ≤ mca * (2 ^ (2 * logF)) ^ (s1 + 1) := by
    have h2 : (2 ^ logF) ^ 2 = 2 ^ (2 * logF) := by rw [← Nat.pow_mul, Nat.mul_comm]
    rw [← h2, hmca_eq, ← hs]
    refine card_isBadFold_le_sum_at logF hq nFinal (2 ^ f) m bigD (s1 + 1) T tr
      (levelThreshold w r f c) (levelMcaAt logF w r f c m bigD) fun k hk => ?_
    have hk' : k < w - f := by omega
    have h1 : pow2Mul (s1 + 1 - 1 - k) nFinal = 2 ^ (w - (k + 1) + r) := by
      rw [hFinal, pow2Mul_eq, ← Nat.pow_add]; congr 1; omega
    have h2' : pow2Mul (s1 + 1 - 1 - k) (2 ^ f) = 2 ^ (w - (k + 1)) := by
      rw [pow2Mul_eq, ← Nat.pow_add]; congr 1; omega
    rw [h1, h2']
    exact (hlevels k hk').2
  refine ⟨hL_card, hBad_card, fun coins hnotBad hlen => ?_⟩
  set G₀ := univ.filter (fiberPasses aFinal f k₀ numFibers hnFib T tr coins)
  by_cases hcap : #G₀ * 2 ^ agreementBits ≤ c * numFibers
  · exact Or.inr hcap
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
      · have hblock : ∀ qFib ∈ G₀, #(univ.image (blockEmb qFib)) = 2 ^ k₀ := fun _ _ => by
          rw [card_image_of_injective]
          · simp
          · intro u₁ u₂ hu; have hv := congrArg Fin.val hu; dsimp [blockEmb] at hv; exact Fin.ext (by omega)
        rw [sum_congr rfl hblock]; simp
      · intro q₁ _ q₂ _ hne
        change Disjoint _ _; rw [Finset.disjoint_left]
        intro idx h1 h2
        obtain ⟨u₁, _, rfl⟩ := mem_image.mp h1
        obtain ⟨u₂, _, hu₂⟩ := mem_image.mp h2
        have hv := congrArg Fin.val hu₂; dsimp [blockEmb] at hv
        have hpos : 0 < 2 ^ k₀ := Nat.two_pow_pos k₀
        have hd1 : (q₁.val * 2 ^ k₀ + u₁.val) / 2 ^ k₀ = q₁.val := by
          rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt u₁.isLt, add_zero]
        have hd2 : (q₂.val * 2 ^ k₀ + u₂.val) / 2 ^ k₀ = q₂.val := by
          rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt u₂.isLt, add_zero]
        exact hne (Fin.ext (by rw [← hd1, ← hd2, hv]))
    have hR₀_gt : c * n₀ < #R₀ * 2 ^ agreementBits := by
      rw [hR₀_card, ← hnFib]
      calc c * (numFibers * 2 ^ k₀) = (c * numFibers) * 2 ^ k₀ := by ring
        _ < (#G₀ * 2 ^ agreementBits) * 2 ^ k₀ := Nat.mul_lt_mul_of_pos_right hcap (Nat.two_pow_pos k₀)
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
          have he2 : 2 ^ (k + 1) * (m' * 2 ^ agreementBits) = (2 ^ (k + 1) * m') * 2 ^ agreementBits := by ring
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
    have hnoBad : ¬ tr.IsBadFold T (2 ^ f) (levelThreshold w r f c) coins :=
      fun hb => hnotBad (mem_filter.mpr ⟨mem_univ _, hb⟩)
    obtain ⟨P₀, B₀, hP₀_deg, hP₀_fold, hB₀_card, hP₀_agree⟩ :=
      tower_backward_extract aFinal f haFinal (s1 + 1) T hTC tr
        (levelThreshold w r f c) coins R₀ hlen hR₀_pass hthresh hnoBad
    have hP₀_deg' : P₀.natDegree ≤ 2 ^ w := by
      rw [pow2Mul_eq, ← Nat.pow_add] at hP₀_deg
      have hw : s1 + 1 + f = w := by omega
      rwa [hw] at hP₀_deg
    have hP₀_listAgree : listAgree w r f c ≤ #(agreeSet T.startDom tr.committedWord P₀) := by
      have hceil0 : ceilDiv (c * 2 ^ (w + r)) (2 ^ agreementBits) ≤ #R₀ := by
        rw [← hn₀]; exact ceilDiv_le_of_lt_mul (Nat.two_pow_pos _) hR₀_gt
      have hsub : R₀ \ B₀ ⊆ agreeSet T.startDom tr.committedWord P₀ := by
        intro i hi; unfold agreeSet; rw [mem_filter]
        refine ⟨mem_univ _, ?_⟩
        rw [hP₀_agree i hi, tr.currentWord_eq_committedWord aFinal f T coins]
      have hcard := (le_card_sdiff B₀ R₀).trans (card_le_card hsub)
      unfold listAgree
      have hsub2 : w - f + 1 = s1 + 1 + 1 := by omega
      rw [hsub2]; omega
    have hP₀_mem : P₀ ∈ L :=
      (mem_stage0JohnsonList_iff T.startDom tr.committedWord w r f c P₀).mpr ⟨hP₀_deg', hP₀_listAgree⟩
    have hfold_deg : (T.polyFold coins P₀).natDegree ≤ 2 ^ f := by
      refine T.natDegree_polyFold_le (Nat.two_pow_pos f) coins ?_
      rw [pow2Mul_eq, ← Nat.pow_add]
      have hw : s1 + 1 + f = w := by omega
      rwa [hw]
    exact ⟨P₀, hP₀_mem, (eq_canonicalFinalCoeffs_iff aFinal 0 f (by simpa using haFinal) hlen hfold_deg).mpr hP₀_fold.symm⟩

/-! ### At the numbers of the custody opening's row, over a field of `2^192` elements -/

/-- The proximity analysis at `w = 20, r = 8, f = 6, c = 72449, m = 643, D = 37085` and width `192`:
list bound `76` and the folds' numerator over fourteen levels; that numerator is below `2^-129` of
`2^384`; and `(72449 / 2^20)^29 ≤ 2^-109`. -/
theorem custody_row26_proximity_192 :
    let mca26 := 13332564085961309942388137374082037837110139466446892950475895
    proximityAt 192 20 8 6 72449 643 37085 = some (76, mca26) ∧
      mca26 * 2 ^ 129 < 2 ^ 384 ∧
      72449 ^ 29 * 2 ^ 129 ≤ (2 ^ 20) ^ 29 * 2 ^ 20 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

open Classical in
/-- `basefold_list_query_soundness_at` at those numbers, for any characteristic-two field of `2^192`
elements: fourteen fold levels, `2^22` fibers of `64` places at the first level. `T`, `hTC` and `tr`
are the caller's: no tower over such a field is exhibited here. -/
theorem custody_row26_basefold_sound_192 {F : Type} [Field F] [CharP F 2] [Fintype F]
    [DecidableEq F] (hq : Fintype.card F = 2 ^ 192)
    (aFinal : ℕ → F) (haFinal : ∀ t < 6, aFinal t ≠ 0)
    (T : HalvingTower F 16384 14) (hTC : T.Consistent)
    (tr : AdaptiveProver F 16384 14) :
    let L := stage0JohnsonList T.startDom tr.committedWord 20 8 6 72449
    let BadFold := univ.filter fun coins : Fin 14 → F × F =>
      tr.IsBadFold T (2 ^ 6) (levelThreshold 20 8 6 72449) coins
    #L ≤ 76 ∧
    #BadFold * 2 ^ 384 ≤
      13332564085961309942388137374082037837110139466446892950475895 * (2 ^ 384) ^ 14 ∧
    ∀ coins ∉ BadFold, (tr.finalCoeffs coins).length = 2 ^ 6 + 1 →
      (∃ P₀ ∈ L, tr.finalCoeffs coins = canonicalFinalCoeffs aFinal 0 6 (T.polyFold coins P₀)) ∨
      #(univ.filter (fiberPasses aFinal 6 6 4194304 (by decide +kernel) T tr coins)) * 2 ^ 20 ≤
        72449 * 4194304 := by
  exact basefold_list_query_soundness_at 192 hq custody_row26_proximity_192.1 aFinal haFinal
    (s1 := 13) (k₀ := 6) (numFibers := 4194304) rfl (by decide +kernel) (by decide +kernel) T hTC tr

end DsigProximity
