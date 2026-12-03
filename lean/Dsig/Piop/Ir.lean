/-
# `Dsig.Piop.Ir` — `Shape B` Multiplicity `LogUp`, Law `L0` Wide-Anchor & Caller-VK Binding, and Generic `ReflTransGen` Step-Chain Bridge

Enforces the non-negotiable certificate and arithmetization laws on top of `Dsig.Piop.Core`:
1. **`Shape B` Multiplicity-Carrying Static `LogUp` (`StaticTableLookup` vs. unit-capacity `Shape A`)**:
   Static public lookup tables carry an explicit prover-supplied multiplicity vector `mult[row]`
   (`∑_queries 1/(γ - q_i) = ∑_table mult[r]/(γ - t_r)` in cleared polynomial form), discharging
   arbitrary transition reuse on unbounded-length traces (`shapeB_staticLookup_sound` &
   `shapeB_staticLookup_complete`, plus `theorem` `falsifier_shapeA_unit_capacity_blocks_reuse`).
2. **Law `L0` + Wide-Anchor & Caller-VK Binding (`splice_fails_bound` + `Wound #22`)**:
   Every top-level verifier takes caller-supplied `expectedVk : WideAnchor` (never read from the
   proof envelope) and full-width 400-bit / multi-limb `expectedCommit : WideAnchor` (never
   projected to lane 0), with `splice_fails_bound`, `falsifier_unbound_splice_succeeds`,
   `falsifier_self_anchored_vk_forged`, and `falsifier_narrow_lane0_conflates`.
3. **Generic Step/Rewrite Bridge (`chainCert_iff_reflTransGen`)**:
   Constructive 15-line equivalence `ChainCert R start goal ↔ ReflTransGen R start goal` unifying
   `leanSPHINCS` Winternitz / Merkle DAG rewrites, hypergraph reductions, and transition runs.
-/
import Dsig.Piop.Core

namespace Dsig.Piop

set_option autoImplicit false
attribute [local instance high] instBEqOfDecidableEq

/-! ## 1. `Shape B` Multiplicity-Carrying Static `LogUp` (Curing `Shape A` Unit-Capacity Obstruction) -/

/-- A `Shape B` static public lookup table of `Fp61`-packed rows (`Nodup`), paired at prove time
    with an explicit prover-supplied multiplicity vector `mult : List Nat` (`mult[r]` per table row). -/
structure StaticLookupTable where
  tableId : Nat
  name : String
  entries : List Fp61
  deriving DecidableEq, Repr

/-- Prover witness for `Shape B`: explicit per-row multiplicity `mult[r]`. -/
structure StaticLookupMultWitness where
  mult : List Nat
  deriving DecidableEq, Repr

/-- Honest `Shape B` multiplicity computation: counts how many times each static row is pulled. -/
def computeShapeBMult (tbl : StaticLookupTable) (queries : List Fp61) : StaticLookupMultWitness :=
  ⟨tbl.entries.map (fun t => queries.count t)⟩

/-- Algebraic `Shape B` cleared-polynomial check at challenge `γ : Fp61`. -/
def checkShapeBAt (tbl : StaticLookupTable) (wit : StaticLookupMultWitness)
    (queries : List Fp61) (γ : Fp61) : Bool :=
  decide (wit.mult.length = tbl.entries.length) &&
  wit.mult.all (fun m => decide (m < p61)) &&
  decide (clearedLogUpIdentity tbl.entries wit.mult queries γ)

/-- **`Shape B` Completeness**: Honest `mult[r] = count(t_r, queries)` passes for arbitrarily many
    repeated pulls of the same transition row! -/
theorem shapeB_staticLookup_complete (tbl : StaticLookupTable) (queries : List Fp61)
    (hNd : tbl.entries.Nodup) (hQLt : queries.length < p61)
    (hSub : ∀ q ∈ queries, q ∈ tbl.entries) (γ : Fp61) :
    checkShapeBAt tbl (computeShapeBMult tbl queries) queries γ = true := by
  unfold checkShapeBAt computeShapeBMult
  have hLen : (tbl.entries.map (fun t => queries.count t)).length = tbl.entries.length := List.length_map _
  have hAll : (tbl.entries.map (fun t => queries.count t)).all (fun m => decide (m < p61)) = true := by
    rw [List.all_eq_true]
    intro m hm
    rcases List.mem_map.mp hm with ⟨t, _, rfl⟩
    have hle : queries.count t ≤ queries.length := List.count_le_length
    exact decide_eq_true (by omega)
  have hId := clearedLogUp_complete tbl.entries queries hNd hSub γ
  simp [hLen, hAll, hId]

/-- **`Shape B` Soundness**: Passing on sample pool `S` with `|T| + |Q| < |S|` forces every query
    to belong to the static table AND pins `wit.mult[i] = queries.count tbl.entries[i]`. -/
theorem shapeB_staticLookup_sound (tbl : StaticLookupTable) (wit : StaticLookupMultWitness)
    (queries S : List Fp61) (hS : S.Nodup) (hNd : tbl.entries.Nodup)
    (hQLt : queries.length < p61) (hBound : tbl.entries.length + queries.length < S.length)
    (hCheck : ∀ γ ∈ S, checkShapeBAt tbl wit queries γ = true) :
    (∀ q ∈ queries, q ∈ tbl.entries) ∧
    (∀ (i : Nat) (hti : i < tbl.entries.length) (hmi : i < wit.mult.length),
      wit.mult[i] = queries.count tbl.entries[i]) := by
  obtain ⟨γ₀, hγ₀⟩ : ∃ γ₀, γ₀ ∈ S := by
    cases S with
    | nil => simp at hBound
    | cons x _ => exact ⟨x, List.mem_cons_self⟩
  have h0 := hCheck γ₀ hγ₀
  simp only [checkShapeBAt, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h0
  exact clearedLogUp_fp61_sound tbl.entries wit.mult queries S hS hNd h0.1.1 hQLt h0.1.2 hBound
    (fun γ hγ => by
      have hc := hCheck γ hγ
      simp only [checkShapeBAt, Bool.and_eq_true, decide_eq_true_eq] at hc
      exact hc.2)

/-- Legacy broken `Shape A` (`exactPublicRows`) unit-capacity check: hardwires `mult[r] = 1` or `0..1`! -/
def legacyUnitCapacityCheck (tbl : StaticLookupTable) (mult : List Nat) (queries : List Fp61) (γ : Fp61) : Bool :=
  decide (mult.length = tbl.entries.length) &&
  mult.all (fun m => decide (m ≤ 1)) &&
  decide (clearedLogUpIdentity tbl.entries mult queries γ)

/-- `theorem` demonstrating why `Shape B` is required over `Shape A`:
    When a valid word reuses transition `t_0` twice (`queries = [t_0, t_0]`), `Shape B` accepts at
    every challenge `γ`, while unit-capacity `Shape A` rejects EVERY multiplicity assignment `mult ≤ 1`! -/
theorem falsifier_shapeA_unit_capacity_blocks_reuse :
    let tbl : StaticLookupTable := ⟨0, "dfa_trans", [Fp61.ofNat 5, Fp61.ofNat 9]⟩
    let reusedQueries : List Fp61 := [Fp61.ofNat 5, Fp61.ofNat 5]
    (∀ γ : Fp61, checkShapeBAt tbl (computeShapeBMult tbl reusedQueries) reusedQueries γ = true) ∧
    (∀ m0 m1 : Nat, m0 ≤ 1 → m1 ≤ 1 →
      legacyUnitCapacityCheck tbl [m0, m1] reusedQueries (Fp61.ofNat 17) = false) := by
  refine ⟨fun γ => shapeB_staticLookup_complete _ _ (by decide) (by decide) (by decide) γ, ?_⟩
  intro m0 m1 hm0 hm1
  match m0, m1 with
  | 0, 0 | 0, 1 | 1, 0 | 1, 1 => decide
  | m0 + 2, _ => omega
  | _, m1 + 2 => omega

/-! ### `Shape B` Padded Static Lookup Soundness Without `Nodup`

Power-of-two table descriptors (`1 <<< logRows`) pad static transition tables by repeating a valid
row (e.g., row `0`). Set membership `q ∈ tbl.entries` does not require `tbl.entries.Nodup`:
summing `wit.mult` across duplicate occurrences of each distinct entry `k ∈ dedupFp61 tbl.entries`
reduces directly to `clearedLogUp_fp61_sound` whenever `sumNatList wit.mult < p61`.
-/

def dedupFp61 : List Fp61 → List Fp61
  | [] => []
  | x :: xs => if x ∈ dedupFp61 xs then dedupFp61 xs else x :: dedupFp61 xs

def sumMultFor : List (Fp61 × Nat) → Fp61 → Nat
  | [], _ => 0
  | (t, m) :: rest, k => (if t = k then m else 0) + sumMultFor rest k

def sumNatList : List Nat → Nat
  | [] => 0
  | m :: ms => m + sumNatList ms

theorem mem_dedupFp61 (l : List Fp61) (x : Fp61) : x ∈ dedupFp61 l ↔ x ∈ l := by
  induction l with
  | nil => simp [dedupFp61]
  | cons a as ih =>
    simp only [dedupFp61]
    split <;> rename_i h
    · exact ⟨fun hm => List.mem_cons_of_mem a (ih.mp hm),
             fun hm => by rcases List.mem_cons.mp hm with rfl | ht; exact h; exact ih.mpr ht⟩
    · simp [List.mem_cons, ih]

theorem dedupFp61_nodup : ∀ l : List Fp61, (dedupFp61 l).Nodup
  | [] => List.Pairwise.nil
  | x :: xs => by
    simp only [dedupFp61]
    split <;> rename_i h
    · exact dedupFp61_nodup xs
    · exact List.nodup_cons.mpr ⟨h, dedupFp61_nodup xs⟩

theorem dedupFp61_length_le : ∀ l : List Fp61, (dedupFp61 l).length ≤ l.length
  | [] => Nat.le_refl 0
  | _ :: xs => by
    have ih := dedupFp61_length_le xs
    simp only [dedupFp61]
    split <;> simp <;> omega

private theorem sumMultFor_le_sumNatList :
    ∀ (T : List Fp61) (M : List Nat) (k : Fp61), sumMultFor (T.zip M) k ≤ sumNatList M
  | [], _, _ => Nat.zero_le _
  | _ :: _, [], _ => Nat.zero_le _
  | t :: ts, m :: ms, k => by
    have ih := sumMultFor_le_sumNatList ts ms k
    simp only [List.zip_cons_cons, sumMultFor, sumNatList]
    split <;> omega

private theorem zip_fst_of_len {α β : Type} :
    ∀ (ts : List α) (ms : List β), ms.length = ts.length → (ts.zip ms).map Prod.fst = ts
  | [], [], _ => rfl
  | t :: ts, _ :: ms, hl => congrArg (t :: ·) (zip_fst_of_len ts ms (Nat.succ.inj hl))

private theorem zip_map_self_ir {α β : Type} (f : α → β) :
    ∀ l : List α, l.zip (l.map f) = l.map (fun a => (a, f a))
  | [] => rfl
  | a :: as => by simp only [List.map_cons, List.zip_cons_cons, zip_map_self_ir f as]

private theorem logUpTablePoly_add_at (q γ : Fp61) (m : Nat) (f : Fp61 → Nat) :
    ∀ (K : List Fp61), K.Nodup → q ∈ K →
      CommRingOps.mul (CommRingOps.sub γ q)
        ((logUpTablePoly (K.map fun t => (t, if t = q then m + f t else f t))).1.eval γ) =
      CommRingOps.add (CommRingOps.mul (natToRing m) ((charPoly K).eval γ))
        (CommRingOps.mul (CommRingOps.sub γ q)
          ((logUpTablePoly (K.map fun t => (t, f t))).1.eval γ))
  | [], _, hq => nomatch hq
  | t₀ :: ts, hNd, hq => by
    rw [List.nodup_cons] at hNd
    have hMapFst : ∀ g : Fp61 → Nat, (ts.map fun t => (t, g t)).map Prod.fst = ts := by
      intro g; simp [Function.comp_def]
    by_cases htq : t₀ = q
    · subst htq
      have htsEq : (ts.map fun t => (t, if t = t₀ then m + f t else f t)) =
          ts.map (fun t => (t, f t)) :=
        List.map_congr_left fun t ht => by
          have hne : t ≠ t₀ := fun he => hNd.1 (he ▸ ht); simp [hne]
      simp only [List.map_cons, ↓reduceIte, htsEq, logUpTablePoly, UniPoly.eval_add, UniPoly.eval_scale,
        eval_mulLinFactor, logUpTablePoly_den_eq_charPoly, charPoly_cons, hMapFst]
      rw [natToRing_add m (f t₀), LawfulCommRing.right_distrib, LawfulCommRing.left_distrib,
          LawfulCommRing.left_distrib]
      rw [← LawfulCommRing.mul_assoc (CommRingOps.sub γ t₀) (natToRing m),
          LawfulCommRing.mul_comm (CommRingOps.sub γ t₀) (natToRing m),
          LawfulCommRing.mul_assoc (natToRing m), LawfulCommRing.add_assoc,
          ← LawfulCommRing.left_distrib]
    · have hqTs : q ∈ ts := (List.mem_cons.mp hq).resolve_left (Ne.symm htq)
      have ih := logUpTablePoly_add_at q γ m f ts hNd.2 hqTs
      simp only [List.map_cons, htq, ↓reduceIte, logUpTablePoly, UniPoly.eval_add, UniPoly.eval_scale,
        eval_mulLinFactor, logUpTablePoly_den_eq_charPoly, charPoly_cons, hMapFst]
      rw [LawfulCommRing.left_distrib]
      have hSwap : CommRingOps.mul (CommRingOps.sub γ q)
          (CommRingOps.mul (CommRingOps.sub γ t₀)
            ((logUpTablePoly (ts.map fun t => (t, if t = q then m + f t else f t))).1.eval γ)) =
          CommRingOps.mul (CommRingOps.sub γ t₀)
            (CommRingOps.mul (CommRingOps.sub γ q)
              ((logUpTablePoly (ts.map fun t => (t, if t = q then m + f t else f t))).1.eval γ)) := by
        rw [← LawfulCommRing.mul_assoc, LawfulCommRing.mul_comm (CommRingOps.sub γ q), LawfulCommRing.mul_assoc]
      rw [hSwap, ih, LawfulCommRing.left_distrib]
      have hSwapM : CommRingOps.mul (CommRingOps.sub γ t₀)
          (CommRingOps.mul (natToRing m) ((charPoly ts).eval γ)) =
          CommRingOps.mul (natToRing m)
            (CommRingOps.mul (CommRingOps.sub γ t₀) ((charPoly ts).eval γ)) := by
        rw [← LawfulCommRing.mul_assoc, LawfulCommRing.mul_comm (CommRingOps.sub γ t₀), LawfulCommRing.mul_assoc]
      have hSwapR : CommRingOps.mul (CommRingOps.sub γ t₀)
          (CommRingOps.mul (CommRingOps.sub γ q)
            ((logUpTablePoly (ts.map fun t => (t, f t))).1.eval γ)) =
          CommRingOps.mul (CommRingOps.sub γ q)
            (CommRingOps.mul (CommRingOps.sub γ t₀)
              ((logUpTablePoly (ts.map fun t => (t, f t))).1.eval γ)) := by
        rw [← LawfulCommRing.mul_assoc, LawfulCommRing.mul_comm (CommRingOps.sub γ t₀), LawfulCommRing.mul_assoc]
      rw [hSwapM, hSwapR, ← LawfulCommRing.add_assoc,
          LawfulCommRing.add_comm (CommRingOps.mul (CommRingOps.sub γ q) _) (CommRingOps.mul (natToRing m) _),
          LawfulCommRing.add_assoc, ← LawfulCommRing.left_distrib]

private theorem logUpTablePoly_zero_eval_fp61 (γ : Fp61) :
    ∀ K : List Fp61, (logUpTablePoly (K.map fun k => (k, 0))).1.eval γ = CommRingOps.zero
  | [] => rfl
  | k :: ks => by
    simp only [List.map_cons, logUpTablePoly, UniPoly.eval_add, UniPoly.eval_scale, eval_mulLinFactor,
      logUpTablePoly_zero_eval_fp61 γ ks, LawfulCommRing.mul_zero, LawfulCommRing.add_zero]
    exact LawfulCommRing.zero_mul _

private theorem logUpTablePoly_dedup_cross (γ : Fp61) {K : List Fp61} (hK : K.Nodup) :
    ∀ (pairs : List (Fp61 × Nat)), (∀ p ∈ pairs, p.1 ∈ K) →
      CommRingOps.mul ((logUpTablePoly pairs).1.eval γ) ((charPoly K).eval γ) =
      CommRingOps.mul ((logUpTablePoly (K.map fun k => (k, sumMultFor pairs k))).1.eval γ)
        ((logUpTablePoly pairs).2.eval γ)
  | [], _ => by
    have h0 : (K.map fun k => (k, sumMultFor [] k)) = K.map (fun k => (k, 0)) := rfl
    rw [h0, logUpTablePoly_zero_eval_fp61]
    simp [logUpTablePoly, UniPoly.eval, UniPoly.evalCoeffs, LawfulCommRing.zero_mul]
  | (t, m) :: rest, hCov => by
    have htK : t ∈ K := hCov (t, m) List.mem_cons_self
    have ih := logUpTablePoly_dedup_cross γ hK rest (fun p hp => hCov p (List.mem_cons_of_mem _ hp))
    have hSumEq : (K.map fun k => (k, sumMultFor ((t, m) :: rest) k)) =
        K.map (fun k => (k, if k = t then m + sumMultFor rest k else sumMultFor rest k)) := by
      apply List.map_congr_left; intro k _
      by_cases hkt : k = t
      · subst hkt; simp [sumMultFor]
      · have htk : t ≠ k := Ne.symm hkt; simp [sumMultFor, hkt, htk]
    rw [hSumEq]
    simp only [logUpTablePoly, UniPoly.eval_add, UniPoly.eval_scale, eval_mulLinFactor]
    rw [LawfulCommRing.right_distrib,
        LawfulCommRing.mul_assoc (CommRingOps.sub γ t) ((logUpTablePoly rest).1.eval γ), ih,
        ← LawfulCommRing.mul_assoc (CommRingOps.sub γ t),
        LawfulCommRing.mul_assoc (natToRing m),
        LawfulCommRing.mul_comm ((logUpTablePoly rest).2.eval γ) ((charPoly K).eval γ),
        ← LawfulCommRing.mul_assoc (natToRing m),
        ← LawfulCommRing.right_distrib,
        ← logUpTablePoly_add_at t γ m (sumMultFor rest) K hK htK,
        LawfulCommRing.mul_assoc,
        LawfulCommRing.mul_comm (CommRingOps.sub γ t),
        ← LawfulCommRing.mul_assoc,
        LawfulCommRing.mul_assoc,
        LawfulCommRing.mul_comm ((logUpTablePoly rest).2.eval γ),
        ← LawfulCommRing.mul_assoc]

private theorem filter_compl_length {α : Type} (p : α → Bool) :
    ∀ l : List α, (l.filter p).length + (l.filter (fun x => !p x)).length = l.length
  | [] => rfl
  | a :: as => by
    have ih := filter_compl_length p as
    simp only [List.filter]
    cases p a <;> simp <;> omega

private theorem nodup_map_fp61_range (n : Nat) (hn : n ≤ p61) :
    ((List.range n).map Fp61.ofNat).Nodup := by
  apply nodup_map_of_lt_inj Fp61.ofNat (List.range n) (pairwise_lt_range n)
  intro a ha b hb hab hEq
  rw [List.mem_range] at ha hb
  have hv := congrArg Fp61.val hEq
  simp only [Fp61.ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le ha hn),
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hb hn)] at hv
  omega

/-- **`Shape B` Padded Static Lookup Soundness (`shapeB_paddedLookup_mem_sound`)**:
    Even when `tbl.entries` contains duplicate padded rows (`¬ tbl.entries.Nodup`), passing
    `checkShapeBAt` on `S` (`|T| + |Q| < |S|`) with total multiplicity `sumNatList wit.mult < p61`
    forces every query `q ∈ queries` to belong to `tbl.entries` AND pins the summed multiplicity
    across duplicate copies of each distinct entry `t ∈ tbl.entries` to `queries.count t`. -/
theorem shapeB_paddedLookup_mem_sound (tbl : StaticLookupTable) (wit : StaticLookupMultWitness)
    (queries S : List Fp61) (hS : S.Nodup)
    (hQLt : queries.length < p61)
    (hSumLt : sumNatList wit.mult < p61)
    (hPoolLt : 2 * tbl.entries.length + queries.length < p61)
    (hBound : tbl.entries.length + queries.length < S.length)
    (hCheck : ∀ γ ∈ S, checkShapeBAt tbl wit queries γ = true) :
    (∀ q ∈ queries, q ∈ tbl.entries) ∧
    (∀ t ∈ tbl.entries, sumMultFor (tbl.entries.zip wit.mult) t = queries.count t) := by
  obtain ⟨γ₀, hγ₀⟩ : ∃ γ₀, γ₀ ∈ S := by
    cases S with
    | nil => simp at hBound
    | cons x _ => exact ⟨x, List.mem_cons_self⟩
  have h0 := hCheck γ₀ hγ₀
  simp only [checkShapeBAt, Bool.and_eq_true, decide_eq_true_eq] at h0
  have hLenM : wit.mult.length = tbl.entries.length := h0.1.1
  let pairs := tbl.entries.zip wit.mult
  have hPairsLen : pairs.length = tbl.entries.length := by simp [pairs, hLenM]
  have hPairsFst : pairs.map Prod.fst = tbl.entries := zip_fst_of_len tbl.entries wit.mult hLenM
  -- 1. Polynomial identity `n_pairs * d_Q = n_Q * d_pairs` holds at ALL `γ : Fp61`:
  let lhsP := (logUpTablePoly pairs).1.mul (logUpQueryPoly queries).2
  let rhsP := (logUpQueryPoly queries).1.mul (logUpTablePoly pairs).2
  have hDegSub : (lhsP.sub rhsP).coeffs.length ≤ (tbl.entries.length + queries.length) + 1 := by
    have hSubL := UniPoly.subCoeffs_length_le lhsP.coeffs rhsP.coeffs
    have h1 := logUpTablePoly_num_length pairs
    have h2 : (logUpQueryPoly queries).2.coeffs.length = queries.length + 1 := by
      rw [logUpQueryPoly_den_eq_charPoly, charPoly_length]
    have hLhsL : lhsP.coeffs.length ≤ tbl.entries.length + queries.length :=
      UniPoly.mulCoeffs_length_le (A := tbl.entries.length) (B := queries.length)
        (by omega) (by omega)
    have h3 := logUpQueryPoly_num_length queries
    have h4 : (logUpTablePoly pairs).2.coeffs.length = tbl.entries.length + 1 := by
      rw [logUpTablePoly_den_eq_charPoly, hPairsFst, charPoly_length]
    have hRhsL : rhsP.coeffs.length ≤ queries.length + tbl.entries.length :=
      UniPoly.mulCoeffs_length_le (A := queries.length) (B := tbl.entries.length)
        (by omega) (by omega)
    dsimp only [UniPoly.sub]; omega
  have hAllEq : ∀ γ : Fp61, lhsP.eval γ = rhsP.eval γ := by
    have hZeroDiff := polyZeroEq_of_eval_zero_diff (tbl.entries.length + queries.length) S hS hDegSub hBound
      (fun γ hγ => by
        have hc := hCheck γ hγ
        simp only [checkShapeBAt, Bool.and_eq_true, decide_eq_true_eq] at hc
        have hc2 := hc.2
        unfold clearedLogUpIdentity at hc2
        simpa only [lhsP, rhsP, pairs, UniPoly.eval_mul] using hc2)
    exact polyZeroEq_eval hZeroDiff
  -- 2. Deduplicated table `K` and summed multiplicities `M_K`:
  let K := dedupFp61 tbl.entries
  let M_K := K.map (sumMultFor pairs)
  have hKNd : K.Nodup := dedupFp61_nodup tbl.entries
  have hKLen : K.length ≤ tbl.entries.length := dedupFp61_length_le tbl.entries
  have hCovK : ∀ p ∈ pairs, p.1 ∈ K := by
    intro p hp
    have hMemT : p.1 ∈ tbl.entries := hPairsFst ▸ List.mem_map_of_mem hp
    exact (mem_dedupFp61 tbl.entries p.1).mpr hMemT
  -- 3. Sample pool `outTbl` disjoint from `tbl.entries` of size `> K.length + queries.length`:
  let poolN := tbl.entries.length + K.length + queries.length + 1
  let pool := (List.range poolN).map Fp61.ofNat
  have hPoolNd : pool.Nodup := nodup_map_fp61_range poolN (by omega)
  let inPred : Fp61 → Bool := fun γ => decide (γ ∈ tbl.entries)
  let outTbl := pool.filter (fun γ => !inPred γ)
  have hOutNd : outTbl.Nodup := nodup_filter _ hPoolNd
  have hInLeK : (pool.filter inPred).length ≤ K.length :=
    nodup_sublist_len_le _ K (nodup_filter _ hPoolNd) fun x hx =>
      (mem_dedupFp61 tbl.entries x).mpr (of_decide_eq_true (List.mem_filter.mp hx).2)
  have hPart := filter_compl_length inPred pool
  have hPoolLen : pool.length = poolN := by simp [pool]
  have hOutGt : K.length + queries.length < outTbl.length := by
    dsimp only [outTbl]; omega
  -- 4. Every `γ ∈ outTbl` has `γ ∉ tbl.entries`, so `(charPoly tbl.entries).eval γ ≠ 0` and cancels:
  have hIdK : ∀ γ ∈ outTbl, clearedLogUpIdentity K M_K queries γ := by
    intro γ hγ
    have hNotIn : γ ∉ tbl.entries := by
      have hf := (List.mem_filter.mp hγ).2
      simpa [inPred] using hf
    have hDenEq : (logUpTablePoly pairs).2 = charPoly tbl.entries := by
      rw [logUpTablePoly_den_eq_charPoly, hPairsFst]
    have hDenNz : (logUpTablePoly pairs).2.eval γ ≠ CommRingOps.zero := by
      rw [hDenEq]; exact charPoly_eval_ne_zero_of_not_mem hNotIn
    have hCross := logUpTablePoly_dedup_cross γ hKNd pairs hCovK
    have hOrig := hAllEq γ
    simp only [lhsP, rhsP, UniPoly.eval_mul] at hOrig
    have hZipMK : K.zip M_K = K.map (fun k => (k, sumMultFor pairs k)) := zip_map_self_ir _ K
    have hDenMK : (logUpTablePoly (K.zip M_K)).2 = charPoly K := by
      rw [hZipMK, logUpTablePoly_den_eq_charPoly]; congr 1; simp [Function.comp_def]
    unfold clearedLogUpIdentity; dsimp only
    rw [hDenMK, hZipMK]
    apply LawfulIntegralDomain.mul_left_cancel hDenNz
    calc CommRingOps.mul ((logUpTablePoly pairs).2.eval γ)
           (CommRingOps.mul ((logUpTablePoly (K.map fun k => (k, sumMultFor pairs k))).1.eval γ)
             ((logUpQueryPoly queries).2.eval γ))
      _ = CommRingOps.mul
            (CommRingOps.mul ((logUpTablePoly (K.map fun k => (k, sumMultFor pairs k))).1.eval γ)
              ((logUpTablePoly pairs).2.eval γ))
            ((logUpQueryPoly queries).2.eval γ) := by
          rw [← LawfulCommRing.mul_assoc,
              LawfulCommRing.mul_comm ((logUpTablePoly pairs).2.eval γ)]
      _ = CommRingOps.mul
            (CommRingOps.mul ((logUpTablePoly pairs).1.eval γ) ((charPoly K).eval γ))
            ((logUpQueryPoly queries).2.eval γ) := by rw [← hCross]
      _ = CommRingOps.mul
            (CommRingOps.mul ((logUpTablePoly pairs).1.eval γ) ((logUpQueryPoly queries).2.eval γ))
            ((charPoly K).eval γ) := by
          rw [LawfulCommRing.mul_assoc,
              LawfulCommRing.mul_comm ((charPoly K).eval γ) ((logUpQueryPoly queries).2.eval γ),
              ← LawfulCommRing.mul_assoc]
      _ = CommRingOps.mul
            (CommRingOps.mul ((logUpQueryPoly queries).1.eval γ) ((logUpTablePoly pairs).2.eval γ))
            ((charPoly K).eval γ) := by rw [hOrig]
      _ = CommRingOps.mul ((logUpTablePoly pairs).2.eval γ)
            (CommRingOps.mul ((logUpQueryPoly queries).1.eval γ) ((charPoly K).eval γ)) := by
          rw [LawfulCommRing.mul_comm ((logUpQueryPoly queries).1.eval γ) ((logUpTablePoly pairs).2.eval γ),
              LawfulCommRing.mul_assoc]
  have hMKLt : ∀ m ∈ M_K, m < p61 := by
    intro m hm
    rcases List.mem_map.mp hm with ⟨k, _, rfl⟩
    exact Nat.lt_of_le_of_lt (sumMultFor_le_sumNatList tbl.entries wit.mult k) hSumLt
  obtain ⟨hSubK, hCountsK⟩ := clearedLogUp_fp61_sound K M_K queries outTbl hOutNd hKNd
    (by simp [M_K]) hQLt hMKLt hOutGt hIdK
  refine ⟨fun q hq => (mem_dedupFp61 tbl.entries q).mp (hSubK q hq), fun t ht => ?_⟩
  have htK : t ∈ K := (mem_dedupFp61 tbl.entries t).mpr ht
  obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp htK
  have hc := hCountsK idx hidx (by simp [M_K, hidx])
  simp only [M_K, List.getElem_map, hget] at hc
  exact hc

/-! ## 2. Law `L0` + Wide-Anchor & Caller-VK Binding (`splice_fails_bound` + `Wound #22`) -/

/-- Full-width 400-bit (`TurboSHAKE400` / 8-limb) cryptographic anchor—never projected to lane 0! -/
structure WideAnchor where
  lanes : List UInt64
  deriving DecidableEq, Repr

/-- Proof envelope carrying the prover's claimed VK, claimed content commitment, and witness. -/
structure BoundEnvelope (W : Type) where
  envelopeVk : WideAnchor
  envelopeCommit : WideAnchor
  witness : W
  deriving DecidableEq, Repr

/-- Constructive `Type`-valued concrete collision pair (`fst ≠ snd` with `commitFn fst = commitFn snd`).
    Replaces existential `Prop`-disjuncts with explicit extractable collision witnesses in `Type`. -/
structure ConcreteCollision {P A : Type} (commitFn : P → A) : Type where
  fst : P
  snd : P
  ne : fst ≠ snd
  eq_digest : commitFn fst = commitFn snd
  deriving DecidableEq, Repr

/-- **Law `L0` + `Wound #22` Canonical Envelope Verifier**:
    1. Checks `env.envelopeVk == expectedVk` against **caller-supplied** `expectedVk` (never self-anchored!),
    2. Checks full `WideAnchor` equality `env.envelopeCommit == expectedCommit` AND `commitFn payload == expectedCommit`
       (never projected to `lanes[0]`, never unbound from `payload`!),
    3. Checks the relation verifier `checkRel expectedVk expectedCommit witness`. -/
def verifyBoundEnvelope {P W : Type}
    (expectedVk : WideAnchor)
    (expectedCommit : WideAnchor)
    (commitFn : P → WideAnchor)
    (checkRel : WideAnchor → WideAnchor → W → Bool)
    (payload : P)
    (env : BoundEnvelope W) : Bool :=
  (env.envelopeVk == expectedVk) &&
  (env.envelopeCommit == expectedCommit) &&
  (commitFn payload == expectedCommit) &&
  checkRel expectedVk expectedCommit env.witness

theorem verifyBoundEnvelope_sound {P W : Type}
    {expectedVk expectedCommit : WideAnchor}
    {commitFn : P → WideAnchor}
    {checkRel : WideAnchor → WideAnchor → W → Bool}
    {payload : P} {env : BoundEnvelope W}
    (h : verifyBoundEnvelope expectedVk expectedCommit commitFn checkRel payload env = true) :
    env.envelopeVk = expectedVk ∧
    env.envelopeCommit = expectedCommit ∧
    commitFn payload = expectedCommit ∧
    checkRel expectedVk expectedCommit env.witness = true := by
  simp only [verifyBoundEnvelope, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-- **Layer-1 Ideal Commitment Splice Protection (`splice_fails_bound_ideal`)**:
    Against an ideal / injective commitment table `commitFn`, an envelope accepted for `payload`
    unconditionally rejects every distinct `splicedPayload ≠ payload` (zero collision disjunct). -/
theorem splice_fails_bound_ideal {P W : Type}
    {expectedVk expectedCommit : WideAnchor}
    {commitFn : P → WideAnchor}
    (hInj : ∀ a b : P, commitFn a = commitFn b → a = b)
    {checkRel : WideAnchor → WideAnchor → W → Bool}
    {payload splicedPayload : P} {env : BoundEnvelope W}
    (hAcc : verifyBoundEnvelope expectedVk expectedCommit commitFn checkRel payload env = true)
    (hNe : payload ≠ splicedPayload) :
    verifyBoundEnvelope expectedVk expectedCommit commitFn checkRel splicedPayload env = false := by
  have hs := verifyBoundEnvelope_sound hAcc
  cases hSplice : verifyBoundEnvelope expectedVk expectedCommit commitFn checkRel splicedPayload env with
  | false => rfl
  | true =>
    have hs' := verifyBoundEnvelope_sound hSplice
    exact False.elim (hNe (hInj payload splicedPayload (hs.2.2.1.trans hs'.2.2.1.symm)))

/-- `Type`-valued splice outcome: either the spliced envelope is deterministically rejected (`= false`)
    or a concrete collision pair `(payload, splicedPayload)` on `commitFn` is extracted in `Type`. -/
inductive SpliceVerdict {P W : Type}
    (expectedVk expectedCommit : WideAnchor)
    (commitFn : P → WideAnchor)
    (checkRel : WideAnchor → WideAnchor → W → Bool)
    (splicedPayload : P) (env : BoundEnvelope W) : Type where
  | rejected (hRej : verifyBoundEnvelope expectedVk expectedCommit commitFn checkRel splicedPayload env = false)
  | collision (wit : ConcreteCollision commitFn)

/-- **Computable `Type`-Valued Splice Classifier (`classifySpliceAttempt`)**:
    Given an accepted envelope for `payload` and any `splicedPayload ≠ payload`, deterministically
    produces either a rejection proof or a `ConcreteCollision commitFn` value in `Type`. -/
def classifySpliceAttempt {P W : Type}
    {expectedVk expectedCommit : WideAnchor}
    {commitFn : P → WideAnchor}
    {checkRel : WideAnchor → WideAnchor → W → Bool}
    {payload splicedPayload : P} {env : BoundEnvelope W}
    (hAcc : verifyBoundEnvelope expectedVk expectedCommit commitFn checkRel payload env = true)
    (hNe : payload ≠ splicedPayload) :
    SpliceVerdict expectedVk expectedCommit commitFn checkRel splicedPayload env :=
  match hSplice : verifyBoundEnvelope expectedVk expectedCommit commitFn checkRel splicedPayload env with
  | false => .rejected hSplice
  | true =>
    .collision ⟨payload, splicedPayload, hNe,
      (verifyBoundEnvelope_sound hAcc).2.2.1.trans (verifyBoundEnvelope_sound hSplice).2.2.1.symm⟩

/-- Broken unbound verifier (violating Law `L0`): omits `commitFn payload == expectedCommit`. -/
def brokenUnboundVerify {P W : Type}
    (expectedVk expectedCommit : WideAnchor)
    (checkRel : WideAnchor → WideAnchor → W → Bool)
    (_payload : P) (env : BoundEnvelope W) : Bool :=
  (env.envelopeVk == expectedVk) &&
  (env.envelopeCommit == expectedCommit) &&
  checkRel expectedVk expectedCommit env.witness

/-- `theorem` (`Law L0`): `brokenUnboundVerify` accepts a spliced malicious payload `999` using an
    honest envelope for payload `1`, whereas `verifyBoundEnvelope` rejects it! -/
theorem falsifier_unbound_splice_succeeds :
    let vk : WideAnchor := ⟨[11, 22, 33, 44, 55, 66, 77]⟩
    let commitFn : UInt64 → WideAnchor := fun p => ⟨[p, 1, 2, 3, 4, 5, 6]⟩
    let cGood := commitFn 1
    let env : BoundEnvelope Bool := ⟨vk, cGood, true⟩
    let checkRel := fun (_ _ : WideAnchor) (w : Bool) => w
    brokenUnboundVerify vk cGood checkRel (999 : UInt64) env = true ∧
    verifyBoundEnvelope vk cGood commitFn checkRel (999 : UInt64) env = false := by
  decide

/-- Broken self-anchored VK verifier (`Wound #22b`): reads `vk` from `env.envelopeVk` instead of caller! -/
def brokenSelfAnchoredVkVerify {P W : Type}
    (expectedCommit : WideAnchor) (commitFn : P → WideAnchor)
    (checkRel : WideAnchor → WideAnchor → W → Bool)
    (payload : P) (env : BoundEnvelope W) : Bool :=
  (env.envelopeCommit == expectedCommit) &&
  (commitFn payload == expectedCommit) &&
  checkRel env.envelopeVk expectedCommit env.witness

/-- `theorem` (`Wound #22b`): `brokenSelfAnchoredVkVerify` accepts a foreign circuit `foreignVk ≠ expectedVk`,
    whereas `verifyBoundEnvelope` rejects it! -/
theorem falsifier_self_anchored_vk_forged :
    let expectedVk : WideAnchor := ⟨[101, 102, 103, 104, 105, 106, 107]⟩
    let foreignVk : WideAnchor := ⟨[666, 666, 666, 666, 666, 666, 666]⟩
    let commitFn : UInt64 → WideAnchor := fun p => ⟨[p, 9, 9, 9, 9, 9, 9]⟩
    let c := commitFn 42
    let checkRel := fun (vk _ : WideAnchor) (w : Bool) => (vk == foreignVk) && w
    let forgedEnv : BoundEnvelope Bool := ⟨foreignVk, c, true⟩
    brokenSelfAnchoredVkVerify c commitFn checkRel 42 forgedEnv = true ∧
    verifyBoundEnvelope expectedVk c commitFn checkRel 42 forgedEnv = false := by
  decide

/-- Broken narrow lane-0 projection verifier (`Wound #22a`): compares only `lanes[0]?`! -/
def brokenLane0Verify {P W : Type}
    (expectedVk expectedCommit : WideAnchor) (commitFn : P → WideAnchor)
    (checkRel : WideAnchor → WideAnchor → W → Bool)
    (payload : P) (env : BoundEnvelope W) : Bool :=
  (env.envelopeVk == expectedVk) &&
  (env.envelopeCommit.lanes[0]? == expectedCommit.lanes[0]?) &&
  ((commitFn payload).lanes[0]? == expectedCommit.lanes[0]?) &&
  checkRel expectedVk env.envelopeCommit env.witness

/-- `theorem` (`Wound #22a`): `brokenLane0Verify` conflates two distinct 400-bit anchors that agree on
    lane `0` (`[7, 1, ...]` vs `[7, 999, ...]`), whereas `verifyBoundEnvelope` rejects the forgery! -/
theorem falsifier_narrow_lane0_conflates :
    let vk : WideAnchor := ⟨[1, 2, 3, 4, 5, 6, 7]⟩
    let expectedCommit : WideAnchor := ⟨[7, 1, 0, 0, 0, 0, 0]⟩
    let forgedCommit : WideAnchor := ⟨[7, 999, 0, 0, 0, 0, 0]⟩
    let commitFn : WideAnchor → WideAnchor := id
    let checkRel := fun (_ c : WideAnchor) (w : Bool) => (c == forgedCommit) && w
    let forgedEnv : BoundEnvelope Bool := ⟨vk, forgedCommit, true⟩
    expectedCommit ≠ forgedCommit ∧
    brokenLane0Verify vk expectedCommit commitFn checkRel forgedCommit forgedEnv = true ∧
    verifyBoundEnvelope vk expectedCommit commitFn checkRel forgedCommit forgedEnv = false := by
  decide

/-! ## 3. Generic Step/Rewrite Bridge (`ChainCert R start goal ↔ ReflTransGen R start goal`) -/

/-- Constructive reflexive-transitive closure of a binary step relation `R : α → α → Prop`. -/
inductive ReflTransGen {α : Type} (R : α → α → Prop) : α → α → Prop where
  | refl (a : α) : ReflTransGen R a a
  | head {a b c : α} : R a b → ReflTransGen R b c → ReflTransGen R a c

theorem ReflTransGen.trans {α : Type} {R : α → α → Prop} {a b c : α}
    (h1 : ReflTransGen R a b) (h2 : ReflTransGen R b c) : ReflTransGen R a c := by
  induction h1 with
  | refl _ => exact h2
  | head hab _ ih => exact .head hab (ih h2)

theorem ReflTransGen.tail {α : Type} {R : α → α → Prop} {a b c : α}
    (h1 : ReflTransGen R a b) (hbc : R b c) : ReflTransGen R a c :=
  h1.trans (.head hbc (.refl c))

/-- Executable step-chain verifier checking `start = x₀ → x₁ → ... → xₖ = goal`. -/
def checkStepChain {α : Type} [DecidableEq α] (stepOk : α → α → Bool)
    (cur goal : α) : List α → Bool
  | [] => decide (cur = goal)
  | next :: rest => stepOk cur next && checkStepChain stepOk next goal rest

theorem checkStepChain_sound {α : Type} [DecidableEq α] {stepOk : α → α → Bool}
    {cur goal : α} {chain : List α}
    (h : checkStepChain stepOk cur goal chain = true) :
    ReflTransGen (fun x y => stepOk x y = true) cur goal := by
  induction chain generalizing cur with
  | nil =>
    simp only [checkStepChain, decide_eq_true_eq] at h
    subst h
    exact .refl cur
  | cons next rest ih =>
    simp only [checkStepChain, Bool.and_eq_true] at h
    exact .head h.1 (ih h.2)

theorem checkStepChain_complete {α : Type} [DecidableEq α] {stepOk : α → α → Bool}
    {start goal : α}
    (h : ReflTransGen (fun x y => stepOk x y = true) start goal) :
    ∃ chain : List α, checkStepChain stepOk start goal chain = true := by
  induction h with
  | refl a => exact ⟨[], by simp [checkStepChain]⟩
  | @head a b c hab _ ih =>
    obtain ⟨chain, hch⟩ := ih
    exact ⟨b :: chain, by simp [checkStepChain, hab, hch]⟩

/-- **Generic Step/Rewrite Bridge (`chainCert_iff_reflTransGen`)**:
    Checkable step-chain certificates characterize `ReflTransGen` for ANY decidable rewrite relation! -/
theorem chainCert_iff_reflTransGen {α : Type} [DecidableEq α]
    (stepOk : α → α → Bool) (start goal : α) :
    (∃ chain : List α, checkStepChain stepOk start goal chain = true) ↔
      ReflTransGen (fun x y => stepOk x y = true) start goal :=
  ⟨fun ⟨_, h⟩ => checkStepChain_sound h, checkStepChain_complete⟩

/-- `theorem`: A rewrite chain with an invalid intermediate step is rejected! -/
theorem falsifier_broken_chain_step_rejected :
    let stepOk := fun (x y : Nat) => decide (y = x + 1)
    checkStepChain stepOk 0 3 [1, 99, 3] = false := by
  decide

end Dsig.Piop
