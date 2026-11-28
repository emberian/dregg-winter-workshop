import Dsig.Ir.UnifiedSatAndDcbor

/-! # `Dsig.Ir.LogUpBridge` — Reusable `Shape B` `LogUp` Soundness & Completeness on `CanonicalDescriptor`

Provides general row-extraction soundness (`logupPullSat_sound_row`) and honest-multiplicity
completeness (`logupPullSat_complete_of_rawRows`) for arbitrary arity `EmitLogUpPull` constraints
with boolean (`0`/`1`) selectors on `CanonicalDescriptor`.
-/
namespace Dsig.Ir

open Dsig.Piop

set_option autoImplicit false
attribute [local instance high] instBEqOfDecidableEq

theorem fp61_ofNat_inj_lt {a b : Nat} (ha : a < p61) (hb : b < p61)
    (h : Fp61.ofNat a = Fp61.ofNat b) : a = b := by
  have hv := congrArg Fp61.val h
  simp only [Fp61.ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv
  exact hv

theorem shiftLeft_one_pos : ∀ k : Nat, 1 ≤ 1 <<< k
  | 0 => by decide
  | k + 1 => by
    have ih := shiftLeft_one_pos k
    have hEq : (1 <<< (k + 1)) = (1 <<< k) * 2 := by simp [Nat.shiftLeft_eq, Nat.pow_succ]
    omega

theorem perm_of_count_eq {α : Type} [DecidableEq α] :
    ∀ {xs ys : List α}, (∀ a, xs.count a = ys.count a) → xs.Perm ys
  | [], ys, h => by
    cases ys with
    | nil => exact .nil
    | cons y _ => have := h y; simp at this
  | x :: xs, ys, h => by
    have hxPos : 0 < ys.count x := by rw [← h x]; simp
    have hxMem : x ∈ ys := List.count_pos_iff.mp hxPos
    have hPermY := perm_extract hxMem
    have ih := perm_of_count_eq (xs := xs) (ys := ys.erase x) fun a => by
      have hc := hPermY.count_eq (a := a)
      have ha := h a
      simp only [List.count_cons] at hc ha
      by_cases hax : a = x <;> simp [hax] at hc ha <;> omega
    exact (ih.cons x).trans hPermY.symm

theorem tupleWeightSum_zero_of_no_match :
    ∀ (entries : List (Fp61 × List Fp61)) (tup : List Fp61),
      (∀ e ∈ entries, e.2 = tup → e.1 = Fp61.ofNat 0) →
      tupleWeightSum entries tup = Fp61.ofNat 0
  | [], _, _ => rfl
  | (wt, t) :: rest, tup, hNo => by
    have ih := tupleWeightSum_zero_of_no_match rest tup (fun e he => hNo e (List.mem_cons_of_mem _ he))
    simp only [tupleWeightSum, ih, LawfulCommRing.add_zero]
    by_cases ht : t = tup
    · subst ht; simp [hNo (wt, t) List.mem_cons_self rfl]
    · simp [ht]

theorem tupleWeightSum_bool_map {α : Type} (sel : α → Fp61) (f : α → List Fp61) :
    ∀ (xs : List α) (tup : List Fp61),
      (∀ x ∈ xs, sel x = Fp61.ofNat 0 ∨ sel x = Fp61.ofNat 1) →
      tupleWeightSum (xs.map fun x => (sel x, f x)) tup =
        Fp61.ofNat ((xs.filter fun x => sel x == Fp61.ofNat 1 && f x == tup).length)
  | [], _, _ => rfl
  | x :: xs, tup, hBool => by
    have ih := tupleWeightSum_bool_map sel f xs tup (fun y hy => hBool y (List.mem_cons_of_mem x hy))
    simp only [List.map_cons, tupleWeightSum, ih, List.filter]
    rcases hBool x List.mem_cons_self with h0 | h1
    · have h0ne1 : (Fp61.ofNat 0 == Fp61.ofNat 1) = false := by decide
      simp only [h0, h0ne1, Bool.false_and, ↓reduceIte]
      cases (f x == tup) <;> simp [LawfulCommRing.zero_add]
    · simp only [h1, beq_self_eq_true, Bool.true_and]
      by_cases hx : f x = tup
      · simp only [hx, beq_self_eq_true, ↓reduceIte, List.length_cons]
        rw [Nat.add_comm _ 1, Fp61.ofNat_add_ring]
      · simp [beq_eq_false_iff_ne.mpr hx, LawfulCommRing.zero_add]

/-- **General `Shape B` `LogUp` Soundness (`logupPullSat_sound_row`)**:
    Whenever `logupPullSat d pub w p = true` and `1 <<< src.logRows < p61`, every active source row
    `r < 1 <<< src.logRows` (`selector = 1`) matches some target row `j < 1 <<< tgt.logRows` with
    nonzero multiplicity! -/
theorem logupPullSat_sound_row {d : CanonicalDescriptor} {pub : PublicAssign d} {w : WitnessAssign d}
    {p : EmitLogUpPull} {src tgt : EmitTable}
    (hSrc : d.tables.find? (fun t => t.name == p.source) = some src)
    (hTgt : d.tables.find? (fun t => t.name == p.target) = some tgt)
    (hSrcLt : (1 <<< src.logRows) < p61)
    (hSat : logupPullSat d pub w p = true)
    (r : Nat) (hr : r < 1 <<< src.logRows)
    (hActive : evalEmitExpr (evalEmitColAt pub w src r) p.selector = Fp61.ofNat 1) :
    ∃ j < 1 <<< tgt.logRows,
      evalEmitTuple (evalEmitColAt pub w tgt j) p.targetTuple =
        evalEmitTuple (evalEmitColAt pub w src r) p.sourceTuple ∧
      evalEmitExpr (evalEmitColAt pub w tgt j) (.col p.multiplicity) ≠ Fp61.ofNat 0 := by
  unfold logupPullSat at hSat
  rw [hSrc, hTgt] at hSat
  dsimp only at hSat
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hSat
  let selF (i : Nat) := evalEmitExpr (evalEmitColAt pub w src i) p.selector
  let tupS (i : Nat) := evalEmitTuple (evalEmitColAt pub w src i) p.sourceTuple
  let multT (j : Nat) := evalEmitExpr (evalEmitColAt pub w tgt j) (.col p.multiplicity)
  let tupT (j : Nat) := evalEmitTuple (evalEmitColAt pub w tgt j) p.targetTuple
  let srcEntries := (List.range (1 <<< src.logRows)).map fun i => (selF i, tupS i)
  let tgtEntries := (List.range (1 <<< tgt.logRows)).map fun j => (multT j, tupT j)
  have hBool : ∀ i ∈ List.range (1 <<< src.logRows), selF i = Fp61.ofNat 0 ∨ selF i = Fp61.ofNat 1 := by
    intro i hi
    have hb := hSat.1 (selF i, tupS i) (List.mem_map.mpr ⟨i, hi, rfl⟩)
    simpa only [Bool.or_eq_true, beq_iff_eq] using hb
  have hMemR : (selF r, tupS r) ∈ srcEntries ++ tgtEntries :=
    List.mem_append.mpr (.inl (List.mem_map.mpr ⟨r, List.mem_range.mpr hr, rfl⟩))
  have hWeightEq : tupleWeightSum srcEntries (tupS r) = tupleWeightSum tgtEntries (tupS r) :=
    hSat.2 (selF r, tupS r) hMemR
  have hSrcSum := tupleWeightSum_bool_map selF tupS (List.range (1 <<< src.logRows)) (tupS r) hBool
  let filt := (List.range (1 <<< src.logRows)).filter (fun i => selF i == Fp61.ofNat 1 && tupS i == tupS r)
  have hCntPos : 1 ≤ filt.length := by
    have hm : r ∈ filt := List.mem_filter.mpr
      ⟨List.mem_range.mpr hr, Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr hActive, beq_self_eq_true _⟩⟩
    cases hf : filt with
    | nil => rw [hf] at hm; cases hm
    | cons _ _ => simp
  have hCntLe : filt.length ≤ 1 <<< src.logRows := by
    have hl := List.length_filter_le
      (fun i => selF i == Fp61.ofNat 1 && tupS i == tupS r) (List.range (1 <<< src.logRows))
    rwa [List.length_range] at hl
  have hTgtNz : tupleWeightSum tgtEntries (tupS r) ≠ Fp61.ofNat 0 := by
    rw [← hWeightEq, hSrcSum]
    intro hZero
    have := fp61_ofNat_inj_lt (by omega : filt.length < p61) (by decide : 0 < p61) hZero
    omega
  cases hFind : (List.range (1 <<< tgt.logRows)).find?
      (fun j => tupT j == tupS r && !(multT j == Fp61.ofNat 0)) with
  | some j =>
    have hMem := List.mem_range.mp (List.mem_of_find?_eq_some hFind)
    have hPred := List.find?_some hFind
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, beq_eq_false_iff_ne] at hPred
    exact ⟨j, hMem, hPred.1, hPred.2⟩
  | none =>
    exfalso
    apply hTgtNz
    apply tupleWeightSum_zero_of_no_match
    intro e he hEqT
    rcases List.mem_map.mp he with ⟨j, hj, rfl⟩
    have hNo := List.find?_eq_none.mp hFind j hj
    simp only [hEqT, beq_self_eq_true, Bool.true_and, Bool.not_not, beq_iff_eq] at hNo
    exact Decidable.byContradiction fun hNe => hNo (Bool.eq_false_iff.mpr fun hT => hNe hT)

/-- **General `Shape B` `LogUp` Completeness (`logupPullSat_complete_of_rawRows`)**:
    When `rawRows` is a `Nodup` prefix of target tuples (`rawRows.length ≤ 1 <<< tgt.logRows`),
    honest row counts on `j < rawRows.length` and `0` on `j ≥ rawRows.length` satisfy `logupPullSat`! -/
theorem logupPullSat_complete_of_rawRows {d : CanonicalDescriptor} {pub : PublicAssign d} {w : WitnessAssign d}
    {p : EmitLogUpPull} {src tgt : EmitTable} (rawRows : List (List Fp61))
    (hSrc : d.tables.find? (fun t => t.name == p.source) = some src)
    (hTgt : d.tables.find? (fun t => t.name == p.target) = some tgt)
    (hNd : rawRows.Nodup)
    (hFit : rawRows.length ≤ 1 <<< tgt.logRows)
    (hTgtRow : ∀ (j : Nat) (hj : j < rawRows.length),
      evalEmitTuple (evalEmitColAt pub w tgt j) p.targetTuple = rawRows[j])
    (hTgtMult : ∀ j < 1 <<< tgt.logRows,
      evalEmitExpr (evalEmitColAt pub w tgt j) (.col p.multiplicity) =
        if hj : j < rawRows.length then
          Fp61.ofNat (((List.range (1 <<< src.logRows)).filter fun i =>
            evalEmitExpr (evalEmitColAt pub w src i) p.selector == Fp61.ofNat 1 &&
            evalEmitTuple (evalEmitColAt pub w src i) p.sourceTuple == rawRows[j]).length)
        else Fp61.ofNat 0)
    (hBool : ∀ r < 1 <<< src.logRows,
      evalEmitExpr (evalEmitColAt pub w src r) p.selector = Fp61.ofNat 0 ∨
      evalEmitExpr (evalEmitColAt pub w src r) p.selector = Fp61.ofNat 1)
    (hInRaw : ∀ r < 1 <<< src.logRows,
      evalEmitExpr (evalEmitColAt pub w src r) p.selector = Fp61.ofNat 1 →
      evalEmitTuple (evalEmitColAt pub w src r) p.sourceTuple ∈ rawRows) :
    logupPullSat d pub w p = true := by
  unfold logupPullSat
  rw [hSrc, hTgt]
  dsimp only
  let selF (i : Nat) := evalEmitExpr (evalEmitColAt pub w src i) p.selector
  let tupS (i : Nat) := evalEmitTuple (evalEmitColAt pub w src i) p.sourceTuple
  let multT (j : Nat) := evalEmitExpr (evalEmitColAt pub w tgt j) (.col p.multiplicity)
  let tupT (j : Nat) := evalEmitTuple (evalEmitColAt pub w tgt j) p.targetTuple
  rw [Bool.and_eq_true]
  refine ⟨?_, ?_⟩
  · rw [List.all_eq_true]
    rintro ⟨wt, _⟩ he
    rcases List.mem_map.mp he with ⟨r, hr, rfl⟩
    rcases hBool r (List.mem_range.mp hr) with h0 | h1 <;> simp [h0, h1]
  · rw [List.all_eq_true]
    rintro ⟨_, tup⟩ _
    rw [beq_iff_eq,
        tupleWeightSum_bool_map selF tupS _ tup (fun i hi => hBool i (List.mem_range.mp hi))]
    cases hFind : (List.range rawRows.length).find? (fun j => tupT j == tup) with
    | some j₀ =>
      have hj₀ : j₀ < rawRows.length := List.mem_range.mp (List.mem_of_find?_eq_some hFind)
      have hj₀Eq : tupT j₀ = tup := beq_iff_eq.mp (List.find?_some hFind)
      subst hj₀Eq
      have hSingle : ∀ (ks : List Nat), ks.Nodup → (∀ k ∈ ks, k < 1 <<< tgt.logRows) →
          tupleWeightSum (ks.map fun j => (multT j, tupT j)) (tupT j₀) =
            if j₀ ∈ ks then multT j₀ else Fp61.ofNat 0 := by
        intro ks; induction ks with
        | nil => intros; rfl
        | cons k rest ih =>
          intro hNdK hBndK
          rw [List.nodup_cons] at hNdK
          simp only [List.map_cons, tupleWeightSum,
            ih hNdK.2 (fun x hx => hBndK x (List.mem_cons_of_mem k hx)), List.mem_cons]
          by_cases hkj : k = j₀
          · subst hkj; simp [hNdK.1, LawfulCommRing.add_zero]
          · simp only [hkj, false_or]
            by_cases hEqK : tupT k = tupT j₀
            · have hkGe : ¬ k < rawRows.length := fun hkLt => by
                have hRawEq : rawRows[k] = rawRows[j₀] :=
                  (hTgtRow k hkLt).symm.trans (hEqK.trans (hTgtRow j₀ hj₀))
                exact hkj ((List.Nodup.getElem_inj_iff hNd).mp hRawEq)
              have hZeroM : multT k = Fp61.ofNat 0 := by
                rw [hTgtMult k (hBndK k List.mem_cons_self), dite_eq_right hkGe]
              simp [hEqK, hZeroM, LawfulCommRing.zero_add]
            · simp [beq_eq_false_iff_ne.mpr hEqK, LawfulCommRing.zero_add]
      rw [hSingle (List.range (1 <<< tgt.logRows)) List.nodup_range (fun k hk => List.mem_range.mp hk)]
      have hj₀Mem : j₀ ∈ List.range (1 <<< tgt.logRows) := List.mem_range.mpr (by omega)
      simp only [hj₀Mem, ↓reduceIte, multT, hTgtMult j₀ (by omega), dite_eq_left hj₀, tupT, hTgtRow j₀ hj₀]
    | none =>
      have hFiltNil : ((List.range (1 <<< src.logRows)).filter fun i =>
          selF i == Fp61.ofNat 1 && tupS i == tup) = [] := by
        rw [List.filter_eq_nil_iff]
        intro r hr hAnd
        simp only [Bool.and_eq_true, beq_iff_eq] at hAnd
        have hMem := hInRaw r (List.mem_range.mp hr) hAnd.1
        obtain ⟨j, hj, hGet⟩ := List.mem_iff_getElem.mp hMem
        have hTgtJ : tupT j = tup := (hTgtRow j hj).trans (hGet.trans hAnd.2)
        exact List.find?_eq_none.mp hFind j (List.mem_range.mpr hj) (beq_iff_eq.mpr hTgtJ)
      rw [hFiltNil, List.length_nil]
      symm
      apply tupleWeightSum_zero_of_no_match
      intro e he hEqT
      rcases List.mem_map.mp he with ⟨j, hj, rfl⟩
      by_cases hjRaw : j < rawRows.length
      · exact absurd (beq_iff_eq.mpr hEqT) (List.find?_eq_none.mp hFind j (List.mem_range.mpr hjRaw))
      · dsimp only [multT]
        rw [hTgtMult j (List.mem_range.mp hj), dite_eq_right hjRaw]

end Dsig.Ir
