import Dsig.Ir.UnifiedSatAndDcbor

/-! # `Dsig.Ir.LogUpBridge` — Reusable `Shape B` `LogUp` Soundness & Completeness on `CanonicalDescriptor`

Provides general row-extraction soundness (`logupPullSat_sound_row`) and honest-multiplicity
completeness (`logupPullSat_complete_of_rawRows`) for arbitrary arity `EmitLogUpPull` constraints
with boolean (`0`/`1`) selectors on `CanonicalDescriptor`.
-/
namespace Dsig.Ir

open Dsig.Piop

set_option autoImplicit false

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

@[simp] theorem fp61_add_ofNat_zero (a : Fp61) :
    CommRingOps.add a (Fp61.ofNat 0) = a :=
  LawfulCommRing.add_zero a

@[simp] theorem fp61_ofNat_zero_add (a : Fp61) :
    CommRingOps.add (Fp61.ofNat 0) a = a :=
  LawfulCommRing.zero_add a

theorem nodup_getElem_inj {α : Type} {xs : List α} (hNd : xs.Nodup)
    {i j : Nat} (hi : i < xs.length) (hj : j < xs.length) (hEq : xs[i] = xs[j]) : i = j := by
  induction xs generalizing i j with
  | nil => cases hi
  | cons a as ih =>
    rw [List.nodup_cons] at hNd
    cases i <;> cases j
    · rfl
    · exfalso; simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hEq
      exact hNd.1 (hEq ▸ List.getElem_mem _)
    · exfalso; simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hEq
      exact hNd.1 (hEq.symm ▸ List.getElem_mem _)
    · simp only [List.getElem_cons_succ] at hEq
      exact congrArg Nat.succ (ih hNd.2 (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) hEq)

theorem list_ofNat_inj :
    ∀ {xs ys : List Nat},
      (∀ x ∈ xs, x < p61) → (∀ y ∈ ys, y < p61) →
      xs.map Fp61.ofNat = ys.map Fp61.ofNat → xs = ys
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by cases h
  | _ :: _, [], _, _, h => by cases h
  | x :: xs, y :: ys, hx, hy, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [fp61_ofNat_inj_lt (hx x List.mem_cons_self) (hy y List.mem_cons_self) h.1,
      list_ofNat_inj (fun a ha => hx a (List.mem_cons_of_mem x ha))
        (fun b hb => hy b (List.mem_cons_of_mem y hb)) h.2]

theorem nodup_append_of_disj {α : Type} {l₁ l₂ : List α}
    (h₁ : l₁.Nodup) (h₂ : l₂.Nodup) (hDisj : ∀ x, x ∈ l₁ → x ∈ l₂ → False) :
    (l₁ ++ l₂).Nodup :=
  List.nodup_append.mpr ⟨h₁, h₂, fun x hx _ hy hxy => hDisj x hx (hxy ▸ hy)⟩

theorem nodup_map_inj_on {α β : Type} (f : α → β) :
    ∀ {xs : List α}, xs.Nodup →
      (∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b) →
      (xs.map f).Nodup
  | [], _, _ => .nil
  | x :: xs, hNd, hInj => by
    rw [List.nodup_cons] at hNd
    simp only [List.map_cons, List.nodup_cons, List.mem_map]
    refine ⟨fun ⟨y, hy, hEq⟩ => hNd.1 (hInj y (List.mem_cons_of_mem x hy) x List.mem_cons_self hEq ▸ hy),
      nodup_map_inj_on f hNd.2 (fun a ha b hb => hInj a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb))⟩

theorem nodup_filterMap_inj {α β : Type} (f : α → Option β) :
    ∀ {xs : List α}, xs.Nodup →
      (∀ a ∈ xs, ∀ b ∈ xs, ∀ y, f a = some y → f b = some y → a = b) →
      (xs.filterMap f).Nodup
  | [], _, _ => .nil
  | x :: xs, hNd, hInj => by
    rw [List.nodup_cons] at hNd
    have ih := nodup_filterMap_inj f hNd.2
      (fun a ha b hb y h1 h2 => hInj a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb) y h1 h2)
    cases hx : f x with
    | none => simpa [List.filterMap, hx] using ih
    | some y =>
      simp only [List.filterMap, hx, List.nodup_cons, List.mem_filterMap]
      refine ⟨fun ⟨b, hb, hbEq⟩ => hNd.1 (hInj b (List.mem_cons_of_mem x hb) x List.mem_cons_self y hbEq hx ▸ hb), ih⟩

theorem nodup_flatMap_inj {α β : Type} (f : α → List β) :
    ∀ {xs : List α}, xs.Nodup →
      (∀ a ∈ xs, (f a).Nodup) →
      (∀ a ∈ xs, ∀ b ∈ xs, ∀ y, y ∈ f a → y ∈ f b → a = b) →
      (xs.flatMap f).Nodup
  | [], _, _, _ => .nil
  | x :: xs, hNd, hSub, hDisj => by
    rw [List.nodup_cons] at hNd
    exact nodup_append_of_disj
      (hSub x List.mem_cons_self)
      (nodup_flatMap_inj f hNd.2 (fun a ha => hSub a (List.mem_cons_of_mem x ha))
        (fun a ha b hb y m1 m2 => hDisj a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb) y m1 m2))
      (fun y hyx hyRest => by
        rcases List.mem_flatMap.mp hyRest with ⟨b, hb, hyb⟩
        exact hNd.1 (hDisj b (List.mem_cons_of_mem x hb) x List.mem_cons_self y hyb hyx ▸ hb))

theorem perm_extract_beq {α : Type} [DecidableEq α] [BEq α] [LawfulBEq α] {a : α} {l : List α}
    (hm : a ∈ l) : l.Perm (a :: l.erase a) := by
  induction l with
  | nil => cases hm
  | cons b bs ih =>
    by_cases he : b = a
    · subst he; simp [List.erase_cons_head]
    · have hbf : ¬ (b == a) = true := by rw [Bool.not_eq_true]; exact beq_eq_false_iff_ne.mpr he
      rw [List.erase_cons_tail hbf]
      exact ((ih ((List.mem_cons.mp hm).resolve_left (Ne.symm he))).cons b).trans (.swap a b _)

theorem perm_of_count_eq {α : Type} [DecidableEq α] [BEq α] [LawfulBEq α] :
    ∀ {xs ys : List α}, (∀ a, xs.count a = ys.count a) → xs.Perm ys
  | [], ys, h => by
    cases ys with
    | nil => exact .nil
    | cons y _ =>
      have hy := h y
      simp only [List.count_nil, List.count_cons_self] at hy
      omega
  | x :: xs, ys, h => by
    have hxPos : 0 < ys.count x := by rw [← h x, List.count_cons_self]; omega
    have hxMem : x ∈ ys := List.count_pos_iff.mp hxPos
    have hPermY := perm_extract_beq hxMem
    have ih := perm_of_count_eq (xs := xs) (ys := ys.erase x) fun a => by
      have hc := hPermY.count_eq (a := a)
      have ha := h a
      simp only [List.count_cons] at hc ha
      by_cases hax : x = a
      · subst hax
        simp only [beq_self_eq_true, ↓reduceIte] at hc ha
        omega
      · have hxf : (x == a) = false := beq_eq_false_iff_ne.mpr hax
        simp only [hxf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hc ha
        omega
    exact (ih.cons x).trans hPermY.symm

theorem tupleWeightSum_zero_of_no_match :
    ∀ (entries : List (Fp61 × List Fp61)) (tup : List Fp61),
      (∀ e ∈ entries, e.2 = tup → e.1 = Fp61.ofNat 0) →
      tupleWeightSum entries tup = Fp61.ofNat 0
  | [], _, _ => rfl
  | (wt, t) :: rest, tup, hNo => by
    have ih := tupleWeightSum_zero_of_no_match rest tup (fun e he => hNo e (List.mem_cons_of_mem _ he))
    simp only [tupleWeightSum, ih, fp61_add_ofNat_zero]
    by_cases ht : t = tup
    · subst ht
      simp only [beq_self_eq_true, ↓reduceIte]
      exact hNo (wt, t) List.mem_cons_self rfl
    · simp [beq_eq_false_iff_ne.mpr ht]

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
      simp only [h0, h0ne1, Bool.false_and]
      cases (f x == tup) <;> simp
    · simp only [h1, beq_self_eq_true, Bool.true_and]
      by_cases hx : f x = tup
      · simp only [hx, beq_self_eq_true, ↓reduceIte, List.length_cons]
        rw [Nat.add_comm _ 1, Fp61.ofNat_add_ring]
      · simp [beq_eq_false_iff_ne.mpr hx]

/-- A one-source pull's source entries: those of its first term. -/
theorem pullSourcesEntries_one {d : CanonicalDescriptor} {pub : PublicAssign d} {w : WitnessAssign d}
    {p : EmitLogUpPull} {src : EmitTable}
    (hSrc : d.tables.find? (fun t => t.name == p.source) = some src) (hOne : p.extraSources = []) :
    pullSourcesEntries d pub w p.sources = some ((List.range (1 <<< src.logRows)).map fun r =>
      let env := evalEmitColAt pub w src r
      (evalEmitExpr env p.selector, evalEmitTuple env p.sourceTuple)) := by
  simp only [EmitLogUpPull.sources, hOne, pullSourcesEntries_cons, pullSourcesEntries_nil,
    pullSourceEntries, hSrc,
    Option.map_some, List.append_nil]

/-- **`logupPullSat` of a one-source pull** is the balance of its one source table against its
target table. -/
theorem logupPullSat_eq_one {d : CanonicalDescriptor} {pub : PublicAssign d} {w : WitnessAssign d}
    {p : EmitLogUpPull} {src tgt : EmitTable}
    (hSrc : d.tables.find? (fun t => t.name == p.source) = some src)
    (hTgt : d.tables.find? (fun t => t.name == p.target) = some tgt) (hOne : p.extraSources = []) :
    logupPullSat d pub w p =
      (let srcEntries := (List.range (1 <<< src.logRows)).map fun r =>
          let env := evalEmitColAt pub w src r
          (evalEmitExpr env p.selector, evalEmitTuple env p.sourceTuple)
       let tgtEntries := (List.range (1 <<< tgt.logRows)).map fun j =>
          let env := evalEmitColAt pub w tgt j
          (evalEmitExpr env (.col p.multiplicity), evalEmitTuple env p.targetTuple)
       srcEntries.all (fun (wt, _) => wt == Fp61.ofNat 0 || wt == Fp61.ofNat 1) &&
       (srcEntries ++ tgtEntries).all (fun (_, tup) =>
         tupleWeightSum srcEntries tup == tupleWeightSum tgtEntries tup)) := by
  unfold logupPullSat
  rw [pullSourcesEntries_one hSrc hOne, hTgt]

theorem pullSourcesEntries_congr {d d' : CanonicalDescriptor} {pub w : TableAssignment} :
    ∀ ss : List EmitPullSource,
    (∀ s ∈ ss, d'.tables.find? (fun t => t.name == s.table) = d.tables.find? (fun t => t.name == s.table)) →
    pullSourcesEntries d' pub w ss = pullSourcesEntries d pub w ss
  | [], _ => rfl
  | s :: ss, h => by
    have ih := pullSourcesEntries_congr (pub := pub) (w := w) ss (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [pullSourcesEntries_cons, pullSourceEntries, h s List.mem_cons_self, ih]
    rfl

/-- **`logupPullSat` reads the descriptor only through the tables of the pull's terms.** -/
theorem logupPullSat_congr_tables {d d' : CanonicalDescriptor} {pub w : TableAssignment}
    {p : EmitLogUpPull}
    (hs : ∀ s ∈ p.sources,
      d'.tables.find? (fun t => t.name == s.table) = d.tables.find? (fun t => t.name == s.table))
    (ht : d'.tables.find? (fun t => t.name == p.target) = d.tables.find? (fun t => t.name == p.target)) :
    logupPullSat d' pub w p = logupPullSat d pub w p := by
  unfold logupPullSat
  rw [pullSourcesEntries_congr p.sources hs, ht]
  rfl

/-- The rows of a source term's table (`0` if the table is unknown). -/
def pullSourceRowCount (d : CanonicalDescriptor) (s : EmitPullSource) : Nat :=
  match findTable d s.table with
  | some t => 1 <<< t.logRows
  | none => 0

/-- The source rows of a pull: the rows of every source term's table, summed. -/
def pullSourceRows (d : CanonicalDescriptor) (p : EmitLogUpPull) : Nat :=
  (p.sources.map (pullSourceRowCount d)).sum

theorem pullSourcesEntries_length {d : CanonicalDescriptor} {pub : PublicAssign d}
    {w : WitnessAssign d} : ∀ (ss : List EmitPullSource) {es : List (Fp61 × List Fp61)},
    pullSourcesEntries d pub w ss = some es → es.length = (ss.map (pullSourceRowCount d)).sum
  | [], es, h => by cases h; rfl
  | s :: ss, es, h => by
    rw [pullSourcesEntries_cons] at h
    cases he : pullSourceEntries d pub w s <;> cases hes : pullSourcesEntries d pub w ss <;>
      rw [he, hes] at h <;> cases h
    rename_i e es'
    rw [List.length_append, pullSourcesEntries_length ss hes, List.map_cons, List.sum_cons]
    congr 1
    unfold pullSourceEntries at he
    unfold pullSourceRowCount findTable
    cases ht : d.tables.find? (fun t => t.name == s.table) <;> rw [ht] at he <;> cases he
    simp

theorem pullSourcesEntries_mem {d : CanonicalDescriptor} {pub : PublicAssign d}
    {w : WitnessAssign d} : ∀ (ss : List EmitPullSource) {es : List (Fp61 × List Fp61)},
    pullSourcesEntries d pub w ss = some es →
    ∀ s ∈ ss, ∀ {src : EmitTable}, findTable d s.table = some src → ∀ r < 1 <<< src.logRows,
      (evalEmitExpr (evalEmitColAt pub w src r) s.selector,
        evalEmitTuple (evalEmitColAt pub w src r) s.tuple) ∈ es
  | [], _, _, _, hs, _, _, _, _ => by cases hs
  | s :: ss, es, h, s', hs', src, hSrc, r, hr => by
    rw [pullSourcesEntries_cons] at h
    cases he : pullSourceEntries d pub w s <;> cases hes : pullSourcesEntries d pub w ss <;>
      rw [he, hes] at h <;> cases h
    rename_i e es'
    rcases List.mem_cons.mp hs' with rfl | hs'
    · apply List.mem_append_left
      unfold pullSourceEntries at he
      unfold findTable at hSrc
      rw [hSrc, Option.map_some, Option.some.injEq] at he
      rw [← he]
      exact List.mem_map.mpr ⟨r, List.mem_range.mpr hr, rfl⟩
    · exact List.mem_append_right _ (pullSourcesEntries_mem ss hes s' hs' hSrc r hr)

/-- **Row extraction for a LogUp pull with any number of source terms
(`logupPullSat_sound_source_row`)**: when `logupPullSat d pub w p = true` and the pull's source
rows, summed over all its source terms, number fewer than `p61`, every row `r` of every source
term `s` whose selector is `1` has its tuple at some target row `j` of nonzero multiplicity. -/
theorem logupPullSat_sound_source_row {d : CanonicalDescriptor} {pub : PublicAssign d}
    {w : WitnessAssign d} {p : EmitLogUpPull} {tgt : EmitTable}
    (hTgt : findTable d p.target = some tgt)
    (hRows : pullSourceRows d p < p61)
    (hSat : logupPullSat d pub w p = true)
    {s : EmitPullSource} (hs : s ∈ p.sources) {src : EmitTable}
    (hSrc : findTable d s.table = some src)
    (r : Nat) (hr : r < 1 <<< src.logRows)
    (hActive : evalEmitExpr (evalEmitColAt pub w src r) s.selector = Fp61.ofNat 1) :
    ∃ j < 1 <<< tgt.logRows,
      evalEmitTuple (evalEmitColAt pub w tgt j) p.targetTuple =
        evalEmitTuple (evalEmitColAt pub w src r) s.tuple ∧
      evalEmitExpr (evalEmitColAt pub w tgt j) (.col p.multiplicity) ≠ Fp61.ofNat 0 := by
  unfold logupPullSat at hSat
  cases hE : pullSourcesEntries d pub w p.sources with
  | none => rw [hE] at hSat; cases hSat
  | some es =>
  have hTgt' : d.tables.find? (fun t => t.name == p.target) = some tgt := hTgt
  rw [hE, hTgt'] at hSat
  dsimp only at hSat
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hSat
  let τ := evalEmitTuple (evalEmitColAt pub w src r) s.tuple
  let multT (j : Nat) := evalEmitExpr (evalEmitColAt pub w tgt j) (.col p.multiplicity)
  let tupT (j : Nat) := evalEmitTuple (evalEmitColAt pub w tgt j) p.targetTuple
  let tgtEntries := (List.range (1 <<< tgt.logRows)).map fun j => (multT j, tupT j)
  have hMemR := pullSourcesEntries_mem p.sources hE s hs hSrc r hr
  have hBool : ∀ e ∈ es, e.1 = Fp61.ofNat 0 ∨ e.1 = Fp61.ofNat 1 := by
    intro e he
    obtain ⟨wt, tu⟩ := e
    have hb := hSat.1 (wt, tu) he
    simpa only [Bool.or_eq_true, beq_iff_eq] using hb
  have hWeightEq : tupleWeightSum es τ = tupleWeightSum tgtEntries τ :=
    hSat.2 _ (List.mem_append_left _ hMemR)
  have hSrcSum := tupleWeightSum_bool_map Prod.fst Prod.snd es τ hBool
  rw [List.map_id'' (fun _ => rfl)] at hSrcSum
  let filt := es.filter (fun x => x.1 == Fp61.ofNat 1 && x.2 == τ)
  have hCntPos : 1 ≤ filt.length := by
    have hm : (evalEmitExpr (evalEmitColAt pub w src r) s.selector, τ) ∈ filt :=
      List.mem_filter.mpr ⟨hMemR, Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr hActive, beq_self_eq_true _⟩⟩
    cases hf : filt with
    | nil => rw [hf] at hm; cases hm
    | cons _ _ => simp
  have hCntLt : filt.length < p61 := by
    have hl : filt.length ≤ es.length := List.length_filter_le _ _
    have hlen := pullSourcesEntries_length p.sources hE
    unfold pullSourceRows at hRows
    omega
  have hTgtNz : tupleWeightSum tgtEntries τ ≠ Fp61.ofNat 0 := by
    rw [← hWeightEq, hSrcSum]
    intro hZero
    have := fp61_ofNat_inj_lt hCntLt (by decide : 0 < p61) hZero
    omega
  cases hFind : (List.range (1 <<< tgt.logRows)).find?
      (fun j => tupT j == τ && !(multT j == Fp61.ofNat 0)) with
  | some j =>
    have hMem := List.mem_range.mp (List.mem_of_find?_eq_some hFind)
    have hPred := (List.find?_eq_some_iff_append.mp hFind).1
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, beq_eq_false_iff_ne] at hPred
    exact ⟨j, hMem, hPred.1, hPred.2⟩
  | none =>
    exfalso
    apply hTgtNz
    apply tupleWeightSum_zero_of_no_match
    intro e he hEqT
    rcases List.mem_map.mp he with ⟨j, hj, rfl⟩
    have hNo := List.find?_eq_none.mp hFind j hj
    rw [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne] at hNo
    exact Decidable.byContradiction fun hNe => hNo ⟨hEqT, hNe⟩

/-- **General `Shape B` `LogUp` Soundness (`logupPullSat_sound_row`)**: for a one-source pull
    (`extraSources = []`, discharged by `rfl` on a concrete pull),
    whenever `logupPullSat d pub w p = true` and `1 <<< src.logRows < p61`, every active source row
    `r < 1 <<< src.logRows` (`selector = 1`) matches some target row `j < 1 <<< tgt.logRows` with
    nonzero multiplicity! -/
theorem logupPullSat_sound_row {d : CanonicalDescriptor} {pub : PublicAssign d} {w : WitnessAssign d}
    {p : EmitLogUpPull} {src tgt : EmitTable}
    (hSrc : d.tables.find? (fun t => t.name == p.source) = some src)
    (hTgt : d.tables.find? (fun t => t.name == p.target) = some tgt)
    (hSrcLt : (1 <<< src.logRows) < p61)
    (hSat : logupPullSat d pub w p = true)
    (r : Nat) (hr : r < 1 <<< src.logRows)
    (hActive : evalEmitExpr (evalEmitColAt pub w src r) p.selector = Fp61.ofNat 1)
    (hOne : p.extraSources = [] := by rfl) :
    ∃ j < 1 <<< tgt.logRows,
      evalEmitTuple (evalEmitColAt pub w tgt j) p.targetTuple =
        evalEmitTuple (evalEmitColAt pub w src r) p.sourceTuple ∧
      evalEmitExpr (evalEmitColAt pub w tgt j) (.col p.multiplicity) ≠ Fp61.ofNat 0 := by
  rw [logupPullSat_eq_one hSrc hTgt hOne] at hSat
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
    have hPred := (List.find?_eq_some_iff_append.mp hFind).1
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, beq_eq_false_iff_ne] at hPred
    exact ⟨j, hMem, hPred.1, hPred.2⟩
  | none =>
    exfalso
    apply hTgtNz
    apply tupleWeightSum_zero_of_no_match
    intro e he hEqT
    rcases List.mem_map.mp he with ⟨j, hj, rfl⟩
    have hNo := List.find?_eq_none.mp hFind j hj
    rw [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne] at hNo
    exact Decidable.byContradiction fun hNe => hNo ⟨hEqT, hNe⟩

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
      evalEmitTuple (evalEmitColAt pub w src r) p.sourceTuple ∈ rawRows)
    (hOne : p.extraSources = [] := by rfl) :
    logupPullSat d pub w p = true := by
  rw [logupPullSat_eq_one hSrc hTgt hOne]
  dsimp only
  let selF (i : Nat) := evalEmitExpr (evalEmitColAt pub w src i) p.selector
  let tupS (i : Nat) := evalEmitTuple (evalEmitColAt pub w src i) p.sourceTuple
  let multT (j : Nat) := evalEmitExpr (evalEmitColAt pub w tgt j) (.col p.multiplicity)
  let tupT (j : Nat) := evalEmitTuple (evalEmitColAt pub w tgt j) p.targetTuple
  rw [Bool.and_eq_true]
  refine ⟨?_, ?_⟩
  · rw [List.all_eq_true]
    rintro ⟨wt, _⟩ he
    rcases List.mem_map.mp he with ⟨r, hr, hProd⟩
    have hWt : wt = selF r := (Prod.mk.inj hProd).1.symm
    rw [hWt]
    rcases hBool r (List.mem_range.mp hr) with h0 | h1
    · dsimp only [selF]; simp [h0]
    · dsimp only [selF]; simp [h1]
  · rw [List.all_eq_true]
    rintro ⟨_, tup⟩ _
    rw [beq_iff_eq,
        tupleWeightSum_bool_map selF tupS _ tup (fun i hi => hBool i (List.mem_range.mp hi))]
    cases hFind : (List.range rawRows.length).find? (fun j => tupT j == tup) with
    | some j₀ =>
      have hj₀ : j₀ < rawRows.length := List.mem_range.mp (List.mem_of_find?_eq_some hFind)
      have hj₀Beq : (tupT j₀ == tup) = true := (List.find?_eq_some_iff_append.mp hFind).1
      have hj₀Eq : tupT j₀ = tup := beq_iff_eq.mp hj₀Beq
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
          · subst hkj; simp [hNdK.1]
          · simp only [Ne.symm hkj, false_or]
            by_cases hEqK : tupT k = tupT j₀
            · have hkGe : ¬ k < rawRows.length := fun hkLt => by
                have hRawEq : rawRows[k] = rawRows[j₀] :=
                  (hTgtRow k hkLt).symm.trans (hEqK.trans (hTgtRow j₀ hj₀))
                exact hkj (nodup_getElem_inj hNd hkLt hj₀ hRawEq)
              have hZeroM : multT k = Fp61.ofNat 0 := by
                dsimp only [multT]
                rw [hTgtMult k (hBndK k List.mem_cons_self), dite_eq_right hkGe]
              simp [hEqK, hZeroM]
            · simp [beq_eq_false_iff_ne.mpr hEqK]
      rw [hSingle (List.range (1 <<< tgt.logRows)) List.nodup_range (fun k hk => List.mem_range.mp hk)]
      have hj₀Mem : j₀ ∈ List.range (1 <<< tgt.logRows) := List.mem_range.mpr (by omega)
      simp only [hj₀Mem, ↓reduceIte, multT, hTgtMult j₀ (by omega), dite_eq_left hj₀, tupT, hTgtRow j₀ hj₀]
      rfl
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

/-- **General `Before` Bound Row Soundness (`beforeBoundSat_sound_row`)**:
    Whenever `beforeBoundSat d pub w bb = true`, `1 <<< src.logRows < p61`, and `rng` uses a
    preprocessed index column `bb.rangeColumn`, every active source row `r < 1 <<< src.logRows`
    (`selector = 1`) has `upper - lower - 1 = Fp61.ofNat gap` for some `gap < 1 <<< rng.logRows`! -/
theorem beforeBoundSat_sound_row {d : CanonicalDescriptor} {pub : PublicAssign d} {w : WitnessAssign d}
    {bb : EmitBeforeBound} {src rng : EmitTable}
    (hSrc : d.tables.find? (fun t => t.name == bb.table) = some src)
    (hRng : d.tables.find? (fun t => t.name == bb.rangeTable) = some rng)
    (hRngCol : ∀ j < 1 <<< rng.logRows, evalEmitColAt pub w rng j bb.rangeColumn = Fp61.ofNat j)
    (hSrcLt : (1 <<< src.logRows) < p61)
    (hSat : beforeBoundSat d pub w bb = true)
    (r : Nat) (hr : r < 1 <<< src.logRows)
    (hActive : evalEmitExpr (evalEmitColAt pub w src r) bb.selector = Fp61.ofNat 1) :
    ∃ gap < 1 <<< rng.logRows,
      CommRingOps.sub
        (CommRingOps.sub
          (evalEmitExpr (evalEmitColAt pub w src r) bb.upper)
          (evalEmitExpr (evalEmitColAt pub w src r) bb.lower))
        (Fp61.ofNat 1) = Fp61.ofNat gap := by
  unfold beforeBoundSat at hSat
  rw [hSrc, hRng] at hSat
  dsimp only at hSat
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hSat
  let selF (i : Nat) := evalEmitExpr (evalEmitColAt pub w src i) bb.selector
  let gapF (i : Nat) : List Fp61 :=
    let env := evalEmitColAt pub w src i
    [CommRingOps.sub (CommRingOps.sub (evalEmitExpr env bb.upper) (evalEmitExpr env bb.lower)) (Fp61.ofNat 1)]
  let multT (j : Nat) := evalEmitExpr (evalEmitColAt pub w rng j) (.col bb.multiplicity)
  let tupT (j : Nat) : List Fp61 := [evalEmitExpr (evalEmitColAt pub w rng j) (.col bb.rangeColumn)]
  let srcEntries := (List.range (1 <<< src.logRows)).map fun i => (selF i, gapF i)
  let tgtEntries := (List.range (1 <<< rng.logRows)).map fun j => (multT j, tupT j)
  have hBool : ∀ i ∈ List.range (1 <<< src.logRows), selF i = Fp61.ofNat 0 ∨ selF i = Fp61.ofNat 1 := by
    intro i hi
    have hb := hSat.1 (selF i, gapF i) (List.mem_map.mpr ⟨i, hi, rfl⟩)
    simpa only [Bool.or_eq_true, beq_iff_eq] using hb
  have hMemR : (selF r, gapF r) ∈ srcEntries ++ tgtEntries :=
    List.mem_append.mpr (.inl (List.mem_map.mpr ⟨r, List.mem_range.mpr hr, rfl⟩))
  have hWeightEq : tupleWeightSum srcEntries (gapF r) = tupleWeightSum tgtEntries (gapF r) :=
    hSat.2 (selF r, gapF r) hMemR
  have hSrcSum := tupleWeightSum_bool_map selF gapF (List.range (1 <<< src.logRows)) (gapF r) hBool
  let filt := (List.range (1 <<< src.logRows)).filter (fun i => selF i == Fp61.ofNat 1 && gapF i == gapF r)
  have hCntPos : 1 ≤ filt.length := by
    have hm : r ∈ filt := List.mem_filter.mpr
      ⟨List.mem_range.mpr hr, Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr hActive, beq_self_eq_true _⟩⟩
    cases hf : filt with
    | nil => rw [hf] at hm; cases hm
    | cons _ _ => simp
  have hCntLe : filt.length ≤ 1 <<< src.logRows := by
    have hl := List.length_filter_le
      (fun i => selF i == Fp61.ofNat 1 && gapF i == gapF r) (List.range (1 <<< src.logRows))
    rwa [List.length_range] at hl
  have hTgtNz : tupleWeightSum tgtEntries (gapF r) ≠ Fp61.ofNat 0 := by
    rw [← hWeightEq, hSrcSum]
    intro hZero
    have := fp61_ofNat_inj_lt (by omega : filt.length < p61) (by decide : 0 < p61) hZero
    omega
  cases hFind : (List.range (1 <<< rng.logRows)).find?
      (fun j => tupT j == gapF r && !(multT j == Fp61.ofNat 0)) with
  | some j =>
    have hjLt := List.mem_range.mp (List.mem_of_find?_eq_some hFind)
    have hPred := (List.find?_eq_some_iff_append.mp hFind).1
    simp only [Bool.and_eq_true, beq_iff_eq] at hPred
    have hEq1 := hPred.1
    dsimp only [tupT, gapF, evalEmitExpr] at hEq1
    rw [hRngCol j hjLt] at hEq1
    exact ⟨j, hjLt, (List.cons.inj hEq1).1.symm⟩
  | none =>
    exfalso
    apply hTgtNz
    apply tupleWeightSum_zero_of_no_match
    intro e he hEqT
    rcases List.mem_map.mp he with ⟨j, hj, rfl⟩
    have hNo := List.find?_eq_none.mp hFind j hj
    rw [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne] at hNo
    exact Decidable.byContradiction fun hNe => hNo ⟨hEqT, hNe⟩

/-- Arithmetic strict-inequality weld: if `Fp61.ofNat hi - Fp61.ofNat lo - 1 = Fp61.ofNat gap`
    with `lo ≤ bound`, `hi ≤ bound`, `gap < rangeLen`, and `bound + rangeLen < p61`, then `lo < hi`! -/
theorem nat_lt_of_fp61_gap {lo hi gap bound rangeLen : Nat}
    (hLo : lo ≤ bound) (hHi : hi ≤ bound) (hGap : gap < rangeLen)
    (hSafe : bound + rangeLen < p61)
    (hEq : CommRingOps.sub (CommRingOps.sub (Fp61.ofNat hi) (Fp61.ofNat lo)) (Fp61.ofNat 1) = Fp61.ofNat gap) :
    lo < hi := by
  have h1 : CommRingOps.sub (Fp61.ofNat hi) (Fp61.ofNat lo) = CommRingOps.add (Fp61.ofNat gap) (Fp61.ofNat 1) := by
    have hAdd := congrArg (fun z => CommRingOps.add z (Fp61.ofNat 1)) hEq
    rwa [LawfulCommRing.sub_add_cancel] at hAdd
  have h2 : Fp61.ofNat hi = CommRingOps.add (CommRingOps.add (Fp61.ofNat gap) (Fp61.ofNat 1)) (Fp61.ofNat lo) := by
    have hAdd := congrArg (fun z => CommRingOps.add z (Fp61.ofNat lo)) h1
    rwa [LawfulCommRing.sub_add_cancel] at hAdd
  rw [← Fp61.ofNat_add_ring gap 1, ← Fp61.ofNat_add_ring (gap + 1) lo] at h2
  have hNatEq := fp61_ofNat_inj_lt (by omega : hi < p61) (by omega : gap + 1 + lo < p61) h2
  omega

/-- **General `LinMem` Bus Multiset Soundness (`linmemBusSat_sound_counts`)**:
    Whenever `linmemBusSat d pub w b = true`, `collectLinMemOp` produces `pushes` and `pops`
    with identical counts on **every** tuple `tup : List Fp61` (`pushes.Perm pops`). -/
theorem linmemBusSat_sound_counts {d : CanonicalDescriptor} {pub : PublicAssign d} {w : WitnessAssign d}
    {b : EmitLinMemBus} (hSat : linmemBusSat d pub w b = true) :
    ∃ pushes pops : List (List Fp61),
      collectLinMemOp d pub w "push" b.terms = some pushes ∧
      collectLinMemOp d pub w "pop" b.terms = some pops ∧
      (∀ tup : List Fp61, pushes.count tup = pops.count tup) ∧
      pushes.Perm pops := by
  unfold linmemBusSat at hSat
  simp only [Bool.and_eq_true] at hSat
  obtain ⟨_, hMatch⟩ := hSat
  cases hPush : collectLinMemOp d pub w "push" b.terms <;>
    cases hPop : collectLinMemOp d pub w "pop" b.terms <;>
    rw [hPush, hPop] at hMatch
  · cases hMatch
  · cases hMatch
  · cases hMatch
  · rename_i pushes pops
    simp only [List.all_eq_true, decide_eq_true_eq] at hMatch
    have hCnt : ∀ tup : List Fp61, pushes.count tup = pops.count tup := by
      intro tup
      by_cases hIn : tup ∈ pushes ++ pops
      · exact hMatch tup hIn
      · simp only [List.mem_append, not_or] at hIn
        rw [List.count_eq_zero_of_not_mem hIn.1, List.count_eq_zero_of_not_mem hIn.2]
    exact ⟨pushes, pops, rfl, rfl, hCnt, perm_of_count_eq hCnt⟩

end Dsig.Ir
