import Dsig.Compiler.RegionDescriptor.Compile

/-! # `Dsig.Compiler.RegionDescriptor.WordFixed` — the columns of `r` the row index fixes

Table `r` of the word descriptor commits sixteen bit columns `b0..b15` and their byte `and` `an`
(`rDataCols`). In the honest witness they are functions of the row index alone (`rCell`): `b_k`
is bit `k` of the row and `an` is the `and` of its low and high bytes. `rFixedColumns` lists them
with those functions, so a witness file can leave them out and a loader can rebuild them from the
row index.

* `rFixedColumns_bit`, `rFixedColumns_an`: the functions are bit `k` of the row and the `and` of
  its two bytes;
* `regionWitnessColumns_fixed`: in `regionWitnessColumns r ins` the first column of `r` named
  after a fixed column is that column's function on `List.range 65536`;
* `regionWitness_fixed`: the honest witness holds those values on every row of `r`, and `0` past
  its last row.

The gates of `r` force only that each row holds sixteen bits and the `and` of their two bytes
(`rRow_and`); nothing ties the bits to the row index `v`, so these columns are fixed by the honest
witness, not by `Sat`:

* `rSwap_sat`, `regionWitness_bits_not_forced`: exchanging two rows of `r` in the bit, `and` and
  byte-lookup multiplicity columns keeps an assignment satisfying, so the statement of every word
  region has a satisfying assignment with `b0 = 0` on row `1`.

A loader that rebuilds the columns builds the honest witness's columns; that is the property it
needs (the prover's columns are its own choice, and soundness quantifies over every satisfying
assignment). Making the columns part of the descriptor would need a gate `v = lo8 + 2^8 hi8` on
`r`, or a column kind the verifier evaluates itself. -/

namespace Dsig.Compiler.RegionDescriptor

open Dsig.Piop
open Dsig.Ir
open Dsig.Compiler.PanCatenaWeld

set_option autoImplicit false

/-- The columns of `r` that the honest witness fills from the row index alone, each with its value
on row `j`. -/
def rFixedColumns : List (String × (Nat → Nat)) :=
  rDataCols.map fun col => (col, fun j => rCell j col)

theorem rFixedColumns_names : rFixedColumns.map (·.1) = rDataCols := by
  simp [rFixedColumns, Function.comp_def]

/-- `b_k` is bit `k` of the row. -/
theorem rFixedColumns_bit (k : Nat) (hk : k < 16) :
    rFixedColumns.lookup ("b" ++ toString k) = some (fun j => j / 2 ^ k % 2) := by
  match k, hk with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl
  | 7, _ => rfl
  | 8, _ => rfl
  | 9, _ => rfl
  | 10, _ => rfl
  | 11, _ => rfl
  | 12, _ => rfl
  | 13, _ => rfl
  | 14, _ => rfl
  | 15, _ => rfl
  | n + 16, h => omega

/-- `an` is the `and` of the row's low and high bytes. -/
theorem rFixedColumns_an : rFixedColumns.lookup "an" = some (fun j => j % 256 &&& j / 256) := rfl

theorem lookup_map_pair (g : String → Nat → Nat) (col : String) :
    ∀ l : List String, (l.map fun c => (c, g c)).lookup col = if col ∈ l then some (g col) else none
  | [] => by simp
  | x :: xs => by
    simp only [List.map_cons, List.lookup_cons, List.mem_cons]
    by_cases hx : col = x
    · subst hx; simp
    · rw [show (col == x) = false from beq_eq_false_iff_ne.mpr hx, lookup_map_pair g col xs]
      simp [hx]

theorem rFixedColumns_lookup (col : String) :
    rFixedColumns.lookup col = if col ∈ rDataCols then some (fun j => rCell j col) else none :=
  lookup_map_pair (fun c j => rCell j c) col rDataCols

/-- No column other than `b0..b15` and `an` is fixed. -/
theorem rFixedColumns_lookup_none (col : String) (h : col ∉ rDataCols) :
    rFixedColumns.lookup col = none := by
  rw [rFixedColumns_lookup]; simp only [h, ↓reduceIte]

theorem rFixedColumns_lookup_some {col : String} {f : Nat → Nat}
    (h : rFixedColumns.lookup col = some f) : col ∈ rDataCols ∧ f = fun j => rCell j col := by
  rw [rFixedColumns_lookup] at h
  by_cases hc : col ∈ rDataCols
  · simp only [hc, ↓reduceIte, Option.some.injEq] at h
    exact ⟨hc, h.symm⟩
  · simp only [hc, ↓reduceIte] at h; cases h

theorem rCol_eq (col : String) : rCol col = (List.range 65536).map fun j => rCell j col := by
  unfold rCol; rfl

/-- The first column of `r` named `col` in a word witness's column list, for a data column `col`
of `r`, is `rCol col`. -/
theorem wColumnsOf_find_r (c : WCircuit) (cells : Nat → String → Nat) {col : String}
    (hcol : col ∈ rDataCols) :
    (wColumnsOf c cells).find? (fun e => e.1 == "r" && e.2.1 == col) = some ("r", col, rCol col) := by
  unfold wColumnsOf
  rw [List.find?_append, List.find?_append, List.find?_append, List.find?_map, List.find?_map]
  have h1 : wDataCols.find? ((fun e : String × String × List Nat => e.1 == "r" && e.2.1 == col) ∘
      fun col => ("w", col, cellCol c cells col)) = none := by
    rw [List.find?_eq_none]
    intro x _
    simp
  have h2 : rDataCols.find? ((fun e : String × String × List Nat => e.1 == "r" && e.2.1 == col) ∘
      fun col => ("r", col, rCol col)) = some col := by
    rw [← find?_beq_self hcol]
    congr 1
  rw [h1, h2]
  rfl

/-- In the honest witness's column list, the first column of `r` named after a fixed column is
that column's function on the rows `0..65535`. -/
theorem regionWitnessColumns_fixed {a b : Nat} (r : Region a b) (ins : Fin a → Nat) :
    ∀ p ∈ rFixedColumns, (regionWitnessColumns r ins).find? (fun e => e.1 == "r" && e.2.1 == p.1) =
      some ("r", p.1, (List.range 65536).map p.2) := by
  intro p hp
  obtain ⟨col, hcol, rfl⟩ := List.mem_map.mp hp
  rw [← rCol_eq]
  exact wColumnsOf_find_r _ _ hcol

/-- The honest witness holds each fixed column's function on every row of `r`, and `0` past it. -/
theorem regionWitness_fixed {a b : Nat} (r : Region a b) (ins : Fin a → Nat) {col : String}
    {f : Nat → Nat} (h : rFixedColumns.lookup col = some f) (j : Nat) :
    regionWitness r ins "r" col j = Fp61.ofNat (if j < 65536 then f j else 0) := by
  obtain ⟨hcol, rfl⟩ := rFixedColumns_lookup_some h
  show witnessOfCols (wColumnsOf _ _) "r" col j = _
  unfold witnessOfCols
  rw [wColumnsOf_find_r _ _ hcol]
  show Fp61.ofNat ((rCol col).getD j 0) = _
  congr 1
  by_cases hj : j < 65536
  · rw [rCol_getD col j hj]
    simp only [hj, ↓reduceIte]
  · have hlen : (rCol col).length = 65536 := by rw [rCol_eq, List.length_map, List.length_range]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    simp only [hj, ↓reduceIte, Option.getD_none]

/-- Bit `k` of row `j` in the honest witness. -/
theorem regionWitness_bit {a b : Nat} (r : Region a b) (ins : Fin a → Nat) (k : Nat) (hk : k < 16)
    (j : Nat) (hj : j < 65536) :
    regionWitness r ins "r" ("b" ++ toString k) j = Fp61.ofNat (j / 2 ^ k % 2) := by
  rw [regionWitness_fixed r ins (rFixedColumns_bit k hk) j]; simp only [hj, ↓reduceIte]

/-- The `and` of the two bytes of row `j` in the honest witness. -/
theorem regionWitness_an {a b : Nat} (r : Region a b) (ins : Fin a → Nat) (j : Nat) (hj : j < 65536) :
    regionWitness r ins "r" "an" j = Fp61.ofNat (j % 256 &&& j / 256) := by
  rw [regionWitness_fixed r ins rFixedColumns_an j]; simp only [hj, ↓reduceIte]

/-! ## `Sat` does not fix the columns

`rSwap W` exchanges rows `0` and `1` of `r` in the bit columns, `an` and the byte-lookup
multiplicities, and leaves every other cell of `W`. The gates of `r` hold row by row, the range
and scaled lookups read only `v` and their own multiplicities, and the byte lookups see the same
rows of `r` in another order, so `rSwap` keeps a satisfying assignment satisfying
(`rSwap_sat`). On the honest witness it puts `0` in `b0` on row `1`
(`regionWitness_bits_not_forced`): a satisfying assignment need not hold the bits of the row. -/

/-- Rows `0` and `1` exchanged. -/
def swap01 (j : Nat) : Nat := if j = 0 then 1 else if j = 1 then 0 else j

/-- The columns of `r` that `rSwap` permutes. -/
def rSwapCols : List String := rDataCols ++ rAndMults

/-- `W` with rows `0` and `1` of `r` exchanged in `rSwapCols`. -/
def rSwap (W : TableAssignment) : TableAssignment := fun t col j =>
  if t = "r" ∧ col ∈ rSwapCols then W t col (swap01 j) else W t col j

theorem swap01_lt (j : Nat) (hj : j < 65536) : swap01 j < 65536 := by
  unfold swap01
  repeat' split
  all_goals omega

mutual
/-- Every column `e` reads satisfies `p`. -/
def colsAll (p : String → Bool) : EmitExpr → Bool
  | .col n => p n
  | .const _ => true
  | .add xs => colsAllL p xs
  | .mul xs => colsAllL p xs
  | .sub a b => colsAll p a && colsAll p b
  | .neg a => colsAll p a
  | .pow a _ => colsAll p a

def colsAllL (p : String → Bool) : List EmitExpr → Bool
  | [] => true
  | e :: es => colsAll p e && colsAllL p es
end

section Congr

variable (p : String → Bool) (env env' : String → Fp61)

mutual
theorem eval_congr (h : ∀ n, p n = true → env n = env' n) : ∀ e : EmitExpr, colsAll p e = true → evalEmitExpr env e = evalEmitExpr env' e
  | .col n, hc => by simp only [colsAll] at hc; simp only [evalEmitExpr, h n hc]
  | .const _, _ => by simp only [evalEmitExpr]
  | .add xs, hc => by simp only [colsAll] at hc; simp only [evalEmitExpr, evalAdd_congr h xs hc]
  | .mul xs, hc => by simp only [colsAll] at hc; simp only [evalEmitExpr, evalMul_congr h xs hc]
  | .sub a b, hc => by
    simp only [colsAll, Bool.and_eq_true] at hc
    simp only [evalEmitExpr, eval_congr h a hc.1, eval_congr h b hc.2]
  | .neg a, hc => by simp only [colsAll] at hc; simp only [evalEmitExpr, eval_congr h a hc]
  | .pow a _, hc => by simp only [colsAll] at hc; simp only [evalEmitExpr, eval_congr h a hc]

theorem evalAdd_congr (h : ∀ n, p n = true → env n = env' n) : ∀ es : List EmitExpr, colsAllL p es = true → evalEmitAdd env es = evalEmitAdd env' es
  | [], _ => by simp only [evalEmitAdd]
  | e :: es, hc => by
    simp only [colsAllL, Bool.and_eq_true] at hc
    simp only [evalEmitAdd, eval_congr h e hc.1, evalAdd_congr h es hc.2]

theorem evalMul_congr (h : ∀ n, p n = true → env n = env' n) : ∀ es : List EmitExpr, colsAllL p es = true → evalEmitMul env es = evalEmitMul env' es
  | [], _ => by simp only [evalEmitMul]
  | e :: es, hc => by
    simp only [colsAllL, Bool.and_eq_true] at hc
    simp only [evalEmitMul, eval_congr h e hc.1, evalMul_congr h es hc.2]
end

theorem tuple_congr (h : ∀ n, p n = true → env n = env' n) (tup : List EmitExpr) (hc : tup.all (colsAll p) = true) :
    evalEmitTuple env tup = evalEmitTuple env' tup := by
  unfold evalEmitTuple
  apply List.map_congr_left
  intro e he
  exact eval_congr p env env' h e (List.all_eq_true.mp hc e he)

end Congr

theorem tupleWeightSum_perm {l l' : List (Fp61 × List Fp61)} (hp : l.Perm l') (tup : List Fp61) :
    tupleWeightSum l tup = tupleWeightSum l' tup := by
  induction hp with
  | nil => rfl
  | cons x _ ih => obtain ⟨wt, t⟩ := x; simp only [tupleWeightSum, ih]
  | swap x y l =>
    obtain ⟨wx, tx⟩ := x
    obtain ⟨wy, ty⟩ := y
    simp only [tupleWeightSum]
    rw [← LawfulCommRing.add_assoc, ← LawfulCommRing.add_assoc, LawfulCommRing.add_comm (R := Fp61)
      (if ty == tup then wy else Fp61.ofNat 0)]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem map_swap01_perm {β : Type} (G : Nat → β) :
    ((List.range 65536).map fun j => G (swap01 j)).Perm ((List.range 65536).map G) := by
  have hr : List.range 65536 = 0 :: 1 :: List.range' 2 65534 := by
    rw [List.range_eq_range', show (65536 : Nat) = 65534 + 1 + 1 from rfl, List.range'_succ,
      List.range'_succ]
  have hrest : (List.range' 2 65534).map (fun j => G (swap01 j)) = (List.range' 2 65534).map G := by
    apply List.map_congr_left
    intro j hj
    have := (List.mem_range'_1.mp hj).1
    unfold swap01
    rw [if_neg (by omega), if_neg (by omega)]
  rw [hr, List.map_cons, List.map_cons, List.map_cons, List.map_cons, hrest]
  exact List.Perm.swap (G 0) (G 1) _

section Swap

variable (c : WCircuit) (pub W : TableAssignment)

theorem rSwap_envW (i : Nat) :
    evalEmitColAt (d := wDescriptor c) pub (rSwap W) (wTable c) i =
      evalEmitColAt (d := wDescriptor c) pub W (wTable c) i := by
  funext col
  unfold evalEmitColAt
  cases (wTable c).columns.find? (fun x => x.name == col) with
  | none => rfl
  | some cc =>
    cases cc with
    | committed n =>
      have hw : (wTable c).name = "w" := rfl
      show (if (wTable c).name = "r" ∧ n ∈ rSwapCols then _ else _) = _
      exact if_neg (fun h => absurd (hw.symm.trans h.1) (by decide))
    | _ => rfl

/-- The names of the committed columns of `r`. -/
def rCommittedNames : List String :=
  rDataCols ++ (wRangeCols.map (·.2.2) ++ wScaledCols.map (·.2.2) ++ rAndMults)

theorem rTable_find_committed {col : String} (hm : col ∈ rCommittedNames) :
    rTable.columns.find? (fun x => x.name == col) = some (.committed col) := by
  have hv : col ≠ "v" := by
    intro h; rw [h] at hm; revert hm; decide
  show (EmitColumn.preprocessedIndex "v" :: (rDataCols.map EmitColumn.committed ++
    wRangeCols.map (fun p => EmitColumn.committed p.2.2) ++ wScaledCols.map (fun p => EmitColumn.committed p.2.2) ++
    rAndMults.map EmitColumn.committed)).find? _ = _
  rw [List.find?_cons_of_neg (by simp only [EmitColumn.name, beq_iff_eq]; exact Ne.symm hv)]
  have e : rDataCols.map EmitColumn.committed ++ wRangeCols.map (fun p => EmitColumn.committed p.2.2) ++
      wScaledCols.map (fun p => EmitColumn.committed p.2.2) ++ rAndMults.map EmitColumn.committed =
      rCommittedNames.map EmitColumn.committed := by
    simp only [rCommittedNames, List.map_append, List.map_map, List.append_assoc]
    rfl
  rw [e, List.find?_map]
  have : rCommittedNames.find? ((fun x : EmitColumn => x.name == col) ∘ EmitColumn.committed) = some col := by
    rw [← find?_beq_self hm]
    rfl
  rw [this]
  rfl

theorem rSwap_envR_in (j : Nat) {col : String} (hcol : col ∈ rSwapCols) :
    evalEmitColAt (d := wDescriptor c) pub (rSwap W) rTable j col =
      evalEmitColAt (d := wDescriptor c) pub W rTable (swap01 j) col := by
  have hm : col ∈ rCommittedNames := by
    simp only [rSwapCols, List.mem_append] at hcol
    simp only [rCommittedNames, List.mem_append]
    rcases hcol with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  unfold evalEmitColAt
  rw [rTable_find_committed hm]
  show (if rTable.name = "r" ∧ col ∈ rSwapCols then _ else _) = _
  rw [if_pos ⟨rfl, hcol⟩]

theorem rSwap_envR_out (j : Nat) {col : String} (hcol : col ∉ rSwapCols) :
    evalEmitColAt (d := wDescriptor c) pub (rSwap W) rTable j col =
      evalEmitColAt (d := wDescriptor c) pub W rTable j col := by
  unfold evalEmitColAt
  cases hf : rTable.columns.find? (fun x => x.name == col) with
  | none => rfl
  | some cc =>
    cases cc with
    | committed n =>
      have hn : n = col := by
        have := List.find?_some hf
        simpa [EmitColumn.name] using this
      subst hn
      show (if rTable.name = "r" ∧ n ∈ rSwapCols then _ else _) = _
      rw [if_neg (fun h => hcol h.2)]
    | _ => rfl

/-- The row of `r` that row `j` of `rSwap W` reads, on an expression over `rSwapCols`. -/
theorem rSwap_eval_in (j : Nat) (e : EmitExpr) (he : colsAll (fun n => decide (n ∈ rSwapCols)) e = true) :
    evalEmitExpr (evalEmitColAt (d := wDescriptor c) pub (rSwap W) rTable j) e =
      evalEmitExpr (evalEmitColAt (d := wDescriptor c) pub W rTable (swap01 j)) e :=
  eval_congr _ _ _ (fun _ hn => rSwap_envR_in c pub W j (of_decide_eq_true hn)) e he

theorem rSwap_eval_out (j : Nat) (e : EmitExpr) (he : colsAll (fun n => !decide (n ∈ rSwapCols)) e = true) :
    evalEmitExpr (evalEmitColAt (d := wDescriptor c) pub (rSwap W) rTable j) e =
      evalEmitExpr (evalEmitColAt (d := wDescriptor c) pub W rTable j) e :=
  eval_congr _ _ _ (fun _ hn => rSwap_envR_out c pub W j (by simpa using hn)) e he

theorem wGatesW_table : wGatesW.all (·.table == "w") = true := by decide
theorem rGates_table : rGates.all (·.table == "r") = true := by decide
theorem rGates_cols : rGates.all (fun g => colsAll (fun n => decide (n ∈ rSwapCols)) g.expr) = true := by
  decide

theorem rSwap_gate (g : EmitPolyGate) (hg : g ∈ wGates) (h : polyGateSat (wDescriptor c) pub W g = true) :
    polyGateSat (wDescriptor c) pub (rSwap W) g = true := by
  simp only [wGates, List.mem_append] at hg
  rcases hg with hg | hg
  · have ht : g.table = "w" := by simpa using List.all_eq_true.mp wGatesW_table g hg
    unfold polyGateSat at h ⊢
    rw [ht, find_wTable c] at h ⊢
    simpa only [rSwap_envW] using h
  · have ht : g.table = "r" := by simpa using List.all_eq_true.mp rGates_table g hg
    have hc := List.all_eq_true.mp rGates_cols g hg
    unfold polyGateSat at h ⊢
    rw [ht, find_rTable c] at h ⊢
    rw [List.all_eq_true] at h ⊢
    intro j hj
    have hj' : j < 65536 := List.mem_range.mp hj
    rw [rSwap_eval_in c pub W j g.expr hc]
    exact h (swap01 j) (List.mem_range.mpr (swap01_lt j hj'))

/-- A pull within `w`. -/
def pullW (p : EmitLogUpPull) : Bool := p.source == "w" && p.target == "w"

/-- A pull from `w` into `r` whose target side reads no column of `rSwapCols`. -/
def pullOut (p : EmitLogUpPull) : Bool :=
  p.source == "w" && p.target == "r" && !decide (p.multiplicity ∈ rSwapCols) &&
    p.targetTuple.all (colsAll fun n => !decide (n ∈ rSwapCols))

/-- A pull from `w` into `r` whose target side reads only columns of `rSwapCols`. -/
def pullIn (p : EmitLogUpPull) : Bool :=
  p.source == "w" && p.target == "r" && decide (p.multiplicity ∈ rSwapCols) &&
    p.targetTuple.all (colsAll fun n => decide (n ∈ rSwapCols))

theorem wPulls_kinds : wPulls.all (fun p => pullW p || pullOut p || pullIn p) = true := by decide

theorem rSwap_pull (p : EmitLogUpPull) (hk : (pullW p || pullOut p || pullIn p) = true)
    (h : logupPullSat (wDescriptor c) pub W p = true) :
    logupPullSat (wDescriptor c) pub (rSwap W) p = true := by
  simp only [Bool.or_eq_true] at hk
  rcases hk with (hk | hk) | hk
  · simp only [pullW, Bool.and_eq_true, beq_iff_eq] at hk
    unfold logupPullSat at h ⊢
    rw [hk.1, hk.2, find_wTable c] at h ⊢
    simpa only [rSwap_envW] using h
  · simp only [pullOut, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_false_iff_not] at hk
    obtain ⟨⟨⟨hs, ht⟩, hm⟩, hc⟩ := hk
    unfold logupPullSat at h ⊢
    rw [hs, ht, find_wTable c, find_rTable c] at h ⊢
    have he : ∀ j, (evalEmitExpr (evalEmitColAt (d := wDescriptor c) pub (rSwap W) rTable j) (.col p.multiplicity),
        evalEmitTuple (evalEmitColAt (d := wDescriptor c) pub (rSwap W) rTable j) p.targetTuple) =
        (evalEmitExpr (evalEmitColAt (d := wDescriptor c) pub W rTable j) (.col p.multiplicity),
          evalEmitTuple (evalEmitColAt (d := wDescriptor c) pub W rTable j) p.targetTuple) := by
      intro j
      rw [tuple_congr _ _ _ (fun _ hn => rSwap_envR_out c pub W j (by simpa using hn)) _ hc]
      simp only [evalEmitExpr, rSwap_envR_out c pub W j hm]
    simpa only [rSwap_envW, he] using h
  · simp only [pullIn, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hk
    obtain ⟨⟨⟨hs, ht⟩, hm⟩, hc⟩ := hk
    unfold logupPullSat at h ⊢
    rw [hs, ht, find_wTable c, find_rTable c] at h ⊢
    simp only [rSwap_envW]
    have he : ∀ j, (evalEmitExpr (evalEmitColAt (d := wDescriptor c) pub (rSwap W) rTable j) (.col p.multiplicity),
        evalEmitTuple (evalEmitColAt (d := wDescriptor c) pub (rSwap W) rTable j) p.targetTuple) =
        (evalEmitExpr (evalEmitColAt (d := wDescriptor c) pub W rTable (swap01 j)) (.col p.multiplicity),
          evalEmitTuple (evalEmitColAt (d := wDescriptor c) pub W rTable (swap01 j)) p.targetTuple) := by
      intro j
      rw [tuple_congr _ _ _ (fun _ hn => rSwap_envR_in c pub W j (of_decide_eq_true hn)) _ hc]
      simp only [evalEmitExpr, rSwap_envR_in c pub W j hm]
    simp only [he]
    dsimp only at h ⊢
    rw [show (1 <<< rTable.logRows : Nat) = 65536 from rfl] at h ⊢
    have P := map_swap01_perm (fun j => (evalEmitExpr (evalEmitColAt (d := wDescriptor c) pub W rTable j)
      (.col p.multiplicity), evalEmitTuple (evalEmitColAt (d := wDescriptor c) pub W rTable j) p.targetTuple))
    simp only [Bool.and_eq_true] at h ⊢
    refine ⟨h.1, ?_⟩
    rw [(List.Perm.append_left _ P).all_eq]
    simp only [tupleWeightSum_perm P]
    exact h.2

/-- `rSwap` keeps a satisfying assignment of the word descriptor satisfying. -/
theorem rSwap_sat (h : Sat (wDescriptor c) pub W) : Sat (wDescriptor c) pub (rSwap W) :=
  ⟨fun g hg => rSwap_gate c pub W g hg (h.1 g hg),
   fun p hp => rSwap_pull c pub W p (List.all_eq_true.mp wPulls_kinds p hp) (h.2.1 p hp),
   fun _ hb => absurd hb (List.not_mem_nil),
   fun _ hb => absurd hb (List.not_mem_nil)⟩

end Swap

/-- A satisfying assignment of a region's statement need not hold the bits of the row in `r`:
`rSwap` of the honest witness satisfies it and has `b0 = 0` on row `1`. -/
theorem regionWitness_bits_not_forced {a b : Nat} (r : Region a b) (hr : r.IsWord)
    (hfit : regionCost r ≤ 2 ^ 24) (ins : Fin a → Nat) (hin : ∀ i, ins i < W64) :
    ∃ wit : TableAssignment, Sat (compileRegion r) (regionStatement r ins (r.eval ins)) wit ∧
      wit "r" "b0" 1 = Fp61.ofNat 0 ∧ Fp61.ofNat 0 ≠ Fp61.ofNat (1 / 2 ^ 0 % 2) := by
  refine ⟨rSwap (regionWitness r ins), rSwap_sat _ _ _ (compileRegion_complete r hr hfit ins hin), ?_⟩
  have h0 : rSwap (regionWitness r ins) "r" "b0" 1 = regionWitness r ins "r" "b0" 0 :=
    if_pos ⟨rfl, by decide⟩
  have h1 : regionWitness r ins "r" "b0" 0 = Fp61.ofNat (0 / 2 ^ 0 % 2) :=
    regionWitness_bit r ins 0 (by decide) 0 (by decide)
  exact ⟨h0.trans h1, by decide⟩

end Dsig.Compiler.RegionDescriptor
