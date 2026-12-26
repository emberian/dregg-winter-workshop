import Coordination.DenominationsTableThree
import Coordination.DenominationsTableMore

/-! # The table of optima

Every entry of the two lists of rows is the optimum in mean over all rules with weights in
any ordered field, and past the end of a row no multiset can pay every demand vector. -/
namespace Coordination.Denominations.Minimax
open OrderedField

variable {F : Type u} [OrderedField F] {ds : List Nat} {r B d : Nat}

/-- The optima for `r = 3` with `B = 4, …, 13` and for larger `r`. -/
def table : List Row := rowsThree ++ rowsMore

theorem table_size : (table.map fun w => w.values.length).sum = 75 := by decide

private theorem table_certified : ∀ w ∈ table, ∃ codes, w.check codes = true := by
  simp only [table, rowsThree, rowsMore, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨⟨_,row_3_4_checked⟩, ⟨_,row_3_5_checked⟩, ⟨_,row_3_6_checked⟩, ⟨_,row_3_7_checked⟩,
    ⟨_,row_3_8_checked⟩, ⟨_,row_3_9_checked⟩, ⟨_,row_3_10_checked⟩, ⟨_,row_3_11_checked⟩,
    ⟨_,row_3_12_checked⟩, ⟨_,row_3_13_checked⟩, ⟨_,row_4_5_checked⟩, ⟨_,row_4_6_checked⟩,
    ⟨_,row_4_7_checked⟩, ⟨_,row_4_8_checked⟩, ⟨_,row_4_9_checked⟩, ⟨_,row_4_10_checked⟩,
    ⟨_,row_4_11_checked⟩, ⟨_,row_4_12_checked⟩, ⟨_,row_5_6_checked⟩, ⟨_,row_5_7_checked⟩,
    ⟨_,row_5_8_checked⟩, ⟨_,row_5_9_checked⟩, ⟨_,row_5_10_checked⟩, ⟨_,row_5_11_checked⟩,
    ⟨_,row_6_10_checked⟩⟩

/-- Entry `k` of a row is the optimum at compression `k+1`. -/
theorem table_optimum {w : Row} (hw : w ∈ table) {k : Nat} {v : Nat × Nat}
    (hk : w.values[k]? = some v) : MeanOptimum F w.B w.r (k+1) ((v.1 : F) / v.2) := by
  obtain ⟨codes,h⟩ := table_certified w hw
  exact w.sound h k v hk

/-- A multiset with a rule pays every demand vector. -/
theorem Rule.universal (p : Rule F ds r) (hr : 0 < r) : universal (r-1) ds := by
  intro x len bal
  obtain ⟨i,hi⟩ := p.exists_route (by omega) bal
  exact ⟨ds,i,.refl _,hi⟩

/-- The rows are complete: at a larger compression no multiset pays every demand vector. -/
theorem table_end {w : Row} (hw : w ∈ table) (hd : w.values.length < d)
    (hB : ds.sum = w.B) (len : ds.length + d = w.B) : ¬universal (w.r-1) ds := by
  intro h
  have all : ∀ w ∈ table, 3 ≤ w.r ∧ capacity (w.r-1) (w.B - (w.values.length+1)) < w.B := by decide
  obtain ⟨hr,lt⟩ := all w hw
  have le := upper (by omega) ds h
  have := capacity_mono (w.r-1) ds.length (w.B - (w.values.length+1)) (by omega)
  omega

/-- With four recipients and compression four of ten, or five of twelve, a multiset that
pays every demand vector has a part of size three. -/
theorem three_needed_four (h : (B = 10 ∧ d = 4) ∨ (B = 12 ∧ d = 5)) (pos : Counts.positive ds)
    (hB : ds.sum = B) (len : ds.length + d = B) (all : universal 3 ds) : 3 ∈ ds := by
  obtain ⟨e,he,_,perm⟩ := shape_complete pos (len.trans hB.symm)
  have cov := necessary 3 ds all
  have cov' : ∀ t, min B (3*t) ≤ small t (shape e ds.length) := fun t => by
    have := cov t
    rwa [hB, show small t ds = small t (shape e ds.length) from sum_perm (perm.map _)] at this
  apply perm.mem_iff.mpr
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have hm : ds.length = 6 := by omega
    rw [hm] at he cov' ⊢
    have all : ∀ e ∈ splits 4 6 4, (∀ t < 11, min 10 (3*t) ≤ small t (shape e 6)) →
      3 ∈ shape e 6 := by decide
    exact all e he fun t _ => cov' t
  · have hm : ds.length = 7 := by omega
    rw [hm] at he cov' ⊢
    have all : ∀ e ∈ splits 5 7 5, (∀ t < 13, min 12 (3*t) ≤ small t (shape e 7)) →
      3 ∈ shape e 7 := by decide
    exact all e he fun t _ => cov' t

/-! ## Generating multisets of small parts -/

/-- A generating multiset with a part larger than one has at least `n` units. -/
theorem units_needed {n a : Nat} (h : universal n ds) (ha : a ∈ ds) (big : 1 < a) :
    n ≤ ds.count 1 := by
  have c := necessary n ds h 1
  have s : small 1 ds = ds.count 1 := by
    clear h c ha
    induction ds with
    | nil => rfl
    | cons b ds ih =>
      simp only [small, List.map_cons, List.sum_cons, List.count_cons, beq_iff_eq] at *
      rw [ih]
      split <;> split <;> omega
  have strict : ds.count 1 + a ≤ ds.sum := by
    clear h c s
    induction ds with
    | nil => simp at ha
    | cons b ds ih =>
      have one : ∀ l : List Nat, l.count 1 ≤ l.sum := by
        intro l
        induction l with
        | nil => simp
        | cons c l ih => rw [List.count_cons, List.sum_cons]; simp only [beq_iff_eq]; split <;> omega
      have := one ds
      rw [List.count_cons, List.sum_cons]
      simp only [beq_iff_eq]
      rcases List.mem_cons.mp ha with rfl | ha
      · split <;> omega
      · have := ih ha
        split <;> omega
  rw [s] at c
  omega

/-- Twos and ones are generating for `n+1` recipients up to `2d = B-n`. -/
theorem twos_universal {n : Nat} (hd : 0 < d) (hB : 2*d ≤ B) :
    universal n (parts B d) ↔ 2*d + n ≤ B := by
  constructor
  · intro h
    have := units_needed h (a := 2) (by simp [parts]; omega) (by decide)
    simp [parts, List.count_replicate] at this
    omega
  · intro h
    rw [criterion]
    intro t
    rw [parts_sum hB]
    match t with
    | 0 => simp
    | 1 => simp [small, parts, List.sum_replicate_nat]; omega
    | t+2 =>
      rw [small_eq _ _ (by intro a ha; simp [parts] at ha; omega), parts_sum hB]
      exact Nat.min_le_left ..

end Coordination.Denominations.Minimax
