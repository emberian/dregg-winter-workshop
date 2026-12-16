import ReadProjection

/-! ArenaQuery::bundle, including ragged row order and public port pins. -/
namespace ObservationBatch

open PanZk.Zkvm.WordCompile ReadProjection
set_option autoImplicit false

variable {n : Nat}

structure Observation where
  rows : List WordAndRow
  /-- Four argument wires followed by four result wires, with public values. -/
  ports : Fin 8 → Nat × Word

def index (i : Fin n) (j : Nat) := j * n + i.val

def lane (w : Trace) (i : Fin n) : Trace := w ∘ index i

def pack (hn : 0 < n) (ws : Fin n → Trace) : Trace :=
  fun k => ws ⟨k % n, Nat.mod_lt k hn⟩ (k / n)

theorem unpack (hn : 0 < n) (ws : Fin n → Trace) (i : Fin n) :
    lane (pack hn ws) i = ws i := by
  funext j
  have rem : index i j % n = i.val := by
    rw [index, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
  have div : index i j / n = j := by
    rw [index, Nat.add_comm, Nat.add_mul_div_right _ _ hn,
      Nat.div_eq_of_lt i.isLt, Nat.zero_add]
  change ws ⟨index i j % n, Nat.mod_lt _ hn⟩ (index i j / n) = ws i j
  rw [div, show (⟨index i j % n, Nat.mod_lt _ hn⟩ : Fin n) = i from Fin.ext rem]

variable (o : Fin n → Observation) (top : Nat) (w : Trace)

def interleave : List WordAndRow :=
  (List.range top).flatMap fun j =>
    (List.finRange n).filterMap fun i =>
      (o i).rows[j]?.map (WordAndRow.rename (index i))

theorem interleave_iff (bound : ∀ i, (o i).rows.length ≤ top) :
    Sat w (interleave o top) ↔ ∀ i, Sat (lane w i) (o i).rows := by
  constructor
  · intro h i r hr
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hr
    have lt := (List.getElem?_eq_some_iff.mp hj).choose
    apply (WordAndRow.sat_rename (index i) r w).mp
    apply h
    exact List.mem_flatMap.mpr ⟨j, List.mem_range.mpr (Nat.lt_of_lt_of_le lt (bound i)),
      List.mem_filterMap.mpr ⟨i,List.mem_finRange i,by simp [hj]⟩⟩
  · intro h r hr
    obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hr
    obtain ⟨i,_,hi⟩ := List.mem_filterMap.mp hj
    obtain ⟨row,mem,rfl⟩ := Option.map_eq_some_iff.mp hi
    exact (WordAndRow.sat_rename _ _ _).mpr (h i row (List.mem_iff_getElem?.mpr ⟨j,mem⟩))

def Pins (q : Observation) (v : Trace) := ∀ j, v (q.ports j).1 = (q.ports j).2

def pins : List WordAndRow :=
  (List.finRange 8).flatMap fun j => (List.finRange n).map fun i =>
    WordAndRow.eqLin (.word (index i ((o i).ports j).1)) (.const ((o i).ports j).2)

theorem pins_iff : Sat w (pins o) ↔ ∀ i, Pins (o i) (lane w i) := by
  simp only [Sat, pins, List.forall_mem_flatMap, List.forall_mem_map,
    List.mem_finRange, true_implies, WordAndRow.sat_eqLin_iff, WordLin.eval_word,
    WordLin.eval_const, Pins, lane, Function.comp_apply]
  exact ⟨fun h i j => h j i, fun h j i => h i j⟩

def bundle := interleave o top ++ if 1 < n then pins o else []

/-- The transition's public ports are those of lane zero. A singleton
omits redundant rows and relies on precisely that external check. -/
def Accept (hn : 0 < n) :=
  Sat w (bundle o top) ∧ Pins (o ⟨0,hn⟩) (lane w ⟨0,hn⟩)

def Valid (q : Observation) (v : Trace) := Sat v q.rows ∧ Pins q v

theorem bundle_iff (hn : 0 < n) (bound : ∀ i, (o i).rows.length ≤ top) :
    Accept o top w hn ↔ ∀ i, Valid (o i) (lane w i) := by
  have app : ∀ u v, Sat w (u ++ v) ↔ Sat w u ∧ Sat w v :=
    fun _ _ => by simp [Sat, or_imp, forall_and]
  rw [Accept, bundle, app, interleave_iff o top w bound]
  split
  · rw [pins_iff]
    exact ⟨fun h i => ⟨h.1.1 i,h.1.2 i⟩,
      fun h => ⟨⟨fun i => (h i).1,fun i => (h i).2⟩,(h _).2⟩⟩
  · constructor
    · intro h i
      have eq : i = ⟨0, hn⟩ := Fin.ext (by simp; omega)
      rw [eq]; exact ⟨h.1.1 _, h.2⟩
    · exact fun h => ⟨⟨fun i => (h i).1, by simp [Sat]⟩,(h _).2⟩

theorem bundle_exists (hn : 0 < n) (bound : ∀ i, (o i).rows.length ≤ top) :
    (∃ v, Accept o top v hn) ↔ ∀ i, ∃ v, Valid (o i) v := by
  constructor
  · rintro ⟨v,h⟩ i
    exact ⟨_,(bundle_iff o top v hn bound).mp h i⟩
  · intro h
    let ws := fun i => Classical.choose (h i)
    refine ⟨pack hn ws, (bundle_iff _ _ _ _ bound).mpr fun i => ?_⟩
    rw [unpack]
    exact Classical.choose_spec (h i)

/-- A lane containing the compiled read rows inherits bounded read semantics. -/
theorem lane_reads (hn : 0 < n) (bound : ∀ i, (o i).rows.length ≤ top)
    (h : Accept o top w hn) (i : Fin n) (a : Arena) (sites : List Site)
    (plan : Plan) (rows : List WordAndRow) (emitted : compile a sites plan = some rows)
    (contained : ∀ r ∈ rows, r ∈ (o i).rows) :
    ∀ s ∈ sites, s.Valid a (lane w i) :=
  projection.mp ⟨plan,rows,emitted,fun r hr =>
    ((bundle_iff o top w hn bound).mp h i).1 r (contained r hr)⟩

#assert_std_axioms lane_reads unpack interleave_iff pins_iff bundle_iff bundle_exists
end ObservationBatch
