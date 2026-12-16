/-!
Run lean +v4.37.0-rc2 -j2 docs/notes/PrefixNet.lean.

Each position owns an exclusive stack of authorized atomic payments.
Plan i is how many initial actions to execute. Resources include starting
deposits and receipts credited in the same atomic settlement. The concrete
reference uses sums of nonnegative transfer legs. Here we require the
monotonicity of those sums and a feasible empty plan. This abstraction
does not enforce conservation between legs, authority, or atomic posting.
-/
namespace PrefixNet
set_option autoImplicit false

abbrev Plan (I : Type) := I → Nat

variable {I A : Type}

def Below (x y : Plan I) : Prop := ∀ i, x i ≤ y i

structure System (I A : Type) where
  cap : Plan I
  need : I → A → Nat → Nat
  resources : I → A → Plan I → Nat
  noCharge : ∀ i a, need i a 0 = 0
  prefixCost : ∀ i a u v, u ≤ v → need i a u ≤ need i a v
  positiveReceipts : ∀ i a x y, Below x y → resources i a x ≤ resources i a y

variable (m : System I A)

def Feasible (x : Plan I) : Prop :=
  Below x m.cap ∧ ∀ i a, m.need i a (x i) ≤ m.resources i a x

def Greatest (x : Plan I) : Prop :=
  Feasible m x ∧ ∀ y, Feasible m y → Below y x

theorem empty : Feasible m (fun _ => 0) :=
  ⟨fun _ => Nat.zero_le _, fun i a => by simp [m.noCharge]⟩

theorem join {x y : Plan I} (hx : Feasible m x) (hy : Feasible m y) :
    Feasible m (fun i => max (x i) (y i)) := by
  refine ⟨fun i => Nat.max_le.mpr ⟨hx.1 i, hy.1 i⟩, ?_⟩
  intro i a
  dsimp only
  rcases Nat.le_total (x i) (y i) with h | h
  · rw [Nat.max_eq_right h]
    exact Nat.le_trans (hy.2 i a) (m.positiveReceipts i a _ _ (fun _ => Nat.le_max_right ..))
  · rw [Nat.max_eq_left h]
    exact Nat.le_trans (hx.2 i a) (m.positiveReceipts i a _ _ (fun _ => Nat.le_max_left ..))

-- All removals within a rank are justified against the same old plan.
-- Each shortened stack must be short at its FIRST omitted payment.
def Cut (x y : Plan I) : Prop :=
  Below y x ∧ ∀ i, y i < x i →
    ∃ a, m.resources i a x < m.need i a (y i + 1)

theorem retains {x y z : Plan I} (step : Cut m x y)
    (good : Feasible m z) (before : Below z x) : Below z y := by
  intro i
  have upper := before i
  by_cases h : z i ≤ y i
  · exact h
  obtain ⟨a, bad⟩ := step.2 i (by omega)
  have lo := m.prefixCost i a (y i + 1) (z i) (by omega)
  have hi := m.positiveReceipts i a z x before
  have ok := good.2 i a
  omega

-- stage t is the prefix of the surviving and rank > t actions.
-- An unchanged stage may pad the witness. Terminal feasibility matters.
structure Certificate (x : Plan I) where
  depth : Nat
  stage : Nat → Plan I
  top : stage 0 = m.cap
  last : stage depth = x
  cut : ∀ t, t < depth → Cut m (stage t) (stage (t+1))
  feasible : Feasible m x

theorem sound {x : Plan I} (proof : Certificate m x) : Greatest m x := by
  refine ⟨proof.feasible, ?_⟩
  intro y good
  have h : ∀ t, t ≤ proof.depth → Below y (proof.stage t) := by
    intro t bound
    induction t with
    | zero => rw [proof.top]; exact good.1
    | succ t ih => exact retains m (proof.cut t bound) good (ih (by omega))
  rw [← proof.last]
  exact h _ (Nat.le_refl _)

theorem confluence {x y : Plan I} (px : Certificate m x) (py : Certificate m y) :
    x = y := by
  funext i
  exact Nat.le_antisymm ((sound m py).2 x px.feasible i)
    ((sound m px).2 y py.feasible i)

-- A complete run exists on finite rosters. Start at the caps. As long as
-- some position is insolvent, removing its last action is a valid cut.
private theorem strict_mass (xs : List I) (x y : Plan I) (h : Below y x)
    (i : I) (present : i ∈ xs) (lt : y i < x i) :
    (xs.map y).sum < (xs.map x).sum := by
  have weak : ∀ l : List I, (l.map y).sum ≤ (l.map x).sum := by
    intro l
    induction l with
    | nil => simp
    | cons j _ ih => simpa only [List.map_cons, List.sum_cons] using Nat.add_le_add (h j) ih
  induction xs with
  | nil => simp at present
  | cons j js ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp present with rfl | mem
    · have := weak js; omega
    · have := ih mem; have := h j; omega

theorem exists_greatest (roster : List I) (all : ∀ i, i ∈ roster) :
    ∃ x, Greatest m x := by
  classical
  have descend : ∀ n, ∀ x : Plan I, (roster.map x).sum ≤ n → Below x m.cap →
      (∀ z, Feasible m z → Below z x) → ∃ y, Greatest m y := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro x mass cap upper
      by_cases ok : ∀ i a, m.need i a (x i) ≤ m.resources i a x
      · exact ⟨x, ⟨cap, ok⟩, upper⟩
      obtain ⟨i, h⟩ := Classical.not_forall.mp ok
      obtain ⟨a, bad⟩ := Classical.not_forall.mp h
      have pos : 0 < x i := by
        apply Classical.byContradiction; intro miss
        have z : x i = 0 := by omega
        simp [z, m.noCharge] at bad
      let y : Plan I := fun j => if j = i then x j - 1 else x j
      have cut : Cut m x y := by
        constructor
        · intro j; dsimp [y]; split <;> omega
        · intro j hj
          by_cases e : j = i
          · subst j
            have t : y i + 1 = x i := by simp [y]; omega
            exact ⟨a, by rw [t]; omega⟩
          · simp [y, e] at hj
      have decr := strict_mass roster x y cut.1 i (all i) (by simp [y]; omega)
      exact ih _ (Nat.lt_of_lt_of_le decr mass) y (Nat.le_refl _)
        (fun j => Nat.le_trans (cut.1 j) (cap j))
        (fun z hz => retains m cut hz (upper z hz))
  exact descend _ m.cap (Nat.le_refl _) (fun _ => Nat.le_refl _) (fun _ h => h.1)

end PrefixNet
