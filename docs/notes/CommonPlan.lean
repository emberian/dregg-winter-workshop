import PrefixNet

/-!
Selective commitment meets simultaneous netting.

A position has a fixed stack of actions. For each threshold k (the action
that takes its height from k to k+1) there is an independently chosen
policy type. Its predicate can inspect the whole candidate plan. The
predicate must be monotone, and every combination of types must be possible.
Using the same type for several thresholds is a different promise.

This is a theorem about permission. Execution binding, availability of
collateral, proof cost, privacy and equilibrium incentives are separate.
-/
namespace CommonPlan
open PrefixNet
set_option autoImplicit false
variable {I A T : Type}

structure Rules (I T : Type) where
  accepts : I → Nat → T → Plan I → Prop
  up : ∀ i k t x y, Below x y → accepts i k t x → accepts i k t y

abbrev Profile (I T : Type) := I → Nat → T

variable (m : System I A) (r : Rules I T)

def Allowed (p : Profile I T) (x : Plan I) : Prop :=
  Feasible m x ∧ ∀ i k, k < x i → r.accepts i k (p i k) x

-- Changes to the policies for still-live actions must leave this bound valid.
def Bound (p : Profile I T) (x : Plan I) : Prop :=
  ∀ q : Profile I T, (∀ i k, x i ≤ k → q i k = p i k) →
  ∀ y, Allowed m r q y → Below y x

/-- One fixed profile actually realizes the common greatest plan.
No previous refusals need to be changed when a new refusal is recorded. -/
theorem worst (roster : List I) (all : ∀ i, i ∈ roster) (defaultType : T) :
    ∃ x p, (∀ q, Allowed m r q x) ∧ ∀ y, Allowed m r p y → Below y x := by
  classical
  have descend : ∀ n, ∀ x : Plan I, (roster.map x).sum ≤ n →
      Below x m.cap → ∀ p, Bound m r p x →
      ∃ z q, (∀ s, Allowed m r s z) ∧ ∀ y, Allowed m r q y → Below y z := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro x mass cap p bound
      by_cases ok : ∀ q, Allowed m r q x
      · exact ⟨x, p, ok, bound p (fun _ _ _ => rfl)⟩
      have witness : ∃ i k t, k < x i ∧
          ((∃ a, m.resources i a x < m.need i a (k+1)) ∨ ¬ r.accepts i k t x) := by
        obtain ⟨q, bad⟩ := Classical.not_forall.mp ok
        by_cases solvent : Feasible m x
        · have miss : ¬ ∀ i k, k < x i → r.accepts i k (q i k) x :=
            fun h => bad ⟨solvent, h⟩
          obtain ⟨i, h⟩ := Classical.not_forall.mp miss
          obtain ⟨k, h⟩ := Classical.not_forall.mp h
          have live : k < x i := Classical.byContradiction (fun e => h (fun l => False.elim (e l)))
          exact ⟨i, k, q i k, live, Or.inr (fun a => h (fun _ => a))⟩
        · have miss : ¬ ∀ i a, m.need i a (x i) ≤ m.resources i a x :=
            fun h => solvent ⟨cap, h⟩
          obtain ⟨i, h⟩ := Classical.not_forall.mp miss
          obtain ⟨a, h⟩ := Classical.not_forall.mp h
          have pos : 0 < x i := by
            by_cases z : x i = 0
            · simp [z, m.noCharge] at h
            · omega
          refine ⟨i, x i - 1, defaultType, by omega, Or.inl ⟨a, ?_⟩⟩
          rw [show x i - 1 + 1 = x i by omega]; omega
      obtain ⟨i, k, t, lt, reason⟩ := witness
      let z : Plan I := fun j => if j = i then k else x j
      let p' : Profile I T := fun j l => if j = i ∧ l = k then t else p j l
      have zi : z i = k := by simp [z]
      have le : Below z x := by
        intro j; by_cases e : j = i
        · simpa [z, e] using Nat.le_of_lt lt
        · simp [z, e]
      have smaller := strict_mass roster x z le i (all i) (by rw [zi]; exact lt)
      refine ih _ (Nat.lt_of_lt_of_le smaller mass) z (Nat.le_refl _)
        (fun j => Nat.le_trans (le j) (cap j)) p' ?_
      intro q agree y good
      have old : Below y x := by
        apply bound q _ y good
        intro j l h
        rw [agree j l (Nat.le_trans (le j) h)]
        simp only [p']
        split
        · next eq => obtain ⟨rfl,rfl⟩ := eq; omega
        · rfl
      have limit : y i ≤ k := by
        apply Classical.byContradiction; intro more
        rcases reason with ⟨a, bad⟩ | bad
        · have left := m.prefixCost i a (k+1) (y i) (by omega)
          have right := m.positiveReceipts i a y x old
          have middle := good.1.2 i a
          omega
        · have pick : q i k = t := by rw [agree i k (by omega)]; simp [p']
          have authorized := good.2 i k (by omega)
          rw [pick] at authorized
          exact bad (r.up i k t y x old authorized)
      intro j
      by_cases e : j = i
      · rw [e, zi]; exact limit
      · simpa [z, e] using old j
  exact descend _ m.cap (Nat.le_refl _) (fun _ => Nat.le_refl _)
    (fun _ _ => defaultType) (fun _ _ _ h => h.1.1)

/-- For one fixed profile there is a greatest permitted plan. This is `worst`
with a one-element type set whose only profile is `p`. -/
theorem greatest_allowed (roster : List I) (all : ∀ i, i ∈ roster) (p : Profile I T) :
    ∃ x, Allowed m r p x ∧ ∀ y, Allowed m r p y → Below y x := by
  let single : Rules I Unit :=
    ⟨fun i k _ x => r.accepts i k (p i k) x, fun i k _ x y le h => r.up i k (p i k) x y le h⟩
  obtain ⟨x, _, good, top⟩ := worst m single roster all ()
  exact ⟨x, good (fun _ _ => ()), fun y ok => top y ok⟩

/-- A uniform executable plan for an upward-closed objective. -/
theorem uniform (roster : List I) (all : ∀ i, i ∈ roster) (defaultType : T)
    (G : Plan I → Prop) (up : ∀ x y, Below x y → G x → G y) :
    (∀ p, ∃ x, Allowed m r p x ∧ G x) ↔ ∃ x, (∀ p, Allowed m r p x) ∧ G x := by
  constructor
  · intro can
    obtain ⟨x, p, good, top⟩ := worst m r roster all defaultType
    obtain ⟨y, ok, goal⟩ := can p
    exact ⟨x, good, up y x (top y ok) goal⟩
  · rintro ⟨x, good, goal⟩ p
    exact ⟨x, good p, goal⟩

/-- `uniform` with a separate nonempty type set `Ty i k` for every action,
including actions in the same stack. A profile chooses one element of each
set. The proof applies `uniform` with one common type, a whole dependent
profile, from which each action reads its own coordinate. -/
theorem uniform_actions {Ty : I → Nat → Type}
    (accepts : ∀ i k, Ty i k → Plan I → Prop)
    (grows : ∀ i k t x y, Below x y → accepts i k t x → accepts i k t y)
    (roster : List I) (all : ∀ i, i ∈ roster) (default : ∀ i k, Ty i k)
    (G : Plan I → Prop) (up : ∀ x y, Below x y → G x → G y) :
    (∀ p : (i : I) → (k : Nat) → Ty i k,
      ∃ x, (Feasible m x ∧ ∀ i k, k < x i → accepts i k (p i k) x) ∧ G x) ↔
    ∃ x, (∀ p : (i : I) → (k : Nat) → Ty i k,
      Feasible m x ∧ ∀ i k, k < x i → accepts i k (p i k) x) ∧ G x := by
  let common : Rules I ((i : I) → (k : Nat) → Ty i k) :=
    ⟨fun i k t x => accepts i k (t i k) x, fun i k t x y le h => grows i k (t i k) x y le h⟩
  constructor
  · intro can
    have each : ∀ q, ∃ x, Allowed m common q x ∧ G x := by
      intro q
      obtain ⟨x, ok, goal⟩ := can (fun i k => q i k i k)
      exact ⟨x, ok, goal⟩
    obtain ⟨x, good, goal⟩ := (uniform m common roster all default G up).mp each
    exact ⟨x, fun p => good (fun _ _ => p), goal⟩
  · rintro ⟨x, good, goal⟩ p
    exact ⟨x, good p, goal⟩


namespace Shared

-- Two fully funded positions. A (false) has two actions, B (true) one.
-- A's first action is the objective. No incoming funds are required.
def book : System Bool Unit where
  cap i := if i then 1 else 2
  need _ _ n := n
  resources i _ _ := if i then 1 else 2
  noCharge _ _ := rfl
  prefixCost _ _ _ _ h := h
  positiveReceipts _ _ _ _ _ := Nat.le_refl _

-- B agrees only when both A actions execute. Type false accepts the
-- first A action only. Type true authorizes both if B participates.
def policy : Rules Bool Bool where
  accepts i k t x :=
    if i then 2 ≤ x false else if t then 1 ≤ x true else k = 0
  up i k t x y le h := by
    cases i <;> cases t <;> simp at h ⊢
    all_goals first | exact h | exact Nat.le_trans h (le _)

def world (secret : Bool) : Profile Bool Bool := fun _ _ => secret

def settle (secret : Bool) : Plan Bool :=
  fun i => if secret then (if i then 1 else 2) else (if i then 0 else 1)

def succeeds (secret : Bool) (x : Plan Bool) : Prop :=
  Allowed book policy (world secret) x ∧ 1 ≤ x false

theorem covered (s : Bool) : succeeds s (settle s) := by
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro i; cases s <;> cases i <;> decide
  · intro i a; cases s <;> cases i <;> cases a <;> decide
  · intro i k active
    cases s <;> cases i <;> simp [policy, world, settle] at active ⊢ <;> omega
  · cases s <;> decide

-- Any party that observes the complete successful plan learns the bit.
theorem reveals (s : Bool) (x : Plan Bool) (h : succeeds s x) :
    (s = true ↔ 1 ≤ x true) := by
  have a := h.1.2 false 0 h.2
  cases s
  · simp
    have b := h.1.2 true 0
    have c := h.1.2 false 1
    simp [policy, world] at b c
    omega
  · simpa [policy, world] using a

theorem no_uniform : ¬ ∃ x, ∀ s, succeeds s x := by
  rintro ⟨x, good⟩
  have ht := (reveals true x (good true)).mp rfl
  exact Bool.false_ne_true ((reveals false x (good false)).mpr ht)

-- Independent variation would admit a third policy profile which
-- requires B for action one but refuses action two, blocking settlement.
theorem mixed_stalls (x : Plan Bool)
    (h : Allowed book policy (fun _ k => decide (k = 0)) x) : x false = 0 := by
  have a := h.2 false 0
  have b := h.2 true 0
  have c := h.2 false 1
  simp [policy] at a b c
  omega

end Shared
end CommonPlan
