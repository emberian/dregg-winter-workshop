import PrefixNet

/-! Semantic contract of the packed private permission circuit, per slot.
The selected arm of each leg already incorporates its payer's earlier
legs. Publication and authentication of that selection are separate. -/
namespace PermissionCircuit
set_option autoImplicit false
open PrefixNet

variable {I : Type}
abbrev State (I : Type) := I → Bool

-- None is a refusal. Some [] is unconditional authority.
abbrev Gates (I : Type) := I → Option (List I)

def permits (p : Gates I) (x : State I) (i : I) : Bool :=
  match p i with
  | none => false
  | some deps => deps.all x

def closed (p : Gates I) (x : State I) :=
  ∀ i, x i = true → permits p x i = true

def round (p : Gates I) (x : State I) : State I :=
  fun i => x i && permits p x i

def run (p : Gates I) : Nat → State I
  | 0 => fun _ => true
  | n+1 => round p (run p n)

theorem keeps (p : Gates I) (n : Nat) (y : State I) (ok : closed p y) :
    ∀ i, y i = true → run p n i = true := by
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro i hi
    apply Bool.and_eq_true_iff.mpr
    refine ⟨ih i hi, ?_⟩
    have h := ok i hi
    unfold permits at h ⊢
    cases e : p i with
    | none => simp_all
    | some deps =>
      simp_all [List.all_eq_true]

def size (roster : List I) (x : State I) : Nat :=
  (roster.map (fun i => (x i).toNat)).sum

theorem falls (roster : List I) (all : ∀ i, i ∈ roster) (p : Gates I) (x : State I)
    (h : ¬ closed p x) : size roster (round p x) < size roster x := by
  obtain ⟨i, miss⟩ := Classical.not_forall.mp h
  apply strict_mass roster (fun j => (x j).toNat) (fun j => (round p x j).toNat) _ i (all i)
  · cases a : x i <;> cases b : permits p x i <;> simp_all [round]
  · intro j
    cases a : x j <;> cases b : permits p x j <;> simp [round,a,b]

theorem stable (p : Gates I) (x : State I) (h : closed p x) : round p x = x := by
  funext i
  cases e : x i with
  | false => simp [round,e]
  | true => simp [round,e,h i e]

theorem greatest (roster : List I) (all : ∀ i, i ∈ roster) (p : Gates I) :
    closed p (run p roster.length) ∧
    ∀ y, closed p y → ∀ i, y i = true → run p roster.length i = true := by
  refine ⟨?_, keeps p _⟩
  have bound : ∀ k, ¬ closed p (run p k) → size roster (run p k) + k < roster.length + 1 := by
    intro k
    induction k with
    | zero =>
      intro _
      suffices size roster (run p 0) = roster.length by omega
      clear all
      unfold size
      induction roster with
      | nil => rfl
      | cons i l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; simp [run,Nat.add_comm]
    | succ k ih =>
      intro bad
      have prev : ¬ closed p (run p k) := by
        intro yes
        apply bad
        rw [run, stable p _ yes]
        exact yes
      have decrease := falls roster all p _ prev
      have := ih prev
      rw [run]
      omega
  apply Classical.byContradiction
  intro h
  have := bound roster.length h
  have := falls roster all p _ h
  omega

-- One unit is either returned to the payer or credited to the recipient.
theorem conservation (x : State I) (legs : List I) :
    (legs.map (fun i => (x i).toNat)).sum +
    (legs.map (fun i => (!x i).toNat)).sum = legs.length := by
  induction legs with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    cases x i <;> simp <;> omega

end PermissionCircuit
