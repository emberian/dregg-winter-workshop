import BonsaiEvidence

/-!
From the repository root:

    d=$(mktemp -d)
    (cd hfhss/lean && lean +v4.37.0-rc2 -j2 -R Hfhss -o "$d/BonsaiEvidence.olean" Hfhss/BonsaiEvidence.lean)
    LEAN_PATH="$d" lean +v4.37.0-rc2 -j2 docs/notes/OneSeam.lean

An exact single-state substitution model. k counts steps left. The
accumulator is correct and stays unchanged at the substitution. After
it, the monitor and all substantive operations run faithfully. Compare
the final view and register with those of the original trajectory.
No claim about who authenticates these observations, time to construct
the functions, or hiding. A prover free to report a register can lie.
-/
namespace OneSeam
open Hfhss.BonsaiEvidence

variable {X Y : Type} {N : Nat} [NeZero N]

structure Chain (X Y : Type) where
  step : Nat → X → X
  view : X → Y

def future (c : Chain X Y) : Nat → X → Y
  | 0, x => c.view x
  | k+1, x => future c k (c.step k x)

-- Only the current state and the remaining length enter the emission.
-- k = 0 allows one last observation before the terminal view is projected.
def run (c : Chain X Y) (emit : Nat → X → Fin N) : Nat → X → Fin N → Fin N
  | 0, x, a => a + emit 0 x
  | k+1, x, a => run c emit k (c.step k x) (a + emit (k+1) x)

def Distinguishes (c : Chain X Y) (T : Nat) (emit : Nat → X → Fin N) : Prop :=
  ∀ k, k ≤ T → ∀ a x y, future c k x = future c k y →
    run c emit k x a = run c emit k y a → x = y

/-- A time-dependent potential. The local correction is calculated
from the intended transition, never by subtracting the observed next state. -/
def difference (c : Chain X Y) (code : Nat → X → Fin N) : Nat → X → Fin N
  | 0, x => code 0 x
  | k+1, x => code (k+1) x - code k (c.step k x)

theorem telescope (c : Chain X Y) (code : Nat → X → Fin N)
    (k : Nat) (x : X) (a : Fin N) :
    run c (difference c code) k x a = a + code k x := by
  induction k generalizing x a with
  | zero => rfl
  | succ k ih =>
    rw [run, difference, ih]
    grind

/-- A fixed additive register works exactly when its alphabet is large
enough at every individual cut. It need not store all those labels. -/
theorem one_register (c : Chain X Y) (T : Nat) (n : Nat) [NeZero n] :
    (∃ emit : Nat → X → Fin n, Distinguishes c T emit) ↔
    ∀ k, k ≤ T → Fits (future c k) id n := by
  classical
  constructor
  · rintro ⟨emit, ok⟩ k hk
    let tag := fun x => run c emit k x 0
    let decode := fun y t =>
      if h : ∃ x, future c k x = y ∧ tag x = t then some h.choose else none
    refine ⟨tag, decode, ?_⟩
    intro x
    dsimp only [decode]
    split
    · rename_i h
      exact congrArg some (ok k hk 0 _ _ h.choose_spec.1 h.choose_spec.2)
    · rename_i h
      exact False.elim (h ⟨x,rfl,rfl⟩)
  · intro fits
    let code := fun k => if hk : k ≤ T then (fits k hk).choose else fun _ => 0
    refine ⟨difference c code, ?_⟩
    intro k hk a x y eq report
    rw [telescope, telescope] at report
    have tags : code k x = code k y := by grind
    dsimp only [code] at tags
    rw [dite_eq_left hk] at tags
    obtain ⟨decode, exactTag⟩ := (fits k hk).choose_spec
    have e := exactTag x
    rw [eq, tags, exactTag] at e
    exact (Option.some.inj e).symm

theorem worst_fiber (c : Chain X Y) (T : Nat) (n : Nat) [NeZero n]
    (catalog : ∀ k, Catalog (future c k) id) :
    (∃ emit : Nat → X → Fin n, Distinguishes c T emit) ↔
      ∀ k, k ≤ T → (catalog k).index ≤ n := by
  rw [one_register]
  exact forall_congr' (fun k => forall_congr' fun _ => fits_iff (catalog k) n)

end OneSeam
