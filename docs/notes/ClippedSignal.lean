import DarkLadder

/-!
From docs/notes run
    d=$(mktemp -d)
    lean +v4.37.0-rc2 -j2 -o "$d/DarkLadder.olean" DarkLadder.lean
    LEAN_PATH="$d" lean +v4.37.0-rc2 -j2 ClippedSignal.lean

Bounded integer state with saturation. Every transition uses the preceding
output as its input. Requests and capacity must be fixed independently.
No proof of wire authentication, range checking or finite-field lifting.
-/
namespace ClippedSignal

def clip (c : Int) (ok : 0 < c) (x d : Int) :=
  DarkLadder.applyBlock ⟨d, 0, c, by omega⟩ x

-- Candidate y. Upper spill u is supplied, lower spill l is derived.
def loss (c z y u : Int) :=
  y*y + (z-y)*(z-y) + 2*c*u - z*z

theorem split (c z y u : Int) :
    loss c z y u = 2*((c-y)*u + y*(y+u-z)) := by
  unfold loss
  grind

theorem local_law {c z y u : Int} (hc : 0 < c) (hy : 0 ≤ y) (cap : y ≤ c)
    (hu : 0 ≤ u) (hl : 0 ≤ y+u-z) :
    0 ≤ loss c z y u ∧
    (loss c z y u = 0 ↔ y = max 0 (min c z) ∧ u = max 0 (z-c)) := by
  rw [split]
  have h₁ := Int.mul_nonneg (show 0 ≤ c-y by omega) hu
  have h₂ := Int.mul_nonneg hy hl
  refine ⟨by omega, ?_⟩
  constructor
  · intro h
    have e₁ : (c-y)*u = 0 := by omega
    have e₂ : y*(y+u-z) = 0 := by omega
    have := Int.mul_eq_zero.mp e₁
    have := Int.mul_eq_zero.mp e₂
    omega
  · rintro ⟨rfl,rfl⟩
    by_cases lo : z ≤ 0
    · rw [show max 0 (min c z) = 0 by omega, show max 0 (z-c) = 0 by omega]
      simp
    by_cases hi : c ≤ z
    · rw [show max 0 (min c z) = c by omega, show max 0 (z-c) = z-c by omega]
      grind
    rw [show max 0 (min c z) = z by omega, show max 0 (z-c) = 0 by omega]
    simp

-- A unit request with public direction. Under the linear local conditions
-- the only choices are moving one unit and declining it.
structure Tick where
  up : Bool
  y : Int

def request (t : Tick) : Int := if t.up then 1 else -1

def admissible (c x : Int) (t : Tick) :=
  0 ≤ x ∧ x ≤ c ∧ 0 ≤ t.y ∧ t.y ≤ c ∧
    (if t.up then x ≤ t.y ∧ t.y ≤ x+1 else x-1 ≤ t.y ∧ t.y ≤ x)

-- Predicted change in energy. Neither branch squares an interior state.
def work (c x : Int) (t : Tick) : Int :=
  if t.up then 2*x + 1 - (2*c+1)*(x+1-t.y)
  else 1 - 2*x - (t.y+1-x)

theorem unit_law (c : Int) (hc : 0 < c) (x : Int) (t : Tick)
    (ok : admissible c x t) :
    work c x t ≤ t.y*t.y - x*x ∧
    (work c x t = t.y*t.y - x*x ↔ t.y = clip c hc x (request t)) := by
  rcases t with ⟨up,y⟩
  cases up <;> simp [admissible, work, request, clip, DarkLadder.applyBlock] at ok ⊢
  · rcases (show y = x ∨ y = x-1 by omega) with rfl | rfl
    · grind
    · have : max 0 (min c (x + -1)) = x-1 := by omega
      grind
  · rcases (show y = x ∨ y = x+1 by omega) with rfl | rfl
    · grind
    · have : max 0 (min c (x+1)) = x+1 := by omega
      grind

def finish (x : Int) : List Tick → Int
  | [] => x
  | t :: ts => finish t.y ts

def linear (c x : Int) : List Tick → Int
  | [] => 0
  | t :: ts => work c x t + linear c t.y ts

def wired (c x : Int) : List Tick → Prop
  | [] => True
  | t :: ts => admissible c x t ∧ wired c t.y ts

def exactRun (c : Int) (hc : 0 < c) (x : Int) : List Tick → Prop
  | [] => True
  | t :: ts => t.y = clip c hc x (request t) ∧ exactRun c hc t.y ts

/-- One scalar equality suffices for any number of locally admissible
    deviations. Exactness assumes the same state at each shared wire. -/
theorem exact (c : Int) (hc : 0 < c) (x : Int) (ts : List Tick)
    (ok : wired c x ts) :
    linear c x ts ≤ finish x ts * finish x ts - x*x ∧
    (linear c x ts = finish x ts * finish x ts - x*x ↔ exactRun c hc x ts) := by
  induction ts generalizing x with
  | nil => simp [finish, linear, exactRun]
  | cons t ts ih =>
    obtain ⟨le, eq⟩ := unit_law c hc x t ok.1
    obtain ⟨le', eq'⟩ := ih t.y ok.2
    simp only [linear, finish, exactRun, ← eq, ← eq']
    omega

-- Read the candidate's directions, but never its proposed intermediate
-- states, to define the exact reference. Directions are externally fixed.
def reference (c : Int) (hc : 0 < c) (x : Int) : List Tick → Int
  | [] => x
  | t :: ts => reference c hc (clip c hc x (request t)) ts

def defect (c x : Int) (ts : List Tick) :=
  finish x ts * finish x ts - x*x - linear c x ts

theorem unit_defect (c : Int) (hc : 0 < c) (x : Int) (t : Tick)
    (ok : admissible c x t) :
    let z := clip c hc x (request t)
    let e := t.y*t.y - x*x - work c x t
    2*(t.y-z) ≤ e ∧ 2*(z-t.y) ≤ e ∧ e ≤ 2*c := by
  rcases t with ⟨up,y⟩
  cases up <;> simp [admissible, work, request, clip, DarkLadder.applyBlock] at ok ⊢
  · rcases (show y = x ∨ y = x-1 by omega) with rfl | rfl
    · grind
    · have : max 0 (min c (x + -1)) = x-1 := by omega
      grind
  · rcases (show y = x ∨ y = x+1 by omega) with rfl | rfl
    · grind
    · have : max 0 (min c (x+1)) = x+1 := by omega
      grind

theorem bound (c : Int) (hc : 0 < c) (x : Int) (ts : List Tick)
    (ok : wired c x ts) :
    0 ≤ defect c x ts ∧ defect c x ts ≤ 2*c*ts.length := by
  induction ts generalizing x with
  | nil => simp [defect, finish, linear]
  | cons t ts ih =>
    have h := ih t.y ok.2
    have u := unit_defect c hc x t ok.1
    simp only [defect, finish, linear, List.length_cons, Int.natCast_add, Int.natCast_one,
      Int.mul_add, Int.mul_one] at h ⊢
    omega

theorem nonexpanding (c : Int) (hc : 0 < c) (x z d : Int) :
    clip c hc x d - clip c hc z d ≤ max (x-z) (z-x) := by
  unfold clip DarkLadder.applyBlock
  omega

/-- One aggregate defect controls terminal errors even for a changed
    starting state. The statement never assumes the first output is exact. -/
theorem tube (c : Int) (hc : 0 < c) (x z r : Int) (ts : List Tick)
    (ok : wired c x ts) (lo : 2*(x-z) ≤ r) (hi : 2*(z-x) ≤ r) :
    2*(finish x ts - reference c hc z ts) ≤ defect c x ts + r ∧
    2*(reference c hc z ts - finish x ts) ≤ defect c x ts + r := by
  induction ts generalizing x z r with
  | nil => simpa [defect, finish, reference, linear] using And.intro lo hi
  | cons t ts ih =>
    let next := clip c hc z (request t)
    have le := nonexpanding c hc x z (request t)
    have ge := nonexpanding c hc z x (request t)
    have localBound := unit_defect c hc x t ok.1
    have h := ih t.y next (t.y*t.y - x*x - work c x t + r) ok.2
      (by unfold next; omega) (by unfold next; omega)
    simp only [defect, finish, linear, reference, next] at h ⊢
    omega

theorem lift_zero (c : Int) (hc : 0 < c) (x p : Int) (ts : List Tick)
    (ok : wired c x ts) (room : 2*c*ts.length < p) :
    defect c x ts % p = 0 ↔ exactRun c hc x ts := by
  have h := bound c hc x ts ok
  rw [Int.emod_eq_of_lt h.1 (by omega), ← (exact c hc x ts ok).2]
  unfold defect
  omega

end ClippedSignal
