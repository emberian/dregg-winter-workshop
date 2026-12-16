import ClippedSignal
import BoundedMenu

/-!
See signal-cuts.md for the build. Each channel has a fixed sequence of
signed unit requests. Only its proposed states may vary. All sums here
are exact integers. A cryptographic encoding must bind the requests and
the trajectory and separately justify the absence of modular wraparound.
-/
namespace DecisionTube
open ClippedSignal DecisionInterface BoundedMenu
variable {n : Nat} {c : Int}

structure Panel (n : Nat) (c : Int) where
  start : Fin n → Int
  trajectory : Fin n → List Tick
  valid : ∀ i, wired c (start i) (trajectory i)

def observed (p : Panel n c) (i : Fin n) := finish (p.start i) (p.trajectory i)
def truth (hc : 0 < c) (p : Panel n c) (i : Fin n) :=
  reference c hc (p.start i) (p.trajectory i)
def error (hc : 0 < c) (p : Panel n c) (i : Fin n) := truth hc p i - observed p i
def bill (p : Panel n c) (i : Fin n) := defect c (p.start i) (p.trajectory i)
def total (p : Panel n c) := ((List.finRange n).map (bill p)).sum

private theorem two {I : Type} (f : I → Int) (pos : ∀ i, 0 ≤ f i) (xs : List I)
    (i j : I) (distinct : i ≠ j) (hi : i ∈ xs) (hj : j ∈ xs) :
    f i + f j ≤ (xs.map f).sum := by
  have nonneg : ∀ ys : List I, 0 ≤ (ys.map f).sum := by
    intro ys
    induction ys with
    | nil => simp
    | cons a _ h => simp only [List.map_cons, List.sum_cons]; exact Int.add_nonneg (pos a) h
  have one : ∀ (y : I) (ys : List I), y ∈ ys → f y ≤ (ys.map f).sum := by
    intro y ys mem
    induction ys with
    | nil => simp at mem
    | cons a ys h =>
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp mem with rfl | h'
      · have := nonneg ys; omega
      · have := h h'; have := pos a; omega
  induction xs with
  | nil => simp at hi
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hi with rfl | hit
    · have := one j xs ((List.mem_cons.mp hj).resolve_left (Ne.symm distinct)); omega
    rcases List.mem_cons.mp hj with rfl | hjt
    · have := one i xs hit; omega
    have := ih hit hjt; have := pos a; omega

theorem spread (hc : 0 < c) (p : Panel n c) {B : Nat} (budget : total p ≤ 2*(B:Int)) :
    Spread B (error hc p) := by
  intro i j
  by_cases e : i = j
  · subst i; omega
  have pos (k) : 0 ≤ bill p k := (bound c hc _ _ (p.valid k)).1
  have pair := two (bill p) pos (List.finRange n) i j e
    (List.mem_finRange _) (List.mem_finRange _)
  have a := (tube c hc (p.start i) (p.start i) 0 _ (p.valid i) (by omega) (by omega)).2
  have b := (tube c hc (p.start j) (p.start j) 0 _ (p.valid j) (by omega) (by omega)).1
  unfold total at budget
  unfold error truth observed
  unfold bill at pair budget
  omega

/-- Certify the original decision even with inexact arithmetic. Edits
    made later consume their own allowance. No particular runner-up or
    its identity has to be selected before checking the bound. -/
theorem locked (hc : 0 < c) (p : Panel n c) (s : Head n) (same : s.z = observed p)
    {B C : Nat} (budget : total p ≤ 2*(B:Int))
    (margin : ∀ i, i ≠ s.best → B+C < threshold s i)
    (edit : Scores n) (allowed : Spread C edit) :
    Wins (fun i => truth hc p i + edit i) s.best := by
  let combined := fun i => error hc p i + edit i
  have ok : Spread (B+C) combined := by
    intro i j
    have := spread hc p budget i j
    have := allowed i j
    unfold combined
    omega
  have eq : shift s combined = fun i => truth hc p i + edit i := by
    funext i
    unfold shift combined error
    rw [same]
    omega
  rw [← eq, restricted s combined ok]
  constructor
  · rw [(best_iff s _).mpr rfl]; omega
  · intro i h
    have hi : i = s.best := by
      by_cases e : i = s.best
      · exact e
      · have := margin i e; omega
    subst i
    simp [outranks]

end DecisionTube
