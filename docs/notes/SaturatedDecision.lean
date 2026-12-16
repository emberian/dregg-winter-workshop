/-!
Run `lean +v4.37.0-rc2 -j2 docs/notes/SaturatedDecision.lean`.

Normalize costs by subtracting the unedited minimum. When each feasible
plan's regret is a sum of nonnegative local slacks, we can saturate each
slack separately before we know the edits. The edit budget bounds the
difference of *whole plan* edits. Apply edits after saturation.

This proves preservation of decisions under fixed feasibility and tie
priority. It says nothing about preserving cost reports or about how to
obtain or authenticate the slacks.
-/
namespace SaturatedDecision

variable {P : Type} {B : Nat} {ok : P → Prop} {rank : P → Nat}
  {r s edit : P → Int} {base x : P}

/-- Smaller ranks win ties. A constant rank keeps every minimizer. -/
def Argmin (ok : P → Prop) (rank : P → Nat) (cost : P → Int) (x : P) : Prop :=
  ok x ∧ ∀ y, ok y → cost x ≤ cost y ∧ (cost x = cost y → rank x ≤ rank y)

def Oscillation (B : Nat) (ok : P → Prop) (edit : P → Int) : Prop :=
  ∀ a b, ok a → ok b → edit a - edit b ≤ B

def cap (B : Nat) (a : Int) := min a (B + 1 : Int)

private theorem transfer (hb : ok base) (hz : r base = 0)
    (same : ∀ p, ok p → cap B (r p) = cap B (s p))
    (budget : Oscillation B ok edit)
    (win : Argmin ok rank (fun p => r p + edit p) x) :
    Argmin ok rank (fun p => s p + edit p) x := by
  have best : r x + edit x ≤ r base + edit base := (win.2 base hb).1
  have sx := same x win.1
  have bx := budget base x hb win.1
  unfold cap at sx
  have live : r x ≤ B ∧ r x = s x := by omega
  refine ⟨win.1, fun y hy => ?_⟩
  dsimp only
  have sy := same y hy
  unfold cap at sy
  have by' := budget base y hb hy
  have h := win.2 y hy
  by_cases small : r y ≤ B
  · have eq : r y = s y := by omega
    rw [← live.2, ← eq]
    exact h
  · have strict : s x + edit x < s y + edit y := by omega
    exact ⟨Int.le_of_lt strict, fun eq => False.elim (Int.ne_of_lt strict eq)⟩

/-- The two representations may assign different costs beyond the cap.
Only their agreement up to saturation matters. The base plan witnesses
zero regret. Negative costs would also be retained exactly. -/
theorem argmin_iff (hb : ok base) (hz : r base = 0)
    (same : ∀ p, ok p → cap B (r p) = cap B (s p))
    (budget : Oscillation B ok edit) :
    Argmin ok rank (fun p => r p + edit p) x ↔
    Argmin ok rank (fun p => s p + edit p) x := by
  have zero := same base hb
  unfold cap at zero
  have hs : s base = 0 := by omega
  exact ⟨transfer hb hz same budget,
    transfer hb hs (fun p hp => (same p hp).symm) budget⟩

private theorem sum_nonneg (xs : List Int) (pos : ∀ a ∈ xs, 0 ≤ a) :
    0 ≤ xs.sum := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons a xs ih =>
    have ha := pos a (by simp)
    have h := ih (fun b hb => pos b (by simp [hb]))
    rw [List.sum_cons]
    omega

/-- Truncating individual contributions preserves the capped total.
Nonnegativity prevents later contributions cancelling a dropped excess. -/
theorem cap_sum (B : Nat) (xs : List Int) (pos : ∀ a ∈ xs, 0 ≤ a) :
    cap B xs.sum = cap B (xs.map (cap B)).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have ha := pos a (by simp)
    have tail : ∀ b ∈ xs, 0 ≤ b := fun b h => pos b (by simp [h])
    have nonneg := sum_nonneg xs tail
    have h := ih tail
    simp only [List.sum_cons, List.map_cons, cap] at h ⊢
    omega

/-- Apply to paths, bundles or any fixed family of plans. The same
local slack can occur in many plans. The offset cancels in comparisons. -/
theorem local_saturation (cost : P → Int) (parts : P → List Int)
    (hb : ok base)
    (decomp : ∀ p, ok p → (parts p).sum = cost p - cost base)
    (pos : ∀ p, ok p → ∀ a ∈ parts p, 0 ≤ a)
    (budget : Oscillation B ok edit) :
    Argmin ok rank (fun p => cost p + edit p) x ↔
    Argmin ok rank (fun p => ((parts p).map (cap B)).sum + edit p) x := by
  have same : ∀ p, ok p →
      cap B (cost p - cost base) = cap B ((parts p).map (cap B)).sum := by
    intro p hp
    rw [← decomp p hp]
    exact cap_sum B (parts p) (pos p hp)
  rw [← argmin_iff (r := fun p => cost p - cost base) hb (by omega) same budget]
  unfold Argmin
  apply and_congr_right
  intro _
  apply forall_congr'
  intro y
  apply forall_congr'
  intro _
  dsimp only
  omega

section Paths

variable {V : Type}

/-- One step of a path costs c. A feasible potential d gives that step
nonnegative slack c + d(v) − d(u). Parallel edges can differ in cost. -/
inductive Path (d : V → Int) : V → V → Int → List Int → Prop where
  | stop (u) : Path d u u 0 []
  | step {u v t c rest xs} (bound : d u ≤ c + d v)
      (tail : Path d v t rest xs) :
      Path d u t (c + rest) ((c + d v - d u) :: xs)

theorem Path.telescope {d : V → Int} {u t : V} {cost : Int} {xs : List Int}
    (h : Path d u t cost xs) :
    xs.sum = cost + d t - d u ∧ ∀ a ∈ xs, 0 ≤ a := by
  induction h with
  | stop => simp
  | step bound _ ih =>
    constructor
    · rw [List.sum_cons, ih.1]
      omega
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | h
      · omega
      · exact ih.2 a h

/-- The base path realizes the potential difference. The other paths
need only respect the local bounds, even if the potentials are loose. -/
theorem path_saturation (cost : P → Int) (parts : P → List Int)
    {d : V → Int} {u t : V} (hb : ok base) (tight : cost base = d u - d t)
    (paths : ∀ p, ok p → Path d u t (cost p) (parts p))
    (budget : Oscillation B ok edit) :
    Argmin ok rank (fun p => cost p + edit p) x ↔
    Argmin ok rank (fun p => ((parts p).map (cap B)).sum + edit p) x := by
  apply local_saturation cost parts hb _ _ budget
  · intro p hp
    rw [(paths p hp).telescope.1, tight]
    omega
  · exact fun p hp => (paths p hp).telescope.2

end Paths

namespace Example

-- Three plans. Plan 1 ties plan 0 at the exact budget boundary and
-- outranks it. Plan 2 loses even when its 100 is truncated to 3.
def parts (p : Fin 3) : List Int :=
  if p = 0 then [0, 0] else if p = 1 then [1, 1] else [100, 0]

def priority (p : Fin 3) : Nat := if p = 1 then 0 else 1
def edits (p : Fin 3) : Int := if p = 0 then 101 else 99

example : Argmin (fun _ => True) priority
    (fun p => ((parts p).map (cap 2)).sum + edits p) 1 := by
  have h : Oscillation 2 (fun _ => True) edits := by
    intro a b _ _
    unfold edits
    split <;> split <;> omega
  apply (local_saturation (fun p => (parts p).sum) parts
    (base := 0) trivial _ _ h).mp
  · refine ⟨trivial, fun y _ => ?_⟩
    have : y = 0 ∨ y = 1 ∨ y = 2 := by omega
    rcases this with rfl | rfl | rfl <;> decide
  · intro p _
    have : (parts 0).sum = 0 := by decide
    omega
  · intro p _
    unfold parts
    split
    · simp
    · split <;> simp

-- Two plans of original costs 0 and 4. The second has priority.
def secondWins (second penalty : Int) : Prop :=
  Argmin (fun _ => True) (fun b => if b then 0 else 1)
    (fun b => if b then second else penalty) true

private theorem second_iff (second penalty : Int) :
    secondWins second penalty ↔ second ≤ penalty := by
  constructor
  · intro win
    exact (win.2 false trivial).1
  · intro h
    refine ⟨trivial, fun b _ => ?_⟩
    cases b <;> simp [h]

-- Exceed the budget by one. A loser becomes tied, then wins on rank.
example : ¬secondWins 4 3 ∧ secondWins (cap 2 4) 3 := by
  simp only [second_iff]
  decide

-- Capping at B instead of B+1 already fails at the allowed boundary.
example : ¬secondWins 4 2 ∧ secondWins (min 4 2) 2 := by
  simp only [second_iff]
  decide
-- Signed contributions can cancel. Even with no edits the clipped
-- second plan now beats a plan of cost zero.
#guard ([9,-8] : List Int).sum > 0 ∧ ([9,-8].map (cap 2)).sum < 0

end Example
end SaturatedDecision
