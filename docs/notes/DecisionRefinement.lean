import DecisionInterface
import HostileScore

/-!
Run from the repository root

    d=$(mktemp -d)
    (cd hfhss/lean && lean +v4.37.0-rc2 -j2 -R Hfhss -o "$d/BonsaiContinuation.olean" Hfhss/BonsaiContinuation.lean)
    cd docs/notes
    export LEAN_PATH="$d"
    for m in OpenMarket DecisionInterface HostileScore; do
      lean +v4.37.0-rc2 -j2 -o "$d/$m.olean" "$m.lean"
    done
    lean +v4.37.0-rc2 -j2 DecisionRefinement.lean

Maximize integer score, then minimize global rank. Use distinct ranks on
feasible plans for a unique decision. The bounds may come from one shared
hidden state. Only soundness of score differences enters the proof.
-/
namespace DecisionRefinement
variable {P E : Type}

def Beats (rank : P → Nat) (s : P → Int) (x y : P) : Prop :=
  s y ≤ s x ∧ (s y = s x → rank x ≤ rank y)

instance (r : P → Nat) (s : P → Int) (x y : P) : Decidable (Beats r s x y) := by
  unfold Beats
  infer_instance

def Optimal (f : P → Prop) (r : P → Nat) (s : P → Int) (x : P) : Prop :=
  f x ∧ ∀ y, f y → Beats r s x y

theorem unique {f : P → Prop} {r : P → Nat} {s : P → Int} {x y : P}
    (distinct : ∀ a b, f a → f b → r a = r b → a = b)
    (hx : Optimal f r s x) (hy : Optimal f r s y) : x = y := by
  have a := hx.2 y hy.1
  have b := hy.2 x hx.1
  unfold Beats at *
  apply distinct _ _ hx.1 hy.1
  omega

def best (r : P → Nat) (s : P → Int) (c : P) : List P → P
  | [] => c
  | y :: ys =>
    let x := best r s c ys
    if Beats r s x y then x else y

theorem best_correct (r : P → Nat) (s : P → Int) (c : P) (ps : List P) :
    Optimal (· ∈ c :: ps) r s (best r s c ps) := by
  induction ps with
  | nil =>
    simp [Optimal, best, Beats]
  | cons y ys ih =>
    obtain ⟨mem, wins⟩ := ih
    rw [best]
    dsimp only
    split
    · refine ⟨by grind, ?_⟩
      intro p hp
      by_cases h : p = y
      · subst p; assumption
      · apply wins; grind
    · refine ⟨by simp, ?_⟩
      intro p hp
      by_cases h : p = y
      · simp [Beats, h]
      · have := wins p (by grind)
        unfold Beats at *
        omega

/-- The upper bound is on the *gain* over c. At gain zero, check only
higher priority rivals. Any feasible seed works, even a mistaken claim. -/
def shortlist (r : P → Nat) (upper : P → Int) (c : P) (ps : List P) :=
  ps.filter fun y => decide (0 < upper y ∨ upper y = 0 ∧ r y < r c)

def refine (r : P → Nat) (upper proxy : P → Int) (c : P) (ps : List P) :=
  best r proxy c (shortlist r upper c ps)

/-- Exact differences on surviving comparisons suffice. In particular,
the absolute incumbent score need not be evaluated. -/
theorem refine_correct (r : P → Nat) (upper proxy s : P → Int) (c : P) (ps : List P)
    (hc : c ∈ ps) (bound : ∀ y ∈ ps, s y - s c ≤ upper y)
    (opened : ∀ y ∈ shortlist r upper c ps, proxy y - proxy c = s y - s c) :
    Optimal (· ∈ ps) r s (refine r upper proxy c ps) := by
  unfold refine
  obtain ⟨hm, hw⟩ := best_correct r proxy c (shortlist r upper c ps)
  generalize best r proxy c (shortlist r upper c ps) = x at *
  have agree (y) (hy : y ∈ c :: shortlist r upper c ps) :
      proxy y - proxy c = s y - s c := by
    rcases List.mem_cons.mp hy with rfl | h
    · simp
    · exact opened _ h
  have xeq := agree x hm
  refine ⟨?_, fun y hy => ?_⟩
  · rcases List.mem_cons.mp hm with rfl | h
    · exact hc
    · exact (List.mem_filter.mp h).1
  · by_cases h : y ∈ shortlist r upper c ps
    · have := hw y (List.mem_cons_of_mem _ h)
      have := opened y h
      unfold Beats at *
      omega
    · have := hw c (by simp)
      have := bound y hy
      simp only [shortlist, List.mem_filter, hy, true_and, decide_eq_true_eq] at h
      unfold Beats at *
      omega

section Tokens
open DecisionInterface
variable {n : Nat}

def tokenGap (hi : Scores n) (c : Fin n) (exactC : Int) : Scores n :=
  fun i => if i = c then 0 else hi i - exactC

theorem token_refine (hi z proxy : Scores n) (c : Fin n)
    (bound : ∀ i, z i ≤ hi i) (known : proxy c = z c)
    (opened : ∀ i ∈ shortlist Fin.val (tokenGap hi c (proxy c)) c (List.finRange n),
      proxy i = z i) :
    Wins z (refine Fin.val (tokenGap hi c (proxy c)) proxy c (List.finRange n)) := by
  have h := refine_correct Fin.val (tokenGap hi c (proxy c)) proxy z c (List.finRange n)
    (by simp) (by
      intro i _
      have := bound i
      unfold tokenGap
      split <;> simp_all <;> omega)
    (fun i hi => by rw [opened i hi, known])
  exact fun i => h.2 i (by simp)

-- IDs 0 and 2 have equal upper scores. Only ID 0 can take a tie
-- from provisional winner 1. The unopened entry is arbitrary.
private def upper3 : Scores 3 := fun _ => 10
private def read3 : Scores 3 := fun i => if i = 2 then 999 else 10
#guard shortlist Fin.val (tokenGap upper3 1 10) 1 (List.finRange 3) = [0]
#guard refine Fin.val (tokenGap upper3 1 10) read3 1 (List.finRange 3) = 0

end Tokens

section Markets
open HostileScore

def allowance (r : Plan E → Nat) (x y : Plan E) : Int :=
  if r y < r x then -1 else 0

theorem accept_iff (es : List E) (f : Plan E → Prop) (r : Plan E → Nat)
    (z : Weights E) (x : Plan E) :
    Accept es f x (allowance r x) z ↔ Optimal f r (score es z) x := by
  unfold Accept Optimal Beats allowance
  apply and_congr_right
  intro _
  apply forall_congr'
  intro y
  apply forall_congr'
  intro _
  split <;> omega

/-- The opened coordinates can be shared across rivals. Any values may be
substituted on an edge shared by or absent from both plans. -/
theorem difference (es : List E) (z proxy : Weights E) (c y : Plan E)
    (opened : ∀ e ∈ es, y e ≠ c e → proxy e = z e) :
    score es proxy y - score es proxy c = score es z y - score es z c := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have h := opened e (by simp)
    specialize ih (fun i hi => opened i (by simp [hi]))
    cases hy : y e <;> cases hc : c e <;>
      simp [score, hy, hc] at h ih ⊢ <;> omega

def marketGap (es : List E) (lo hi : Weights E) (c y : Plan E) :=
  score es (hostile lo hi c) y - score es (hostile lo hi c) c

theorem market_refine (es : List E) (r : Plan E → Nat) (lo hi proxy z : Weights E)
    (c : Plan E) (ps : List (Plan E)) (hc : c ∈ ps) (hz : Inside lo hi z)
    (opened : ∀ y ∈ shortlist r (marketGap es lo hi c) c ps,
      ∀ e ∈ es, y e ≠ c e → proxy e = z e) :
    let x := refine r (marketGap es lo hi c) (score es proxy) c ps
    Accept es (· ∈ ps) x (allowance r x) z := by
  apply (accept_iff ..).mpr
  apply refine_correct _ _ _ _ _ _ hc
  · exact fun y _ => worst es hz c y
  · exact fun y h => difference es z proxy c y (opened y h)

/-!
There may be exponentially many feasible plans. Instead of materializing
the shortlist, call the same optimizer twice. Solve at lo, then solve at
the hostile weights for that incumbent. If the second solve finds a better
plan, query only its entering edges and repeat. The hostile weights keep
all incumbent edges at lo, so each failed test must include an uncertain
edge entering the new plan. The incumbent can win without opening any
of its own edges. An arbitrary seed could repeatedly lose to a rival on
a comparison that was already exact.
-/

def pending (lo hi : Weights E) (es : List E) : Nat :=
  (es.filter fun e => decide (lo e ≠ hi e)).length

def narrow (z : Weights E) (c y : Plan E) (v : Weights E) : Weights E :=
  fun e => if y e && !c e then z e else v e

private theorem progress (es : List E) (lo hi z : Weights E) (c y : Plan E) :
    let n := pending (narrow z c y lo) (narrow z c y hi) es
    n < pending lo hi es ∨
    (n = pending lo hi es ∧ score es lo y - score es lo c = marketGap es lo hi c y) := by
  induction es with
  | nil => exact Or.inr ⟨rfl, rfl⟩
  | cons e es ih =>
    cases hc : c e <;> cases hy : y e <;> by_cases h : lo e = hi e <;>
      simp [pending, narrow, marketGap, score, hostile, hc, hy, h] at ih ⊢ <;> omega

def adaptive (es : List E) (r : Plan E → Nat) (solve : Weights E → Plan E)
    (z : Weights E) : Nat → Weights E → Weights E → Weights E × Weights E
  | 0, lo, hi => (lo, hi)
  | k+1, lo, hi =>
    let c := solve lo
    let h := hostile lo hi c
    let y := solve h
    if Beats r (score es h) c y then (lo, hi)
    else adaptive es r solve z k (narrow z c y lo) (narrow z c y hi)

theorem stop (es : List E) (f : Plan E → Prop) (r : Plan E → Nat)
    (lo hi : Weights E) (c y : Plan E) (hc : f c)
    (hy : Optimal f r (score es (hostile lo hi c)) y)
    (ok : Beats r (score es (hostile lo hi c)) c y) :
    ∀ z, Inside lo hi z → Accept es f c (allowance r c) z := by
  intro z hz
  apply (accept_iff ..).mpr
  refine ⟨hc, fun p hp => ?_⟩
  have := hy.2 p hp
  have := worst es hz c p
  unfold Beats at *
  omega

/-- At most one refinement round per initially uncertain edge. The returned
intervals still enclose the true vector. The winner at their lower endpoint
works for *every* completion of these intervals, including correlated ones.
The solver contract is exactly the ordinary point optimization problem. -/
theorem adaptive_correct (es : List E) (f : Plan E → Prop) (r : Plan E → Nat)
    (solve : Weights E → Plan E) (solves : ∀ w, Optimal f r (score es w) (solve w))
    (z : Weights E) (k : Nat) (lo hi : Weights E) (hz : Inside lo hi z)
    (fuel : pending lo hi es ≤ k) :
    let b := adaptive es r solve z k lo hi
    Inside b.1 b.2 z ∧ ∀ w, Inside b.1 b.2 w →
      Accept es f (solve b.1) (allowance r (solve b.1)) w := by
  have decrease (lo hi : Weights E)
      (fail : ¬ Beats r (score es (hostile lo hi (solve lo)))
        (solve lo) (solve (hostile lo hi (solve lo)))) :
      let c := solve lo
      let y := solve (hostile lo hi c)
      pending (narrow z c y lo) (narrow z c y hi) es < pending lo hi es := by
    let c := solve lo
    let h := hostile lo hi c
    let y := solve h
    rcases progress es lo hi z c y with lt | ⟨_, eq⟩
    · exact lt
    · have win : Beats r (score es lo) c y := (solves lo).2 y (solves h).1
      change ¬ Beats r (score es h) c y at fail
      change score es lo y - score es lo c = score es h y - score es h c at eq
      unfold Beats at *
      omega
  induction k generalizing lo hi with
  | zero =>
    refine ⟨hz, stop es f r lo hi _ _ (solves lo).1 (solves _) ?_⟩
    apply Decidable.byContradiction; intro fail
    have := decrease lo hi fail
    omega
  | succ k ih =>
    rw [adaptive]
    dsimp only
    split
    · exact ⟨hz, stop es f r lo hi _ _ (solves lo).1 (solves _) ‹_›⟩
    · apply ih
      · intro e
        unfold narrow
        split
        · exact ⟨Int.le_refl _, Int.le_refl _⟩
        · exact hz e
      · have := decrease lo hi ‹_›
        omega

namespace Permit

-- All three routes require edge 0, a shared permit priced in [-100,100].
-- Route 2 wins at lo. Route 1 can catch it. Route 3 loses even at hi.
abbrev Edge := Fin 4
def edges : List Edge := List.finRange 4
def route (i : Edge) : Plan Edge := fun e => e == 0 || e == i
def rank (p : Plan Edge) : Nat := if p 1 then 1 else if p 2 then 2 else 3
def solve (w : Weights Edge) := best rank (score edges w) (route 1) [route 2, route 3]

def lo : Weights Edge := fun e => if e = 0 then -100 else if e = 1 then 2 else
  if e = 2 then 3 else -7
def hi : Weights Edge := fun e => if e = 0 then 100 else if e = 1 then 5 else
  if e = 2 then 6 else 1
def truth : Weights Edge := fun e => if e = 0 then 7 else if e = 3 then -2 else 4

def result := adaptive edges rank solve truth (pending lo hi edges) lo hi

-- Open edge 1, then edge 2. They tie, so route 1 takes priority.
-- Both the permit and the losing third route remain completely unresolved.
example : (solve lo 2 && solve result.1 1) = true := by decide
example : result.1 1 = 4 ∧ result.2 1 = 4 ∧ result.1 2 = 4 ∧ result.2 2 = 4 := by decide
example : result.1 0 = -100 ∧ result.2 0 = 100 ∧ result.1 3 = -7 ∧ result.2 3 = 1 := by decide

-- If edge 1 opens at 2 instead of 4, the second solve at lo still
-- prefers route 2. Neither edge on that winning route needs to open.
#guard
  let z : Weights Edge := fun e => if e = 1 then 2 else truth e
  let b := adaptive edges rank solve z (pending lo hi edges) lo hi
  solve b.1 2 = true ∧ b.1 2 = 3 ∧ b.2 2 = 6 ∧ pending b.1 b.2 edges = 3

example : ∀ w, Inside result.1 result.2 w →
    Accept edges (· ∈ [route 1, route 2, route 3]) (route 1) (allowance rank (route 1)) w := by
  have hz : Inside lo hi truth := by
    intro e
    change Fin 4 at e
    have : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  exact (adaptive_correct edges _ rank solve
    (fun w => best_correct rank (score edges w) (route 1) [route 2, route 3])
    truth _ lo hi hz (Nat.le_refl _)).2

end Permit
end Markets
end DecisionRefinement
