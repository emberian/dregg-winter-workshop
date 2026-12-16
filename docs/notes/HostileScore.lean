/-!
Run `lean +v4.37.0-rc2 -j2 docs/notes/HostileScore.lean`.

All plans choose Boolean subsets of the same finite list of edges. Use
one entry per edge. Feasibility may couple arbitrary edges but is fixed
across score realizations. Scores are signed exact integers in a common
unit, e.g. scaled logits. We maximize. No numerical claim about producing
the intervals, no solver, no assertion about prices or transfers.
-/
namespace HostileScore

abbrev Plan (E : Type) := E → Bool
abbrev Weights (E : Type) := E → Int

variable {E R : Type}

def score (es : List E) (z : Weights E) (x : Plan E) : Int :=
  ((es.filter x).map z).sum

def Inside (lo hi z : Weights E) : Prop :=
  ∀ e, lo e ≤ z e ∧ z e ≤ hi e

def hostile (lo hi : Weights E) (x : Plan E) : Weights E :=
  fun e => if x e then lo e else hi e

-- A common allowance δ bounds additive regret. For an exact tie rule
-- allow −1 for every plan ranked ahead of x and 0 for the others.
def Accept (es : List E) (feasible : Plan E → Prop) (x : Plan E)
    (allow : Plan E → Int) (z : Weights E) : Prop :=
  feasible x ∧ ∀ y, feasible y → score es z y ≤ score es z x + allow y

-- Every rival gains its largest possible advantage at the same corner.
-- Shared edges drop out of each difference, even if wildly uncertain.
theorem worst (es : List E) {lo hi z : Weights E} (hz : Inside lo hi z)
    (x y : Plan E) :
    score es z y - score es z x ≤
      score es (hostile lo hi x) y - score es (hostile lo hi x) x := by
  induction es with
  | nil => exact Int.le_refl _
  | cons e es ih =>
    have he := hz e
    cases hx : x e <;> cases hy : y e <;>
      simp [score, hx, hy, hostile] at ih ⊢ <;> omega

-- Independent intervals are essential for necessity. If a correlated
-- uncertainty set excludes this corner, the reverse implication still
-- gives a sufficient check by taking an enclosing box.
theorem robust_iff (es : List E) (feasible : Plan E → Prop)
    (x : Plan E) (allow : Plan E → Int) {lo hi : Weights E}
    (valid : ∀ e, lo e ≤ hi e) :
    (∀ z, Inside lo hi z → Accept es feasible x allow z) ↔
      Accept es feasible x allow (hostile lo hi x) := by
  constructor
  · intro h
    apply h
    intro e
    cases he : x e <;> simp [hostile, he, valid e]
  · rintro ⟨hx,h⟩ z hz
    refine ⟨hx, fun y hy => ?_⟩
    have := worst es hz x y
    have := h y hy
    omega

-- An observation records the multiset of selected labels, e.g.
-- how often each job occurs. Equal observations need not select the
-- same edges or even select them in the same order.
def observe (es : List E) (label : E → R) (x : Plan E) :=
  (es.filter x).map label

private theorem shift_score (es : List E) (z : Weights E) (x : Plan E)
    (label : E → R) (v : R → Int) :
    score es (fun e => z e + v (label e)) x =
      score es z x + ((observe es label x).map v).sum := by
  unfold score observe
  generalize es.filter x = l
  induction l with
  | nil => rfl
  | cons e l ih =>
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    omega

private theorem sum_perm {l r : List Int} (p : l.Perm r) : l.sum = r.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ h k => exact h.trans k

-- Apply once for row offsets and again for column offsets in a perfect
-- matching. A partial matching needs its own proof of fixed observations.
theorem fixed_observation (es : List E) (feasible : Plan E → Prop)
    (x : Plan E) (allow : Plan E → Int) (z : Weights E)
    (label : E → R) (v : R → Int)
    (fixed : ∀ y, feasible y → (observe es label y).Perm (observe es label x)) :
    Accept es feasible x allow (fun e => z e + v (label e)) ↔
      Accept es feasible x allow z := by
  unfold Accept
  apply and_congr_right
  intro _
  apply forall_congr'
  intro y
  apply forall_congr'
  intro hy
  rw [shift_score, shift_score, sum_perm ((fixed y hy).map v)]
  omega

-- Check only the centered intervals, even with unbounded and perfectly
-- correlated offsets within each label. No row potential enters the test.
theorem robust_offsets_iff (es : List E) (feasible : Plan E → Prop)
    (x : Plan E) (allow : Plan E → Int) {lo hi : Weights E}
    (valid : ∀ e, lo e ≤ hi e) (label : E → R)
    (fixed : ∀ y, feasible y → (observe es label y).Perm (observe es label x)) :
    (∀ z, Inside lo hi z → ∀ v : R → Int,
      Accept es feasible x allow (fun e => z e + v (label e))) ↔
      Accept es feasible x allow (hostile lo hi x) := by
  rw [← robust_iff es feasible x allow valid]
  constructor
  · intro h z hz
    simpa using h z hz (fun _ => 0)
  · intro h z hz v
    exact (fixed_observation es feasible x allow z label v fixed).mpr (h z hz)

-- Two jobs and two machines. Scores [[0,2],[3,4]] in eighths.
-- The swap leads by eight units. Four independent errors can erase it.
namespace Example

abbrev Edge := Bool × Bool
def es : List Edge := [(false,false), (false,true), (true,false), (true,true)]
def diag : Plan Edge := fun e => e.1 == e.2
def swap : Plan Edge := fun e => e.1 != e.2
def feasible (y : Plan Edge) := y = diag ∨ y = swap

def center : Weights Edge
  | (false,false) => 0
  | (false,true) => 16
  | (true,false) => 24
  | (true,true) => 32

def lo (r : Int) : Weights Edge := fun e => center e - r
def hi (r : Int) : Weights Edge := fun e => center e + r
def preferDiag (y : Plan Edge) : Int := if y (false,false) then -1 else 0

-- Prove the swap wins for all realizations at radius 1/8, even
-- with arbitrary row offsets and a tie rule that favors the diagonal.
example : ∀ z, Inside (lo 1) (hi 1) z → ∀ v : Bool → Int,
    Accept es feasible swap preferDiag (fun e => z e + v e.1) := by
  have fixed : ∀ y, feasible y → (observe es Prod.fst y).Perm (observe es Prod.fst swap) := by
    intro y hy
    rcases hy with rfl | rfl <;> exact List.Perm.refl _
  apply (robust_offsets_iff _ _ _ _ (by intro e; unfold lo hi; omega) _ fixed).mpr
  refine ⟨Or.inr rfl, fun y h => ?_⟩
  rcases h with rfl | rfl <;> decide

-- At radius 2/8 the corner ties, so deterministic priority matters.
-- At radius 3/8 it actually reverses the winner.
#guard
  let tie := hostile (lo 2) (hi 2) swap
  let rev := hostile (lo 3) (hi 3) swap
  score es tie swap = 36 ∧ score es tie diag = 36 ∧
  score es rev swap = 34 ∧ score es rev diag = 38

-- Allow idling both jobs and the selected rows can change. Subtracting
-- 24 from each edge preserves swap vs diagonal but now idle wins.
#guard
  let idle : Plan Edge := fun _ => false
  let shifted : Weights Edge := fun e => center e - 24
  score es center swap > score es center idle ∧
  score es shifted swap > score es shifted diag ∧
  score es shifted swap < score es shifted idle

end Example
end HostileScore
