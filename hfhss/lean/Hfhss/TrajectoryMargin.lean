import Hfhss.BonsaiReadout
import Dsig.Tactics.StdAxioms

/-!
# How many changed cells can a token flip require?

Freeze the scoring function, a reference trajectory and an alternative.
Replay the changed cells one at a time in a specified order. Each bound
concerns a finite score difference on the current hybrid, including any
interaction with cells already changed. No derivative estimate, statistical
assumption or bound on model sensitivity is supplied by these theorems.
Scores and margins use a common integer scale. Lower token IDs win ties.

For spot checking, the input cells must describe interventions that a
local audit can detect. Changed downstream states can follow from one
invalid transition. Counting the changed states alone gives no such guarantee.
-/

namespace Hfhss.TrajectoryMargin

open Hfhss.BonsaiReadout

variable {ι α : Type} {n : Nat}

/-- The list contains each changed cell exactly once. Its length is the
support size, independent of how the hybrid order was chosen. -/
def Support (x y : ι → α) (order : List ι) : Prop :=
  order.Nodup ∧ ∀ i, i ∈ order ↔ x i ≠ y i

/-- A rival's advantage over the reference winner. -/
def lead (s : Fin n → Int) (w j : Fin n) := s j - s w

def Gap (s : Fin n → Int) (w : Fin n) (γ : Nat) : Prop :=
  ∀ j, j ≠ w → (γ : Int) ≤ s w - s j

/-- An integer rival with a higher ID must strictly overtake the winner. -/
def tieCost (w j : Fin n) : Nat := if w.val < j.val then 1 else 0

theorem flip_requires_gain (s t : Fin n → Int) (w j : Fin n) (γ : Nat)
    (gap : Gap s w γ) (changed : Greedy t j) (flip : j ≠ w) :
    (γ : Int) + tieCost w j ≤ lead t w j - lead s w j := by
  have h := gap j flip
  have hn := changed w
  unfold Ahead at hn
  unfold tieCost lead
  split <;> omega

section Hybrid

variable [DecidableEq ι]

def replaceCell (x y : ι → α) (i : ι) : ι → α :=
  fun k => if k = i then y i else x k

theorem Support.tail {x y : ι → α} {i : ι} {rest : List ι} (h : Support x y (i :: rest)) :
    Support (replaceCell x y i) y rest := by
  obtain ⟨hi, hs⟩ := List.nodup_cons.mp h.1
  refine ⟨hs, fun k => ?_⟩
  by_cases hk : k = i
  · subst k
    simp [replaceCell, hi]
  · simpa [replaceCell, hk] using h.2 k

/-- Only upward changes in rival advantage need bounding. A decrease is
allowed at any step. The scorer can depend on the entire trajectory. -/
def Bounded (f : (ι → α) → Int) (budget : ι → Nat) (y : ι → α) :
    (ι → α) → List ι → Prop
  | _, [] => True
  | x, i :: rest =>
    f (replaceCell x y i) - f x ≤ (budget i : Int) ∧
    Bounded f budget y (replaceCell x y i) rest

theorem telescope (f : (ι → α) → Int) (budget : ι → Nat) (x y : ι → α) (order : List ι)
    (supp : Support x y order) (hb : Bounded f budget y x order) :
    f y - f x ≤ ((order.map budget).sum : Int) := by
  induction order generalizing x with
  | nil =>
    have he : x = y := by
      funext i
      exact Classical.byContradiction (fun h => List.not_mem_nil ((supp.2 i).mpr h))
    simp [he]
  | cons i rest ih =>
    obtain ⟨hi, hr⟩ := hb
    have ht := ih _ supp.tail hr
    rw [List.map_cons, List.sum_cons, Int.natCast_add]
    omega

omit [DecidableEq ι] in
theorem total_cap (budget : ι → Nat) (order : List ι) (B : Nat)
    (cap : ∀ i ∈ order, budget i ≤ B) :
    (order.map budget).sum ≤ order.length * B := by
  induction order with
  | nil => simp
  | cons i rest ih =>
    obtain ⟨hi, ht⟩ := List.forall_mem_cons.mp cap
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have := ih ht
    omega

/-- A flip costs at least the reference margin, plus one unit when the
rival cannot win a tie. In particular, m changed cells must satisfy m B ≥ γ. -/
theorem flip_cost (scores : (ι → α) → Fin n → Int) (x y : ι → α) (w j : Fin n)
    (γ B : Nat) (order : List ι) (budget : ι → Nat)
    (supp : Support x y order) (gap : Gap (scores x) w γ)
    (changed : Greedy (scores y) j) (flip : j ≠ w)
    (hb : Bounded (fun a => lead (scores a) w j) budget y x order)
    (cap : ∀ i ∈ order, budget i ≤ B) :
    γ + tieCost w j ≤ (order.map budget).sum ∧ (order.map budget).sum ≤ order.length * B := by
  have h := flip_requires_gain _ _ _ _ _ gap changed flip
  have ht := telescope _ _ _ _ _ supp hb
  exact ⟨by omega, total_cap budget order B cap⟩

/-- With the greedy rule at both endpoints even a zero-margin flip
requires a positive gain. No division by the cap is needed. -/
theorem flip_support (scores : (ι → α) → Fin n → Int) (x y : ι → α) (w j : Fin n)
    (γ B : Nat) (order : List ι) (budget : ι → Nat)
    (supp : Support x y order) (gap : Gap (scores x) w γ)
    (reference : Greedy (scores x) w) (changed : Greedy (scores y) j) (flip : j ≠ w)
    (hb : Bounded (fun a => lead (scores a) w j) budget y x order)
    (cap : ∀ i ∈ order, budget i ≤ B) :
    max 1 (γ + tieCost w j) ≤ order.length * B := by
  obtain ⟨hc, ht⟩ := flip_cost scores x y w j γ B order budget supp gap changed flip hb cap
  have ha := reference j
  have hz := changed w
  have bound := telescope _ _ _ _ _ supp hb
  unfold Ahead at ha hz
  unfold lead at bound
  omega

end Hybrid

/-- If every continuation can increase each rival's advantage by at most
B, a gap greater than B preserves the winner throughout the menu. -/
theorem menu_robust {κ : Type} (s : Fin n → Int) (menu : κ → Fin n → Int)
    (w : Fin n) (γ B : Nat) (gap : Gap s w γ)
    (spread : ∀ c j, j ≠ w → lead (menu c) w j - lead s w j ≤ (B : Int))
    (safe : B < γ) : ∀ c, Greedy (menu c) w := by
  intro c j bad
  unfold Ahead at bad
  by_cases hj : j = w
  · subst j
    omega
  have h := spread c j hj
  have hg := gap j hj
  unfold lead at h
  omega

/-- Independent ±B perturbations to individual scores can close the gap
by 2B. This quantifies over every token and every continuation. -/
theorem uniform_menu_robust {κ : Type} (s : Fin n → Int) (menu : κ → Fin n → Int)
    (w : Fin n) (γ B : Nat) (gap : Gap s w γ)
    (uniform : ∀ c j, (menu c j - s j).natAbs ≤ B) (safe : 2 * B < γ) :
    ∀ c, Greedy (menu c) w := by
  apply menu_robust s menu w γ (2 * B) gap _ safe
  intro c j _
  have hw := uniform c w
  have hj := uniform c j
  unfold lead
  omega

/-- Continuation bonuses can differ by B in the rival's favor. Each
adjusted score can then incur a further error of at most ε. -/
theorem continuation_menu_robust {κ : Type} (s : Fin n → Int)
    (bonus menu : κ → Fin n → Int) (w : Fin n) (γ B ε : Nat) (gap : Gap s w γ)
    (spread : ∀ c j, j ≠ w → bonus c j - bonus c w ≤ (B : Int))
    (uniform : ∀ c j, (menu c j - (s j + bonus c j)).natAbs ≤ ε)
    (safe : B + 2 * ε < γ) : ∀ c, Greedy (menu c) w := by
  apply menu_robust s menu w γ (B + 2 * ε) gap _ safe
  intro c j hj
  have := spread c j hj
  have hw := uniform c w
  have hr := uniform c j
  unfold lead
  omega

/-- A two-cell interaction defeats budgets obtained by changing each
cell in isolation at the reference. The second hybrid step gains one. -/
theorem isolated_changes_insufficient :
    let f := fun v : Bool → Bool => if v false && v true then (1 : Int) else 0
    let x := fun _ : Bool => false
    let y := fun _ : Bool => true
    Support x y [false, true] ∧
      (∀ i, f (replaceCell x y i) = f x) ∧ f y - f x = 1 ∧
      ¬Bounded f (fun _ => 0) y x [false, true] := by
  intro f x y
  refine ⟨⟨by decide, fun i => ?_⟩, fun i => ?_, by decide +kernel, ?_⟩
  · cases i <;> decide +kernel
  · cases i <;> decide +kernel
  · intro h
    have he : f y - f (replaceCell x y false) = 1 := by decide +kernel
    have hstep := h.2.1
    have same : replaceCell (replaceCell x y false) y true = y := by
      funext i
      cases i <;> rfl
    rw [same, he] at hstep
    exact (by decide : ¬ (1 : Int) ≤ 0) hstep

/-- At the threshold γ = 2B a one-unit perturbation to each token can
flip the result. The lower-ID rival wins the resulting tie. -/
theorem tie_boundary :
    let s : Fin 2 → Int := fun j => if j = 1 then 2 else 0
    let t : Fin 2 → Int := fun _ => 1
    Gap s 1 2 ∧ Greedy s 1 ∧ (∀ j, (t j - s j).natAbs ≤ 1) ∧
      Greedy t 0 ∧ ¬Greedy t 1 := by
  intro s t
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    simp [s, hj]
  · intro j
    by_cases hj : j = 1 <;> simp [Ahead, s, hj]
  · intro j
    by_cases hj : j = 1 <;> simp [t, s, hj]
  · intro j
    simp [Ahead, t]
  · intro h
    exact h 0 (by unfold Ahead; decide +kernel)

#assert_std_axioms flip_requires_gain telescope total_cap flip_cost flip_support
  menu_robust uniform_menu_robust continuation_menu_robust isolated_changes_insufficient tie_boundary

end Hfhss.TrajectoryMargin
