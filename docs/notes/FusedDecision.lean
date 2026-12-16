import DecisionInterface

/-!
Build DecisionInterface.lean with -o "$d/DecisionInterface.olean" as in
DecisionRefinement.lean. Then run LEAN_PATH="$d" lean +v4.37.0-rc2 -j2 FusedDecision.lean.

One integer lane of bundle_proof.rs with the public two-row HEAD. Assume
correctly opened feature, bid and masked output bits, including agreement
within each route. Does not model the field encoding, MPC, or proof system.
-/
namespace FusedDecision

open OpenMarket.Permit
open Hfhss.BonsaiContinuation

structure Features where
  x₀ : Int
  x₁ : Int
  x₂ : Int
  x₃ : Int
  x₄ : Int

def Bounded (x : Features) : Prop :=
  0 ≤ x.x₀ ∧ x.x₀ ≤ 15 ∧ 0 ≤ x.x₁ ∧ x.x₁ ≤ 15 ∧
  0 ≤ x.x₂ ∧ x.x₂ ≤ 15 ∧ 0 ≤ x.x₃ ∧ x.x₃ ≤ 15 ∧
  0 ≤ x.x₄ ∧ x.x₄ ≤ 15

def first (x : Features) := x.x₀ + x.x₃ + x.x₄
def second (x : Features) := x.x₁ + x.x₂ + x.x₄
def gap (x : Features) := 31 + x.x₁ + x.x₂ - x.x₀ - x.x₃
def choosesTwo (x : Features) : Bool := decide (first x < second x)

theorem high_bit (x : Features) (bounds : Bounded x) :
    fits (gap x) ∧ (32 ≤ gap x ↔ choosesTwo x = true) := by
  simp [fits, gap, choosesTwo, first, second]
  unfold Bounded at bounds
  omega

-- Scores include the 32-unit offset. The classifier has no power
-- to authorize a zero-surplus trade or to overrule a strict winner.
def act (a b : Int) (right : Bool) : Path :=
  if a = b ∧ 32 < a ∧ right then .two else winner a b

/-- The exact minimum interface for the whole family of markets.
    Necessity uses a single strictly positive tie. -/
theorem market_observes (label : Features → H) :
    (∀ a b : Int, Adequate label (observe (fun x => act a b (choosesTwo x)))) ↔
    ∀ x y, label x = label y → choosesTwo x = choosesTwo y := by
  simp only [observe_iff]
  constructor
  · intro h x y e
    have eq := h 33 33 x y e
    cases hx : choosesTwo x <;> cases hy : choosesTwo y <;>
      simp [hx, hy, act, winner] at eq ⊢
  · intro h a b x y e
    rw [h x y e]

theorem erased (a b : Int) (noTie : ¬ (a = b ∧ 32 < a)) :
    Adequate (fun _ : Features => ()) (observe (fun x => act a b (choosesTwo x))) := by
  rw [observe_iff]
  intro x y _
  have never (b' : Bool) : ¬(a = b ∧ 32 < a ∧ b') :=
    fun ⟨e,h,_⟩ => noTie ⟨e,h⟩
  simp [act, never]

-- s is the six-bit idle slack. The score is derived, never stored.
def check (a b : Int) (right : Bool) (p : Path) (s : Int) : Prop :=
  let best := 32 + (if p = .idle then 0 else 1) + s
  fits s ∧ best = score a b p ∧
    fits (best - a - (if p = .two ∧ right = false then 1 else 0)) ∧
    fits (best - b - (if p = .three ∧ right = true then 1 else 0))

theorem certificate (a b : Int) (ha : 2 ≤ a ∧ a ≤ 47) (hb : 17 ≤ b ∧ b ≤ 47)
    (right : Bool) (p : Path) :
    (∃ s, check a b right p s) ↔ p = act a b right := by
  let slack := score a b p - 32 - (if p = .idle then 0 else 1)
  have canon : (∃ s, check a b right p s) ↔ check a b right p slack := by
    constructor
    · rintro ⟨s, hs⟩
      have same := hs.2.1
      have eq : slack = s := by unfold slack; omega
      exact eq.symm ▸ hs
    · exact fun h => ⟨_, h⟩
  rw [canon]
  by_cases h : a ≤ 32 ∧ b ≤ 32 <;> by_cases g : b ≤ a <;>
    by_cases t : a = b ∧ 32 < a <;> cases right <;> cases p <;>
    simp [check, score, fits, slack, act, ← and_assoc, h, g, t, winner] <;> try omega
  all_goals
    have large : 32 < b := by omega
    have nsmall : ¬ b ≤ 32 := by omega
    simp [large,nsmall] <;> omega

end FusedDecision
