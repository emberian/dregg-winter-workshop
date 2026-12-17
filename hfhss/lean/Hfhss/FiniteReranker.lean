import Hfhss.EquilibriumWinner

/-!
The prefix verifier can omit the residual calculation on a separated
interval only if the specific solver's refusal threshold is respected.
This file proves the uniform residual bound for that finite computation.
-/
namespace Hfhss.FiniteReranker

open EquilibriumWinner

def drive (u d y : State) : State := fun i => G u d y i / 2

def state (u d : State) : Nat → State
  | 0 => fun _ => 0
  | t+1 => drive u d (state u d t)

def stepBound : Nat → Nat
  | 0 => 16256
  | t+1 => (stepBound t + 1) / 2

variable {u d : State}

theorem step (hu : ∀ i, u i ≤ 127) (hd : Signs d) (t : Nat) (i : Index) :
    (state u d (t+1) i - state u d t i).natAbs ≤ stepBound t := by
  induction t generalizing i with
  | zero =>
    have := hu i
    simp only [state, drive, G, Int.mul_zero, Int.add_zero, Int.max_def, stepBound]
    split <;> omega
  | succ n ih =>
    have ha := ih (next i)
    have hb := nonexpansive hd u (state u d (n+1)) (state u d n) i
    change (G u d (state u d (n+1)) i / 2 - G u d (state u d n) i / 2).natAbs ≤
      (stepBound n + 1) / 2
    omega

theorem residual15 (hu : ∀ i, u i ≤ 127) (hd : Signs d) :
    TwoBit u d (state u d 15) := by
  intro i
  have ha := step hu hd 14 (next i)
  rw [show stepBound 14 = 1 by decide, show (14:Nat)+1 = 15 by decide] at ha
  have hb := nonexpansive hd u (state u d 15) (state u d 14) i
  have hc : state u d 15 i = G u d (state u d 14) i / 2 := rfl
  unfold residual
  omega

/-- Sufficient endpoints for all completions of a sign prefix. The bounds
are premises, so their calculation is a separate obligation. -/
theorem separated (hu : ∀ i, u i ≤ 127) (hd : Signs d)
    (w : Index) (lo hi : State)
    (enclosure : ∀ i, lo i ≤ state u d 15 i ∧ state u d 15 i ≤ hi i)
    (gap : ∀ j, j ≠ w → hi j + 4 < lo w) :
    ∀ j, j ≠ w → state u d 15 j + 2 * radius u d (state u d 15) < state u d 15 w := by
  intro j hj
  have ht := residual15 hu hd
  obtain ⟨i, hi'⟩ := (radius_exact ht).2
  have := ht i
  have := (enclosure j).2
  have := (enclosure w).1
  have := gap j hj
  omega

theorem winner15 (hu : ∀ i, u i ≤ 127) (hd : Signs d)
    (w : Index) (lo hi : State)
    (enclosure : ∀ i, lo i ≤ state u d 15 i ∧ state u d 15 i ≤ hi i)
    (gap : ∀ j, j ≠ w → hi j + 4 < lo w)
    {v : State} {D : Int} (hD : 0 < D) (hv : Fixed u d v D) : Winner v w :=
  winner hD hd hv (radius_exact (residual15 hu hd)).1 w (separated hu hd w lo hi enclosure gap)

/-- A public table chooses the permitted signs at each rank. A prefix
fixes one sign at some ranks and permits both signs elsewhere. -/
abbrev Permit := Index → Int → Prop

/-- The interval check admits an overapproximation, including static
upper caps for omitted ranks. All divisions are on clipped numerators. -/
def Tube (u : State) (allow : Permit) (lo hi : Nat → State) : Prop :=
  (∀ i, lo 0 i ≤ 0 ∧ 0 ≤ hi 0 i) ∧
  ∀ t, t < 15 → ∀ i,
    (allow i 1 →
      lo (t+1) i ≤ max 0 (256*u i + lo t (next i)) / 2 ∧
      max 0 (256*u i + hi t (next i)) / 2 ≤ hi (t+1) i) ∧
    (allow i (-1) →
      lo (t+1) i ≤ max 0 (256*u i - hi t (next i)) / 2 ∧
      max 0 (256*u i - lo t (next i)) / 2 ≤ hi (t+1) i)

private theorem clipped_mono {a b : Int} (h : a ≤ b) :
    max 0 a / 2 ≤ max 0 b / 2 := by
  simp only [Int.max_def]
  split <;> split <;> omega

variable {allow : Permit} {lo hi : Nat → State}

theorem enclose (hd : Signs d) (compatible : ∀ i, allow i (d i))
    (tube : Tube u allow lo hi) (t : Nat) (ht : t ≤ 15) :
    ∀ i, lo t i ≤ state u d t i ∧ state u d t i ≤ hi t i := by
  induction t with
  | zero => exact tube.1
  | succ n ih =>
    intro i
    have old := ih (by omega) (next i)
    have h := tube.2 n (by omega) i
    have hp := compatible i
    simp only [state, drive, G]
    rcases hd i with e | e
    · rw [e] at hp
      rw [e, Int.one_mul]
      exact ⟨Int.le_trans (h.1 hp).1 (clipped_mono (by omega)),
        Int.le_trans (clipped_mono (by omega)) (h.1 hp).2⟩
    · rw [e] at hp
      rw [e, Int.neg_one_mul]
      exact ⟨Int.le_trans (h.2 hp).1 (clipped_mono (by omega)),
        Int.le_trans (clipped_mono (by omega)) (h.2 hp).2⟩

/-- For every allowed completion the actual finite solver clears its
refusal test. No equilibrium, probability or observed sample is assumed. -/
theorem allCompletions (hu : ∀ i, u i ≤ 127) (tube : Tube u allow lo hi)
    (w : Index) (gap : ∀ j, j ≠ w → hi 15 j + 4 < lo 15 w)
    (d : State) (hd : Signs d) (compatible : ∀ i, allow i (d i)) :
    ∀ j, j ≠ w → state u d 15 j + 2 * radius u d (state u d 15) < state u d 15 w :=
  separated hu hd w (lo 15) (hi 15) (enclose hd compatible tube 15 (by decide)) gap

/-- When a tube collapses and every permitted sign preserves the same
state, a one-tick lead is sufficient. -/
theorem zeroCase (hu : ∀ i, u i ≤ 127) (tube : Tube u allow lo hi)
    (w : Index) (gap : ∀ j, j ≠ w → hi 15 j < lo 15 w)
    (collapse : ∀ i, hi 15 i = lo 15 i)
    (fixed : ∀ i s, allow i s →
      2 * lo 15 i = max 0 (256 * u i + s * lo 15 (next i)))
    (d : State) (hd : Signs d) (compatible : ∀ i, allow i (d i)) :
    ∀ j, j ≠ w → state u d 15 j + 2 * radius u d (state u d 15) < state u d 15 w := by
  have exactState (i : Index) : state u d 15 i = lo 15 i := by
    have := enclose hd compatible tube 15 (by decide) i
    have := collapse i
    omega
  obtain ⟨i, hi'⟩ := (radius_exact (residual15 hu hd)).2
  have zero : residual u d (state u d 15) i = 0 := by
    unfold residual G
    rw [exactState i, exactState (next i), fixed i (d i) (compatible i)]
    omega
  rw [zero] at hi'
  intro j hj
  have := gap j hj
  have := collapse j
  rw [exactState j, exactState w]
  omega

#assert_std_axioms step residual15 separated winner15 enclose allCompletions zeroCase

end Hfhss.FiniteReranker
