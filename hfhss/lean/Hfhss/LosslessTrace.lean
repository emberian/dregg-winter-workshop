import Dsig.Tactics.StdAxioms

/-!
# Exact absolute-value gates from a single energy comparison

A lossless mixer produces the true signed input `z`. The candidate replaces it
by `y`, leaving all other coordinates unchanged. Their squared norm is `rest`.
The circuit must establish the mixer equations, the unchanged coordinates,
and the endpoint energies. `Wired` records the energy identities they imply.
The check below assumes these identities. It does not bind an arbitrary list
of witnesses to the circuit. All arithmetic is over unbounded integers.
-/

namespace Hfhss.LosslessTrace

structure Gate where
  z : Int
  y : Int
  rest : Int

def Gate.before (g : Gate) : Int := g.rest + g.z * g.z
def Gate.after (g : Gate) : Int := g.rest + g.y * g.y
def Gate.bounds (g : Gate) : Bool := decide (g.z ≤ g.y ∧ -g.z ≤ g.y)
def Gate.exactValue (g : Gate) : Prop := g.y = (g.z.natAbs : Int)

/-- Consecutive energies match even if the next mixer redistributes energy
among different coordinates. The first and last energies are fixed. -/
inductive Wired : Int → List Gate → Int → Prop where
  | nil (e : Int) : Wired e [] e
  | cons (g : Gate) {gs : List Gate} {last : Int} :
      Wired g.after gs last → Wired g.before (g :: gs) last

/-- Just two inequalities per gate and one equality for the entire trace. -/
def check (first : Int) (gs : List Gate) (last : Int) : Bool :=
  decide (first = last) && gs.all Gate.bounds

private theorem abs_square (z : Int) : (z.natAbs : Int) * z.natAbs = z * z := by
  rcases Int.natAbs_eq z with h | h <;> grind

/-- Under the inequalities, any gate error strictly increases energy. -/
theorem Gate.energy (g : Gate) (h : g.bounds = true) :
    g.before ≤ g.after ∧ (g.before = g.after ↔ g.exactValue) := by
  have hb : g.z ≤ g.y ∧ -g.z ≤ g.y := of_decide_eq_true h
  have ha : (g.z.natAbs : Int) ≤ g.y := by omega
  unfold before after exactValue
  rw [← abs_square]
  have h0 := Int.natCast_nonneg g.z.natAbs
  have hle := Int.mul_self_le_mul_self h0 ha
  refine ⟨by omega, ?_, ?_⟩
  · intro he
    by_cases hy : (g.z.natAbs : Int) < g.y
    · have := Int.mul_self_lt_mul_self h0 hy
      omega
    · omega
  · intro he
    rw [he]

theorem Gate.exact_bounds (g : Gate) (h : g.exactValue) : g.bounds = true := by
  unfold exactValue at h
  apply decide_eq_true
  omega

variable {first last : Int} {gs : List Gate}

theorem Wired.monotone (hw : Wired first gs last) (hb : ∀ g ∈ gs, g.bounds = true) :
    first ≤ last := by
  induction hw with
  | nil => exact Int.le_refl _
  | cons g _ ih =>
    obtain ⟨hg, ht⟩ := List.forall_mem_cons.mp hb
    exact Int.le_trans (g.energy hg).1 (ih ht)

/-- Soundness and completeness. No intermediate energy comparisons are needed. -/
theorem check_iff_exact (hw : Wired first gs last) :
    check first gs last = true ↔ ∀ g ∈ gs, g.exactValue := by
  induction hw with
  | nil => simp [check]
  | cons g hw ih =>
    simp only [check, Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true,
      List.forall_mem_cons] at ih ⊢
    constructor
    · rintro ⟨hend, hg, ht⟩
      have hl := hw.monotone ht
      obtain ⟨hle, heq⟩ := g.energy hg
      exact ⟨heq.mp (by omega), ih.mp ⟨by omega, ht⟩⟩
    · rintro ⟨hg, ht⟩
      have hb := g.exact_bounds hg
      obtain ⟨he, hb'⟩ := ih.mpr ht
      exact ⟨((g.energy hb).2.mpr hg).trans he, hb, hb'⟩

/-- A four-coordinate Walsh mixer scaled by 1/2. Even total input sum
makes all four numerators even, so integer division is exact. -/
theorem walsh4_isometry (a b c d : Int) (h : (a + b + c + d) % 2 = 0) :
    ((a + b + c + d) / 2)^2 + ((a - b + c - d) / 2)^2 +
    ((a + b - c - d) / 2)^2 + ((a - b - c + d) / 2)^2 =
    a^2 + b^2 + c^2 + d^2 := by
  have h₀ : 2 * ((a + b + c + d) / 2) = a + b + c + d := by omega
  have h₁ : 2 * ((a - b + c - d) / 2) = a - b + c - d := by omega
  have h₂ : 2 * ((a + b - c - d) / 2) = a + b - c - d := by omega
  have h₃ : 2 * ((a - b - c + d) / 2) = a - b - c + d := by omega
  grind

/-- Mix four coordinates and replace the first output with y. The rest
includes all coordinates outside this block. -/
def walshGate (a b c d y outside : Int) : Gate :=
  ⟨(a + b + c + d) / 2, y, outside + ((a - b + c - d) / 2)^2 +
    ((a + b - c - d) / 2)^2 + ((a - b - c + d) / 2)^2⟩

/-- Connect a concrete mixer to the next step of a trace. -/
theorem Wired.walsh (a b c d y outside : Int) (h : (a + b + c + d) % 2 = 0)
    (tail : Wired (walshGate a b c d y outside).after gs last) :
    Wired (outside + a^2 + b^2 + c^2 + d^2) (walshGate a b c d y outside :: gs) last := by
  have he : (walshGate a b c d y outside).before = outside + a^2 + b^2 + c^2 + d^2 := by
    unfold Gate.before walshGate
    have := walsh4_isometry a b c d h
    grind
  rw [← he]
  exact .cons _ tail

/-- Exact absolute values preserve even parity for another mixer operating
on the same four wires. Regrouping wires needs a fresh parity argument. -/
theorem walsh4_abs_even (a b c d : Int) (h : (a + b + c + d) % 2 = 0) :
    (((a + b + c + d) / 2).natAbs + ((a - b + c - d) / 2).natAbs +
     ((a + b - c - d) / 2).natAbs + ((a - b - c + d) / 2).natAbs) % 2 = 0 := by
  omega

/-- Rounding an odd block can hide an oversized gate. All four integer
quotients vanish on (1,0,0,0), so y = 1 restores exactly the lost energy. -/
theorem rounded_walsh_counterexample :
    let g := walshGate 1 0 0 0 1 0
    check 1 [g] g.after = true ∧ ¬g.exactValue ∧ ¬Wired 1 [g] g.after := by
  intro g
  refine ⟨by decide +kernel, by unfold Gate.exactValue; decide +kernel, ?_⟩
  intro hw
  have he := (check_iff_exact hw).mp (by decide +kernel) g (by simp)
  exact (show ¬g.exactValue by unfold Gate.exactValue; decide +kernel) he

#assert_std_axioms Gate.energy Wired.monotone check_iff_exact walsh4_isometry
  Wired.walsh walsh4_abs_even rounded_walsh_counterexample

end Hfhss.LosslessTrace
