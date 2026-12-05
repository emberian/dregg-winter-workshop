/-!
# Coarse correlated equilibria of polymatrix games

A coarse correlated equilibrium (CCE) of an `n`-agent game with `m` actions per agent is a
distribution `μ` over joint profiles under which no agent gains by committing in advance to a
fixed action `a'` instead of following its recommendation:

  `∀ i a', Σ_s μ(s) · u_i(a', s_{-i}) ≤ Σ_s μ(s) · u_i(s)`.

`IsCce` states this for an arbitrary utility function and a finitely supported `μ` with natural
weights (a scaled distribution: the inequalities are invariant under positive scaling).

`checkCce` decides it for a polymatrix game, where
`u_i(a) = pref_i(a_i) − Σ_{j ≠ i} pen_ij(a_i, a_j)`. It reads the deviation payoff
`u_i(a', s_{-i})` straight from the tables (`devPay`) instead of building the deviated profile,
and `checkCce_sound` shows that this agrees with the game's utility at the deviated profile.
-/

namespace Dsig.CertCheckers.Cce

/-- A pure joint profile: one action per agent. -/
abbrev Profile (n m : Nat) := Fin n → Fin m

/-- Agent `i` switches to `a'`; everyone else keeps their action. -/
def deviate (s : Profile n m) (i : Fin n) (a' : Fin m) : Profile n m :=
  fun j => if j = i then a' else s j

/-- A polymatrix game: a private preference per action and a pairwise penalty table. -/
structure Polymatrix (n m : Nat) where
  pref : Fin n → Fin m → Int
  pen : Fin n → Fin n → Fin m → Fin m → Int

/-- The agents other than `i`. -/
def others (n : Nat) (i : Fin n) : List (Fin n) := (List.finRange n).filter (· ≠ i)

/-- `u_i(a) = pref_i(a_i) − Σ_{j ≠ i} pen_ij(a_i, a_j)`. -/
def Polymatrix.util (G : Polymatrix n m) (i : Fin n) (a : Profile n m) : Int :=
  G.pref i (a i) - ((others n i).map fun j => G.pen i j (a i) (a j)).sum

/-- The weighted payoff `Σ_s μ(s) · f(s)`. -/
def wsum (mu : List (Profile n m × Nat)) (f : Profile n m → Int) : Int :=
  (mu.map fun p => (p.2 : Int) * f p.1).sum

/-- `μ` (natural weights, positive total) is a coarse correlated equilibrium of `u`. -/
def IsCce (u : Fin n → Profile n m → Int) (mu : List (Profile n m × Nat)) : Prop :=
  0 < (mu.map (·.2)).sum ∧
    ∀ i : Fin n, ∀ a' : Fin m, wsum mu (fun s => u i (deviate s i a')) ≤ wsum mu (u i)

/-- `u_i(a', s_{-i})` read from the tables. -/
def devPay (G : Polymatrix n m) (i : Fin n) (a' : Fin m) (s : Profile n m) : Int :=
  G.pref i a' - ((others n i).map fun j => G.pen i j a' (s j)).sum

def checkCce (G : Polymatrix n m) (mu : List (Profile n m × Nat)) : Bool :=
  decide (0 < (mu.map (·.2)).sum) &&
    (List.finRange n).all fun i => (List.finRange m).all fun a' =>
      decide (wsum mu (devPay G i a') ≤ wsum mu (G.util i))

theorem devPay_eq_util_deviate (G : Polymatrix n m) (i : Fin n) (a' : Fin m) (s : Profile n m) :
    devPay G i a' s = G.util i (deviate s i a') := by
  unfold devPay Polymatrix.util
  have hi : deviate s i a' i = a' := by simp [deviate]
  rw [hi]
  congr 2
  apply List.map_congr_left
  intro j hj
  have hji : j ≠ i := by
    simp only [others, List.mem_filter, ne_eq, decide_eq_true_eq] at hj
    exact hj.2
  simp [deviate, hji]

/-- **Soundness.** A passing check is a coarse correlated equilibrium of the polymatrix game's
utility, with the deviation evaluated at the deviated joint profile. -/
theorem checkCce_sound (G : Polymatrix n m) (mu : List (Profile n m × Nat))
    (h : checkCce G mu = true) : IsCce G.util mu := by
  simp only [checkCce, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  refine ⟨h.1, fun i a' => ?_⟩
  have hrow := h.2 i (List.mem_finRange i) a' (List.mem_finRange a')
  have : (fun s => G.util i (deviate s i a')) = devPay G i a' := by
    funext s; exact (devPay_eq_util_deviate G i a' s).symm
  rw [this]
  exact hrow

/-! ## Examples: two-agent chicken

Actions `0` = dare, `1` = yield. Payoffs (row, column): dare/dare 0/0, dare/yield 7/2,
yield/dare 2/7, yield/yield 6/6, encoded as a polymatrix game with zero preferences and
`pen = −payoff`. -/

def chickenPay : Fin 2 → Fin 2 → Int
  | 0, 0 => 0 | 0, 1 => 7 | 1, 0 => 2 | 1, 1 => 6

def chicken : Polymatrix 2 2 where
  pref := fun _ _ => 0
  pen := fun _ _ a b => - chickenPay a b

def prof (a b : Fin 2) : Profile 2 2 := fun j => if j = 0 then a else b

/-- Uniform over (dare, yield), (yield, dare), (yield, yield): the textbook correlated
equilibrium of chicken, with expected payoff 5 against 14/3 for either fixed deviation. -/
theorem checkCce_accepts_chicken_traffic_light :
    checkCce chicken [(prof 0 1, 1), (prof 1 0, 1), (prof 1 1, 1)] = true := by decide

/-- Moving all weight onto (dare, dare) is rejected: either agent gains 2 by yielding. -/
theorem checkCce_rejects_weight_on_dare_dare :
    checkCce chicken [(prof 0 0, 1)] = false := by decide

/-- One unit moved from (yield, yield) onto (dare, dare) breaks the equilibrium: agent 0 then
averages 3, and 10/3 by always yielding. -/
theorem checkCce_rejects_unit_moved_onto_dare_dare :
    checkCce chicken [(prof 0 1, 1), (prof 1 0, 1), (prof 0 0, 1)] = false := by decide

/-- The all-zero weighting is not a distribution and is rejected even though every row holds. -/
theorem checkCce_rejects_zero_total :
    checkCce chicken [(prof 0 1, 0)] = false := by decide

end Dsig.CertCheckers.Cce
