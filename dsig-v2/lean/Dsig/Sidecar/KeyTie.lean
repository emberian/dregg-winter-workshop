import Dsig.Sidecar.Prime

/-!
# `Dsig.Sidecar.KeyTie` — equal values in two committed vectors, by one random combination

Two proofs over the same prime field `F_q` each open one linear claim on their own committed
vector: the key proof `Σ_j ρ_j u_j` over its rows' values `u_j`, the signature proof
`Σ_j ρ_j v_j` with `v_j` a linear form in its committed slots (for the Ed25519 batch, row `j`'s
limb sums of `z_i k_i` over the signatures `i` of key `j`), with `ρ` drawn after both
commitments. The verifier checks the two openings are equal.

`tie_sound`: either `u_j = v_j` for every row, or some row `j` has, for each choice of the other
`ρ_i`, at most one `ρ_j` with equal combinations: drawn uniformly from `F_q`, probability
`1 / q`. Values below `q` that agree in `F_q` agree as integers (`Bits.ofNat_inj`), so rows whose
integers stay below `q` are tied exactly.
-/

namespace Dsig.Sidecar.KeyTie

open Dsig.Sidecar.Prime

set_option autoImplicit false

variable {q : Nat} [NeZero q]

/-- `Σ_{i < n} ρ_i u_i`. -/
def dot (ρ u : Nat → Fin q) : Nat → Fin q
  | 0 => 0
  | n + 1 => dot ρ u n + ρ n * u n

/-- `ρ` with entry `j` set to `0`. -/
def drop (ρ : Nat → Fin q) (j : Nat) : Nat → Fin q := fun i => if i = j then 0 else ρ i

theorem dot_congr {ρ ρ' u : Nat → Fin q} : ∀ n, (∀ i, i < n → ρ i = ρ' i) → dot ρ u n = dot ρ' u n
  | 0, _ => rfl
  | n + 1, h => by
    show dot ρ u n + ρ n * u n = dot ρ' u n + ρ' n * u n
    rw [dot_congr n (fun i hi => h i (by omega)), h n (by omega)]

theorem dot_split (ρ u : Nat → Fin q) (j : Nat) : ∀ n, j < n → dot ρ u n = ρ j * u j + dot (drop ρ j) u n
  | 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h => by
    show dot ρ u n + ρ n * u n = ρ j * u j + (dot (drop ρ j) u n + drop ρ j n * u n)
    rcases Nat.lt_or_ge j n with hj | hj
    · rw [dot_split ρ u j n hj]
      simp only [drop, show n ≠ j by omega, ite_false]
      grind
    · have e : j = n := by omega
      subst e
      have hc : dot (drop ρ j) u j = dot ρ u j := dot_congr j fun i hi => by simp [drop, show i ≠ j by omega]
      simp only [drop, ite_true, hc]
      grind

/-- **The tie.** Either the rows agree, or some row `j` has at most one `ρ_j` per choice of the
others with `Σ ρ_i u_i = Σ ρ_i v_i`. -/
theorem tie_sound (hq : IsPrime q) (u v : Nat → Fin q) (K : Nat) :
    (∀ j, j < K → u j = v j) ∨ ∃ j, j < K ∧ ∀ ρ ρ' : Nat → Fin q, (∀ i, i ≠ j → ρ i = ρ' i) →
      dot ρ u K = dot ρ v K → dot ρ' u K = dot ρ' v K → ρ j = ρ' j := by
  by_cases h : ∀ j, j < K → u j = v j
  · exact Or.inl h
  · right
    have ⟨j, hj, hne⟩ : ∃ j, j < K ∧ u j ≠ v j :=
      Classical.byContradiction fun hc => h fun i hi => Classical.byContradiction fun e => hc ⟨i, hi, e⟩
    refine ⟨j, hj, fun ρ ρ' hρ h1 h2 => ?_⟩
    have ed : drop ρ j = drop ρ' j := funext fun i => by
      by_cases e : i = j
      · simp [drop, e]
      · simp [drop, e, hρ i e]
    rw [dot_split ρ u j K hj, dot_split ρ v j K hj] at h1
    rw [dot_split ρ' u j K hj, dot_split ρ' v j K hj, ← ed] at h2
    have hm : (ρ j - ρ' j) * (u j - v j) = 0 := by grind
    rcases fin_mul_eq_zero hq hm with e | e
    · grind
    · exact absurd (by grind) hne

end Dsig.Sidecar.KeyTie
