/-
# `Dsig.Piop.TwistCycle` — the cycle sum-check of Twist without wide digits

The second sum-check of `notes/twist.md` section 4.2, when no digit is wide, is

    Σ_j  (Π_i wa_i~(r_addr_i, j)) · inc(j) · LT~(j, r_cycle).

Here the three kinds of factor are arbitrary tables on `tau` variables: `ws` (one per address
digit), `inc`, and `lt`.  `twist_cycle_sumcheck_sound` is sum-check soundness for this summand
with round degree `d + 2`, where `d = ws.length`, and with the verifier's final check written
as the Rust verifier computes it: `product(wa_evals2) * inc_eval2 * lt`.
-/
import Dsig.Piop.TwistMultilinear

namespace Dsig.Piop.Twist

set_option autoImplicit false

open CommRingOps LawfulCommRing

section CycleTerms

variable {R : Type} [LawfulCommRing R]

/-- The product of the digit tables at cycle `j`. -/
def prodTabs : List (Nat → R) → Nat → R
  | [], _ => one
  | w :: ws, j => mul (w j) (prodTabs ws j)

/-- The product of the digit tables' extensions at `rs`. -/
def prodMles : List (Nat → R) → List R → R
  | [], _ => one
  | w :: ws, rs => mul (mle w rs) (prodMles ws rs)

/-- The cycle summand as a single term of `d + 2` factors, each depending on every variable. -/
def cycleTerms (lt inc : Nat → R) (ws : List (Nat → R)) : List (Term R) :=
  [(one, Factor.full lt :: Factor.full inc :: ws.map Factor.full)]

theorem prodAt_full : ∀ (ws : List (Nat → R)) (j : Nat),
    prodAt (ws.map Factor.full) j = prodTabs ws j
  | [], _ => rfl
  | w :: ws, j => by
    show mul (w j) (prodAt (ws.map Factor.full) j) = mul (w j) (prodTabs ws j)
    rw [prodAt_full ws j]

theorem prodMle_full : ∀ (ws : List (Nat → R)) (rs : List R),
    prodMle (ws.map Factor.full) rs = prodMles ws rs
  | [], _ => rfl
  | w :: ws, rs => by
    show mul (mle w rs) (prodMle (ws.map Factor.full) rs) = mul (mle w rs) (prodMles ws rs)
    rw [prodMle_full ws rs]

theorem cycle_reorder (a b c : R) : add (mul one (mul a (mul b c))) zero = mul (mul c b) a := by
  rw [add_zero, one_mul, mul_comm a, mul_comm b c]

/-- The summand at cycle `j`. -/
theorem cycleTerms_eval (lt inc : Nat → R) (ws : List (Nat → R)) (j : Nat) :
    evalTerms (cycleTerms lt inc ws) j = mul (mul (prodTabs ws j) (inc j)) (lt j) := by
  show add (mul one (mul (lt j) (mul (inc j) (prodAt (ws.map Factor.full) j)))) zero = _
  rw [prodAt_full, cycle_reorder]

/-- **The final check.**  On the extensions of its factors the summand is
`(Π_i w_i~(rs)) · inc~(rs) · lt~(rs)`: the verifier's `product(wa_evals2) * inc_eval2 * lt`. -/
theorem cycleTerms_evalMle (lt inc : Nat → R) (ws : List (Nat → R)) (rs : List R) :
    evalMle (cycleTerms lt inc ws) rs
      = mul (mul (prodMles ws rs) (mle inc rs)) (mle lt rs) := by
  show add (mul one (mul (mle lt rs) (mul (mle inc rs) (prodMle (ws.map Factor.full) rs)))) zero = _
  rw [prodMle_full, cycle_reorder]

theorem cycleTerms_valid (lt inc : Nat → R) (ws : List (Nat → R)) :
    TermsValid (cycleTerms lt inc ws) := by
  intro t ht f hf
  simp only [cycleTerms, List.mem_singleton] at ht
  subst ht
  rcases List.mem_cons.mp hf with rfl | hf
  · exact Factor.full_valid lt
  · rcases List.mem_cons.mp hf with rfl | hf
    · exact Factor.full_valid inc
    · obtain ⟨w, _, rfl⟩ := List.mem_map.mp hf
      exact Factor.full_valid w

theorem cycleTerms_deg (lt inc : Nat → R) (ws : List (Nat → R)) :
    ∀ t, t ∈ cycleTerms lt inc ws → ∀ i : Nat, termDeg t i ≤ ws.length + 2 := by
  intro t ht i
  simp only [cycleTerms, List.mem_singleton] at ht
  subst ht
  have h := List.length_filter_le (fun f : Factor R => f.dep i)
    (Factor.full lt :: Factor.full inc :: ws.map Factor.full)
  simp only [List.length_cons, List.length_map] at h
  exact h

end CycleTerms

section CycleSound

variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]

/-- **Soundness of the Twist cycle sum-check without wide digits.**  For any tables `lt`, `inc`
and digit tables `ws` on `tau` variables, any prover strategy `P` (messages of degree at most
`d + 2`, `d = ws.length`) and any `claim` different from
`Σ_{j < 2^tau} (Π_i w_i(j)) · inc(j) · lt(j)`, the round checks together with the final check
`claim_tau = (Π_i w_i~(rs)) · inc~(rs) · lt~(rs)` pass on at most `tau · (d + 2) · |S|^(tau-1)`
of the `|S|^tau` challenge tuples. -/
theorem twist_cycle_sumcheck_sound (S : List R) (hS : S.Nodup) (tau : Nat)
    (lt inc : Nat → R) (ws : List (Nat → R)) (P : List R → UniPoly R) (claim : R)
    (hfalse : claim ≠ sumTo (fun j => mul (mul (prodTabs ws j) (inc j)) (lt j)) (2 ^ tau)) :
    ((tuples S tau).filter (fun rs => decide
        (scRun P (fun _ => ws.length + 2) [] claim rs
          = some (mul (mul (prodMles ws rs) (mle inc rs)) (mle lt rs))))).length * S.length
      ≤ tau * (ws.length + 2) * S.length ^ tau := by
  have hsum : cubeSum (cycleTerms lt inc ws) tau
      = sumTo (fun j => mul (mul (prodTabs ws j) (inc j)) (lt j)) (2 ^ tau) :=
    sumTo_congr _ (fun j _ => cycleTerms_eval lt inc ws j)
  have h := sumcheck_sound_terms S hS tau (cycleTerms lt inc ws) (cycleTerms_valid lt inc ws)
    (fun _ => ws.length + 2) (cycleTerms_deg lt inc ws) P claim (by rw [hsum]; exact hfalse)
  rw [degSum_const _ (ws.length + 2) tau 0 (fun _ _ => rfl)] at h
  simpa only [cycleTerms_evalMle] using h

end CycleSound

end Dsig.Piop.Twist
