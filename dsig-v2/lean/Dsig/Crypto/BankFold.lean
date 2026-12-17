import Dsig.Piop.Core
import Dsig.Tactics.StdAxioms

/-!
# `Dsig.Crypto.BankFold`

The check of a hiding run's bank queries as the verifier makes it. Every check of a coprocessor's
verifier in the hiding mode (`Dsig.Crypto.HiddenAlgebra.query_iff`), and each product's two
equations (`HiddenAlgebra.productCheck`), is a linear query on the mask bank: `Σ_s c_s bank_s`
equals a value the verifier computed from what was sent. `dsig_slab::zk::fold_bank_queries` draws
one challenge `λ` after every query is fixed and checks a single word claim, query `i` weighted by
`λ^i`; the uniform opening answers that one claim. A Step that verifies a hiding child in-circuit
makes the same check (`PanZk.Zkvm.CycleSeal`, "A hiding child continued by another party").

## What is proved

* `folded`: the folded residual `Σ_i λ^i (form_i(bank) - value_i)`, the Horner evaluation at `λ` of
  the queries' residuals (`UniPoly.eval`).
* `folded_of_all`: when every query holds, the folded claim holds at every `λ`.
* `fold_sound`: when some query fails, the folded claim holds for at most `n - 1` of any list of
  distinct challenges, `n` the number of queries (`schwartzZippel_roots_le_deg`). Over
  `GF(2^64)^5` that is at most `(n - 1) / 2^320` of the challenges.
* An `example`: two failing queries whose folded claim holds at one challenge, so
  the bound `n - 1` is not loose by construction.

## What stays outside

* That the slot coefficients and the value `fold_bank_queries` computes (each slot's coefficient
  `Σ_i λ^i c_(i,s)`, the value `Σ_i λ^i v_i`) give this residual: a rearrangement of one finite
  sum, not stated here.
* That the opening's word claim is checked against the committed bank: `UniformPlan::verify_bound`.
-/

namespace Dsig.Crypto.BankFold

set_option autoImplicit false

open Dsig.Piop

/-- One bank query: the coefficient of each bank slot it reads, and the value it claims. -/
structure Query (R : Type) where
  terms : List (Nat × R)
  value : R

variable {R : Type}

/-- The linear form `Σ_(s, c) c * bank s` of a query. -/
def Query.form [CommRingOps R] (q : Query R) (bank : Nat → R) : R :=
  q.terms.foldr (fun t acc => CommRingOps.add (CommRingOps.mul t.2 (bank t.1)) acc) CommRingOps.zero

/-- The residual of a query on a bank: its form less its value. -/
def Query.residual [CommRingOps R] (q : Query R) (bank : Nat → R) : R :=
  CommRingOps.sub (q.form bank) q.value

/-- The folded residual of the queries at `λ`: query `i` weighted by `λ^i`. -/
def folded [CommRingOps R] (qs : List (Query R)) (bank : Nat → R) (lam : R) : R :=
  (UniPoly.mk (qs.map (·.residual bank))).eval lam

variable [LawfulIntegralDomain R]

theorem evalCoeffs_eq_zero_of_all : ∀ (cs : List R) (x : R),
    (∀ c ∈ cs, c = CommRingOps.zero) → UniPoly.evalCoeffs cs x = CommRingOps.zero
  | [], _, _ => rfl
  | c :: cs, x, h => by
    simp only [UniPoly.evalCoeffs]
    rw [h c (List.mem_cons_self ..),
      evalCoeffs_eq_zero_of_all cs x (fun c' hc' => h c' (List.mem_cons_of_mem _ hc')),
      LawfulCommRing.mul_zero, LawfulCommRing.zero_add]

/-- **Completeness.** When every query holds of the bank, the folded claim holds at every `λ`. -/
theorem folded_of_all (qs : List (Query R)) (bank : Nat → R)
    (h : ∀ q ∈ qs, q.residual bank = CommRingOps.zero) (lam : R) :
    folded qs bank lam = CommRingOps.zero := by
  apply evalCoeffs_eq_zero_of_all
  intro c hc
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
  exact h q hq

/-- **Soundness.** When some query fails on the bank, the folded claim holds for at most `n - 1`
of any list of distinct challenges, `n` the number of queries. Every query is fixed before `λ` is
drawn, so a bank that fails a query passes the folded check for at most `n - 1` values of `λ`. -/
theorem fold_sound [DecidableEq R] (qs : List (Query R)) (bank : Nat → R)
    (h : ∃ q ∈ qs, q.residual bank ≠ CommRingOps.zero) (S : List R) (hS : S.Nodup) :
    (S.filter fun lam => decide (folded qs bank lam = CommRingOps.zero)).length ≤ qs.length - 1 := by
  obtain ⟨q, hq, hne⟩ := h
  have hpos : 0 < qs.length := List.length_pos_of_mem hq
  apply schwartzZippel_roots_le_deg (qs.length - 1) ⟨qs.map (·.residual bank)⟩ S hS
  · simp only [List.length_map]; omega
  · exact ⟨q.residual bank, List.mem_map_of_mem hq, hne⟩

/-- Two queries that both fail (residuals `1` and `-1` over `F_(2^61-1)`, one slot) whose folded
claim holds at `λ = 1`: a failing bank can pass at a challenge, and `fold_sound` bounds how many. -/
example :
    let qs : List (Query Fp61) := [⟨[(0, CommRingOps.one)], CommRingOps.zero⟩,
      ⟨[(0, CommRingOps.one)], CommRingOps.add CommRingOps.one CommRingOps.one⟩]
    let bank : Nat → Fp61 := fun _ => CommRingOps.one
    (∀ q ∈ qs, q.residual bank ≠ CommRingOps.zero) ∧
      folded qs bank CommRingOps.one = CommRingOps.zero := by
  decide

#assert_std_axioms evalCoeffs_eq_zero_of_all folded_of_all fold_sound

end Dsig.Crypto.BankFold
