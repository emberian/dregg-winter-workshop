import Dsig.Crypto.SmallWoodRetries

/-!
Sampling without replacement from a fixed set of positions. The bad set
may depend on earlier messages, but must be fixed before this sample.
The final inequalities screen candidate parameters. Establishing the size
of the bad set for a protocol and composing all events remain separate.
-/
namespace Dsig.Crypto.SmallWood.Sampling
open Dsig.ConcreteSecurity
set_option autoImplicit false

variable {A I : Type}

/-- Filtering the sample space to all-bad samples is exactly sampling
from the bad positions alone. The input list indexes positions, so even
equal labels on different positions are counted with multiplicity. -/
theorem filter_samples (xs : List A) (badAt : A → Bool) (t : Nat) :
    (subsets t xs).filter (fun sample => sample.all badAt) =
      subsets t (xs.filter badAt) := by
  induction xs generalizing t with
  | nil => cases t <;> rfl
  | cons x xs ih =>
    cases t with
    | zero => simp [subsets]
    | succ t =>
      rw [subsets, List.filter_append, List.filter_map, ih (t+1)]
      cases hx : badAt x <;> simp [Function.comp_def, hx, subsets, ih]

theorem exact_count (xs : List A) (badAt : A → Bool) (t : Nat) :
    hits (subsets t xs) (fun sample => ∀ x ∈ sample, badAt x = true) =
      choose (xs.countP badAt) t := by
  classical
  have eq : hits (subsets t xs) (fun sample => ∀ x ∈ sample, badAt x = true) =
      (subsets t xs).countP (fun sample => sample.all badAt) := by
    apply List.countP_congr
    intro sample _
    simp only [decide_eq_true_eq, List.all_eq_true]
  rw [eq, List.countP_eq_length_filter, filter_samples, num_subsets, List.countP_eq_length_filter]

private theorem choose_mono {n k : Nat} (le : n ≤ k) (t : Nat) : choose n t ≤ choose k t := by
  induction le with
  | refl => exact Nat.le_refl _
  | step le ih =>
    cases t with
    | zero => simp [choose]
    | succ t =>
      rw [choose]
      exact Nat.le_trans ih (Nat.le_add_left _ _)

/-- At most C(K,t) out of C(N,t) equally likely samples. For t > N
the enumeration is empty and no probability ratio is asserted. -/
theorem without_replacement (xs : List A) (badAt : A → Bool) (t K : Nat)
    (cap : xs.countP badAt ≤ K) :
    hits (subsets t xs) (fun sample => ∀ x ∈ sample, badAt x = true) ≤ choose K t ∧
      (subsets t xs).length = choose xs.length t := by
  rw [exact_count]
  exact ⟨choose_mono cap t, num_subsets t xs⟩

/-- A single sample can be shared by several checks. Their bad sets
may overlap arbitrarily, and the failing check may be selected later. -/
theorem shared_sample (xs : List A) (checks : List I) (badAt : I → A → Bool) (t K : Nat)
    (cap : ∀ i ∈ checks, xs.countP (badAt i) ≤ K) :
    hits (subsets t xs) (fun sample => ∃ i ∈ checks, ∀ x ∈ sample, badAt i x = true) ≤
      checks.length * choose K t := by
  apply union_hits
  intro i hi
  exact (without_replacement xs _ t K (cap i hi)).1

#assert_std_axioms filter_samples exact_count without_replacement shared_sample

/-- Cross-multiplied 128-bit screen for 22 tables per attempt, one
helper projection per attempt, and a proposed K = 71+t bound. -/
def Screen (R t h b : Nat) : Prop :=
  (22 * R * (choose 2048 (37+t) * choose 2048 t + choose (71+t) t * 65536^h) * 65536^b +
    R * 65536^h * choose 2048 t) * 2^128 ≤ 65536^h * 65536^b * choose 2048 t

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem single : Screen 1 30 35 9 := by
  simp only [Screen, choose_eq_div]
  decide +kernel

theorem repeated : Screen 65536 34 37 10 := by
  simp only [Screen, choose_eq_div]
  decide +kernel

theorem original_misses : ¬ Screen 1 28 34 9 := by
  simp only [Screen, choose_eq_div]
  decide +kernel

#assert_std_axioms single repeated original_misses
end Dsig.Crypto.SmallWood.Sampling
