-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.LastProof.Machine
import SolanaLift.LastProof.SavedBound

/-!
# Live elements and words fit in the saved heap at every cut

Check addresses, independently of field values, for each generated prefix.
The checker follows calls of the verifier's internal functions as well as
top-level steps. The count is the one passed to both copies by `inCalls`.
-/

namespace SolanaLift.LastProof
open SolanaLift.Asm Dsig.LastProof.Ext

set_option autoImplicit false

namespace SavedBound

variable {n : Nat} {σ : VSt}

private theorem put (B : SavedBound n σ) {d : Nat} {v : Ext} (h : d + 24 ≤ heap + n) :
    SavedBound n (σ.put d v) := by
  refine ⟨B.header, ?_, ?_⟩
  · intro x w hw
    simp only [VSt.put] at hw
    split at hw
    · exact .inl (by omega)
    · split at hw
      · exact B.elts _ _ hw
      · contradiction
  · intro x w hw
    simp only [VSt.put] at hw
    split at hw
    · exact B.wds _ _ hw
    · contradiction

private theorem putMany (B : SavedBound n σ) {d m : Nat} {f : Nat → Ext} (h : d + 24 * m ≤ heap + n) :
    SavedBound n (σ.putMany d m f) := by
  refine ⟨B.header, ?_, ?_⟩
  · intro x w hw
    simp only [VSt.putMany] at hw
    split at hw
    · exact .inl (by omega)
    · split at hw
      · exact B.elts _ _ hw
      · contradiction
  · intro x w hw
    simp only [VSt.putMany] at hw
    split at hw
    · exact B.wds _ _ hw
    · contradiction

private theorem clear (B : SavedBound n σ) {d m : Nat} : SavedBound n (σ.clear d m) := by
  refine ⟨B.header, ?_, ?_⟩
  · intro x w hw
    simp only [VSt.clear] at hw
    split at hw
    · exact B.elts _ _ hw
    · contradiction
  · intro x w hw
    simp only [VSt.clear] at hw
    split at hw
    · exact B.wds _ _ hw
    · contradiction

private theorem putWords (B : SavedBound n σ) {d m : Nat} {f : Nat → Nat} (h : d + 8 * m ≤ heap + n) :
    SavedBound n (σ.putWords d m f) := by
  refine ⟨B.header, (B.clear (d := d) (m := 8 * m)).elts, ?_⟩
  intro x w hw
  simp only [VSt.putWords] at hw
  split at hw
  · omega
  · split at hw
    · exact B.wds _ _ hw
    · contradiction

private theorem known (B : SavedBound n σ) {d m : Nat} {I : Bytes} (h : input ≤ d) :
    SavedBound n (σ.known I d m) := by
  refine ⟨B.header, ?_, B.wds⟩
  intro x w hw
  simp only [VSt.known] at hw
  split at hw
  · exact .inr (by omega)
  · exact B.elts _ _ hw

/-- Bound each write that creates a known element or word. A canon step learns
elements directly from the proof account. -/
def fits1 (p : Plan) (n : Nat) : Step → Bool
  | .op _ d .. | .round _ _ d .. | .word d .. | .number d .. | .copy d .. | .challenge d | .dot d .. | .eqPowers d .. =>
    d + 24 ≤ heap + n
  | .canon a _ => input ≤ a
  | .shift _ d .. => d + 48 ≤ heap + n
  | .eqTable d _ k | .monomials d _ k => d + 24 * 2 ^ k ≤ heap + n
  | .queries _ i _ _ _ w _ =>
    w.values + 24 * p.rounds[i]!.t ≤ heap + n && w.points + 8 * p.rounds[i]!.t ≤ heap + n
  | _ => true

def fits (p : Plan) (n : Nat) : Step → Bool
  | .part _ body => body.all (fits1 p n)
  | s => fits1 p n s

private theorem val1 (E : Env) (I : Bytes) (s : Step) (B : SavedBound n σ)
    (h : fits1 E.p n s = true) : SavedBound n (Step.val1 E I s σ) := by
  cases s <;> simp only [fits1, Bool.and_eq_true, decide_eq_true_eq] at h
  case shift f d t amount count =>
    simp only [Step.val1]
    apply put _ (by omega)
    apply put _ (by omega)
    exact ⟨B.header, B.elts, B.wds⟩
  case queries =>
    simp only [Step.val1, queriesVal]
    apply putWords _ h.2
    apply putMany _ h.1
    apply clear
    apply clear
    apply clear
    exact ⟨B.header, B.elts, B.wds⟩
  all_goals
    simp only [Step.val1]
    first
    | exact ⟨B.header, B.elts, B.wds⟩
    | apply put _ h; exact ⟨B.header, B.elts, B.wds⟩
    | apply putMany _ h; exact ⟨B.header, B.elts, B.wds⟩
    | apply known _ h; exact ⟨B.header, B.elts, B.wds⟩

private theorem val (E : Env) (I : Bytes) (s : Step) (B : SavedBound n σ)
    (h : fits E.p n s = true) : SavedBound n (Step.val E I s σ) := by
  by_cases hs : s.isPart = false
  · rw [flat_val E I s σ hs]
    apply val1 E I s B
    cases s <;> first | exact h | cases hs
  cases s <;> try exact (hs rfl).elim
  case part f body =>
    clear hs
    rw [val_part]
    simp only [fits] at h
    induction body generalizing σ with
    | nil => exact B
    | cons s body ih =>
      rw [List.all_cons, Bool.and_eq_true] at h
      exact ih (val1 E I s B h.1) h.2

theorem run (E : Env) (I : Bytes) (steps : List Step) (B : SavedBound n σ)
    (h : steps.all (fits E.p n) = true) : SavedBound n (runV E I steps σ) := by
  induction steps generalizing σ with
  | nil => exact B
  | cons s steps ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    exact ih (val E I s B h.1) h.2

/-- Check the entire prefix up to and including each cut, with that cut's
own count. No assumption that successive counts grow is needed. -/
def audit (p : Plan) (acc : List Step) : List (List Step × Nat) → Bool
  | [] => true
  | (ss, n) :: rest => 104 ≤ n && (acc ++ ss).all (fits p n) && audit p (acc ++ ss) rest

private theorem audit_at (p : Plan) (acc : List Step) (done : List (List Step × Nat))
    (ss : List Step) (rest : List (List Step × Nat)) (h : audit p acc (done ++ (ss, n) :: rest) = true) :
    104 ≤ n ∧ (acc ++ (done.map Prod.fst).flatten ++ ss).all (fits p n) = true := by
  induction done generalizing acc with
  | nil =>
    simp only [List.nil_append, audit, Bool.and_eq_true, decide_eq_true_eq] at h
    simpa using h.1
  | cons pair done ih =>
    obtain ⟨ts, m⟩ := pair
    rw [List.cons_append, audit, Bool.and_eq_true] at h
    simpa only [List.map_cons, List.flatten_cons, List.append_assoc] using ih (acc ++ ts) h.2

theorem of_audit (E : Env) (I : Bytes) (done : List (List Step × Nat))
    (ss : List Step) (rest : List (List Step × Nat)) (h : audit E.p [] (done ++ (ss, n) :: rest) = true) :
    SavedBound n (runV E I ((done.map Prod.fst).flatten ++ ss) (initV I)) := by
  have a := audit_at E.p [] done ss rest h
  rw [List.nil_append] at a
  exact run E I _ ⟨a.1, (fun _ _ e => by cases e), (fun _ _ e => by cases e)⟩ a.2

end SavedBound

#assert_std_axioms SolanaLift.LastProof.SavedBound.of_audit

end SolanaLift.LastProof
