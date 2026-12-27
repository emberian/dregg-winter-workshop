-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Spine.OpeningVerifierBound

/-!
# Separating strategies by the number of claims

A strategy may decide how many claims to return after its last query.
Restricting the successful outputs to one count keeps the queries, the
log used by extraction, and the exact enclosing prefix budget. Counting
these events gives an explicit loss when the count is not fixed publicly.
-/
namespace Dsig.Spine.OpeningFs.Query.Schedule
open Dsig.Spine.FiatShamir Dsig.Spine.FiatShamir.Lazy
open Dsig.Emit Dsig.Emit.Duplex Dsig.Spine.BinPcsVerify
open Dsig.ConcreteSecurity (Frac)
open Dsig.ConcreteSecurity.BinPcsPlan (Row)
set_option autoImplicit false
set_option maxHeartbeats 500000

/-- A mismatched output has an empty claim list, which the verifier
always rejects. No permutation query or enclosing word is changed. -/
def keepCount (K : Nat) (o : Output) : Output :=
  if o.claims.length = K then o else {o with claims := []}

def onlyCount (K : Nat) : Strategy Output → Strategy Output
  | .done o => .done (keepCount K o)
  | .fwd x k => .fwd x fun y => onlyCount K (k y)
  | .inv y k => .inv y fun x => onlyCount K (k x)

theorem onlyCount_run (K : Nat) (A : Strategy Output) (p pinv : S → S) :
    (onlyCount K A).run p pinv = (keepCount K (A.run p pinv).1, (A.run p pinv).2) := by
  induction A with
  | done => rfl
  | fwd x k ih | inv x k ih => simp only [onlyCount,Strategy.run,ih]

theorem onlyCount_within (K Q : Nat) (A : Strategy Output) (ha : A.Within Q) :
    (onlyCount K A).Within Q := by
  induction A generalizing Q with
  | done => cases Q <;> trivial
  | fwd x k ih | inv x k ih =>
    cases Q with
    | zero => exact False.elim ha
    | succ q => exact fun y => ih y _ (ha y)

theorem onlyCount_prefix (K : Nat) (A : Strategy Output) :
    prefixBudget (onlyCount K A) = prefixBudget A := by
  have eq (p pinv : S → S) : ((onlyCount K A).run p pinv).1.pre = (A.run p pinv).1.pre := by
    rw [onlyCount_run]
    simp only [keepCount]
    split <;> rfl
  unfold prefixBudget
  simp only [eq]

theorem accepts_count (r : Row) (o : Output) (p : S → S) (h : Accepts p r o) :
    1 ≤ o.claims.length ∧ o.claims.length ≤ 1024 := by
  letI := Permutation.of p
  have c := ((verifyBound_ok_iff (.turboShake r.target.digestBytes) r o.root o.claims o.pf
    (stmtTranscript r o)).mp h).1
  refine ⟨?_,(claims_facts r _ c).1⟩
  cases he : o.claims with
  | nil => simp [claimsBad,he] at c
  | cons => simp

theorem keepCount_accepts (r : Row) (K : Nat) (o : Output) (p : S → S) :
    Accepts p r (keepCount K o) ↔ o.claims.length = K ∧ Accepts p r o := by
  unfold keepCount
  split
  · simp [*]
  · rename_i h
    constructor
    · intro ok
      have impossible := (accepts_count _ _ _ ok).1
      contradiction
    · exact fun e => False.elim (h e.1)

theorem onlyCount_event (r : Row) (K : Nat) (A : Strategy Output) (p pinv : S → S) :
    FsEvent r (onlyCount K A) p pinv ↔
      (A.run p pinv).1.claims.length = K ∧ FsEvent r A p pinv := by
  unfold FsEvent
  rw [onlyCount_run]
  simp only [keepCount_accepts]
  by_cases h : (A.run p pinv).1.claims.length = K <;> simp [keepCount,h]

private theorem count_slices {α : Type} (ws : List α) (p : α → Bool) (g : α → Nat)
    (b : Frac) (N : Nat)
    (cut : ∀ k, 1 ≤ k → k ≤ N →
      (ws.countP fun x => decide (g x = k) && p x) * b.den ≤ b.num * ws.length) :
    (ws.countP fun x => decide (1 ≤ g x ∧ g x ≤ N) && p x) * b.den ≤
      N * b.num * ws.length := by
  induction N with
  | zero =>
    have h : (fun x => decide (1 ≤ g x ∧ g x ≤ 0) && p x) = (fun _ => false) := by
      funext x
      have no : ¬ (1 ≤ g x ∧ g x ≤ 0) := by omega
      rw [decide_eq_false no, Bool.false_and]
    rw [h]
    simp
  | succ n ih =>
    let a := fun x => decide (1 ≤ g x ∧ g x ≤ n) && p x
    let c := fun x => decide (g x = n+1) && p x
    have le : (ws.countP fun x => decide (1 ≤ g x ∧ g x ≤ n+1) && p x) ≤ ws.countP a + ws.countP c := by
      apply Nat.le_trans (List.countP_mono_left (q := fun w => a w || c w) ?_)
      · rw [← count_index, ← count_index, ← count_index]
        exact Dsig.Prelude.CountingGame.countBad_or_le _ _ _ _
      · intro x _ hx
        simp only [a,c,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hx ⊢
        by_cases l : g x ≤ n
        · exact Or.inl ⟨⟨hx.1.1,l⟩,hx.2⟩
        · exact Or.inr ⟨by omega,hx.2⟩
    apply Nat.le_trans (Nat.mul_le_mul_right _ le)
    rw [Nat.add_mul, Nat.succ_mul, Nat.add_mul]
    exact Nat.add_le_add (ih (fun k hk h => cut k hk (by omega))) (cut _ (by omega) (by omega))

private theorem ratio_le (n d : Nat) (b : Frac) (hd : 0 < d) :
    Frac.ofDiv n d ≤ b ↔ n * b.den ≤ b.num * d := by
  rw [Frac.ofDiv, dite_eq_left hd]
  rfl

/-- With no smaller public limit, `accepts_count` gives `N = 1024`.
The multiplier is explicit and applies only to this adaptive corollary. -/
theorem adaptive_count_bound (r : Row) (A : Strategy Output) (N : Nat) (b : Frac)
    (cap : ∀ p pinv, Accepts p r (A.run p pinv).1 → (A.run p pinv).1.claims.length ≤ N)
    (cut : ∀ k, 1 ≤ k → k ≤ N → permFrac (FsEvent r (onlyCount k A)) ≤ b) :
    permFrac (FsEvent r A) ≤ (N : Frac) * b := by
  classical
  let ws := orderings allStates
  let good := fun σ => decide (FsEvent r A (ofOrdering σ) (ofOrderingInv σ))
  let len := fun σ => (A.run (ofOrdering σ) (ofOrderingInv σ)).1.claims.length
  have hpos : 0 < ws.length := orderings_pos _
  have all : (fun x => decide (1 ≤ len x ∧ len x ≤ N) && good x) = good := by
    funext σ
    by_cases e : FsEvent r A (ofOrdering σ) (ofOrderingInv σ)
    · have h : 1 ≤ len σ ∧ len σ ≤ N := ⟨(accepts_count _ _ _ e.1).1,cap _ _ e.1⟩
      simp [h]
    · simp [good,e]
  have h := count_slices ws good len b N (by
    intro k hk hn
    have eq : (fun σ => decide (FsEvent r (onlyCount k A) (ofOrdering σ) (ofOrderingInv σ))) =
        (fun x => decide (len x = k) && good x) := by
      funext σ
      apply Bool.eq_iff_iff.mpr
      simp only [good,len,Bool.and_eq_true,decide_eq_true_eq,onlyCount_event]
    have a := cut k hk hn
    unfold permFrac at a
    rw [eq] at a
    exact (ratio_le _ _ b hpos).mp a)
  rw [all] at h
  unfold permFrac
  apply (ratio_le _ _ _ hpos).mpr
  change ws.countP good * (1 * b.den) ≤ N * b.num * ws.length
  rw [Nat.one_mul]
  exact h

#assert_std_axioms onlyCount_run onlyCount_within onlyCount_prefix accepts_count
  keepCount_accepts onlyCount_event adaptive_count_bound
end Dsig.Spine.OpeningFs.Query.Schedule
