-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Spine.OpeningParseProof
import Dsig.Spine.OpeningClaimCount

/-!
# The duplex reduction for decoded openings

The first theorem uses the public number of claims to read the statement
suffix. The prefix can vary with the strategy. The continuation, the
decoder of past inputs, and both budgets are internal to the proof.

For an adaptive number of claims, count the disjoint output events. This
gives a separate, weaker bound with an explicit multiplier.
-/
namespace Dsig.Spine.OpeningFs.Query
open Dsig.Emit Dsig.Spine.FiatShamir Dsig.Spine.FiatShamir.Lazy
open Dsig.Spine.OpeningIop Dsig.Spine.BinPcsVerify
open Dsig.ConcreteSecurity (Frac)
open Dsig.ConcreteSecurity.BinPcsPlan (Row)
open Schedule Unrecovered
set_option autoImplicit false
set_option maxHeartbeats 600000

/-- The public allowance pays the exceptional fraction together with
the round losses. The second conclusion isolates exactly the unmatched
event from `fs_unrecovered_bound` for this route and continuation. -/
theorem fs_bound_fixed_K (r : Row) (hr : r.shapeOk = true) (St : StateFn) (err : Nat → Frac)
    (premises : RbrPremises r St err) (Q K : Nat) (A : Strategy Output) (ha : A.Within Q)
    (fixed : ∀ p pinv, Accepts p r (A.run p pinv).1 → (A.run p pinv).1.claims.length = K)
    (wire : ∀ p pinv, Accepts p r (A.run p pinv).1 →
      ∃ bs, decodeProof r.target.digestBytes bs = some (A.run p pinv).1.pf) :
    permFrac (FsEvent r A) ≤ fsBound r Q err (prefixBudget A) ∧
    permFrac (fun p pinv => FsEvent r A p pinv ∧
      ¬ Recovered r (select r A (parseK r K)) p pinv A (verifier r (prefixBudget A))) ≤
      exceptionalCost r Q (prefixBudget A) := by
  apply merkle_routed_bound r hr St err premises Q A ha _ (parseK r K)
  · intro p pinv left right clean he acc
    obtain ⟨_,bs⟩ := wire p pinv acc
    exact parseK_eq_label r hr _ K A p pinv left right clean he acc (fixed _ _ acc)
      (decodeProof_nonce_lt bs)
  · intro p pinv acc
    obtain ⟨_,bs⟩ := wire p pinv acc
    exact decoded _ _ bs

/-- The count may be chosen after the last query. Every verifier-accepted
count lies in [1,1024]. This union bound changes no deployed parameter. -/
theorem fs_bound_adaptive_count (r : Row) (hr : r.shapeOk = true) (St : StateFn)
    (err : Nat → Frac) (premises : RbrPremises r St err)
    (Q : Nat) (A : Strategy Output) (ha : A.Within Q)
    (wire : ∀ p pinv, Accepts p r (A.run p pinv).1 →
      ∃ bs, decodeProof r.target.digestBytes bs = some (A.run p pinv).1.pf) :
    permFrac (FsEvent r A) ≤ (1024 : Frac) * fsBound r Q err (prefixBudget A) := by
  apply adaptive_count_bound r A 1024 _ (fun p pinv acc => (accepts_count _ _ _ acc).2)
  intro k _ _
  have same (p pinv : S → S) (ok : Accepts p r ((onlyCount k A).run p pinv).1) :
      (A.run p pinv).1.claims.length = k ∧ ((onlyCount k A).run p pinv).1 = (A.run p pinv).1 := by
    rw [onlyCount_run] at ok ⊢
    have h := (keepCount_accepts r k _ p).mp ok
    exact ⟨h.1,ite_eq_left h.1⟩
  have cost := fs_bound_fixed_K r hr St err premises Q k (onlyCount k A) (onlyCount_within k Q A ha)
    (fun p pinv ok => by rw [(same p pinv ok).2]; exact (same p pinv ok).1)
    (fun p pinv ok => by
      have eq := (same p pinv ok).2
      rw [eq] at ok ⊢
      exact wire _ _ ok)
  rw [← onlyCount_prefix k A]
  exact cost.1

/-- A zero-query prover fixes its output before any verifier call. It
needs no separate public-count or replay hypothesis. -/
theorem fs_bound_done (r : Row) (hr : r.shapeOk = true) (St : StateFn) (err : Nat → Frac)
    (premises : RbrPremises r St err) (o : Output) (bs : Bytes)
    (wire : decodeProof r.target.digestBytes bs = some o.pf) :
    permFrac (FsEvent r (.done o)) ≤ fsBound r 0 err (prefixBlocks o.pre) := by
  have h := (fs_bound_fixed_K r hr St err premises 0 o.claims.length (.done o) (by trivial)
    (fun _ _ _ => rfl) (fun _ _ _ => ⟨bs,wire⟩)).1
  rw [prefixBudget_done] at h
  exact h

/-- Pointwise recovery uses no state function. In particular a matching
replay exists outside the exceptional calls even for true statements. -/
theorem replay_of_decoded (r : Row) (hr : r.shapeOk = true) (A : Strategy Output)
    (p pinv : S → S) (left : ∀ x, pinv (p x) = x) (right : ∀ x, p (pinv x) = x)
    (pre : Nat) (prefix_le : prefixBlocks (A.run p pinv).1.pre ≤ pre)
    (clean : badAfter r.target.digestBytes p pinv (verifier r pre) A = false)
    (acc : Accepts p r (A.run p pinv).1)
    (bs : Bytes) (wire : decodeProof r.target.digestBytes bs = some (A.run p pinv).1.pf) :
    Recovered r (select r A (parseK r (A.run p pinv).1.claims.length))
      p pinv A (verifier r pre) := by
  have he := eligible_of_accepts r hr _ p acc (decoded _ _ wire) pre prefix_le
  exact recover_clean r hr pre A (merkleCont r) (traceOracles r pre A) _ p pinv
    left right he clean
    (parseK_eq_label r hr pre _ A p pinv left right clean he acc rfl (decodeProof_nonce_lt wire))
    (verifier_binds r pre A p pinv left right clean he acc)

/-- Price the unmatched event alone for an arbitrary strategy, including
strategies that mix decoded and other outputs. Each decoded acceptance
is tested against the reader for its own count. Only the exceptional
calls are charged here. Pricing the state transitions for all counts
separately still needs the union in `fs_bound_adaptive_count`. -/
theorem decoded_unmatched_bound (r : Row) (hr : r.shapeOk = true)
    (Q : Nat) (A : Strategy Output) (ha : A.Within Q) :
    permFrac (fun p pinv =>
      let o := (A.run p pinv).1
      Accepts p r o ∧ (∃ bs, decodeProof r.target.digestBytes bs = some o.pf) ∧
      ¬ Recovered r (select r A (parseK r o.claims.length)) p pinv A
        (verifier r (prefixBudget A))) ≤ exceptionalCost r Q (prefixBudget A) := by
  have hdb : r.target.digestBytes ≤ 48 := by cases r.target <;> decide
  apply Frac.le_trans _ (permFrac_badAfter _ Q _ hdb _ A ha (verifier_within r (prefixBudget A)))
  have ratio (n m d : Nat) (hd : 0 < d) (le : n ≤ m) :
      Frac.ofDiv n d ≤ Frac.ofDiv m d := by
    rw [Frac.ofDiv, Frac.ofDiv, dite_eq_left hd, dite_eq_left hd]
    exact Nat.mul_le_mul_right d le
  apply ratio _ _ _ (orderings_pos allStates)
  apply List.countP_mono_left
  intro σ hσ miss
  have yes (P : Prop) : (@decide P (Classical.propDecidable P) = true) = P :=
    @decide_eq_true_eq P (Classical.propDecidable P)
  rw [yes] at miss ⊢
  obtain ⟨acc,⟨bs,wire⟩,absent⟩ := miss
  have hp := (prefixBudget_le_iff A _).mp (Nat.le_refl _) σ hσ
  cases h : badAfter r.target.digestBytes (ofOrdering σ) (ofOrderingInv σ)
      (verifier r (prefixBudget A)) A with
  | true => rfl
  | false =>
    exact False.elim (absent (replay_of_decoded r hr A _ _ (world_left hσ) (world_right hσ)
      _ hp h acc bs wire))

#assert_std_axioms fs_bound_fixed_K fs_bound_adaptive_count fs_bound_done
  replay_of_decoded decoded_unmatched_bound
end Dsig.Spine.OpeningFs.Query
