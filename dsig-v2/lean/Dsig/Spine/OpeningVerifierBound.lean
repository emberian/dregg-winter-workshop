-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Spine.OpeningRoutedBound
import Dsig.Spine.OpeningMerkleBind

/-!
# Fiat–Shamir accounting with the full verification trace

Stage zero is extracted from the original prover log. Later stages use
the complete trace. The replay issues the challenges before running the
Merkle checks, which receive exactly the verifier's coins.
-/
namespace Dsig.Spine.OpeningFs.Query.Schedule
open Dsig.Emit Dsig.Spine.FiatShamir Dsig.Spine.FiatShamir.Lazy
open Dsig.Spine.OpeningIop Dsig.Spine.BinPcsVerify
open Dsig.Spine.OpeningFs.Query.Unrecovered
open Dsig.ConcreteSecurity (Frac)
open Dsig.ConcreteSecurity.BinPcsPlan (Row)
set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable def verifier (r : Row) (pre : Nat) : Continuation :=
  complete r pre (merkleCont r)

noncomputable def traceOracles (r : Row) (pre : Nat) (A : Strategy Output) : Interpretation :=
  fun p pinv => extractOracles r.target.digestBytes r ((finish (verifier r pre) A).run p pinv).2
    (A.run p pinv).1.pf.roots

theorem verifier_within (r : Row) (pre : Nat) (o : Output) :
    (verifier r pre o).Within (verifierCalls r + pre) :=
  complete_within r pre _ (fun out h => merkleCont_within r out h.1 h.2.1 h.2.2.2.1) o

theorem verifier_log (r : Row) (pre : Nat) (A : Strategy Output) (p pinv : S → S)
    (he : eligible r pre (A.run p pinv).1) :
    let o := (A.run p pinv).1
    ((finish (verifier r pre) A).run p pinv).2 =
      (A.run p pinv).2 ++ (calls r o p ++ (merkleCont r o (actual r o p) |>.run p pinv).2) := by
  rw [finish_run]
  simp only [verifier, complete, he, ↓reduceIte, continuation_run r he.1]

theorem verifier_binds (r : Row) (pre : Nat) (A : Strategy Output) (p pinv : S → S)
    (left : ∀ x, pinv (p x) = x) (right : ∀ x, p (pinv x) = x)
    (clean : badAfter r.target.digestBytes p pinv (verifier r pre) A = false)
    (he : eligible r pre (A.run p pinv).1) (acc : Accepts p r (A.run p pinv).1) :
    let o := (A.run p pinv).1
    let c := actual r o p
    BindsTo r o.pf (extracted r A p pinv) (traceOracles r pre A p pinv) (c.rs.take (totalFolds r)) c.qIdx := by
  apply merkle_binds_of_no_bad r he.1 p pinv left right A (verifier r pre) clean acc he.2.1
  intro o c e h
  rw [verifier_log r pre A p pinv he]
  exact List.mem_append_right _ (List.mem_append_right _ h)

/-- With the complete verifier and the exact per-strategy prefix charge,
only reading the round from the past remains protocol-specific. -/
theorem merkle_routed_bound (r : Row) (hr : r.shapeOk = true) (St : StateFn) (err : Nat → Frac)
    (premises : RbrPremises r St err) (Q : Nat) (A : Strategy Output) (ha : A.Within Q)
    (well : ∀ p pinv, Accepts p r (A.run p pinv).1 → WellFormed r (A.run p pinv).1)
    (parse : Route)
    (read : ∀ p pinv : S → S, (∀ x, pinv (p x) = x) → (∀ x, p (pinv x) = x) →
      badAfter r.target.digestBytes p pinv (verifier r (prefixBudget A)) A = false →
      eligible r (prefixBudget A) (A.run p pinv).1 → Accepts p r (A.run p pinv).1 →
      Reads r (prefixBudget A) A (merkleCont r) (traceOracles r (prefixBudget A) A) parse p pinv) :
    permFrac (FsEvent r A) ≤ fsBound r Q err (prefixBudget A) ∧
    permFrac (fun p pinv => FsEvent r A p pinv ∧
      ¬ Recovered r (select r A parse) p pinv A (verifier r (prefixBudget A))) ≤
      exceptionalCost r Q (prefixBudget A) :=
  routed_bound r hr St err premises Q _ A ha (Nat.le_refl _) well (merkleCont r)
    (fun o h => merkleCont_within r o h.1 h.2.1 h.2.2.2.1)
    (traceOracles r (prefixBudget A) A) parse read (verifier_binds r _ A)

#assert_std_axioms verifier_within verifier_log verifier_binds merkle_routed_bound
end Dsig.Spine.OpeningFs.Query.Schedule
