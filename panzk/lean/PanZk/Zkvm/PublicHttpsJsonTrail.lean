-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.PublicHttpsJsonMasks

/-! # Extend a chosen prefix of the scanner run to its checked EOF on the same heap -/

namespace PanZk.Zkvm.SolanaSquared.PublicHttps.Json

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book (Word Comp Asked IsComp recAt)
open PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook
open PanZk.WitnessedCall.Text (streamByte streamBytes)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

variable {cell : Nat} {m : Heap} {sp : SpongeRel} {V : Val} {x y : SRec}


variable {big : SemBook} {r : SRec} {H : Comp} {Q : Asked}

private theorem logged (hb : HasPublicHttps big cell) {calls : List SRec}
    (run : PanZk.Zkvm.SemVmRefine.Runs big m sp x calls)
    (reg : x.region = 28#64) (ok : x.status = 0#64) (neof : x.arg0 ≠ x.arg1) :
    ∃ y ∈ calls, y.region = 28#64 ∧ y.status = 0#64 := by
  refine of_lane hb run (CallOk := fun y => y ∈ calls) (fun _ h => h) reg ok _ ?_
  intro V es v0 v1 vc
  jsonInputs
  jsonLit zero vz 0
  jsonLit one v1' 1
  jsonLit two v2 2
  jsonLit three v3 3
  jsonLit four v4 4
  jsonLit five v5 5
  jsonLit six v6 6
  jsonLit seven v7 7
  mstep eq he
  mstep ne hn
  have live : (V ne.id).getLsbD 0 = true := by
    change V eq.id = maskOf (decide (V 0 = V 1)) at he
    simp [hn, he, v0, v1, neof]
  repeat jsonBeforeSelf
  jsonLit selfW hself ridJsonExtract
  refine bwp_withGuard_bind (by omega) fun _ n' es' _ _ => ?_
  refine (adjacent_bwp (by rw [live]; rfl)).weaken ?_
  intro _ _ _ _ ⟨child, h, cr, cs, _, _, look⟩
  refine SemBWP.pure fun _ _ _ => ⟨child, h, ?_, cs⟩
  rw [cr, look selfW.id (by omega), hself]
  rfl

/-- Run the continuation of a particular invocation, even if some other
derivation of its parent might have used different allocation addresses. -/
theorem completeFrom (hb : HasPublicHttps big cell) (hs : IsComp H Q sp)
    (hd : BookSem big m sp x) (reg : x.region = 28#64) (ok : x.status = 0#64) :
    ∃ f, FromEntry big m sp x f ∧ f.arg0 = f.arg1 ∧
      endAt H Q (recAt m (BitVec.ofNat 64 cell)) f.carry := by
  revert reg ok
  induction hd with
  | mk x calls run children ih =>
    intro reg ok
    by_cases eof : x.arg0 = x.arg1
    · exact ⟨x, .here, eof, eof_of_run hb hs ⟨x,calls,run,children⟩ reg ok eof⟩
    obtain ⟨child, edge, cr, cs⟩ := logged hb run reg ok eof
    obtain ⟨f, tail, last, checked⟩ := ih child edge cr cs
    refine ⟨f, ?_, last, checked⟩
    clear last checked
    induction tail with
    | here => exact .step .here reg ok run children edge cr cs
    | step _ r s exec subs next rr ss prev => exact .step prev r s exec subs next rr ss

theorem StartWitness.around {h : Word × Word × Word × Word × Word × Word} {pos : Nat}
    (start : StartWitness (AtToken m (OnRun big m sp r)) h pos)
    (hb : HasPublicHttps big cell) (hs : IsComp H Q sp) :
    ∃ x f, FromEntry big m sp r x ∧ FromEntry big m sp x f ∧
      f.arg0 = f.arg1 ∧ endAt H Q (recAt m (BitVec.ofNat 64 cell)) f.carry ∧
      header x = h ∧ x.arg0.toNat = pos ∧ pos < x.arg1.toNat ∧
      cur x 1 = 0#64 ∧ cur x 10 = 0#64 ∧ cur x 3 = cur x 6 ∧ cur x 4 = cur x 6 ∧
      PanZk.WitnessedCall.isWs (currentByte m x) = false := by
  obtain ⟨x, ⟨⟨run, pre⟩, ws⟩, reg, ok, head, eq, lt, st, fresh, dep, md⟩ := start
  obtain ⟨f, tail, last, check⟩ := completeFrom hb hs run reg ok
  refine ⟨x, f, pre, tail, last, check, head, eq, lt, st, fresh, dep, md, ws⟩

#assert_std_axioms completeFrom StartWitness.around
#print axioms completeFrom
#print axioms StartWitness.around
end PanZk.Zkvm.SolanaSquared.PublicHttps.Json
