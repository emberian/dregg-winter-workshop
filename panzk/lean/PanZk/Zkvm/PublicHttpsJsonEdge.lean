-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.PublicHttpsJsonTrace

/-! # The one recursive call of a JSON lane

The number of records in a successful trace is bounded by the number
of call and static read instructions in its source. This makes separate
postconditions on a given execution refer to the very same child.
-/

namespace PanZk.Zkvm.SolanaSquared.PublicHttps.Json

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book (Word)
open PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook
open Dsig.BinField (BinExt320)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

private def hasRecord : SOp → Bool
  | .call .. | .callRow0 .. | .look .. | .peek .. => true
  | _ => false

private def countLog (p : ESt × List BinExt320) := (p.1.log.filterMap callRec).length

private theorem nextLog (op : SOp) (p : ESt × List BinExt320) :
    countLog (estepX p op) ≤ countLog p + (if hasRecord op then 1 else 0) := by
  obtain ⟨es, ext⟩ := p
  cases op <;> first | exact Nat.le_refl _ | skip
  all_goals
    simp only [countLog, hasRecord, estepX, estep, trapOp, readOp, allocOp, hashReadOp, hashOp,
      callOp, lookOp, peekOp, treadOp, twistRdOp, hashAlOp, twistWrOp, blockOp, ESt.ask, ESt.push,
      ESt.pushAll]
    try split
    all_goals simp [List.filterMap_append, List.filterMap_cons, callRec]

private theorem logBound (ops : List SOp) (p : ESt × List BinExt320) :
    countLog (ops.foldl estepX p) ≤ countLog p + ops.countP hasRecord := by
  induction ops generalizing p with
  | nil => exact Nat.le_refl _
  | cons op ops ih =>
    rw [List.foldl_cons, List.countP_cons]
    have h := nextLog op p
    specialize ih (estepX p op)
    cases a : hasRecord op <;> simp [a] at h ⊢ <;> omega

private theorem boundSrc (src : SemSrc) (x : SRec) (rs : List Reply) :
    ((evalSrc src x.arg0 x.arg1 x.fuelIn x.carry rs).log.filterMap callRec).length ≤
        src.ops.countP hasRecord := by
  have h := logBound src.ops (einit src x.arg0 x.arg1 x.fuelIn x.carry rs, [])
  change _ ≤ 0 + _ at h
  rw [Nat.zero_add] at h
  exact h

theorem scanner_count (cell : Nat) : (scanner cell).ops.countP hasRecord = 1 := by rfl

variable {big : SemBook} {cell : Nat} {mem : Heap} {sp : SpongeRel}
  {x y r : SRec} {calls : List SRec}

theorem singleton_calls (hb : HasPublicHttps big cell)
    (run : PanZk.Zkvm.SemVmRefine.Runs big mem sp x calls)
    (reg : x.region = 28#64) (edge : y ∈ calls) : calls = [y] := by
  obtain ⟨src, hm, hi, _, rs, _, _, _, eq, _⟩ := run
  have sel : src = scanner cell := hb.onlyJsonExtract src hm (by
    rw [← BitVec.toNat_ofNat (w := 64), hi, reg]; rfl)
  have h := boundSrc src x rs
  rw [eq, sel, scanner_count] at h
  cases calls with
  | nil => contradiction
  | cons z zs =>
    have nil : zs = [] := by simpa using h
    subst zs
    rw [List.mem_singleton] at edge
    rw [edge]

structure Edge (big : SemBook) (mem : Heap) (sp : SpongeRel) (x y : SRec) : Prop where
  reg : x.region = 28#64
  ok : x.status = 0#64
  run : PanZk.Zkvm.SemVmRefine.Runs big mem sp x [y]
  child : BookSem big mem sp y
  childReg : y.region = 28#64
  childOk : y.status = 0#64

theorem Edge.parent (e : Edge big mem sp x y) : BookSem big mem sp x := by
  refine ⟨x, [y], e.run, ?_⟩
  intro c h
  rw [List.mem_singleton] at h
  exact h.symm ▸ e.child

theorem Edge.wp (hb : HasPublicHttps big cell) (e : Edge big mem sp x y) (goal : Prop)
    (step : ∀ V es, V 0 = x.arg0 → V 1 = x.arg1 →
      (∀ i < 22, V (2+i) = x.carry.getD i 0#64) →
      SemBWP mem sp (fun c => c = y) V ⟨24⟩ true 25 es (jsonExtractProg cell)
        (fun _ _ _ => goal)) : goal :=
  of_lane hb e.run (CallOk := fun c => c = y) (fun _ h => List.mem_singleton.mp h)
    e.reg e.ok goal step

theorem FromEntry.transport (hb : HasPublicHttps big cell)
    (trace : FromEntry big mem sp r x) (P : SRec → Prop) (base : P r)
    (step : ∀ a b, Edge big mem sp a b → P a → P b) : P x := by
  induction trace with
  | here => exact base
  | step _ reg ok run children edge cr cs ih =>
    have child := children _ edge
    rw [singleton_calls hb run reg edge] at run
    exact step _ _ ⟨reg, ok, run, child, cr, cs⟩ ih

#assert_std_axioms scanner_count singleton_calls Edge.wp FromEntry.transport
#print axioms singleton_calls
#print axioms FromEntry.transport

end PanZk.Zkvm.SolanaSquared.PublicHttps.Json
