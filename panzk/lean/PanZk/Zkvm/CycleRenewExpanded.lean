-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.CycleRenew
import PanZk.Zkvm.CycleRenewPcs
import PanZk.Zkvm.CycleRenewMask

/-! # One Step with the expanded D12 Base

This registration has one deferred weight polynomial instead of the
remaining ring folds. The two receivers read the same tape, public words,
advice and carried value. The meaning and line degree of the expanded
polynomial must still be established for the actual registered evaluator.
-/
namespace PanZk.Zkvm.CycleRenewExpanded

open CycleRenew CycleVerifiedStep CycleBase CycleSound CycleCounter CycleWork LineFold
open Dsig.Sheetpan (Seg)

set_option autoImplicit false

def recording (header : List UInt64) (eval : (ι → E) → E) : Recording where
  slots := CycleRenewMask.slots
  valueSlot := CycleRenewMask.valueSlot
  eval := eval
  checks s w :=
    CycleRenewLeaf.checks header s w ∧ (∃ dst, CycleRenewLeaf.Expanded.check w dst = true) ∧
    (∀ j < 37, w (8*(1280+j)) = UInt64.ofBitVec (s.getD j 0)) ∧
    (∀ i < 37, ∀ j, 1 ≤ j → j < 5 → w (8*(1280+i)+j) = 0) ∧
    CycleRenewMask.check w = true ∧ CycleRenewPcs.check w = true

variable {A : Type} {u : Setup A} {header : List UInt64} {eval : (ι → E) → E}

private theorem change_slots {r r' : Recording} (l : u.Layout r)
    (short : r'.slots.length ≤ (z u.P.g).val) : u.Layout r' :=
  let d := l.distinct
  ⟨l.geometry, short, ⟨d.base_step, d.base_join, d.base_shared, d.step_join, d.step_shared,
    d.join_shared⟩, l.found, l.width, l.state, l.same, l.copies, l.mul, l.inputs, l.ports,
    l.jstate, l.jinputs, l.jmul, l.jports, l.binary, l.shared, l.gs, l.gj, l.gp⟩

theorem layout (h : Installed u header true) : u.Layout (recording header eval) := by
  apply change_slots h.layout
  refine Nat.le_trans CycleRenewMask.short ?_
  change 180 ≤ 198 - u.P.g.lift
  rw [h.lift]
  decide

theorem stated {pub ctx : List Word} {w : Seg} (len : pub.length = 37)
    (ties : ∀ j < 37, w (8*(1280+j)) = UInt64.ofBitVec ((pub ++ ctx).getD j 0))
    (mask : CycleRenewMask.result w) : CycleRenewMask.statement w = pub := by
  rw [mask.stated]
  apply List.ext_getElem (by simp [len])
  intro j _ hj
  rw [List.getElem_map, List.getElem_range, ties j (by omega)]
  simp [List.getD, List.getElem?_append_left hj, List.getElem?_eq_getElem hj]

/-- All evidence below refers to one segment of one accepted proof.
The 37 mask words agree with the caller, and the PCS checker sees the
value actually absorbed at word 735. -/
theorem renew (h : Installed u header true) (ext : u.Extraction (recording header eval))
    {a : A} {kind : Kind} {count : Counter} {b t : E}
    {pub ctx : List Word} (len : pub.length = 37)
    (ok : u.accepted (recording header eval) a (expected pub ctx) kind count b t)
    (good : ¬ u.bad) (clean : ¬ u.lineBad (recording header eval) b t) :
    kind = .step ∧ value count = 1 ∧ Consumed (pub ++ ctx) ctx (pub ++ zero4) ∧
    (∀ x y, ¬ Relation step ports (pub ++ zero4) x y) ∧
    ∃ w, CycleRenewLeaf.tape (CycleRenewLeaf.absorb header (pub ++ ctx) w) w
        CycleRenewLeaf.calls {} 0 0 ∧
      (w (CycleRenewLeaf.draw 110 0) &&& 1048575) = 0 ∧ CycleRenewLeaf.cleanSlots w ∧
      CycleRenewMask.statement w = pub ∧ CycleRenewMask.result w ∧ CycleRenewPcs.result w ∧
      CycleRenewPcs.accepts w (TransparentRun.extAt (F := Dsig.BinField.bin192)
        (CycleRenewMask.streams w) 0 735) ∧
      CycleRenewLeaf.slot w CycleRenewMask.valueSlot =
        eval ((recording header eval).point u.P.g w) := by
  obtain ⟨s, start, run, _⟩ := u.first_step _ (layout h) ext ok good clean
  unfold Setup.step at run
  rw [h.program, h.stepPorts, h.hashes, CycleLanes.Hashed.relation_nil] at run
  have got : Consumed s ctx (pub ++ zero4) := consume run
  have same := got.recover
  rw [← len, List.take_left] at same
  subst s
  obtain ⟨w, ⟨⟨tape, grindCheck, hz, lanes⟩, rows, ties, _, mask, pcs⟩, held⟩ := start
  have m := CycleRenewMask.sound w (CycleRenewMask.checked w mask)
  have p := CycleRenewPcs.sound w (CycleRenewPcs.checked w pcs)
  obtain ⟨dst, rows⟩ := rows
  have ring := CycleRenewLeaf.Expanded.ring (CycleRenewLeaf.readLanes w lanes)
    (CycleRenewLeaf.Expanded.checked w dst rows)
  exact ⟨ok.1, by rw [ok.2.1]; exact one_value, got, no_replay got, w, tape, grindCheck, hz,
    stated len ties m, m, p, CycleRenewPcs.received w p hz ring, held⟩

set_option exponentiation.threshold 321 in
theorem line_count (h : Installed u header true) (degree : Bounded 79 eval) :
    failures A u.step u.join (leafDigest keccakP12) (stepDigest keccakP12) (joinDigest keccakP12)
      (u.keys (recording header eval)) u.play .step one 2 Dsig.BinField.BinExt320.elems * 2^320 ≤
      164 * (2^320)^2 :=
  u.line_count _ (layout h) degree

#assert_std_axioms layout stated renew line_count

end PanZk.Zkvm.CycleRenewExpanded
