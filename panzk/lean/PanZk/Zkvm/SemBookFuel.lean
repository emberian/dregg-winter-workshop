-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SemBookLookFree

/-! A positive-cost book never returns extra fuel. A successful region
without static reads has strictly more input fuel than each of its children. -/

namespace PanZk.Zkvm.SemBookFuel

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP

set_option autoImplicit false

private theorem estepX_status_ne_zero {es : ESt} {xs : List Dsig.BinField.BinExt320} {op : SOp}
    (h : es.status ≠ 0#64) : (estepX (es, xs) op).1.status ≠ 0#64 := by
  have hr : ∀ x, es.runs x = false := fun x => by simp [ESt.runs, h]
  cases op <;> simp [estepX, estep, hr, trapOp, readOp, hashReadOp, allocOp, hashOp, hashAlOp,
    callOp, lookOp, peekOp, treadOp, blockOp, twistRdOp, twistWrOp, ESt.push, ESt.pushAll, ESt.ask, h]

private theorem foldl_estepX_status_ne_zero :
    ∀ (os : List SOp) (p : ESt × List Dsig.BinField.BinExt320),
      p.1.status ≠ 0#64 → (os.foldl estepX p).1.status ≠ 0#64
  | [], _, h => h
  | _o :: os, _p, h => foldl_estepX_status_ne_zero os _ (estepX_status_ne_zero h)

private theorem estepX_log_prefix (p : ESt × List Dsig.BinField.BinExt320) (op : SOp) :
    ∃ ext, (estepX p op).1.log = p.1.log ++ ext := by
  cases op <;> simp only [estepX, estep, trapOp, readOp, hashReadOp, allocOp, hashOp, hashAlOp,
    callOp, lookOp, peekOp, treadOp, blockOp, twistRdOp, twistWrOp, ESt.push, ESt.pushAll, ESt.ask]
  all_goals first
    | exact ⟨[], (List.append_nil _).symm⟩
    | exact ⟨_, rfl⟩
    | exact ⟨_, List.append_assoc _ _ _⟩
    | exact ⟨_, (List.append_assoc _ _ _).symm⟩
    | (split <;> first
        | exact ⟨[], (List.append_nil _).symm⟩
        | exact ⟨_, rfl⟩
        | exact ⟨_, List.append_assoc _ _ _⟩
        | exact ⟨_, (List.append_assoc _ _ _).symm⟩)

private theorem estepX_noncall_fuel (p : ESt × List Dsig.BinField.BinExt320) (op : SOp)
    (hnc : match op with | .call .. | .callRow0 .. => False | _ => True) :
    (estepX p op).1.fuel = p.1.fuel := by
  cases op
  case call => exact False.elim hnc
  case callRow0 => exact False.elim hnc
  all_goals
    simp only [estepX, estep, trapOp, readOp, hashReadOp, allocOp, hashOp, hashAlOp,
      lookOp, peekOp, treadOp, blockOp, twistRdOp, twistWrOp, ESt.push, ESt.pushAll, ESt.ask]
    try (first | rfl | (split <;> rfl))

private theorem estepX_noncall_log_noLook (p : ESt × List Dsig.BinField.BinExt320) (op : SOp)
    (hnc : match op with | .call .. | .callRow0 .. => False | _ => True)
    (hnl : SemBookLookFree.sopNoLook op = true) :
    ∃ ext, (estepX p op).1.log = p.1.log ++ ext ∧ ext.filterMap callRec = [] := by
  cases op
  case call => exact False.elim hnc
  case callRow0 => exact False.elim hnc
  case look => simp [SemBookLookFree.sopNoLook] at hnl
  case peek => simp [SemBookLookFree.sopNoLook] at hnl
  all_goals
    simp only [estepX, estep, trapOp, readOp, hashReadOp, allocOp, hashOp, hashAlOp,
      treadOp, blockOp, twistRdOp, twistWrOp, ESt.push, ESt.pushAll, ESt.ask]
    first
      | exact ⟨[], (List.append_nil _).symm, rfl⟩
      | exact ⟨_, rfl, rfl⟩
      | (refine ⟨_, List.append_assoc _ _ _, ?_⟩; rfl)
      | (split <;> first
          | exact ⟨[], (List.append_nil _).symm, rfl⟩
          | exact ⟨_, rfl, rfl⟩
          | (refine ⟨_, List.append_assoc _ _ _, ?_⟩; rfl))

private theorem foldl_estepX_log_prefix :
    ∀ (os : List SOp) (p : ESt × List Dsig.BinField.BinExt320),
      ∃ ext, (os.foldl estepX p).1.log = p.1.log ++ ext
  | [], _ => ⟨[], (List.append_nil _).symm⟩
  | o :: os, p => by
    obtain ⟨e1, h1⟩ := estepX_log_prefix p o
    obtain ⟨e2, h2⟩ := foldl_estepX_log_prefix os (estepX p o)
    exact ⟨e1 ++ e2, by rw [List.foldl_cons, h2, h1, List.append_assoc]⟩

private theorem foldl_estepX_log_sub :
    ∀ (os : List SOp) (p : ESt × List Dsig.BinField.BinExt320) (q : Query × Reply),
      q ∈ p.1.log → q ∈ (os.foldl estepX p).1.log
  | [], _, _, h => h
  | o :: os, p, q, h => by
    refine foldl_estepX_log_sub os _ q ?_
    obtain ⟨ext, hext⟩ := estepX_log_prefix p o
    rw [hext]; exact List.mem_append_left _ h

private theorem foldl_estepX_fuel_le :
    ∀ (os : List SOp) (p : ESt × List Dsig.BinField.BinExt320) (bound : Nat),
      p.1.fuel.toNat ≤ bound →
      (∀ c ∈ (os.foldl estepX p).1.log.filterMap callRec, c.fuelOut.toNat ≤ c.fuelIn.toNat) →
      (os.foldl estepX p).1.fuel.toNat ≤ bound
  | [], _, _, hle, _ => hle
  | o :: os, p, bound, hle, hsub => by
    obtain ⟨ext1, hext1⟩ := estepX_log_prefix p o
    have hstep_sub : ∀ c ∈ ext1.filterMap callRec, c.fuelOut.toNat ≤ c.fuelIn.toNat := by
      intro c hc
      obtain ⟨q, hq, hcr⟩ := List.mem_filterMap.1 hc
      refine hsub c (List.mem_filterMap.2 ⟨q, foldl_estepX_log_sub os _ q (by rw [hext1]; exact List.mem_append_right _ hq), hcr⟩)
    have hstep_fuel : (estepX p o).1.fuel.toNat ≤ bound := by
      cases h : o with
      | call c k a0 a1 cs adj =>
        rw [h] at hext1
        by_cases hr : p.1.runs (p.1.v c) = true
        · have heq : (estepX p (.call c k a0 a1 cs adj)).1 =
              ({ p.1.ask (.call (p.1.v k) (p.1.v a0) (p.1.v a1) p.1.fuel (cs.map p.1.v)) with
                fuel := p.1.reply.getD 1 0#64, status := p.1.reply.getD 2 0#64 } : ESt).push (p.1.reply.getD 0 0#64) := by
            simp [estepX, estep, callOp, hr]
          have hexteq : ext1 = [(.call (p.1.v k) (p.1.v a0) (p.1.v a1) p.1.fuel (cs.map p.1.v), p.1.reply)] := by
            have := hext1; rw [heq] at this; simp [ESt.push, ESt.pushAll, ESt.ask] at this; exact this.symm
          let rec1 : SRec := ⟨p.1.v k, p.1.v a0, p.1.v a1, p.1.fuel,
            p.1.reply.getD 0 0#64, p.1.reply.getD 1 0#64, p.1.reply.getD 2 0#64, cs.map p.1.v⟩
          have hfo := hstep_sub rec1 (by rw [hexteq]; simp [callRec, rec1])
          rw [heq]; exact Nat.le_trans hfo hle
        · have hrf : p.1.runs (p.1.v c) = false := Bool.eq_false_iff.2 hr
          have heq : (estepX p (.call c k a0 a1 cs adj)).1 = p.1.push 0#64 := by simp [estepX, estep, callOp, hrf]
          rw [heq]; exact hle
      | callRow0 c src a0 a1 cs =>
        rw [h] at hext1
        by_cases hr : p.1.runs (p.1.v c) = true
        · have heq : (estepX p (.callRow0 c src a0 a1 cs)).1 =
              ({ p.1.ask (.call (BitVec.ofNat 64 src) (p.1.v a0) (p.1.v a1) p.1.fuel (cs.map p.1.v)) with
                fuel := p.1.reply.getD 1 0#64, status := p.1.reply.getD 2 0#64 } : ESt).push (p.1.reply.getD 0 0#64) := by
            simp [estepX, estep, callOp, hr]
          have hexteq : ext1 = [(.call (BitVec.ofNat 64 src) (p.1.v a0) (p.1.v a1) p.1.fuel (cs.map p.1.v), p.1.reply)] := by
            have := hext1; rw [heq] at this; simp [ESt.push, ESt.pushAll, ESt.ask] at this; exact this.symm
          let rec1 : SRec := ⟨BitVec.ofNat 64 src, p.1.v a0, p.1.v a1, p.1.fuel,
            p.1.reply.getD 0 0#64, p.1.reply.getD 1 0#64, p.1.reply.getD 2 0#64, cs.map p.1.v⟩
          have hfo := hstep_sub rec1 (by rw [hexteq]; simp [callRec, rec1])
          rw [heq]; exact Nat.le_trans hfo hle
        · have hrf : p.1.runs (p.1.v c) = false := Bool.eq_false_iff.2 hr
          have heq : (estepX p (.callRow0 c src a0 a1 cs)).1 = p.1.push 0#64 := by simp [estepX, estep, callOp, hrf]
          rw [heq]; exact hle
      | _ =>
        have hf := estepX_noncall_fuel p o (by rw [h]; trivial)
        rw [h] at hf; rw [hf]; exact hle
    exact foldl_estepX_fuel_le os (estepX p o) bound hstep_fuel hsub

private theorem foldl_estepX_subcall_fuel :
    ∀ (os : List SOp) (p : ESt × List Dsig.BinField.BinExt320) (bound : Nat),
      os.all SemBookLookFree.sopNoLook = true →
      p.1.fuel.toNat ≤ bound →
      (∀ c ∈ (os.foldl estepX p).1.log.filterMap callRec, c.fuelOut.toNat ≤ c.fuelIn.toNat) →
      ∀ c ∈ ((os.foldl estepX p).1.log.drop p.1.log.length).filterMap callRec, c.fuelIn.toNat ≤ bound
  | [], _, _, _, _, _ => by simp
  | o :: os, p, bound, hnl, hle, hsub => by
    rw [List.all_cons, Bool.and_eq_true] at hnl
    obtain ⟨ext1, hext1⟩ := estepX_log_prefix p o
    have hstep_sub : ∀ c ∈ ext1.filterMap callRec, c.fuelOut.toNat ≤ c.fuelIn.toNat := by
      intro c hc
      obtain ⟨q, hq, hcr⟩ := List.mem_filterMap.1 hc
      refine hsub c (List.mem_filterMap.2 ⟨q, foldl_estepX_log_sub os _ q (by rw [hext1]; exact List.mem_append_right _ hq), hcr⟩)
    have hstep_fuel : (estepX p o).1.fuel.toNat ≤ bound ∧ ∀ c ∈ ext1.filterMap callRec, c.fuelIn.toNat ≤ bound := by
      cases h : o with
      | call c k a0 a1 cs adj =>
        rw [h] at hext1
        by_cases hr : p.1.runs (p.1.v c) = true
        · have heq : (estepX p (.call c k a0 a1 cs adj)).1 =
              ({ p.1.ask (.call (p.1.v k) (p.1.v a0) (p.1.v a1) p.1.fuel (cs.map p.1.v)) with
                fuel := p.1.reply.getD 1 0#64, status := p.1.reply.getD 2 0#64 } : ESt).push (p.1.reply.getD 0 0#64) := by
            simp [estepX, estep, callOp, hr]
          have hexteq : ext1 = [(.call (p.1.v k) (p.1.v a0) (p.1.v a1) p.1.fuel (cs.map p.1.v), p.1.reply)] := by
            have := hext1; rw [heq] at this; simp [ESt.push, ESt.pushAll, ESt.ask] at this; exact this.symm
          let rec1 : SRec := ⟨p.1.v k, p.1.v a0, p.1.v a1, p.1.fuel,
            p.1.reply.getD 0 0#64, p.1.reply.getD 1 0#64, p.1.reply.getD 2 0#64, cs.map p.1.v⟩
          have hfo := hstep_sub rec1 (by rw [hexteq]; simp [callRec, rec1])
          refine ⟨by rw [heq]; exact Nat.le_trans hfo hle, fun x hx => ?_⟩
          rw [hexteq] at hx; simp only [List.filterMap_cons, List.filterMap_nil, callRec, List.mem_singleton] at hx
          subst hx; exact hle
        · have hrf : p.1.runs (p.1.v c) = false := Bool.eq_false_iff.2 hr
          have heq : (estepX p (.call c k a0 a1 cs adj)).1 = p.1.push 0#64 := by simp [estepX, estep, callOp, hrf]
          have hexteq : ext1 = [] := by have := hext1; rw [heq] at this; simp [ESt.push, ESt.pushAll] at this; exact this
          exact ⟨by rw [heq]; exact hle, by rw [hexteq]; simp⟩
      | callRow0 c src a0 a1 cs =>
        rw [h] at hext1
        by_cases hr : p.1.runs (p.1.v c) = true
        · have heq : (estepX p (.callRow0 c src a0 a1 cs)).1 =
              ({ p.1.ask (.call (BitVec.ofNat 64 src) (p.1.v a0) (p.1.v a1) p.1.fuel (cs.map p.1.v)) with
                fuel := p.1.reply.getD 1 0#64, status := p.1.reply.getD 2 0#64 } : ESt).push (p.1.reply.getD 0 0#64) := by
            simp [estepX, estep, callOp, hr]
          have hexteq : ext1 = [(.call (BitVec.ofNat 64 src) (p.1.v a0) (p.1.v a1) p.1.fuel (cs.map p.1.v), p.1.reply)] := by
            have := hext1; rw [heq] at this; simp [ESt.push, ESt.pushAll, ESt.ask] at this; exact this.symm
          let rec1 : SRec := ⟨BitVec.ofNat 64 src, p.1.v a0, p.1.v a1, p.1.fuel,
            p.1.reply.getD 0 0#64, p.1.reply.getD 1 0#64, p.1.reply.getD 2 0#64, cs.map p.1.v⟩
          have hfo := hstep_sub rec1 (by rw [hexteq]; simp [callRec, rec1])
          refine ⟨by rw [heq]; exact Nat.le_trans hfo hle, fun x hx => ?_⟩
          rw [hexteq] at hx; simp only [List.filterMap_cons, List.filterMap_nil, callRec, List.mem_singleton] at hx
          subst hx; exact hle
        · have hrf : p.1.runs (p.1.v c) = false := Bool.eq_false_iff.2 hr
          have heq : (estepX p (.callRow0 c src a0 a1 cs)).1 = p.1.push 0#64 := by simp [estepX, estep, callOp, hrf]
          have hexteq : ext1 = [] := by have := hext1; rw [heq] at this; simp [ESt.push, ESt.pushAll] at this; exact this
          exact ⟨by rw [heq]; exact hle, by rw [hexteq]; simp⟩
      | _ =>
        have hf := estepX_noncall_fuel p o (by rw [h]; trivial)
        obtain ⟨ext', hext', hfil⟩ := estepX_noncall_log_noLook p o (by rw [h]; trivial) hnl.1
        rw [h] at hf
        have hEq : ext1 = ext' := List.append_cancel_left (hext1.symm.trans hext')
        exact ⟨by rw [hf]; exact hle, by rw [hEq, hfil]; intro _ hm; cases hm⟩
    have ih := foldl_estepX_subcall_fuel os (estepX p o) bound hnl.2 hstep_fuel.1 hsub
    intro c hc
    obtain ⟨ext2, hext2⟩ := foldl_estepX_log_prefix os (estepX p o)
    have hdrop : (os.foldl estepX (estepX p o)).1.log.drop p.1.log.length = ext1 ++ ext2 := by
      rw [hext2, hext1, List.append_assoc, List.drop_left]
    rw [List.foldl_cons, hdrop, List.filterMap_append, List.mem_append] at hc
    rcases hc with h1 | h2
    · exact hstep_fuel.2 c h1
    · refine ih c ?_
      rwa [hext2, List.drop_left]

theorem bookSem_fuel_le {b : SemBook} (hcost : ∀ s ∈ b.srcs, 1 ≤ s.cost ∧ s.cost < 2 ^ 64)
    {mem : Heap} {sponge : SpongeRel} {r : SRec} (hder : BookSem b mem sponge r) :
    r.fuelOut.toNat ≤ r.fuelIn.toNat := by
  induction hder with
  | mk r calls hrun _ ih =>
    obtain ⟨src, hsrc, _, _, rs, _, hfo, _, hclog, _⟩ := hrun
    obtain ⟨hc1, hc64⟩ := hcost src hsrc
    by_cases hlt : r.fuelIn.toNat < src.cost
    · have hfoEq : r.fuelOut = r.fuelIn := by rw [← hfo]; simp [evalSrc, hlt]
      rw [hfoEq]; exact Nat.le_refl _
    · have hinitF : (einit src r.arg0 r.arg1 r.fuelIn r.carry rs).fuel.toNat = r.fuelIn.toNat - src.cost := by
        simp only [einit, BitVec.toNat_sub, BitVec.toNat_ofNat]
        have := r.fuelIn.isLt
        rw [Nat.mod_eq_of_lt hc64]
        omega
      have hsub : ∀ c ∈ (src.ops.foldl estepX (einit src r.arg0 r.arg1 r.fuelIn r.carry rs, [])).1.log.filterMap callRec,
          c.fuelOut.toNat ≤ c.fuelIn.toNat := fun c hc => ih c (hclog ▸ hc)
      have hff := foldl_estepX_fuel_le src.ops (einit src r.arg0 r.arg1 r.fuelIn r.carry rs, [])
        (r.fuelIn.toNat - src.cost) (Nat.le_of_eq hinitF) hsub
      have hfoEq : r.fuelOut = (src.ops.foldl estepX (einit src r.arg0 r.arg1 r.fuelIn r.carry rs, [])).1.fuel := by
        rw [← hfo]; simp [evalSrc, hlt]
      rw [hfoEq]
      omega

theorem runs_subcall_fuel_lt {src : SemSrc} (hcost : 1 ≤ src.cost ∧ src.cost < 2 ^ 64)
    (hnl : src.ops.all SemBookLookFree.sopNoLook = true)
    {a0 a1 fi : BitVec 64} {cs : List (BitVec 64)} {rs : List Reply}
    (hsub : ∀ c ∈ (evalSrc src a0 a1 fi cs rs).log.filterMap callRec, c.fuelOut.toNat ≤ c.fuelIn.toNat)
    (hok : (evalSrc src a0 a1 fi cs rs).status = 0#64) :
    ∀ c ∈ (evalSrc src a0 a1 fi cs rs).log.filterMap callRec, c.fuelIn.toNat < fi.toNat := by
  obtain ⟨hc1, hc64⟩ := hcost
  have hge : ¬ fi.toNat < src.cost := fun hlt =>
    foldl_estepX_status_ne_zero src.ops _ (by simp [einit, hlt]) hok
  have hinitF : (einit src a0 a1 fi cs rs).fuel.toNat = fi.toNat - src.cost := by
    simp only [einit, BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := fi.isLt
    rw [Nat.mod_eq_of_lt hc64]
    omega
  have hff := foldl_estepX_subcall_fuel src.ops (einit src a0 a1 fi cs rs, [])
    (fi.toNat - src.cost) hnl (Nat.le_of_eq hinitF) hsub
  intro c hc
  have hc' : c ∈ ((src.ops.foldl estepX (einit src a0 a1 fi cs rs, [])).1.log.drop
      (einit src a0 a1 fi cs rs).log.length).filterMap callRec := by
    simpa [evalSrc, einit] using hc
  have := hff c hc'
  omega

#assert_std_axioms bookSem_fuel_le runs_subcall_fuel_lt

end PanZk.Zkvm.SemBookFuel
