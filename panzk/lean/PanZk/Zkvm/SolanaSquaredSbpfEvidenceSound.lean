-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceRegions
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceLift
import Dsig.Tactics.StdAxioms

/-!
# Whole-book soundness of `sbpfEvidenceBook`

Composes:
1. Fuel monotonicity (`bookSem_fuel_le`, `runs_subcall_fuel_lt`): every region of
   `sbpfEvidenceBook` has `cost ≥ 1`, so every subcall strictly decreases fuel.
2. `outerContract_of_bookSem`: single structural induction on `BookSem sbpfEvidenceBook`,
   discharging regions 0, 24..29 via `touches_bwp`, `project_bwp`, `runOne_bwp`, `entry_bwp`,
   and `opTabBoth_sound`.
3. `sbpfEvidenceBook_sound`: lifts every run's relocated region-0 call through
   `repeatedSparse_to_sparseCallBook` to an actual `BookSem SbpfSparse.sparseCallBook` derivation
   over `shifted mem run.base` with `< 2 ^ 31` fuel, returning `EntryOk` with `SparseLifted`.
-/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SbpfChiplets (opTable ctlOf)
open PanZk.Zkvm.SbpfSparse (sparseCallBook)
open PanZk.Zkvm.SbpfChipletSound (opTable_row)
open PanZk.Zkvm.FpPcsLink (shifted even_xor)

set_option autoImplicit false

/-! ## Fuel monotonicity for any book with positive costs -/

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
    {a0 a1 fi : Word} {cs : List Word} {rs : List Reply}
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

private theorem outerSrcs_noLook : ∀ s ∈ outerSrcs, s.ops.all SemBookLookFree.sopNoLook = true :=
  List.all_eq_true.1 (by decide +kernel)

/-! ## Whole-book `BookSem` induction over `sbpfEvidenceBook` -/

/-- Relocated sparse execution inside `sbpfEvidenceBook`, carrying the `< 2 ^ 31 - 256` fuel bound. -/
def SparseRan (mem : Heap) (sponge : SpongeRel) (base ret : Word) : Prop :=
  ∃ fi fo : Word, fi.toNat + 256 < 2 ^ 31 ∧
    BookSem sbpfEvidenceBook mem sponge ⟨0#64, 23#64, 9#64, fi, ret, fo, 0#64, [base]⟩

/-- Lifted execution of `SbpfSparse.sparseCallBook` over `shifted mem base` with `< 2 ^ 31` fuel. -/
def SparseLifted (mem : Heap) (sponge : SpongeRel) (base ret : Word) : Prop :=
  ∃ fi fo : Word, fi.toNat < 2 ^ 31 ∧
    BookSem sparseCallBook (shifted mem base) sponge ⟨0#64, 23#64, 9#64, fi, ret, fo, 0#64, []⟩

/-- Bridge from `SemBWP` on a `SemM.regionC` source to `evalSrc` given `EnvLogOk`. -/
private theorem evalSrcC_of_bwp {α : SemTy} {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    (rid : Nat) (name : String) (cost ncarry : Nat) (prog : SemM (W α))
    {a0 a1 fi : Word} {cs : List Word} {rs : List Reply} (hcs : cs.length = ncarry)
    {P : Word → Prop}
    (hbwp : ∀ (V : Nat → Word) (es₁ : ESt), V 0 = a0 → V 1 = a1 →
      (∀ i < ncarry, V (2 + i) = cs.getD i 0#64) →
      SemBWP mem sponge CallOk V ⟨2 + ncarry⟩ true (3 + ncarry) es₁ prog (fun retW _ _ => P (V retW.id)))
    (hok : (evalSrc (SemM.regionC rid name cost ncarry prog) a0 a1 fi cs rs).status = 0#64)
    (hlog : ∀ qr ∈ (evalSrc (SemM.regionC rid name cost ncarry prog) a0 a1 fi cs rs).log,
      EnvLogOk mem sponge CallOk qr) :
    P (evalSrc (SemM.regionC rid name cost ncarry prog) a0 a1 fi cs rs).ret :=
  (SemM.evalSrcC_wp rid name cost ncarry prog a0 a1 fi cs hcs rs
    (fun ret log => (∀ qr ∈ log, EnvLogOk mem sponge CallOk qr) → P ret)
    (fun V es₁ h0 h1 hvc _ => ⟨fun hlen₁ hgLt hgBit hAgF hStF hLogF =>
      (hbwp V es₁ h0 h1 hvc).hold hlen₁ hgLt hgBit hAgF hStF hLogF⟩)
    hok).2 hlog

/-- Single structural induction over `BookSem sbpfEvidenceBook` discharging all outer regions (0, 24..29). -/
theorem outerContract_of_bookSem {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel}
    (hs : IsComp H Q sponge) (hp : MlDsaBook.IsPerm sponge)
    {r : SRec} (hder : BookSem sbpfEvidenceBook mem sponge r)
    (hfi : r.fuelIn.toNat + 256 < 2 ^ 31) :
    outerContract H Q mem sponge SparseRan r := by
  induction hder with
  | mk r calls hrun hcalls ih =>
    intro hok
    have henv : ∀ (src : SemSrc) (rs : List Reply),
        src ∈ sbpfEvidenceBook.srcs → src ∈ outerSrcs →
        (evalSrc src r.arg0 r.arg1 r.fuelIn r.carry rs).status = 0#64 →
        (evalSrc src r.arg0 r.arg1 r.fuelIn r.carry rs).log.filterMap callRec = calls →
        (∀ q ∈ (evalSrc src r.arg0 r.arg1 r.fuelIn r.carry rs).log, ReplyOk mem sponge q) →
        ∀ qr ∈ (evalSrc src r.arg0 r.arg1 r.fuelIn r.carry rs).log,
          EnvLogOk mem sponge (outerContract H Q mem sponge SparseRan) qr := by
      intro src rs hsrc houter hst hclog hrep qr hqr
      have hlt := runs_subcall_fuel_lt (sbpfEvidenceBook_costs src hsrc) (outerSrcs_noLook src houter)
        (fun c hc => bookSem_fuel_le sbpfEvidenceBook_costs (hcalls c (hclog ▸ hc))) hst
      refine ⟨hrep qr hqr, fun c hcr => ?_⟩
      have hcmem : c ∈ (evalSrc src r.arg0 r.arg1 r.fuelIn r.carry rs).log.filterMap callRec :=
        List.mem_filterMap.2 ⟨qr, hqr, hcr⟩
      exact ih c (hclog ▸ hcmem) (by have := hlt c hcmem; omega)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- Region 0 (relocated sparse entry)
      intro hreg ha0 ha1 hcl
      cases hcs : r.carry with
      | nil => simp [hcs] at hcl
      | cons b rest =>
        cases rest with
        | cons _ _ => simp [hcs] at hcl
        | nil =>
          refine ⟨r.fuelIn, r.fuelOut, hfi, ?_⟩
          have hrEq : r = ⟨0#64, 23#64, 9#64, r.fuelIn, r.ret, r.fuelOut, 0#64, [b]⟩ := by
            cases r; simp_all
          simp only [List.getD_cons_zero]
          rw [← hrEq]
          exact .mk r calls hrun hcalls
    · -- Region 26 (`touches`)
      intro hreg hcl
      obtain ⟨src, hsrc, hrid, _, rs, hret, _, hst, hclog, hrep⟩ := hrun
      have hsEq : src = touchesSrc := outer_unique (by simp [outerSrcs]) src hsrc (hrid.trans (hreg.trans (by rw [touchesSrc_meta.1])))
      rw [hsEq] at hsrc hret hst hclog hrep
      have hlog := henv touchesSrc rs hsrc (by simp [outerSrcs]) (hst.trans hok) hclog hrep
      dsimp only [touchesSrc] at hret hst hlog
      rw [← hret]
      exact evalSrcC_of_bwp 26 "touches" 1 7 touches hcl
        (fun V es₁ h0 h1 hvc => touches_bwp hs hcl h0 h1 hvc)
        (hst.trans hok) hlog
    · -- Region 27 (`counter`)
      intro hreg hcl
      obtain ⟨src, hsrc, hrid, _, rs, hret, _, hst, hclog, hrep⟩ := hrun
      have hsEq : src = counterSrc := outer_unique (by simp [outerSrcs]) src hsrc (hrid.trans (hreg.trans (by rw [counterSrc_meta.1])))
      rw [hsEq] at hsrc hret hst hclog hrep
      have hlog := henv counterSrc rs hsrc (by simp [outerSrcs]) (hst.trans hok) hclog hrep
      rw [show counterSrc = SemM.regionC 27 "counter" 1 1 (project false) from rfl] at hret hst hlog
      rw [← hret]
      exact evalSrcC_of_bwp (P := fun rv => Nonempty (ProjectOk H Q mem false r.arg0 r.arg1 (r.carry.getD 0 0#64) rv))
        27 "counter" 1 1 (project false) hcl
        (fun V es₁ h0 h1 hvc => project_bwp hs hp false hcl h0 h1 hvc)
        (hst.trans hok) hlog
    · -- Region 28 (`transfer_checked`)
      intro hreg hcl
      obtain ⟨src, hsrc, hrid, _, rs, hret, _, hst, hclog, hrep⟩ := hrun
      have hsEq : src = transferCheckedSrc := outer_unique (by simp [outerSrcs]) src hsrc (hrid.trans (hreg.trans (by rw [transferCheckedSrc_meta.1])))
      rw [hsEq] at hsrc hret hst hclog hrep
      have hlog := henv transferCheckedSrc rs hsrc (by simp [outerSrcs]) (hst.trans hok) hclog hrep
      rw [show transferCheckedSrc = SemM.regionC 28 "transfer_checked" 1 1 (project true) from rfl] at hret hst hlog
      rw [← hret]
      exact evalSrcC_of_bwp (P := fun rv => Nonempty (ProjectOk H Q mem true r.arg0 r.arg1 (r.carry.getD 0 0#64) rv))
        28 "transfer_checked" 1 1 (project true) hcl
        (fun V es₁ h0 h1 hvc => project_bwp hs hp true hcl h0 h1 hvc)
        (hst.trans hok) hlog
    · -- Region 29 (`op_table_pair`)
      intro hreg ha0 hcl
      cases hcs : r.carry with
      | nil => simp [hcs] at hcl
      | cons tv3 rest =>
        cases rest with
        | cons _ _ => simp [hcs] at hcl
        | nil =>
          have hrEq : r = ⟨29#64, 0#64, r.arg1, r.fuelIn, r.ret, r.fuelOut, 0#64, [tv3]⟩ := by
            cases r; simp_all
          have hder29 : BookSem sbpfEvidenceBook mem sponge ⟨29#64, 0#64, r.arg1, r.fuelIn, r.ret, r.fuelOut, 0#64, [tv3]⟩ :=
            hrEq ▸ (ExecLookup.Derives.mk r calls hrun hcalls)
          have htab := opTabBoth_sound hder29
          intro j hj
          simp only [List.getD_cons_zero]
          rw [opTable_row j hj 0 (by decide), opTable_row j hj 3 (by decide)]
          exact htab j hj
    · -- Region 25 (`runOne`)
      intro hreg hcl
      obtain ⟨src, hsrc, hrid, _, rs, hret, _, hst, hclog, hrep⟩ := hrun
      have hsEq : src = runOneSrc := outer_unique (by simp [outerSrcs]) src hsrc (hrid.trans (hreg.trans (by rw [runOneSrc_meta.1])))
      rw [hsEq] at hsrc hret hst hclog hrep
      have hlog := henv runOneSrc rs hsrc (by simp [outerSrcs]) (hst.trans hok) hclog hrep
      dsimp only [runOneSrc] at hret hst hlog
      rw [← hret]
      exact evalSrcC_of_bwp 25 "run" 1 6 runOne hcl
        (fun V es₁ h0 h1 hvc => runOne_bwp hs hcl h0 h1 hvc)
        (hst.trans hok) hlog
    · -- Region 24 (`entry`)
      intro hreg hcl
      obtain ⟨src, hsrc, hrid, _, rs, hret, _, hst, hclog, hrep⟩ := hrun
      have hsEq : src = entrySrc := outer_unique (by simp [outerSrcs]) src hsrc (hrid.trans (hreg.trans (by rw [entrySrc_meta.1])))
      rw [hsEq] at hsrc hret hst hclog hrep
      have hlog := henv entrySrc rs hsrc (by simp [outerSrcs]) (hst.trans hok) hclog hrep
      rw [show entrySrc = SemM.regionC 24 "evidence" 1 8 entry from rfl] at hret hst hlog
      rw [← hret]
      exact evalSrcC_of_bwp (P := fun rv => Nonempty (EntryOk H Q mem sponge SparseRan
          (fun _ => dgAt r.carry 0) (fun _ => dgAt r.carry 4) (fun _ => recAt mem rv) rv))
        24 "evidence" 1 8 entry hcl
        (fun V es₁ _ _ hvc => entry_bwp (_a0 := r.arg0) (_a1 := r.arg1) hs hp hcl hvc)
        (hst.trans hok) hlog

/-! ## Lifting every run in `EntryOk` from `SparseRan` to `SparseLifted` -/

theorem even_of_and1 {x : Word} (h : x &&& 1#64 = 0#64) : x.getLsbD 0 = false := by
  have hb := congrArg (fun v : Word => v.getLsbD 0) h
  simpa using hb

/-- `rec4` on the shifted heap equals `dgToDig (recAt mem (base + p))` for any even `base`. -/
theorem rec4_shifted_eq {mem : Heap} {base p : Word} (heven : base.getLsbD 0 = false) :
    SbpfChipletSound.rec4 (shifted mem base) p = dgToDig (recAt mem (base + p)) := by
  unfold SbpfChipletSound.rec4 shifted recAt dgToDig
  rw [even_xor base p heven]

/-- Lift a single `JoinedRun` from `SparseRan` to `SparseLifted` using `opTabBoth`. -/
def JoinedRun.lift {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel} {tabV0 tabV3 : Word}
    (hop : OpTabBothOk mem tabV0 tabV3)
    (run : JoinedRun H Q mem sponge SparseRan tabV0 tabV3) :
    JoinedRun H Q mem sponge SparseLifted tabV0 tabV3 :=
  { run with
    sparseRan := by
      obtain ⟨fi, fo, hfi, hder⟩ := run.sparseRan
      have heven : run.base.getLsbD 0 = false := even_of_and1 run.base_even
      have hhdr1 : (shifted mem run.base 0#64).2 = run.ver := by
        have hget := (heapWords_getD mem run.base 31 0 (by decide)).2
        rw [← run.hdr_eq] at hget
        simpa [shifted] using hget.symm.trans run.ver_hdr.symm
      have hhdr25 : (shifted mem run.base 12#64).2 = run.hdr.getD 25 0#64 := by
        have hget := (heapWords_getD mem run.base 31 12 (by decide)).2
        rw [← run.hdr_eq] at hget
        simpa [shifted] using hget.symm
      have hver : (shifted mem run.base 0#64).2 = 0#64 ∨ (shifted mem run.base 0#64).2 = 3#64 := by
        rw [hhdr1, run.ver_eq]
        cases run.spl <;> simp
      have htab : ∀ j < 256,
          (shifted mem run.base ((shifted mem run.base 12#64).2 + BitVec.ofNat 64 j)).1 =
          BitVec.ofNat 64 (ctlOf (shifted mem run.base 0#64).2.toNat j) := by
        intro j hj
        rw [hhdr1, run.ver_eq, hhdr25]
        have hsh : shifted mem run.base (run.hdr.getD 25 0#64 + BitVec.ofNat 64 j) =
            mem ((if run.spl then tabV0 else tabV3) + BitVec.ofNat 64 j) := by
          unfold shifted; rw [← BitVec.add_assoc, run.tab_eq]
        rw [hsh]
        obtain ⟨h0, h3⟩ := hop j hj
        cases run.spl
        · simp only [Bool.false_eq_true, ↓reduceIte, show (3#64 : Word).toNat = 3 by decide]
          rw [h3, opTable_row j hj 3 (by decide)]
        · simp only [↓reduceIte, show (0#64 : Word).toNat = 0 by decide]
          rw [h0, opTable_row j hj 0 (by decide)]
      refine ⟨fi + 256#64, fo, ?_, repeatedSparse_to_sparseCallBook heven hfi hver htab hder⟩
      rw [BitVec.toNat_add, show (256#64 : Word).toNat = 256 by decide]
      omega }

theorem JoinedRun.lift_claim {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel} {tabV0 tabV3 : Word}
    (hop : OpTabBothOk mem tabV0 tabV3) (run : JoinedRun H Q mem sponge SparseRan tabV0 tabV3) :
    (run.lift hop).claim = run.claim := rfl

/-- Lift an entire `EntryOk` from `SparseRan` to `SparseLifted`. -/
def EntryOk.lift {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel}
    {pre inst ret : Word → Dg} {retPtr : Word}
    (e : EntryOk H Q mem sponge SparseRan pre inst ret retPtr) :
    EntryOk H Q mem sponge SparseLifted pre inst ret retPtr :=
  { e with
    runs := e.runs.map (JoinedRun.lift e.opTab)
    runs_len := by simp [e.runs_len]
    chain_in := by
      have hmap : (e.runs.map (JoinedRun.lift e.opTab)).map (·.claim) = e.runs.map (·.claim) := by
        rw [List.map_map]; rfl
      rw [hmap]; exact e.chain_in
    chain_eq := by
      have hmap : (e.runs.map (JoinedRun.lift e.opTab)).map (·.claim) = e.runs.map (·.claim) := by
        rw [List.map_map]; rfl
      rw [hmap]; exact e.chain_eq }

/-- Every accepted region-29 (`op_table_pair`) run of `sbpfEvidenceBook` establishes `OpTabBothOk`. -/
theorem opTabBothOk_of_bookSem {mem : Heap} {sponge : SpongeRel} {tabV0 tabV3 fi ret fo : Word}
    (hder : BookSem sbpfEvidenceBook mem sponge ⟨29#64, 0#64, tabV0, fi, ret, fo, 0#64, [tabV3]⟩) :
    OpTabBothOk mem tabV0 tabV3 := by
  have htab := opTabBoth_sound hder
  intro j hj
  rw [opTable_row j hj 0 (by decide), opTable_row j hj 3 (by decide)]
  exact htab j hj

/-- **Master PanZk soundness theorem for `sbpfEvidenceBook`**:
any accepted run of region 24 (`entry`) on `cs` (`length = 8`: `pre_root ++ instance`) with fuel
`< 2 ^ 31 - 256` establishes `EntryOk` with every run (`1..64`) backed by an actual
`BookSem SbpfSparse.sparseCallBook` derivation over `shifted mem run.base` (`SparseLifted`). -/
theorem sbpfEvidenceBook_sound {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel}
    (hs : IsComp H Q sponge) (hp : MlDsaBook.IsPerm sponge)
    {a0 a1 fi ret fo : Word} {cs : List Word} (hcs : cs.length = 8) (hfi : fi.toNat + 256 < 2 ^ 31)
    (hder : BookSem sbpfEvidenceBook mem sponge ⟨24#64, a0, a1, fi, ret, fo, 0#64, cs⟩) :
    Nonempty (EntryOk H Q mem sponge SparseLifted
      (fun _ => dgAt cs 0) (fun _ => dgAt cs 4) (fun _ => recAt mem ret) ret) := by
  have ⟨e⟩ := (outerContract_of_bookSem hs hp hder hfi rfl).2.2.2.2.2.2 rfl hcs
  exact ⟨e.lift⟩

#assert_std_axioms
  bookSem_fuel_le runs_subcall_fuel_lt outerContract_of_bookSem
  opTabBothOk_of_bookSem rec4_shifted_eq sbpfEvidenceBook_sound

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
