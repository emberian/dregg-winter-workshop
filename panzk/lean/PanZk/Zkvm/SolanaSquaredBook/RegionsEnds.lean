-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.Rules

/-! # The entry and the end of the tape meet their contracts -/

namespace PanZk.Zkvm.SolanaSquared.Book

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {sponge : SpongeRel}

theorem halt_paid (hs : IsComp H Q sponge) (budget : Option Nat) :
    PaysRow H Q sponge budget haltSrc := by
  refine item_region _ _ (by decide) fun mem V es => ?_
  unfold haltProg
  dsimp only [W.fromConsPtr, W.fromHashPtr]
  bstep zero h0
  bstep u h1
  bfrag chainM_bwp hs _ (by dlt) (by dall) with a h2
  bfrag chainM_bwp hs _ (by dlt) (by dall) with r h3
  bfrag allocD_bwp (by dlt) with root h4
  bstep s12 e12
  bstep s11 e11
  bstep s10 e10
  bstep s9 e9
  bstep s8 e8
  bstep s7 e7
  bstep s6 e6
  bstep s5 e5
  bstep s4 e4
  bstep s3 e3
  bstep s2 e2
  bstep s1 e1
  bstep s0 e0
  bstep ret er
  refine .pure fun _ _ _ => ?_
  rw [h0] at h1
  simp only [List.map_cons, List.map_nil, dw0 h0, dwv, h0] at h2 h3
  rw [h2.1] at h3
  have hr : r.v V = chain H (topBlocks H (cw.cx V)) := h3.1
  refine ⟨{}, _, .halt (cw.cx V) h1 h2.2 h3.2, ⟨trivial, trivial, trivial⟩, ?_, ?_⟩
  · rw [er, ← hr]; exact h4
  · rw [er]
    simp only [List.range, List.range.loop, List.map_cons, List.map_nil, spineWord, spinePtr, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9,
      e10, e11, e12, Ac.after, w64_zero]
    rfl

theorem entry_of {budget : Option Nat} {mem : Heap} {V : Nat → Word} {k : Nat} {c : CW} {pre inst : Dg} {ret : Word}
    (next : ItemAt H Q budget k mem (c.cx V) (c.ac V) ret) (op : V c.op.id = 0#64) (ac : c.ac V = ⟨Dg.zero, Dg.zero, Dg.zero, 0#64⟩)
    (hi : c.inst.v V = inst) (h₁ : ChainIn H Q Dg.zero (accBlocks (c.cx V))) (h₂ : ChainIn H Q Dg.zero (topBlocks H (c.cx V)))
    (e : chain H (topBlocks H (c.cx V)) = pre) : EntryAt H Q (budget.map Nat.succ) mem pre inst ret :=
  by
    refine ⟨k, c.cx V, op, hi, h₁, h₂, e, ?_⟩
    rw [ac] at next
    cases budget with
    | none => exact next
    | some n =>
      obtain ⟨x, r, ⟨rows, le, tape⟩, rest⟩ := next
      exact ⟨x, r, ⟨rows, Nat.le_succ_of_le le, tape⟩, rest⟩

theorem entry_paid (hs : IsComp H Q sponge) (budget : Option Nat) :
    PaysRow H Q sponge budget entrySrc := by
  apply regionAdvances_of_bwp
  intro mem a0 a1 cs hcs V es₁ _ _ hvc
  have hp : DW.v V (dwAt 2) = dgAt cs 0 := Dg.ext (hvc 0 (by decide)) (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide))
  have hi : DW.v V (dwAt 6) = dgAt cs 4 := Dg.ext (hvc 4 (by decide)) (hvc 5 (by decide)) (hvc 6 (by decide)) (hvc 7 (by decide))
  clear hvc hcs
  show SemBWP mem sponge _ V _ true _ es₁ entryProg (fun r _ _ => EntryAt H Q (budget.map Nat.succ) mem (dgAt cs 0) (dgAt cs 4) (V r.id))
  rw [← hp, ← hi]
  unfold entryProg
  dsimp only
  bstep zero h0
  bfrag readD_bwp (by wlt) with acc h1
  bstep p1 h2
  bfrag readD_bwp (by wlt) with done h3
  bstep p2 h4
  bfrag readD_bwp (by wlt) with reg h5
  bstep p3 h6
  bstep x h7
  bstep p4 h8
  bstep y h9
  bstep p5 h10
  bstep z h11
  bfrag chainM_bwp hs _ (by dlt) (by dall) with a h12
  bfrag chainM_bwp hs _ (by dlt) (by dall) with r h13
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, h14⟩
  bjump k next
  simp only [List.map_cons, List.map_nil, dw0 h0, dwv, h0] at h12 h13
  rw [h12.1] at h13
  refine entry_of next h0 ?_ rfl h12.2 h13.2 (h13.1.symm.trans (h14 rfl))
  show (⟨DW.v V _, DW.v V _, DW.v V _, V zero.id⟩ : Ac) = _
  rw [dw0 h0, h0]

theorem halt_region (hs : IsComp H Q sponge) :
    RegionSatisfiesContract solanaSquaredStepBook sponge (stepContracts H Q) haltSrc := halt_paid hs none

theorem entry_region (hs : IsComp H Q sponge) :
    RegionSatisfiesContract solanaSquaredStepBook sponge (stepContracts H Q) entrySrc := entry_paid hs none

#assert_std_axioms halt_region entry_region

end PanZk.Zkvm.SolanaSquared.Book
