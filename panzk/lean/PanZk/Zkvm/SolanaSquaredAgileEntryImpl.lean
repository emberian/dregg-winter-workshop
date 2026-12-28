-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredAgileEntryBase

/-!
# Opening an Agile implementation

Recover the pointers and successful calls used by region 19 to compute the
implementation digest. In particular the code and rounds used by Step come
from these same cells. The meaning of an AST call belongs to region 13.
-/

namespace PanZk.Zkvm.SolanaSquared.Agile

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.Contract (comp asked)
open PanZk.ZkLean.SemVmBook (Block64 Sponge64)

set_option autoImplicit false

def AstRead (mem : Heap) (sponge : SpongeRel) (p : Word) (d : Dg) : Prop :=
  ∃ fuel r left, BookSem agileBook mem sponge ⟨13#64, p, 0#64, fuel, r, left, 0#64, []⟩ ∧
    d = recAt mem (mem r).1

/-- Region 13 on the program at `p` came back with the count `steps`. -/
def StepsRead (mem : Heap) (sponge : SpongeRel) (p steps : Word) : Prop :=
  ∃ fuel r left, BookSem agileBook mem sponge ⟨13#64, p, 0#64, fuel, r, left, 0#64, []⟩ ∧ steps = (mem r).2

def BoundRead (mem : Heap) (sponge : SpongeRel) (len : Word) (v d : Dg) : Prop :=
  ∃ fuel r left, BookSem agileBook mem sponge ⟨11#64, len, 1#64, fuel, r, left, 0#64, v.words⟩ ∧
    d = recAt mem r

def ImplOpened (H : Sponge64) (Q : Block64 → Prop) (mem : Heap) (sponge : SpongeRel)
    (ptr : Word) (digest : Dg) (codePtr rounds : Word) : Prop :=
  let header := recAt mem ptr
  let more := recAt mem (ptr + 4#64)
  codePtr = header.a ∧ rounds = header.c ∧
  ∃ code vk bound com view inv labels : Dg,
    AstRead mem sponge codePtr code ∧ AstRead mem sponge header.b vk ∧
    BoundRead mem sponge header.d (recAt mem (ptr + 2#64)) bound ∧
    AstRead mem sponge more.a com ∧ AstRead mem sponge more.b view ∧
    AstRead mem sponge more.c inv ∧ AstRead mem sponge more.d labels ∧
    let blocks := [code, vk, ⟨rounds, 0#64, 0#64, 0#64⟩, bound, com, view, inv, labels]
    digest = chain (comp H) blocks ∧ ChainIn (comp H) (asked Q) Dg.zero blocks

section
variable {H : Sponge64} {Q : Block64 → Prop} {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
  {V : Nat → Word} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}

/-- Ignore a result without assuming the operation succeeded. The enclosing
successful execution supplies all the usual status and log checks. -/
theorem ignoreResult_bwp {α : Type} {body : SemM α} :
    SemBWP mem sponge CallOk V g gVal n es body (fun _ _ _ => True) :=
  ⟨fun _ _ _ _ _ _ => trivial⟩

theorem astRead_bwp {p zero : W .u64} (z0 : V zero.id = 0#64) (hp : p.id < n) (hz : zero.id < n) :
    SemBWP mem sponge (BookSem agileBook mem sponge) V g gVal n es (astM p zero)
      (fun o n' _ => n ≤ n' ∧ o.1.Lt n' ∧ (gVal = true → AstRead mem sponge (V p.id) (o.1.v V))) := by
  unfold astM
  bstep k hk
  refine SemBWP.step (bwp_callW (by wlt) (by wlt) (by wlt) (by simp)) ?_
  intro r _ _ _ ⟨_, _, run, _⟩
  bstep c hc
  bfrag readD_bwp (by wlt) with d hd
  refine .pure fun _ _ _ => ⟨by omega, by dlt, fun t => ?_⟩
  have h := run t
  rw [hk, z0] at h
  exact ⟨_, _, _, h, (hd t).trans (congrArg (recAt mem) (hc t).1)⟩

theorem boundRead_bwp {len one : W .u64} {v : DW} (z1 : V one.id = 1#64)
    (hl : len.id < n) (ho : one.id < n) (hv : v.Lt n) :
    SemBWP mem sponge (BookSem agileBook mem sponge) V g gVal n es (bitsHashM len one v)
      (fun o n' _ => n ≤ n' ∧ o.Lt n' ∧ (gVal = true → BoundRead mem sponge (V len.id) (v.v V) (o.v V))) := by
  unfold bitsHashM
  bstep k hk
  refine SemBWP.step (bwp_callW (by wlt) (by wlt) (by wlt) (by wall)) ?_
  intro r _ _ _ ⟨_, _, run, _⟩
  refine (readD_bwp (by wlt)).weaken ?_
  intro d _ _ le ⟨_, h, hd⟩
  refine ⟨by omega, h, fun t => ?_⟩
  have e := run t
  rw [hk, z1] at e
  exact ⟨_, _, _, e, hd t⟩

set_option maxHeartbeats 2000000 in
theorem openImplFields_bwp (hs : IsComp (comp H) (asked Q) sponge) {p zero one : W .u64}
    (z0 : V zero.id = 0#64) (z1 : V one.id = 1#64) (hp : p.id < n) (hz : zero.id < n) (ho : one.id < n) :
    SemBWP mem sponge (BookSem agileBook mem sponge) V g gVal n es (openImplM p zero one)
      (fun o n' _ => n ≤ n' ∧ (o.digest.Lt n' ∧ o.codePtr.id < n' ∧ o.rounds.id < n' ∧ o.comPtr.id < n' ∧
        o.viewPtr.id < n' ∧ o.invPtr.id < n') ∧
        (gVal = true → ImplOpened H Q mem sponge (V p.id) (o.digest.v V) (V o.codePtr.id) (V o.rounds.id) ∧
          V o.comPtr.id = (recAt mem (V p.id + 4#64)).a ∧ V o.viewPtr.id = (recAt mem (V p.id + 4#64)).b ∧
          V o.invPtr.id = (recAt mem (V p.id + 4#64)).c)) := by
  unfold openImplM
  refine SemBWP.step (bwp_hashReadW (by wlt)) ?_
  rintro ⟨codePtr, vkPtr, rounds, boundBl⟩ _ _ _ ⟨_, _, _, _, _, h, _⟩
  try dsimp only at *
  bstep p2 e2
  bfrag readD_bwp (by wlt) with v ev
  bstep p4 e4
  refine SemBWP.step (bwp_hashReadW (by wlt)) ?_
  rintro ⟨comPtr, viewPtr, invPtr, labelsPtr⟩ _ _ _ ⟨_, _, _, _, _, m, _⟩
  try dsimp only at *
  bfrag astRead_bwp z0 (by wlt) (by wlt) with code ec
  bfrag astRead_bwp z0 (by wlt) (by wlt) with vk ek
  refine SemBWP.step ignoreResult_bwp ?_
  intro _ _ _ _ _
  bfrag boundRead_bwp z1 (by wlt) (by wlt) (by dlt) with bound eb
  bfrag astRead_bwp z0 (by wlt) (by wlt) with com em
  bfrag astRead_bwp z0 (by wlt) (by wlt) with view ew
  bfrag astRead_bwp z0 (by wlt) (by wlt) with inv ei
  bfrag astRead_bwp z0 (by wlt) (by wlt) with labels el
  bfrag chainM_bwp hs _ (by dlt) (by dall) with digest ed
  refine .pure fun _ _ _ => ⟨by omega, ⟨by dlt, by wlt, by wlt, by wlt, by wlt, by wlt⟩, fun t => ?_⟩
  obtain ⟨ha, hb, hc, hd⟩ := h t
  obtain ⟨ma, mb, mc, md⟩ := m t
  have ev := ev t
  rw [e2] at ev
  change V comPtr.id = (mem (V p4.id)).1 at ma
  change V viewPtr.id = (mem (V p4.id)).2 at mb
  change V invPtr.id = (mem (V p4.id ^^^ 1#64)).1 at mc
  change V labelsPtr.id = (mem (V p4.id ^^^ 1#64)).2 at md
  rw [e4] at ma mb mc md
  have e := ed t
  have round : DW.v V ⟨rounds, zero, zero, zero⟩ = ⟨V rounds.id, 0#64, 0#64, 0#64⟩ := by simp only [DW.v, z0]
  simp only [List.map_cons, List.map_nil, dw0 z0, round] at e
  have vk' := ek t
  have com' := em t
  have view' := ew t
  have inv' := ei t
  have labels' := el t
  rw [hb] at vk'
  rw [ma] at com'
  rw [mb] at view'
  rw [mc] at inv'
  rw [md] at labels'
  refine ⟨?_, ma, mb, mc⟩
  refine ⟨ha, hc, _, _, _, _, _, _, _, ec t, vk', ?_, com', view', inv', labels', e⟩
  have e' := eb t
  rw [hd, ev] at e'
  exact e'

theorem openImplM_bwp (hs : IsComp (comp H) (asked Q) sponge) {p zero one : W .u64}
    (z0 : V zero.id = 0#64) (z1 : V one.id = 1#64) (hp : p.id < n) (hz : zero.id < n) (ho : one.id < n) :
    SemBWP mem sponge (BookSem agileBook mem sponge) V g gVal n es (openImplM p zero one)
      (fun o n' _ => n ≤ n' ∧ (o.digest.Lt n' ∧ o.codePtr.id < n' ∧ o.rounds.id < n') ∧
        (gVal = true → ImplOpened H Q mem sponge (V p.id) (o.digest.v V) (V o.codePtr.id) (V o.rounds.id))) := by
  refine (openImplFields_bwp hs z0 z1 hp hz ho).weaken ?_
  intro o _ _ _ ⟨le, ⟨hd, hc, hr, _⟩, h⟩
  exact ⟨le, ⟨hd, hc, hr⟩, fun t => (h t).1⟩

theorem SemBWP.both {α : Type} {body : SemM α} {P R : α → Nat → ESt → Prop}
    (a : SemBWP mem sponge CallOk V g gVal n es body P) (b : SemBWP mem sponge CallOk V g gVal n es body R) :
    SemBWP mem sponge CallOk V g gVal n es body (fun o m e => P o m e ∧ R o m e) :=
  ⟨fun len lt gate agree ok log => ⟨a.hold len lt gate agree ok log, b.hold len lt gate agree ok log⟩⟩

theorem astSteps_bwp {p zero : W .u64} (z0 : V zero.id = 0#64) (hp : p.id < n) (hz : zero.id < n) :
    SemBWP mem sponge (BookSem agileBook mem sponge) V g gVal n es (astM p zero)
      (fun o n' _ => n ≤ n' ∧ (o.1.Lt n' ∧ o.2.id < n') ∧ (gVal = true → StepsRead mem sponge (V p.id) (V o.2.id))) := by
  unfold astM
  bstep k hk
  refine SemBWP.step (bwp_callW (by wlt) (by wlt) (by wlt) (by simp)) ?_
  intro r _ _ _ ⟨_, _, run, _⟩
  bstep c hc
  bfrag readD_bwp (by wlt) with d hd
  refine .pure fun _ _ _ => ⟨by omega, ⟨by dlt, by wlt⟩, fun t => ?_⟩
  have h := run t
  rw [hk, z0] at h
  exact ⟨_, _, _, h, (hc t).2⟩

/-- The count that an opened implementation carries is the one of its code. -/
theorem openSteps_bwp {p zero one : W .u64} (z0 : V zero.id = 0#64) (hp : p.id < n) (hz : zero.id < n) :
    SemBWP mem sponge (BookSem agileBook mem sponge) V g gVal n es (openImplM p zero one)
      (fun o n' _ => o.steps.id < n' ∧ (gVal = true → StepsRead mem sponge (V o.codePtr.id) (V o.steps.id))) := by
  unfold openImplM
  refine SemBWP.step (bwp_hashReadW (by wlt)) ?_
  rintro ⟨codePtr, vkPtr, rounds, boundBl⟩ _ _ _ ⟨_, _, _, _, _, _, _⟩
  try dsimp only at *
  iterate 4
    refine SemBWP.step ignoreResult_bwp ?_
    intro _ _ _ _ _
    try dsimp only
  refine SemBWP.step (astSteps_bwp z0 (by wlt) (by wlt)) ?_
  intro code _ _ _ ⟨_, ⟨_, _⟩, counted⟩
  try dsimp only
  iterate 8
    refine SemBWP.step ignoreResult_bwp ?_
    intro _ _ _ _ _
    try dsimp only
  exact .pure fun _ _ _ => ⟨by wlt, counted⟩

end

#assert_std_axioms astSteps_bwp openSteps_bwp openImplFields_bwp openImplM_bwp

end PanZk.Zkvm.SolanaSquared.Agile
