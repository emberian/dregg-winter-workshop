-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidencePosted
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceBind
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceLayout
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceExecution
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceEffects
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceChain
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceAssign
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceLookup

/-! One completed instruction in the emitted evidence book. The program
image, input length and difference count in the machine root are those
returned by the surrounding checks. The same invocation key goes to
the lookup, the instruction tail and the account walk. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.MlDsaBook (vs)

set_option autoImplicit false

structure JoinedRun (H : Comp) (Q : Asked) (mem : Heap) (sponge : SpongeRel)
    (p : Word) (claim : Dg) (next : Word) where
  advice : List Word
  read : advice = heapWords mem p 9
  successor : next = advice.getD 1 0#64
  cu : (advice.getD 3 0#64).toNat < 200001
  n : Word
  programAt : Word
  nacc : Word
  len : Word
  dataAt : Word
  parsed : Posted mem (advice.getD 4 0#64) (advice.getD 5 0#64) n programAt nacc len dataAt
  key : Dg
  image : List Word
  inputLen : Word
  layout : Layout mem sponge p (advice.getD 4 0#64) (advice.getD 7 0#64) (advice.getD 8 0#64)
    (advice.getD 10 0#64) (advice.getD 11 0#64) programAt nacc len dataAt key image inputLen
  changes : Word
  machine : MachineRun H Q mem sponge (advice.getD 0 0#64) (advice.getD 7 0#64)
    inputLen (advice.getD 3 0#64) image changes
  effects : AccountCall H Q mem sponge p (advice.getD 4 0#64) (advice.getD 5 0#64)
    n (advice.getD 9 0#64) (advice.getD 2 0#64) (advice.getD 11 0#64) changes key
    (headDgOf (advice.drop 12)) claim

structure RefusedRun (H : Comp) (Q : Asked) (mem : Heap) (sponge : SpongeRel)
    (p : Word) (claim : Dg) (next : Word) where
  advice : List Word
  read : advice = heapWords mem p 9
  successor : next = advice.getD 1 0#64
  cu : (advice.getD 3 0#64).toNat < 200001
  n : Word
  programAt : Word
  nacc : Word
  len : Word
  dataAt : Word
  parsed : Posted mem (advice.getD 4 0#64) (advice.getD 5 0#64) n programAt nacc len dataAt
  key : Dg
  image : List Word
  inputLen : Word
  layout : Layout mem sponge p (advice.getD 4 0#64) (advice.getD 7 0#64) (advice.getD 8 0#64)
    (advice.getD 10 0#64) (advice.getD 11 0#64) programAt nacc len dataAt key image inputLen
  changes : Word
  machine : MachineRunAt H Q mem sponge (advice.getD 0 0#64) (advice.getD 7 0#64)
    inputLen (advice.getD 3 0#64) image changes (advice.getD 17 0#64)
  effects : FailedCall H Q mem sponge p (advice.getD 4 0#64) (advice.getD 5 0#64)
    n (advice.getD 9 0#64) (advice.getD 2 0#64) (advice.getD 11 0#64) changes
    (((mem (advice.getD 4 0#64)).2 >>> 16) &&& 255#64) programAt nacc (indicesAtSpec n)
    (machine.hdr.getD 45 0#64) (advice.getD 6 0#64) (advice.getD 17 0#64) key
    (headDgOf (advice.drop 12)) claim

def ReadsRefusal {E : Type} (H : Comp) (Q : Asked) (sponge : SpongeRel)
    (ev : Dg → Dg → Backend E) : Prop :=
  ∀ (mem : Heap) (inst root acc : Dg) (p : Word) (claim : Dg)
    (r : RefusedRun H Q mem sponge p claim 0#64),
    p = (mem 0#64).2 → Deployment H Q mem root → Manifest mem sponge inst →
    Selected H Q mem sponge root r.key (r.advice.getD 11 0#64) r.layout.ptr →
    SparseLifted mem sponge (r.advice.getD 0 0#64) r.machine.ret → Q acc claim →
    ∃ ds, Closing.StuckBatch H Q (ev inst root) inst acc (H acc claim) 1#64 ds

def FailedStep (H : Comp) (Q : Asked) (mem : Heap) (sponge : SpongeRel) : MessageStep :=
  fun p claim next => Nonempty (RefusedRun H Q mem sponge p claim next)

def RunStep (H : Comp) (Q : Asked) (mem : Heap) (sponge : SpongeRel) : MessageStep :=
  fun p claim next => Nonempty (JoinedRun H Q mem sponge p claim next)

def Message (H : Comp) (Q : Asked) (mem : Heap) (sponge : SpongeRel) : MessageStep :=
  fun p claim next => (RunStep H Q mem sponge p claim next ∨
    AssignStep H Q mem sponge (Called mem sponge 34) p claim next) ∨ FailedStep H Q mem sponge p claim next

variable {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop}

theorem JoinedRun.msg {p next : Word} {claim : Dg} (r : JoinedRun H Q mem sponge p claim next) :
    r.advice.getD 4 0#64 = inputMsg mem p := by
  rw [r.read]
  exact (heapWords_getD mem p 9 2 (by decide)).1

theorem JoinedRun.sparse {p next : Word} {claim : Dg} (r : JoinedRun H Q mem sponge p claim next)
    (tables : OpTabBothOk mem (mem 14#64).1 (mem 14#64).2) :
    SparseLifted mem sponge (r.advice.getD 0 0#64) r.machine.ret :=
  r.machine.lift tables

namespace Run

/-- Keep the proof boundaries at the outputs of the actual fragments. -/
def factored : SemM Wire := do
  let p ← arg0W
  let remaining ← arg1W
  let advice ← cellsM p 9
  let base := idx advice 0
  let next := idx advice 1
  let slot := idx advice 2
  let cu := idx advice 3
  let msg := idx advice 4
  let bytes := idx advice 5
  let segs := idx advice 7
  let lastWords := idx advice 8
  let tx := headD (advice.drop 12)
  requireLtW cu (← k 200001)
  let z ← k 0
  let one ← k 1
  let (ro, at_, n, programAt, nacc, len, dataAt) ← parseM msg bytes one
  let (key, image, inputLen) ← layoutM p msg segs lastWords (idx advice 10) (idx advice 11) programAt nacc len dataAt z one
  let (changes, cells) ← executeM base one z segs inputLen cu (idx advice 17) image
  let claim ← effectsM p msg bytes n (idx advice 9) slot (idx advice 11) changes
    ro programAt nacc at_ cells (idx advice 6) (idx advice 17) z one key tx
  let after ← hashD (dwAt 2) claim
  let left ← remaining -w one
  sem_if (← neZeroW left) then do
    messageM (idx advice 16) next left after
  else do
    requireEqW next z
    return (← allocD after).fromHashPtr

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 12000 in
theorem factor : runOne = factored := by
  unfold runOne factored parseM layoutM executeM headerM effectsM refusalM
  evidence_bind

end Run

private theorem carry_eq {cs : List Word} (h : cs.length = 4) : (dgAt cs 0).words = cs := by
  rcases cs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩ <;> simp [dgAt, Dg.words] at h ⊢

set_option maxHeartbeats 2200000 in
theorem runOne_bwp (hs : IsComp H Q sponge) (hp : MlDsaBook.IsPerm sponge)
    (sub : ∀ c, C c → BoundedCall mem sponge c) (texts : Provides C 30 28 (TextOk mem sponge))
    (h25 : Provides C 25 4 (MessagePost H Q mem (Message H Q mem sponge)))
    (h44 : Provides C 44 4 (MessagePost H Q mem (Message H Q mem sponge))) :
    RegionBWP mem sponge C 4 runOne (MessagePost H Q mem (Message H Q mem sponge)) := by
  rw [Run.factor]
  intro V es a0 a1 cs arity h0 h1 hv
  have acc : (dwAt 2).v V = dgAt cs 0 :=
    Dg.ext (hv 0 (by decide)) (hv 1 (by decide)) (hv 2 (by decide)) (hv 3 (by decide))
  unfold Run.factored k
  refine (SemBWP.of_semWP (wp_arg0W _ (by wlt))).step ?_
  intro p _ _ _ ⟨_, _, _, bp, vp⟩
  have vp := vp.trans h0
  refine (SemBWP.of_semWP (wp_arg1W _ (by wlt))).step ?_
  intro remaining _ _ _ ⟨_, _, _, br, vr⟩
  have vr := vr.trans h1
  refine (bwp_cellsM_val rfl 9 (by wlt)).step ?_
  intro advice _ _ _ ⟨_, ba, la, va⟩
  dsimp only
  rw [vp] at va
  have atIx := idx_lt ba (by omega)
  have i0 := atIx 0
  have i1 := atIx 1
  have i2 := atIx 2
  have i3 := atIx 3
  have i4 := atIx 4
  have i5 := atIx 5
  have i6 := atIx 6
  have i17 := atIx 17
  have i7 := atIx 7
  have i8 := atIx 8
  have i9 := atIx 9
  have i10 := atIx 10
  have i11 := atIx 11
  have i16 := atIx 16
  have txLt := headD_lt' (drop_lt ba 12) (by simp [la])
  have val (i : Nat) (h : i < 18) : V (idx advice i).id = (vs V advice).getD i 0#64 := idx_v advice (by omega)
  bstep limit vlimit
  bstep cuTest cu
  rw [val 3 (by decide), vlimit] at cu
  bstep z vz
  bstep one vo
  refine (Run.parse_bwp (by wlt) (by wlt) (by wlt) vo).step ?_
  intro ⟨ro, at_, n, prog, nacc, len, dataAt⟩ _ _ _ ⟨_, bro, bat, vro, vat, bn, bg, bc, bl, bd, parsed⟩
  dsimp only at bro bat vro vat bn bg bc bl bd parsed ⊢
  rw [val 4 (by decide)] at vro
  rw [val 4 (by decide), val 5 (by decide)] at parsed
  refine (Run.layout_bwp sub (by wlt) (by wlt) (by wlt) (by wlt) (by wlt)
    (by wlt) bg bc bl bd (by wlt) (by wlt) vz vo).step ?_
  intro ⟨key, image, inputLen⟩ _ _ _ ⟨_, bk, bi, li, bil, ⟨layout⟩⟩
  dsimp only at bk bi li bil layout ⊢
  rw [vp, val 4 (by decide), val 7 (by decide), val 8 (by decide), val 10 (by decide), val 11 (by decide)] at layout
  refine (Run.execute_bwp hs sub (by wlt) (by wlt) (by wlt) (by wlt) bil
    (by wlt) (by wlt) bi li vo vz).step ?_
  intro ⟨changes, cells⟩ _ _ _ ⟨_, bch, bcell, exec⟩
  dsimp only at bch bcell exec ⊢
  rw [val 0 (by decide), val 7 (by decide), val 3 (by decide), val 17 (by decide)] at exec
  obtain ⟨machine, vcell⟩ := exec
  refine (Run.effects_bwp hs hp sub texts (by wlt) (by wlt) (by wlt) (by wlt) (by wlt)
    (by wlt) (by wlt) bch (by wlt) (by wlt) (by wlt) (by wlt) bcell (by wlt) (by wlt)
    (by wlt) (by wlt) vo (bk.mono (by omega)) (txLt.mono (by omega)) vz).step ?_
  intro claim _ _ _ ⟨_, bclaim, effects⟩
  rw [vp, val 4 (by decide), val 5 (by decide), val 9 (by decide), val 2 (by decide),
    val 11 (by decide), val 6 (by decide), val 17 (by decide), vro, vat, vcell,
    headD_v' (by simp [la]), show vs V (advice.drop 12) = (vs V advice).drop 12 by simp [vs]] at effects
  have node : Message H Q mem sponge a0 (claim.v V) (V (idx advice 1).id) := by
    rcases effects with ⟨success, effect⟩ | failure
    · obtain ⟨e⟩ := effect
      clear vcell
      rw [success] at machine
      exact .inl (.inl ⟨⟨vs V advice, va, val 1 (by decide), cu, V n.id, V prog.id, V nacc.id, V len.id,
        V dataAt.id, parsed, key.v V, vs V image, V inputLen.id, layout, V changes.id, machine, e⟩⟩)
    · obtain ⟨e⟩ := failure
      exact .inr ⟨⟨vs V advice, va, val 1 (by decide), cu, V n.id, V prog.id, V nacc.id, V len.id,
        V dataAt.id, parsed, key.v V, vs V image, V inputLen.id, layout, V changes.id, machine, e⟩⟩
  refine (hashD_bwp hs (dwAt_lt (by omega)) bclaim).step ?_
  intro after _ _ _ ⟨_, baft, answer⟩
  obtain ⟨vafter, asked⟩ := answer rfl
  rw [acc] at vafter asked
  refine (bwp_messageTail h25 h44 baft (by wlt) (by wlt) vo (by wlt) (by wlt) (by wlt) vz).weaken ?_
  intro ret _ _ _ ⟨_, _, tail⟩
  rw [vr, vafter] at tail
  have h := MessagePost.cons (left := a1) (ret := V ret.id) node asked tail
  rwa [carry_eq arity] at h

#assert_std_axioms JoinedRun.msg JoinedRun.sparse Run.factor runOne_bwp

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
