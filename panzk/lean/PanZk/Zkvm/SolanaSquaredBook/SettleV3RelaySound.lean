-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.SettleV3Relay
import PanZk.Zkvm.SolanaSquaredFoldSound

/-!
# The public frame of a registered binary receipt

From the actual entry's BookSem derivation to a child accepted by the
transparent machine. The concrete disjunct for a descriptor collision
is retained. Descriptor registration, extraction of a committed trace,
and the child books' application theorems are separate obligations.
-/
namespace PanZk.Zkvm.SolanaSquared.Book.Relay

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.TransparentRun (heapStream Streams)
open PanZk.Zkvm.TransparentMachine (IsMachine has_of machineBook ids describes nameOf readBy Child IsProof)
open PanZk.Zkvm.TransparentDuplex (realSponge)
open PanZk.Zkvm.SolanaSquared.Fold (dgS nameWords preAt settledAt instAt outsAt wordM_bwp fourM_bwp)

set_option autoImplicit false

/-- The fixed words and the choice of descriptor are one check. -/
structure Header (pins : Pins) (s : Nat → Word) : Prop where
  selected : (s nameWords = 0#64 ∧ dgS s 0 = pins.room) ∨
             (s nameWords = 9#64 ∧ dgS s 0 = pins.span)
  arg0 : s (nameWords + 1) = 0#64
  arg1 : s (nameWords + 2) = 0#64
  fuel : s (nameWords + 3) = 4294967296#64
  ok : s (nameWords + 10) = 0#64

/-- Frame in SSQVKS03 order. -/
def frame (vault pre post : Dg) (outs : List Word) := vault.words ++ pre.words ++ post.words ++ outs

def result (mem : Heap) (pre vault : Dg) (ret : Word) : List Word :=
  frame vault pre (recAt mem (mem ret).1) ((List.range 20).map (spineWord mem (mem ret).2))

def project (s : Nat → Word) : List Word :=
  frame (dgS s instAt) (dgS s preAt) (dgS s settledAt) ((List.range 20).map fun i => s (outsAt + i))

/-- The exact ordering of the 32 words the last proof presents to the vault. -/
theorem project_order (s : Nat → Word) :
    project s = LastProofSteps.Shown.custody.order.map s := by rfl

def out (mem : Heap) := (mem 4#64).2

structure Checked (pins : Pins) (mem : Heap) (C : SRec → Prop) (pre vault : Dg) (ret : Word) : Prop where
  call : ∃ f f', C ⟨0#64, 0#64, 0#64, f, out mem, f', 0#64, []⟩
  header : Header pins (heapStream mem (out mem))
  words : result mem pre vault ret = project (fun i => heapStream mem (out mem) (nameWords + i))

section Entry
variable {pins : Pins} {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop}
  {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt} {p zero : W .u64}

private theorem outputs_bwp (hp : p.id < n) (hz : zero.id < n) (i count : Nat) :
    SemBWP mem sponge C V g true n es (outputs p zero i count) (fun o m _ =>
      n ≤ m ∧ o.id < m ∧ ∀ j, j < count →
        spineWord mem (V o.id) j = heapStream mem (V p.id) (nameWords + outsAt + (i + j))) := by
  induction count generalizing i n es with
  | zero => exact .pure fun _ _ _ => ⟨Nat.le_refl _, hz, by simp⟩
  | succ k ih =>
    rw [outputs]
    bfrag wordM_bwp hp _ with w hw
    bfrag ih (by omega) (by omega) (i+1) with tail ht
    bstep cell hc
    refine .pure fun _ _ _ => ⟨by omega, by wlt, fun j hj => ?_⟩
    dsimp only [W.fromConsPtr]
    cases j with
    | zero => simp only [spineWord, spinePtr, hc, hw, Nat.add_zero]
    | succ j =>
      have step : ∀ a, spinePtr mem (V cell.id) (a+1) = spinePtr mem (V tail.id) a := by
        intro a
        induction a with
        | zero => simp [spinePtr, hc]
        | succ a h => exact congrArg (fun t => (mem t).2) h
      rw [show i + j.succ = i + 1 + j by omega]
      simpa only [spineWord, step] using ht j (by omega)

private theorem header_bwp (hn : 10 ≤ n) (hp : p.id < n) (hz : zero.id < n) (hv : V zero.id = 0#64) :
    SemBWP mem sponge C V g true n es (checkHeader pins p zero) (fun _ m _ =>
      n ≤ m ∧ Header pins (heapStream mem (V p.id))) := by
  unfold checkHeader
  bfrag wordM_bwp hp _ with e he
  bstep direct hd
  bstep nine h9
  bstep tag ht
  bstep _u heq
  bfrag Fold.keysM_bwp (some pins.room) (by show 10 ≤ _; omega) with room hr
  bfrag Fold.keysM_bwp (some pins.span) (by show 10 ≤ _; omega) with span hs
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with expected hx
  bfrag fourM_bwp (by wlt) 0 0 with actual ha
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, hm⟩
  bstep fuel hf
  bfrag wordM_bwp (by wlt) _ with a h1
  bstep _u1 ha1
  bfrag wordM_bwp (by wlt) _ with b h2
  bstep _u2 ha2
  bfrag wordM_bwp (by wlt) _ with f h3
  bstep _u3 ha3
  bfrag wordM_bwp (by wlt) _ with status h10
  refine (SemBWP.of_semWP (wp_requireEqW (by wlt) (by wlt))).weaken ?_
  intro _ _ _ _ ⟨_, _, ho⟩
  refine ⟨by omega, ?_, h1.symm.trans (ha1.trans hv), h2.symm.trans (ha2.trans hv),
    h3.symm.trans (ha3.trans hf), h10.symm.trans ((ho rfl).trans hv)⟩
  have name := ha.symm.trans ((hm rfl).trans hx)
  rw [ht, hv, h9] at heq
  rw [hr, hs] at name
  by_cases d : (V direct.id).getLsbD 0 = true
  · exact .inl ⟨he.symm.trans (by simpa only [ite_eq_left d] using heq), by simpa only [ite_eq_left d, Option.getD_some] using name⟩
  · exact .inr ⟨he.symm.trans (by simpa only [ite_eq_right d] using heq), by simpa only [ite_eq_right d, Option.getD_some] using name⟩

private theorem entry_bwp :
    SemBWP mem sponge C V ⟨10⟩ true 11 es (entry pins) (fun r _ _ =>
      Checked pins mem C ((dwAt 2).v V) ((dwAt 6).v V) (V r.id)) := by
  unfold entry
  dsimp only [W.fromHashPtr, W.fromConsPtr]
  bstep z hz
  refine SemBWP.step (Fold.childM_bwp (by wlt)) ?_
  intro ptr _ _ _ ⟨_, _, _, _, call, hptr⟩
  refine SemBWP.step (header_bwp (by omega) (by wlt) (by wlt) hz) ?_
  intro _ _ _ _ ⟨_, hh⟩
  bfrag fourM_bwp (by wlt) nameWords preAt with pre hpre
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, ep⟩
  bfrag fourM_bwp (by wlt) nameWords instAt with vault hv
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, ev⟩
  bfrag fourM_bwp (by wlt) nameWords settledAt with post hpost
  bfrag allocD_bwp (by dlt) with root hr
  bfrag outputs_bwp (by wlt) (by wlt) 0 20 with tail ht
  bstep ret hret
  simp only [hz, BitVec.zero_add] at hptr call
  refine .pure fun _ _ _ => ⟨call, by rwa [hptr] at hh, ?_⟩
  simp only [result, project, hret, hr, hpost, ← ep rfl, ← ev rfl, hpre, hv, hptr]
  have ho : (List.range 20).map (spineWord mem (V tail.id)) =
      (List.range 20).map (fun i => heapStream mem (out mem) (nameWords + (outsAt + i))) := by
    apply List.map_congr_left
    intro i hi
    simpa only [Nat.zero_add, Nat.add_assoc, hptr, out] using ht i (List.mem_range.mp hi)
  rw [ho]
  rfl

end Entry

private theorem numbers (pins : Pins) : (book pins).srcs.map (·.regionId) = List.range 10 := by
  show (machineBook.srcs ++ [source pins]).map (·.regionId) = _
  rw [List.map_append, ids]
  obtain ⟨h, _, _, _⟩ := semRegionC_no_slots 9 "ssq_relay" 1 8 (entry pins)
  simp only [List.map_cons, List.map_nil, source, h]
  rfl

theorem installed (pins : Pins) : IsMachine (book pins) := by
  have key := has_of (book pins) 10 (by decide) (numbers pins)
  exact ⟨key 0 _ rfl, key 1 _ rfl, key 2 _ rfl, key 3 _ rfl, key 4 _ rfl, key 5 _ rfl, key 6 _ rfl, key 7 _ rfl, key 8 _ rfl⟩

attribute [local irreducible] entry in
theorem checked {pins : Pins} {mem : Heap} {sponge : SpongeRel} {r : SRec}
    (run : BookSem (book pins) mem sponge r) (reg : r.region = 9#64) (ok : r.status = 0#64) :
    Checked pins mem (BookSem (book pins) mem sponge) (dgAt r.carry 0) (dgAt r.carry 4) r.ret := by
  have key := has_of (book pins) 10 (by decide) (numbers pins)
  cases run with
  | mk _ calls hruns hcalls =>
    obtain ⟨src, hsrc, hid, hlen, rs, hret, _, hstatus, hfilt, hlog⟩ := hruns
    have he : src = source pins := key 9 _ rfl src hsrc (hid.trans reg)
    subst he
    obtain ⟨h, _, _, _⟩ := semRegionC_no_slots 9 "ssq_relay" 1 8 (entry pins)
    have hc : (source pins).ncarry = 8 := by unfold source; rw [h]
    rw [hc] at hlen
    let C := BookSem (book pins) mem sponge
    have log : ∀ q ∈ (evalSrc (source pins) r.arg0 r.arg1 r.fuelIn r.carry rs).log,
        EnvLogOk mem sponge C q := fun q hq =>
      ⟨hlog q hq, fun c v => hcalls c (by rw [← hfilt]; exact List.mem_filterMap.mpr ⟨q, hq, v⟩)⟩
    have res := (SemM.evalSrcC_wp 9 "ssq_relay" 1 8 (entry pins) r.arg0 r.arg1 r.fuelIn r.carry hlen rs
      (fun ret l => (∀ q ∈ l, EnvLogOk mem sponge C q) →
        Checked pins mem C (dgAt r.carry 0) (dgAt r.carry 4) ret)
      (fun V es _ _ hvc _ => ⟨fun hn hg hv ha hs hf => by
        have hp : DW.v V (dwAt 2) = dgAt r.carry 0 := Dg.ext (hvc 0 (by decide)) (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide))
        have hk : DW.v V (dwAt 6) = dgAt r.carry 4 := Dg.ext (hvc 4 (by decide)) (hvc 5 (by decide)) (hvc 6 (by decide)) (hvc 7 (by decide))
        exact ((entry_bwp (C := C) (sponge := sponge) (mem := mem) (V := V) (pins := pins) (es := es)).weaken
          (Q := fun o _ _ => Checked pins mem C (dgAt r.carry 0) (dgAt r.carry 4) (V o.id))
          (fun _ _ _ _ e => by rwa [hp, hk] at e)).hold hn hg hv ha hs hf⟩)
      (hstatus.trans ok)).2 log
    unfold source at hret
    rw [hret] at res
    exact res

/-- Registration fixes a concrete checked descriptor and the contiguous
39 statement words selected by TransparentMachine.childOf. -/
structure Registered where
  descriptor : List Word
  child : Child
  header : Nat
  valid : describes descriptor child = true
  stated : child.stated = (List.range 39).map (header + ·)

def Registered.name (d : Registered) : Dg := dgS (fun j => (nameOf 12 d.descriptor).getD j 0#64) 0

def Collision (mem : Heap) (d : Registered) : Prop :=
  readBy mem 0 ≠ d.descriptor ∧ nameOf 12 (readBy mem 0) = nameOf 12 d.descriptor

def Accepted (d : Registered) (tag : Word) (words : List Word) : Prop :=
  ∃ S : Streams, IsProof d.child S ∧
    S 0 d.header = tag ∧ S 0 (d.header + 1) = 0#64 ∧ S 0 (d.header + 2) = 0#64 ∧
    S 0 (d.header + 3) = 4294967296#64 ∧ S 0 (d.header + 10) = 0#64 ∧
    words = LastProofSteps.Shown.custody.order.map (fun i => S 0 (d.header + i))

private theorem read_child {pins : Pins} {mem : Heap} {dom : UInt8} {pre vault : Dg} {ret tag : Word}
    (h : Checked pins mem (BookSem (book pins) mem (realSponge 12 dom)) pre vault ret)
    (d : Registered) (he : heapStream mem (out mem) nameWords = tag)
    (hn : dgS (heapStream mem (out mem)) 0 = d.name) :
    Collision mem d ∨ Accepted d tag (result mem pre vault ret) := by
  have hname : dgS (heapStream mem (0#64 + out mem)) 0 = d.name := by rw [BitVec.zero_add]; exact hn
  rcases Fold.called_proof (installed pins) (base := 0#64) (out := out mem) (by decide) (by decide)
      h.call hname d.child d.valid with bad | ⟨S, hs, copy⟩
  · exact .inl bad
  rw [BitVec.zero_add] at copy
  have same (i : Nat) (hi : i < 39) :
      heapStream mem (out mem) (nameWords + i) = S 0 (d.header + i) :=
    copy i _ (by simp [d.stated, hi])
  refine .inr ⟨S, hs, ?_, (same 1 (by decide)).symm.trans h.header.arg0,
    (same 2 (by decide)).symm.trans h.header.arg1, (same 3 (by decide)).symm.trans h.header.fuel,
    (same 10 (by decide)).symm.trans h.header.ok, ?_⟩
  · simpa using (same 0 (by decide)).symm.trans he
  · rw [h.words, project_order]
    exact List.map_congr_left fun i hi => same i (LastProofSteps.Shown.custody_covers.2.2.2 i hi).1

/-- Under no descriptor-hash collision (`¬ Collision mem d`), a checked relay run selecting `d`
directly establishes `Accepted d tag`. -/
theorem accepted_of_checked {pins : Pins} {mem : Heap} {dom : UInt8} {pre vault : Dg} {ret tag : Word}
    (h : Checked pins mem (BookSem (book pins) mem (realSponge 12 dom)) pre vault ret)
    (d : Registered) (he : heapStream mem (out mem) nameWords = tag)
    (hn : dgS (heapStream mem (out mem)) 0 = d.name) (clear : ¬ Collision mem d) :
    Accepted d tag (result mem pre vault ret) :=
  (read_child h d he hn).resolve_left clear

/-- A successful relay run under the installed descriptor pair accepts
one of those two proofs, with exactly the vault's public words. -/
theorem relay_sound (room span : Registered) {mem : Heap} {dom : UInt8} {r : SRec}
    (run : BookSem (book ⟨room.name, span.name⟩) mem (realSponge 12 dom) r)
    (reg : r.region = 9#64) (ok : r.status = 0#64) :
    let words := result mem (dgAt r.carry 0) (dgAt r.carry 4) r.ret
    (Collision mem room ∨ Accepted room 0#64 words) ∨ (Collision mem span ∨ Accepted span 9#64 words) := by
  have h := checked run reg ok
  rcases h.header.selected with ⟨e, n⟩ | ⟨e, n⟩
  · exact .inl (read_child h room e n)
  · exact .inr (read_child h span e n)

#tooth wrong_branch_refused : ∀ (pins : Pins) (s : Nat → Word), Header pins s →
    s nameWords = 9#64 → dgS s 0 ≠ pins.span → False := by
  intro pins s h he hn
  rcases h.selected with ⟨e, _⟩ | ⟨_, e⟩
  · exact (by decide : (0#64 : Word) ≠ 9#64) (e.symm.trans he)
  · exact hn e

#assert_std_axioms project_order installed checked accepted_of_checked relay_sound wrong_branch_refused

end PanZk.Zkvm.SolanaSquared.Book.Relay
