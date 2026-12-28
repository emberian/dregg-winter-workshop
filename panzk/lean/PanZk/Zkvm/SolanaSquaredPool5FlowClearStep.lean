-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredPool5FlowClearRoute

/-! Execute the account and pool updates for a specified aggregate.
Only the parent below the admission and Machine checks supplies this sum.
This intermediate computation has no authority to accept a leg. -/

namespace PanZk.Zkvm.SolanaSquared.Pool5FlowClear

open PanZk.Zkvm.SemBookWP (Heap)
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SolanaSquared.Fold
open PanZk.Zkvm.SolanaSquared.DirectoryIndex
open PanZk.Zkvm.TransparentDuplex (realSponge)
open PanZk.Pool.FlowCurve (FlowStepSchedule)
open PanZk.WitnessedCall.Text (ksOf lanesOf perm_lane lanesOf_ksOf)
open PanZk.Zkvm.SemVmRegionsEmit (sponge64InitState)

set_option autoImplicit false

def permute (a : List Word) : List Word :=
  (List.range 25).map (lanesOf (Dsig.Emit.keccakP12 (ksOf a)))

theorem permute_ok : IsPerm permute (realSponge 12 0x1f) := by
  intro a b ha hb h
  rw [isPerm_real 12 0x1f a b ha hb h]
  unfold keccakPerm permute
  apply List.map_congr_left
  intro i hi
  exact perm_lane _ _ (fun j hj => by
    simp only [hj, ite_true]; exact (lanesOf_ksOf a j hj).symm) i (List.mem_range.mp hi)

def compress (a b : Dg) : Dg :=
  let state := sponge64InitState 0x1f fun i => (a.words ++ b.words).getD i 0
  dgAt (permute ((List.range 25).map state)) 0

def requests : Book.Asked :=
  fun a b => ∃ r : Dg, realSponge 12 0x1f (a.words ++ b.words ++ r.words)

theorem compress_ok : IsComp compress requests (realSponge 12 0x1f) := by
  intro a b r hr
  have e := SemVmLinks.spongeReal_append (inp := a.words ++ b.words) (out := r.words) rfl
    (SemVmLinks.spongeReal_of_length hr (by simp [Dg.words]))
  let state := sponge64InitState 0x1f fun i => (a.words ++ b.words).getD i 0
  let w := (List.range 25).map state
  have agree (j : Nat) (hj : j < 25) : state j = lanesOf (ksOf w) j := by
    rw [lanesOf_ksOf w j hj]
    simp [w, List.getD_eq_getElem?_getD, hj]
  have h : SemVmLinks.spongeOutOf 12 0x1f (a.words ++ b.words) =
      (List.range 4).map (lanesOf (Dsig.Emit.keccakP12 (ksOf w))) := by
    apply List.map_congr_left
    intro i hi
    exact perm_lane state _ agree i (Nat.lt_trans (List.mem_range.mp hi) (by decide))
  exact ⟨congrArg (fun ws => dgAt ws 0) (e.trans h), r, hr⟩

def windowOK (x : SpanHistory.Joint.Opening) (seq : Word) : Bool :=
  SpanHistory.Joint.shape x &&
    decide (x.first.toNat ≤ seq.toNat ∧ seq.toNat < x.past.toNat ∧
      ((x.mode = 1 ∧ 1 ≤ x.sealLog.toNat ∧ x.encryption ≠ Dg.zero) ∨ x.mode = 2))

def frameOK (p : Prior) (mem : Heap) : Bool :=
  let f := frameAt mem
  let l := p.ladder
  decide (f.inst = p.joint.installed ∧ f.account = p.account ∧ f.slot = p.slot ∧
    f.terms.key = p.vk ∧ f.terms.venue = p.venue ∧ f.terms.asset = p.asset ∧
    f.terms.wideDesc = Dg.zero ∧ f.terms.pool5Desc ≠ Dg.zero ∧
    f.terms.pool5Desc ≠ f.terms.selfDesc ∧ p.account ≠ p.venue ∧
    recAt mem 0 = p.tx ∧ (mem 6#64).1 = p.nonce ∧ mem 25 = (p.joint.epoch, p.seq) ∧
    recAt mem 26 = p.joint.flow ∧ mem 28 = (l.base, l.step) ∧ mem 29 = (l.size, l.most))

def reserveAt (mem : Heap) := ((mem 24#64).1.toNat, (mem 24#64).2.toNat)

structure Effect where
  chosenRoute : Route
  digest : Dg
  post : Dg
  result : Result

def Effect.outputs (e : Effect) (p : Prior) (mem : Heap) :=
  output (frameAt mem) p.tx p.joint.flow p.nonce e.result.movement

/-- The projection read by Closing. Vary the descriptor, invocation and
return fields freely here. This does not manufacture a VM execution. -/
def Effect.record (e : Effect) (p : Prior) (mem : Heap) (fixed : Nat → Word) : Nat → Word :=
  fun i =>
    if i < 8 then fixed i
    else if i < 12 then p.pre.words.getD (i - 8) 0
    else if i < 15 then fixed i
    else (e.post.words ++ p.terms.words ++ e.outputs p mem).getD (i - 15) 0

theorem record_ok (e : Effect) (p : Prior) (mem : Heap) (fixed : Nat → Word)
    (asset : p.asset = (frameAt mem).terms.asset) (nz : p.joint.flow ≠ Dg.zero) :
    outputCheck (e.record p mem fixed) (frameAt mem) p.tx p.joint.flow p.nonce p.asset
      p.terms p.pre e.post e.result.movement = true := by
  exact decide_eq_true ⟨asset, nz, rfl, rfl, rfl, rfl⟩

def Effect.poolAfter (e : Effect) (p : Prior) (data : Dg) :=
  poolCommit compress (e.chosenRoute.execution p data).1

def replayAt (p : Prior) (mem : Heap) (data : Dg) (s : FlowStepSchedule) (r : Route) :=
  replayState compress permute mem (frameAt mem) (beforeAt mem) p.terms p.pre (orderRows mem permute)
    (editsAt mem permute) p.ladder s r.idx (r.execution p data).2

/-- During a standalone replay also check the intermediate digests,
even before the order verifier supplies the proof of the fields. -/
def digestFrom (mem : Heap) : Dg → List SRec → Option Dg
  | prev, [] => some prev
  | prev, r :: rs =>
    let next := chainFrom compress prev (fields mem r)
    if recAt mem r.ret = next then digestFrom mem next rs else none

theorem digestFrom_eq (mem : Heap) (prev : Dg) (rs : List SRec) {d : Dg}
    (h : digestFrom mem prev rs = some d) :
    chainFrom compress prev (rs.flatMap (fields mem)) = d := by
  induction rs generalizing prev with
  | nil => exact Option.some.inj h
  | cons r rs ih =>
    rw [digestFrom] at h
    obtain ⟨_, rest⟩ := guards_passed h
    rw [List.flatMap_cons, chainFrom, List.foldl_append]
    exact ih _ rest

def step (book : List UInt8) (p : Prior) (mem : Heap) (data : Dg) (s : FlowStepSchedule) :
    Option Effect :=
  if fitsArena mem && frameOK p mem && windowOK p.joint p.seq && validPool compress book p data &&
      openedTable mem permute then
    (route p data (reserveAt mem) s).bind fun r =>
      if routeCheck compress p mem s r data then
        (replayAt p mem data s r).bind fun out =>
          if balanced p data r out.2.2 &&
              decide (digestFrom mem Dg.zero (orderRows mem permute) = some out.1) then
            some ⟨r, out.1, out.2.1, out.2.2⟩ else none
      else none
  else none

structure Applied (book : List UInt8) (p : Prior) (mem : Heap) (data : Dg) (s : FlowStepSchedule)
    (e : Effect) : Prop where
  arena : fitsArena mem = true
  frame : frameOK p mem = true
  window : windowOK p.joint p.seq = true
  venue : validPool compress book p data = true
  old : openedTable mem permute = true
  selected : route p data (reserveAt mem) s = some e.chosenRoute
  priced : routeCheck compress p mem s e.chosenRoute data = true
  replayed : replayAt p mem data s e.chosenRoute = some (e.digest, e.post, e.result)
  digest : Book.chain compress ((orderRows mem permute).flatMap (fields mem)) = e.digest
  money : e.result.movement.d0 + (e.chosenRoute.delta p data).1 + p.fee.toNat = 0
  goods : e.result.movement.d1 + (e.chosenRoute.delta p data).2 = 0

theorem applied {book : List UInt8} {p : Prior} {mem : Heap} {data : Dg} {s : FlowStepSchedule}
    {e : Effect} (h : step book p mem data s = some e) : Applied book p mem data s e := by
  unfold step at h
  obtain ⟨guards, h⟩ := guards_passed h
  simp only [Bool.and_eq_true] at guards
  obtain ⟨⟨⟨⟨arena, frame⟩, window⟩, venue⟩, old⟩ := guards
  obtain ⟨r, pick, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨priced, h⟩ := guards_passed h
  obtain ⟨⟨dg, post, res⟩, rep, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨bal, h⟩ := guards_passed h
  cases Option.some.inj h
  obtain ⟨conserved, dgEq⟩ := Bool.and_eq_true_iff.mp bal
  obtain ⟨money, goods⟩ := of_decide_eq_true conserved
  exact ⟨arena, frame, window, venue, old, pick, priced, rep,
    digestFrom_eq _ _ _ (of_decide_eq_true dgEq), money, goods⟩

#assert_std_axioms permute_ok compress_ok record_ok digestFrom_eq applied

end PanZk.Zkvm.SolanaSquared.Pool5FlowClear
