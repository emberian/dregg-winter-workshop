-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tooth
import PanZk.Zkvm.AgileWrap
import PanZk.Zkvm.SolanaSquaredBook.RulesAccount
import PanZk.Zkvm.SolanaSquaredAgile

/-!
# What the Agile wrapper verified

An accepted entry has one checked child at cell 6. The registration fixes
both descriptor names and the child's four argument words. The alternatives
in `registered_child` give the differing inputs if a name or the registration
has a collision. There is no assumption of injectivity on arbitrary words.
-/

namespace PanZk.Zkvm.SolanaSquared.AgileWrap

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SolanaSquared.Fold
open PanZk.Zkvm.SolanaSquared.RvCfgWrap (CheckedChild stated copyOutsM_bwp compression childStatement)
open PanZk.Zkvm.TransparentMachine (machineBook ids has_of IsMachine Child describes nameOf readBy IsProof)
open PanZk.Zkvm.TransparentDuplex (realSponge)
open PanZk.Zkvm.TransparentRun (Streams)

set_option autoImplicit false
set_option maxRecDepth 1500
set_option maxHeartbeats 2000000

theorem layout :
    inner = BitVec.ofNat 64 Agile.entryId ∧ Agile.agileAbi = ⟨4, 17⟩ ∧
    nameWords = 4 ∧ preAt = 4 ∧ settledAt = 11 ∧ instAt = 15 ∧ outsAt = 19 ∧
    outsAt + Agile.agileAbi.nouts = 36 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Selection excludes both an unknown name and an ambiguous pair. -/
def Selects (shape step upgrade : Dg) : Prop :=
  (shape = step ∧ shape ≠ upgrade) ∨ (shape = upgrade ∧ shape ≠ step)

structure Binding (H : Comp) (Q : Asked) (step upgrade shape args key : Dg) : Prop where
  selects : Selects shape step upgrade
  pin : key = terms H step upgrade args
  pair : Q step upgrade
  domain : Q ⟨tag, 0#64, 0#64, 0#64⟩ (H step upgrade)
  instanceArgs : Q (H ⟨tag, 0#64, 0#64, 0#64⟩ (H step upgrade)) args

section
variable {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop}
  {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}

theorem bindM_bwp (hs : IsComp H Q sponge) {zero : W .u64} {shape args : DW}
    (hn : 10 ≤ n) (hz : zero.id < n) (z : V zero.id = 0#64)
    (hshape : shape.Lt n) (hargs : args.Lt n) :
    SemBWP mem sponge C V g true n es (bindM zero shape args) (fun _ m _ =>
      n ≤ m ∧ Binding H Q (recAt mem 2#64) (recAt mem 4#64) (shape.v V) (args.v V) ((dwAt 6).v V)) := by
  unfold bindM
  bstep p hp
  bfrag readD_bwp (by wlt) with step hstep
  bstep q hq
  bfrag readD_bwp (by wlt) with upgrade hup
  bfrag eqDM_bwp (by dlt) (by dlt) with a ha
  bfrag eqDM_bwp (by dlt) (by dlt) with b hb
  refine (SemBWP.of_semWP (wp_xorW (by wlt) (by wlt))).step ?_
  intro x _ _ _ ⟨_, _, _, hx⟩
  bstep ok hok
  bfrag hashD_bwp hs (by dlt) (by dlt) with pair hpair
  bstep t ht
  bfrag hashD_bwp hs (by dlt) (by dlt) with key hkey
  bfrag hashD_bwp hs (by dlt) (by dlt) with bound hbound
  refine (sameD_bwp (by dlt) (by dlt)).weaken ?_
  intro _ _ _ _ ⟨_, he⟩
  have ht' : DW.v V ⟨t, zero, zero, zero⟩ = ⟨tag, 0#64, 0#64, 0#64⟩ := Dg.ext ht z z z
  rw [hp] at hstep
  rw [hq] at hup
  rw [hx, ha, hb, BitVec.getLsbD_xor, maskOf_getLsbD_zero, maskOf_getLsbD_zero, hstep, hup] at hok
  rw [hstep, hup] at hpair
  rw [ht', hpair.1] at hkey
  rw [hkey.1] at hbound
  refine ⟨by omega, ?_, (he rfl).symm.trans hbound.1, hpair.2, hkey.2, hbound.2⟩
  by_cases left : shape.v V = recAt mem 2#64
  · by_cases right : shape.v V = recAt mem 4#64
    · rw [decide_eq_true left, decide_eq_true right] at hok
      contradiction
    · exact .inl ⟨left, right⟩
  · by_cases right : shape.v V = recAt mem 4#64
    · exact .inr ⟨right, left⟩
    · rw [decide_eq_false left, decide_eq_false right] at hok
      contradiction

/-- All child fields used by the bound account. Offsets 8 and 9 are local
return pointer and fuel, and can change between the two executions. -/
structure Forwarded (st : Nat → Word) (args pre post : Dg) (outs : Nat → Word) : Prop where
  region : st 0 = inner
  arg0 : st 1 = 0#64
  arg1 : st 2 = 0#64
  fuel : st 3 = 0x100000000#64
  ok : st 10 = 0#64
  inputs : dgS st instAt = args
  before : dgS st preAt = pre
  after : dgS st settledAt = post
  outputs : ∀ j < 17, st (outsAt + j) = outs j

def statement (mem : Heap) (i : Nat) := stated mem 6#64 (nameWords + i)

structure Wrapped (H : Comp) (Q : Asked) (C : SRec → Prop) (mem : Heap) (pre key : Dg) (ret : Word) : Prop where
  base : (mem 0#64).1 = 6#64
  checked : CheckedChild C mem 6#64
  binding : Binding H Q (recAt mem 2#64) (recAt mem 4#64) (dgS (stated mem 6#64) 0)
    (dgS (statement mem) instAt) key
  forwarded : Forwarded (statement mem) (dgS (statement mem) instAt) pre
    (recAt mem (mem ret).1) (spineWord mem (mem ret).2)

theorem entry_bwp (hs : IsComp H Q sponge) :
    SemBWP mem sponge C V ⟨10⟩ true 11 es entry (fun w _ _ =>
      Wrapped H Q C mem ((dwAt 2).v V) ((dwAt 6).v V) (V w.id)) := by
  unfold entry
  bstep zero hz
  bstep fuel hfuel
  bstep base hb
  bstep six hsix
  bstep ck hck
  bfrag childM_bwp (by wlt) with guest hguest
  obtain ⟨ge, gl, gc, gv⟩ := hguest
  bfrag fourM_bwp (by omega) _ _ with shape hshape
  bfrag fourM_bwp (by omega) _ _ with args hargs
  refine SemBWP.step (bindM_bwp hs (by omega) (by wlt) hz (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, pin⟩
  bstep region hinner
  bfrag wordM_bwp (by omega) _ with wEnt hwEnt
  bstep okEnt hokEnt
  bfrag wordM_bwp (by omega) _ with wA0 hwA0
  bstep okA0 hokA0
  bfrag wordM_bwp (by omega) _ with wA1 hwA1
  bstep okA1 hokA1
  bfrag wordM_bwp (by omega) _ with wFuel hwFuel
  bstep okFuel hokFuel
  bfrag wordM_bwp (by omega) _ with status hst
  bstep ok hok
  bfrag fourM_bwp (by omega) _ _ with pre hpre
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, epre⟩
  bfrag fourM_bwp (by omega) _ _ with post hpost
  bfrag allocD_bwp (by dlt) with root hroot
  bfrag copyOutsM_bwp _ _ (by omega) (by omega) with outs hout
  bstep ret er
  refine .pure fun _ _ _ => ?_
  have hbase : V base.1.id = (mem 0#64).1 := by simpa only [W.toConsPtr, hz] using hb.1
  have at6 := hck.trans hsix
  rw [at6] at ge gl gc gv
  rw [hshape, hargs, gv] at pin
  rw [gv] at hwEnt hwA0 hwA1 hwFuel hst hpre hpost
  simp only [gv, Nat.zero_add] at hout
  refine ⟨hbase.symm.trans at6, ⟨ge, gl, gc⟩, pin, ?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_⟩
  · exact hwEnt.symm.trans (hokEnt.trans hinner)
  · exact hwA0.symm.trans (hokA0.trans hz)
  · exact hwA1.symm.trans (hokA1.trans hz)
  · exact hwFuel.symm.trans (hokFuel.trans hfuel)
  · exact hst.symm.trans (hok.trans hz)
  · exact hpre.symm.trans (epre rfl)
  · dsimp only [W.fromConsPtr, W.fromHashPtr] at er ⊢
    rw [er]
    exact hpost.symm.trans hroot.symm
  · dsimp only [W.fromConsPtr] at er ⊢
    rw [er]
    intro j hj
    rw [statement, ← Nat.add_assoc]
    exact (hout j hj).symm

theorem book_ids : book.srcs.map (·.regionId) = List.range 10 := by
  show (machineBook.srcs ++ _).map (·.regionId) = _
  rw [List.map_append, ids]
  obtain ⟨e, _, _, _⟩ := semRegionC_no_slots RvCfgWrap.entryId "agile_wrap" 1 8 entry
  simp only [List.map_cons, List.map_nil, e]
  rfl

theorem installed : IsMachine book := by
  have h := has_of book 10 (by decide) book_ids
  exact ⟨h 0 _ rfl, h 1 _ rfl, h 2 _ rfl, h 3 _ rfl, h 4 _ rfl, h 5 _ rfl, h 6 _ rfl, h 7 _ rfl, h 8 _ rfl⟩

/-- Move the book's checked log into the postcondition before instantiating the
entry program, keeping the compiler's operation list opaque during elaboration. -/
private theorem entry_wp {p : SemM (W .u64)} {post : Word → Prop}
    (h : SemBWP mem sponge C V ⟨10⟩ true 11 es p (fun w _ _ => post (V w.id))) :
    SemWP V ⟨10⟩ true 11 es p (fun w _ final =>
      (∀ qr ∈ final.log, EnvLogOk mem sponge C qr) → post (V w.id)) :=
  ⟨fun l g b a st log => h.hold l g b a st log⟩

/-- The accepted outer entry fixes the child header and terms and forwards both roots
and the entire output spine. The only subcall is checked by the installed verifier. -/
theorem book_sound (hs : IsComp H Q sponge) (s : SRec)
    (run : BookSem book mem sponge s) (region : s.region = 9#64) (ok : s.status = 0#64) :
    Wrapped H Q (BookSem book mem sponge) mem (dgAt s.carry 0) (dgAt s.carry 4) s.ret := by
  have hentry := (has_of book 10 (by decide) book_ids 9
    (SemM.regionC RvCfgWrap.entryId "agile_wrap" 1 8 entry) rfl).unique
  cases run with
  | mk _ calls hruns hcalls =>
    obtain ⟨src, hsrc, hid, hclen, rs, hret, _, hstatus, hfilt, hlogOk⟩ := hruns
    have he := hentry src hsrc (hid.trans region)
    subst he
    obtain ⟨hc, _, _, _⟩ := semRegionC_no_slots RvCfgWrap.entryId "agile_wrap" 1 8 entry
    have hnc : (SemM.regionC RvCfgWrap.entryId "agile_wrap" 1 8 entry).ncarry = 8 := by rw [hc]
    rw [hnc] at hclen
    have hlog : ∀ qr ∈ (evalSrc (SemM.regionC RvCfgWrap.entryId "agile_wrap" 1 8 entry) s.arg0 s.arg1 s.fuelIn s.carry rs).log,
        EnvLogOk mem sponge (BookSem book mem sponge) qr := by
      intro qr hqr
      refine ⟨hlogOk qr hqr, fun c h => hcalls c ?_⟩
      rw [← hfilt]
      exact List.mem_filterMap.mpr ⟨qr, hqr, h⟩
    have key := (SemM.evalSrcC_wp RvCfgWrap.entryId "agile_wrap" 1 8 entry s.arg0 s.arg1 s.fuelIn s.carry hclen rs
      (fun ret log => (∀ qr ∈ log, EnvLogOk mem sponge (BookSem book mem sponge) qr) →
        Wrapped H Q (BookSem book mem sponge) mem (dgAt s.carry 0) (dgAt s.carry 4) ret)
      (fun V es₁ _ _ hvc _ => by
        apply entry_wp (post := Wrapped H Q (BookSem book mem sponge) mem
          (dgAt s.carry 0) (dgAt s.carry 4))
        have hd : ∀ j (_ : j + 3 < 8), DW.v V (dwAt (2 + j)) = dgAt s.carry j := fun j hj =>
          Dg.ext (hvc j (by omega)) (hvc (j + 1) (by omega)) (hvc (j + 2) (by omega)) (hvc (j + 3) (by omega))
        rw [← hd 0 (by decide), ← hd 4 (by decide)]
        exact entry_bwp hs)
      (hstatus.trans ok)).2 hlog
    rw [hret] at key
    exact key

private theorem compression_real :
    IsComp compression (fun a b => ∃ r : Dg, realSponge 12 0x1f (a.words ++ b.words ++ r.words))
      (realSponge 12 0x1f) := by
  intro a b r hr
  have e := SemVmLinks.spongeReal_append (inp := a.words ++ b.words) (out := r.words) rfl
    (SemVmLinks.spongeReal_of_length hr (by simp [Dg.words]))
  exact ⟨congrArg (fun ws => dgAt ws 0) e, r, hr⟩

/-- The room is selected by the verifier's output, never by a witness bit. -/
inductive Room where
  | step
  | upgrade
  deriving DecidableEq

/-- Recover the room from the wrapper's actual name comparison. A successful
entry also proves the opposite comparison has the opposite result. -/
def roomOf (mem : Heap) : Room :=
  if dgS (stated mem 6#64) 0 = recAt mem 2#64 then .step else .upgrade

def digest (D : List Word) := dgAt (nameOf 12 D) 0

def TermsCollision (mem : Heap) (step upgrade args : Dg) : Prop :=
  let a := recAt mem 2#64
  let b := recAt mem 4#64
  let x := dgS (statement mem) instAt
  (a, b, x) ≠ (step, upgrade, args) ∧ terms compression a b x = terms compression step upgrade args

def NameCollision (mem : Heap) (D : List Word) : Prop :=
  readBy mem 6 ≠ D ∧ nameOf 12 (readBy mem 6) = nameOf 12 D

private theorem transfer {s : SRec} {args : Dg} {D : List Word} {c : Child}
    (checked : CheckedChild (BookSem book mem (realSponge 12 0x1f)) mem 6#64)
    (name : dgS (stated mem 6#64) 0 = digest D)
    (hD : describes D c = true) (abi : c.stated.length = 36)
    (f : Forwarded (statement mem) args (dgAt s.carry 0)
      (recAt mem (mem s.ret).1) (spineWord mem (mem s.ret).2)) :
    NameCollision mem D ∨
      ∃ S : Streams, IsProof c S ∧ (∀ i < 36, childStatement c S i = statement mem i) ∧
        Forwarded (childStatement c S) args (dgAt s.carry 0)
        (recAt mem (mem s.ret).1) (spineWord mem (mem s.ret).2) := by
  rcases called_proof installed checked.even checked.low checked.run (D := D) name c hD with
    collision | ⟨S, proof, selected⟩
  · exact .inl collision
  refine .inr ⟨S, proof, ?_⟩
  have word (i : Nat) (hi : i < 36) :
      childStatement c S i = statement mem i := by
    have lt : i < c.stated.length := by rw [abi]; exact hi
    have at_i := List.getElem?_eq_getElem lt
    unfold childStatement
    rw [List.getD_eq_getElem?_getD, at_i]
    exact (selected i _ at_i).symm
  have four (i : Nat) (hi : i + 3 < 36) :
      dgS (childStatement c S) i = dgS (statement mem) i :=
    Dg.ext (word i (by omega)) (word (i + 1) (by omega)) (word (i + 2) (by omega)) (word (i + 3) hi)
  refine ⟨word, ?_⟩
  exact ⟨(word 0 (by decide)).trans f.region, (word 1 (by decide)).trans f.arg0,
    (word 2 (by decide)).trans f.arg1, (word 3 (by decide)).trans f.fuel,
    (word 10 (by decide)).trans f.ok, (four instAt (by decide)).trans f.inputs,
    (four preAt (by decide)).trans f.before, (four settledAt (by decide)).trans f.after,
    fun j hj => (word _ (by unfold outsAt; omega)).trans (f.outputs j hj)⟩

/-- The account pins both complete names, in order, and the actual child
arguments. The selected room is unique even when the two rooms have the
same statement. No output uses a default past the end of the selector list. -/
theorem registered_child {s : SRec}
    (run : BookSem book mem (realSponge 12 0x1f) s)
    (region : s.region = 9#64) (ok : s.status = 0#64)
    (D : Room → List Word) (c : Room → Child) (hD : ∀ k, describes (D k) (c k) = true)
    (abi : ∀ k, (c k).stated.length = 36) (args : Dg)
    (pin : dgAt s.carry 4 = terms compression (digest (D .step)) (digest (D .upgrade)) args) :
    TermsCollision mem (digest (D .step)) (digest (D .upgrade)) args ∨
    let k := roomOf mem
    (∀ j, dgS (stated mem 6#64) 0 = digest (D j) ↔ j = k) ∧
      (NameCollision mem (D k) ∨
        ∃ S : Streams, IsProof (c k) S ∧ (∀ i < 36, childStatement (c k) S i = statement mem i) ∧
          Forwarded (childStatement (c k) S) args (dgAt s.carry 0)
          (recAt mem (mem s.ret).1) (spineWord mem (mem s.ret).2)) := by
  have w := book_sound compression_real s run region ok
  by_cases eq : (recAt mem 2#64, recAt mem 4#64, dgS (statement mem) instAt) =
      (digest (D .step), digest (D .upgrade), args)
  · obtain ⟨ha, h⟩ := Prod.mk.inj eq
    obtain ⟨hb, hx⟩ := Prod.mk.inj h
    have pick := w.binding.selects
    rw [ha, hb] at pick
    have f := w.forwarded
    rw [hx] at f
    rcases pick with ⟨name, other⟩ | ⟨name, other⟩
    · apply Or.inr
      rw [roomOf, ha, ite_eq_left name]
      refine ⟨?_, transfer (s := s) w.checked name (hD .step) (abi .step) f⟩
      intro j
      cases j <;> simp [name, show digest (D .step) ≠ digest (D .upgrade) from name ▸ other]
    · apply Or.inr
      rw [roomOf, ha, ite_eq_right other]
      refine ⟨?_, transfer (s := s) w.checked name (hD .upgrade) (abi .upgrade) f⟩
      intro j
      cases j <;> simp [name, show digest (D .upgrade) ≠ digest (D .step) from name ▸ other]
  · exact .inl ⟨eq, w.binding.pin.symm.trans pin⟩

theorem Forwarded.disjoint {st : Nat → Word} {a p q a' p' q' : Dg} {o o' : Nat → Word}
    (f : Forwarded st a p q o) (k : RvCfgWrap.Kind) : ¬ RvCfgWrap.Forwarded k st a' p' q' o' := by
  intro h
  have e := f.region.symm.trans h.entry
  cases k <;> exact absurd e (by decide)

/-- An unequal published word rules out this successful wrapper run,
regardless of the terms, the descriptor and any hash collision. -/
#tooth reject_output : IsComp H Q sponge → ∀ {s : SRec},
    s.region = 9#64 → s.status = 0#64 → ∀ j < 17,
    statement mem (outsAt + j) ≠ spineWord mem (mem s.ret).2 j →
    ¬ BookSem book mem sponge s :=
  by
    intro hs s region ok j hj bad run
    exact bad ((book_sound hs s run region ok).forwarded.outputs j hj)

/-- Even if the caller recomputes the terms, a duplicate name is refused. -/
#tooth reject_duplicate : ∀ {s : SRec}, s.region = 9#64 → s.status = 0#64 →
    recAt mem 2#64 = recAt mem 4#64 → ¬ BookSem book mem (realSponge 12 0x1f) s := by
  intro s region ok same run
  have pick := (book_sound compression_real s run region ok).binding.selects
  rw [same] at pick
  rcases pick with ⟨a, b⟩ | ⟨a, b⟩ <;> exact b a

#tooth reject_unknown : ∀ {s : SRec}, s.region = 9#64 → s.status = 0#64 →
    dgS (stated mem 6#64) 0 ≠ recAt mem 2#64 →
    dgS (stated mem 6#64) 0 ≠ recAt mem 4#64 →
    ¬ BookSem book mem (realSponge 12 0x1f) s := by
  intro s region ok a b run
  rcases (book_sound compression_real s run region ok).binding.selects with ⟨e, _⟩ | ⟨e, _⟩
  · exact a e
  · exact b e

#tooth reject_terms : ∀ {s : SRec}, s.region = 9#64 → s.status = 0#64 →
    dgAt s.carry 4 ≠ terms compression (recAt mem 2#64) (recAt mem 4#64) (dgS (statement mem) instAt) →
    ¬ BookSem book mem (realSponge 12 0x1f) s :=
  by
    intro s region ok wrong run
    exact wrong (book_sound compression_real s run region ok).binding.pin

end

#assert_std_axioms layout bindM_bwp entry_bwp installed book_sound registered_child
  Forwarded.disjoint reject_output reject_duplicate reject_unknown reject_terms

end PanZk.Zkvm.SolanaSquared.AgileWrap
