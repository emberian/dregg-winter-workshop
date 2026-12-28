-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.AgileWrapSound
import PanZk.Zkvm.BoundStateTrace
import PanZk.Zkvm.SolanaSquaredAgileEntryCredit
import PanZk.Zkvm.SolanaSquaredAgileStepBook

/-!
# A checked Agile wrapper and the entry it consumed

The wrapper trace supplies the inner statement, including the child's private
return pointer and remaining fuel. The second trace is checked against those
36 words. Its variable positions must agree with the wiring run of the very
proof selected by the wrapper.

Both traces are inputs to this check. Extracting traces from proof bytes is
separate. Inside Agile we keep the trace's mixed sponge relation so the
recursive verifier can use permutation ports. Only its eight-to-four
compressions are used by the entry contract.
-/

namespace PanZk.Zkvm.SolanaSquared.AgileWrap

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState PanZk.Zkvm.SemVmLinks PanZk.Zkvm.SemVmField192
open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SolanaSquared.Fold
open PanZk.Zkvm.SolanaSquared.BoundStateTrace
open PanZk.Zkvm.SolanaSquared.Contract (comp asked B)
open PanZk.Zkvm.SolanaSquared.RvCfgWrap (compression childStatement stated)
open PanZk.ZkLean.SemVmBook (Block64 Sponge64)
open PanZk.Zkvm.TransparentRun (Streams)
open PanZk.Zkvm.TransparentMachine (IsProof)
open PanZk.Zkvm.TransparentDuplex (realSponge)

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

abbrev Outer := Registered book RvCfgWrap.entryId
abbrev Inner := Registered Agile.agileBook Agile.entryId

theorem outer_compatible : Compatible book := by
  apply compatible_of (book.srcs.drop 9) rfl <;> kernel_decide

theorem inner_compatible : Compatible Agile.agileBook := by
  apply compatible_of (Agile.agileBook.srcs.drop 9) rfl <;> kernel_decide

/-- Check both descriptors with the emitted Agile program and entry before
using either. Both the selector lists and the embedded book digests matter. -/
def registerPair (D : Room → List Word) (src : Room → Source) : Option (Room → Inner) := do
  let a ← register Agile.agileBook Agile.entryId (D .step) (src .step)
  let b ← register Agile.agileBook Agile.entryId (D .upgrade) (src .upgrade)
  return fun | .step => a | .upgrade => b

theorem registerPair_sound {D : Room → List Word} {src : Room → Source} {ds : Room → Inner}
    (ok : registerPair D src = some ds) (k : Room) :
    (ds k).D = D k ∧ (ds k).src = src k ∧ (ds k).name = digest (D k) := by
  unfold registerPair at ok
  obtain ⟨a, ha, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨b, hb, ok⟩ := Option.bind_eq_some_iff.mp ok
  cases ok
  cases k
  · have r := register_sound ha
    exact ⟨r.1, r.2.1, r.2.2.1⟩
  · have r := register_sound hb
    exact ⟨r.1, r.2.1, r.2.2.1⟩

/-- Check a trace against the exact statement read from the caller’s heap.
No second copy of the proof streams is supplied. -/
def checkStatement (b : SemBook) (entry : Nat) (st : Nat → Word) (t : Trace) : Bool :=
  let T := state entry t
  ((List.range 36).all fun i => T.entry (entryWord 4 i) == st i) &&
    (T.entry entryWEn == BitVec.allOnes 64) &&
    decide ((stateEntryCircuit abi false).Sat T.entry) &&
    decide (T.RootCopy (stateEntryRecord abi false)) &&
    ((tableLanes T.tabs).all fun l => decide (l.1 ∈ b.srcs) &&
      decide ((SemReg.compile l.1).circuit.Sat l.2) && checkProducts192 (SemReg.compile l.1) l.2) &&
    links b T && hashes T

variable {S : Streams} {t : Trace} {mem : Heap}

/-- Transport the 31 variable values through the verified wiring. In
particular changing either local word 8 or 9 invalidates this comparison. -/
theorem replay_of_check {b : SemBook} {entry : Nat} {d : Registered b entry} {st : Nat → Word}
    (proof : IsProof d.child S)
    (same : ∀ i < 36, childStatement d.child S i = st i)
    (check : checkStatement b entry st t = true) : replay d S t = true := by
  simp only [checkStatement, replay, Bool.and_eq_true] at check ⊢
  obtain ⟨⟨⟨⟨⟨⟨words, en⟩, sat⟩, copy⟩, rows⟩, good⟩, hash⟩ := check
  refine ⟨⟨⟨⟨⟨⟨?_, en⟩, sat⟩, copy⟩, rows⟩, good⟩, hash⟩
  have atHeader (i : Nat) (hi : i < 36) :
      (state entry t).entry (entryWord 4 i) = S 0 (d.src.shape.places.header + i) :=
    (eq_of_beq (List.all_eq_true.mp words i (List.mem_range.mpr hi))).trans
      ((same i hi).symm.trans (d.selected S i hi))
  simp only [matchesEntry, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq]
  refine ⟨fun i hi => .inr (atHeader i hi), ?_⟩
  rintro ⟨i, w⟩ hw
  have hv : i ∈ varying 36 := by
    rw [← d.covers]
    exact List.mem_map.mpr ⟨(i,w), hw, rfl⟩
  have hi := List.mem_range.mp (List.mem_filter.mp hv).1
  exact (atHeader i hi).trans ((d.whole proof).wiring i w hw)

/-- Compression as an eight-word block. The trace remains the source of
the query set, including the records read by nested calls. -/
def hashBlock : Sponge64 := fun x =>
  let r := compression ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1⟩
    ⟨x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2⟩
  (r.a, r.b, r.c, r.d)

def queried (T : Trace) (x : Block64) : Prop :=
  ∃ r : Dg, T.spongeRel ([x.1, x.2.1, x.2.2.1, x.2.2.2.1,
    x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2] ++ r.words)

theorem trace_comp {T : Trace} (ok : hashes T = true) :
    IsComp (comp hashBlock) (asked (queried T)) T.spongeRel := by
  intro a b r hr
  have real := hashes_ok ok _ hr
  have e := spongeReal_append (inp := a.words ++ b.words) (out := r.words) rfl
    (spongeReal_of_length real (by simp [Dg.words]))
  exact ⟨congrArg (fun ws => dgAt ws 0) e, r, hr⟩

/-- Apply the region-19 contract directly to the mixed trace relation.
Replacing it by a relation allowing only 12-word records would exclude
the verifier calls of upgrades. -/
private theorem took {T : Trace} {r : SRec} (ok : hashes T = true)
    (run : BookSem Agile.agileBook mem T.spongeRel r)
    (ent : r.region = 19#64) (status : r.status = 0#64) :
    Agile.Took hashBlock (queried T) mem T.spongeRel r.carry r.ret := by
  cases run with
  | mk _ calls hruns hcalls =>
    obtain ⟨src, hsrc, hreg, hcl, rs, hret, _, hst, hfilt, hlog⟩ := hruns
    have he := Agile.agile_lookup Agile.entryId Agile.entrySrc rfl src hsrc (hreg.trans ent)
    subst src
    rw [← hret]
    exact Closing.meets_of_bwp Agile.entryId "ssq_agile" 1 8 Agile.entryProg
      (P := fun _ _ cs ret => Agile.Took hashBlock (queried T) mem T.spongeRel cs ret)
      (K := BookSem Agile.agileBook mem T.spongeRel)
      (fun _ _ _ _ _ _ _ _ hv => Agile.entry_bwp (trace_comp ok) hv)
      _ _ _ _ rs hcl (hst.trans status) fun qr hqr => ⟨hlog qr hqr, fun c hcr => hcalls c (by
        rw [← hfilt]
        exact List.mem_filterMap.mpr ⟨qr, hqr, hcr⟩)⟩

/-- A move, its exact query relation and the public fields of its parent. -/
structure Evidence (st : Nat → Word) (args : Dg) (t : Trace) : Prop where
  checked : hashes (state Agile.entryId t) = true
  run : BookSem Agile.agileBook (heapOf t.arena) (state Agile.entryId t).spongeRel (record t)
  before : dgAt (record t).carry 0 = dgS st preAt
  inputs : dgAt (record t).carry 4 = args
  commitment : args = chain (comp hashBlock) (Agile.termBlocks (heapOf t.arena))
  after : recAt (heapOf t.arena) (heapOf t.arena (record t).ret).1 = dgS st settledAt
  outputs : ∀ j < 17, spineWord (heapOf t.arena) (heapOf t.arena (record t).ret).2 j = st (outsAt + j)
  action : Agile.Took hashBlock (queried (state Agile.entryId t)) (heapOf t.arena)
    (state Agile.entryId t).spongeRel (record t).carry (record t).ret

/-- The outer proof supplies the inner proof through the installed verifier.
The trace check is against the child at cell six, even for the two private
words. No proof or run of the inner program is an input. -/
theorem checked_move {outer : Outer} {parent : Trace} (ds : Room → Inner) (args : Dg)
    (proof : IsProof outer.child S) (check : replay outer S parent = true)
    (pin : dgS (childStatement outer.child S) instAt =
      terms compression (ds .step).name (ds .upgrade).name args)
    (child : checkStatement Agile.agileBook Agile.entryId (statement (heapOf parent.arena)) t = true) :
    TermsCollision (heapOf parent.arena) (ds .step).name (ds .upgrade).name args ∨
    let k := roomOf (heapOf parent.arena)
    (∀ j, dgS (stated (heapOf parent.arena) 6#64) 0 = (ds j).name ↔ j = k) ∧
      (NameCollision (heapOf parent.arena) (ds k).D ∨
        ∃ U : Streams, IsProof (ds k).child U ∧ replay (ds k) U t = true ∧
          Realized Agile.agileBook Agile.entryId (childStatement (ds k).child U) (heapOf t.arena) (record t) ∧
          Evidence (childStatement outer.child S) args t) := by
  have p := realize outer_compatible proof check
  rcases registered_child p.run p.region p.ok (fun k => (ds k).D) (fun k => (ds k).child)
    (fun k => (ds k).desc) (fun k => (ds k).size) args (p.args.trans pin) with
    bad | ⟨unique, bad | ⟨U, hU, same, f⟩⟩
  · exact .inl bad
  · exact .inr ⟨unique, .inl bad⟩
  · have matched := replay_of_check (d := ds (roomOf (heapOf parent.arena))) hU same child
    have real := realize inner_compatible hU matched
    have raw := trace_run inner_compatible matched
    have good : hashes (state Agile.entryId t) = true := by
      simp only [replay, Bool.and_eq_true] at matched
      exact matched.2
    have move := took good raw real.region real.ok
    have inputs := real.args.trans f.inputs
    exact .inr ⟨unique, .inr ⟨U, hU, matched, real, good, raw,
      real.pre.trans (f.before.trans p.pre), inputs, inputs.symm.trans move.terms.1,
      real.post.trans (f.after.trans p.post),
      fun j hj => (real.outs j hj).trans ((f.outputs j hj).trans (p.outs j hj)), move⟩⟩

variable {st : Nat → Word} {args : Dg}

/-- The entire published leg in the parent, including nonce, slot, key
and instance, comes from this move's transaction. -/
theorem Evidence.published (e : Evidence st args t) :
    let m := heapOf t.arena
    ∃ g0 g1, (List.range 17).map (fun j => st (outsAt + j)) =
      Agile.outs g0 g1 (B m 8) (B m 9).a (B m 9).b (B m 10) (B m 11) := by
  obtain ⟨_, _, _, _, _, _, _, _, sel, _⟩ := e.action.moved
  obtain ⟨_, _, _, _, _, _, g0, g1, settled⟩ := sel.post
  refine ⟨g0, g1, List.ext_getElem (by rw [List.length_map, List.length_range, Agile.outs_length]; rfl) ?_⟩
  intro j hj hk
  simp only [List.length_map, List.length_range] at hj
  rw [List.getElem_map, List.getElem_range]
  exact (e.outputs j hj).symm.trans (settled.published.2 j _ (List.getElem?_eq_getElem hk))

theorem Evidence.init (e : Evidence st args t) (kind : (B (heapOf t.arena) 1).d = 0#64) :
    dgS st preAt = Dg.zero := e.before.symm.trans (e.action.init kind)

theorem Evidence.fund (e : Evidence st args t) (kind : (B (heapOf t.arena) 1).d = 1#64) :
    let m := heapOf t.arena
    Agile.Credit hashBlock (queried (state Agile.entryId t)) m (record t).carry (record t).ret
      (B m 9).c.toNat 0 0 (st (outsAt + 1)) (st (outsAt + 2)) ∧
    st (outsAt + 1) = (B m 9).c ∧ st (outsAt + 2) = 0#64 := by
  have credit := e.action.credits.1 kind
  obtain ⟨_, _, _, _, _, post, _⟩ := credit
  have a := (e.outputs 1 (by decide)).symm.trans (post.published.2 1 (B (heapOf t.arena) 9).c rfl)
  have b := (e.outputs 2 (by decide)).symm.trans (post.published.2 2 0#64 rfl)
  rw [a, b]
  exact ⟨e.action.credits.1 kind, rfl, rfl⟩

/-- Only the actual Step tag selects this rule. The room alone never
determines which private branch executed. -/
theorem Evidence.step (e : Evidence st args t) (kind : (B (heapOf t.arena) 1).d = 3#64) :
    ∃ impl p rounds u v, Agile.StepAccepted hashBlock (queried (state Agile.entryId t))
      (heapOf t.arena) (state Agile.entryId t).spongeRel (record t).carry (record t).ret
      impl p rounds (st (outsAt + 1)) (st (outsAt + 2)) u v := by
  obtain ⟨impl, p, rounds, g0, g1, u, v, ⟨opened, old⟩, settled, ran⟩ := e.action.step kind
  rw [(e.outputs 1 (by decide)).symm.trans (settled.published.2 1 g0 rfl),
      (e.outputs 2 (by decide)).symm.trans (settled.published.2 2 g1 rfl)]
  exact ⟨impl, p, rounds, u, v, opened, old, settled, ran.checked (trace_comp e.checked)⟩

private theorem sameDg {x y : Nat → Word} (same : ∀ i < 36, x i = y i)
    (i : Nat) (hi : i + 3 < 36) : dgS x i = dgS y i :=
  Dg.ext (same i (by omega)) (same (i+1) (by omega)) (same (i+2) (by omega)) (same (i+3) hi)

theorem Evidence.of_eq {st' : Nat → Word} (e : Evidence st args t)
    (same : ∀ i < 36, st i = st' i) : Evidence st' args t :=
  ⟨e.checked, e.run, e.before.trans (sameDg same preAt (by decide)), e.inputs, e.commitment,
    e.after.trans (sameDg same settledAt (by decide)),
    fun j hj => (e.outputs j hj).trans (same _ (by unfold outsAt; omega)), e.action⟩

def selected (out : Nat → Word) (i : Nat) := out (nameWords + i)

variable {out : Nat → Word} {pre post key tx inst reg : Dg} {d0 d1 nonce slot : Word}

/-- The public commitments, gains and transaction fields read by the
closing program identify these fields of the private move. -/
theorem Evidence.leg (e : Evidence (selected out) args t)
    (gain : Closing.Gains out pre post reg d0 d1) (place : Closing.Where out tx key inst nonce slot) :
    let m := heapOf t.arena
    dgAt (record t).carry 0 = pre ∧ recAt m (m (record t).ret).1 = post ∧
    (List.range 17).map (spineWord m (m (record t).ret).2) =
      Agile.outs d0 d1 tx nonce slot key inst ∧
    B m 8 = tx ∧ (B m 9).a = nonce ∧ (B m 9).b = slot ∧ B m 10 = key ∧ B m 11 = inst := by
  let m := heapOf t.arena
  obtain ⟨g0, g1, pub⟩ := e.published
  have fields : g0 = d0 ∧ g1 = d1 ∧ B m 8 = tx ∧ (B m 9).a = nonce ∧ (B m 9).b = slot ∧
      B m 10 = key ∧ B m 11 = inst := by
    let xs := Agile.outs g0 g1 (B m 8) (B m 9).a (B m 9).b (B m 10) (B m 11)
    change xs.getD 1 0#64 = d0 ∧ xs.getD 2 0#64 = d1 ∧ dgAt xs 3 = tx ∧
      xs.getD 7 0#64 = nonce ∧ xs.getD 8 0#64 = slot ∧ dgAt xs 9 = key ∧ dgAt xs 13 = inst
    unfold xs
    rw [← pub]
    exact ⟨gain.lamports, gain.amount, place.tx, place.nonce, place.slot, place.key, place.inst⟩
  refine ⟨e.before.trans gain.before, e.after.trans gain.after, ?_, fields.2.2⟩
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := fields
  rw [← pub]
  exact List.map_congr_left fun j hj => e.outputs j (List.mem_range.mp hj)

/-- Start at the actual successful child check in ClosingBook. The
registration and trace comparisons are finite. Neither proof is supplied
as a hypothesis. The active wrapper name and the registered terms are
the ones read by the closing program. -/
theorem checked_leg {base : Word} {parent : Trace} (outer : Outer) (ds : Room → Inner) (args : Dg)
    (call : Closing.Checked (BookSem Closing.closingBook mem (realSponge 12 0x1f)) mem base outer.name)
    (gain : Closing.Gains (Closing.outOf mem base) pre post
      (terms compression (ds .step).name (ds .upgrade).name args) d0 d1)
    (place : Closing.Where (Closing.outOf mem base) tx key inst nonce slot)
    (check : checkStatement book RvCfgWrap.entryId (selected (Closing.outOf mem base)) parent = true)
    (child : checkStatement Agile.agileBook Agile.entryId (statement (heapOf parent.arena)) t = true) :
    (TransparentMachine.readBy mem base.toNat ≠ outer.D ∧
      TransparentMachine.nameOf 12 (TransparentMachine.readBy mem base.toNat) =
        TransparentMachine.nameOf 12 outer.D) ∨
    TermsCollision (heapOf parent.arena) (ds .step).name (ds .upgrade).name args ∨
    let k := roomOf (heapOf parent.arena)
    (∀ j, dgS (stated (heapOf parent.arena) 6#64) 0 = (ds j).name ↔ j = k) ∧
      (NameCollision (heapOf parent.arena) (ds k).D ∨
        Evidence (selected (Closing.outOf mem base)) args t ∧
        let m := heapOf t.arena
        dgAt (record t).carry 0 = pre ∧ recAt m (m (record t).ret).1 = post ∧
        (List.range 17).map (spineWord m (m (record t).ret).2) = Agile.outs d0 d1 tx nonce slot key inst ∧
        B m 8 = tx ∧ (B m 9).a = nonce ∧ (B m 9).b = slot ∧ B m 10 = key ∧ B m 11 = inst) := by
  rcases Closing.checked_proof call outer.D outer.child outer.desc rfl with bad | ⟨s, proof, read⟩
  · exact .inl bad
  have same (i : Nat) (hi : i < 36) :
      childStatement outer.child s i = selected (Closing.outOf mem base) i := by
    have lt : i < outer.child.stated.length := by rw [outer.size]; exact hi
    have at_i := List.getElem?_eq_getElem lt
    unfold childStatement
    rw [List.getD_eq_getElem?_getD, at_i]
    exact (read i _ at_i).symm
  have replayed := replay_of_check (d := outer) proof same check
  rcases checked_move ds args proof replayed ((sameDg same instAt (by decide)).trans gain.terms) child with
    bad | ⟨unique, bad | ⟨_, _, _, _, e⟩⟩
  · exact .inr (.inl bad)
  · exact .inr (.inr ⟨unique, .inl bad⟩)
  · have moved := e.of_eq same
    exact .inr (.inr ⟨unique, .inr ⟨moved, moved.leg gain place⟩⟩)

/-- A mismatch at any position fails the replay, including the local
return and fuel, even if all published outputs match. -/
#tooth reject_statement : ∀ (b : SemBook) (entry : Nat) (i : Nat), i < 36 →
    t.entry (entryWord 4 i) ≠ st i → checkStatement b entry st t ≠ true := by
  intro b entry i hi bad check
  simp only [checkStatement, Bool.and_eq_true] at check
  exact bad (eq_of_beq (List.all_eq_true.mp check.1.1.1.1.1.1 i (List.mem_range.mpr hi)))

/-- The trace itself supplies each 50-word query, including permutations
in nested verifier calls. -/
#tooth reject_permutation : ∀ (b : SemBook) (entry : Nat) (io : List Word),
    (state entry t).spongeRel io → io.length = 50 → ¬ PermReal 12 io →
    checkStatement b entry st t ≠ true := by
  intro b entry io asked len bad check
  have ok : hashes (state entry t) = true := by
    simp only [checkStatement, Bool.and_eq_true] at check
    exact check.2
  exact bad (permReal_of_length (hashes_ok ok io asked) (by rw [len]; decide))

#assert_std_axioms reject_statement reject_permutation
#assert_std_axioms outer_compatible inner_compatible registerPair_sound replay_of_check trace_comp
  checked_move Evidence.published Evidence.init Evidence.fund Evidence.step Evidence.of_eq Evidence.leg checked_leg

end PanZk.Zkvm.SolanaSquared.AgileWrap
