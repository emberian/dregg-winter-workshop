-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.BoundStateTrace
import PanZk.Zkvm.SolanaSquaredPool5FlowClearTransition
import PanZk.Zkvm.SolanaSquaredBook.SettleV3RelayRegistry
import PanZk.Zkvm.SolanaSquaredClosingBound
import PanZk.Zkvm.SolanaSquaredPool5ShieldSound

/-!
# The two-note Shield program in the bound closing lane

record_pool5_shield records both the entry-zero Shield and its entry-nine
wrapper. The former takes the raw v5 digest. The latter commits to that
digest and the inner descriptor. The account commits to the outer descriptor,
the wrapper terms and the asset. Step checks the payer signature.
-/

namespace PanZk.Zkvm.SolanaSquared.Pool5Shield

open PanZk.Zkvm.SemBookWP (Heap)
open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SemVmLinks (Trace heapOf)
open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SolanaSquared.Fold
open PanZk.Zkvm.TransparentRun (Streams)
open PanZk.Zkvm.TransparentMachine (IsProof readBy)
open PanZk.Zkvm.TransparentDuplex (realSponge)
open RvCfgWrap (childStatement)
open BoundStateTrace

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

def shapeName : Dg := ⟨7772452073725727521, 11941383739845023391, 2033270954755082473, 11826479140341447295⟩

variable {H : Comp} {Q : Asked} {Says : Dg → (Nat → Word) → Prop} {o : Nat → Word}
    {inst tx key before com raw : Dg} {d0 asset d1 nonce slot : Word}

open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemVmField192 (rowless over192_of_rowless checked_links_sound192 checkProducts192)

private theorem typed {α : SemTy} (id n : Nat) (name : String) (p : SemM (W α)) :
    let s := SemM.regionC id name 1 n p
    s.ops.all rowless = true ∧ s.cost = 1 := by
  obtain ⟨eq, ops, _, _⟩ := semRegionC_no_slots id name 1 n p
  rw [eq]
  refine ⟨List.all_eq_true.mpr fun op h => ?_, rfl⟩
  have no := ops op h
  cases op <;> first | rfl | simp [SOp.noField] at no

private theorem single {b : SemBook} {s : SemSrc} (one : b.srcs = [s])
    (ok : s.ops.all rowless = true ∧ s.cost = 1) : Compatible b := by
  constructor <;> intro y h <;> rw [one, List.mem_singleton] at h <;> subst y
  · exact over192_of_rowless ok.1
  · rw [ok.2]
    decide

theorem compatible : Compatible book :=
  single rfl (typed 0 8 "pool5_shield" entryProg)

private theorem closing_compatible : Compatible Closing.closingBook := by
  let extra := Closing.closingBook.srcs.drop TransparentMachine.machineBook.srcs.length
  have good : ∀ s ∈ extra, s.ops.all rowless = true ∧ s.cost = 1 := by
    simp only [extra, Closing.closingBook, Closing.closingBookOf, List.drop_left, List.forall_mem_cons,
      List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' first | exact typed _ _ _ _ | apply And.intro
  refine compatible_of extra ?_ (List.all_eq_true.mpr fun s hs => (good s hs).1) ?_
  · simp only [extra, Closing.closingBook, Closing.closingBookOf, List.drop_left]
  · refine List.all_eq_true.mpr fun s hs => ?_
    rw [(good s hs).2]
    decide

/-- Comparison with the same 36 selected words that the closing used.
This includes both local return words even though the ledger does not store them. -/
def selected (o : Nat → Word) (i : Nat) := o (nameWords + i)

variable {d : Registered book 0} {U : Streams} {m c : Heap} {r : SRec} {base : Word}

def Selected {b : SemBook} {entry : Nat} (d : Registered b entry) (U : Streams) (o : Nat → Word) :=
  ∀ i < 36, childStatement d.child U i = selected o i

private theorem four {b : SemBook} {entry : Nat} {d : Registered b entry} (sel : Selected d U o) (i : Nat) (hi : i + 3 < 36) :
    dgS (childStatement d.child U) i = dgS o (nameWords + i) := by
  simp only [dgS, Nat.add_assoc]
  exact Dg.ext (sel i (by omega)) (sel (i+1) (by omega)) (sel (i+2) (by omega)) (sel (i+3) hi)

/-- The receiver states the exact key opening, two gains, before and after
views, ordered note salt and closing position of this private run. -/
structure Receipt (H : Comp) (o : Nat → Word) (m : Heap) : Prop where
  checked : Checked H All (keccakPerm 12) m (recAt m 8) (recAt m 34)
  gain : Closing.Gains o (recAt m 34) (recAt m 16) (recAt m 8) (m 808).1 (m 816).1
  place : Closing.Where o (recAt m 0) (recAt m 2) (recAt m 4) (m 6).1 (m 6).2
  kind : o (nameWords + outsAt) = 3

theorem receipt_of_run (hs : IsComp H All (realSponge 12 0x1f))
    (sel : Selected d U o) (run : Realized book 0 (childStatement d.child U) m r) :
    Receipt H o m := by
  obtain ⟨⟨post, outs⟩, checked⟩ := machine_entry_sound hs run.run run.region run.ok
  have vk := checked.vk
  have old := checked.before
  have spine : (List.range 17).map (spineWord m (m r.ret).2) = expected m := outs
  have frame : (List.range 17).map (fun i => o (nameWords + (outsAt + i))) = expected m :=
    Eq.trans (List.map_congr_left fun i hi => ((run.outs i (List.mem_range.mp hi)).trans
      (sel (outsAt + i) (by have := List.mem_range.mp hi; unfold outsAt; omega))).symm) spine
  have word (i : Nat) (hi : i < 17) : o (nameWords + (outsAt + i)) = (expected m).getD i 0 := by
    rw [← frame, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hi)]
    simp
  refine ⟨by rw [vk, old]; exact checked, ⟨?_, ?_, ?_, word 1 (by decide), word 2 (by decide)⟩,
    ⟨?_, word 7 (by decide), word 8 (by decide), ?_, ?_⟩, word 0 (by decide)⟩
  · exact ((four sel preAt (by decide)).symm.trans run.pre.symm).trans old.symm
  · exact ((four sel settledAt (by decide)).symm.trans run.post.symm).trans post
  · exact ((four sel instAt (by decide)).symm.trans run.args.symm).trans vk.symm
  · exact congrArg (fun l => dgAt l 3) frame
  · exact congrArg (fun l => dgAt l 9) frame
  · exact congrArg (fun l => dgAt l 13) frame


namespace Wrapped

open RvCfgWrap (rvCfgWrapBook)

def shapeName : Dg := ⟨9859519395536362937, 15979181224720135283, 5993925967192684372, 8668062514231756984⟩

def terms (H : Comp) (raw : Dg) := RvCfgWrap.wrapTerms H Pool5Shield.shapeName raw

def boundVk (H : Comp) (raw : Dg) (asset : Word) :=
  Closing.boundKey H (chain H [shapeName]) (terms H raw) asset

structure BoundCredit (H : Comp) (Q : Asked) (Says : Dg → (Nat → Word) → Prop)
    (S : Nat → Word) (inst tx key before com raw : Dg) (d0 asset d1 nonce slot : Word) : Prop where
  bound : Closing.BoundBy H Q Says S inst tx (boundVk H raw asset) key before com d0 asset d1 nonce slot
  asked : ChainIn H Q Dg.zero (legOf tx key com d0 asset d1 before (boundVk H raw asset) inst nonce slot)
  names : ChainIn H Q Dg.zero [shapeName]
  vk : ChainIn H Q (Closing.boundHead asset) (Closing.provenBlocks (chain H [shapeName]) (terms H raw))

def inputs (H : Comp) (inst tx key before com raw : Dg) (d0 asset d1 nonce slot : Word) : Queries :=
  chainInputs H Dg.zero [shapeName] ++
  (chainInputs H (Closing.boundHead asset) (Closing.provenBlocks (chain H [shapeName]) (terms H raw)) ++
   chainInputs H Dg.zero (legOf tx key com d0 asset d1 before (boundVk H raw asset) inst nonce slot))

theorem credit_of_frame (said : Says shapeName o) (gain : Closing.Gains o before com (terms H raw) d0 d1)
    (loc : Closing.Where o tx key inst nonce slot)
    (cov : Covers Q (inputs H inst tx key before com raw d0 asset d1 nonce slot)) :
    BoundCredit H Q Says o inst tx key before com raw d0 asset d1 nonce slot := by
  unfold inputs at cov
  have names := cov.split.1.chain
  have vk := cov.split.2.split.1.chain
  exact ⟨⟨[shapeName], terms H raw, shapeName, rfl, vk, names, List.mem_cons_self, said, gain, loc⟩,
    cov.split.2.split.2.chain, names, vk⟩

/-- An enabled verifier call in the closing trace, at this base pointer.
The closing walk and the Step digest still decide which claim it discharges. -/
private def received (mem : Heap) (base : Word) (r : SRec) : Prop :=
  r = ⟨0#64, 0#64, base, r.fuelIn, (mem (base + 4#64)).2, r.fuelOut, 0#64, []⟩

private instance (mem : Heap) (base : Word) (r : SRec) : Decidable (received mem base r) := by
  unfold received
  infer_instance

/-- The local call check for a parent whose full trace may be checked once
for several receipts. -/
def checkEnabled (parent : Trace) (base : Word) : Bool :=
  let mem := heapOf parent.arena
  decide (base.getLsbD 0 = false ∧ base.toNat < 2 ^ 32 ∧ dgS (Closing.outOf mem base) 0 = shapeName) &&
  ((tableLanes parent.tabs).any fun l => decide (l.2 wEn = BitVec.allOnes 64 ∧
    received mem base (recOfVals ((SemReg.compile l.1).record.map l.2))))

def checkCall (parent : Trace) (base : Word) : Bool :=
  checkEnabled parent base &&
  ((tableLanes parent.tabs).all fun l => decide (l.1 ∈ Closing.closingBook.srcs) &&
    decide ((SemReg.compile l.1).circuit.Sat l.2) && checkProducts192 (SemReg.compile l.1) l.2) &&
  links Closing.closingBook parent && Pool5FlowClear.TraceHashes.check parent

theorem checkCall_of_state {parent : Trace} {abi : StateAbi} {id : Nat}
    (ok : Pool5FlowClear.checkState Closing.closingBook abi id parent = true)
    (en : checkEnabled parent base = true) :
    checkCall (Pool5FlowClear.stateFor abi id parent) base = true := by
  simp only [Pool5FlowClear.checkState, checkCall, Bool.and_eq_true] at ok ⊢
  exact ⟨⟨⟨en, ok.1.1.2⟩, ok.1.2⟩, ok.2⟩

theorem checkCall_sound {parent : Trace} (ok : checkCall parent base = true) :
    let c := heapOf parent.arena
    Closing.Checked (BookSem Closing.closingBook c (realSponge 12 0x1f)) c base shapeName := by
  simp only [checkCall, checkEnabled, Pool5FlowClear.TraceHashes.check_eq, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨even, low, name⟩, ⟨l, hl, en, call⟩⟩, rows⟩, ports⟩, hash⟩ := ok
  have run := (checked_links_sound192 _ closing_compatible.field closing_compatible.costs parent
    (fun m hm => ⟨(rows m hm).1.1, (rows m hm).1.2, (rows m hm).2⟩) (links_ok ports)).1 l hl en
  unfold received at call
  rw [call] at run
  exact ⟨even, low, ⟨_, _, SemVmLinks.bookSem_mono _ _ (hashes_ok hash) _ run⟩, name⟩

theorem compression_ok : IsComp RvCfgWrap.compression All (realSponge 12 0x1f) := by
  intro a b r hr
  have e := SemVmLinks.spongeReal_append (inp := a.words ++ b.words) (out := r.words) rfl
    (SemVmLinks.spongeReal_of_length hr (by simp [Dg.words]))
  exact ⟨congrArg (fun ws => dgAt ws 0) e, trivial⟩

theorem compatible : Compatible rvCfgWrapBook := by
  let s := SemM.regionC RvCfgWrap.entryId (RvCfgWrap.Kind.regionName .rvCfg) 1 8 RvCfgWrap.wrapEntry
  have h : s.ops.all rowless = true ∧ s.cost = 1 := typed _ _ _ _
  refine compatible_of [s] rfl ?_ ?_
  · simp only [List.all_cons, List.all_nil, h.1, Bool.and_true]
  · simp only [List.all_cons, List.all_nil, h.2, Bool.and_true]
    decide

def childOut (wm : Heap) := RvCfgWrap.stated wm (wm 0#64).1

abbrev Outer := Registered rvCfgWrapBook 9
abbrev Inner := Registered book 0

variable {wD D : List Word} {wSrc src : Source} {wt t : Trace} {wd : Outer}

/-- Use the verified word duplex for both descriptors. Evaluating the
specification directly recomputes earlier round states on each read. -/
def recordedName {b : SemBook} {entry : Nat} (d : Registered b entry) : Dg :=
  Relay.descriptorName d.D

theorem recordedName_eq {b : SemBook} {entry : Nat} (d : Registered b entry) :
    recordedName d = d.name := by
  rw [recordedName, Relay.descriptorName_eq]
  rfl

/-- Share the checked state implementation with the parent. Compare all
36 selected words before checking the rows, links and hash records. -/
def checkPayload (b : SemBook) (entry : Nat) (st : Nat → Word) (t : Trace) : Bool :=
  ((List.range 36).all fun i => t.entry (entryWord 4 i) == st i) &&
    Pool5FlowClear.checkState b BoundStateTrace.abi entry t

theorem checkPayload_eq (b : SemBook) (entry : Nat) (st : Nat → Word) (t : Trace) :
    checkPayload b entry st t = checkSelected b entry st t := by
  simp only [checkPayload, Pool5FlowClear.checkState, Pool5FlowClear.TraceHashes.check_eq,
    checkSelected, checkRows, Bool.and_assoc]
  rfl

/-- Compare both full descriptors at the verifier's actual pointers and
both sets of 36 selectors. This also covers the local return and fuel words
that the wrapper deliberately excludes from the forwarded state. -/
def checkChild (c : Heap) (base : Word) (wD : List Word) (wSrc : Source) (wt : Trace)
    (D : List Word) (src : Source) (t : Trace) : Option (Outer × Inner) := do
  let w ← register rvCfgWrapBook 9 wD wSrc
  let d ← register book 0 D src
  let wm := heapOf wt.arena
  guard (decide (recordedName w = shapeName ∧ readBy c base.toNat = wD ∧
    recordedName d = Pool5Shield.shapeName ∧ readBy wm (wm 0#64).1.toNat = D ∧
    dgS (childOut wm) 0 = recordedName d) &&
    checkPayload rvCfgWrapBook 9 (selected (Closing.outOf c base)) wt &&
    checkPayload book 0 (selected (childOut wm)) t)
  pure (w, d)

private theorem of_values {b : SemBook} {entry : Nat} {x : Registered b entry}
    (values : ∀ i k, x.child.stated[i]? = some k → o (nameWords + i) = U 0 k) :
    Selected x U o := by
  intro i hi
  have lt : i < x.child.stated.length := by rw [x.size]; exact hi
  have pos := List.getElem?_eq_getElem lt
  unfold childStatement
  rw [List.getD_eq_getElem?_getD, pos]
  exact (values _ _ pos).symm

structure Receipt (H : Comp) (o : Nat → Word) (m : Heap) : Prop where
  checked : Checked H All (keccakPerm 12) m (recAt m 8) (recAt m 34)
  gain : Closing.Gains o (recAt m 34) (recAt m 16) (terms H (recAt m 8)) (m 808).1 (m 816).1
  place : Closing.Where o (recAt m 0) (recAt m 2) (recAt m 4) (m 6).1 (m 6).2
  kind : o (nameWords + outsAt) = 3

/-- Derive the outer frame from the wrapper's execution and the inner
receipt. The inner program's digest is read at its counted selector. -/
private theorem forward {wm : Heap} {wr : SRec}
    (hs : IsComp H All (realSponge 12 0x1f))
    (sel : Selected wd U o)
    (run : Realized rvCfgWrapBook 9 (childStatement wd.child U) wm wr)
    (name : dgS (childOut wm) 0 = Pool5Shield.shapeName)
    (h : Pool5Shield.Receipt H (childOut wm) m) : Receipt H o m := by
  obtain ⟨_, term, _, _, _, _, _, _, _, pre, post, outs⟩ :=
    RvCfgWrap.rvCfgWrap_sound hs _ run.run run.region run.ok
  have word (i : Nat) (hi : i < 17) :
      o (nameWords + (outsAt + i)) = childOut wm (nameWords + (outsAt + i)) := by
    exact ((sel (outsAt + i) (by unfold outsAt; omega)).symm.trans (run.outs i hi).symm).trans (by simpa only [Nat.add_assoc, childOut] using outs i hi)
  have dg (i : Nat) (hi : i + 3 < 17) :
      dgS o (nameWords + (outsAt + i)) = dgS (childOut wm) (nameWords + (outsAt + i)) := by
    simp only [dgS, Nat.add_assoc]
    exact Dg.ext (word i (by omega)) (word (i+1) (by omega)) (word (i+2) (by omega)) (word (i+3) hi)
  refine ⟨h.checked, ⟨?_, ?_, ?_, (word 1 (by decide)).trans h.gain.lamports,
    (word 2 (by decide)).trans h.gain.amount⟩,
    ⟨(dg 3 (by decide)).trans h.place.tx, (word 7 (by decide)).trans h.place.nonce,
      (word 8 (by decide)).trans h.place.slot, (dg 9 (by decide)).trans h.place.key,
      (dg 13 (by decide)).trans h.place.inst⟩, (word 0 (by decide)).trans h.kind⟩
  · exact (((four sel preAt (by decide)).symm.trans run.pre.symm).trans pre.symm).trans h.gain.before
  · exact (((four sel settledAt (by decide)).symm.trans run.post.symm).trans post.symm).trans h.gain.after
  · exact (((four sel instAt (by decide)).symm.trans run.args.symm).trans term).trans
      (by change RvCfgWrap.wrapTerms H (dgS (childOut wm) 0) (dgS (childOut wm) (nameWords + instAt)) = _
          rw [name, h.gain.terms]
          rfl)

/-- An actual proof and selected trace at each level, tied to the same
inner heap from which the note amounts and key are computed. -/
def Said (H : Comp) (m : Heap) (name : Dg) (o : Nat → Word) : Prop :=
  name = shapeName ∧ ∃ (w : Outer) (d : Inner) (V U : Streams) (wt t : Trace),
    w.name = name ∧ d.name = Pool5Shield.shapeName ∧
    IsProof w.child V ∧ Selected w V o ∧ replay w V wt = true ∧
    IsProof d.child U ∧ Selected d U (childOut (heapOf wt.arena)) ∧ replay d U t = true ∧
    heapOf t.arena = m ∧
    Realized rvCfgWrapBook 9 (childStatement w.child V) (heapOf wt.arena) (record wt) ∧
    Realized book 0 (childStatement d.child U) m (record t) ∧ Receipt H o m

def claimInputs (H : Comp) (m : Heap) : Queries :=
  inputs H (recAt m 4) (recAt m 0) (recAt m 2) (recAt m 34) (recAt m 16) (recAt m 8)
    (m 808).1 (m 7).2 (m 816).1 (m 6).1 (m 6).2

/-- The same private cells set the raw key, the registered asset and all
eight blocks that the Step claim hashes. -/
def Delivered (H : Comp) (Q : Asked) (o : Nat → Word) (m : Heap) : Prop :=
  Receipt H o m ∧ Said H m shapeName o ∧
    BoundCredit H Q (Said H m) o (recAt m 4) (recAt m 0) (recAt m 2) (recAt m 34)
      (recAt m 16) (recAt m 8) (m 808).1 (m 7).2 (m 816).1 (m 6).1 (m 6).2

theorem bound_receive (hs : IsComp H All (realSponge 12 0x1f))
    (call : Closing.Checked (BookSem Closing.closingBook c (realSponge 12 0x1f)) c base shapeName)
    (ok : checkChild c base wD wSrc wt D src t = some (wd, d))
    (cov : Covers Q (claimInputs H (heapOf t.arena))) :
    Delivered H Q (Closing.outOf c base) (heapOf t.arena) := by
  unfold checkChild at ok
  obtain ⟨w, regW, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨x, regX, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_, pass, _⟩ := Option.bind_eq_some_iff.mp ok
  unfold guard at pass
  split at pass
  case isFalse => cases pass
  next checks =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, recordedName_eq, checkPayload_eq] at checks
    obtain ⟨⟨⟨wPin, wRead, pin, read, name⟩, wRows⟩, rows⟩ := checks
    obtain ⟨wBytes, _, _, _, _⟩ := register_sound regW
    obtain ⟨bytes, _, _, _, _⟩ := register_sound regX
    rcases Closing.checked_proof call w.D w.child w.desc wPin.symm with clash | ⟨V, wp, vals⟩
    · exact absurd (wRead.trans wBytes.symm) clash.1
    have ws : Selected w V (Closing.outOf c base) := of_values vals
    have wr := replay_of_selected (d := w) wp ws wRows
    have outer := realize compatible wp wr
    have child := (RvCfgWrap.rvCfgWrap_sound hs _ outer.run outer.region outer.ok).1
    rcases child.proof (D := x.D) name x.child x.desc with clash | ⟨U, p, vals⟩
    · exact absurd (read.trans bytes.symm) clash.1
    have sel : Selected x U (childOut (heapOf wt.arena)) := of_values vals
    have rr := replay_of_selected (d := x) p sel rows
    have inner := realize Pool5Shield.compatible p rr
    have h := forward hs ws outer (name.trans pin) (receipt_of_run hs sel inner)
    have said : Said H (heapOf t.arena) shapeName (Closing.outOf c base) :=
      ⟨rfl, w, x, V, U, wt, t, wPin, pin, wp, ws, wr, p, sel, rr, rfl, outer, inner, h⟩
    exact ⟨h, said, credit_of_frame said h.gain h.place cov⟩

/-- No collision premise is needed to construct this ordered claim.
The query set is the finite list of blocks of its own registration and leg. -/
theorem from_traces {parent : Trace}
    (parentOK : checkCall parent base = true)
    (childOK : checkChild (heapOf parent.arena) base wD wSrc wt D src t = some (wd, d)) :
    let c := heapOf parent.arena
    let m := heapOf t.arena
    let H := RvCfgWrap.compression
    Closing.Checked (BookSem Closing.closingBook c (realSponge 12 0x1f)) c base shapeName ∧
    Delivered H (fun a b => (a,b) ∈ claimInputs H m) (Closing.outOf c base) m := by
  have call := checkCall_sound parentOK
  exact ⟨call, bound_receive compression_ok call childOK (fun _ _ h => h)⟩

theorem BoundCredit.authorized
    (h : BoundCredit H Q Says o inst tx key before com raw d0 asset d1 nonce slot) :
    (Closing.provenBackend H Q Says inst).leg (wide (boundVk H raw asset))
      (legSt tx key com d0 asset d1 before nonce slot) () = true := by
  obtain ⟨p, ok⟩ := Closing.provenBackend_proofs (H := H) (Q := Q) Says inst
    tx key com d0 asset d1 before (boundVk H raw asset) nonce slot
    (.inr (.inr (.inl ⟨o, h.bound⟩)))
  exact ok

/-- This ledger carries the bound key through the update. The original
v5 key remains the child program's argument throughout. -/
theorem Delivered.execute {l : Ledger} {v : VkAccount} {q : Dg}
    (h : Delivered H Q o m)
    (account : get (wide (recAt m 2)) l = some (.vk v)) (good : GoodVk v)
    (vk : v.vk = wide (boundVk H (recAt m 8) (m 7).2))
    (old : v.commitment = wide (recAt m 34))
    (nonce : v.nonce = (m 6).1.toNat) (room : (m 6).1 + 1 ≠ 0)
    (ok : creditPort (portW v.port) (m 808).1 (m 7).2 (m 816).1 = some q) :
    let g := creditLeg m ()
    let be := Closing.provenBackend H Q (Said H m) (recAt m 4)
    SolanaSquared.leg be (wide (recAt m 0)) (m 6).2.toNat l g =
      some (put g.key (.vk (v.after g)) l) ∧
    GoodVk (v.after g) ∧ (v.after g).vk = wide (boundVk H (recAt m 8) (m 7).2) ∧
    (v.after g).commitment = wide (recAt m 16) ∧ (v.after g).nonce = v.nonce + 1 ∧
    portW (v.after g).port = q ∧ v5Key (keccakPerm 12) m = recAt m 8 := by
  obtain ⟨gp, eq⟩ := port_adjust good.port (creditPort_sound ok)
  have nlt : v.nonce + 0 + 1 < 2^64 := by
    rw [nonce, Nat.add_zero, ← succ_word room]
    exact BitVec.isLt _
  have st : v.states (wide (recAt m 0)) (m 6).2.toNat (creditLeg m ()) =
      legSt (recAt m 0) (recAt m 2) (recAt m 16) (m 808).1 (m 7).2 (m 816).1
        (recAt m 34) (m 6).1 (m 6).2 := by
    simp only [VkAccount.states, creditLeg, legSt, Nat.add_zero, nonce, old]
  refine ⟨?_, ⟨good.vk, good.floor, narrow_wide _, nlt, gp⟩, vk, rfl, ?_, eq, h.1.checked.key⟩
  · have found : get (creditLeg m ()).key l = some (.vk v) := account
    have skip : inKey v.nonce (creditLeg m ()).skip = true := inKey_zero _
    unfold SolanaSquared.leg
    rw [found]
    have solv : solvent (v.after (creditLeg m ())).port = true := solvent_of_good gp
    simp only [st, solv, skip, Bool.and_true, vk,
      show (creditLeg m ()).proof = () from rfl, h.2.2.authorized, ite_true]
  · simp only [VkAccount.after, creditLeg, Nat.add_zero]

#assert_std_axioms checkCall_of_state checkPayload_eq recordedName_eq compatible receipt_of_run credit_of_frame bound_receive
  checkCall_sound compression_ok from_traces BoundCredit.authorized Delivered.execute

end Wrapped
end PanZk.Zkvm.SolanaSquared.Pool5Shield
