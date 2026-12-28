-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.BoundSetSound
import PanZk.Zkvm.SolanaSquaredPool5ShieldBound
import PanZk.Zkvm.SolanaSquaredPool5FlowClearCollect

/-!
# One bound account, Shield then owner collection

The two closing calls use the same outer descriptor. Both programs publish
operation 3. Selection depends on the entire installed tuple, including
entry 0 versus 9. Neither an inner proof nor a claim of membership is input.
The order being collected was already pending before the credit.
-/

namespace PanZk.Zkvm.SolanaSquared.ShieldCollect

open PanZk.Zkvm.SemBookWP (Heap)
open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SemVmLinks (Trace heapOf)
open PanZk.Zkvm.SemVmField192 (over192)
open PanZk.Zkvm.TransparentMachine (IsProof readBy)
open PanZk.Zkvm.TransparentRun (Streams)
open PanZk.Zkvm.TransparentDuplex (realSponge)
open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SolanaSquared.Fold
open PanZk.Zkvm.SolanaSquared.DirectoryIndex
open PanZk.Pool
open BoundSet (Program Slot compress)
open BoundStateTrace (Registered replay record)
open Pool5Shield (Selected selected)
open Pool5Shield.Wrapped (recordedName checkPayload)
open Pool5Leg (PoolTerms frontierSpec viewSpec readD50 zeroD50 outputs)
open RvCfgWrap (childStatement)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

def outerName : Dg := ⟨5712425096910792314, 14577079002278310971, 9978522039144663851, 5430263191781581474⟩
def collectName : Dg := ⟨16235664789604334473, 15857538988209667473, 7043850919534879514, 432364519320780303⟩

def rows (raw orders : Dg) : List Slot :=
  [⟨Pool5Shield.shapeName, raw, 0⟩, ⟨collectName, orders, 9⟩]

def accountKey (terms : Dg) (asset : Word) :=
  Closing.boundKey compress (chain compress [outerName]) terms asset

/-- Each registration checks lowering, the program digest, fixed words,
selectors and wiring. The same order key supplies both raw and six-block arguments. -/
structure Installation where
  outer : Registered BoundSet.book 9
  shield : Registered Pool5Shield.book 0
  collect : Registered Pool5FlowCollect.book 9
  order : PoolTerms

def Installation.first (i : Installation) : Program :=
  ⟨Pool5Shield.book, 0, i.shield, i.order.key⟩
def Installation.second (i : Installation) : Program :=
  ⟨Pool5FlowCollect.book, 9, i.collect, PoolTerms.commit compress i.order⟩
def Installation.programs (i : Installation) := [i.first, i.second]
def Installation.slots (i : Installation) := rows i.order.key (PoolTerms.commit compress i.order)
def Installation.terms (i : Installation) := BoundSet.terms compress i.slots
def Installation.vk (i : Installation) := accountKey i.terms i.order.asset

def Installation.check (i : Installation) (installed : Dg) :=
  decide (recordedName i.outer = outerName ∧ i.programs.map Program.slot = i.slots ∧
    BoundSet.register compress i.slots = some i.terms ∧ i.vk = installed)

structure Call where
  closing : Heap
  ptr : Word
  wrapper : Trace
  child : Trace

def Call.out (c : Call) := Closing.outOf c.closing c.ptr
def Call.mem (c : Call) := heapOf c.child.arena
def Call.parent (c : Call) := heapOf c.wrapper.arena

/-- The enabled closing verifier call remains an explicit premise. -/
def Call.enabled (c : Call) :=
  Closing.Checked (BookSem Closing.closingBook c.closing (realSponge 12 0x1f)) c.closing c.ptr outerName

/-- Use the checked word implementation of the sponge for the two traces. -/
def innerCheck (ps : List Program) (m : Heap) (t : Trace) : Bool :=
  match BoundSet.select ps (BoundSet.actual m) with
  | none => false
  | some p =>
    (p.vm.srcs.all fun s => over192 (SemReg.compile s) && decide (1 ≤ s.cost ∧ s.cost < 2^64)) &&
      checkPayload p.vm p.region (BoundSet.statement m) t

theorem innerCheck_eq (ps : List Program) (m : Heap) (t : Trace) :
    innerCheck ps m t = BoundSet.checkTrace ps m t := by
  unfold innerCheck BoundSet.checkTrace
  cases BoundSet.select ps (BoundSet.actual m) <;> simp only [Pool5Shield.Wrapped.checkPayload_eq]

/-- Compare bytes at both actual pointers, the installed opening and the
entry word. Recover the remaining selected fields from the checked wrapper. -/
def Call.check (c : Call) (i : Installation) (p : Program) : Bool :=
  decide (readBy c.closing c.ptr.toNat = i.outer.D ∧
    dgS c.out (nameWords + instAt) = i.terms ∧
    BoundSet.opened c.parent = i.slots ∧
    (BoundSet.actual c.parent).region = BitVec.ofNat 64 p.region ∧
    readBy c.parent BoundSet.base.toNat = p.descriptor.D) &&
  checkPayload BoundSet.book 9 (selected c.out) c.wrapper &&
  innerCheck i.programs c.parent c.child

structure Received (i : Installation) (c : Call) (p : Program) : Prop where
  table : BoundSet.opened c.parent = i.slots
  selectedRow : BoundSet.actual c.parent = p.slot
  terms : dgS c.out (nameWords + instAt) = i.terms
  proofs : ∃ V U : Streams,
    IsProof i.outer.child V ∧ Selected i.outer V c.out ∧ replay i.outer V c.wrapper = true ∧
    IsProof p.descriptor.child U ∧ replay p.descriptor U c.child = true ∧
    BoundSet.Transition p (childStatement i.outer.child V) c.mem (record c.child)

variable {i : Installation} {c : Call} {p : Program} {installed : Dg}

private theorem four {V : Streams} (s : Selected i.outer V c.out) (j : Nat) (hj : j+3 < 36) :
    dgS (childStatement i.outer.child V) j = dgS c.out (nameWords + j) := by
  simp only [dgS, Nat.add_assoc]
  exact Dg.ext (s j (by omega)) (s (j+1) (by omega)) (s (j+2) (by omega)) (s (j+3) hj)

theorem receive (reg : i.check installed = true) (on_ : c.enabled)
    (which : p = i.first ∨ p = i.second) (ok : c.check i p = true) :
    Received i c p := by
  obtain ⟨name, slots, key, _⟩ := of_decide_eq_true reg
  rw [Pool5Shield.Wrapped.recordedName_eq] at name
  simp only [Call.check, Bool.and_eq_true, decide_eq_true_eq, Pool5Shield.Wrapped.checkPayload_eq,
    innerCheck_eq] at ok
  obtain ⟨⟨⟨read, args, table, id, bytes⟩, wrapper⟩, child⟩ := ok
  rcases Closing.checked_proof on_ i.outer.D i.outer.child i.outer.desc name.symm with bad | ⟨V, proof, values⟩
  · exact absurd read bad.1
  have s : Selected i.outer V c.out := by
    intro j hj
    have lt : j < i.outer.child.stated.length := by rw [i.outer.size]; exact hj
    have pos := List.getElem?_eq_getElem lt
    unfold childStatement
    rw [List.getD_eq_getElem?_getD, pos]
    exact (values _ _ pos).symm
  have run := BoundStateTrace.replay_of_selected (d := i.outer) proof s wrapper
  have pin : BoundSet.register compress (i.programs.map Program.slot) =
      some (dgS (childStatement i.outer.child V) instAt) := by
    rw [slots, key, four s instAt (by decide), args]
  rcases BoundSet.checked_child i.programs proof run pin child with clash | ⟨_, choice⟩
  · exact absurd (table.trans slots.symm) clash.1
  cases pick : BoundSet.select i.programs (BoundSet.actual (heapOf c.wrapper.arena)) with
  | none => rw [pick] at choice; contradiction
  | some q =>
    rw [pick] at choice
    obtain ⟨mem, same, _, result⟩ := choice
    have eq : q = p := by
      unfold Call.parent at id
      rw [same] at id
      simp only [Installation.programs, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl <;> rcases which with rfl | rfl
      · rfl
      · exact absurd id (show (0 : Word) ≠ 9 by decide)
      · exact absurd id (show (9 : Word) ≠ 0 by decide)
      · rfl
    subst q
    exact ⟨table, same, args, by
      rcases result with clash | ⟨U, hp, hr, tr⟩
      · exact absurd bytes clash.1
      exact ⟨V, U, proof, s, run, hp, hr, tr⟩⟩

/-- Transport only the forwarded fields. The two local return and fuel
words need not agree across the two levels. -/
theorem Received.transition (h : Received i c p) :
    BoundSet.Transition p (selected c.out) c.mem (record c.child) := by
  obtain ⟨V, _, _, s, _, _, _, tr⟩ := h.proofs
  exact ⟨tr.run, tr.region, tr.ok, tr.args, tr.pre.trans (four s preAt (by decide)),
    tr.post.trans (four s settledAt (by decide)), fun j hj =>
      (tr.outputs j hj).trans (s (outsAt+j) (by unfold outsAt; omega))⟩

def Call.before (c : Call) := dgS c.out (nameWords + preAt)

/-- All 17 outputs in the order of the transmitted claim. -/
def published (m : Heap) (cash tokens : Word) : List Word :=
  [3, cash, tokens] ++ (recAt m 0).words ++ [(m 6).1, (m 6).2] ++
    (recAt m 2).words ++ (recAt m 4).words

structure Frame (i : Installation) (c : Call) (post : Dg) (cash tokens : Word) : Prop where
  gain : Closing.Gains c.out c.before post i.terms cash tokens
  place : Closing.Where c.out (recAt c.mem 0) (recAt c.mem 2) (recAt c.mem 4) (c.mem 6).1 (c.mem 6).2
  kind : c.out (nameWords + outsAt) = 3

private theorem frame {post : Dg} {cash tokens : Word} (h : Received i c p)
    (pub : recAt c.mem (c.mem (record c.child).ret).1 = post ∧
      outputs c.mem (c.mem (record c.child).ret).2 17 = published c.mem cash tokens) :
    Frame i c post cash tokens := by
  have tr := h.transition
  have spine : (List.range 17).map (spineWord c.mem (c.mem (record c.child).ret).2) =
      published c.mem cash tokens := pub.2
  have ws : (List.range 17).map (fun j => c.out (nameWords + (outsAt+j))) =
      published c.mem cash tokens :=
    Eq.trans (List.map_congr_left fun j hj => (tr.outputs j (List.mem_range.mp hj)).symm) spine
  have word (j : Nat) (hj : j < 17) :
      c.out (nameWords + (outsAt+j)) = (published c.mem cash tokens).getD j 0 := by
    rw [← ws, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hj)]
    simp
  exact ⟨⟨rfl, tr.post.symm.trans pub.1, h.terms, word 1 (by decide), word 2 (by decide)⟩,
    ⟨congrArg (fun l => dgAt l 3) ws, word 7 (by decide), word 8 (by decide),
      congrArg (fun l => dgAt l 9) ws, congrArg (fun l => dgAt l 13) ws⟩, word 0 (by decide)⟩

theorem compression_ok : IsComp compress All (realSponge 12 0x1f) := by
  rw [BoundSet.compress_eq]
  exact Pool5Shield.Wrapped.compression_ok

theorem credit (h : Received i c i.first) :
    Pool5Shield.Checked compress All (keccakPerm 12) c.mem i.order.key c.before ∧
    Frame i c (recAt c.mem 16) (c.mem 808).1 (c.mem 816).1 := by
  have tr := h.transition
  obtain ⟨pub, valid⟩ := Pool5Shield.machine_entry_sound compression_ok tr.run tr.region tr.ok
  rw [tr.args, tr.pre] at valid
  exact ⟨valid, frame h pub⟩

abbrev Valid (i : Installation) (c : Call) :=
  Pool5FlowCollect.CollectValid compress All (keccakPerm 12)
    (BookSem Pool5FlowCollect.book c.mem (realSponge 12 0x1f)) c.mem
    (PoolTerms.commit compress i.order) c.before

theorem collection (h : Received i c i.second) :
    Valid i c ∧ Frame i c (recAt c.mem 28) 0 0 := by
  have tr := h.transition
  obtain ⟨pub, valid⟩ := Pool5FlowCollect.book_entry_sound compression_ok
    (isPerm_real 12 0x1f) tr.run tr.region tr.ok
  rw [tr.args, tr.pre] at valid
  exact ⟨valid, frame h pub⟩

/-! At position zero the path has no left siblings. Consequently every
choice of initial slots gives the same root, even without injectivity. -/

private theorem spine_zero {α : Type} (node : α → α → α) (z : α) (d : Nat)
    (slots : List α) (f : Nat → α) :
    PackedTable.spine node z d slots 0 f = PackedTable.root node d f := by
  induction d generalizing slots f with
  | zero => rfl
  | succ d ih =>
    rw [PackedTable.spine, PackedTable.root, Nat.zero_div, ih]
    have eq : PackedTable.aboveFrom node (slots.headD z) 0 f = PackedTable.above node f := by
      funext j
      simp [PackedTable.aboveFrom, PackedTable.above, PackedTable.left]
    rw [eq]

private theorem ran_zero {α : Type} (node : α → α → α) (z : α)
    {d : Nat} {slots l : List α} (len : slots.length = d) (lt : l.length < 2 ^ d) :
    PackedTable.ran node z d 0 slots l = PackedTable.commit node z d l := by
  rw [PackedTable.ran_spine len (by simpa using lt), spine_zero]
  rfl

open Pool5FlowCollect (pendingDepth notesAfter)

def pending := PackedTable.commit (Pool5FlowCollect.join (keccakPerm 12)) zeroD50 pendingDepth

def emptied (m : Heap) :=
  let pos := (notesAfter (keccakPerm 12) m).1
  let n := (m 16).2
  let base := BitVec.ofNat 64 Pool5FlowCollect.anchorsAt
  viewSpec (keccakPerm 12) m
    (frontierSpec (keccakPerm 12) m (BitVec.ofNat 64 Pool5FlowCollect.postAt) pos).2
    (m 17).1 (readD50 m 20) (m 17).2 (if n = 256 then base + 2 else base)
    (if n = 256 then n else n + 1) (m 19).1 (m 19).2 0 (pending [])

theorem only_order (v : Valid i c) (single : c.mem 18#64 = (0, 0)) :
    Pool5FlowCollect.taken (keccakPerm 12) c.mem ≠ zeroD50 ∧
    pending [Pool5FlowCollect.taken (keccakPerm 12) c.mem] = readD50 c.mem 24 ∧ emptied c.mem = recAt c.mem 28 := by
  obtain ⟨rest, flag, take, post⟩ := v.after
  rw [single] at take
  obtain ⟨slots, l, len, size, nz, _, _, old, new, bit⟩ := take
  have nil : l = [] := List.length_eq_zero_iff.mp size
  subst l
  change rest = PackedTable.ran _ _ _ 0 slots [] at new
  change PackedTable.ran _ _ _ 0 slots [_] = _ at old
  rw [ran_zero (l := [Pool5FlowCollect.taken (keccakPerm 12) c.mem]) _ _ len (show 1 < 2 ^ pendingDepth by decide)] at old
  rw [ran_zero (l := []) _ _ len (show 0 < 2 ^ pendingDepth by decide)] at new
  have empty : flag = 0 := bit
  rw [empty, new] at post
  exact ⟨nz, old, post⟩

/-! Public statements from the paired Rust recording, including the
mint-derived asset id. No note openings or proof streams. -/
section Recording

private def rawPin : Dg := ⟨0xf928cc8ad50e7bb5, 0x4810673f7546be49, 0xba3507bcb3a8f317, 0x3d4f0635494eba7e⟩
private def ordersPin : Dg := ⟨0x701d254495700fd1, 0xc08391e1559fe072, 0xe4dfd5b72ebbd867, 0xa68482b70778671d⟩
private def termsPin : Dg := ⟨0x2fb29cb2cbe4ce04, 0x51653e90a0547bfb, 0x16368cd888ba0e92, 0x53fcb7aba1dad190⟩
private def vkPin : Dg := ⟨12988327781460182272, 7010931283843094039, 706531760289498830, 1722753622409442825⟩
private def assetPin : Word := (mintOf compress ⟨71,71,71,71⟩).a

private def collectionPin : Dg := ⟨0x57f2f6b175537361, 0x74cd886aa0c7da5e, 0x0c8fe1629113791d, 0xd4a7fedcc62a49e2⟩

#guard BoundSet.register compress (rows rawPin ordersPin) == some termsPin
#guard accountKey termsPin assetPin == vkPin
#guard BoundSet.register compress (rows rawPin ordersPin).reverse != some termsPin
#guard BoundSet.register compress (rows ordersPin rawPin) != some termsPin
#guard BoundSet.register compress (rows rawPin rawPin) != some termsPin
#guard accountKey termsPin (assetPin + 1) != vkPin
#guard accountKey rawPin assetPin != vkPin

-- The second transaction names the account alone at nonce one.
#guard Pool5FlowClear.collectionTx ⟨13,13,13,13⟩ 1 == collectionPin
#guard Pool5FlowClear.collectionTx ⟨13,13,13,13⟩ 0 != collectionPin
#guard Pool5FlowClear.collectionTx ⟨12,12,12,12⟩ 1 != collectionPin
#guard chain compress [compress (Pool5FlowClear.collectionSalt 1) Dg.zero,
  ⟨12,12,12,12⟩, ⟨13,13,13,13⟩] != collectionPin

end Recording

/-! ## The same private state at the join

Compare the decoded frontier cells directly, including the rolling window.
Use only the active anchors. No commitment inversion is needed. -/

def window (a b : Heap) :=
  let n := (a 18).2
  let start : Word := if n = 256 then 294 else 292
  let len := if n = 256 then n else n + 1
  decide ((b 16).2 = len ∧
    ∀ j ∈ List.range 256, j < len.toNat →
      recAt b (BitVec.ofNat 64 (Pool5FlowCollect.anchorsAt + 2*j)) =
      recAt a (start + BitVec.ofNat 64 (2*j)))

def grid (m : Heap) (base next : Word) :=
  (Pool5Leg.frontierRowsSpec m base Pool5Leg.frontierRows next 0 #[]).2

/-- Exact placement and private state checks for the two successive
account legs. In the recorded pair the note frontier starts empty. -/
def connected (i : Installation) (a b : Call) :=
  let x := a.mem
  let y := b.mem
  decide (b.before = recAt x 16 ∧
    recAt y 2 = recAt x 2 ∧ recAt y 4 = recAt x 4 ∧
    (y 6).1.toNat = (x 6).1.toNat + 1 ∧ (y 6).1 + 1 ≠ 0 ∧
    (y 6).2.toNat = (x 6).2.toNat + 1 ∧
    recAt y 8 = Pool5FlowClear.collectionSalt (y 6).1 ∧
    (x 7).2 = i.order.asset ∧ (y 7).2 = i.order.asset ∧
    recAt y 10 = i.order.key ∧ recAt y 32 = i.order.pool5Desc ∧
    recAt y 34 = i.order.wideDesc ∧ recAt y 12 = i.order.venue ∧ recAt y 14 = i.order.selfDesc ∧
    (x 18).1 = 0 ∧ (y 16).1 = 2 ∧
    grid x 166 2 = grid y (BitVec.ofNat 64 Pool5FlowCollect.frontAt) 2 ∧
    x 19 = y 17 ∧ (readD50 x 20).words = (readD50 y 20).words ∧
    x 24 = y 19 ∧ (x 25).1 = 1 ∧ (readD50 x 26).words = (readD50 y 24).words ∧
    y 18#64 = (0, 0)) && window x y

def check (i : Installation) (installed : Dg) (a b : Call) :=
  i.check installed && a.check i i.first && b.check i i.second && connected i a b

/-- The checked installation, exact state transition and two actual
proofs for the member whose frame the closing consumed. -/
def Says (i : Installation) (name : Dg) (o : Nat → Word) :=
  name = outerName ∧ i.check i.vk = true ∧
    ∃ (c : Call) (p : Program), p ∈ i.programs ∧ c.enabled ∧ c.out = o ∧ Received i c p

def blocks (i : Installation) (c : Call) (post : Dg) (cash tokens : Word) :=
  legOf (recAt c.mem 0) (recAt c.mem 2) post cash i.order.asset tokens c.before i.vk
    (recAt c.mem 4) (c.mem 6).1 (c.mem 6).2

def claim (i : Installation) (c : Call) (post : Dg) (cash tokens : Word) :=
  chain compress (blocks i c post cash tokens)

def paid (i : Installation) (a : Call) :=
  claim i a (recAt a.mem 16) (a.mem 808).1 (a.mem 816).1

def collected (i : Installation) (b : Call) := claim i b (recAt b.mem 28) 0 0

def inputs (i : Installation) (c : Call) (post : Dg) (cash tokens : Word) : Queries :=
  chainInputs compress Dg.zero [outerName] ++
  (chainInputs compress (Closing.boundHead i.order.asset)
    (Closing.provenBlocks (chain compress [outerName]) i.terms) ++
   chainInputs compress Dg.zero (blocks i c post cash tokens))

theorem Frame.shows {post : Dg} {cash tokens : Word} {Q : Asked}
    (f : Frame i c post cash tokens) (s : Says i outerName c.out)
    (qs : Covers Q (inputs i c post cash tokens)) :
    Closing.Shown_ compress Q (Says i) (recAt c.mem 4) (claim i c post cash tokens) := by
  unfold inputs at qs
  exact ⟨recAt c.mem 0, recAt c.mem 2, post, cash, i.order.asset, tokens, c.before, i.vk,
    (c.mem 6).1, (c.mem 6).2, rfl, qs.split.2.split.2.chain,
    .inr (.inr (.inl ⟨c.out, [outerName], i.terms, outerName, rfl, qs.split.2.split.1.chain,
      qs.split.1.chain, List.mem_cons_self, s, f.gain, f.place⟩))⟩

def pairInputs (i : Installation) (a b : Call) :=
  inputs i a (recAt a.mem 16) (a.mem 808).1 (a.mem 816).1 ++ inputs i b (recAt b.mem 28) 0 0

private theorem words_inj {x y : D50} (eq : x.words = y.words) : x = y := by
  cases x
  cases y
  simpa only [D50.words, List.cons.injEq, and_true, D50.mk.injEq] using eq

structure Pair (i : Installation) (installed : Dg) (a b : Call) : Prop where
  vk : i.vk = installed
  registration : i.check installed = true
  shield : Received i a i.first
  collect : Received i b i.second
  checked : Pool5Shield.Checked compress All (keccakPerm 12) a.mem i.order.key a.before
  valid : Valid i b
  firstSays : Says i outerName a.out
  secondSays : Says i outerName b.out
  firstFrame : Frame i a (recAt a.mem 16) (a.mem 808).1 (a.mem 816).1
  secondFrame : Frame i b (recAt b.mem 28) 0 0
  link : connected i a b = true
  root : b.before = recAt a.mem 16
  account : recAt b.mem 2 = recAt a.mem 2
  instanceEq : recAt b.mem 4 = recAt a.mem 4
  nonce : (b.mem 6).1.toNat = (a.mem 6).1.toNat + 1
  slot : (b.mem 6).2.toNat = (a.mem 6).2.toNat + 1
  sameAsset : (a.mem 7).2 = i.order.asset ∧ (b.mem 7).2 = i.order.asset
  sameKey : recAt b.mem 10 = i.order.key
  unchanged : a.mem 19 = b.mem 17 ∧ readD50 a.mem 20 = readD50 b.mem 20 ∧ a.mem 24 = b.mem 19
  frontier : (Pool5Shield.pushed (keccakPerm 12) a.mem).2 =
    (frontierSpec (keccakPerm 12) b.mem (BitVec.ofNat 64 Pool5FlowCollect.frontAt) (b.mem 16).1).1
  fourNotes : (notesAfter (keccakPerm 12) b.mem).1 = 4
  waiting : (a.mem 25).1 = 1 ∧ Pool5FlowCollect.taken (keccakPerm 12) b.mem ≠ zeroD50 ∧
    pending [Pool5FlowCollect.taken (keccakPerm 12) b.mem] = readD50 a.mem 26
  removed : emptied b.mem = recAt b.mem 28
  shows : ∀ {Q : Asked}, Covers Q (pairInputs i a b) →
    Closing.Shown_ compress Q (Says i) (recAt a.mem 4) (paid i a) ∧
    Closing.Shown_ compress Q (Says i) (recAt a.mem 4) (collected i b)

variable {a b : Call}

/-- Compare the installed key with the supplied account key. Derive both
proofs, both ledger claims and the exact private transition in physical order.
The payer signature belongs to Step. The clearing predates both calls. -/
theorem from_calls (left : a.enabled) (right : b.enabled) (ok : check i installed a b = true) :
    Pair i installed a b := by
  simp only [check, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨reg, ca⟩, cb⟩, link⟩ := ok
  have vk := (of_decide_eq_true reg).2.2.2
  have ra := receive reg left (.inl rfl) ca
  have rb := receive reg right (.inr rfl) cb
  have self : i.check i.vk = true := by rw [vk]; exact reg
  have sa : Says i outerName a.out :=
    ⟨rfl, self, a, i.first, List.mem_cons_self, left, rfl, ra⟩
  have sb : Says i outerName b.out :=
    ⟨rfl, self, b, i.second, List.mem_cons_of_mem _ List.mem_cons_self, right, rfl, rb⟩
  have first := credit ra
  have second := collection rb
  obtain ⟨root, key, inst, nonce, _, slot, _, assetA, assetB, raw, _, _, _, _, start, mid, gridEq,
    nf, nfRoot, reserve, wait, same, single⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp link).1
  obtain ⟨nz, was, empty⟩ := only_order second.1 single
  refine ⟨vk, reg, ra, rb, first.1, second.1, sa, sb, first.2, second.2,
    link, root, key, inst, nonce, slot,
    ⟨assetA, assetB⟩, raw, ⟨nf, words_inj nfRoot, reserve⟩,
    ?_, ?_, ⟨wait, nz, was.trans (words_inj same.symm)⟩, empty, ?_⟩
  · rw [first.1.grid, first.1.next, start, mid]
    exact gridEq
  · change (b.mem 16).1 + 1 + 1 = 4
    rw [mid]
    rfl
  · intro Q qs
    have pay := first.2.shows sa qs.split.1
    have settle := second.2.shows sb qs.split.2
    rw [inst] at settle
    exact ⟨pay, settle⟩

#assert_std_axioms innerCheck_eq receive Received.transition compression_ok credit collection only_order
  Frame.shows from_calls

end PanZk.Zkvm.SolanaSquared.ShieldCollect
