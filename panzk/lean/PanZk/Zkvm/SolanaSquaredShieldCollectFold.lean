-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredShieldCollectBound
import PanZk.Zkvm.SolanaSquaredGiftDeliveryTrace
import PanZk.Zkvm.SolanaSquaredClosingTree
import PanZk.Zkvm.SemVmHiddenSettlement

/-!
# Two transmitted claims in separate closings of the same fold

The first Step tape groups the payer deposit and signed credit, the
second contains the owner's collection. Ledger roots belong to Step.
The note commitments enter the eight blocks of each Step claim instead.
The authenticated archive, its split into tapes, and approval of the keys
remain inputs of custody. This receiver checks the corresponding VM runs.
-/

namespace PanZk.Zkvm.SolanaSquared.ShieldCollect

open PanZk.Zkvm.SemBookWP (Heap)
open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SemVmLinks (Trace)
open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SolanaSquared.Fold
open GiftDelivery (StateTrace arena entry publicOut closingAbi verifies)
open BoundSet (compress)
open DirectoryFrame (rowQueries)

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

structure Group where
  step : Trace
  closing : Trace
  wrapper : Trace
  child : Trace

def Group.start (g : Group) := (arena g.closing 1).1

/-- The first claim is at cell 1's pointer. Skip the tag block and
eight blocks of leg data to reach the verifier base and name index. -/
def Group.call (g : Group) : Call :=
  ⟨arena g.closing, (arena g.closing (g.start + 2 + 16)).1, g.wrapper, g.child⟩

/-- Check the nine blocks of ProgramCall::append at the position used
by closingProg, including the single name. Done must immediately follow. -/
def Group.recorded (g : Group) (i : Installation) (post : Dg) (cash tokens : Word) :=
  let m := arena g.closing
  let c := g.call
  let p := g.start + 2
  let names := (m (p+17)).1
  decide (recAt m g.start = ⟨w64 Closing.boundId,0,0,0⟩ ∧
    recAt m p = recAt c.mem 0 ∧ recAt m (p+2) = recAt c.mem 2 ∧ recAt m (p+4) = post ∧
    recAt m (p+6) = ⟨cash,i.order.asset,tokens,0⟩ ∧ recAt m (p+8) = c.before ∧
    recAt m (p+10) = ⟨(c.mem 6).1,(c.mem 6).2,0,0⟩ ∧
    recAt m (p+12) = chain compress [outerName] ∧ recAt m (p+14) = i.terms ∧
    recAt m (p+16) = ⟨c.ptr,0,names,1⟩ ∧ recAt m names = outerName ∧
    recAt m (p+18) = ⟨w64 Closing.doneId,0,0,0⟩)

/-- The two closed children have key 1, their open Step children key 5.
Compare the entire out-record payload including fuel and return words. -/
def childAt (m : Heap) (idx : Nat) (key : Word) (t : Trace) (nargs : Nat) : Bool :=
  decide (kidKey m idx = key) &&
    (List.range (15 + nargs + 13)).all fun j =>
      kidStream m idx (nameWords+j) == t.entry (entryWord nargs j)

def statement (t : Trace) (abi : StateAbi) (pre post inst : Dg) (outs : List Word) :=
  let r := entry t abi
  decide (t.obl = false ∧ r.arg0 = 0 ∧ r.arg1 = 0 ∧ r.fuelIn = 0x100000000 ∧
    dgAt r.carry 0 = pre ∧ dgAt r.carry 4 = inst ∧
    dgAt (entrySettledRoots.map t.entry) 0 = post ∧ publicOut t abi = outs)

/-- Public physical group boundaries. Only the first header contributes
a deposit. Each of the next two headers contributes one transmitted claim. -/
structure Schedule where
  inst : Dg
  keys : Dg
  vk : Dg
  pre : Dg
  middle : Dg
  post : Dg
  deposit : Crossing
  depositSlot : Word
  depositActs : Word
  creditActs : Word
  collectActs : Word

def Schedule.leftCount (s : Schedule) := s.depositActs + s.creditActs

def batchOut (acts : Word) (claims : List Dg) (ds : List Crossing) :=
  acts :: ((chain compress claims).words ++ ((chain compress (inBlocks ds)).words ++ Dg.zero.words))

def Group.link (g : Group) (s : Schedule) (fold : Trace) (idx : Nat)
    (pre post : Dg) (acts : Word) (y : Dg) (ds : List Crossing) :=
  let k := kidAt (arena fold) idx
  verifies g.closing g.call.ptr outerName &&
    childAt (arena g.closing) 0 5 g.step 4 &&
    childAt (arena fold) idx 1 g.closing 8 &&
    statement g.step stepAbi pre post s.inst (batchOut acts [y] ds) &&
    statement g.closing closingAbi pre post s.inst (batchOut acts [] ds) &&
    decide (dgAt (entry g.closing closingAbi).carry 8 = s.keys ∧
      k.pre = pre ∧ k.post = post ∧ k.outs = batchOut acts [] ds)

def Schedule.check (s : Schedule) (i : Installation) (a b : Group) (fold : Trace) : Bool :=
  ShieldCollect.check i s.vk a.call b.call &&
  a.recorded i (recAt a.call.mem 16) (a.call.mem 808).1 (a.call.mem 816).1 &&
  b.recorded i (recAt b.call.mem 28) 0 0 &&
  a.link s fold 0 s.pre s.middle s.leftCount (paid i a.call) [s.deposit] &&
  b.link s fold 1 s.middle s.post s.collectActs (collected i b.call) [] &&
  statement fold closingAbi s.pre s.post s.inst (batchOut (s.leftCount+s.collectActs) [] [s.deposit]) &&
  decide (dgAt (entry fold closingAbi).carry 8 = s.keys ∧ recAt a.call.mem 4 = s.inst ∧
    s.deposit.to = recAt a.call.mem 10 ∧ s.deposit.to ≠ recAt a.call.mem 2 ∧
    s.deposit.kind = kValue ∧ 0 < s.deposit.n.toNat ∧
    (a.call.mem 6).2.toNat = s.depositSlot.toNat + 1 ∧
    0 < s.depositActs.toNat ∧ 0 < s.creditActs.toNat ∧ 0 < s.collectActs.toNat ∧
    s.depositActs.toNat + s.creditActs.toNat < 2^64)

structure Traces (a b : Group) (fold : Trace) : Prop where
  first : StateTrace solanaSquaredStepBook a.step stepAbi 0
  left : StateTrace Closing.closingBook a.closing closingAbi Closing.entryId
  second : StateTrace solanaSquaredStepBook b.step stepAbi 0
  right : StateTrace Closing.closingBook b.closing closingAbi Closing.entryId
  parent : StateTrace (foldBook none 2) fold closingAbi Fold.entryId

/-- Add just the inputs of the two claims, their singleton chains, and
the one deposit to the compression queries of the checked runs. -/
def extra (s : Schedule) (i : Installation) (a b : Group) :=
  pairInputs i a.call b.call ++
    (chainInputs compress Dg.zero [paid i a.call] ++
    (chainInputs compress Dg.zero [collected i b.call] ++
      chainInputs compress Dg.zero (inBlocks [s.deposit])))

def asked (s : Schedule) (i : Installation) (a b : Group) (fold : Trace) : Asked :=
  fun x y => (x,y) ∈ extra s i a b ∨ rowQueries a.step.spongeRel x y ∨
    rowQueries b.step.spongeRel x y ∨ rowQueries fold.spongeRel x y

variable {s : Schedule} {i : Installation} {a b : Group} {fold : Trace} {Q : Asked}

private theorem comp_rows {book : SemBook} {abi : StateAbi} {n : Nat} {t : Trace}
    (tr : StateTrace book t abi n) (inc : ∀ x y, rowQueries t.spongeRel x y → Q x y) :
    IsComp compress Q t.spongeRel := by
  intro x y r hr
  exact ⟨(compression_ok x y r (tr.sponge _ hr)).1, inc x y ⟨r, hr⟩⟩

theorem step_checked {t : Trace} {pre post inst : Dg} {outs : List Word}
    (tr : StateTrace solanaSquaredStepBook t stepAbi 0)
    (inc : ∀ x y, rowQueries t.spongeRel x y → Q x y)
    (ok : statement t stepAbi pre post inst outs = true) :
    Closing.CheckedBatch compress Q inst pre post outs := by
  obtain ⟨run, id, status, last, words⟩ := tr.opened (sp := t.spongeRel) (fun _ h => h)
  have batch := Closing.checkedBatch_of_step_semantics (comp_rows tr inc) run id status
  obtain ⟨_, _, _, _, first, ledger, final, out⟩ := of_decide_eq_true ok
  rw [← ledger, ← first, ← final, last, ← out, words]
  exact batch

/-- Open a counted Step tape with precisely the claim shown by this
receipt. Chain comparison also recovers the actual deposit and exit lists. -/
theorem single_group {inst pre post y : Dg} {acts : Word} {ds : List Crossing}
    (nb : ¬ Book.Broken compress Q)
    (batch : Closing.CheckedBatch compress Q inst pre post (batchOut acts [y] ds))
    (cy : ChainIn compress Q Dg.zero [y])
    (cd : ChainIn compress Q Dg.zero (inBlocks ds))
    (showing : Closing.Shown_ compress Q (Says i) inst y) :
    Closing.ClosedBy compress Q (Closing.Shown_ compress Q (Says i) inst)
      inst pre post (batchOut acts [] ds) ∧
    ∃ x : Left, BookStep compress Q pre inst post x ∧ x.claims = [y] ∧
      x.deposits = ds ∧ x.exits = [] ∧ x.acts = acts.toNat := by
  obtain ⟨x, step, xin, xo, small⟩ := batch.opening
  obtain ⟨cnt, cl, dp, ex⟩ := outs_eq xo
  have claims := chain_eq nb xin.claims cy cl
  have deposits := inBlocks_inj (chain_eq nb xin.deposits cd dp)
  have exits := outBlocks_inj (m := []) (chain_eq nb xin.exits (m := outBlocks []) trivial ex)
  refine ⟨?_, x, step, claims, deposits, exits, by rw [← cnt, w64_toNat small]⟩
  refine ⟨[⟨post,x⟩], x, [(y,true)], ⟨by simp, ⟨step,trivial⟩, rfl, Left.add_zero x, small⟩,
    ⟨xin.deposits,xin.exits⟩, claims.symm, ?_, trivial, ?_⟩
  · intro z hz
    simp only [List.mem_singleton, Prod.mk.injEq] at hz
    exact hz.1.symm ▸ showing
  · simp only [batchOut, Ac.words, Ac.after, zeroAc, Closing.kept, BitVec.zero_add, cnt,
      deposits, exits]
    rfl

/-- The fold count bound comes from the two accepted children and
the actual emitter arity. No premise about the sum of the actions. -/
private theorem folded {inst pre post : Dg} {outs : List Word} {byClaim : Dg → Prop}
    (tr : StateTrace (foldBook none 2) fold closingAbi Fold.entryId)
    (inc : ∀ x y, rowQueries fold.spongeRel x y → Q x y)
    (ok : statement fold closingAbi pre post inst outs = true)
    (nb : ¬ Book.Broken compress Q)
    (each : ∀ j < 2, let k := kidAt (arena fold) j
      Closing.ClosedBy compress Q byClaim inst k.pre k.post k.outs) :
    Closing.ClosedBy compress Q byClaim inst pre post outs := by
  obtain ⟨run, id, status, last, words⟩ := tr.opened (sp := fold.spongeRel) (fun _ h => h)
  have fr := foldBook_run (comp_rows tr inc) none 2 _ _ run id status
  obtain ⟨_, _, _, _, first, _, final, out⟩ := of_decide_eq_true ok
  rw [← first, ← final, last, ← out, words, GiftDelivery.post, GiftDelivery.outputs]
  rw [fr.post, fr.outs]
  refine Closing.fold_closed nb (by simp) fr.linked (Closing.fold_counts_fit fr (by decide)) ?_
  intro k hk
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hk
  exact each j (List.mem_range.mp hj)

def Exact (Q : Asked) (inst pre post y : Dg) (ds : List Crossing) (acts : Word) :=
  ∃ x : Left, BookStep compress Q pre inst post x ∧ x.claims = [y] ∧
    x.deposits = ds ∧ x.exits = [] ∧ x.acts = acts.toNat

/-- The two group tapes each had exactly their own claim. The same two
receipts show them under the existing bound-leg predicate, in one fold
whose public residual is empty. -/
structure Discharged (s : Schedule) (i : Installation) (a b : Group) (Q : Asked) : Prop where
  first : Exact Q s.inst s.pre s.middle (paid i a.call) [s.deposit] s.leftCount
  second : Exact Q s.inst s.middle s.post (collected i b.call) [] s.collectActs
  closed : Closing.ClosedBy compress Q
    (Closing.Shown_ compress Q (Says i) s.inst) s.inst s.pre s.post
    (batchOut (s.leftCount+s.collectActs) [] [s.deposit])

/-- The premise about both executions is row, link, entry and sponge
validity. Recover the enabled verifier calls at the pointers of the two
transmitted records. Even a collision in the Step comparisons cannot
remove the unconditional receipt conclusions. -/
theorem from_traces_on (tr : Traces a b fold) (ok : s.check i a b fold = true)
    (inc : ∀ x y, asked s i a b fold x y → Q x y) :
    Pair i s.vk a.call b.call ∧
    (Book.Broken compress Q ∨ Discharged s i a b Q) := by
  simp only [Schedule.check, Group.link, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨pair, _⟩, _⟩, left⟩, right⟩, parent⟩, _, inst, _⟩ := ok
  obtain ⟨⟨⟨⟨⟨va, _⟩, _⟩, sa⟩, _⟩, _, pa, qa, oa⟩ := left
  obtain ⟨⟨⟨⟨⟨vb, _⟩, _⟩, sb⟩, _⟩, _, pb, qb, ob⟩ := right
  have h := from_calls (i := i) (a := a.call) (b := b.call)
    (tr.left.checked tr.left.sponge va) (tr.right.checked tr.right.sponge vb) pair
  refine ⟨h, ?_⟩
  by_cases nb : Book.Broken compress Q
  · exact .inl nb
  have cover : Covers Q (extra s i a b) := fun _ _ h => inc _ _ (.inl h)
  obtain ⟨l,r⟩ := h.shows cover.split.1
  rw [inst] at l r
  have ta := step_checked (Q := Q) tr.first (fun _ _ w => inc _ _ (.inr (.inl w))) sa
  have tb := step_checked (Q := Q) tr.second (fun _ _ w => inc _ _ (.inr (.inr (.inl w)))) sb
  obtain ⟨one, x⟩ := single_group nb ta cover.split.2.split.1.chain cover.split.2.split.2.split.2.chain l
  obtain ⟨two, y⟩ := single_group nb tb cover.split.2.split.2.split.1.chain trivial r
  refine .inr ⟨x, y, folded tr.parent (fun _ _ w => inc _ _ (.inr (.inr (.inr w)))) parent nb ?_⟩
  intro j hj
  change Closing.ClosedBy _ _ _ _ (kidAt _ j).pre (kidAt _ j).post (kidAt _ j).outs
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · rwa [pa, qa, oa]
  · rwa [pb, qb, ob]

theorem from_traces (tr : Traces a b fold) (ok : s.check i a b fold = true) :
    Pair i s.vk a.call b.call ∧
    (Book.Broken compress (asked s i a b fold) ∨ Discharged s i a b (asked s i a b fold)) :=
  from_traces_on tr ok (fun _ _ h => h)

/-- The prior state's commitment trees need not all be touched by the
trace. Include their inputs explicitly for refinement to kernel actions. -/
def withPrior (s : Schedule) (i : Installation) (a b : Group) (fold : Trace) (l : L2State) : Asked :=
  fun x y => asked s i a b fold x y ∨ (x,y) ∈ stateInputs compress l

def Schedule.incoming (s : Schedule) : Deposit :=
  ⟨native, s.deposit.n.toNat, wide s.deposit.to, none, none, none⟩

theorem settles {l : L2State} {ds : List Deposit}
    (tr : Traces a b fold) (ok : s.check i a b fold = true)
    (good : Good l) (mints : RegisteredMints compress l)
    (pre : rootOf compress l = s.pre) (queued : ds[l.inbox]? = some s.incoming) :
    let q := withPrior s i a b fold l
    Book.Broken compress q ∨
      ∃ (acts : List (Action Unit)) (final : L2State),
        applyAll (bookCfg compress q ds) (Closing.provenBackend compress q (Says i) s.inst) l acts =
          some final ∧ Good final ∧ StateIn compress q final ∧ RootIn compress q final ∧
        rootOf compress final = s.post ∧ acts.length < 2^64 ∧
        acts.length = (s.leftCount+s.collectActs).toNat ∧
        w64 acts.length = s.leftCount+s.collectActs ∧ acts.flatMap exitsOf = [] := by
  intro q
  have inc : ∀ x y, asked s i a b fold x y → q x y := fun _ _ h => .inl h
  by_cases nb : Book.Broken compress q
  · exact .inl nb
  have span := ((from_traces_on tr ok inc).2.resolve_left nb).closed
  have cover : Covers q (extra s i a b) := fun _ _ h => .inl (.inl h)
  have state : Covers q (stateInputs compress l) := fun _ _ h => .inr h
  obtain ⟨w, roots⟩ := state.state mints
  have next : NextDeposits compress q (bookCfg compress q ds) l.inbox [s.deposit] := by
    intro j hj
    have zero : j = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj)
    subst j
    have kind : s.deposit.kind = kValue := (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2).2.2.2.2.1
    exact ⟨s.incoming, queued, .inl ⟨kind, rfl⟩⟩
  exact Closing.closing_settles (bookCfg_ok nb ds) (Closing.provenBackend_sigs (Says i) s.inst)
    (By := Closing.Shown_ compress q (Says i) s.inst)
    (fun _ h => h.held (Closing.provenBackend_proofs _ _))
    (n := s.leftCount+s.collectActs) (cl := []) (ds := [s.deposit]) (es := [])
    trivial (fun _ h => False.elim (List.not_mem_nil h)) cover.split.2.split.2.split.2.chain
    trivial span good w roots pre next

#assert_std_axioms step_checked single_group folded from_traces_on from_traces settles

end PanZk.Zkvm.SolanaSquared.ShieldCollect
