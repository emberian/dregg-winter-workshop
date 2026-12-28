-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredPool5FlowClearTableRead

/-! From the actual words selected by the observer to the order
statement and account replay. The verified statement is supplied by
the receiver, separately from the table. Inspecting the table is a
local operation. Proof acceptance alone does not supply these words. -/

namespace PanZk.Zkvm.SolanaSquared.Pool5FlowClear.ProofTable

open PanZk.Zkvm.SemBookWP (Heap)
open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SolanaSquared.Fold
open PanZk.Zkvm.SolanaSquared.DirectoryIndex
open PanZk.Pool.FlowCurve (FlowStepSchedule)

set_option autoImplicit false

def Input.record (v : Input) := recOfVals ((stateEntryRecord ordersAbi false).map v.entry)

def Input.answer (v : Input) := recAt v.mem (v.mem v.record.ret).1

def header (p : Prior) (st : List Word) (v : Input) :=
  let r := v.record
  decide (st = statement v.entry ∧ v.entry entryWEn = BitVec.allOnes 64 ∧
    (stateEntryCircuit ordersAbi false).Sat v.entry ∧
    r.region = 10#64 ∧ r.status = 0#64 ∧ r.arg0 = 0 ∧ r.arg1 = 0 ∧ r.fuelIn = 0x100000000 ∧
    dgAt r.carry 0 = p.pre ∧ dgAt r.carry 4 = p.terms ∧ (v.mem 7#64).1 = 2) &&
    arenaOK v.mem v.entry (stateEntryArenaPorts ordersAbi false)

def Input.copy (v : Input) :=
  decide ((stateEntryRecord ordersAbi false).map v.entry =
    (compile ordersRegion).record.map v.rows.root)

def Tree.orders (t : Tree) := [t.spend.a.result, t.spend.b.result]

private def agrees (mem : Heap) (r s : SRec) :=
  decide (r.region = s.region ∧ r.status = s.status ∧ r.carry = s.carry ∧
    recAt mem r.ret = recAt mem s.ret)

private theorem agrees_of_check {mem : Heap} {r s : SRec} (ok : agrees mem r s = true) :
    Agrees mem r s := by
  obtain ⟨a,b,c,d⟩ := of_decide_eq_true ok
  exact ⟨a,b,c,d⟩

private instance (mem : Heap) (f : Frame) (r : SRec) :
    Decidable (SameOrder mem permute f r) := by
  unfold SameOrder
  infer_instance

/-- Check both calls in the order used by the account. The canonical
reader does not know the VM's local return-pair addresses or fuel. -/
def aligned (mem : Heap) (t : Tree) : Bool :=
  match orderRows mem permute with
  | [r,s] => agrees mem t.spend.a.result r && agrees mem t.spend.b.result s &&
      t.orders.all (fun x => decide (SameOrder mem permute (frameAt mem) x))
  | _ => false

theorem aligned_ok {mem : Heap} {t : Tree} (ok : aligned mem t = true) :
    PanZk.Pool.SwapClear.Each (Agrees mem) t.orders (orderRows mem permute) ∧
      ∀ r ∈ t.orders, SameOrder mem permute (frameAt mem) r := by
  unfold aligned at ok
  split at ok
  · rename_i a b eq
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨first, second⟩, all⟩ := ok
    rw [eq]
    exact ⟨.cons (agrees_of_check first) (.cons (agrees_of_check second) .nil), all⟩
  · cases ok

def Input.wired (v : Input) (t : Tree) :=
  decide (v.record = t.root.result ∧ t.machine.a.result.arg1 = (v.mem 806#64).1 ∧
    t.machine.b.result.arg1 = (v.mem 1472#64).1 ∧ t.machine.a.result.status = 0 ∧
    t.machine.b.result.status = 0) && connected t && aligned v.mem t

def inspect (p : Prior) (st : List Word) (v : Input) : Option Tree :=
  if header p st v && v.copy && v.links && decide (program spendBook = identity) then
    (rowsRun v.mem v.sorted).bind fun t => if v.wired t then some t else none
  else none

structure Inspected (p : Prior) (st : List Word) (v : Input) (t : Tree) : Prop where
  book : program spendBook = identity
  transcript : st = identity ++ publicWords v.entry ++ shapeWords
  live : v.entry entryWEn = BitVec.allOnes 64
  sat : (stateEntryCircuit ordersAbi false).Sat v.entry
  copied : (stateEntryRecord ordersAbi false).map v.entry =
    (compile ordersRegion).record.map v.rows.root
  calls : connected t = true
  rows : Ran v.mem t
  paired : PanZk.Pool.SwapClear.Each (Agrees v.mem) t.orders (orderRows v.mem permute)
  statements : ∀ r ∈ t.orders, SameOrder v.mem permute (frameAt v.mem) r
  pinned : v.record.region = 10#64 ∧ v.record.status = 0#64 ∧
    v.record.arg0 = 0 ∧ v.record.arg1 = 0 ∧ v.record.fuelIn = 0x100000000 ∧
    dgAt v.record.carry 0 = p.pre ∧ dgAt v.record.carry 4 = p.terms
  count : (v.mem 7#64).1 = 2
  root : v.record = t.root.result
  bases : t.machine.a.result.arg1 = (v.mem 806#64).1 ∧ t.machine.b.result.arg1 = (v.mem 1472#64).1
  links : v.links = true
  returned : dgAt (entrySettledRoots.map v.entry) 0 = v.answer

variable {p : Prior} {st : List Word} {v : Input} {t : Tree}

theorem inspected (ok : inspect p st v = some t) : Inspected p st v t := by
  unfold inspect at ok
  obtain ⟨guard, ok⟩ := guards_passed ok
  obtain ⟨node, run, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨edges, ok⟩ := guards_passed ok
  cases Option.some.inj ok
  simp only [header, Input.copy, Bool.and_eq_true, decide_eq_true_eq] at guard
  obtain ⟨⟨⟨⟨⟨auth, en, sat, id, status, arg0, arg1, fuel, pre, terms, count⟩, reads⟩, copy⟩, links⟩, book⟩ := guard
  simp only [Input.wired, Bool.and_eq_true, decide_eq_true_eq] at edges
  obtain ⟨⟨⟨root, a, b, _, _⟩, calls⟩, matched⟩ := edges
  obtain ⟨orders, statements⟩ := aligned_ok matched
  have h := ((stateEntry_reads ordersAbi false v.entry sat v.mem (arena_reads reads)).2.1
    (show v.entry entryWStatus = 0#64 from status)).1
  exact ⟨book, auth, en, sat, copy, calls, rows_ran run, orders, statements, ⟨id, status, arg0, arg1, fuel, pre, terms⟩,
    count, root, ⟨a,b⟩, links, congrArg (fun ws => dgAt ws 0) h⟩

/-- Absolute indices in the actual verifier's absorption, including
the six book words, domain and rounds before SemVmStatement. -/
theorem Inspected.fields (h : Inspected p st v t) :
    st.length = 59 ∧ st.take 8 = program spendBook ∧ st.drop 27 = shapeWords ∧
    dgAt st 12 = p.pre ∧ dgAt st 23 = p.terms ∧
    st.getD 16 0 = t.root.result.ret ∧ st.getD 17 0 = t.root.result.fuelOut ∧
    dgAt st 19 = v.answer := by
  obtain ⟨_, _, _, _, _, pre, terms⟩ := h.pinned
  rw [h.transcript, h.book, ← h.root]
  exact ⟨statement_length v.entry, rfl, rfl, pre, terms, rfl, rfl, h.returned⟩

theorem changed_statement (ok : inspect p st v = some t)
    {other : List Word} (diff : other ≠ st) : inspect p other v = none := by
  cases eq : inspect p other v with
  | none => rfl
  | some u => exact absurd ((inspected eq).transcript.trans (inspected ok).transcript.symm) diff

/-- The omitted calls are exactly the two verifier entries' digest,
replay, segment, tree and column subtrees. -/
theorem Inspected.boundary (h : Inspected p st v t) :
    t.remaining.map SRec.region = [1,2,4,3,8,1,2,4,3,8] := by
  obtain ⟨_, _, _, _, _, a, b⟩ := of_decide_eq_true h.calls
  rw [Tree.remaining, List.map_append, a, b]; rfl

def Inspected.orders (h : Inspected p st v t) (rest : ∀ c ∈ t.remaining, Valid v.mem c) : OrdersRun :=
  ⟨v.mem, v.record, h.root.symm ▸ h.rows.close h.calls rest⟩

/-- The part of the parent that can be executed with the opened
cumulative demand, without a proof of the ten outstanding calls. -/
structure Opening where
  prior : Prior
  root : Dg
  inbox : Word
  accounts : Accounts
  fission : List UInt8
  pool : Dg
  schedule : FlowStepSchedule

def replay (x : Opening) (st : List Word) (v : Input) : Option (Tree × Pool5FlowClear.Effect) :=
  (inspect x.prior st v).bind fun tree =>
    if accountsOK x.root x.inbox x.prior x.pool x.accounts then
      (step x.fission x.prior v.mem x.pool x.schedule).bind fun e =>
        if v.answer = e.digest then some (tree,e) else none
    else none

variable {x : Opening} {e : Pool5FlowClear.Effect}

structure Replayed (x : Opening) (st : List Word) (v : Input) (t : Tree)
    (e : Pool5FlowClear.Effect) : Prop where
  selected : Inspected x.prior st v t
  accounts : accountsOK x.root x.inbox x.prior x.pool x.accounts = true
  computed : step x.fission x.prior v.mem x.pool x.schedule = some e
  applied : Applied x.fission x.prior v.mem x.pool x.schedule e
  digest : v.answer = e.digest
  settled : dgAt (entrySettledRoots.map v.entry) 0 = e.digest

theorem replayed (ok : replay x st v = some (t,e)) : Replayed x st v t e := by
  obtain ⟨tree, read, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨acc, ok⟩ := guards_passed ok
  obtain ⟨out, run, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨answer, ok⟩ := guards_passed ok
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ok)
  have h := inspected read
  exact ⟨h, acc, run, applied run, answer, h.returned.trans answer⟩

/-- Splice the observed rows into the real registered parent. This
direction produces parent success. Its residual checks concern the same
machine calls and the same admission inputs, never an approval root. -/
theorem Replayed.complete (h : Replayed x st v t e)
    (rest : ∀ c ∈ t.remaining, Valid v.mem c)
    (g : Installed) (b : BatchInput)
    (same : g.fission = x.fission ∧ b.accounts = x.accounts ∧ b.poolData = x.pool ∧
      b.sum (h.selected.orders rest) x.prior = x.schedule)
    {child : TransparentMachine.Child}
    (reg : BankedSpendReceiver.register g.descriptor g.circuit = some child)
    (pins : (orderRows v.mem permute).all (receiptPins permute (frameAt v.mem) g.descriptor) = true)
    (pub : admitted g x.prior (h.selected.orders rest) b = true) :
    parent g x.root x.inbox x.prior (h.selected.orders rest) b = some e := by
  let o := h.selected.orders rest
  have matched : o.matchesPrior x.prior = true := decide_eq_true h.selected.pinned
  obtain ⟨book, pages, pool, demand⟩ := same
  have applyStep : step g.fission x.prior o.mem b.poolData (b.sum o x.prior) = some e := by
    rw [book, pool, show b.sum o x.prior = _ from demand]
    exact h.computed
  have acc : accountsOK x.root x.inbox x.prior b.poolData b.accounts = true := by
    rw [pool, pages]; exact h.accounts
  have pin : o.rows.all (receiptPins permute o.frame g.descriptor) = true := pins
  have replayEntry : o.answer = e.digest := h.digest
  change parent g x.root x.inbox x.prior o b = _
  have fits : fitsArena o.mem = true := h.applied.arena
  have frame : frameOK x.prior o.mem = true := h.applied.frame
  rw [parent, matched, fits, frame, h.applied.window, acc, if_pos (by decide), reg]
  simp only [Option.bind_some, pin, show admitted g x.prior o b = true from pub, Bool.and_true, ite_true,
    applyStep, replayEntry]


open PanZk.Pool.GlobalNullifiers PanZk.Pool.GlobalNullifiers.Located
open PanZk.Zkvm.SortedGapNft
open PanZk.Zkvm.SolanaSquared.Pool5Leg

/-- Conditional only on the result of the executable local replay.
This establishes the physical transition relative to the supplied
opening. It does not claim the admission or deal was authenticated. -/
theorem Replayed.transition (h : Replayed x st v t e) :
    let b := beforeAt v.mem
    let rs := t.orders
    let f := frameAt v.mem
    let edits := editsAt v.mem permute
    beforeView v.mem permute f b = x.prior.pre ∧
    f.terms.commit compress = x.prior.terms ∧
    dgAt (entrySettledRoots.map v.entry) 0 = Book.chain compress (rs.flatMap (fields v.mem)) ∧
    x.prior.tx = x.prior.transaction compress e.chosenRoute.ask.isSome ∧
    x.prior.fee.toNat = feeFor x.schedule ∧
    e.result.movement.d0 + (e.chosenRoute.delta x.prior x.pool).1 + x.prior.fee.toNat = 0 ∧
    e.result.movement.d1 + (e.chosenRoute.delta x.prior x.pool).2 = 0 ∧
    Checked x.prior.ladder x.schedule (rs.map (readSpend v.mem)) b.pending (reserveAt v.mem)
      e.chosenRoute.idx (e.chosenRoute.execution x.prior x.pool).2 e.result ∧
    edits.map Edit.nf = nfKeys v.mem permute rs ∧
    ∃ u, Accepted (gapLeaf permute) (pair permute 27) MAX_400 maxDepth b.nfs edits u ∧
      afterView v.mem permute f b rs u e.result = e.post := by
  have rep := h.applied.replayed
  unfold replayAt at rep
  rw [← row_replay h.selected.paired] at rep
  unfold replayState at rep
  split at rep
  case isFalse => cases rep
  rename_i guards
  obtain ⟨terms, _, _, _, _, _, _, _, _, before, keys⟩ := guards
  obtain ⟨_, _, rep⟩ := Option.bind_eq_some_iff.mp rep
  obtain ⟨u, accept, rep⟩ := Option.bind_eq_some_iff.mp rep
  obtain ⟨r, run, rep⟩ := Option.bind_eq_some_iff.mp rep
  dsimp only at rep
  split at rep
  case isFalse => cases rep
  obtain ⟨post, result⟩ := Prod.mk.inj (Prod.mk.inj (Option.some.inj rep)).2
  rw [result] at run post
  obtain ⟨_, _, _, tx, fee⟩ := of_decide_eq_true h.applied.priced
  have same : t.orders.flatMap (fields v.mem) = (orderRows v.mem permute).flatMap (fields v.mem) := by
    suffices ∀ {rs ss : List SRec}, PanZk.Pool.SwapClear.Each (Agrees v.mem) rs ss →
        rs.flatMap (fields v.mem) = ss.flatMap (fields v.mem) from this h.selected.paired
    intro rs ss ok
    induction ok with
    | nil => rfl
    | cons a _ ih => rw [List.flatMap_cons, List.flatMap_cons, ih]; simp only [fields, publicAt, a.carry]
  have digestEq := h.applied.digest
  rw [← same] at digestEq
  exact ⟨before, terms, h.settled.trans digestEq.symm, tx, fee, h.applied.money,
    h.applied.goods, checked run, keys, u, insertAll_sound permute accept, post⟩

#assert_std_axioms Inspected.fields changed_statement aligned_ok Replayed.transition inspected Inspected.boundary replayed Replayed.complete

end PanZk.Zkvm.SolanaSquared.Pool5FlowClear.ProofTable
