-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Compiler.VirtualMosaic
import Dsig.Compiler.SkewPass
import Dsig.Compiler.SlabMemory
import Dsig.Piop.MemTwist
import Dsig.Piop.PointerLinkSound
import Dsig.Piop.HotwireLink
import Dsig.Piop.HotwireCarry

/-!
# Regional slab composition over a common ordered continuation

A region may choose its own physical wire numbers. Its boundary is the registered
tuple in schema order, including the clock. Internal flush steps have no tape
events and preserve the decoded tuple. The region implementation and the global
memory and call arguments are separate obligations. This file proves how local
steps and their observations compose, independently of the instruction set.
-/
namespace Dsig.Compiler.SkewMosaic

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SkewPass Dsig.Piop
open Dsig.Piop.Twist CommRingOps

set_option autoImplicit false

abbrev Word := BitVec 64
abbrev Words := List Word
abbrev Lane := Nat → Word

inductive Tier where
  | fast | base | fallback
  deriving DecidableEq, Repr

def Tier.rank : Tier → Nat
  | .fast => 0
  | .base => 1
  | .fallback => 2

structure Schema where
  continuationArity : Nat
  pc : Nat
  clock : Nat
  text : List Words
  rodata : List Words

structure ReadPort where
  text : Bool
  index : Nat
  outputs : List Nat

structure CellPort where
  addr : Nat
  old : Nat
  inc : Nat

structure StorePort where
  cell : CellPort
  src : Nat
  logBytes : Nat

structure CallPort where
  tag : Nat
  args : List Nat
  results : List Nat

structure CallRecord where
  tag : Nat
  args : Words
  results : Words

inductive SpanKind where
  | copy | fill | compare | initial | final

structure Region where
  circuit : SlabCircuit
  layout : VirtualMosaic.Layout
  entry : List Nat
  exit : List Nat
  reads : List ReadPort
  cells : List CellPort
  stores : List StorePort
  shifts : List Router.Router
  spans : List (SpanKind × SlabMemory.SpanPorts)
  calls : List CallPort

structure SkewMosaicBook where
  schema : Schema
  fastRegions : List Region
  baseRegions : List Region
  fallbackRegion : Region

def SkewMosaicBook.atTier (b : SkewMosaicBook) : Tier → List Region
  | .fast => b.fastRegions
  | .base => b.baseRegions
  | .fallback => [b.fallbackRegion]

def CellPort.op (p : CellPort) (w : Lane) : MemTwist.TOp Word 64 :=
  ⟨w p.addr >>> 3, w p.old, w p.old ^^^ w p.inc⟩

theorem cell_increment (p : CellPort) (w : Lane) : (p.op w).inc = w p.inc := by
  simp [MemTwist.TOp.inc, CellPort.op, ← BitVec.xor_assoc]

def StorePort.OK (p : StorePort) (w : Lane) : Prop :=
  let off := (w p.cell.addr).toNat % 8
  p.logBytes < 4 ∧ off + 2 ^ p.logBytes ≤ 8 ∧
    (p.cell.op w).wr = Router.storeWord (w p.cell.old) (w p.src) (2 ^ p.logBytes) off

def ReadPort.OK (p : ReadPort) (s : Schema) (w : Lane) : Prop :=
  (if p.text then s.text else s.rodata)[(w p.index).toNat]? = some (p.outputs.map w)

def CallPort.record (p : CallPort) (w : Lane) : CallRecord :=
  ⟨p.tag, p.args.map w, p.results.map w⟩

structure Effects where
  cells : List (MemTwist.TOp Word 64)
  batches : List (SpanKind × MemBatch.Batch Words Words)
  calls : List CallRecord

def Region.effects (r : Region) (w : Lane) : Effects :=
  ⟨r.cells.map (·.op w) ++ r.stores.map (fun p => p.cell.op w),
    r.spans.map (fun p => (p.1, p.2.batch w)), r.calls.map (·.record w)⟩

def clock (s : Schema) (xs : Words) := (xs.getD s.clock 0#64).toNat

/-- A region's local obligations on its extracted words. Global consistency
is checked on the concatenated effects, including across handovers. -/
structure Local (s : Schema) (r : Region) (w : Lane) : Prop where
  bounds : s.pc < s.continuationArity ∧ s.clock < s.continuationArity ∧ s.pc ≠ s.clock
  ports : r.entry.length = s.continuationArity ∧ r.exit.length = s.continuationArity
  fits : ∀ i ∈ r.entry ++ r.exit, i < r.circuit.numWords
  layout : r.layout.Valid
  wf : r.circuit.WF
  sat : r.circuit.Sat [] w
  reads : ∀ p ∈ r.reads, p.OK s w
  stores : ∀ p ∈ r.stores, p.OK w
  shifts : ∀ p ∈ r.shifts, p.Fits ∧ p.LaneOk Dsig.BinField.K192
    (fun i => (w (i / 64)).getLsbD (i % 64))
  advances : clock s (r.entry.map w) < clock s (r.exit.map w)

def Step (b : SkewMosaicBook) (k : Tier) (x y : Words) (e : Effects) : Prop :=
  ∃ r ∈ b.atTier k, ∃ w, Local b.schema r w ∧ x = r.entry.map w ∧
    y = r.exit.map w ∧ e = r.effects w

/-- A schedule need not group its lanes by region ID. It can move to a
more general tier at any matching exit, never back into a faster tier. -/
inductive Run (b : SkewMosaicBook) : Tier → Tier → Words → Words → List Effects → Prop where
  | one {k x y e} : Step b k x y e → Run b k k x y [e]
  | join {i j k m x y z es fs} : Run b i j x y es → j.rank ≤ k.rank →
      Run b k m y z fs → Run b i m x z (es ++ fs)

/-- A flush may materialize pending register values. Its architectural
observation includes *every* continuation word and has no external effects. -/
structure Cut where
  saved : Words
  pending : List (Nat × Word)

def Cut.view (q : Cut) : Words :=
  q.pending.foldl (fun xs p => xs.set p.1 p.2) q.saved

def Cut.flush (q : Cut) : Cut := ⟨q.view, []⟩

def Silent (x : Words) (q : Cut) : Prop := q.view = x

/-- Realignment in the sense of SkewPass. Both directions preserve the entire tuple. -/
def flushSplit : Split Silent (fun x y : Words => y = x) where
  extract _ y := ⟨y, []⟩
  lift _ q := q.view
  sound _ _ h := h
  complete _ _ h := h

variable {b : SkewMosaicBook} {i j k m : Tier} {x y z : Words} {es fs : List Effects}
variable {p q r : Cut}

namespace Cut

/-- Issue one write for each changed slot, in schema order. -/
def changes (i : Nat) : Words → Words → List (Nat × Word)
  | a :: as, d :: ds =>
    if a = d then changes (i + 1) as ds else (i, d) :: changes (i + 1) as ds
  | _, _ => []

private theorem set_next (pre tail : Words) (a d : Word) :
    (pre ++ a :: tail).set pre.length d = pre ++ d :: tail := by
  induction pre with
  | nil => rfl
  | cons w pre ih => simp [ih]

private theorem changes_apply (as ds pre : Words) (hlen : as.length = ds.length) :
    (changes pre.length as ds).foldl (fun xs p => xs.set p.1 p.2) (pre ++ as) = pre ++ ds := by
  induction as generalizing ds pre with
  | nil => cases ds with
    | nil => rfl
    | cons => simp at hlen
  | cons a as ih =>
    cases ds with
    | nil => simp at hlen
    | cons d ds =>
      have h := ih ds (pre ++ [d]) (by simpa using hlen)
      simp only [List.length_append, List.length_singleton, List.append_assoc,
        List.singleton_append] at h
      rw [changes]
      split
      · rename_i he; subst a; exact h
      · rw [List.foldl_cons, set_next]; exact h

def stage (q : Cut) (out : Words) : Cut :=
  ⟨q.saved, q.pending ++ changes 0 q.view out⟩

theorem stage_view (h : q.view.length = y.length) : (q.stage y).view = y := by
  unfold stage view
  rw [List.foldl_append]
  exact changes_apply q.view y [] h

/-- Materialize a prefix of the backlog. A later handover may see any such prefix. -/
def drain (q : Cut) (n : Nat) : Cut :=
  ⟨(q.pending.take n).foldl (fun xs p => xs.set p.1 p.2) q.saved, q.pending.drop n⟩

theorem drain_view (q : Cut) (n : Nat) : (q.drain n).view = q.view := by
  simp only [drain, view, ← List.foldl_append, List.take_append_drop]

theorem drain_all (q : Cut) : q.drain q.pending.length = q.flush := by
  simp [drain, flush, view]

/-- The incoming region can recover each slot independently, forwarding the latest
pending value if one exists. This implementation never writes the saved tuple. -/
def load (q : Cut) : Words :=
  List.ofFn fun i : Fin q.saved.length =>
    q.pending.foldl (fun v p => if p.1 = i.val then p.2 else v) q.saved[i]

private theorem writes_length (ps : List (Nat × Word)) (xs : Words) :
    (ps.foldl (fun ys p => ys.set p.1 p.2) xs).length = xs.length := by
  induction ps generalizing xs <;> simp_all

private theorem load_slot (ps : List (Nat × Word)) (xs : Words) (i : Nat) (hi : i < xs.length) :
    ps.foldl (fun v p => if p.1 = i then p.2 else v) xs[i] =
      (ps.foldl (fun ys p => ys.set p.1 p.2) xs)[i]'(by rwa [writes_length]) := by
  induction ps generalizing xs with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.foldl_cons]
    rw [← ih (xs.set p.1 p.2) (by simpa using hi)]
    split
    · rename_i he; subst i; rw [List.getElem_set_self]
    · rename_i he; rw [List.getElem_set_ne he]

theorem load_view (q : Cut) : q.load = q.view := by
  apply List.ext_getElem (by simp [load, view, writes_length])
  intro i hi _
  simp only [load, List.length_ofFn] at hi
  simp only [load, List.getElem_ofFn]
  exact load_slot q.pending q.saved i hi

end Cut

/-- The physical execution carries a write buffer. Each region consumes the independently
forwarded slots, stages its actual outputs, and may retire any number of outstanding writes.
The final word tuple is the exit read from the last local region. -/
inductive Deferred (b : SkewMosaicBook) :
    Tier → Tier → Cut → Cut → Words → List Effects → Prop where
  | one {k : Tier} {q : Cut} {y : Words} {e : Effects} : Step b k q.load y e → Deferred b k k q (q.stage y) y [e]
  | join {i j k m : Tier} {p q r : Cut} {y z : Words} {es fs : List Effects} : Deferred b i j p q y es → j.rank ≤ k.rank →
      Deferred b k m q r z fs → Deferred b i m p r z (es ++ fs)
  | drain {i j : Tier} {p q : Cut} {y : Words} {es : List Effects} : Deferred b i j p q y es → (n : Nat) →
      Deferred b i j p (q.drain n) y es

theorem Deferred.sound (h : Deferred b i j p q y es) :
    Run b i j p.view y es ∧ q.view = y := by
  induction h with
  | @one k q y e h =>
    rw [Cut.load_view] at h
    refine ⟨.one h, Cut.stage_view ?_⟩
    obtain ⟨r, _, w, hw, hq, rfl, _⟩ := h
    rw [hq, List.length_map, List.length_map, hw.ports.1, hw.ports.2]
  | join _ order _ ha hb =>
    rw [ha.2] at hb
    exact ⟨.join ha.1 order hb.1, hb.2⟩
  | drain _ n ih => exact ⟨ih.1, (Cut.drain_view _ n).trans ih.2⟩

theorem Deferred.silent (h : Deferred b i j p q y es) : Silent y q := h.sound.2

/-- Every ordinary run generates a physical cut, even when its input already had pending writes. -/
theorem Run.defer (h : Run b i j x y es) (start : p.view = x) : ∃ q, Deferred b i j p q y es := by
  induction h generalizing p with
  | one h =>
    rw [← start, ← Cut.load_view] at h
    exact ⟨_, .one h⟩
  | join _ order _ ha hb =>
    obtain ⟨q, hq⟩ := ha start
    obtain ⟨r, hr⟩ := hb hq.sound.2
    exact ⟨r, .join hq order hr⟩

/-- A handover checks the whole incoming tuple using slot forwarding. The
materialized cut is derived from the regional execution, including partial drains. -/
theorem stitchSkew (left : Deferred b i j p q y es)
    (right : Deferred b k m ⟨q.load, []⟩ r z fs) (order : j.rank ≤ k.rank) :
    q.load = y ∧ Deferred b i m p r z (es ++ fs) ∧ Run b i m p.view z (es ++ fs) := by
  have flushed := left.drain q.pending.length
  rw [Cut.drain_all, Cut.flush, ← Cut.load_view] at flushed
  have joined := Deferred.join flushed order right
  exact ⟨q.load_view.trans left.sound.2, joined, joined.sound.1⟩

/-- A compiler split for each side of this execution. The first implements
the run reaching the handover. The second implements the continuation from
a materialized tuple. Extract at the actual buffered cut and lift from its
forwarded slots. Both round trips must meet at the same complete tuple. -/
theorem flush_composition {A B : Type} {P : Words → A → Prop} {Q : Words → B → Prop}
    (fast : Split P (fun w c => Deferred b i j p c w es))
    (next : Split (fun w u => u = w ∧ Deferred b k m ⟨u, []⟩ r z fs) Q)
    (left : Deferred b i j p q y es) (right : Deferred b k m ⟨q.load, []⟩ r z fs)
    (order : j.rank ≤ k.rank) :
    P y (fast.extract y q) ∧ Q y (next.lift y q.load) ∧
    (fast.lift y (fast.extract y q)).flush.saved = next.extract y (next.lift y q.load) ∧
    next.lift y (fast.lift y (fast.extract y q)).load = next.lift y q.load ∧
    Run b i m p.view z (es ++ fs) := by
  obtain ⟨link, _, run⟩ := stitchSkew left right order
  have ha := fast.sound y q left
  have hb := next.complete y q.load ⟨link, right⟩
  have ready : (fast.lift y (fast.extract y q)).view = y :=
    flushSplit.complete y _ (Deferred.silent (fast.complete y _ ha))
  exact ⟨ha, hb, ready.trans (next.sound y _ hb).1.symm,
    congrArg (next.lift y) ((Cut.load_view _).trans (ready.trans link.symm)), run⟩

theorem Run.monotone (h : Run b i j x y es) :
    i.rank ≤ j.rank ∧ clock b.schema x < clock b.schema y := by
  induction h with
  | one h =>
    obtain ⟨r, _, w, hw, rfl, rfl, _⟩ := h
    exact ⟨Nat.le_refl _, hw.advances⟩
  | join _ h _ a d => exact ⟨Nat.le_trans a.1 (Nat.le_trans h d.1), Nat.lt_trans a.2 d.2⟩

/-- The base and fallback consume their predecessors' forwarded slots.
Both architectural endpoints follow from the three executions. -/
theorem stitchSkew_fast_base_fallback {u : Words} {s : Cut} {gs : List Effects}
    (fast : Deferred b .fast .fast p q y es)
    (base : Deferred b .base .base ⟨q.load, []⟩ r u fs)
    (slow : Deferred b .fallback .fallback ⟨r.load, []⟩ s z gs) :
    q.load = y ∧ r.load = u ∧ Deferred b .fast .fallback p s z ((es ++ fs) ++ gs) ∧
    Run b .fast .fallback p.view z ((es ++ fs) ++ gs) := by
  obtain ⟨h, joined, _⟩ := stitchSkew fast base (by decide)
  exact ⟨h, stitchSkew joined slow (by decide)⟩

/-- Two successive writes to the same slot. Reusing the saved value, taking
the first write, or skipping the second would give the wrong next input. -/
#tooth stale_continuation_rejected :
    let p : Cut := ⟨[0, 7], []⟩
    let q := (p.stage [1, 7]).stage [2, 7]
    q.pending = [(0, 1), (0, 2)] ∧ (q.drain 1).saved = [1, 7] ∧
      (q.drain 1).load = [2, 7] ∧ q.load ≠ q.saved ∧ q.load ≠ (q.drain 1).saved := by
  decide

/-- Fully drain a staged implementation of an architectural run. -/
theorem Run.materialize (h : Run b i j p.view y es) : Deferred b i j p ⟨y, []⟩ y es := by
  obtain ⟨q, hq⟩ := h.defer (p := p) rfl
  have endRun := hq.drain q.pending.length
  rw [Cut.drain_all, Cut.flush, hq.sound.2] at endRun
  exact endRun

/-- Compile a run returning its words to a buffered run. Extraction uses
forwarding and the reverse direction drains all the generated writes. -/
def reachSplit (b : SkewMosaicBook) (i j : Tier) (p : Cut) (es : List Effects) :
    Split (fun y u => Run b i j p.view u es ∧ u = y) (fun y q => Deferred b i j p q y es) where
  extract _ q := q.load
  lift _ u := ⟨u, []⟩
  sound _ q h := by
    have he := q.load_view.trans h.sound.2
    exact ⟨he.symm ▸ h.sound.1, he⟩
  complete _ _ h := by
    obtain ⟨run, rfl⟩ := h
    exact run.materialize

/-- Install a tuple into an initially cleared register bank by issuing its
nonzero writes. -/
def install (u : Words) := (Cut.mk (List.replicate u.length 0) []).stage u

theorem install_view (u : Words) : (install u).view = u :=
  Cut.stage_view (by simp [Cut.view])

/-- A continuation can take a materialized input or read the initial
register writes by forwarding. -/
def resumeSplit (b : SkewMosaicBook) (k m : Tier) (z : Words) (fs : List Effects) :
    Split (fun y u => u = y ∧ Deferred b k m ⟨u, []⟩ ⟨z, []⟩ z fs)
      (fun y c => Silent y c ∧ Run b k m c.load z fs) where
  extract _ c := c.load
  lift _ u := install u
  sound _ c h := ⟨c.load_view.trans h.1, Run.materialize (p := ⟨c.load, []⟩) h.2⟩
  complete _ u h := by
    refine ⟨(install_view u).trans h.1, ?_⟩
    rw [Cut.load_view, install_view]
    exact h.2.sound.1

/-- A live continuation supplies a nonempty submission to the skew pass.
Both histories grow and the target receives exactly the installed register bank. -/
theorem deliver_continuation (h : Run b k m y z fs) :
    let S := (resumeSplit b k m z fs).toSkew y
    ∀ l : S.Leave, ∃ (e : S.Enter) (g : S.Hom (S.leave l) (S.enter e)),
      (S.abs g).val.map (List.map Subtype.val) = [[y]] ∧
      (S.con g).val.map (List.map Subtype.val) = [[install y]] ∧
      (S.absOb (S.enter e)).length = (S.absOb (S.leave l)).length + 1 ∧
      (S.conOb (S.enter e)).length = (S.conOb (S.leave l)).length + 1 := by
  intro S l
  let w : {u : Words // u = y ∧ Deferred b k m ⟨u, []⟩ ⟨z, []⟩ z fs} :=
    ⟨y, rfl, Run.materialize (p := ⟨y, []⟩) h⟩
  let e : S.Enter := (Delivery.history (.inr l), [[w]])
  let g : S.Hom (S.leave l) (S.enter e) := Delivery.Transfer.realize l [[w]]
  refine ⟨e, g, rfl, rfl, ?_, ?_⟩
  · exact (congrArg List.length (S.abs g).property.symm).trans List.length_append
  · exact (congrArg List.length (S.con g).property.symm).trans List.length_append

/-! ### A three-tier execution with a read and a call at each clock tick -/

namespace ClockExample

open Dsig.Piop.MosaicGbf2Acc

def tick : Region :=
  let slot : MosaicSubcubeSlot := ⟨0, 8, 0⟩
  { circuit := { numWords := 3, pubIoWords := [], andRows := [] }
    layout := ⟨8, 0, [⟨slot, .direct slot⟩], ⟨8, [slot]⟩⟩
    entry := [0, 1], exit := [0, 2]
    reads := [⟨true, 1, [1, 2]⟩]
    cells := [], stores := [], shifts := [], spans := []
    calls := [⟨7, [1], [2]⟩] }

def book (table : List Words) : SkewMosaicBook :=
  ⟨⟨2, 0, 1, table, []⟩, [tick], [tick], tick⟩

def effect (t u : Word) : Effects := ⟨[], [], [⟨7, [t], [u]⟩]⟩

private theorem valid : tick.layout.Valid := by
  constructor
  · rfl
  · simp [tick, MosaicSubcubeSlot.validIn]
  · intro i h
    change i < 2 ^ 8 at h
    simp [tick, VirtualMosaic.Segment.hit, MosaicSubcubeSlot.prefixIdx, Nat.div_eq_of_lt h]
  · simp [tick]
  · simp [tick]

theorem tick_step (tier : Tier) {table : List Words} {t u : Word}
    (entry : table[t.toNat]? = some [t, u]) (advance : t.toNat < u.toNat) :
    Step (book table) tier [0, t] [0, u] (effect t u) := by
  let w : Lane := fun i => if i = 0 then 0 else if i = 1 then t else u
  refine ⟨tick, by cases tier <;> exact List.mem_cons_self .., w, ?_, rfl, rfl, rfl⟩
  refine ⟨by simp [book], ⟨rfl, rfl⟩, ?_, valid, ?_, ?_, ?_,
    (fun _ h => nomatch h), (fun _ h => nomatch h), advance⟩
  · simp [tick] <;> omega
  · simp [tick, SlabCircuit.WF, SlabCircuit.allAndRows, SlabCircuit.allShoutReads]
  · simp [tick, SlabCircuit.Sat, SlabCircuit.allAndRows, SlabCircuit.allShoutReads]
  · intro d hd
    obtain rfl := List.mem_singleton.mp hd
    exact entry

/-- Every handover must forward a newly written clock. Each call reports
the two clock values of its own step, in their original order. -/
#tooth three_ticks :
    Run (book [[0, 1], [1, 2], [2, 3]]) .fast .fallback [0, 0] [0, 3]
      [effect 0 1, effect 1 2, effect 2 3] := by
  let table : List Words := [[0, 1], [1, 2], [2, 3]]
  let p : Cut := ⟨[0, 0], []⟩
  let q := p.stage [0, 1]
  let r := (Cut.mk q.load []).stage [0, 2]
  have fast : Deferred (book table) .fast .fast p q [0, 1] [effect 0 1] :=
    .one (tick_step .fast (table := table) (t := 0) (u := 1) rfl (by decide))
  have base : Deferred (book table) .base .base ⟨q.load, []⟩ r [0, 2] [effect 1 2] :=
    .one (tick_step .base (table := table) (t := 1) (u := 2) rfl (by decide))
  have slow : Deferred (book table) .fallback .fallback ⟨r.load, []⟩
      ((Cut.mk r.load []).stage [0, 3]) [0, 3] [effect 2 3] :=
    .one (tick_step .fallback (table := table) (t := 2) (u := 3) rfl (by decide))
  exact (stitchSkew_fast_base_fallback fast base slow).2.2.2

/-- Two writes to slot one before the base takes over. Exactly one has
retired, so the base has to obtain the second clock by forwarding. Both
compiler witnesses and the entire execution follow from the handover. -/
#tooth partial_drain_handover :
    let b := book [[0, 1], [1, 2], [2, 3]]
    let p : Cut := ⟨[0, 0], []⟩
    let q := ((p.stage [0, 1]).stage [0, 2]).drain 1
    q.saved = [0, 1] ∧ q.pending = [(1, 2)] ∧ (install q.load).pending = [(1, 2)] ∧
    Run b .fast .fast [0, 0] q.load [effect 0 1, effect 1 2] ∧
    Silent [0, 2] (install q.load) ∧ Run b .base .base (install q.load).load [0, 3] [effect 2 3] ∧
    Run b .fast .base [0, 0] [0, 3] [effect 0 1, effect 1 2, effect 2 3] := by
  intro b p q
  let table : List Words := [[0, 1], [1, 2], [2, 3]]
  have f : Deferred b .fast .fast p (p.stage [0, 1]) [0, 1] [effect 0 1] :=
    .one (tick_step .fast (table := table) (t := 0) (u := 1) rfl (by decide))
  have g : Deferred b .fast .fast (p.stage [0, 1]) ((p.stage [0, 1]).stage [0, 2]) [0, 2] [effect 1 2] :=
    .one (tick_step .fast (table := table) (t := 1) (u := 2) rfl (by decide))
  have fast : Deferred b .fast .fast p q [0, 2] [effect 0 1, effect 1 2] :=
    (Deferred.join f (by decide) g).drain 1
  have base : Deferred b .base .base ⟨q.load, []⟩ ⟨[0, 3], []⟩ [0, 3] [effect 2 3] :=
    Run.materialize (.one (tick_step .base (table := table) (t := 2) (u := 3) rfl (by decide)))
  obtain ⟨⟨hf, _⟩, ⟨hs, hb⟩, _, _, run⟩ :=
    flush_composition (reachSplit _ _ _ _ _) (resumeSplit _ _ _ _ _) fast base (by decide)
  exact ⟨rfl, rfl, rfl, hf, hs, hb, run⟩

#assert_std_axioms tick_step three_ticks partial_drain_handover

end ClockExample

/-- Adding certified fast regions never invalidates a base or fallback run. -/
theorem Run.extend (h : Run b i j x y es) (more : List Region) :
    Run {b with fastRegions := more ++ b.fastRegions} i j x y es := by
  induction h with
  | @one k _ _ _ h =>
    obtain ⟨r, hr, w, hw⟩ := h
    refine .one ⟨r, ?_, w, hw⟩
    cases k with
    | fast => exact List.mem_append.mpr (.inr hr)
    | _ => exact hr
  | join _ h _ a d => exact .join a h d

/-- The specification can track memory, spans and an external tape together. -/
theorem composition (spec : Words → Words → List Effects → Prop)
    (localSound : ∀ k x y e, Step b k x y e → spec x y [e])
    (compose : ∀ x y z es fs, spec x y es → spec y z fs → spec x z (es ++ fs))
    (h : Run b i j x y es) : spec x y es := by
  induction h with
  | one h => exact localSound _ _ _ _ h
  | join _ _ _ a d => exact compose _ _ _ _ _ a d

/-- A wrong coordinate anywhere in the continuation is seen by PointerLink
except at the counted compression collisions. -/
theorem continuation_rejects {E : Type} [LawfulIntegralDomain E] [DecidableEq E]
    (S : List E) (hs : S.Nodup) (a d : Words) (hl : a.length = d.length) (hne : a ≠ d) :
    ((tuples S (6 + d.length)).filter (fun r => decide
      (PointerLink.portDefect (r.take 6) (r.drop 6) (a.map BitVec.toNat) (d.map BitVec.toNat) = zero))).length *
        S.length ≤ (6 + d.length) * S.length ^ (6 + d.length) := by
  have bounds : ∀ xs : Words, ∀ n ∈ xs.map BitVec.toNat, n < 2 ^ 64 := by
    intro xs n hn
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hn
    exact w.isLt
  have diff : a.map BitVec.toNat ≠ d.map BitVec.toNat := by
    intro he
    apply hne
    have he' := congrArg (List.map (BitVec.ofNat 64)) he
    simpa [List.map_map, Function.comp_def] using he'
  simpa using PointerLink.port_defect_rejects S hs _ _ (by simpa using hl) (bounds a) (bounds d) diff

#assert_std_axioms stitchSkew stitchSkew_fast_base_fallback Run.extend Run.monotone composition
  Deferred.sound Deferred.silent Run.defer Run.materialize reachSplit resumeSplit install_view deliver_continuation
  Cut.load_view Cut.stage_view stale_continuation_rejected
  flush_composition continuation_rejects cell_increment

/-! ## Reading both ends of each step from one state table -/

private theorem run_prefix (state : Nat → Words) (tier : Nat → Tier) (effect : Nat → Effects)
    (n : Nat) (steps : ∀ t, t ≤ n → Step b (tier t) (state t) (state (t + 1)) (effect t))
    (order : ∀ t, t < n → (tier t).rank ≤ (tier (t + 1)).rank) :
    Run b (tier 0) (tier n) (state 0) (state (n + 1)) ((List.range (n + 1)).map effect) := by
  induction n with
  | zero => exact .one (steps 0 (by decide))
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton]
    exact .join (ih (fun t ht => steps t (by omega)) (fun t ht => order t (by omega)))
      (order n (by omega)) (.one (steps _ (Nat.le_refl _)))

/-- The region tables enumerate exactly the public number of active rows.
Each local step reads its ports at σ and σ+1. Recover the execution order,
including the order of memory and call effects, from the coverage identity.
Per-tier parity on consecutive public intervals enforces tier order. -/
theorem run_of_coverage {E : Type} [LawfulIntegralDomain E]
    {T : Nat} (pos : 0 < T) (state : Nat → Words) (σ : Fin T → Nat)
    (tier : Fin T → Tier) (effect : Fin T → Effects)
    (cover : HotwireLink.Coverage (R := E) σ)
    (steps : ∀ g, Step b (tier g) (state (σ g)) (state (σ g + 1)) (effect g))
    (bounds : Nat → Nat) (mono : ∀ i j, i ≤ j → bounds i ≤ bounds j)
    (tiers : HotwireLink.TierCoverage (R := E) σ (fun g => (tier g).rank) bounds) :
    ∃ row : Nat → Fin T, (∀ t, t < T → σ (row t) = t) ∧
      (∀ g, ∃ t < T, row t = g) ∧
      Run b (tier (row 0)) (tier (row (T - 1))) (state 0) (state T)
        ((List.range T).map (fun t => effect (row t))) := by
  have order := HotwireLink.tier_order σ (fun g => (tier g).rank) bounds mono cover tiers
  obtain ⟨inv, hinv, hall⟩ := HotwireLink.coverage_permutation σ cover
  let row := fun t => inv (if h : t < T then ⟨t, h⟩ else ⟨0, pos⟩)
  have atCycle : ∀ t, t < T → σ (row t) = t := by
    intro t ht
    simp [row, ht, hinv]
  refine ⟨row, atCycle, ?_, ?_⟩
  · intro g
    obtain ⟨j, hj⟩ := hall g
    exact ⟨j.val, j.isLt, by simpa [row, j.isLt] using hj⟩
  · have run := run_prefix (b := b) state (fun t => tier (row t)) (fun t => effect (row t))
      (T - 1) (by
        intro t ht
        simpa only [atCycle t (by omega)] using steps (row t)) (by
        intro t ht
        apply order
        rw [atCycle t (by omega), atCycle (t + 1) (by omega)])
    rwa [Nat.sub_add_cancel pos] at run

/-- The same one-hot base addresses every word of an aligned SlabMemory
span. The final carry test rules out byte-address wrap as well as word
indices outside RAM. The field point need not be Boolean. -/
theorem span_block {E : Type} [LawfulIntegralDomain E]
    (p : SlabMemory.SpanPorts) (w : Lane) (ws : List Nat) (width : ws.sum ≤ 61)
    (es : Nat → Nat → E) (ds : Nat → Nat) (base : HotwireCarry.Base ws es ds)
    (keys : p.span.key = [.key (BitVec.ofNat 64 (8 * Shared.baseOf ws ds)) 3])
    (fits : HotwireCarry.overflow ws es (p.span.n - 1) = zero)
    (r : List E) (hr : r.length = ws.sum) :
    ∀ l, l < (p.batch w).n →
      let a := Shared.baseOf ws ds + l
      8 * a < 2 ^ 64 ∧ (p.batch w).key l = [BitVec.ofNat 64 (8 * a)] ∧
        HotwireCarry.phi ws es l r = eqTab r a := by
  intro l hl
  obtain ⟨ha, he⟩ := (HotwireCarry.block_iff LawfulIntegralDomain.zero_ne_one.symm
    ws es ds base p.span.n r hr).mp fits l hl
  have bound : 2 ^ ws.sum ≤ 2 ^ 61 := Nat.pow_le_pow_right (by decide) width
  refine ⟨by dsimp; omega, ?_, he⟩
  simp only [SlabMemory.SpanPorts.batch, SlabMemory.SpanW.batch, keys, List.map_cons,
    List.map_nil, SlabMemory.BField.val, Nat.shiftLeft_eq, ← BitVec.ofNat_add, Nat.mul_add,
    Nat.mul_comm l]

#assert_std_axioms run_of_coverage span_block

end Dsig.Compiler.SkewMosaic
