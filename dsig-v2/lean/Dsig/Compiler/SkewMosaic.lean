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

/-- Splitting a compiler proof at the handover retains both directions. -/
theorem flush_composition {A B : Type} {P : Words → A → Prop} {Q : Words → B → Prop}
    (fast : Split P Silent) (next : Split (fun x y : Words => y = x) Q) (x : Words) :
    (∃ b, Q x b) ↔ ∃ a, P x a :=
  (fast.skew flushSplit next).iff x

variable {b : SkewMosaicBook} {i j k m : Tier} {x y y' z : Words} {es fs : List Effects}

/-- Composing across a silent cut preserves order on both sides of the boundary. -/
theorem stitchSkew (left : Run b i j x y es) (right : Run b k m y' z fs)
    (order : j.rank ≤ k.rank) (q : Cut) (slack : Silent y q)
    (link : q.flush.view = y') : Run b i m x z (es ++ fs) := by
  have he : y = y' := (flushSplit.complete y q slack).symm.trans link
  rw [← he] at right
  exact .join left order right

theorem Run.monotone (h : Run b i j x y es) :
    i.rank ≤ j.rank ∧ clock b.schema x < clock b.schema y := by
  induction h with
  | one h =>
    obtain ⟨r, _, w, hw, rfl, rfl, _⟩ := h
    exact ⟨Nat.le_refl _, hw.advances⟩
  | join _ h _ a d => exact ⟨Nat.le_trans a.1 (Nat.le_trans h d.1), Nat.lt_trans a.2 d.2⟩

theorem stitchSkew_fast_base_fallback {u v : Words} {gs : List Effects}
    (fast : Run b .fast .fast x y es) (base : Run b .base .base y' u fs)
    (slow : Run b .fallback .fallback v z gs)
    (p q : Cut) (hp : Silent y p) (hq : Silent u q)
    (h1 : p.flush.view = y') (h2 : q.flush.view = v) :
    Run b .fast .fallback x z ((es ++ fs) ++ gs) :=
  stitchSkew (stitchSkew fast base (by decide) p hp h1) slow (by decide) q hq h2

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
