import Dsig.Sheetpan.TraceRows
import Dsig.Emit.Duplex

/-! # A verified leaf's layout: where the recorded receivers' inputs sit, and the transcript port

A verified leaf runs a compiled receiver at its recording instance (`WiringCRecvRecord`,
`WordRowsCRecvRecord`, `ClaimBatchCRecv`): its program's inputs are the leaves `recv tag d i`,
`draw d`, `coord i` and `cst k a b`, and the rows (`TraceRows.rowsOf`) read each leaf from the slot
of `main` the layout gives it. This module fixes that layout and the transcript port relation
(parts 1 and 2 of the `lv-record` proposal, accepted by the seat's lead):

* `LeafLay`: the slots of the received values, the challenges and the key's constants, and one
  slot the key holds at zero (`zeroRow`).
* `inpOf L ev cs`: the layout of an event list `ev` (the recording's own, `recordedEvents`), read
  as the model reads its environment. A challenge past the `draws ev` drawn, and a received value
  no event logged, read the zero slot, as the model's challenge list and message lists read zero
  past their ends; a value received after more challenges than were drawn reads the one received
  after all of them, as the model's `env.ch.take d` does. So the environment the slots stand for
  (`chOf`, `POf`) is read by the leaves exactly (`draw_at`, `recv_at`), and no hypothesis on which
  leaves the program reads is needed.
* `TranscriptHolds`: from the initial duplex, absorbing the statement's words and the received
  slots' words in event order draws the draw slots' words. With the recording's draw events in
  order (`drawIdx ev = List.range D`, proved per receiver), `drawn_range` reads it challenge by
  challenge.
-/

namespace Dsig.Verifier.LeafLay

open Dsig.Compiler.Trace Dsig.Sheetpan Dsig.Sheetpan.GatesSound Dsig.Sheetpan.TraceRows
open Lean.Grind

set_option autoImplicit false

/-! ## The event list -/

/-- The challenges an event list draws, in order. -/
def drawIdx (ev : List TEv) : List Nat := ev.filterMap fun e => match e with | .draw d => some d | _ => none

/-- The number of challenges drawn. -/
def draws (ev : List TEv) : Nat := (drawIdx ev).length

/-- Value `i` of message `tag` after `d` challenges is received. -/
def logged (ev : List TEv) (tag d i : Nat) : Bool :=
  ev.any fun e => match e with | .recv t' d' i' => t' == tag && d' == d && i' == i | _ => false

/-- One more than the largest index of a received value (`0` when none is). -/
def recvBound (ev : List TEv) : Nat :=
  ev.foldr (fun e m => match e with | .recv _ _ i => max m (i + 1) | _ => m) 0

theorem logged_lt (ev : List TEv) (tag d i : Nat) (h : logged ev tag d i = true) : i < recvBound ev := by
  induction ev with
  | nil => simp [logged] at h
  | cons e ev ih =>
    simp only [logged, List.any_cons, Bool.or_eq_true] at h
    have ih' : logged ev tag d i = true → i < recvBound ev := ih
    cases e with
    | recv t' d' i' =>
      show i < max (recvBound ev) (i' + 1)
      rcases h with h | h
      · simp only [Bool.and_eq_true, beq_iff_eq] at h
        omega
      · have := ih' h; omega
    | absorbWord _ _ => exact ih' (h.resolve_left (by simp))
    | absorb _ _ => exact ih' (h.resolve_left (by simp))
    | draw _ => exact ih' (h.resolve_left (by simp))

theorem drawIdx_append (a b : List TEv) : drawIdx (a ++ b) = drawIdx a ++ drawIdx b := List.filterMap_append

theorem drawIdx_recvs (tag d k : Nat) :
    drawIdx ((List.range k).map fun i => TEv.recv tag d i) = [] := by
  simp [drawIdx, List.filterMap_map]

theorem drawIdx_draw (d : Nat) : drawIdx [TEv.draw d] = [d] := rfl

theorem drawIdx_absorb (tag : Nat) (h : Tree) : drawIdx [TEv.absorb tag h] = [] := rfl

theorem drawIdx_absorbWord (tag : Nat) (w : UInt64) : drawIdx [TEv.absorbWord tag w] = [] := rfl

/-- **The token invariant every recording keeps**: its draw events are the challenges `0 .. d`, in
    order. Each receiver carries it through its run with the instance `{t // Inv t}`. -/
def Inv (t : RTok) : Prop := drawIdx t.ev.toList = List.range t.d

theorem inv_start (s : Array Tree) : Inv (RTok.start s) := rfl

theorem inv_recv (t : RTok) (h : Inv t) (tag d k : Nat) (s : Array Tree) :
    Inv { t with s := s, ev := t.ev ++ ((List.range k).map fun i => TEv.recv tag d i).toArray } := by
  show drawIdx (t.ev ++ _).toList = List.range t.d
  rw [Array.toList_append, drawIdx_append, List.toList_toArray, drawIdx_recvs, List.append_nil]
  exact h

theorem inv_draw (t : RTok) (h : Inv t) (s : Array Tree) :
    Inv { t with s := s, d := t.d + 1, ev := t.ev.push (.draw t.d) } := by
  show drawIdx (t.ev.push _).toList = List.range (t.d + 1)
  rw [Array.toList_push, drawIdx_append, drawIdx_draw, List.range_succ]
  exact congrArg (· ++ [t.d]) h

theorem inv_absorb (t : RTok) (h : Inv t) (tag : Nat) (x : Tree) :
    Inv { t with ev := t.ev.push (.absorb tag x) } := by
  show drawIdx (t.ev.push _).toList = List.range t.d
  rw [Array.toList_push, drawIdx_append, drawIdx_absorb, List.append_nil]
  exact h

theorem inv_absorbWord (t : RTok) (h : Inv t) (tag : Nat) (x : UInt64) :
    Inv { t with ev := t.ev.push (.absorbWord tag x) } := by
  show drawIdx (t.ev.push _).toList = List.range t.d
  rw [Array.toList_push, drawIdx_append, drawIdx_absorbWord, List.append_nil]
  exact h

/-! ## Slots -/

/-- Where a verified leaf's recorded program finds its inputs: slots of `main` (`GatesSound.X`). -/
structure LeafLay where
  /-- Value `i` of the message `tag` received after `d` challenges. -/
  recvSlot : Nat → Nat → Nat → Nat
  /-- Challenge `d`. -/
  drawSlot : Nat → Nat
  /-- A constant read through an operation or a starting value (`cst k a b`): a slot the key or
      the leaf's other receivers fix. -/
  cstSlot : UInt64 → UInt64 → UInt64 → Nat
  /-- A slot the key holds at zero (`zeroRow`). -/
  zSlot : Nat

/-- The slot of challenge `e` among the `draws ev` drawn, the zero slot past them. -/
def LeafLay.chSlot (L : LeafLay) (ev : List TEv) (e : Nat) : Nat := if e < draws ev then L.drawSlot e else L.zSlot

/-- **The layout of an event list.** The point's coordinates are read through `cs` (for the wiring
    and the word rows the challenges themselves, `chSlot`). -/
def LeafLay.inpOf (L : LeafLay) (ev : List TEv) (cs : UInt64 → Nat) : Leaf → Nat
  | .coord i => cs i
  | .recv tag d i =>
    if logged ev tag (min d (draws ev)) i then L.recvSlot tag (min d (draws ev)) i else L.zSlot
  | .draw d => L.chSlot ev d
  | .cst k a b => L.cstSlot k a b
  | _ => L.zSlot

/-- The row holding the zero slot at zero. -/
def zeroRow (z : Nat) : Gen.TRow := fcheck Form.zero Form.zero ([(z, 0)], false)

/-- The five words of slot `s` of `main` that `RegionSem.cell` reads as its limbs (lane 0, slot
    `s`: words `8 s .. 8 s + 4`). -/
def limbs (w : Seg) (s : Nat) : List UInt64 := (List.range 5).map fun k => w (8 * s + k)

section values

variable {F : Type} [CommRing F] (d : Decode F) (seg : Seg)

/-- The challenges the slots hold: the `draws ev` draw slots. -/
def chOf (L : LeafLay) (ev : List TEv) : List F := (List.range (draws ev)).map fun e => X d seg (L.drawSlot e)

/-- The prover's strategy the slots hold: after the challenges `chs`, value `i` of message `tag`
    is its received slot when the event list logs it, zero otherwise. -/
def POf (L : LeafLay) (ev : List TEv) (chs : List F) (tag : Nat) : List F :=
  (List.range (recvBound ev)).map fun i =>
    if logged ev tag chs.length i then X d seg (L.recvSlot tag chs.length i) else 0

variable {d seg}

theorem zeroRow_spec (ps : List Nat) (hd : d.Lawful) (hone : d.ext 1 0 0 0 0 = 1) (z : Nat) (h : AllHold (d := d) (w := seg) (ps := ps) [zeroRow z]) : X d seg z = 0 := by
  have := fcheck_spec hd hone ps _ _ _ (h _ (List.mem_singleton_self _))
  rw [fval_zero, fval_slot] at this
  grind

variable {L : LeafLay} {ev : List TEv} (hz : X d seg L.zSlot = 0)
include hz

theorem chSlot_at (e : Nat) : X d seg (L.chSlot ev e) = (chOf d seg L ev).getD e 0 := by
  unfold LeafLay.chSlot chOf
  by_cases h : e < draws ev
  · simp [h]
  · simp [h, hz, List.getD_eq_getElem?_getD]

theorem recv_at (cs : UInt64 → Nat) (tag e i : Nat) :
    X d seg (L.inpOf ev cs (.recv tag e i)) = (POf d seg L ev ((chOf d seg L ev).take e) tag).getD i 0 := by
  have hlen : ((chOf d seg L ev).take e).length = min e (draws ev) := by simp [chOf]
  simp only [LeafLay.inpOf, POf, hlen]
  by_cases hl : logged ev tag (min e (draws ev)) i = true
  · have hi := logged_lt ev tag _ i hl
    simp [hl, List.getD_eq_getElem?_getD, hi]
  · simp only [hl, Bool.false_eq_true, ↓reduceIte, hz]
    rw [List.getD_eq_getElem?_getD]
    rcases Nat.lt_or_ge i (recvBound ev) with hi | hi
    · simp [hi, hl]
    · simp [hi]

end values

/-! ## The port relation -/

/-- Where an absorbed value sits: the `k`-th event's tree, when it is an `absorb`, is in this
    slot (an input slot, or a fresh slot written out by one row). -/
structure AbsLay where
  absSlot : Nat → Nat

/-- The duplex schedule the events stand for: a statement word absorbs itself, a received or
    absorbed element its five limb words, a challenge draws five words. -/
def schedule (L : LeafLay) (A : AbsLay) (w : Seg) (ev : List TEv) : List Dsig.Emit.Duplex.Op :=
  ev.zipIdx.flatMap fun
    | (.absorbWord _ c, _) => [.absorb c]
    | (.absorb .., k) => (limbs w (A.absSlot k)).map .absorb
    | (.recv tag d i, _) => (limbs w (L.recvSlot tag d i)).map .absorb
    | (.draw _, _) => List.replicate 5 .draw

/-- The words the draw slots hold, in event order. -/
def drawn (L : LeafLay) (w : Seg) (ev : List TEv) : List UInt64 :=
  ev.flatMap fun
    | .draw d => limbs w (L.drawSlot d)
    | _ => []

/-- **The port relation.** From the duplex state `d0` (the initial transcript, or the one the
    leaf's earlier receivers leave), the words drawn while absorbing the statement's words and the
    received slots' words, in event order, are the draw slots' words. -/
def TranscriptHolds [Dsig.Emit.Duplex.Permutation] (L : LeafLay) (A : AbsLay) (w : Seg) (ev : List TEv)
    (d0 : Dsig.Emit.Duplex.Duplex := Dsig.Emit.Duplex.init) : Prop :=
  (Dsig.Emit.Duplex.run (schedule L A w ev) d0).1 = drawn L w ev

theorem drawn_eq (L : LeafLay) (w : Seg) (ev : List TEv) :
    drawn L w ev = (drawIdx ev).flatMap fun e => limbs w (L.drawSlot e) := by
  induction ev with
  | nil => rfl
  | cons e ev ih =>
    cases e <;> simp [drawn, drawIdx] at ih ⊢ <;> rw [ih] <;> rfl

/-- **The drawn words, challenge by challenge**: for a recording whose draw events are `0 .. D`
    in order, the port relation says the duplex draws the five limbs of challenge `0`, then of
    challenge `1`, and so on. -/
theorem drawn_range [Dsig.Emit.Duplex.Permutation] (L : LeafLay) (A : AbsLay) (w : Seg) (ev : List TEv)
    (d0 : Dsig.Emit.Duplex.Duplex) (hidx : drawIdx ev = List.range (draws ev))
    (ht : TranscriptHolds L A w ev d0) :
    (Dsig.Emit.Duplex.run (schedule L A w ev) d0).1 =
      (List.range (draws ev)).flatMap fun e => limbs w (L.drawSlot e) := by
  rw [ht, drawn_eq, hidx]


/-- Return the duplex to the next port only if this recording agrees with
every draw slot. Both the words and the state come from one replay. -/
def replayPort [Dsig.Emit.Duplex.Permutation] (L : LeafLay) (A : AbsLay) (w : Seg)
    (ev : List TEv) (d0 : Dsig.Emit.Duplex.Duplex) : Option Dsig.Emit.Duplex.Duplex :=
  let r := Dsig.Emit.Duplex.run (schedule L A w ev) d0
  if r.1 = drawn L w ev then some r.2 else none

theorem transcript_of_port [Dsig.Emit.Duplex.Permutation] {L : LeafLay} {A : AbsLay}
    {w : Seg} {ev : List TEv} {d0 d1 : Dsig.Emit.Duplex.Duplex}
    (h : replayPort L A w ev d0 = some d1) :
    TranscriptHolds L A w ev d0 ∧ (Dsig.Emit.Duplex.run (schedule L A w ev) d0).2 = d1 := by
  unfold replayPort at h
  dsimp only at h
  split at h
  · exact ⟨by assumption, Option.some.inj h⟩
  · contradiction

#assert_std_axioms logged_lt zeroRow_spec chSlot_at recv_at drawn_eq drawn_range inv_recv inv_draw

end Dsig.Verifier.LeafLay
