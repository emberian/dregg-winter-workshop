-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.TransparentOpeningQueries

/-!
# The bits of drawn words, as steps

A query's place is the low bits of a drawn word, and the grinding check says a drawn word's low bits are zero. A step reads the drawn stream a
value at a time, `w` words as the limbs of one value, so the words are taken apart `w` at a time (`BitsAt`):

* of each word, the bits of the positions below `B` that are not said to be zero are given values, each with `b^2 + b = 0`, and the word's part
  below `B` is their chain `idx_l = b_l + X idx_(l+1)` times `X^skip` (`slotsSteps`);
* of the positions from `B` on, the `w` words' bits at one position are one given value of the subfield of `2^w` elements, `e^(2^w) = e`, and
  their chain is the words' part above (`subSteps`);
* the value read is the sum of the parts, each word's times the power of the field's generator of its limb.

`BitsOk` is what the steps say and `bitsSteps_spec` that they say it. A product a bit and one by `X` a position of a word for the low part, and
`w` products and one by `X` for each position of the `w` words above.
-/

namespace PanZk.Zkvm.TransparentOpeningBits

open PanZk.Zkvm.TransparentRun PanZk.Zkvm.TransparentVm PanZk.Zkvm.TransparentVmSpec PanZk.Zkvm.TransparentVmSumcheck
open PanZk.Zkvm.TransparentOpeningRounds PanZk.Zkvm.TransparentOpeningWeight PanZk.Zkvm.TransparentOpeningFoldSteps
open PanZk.Zkvm.TransparentOpeningQueries
open Dsig.BinField Dsig.Piop

set_option autoImplicit false

variable {F : ChallengeField} {S : Streams}

/-- Each value is zero or one: `b^2 + b = 0`. -/
def BoolL : List F.E → Prop
  | [] => True
  | b :: bs => b * b + b = 0 ∧ BoolL bs

def boolSteps : List V → VM F Unit
  | [] => pure ()
  | b :: bs => do
    let q ← mul b b
    let z ← add q b
    assertZero z
    boolSteps bs

theorem boolSteps_spec : ∀ (bs : List V) (bv : List F.E) (s : St F), Inv S s → HoldsL S s bs bv →
    Spec S s (boolSteps bs) (BoolL bv) (fun _ s' => Same s s')
  | [], _, s, h, hb => by cases hb; exact Spec.pure h _ ⟨rfl, rfl⟩
  | b :: bs, _, s, h, hb => by
    cases hb with | cons h1 h2 =>
    refine Spec.bindT (mul_spec h h1 h1) ?_
    rintro q s1 hE1 ⟨hq, c1, e1⟩
    refine Spec.bindT (add_spec hE1.inv hq (h1.mono hE1)) ?_
    rintro z s2 hE2 ⟨hz, c2, e2⟩
    refine Spec.bind (assertZero_spec hE2.inv hz) ?_
    rintro _ s3 hE3 ⟨c3, e3⟩
    exact (boolSteps_spec bs _ s3 hE3.inv (HoldsL.mono hE3 (HoldsL.mono hE2 (HoldsL.mono hE1 h2)))).conseq Iff.rfl fun _ _ _ hr =>
      ⟨by rw [hr.1, c3, c2, c1], by rw [hr.2, e3, e2, e1]⟩

/-- Each value is of the subfield of `2^w` elements: `e^(2^w) = e`. -/
def SubL (w : Nat) : List F.E → Prop
  | [] => True
  | e :: es => sqIter e w = e ∧ SubL w es

def subSteps (w : Nat) : List V → VM F Unit
  | [] => pure ()
  | e :: es => do
    let p ← sqSteps w e
    assertEq p e
    subSteps w es

theorem subSteps_spec (w : Nat) : ∀ (es : List V) (ev : List F.E) (s : St F), Inv S s → HoldsL S s es ev →
    Spec S s (subSteps w es) (SubL w ev) (fun _ s' => Same s s')
  | [], _, s, h, he => by cases he; exact Spec.pure h _ ⟨rfl, rfl⟩
  | e :: es, _, s, h, he => by
    cases he with | cons h1 h2 =>
    refine Spec.bindT (sqSteps_spec w s h h1) ?_
    rintro p s1 hE1 ⟨hp, c1, e1⟩
    refine Spec.bind (assertEq_spec hE1.inv hp (h1.mono hE1)) ?_
    rintro _ s2 hE2 ⟨c2, e2⟩
    exact (subSteps_spec w es _ s2 hE2.inv (HoldsL.mono hE2 (HoldsL.mono hE1 h2))).conseq Iff.rfl fun _ _ _ hr =>
      ⟨by rw [hr.1, c2, c1], by rw [hr.2, e2, e1]⟩

/-! ## The words' parts below -/

/-- Every given bit of every word is zero or one. -/
def SlotsOk (S : Streams) : List (List At) → Prop
  | [] => True
  | sl :: sls => BoolL (valsAt F S sl) ∧ SlotsOk S sls

/-- Each word's index from its lowest given bit on. -/
def slotsVals (S : Streams) (xc : F.E) : List (List At) → List F.E
  | [] => []
  | sl :: sls => (chainVals xc (valsAt F S sl)).getD 0 0 :: slotsVals S xc sls

def slotsSteps (xc : F.E) (z : V) : List (List At) → VM F (List V)
  | [] => pure []
  | sl :: sls => do
    let bs ← readL sl
    boolSteps bs
    let ch ← chainSteps xc bs
    let rest ← slotsSteps xc z sls
    pure (ch.getD 0 z :: rest)

theorem slotsSteps_spec (xc : F.E) {z : V} : ∀ (sls : List (List At)) (s : St F), Inv S s → Holds S s z 0 →
    Spec S s (slotsSteps xc z sls) (SlotsOk (F := F) S sls) (fun vs s' => HoldsL S s' vs (slotsVals S xc sls) ∧ Same s s')
  | [], s, h, _ => Spec.pure h _ ⟨.nil, rfl, rfl⟩
  | sl :: sls, s, h, hz => by
    refine Spec.bindT (readL_spec h sl) ?_
    rintro bs s1 hE1 ⟨hbs, c1, e1⟩
    refine Spec.bind (boolSteps_spec bs _ s1 hE1.inv hbs) ?_
    rintro _ s2 hE2 ⟨c2, e2⟩
    refine Spec.bindT (chainSteps_spec xc bs _ s2 hE2.inv (HoldsL.mono hE2 hbs)) ?_
    rintro ch s3 hE3 ⟨hch, c3, e3⟩
    have hz3 := ((hz.mono hE1).mono hE2).mono hE3
    refine Spec.bind_T (slotsSteps_spec xc sls s3 hE3.inv hz3) ?_
    rintro rest s4 hE4 ⟨hrest, c4, e4⟩
    exact Spec.pure hE4.inv _ ⟨.cons ((All₂.getD_default hch hz3 0).mono hE4) hrest, by rw [c4, c3, c2, c1], by rw [e4, e3, e2, e1]⟩

/-! ## A value of the drawn stream, taken apart -/

/-- The words of one value of the drawn stream: the word of the stream it starts at; for each of its words where the given bits are, from the
lowest that is not said to be zero up to position `B`, and the constant `X^skip Y^l` of the word's limb `l`; where the values of the positions
from `B` on are; the constants `X` and `X^B`. -/
structure BitsAt (F : ChallengeField) where
  word : Nat
  low : List (List At)
  slot : List F.E
  high : List At
  xc : F.E
  top : F.E

/-- **What the steps say of a value of the drawn stream**: the given bits are bits, the values above are of the subfield, and the value is the
sum of its parts. -/
def BitsOk (S : Streams) (t : BitsAt F) : Prop :=
  SlotsOk (F := F) S t.low ∧ SubL F.words (valsAt F S t.high) ∧
    comb 0 (slotsVals S t.xc t.low ++ [(chainVals t.xc (valsAt F S t.high)).getD 0 0]) (t.slot ++ [t.top]) = extAt S 1 t.word

def bitsSteps (t : BitsAt F) : VM F Unit := do
  let z ← const 0
  let heads ← slotsSteps t.xc z t.low
  let hs ← readL t.high
  subSteps F.words hs
  let hc ← chainSteps t.xc hs
  let r ← lin 0 ((heads ++ [hc.getD 0 z]).zip (t.slot ++ [t.top]))
  let d ← value (.input 1 t.word)
  assertEq r d

theorem bitsSteps_spec {s : St F} (h : Inv S s) (t : BitsAt F) : Spec S s (bitsSteps t) (BitsOk S t) (fun _ s' => Same s s') := by
  unfold bitsSteps
  refine Spec.bindT (const_spec h 0) ?_
  rintro z s1 hE1 ⟨hz, c1, e1⟩
  refine Spec.bind (slotsSteps_spec t.xc t.low s1 hE1.inv hz) ?_
  rintro heads s2 hE2 ⟨hheads, c2, e2⟩
  refine Spec.bindT (readL_spec hE2.inv t.high) ?_
  rintro hs s3 hE3 ⟨hhs, c3, e3⟩
  refine Spec.bind (subSteps_spec F.words hs _ s3 hE3.inv hhs) ?_
  rintro _ s4 hE4 ⟨c4, e4⟩
  refine Spec.bindT (chainSteps_spec t.xc hs _ s4 hE4.inv (HoldsL.mono hE4 hhs)) ?_
  rintro hc s5 hE5 ⟨hhc, c5, e5⟩
  have hz5 := (((hz.mono hE2).mono hE3).mono hE4).mono hE5
  refine Spec.bindT (lin_zip_spec hE5.inv (heads ++ [hc.getD 0 z]) _ (t.slot ++ [t.top]) 0
    (All₂.append (HoldsL.mono hE5 (HoldsL.mono hE4 (HoldsL.mono hE3 hheads))) (.cons (All₂.getD_default hhc hz5 0) .nil))) ?_
  rintro r s6 hE6 ⟨hr, c6, e6⟩
  refine Spec.bindT (value_spec hE6.inv (op := .input 1 t.word) rfl) ?_
  rintro d s7 hE7 ⟨hd, c7, e7⟩
  exact (assertEq_spec hE7.inv (hr.mono hE7) hd).conseq Iff.rfl fun _ _ _ hq =>
    ⟨by rw [hq.1, c7, c6, c5, c4, c3, c2, c1], by rw [hq.2, e7, e6, e5, e4, e3, e2, e1]⟩

/-- Of every value. -/
def AllBitsOk (S : Streams) : List (BitsAt F) → Prop
  | [] => True
  | t :: ts => BitsOk S t ∧ AllBitsOk S ts

def allBitsSteps : List (BitsAt F) → VM F Unit
  | [] => pure ()
  | t :: ts => do
    bitsSteps t
    allBitsSteps ts

theorem allBitsSteps_spec : ∀ (ts : List (BitsAt F)) (s : St F), Inv S s → Spec S s (allBitsSteps ts) (AllBitsOk S ts) (fun _ s' => Same s s')
  | [], s, h => Spec.pure h _ ⟨rfl, rfl⟩
  | t :: ts, s, h => by
    refine Spec.bind (bitsSteps_spec h t) ?_
    rintro _ s1 hE1 ⟨c1, e1⟩
    exact (allBitsSteps_spec ts s1 hE1.inv).conseq Iff.rfl fun _ _ _ hq => ⟨hq.1.trans c1, hq.2.trans e1⟩

#assert_std_axioms boolSteps_spec subSteps_spec slotsSteps_spec bitsSteps_spec allBitsSteps_spec

end PanZk.Zkvm.TransparentOpeningBits
