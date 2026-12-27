-- SPDX-License-Identifier: AGPL-3.0-or-later
import Solana.BankKey
import PanZk.Solana.StepComplete
import PanZk.Solana.ArxFill

/-!
# Every bank has a satisfying trace of the circuit at its shape

`BankKey.bankCanon.sound` says a proof under `bankKey s` establishes `Bank s.length`. This module
proves the converse direction for the key: a bank step the fold accepts has a satisfying trace of
`BankStep.stepCircuit` at the bank's shape.

A bank's change table is regrouped per address (`FoldChain.G`: an address, its old image and its
new image) and its shape is `shapeOf`: per address the two image lengths and, for two images of
one length, the word of their first differing byte (`diffAt`, as the emitter's `firstDiff`).

## The trace of one change table

`changeVal` gives every word of one change's region its value: the lattice term of each image
(`StepComplete.termVal`), the address bytes, the five checks of each image, the differing word's
carry and the borrow chain to the next address. `stepVal` places them change by change.
`steps_complete`: a trace holding them satisfies every fixed row, every block and every BLAKE3
compression of the changes, and its final accumulator words hold `stepOut`.
-/

namespace Solana.BankComplete

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open PanZk.Solana.BankStep
open PanZk.Solana.LatticeSlab (sumAcc termWords termFixed termBlock termInsts termRootInsts imageBase
  imageOf imageOf_length constWords constCount constRows)
open PanZk.Solana.LatticePack (accWord laneOf coordOf PInstSat)
open PanZk.Solana.Blake3Arx (InstSat)
open PanZk.Solana.ShaComplete (ofU u_ofU)
open PanZk.Solana.TermComplete (TreeFill leWord)
open PanZk.Solana.StepComplete
open FoldChain (G)

set_option autoImplicit false

abbrev Bytes := List UInt8

/-! ## The shape of a table of address changes -/

/-- The word of the first byte where two images of one length differ. -/
def diffOf (g : G) : Nat :=
  match g.old, g.new with
  | some x, some y => if x.length = y.length then diffAt x y / 4 else 0
  | _, _ => 0

def shapeOne (g : G) : Change := ⟨g.old.map List.length, g.new.map List.length, diffOf g⟩

/-- **The shape of a table**: per address, the image length on each side and the differing word. -/
def shapeOf (gs : List G) : List Change := gs.map shapeOne

theorem shapeOne_wf (g : G) (ok : g.Ok) : (shapeOne g).WF := by
  refine ⟨?_, fun l e => ?_, fun l e => ?_, fun l eo en => ?_⟩
  · cases ho : g.old with
    | some _ => exact .inl (by simp [shapeOne, ho])
    | none =>
      cases hn : g.new with
      | some _ => exact .inr (by simp [shapeOne, hn])
      | none => exact absurd (ho.trans hn.symm) ok.differ
  · obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 e
    exact (ok.old x hx).1.len
  · obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 e
    exact (ok.new x hx).1.len
  · obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 eo
    obtain ⟨y, hy, hl⟩ := Option.map_eq_some_iff.1 en
    have ne : x ≠ y := fun e => ok.differ (by rw [hx, hy, e])
    have ds := diffAt_spec x y hl.symm ne
    simp only [shapeOne, diffOf, hx, hy, hl, ↓reduceIte]
    omega

/-! ## The values of one change -/

/-- One side's term, or nothing. -/
def sideVal (fill : Nat → Nat → Nat → Bytes → Nat → BitVec 64) (b : Nat) (o : Option Bytes) (add : Bool)
    (av : Nat → BitVec 64) (k : Nat) : BitVec 64 :=
  match o with
  | some x => termVal fill cbase b x add av k
  | none => 0

def sideOut (fill : Nat → Nat → Nat → Bytes → Nat → BitVec 64) (b : Nat) (o : Option Bytes) (add : Bool)
    (av : Nat → BitVec 64) : Nat → BitVec 64 :=
  match o with
  | some x => termAfter fill cbase b x add av
  | none => av

/-- The accumulator values after one change. -/
def changeOut (fill : Nat → Nat → Nat → Bytes → Nat → BitVec 64) (g : G) (b : Nat)
    (av : Nat → BitVec 64) : Nat → BitVec 64 :=
  sideOut fill (b + sideWords (g.old.map List.length)) g.new true (sideOut fill b g.old false av)

def liveOpt (o : Option Bytes) (j : Nat) : BitVec 64 :=
  match o with
  | some x => liveVal x j
  | none => 0

def diffOpt (g : G) : BitVec 64 :=
  match g.old, g.new with
  | some x, some y => diffVal x y (diffOf g)
  | _, _ => 0

/-- **The words of one change**, from `b`: its terms, its address bytes, its checks, and the
borrow chain to the next address `nk`. -/
def changeVal (fill : Nat → Nat → Nat → Bytes → Nat → BitVec 64) (g : G) (more : Bool) (nk : Bytes)
    (b : Nat) (av : Nat → BitVec 64) (k : Nat) : BitVec 64 :=
  let p := placeOne (shapeOne g) more b
  let nb := b + sideWords (g.old.map List.length)
  if k < nb then sideVal fill b g.old false av k
  else if k < p.sb then sideVal fill nb g.new true (sideOut fill b g.old false av) k
  else if k < p.fo then keyVal g.key (k - p.sb)
  else if k < p.fn then liveOpt g.old (k - p.fo)
  else if k < p.db then liveOpt g.new (k - p.fn)
  else if k < p.ob then diffOpt g
  else bor (keyVal g.key) (keyVal nk) 32 (k - p.ob)

def nextKey : List G → Bytes
  | [] => []
  | g :: _ => g.key

/-- **The words of all changes**, from `b`, entering with the accumulator values `av`. -/
def stepVal (fill : Nat → Nat → Nat → Bytes → Nat → BitVec 64) : List G → Nat → (Nat → BitVec 64) →
    Nat → BitVec 64
  | [], _, _, _ => 0
  | g :: gs, b, av, k =>
    if k < (placeOne (shapeOne g) (!gs.isEmpty) b).next then
      changeVal fill g (!gs.isEmpty) (nextKey gs) b av k
    else stepVal fill gs (placeOne (shapeOne g) (!gs.isEmpty) b).next (changeOut fill g b av) k

/-- The accumulator values after all changes. -/
def stepOut (fill : Nat → Nat → Nat → Bytes → Nat → BitVec 64) : List G → Nat → (Nat → BitVec 64) →
    Nat → BitVec 64
  | [], _, av => av
  | g :: gs, b, av => stepOut fill gs (placeOne (shapeOne g) (!gs.isEmpty) b).next (changeOut fill g b av)

/-- The terms of images whose length and base satisfy `Ok` are satisfied by their values with
the compression values `fill`. -/
def TermFill (fill : Nat → Nat → Nat → Bytes → Nat → BitVec 64) (Ok : Nat → Nat → Prop) : Prop :=
  ∀ (b : Nat) (img : Bytes) (add : Bool) (A : Nat × Nat) (av : Nat → BitVec 64)
    (w : Nat → BitVec 64), Ok img.length b → 0 < img.length → img.length ≤ 2 ^ 32 →
    cbase + constWords ≤ b → ConstVals w cbase →
    (∀ k, b ≤ k → k < b + termWords img.length → w k = termVal fill cbase b img add av k) →
    (∀ r, r < 256 → w (accWord A r) = av r) →
    (∀ r ∈ termFixed img.length cbase b, r.Sat w) ∧
    (∀ r ∈ (termBlock img.length add A b).unrollAnd, r.Sat w) ∧
    (∀ x ∈ termInsts img.length cbase b, InstSat w x) ∧
    (∀ x ∈ termRootInsts img.length cbase b, PInstSat w x) ∧
    (∀ r, r < 256 → w (accWord (sumAcc img.length b) r) = termAfter fill cbase b img add av r) ∧
    imageOf w (imageBase b) img.length = img ∧
    ∀ j, j ≤ img.length / 4 → w (imageBase b + j) = ofU (leWord img j)

/-! ## One side -/

theorem sideWords_map (o : Option Bytes) (b : Nat) :
    sideWords ((o.map List.length).map (·, b) |>.map Prod.fst) = sideWords (o.map List.length) := by
  cases o <;> rfl

theorem side_complete (fill : Nat → Nat → Nat → Bytes → Nat → BitVec 64)
    (Ok : Nat → Nat → Prop) (hfill : TermFill fill Ok) (w : Nat → BitVec 64)
    (o : Option Bytes) (ho : ∀ x, o = some x → Live x) (b : Nat) (hb : cbase + constWords ≤ b)
    (hc : ConstVals w cbase)
    (hok : ∀ x, o = some x → Ok x.length b) (add : Bool) (A : Nat × Nat)
    (av : Nat → BitVec 64)
    (hv : ∀ k, b ≤ k → k < b + sideWords (o.map List.length) → w k = sideVal fill b o add av k)
    (hA : ∀ r, r < 256 → w (accWord A r) = av r) :
    (∀ r ∈ termAtFixed ((o.map List.length).map (·, b)), r.Sat w) ∧
    (∀ blk ∈ termAtBlocks add A ((o.map List.length).map (·, b)), ∀ r ∈ blk.unrollAnd, r.Sat w) ∧
    (∀ x ∈ termInstsAt ((o.map List.length).map (·, b)), InstSat w x) ∧
    (∀ x ∈ termRootAt ((o.map List.length).map (·, b)), PInstSat w x) ∧
    (∀ r, r < 256 → w (accWord (termAt add A ((o.map List.length).map (·, b))).2 r) = sideOut fill b o add av r) ∧
    sideImage w ((o.map List.length).map (·, b)) = o ∧
    (∀ x, o = some x → ∀ j, j ≤ x.length / 4 → w (imageBase b + j) = ofU (leWord x j)) := by
  cases o with
  | none =>
    refine ⟨by simp [termAtFixed], by simp [termAtBlocks], by simp [termInstsAt], by simp [termRootAt],
      fun r hr => ?_, rfl, fun _ e => nomatch e⟩
    simp only [Option.map_none, termAt, sideOut]
    exact hA r hr
  | some x =>
    have live := ho x rfl
    obtain ⟨hF, hB, hI, hP, hO, hIm, hW⟩ := hfill b x add A av w (hok x rfl) (by have := live.len.1; omega)
      (by have := live.len.2; unfold maxImage at this; omega) hb hc (fun k h1 h2 => hv k h1 h2) hA
    refine ⟨hF, ?_, hI, hP, hO, ?_, fun y e => ?_⟩
    · intro blk hb
      simp only [Option.map_some, termAtBlocks, List.mem_singleton] at hb
      subst hb
      exact hB
    · simp only [Option.map_some, sideImage, hIm]
    · cases e; exact hW

/-! ## One change -/

theorem place_facts (g : G) (more : Bool) (b : Nat) :
    let p := placeOne (shapeOne g) more b
    p.old = (g.old.map List.length).map (·, b) ∧
    p.new = (g.new.map List.length).map (·, b + sideWords (g.old.map List.length)) ∧
    p.diff = diffOf g ∧
    p.sb = b + sideWords (g.old.map List.length) + sideWords (g.new.map List.length) ∧
    p.fo = p.sb + 32 ∧ p.fn = p.fo + (if g.old.isSome then 5 else 0) ∧
    p.db = p.fn + (if g.new.isSome then 5 else 0) ∧
    p.ob = p.db + (if (shapeOne g).sameLen then 1 else 0) ∧
    p.next = p.ob + (if more then 32 else 0) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, rfl, rfl⟩
  · rcases g with ⟨k, o, n⟩; cases o <;> rfl
  · rcases g with ⟨k, o, n⟩; cases n <;> rfl

theorem sideWords_some (x : Bytes) : sideWords ((some x).map List.length) = termWords x.length := rfl

/-- **One change is satisfied.** A trace holding a change's words satisfies its fixed rows, its
blocks and its compressions; its accumulator words after the change hold `changeOut`. -/
theorem change_complete (fill : Nat → Nat → Nat → Bytes → Nat → BitVec 64)
    (Ok : Nat → Nat → Prop) (hfill : TermFill fill Ok)
    (g : G) (ok : g.Ok) (more : Bool) (nk : Bytes) (b : Nat) (hb : cbase + constWords ≤ b)
    (A : Nat × Nat) (av : Nat → BitVec 64)
    (w : Nat → BitVec 64) (hc : ConstVals w cbase) (hok : ∀ q ∈ (placeOne (shapeOne g) more b).sides, Ok q.2.1 q.2.2)
    (hv : ∀ k, b ≤ k → k < (placeOne (shapeOne g) more b).next → w k = changeVal fill g more nk b av k)
    (hA : ∀ r, r < 256 → w (accWord A r) = av r) :
    (∀ r ∈ changeFixed (placeOne (shapeOne g) more b), r.Sat w) ∧
    (∀ blk ∈ changeBlocks A (placeOne (shapeOne g) more b), ∀ r ∈ blk.unrollAnd, r.Sat w) ∧
    (∀ x ∈ termInstsAt (placeOne (shapeOne g) more b).old ++
      termInstsAt (placeOne (shapeOne g) more b).new, InstSat w x) ∧
    (∀ x ∈ termRootAt (placeOne (shapeOne g) more b).old ++
      termRootAt (placeOne (shapeOne g) more b).new, PInstSat w x) ∧
    (∀ r, r < 256 → w (accWord (changeRows A (placeOne (shapeOne g) more b)).2 r) = changeOut fill g b av r) ∧
    (∀ i, i < 32 → w ((placeOne (shapeOne g) more b).sb + i) = keyVal g.key i) ∧
    (more = true → ∀ k, k < 32 →
      w ((placeOne (shapeOne g) more b).ob + k) = bor (keyVal g.key) (keyVal nk) 32 k) ∧
    (placeOne (shapeOne g) more b).oldImage w = g.old ∧
    (placeOne (shapeOne g) more b).newImage w = g.new := by
  obtain ⟨hold, hnew, hdiff, hsb, hfo, hfn, hdb, hob, hnext⟩ := place_facts g more b
  generalize hP : placeOne (shapeOne g) more b = P at *
  have nbP : b + sideWords (g.old.map List.length) ≤ P.sb := by omega
  have r1 : ∀ k, b ≤ k → k < b + sideWords (g.old.map List.length) →
      w k = sideVal fill b g.old false av k := fun k h1 h2 => by
    rw [hv k h1 (by omega), changeVal, hP]
    simp only []
    rw [if_pos h2]
  have r2 : ∀ k, b + sideWords (g.old.map List.length) ≤ k →
      k < b + sideWords (g.old.map List.length) + sideWords (g.new.map List.length) →
      w k = sideVal fill (b + sideWords (g.old.map List.length)) g.new true
        (sideOut fill b g.old false av) k := fun k h1 h2 => by
    rw [hv k (by omega) (by omega), changeVal, hP]
    simp only []
    rw [if_neg (by omega), if_pos (by omega)]
  have rk : ∀ i, i < 32 → w (P.sb + i) = keyVal g.key i := fun i hi => by
    rw [hv _ (by omega) (by omega), changeVal, hP]
    simp only []
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
  have liveOld : ∀ x, g.old = some x → ∀ j, j < 5 → w (P.fo + j) = liveVal x j := fun x hx j hj => by
    rw [hx] at hfn
    simp only [Option.isSome_some, ↓reduceIte] at hfn
    rw [hv _ (by omega) (by omega), changeVal, hP]
    simp only []
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
      Nat.add_sub_cancel_left, hx]
    rfl
  have liveNew : ∀ y, g.new = some y → ∀ j, j < 5 → w (P.fn + j) = liveVal y j := fun y hy j hj => by
    rw [hy] at hdb
    simp only [Option.isSome_some, ↓reduceIte] at hdb
    rw [hv _ (by omega) (by omega), changeVal, hP]
    simp only []
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
      Nat.add_sub_cancel_left, hy]
    rfl
  have so := side_complete fill Ok hfill w g.old (fun x hx => (ok.old x hx).1) b hb hc
    (fun x hx => hok (P.fo, x.length, b) (by simp [Placed.sides, hold, hx])) false A av r1 hA
  have sn := side_complete fill Ok hfill w g.new (fun y hy => (ok.new y hy).1)
    (b + sideWords (g.old.map List.length)) (by omega) hc
    (fun y hy => hok (P.fn, y.length, b + sideWords (g.old.map List.length))
      (by simp [Placed.sides, hnew, hy])) true (termAt false A ((g.old.map List.length).map (·, b))).2
    _ r2 so.2.2.2.2.1
  refine ⟨?_, ?_, ?_, ?_, ?_, rk, fun hm k hk => ?_, ?_, ?_⟩
  · intro r hr
    simp only [changeFixed, List.mem_append] at hr
    rcases hr with (((hr | hr) | hr) | hr) | hr
    · rw [hold] at hr; exact so.1 r hr
    · rw [hnew] at hr; exact sn.1 r hr
    · obtain ⟨⟨f, l, bb⟩, hs, hr⟩ := List.mem_flatMap.1 hr
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hr
      have hi := List.mem_range.1 hi
      simp only [Placed.sides, hold, hnew, List.mem_append, Option.mem_toList, Option.map_map,
        Option.map_eq_some_iff, Function.comp_apply, Prod.mk.injEq] at hs
      rcases hs with ⟨x, hx, rfl, rfl, rfl⟩ | ⟨y, hy, rfl, rfl, rfl⟩
      · exact key_complete w P.sb b x g.key (by have := (ok.old x hx).1.len.1; omega) (ok.old x hx).2
          (so.2.2.2.2.2.2 x hx) rk i hi
      · exact key_complete w P.sb _ y g.key (by have := (ok.new y hy).1.len.1; omega) (ok.new y hy).2
          (sn.2.2.2.2.2.2 y hy) rk i hi
    · obtain ⟨⟨f, l, bb⟩, hs, hr⟩ := List.mem_flatMap.1 hr
      simp only [Placed.sides, hold, hnew, List.mem_append, Option.mem_toList, Option.map_map,
        Option.map_eq_some_iff, Function.comp_apply, Prod.mk.injEq] at hs
      rcases hs with ⟨x, hx, rfl, rfl, rfl⟩ | ⟨y, hy, rfl, rfl, rfl⟩
      · exact live_complete w P.fo b x (ok.old x hx).1 (so.2.2.2.2.2.2 x hx) (liveOld x hx) r hr
      · exact live_complete w P.fn _ y (ok.new y hy).1 (sn.2.2.2.2.2.2 y hy) (liveNew y hy) r hr
    · unfold diffRows at hr
      rw [hold, hnew] at hr
      cases hx : g.old with
      | none => simp [hx] at hr
      | some x =>
        cases hy : g.new with
        | none => simp [hx, hy] at hr
        | some y =>
          simp only [hx, hy, Option.map_some] at hr
          split at hr
          · next hl =>
            have ne : x ≠ y := fun e => ok.differ (by rw [hx, hy, e])
            have ds := diffAt_spec x y hl ne
            have d4 : 4 * diffOf g < x.length := by
              simp only [diffOf, hx, hy, hl, ↓reduceIte]; omega
            have dv : diffOf g = diffAt x y / 4 := by simp only [diffOf, hx, hy, hl, ↓reduceIte]
            have same : (shapeOne g).sameLen = true := by
              simp [shapeOne, Change.sameLen, hx, hy, hl]
            rw [same] at hob
            simp only [↓reduceIte] at hob
            rw [hdiff] at hr
            refine diff_complete w _ _ (diffOf g) P.db x y ?_ ?_ ?_ ?_ r hr
            · exact so.2.2.2.2.2.2 x hx _ (by omega)
            · have e := sn.2.2.2.2.2.2 y hy (diffOf g) (by rw [← hl]; omega)
              simp only [hx, Option.map_some] at e
              exact e
            · rw [dv]; exact leWord_ne x y _ ds.2
            · rw [hv _ (by omega) (by omega), changeVal, hP]
              simp only []
              simp only [hx, hy, Option.isSome_some, ↓reduceIte] at hfn hdb
              rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
                if_neg (by omega), if_pos (by omega)]
              simp only [diffOpt, hx, hy]
          · cases hr
  · intro blk hb
    simp only [changeBlocks, List.mem_append] at hb
    rcases hb with hb | hb
    · rw [hold] at hb; exact so.2.1 blk hb
    · rw [hnew, hold] at hb; exact sn.2.1 blk hb
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · rw [hold] at hx; exact so.2.2.1 x hx
    · rw [hnew] at hx; exact sn.2.2.1 x hx
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · rw [hold] at hx; exact so.2.2.2.1 x hx
    · rw [hnew] at hx; exact sn.2.2.2.1 x hx
  · intro r hr
    simp only [changeRows]
    rw [hnew, hold]
    exact sn.2.2.2.2.1 r hr
  · subst hm
    simp only [↓reduceIte] at hnext
    rw [hv _ (by omega) (by omega), changeVal, hP]
    simp only []
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), Nat.add_sub_cancel_left]
  · rw [Placed.oldImage, hold]; exact so.2.2.2.2.2.1
  · rw [Placed.newImage, hnew]; exact sn.2.2.2.2.2.1

/-! ## All changes -/

theorem placeEnd_ge : ∀ (s : List Change) (b : Nat), b ≤ placeEnd s b
  | [], _ => Nat.le_refl _
  | c :: cs, b => by
    have := placeEnd_ge cs (placeOne c (!cs.isEmpty) b).next
    have : b ≤ (placeOne c (!cs.isEmpty) b).next := by
      simp only [placeOne]; omega
    simp only [placeEnd]; omega

theorem isEmpty_shapeOf (gs : List G) : (shapeOf gs).isEmpty = gs.isEmpty := by
  cases gs <;> rfl

/-- **All changes are satisfied.** A trace holding `stepVal` on the changes' words, entering
with accumulator words holding `av`, satisfies every fixed row, every block and every BLAKE3
compression of the changes; its final accumulator words hold `stepOut`. -/
theorem steps_complete (fill : Nat → Nat → Nat → Bytes → Nat → BitVec 64)
    (Ok : Nat → Nat → Prop) (hfill : TermFill fill Ok)
    (w : Nat → BitVec 64) (hc : ConstVals w cbase) : ∀ (gs : List G) (b : Nat) (A : Nat × Nat)
    (av : Nat → BitVec 64), cbase + constWords ≤ b →
    (∀ g ∈ gs, g.Ok) → Increasing (gs.map G.key) →
    (∀ p ∈ place (shapeOf gs) b, ∀ q ∈ p.sides, Ok q.2.1 q.2.2) →
    (∀ k, b ≤ k → k < placeEnd (shapeOf gs) b → w k = stepVal fill gs b av k) →
    (∀ r, r < 256 → w (accWord A r) = av r) →
    (∀ r ∈ stepFixed (place (shapeOf gs) b) A, r.Sat w) ∧
    (∀ blk ∈ stepBlocks (place (shapeOf gs) b) A, ∀ r ∈ blk.unrollAnd, r.Sat w) ∧
    (∀ x ∈ stepInsts (place (shapeOf gs) b), InstSat w x) ∧
    (∀ x ∈ stepRootInsts (place (shapeOf gs) b), PInstSat w x) ∧
    (∀ r, r < 256 → w (accWord (stepRows (place (shapeOf gs) b) A).2 r) = stepOut fill gs b av r) ∧
    (∀ g' gs', gs = g' :: gs' → ∀ i, i < 32 →
      w ((placeOne (shapeOne g') (!gs'.isEmpty) b).sb + i) = keyVal g'.key i) ∧
    (place (shapeOf gs) b).map (fun p => (p.oldImage w, p.newImage w)) = gs.map fun g => (g.old, g.new)
  | [], b, A, av, _, _, _, _, _, hA => by
    refine ⟨by simp [shapeOf, place, stepFixed], by simp [shapeOf, place, stepBlocks],
      by simp [shapeOf, place, stepInsts], by simp [shapeOf, place, stepRootInsts], fun r hr => ?_,
      (fun _ _ e => by cases e), rfl⟩
    simp only [shapeOf, List.map_nil, place, stepRows, stepOut]
    exact hA r hr
  | g :: gs, b, A, av, hb0, ok, inc, hokp, hv, hA => by
    have okg := ok g List.mem_cons_self
    have okr : ∀ g' ∈ gs, g'.Ok := fun g' h => ok g' (List.mem_cons_of_mem _ h)
    let P := placeOne (shapeOne g) (!gs.isEmpty) b
    have hs : shapeOf (g :: gs) = shapeOne g :: shapeOf gs := rfl
    have endP : placeEnd (shapeOf (g :: gs)) b = placeEnd (shapeOf gs) P.next := by
      rw [hs, placeEnd, isEmpty_shapeOf]
    have hplace : place (shapeOf (g :: gs)) b = P :: place (shapeOf gs) P.next := by
      rw [hs, place, isEmpty_shapeOf]
    have geP := placeEnd_ge (shapeOf gs) P.next
    have hb : b ≤ P.next := by simp only [P, placeOne]; omega
    have h1 : ∀ k, b ≤ k → k < P.next → w k = changeVal fill g (!gs.isEmpty) (nextKey gs) b av k :=
      fun k k1 k2 => by
        rw [hv k k1 (by rw [endP]; omega), stepVal]
        exact if_pos k2
    have one := change_complete fill Ok hfill g okg (!gs.isEmpty) (nextKey gs) b hb0 A av w hc
      (fun q hq => hokp P (by rw [hplace]; exact List.mem_cons_self) q hq) h1 hA
    have h2 : ∀ k, P.next ≤ k → k < placeEnd (shapeOf gs) P.next →
        w k = stepVal fill gs P.next (changeOut fill g b av) k := fun k k1 k2 => by
      rw [hv k (by omega) (by rw [endP]; exact k2), stepVal]
      exact if_neg (Nat.not_lt.2 k1)
    have inc' : Increasing (gs.map G.key) := by
      cases gs with
      | nil => trivial
      | cons _ _ => exact inc.2
    have rest := steps_complete fill Ok hfill w hc gs P.next _ _ (by omega) okr inc'
      (fun p hp => hokp p (by rw [hplace]; exact List.mem_cons_of_mem _ hp)) h2 one.2.2.2.2.1
    rw [hplace]
    refine ⟨?_, ?_, ?_, ?_, rest.2.2.2.2.1, fun g' gs' e i hi => ?_, ?_⟩
    · intro r hr
      simp only [stepFixed, List.mem_append] at hr
      rcases hr with (hr | hr) | hr
      · exact one.1 r hr
      · cases gs with
        | nil => simp [place, shapeOf] at hr
        | cons g' gs' =>
          have hs' : shapeOf (g' :: gs') = shapeOne g' :: shapeOf gs' := rfl
          rw [hs', place, isEmpty_shapeOf] at hr
          have ok' := okr g' List.mem_cons_self
          refine order_complete w P _ g.key g'.key okg.key ok'.key inc.1 one.2.2.2.2.2.1
            (rest.2.2.2.2.2.1 g' gs' rfl) (one.2.2.2.2.2.2.1 rfl) r ?_
          exact hr
      · exact rest.1 r hr
    · intro blk hb
      simp only [stepBlocks, List.mem_append] at hb
      rcases hb with hb | hb
      · exact one.2.1 blk hb
      · exact rest.2.1 blk hb
    · intro x hx
      simp only [stepInsts, List.flatMap_cons, List.mem_append] at hx
      rcases hx with hx | hx
      · exact one.2.2.1 x (List.mem_append.2 hx)
      · exact rest.2.2.1 x hx
    · intro x hx
      simp only [stepRootInsts, List.flatMap_cons, List.mem_append] at hx
      rcases hx with hx | hx
      · exact one.2.2.2.1 x (List.mem_append.2 hx)
      · exact rest.2.2.2.1 x hx
    · cases e
      exact one.2.2.2.2.2.1 i hi
    · simp only [List.map_cons, rest.2.2.2.2.2.2]
      rw [show Placed.oldImage w P = g.old from one.2.2.2.2.2.2.2.1,
        show Placed.newImage w P = g.new from one.2.2.2.2.2.2.2.2]

/-! ## A bank's table grouped by address -/

/-- The images a table removes (`xs`) and adds (`ys`), each in address order, grouped by address:
one change per address, with the image on each side it has; `n` bounds the steps. -/
def groupF : Nat → List Bytes → List Bytes → List G
  | 0, _, _ => []
  | _ + 1, [], [] => []
  | n + 1, x :: xs, [] => ⟨keyOf x, some x, none⟩ :: groupF n xs []
  | n + 1, [], y :: ys => ⟨keyOf y, none, some y⟩ :: groupF n [] ys
  | n + 1, x :: xs, y :: ys =>
    if keyOf x < keyOf y then ⟨keyOf x, some x, none⟩ :: groupF n xs (y :: ys)
    else if keyOf y < keyOf x then ⟨keyOf y, none, some y⟩ :: groupF n (x :: xs) ys
    else ⟨keyOf x, some x, some y⟩ :: groupF n xs ys

def group (xs ys : List Bytes) : List G := groupF (xs.length + ys.length) xs ys

theorem groupF_fuel : ∀ (n m : Nat) (xs ys : List Bytes), xs.length + ys.length ≤ n →
    xs.length + ys.length ≤ m → groupF n xs ys = groupF m xs ys
  | 0, 0, _, _, _, _ => rfl
  | 0, _ + 1, [], [], _, _ => rfl
  | _ + 1, 0, [], [], _, _ => rfl
  | 0, _, _ :: _, _, h, _ => by simp at h
  | 0, _, [], _ :: _, h, _ => by simp at h
  | _, 0, _ :: _, _, _, h => by simp at h
  | _, 0, [], _ :: _, _, h => by simp at h
  | _ + 1, _ + 1, [], [], _, _ => rfl
  | n + 1, m + 1, x :: xs, [], h1, h2 => by
    simp only [groupF, groupF_fuel n m xs [] (by simp at h1 ⊢; omega) (by simp at h2 ⊢; omega)]
  | n + 1, m + 1, [], y :: ys, h1, h2 => by
    simp only [groupF, groupF_fuel n m [] ys (by simp at h1 ⊢; omega) (by simp at h2 ⊢; omega)]
  | n + 1, m + 1, x :: xs, y :: ys, h1, h2 => by
    simp only [List.length_cons] at h1 h2
    simp only [groupF]
    rw [groupF_fuel n m xs (y :: ys) (by simp; omega) (by simp; omega),
      groupF_fuel n m (x :: xs) ys (by simp; omega) (by simp; omega),
      groupF_fuel n m xs ys (by omega) (by omega)]

theorem group_nil_nil : group [] [] = [] := rfl

theorem group_cons_nil (x : Bytes) (xs : List Bytes) :
    group (x :: xs) [] = ⟨keyOf x, some x, none⟩ :: group xs [] := by
  simp only [group, List.length_cons, List.length_nil, Nat.add_zero, groupF]

theorem group_nil_cons (y : Bytes) (ys : List Bytes) :
    group [] (y :: ys) = ⟨keyOf y, none, some y⟩ :: group [] ys := by
  simp only [group, List.length_cons, List.length_nil, Nat.zero_add, groupF]

theorem group_cons_cons (x y : Bytes) (xs ys : List Bytes) :
    group (x :: xs) (y :: ys) =
      if keyOf x < keyOf y then ⟨keyOf x, some x, none⟩ :: group xs (y :: ys)
      else if keyOf y < keyOf x then ⟨keyOf y, none, some y⟩ :: group (x :: xs) ys
      else ⟨keyOf x, some x, some y⟩ :: group xs ys := by
  have e : (x :: xs).length + (y :: ys).length = (xs.length + ys.length + 1) + 1 := by simp; omega
  rw [group, e, groupF]
  rw [groupF_fuel _ (xs.length + (y :: ys).length) xs (y :: ys) (by simp; omega) (Nat.le_refl _),
    groupF_fuel _ ((x :: xs).length + ys.length) (x :: xs) ys (by simp; omega) (Nat.le_refl _),
    groupF_fuel _ (xs.length + ys.length) xs ys (by omega) (Nat.le_refl _)]
  rfl

theorem group_old : ∀ xs ys : List Bytes, (group xs ys).filterMap G.old = xs
  | [], [] => rfl
  | x :: xs, [] => by simp [group_cons_nil, group_old xs []]
  | [], y :: ys => by simp [group_nil_cons, group_old [] ys]
  | x :: xs, y :: ys => by
    rw [group_cons_cons]
    split
    · simp [group_old xs (y :: ys)]
    · split
      · simp [group_old (x :: xs) ys]
      · simp [group_old xs ys]

theorem group_new : ∀ xs ys : List Bytes, (group xs ys).filterMap G.new = ys
  | [], [] => rfl
  | x :: xs, [] => by simp [group_cons_nil, group_new xs []]
  | [], y :: ys => by simp [group_nil_cons, group_new [] ys]
  | x :: xs, y :: ys => by
    rw [group_cons_cons]
    split
    · simp [group_new xs (y :: ys)]
    · split
      · simp [group_new (x :: xs) ys]
      · simp [group_new xs ys]

theorem group_key : ∀ xs ys : List Bytes, ∀ g ∈ group xs ys,
    g.key ∈ xs.map keyOf ∨ g.key ∈ ys.map keyOf
  | [], [] => fun _ h => by rw [group_nil_nil] at h; cases h
  | x :: xs, [] => by
    intro g hg
    simp only [group_cons_nil, List.mem_cons] at hg
    rcases hg with rfl | hg
    · exact .inl List.mem_cons_self
    · rcases group_key xs [] g hg with h | h
      · exact .inl (List.mem_cons_of_mem _ h)
      · exact .inr h
  | [], y :: ys => by
    intro g hg
    simp only [group_nil_cons, List.mem_cons] at hg
    rcases hg with rfl | hg
    · exact .inr List.mem_cons_self
    · rcases group_key [] ys g hg with h | h
      · exact .inl h
      · exact .inr (List.mem_cons_of_mem _ h)
  | x :: xs, y :: ys => by
    intro g hg
    rw [group_cons_cons] at hg
    split at hg
    · rcases List.mem_cons.1 hg with rfl | hg
      · exact .inl List.mem_cons_self
      · rcases group_key xs (y :: ys) g hg with h | h
        · exact .inl (List.mem_cons_of_mem _ h)
        · exact .inr h
    · split at hg
      · rcases List.mem_cons.1 hg with rfl | hg
        · exact .inr List.mem_cons_self
        · rcases group_key (x :: xs) ys g hg with h | h
          · exact .inl h
          · exact .inr (List.mem_cons_of_mem _ h)
      · rcases List.mem_cons.1 hg with rfl | hg
        · exact .inl List.mem_cons_self
        · rcases group_key xs ys g hg with h | h
          · exact .inl (List.mem_cons_of_mem _ h)
          · exact .inr (List.mem_cons_of_mem _ h)

/-- Keys strictly increasing in a list of images. -/
abbrev Sorted (xs : List Bytes) : Prop := (xs.map keyOf).Pairwise (· < ·)

/-- Both streams consumed by the merge inherit their order from the bank check. -/
theorem sorted_of_shape {d : SignedDifference.Delta} (ok : Bank.shape d = true) :
    Sorted d.pre ∧ Sorted d.post := by
  obtain ⟨_, pre, post⟩ := Bank.canonical ok
  exact ⟨List.pairwise_map.2 pre, List.pairwise_map.2 post⟩

theorem group_sorted : ∀ xs ys : List Bytes, Sorted xs → Sorted ys →
    ((group xs ys).map G.key).Pairwise (· < ·)
  | [], [], _, _ => by rw [group_nil_nil]; exact List.Pairwise.nil
  | x :: xs, [], hx, _ => by
    simp only [Sorted, List.map_cons, List.pairwise_cons] at hx
    simp only [group_cons_nil, List.map_cons, List.pairwise_cons]
    refine ⟨fun k hk => ?_, group_sorted xs [] hx.2 List.Pairwise.nil⟩
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hk
    rcases group_key xs [] g hg with h | h
    · exact hx.1 _ h
    · simp at h
  | [], y :: ys, _, hy => by
    simp only [Sorted, List.map_cons, List.pairwise_cons] at hy
    simp only [group_nil_cons, List.map_cons, List.pairwise_cons]
    refine ⟨fun k hk => ?_, group_sorted [] ys List.Pairwise.nil hy.2⟩
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hk
    rcases group_key [] ys g hg with h | h
    · simp at h
    · exact hy.1 _ h
  | x :: xs, y :: ys, hx, hy => by
    have hx' := hx
    have hy' := hy
    simp only [Sorted, List.map_cons, List.pairwise_cons] at hx' hy'
    rw [group_cons_cons]
    split
    · next lt =>
      simp only [List.map_cons, List.pairwise_cons]
      refine ⟨fun k hk => ?_, group_sorted xs (y :: ys) hx'.2 hy⟩
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hk
      rcases group_key xs (y :: ys) g hg with h | h
      · exact hx'.1 _ h
      · rcases List.mem_cons.1 (by rw [List.map_cons] at h; exact h) with e | h
        · rw [e]; exact lt
        · exact List.lt_trans lt (hy'.1 _ h)
    · split
      · next ge lt =>
        simp only [List.map_cons, List.pairwise_cons]
        refine ⟨fun k hk => ?_, group_sorted (x :: xs) ys hx hy'.2⟩
        obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hk
        rcases group_key (x :: xs) ys g hg with h | h
        · rcases List.mem_cons.1 (by rw [List.map_cons] at h; exact h) with e | h
          · rw [e]; exact lt
          · exact List.lt_trans lt (hx'.1 _ h)
        · exact hy'.1 _ h
      · next ge le =>
        have e : keyOf x = keyOf y := List.le_antisymm le ge
        simp only [List.map_cons, List.pairwise_cons]
        refine ⟨fun k hk => ?_, group_sorted xs ys hx'.2 hy'.2⟩
        obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hk
        rcases group_key xs ys g hg with h | h
        · exact hx'.1 _ h
        · rw [e]; exact hy'.1 _ h

theorem live_of_valid (x : Bytes) (h : Bank.valid x = true) : Live x := by
  unfold Bank.valid at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq, Bank.flag,
    Step.balance_eq] at h
  obtain ⟨⟨⟨l1, l2⟩, m⟩, f⟩ := h
  exact ⟨⟨l1, by unfold maxImage; omega⟩, f, m⟩

theorem keyOf_length (x : Bytes) (h : 32 ≤ x.length) : (keyOf x).length = 32 := by
  simp [keyOf]; omega

theorem group_ok : ∀ xs ys : List Bytes, (∀ x ∈ xs, Live x) → (∀ y ∈ ys, Live y) →
    (∀ y ∈ ys, y ∉ xs) → ∀ g ∈ group xs ys, g.Ok
  | [], [], _, _, _ => fun _ h => by rw [group_nil_nil] at h; cases h
  | x :: xs, [], hx, hy, hd => by
    intro g hg
    simp only [group_cons_nil, List.mem_cons] at hg
    rcases hg with rfl | hg
    · have l := hx x List.mem_cons_self
      exact ⟨keyOf_length x (by have := l.len.1; omega), (fun z e => by cases e; exact ⟨l, rfl⟩),
        (fun _ e => nomatch e), by simp⟩
    · exact group_ok xs [] (fun z hz => hx z (List.mem_cons_of_mem _ hz)) hy (by simp) g hg
  | [], y :: ys, hx, hy, hd => by
    intro g hg
    simp only [group_nil_cons, List.mem_cons] at hg
    rcases hg with rfl | hg
    · have l := hy y List.mem_cons_self
      exact ⟨keyOf_length y (by have := l.len.1; omega), (fun _ e => nomatch e),
        (fun z e => by cases e; exact ⟨l, rfl⟩), by simp⟩
    · exact group_ok [] ys hx (fun z hz => hy z (List.mem_cons_of_mem _ hz)) (by simp) g hg
  | x :: xs, y :: ys, hx, hy, hd => by
    intro g hg
    have lx := hx x List.mem_cons_self
    have ly := hy y List.mem_cons_self
    rw [group_cons_cons] at hg
    split at hg
    · rcases List.mem_cons.1 hg with rfl | hg
      · exact ⟨keyOf_length x (by have := lx.len.1; omega), (fun z e => by cases e; exact ⟨lx, rfl⟩),
          (fun _ e => nomatch e), by simp⟩
      · exact group_ok xs (y :: ys) (fun z hz => hx z (List.mem_cons_of_mem _ hz)) hy
          (fun z hz hz' => hd z hz (List.mem_cons_of_mem _ hz')) g hg
    · split at hg
      · rcases List.mem_cons.1 hg with rfl | hg
        · exact ⟨keyOf_length y (by have := ly.len.1; omega), (fun _ e => nomatch e),
            (fun z e => by cases e; exact ⟨ly, rfl⟩), by simp⟩
        · exact group_ok (x :: xs) ys hx (fun z hz => hy z (List.mem_cons_of_mem _ hz))
            (fun z hz => hd z (List.mem_cons_of_mem _ hz)) g hg
      · next ge le =>
        rcases List.mem_cons.1 hg with rfl | hg
        · have e : keyOf x = keyOf y := List.le_antisymm le ge
          refine ⟨keyOf_length x (by have := lx.len.1; omega), (fun z ez => by cases ez; exact ⟨lx, rfl⟩),
            (fun z ez => by cases ez; exact ⟨ly, e.symm⟩), ?_⟩
          intro same
          simp only [Option.some.injEq] at same
          exact hd y List.mem_cons_self (same ▸ List.mem_cons_self)
        · exact group_ok xs ys (fun z hz => hx z (List.mem_cons_of_mem _ hz))
            (fun z hz => hy z (List.mem_cons_of_mem _ hz))
            (fun z hz hz' => hd z (List.mem_cons_of_mem _ hz) (List.mem_cons_of_mem _ hz')) g hg

theorem increasing_of_pairwise : ∀ (l : List Bytes), l.Pairwise (· < ·) → Increasing l
  | [], _ => trivial
  | [_], _ => trivial
  | x :: y :: rest, h => by
    rw [List.pairwise_cons] at h
    exact ⟨h.1 y List.mem_cons_self, increasing_of_pairwise (y :: rest) h.2⟩

/-- **The table of a bank step, grouped by address.** -/
theorem group_of_shape {d : SignedDifference.Delta} (sh : Bank.shape d = true) :
    (∀ g ∈ group d.pre d.post, g.Ok) ∧ Increasing ((group d.pre d.post).map G.key) ∧
      (group d.pre d.post).length ≤ 65536 ∧
      (group d.pre d.post).filterMap G.old = d.pre ∧ (group d.pre d.post).filterMap G.new = d.post := by
  obtain ⟨pre, post⟩ := sorted_of_shape sh
  simp only [Bank.shape, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
    List.contains_eq_any_beq] at sh
  obtain ⟨⟨⟨⟨_, vpre⟩, vpost⟩, dif⟩, n⟩ := sh
  have pw := group_sorted d.pre d.post pre post
  refine ⟨group_ok _ _ (fun x hx => live_of_valid x (vpre x hx)) (fun y hy => live_of_valid y (vpost y hy))
    (fun y hy hy' => ?_), increasing_of_pairwise _ pw, ?_, group_old _ _, group_new _ _⟩
  · have := dif y hy
    simp only [List.any_eq_false, beq_iff_eq] at this
    exact this y hy' rfl
  · have sub : (group d.pre d.post).map G.key ⊆ (d.pre.map Bank.key ++ d.post.map Bank.key).eraseDups := by
      intro k hk
      rw [List.mem_eraseDups, List.mem_append]
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hk
      exact group_key _ _ g hg
    have nd : ((group d.pre d.post).map G.key).Nodup :=
      pw.imp fun {a b} (h : a < b) (e : a = b) => by subst e; exact List.lt_irrefl _ h
    have := List.Nodup.length_le_of_subset nd sub
    simp only [List.length_map] at this
    omega

/-! ## The trace of one bank -/

section Trace

open PanZk.Solana.BankSlab (Raw serialize)
open PanZk.Passkey (sha256 digestBytes)
open PanZk.Passkey.Sha256Slab (u u_ofNat)
open PanZk.Passkey.Sha256Words (iterW vget beByte stream stream_getD digestBytes_stream length_stream)
open PanZk.Passkey.Sha256ArxChain (ShaSat)
open Dsig.Emit.RealCrypto (shaH0)
open PanZk.Solana.ShaComplete (padWord padWord_beByte padded)
open PanZk.Solana.BankHashComplete
open BankKey (pw inner parentHash childHash signatures lastHash)

/-- An initial hash value word. -/
def h0w (i : Nat) : BitVec 64 := BitVec.ofNat 64 (vget shaH0 i).toNat

/-- Output word `o` of a chain over the message words `f`: compression `o / 8`'s word `o mod 8`. -/
def outW (f : Nat → UInt32) (o : Nat) : BitVec 64 := ofU ((iterW f (o / 8 + 1) shaH0)[o % 8]!)

/-- The bank hash's words: the initial value, the inner message (the public words, then padding),
the inner outputs, the outer message past the inner digest, the outer outputs, the bank hash (the
public words). -/
def bankVal (p : List (BitVec 64)) (innerW outerW : Nat → UInt32) (k : Nat) : BitVec 64 :=
  if k < 8 then h0w k
  else if k < 26 then pw p (k - 8)
  else if k < 40 then ofU (innerW (k - 8))
  else if k < 56 then outW innerW (k - 40)
  else if k < 576 then ofU (outerW (k - 48))
  else if k < 832 then outW outerW (k - 576)
  else pw p (k - 814)

/-- The parent opening's words from its base: the initial value, the message (32 free bytes and
the serialized parent vector), the outputs, the parent bank hash (the public words). -/
def openVal (p : List (BitVec 64)) (openW : Nat → UInt32) (o : Nat) : BitVec 64 :=
  if o < 8 then h0w o
  else if o < 536 then ofU (openW (o - 8))
  else if o < 792 then outW openW (o - 536)
  else pw p (o - 792)

/-- Coordinate `i` of a vector, zero past its end. -/
def rawAt (pr : Raw) (i : Nat) : Nat := if h : i < 1024 then (pr ⟨i, h⟩).val else 0

/-- Word `j` of the parent vector: coordinates `4 j .. 4 j + 3` in its four lanes. -/
def parentVal (pr : Raw) (j : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (rawAt pr (4 * j) + 2 ^ 16 * (rawAt pr (4 * j + 1) + 2 ^ 16 * (rawAt pr (4 * j + 2) +
    2 ^ 16 * rawAt pr (4 * j + 3))))

theorem laneOf_parentVal (pr : Raw) (i : Fin 1024) : laneOf (parentVal pr (i.val / 4)) (i.val % 4) = (pr i).val := by
  have b : ∀ k, rawAt pr k < 65536 := fun k => by
    unfold rawAt; split
    · exact (pr _).isLt
    · decide
  have e : rawAt pr i.val = (pr i).val := by simp [rawAt, i.isLt]
  have b0 := b (4 * (i.val / 4)); have b1 := b (4 * (i.val / 4) + 1)
  have b2 := b (4 * (i.val / 4) + 2); have b3 := b (4 * (i.val / 4) + 3)
  rw [← e]
  unfold laneOf parentVal
  rw [BitVec.toNat_ofNat]
  generalize hq : i.val / 4 = q at *
  have hi : i.val = 4 * q + i.val % 4 := by omega
  rcases (by omega : i.val % 4 = 0 ∨ i.val % 4 = 1 ∨ i.val % 4 = 2 ∨ i.val % 4 = 3) with h | h | h | h <;>
  · rw [h] at hi ⊢
    rw [hi]
    (try simp only [Nat.add_zero] at b0 ⊢)
    generalize rawAt pr (4 * q) = x0 at *
    generalize rawAt pr (4 * q + 1) = x1 at *
    generalize rawAt pr (4 * q + 2) = x2 at *
    generalize rawAt pr (4 * q + 3) = x3 at *
    (try simp only [Nat.reducePow, Nat.reduceMul, Nat.mul_zero, Nat.pow_zero, Nat.div_one])
    omega

/-- The parent vector as accumulator words. -/
def av0 (pr : Raw) : Nat → BitVec 64 := parentVal pr

/-- The child vector the changes' accumulator words end on. -/
def rawOut (fill : Nat → Nat → Nat → Bytes → Nat → BitVec 64) (pr : Raw) (gs : List G) : Raw := fun i =>
  ⟨laneOf (stepOut fill gs changesBase (av0 pr) (i.val / 4)) (i.val % 4), PanZk.Solana.LatticePack.laneOf_lt _ _⟩

/-- The constants the terms share, at `cbase`. -/
def constVal (o : Nat) : BitVec 64 :=
  if o < constCount then BitVec.ofNat 64 o else BitVec.ofNat 64 (PanZk.Solana.Blake3.iv[o - constCount]!).toNat

/-- **The trace of one bank**: public words `p`, parent vector `pr` opened by the 32 bytes `x`,
changes `gs`. -/
def traceOf (fill : Nat → Nat → Nat → Bytes → Nat → BitVec 64) (p : List (BitVec 64)) (pr : Raw)
    (x : Bytes) (gs : List G) (k : Nat) : BitVec 64 :=
  if k < 840 then
    bankVal p (padWord (inner p) 72 2)
      (padWord (sha256 (inner p) ++ serialize (rawOut fill pr gs)) 2080 33) k
  else if k < 1096 then parentVal pr (k - 840)
  else if k < 1184 then constVal (k - 1096)
  else if k < openBase (shapeOf gs) then stepVal fill gs changesBase (av0 pr) k
  else openVal p (padWord (x ++ serialize pr) 2080 33) (k - openBase (shapeOf gs))

theorem pw_getElem (p : List (BitVec 64)) (k : Nat) (hk : k < p.length) : pw p k = p[k] := by
  simp [pw, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]

/-- The inner message words carry the public words' bytes. -/
theorem u_pw_inner (p : List (BitVec 64)) (j : Nat) (hj : j < 18) :
    u (pw p j) = padWord (inner p) 72 2 j := by
  apply word_of_beBytes
  intro k hk
  have e := padWord_beByte (inner p) 72 2 (4 * j + k)
  rw [show (4 * j + k) / 4 = j by omega, show (4 * j + k) % 4 = k by omega] at e
  rw [e, padded, if_pos (by omega), inner, stream_getD _ _ _ (by omega),
    show (4 * j + k) / 4 = j by omega, show (4 * j + k) % 4 = k by omega]

theorem inner_eq (p : List (BitVec 64)) : inner p = parentHash p ++ PanZk.Solana.BankSlab.le64 (signatures p) ++
    lastHash p :=
  Step.inner_split (inner p) (by simp [inner, length_stream])

theorem inner_length (p : List (BitVec 64)) : (inner p).length = 72 := by simp [inner, length_stream]

theorem parentHash_digest (p : List (BitVec 64)) :
    parentHash p = digestBytes (Vector.ofFn fun i : Fin 8 => u (pw p i.val)) := by
  rw [digestBytes_stream, parentHash, inner, show 18 = 8 + 10 from rfl,
    PanZk.Passkey.Sha256Words.stream_add, List.take_append_of_le_length (by simp [length_stream]),
    List.take_of_length_le (by simp [length_stream])]
  exact PanZk.Passkey.Sha256Words.stream_congr 8 fun j hj => by simp [vget, hj]

theorem vec_of_digest {h : Vector UInt32 8} {f : Nat → BitVec 64}
    (e : digestBytes (Vector.ofFn fun i : Fin 8 => u (f i.val)) = digestBytes h) :
    ∀ i, i < 8 → u (f i) = h[i]! := by
  have v := digestBytes_inj e
  intro i hi
  have := congrArg (fun v : Vector UInt32 8 => v[i]!) v
  simpa [hi] using this

theorem termAtBlocks_reads (add : Bool) (acc : Nat × Nat) (o : Option (Nat × Nat)) :
    ∀ blk ∈ termAtBlocks add acc o, blk.templateShoutReads = [] := by
  intro blk hb
  match o with
  | none => simp [termAtBlocks] at hb
  | some (l, b) =>
    simp only [termAtBlocks, List.mem_singleton] at hb
    subst hb; rfl

theorem stepBlocks_reads : ∀ (ps : List Placed) (acc : Nat × Nat),
    ∀ blk ∈ stepBlocks ps acc, blk.templateShoutReads = []
  | [], _ => by simp [stepBlocks]
  | q :: ps, acc => by
    intro blk hb
    simp only [stepBlocks, changeBlocks, List.mem_append] at hb
    rcases hb with (hb | hb) | hb
    · exact termAtBlocks_reads _ _ _ blk hb
    · exact termAtBlocks_reads _ _ _ blk hb
    · exact stepBlocks_reads ps _ blk hb

theorem serialize_getD (r : Raw) (q : Nat) (hq : q < 2048) :
    (serialize r).getD q 0 =
      UInt8.ofNat (if q % 2 = 0 then (r ⟨q / 2, by omega⟩).val % 256 else (r ⟨q / 2, by omega⟩).val / 256) := by
  simp only [serialize, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hq, ↓reduceDIte, Option.getD_some]


/-- The changes of a bank's table, grouped by address. -/
def tableOf (cs : List PanZk.Solana.Change) : List G := group (Chain.delta cs).pre (Chain.delta cs).post

/-- **Every bank step has a satisfying trace at its shape, for given compression values.** As
`stepCircuit_complete`, for compression values `fill` under which every term whose length and
base satisfy `Ok` is satisfied (`TermFill`), and a shape whose every image's length and base
satisfy `Ok`. Who discharges `hfill` and `hok`: `stepCircuit_complete` (from `TreeFill`, every
length) and `stepCircuit_complete_checked` (from `PanZk.Solana.ArxFill.treeOrderB` on the shape's images). -/
theorem stepCircuit_complete_of (fill : Nat → Nat → Nat → Bytes → Nat → BitVec 64) (Ok : Nat → Nat → Prop)
    (hfill : TermFill fill Ok) {ph : Bytes} {pr : Raw} {b : Chain.Block}
    {c : Chain.State} (st : Chain.Step ⟨ph, pr⟩ b c) (op : FoldChain.Opened ph pr)
    (hokS : ∀ q ∈ place (shapeOf (tableOf b.changes)) changesBase, ∀ x ∈ q.sides, Ok x.2.1 x.2.2)
    (p : List (BitVec 64)) (hp : p.length = 26) (hph : parentHash p = ph) (hch : childHash p = c.hash)
    (hsig : signatures p = b.signatures) (hlast : lastHash p = b.last) :
    ∃ w, (stepCircuit (shapeOf (tableOf b.changes))).Sat p w := by
  obtain ⟨hok, hinc, _, hold, hnew⟩ := group_of_shape st.shape
  obtain ⟨x, xl, hx⟩ := op
  generalize hgs : tableOf b.changes = gs at *
  have hgs' : group (Chain.delta b.changes).pre (Chain.delta b.changes).post = gs := hgs
  rw [hgs'] at hok hinc hold hnew
  let innerW := padWord (inner p) 72 2
  let outerW := padWord (sha256 (inner p) ++ serialize (rawOut fill pr gs)) 2080 33
  let openW := padWord (x ++ serialize pr) 2080 33
  let W := traceOf fill p pr x gs
  have ob0 : changesBase ≤ openBase (shapeOf gs) := placeEnd_ge (shapeOf gs) changesBase
  have cb : changesBase = 1184 := rfl
  have cbb : cbase = 1096 := rfl
  have Wb : ∀ k, k < 840 → W k = bankVal p innerW outerW k := fun k hk => by
    show traceOf fill p pr x gs k = _
    rw [traceOf, if_pos hk]
  have Wpar : ∀ j, j < 256 → W (840 + j) = parentVal pr j := fun j hj => by
    show traceOf fill p pr x gs _ = _
    rw [traceOf, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
  have Wc : ConstVals W cbase := by
    refine ⟨fun v hv => ?_, fun k hk => ?_⟩
    · show traceOf fill p pr x gs _ = _
      have : constCount = 80 := rfl
      rw [traceOf, if_neg (by omega), if_neg (by omega), if_pos (by omega), cbb, Nat.add_sub_cancel_left,
        constVal, if_pos hv]
    · show traceOf fill p pr x gs _ = _
      have : constCount = 80 := rfl
      rw [traceOf, if_neg (by omega), if_neg (by omega), if_pos (by omega), cbb, constVal, if_neg (by omega),
        show 1096 + constCount + k - 1096 - constCount = k by omega]
  have Wst : ∀ k, changesBase ≤ k → k < placeEnd (shapeOf gs) changesBase → W k = stepVal fill gs changesBase (av0 pr) k :=
    fun k h1 h2 => by
      show traceOf fill p pr x gs k = _
      rw [traceOf, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      exact if_pos h2
  have Wop : ∀ o, W (openBase (shapeOf gs) + o) = openVal p openW o := fun o => by
    show traceOf fill p pr x gs _ = _
    rw [traceOf, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      Nat.add_sub_cancel_left]
  have hA : ∀ r, r < 256 → W (accWord parentAccA r) = av0 pr r := fun r hr => by
    rw [accWord, parentAccA, PanZk.Solana.BankSlab.bankWords, Nat.one_mul, Wpar r hr]; rfl
  have hcb : ∀ r ∈ constRows cbase, r.Sat W :=
    PanZk.Solana.TermComplete.constRows_complete cbase W Wc.small Wc.ivw
  have steps := steps_complete fill Ok hfill W Wc gs changesBase parentAccA (av0 pr) (by rw [cb, cbb]; decide)
    hok hinc hokS Wst hA
  -- the child vector
  have rows : ∀ r ∈ (stepRows (place (shapeOf gs) changesBase) parentAccA).1, r.Sat W := fun r hr =>
    (stepRows_cov _ _ r hr).sat steps.1 steps.2.1
  have wf : ∀ c ∈ shapeOf gs, c.WF := fun c hc => by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hc
    exact shapeOne_wf g (hok g hg)
  have sound := stepRows_sound W hcb (shapeOf gs) changesBase parentAccA wf rows steps.2.2.1 steps.2.2.2.1
  have raw : rawOut fill pr gs = c.raw := by
    have adv : rawOut fill pr gs = Chain.advance pr (gs.map FoldChain.toChange) := by
      funext i
      apply Fin.ext
      have a := sound.2.2 i
      have imgs := congrArg (fun l => (l.map fun q => latOpt q.2 i - latOpt q.1 i).sum) steps.2.2.2.2.2.2
      simp only [List.map_map, Function.comp_def] at imgs
      rw [imgs] at a
      simp only [coordOf] at a
      rw [hA _ (by omega), steps.2.2.2.2.1 _ (by omega), av0, laneOf_parentVal] at a
      have tot := FoldChain.total_eq gs i
      unfold FoldChain.total at tot
      show laneOf (stepOut fill gs changesBase (av0 pr) (i.val / 4)) (i.val % 4) = _
      simp only [Chain.advance, SignedDifference.advance, SignedDifference.net,
        FoldChain.delta_changes gs hok, FoldChain.sum_side, Chain.rawInt]
      have := (pr i).isLt
      simp only [av0]
      omega
    have dl : Chain.delta (gs.map FoldChain.toChange) = Chain.delta b.changes := by
      rw [FoldChain.delta_changes gs hok, hold, hnew]
    rw [adv, st.raw]
    funext i
    apply Fin.ext
    simp only [Chain.advance, dl]
  -- the three digests
  have innerDig : sha256 (inner p) = digestBytes (iterW innerW 2 shaH0) :=
    sha256_padWord _ 72 2 (inner_length p) rfl
  have hdig : ∀ i, i < 8 → u (pw p (18 + i)) = (iterW outerW 33 shaH0)[i]! := by
    refine vec_of_digest (f := fun i => pw p (18 + i)) ?_
    show childHash p = _
    rw [hch, st.hash, PanZk.Solana.BankSlab.bankHash, ← raw, ← hph, ← hsig, ← hlast, ← inner_eq]
    exact sha256_padWord _ 2080 33 (by simp [Chain.sha256_length, PanZk.Solana.BankSlab.serialize_length]) rfl
  have hpar : ∀ i, i < 8 → u (pw p i) = (iterW openW 33 shaH0)[i]! := by
    refine vec_of_digest (f := fun i => pw p i) ?_
    rw [← parentHash_digest, hph, hx]
    exact sha256_padWord _ 2080 33 (by simp [xl, PanZk.Solana.BankSlab.serialize_length]) rfl
  -- the bank hash
  have hinner := chain_complete W (PanZk.Solana.BankSlab.ivWord 0) (PanZk.Solana.BankSlab.innerMsg 0)
    (PanZk.Solana.BankSlab.innerOut 0) (inner p) 72 2
    (fun i hi => by
      simp only [PanZk.Solana.BankSlab.ivWord, Nat.zero_add]
      rw [Wb i (by omega), bankVal, if_pos hi]; rfl)
    (fun j hj => by
      simp only [PanZk.Solana.BankSlab.innerMsg, Nat.zero_add]
      rw [Wb _ (by omega), bankVal, if_neg (by omega)]
      by_cases j18 : j < 18
      · rw [if_pos (by omega), Nat.add_sub_cancel_left]; exact u_pw_inner p j j18
      · rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left, u_ofU])
    (fun k hk i hi => by
      simp only [PanZk.Solana.BankSlab.innerOut, Nat.zero_add]
      rw [Wb _ (by omega), bankVal, if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_pos (by omega), outW, u_ofU,
        show 40 + 8 * k + i - 40 = 8 * k + i by omega, show (8 * k + i) / 8 = k by omega,
        show (8 * k + i) % 8 = i by omega])
  have houter := chain_complete W (PanZk.Solana.BankSlab.ivWord 0) (PanZk.Solana.BankSlab.outerMsg 0)
    (PanZk.Solana.BankSlab.outerOut 0) (sha256 (inner p) ++ serialize (rawOut fill pr gs)) 2080 33
    (fun i hi => by
      simp only [PanZk.Solana.BankSlab.ivWord, Nat.zero_add]
      rw [Wb i (by omega), bankVal, if_pos hi]; rfl)
    (fun j hj => by
      simp only [PanZk.Solana.BankSlab.outerMsg, PanZk.Solana.BankSlab.innerOut, Nat.zero_add]
      by_cases j8 : j < 8
      · rw [if_pos j8, Wb _ (by omega), bankVal, if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_pos (by omega), outW, u_ofU, show 40 + 8 + j - 40 = 8 + j by omega,
          show (8 + j) / 8 = 1 by omega, show (8 + j) % 8 = j by omega]
        show _ = padWord (sha256 (inner p) ++ serialize (rawOut fill pr gs)) 2080 33 j
        rw [innerDig, padWord_digest _ _ _ _ _ j8 (by decide)]
      · rw [if_neg j8, Wb _ (by omega), bankVal, if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_pos (by omega), u_ofU, show 56 + (j - 8) - 48 = j by omega])
    (fun k hk i hi => by
      simp only [PanZk.Solana.BankSlab.outerOut, Nat.zero_add]
      by_cases k32 : k < 32
      · rw [Wb _ (by omega), bankVal, if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega), if_pos (by omega), outW, u_ofU,
          show 576 + 8 * k + i - 576 = 8 * k + i by omega, show (8 * k + i) / 8 = k by omega,
          show (8 * k + i) % 8 = i by omega]
      · have k32 : k = 32 := by omega
        subst k32
        rw [Wb _ (by omega), bankVal, if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega), if_neg (by omega),
          show 576 + 8 * 32 + i - 814 = 18 + i by omega]
        exact hdig i hi)
  -- the parent opening
  have hopen := chain_complete W (openIvAt (openBase (shapeOf gs))) (openMsgAt (openBase (shapeOf gs))) (openOutAt (openBase (shapeOf gs)))
    (x ++ serialize pr) 2080 33
    (fun i hi => by rw [openIvAt, Wop, openVal, if_pos hi]; rfl)
    (fun j hj => by
      rw [openMsgAt, Nat.add_assoc, Wop, openVal, if_neg (by omega), if_pos (by omega), u_ofU,
        Nat.add_sub_cancel_left])
    (fun k hk i hi => by
      rw [openOutAt, Nat.add_assoc, Nat.add_assoc, Wop, openVal, if_neg (by omega), if_neg (by omega)]
      by_cases k32 : k < 32
      · rw [if_pos (by omega), outW, u_ofU, show 536 + (8 * k + i) - 536 = 8 * k + i by omega,
          show (8 * k + i) / 8 = k by omega, show (8 * k + i) % 8 = i by omega]
      · have k32 : k = 32 := by omega
        subst k32
        rw [if_neg (by omega), show 536 + (8 * 32 + i) - 792 = i by omega]
        exact hpar i hi)
  -- the byte links
  have link1 := linkBlock_complete (stepRows (place (shapeOf gs) changesBase) parentAccA).2 56 W fun q hq => by
    rw [steps.2.2.2.2.1 _ (by omega), Wb _ (by omega), bankVal, if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_pos (by omega), u_ofU, show 56 + q / 4 - 48 = (32 + q) / 4 by omega,
      show q % 4 = (32 + q) % 4 by omega, padWord_beByte, padded, if_pos (by omega),
      PanZk.Zkvm.Sha256XorAnd.getD_append_right (by rw [Chain.sha256_length]; omega), Chain.sha256_length,
      show 32 + q - 32 = q by omega, serialize_getD _ _ hq, leByte_lane]
    simp only [rawOut, show q / 2 / 4 = q / 8 by omega]
  have link2 := linkBlock_complete parentAccA (openBase (shapeOf gs) + 16) W fun q hq => by
    rw [hA _ (by omega), show openBase (shapeOf gs) + 16 + q / 4 = openBase (shapeOf gs) + (8 + (32 + q) / 4) by omega,
      Wop, openVal, if_neg (by omega), if_pos (by omega), u_ofU, Nat.add_sub_cancel_left,
      show q % 4 = (32 + q) % 4 by omega, padWord_beByte, padded, if_pos (by omega),
      PanZk.Zkvm.Sha256XorAnd.getD_append_right (by omega), xl, show 32 + q - 32 = q by omega,
      serialize_getD _ _ hq, av0, leByte_lane,
      show q / 8 = (⟨q / 2, by omega⟩ : Fin 1024).val / 4 by simp; omega,
      show q / 2 % 4 = (⟨q / 2, by omega⟩ : Fin 1024).val % 4 by simp, laneOf_parentVal]
  refine ⟨W, ⟨?_, ?_, ?_, by simp [stepCircuit], ?_⟩, ?_⟩
  · simp [stepCircuit, hp]
  · intro k hk hkw
    have pw' := BankKey.pub_words (PanZk.Solana.BankSlab.innerMsg 0) (PanZk.Solana.BankSlab.digestBase 0 + ·)
    have k26 : k < 26 := by rw [← hp]; exact hk
    have h : (stepCircuit (shapeOf gs)).base.pubIoWords[k]? =
        some (if k < 18 then 8 + k else 832 + (k - 18)) := by
      show ((List.range 18).map (PanZk.Solana.BankSlab.innerMsg 0) ++
        (List.range 8).map (PanZk.Solana.BankSlab.digestBase 0 + ·))[k]? = _
      by_cases k18 : k < 18
      · rw [pw'.2.1 k k18, if_pos k18]; simp [PanZk.Solana.BankSlab.innerMsg]
      · have := pw'.2.2 (k - 18) (by omega)
        rw [show 18 + (k - 18) = k by omega] at this
        rw [this, if_neg k18]
        simp [PanZk.Solana.BankSlab.digestBase, PanZk.Solana.BankSlab.outerOut]
    obtain ⟨_, get⟩ := List.getElem?_eq_some_iff.1 h
    rw [get, ← pw_getElem p k hk]
    split
    · rw [Wb _ (by omega), bankVal, if_neg (by omega), if_pos (by omega),
        show 8 + k - 8 = k by omega]
    · rw [Wb _ (by omega), bankVal, if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), show 832 + (k - 18) - 814 = k by omega]
  · intro r hr
    simp only [SlabCircuit.allAndRows, stepCircuit, List.mem_append, List.mem_flatMap,
      List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with ⟨blk, (hb | rfl | rfl), hr⟩ | (((hr | hr) | hr) | hr)
    · exact steps.2.1 blk hb r hr
    · exact link1 r hr
    · exact link2 r hr
    · exact hcb r hr
    · exact steps.1 r hr
    · simp only [bankFixed, List.mem_append] at hr
      rcases hr with hr | hr
      · exact hinner.1 r hr
      · exact houter.1 r hr
    · simp only [openFixedAt, List.mem_append] at hr
      rcases hr with hr | hr
      · exact hopen.1 r hr
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hr
        have hj := List.mem_range.1 hj
        rw [eqLin_sat_iff, eval_word, eval_word, openOutAt, PanZk.Solana.BankSlab.innerMsg,
          show openBase (shapeOf gs) + 536 + 8 * 32 + j = openBase (shapeOf gs) + (792 + j) by omega, Wop, openVal,
          if_neg (by omega), if_neg (by omega), if_neg (by omega), Nat.zero_add, Wb _ (by omega),
          bankVal, if_neg (by omega), if_pos (by omega), show 792 + j - 792 = j by omega,
          show 8 + j - 8 = j by omega]
  · intro rd hrd
    exfalso
    simp only [SlabCircuit.allShoutReads, List.mem_append, List.mem_flatMap] at hrd
    rcases hrd with ⟨blk, hb, hrd⟩ | hrd
    · have e : blk.templateShoutReads = [] := by
        simp only [stepCircuit, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with hb | rfl | rfl
        · exact stepBlocks_reads _ _ blk hb
        · rfl
        · rfl
      simp [UniformRowBlock.unrollReads, e] at hrd
    · simp [stepCircuit] at hrd
  · intro blk hb
    simp only [stepCircuit, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact (Dsig.Compiler.SlabCall.ofArxBlock_sat _ W).2 steps.2.2.1
    · refine (Dsig.Compiler.SlabCall.ofArxBlock_sat _ W).2 fun y hy => ?_
      rcases List.mem_append.1 hy with hy | hy
      · rcases List.mem_append.1 hy with hy | hy
        · exact hinner.2 y hy
        · exact houter.2 y hy
      · exact hopen.2 y hy
    · exact (Dsig.Compiler.SlabCall.ofPackedBlock_sat _ (by decide) _ W).2 steps.2.2.2.1

/-- **Every bank step has a satisfying trace of the circuit at its shape.** For a parent state
whose vector opens from its bank hash, a block and a child state making a `Chain.Step`, and any
public words reading the parent and child bank hashes, the signature count and the last
blockhash, the circuit of the block's shape (`shapeOf (tableOf b.changes)`) has a satisfying
trace. The public words' high 32 bits are free: the circuit reads only their low halves and
copies the parent hash words into the opening's outputs.

Who discharges the hypotheses: `htree` is `TermComplete.TreeFill` (the BLAKE3 compressions of
every image can be filled in), proved from the run order of `termInsts`; `st` and `op` are the
bank and the parent opening the fold's statement provides (`fold_complete`); the public words
are the claim's. -/
theorem stepCircuit_complete (htree : TreeFill) {ph : Bytes} {pr : Raw} {b : Chain.Block}
    {c : Chain.State} (st : Chain.Step ⟨ph, pr⟩ b c) (op : FoldChain.Opened ph pr)
    (p : List (BitVec 64)) (hp : p.length = 26) (hph : parentHash p = ph) (hch : childHash p = c.hash)
    (hsig : signatures p = b.signatures) (hlast : lastHash p = b.last) :
    ∃ w, (stepCircuit (shapeOf (tableOf b.changes))).Sat p w := by
  obtain ⟨fill, hfill⟩ := term_of_val htree
  exact stepCircuit_complete_of fill (fun _ _ => True)
    (fun b img add A av w _ hl hl' hb hc hv hA => hfill cbase b img add A av w hl hl' hb hc hv hA)
    st op (fun _ _ _ _ => trivial) p hp hph hch hsig hlast

/-- Every image of a shape passes the check of its compressions' run order at its base. -/
def shapeTreeOk (s : List Change) : Bool :=
  (place s changesBase).all fun q => q.sides.all fun x => PanZk.Solana.ArxFill.treeOrderB x.2.1 cbase x.2.2

/-- **A bank whose images pass the computable check has a satisfying trace, unconditionally.** As
`stepCircuit_complete`, with `TreeFill` replaced by `shapeTreeOk` of the bank's shape: the run
order of each image's compressions closes at its length and base, which a node checks on the
shape it computes the key from. -/
theorem stepCircuit_complete_checked {ph : Bytes} {pr : Raw} {b : Chain.Block} {c : Chain.State}
    (st : Chain.Step ⟨ph, pr⟩ b c) (op : FoldChain.Opened ph pr)
    (hchk : shapeTreeOk (shapeOf (tableOf b.changes)) = true)
    (p : List (BitVec 64)) (hp : p.length = 26) (hph : parentHash p = ph) (hch : childHash p = c.hash)
    (hsig : signatures p = b.signatures) (hlast : lastHash p = b.last) :
    ∃ w, (stepCircuit (shapeOf (tableOf b.changes))).Sat p w := by
  refine stepCircuit_complete_of PanZk.Solana.ArxFill.fill0
    (fun l b => PanZk.Solana.ArxFill.treeOrderB l cbase b = true)
    (fun b img add A av w hok _ _ hb hc hv hA =>
      have chk := PanZk.Solana.ArxFill.treeOrder_of_check _ _ _ hok
      term_of_val_at PanZk.Solana.ArxFill.fill0 cbase b img add A av w hb
        (fun w base agree => PanZk.Solana.ArxFill.insts_of_order img.length cbase b img hb chk.2.1 w base agree)
        chk.2.2 hc hv hA)
    st op ?_ p hp hph hch hsig hlast
  intro q hq x hx
  simp only [shapeTreeOk, List.all_eq_true] at hchk
  exact hchk q hq x hx


end Trace

/-! ## The key of a bank's shape proves every bank the fold accepts -/

section Key

open Dsig Dsig.Compiler
open BankKey (Bank Shape bankKey bankCanon ArxRels shapeOk changeOk parentHash childHash words words_reads)

theorem changeOk_of_wf {c : Change} (h : c.WF) : changeOk c = true := by
  obtain ⟨o, n, d⟩ := c
  obtain ⟨hp, ho, hn, hd⟩ := h
  simp only at hp ho hn hd
  cases o with
  | none =>
    cases n with
    | none => simp at hp
    | some l => have := hn l rfl; simp [changeOk, this.1, this.2]
  | some l =>
    have := ho l rfl
    cases n with
    | none => simp [changeOk, this.1, this.2]
    | some l' =>
      have := hn l' rfl
      have h1 := ho l rfl
      by_cases e : l = l'
      · subst e; simp [changeOk, h1.1, h1.2, hd l rfl rfl]
      · simp [changeOk, h1.1, h1.2, this.1, this.2, e]

theorem agrees (R : SlabKey.Rels) (hR : ArxRels R) (s : Shape) :
    SlabKey.Agrees R (stepCircuit s) := by
  intro b hb i o
  simp only [stepCircuit, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  · exact hR.blake3 i o
  · exact hR.sha256 i o
  · exact hR.blake3Packed i o

/-- **The key of a bank's table proves the bank.** Public words of length 26 for which `Bank n`
holds are proved by the key of the shape of that bank's table. Who discharges the hypotheses:
`htree` as in `stepCircuit_complete`; `hR` as in `bankCanon`. -/
theorem bank_complete (htree : TreeFill) (R : SlabKey.Rels) (hR : ArxRels R) {n : Nat}
    {p : List (BitVec 64)} (hp : p.length = 26) (h : Bank n p) :
    ∃ (cs : List PanZk.Solana.Change) (k : SlabKey.Key), cs.length = n ∧
      bankKey (shapeOf (tableOf cs)) = some k ∧ k.proves R p := by
  obtain ⟨pr, cr, cs, len, st, op⟩ := h
  obtain ⟨w, hw⟩ := stepCircuit_complete htree st op p hp rfl rfl rfl rfl
  obtain ⟨hok, _, hlen, _, _⟩ := group_of_shape st.shape
  have ok : shapeOk (shapeOf (tableOf cs)) = true := by
    simp only [shapeOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    refine ⟨fun c hc => ?_, by simpa [shapeOf, tableOf] using hlen⟩
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hc
    exact changeOk_of_wf (shapeOne_wf g (hok g hg))
  refine ⟨cs, SlabKey.Circuit.key (stepCircuit (shapeOf (tableOf cs))), len,
    by simp [bankKey, ok], w, ?_⟩
  exact (SlabKey.key_sat R _ (agrees R hR _) p w).2 hw

/-- **On public words, the bank statement and the family of keys over shapes are one statement.**
`p` holds 26 words and `Bank n p` for some `n` exactly when some shape's key `bankKey s` proves
`p`. Who discharges the hypotheses: as in `bank_complete`. -/
theorem bank_iff_key (htree : TreeFill) (R : SlabKey.Rels) (hR : ArxRels R) (p : List (BitVec 64)) :
    ((∃ n, Bank n p) ∧ p.length = 26) ↔
      ∃ (s : Shape) (k : SlabKey.Key), bankKey s = some k ∧ k.proves R p := by
  constructor
  · rintro ⟨⟨n, h⟩, hp⟩
    obtain ⟨cs, k, _, hk, pr⟩ := bank_complete htree R hR hp h
    exact ⟨_, k, hk, pr⟩
  · rintro ⟨s, k, hk, ⟨w, hw⟩⟩
    refine ⟨⟨s.length, (bankCanon R hR).sound s k hk p ⟨w, hw⟩⟩, ?_⟩
    unfold bankKey at hk
    split at hk
    · cases hk
      have := ((SlabKey.key_sat R _ (agrees R hR _) p w).1 hw).1.1
      simpa [stepCircuit] using this
    · cases hk

/-- **The fold's statement of one bank is proved under the block's key.** `BankInv h0 h 1` gives a
shape, the key of that shape and public words holding `h0` and `h` that the key proves. With
`bankCanon.sound` and `BankKey.bank_fold`, the converse: the key family and the fold's one-bank
statement are equivalent (`fold_iff_key`). Who discharges `htree`: as in `stepCircuit_complete`. -/
theorem fold_complete (htree : TreeFill) (R : SlabKey.Rels) (hR : ArxRels R) {h0 h : Bytes}
    (inv : FoldChain.BankInv h0 h 1) :
    ∃ (s : Shape) (k : SlabKey.Key) (p : List (BitVec 64)), bankKey s = some k ∧ k.proves R p ∧
      parentHash p = h0 ∧ childHash p = h := by
  obtain ⟨s0, t, bs, len, e0, chain, eh, op⟩ := inv
  cases chain with
  | nil => simp at len
  | snoc pre st =>
    rename_i m bs' b
    have nil : bs' = [] := by
      rw [List.length_append, List.length_singleton] at len
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst nil
    have := Chain.chain_nil pre
    subst this
    obtain ⟨x, xl, hx⟩ := op (by decide)
    have hph : s0.hash.length = 32 := by rw [e0, hx, Chain.sha256_length]
    have hch : t.hash.length = 32 := by rw [st.hash]; exact Chain.sha256_length _
    obtain ⟨rp, rc, rs, rl⟩ := words_reads s0.hash b.signatures b.last t.hash hph st.last hch
    have hw : (words s0.hash b.signatures b.last t.hash).length = 26 := by simp [words]
    have bank : Bank b.changes.length (words s0.hash b.signatures b.last t.hash) := by
      refine ⟨s0.raw, t.raw, b.changes, rfl, ?_, x, xl, ?_⟩
      · rw [rp, rc, rs, rl]; exact st
      · rw [rp, e0]; exact hx
    obtain ⟨_, k, _, hk, pr⟩ := bank_complete htree R hR hw bank
    exact ⟨_, k, _, hk, pr, rp.trans e0, rc.trans eh⟩

theorem fold_iff_key (htree : TreeFill) (R : SlabKey.Rels) (hR : ArxRels R) (h0 h : Bytes) :
    FoldChain.BankInv h0 h 1 ↔
      ∃ (s : Shape) (k : SlabKey.Key) (p : List (BitVec 64)), bankKey s = some k ∧ k.proves R p ∧
        parentHash p = h0 ∧ childHash p = h :=
  ⟨fold_complete htree R hR, fun ⟨s, k, p, hk, pr, e0, e1⟩ =>
    e0 ▸ e1 ▸ BankKey.bank_fold ((bankCanon R hR).sound s k hk p pr)⟩

end Key

#assert_std_axioms stepCircuit_complete stepCircuit_complete_checked steps_complete change_complete group_of_shape bank_complete
  bank_iff_key fold_complete fold_iff_key

end Solana.BankComplete

