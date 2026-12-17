-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Solana.BankKey
import PanZk.Solana.StepComplete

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
open PanZk.Solana.LatticeSlab (accAt sumAcc termWords termFixed termBlock termInsts imageBase
  imageOf imageOf_length)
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
def sideVal (fill : Nat → Nat → Bytes → Nat → BitVec 64) (b : Nat) (o : Option Bytes) (add : Bool)
    (av : Fin 1024 → BitVec 64) (k : Nat) : BitVec 64 :=
  match o with
  | some x => termVal fill b x add av k
  | none => 0

def sideOut (fill : Nat → Nat → Bytes → Nat → BitVec 64) (b : Nat) (o : Option Bytes) (add : Bool)
    (av : Fin 1024 → BitVec 64) : Fin 1024 → BitVec 64 :=
  match o with
  | some x => termOut fill b x add av
  | none => av

/-- The accumulator values after one change. -/
def changeOut (fill : Nat → Nat → Bytes → Nat → BitVec 64) (g : G) (b : Nat)
    (av : Fin 1024 → BitVec 64) : Fin 1024 → BitVec 64 :=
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
def changeVal (fill : Nat → Nat → Bytes → Nat → BitVec 64) (g : G) (more : Bool) (nk : Bytes)
    (b : Nat) (av : Fin 1024 → BitVec 64) (k : Nat) : BitVec 64 :=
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
def stepVal (fill : Nat → Nat → Bytes → Nat → BitVec 64) : List G → Nat → (Fin 1024 → BitVec 64) →
    Nat → BitVec 64
  | [], _, _, _ => 0
  | g :: gs, b, av, k =>
    if k < (placeOne (shapeOne g) (!gs.isEmpty) b).next then
      changeVal fill g (!gs.isEmpty) (nextKey gs) b av k
    else stepVal fill gs (placeOne (shapeOne g) (!gs.isEmpty) b).next (changeOut fill g b av) k

/-- The accumulator values after all changes. -/
def stepOut (fill : Nat → Nat → Bytes → Nat → BitVec 64) : List G → Nat → (Fin 1024 → BitVec 64) →
    Fin 1024 → BitVec 64
  | [], _, av => av
  | g :: gs, b, av => stepOut fill gs (placeOne (shapeOne g) (!gs.isEmpty) b).next (changeOut fill g b av)

/-! ## One side -/

theorem sideWords_map (o : Option Bytes) (b : Nat) :
    sideWords ((o.map List.length).map (·, b) |>.map Prod.fst) = sideWords (o.map List.length) := by
  cases o <;> rfl

theorem side_complete (fill : Nat → Nat → Bytes → Nat → BitVec 64)
    (hfill : ∀ (b : Nat) (img : Bytes) (add : Bool) (A : Nat × Nat) (av : Fin 1024 → BitVec 64)
      (w : Nat → BitVec 64), 0 < img.length → img.length ≤ 2 ^ 32 →
      (∀ k, b ≤ k → k < b + termWords img.length → w k = termVal fill b img add av k) →
      (∀ i, w (accAt A i) = av i) →
      (∀ r ∈ termFixed img.length b, r.Sat w) ∧
      (∀ r ∈ (termBlock img.length add A b).unrollAnd, r.Sat w) ∧
      (∀ x ∈ termInsts img.length b, InstSat w x) ∧
      (∀ i : Fin 1024, w (accAt (sumAcc img.length b) i) = termOut fill b img add av i) ∧
      imageOf w (imageBase b) img.length = img ∧
      ∀ j, j ≤ img.length / 4 → w (imageBase b + j) = ofU (leWord img j))
    (o : Option Bytes) (ho : ∀ x, o = some x → Live x) (b : Nat) (add : Bool) (A : Nat × Nat)
    (av : Fin 1024 → BitVec 64) (w : Nat → BitVec 64)
    (hv : ∀ k, b ≤ k → k < b + sideWords (o.map List.length) → w k = sideVal fill b o add av k)
    (hA : ∀ i, w (accAt A i) = av i) :
    (∀ r ∈ termAtFixed ((o.map List.length).map (·, b)), r.Sat w) ∧
    (∀ blk ∈ termAtBlocks add A ((o.map List.length).map (·, b)), ∀ r ∈ blk.unrollAnd, r.Sat w) ∧
    (∀ x ∈ termInstsAt ((o.map List.length).map (·, b)), InstSat w x) ∧
    (∀ i, w (accAt (termAt add A ((o.map List.length).map (·, b))).2 i) = sideOut fill b o add av i) ∧
    sideImage w ((o.map List.length).map (·, b)) = o ∧
    (∀ x, o = some x → ∀ j, j ≤ x.length / 4 → w (imageBase b + j) = ofU (leWord x j)) := by
  cases o with
  | none =>
    refine ⟨by simp [termAtFixed], by simp [termAtBlocks], by simp [termInstsAt], fun i => ?_, rfl,
      fun _ e => nomatch e⟩
    simp only [Option.map_none, termAt, sideOut]
    exact hA i
  | some x =>
    have live := ho x rfl
    obtain ⟨hF, hB, hI, hO, hIm, hW⟩ := hfill b x add A av w (by have := live.len.1; omega)
      (by have := live.len.2; unfold maxImage at this; omega) (fun k h1 h2 => hv k h1 h2) hA
    refine ⟨hF, ?_, hI, hO, ?_, fun y e => ?_⟩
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
theorem change_complete (fill : Nat → Nat → Bytes → Nat → BitVec 64)
    (hfill : ∀ (b : Nat) (img : Bytes) (add : Bool) (A : Nat × Nat) (av : Fin 1024 → BitVec 64)
      (w : Nat → BitVec 64), 0 < img.length → img.length ≤ 2 ^ 32 →
      (∀ k, b ≤ k → k < b + termWords img.length → w k = termVal fill b img add av k) →
      (∀ i, w (accAt A i) = av i) →
      (∀ r ∈ termFixed img.length b, r.Sat w) ∧
      (∀ r ∈ (termBlock img.length add A b).unrollAnd, r.Sat w) ∧
      (∀ x ∈ termInsts img.length b, InstSat w x) ∧
      (∀ i : Fin 1024, w (accAt (sumAcc img.length b) i) = termOut fill b img add av i) ∧
      imageOf w (imageBase b) img.length = img ∧
      ∀ j, j ≤ img.length / 4 → w (imageBase b + j) = ofU (leWord img j))
    (g : G) (ok : g.Ok) (more : Bool) (nk : Bytes) (b : Nat) (A : Nat × Nat) (av : Fin 1024 → BitVec 64)
    (w : Nat → BitVec 64)
    (hv : ∀ k, b ≤ k → k < (placeOne (shapeOne g) more b).next → w k = changeVal fill g more nk b av k)
    (hA : ∀ i, w (accAt A i) = av i) :
    (∀ r ∈ changeFixed (placeOne (shapeOne g) more b), r.Sat w) ∧
    (∀ blk ∈ changeBlocks A (placeOne (shapeOne g) more b), ∀ r ∈ blk.unrollAnd, r.Sat w) ∧
    (∀ x ∈ termInstsAt (placeOne (shapeOne g) more b).old ++
      termInstsAt (placeOne (shapeOne g) more b).new, InstSat w x) ∧
    (∀ i, w (accAt (changeRows A (placeOne (shapeOne g) more b)).2 i) = changeOut fill g b av i) ∧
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
  have so := side_complete fill hfill g.old (fun x hx => (ok.old x hx).1) b false A av w r1 hA
  have sn := side_complete fill hfill g.new (fun y hy => (ok.new y hy).1)
    (b + sideWords (g.old.map List.length)) true (termAt false A ((g.old.map List.length).map (·, b))).2
    _ w r2 so.2.2.2.1
  refine ⟨?_, ?_, ?_, ?_, rk, fun hm k hk => ?_, ?_, ?_⟩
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
          (so.2.2.2.2.2 x hx) rk i hi
      · exact key_complete w P.sb _ y g.key (by have := (ok.new y hy).1.len.1; omega) (ok.new y hy).2
          (sn.2.2.2.2.2 y hy) rk i hi
    · obtain ⟨⟨f, l, bb⟩, hs, hr⟩ := List.mem_flatMap.1 hr
      simp only [Placed.sides, hold, hnew, List.mem_append, Option.mem_toList, Option.map_map,
        Option.map_eq_some_iff, Function.comp_apply, Prod.mk.injEq] at hs
      rcases hs with ⟨x, hx, rfl, rfl, rfl⟩ | ⟨y, hy, rfl, rfl, rfl⟩
      · exact live_complete w P.fo b x (ok.old x hx).1 (so.2.2.2.2.2 x hx) (liveOld x hx) r hr
      · exact live_complete w P.fn _ y (ok.new y hy).1 (sn.2.2.2.2.2 y hy) (liveNew y hy) r hr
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
            · exact so.2.2.2.2.2 x hx _ (by omega)
            · have e := sn.2.2.2.2.2 y hy (diffOf g) (by rw [← hl]; omega)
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
  · intro i
    simp only [changeRows]
    rw [hnew, hold]
    exact sn.2.2.2.1 i
  · subst hm
    simp only [↓reduceIte] at hnext
    rw [hv _ (by omega) (by omega), changeVal, hP]
    simp only []
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), Nat.add_sub_cancel_left]
  · rw [Placed.oldImage, hold]; exact so.2.2.2.2.1
  · rw [Placed.newImage, hnew]; exact sn.2.2.2.2.1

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
theorem steps_complete (fill : Nat → Nat → Bytes → Nat → BitVec 64)
    (hfill : ∀ (b : Nat) (img : Bytes) (add : Bool) (A : Nat × Nat) (av : Fin 1024 → BitVec 64)
      (w : Nat → BitVec 64), 0 < img.length → img.length ≤ 2 ^ 32 →
      (∀ k, b ≤ k → k < b + termWords img.length → w k = termVal fill b img add av k) →
      (∀ i, w (accAt A i) = av i) →
      (∀ r ∈ termFixed img.length b, r.Sat w) ∧
      (∀ r ∈ (termBlock img.length add A b).unrollAnd, r.Sat w) ∧
      (∀ x ∈ termInsts img.length b, InstSat w x) ∧
      (∀ i : Fin 1024, w (accAt (sumAcc img.length b) i) = termOut fill b img add av i) ∧
      imageOf w (imageBase b) img.length = img ∧
      ∀ j, j ≤ img.length / 4 → w (imageBase b + j) = ofU (leWord img j))
    (w : Nat → BitVec 64) : ∀ (gs : List G) (b : Nat) (A : Nat × Nat) (av : Fin 1024 → BitVec 64),
    (∀ g ∈ gs, g.Ok) → Increasing (gs.map G.key) →
    (∀ k, b ≤ k → k < placeEnd (shapeOf gs) b → w k = stepVal fill gs b av k) →
    (∀ i, w (accAt A i) = av i) →
    (∀ r ∈ stepFixed (place (shapeOf gs) b) A, r.Sat w) ∧
    (∀ blk ∈ stepBlocks (place (shapeOf gs) b) A, ∀ r ∈ blk.unrollAnd, r.Sat w) ∧
    (∀ x ∈ stepInsts (place (shapeOf gs) b), InstSat w x) ∧
    (∀ i, w (accAt (stepRows (place (shapeOf gs) b) A).2 i) = stepOut fill gs b av i) ∧
    (∀ g' gs', gs = g' :: gs' → ∀ i, i < 32 →
      w ((placeOne (shapeOne g') (!gs'.isEmpty) b).sb + i) = keyVal g'.key i) ∧
    (place (shapeOf gs) b).map (fun p => (p.oldImage w, p.newImage w)) = gs.map fun g => (g.old, g.new)
  | [], b, A, av, _, _, _, hA => by
    refine ⟨by simp [shapeOf, place, stepFixed], by simp [shapeOf, place, stepBlocks],
      by simp [shapeOf, place, stepInsts], fun i => ?_, (fun _ _ e => by cases e), rfl⟩
    simp only [shapeOf, List.map_nil, place, stepRows, stepOut]
    exact hA i
  | g :: gs, b, A, av, ok, inc, hv, hA => by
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
    have one := change_complete fill hfill g okg (!gs.isEmpty) (nextKey gs) b A av w h1 hA
    have h2 : ∀ k, P.next ≤ k → k < placeEnd (shapeOf gs) P.next →
        w k = stepVal fill gs P.next (changeOut fill g b av) k := fun k k1 k2 => by
      rw [hv k (by omega) (by rw [endP]; exact k2), stepVal]
      exact if_neg (Nat.not_lt.2 k1)
    have inc' : Increasing (gs.map G.key) := by
      cases gs with
      | nil => trivial
      | cons _ _ => exact inc.2
    have rest := steps_complete fill hfill w gs P.next _ _ okr inc' h2 one.2.2.2.1
    rw [hplace]
    refine ⟨?_, ?_, ?_, rest.2.2.2.1, fun g' gs' e i hi => ?_, ?_⟩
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
          refine order_complete w P _ g.key g'.key okg.key ok'.key inc.1 one.2.2.2.2.1
            (rest.2.2.2.2.1 g' gs' rfl) (one.2.2.2.2.2.1 rfl) r ?_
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
    · cases e
      exact one.2.2.2.2.1 i hi
    · simp only [List.map_cons, rest.2.2.2.2.2]
      rw [show Placed.oldImage w P = g.old from one.2.2.2.2.2.2.1,
        show Placed.newImage w P = g.new from one.2.2.2.2.2.2.2]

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
  simp only [Bank.shape, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
    List.contains_eq_any_beq] at sh
  obtain ⟨⟨⟨⟨⟨opre, opost⟩, vpre⟩, vpost⟩, dif⟩, n⟩ := sh
  have pw := group_sorted d.pre d.post (List.pairwise_map.2 opre) (List.pairwise_map.2 opost)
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

def parentVal (pr : Raw) (j : Nat) : BitVec 64 :=
  if h : j < 1024 then BitVec.ofNat 64 (pr ⟨j, h⟩).val else 0

/-- The parent vector as accumulator values. -/
def av0 (pr : Raw) : Fin 1024 → BitVec 64 := fun i => BitVec.ofNat 64 (pr i).val

/-- The child vector the changes' accumulator words end on. -/
def rawOut (fill : Nat → Nat → Bytes → Nat → BitVec 64) (pr : Raw) (gs : List G) : Raw := fun i =>
  ⟨(stepOut fill gs changesBase (av0 pr) i).toNat % 65536, Nat.mod_lt _ (by decide)⟩

/-- **The trace of one bank**: public words `p`, parent vector `pr` opened by the 32 bytes `x`,
changes `gs`. -/
def traceOf (fill : Nat → Nat → Bytes → Nat → BitVec 64) (p : List (BitVec 64)) (pr : Raw)
    (x : Bytes) (gs : List G) (k : Nat) : BitVec 64 :=
  if k < 840 then
    bankVal p (padWord (inner p) 72 2)
      (padWord (sha256 (inner p) ++ serialize (rawOut fill pr gs)) 2080 33) k
  else if k < 1864 then parentVal pr (k - 840)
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

end Trace

end Solana.BankComplete

