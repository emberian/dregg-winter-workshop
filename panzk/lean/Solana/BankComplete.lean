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
      w ((placeOne (shapeOne g) more b).ob + k) = bor (keyVal g.key) (keyVal nk) 32 k) := by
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
  refine ⟨?_, ?_, ?_, ?_, rk, fun hm k hk => ?_⟩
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
      w ((placeOne (shapeOne g') (!gs'.isEmpty) b).sb + i) = keyVal g'.key i)
  | [], b, A, av, _, _, _, hA => by
    refine ⟨by simp [shapeOf, place, stepFixed], by simp [shapeOf, place, stepBlocks],
      by simp [shapeOf, place, stepInsts], fun i => ?_, fun _ _ e => nomatch e⟩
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
    refine ⟨?_, ?_, ?_, rest.2.2.2.1, fun g' gs' e i hi => ?_⟩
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
            (rest.2.2.2.2 g' gs' rfl) (one.2.2.2.2.2 rfl) r ?_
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

end Solana.BankComplete
