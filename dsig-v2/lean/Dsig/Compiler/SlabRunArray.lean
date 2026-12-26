-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Compiler.SlabRun
import Dsig.Tactics.StdAxioms

/-!
# `Dsig.Compiler.SlabRunArray`: running a circuit's definitions over an array

`Circuit.run` gives the words as a function, which computes a word again for each that reads it. `Circuit.runArray` keeps
them: one pass over the definitions, each word computed once. `Circuit.runArray_eq` says that the two agree on every word, for
every circuit, order and inputs: also where a definition does not resolve or the order is no order.
-/

namespace Dsig.Compiler.SlabCall

open Dsig.Compiler.SlabCircuit

set_option autoImplicit false

/-- `v` at place `i`, with zeros up to it when the array ends before. -/
def putWord (a : Array (BitVec 64)) (i : Nat) (v : BitVec 64) : Array (BitVec 64) :=
  if i < a.size then a.setIfInBounds i v else (a ++ Array.replicate (i - a.size) 0#64).push v

theorem putWord_getD (a : Array (BitVec 64)) (i j : Nat) (v : BitVec 64) : (putWord a i v).getD j 0#64 = if j = i then v else a.getD j 0#64 := by
  unfold putWord
  simp only [Array.getD_eq_getD_getElem?]
  split
  · rename_i h
    rw [Array.getElem?_setIfInBounds]
    by_cases e : i = j
    · subst e; simp [h]
    · rw [ite_eq_right e, ite_eq_right (Ne.symm e)]
  · rename_i h
    rw [Array.getElem?_push]
    have hs : (a ++ Array.replicate (i - a.size) 0#64).size = i := by rw [Array.size_append, Array.size_replicate]; omega
    rw [hs]
    split
    · rfl
    · rw [Array.getElem?_append]
      split
      · rfl
      · rename_i h2
        rw [Array.getElem?_eq_none (show a.size ≤ j by omega), Array.getElem?_replicate]
        split <;> rfl

/-- One definition: its words, each once. -/
def Step.execArray (a : Array (BitVec 64)) (s : Step) : Array (BitVec 64) :=
  let w := s.exec fun j => a.getD j 0#64
  (s.dsts.map fun i => (i, w i)).foldl (fun a p => putWord a p.1 p.2) a

theorem updMany_other {i : Nat} : ∀ (is : List Nat) (vs : List (BitVec 64)) (w : Nat → BitVec 64), i ∉ is → updMany w is vs i = w i
  | [], vs, w, _ => by cases vs <;> rfl
  | j :: is, [], w, _ => rfl
  | j :: is, v :: vs, w, h => by
    rw [List.mem_cons, not_or] at h
    rw [updMany, updMany_other is vs _ h.2]
    exact ite_eq_right h.1

/-- A step changes the words that it defines. -/
theorem Step.exec_other (s : Step) (w : Nat → BitVec 64) {i : Nat} (h : i ∉ s.dsts) : s.exec w i = w i := by
  cases s with
  | call run ins outs => exact updMany_other outs _ w h
  | mul lo hi r =>
    simp only [Step.dsts, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    exact (ite_eq_right h.2).trans (ite_eq_right h.1)
  | _ => exact ite_eq_right fun e => h (List.mem_singleton.2 e)

theorem foldl_putWord (W : Nat → BitVec 64) (j : Nat) : ∀ (is : List Nat) (a : Array (BitVec 64)),
    ((is.map fun i => (i, W i)).foldl (fun a p => putWord a p.1 p.2) a).getD j 0#64 = if j ∈ is then W j else a.getD j 0#64
  | [], a => by simp
  | i :: is, a => by
    rw [List.map_cons, List.foldl_cons, foldl_putWord W j is, putWord_getD]
    by_cases h : j ∈ is
    · rw [ite_eq_left h, ite_eq_left (List.mem_cons_of_mem _ h)]
    · rw [ite_eq_right h]
      by_cases e : j = i
      · subst e; rw [ite_eq_left rfl, ite_eq_left List.mem_cons_self]
      · rw [ite_eq_right e, ite_eq_right (by rw [List.mem_cons, not_or]; exact ⟨e, h⟩)]

theorem Step.execArray_eq (a : Array (BitVec 64)) (s : Step) : (fun j => (s.execArray a).getD j 0#64) = s.exec fun j => a.getD j 0#64 := by
  funext j
  unfold Step.execArray
  dsimp only
  rw [foldl_putWord]
  split
  · rfl
  · rename_i h; exact (s.exec_other (fun j => a.getD j 0#64) h).symm

/-- The definitions in turn; nothing when one does not resolve. -/
def Circuit.Ix.exec (x : Circuit.Ix) (fn : Fns) : List Def → Array (BitVec 64) → Option (Array (BitVec 64))
  | [], a => some a
  | d :: ds, a =>
    match x.step fn d with
    | some s => x.exec fn ds (s.execArray a)
    | none => none

theorem Circuit.ix_exec (c : Circuit) (fn : Fns) : ∀ (ds : List Def) (a : Array (BitVec 64)), c.ix.exec fn ds a = (c.steps fn ds).map fun ss => ss.foldl Step.execArray a
  | [], a => rfl
  | d :: ds, a => by
    unfold Circuit.Ix.exec Circuit.steps
    rw [Circuit.ix_step]
    cases c.step fn d with
    | none => rfl
    | some s =>
      dsimp only
      rw [Circuit.ix_exec c fn ds]
      cases c.steps fn ds <;> rfl

/-- `Circuit.run`, from the first words' values, as an array. -/
def Circuit.runArray (c : Circuit) (fn : Fns) (ds : List Def) (inputs : List (BitVec 64)) : Array (BitVec 64) :=
  let start := (inputs ++ List.replicate (c.base.numWords - inputs.length) 0#64).toArray
  (c.ix.exec fn ds start).getD start

/-- **The array has the words of the run**, all of them. -/
theorem Circuit.runArray_eq (c : Circuit) (fn : Fns) (ds : List Def) (inputs : List (BitVec 64)) :
    (fun j => (c.runArray fn ds inputs).getD j 0#64) = c.run fn ds fun j => inputs.getD j 0#64 := by
  have start : (fun j => ((inputs ++ List.replicate (c.base.numWords - inputs.length) 0#64).toArray).getD j 0#64) = fun j => inputs.getD j 0#64 := by
    funext j
    rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getD_eq_getElem?_getD, List.getElem?_append]
    split
    · rfl
    · rename_i h
      rw [List.getElem?_eq_none (show inputs.length ≤ j by omega), List.getElem?_replicate]
      split <;> rfl
  have go : ∀ (ss : List Step) (a : Array (BitVec 64)), (fun j => (ss.foldl Step.execArray a).getD j 0#64) = runSteps ss fun j => a.getD j 0#64 := fun ss => by
    induction ss with
    | nil => intro a; rfl
    | cons s ss ih => intro a; rw [List.foldl_cons, ih, s.execArray_eq]; rfl
  unfold Circuit.runArray Circuit.run
  dsimp only
  rw [Circuit.ix_exec]
  cases c.steps fn ds with
  | none => exact start
  | some ss => exact (go ss _).trans (by rw [start])

#assert_std_axioms Circuit.runArray_eq

end Dsig.Compiler.SlabCall
