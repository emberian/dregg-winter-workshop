-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Compiler.SlabCallArx
import Dsig.Compiler.SlabGadgets
import Std.Data.HashMap
import Dsig.Tactics.StdAxioms

/-!
# `Dsig.Compiler.SlabGroup` — copies of one piece of a circuit, written once

A front end lays `n` copies of a gadget at regular places: the word `x` of copy `0` is the word
`x + k * st x` of copy `k`, where `st` gives each region its own stride (`0` for a shared constant,
the slot size for a copy's own words, a record's size for a table row). This module writes the copies as one uniform row block
(`copies`) and as strided call families (`copyCalls`) from copy `0` alone.

What a satisfying trace `w` says of copy `k` is that copy `0`'s rows and calls hold on the trace
`shifted st k w` (`copies_sat`, `copyCalls_sat`). So a front end proves its gadget once, for copy `0`
and any trace, and applies the theorem to each shifted trace; nothing is proved about how the
gadget's emitter moves with its base.

`copyCalls` chooses the shorter of two listings: one family of `n` instances per call of copy `0`, or
each copy's own runs (`group`).
-/

namespace Dsig.Compiler.SlabCall

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets

set_option autoImplicit false

/-- The trace copy `k` sees: its word `x` is the word `x + k * st x`. -/
def shifted (st : Nat → Nat) (k : Nat) (w : Nat → BitVec 64) : Nat → BitVec 64 := fun x => w (x + k * st x)

theorem shifted_zero (st : Nat → Nat) (w : Nat → BitVec 64) : shifted st 0 w = w := by
  funext x; simp [shifted]

/-! ## Codes for the words a template reads -/

/-- Words numbered in the order they are first seen. -/
structure Codes where
  index : Std.HashMap Nat Nat
  words : Array Nat

def Codes.add (c : Codes) (x : Nat) : Codes :=
  if c.index.contains x then c else ⟨c.index.insert x c.words.size, c.words.push x⟩

def codesOf (xs : List Nat) : Codes := xs.foldl Codes.add ⟨∅, #[]⟩

def Codes.code (c : Codes) (x : Nat) : Nat := c.index.getD x 0

/-- A numbered word is at its number. -/
def Codes.Ok (c : Codes) : Prop := ∀ (x i : Nat), c.index[x]? = some i → c.words[i]? = some x

theorem Codes.add_ok {c : Codes} (h : c.Ok) (x : Nat) : (c.add x).Ok := by
  unfold Codes.add
  split
  · exact h
  · intro y i e
    rw [Std.HashMap.getElem?_insert] at e
    split at e
    · next eq =>
      simp only [beq_iff_eq] at eq
      subst eq
      cases e
      simp
    · have := h y i e
      have lt : i < c.words.size := by
        rcases Nat.lt_or_ge i c.words.size with l | g
        · exact l
        · rw [Array.getElem?_eq_none g] at this; cases this
      simp only [Array.getElem?_push]
      rw [ite_eq_right (by omega)]
      exact this

theorem Codes.add_self (c : Codes) (x : Nat) : (c.add x).index.contains x = true := by
  unfold Codes.add
  split
  · assumption
  · simp

theorem Codes.add_keeps (c : Codes) (x y : Nat) (h : c.index.contains y = true) :
    (c.add x).index.contains y = true := by
  unfold Codes.add
  split
  · exact h
  · simp [h]

theorem foldl_add : ∀ (xs : List Nat) (c : Codes), c.Ok →
    (xs.foldl Codes.add c).Ok ∧ (∀ y, c.index.contains y = true → (xs.foldl Codes.add c).index.contains y = true) ∧
      ∀ x ∈ xs, (xs.foldl Codes.add c).index.contains x = true
  | [], _, h => ⟨h, fun _ h => h, fun _ h => absurd h List.not_mem_nil⟩
  | x :: xs, c, h => by
    obtain ⟨a, b, d⟩ := foldl_add xs (c.add x) (Codes.add_ok h x)
    refine ⟨a, fun y hy => b y (Codes.add_keeps c x y hy), fun y hy => ?_⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · exact b y (Codes.add_self c y)
    · exact d y hy

/-- **Every listed word is at its code.** -/
theorem codesOf_get {xs : List Nat} {x : Nat} (hx : x ∈ xs) : (codesOf xs).words[(codesOf xs).code x]? = some x := by
  obtain ⟨ok, _, has⟩ := foldl_add xs ⟨∅, #[]⟩ (fun y i e => by simp at e)
  have c := has x hx
  apply ok
  rw [Std.HashMap.contains_eq_isSome_getElem?, Option.isSome_iff_exists] at c
  obtain ⟨i, hi⟩ := c
  show (codesOf xs).index[x]? = _
  rw [show (codesOf xs).index[x]? = some i from hi]
  simp only [Codes.code, Std.HashMap.getD_eq_getD_getElem?]
  rw [show (codesOf xs).index[x]? = some i from hi]
  rfl

/-! ## Rows -/

/-- `n` copies of `rows`, word `x` moving by `st x` from copy to copy. -/
def copies (st : Nat → Nat) (n : Nat) (rows : List SlabAndRow) : UniformRowBlock :=
  let c := codesOf (rows.flatMap rowWords)
  ⟨n, 0, c.words.toList.map fun x => .affine x (st x), rows.map (renRow c.code), []⟩

/-- **The rows of `copies`**: copy `k` is `rows` on the trace it sees. -/
theorem copies_sat (st : Nat → Nat) (n : Nat) (rows : List SlabAndRow) (w : Nat → BitVec 64) :
    (∀ r ∈ (copies st n rows).unrollAnd, r.Sat w) ↔ ∀ k, k < n → ∀ row ∈ rows, row.Sat (shifted st k w) := by
  have one : ∀ k, ∀ row ∈ rows,
      (((copies st n rows).instAnd k (renRow (codesOf (rows.flatMap rowWords)).code row)).Sat w ↔
        row.Sat (shifted st k w)) := by
    intro k row hrow
    rw [UniformRowBlock.instAnd_sat, renRow_sat]
    refine row_sat_congr fun x hx => ?_
    have g := codesOf_get (List.mem_flatMap.2 ⟨row, hrow, hx⟩)
    have e : (copies st n rows).refs[(codesOf (rows.flatMap rowWords)).code x]? = some (.affine x (st x)) := by
      simp only [copies, List.getElem?_map, Array.getElem?_toList, g, Option.map_some]
    simp only [UniformRowBlock.view, e, BlockRef.value, shifted]
  constructor
  · intro h k hk row hrow
    exact (one k row hrow).1 (h _ (List.mem_flatMap.2 ⟨k, List.mem_range.2 hk,
      List.mem_map.2 ⟨_, List.mem_map.2 ⟨row, hrow, rfl⟩, rfl⟩⟩))
  · intro h r hr
    obtain ⟨k, hk, hr⟩ := List.mem_flatMap.1 hr
    obtain ⟨_, ht, rfl⟩ := List.mem_map.1 hr
    obtain ⟨row, hrow, rfl⟩ := List.mem_map.1 ht
    exact (one k row hrow).2 (h k (List.mem_range.1 hk) row hrow)

/-! ## Calls -/

/-- Copy `k` of an instance. -/
def moved (st : Nat → Nat) (k : Nat) (x : List Nat × List Nat) : List Nat × List Nat :=
  (x.1.map fun i => i + k * st i, x.2.map fun i => i + k * st i)

/-- One family per call of copy `0`: its `n` copies. -/
def strided (st : Nat → Nat) (n : Nat) (insts : List (List Nat × List Nat)) : List Family :=
  insts.map fun x => ⟨n, x.1.map fun i => (i, st i), x.2.map fun i => (i, st i)⟩

/-- `n` copies of the calls `insts`, by the shorter listing (module docs). -/
def copyCalls (st : Nat → Nat) (n : Nat) (insts : List (List Nat × List Nat)) : List Family :=
  if n * (group insts).length < insts.length then (List.range n).flatMap fun k => group (insts.map (moved st k))
  else strided st n insts

theorem strided_sat (co : Coprocessor) (st : Nat → Nat) (n : Nat) (insts : List (List Nat × List Nat))
    (w : Nat → BitVec 64) : CallBlock.Sat ⟨co, strided st n insts⟩ w ↔
      ∀ k, k < n → ∀ x ∈ insts, co.Rel (x.1.map (shifted st k w)) (x.2.map (shifted st k w)) := by
  have e : ∀ (k : Nat) (l : List Nat), ((l.map fun i => (i, st i)).map (portWord k)).map w = l.map (shifted st k w) := by
    intro k l; simp [portWord, shifted, Function.comp_def]
  unfold CallBlock.Sat strided
  constructor
  · intro h k hk x hx
    have := h _ (List.mem_map.2 ⟨x, hx, rfl⟩) k hk
    simpa only [Family.inWords, Family.outWords, e] using this
  · intro h f hf k hk
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hf
    simpa only [Family.inWords, Family.outWords, e] using h k hk x hx

theorem calls_flatMap {α : Type} (co : Coprocessor) (l : List α) (f : α → List Family) (w : Nat → BitVec 64) :
    CallBlock.Sat ⟨co, l.flatMap f⟩ w ↔ ∀ a ∈ l, CallBlock.Sat ⟨co, f a⟩ w := by
  unfold CallBlock.Sat
  constructor
  · intro h a ha x hx
    exact h x (List.mem_flatMap.2 ⟨a, ha, hx⟩)
  · intro h x hx
    obtain ⟨a, ha, hx⟩ := List.mem_flatMap.1 hx
    exact h a ha x hx

theorem calls_sat_append (co : Coprocessor) (a b : List Family) (w : Nat → BitVec 64) :
    CallBlock.Sat ⟨co, a ++ b⟩ w ↔ CallBlock.Sat ⟨co, a⟩ w ∧ CallBlock.Sat ⟨co, b⟩ w := by
  unfold CallBlock.Sat
  simp only [List.mem_append]
  exact ⟨fun h => ⟨fun f hf => h f (.inl hf), fun f hf => h f (.inr hf)⟩,
    fun h f hf => hf.elim (h.1 f) (h.2 f)⟩

/-- **The calls of `copyCalls`**: copy `k` is `insts` on the trace it sees. -/
theorem copyCalls_sat (co : Coprocessor) (st : Nat → Nat) (n : Nat) (insts : List (List Nat × List Nat))
    (w : Nat → BitVec 64) : CallBlock.Sat ⟨co, copyCalls st n insts⟩ w ↔
      ∀ k, k < n → ∀ x ∈ insts, co.Rel (x.1.map (shifted st k w)) (x.2.map (shifted st k w)) := by
  unfold copyCalls
  split
  · rw [calls_flatMap]
    have e : ∀ (k : Nat) (l : List Nat), (l.map fun i => i + k * st i).map w = l.map (shifted st k w) := by
      intro k l; simp [shifted, Function.comp_def]
    refine ⟨fun h k hk x hx => ?_, fun h k hk => ?_⟩
    · have := (sat_iff_expand co _ w).1 (h k (List.mem_range.2 hk))
      rw [group_expand] at this
      simpa only [moved, e] using this _ (List.mem_map.2 ⟨x, hx, rfl⟩)
    · rw [sat_iff_expand, group_expand]
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      simpa only [moved, e] using h k (List.mem_range.1 hk) x hx
  · exact strided_sat co st n insts w

end Dsig.Compiler.SlabCall

#assert_std_axioms Dsig.Compiler.SlabCall.copies_sat Dsig.Compiler.SlabCall.copyCalls_sat
