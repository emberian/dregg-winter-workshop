-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Compiler.SlabGadgets
import Dsig.Tactics.StdAxioms

/-!
# Aligned copies of one circuit

`repeated c pub k` is `2^k` copies of `c` side by side: copy `i` has the words `i W ..` and the rows `i R ..`, where `W`
and `R` are the least powers of two that hold one copy (`stride`), and the rows between copies are empty. Its public
words are the words `pub` of every copy, copy after copy. A verifier of such a circuit reads one copy: with aligned
copies the weights of rows and words factor over the copy index (`Dreggference.Evm.KeccakSlabFront`).

`repeated_sat`: a trace of the whole is a trace of each copy.
-/

namespace PanZk.Zkvm.SlabRepeat
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets
set_option autoImplicit false

/-- The least `v` with `n ≤ 2^v`. -/
def bitsFor (n : Nat) : Nat := if n ≤ 1 then 0 else (n - 1).log2 + 1

def stride (n : Nat) : Nat := 2 ^ bitsFor n

theorem le_stride (n : Nat) : n ≤ stride n := by
  unfold stride bitsFor
  split
  · simpa using ‹n ≤ 1›
  · have := Nat.lt_log2_self (n := n - 1); omega

def shiftLin (d : Nat) (l : SlabLin) : SlabLin := ⟨l.constWord, l.terms.map fun t => (d + t.1, t.2)⟩
def shiftAnd (d : Nat) (r : SlabAndRow) : SlabAndRow := ⟨shiftLin d r.a, shiftLin d r.b, shiftLin d r.c⟩
def shiftMul (d : Nat) (r : SlabMul64Row) : SlabMul64Row := ⟨shiftLin d r.lhs, shiftLin d r.rhs, shiftLin d r.lo, shiftLin d r.hi⟩

/-- The words of a copy that starts at `d`. -/
def view (w : Nat → BitVec 64) (d : Nat) : Nat → BitVec 64 := fun i => w (d + i)

theorem eval_shiftLin (d : Nat) (l : SlabLin) (w : Nat → BitVec 64) : (shiftLin d l).eval w = l.eval (view w d) := by
  rw [eval_eq, eval_eq]
  show l.constWord ^^^ termsXor w (l.terms.map _) = _
  congr 1
  induction l.terms with
  | nil => rfl
  | cons t ts ih => rw [List.map_cons, termsXor_cons, ih, termsXor_cons]; rfl

theorem sat_shiftAnd (d : Nat) (r : SlabAndRow) (w : Nat → BitVec 64) : (shiftAnd d r).Sat w ↔ r.Sat (view w d) := by
  simp only [SlabAndRow.Sat, shiftAnd, eval_shiftLin]

theorem sat_shiftMul (d : Nat) (r : SlabMul64Row) (w : Nat → BitVec 64) : (shiftMul d r).Sat w ↔ r.Sat (view w d) := by
  simp only [SlabMul64Row.Sat, shiftMul, eval_shiftLin]

def emptyRow : SlabAndRow := ⟨SlabLin.zero, SlabLin.zero, SlabLin.zero⟩

/-- **The copies.** -/
def repeated (c : SlabCircuit) (pub : List Nat) (k : Nat) : SlabCircuit :=
  let W := stride c.numWords
  { numWords := 2 ^ k * W
    pubIoWords := (List.range (2 ^ k)).flatMap fun i => pub.map (i * W + ·)
    andRows := (List.range (2 ^ k)).flatMap fun i =>
      c.andRows.map (shiftAnd (i * W)) ++ List.replicate (stride c.andRows.length - c.andRows.length) emptyRow
    mulRows := (List.range (2 ^ k)).flatMap fun i => c.mulRows.map (shiftMul (i * W)) }

/-- **A trace of the whole is a trace of each copy**, for a circuit of plain rows. -/
theorem repeated_sat {c : SlabCircuit} (hb : c.blocks = []) (hs : c.shoutReads = []) {pub : List Nat} {k : Nat}
    {p : List (BitVec 64)} {w : Nat → BitVec 64} (h : (repeated c pub k).Sat p w) :
    p = ((List.range (2 ^ k)).map fun i => pub.map (view w (i * stride c.numWords))).flatten ∧
      ∀ i, i < 2 ^ k → c.Sat (c.pubIoWords.map (view w (i * stride c.numWords))) (view w (i * stride c.numWords)) := by
  obtain ⟨hp, ha, hm, -⟩ := (sat_iff_pubIo _ _ w).1 h
  constructor
  · rw [hp]
    simp only [repeated, List.map_flatMap, List.map_map]
    rw [List.flatMap_def]
    rfl
  · intro i hi
    refine (sat_iff_pubIo _ _ _).2 ⟨rfl, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩
    · have hr : r ∈ c.andRows := by simpa [SlabCircuit.allAndRows, hb] using hr
      refine (sat_shiftAnd _ r w).1 (ha _ ?_)
      simp only [SlabCircuit.allAndRows, repeated, List.flatMap_nil, List.nil_append, List.mem_flatMap, List.mem_append]
      exact ⟨i, List.mem_range.2 hi, .inl (List.mem_map_of_mem hr)⟩
    · refine (sat_shiftMul _ r w).1 (hm _ ?_)
      simp only [repeated, List.mem_flatMap]
      exact ⟨i, List.mem_range.2 hi, List.mem_map_of_mem hr⟩
    · simp [SlabCircuit.allShoutReads, hb, hs] at hr

/-- Lists of blocks of one positive length are told apart by what they hold in a row. -/
theorem flatten_inj {α : Type} {n : Nat} (hn : 0 < n) : ∀ {a b : List (List α)}, (∀ x ∈ a, x.length = n) → (∀ x ∈ b, x.length = n) →
    a.flatten = b.flatten → a = b
  | [], [], _, _, _ => rfl
  | [], y :: b, _, hb, h => by
    have := hb y List.mem_cons_self
    have h := congrArg List.length h
    simp only [List.flatten_nil, List.length_nil, List.flatten_cons, List.length_append] at h; omega
  | x :: a, [], ha, _, h => by
    have := ha x List.mem_cons_self
    have h := congrArg List.length h
    simp only [List.flatten_nil, List.length_nil, List.flatten_cons, List.length_append] at h; omega
  | x :: a, y :: b, ha, hb, h => by
    rw [List.flatten_cons, List.flatten_cons] at h
    obtain ⟨h1, h2⟩ := List.append_inj h ((ha x List.mem_cons_self).trans (hb y List.mem_cons_self).symm)
    rw [h1, flatten_inj hn (fun z hz => ha z (List.mem_cons_of_mem _ hz)) (fun z hz => hb z (List.mem_cons_of_mem _ hz)) h2]

#assert_std_axioms repeated_sat flatten_inj le_stride

end PanZk.Zkvm.SlabRepeat
