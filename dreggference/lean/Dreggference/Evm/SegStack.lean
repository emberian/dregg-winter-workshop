-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Compiler.SlabGadgets
import Dsig.Compiler.SlabCall
import Dsig.Compiler.SlabSlim
import Dsig.Tactics.StdAxioms

/-!
# A template's instances side by side, as one circuit

A block's basic-block instances fall into templates (`Seg.segKey` of the code and the start pc);
the instances of one template run the same rows on different words. `stack c n` is one circuit of
`n` instances of the template circuit `c`: instance `r`'s words are `r * N .. r * N + N - 1`
(`N = c.numWords`), its AND rows one uniform row block over all instances (`UniformRowBlock`: the
rows are stored once), its multiplication rows shifted per instance, and its public words in
instance order. A proof of the stack is a proof of every instance at once: `stack_sat` (every
witness of the stack gives each instance a witness of `c`, on the instance's own slice of the
public words), `sat_stack` (the instances' witnesses, laid side by side, are a witness of the
stack). The templates the stack takes are plain (`Plain`: no blocks, no lookups, AND rows that read
the template's own words), as the path circuits of `Sym.lowerPath` are.
-/

namespace Dreggference.Evm.SegStack

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets
open Dsig.Compiler.SlabCall (rowWords row_sat_congr)

set_option autoImplicit false

/-- A linear form on the words shifted by `o`. -/
def shiftLin (o : Nat) (l : SlabLin) : SlabLin := ⟨l.constWord, l.terms.map fun t => (t.1 + o, t.2)⟩

def shiftMul (o : Nat) (m : SlabMul64Row) : SlabMul64Row :=
  ⟨shiftLin o m.lhs, shiftLin o m.rhs, shiftLin o m.lo, shiftLin o m.hi⟩

/-- The words of instance `r` of a stack of `N`-word instances. -/
def inst (w : Nat → BitVec 64) (N r : Nat) : Nat → BitVec 64 := fun k => w (k + r * N)

theorem shiftLin_eval (o : Nat) (l : SlabLin) (w : Nat → BitVec 64) :
    (shiftLin o l).eval w = l.eval fun k => w (k + o) := by
  simp only [SlabLin.eval, shiftLin, List.foldl_map]

theorem shiftMul_sat (o : Nat) (m : SlabMul64Row) (w : Nat → BitVec 64) :
    (shiftMul o m).Sat w ↔ m.Sat fun k => w (k + o) := by
  simp only [SlabMul64Row.Sat, shiftMul, shiftLin_eval]

/-- The template's AND rows as one uniform row block of `n` instances of `N` words. -/
def block (c : SlabCircuit) (n : Nat) : UniformRowBlock :=
  ⟨n, 0, (List.range c.numWords).map fun k => .affine k c.numWords, c.andRows, []⟩

/-- **`n` instances of `c` side by side.** -/
def stack (c : SlabCircuit) (n : Nat) : SlabCircuit :=
  { numWords := n * c.numWords
    pubIoWords := (List.range n).flatMap fun r => c.pubIoWords.map (· + r * c.numWords)
    andRows := []
    mulRows := (List.range n).flatMap fun r => c.mulRows.map (shiftMul (r * c.numWords))
    blocks := if c.andRows.isEmpty then [] else [block c n] }

/-- A template the stack takes: no blocks, no lookups, AND rows that read its own words. -/
def Plain (c : SlabCircuit) : Prop :=
  c.blocks = [] ∧ c.shoutReads = [] ∧ ∀ r ∈ c.andRows, ∀ i ∈ rowWords r, i < c.numWords

instance (c : SlabCircuit) : Decidable (Plain c) := by unfold Plain; exact inferInstance

theorem block_view (c : SlabCircuit) (n r : Nat) (w : Nat → BitVec 64) {k : Nat} (hk : k < c.numWords) :
    (block c n).view r w k = inst w c.numWords r k := by
  simp only [UniformRowBlock.view, block, List.getElem?_map, List.getElem?_range hk, Option.map_some,
    BlockRef.value, inst]

/-- **Every witness of a stack is a witness of each instance**, on the instance's slice of the public
words: the stack's public words are the instances' public words in order, and instance `r` with the
words `r * N ..` satisfies `c`. -/
theorem stack_sat {c : SlabCircuit} (hc : Plain c) {n : Nat} {pub : List (BitVec 64)}
    {w : Nat → BitVec 64} (h : (stack c n).Sat pub w) :
    pub = (List.range n).flatMap (fun r => c.pubIoWords.map (inst w c.numWords r)) ∧
      ∀ r, r < n → c.Sat (c.pubIoWords.map (inst w c.numWords r)) (inst w c.numWords r) := by
  obtain ⟨hblk, hrd, hbd⟩ := hc
  obtain ⟨hpub, hbs, -, hmul, -⟩ := (sat_iff_blocks _ _ _).1 h
  refine ⟨?_, fun r hr => ?_⟩
  · rw [hpub]
    simp only [stack, List.map_flatMap, List.map_map]
    rfl
  refine (sat_iff_blocks _ _ _).2 ⟨rfl, by simp [hblk], fun row hrow => ?_, fun row hrow => ?_,
    by simp [hrd]⟩
  · have hb : block c n ∈ (stack c n).blocks := by
      have hne : c.andRows.isEmpty = false := by
        cases hx : c.andRows with
        | nil => rw [hx] at hrow; cases hrow
        | cons _ _ => rfl
      simp [stack, hne]
    have hs := ((hbs _ hb) r hr).1 row hrow
    exact (row_sat_congr fun i hi => block_view c n r w (hbd row hrow i hi)).1 hs
  · have hm := hmul (shiftMul (r * c.numWords) row)
      (List.mem_flatMap.2 ⟨r, List.mem_range.2 hr, List.mem_map.2 ⟨row, hrow, rfl⟩⟩)
    exact (shiftMul_sat _ _ _).1 hm

/-- **The instances' witnesses laid side by side are a witness of the stack.** -/
theorem sat_stack {c : SlabCircuit} (hc : Plain c) {n : Nat} {w : Nat → BitVec 64}
    (h : ∀ r, r < n → c.Sat (c.pubIoWords.map (inst w c.numWords r)) (inst w c.numWords r)) :
    (stack c n).Sat ((List.range n).flatMap fun r => c.pubIoWords.map (inst w c.numWords r)) w := by
  obtain ⟨hblk, hrd, hbd⟩ := hc
  refine (sat_iff_blocks _ _ _).2 ⟨?_, fun b hb => ?_, by simp [stack], fun row hrow => ?_, by simp [stack]⟩
  · simp only [stack, List.map_flatMap, List.map_map]; rfl
  · have hb' : b = block c n := by
      simp only [stack] at hb
      split at hb
      · cases hb
      · simpa using hb
    subst hb'
    intro r hr
    obtain ⟨-, -, hand, -, -⟩ := (sat_iff_blocks _ _ _).1 (h r hr)
    refine ⟨fun row hrow => ?_, fun rd hrd' => by cases hrd'⟩
    exact (row_sat_congr fun i hi => block_view c n r w (hbd row hrow i hi)).2 (hand row hrow)
  · obtain ⟨r, hr, hrow⟩ := List.mem_flatMap.1 hrow
    obtain ⟨row0, h0, rfl⟩ := List.mem_map.1 hrow
    obtain ⟨-, -, -, hm, -⟩ := (sat_iff_blocks _ _ _).1 (h r (List.mem_range.1 hr))
    exact (shiftMul_sat _ _ _).2 (hm row0 h0)

/-! ## Dropping unused definitions before stacking

Keep the original word numbers so the prover can still concatenate the witnesses it solved.
A receiver may need to reconstruct unused words of an individual lane. -/

open Dsig.Compiler

private def templateRows (c : SlabCircuit) : SlabSlim.Rows :=
  ⟨c.numWords, c.pubIoWords, c.andRows, c.mulRows⟩

/-- Trim once per template. Preserve the layout and leave blocks and lookups alone. -/
def trimTemplate (c : SlabCircuit) : SlabCircuit :=
  let rows := if c.blocks = [] ∧ c.shoutReads = [] then SlabSlim.trim (templateRows c) else templateRows c
  { c with andRows := rows.ands, mulRows := rows.muls }

private theorem trim_rows {c : SlabCircuit} (hc : Plain c) :
    templateRows (trimTemplate c) = SlabSlim.trim (templateRows c) := by
  simp [trimTemplate, templateRows, hc.1, hc.2.1, SlabSlim.trim]

private theorem trim_plain {c : SlabCircuit} (hc : Plain c) : Plain (trimTemplate c) := by
  refine ⟨hc.1, hc.2.1, fun r hr => hc.2.2 r ?_⟩
  apply (SlabSlim.trim_mem (templateRows c)).1 r
  rw [← trim_rows hc]
  exact hr

private theorem template_sat {c : SlabCircuit} (hc : Plain c) (pub : List (BitVec 64)) (w : Nat → BitVec 64) :
    c.Sat pub w ↔ (templateRows c).Sat pub w := by
  rw [sat_iff_pubIo]
  simp [SlabCircuit.allAndRows, SlabCircuit.allShoutReads, hc.1, hc.2.1, SlabSlim.Rows.Sat, templateRows]

/-- A proof of the trimmed stack supplies a witness of the original path on every lane's
public words. Only the words whose definitions were dropped may need new values. -/
theorem stack_trim_sat {c : SlabCircuit} (hc : Plain c) {n : Nat} {pub : List (BitVec 64)}
    {w : Nat → BitVec 64} (h : (stack (trimTemplate c) n).Sat pub w) :
    pub = (List.range n).flatMap (fun r => c.pubIoWords.map (inst w c.numWords r)) ∧
      ∀ r, r < n → ∃ w', c.Sat (c.pubIoWords.map (inst w c.numWords r)) w' := by
  obtain ⟨hp, hs⟩ := stack_sat (trim_plain hc) h
  refine ⟨hp, fun r hr => ?_⟩
  have ht := (template_sat (trim_plain hc) _ _).1 (hs r hr)
  rw [trim_rows hc] at ht
  obtain ⟨w', hw'⟩ := (SlabSlim.trim_same (templateRows c) _).2 ⟨_, ht⟩
  exact ⟨w', (template_sat hc _ _).2 hw'⟩

/-- The original solved witnesses, in the same order and without any changes, satisfy
the trimmed stack. -/
theorem sat_stack_trim {c : SlabCircuit} (hc : Plain c) {n : Nat} {w : Nat → BitVec 64}
    (h : ∀ r, r < n → c.Sat (c.pubIoWords.map (inst w c.numWords r)) (inst w c.numWords r)) :
    (stack (trimTemplate c) n).Sat ((List.range n).flatMap fun r => c.pubIoWords.map (inst w c.numWords r)) w := by
  refine sat_stack (trim_plain hc) (w := w) ?_
  intro r hr
  apply (template_sat (trim_plain hc) _ _).2
  rw [trim_rows hc]
  obtain ⟨hp, ha, hm⟩ := (template_sat hc _ _).1 (h r hr)
  obtain ⟨sa, sm⟩ := SlabSlim.trim_mem (templateRows c)
  exact ⟨hp, fun a h' => ha a (sa a h'), fun m h' => hm m (sm m h')⟩

#assert_std_axioms stack_sat sat_stack stack_trim_sat sat_stack_trim

end Dreggference.Evm.SegStack
