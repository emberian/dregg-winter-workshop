import Dsig.Compiler.SlabCall
import Dsig.Compiler.SlabGadgets
import Std.Data.HashSet
import Dsig.Tactics.StdAxioms

/-!
# `Dsig.Compiler.SlabBlock` — repeated rows become one uniform block

A front end that calls one gadget `n` times writes its rows `n` times. `formBlock b c` replaces
the rows of `c` that are the instances of the block `b` by `b` itself: the template is written
once, whatever `n` is. It checks that every instance row of `b` is a row of `c` (`formOk`), so
`b` may come from any search; a block whose instances are not rows of the circuit is refused.

`formBlock_sat`: the circuit with the block has the same satisfying witnesses as the circuit it
came from, on the same words. No word moves and none is added, so a front end's theorem, its
public words and its run order stand as they are.

`templateOf rows lo size stride count` proposes the block whose instance 0 is `rows`: the words
`lo ≤ i < lo + size` are the instance's slot and move by `stride` per instance; any other word
the rows read is shared by all instances. `formBlock` decides whether the proposal is right.

A block is a word region over lanes (`SlabPiece.blockRegion`) when its stride is a power of two;
`Circuit.rename` (`SlabCall.rename_sound`, `rename_complete`) moves a circuit's words to such a
layout before the block is formed.
-/

namespace Dsig.Compiler.SlabCall

open Dsig.Compiler.SlabCircuit

set_option autoImplicit false

deriving instance Hashable for SlabShiftOp, SlabLin, SlabAndRow

/-- What `formBlock` checks: the block has no lookup reads and each of its instance rows is a
row of the circuit. -/
def formOk (b : UniformRowBlock) (c : Circuit) : Bool :=
  let rows : Std.HashSet SlabAndRow := Std.HashSet.ofList c.base.andRows
  b.templateShoutReads.isEmpty && b.unrollAnd.all rows.contains

/-- Replace the instance rows of `b` in `c` by the block `b`. -/
def formBlock (b : UniformRowBlock) (c : Circuit) : Option Circuit :=
  if formOk b c then
    let inst : Std.HashSet SlabAndRow := Std.HashSet.ofList b.unrollAnd
    some { c with base := { c.base with
      andRows := c.base.andRows.filter fun r => !inst.contains r
      blocks := b :: c.base.blocks } }
  else none

theorem unrollReads_nil (b : UniformRowBlock) (h : b.templateShoutReads = []) :
    b.unrollReads = [] := by
  unfold UniformRowBlock.unrollReads
  rw [h]
  simp

/-- **A circuit with a formed block has the same satisfying witnesses.** Who discharges `h`:
the emitter, which writes the circuit `formBlock` returns. -/
theorem formBlock_sat (b : UniformRowBlock) (c c' : Circuit) (h : formBlock b c = some c')
    (pubIo : List (BitVec 64)) (w : Nat → BitVec 64) : c'.Sat pubIo w ↔ c.Sat pubIo w := by
  unfold formBlock at h
  by_cases hok : formOk b c = true
  · simp only [hok, ↓reduceIte, Option.some.injEq] at h
    subst h
    unfold formOk at hok
    simp only [Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true, Std.HashSet.contains_ofList,
      List.contains_iff_mem] at hok
    obtain ⟨hrd, hsub⟩ := hok
    unfold Circuit.Sat SlabCircuit.Sat
    simp only [SlabCircuit.allAndRows, SlabCircuit.allShoutReads, List.flatMap_cons,
      unrollReads_nil b hrd, List.nil_append, List.mem_append, List.mem_filter,
      Bool.not_eq_true', Std.HashSet.contains_ofList]
    constructor
    · rintro ⟨⟨hl, hp, hrows, hmul, hreads⟩, hcalls⟩
      refine ⟨⟨hl, hp, fun r hr => ?_, hmul, hreads⟩, hcalls⟩
      rcases hr with hr | hr
      · exact hrows r (.inl (.inr hr))
      · by_cases hin : r ∈ b.unrollAnd
        · exact hrows r (.inl (.inl hin))
        · exact hrows r (.inr ⟨hr, by simpa using hin⟩)
    · rintro ⟨⟨hl, hp, hrows, hmul, hreads⟩, hcalls⟩
      refine ⟨⟨hl, hp, fun r hr => ?_, hmul, hreads⟩, hcalls⟩
      rcases hr with (hr | hr) | hr
      · exact hrows r (.inr (hsub r hr))
      · exact hrows r (.inl hr)
      · exact hrows r (.inr hr.1)
  · simp [hok] at h

/-- A front end's theorem about a circuit holds of the circuit with the block. -/
theorem formBlock_carries (b : UniformRowBlock) (c c' : Circuit) (h : formBlock b c = some c')
    (pubIo : List (BitVec 64)) (Spec : Prop) (hspec : ∀ w, c.Sat pubIo w → Spec)
    (w : Nat → BitVec 64) (hs : c'.Sat pubIo w) : Spec :=
  hspec w ((formBlock_sat b c c' h pubIo w).1 hs)

/-- The block whose instance 0 is `rows`: slot words `lo ≤ i < lo + size` move by `stride` per
instance and are word codes `i - lo`; every other word the rows read is shared, with a code
from `size` on. A proposal: `formBlock` checks it against the circuit. -/
def templateOf (rows : List SlabAndRow) (lo size stride count : Nat) : UniformRowBlock :=
  let shared := ((rows.flatMap rowWords).filter fun i => i < lo || lo + size ≤ i).eraseDups
  let code := fun i => if lo ≤ i ∧ i < lo + size then i - lo else size + shared.idxOf i
  { count
    idxBase := 0
    refs := ((List.range size).map fun j => BlockRef.affine (lo + j) stride) ++
      shared.map fun i => BlockRef.affine i 0
    templateAndRows := rows.map (renRow code) }

/-- Three copies of a two-row gadget at stride 4, reading one shared word, become one block,
and the row outside the gadget stays. -/
private def demoRows (base : Nat) : List SlabAndRow :=
  [⟨SlabLin.word base, SlabLin.word (base + 1), SlabLin.word (base + 2)⟩,
   SlabAndRow.eqLin (SlabLin.word (base + 3)) ((SlabLin.word (base + 2)).xor (SlabLin.word 0))]

private def demo : Circuit :=
  ⟨{ numWords := 16, pubIoWords := [0],
     andRows := demoRows 4 ++ [SlabAndRow.eqLin (SlabLin.word 1) (SlabLin.word 2)] ++
       demoRows 8 ++ demoRows 12 }, []⟩

#guard ((formBlock (templateOf (demoRows 4) 4 4 4 3) demo).map fun c =>
  (c.base.andRows.length, c.base.blocks.map fun b => (b.count, b.templateAndRows.length))) ==
    some (1, [(3, 2)])

#guard (formBlock (templateOf (demoRows 4) 4 4 4 4) demo).isNone

end Dsig.Compiler.SlabCall

#assert_std_axioms Dsig.Compiler.SlabCall.formBlock_sat
