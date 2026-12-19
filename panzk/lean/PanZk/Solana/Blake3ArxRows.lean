import Dsig.Compiler.ArxRows
import PanZk.Solana.Blake3Arx

/-!
# BLAKE3's compression as two-lane slab rows

`blake3Gadget` is `Dsig.Compiler.ArxRows.gadget32` of `Blake3Arx.prog`: one slot of slab AND rows
holds two BLAKE3 compressions, instance 0 in the low 32 bits and instance 1 in the high 32 bits
of every word, as a `SlabCall.Gadget` of the coprocessor `arxCo2 Blake3Arx.prog`: 820 words
(28 inputs, 336 carry words, 440 materialised registers, 16 outputs) and 792 rows per slot.
`blake3Gadget_sound`: when the rows hold, each lane's output words are `compress` of that lane's
inputs. The instance lives here because `Blake3Arx` is in `panzk`, which requires `dsig`.

This is the row form that predates the packed call (`SlabCallArx.arxCoPacked`, tag `arx2`, which
the bank step runs). No emitter lifts circuits to calls of `arxCo2` (tag `arx-lanes2`); it stays as
an unemitted research form.
-/

namespace PanZk.Solana.Blake3ArxRows

open Dsig.Compiler.Arx
open Dsig.Compiler.ArxRows
open Dsig.Compiler.SlabCall (Gadget)
open PanZk.Solana.Blake3
open PanZk.Solana.Blake3Arx

set_option autoImplicit false

theorem gEmit_rowable (mloc : Fin 16 → Nat) (e : Emit) (o : GOp)
    (h : ∀ op ∈ e.ops, rowable op = true) : ∀ op ∈ (gEmit mloc e o).ops, rowable op = true := by
  intro op hop
  rcases List.mem_append.1 hop with h' | h'
  · exact h op h'
  · exact List.all_eq_true.1
      (rfl : (gProg (e.loc o.a) (e.loc o.b) (e.loc o.c) (e.loc o.d) (mloc o.x) (mloc o.y)
        e.next).all rowable = true) op h'

theorem fold_rowable (mloc : Fin 16 → Nat) : ∀ (os : List GOp) (e : Emit),
    (∀ op ∈ e.ops, rowable op = true) → ∀ op ∈ (os.foldl (gEmit mloc) e).ops, rowable op = true
  | [], _, h => h
  | o :: os, e, h => fold_rowable mloc os _ (gEmit_rowable mloc e o h)

theorem roundsEmit_rowable : ∀ (n : Nat) (mloc : Fin 16 → Nat) (e : Emit),
    (∀ op ∈ e.ops, rowable op = true) → ∀ op ∈ (roundsEmit n mloc e).ops, rowable op = true
  | 0, _, _, h => h
  | n + 1, mloc, e, h => roundsEmit_rowable n _ _ (fold_rowable mloc gOps e h)

/-- `prog` has no integer products: every op is written as rows. -/
theorem prog_rowable : ∀ op ∈ prog.ops, rowable op = true := by
  intro op hop
  rcases List.mem_append.1 hop with h | h
  · exact roundsEmit_rowable 7 msgLoc ⟨ivOps, initLoc, 32⟩
      (List.all_eq_true.1 (rfl : ivOps.all rowable = true)) op h
  · obtain ⟨_, _, rfl⟩ := List.mem_map.1 h
    rfl

/-- BLAKE3's compression as two-lane rows: one slot is two compressions. -/
def blake3Gadget : Gadget (arxCo2 prog) := gadget32 prog prog_wf prog_rowable

-- 28 inputs, 336 advice words, 440 materialised registers, 16 outputs; 792 rows.
#guard blake3Gadget.size == 820 && (blake3Gadget.rows 0).length == 792 &&
  (compiled lanes32 prog).regs.length == 440

/-- **Each lane of a `blake3Gadget` slot is a BLAKE3 compression**: when the rows hold and the
lane's input words are `inputs cv m t len flags`, its 16 output words are
`compress cv m t len flags`. -/
theorem blake3Gadget_sound (base : Nat) (v : Nat → BitVec 64)
    (h : ∀ r ∈ blake3Gadget.rows base, r.Sat v) (ℓ : Bool) (cv : W8) (m : W16) (t : Nat)
    (len flags : UInt32)
    (hin : blake3Gadget.ins.map (fun j => lane32 ℓ (v (base + j))) = inputs cv m t len flags) :
    blake3Gadget.outs.map (fun j => lane32 ℓ (v (base + j))) =
      (compress cv m t len flags).toList.map UInt32.toBitVec := by
  have := (arxCo2_rel _ _ _).1 (blake3Gadget.sound base v h) ℓ
  simp only [List.map_map, Function.comp_def] at this
  rw [← prog_eval, ← hin]
  exact this

#assert_std_axioms blake3Gadget blake3Gadget_sound

end PanZk.Solana.Blake3ArxRows
