import Dsig.Compiler.SlabArx
import Dsig.Compiler.SlabCall

/-!
# `Dsig.Compiler.SlabCallArx` — an add-rotate-xor block is a call block

`SlabArx.ArxBlock` (a program and, per instance, the words of its inputs and outputs) is the
call of one declared coprocessor: `arxCo width prog`, whose relation is "the low `width` bits of
the output words are `prog.eval` of the low `width` bits of the input words", with the program's
`ARXP` bytes as its parameters. `ofSlabArx c` is a `SlabArxCircuit` as a `SlabCall.Circuit`, and
`ofSlabArx_sat` says the two have the same satisfying witnesses, so every theorem about a
`SlabArxCircuit` (`SlabArx.sha256_sound`, the bank step's, ...) is a theorem about its
`SlabCall.encode` bytes, which `dsig_slab::slab_circuit` loads under the tag `arx`.
-/

namespace Dsig.Compiler.SlabCall

open Dsig.Compiler.SlabArx

set_option autoImplicit false

/-- A batched add-rotate-xor program as a declared coprocessor. -/
def arxCo (width : Nat) (prog : Arx.Prog width) : Coprocessor where
  tag := "arx"
  params := (Arx.encode prog).data.toList
  ins := prog.inputs
  outs := prog.outputs.length
  Rel := fun i o => o.map (·.setWidth width) = prog.eval (i.map (·.setWidth width))

def ofArxBlock (b : ArxBlock) : CallBlock :=
  ⟨arxCo b.width b.prog, b.instances.map fun x => Family.one x.1 x.2⟩

def ofSlabArx (c : SlabArxCircuit) : Circuit := ⟨c.base, c.arx.map ofArxBlock⟩

theorem ofArxBlock_sat (b : ArxBlock) (w : Nat → BitVec 64) : (ofArxBlock b).Sat w ↔ b.Sat w := by
  unfold CallBlock.Sat ofArxBlock ArxBlock.Sat
  constructor
  · intro h x hx
    have := h (Family.one x.1 x.2) (List.mem_map.2 ⟨x, hx, rfl⟩) 0 (by simp [Family.one])
    rw [Family.one_inWords, Family.one_outWords] at this
    have e : ∀ l : List Nat, (l.map w).map (·.setWidth b.width) = l.map (low b.width w) := fun l => by
      simp [low, List.map_map, Function.comp_def]
    show x.2.map (low b.width w) = b.prog.eval (x.1.map (low b.width w))
    rw [← e, ← e]
    exact this
  · intro h f hf r hr
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hf
    have hr0 : r = 0 := by
      have : r < 1 := hr
      omega
    subst hr0
    rw [Family.one_inWords, Family.one_outWords]
    have e : ∀ l : List Nat, (l.map w).map (·.setWidth b.width) = l.map (low b.width w) := fun l => by
      simp [low, List.map_map, Function.comp_def]
    show (x.2.map w).map (·.setWidth b.width) = b.prog.eval ((x.1.map w).map (·.setWidth b.width))
    rw [e, e]
    exact h x hx

/-- **A slab circuit with arx blocks and its call form have the same satisfying witnesses.** -/
theorem ofSlabArx_sat (c : SlabArxCircuit) (pubIo : List (BitVec 64)) (w : Nat → BitVec 64) :
    (ofSlabArx c).Sat pubIo w ↔ c.Sat pubIo w := by
  unfold Circuit.Sat SlabArxCircuit.Sat ofSlabArx
  constructor
  · rintro ⟨hb, hc⟩
    exact ⟨hb, fun b hb' => (ofArxBlock_sat b w).1 (hc _ (List.mem_map.2 ⟨b, hb', rfl⟩))⟩
  · rintro ⟨hb, hc⟩
    refine ⟨hb, fun b hb' => ?_⟩
    obtain ⟨b0, hb0, rfl⟩ := List.mem_map.1 hb'
    exact (ofArxBlock_sat b0 w).2 (hc b0 hb0)

end Dsig.Compiler.SlabCall
