import Dsig.Horn.LinearSound
import Dsig.Horn.HeapExamples

/-! # The heap machine through the `linear` descriptor

`heapDescriptor_sound` composes `linearDescriptor_sound` with `heap_sound`: a satisfying
assignment of the linear descriptor of `heapProg`, whose public EDB rows are program text of
`prog` and whose public initial and final rows are the encodings of `s` and `t` (in any order), is
a memory-safe machine run of `prog` from `s` to `t`. The verifier's side of the statement is
building those three tables, which `dsig_certs::linear` does from `(prog, s, t)`.

`cycleCircuit` is the circuit-level counterpart of `balance_without_births_admits_cycle`: the
Rust test proves the cycle `a ⊸ b`, `b ⊸ a c` from nothing to `c` against
`noBirths (compileLinearDescriptor cycleCircuit)` (the same descriptor without its `born{k}`
bounds), which accepts, and against the real descriptor, which rejects.
-/
namespace Dsig.Horn.Heap

open Dsig.Ir Dsig.Datalog.Positive Dsig.Horn.Linear

set_option autoImplicit false

/-- The heap program at fixture size: 8 steps, 8 initial/final facts, 8 instructions. -/
def heapCircuit : LinearCircuit :=
  { prog := heapProg, vars := 7, persSlots := 1, consSlots := 4, prodSlots := 4,
    logSteps := 3, logIo := 3, logEdb := 3, logRange := 3 }

theorem heapCircuit_wf : heapCircuit.wf = true := by decide

/-- **The heap machine, proved through the linear descriptor.** -/
theorem heapDescriptor_sound (c : LinearCircuit) (hc : c.prog = heapProg) (hwf : c.wf = true)
    {pub w : Dsig.Ir.TableAssignment} (h : Sat (compileLinearDescriptor c) pub w)
    {prog : List Instr} {s t : Mach}
    (hedb : ∀ f ∈ edbFacts c pub, f ∈ progEdb prog)
    (hi : (initFacts c pub).Perm (enc s)) (hf : (finalFacts c pub).Perm (enc t)) :
    MStar prog s t := by
  obtain ⟨cp, _, _, _, _, _, _, _, _⟩ := c
  dsimp only at hc
  subst hc
  obtain ⟨hfire, hrun⟩ := linearDescriptor_sound _ hwf h
  obtain ⟨t', hstar, ht'⟩ := heap_run (prog := prog) ((hrun.perm_left hi.symm).perm_right hf)
    (fun e he => by
      obtain ⟨f, hf', rfl⟩ := List.mem_map.1 he
      obtain ⟨r, hr, env, hpers, hev⟩ := (hfire f hf').2
      exact ⟨r, hr, env, fun a ha => hedb _ (hpers a ha), hev⟩)
    (List.Perm.refl _)
  rw [enc_perm_eq ht']
  exact hstar

/-! ## The cycle -/

def cycleProg : LProgram :=
  ⟨1, [⟨[], [⟨1, []⟩], [⟨2, []⟩]⟩, ⟨[], [⟨2, []⟩], [⟨1, []⟩, ⟨3, []⟩]⟩]⟩

def cycleCircuit : LinearCircuit :=
  { prog := cycleProg, vars := 0, persSlots := 0, consSlots := 1, prodSlots := 2,
    logSteps := 1, logIo := 1, logEdb := 1, logRange := 1 }

theorem cycleCircuit_wf : cycleCircuit.wf = true := by decide

/-- The descriptor with its birth bounds removed: balance only. -/
def noBirths (d : CanonicalDescriptor) : CanonicalDescriptor := { d with beforeBounds := [] }

end Dsig.Horn.Heap
