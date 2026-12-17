import PanZk.Solana.FoldJoin
import PanZk.Solana.FoldJoinBlocks
import PanZk.Solana.FoldStep
import PanZk.Solana.FoldStepBlocks
import PanZk.Zkvm.CycleBlocks

/-!
# `PanZk.Solana.FoldBlocksCycle` — the blocked fold programs, registered, perform the fold

`FoldJoinBlocks.joinBlocked` and `FoldStepBlocks.stepBlocked` are the fold's Join and Step
programs with their hash compressions as one uniform block each. A key registers such a program
as `Program::join_from_lean_slbc` / `Program::from_lean_slbc` reads it: its flat rows, one program
block per uniform block (`CycleWork.pblockOf`), and the ports `CycleWork.slbcPorts` takes from its
public words; `CycleWork.join_sound_blocks` and `step_sound_blocks` say the key then enforces the
relation of `CycleWork.withBlocks`.

* `joinBlocked_jact`: every application of that relation for the blocked Join performs
  `Fold.JAct`, as `FoldJoin.joinCircuit_jact` states for the program written out.
* `stepBlocked_acts`: every application for the blocked Step performs `Fold.Acts`, as
  `FoldStep.stepCircuit_acts` states.
-/

namespace PanZk.Solana.FoldJoin

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabCall
open PanZk.Solana.Fold (Word dec JAct)

set_option autoImplicit false

/-! ## The registered blocked program performs `Fold.JAct` -/

theorem ports_lt_shaBase : 3 * PanZk.Solana.Fold.stateWords ≤ shaBase :=
  Nat.le_trans (Nat.le_add_right (3 * PanZk.Solana.Fold.stateWords) 3995)
    (Nat.le_add_right _ PanZk.Solana.BankSlab.bankWords)

theorem place_of_lt {i : Nat} (h : i < shaBase) : place i = i := by
  simp [place, Nat.not_le.2 h]

/-- The blocked circuit's facts its registration needs: no multiply rows, lookups or calls, and
its public words are the Join program's ports in order. -/
theorem joinBlocked_shape {c : Circuit} (h : joinBlocked = some c) :
    c.base.mulRows = [] ∧ c.base.shoutReads = [] ∧ c.calls = [] ∧
      (∀ b ∈ c.base.blocks, b.templateShoutReads = []) ∧
      c.base.pubIoWords = List.range (3 * PanZk.Solana.Fold.stateWords) := by
  unfold joinBlocked formBlock at h
  split at h
  · cases h
    refine ⟨rfl, rfl, rfl, ?_, ?_⟩
    · intro b hb
      simp only [Circuit.rename, List.mem_cons, List.not_mem_nil, or_false] at hb
      subst hb
      rfl
    · simp only [Circuit.rename, joinSlab]
      exact (List.map_congr_left fun i hi =>
        place_of_lt (Nat.lt_of_lt_of_le (List.mem_range.1 hi) ports_lt_shaBase)).trans (List.map_id _)
  · cases h

/-- Public words `0, …, 3 n - 1` read as a Join's ports: two states in, none published, one
state out. -/
theorem slbcPorts_range (n : Nat) :
    PanZk.Zkvm.CycleWork.slbcPorts { (default : SlabCircuit) with pubIoWords := List.range (3 * n) } (2 * n) n =
      ⟨List.range (2 * n), (List.range n).map (· + 2 * n), [], []⟩ := by
  simp only [PanZk.Zkvm.CycleWork.slbcPorts, List.length_range, List.take_range]
  congr 1
  · rw [Nat.min_eq_left (by omega)]
  · apply List.ext_getElem (by simp; omega)
    intro i h1 h2
    simp only [List.getElem_drop, List.getElem_range, List.getElem_map]
    omega
  · rw [show 3 * n - 2 * n - n = 0 by omega, List.take_zero]

theorem range_ports :
    PanZk.Zkvm.CycleWork.slbcPorts { (default : SlabCircuit) with
      pubIoWords := List.range (3 * PanZk.Solana.Fold.stateWords) } (2 * PanZk.Solana.Fold.stateWords)
        PanZk.Solana.Fold.stateWords = joinPorts :=
  slbcPorts_range _

/-- **The blocked Join program, registered, performs `Fold.JAct`.** If a Join key registers the
blocked circuit as `Program::join_from_lean_slbc` reads it (its flat rows, one program block per
uniform block, ports `slbcPorts` from its public words), every application of the registered
relation (`CycleWork.join_sound_blocks` gives one) to a left state `l` of `stateWords` words and a
right state `r`, ending at `t`, concatenates two runs, closes a bank or chains two chains, as
`joinCircuit_jact` states for the program written out. Who discharges `h` and `hPs`: the emitter
and the loader, which register the blocks of the circuit `joinBlocked` returns. -/
theorem joinBlocked_jact {c : Circuit} (h : joinBlocked = some c) (Ps : List PanZk.Zkvm.CycleWork.PBlock)
    (hPs : ∀ b ∈ c.base.blocks, ∃ P ∈ Ps, ∃ k s0, PanZk.Zkvm.CycleWork.pblockOf k s0 b = some P)
    (hf : List Word → List Word) {l r x t : List Word}
    (hrel : PanZk.Zkvm.CycleLanes.Hashed.Relation hf
      (PanZk.Zkvm.CycleWork.withBlocks (PanZk.Zkvm.CycleWork.flatOf c.base) Ps)
      (PanZk.Zkvm.CycleWork.slbcPorts c.base (2 * PanZk.Solana.Fold.stateWords) PanZk.Solana.Fold.stateWords)
      [] (l ++ r) x t)
    (hl : l.length = PanZk.Solana.Fold.stateWords) :
    JAct (dec l) (dec r) (dec t) := by
  obtain ⟨hmul, hrd, hcalls, hblk, hpub⟩ := joinBlocked_shape h
  have hports : PanZk.Zkvm.CycleWork.slbcPorts c.base (2 * PanZk.Solana.Fold.stateWords)
      PanZk.Solana.Fold.stateWords = joinPorts := by
    rw [← range_ports]; simp only [PanZk.Zkvm.CycleWork.slbcPorts, hpub]
  rw [hports] at hrel
  obtain ⟨w, ⟨hsat, _, _⟩, hin, hpubw, hout⟩ := hrel
  have hrows := PanZk.Zkvm.CycleWork.slab_program_rows c.base Ps hPs w hsat
  have hc : c.Sat (c.base.pubIoWords.map w) w := by
    refine ⟨⟨by simp, fun k hk hkw => by simp, hrows, by simp [hmul], fun rd hrd' => ?_⟩, by simp [hcalls]⟩
    simp only [SlabCircuit.allShoutReads, List.mem_append, List.mem_flatMap, hrd] at hrd'
    rcases hrd' with ⟨b, hb, hr⟩ | hr
    · rw [Dsig.Compiler.SlabCall.unrollReads_nil b (hblk b hb)] at hr; cases hr
    · cases hr
  have hj := joinBlocked_rows h _ w hc
  have hfix : ∀ i, i < 3 * PanZk.Solana.Fold.stateWords → w (place i) = w i := fun i hi =>
    congrArg w (place_of_lt (Nat.lt_of_lt_of_le hi ports_lt_shaBase))
  refine joinCircuit_jact (x := x) ⟨fun i => w (place i), ⟨fun q hq => ?_, by simp [joinCircuit]⟩, by simp [joinPorts],
    ?_, ?_, ?_⟩ hl
  · obtain ⟨r0, hr0, rfl⟩ := List.mem_map.1 hq
    exact (PanZk.Zkvm.WordCompile.slabRowToWord_sat_iff r0 _).2 (hj r0 hr0)
  · rw [← hin]
    exact List.map_congr_left fun i hi => hfix i (by simp [joinPorts] at hi; omega)
  · simpa [joinPorts] using hpubw
  · rw [← hout]
    exact List.map_congr_left fun i hi => hfix i (by simp [joinPorts] at hi; omega)

end PanZk.Solana.FoldJoin

namespace PanZk.Solana.FoldStep

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabCall
open PanZk.Solana.Fold (Word dec Acts stateWords)

set_option autoImplicit false

theorem stepSlab_andOnly : stepSlab.AndOnly := ⟨rfl, rfl, rfl, fun _ hb => by cases hb⟩

/-- Public words of a Step: `s` state words in, then `s` state words out, as
    `Program::from_lean_slbc` reads them. -/
theorem slbcPorts_step (s : Nat) (f : Nat → Nat) :
    PanZk.Zkvm.CycleWork.slbcPorts { (default : SlabCircuit) with
      pubIoWords := (List.range s ++ (List.range s).map (· + s)).map f } s s =
      ⟨(List.range s).map f, ((List.range s).map (· + s)).map f, [], []⟩ := by
  simp only [PanZk.Zkvm.CycleWork.slbcPorts, List.map_append, List.length_append, List.length_map,
    List.length_range]
  congr 1
  · rw [List.take_left' (by simp)]
  · rw [show s + s - s = s by omega, List.drop_left' (by simp)]
  · rw [show s + s - s - s = 0 by omega, List.take_zero]

/-- **The blocked Step program, registered, performs `Fold.Acts`.** If a Step key registers the
blocked circuit as `Program::from_lean_slbc` reads it (its flat rows, one program block per
uniform block, ports `slbcPorts` from its public words), every application of the registered
relation (`CycleWork.step_sound_blocks` gives one per lane) from a state `s` to a state `t`
performs a sequence of the fold's actions, as `stepCircuit_acts` states for the program written
out. Who discharges `h` and `hPs`: the emitter and the loader, which register the blocks of the
circuit `stepBlocked` returns. -/
theorem stepBlocked_acts {c : Circuit} (h : stepBlocked = some c) (Ps : List PanZk.Zkvm.CycleWork.PBlock)
    (hPs : ∀ b ∈ c.base.blocks, ∃ P ∈ Ps, ∃ k s0, PanZk.Zkvm.CycleWork.pblockOf k s0 b = some P)
    (hf : List Word → List Word) {s x t : List Word}
    (hrel : PanZk.Zkvm.CycleLanes.Hashed.Relation hf
      (PanZk.Zkvm.CycleWork.withBlocks (PanZk.Zkvm.CycleWork.flatOf c.base) Ps)
      (PanZk.Zkvm.CycleWork.slbcPorts c.base stateWords stateWords) [] s x t) :
    Acts (dec s) (dec t) := by
  obtain ⟨hand, hpub⟩ := gather_andOnly h stepSlab_andOnly
  have hports : PanZk.Zkvm.CycleWork.slbcPorts c.base stateWords stateWords =
      ⟨(List.range stateWords).map stepLayout.place, ((List.range stateWords).map (· + outB)).map stepLayout.place,
        [], []⟩ := by
    rw [show outB = stateWords from rfl, ← slbcPorts_step stateWords stepLayout.place]
    simp only [PanZk.Zkvm.CycleWork.slbcPorts, hpub, stepSlab, outB]
  rw [hports] at hrel
  obtain ⟨w, ⟨hsat, _, _⟩, hin, _, hout⟩ := hrel
  have hrows := PanZk.Zkvm.CycleWork.slab_program_rows c.base Ps hPs w hsat
  have hj := stepBlocked_sound h _ w (hand.sat w hrows)
  refine stepCircuit_acts (x := []) ⟨fun i => w (stepLayout.place i), ⟨fun q hq => ?_, by simp [stepCircuit]⟩,
    by simp [stepPorts], ?_, by simp [stepPorts], ?_⟩
  · obtain ⟨r0, hr0, rfl⟩ := List.mem_map.1 hq
    exact (PanZk.Zkvm.WordCompile.slabRowToWord_sat_iff r0 _).2 (hj.1.2.2.1 r0 (List.mem_append_right _ hr0))
  · rw [← hin]; simp [stepPorts, List.map_map, Function.comp_def]
  · rw [← hout]; simp [stepPorts, List.map_map, Function.comp_def]

end PanZk.Solana.FoldStep

#assert_std_axioms PanZk.Solana.FoldJoin.joinBlocked_jact PanZk.Solana.FoldStep.stepBlocked_acts
