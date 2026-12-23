-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Compiler.LoopSupercompile
import PanZk.ZkLean.ParetoRatchetFloor
import PanZk.Zkvm.SemVmRefine

/-!
# PanZk.ZkLean.ParetoRatchet — replacing a program by a cheaper one that does the same

A `Machine` is a kind of program: what a run shows of itself, and three numbers, each a function of the program that runs. A `Ratchet`
from one program to another says that they show the same runs, that the new one costs strictly less, and that it takes no more steps
and no more memory accesses. `ratchet_chain` is about any number of them: whatever is asked of the runs of the first program holds of
the last, each exit it had is still there, and the costs have fallen by at least the number of upgrades.

What a run *shows* leaves out how it was reached: a circuit's private words, a region's fuel. Otherwise only a program could be the
same as itself.

* `vault`: the circuits of `VaultFloor`, where `ParetoRatchetFloor.Ratchets` is a statement of the `.zolean` kernel (`ratchets_vault`).
  An admitted one is a verifier admitted for the treasury's identity (`AgileVerifier.vault_admits_agile`).
* `slab`: word circuits. A run is public words for which there is a witness. `driven_ratchet`: the circuit
  `Dsig.Compiler.WRegion.Loop.compileBest` finds is a ratchet from the one without driving whenever it has fewer rows.
* `sem`: regions of the VM (`SemSrc`). A run is a heap, a sponge, inputs and the word returned, for some fuel that suffices. Steps are
  the fuel the region charges, and the rows are those of `SemReg.compile`, the circuit whose assignments `compile_refines`
  reads as runs of the same source. `reread_ratchet` drops the second of two reads of a cell.
-/

namespace PanZk.ZkLean.ParetoRatchet

set_option autoImplicit false

structure Machine (P In Out : Type) where
  /-- The program run on the input shows the output. -/
  shows : P → In → Out → Prop
  steps : P → Nat
  accesses : P → Nat
  cost : P → Nat

section
variable {P In Out : Type} (M : Machine P In Out)

structure Ratchet (old new : P) : Prop where
  same : ∀ i o, M.shows new i o ↔ M.shows old i o
  cost_lt : M.cost new < M.cost old
  steps_le : M.steps new ≤ M.steps old
  accesses_le : M.accesses new ≤ M.accesses old

inductive Chain : Nat → P → P → Prop where
  | refl (p : P) : Chain 0 p p
  | step {n : Nat} {a b c : P} : Chain n a b → Ratchet M b c → Chain (n + 1) a c

variable {M}

/-- **After `n` ratchets**: the same runs, so every floor under the runs of the first program is under those of the last, and every
run the first one had, a way out among them, the last one has; `n` less in cost at least, and no more steps or accesses. -/
theorem ratchet_chain {n : Nat} {p₀ pₙ : P} (c : Chain M n p₀ pₙ) (Floor : In → Out → Prop) (floor : ∀ i o, M.shows p₀ i o → Floor i o) :
    (∀ i o, M.shows pₙ i o → Floor i o) ∧ (∀ i o, M.shows p₀ i o → M.shows pₙ i o) ∧
      M.cost pₙ + n ≤ M.cost p₀ ∧ M.steps pₙ ≤ M.steps p₀ ∧ M.accesses pₙ ≤ M.accesses p₀ := by
  suffices (∀ i o, M.shows pₙ i o ↔ M.shows p₀ i o) ∧ M.cost pₙ + n ≤ M.cost p₀ ∧ M.steps pₙ ≤ M.steps p₀ ∧ M.accesses pₙ ≤ M.accesses p₀ from
    ⟨fun i o h => floor i o ((this.1 i o).1 h), fun i o h => (this.1 i o).2 h, this.2⟩
  clear floor
  induction c with
  | refl => exact ⟨fun _ _ => Iff.rfl, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
  | step _ r ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    have := r.cost_lt; have := r.steps_le; have := r.accesses_le
    exact ⟨fun i o => (r.same i o).trans (h1 i o), by omega, by omega, by omega⟩

theorem Ratchet.not_back {a b : P} (h : Ratchet M a b) : ¬ Ratchet M b a := fun g => Nat.lt_asymm h.cost_lt g.cost_lt

/-- A program that lost a run is no ratchet, whatever it costs. -/
theorem not_ratchet_of_lost {a b : P} {i : In} {o : Out} (h : M.shows a i o) (hn : ¬ M.shows b i o) : ¬ Ratchet M a b :=
  fun r => hn ((r.same i o).2 h)
end

/-! ## Circuits of a treasury -/

section Vault
open VkRefinement ParetoRatchetFloor

noncomputable def vault : Machine CircuitDesc Nat Nat where
  shows := Accepts
  steps := steps
  accesses := reads
  cost := cost

/-- The kernel statement is this relation. -/
theorem ratchets_vault {old new : CircuitDesc} : Ratchets (.mk old new) ↔ Ratchet vault old new :=
  ratchets_iff.trans ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨fun i o => (h1 i o).symm, h2, h3, h4⟩, fun h => ⟨fun i o => (h.same i o).symm, h.2, h.3, h.4⟩⟩
end Vault

/-! ## Word circuits -/

section Slab
open Dsig.Compiler Dsig.Compiler.SlabCircuit Dsig.Compiler.WRegion

/-- Every row is a step, table reads are the accesses, and the cost is all rows, those of blocks included. -/
def slab : Machine SlabCircuit Unit (List (BitVec 64)) where
  shows c _ pub := ∃ w, c.Sat pub w
  steps c := c.allAndRows.length + c.mulRows.length + c.allShoutReads.length
  accesses c := c.allShoutReads.length
  cost c := c.allAndRows.length + c.mulRows.length + c.allShoutReads.length

theorem compileOpt_blocks {T : List (List Word64)} {pubIn : List Nat} {r : WRegion} {c : SlabCircuit}
    (h : Slab.compileOpt T pubIn r = some c) : c.blocks = [] := by
  unfold Slab.compileOpt Slab.compile at h
  simp only at h
  split at h
  · obtain ⟨o, _, rfl⟩ := Option.map_eq_some_iff.mp h
    rfl
  · cases h

theorem compileBest_blocks {limit : Nat} {T : List (List Word64)} {pubIn : List Nat} {r : WRegion} {c : SlabCircuit}
    (h : Loop.compileBest limit T pubIn r = some c) : c.blocks = [] := by
  unfold Loop.compileBest at h
  split at h
  · exact compileOpt_blocks h
  · rename_i a ha
    split at h
    · cases h; exact compileOpt_blocks ha
    · rename_i b hb
      split at h
      · cases h; exact compileOpt_blocks hb
      · cases h; exact compileOpt_blocks ha

/-- **Driving a loop ratchets**: the circuit it leads to, when it has fewer rows, may replace the one without it. -/
theorem driven_ratchet {limit : Nat} {T : List (List Word64)} {pubIn : List Nat} {r : WRegion} {a c : SlabCircuit}
    (ha : Slab.compileOpt T pubIn r = some a) (hc : Loop.compileBest limit T pubIn r = some c)
    (hlt : slab.cost c < slab.cost a) : Ratchet slab a c := by
  obtain ⟨h1, h2, h3⟩ := Loop.compileBest_rows_le ha hc
  refine ⟨fun _ pub => (Loop.compileBest_sat_iff hc pub).trans (Slab.compileOpt_sat_iff ha pub).symm, hlt, ?_, ?_⟩ <;>
    simp only [slab, SlabCircuit.allAndRows, SlabCircuit.allShoutReads, compileOpt_blocks ha, compileBest_blocks hc, List.flatMap_nil,
      List.nil_append] <;> omega
end Slab

/-! ## Regions of the VM -/

section Sem
open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRegionsEmit.SemReg PanZk.Zkvm.SemVmRefine

/-- What a region is run on, the fuel aside. -/
structure SemIn where
  heap : BitVec 64 → BitVec 64 × BitVec 64
  sponge : List (BitVec 64) → Prop
  arg0 : BitVec 64
  arg1 : BitVec 64
  carry : List (BitVec 64)

/-- A call or static read as a run shows it: who was asked what and answered what, without fuel. -/
def shown (r : SRec) : BitVec 64 × BitVec 64 × BitVec 64 × List (BitVec 64) × BitVec 64 × BitVec 64 :=
  (r.region, r.arg0, r.arg1, r.carry, r.ret, r.status)

/-- The memory an operation touches, in cells. -/
def touches : SOp → Nat
  | .consRead .. => 1
  | .consAlloc .. => 1
  | .hashRead .. => 2
  | .hashAlloc .. => 2
  | .twistRd .. => 1
  | .twistWr .. => 1
  | _ => 0

def sem : Machine SemSrc SemIn (BitVec 64 × List (BitVec 64 × BitVec 64 × BitVec 64 × List (BitVec 64) × BitVec 64 × BitVec 64)) where
  shows src i o := i.carry.length = src.ncarry ∧ ∃ fuel rs, let out := evalSrc src i.arg0 i.arg1 fuel i.carry rs
    out.status = 0#64 ∧ out.ret = o.1 ∧ (out.log.filterMap callRec).map shown = o.2 ∧ ∀ q ∈ out.log, ReplyOk i.heap i.sponge q
  steps src := src.cost
  accesses src := (src.ops.map touches).sum
  cost src := (compile src).circuit.andRows.length + (compile src).circuit.mulRows.length

/-- The two halves of the cell at `arg0`, added, reading it for each. -/
def reread : SemSrc :=
  { regionId := 0, name := "reread", cost := 4, ops := [.const 1#64, .consRead 2 0, .consRead 2 0, .add 3 6], ret := 7, slotBase := 0 }

/-- Reading it once. -/
def readOnce : SemSrc :=
  { regionId := 0, name := "read_once", cost := 3, ops := [.const 1#64, .consRead 2 0, .add 3 4], ret := 5, slotBase := 0 }

theorem reread_shows (i : SemIn) (o) : sem.shows reread i o ↔ i.carry = [] ∧ o = ((i.heap i.arg0).1 + (i.heap i.arg0).2, []) := by
  constructor
  · rintro ⟨hl, fuel, rs, h1, h2, h3, h4⟩
    have hc : i.carry = [] := List.eq_nil_of_length_eq_zero hl
    clear hl
    by_cases hf : fuel.toNat < 4
    · simp [evalSrc, einit, reread, hf, hc, estepX, estep, readOp, ESt.runs, ESt.push, ESt.pushAll, ESt.v] at h1
    · simp [evalSrc, einit, reread, hf, hc, estepX, estep, readOp, ESt.runs, ESt.push, ESt.pushAll, ESt.v, ESt.ask, ESt.reply,
        ReplyOk] at h2 h3 h4
      obtain ⟨a, b⟩ := o
      simp_all
      rw [← h3]; rfl
  · rintro ⟨hc, rfl⟩
    exact ⟨by rw [hc]; rfl, 4#64, [[(i.heap i.arg0).1, (i.heap i.arg0).2], [(i.heap i.arg0).1, (i.heap i.arg0).2]], by
      simp [evalSrc, einit, reread, hc, estepX, estep, readOp, ESt.runs, ESt.push, ESt.pushAll, ESt.v, ESt.ask, ESt.reply, callRec, ReplyOk]⟩

theorem readOnce_shows (i : SemIn) (o) : sem.shows readOnce i o ↔ i.carry = [] ∧ o = ((i.heap i.arg0).1 + (i.heap i.arg0).2, []) := by
  constructor
  · rintro ⟨hl, fuel, rs, h1, h2, h3, h4⟩
    have hc : i.carry = [] := List.eq_nil_of_length_eq_zero hl
    clear hl
    by_cases hf : fuel.toNat < 3
    · simp [evalSrc, einit, readOnce, hf, hc, estepX, estep, readOp, ESt.runs, ESt.push, ESt.pushAll, ESt.v] at h1
    · simp [evalSrc, einit, readOnce, hf, hc, estepX, estep, readOp, ESt.runs, ESt.push, ESt.pushAll, ESt.v, ESt.ask, ESt.reply,
        ReplyOk] at h2 h3 h4
      obtain ⟨a, b⟩ := o
      simp_all
      rw [← h3]; rfl
  · rintro ⟨hc, rfl⟩
    exact ⟨by rw [hc]; rfl, 3#64, [[(i.heap i.arg0).1, (i.heap i.arg0).2]], by
      simp [evalSrc, einit, readOnce, hc, estepX, estep, readOp, ESt.runs, ESt.push, ESt.pushAll, ESt.v, ESt.ask, ESt.reply, callRec, ReplyOk]⟩

/-- **One read for two**: the same runs, on less fuel, half the reads and fewer rows. -/
theorem reread_ratchet : Ratchet sem reread readOnce where
  same i o := (readOnce_shows i o).trans (reread_shows i o).symm
  cost_lt := by decide +kernel
  steps_le := by decide
  accesses_le := by decide

end Sem

#assert_std_axioms ratchet_chain Ratchet.not_back not_ratchet_of_lost ratchets_vault driven_ratchet reread_ratchet

end PanZk.ZkLean.ParetoRatchet
