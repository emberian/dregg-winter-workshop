-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Piop.MemSpan

/-!
# `Dsig.Piop.MemBatch` — a span's accesses as one structured batch of the memory table

A copy or a set writes `n` cells at one time `t`. In offline memory checking each written cell
consumes its old token `(key, old, src)` and emits `(key, new, t)`; nothing more. For a span both
sides are structured: the keys are a function of the index (`base + 8 i`), the time is one word,
the new words are a committed run, and the old tokens are another run's words at one earlier
time when the cells' last writer was one span (or zero at time `0` when they are fresh). A batch
is those `n` accesses (`Batch.accesses`). A circuit proves them without committing a tuple per
cell (batch ports: fields of a port may be a public function of the row, a broadcast word, or a
run word), so the batch costs one channel leaf per cell side and one order check per batch. The
Rust memory construction is port Twist (`MemTwist`, `dsig_slab::twist::TwistPortCo`).

Nothing new is needed for soundness: a batch's accesses are ordinary `MemCheck` accesses, so
`MemCheck.valid_of_checks` holds of the scalar accesses and the batches together
(`valid_of_batch_checks`), with one order check per batch when its source time is uniform
(`ordered_batches`). Two cells of one batch with equal keys cannot pass (`MemCheck.key_sound`
gives strictly increasing times per key), so no distinctness hypothesis on a batch's keys.

* **Fresh cells** (`balanced_fresh`): a batch whose cells are fresh reads the value `z` (zero)
  written at time `0`. The table would supply those cells' initial tokens and the batch would
  consume exactly them; the circuit omits both, and the balance of what remains is the balance of
  the memory whose initial entries include the batch's cells at `z`. Who discharges the distinct
  initial keys `valid_of_checks` then asks: the layout, by disjoint key intervals.
* **Meaning** (`run_batch`): in program order a batch is `MemSpan.writeSpan` at one time: the
  memory after is the words written in index order, each cell having held its old word.
  A copy is a read batch then a write batch at a later time (`MemSpan.moveSpan`).
-/

namespace Dsig.Piop.MemBatch

open Dsig.Piop.MemCheck

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {K V : Type} [DecidableEq K] [DecidableEq V]

/-- A batch: `n` accesses at the time `time`; access `i` is of the key `key i`, reads `rd i`
written at time `src i`, and writes `wr i`. -/
structure Batch (K V : Type) where
  n : Nat
  key : Nat → K
  time : Nat
  src : Nat → Nat
  rd : Nat → V
  wr : Nat → V

/-- A batch's accesses, in index order. -/
def Batch.acc (b : Batch K V) : Nat → List (Access K V)
  | 0 => []
  | i + 1 => b.acc i ++ [⟨b.key i, b.time, b.src i, b.rd i, b.wr i⟩]

def Batch.accesses (b : Batch K V) : List (Access K V) := b.acc b.n

theorem Batch.mem_acc (b : Batch K V) : ∀ (n : Nat) (a : Access K V), a ∈ b.acc n →
    ∃ i < n, a = ⟨b.key i, b.time, b.src i, b.rd i, b.wr i⟩
  | 0, _, h => by simp [Batch.acc] at h
  | n + 1, a, h => by
    rw [Batch.acc, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨i, hi, rfl⟩ := b.mem_acc n a h
      exact ⟨i, by omega, rfl⟩
    · exact ⟨n, by omega, by simpa using h⟩

/-- **Order, one check per batch.** With every source time of a batch below its time (one
comparison when the batch's source time is uniform), the batches' accesses are ordered beside
the scalar accesses. -/
theorem ordered_batches {acc : List (Access K V)} {bs : List (Batch K V)} (hacc : Ordered acc)
    (hb : ∀ b ∈ bs, ∀ i < b.n, b.src i < b.time) : Ordered (acc ++ bs.flatMap Batch.accesses) := by
  intro a ha
  rcases List.mem_append.1 ha with ha | ha
  · exact hacc a ha
  · obtain ⟨b, hbm, hab⟩ := List.mem_flatMap.1 ha
    obtain ⟨i, hi, rfl⟩ := b.mem_acc b.n a hab
    exact hb b hbm i hi

/-- **Soundness with batches.** The balance of the scalar accesses and the batches' accesses,
and their order checks, make the whole trace consistent memory. -/
theorem valid_of_batch_checks {init : List (K × V)} {acc : List (Access K V)} {bs : List (Batch K V)}
    {fin : List (K × V × Nat)} (hinit : (init.map (·.1)).Nodup)
    (hbal : Balanced init (acc ++ bs.flatMap Batch.accesses) fin) (hacc : Ordered acc)
    (hb : ∀ b ∈ bs, ∀ i < b.n, b.src i < b.time) :
    Valid init (acc ++ bs.flatMap Batch.accesses) (finVals fin) ∧ ((finVals fin).map (·.1)).Nodup :=
  valid_of_checks hinit hbal (ordered_batches hacc hb)

/-! ## Fresh cells -/

/-- A batch of fresh cells: each reads `z` written at time `0`. -/
def Batch.Fresh (z : V) (b : Batch K V) : Prop := ∀ i < b.n, b.rd i = z ∧ b.src i = 0

/-- The initial entries of a fresh batch's cells. -/
def Batch.cells (z : V) (b : Batch K V) : Nat → List (K × V)
  | 0 => []
  | i + 1 => b.cells z i ++ [(b.key i, z)]

theorem Batch.rtok_cells (z : V) (b : Batch K V) : ∀ n, n ≤ b.n → b.Fresh z →
    (b.acc n).map (fun a => (a.key, a.rd, a.src)) = (b.cells z n).map (fun e => (e.1, e.2, 0))
  | 0, _, _ => rfl
  | n + 1, hn, hf => by
    rw [Batch.acc, Batch.cells, List.map_append, List.map_append, b.rtok_cells z n (by omega) hf]
    obtain ⟨h1, h2⟩ := hf n (by omega)
    simp [h1, h2]

theorem perm_swap_front {α : Type} (l₁ l₂ l₃ : List α) : List.Perm (l₁ ++ (l₂ ++ l₃)) (l₂ ++ (l₁ ++ l₃)) := by
  rw [← List.append_assoc, ← List.append_assoc]
  exact List.perm_append_comm.append_right l₃

/-- **Fresh cells cost nothing on the read side.** The circuit emits no initial tokens for the
fresh batches' cells and receives none of their reads. Its balance is the balance of the memory
whose initial entries are `init` followed by the fresh cells at `z`, with every batch's accesses. -/
theorem balanced_fresh (z : V) {init : List (K × V)} {acc : List (Access K V)} {bs fs : List (Batch K V)}
    {fin : List (K × V × Nat)} (hf : ∀ b ∈ fs, b.Fresh z)
    (h : List.Perm (init.map (fun e => (e.1, e.2, 0)) ++
        (acc ++ bs.flatMap Batch.accesses ++ fs.flatMap Batch.accesses).map (fun a => (a.key, a.wr, a.time)))
      ((acc ++ bs.flatMap Batch.accesses).map (fun a => (a.key, a.rd, a.src)) ++ fin)) :
    Balanced (init ++ fs.flatMap fun b => b.cells z b.n) (acc ++ bs.flatMap Batch.accesses ++ fs.flatMap Batch.accesses) fin := by
  have hz : ∀ fs : List (Batch K V), (∀ b ∈ fs, b.Fresh z) →
      (fs.flatMap Batch.accesses).map (fun a => (a.key, a.rd, a.src)) =
        (fs.flatMap fun b => b.cells z b.n).map (fun e => (e.1, e.2, 0)) := by
    intro fs hf
    induction fs with
    | nil => rfl
    | cons b fs ih =>
      rw [List.flatMap_cons, List.flatMap_cons, List.map_append, List.map_append,
        ih fun c hc => hf c (List.mem_cons_of_mem _ hc)]
      exact congrArg (· ++ _) (b.rtok_cells z b.n (Nat.le_refl _) (hf b (List.mem_cons_self ..)))
  unfold Balanced
  rw [List.map_append (f := fun e : K × V => (e.1, e.2, (0 : Nat))),
    List.map_append (f := fun a : Access K V => (a.key, a.rd, a.src)) (l₁ := acc ++ bs.flatMap Batch.accesses),
    hz fs hf, List.append_assoc]
  refine (perm_swap_front _ _ _).trans ((h.append_left _).trans ?_)
  rw [List.append_assoc]
  exact perm_swap_front _ _ _

/-! ## Meaning -/

/-- **A batch in program order is a write span at one time**: the memory after is the words
written in index order, and each cell held its old word. -/
theorem run_batch (b : Batch K V) : ∀ (n : Nat) (m m' : K → Option V),
    Run m (b.acc n) m' ↔ m' = writeLoop m b.key b.wr n ∧ ∀ j < n, writeLoop m b.key b.wr j (b.key j) = some (b.rd j)
  | 0, m, m' => by simp [Batch.acc, writeLoop, Run]
  | n + 1, m, m' => by
    rw [Batch.acc, run_append]
    simp only [run_single, run_batch b n]
    constructor
    · rintro ⟨m1, ⟨rfl, h⟩, hr, rfl⟩
      refine ⟨rfl, fun j hj => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact h j hj
      · exact hr
    · rintro ⟨rfl, h⟩
      exact ⟨_, ⟨rfl, fun j hj => h j (by omega)⟩, h n (by omega), rfl⟩

/-- A batch's accesses share one time, so they are listed in time order. -/
theorem batch_sorted (b : Batch K V) (n : Nat) : (b.acc n).Pairwise fun a c => a.time ≤ c.time := by
  have ht : ∀ a ∈ b.acc n, a.time = b.time := fun a ha => by
    obtain ⟨i, _, rfl⟩ := b.mem_acc n a ha; rfl
  exact List.pairwise_of_forall_mem_list fun a ha c hc => by simp [ht a ha, ht c hc]

end Dsig.Piop.MemBatch
