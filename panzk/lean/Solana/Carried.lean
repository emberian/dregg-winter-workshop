-- SPDX-License-Identifier: AGPL-3.0-or-later
import Solana.Root

/-!
# Old sides read from a table carried from bank to bank

A bank step need not hash an account's old image. Its record (`Root.Root`: address, length,
BLAKE3 root output) and lattice coordinates can come from a table the previous step left. The
previous step's after records were bound by its own openings, and their coordinates were computed
from their outputs. `Root.Shape` asks only that every record a step removes or adds be bound by
*some* opening (`∃ t, Bound x t`), not by one the step holds. A record read from such a table
therefore gives the step's `Root.Step` exactly as a hashed one does. A stale record (an older
image of the address) needs no separate treatment: `Root.chain_binds` already ends it in a SHA-256
collision or a lattice relation between root records.

* `Good T`: every record of the table is bound by an opening, and its coordinates are the lattice
  hash of its output (`Root.L`).
* `good_step`: a table whose records are each a record of a good input table or one of the step's
  own after records is good. The carried table is kept good bank to bank by induction
  (`good_carry`), from the empty table.
* `shape_of_reads`: a step's records are a `Root.Shape` when keys increase on each side, no record
  is both removed and added, and every record is bound by an opening of the step or is the root of
  a record read from a good table; `read_L`: the coordinates the step subtracts for a read record
  are `Root.L` of its root.

Who discharges what, for the emitted bank step (`PanZk.Solana.BankOpen.stepCircuit` with read
sides):
* that a step's after records are `Good`: the step's own soundness (`OpenStep.stepCircuit_after`:
  each new side's opening binds its record, and its root compressions write its coordinates);
* that each record of the step's output table is a record of its input table or one of its after
  records: the output table's windows checked equal to their source windows inside the proof
  (`dsig_slab::window::WindowCo`, `Dsig.Piop.SpanWindow`);
* that the step's input table is the previous step's output table: the join of two slot proofs,
  which holds both tables open and checks the two regions equal at one point drawn after both
  commitments (seat `slotfold`);
* that a read side's record is a record of the input table: the circuit's layout, where the read
  side's rows read that record's words in place (`OpenStep.read_mem`), and `OpenStep.stepCircuit_step`
  takes the input table's goodness as its hypothesis.
-/

namespace Solana.Carried

open Solana.Root
open SignedDifference (DeltaOn)

set_option autoImplicit false

/-- A record of a carried table: a root record and the lattice coordinates held for it. -/
structure Rec where
  root : Root
  lat : Fin 1024 → Fin 65536

/-- Every record is bound by an opening and holds the lattice hash of its output. -/
def Good (T : List Rec) : Prop := ∀ x ∈ T, (∃ t, Bound x.root t) ∧ x.lat = L x.root

theorem good_nil : Good [] := fun _ h => absurd h List.not_mem_nil

/-- **A carried table stays good.** An output table each of whose records is a record of a good
input table or one of the step's good after records is good. -/
theorem good_step {tin after tout : List Rec} (hin : Good tin) (ha : Good after)
    (h : ∀ x ∈ tout, x ∈ tin ∨ x ∈ after) : Good tout := by
  intro x hx
  rcases h x hx with i | a
  · exact hin x i
  · exact ha x a

/-- Tables in order: each step's output from its input and its after records. -/
inductive Carry : List Rec → List (List Rec) → List Rec → Prop
  | nil (t : List Rec) : Carry t [] t
  | snoc {t0 tin tout : List Rec} {as : List (List Rec)} {after : List Rec} :
      Carry t0 as tin → (∀ x ∈ tout, x ∈ tin ∨ x ∈ after) → Carry t0 (as ++ [after]) tout

/-- **Good by induction over banks.** From a good start (the empty table), a carried table is good
when every step's after records are good. -/
theorem good_carry {t0 t : List Rec} {as : List (List Rec)} (c : Carry t0 as t) (h0 : Good t0)
    (ha : ∀ a ∈ as, Good a) : Good t := by
  induction c with
  | nil => exact h0
  | @snoc tin tout as after _ sub ih =>
    exact good_step (ih fun a h => ha a (List.mem_append_left _ h))
      (ha after (List.mem_append_right _ (List.mem_singleton_self _))) sub

/-- A read record's coordinates are `Root.L` of its root. -/
theorem read_L {T : List Rec} (g : Good T) {x : Rec} (hx : x ∈ T) : L x.root = x.lat :=
  ((g x hx).2).symm

/-- **A step with read records has `Root.Shape`.** Keys strictly increasing on each side, no record
both removed and added, and each record bound by an opening of the step or the root of a record of
a good table. -/
theorem shape_of_reads {T : List Rec} (g : Good T) {d : DeltaOn Root}
    (pre : d.pre.Pairwise (fun a b => a.key < b.key)) (post : d.post.Pairwise (fun a b => a.key < b.key))
    (disj : ∀ x ∈ d.post, x ∉ d.pre)
    (bnd : ∀ x ∈ d.pre ++ d.post, (∃ t, Bound x t) ∨ ∃ r ∈ T, r.root = x) : Shape d := by
  refine ⟨pre, post, disj, fun x hx => ?_⟩
  rcases bnd x hx with b | ⟨r, hr, e⟩
  · exact b
  · rw [← e]; exact (g r hr).1

end Solana.Carried
