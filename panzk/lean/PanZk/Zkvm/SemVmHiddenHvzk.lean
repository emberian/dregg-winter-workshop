-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Crypto.HiddenRunView
import Dsig.Tactics.StdAxioms

/-! # `PanZk.Zkvm.SemVmHiddenHvzk` — the views of a hiding `sem_vm` proof are simulated without the witness

`SemVm::prove_zk_with_shape` runs every coprocessor of a trace through `ZkSlabProver::run_hidden`
(regions, fields, multipliers, the arena, hash and exec links, the adjacent link, permutations, the
aligned link, wiring, channels, then the Twist lanes), and `verify_zk_inner` replays them in the
same order through `ZkSlabVerifier::run_hidden`. Each run is `Dsig.Crypto.HiddenRun`'s hiding run
of that coprocessor's `verify_in`, padded by its own block of the mask bank.

The blocks are laid out by `ZkSlabVerifier::new_with_backend`: coprocessor `i` has
`HiddenShape { sends, products }`, its `mask_shape()` is one mask of degree `max(slots, 1) - 1`,
and `MaskLayout::at(slot, [d])` gives it the slots `slot … slot + d` and moves the cursor to
`slot + d + 1`; the claim batch's mask comes after the last coprocessor's (`batch_layout`).
`run_hidden` refuses a coprocessor whose shape is not the one the bank was laid out for.

* `Shape`, `Shape.width`, `blocks`, `next`: that layout. `blocks_inside`: every block lies below
  `next`, the start of the batch mask. `apart_of_blocks`: runs on these blocks lie one after the
  other (`Dsig.Crypto.HiddenRun.Apart`), whatever the coprocessors and their shapes.
* `views_swap_count`: any test of the views of all the coprocessor runs of a proof accepts as many
  uniform banks for one witness as for another, at fixed coins.
* `views_simulated_of_shapes`: the same against the simulator `simView`, which reads every block
  of a uniform bank and is given the shapes alone.
* `tooth_one_cursor`: without the cursor's move two runs share a slot, and one view then has two
  banks for one witness and none for another (`tooth_shared_slot`).

What these views leave out is the opening: one linear query on the bank and the claim batch
(`Dsig.Crypto.OpeningMask`, `Dsig.Crypto.BankFold`).
-/

namespace PanZk.Zkvm.HiddenHvzk

set_option autoImplicit false

open Dsig.Piop Dsig.Piop.Twist Dsig.Crypto.HiddenRun CommRingOps LawfulCommRing

/-! ## 1. The layout of the bank -/

/-- `dsig_slab::hidden::HiddenShape`. -/
structure Shape where
  sends : Nat
  products : Nat

/-- `HiddenShape::slots`. -/
def Shape.slots (h : Shape) : Nat := h.sends + 3 * h.products

/-- The slots `MaskLayout::at` gives a coprocessor: one mask of degree `max(slots, 1) - 1`. -/
def Shape.width (h : Shape) : Nat := (max h.slots 1 - 1) + 1

/-- The block of a coprocessor run at slot `s`. -/
def Shape.block (h : Shape) (s : Nat) : Block := ⟨s, h.sends, h.products⟩

/-- `bank_layouts`: the coprocessors' blocks from slot `s` on, in run order. -/
def blocks : Nat → List Shape → List Block
  | _, [] => []
  | s, h :: hs => h.block s :: blocks (s + h.width) hs

/-- The cursor after the last coprocessor: where the claim batch's mask begins. -/
def next : Nat → List Shape → Nat
  | s, [] => s
  | s, h :: hs => next (s + h.width) hs

theorem slots_le_width (h : Shape) : h.slots ≤ h.width := by
  unfold Shape.width; omega

theorem block_slots (h : Shape) (s : Nat) : (h.block s).slots = h.slots := rfl

theorem le_next : ∀ (s : Nat) (hs : List Shape), s ≤ next s hs
  | _, [] => Nat.le_refl _
  | s, h :: hs => Nat.le_trans (Nat.le_add_right s h.width) (le_next (s + h.width) hs)

theorem base_le : ∀ (s : Nat) (hs : List Shape), ∀ b ∈ blocks s hs, s ≤ b.base
  | _, [], _, hb => by simp [blocks] at hb
  | s, h :: hs, b, hb => by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact Nat.le_refl _
    · exact Nat.le_trans (Nat.le_add_right s h.width) (base_le (s + h.width) hs b hb)

/-- **Every block lies below the batch mask.** -/
theorem blocks_inside : ∀ (s : Nat) (hs : List Shape), ∀ b ∈ blocks s hs, b.base + b.slots ≤ next s hs
  | _, [], _, hb => by simp [blocks] at hb
  | s, h :: hs, b, hb => by
    rcases List.mem_cons.mp hb with rfl | hb
    · show s + h.slots ≤ next (s + h.width) hs
      exact Nat.le_trans (Nat.add_le_add_left (slots_le_width h) s) (le_next _ hs)
    · exact blocks_inside (s + h.width) hs b hb

/-- **Runs on these blocks lie one after the other.** -/
theorem apart_of_blocks {R : Type} : ∀ (s : Nat) (hs : List Shape) (rs : List (Run R)),
    rs.map Run.b = blocks s hs → Apart rs
  | _, [], [], _ => trivial
  | _, [], _ :: _, h => by simp [blocks] at h
  | _, _ :: _, [], h => by simp [blocks] at h
  | s, h :: hs, r :: rs, hb => by
    simp only [List.map_cons, blocks, List.cons.injEq] at hb
    refine ⟨fun q hq => ?_, apart_of_blocks (s + h.width) hs rs hb.2⟩
    have hq' : q.b ∈ blocks (s + h.width) hs := hb.2 ▸ List.mem_map_of_mem hq
    have := base_le (s + h.width) hs q.b hq'
    rw [hb.1]
    show s + h.slots ≤ q.b.base
    exact Nat.le_trans (Nat.add_le_add_left (slots_le_width h) s) this

/-! ## 2. The views of every run of a proof -/

section Views

variable {R : Type} [LawfulCommRing R]

/-- **Two witnesses show the same views.** The coprocessor runs of a hiding proof at fixed coins,
on the blocks of their shapes from slot `s` on: over uniform banks of `N` slots, `N` at least the
batch mask's start, a test of the views accepts as many banks for the second witness as for the
first. -/
theorem views_swap_count (h2 : Char2 R) (S : List R) (hS : S.Nodup) (hall : ∀ x, x ∈ S)
    (s : Nat) (hs : List Shape) (N : Nat) (hN : next s hs ≤ N)
    (rs : List (Run R)) (hb : rs.map Run.b = blocks s hs) (D : List (View R) → Bool) :
    ((tuples S N).filter fun l => D (views rs (bankOf l))).length
      = ((tuples S N).filter fun l => D (views (rs.map Run.swap) (bankOf l))).length :=
  views_count h2 S hS hall N rs (apart_of_blocks s hs rs hb) (fun r hr => by
    have hr' : r.b ∈ blocks s hs := hb ▸ List.mem_map_of_mem hr
    exact Nat.le_trans (blocks_inside s hs r.b hr') hN) D

/-- **The simulator of a hiding `sem_vm` proof's runs.** Given the shapes alone it reads the blocks
off a uniform bank; any test of the views accepts as many of its banks as of the honest prover's,
whatever the witness and the coins. -/
theorem views_simulated_of_shapes (h2 : Char2 R) (S : List R) (hS : S.Nodup) (hall : ∀ x, x ∈ S)
    (s : Nat) (hs : List Shape) (N : Nat) (hN : next s hs ≤ N)
    (rs : List (Block × R × Clear R)) (hb : rs.map (·.1) = blocks s hs) (D : List (View R) → Bool) :
    ((tuples S N).filter fun l => D (rs.map fun r => view r.1 r.2.1 r.2.2 (bankOf l))).length
      = ((tuples S N).filter fun l => D ((blocks s hs).map fun b => simView b (bankOf l))).length := by
  have hap : Apart (rs.map fun r => (⟨r.1, r.2.1, r.2.2, Clear.zero⟩ : Run R)) :=
    apart_of_blocks s hs _ (by rw [List.map_map]; exact hb)
  have h := views_simulated h2 S hS hall N rs hap (fun r hr => by
    have hr' : r.1 ∈ blocks s hs := hb ▸ List.mem_map_of_mem hr
    exact Nat.le_trans (blocks_inside s hs r.1 hr') hN) D
  rw [h, ← hb]
  simp only [List.map_map, Function.comp_def]

end Views

/-! ## 3. The cursor's move is what keeps the runs apart -/

/-- Blocks laid out without moving the cursor: every coprocessor at slot `s`. -/
def stuck (s : Nat) (hs : List Shape) : List Block := hs.map fun h => h.block s

attribute [local instance] PointerLink.boolDomain

/-- **Without the cursor's move a view tells two witnesses apart.** Two coprocessors of one message
each. Laid out at one slot (`stuck`), the test "the two padded messages are equal" accepts every
bank of the witness that sends `(0, 0)` and none of the one that sends `(0, 1)`; laid out by
`blocks`, two of the four banks of each (`tooth_shared_slot`). -/
theorem tooth_one_cursor :
    (twoRuns 0 0 false false false true).map Run.b = stuck 0 [⟨1, 0⟩, ⟨1, 0⟩] ∧
    (twoRuns 0 1 false false false true).map Run.b = blocks 0 [⟨1, 0⟩, ⟨1, 0⟩] ∧
    ((tuples [false, true] 2).filter fun l =>
      sameSent (views (twoRuns 0 0 false false false true) (bankOf l))).length = 4 ∧
    ((tuples [false, true] 2).filter fun l =>
      sameSent (views ((twoRuns 0 0 false false false true).map Run.swap) (bankOf l))).length = 0 ∧
    ((tuples [false, true] 2).filter fun l =>
      sameSent (views (twoRuns 0 1 false false false true) (bankOf l))).length = 2 ∧
    ((tuples [false, true] 2).filter fun l =>
      sameSent (views ((twoRuns 0 1 false false false true).map Run.swap) (bankOf l))).length = 2 :=
  ⟨rfl, rfl, tooth_shared_slot⟩

#assert_std_axioms blocks_inside apart_of_blocks views_swap_count views_simulated_of_shapes tooth_one_cursor

end PanZk.Zkvm.HiddenHvzk
