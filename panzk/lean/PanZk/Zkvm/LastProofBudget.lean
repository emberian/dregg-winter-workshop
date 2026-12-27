-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.LastProofHashing
import PanZk.Zkvm.TransparentOpeningTwRegShape

/-!
# A capacity test before compiling the verifier's arithmetic

LastProofSteps.Hashing.ok checks the location of the last block of
each sponge. Consequently the tree rows alone, and not just the
program rows, have to fit the plan. This bound is specific to the
canopy-path encoding and the current 26-row permutation.
-/

namespace PanZk.Zkvm.LastProofSteps

open PanZk.Zkvm.TransparentOpeningPlan (Shape)
open PanZk.Zkvm.TransparentOpeningNative
open PanZk.Zkvm.TransparentOpeningTwRegShape
open Dsig.BinField

set_option autoImplicit false

namespace Hashing

abbrev Sponges := List (List Nat × Nat)

def cost (xs : Sponges) : Nat := (xs.map fun x => chainRows x.1.length).sum

private def offsets (xs : Sponges) (a : List Nat × Nat) : List Nat × Nat :=
  xs.foldl (fun (rs, next) (lens, _) => (rs ++ [next], next + chainRows lens.length)) a

private theorem offsets_size (xs : Sponges) (a : List Nat × Nat) :
    (offsets xs a).1.length = a.1.length + xs.length ∧
    (offsets xs a).2 = a.2 + cost xs := by
  induction xs generalizing a with
  | nil => simp [offsets, cost]
  | cons x xs ih =>
    change (offsets xs (a.1 ++ [a.2], a.2 + chainRows x.1.length)).1.length = _ ∧
      (offsets xs (a.1 ++ [a.2], a.2 + chainRows x.1.length)).2 = _
    rw [(ih _).1, (ih _).2]
    simp only [List.length_append, List.length_cons, List.length_nil, cost, List.map_cons, List.sum_cons]
    omega

/-- The exact number of hashing rows the compiler reserves. -/
theorem rows_eq (H : Hashing) : H.rows = H.lead + chainRows H.calls.length + cost H.sponges :=
  (offsets_size H.sponges ([], H.lead + chainRows H.calls.length)).2

/-- Last block of the last sponge. The compiler's own check, without
assuming any particular value for the number of arithmetic rows. -/
theorem budget {H : Hashing} {base k : Nat} (ok : H.ok base k = true)
    (someTree : H.sponges ≠ []) :
    base + (H.lead + chainRows H.calls.length) + cost H.sponges ≤ 2 ^ k := by
  obtain ⟨xs, p, last⟩ := (List.eq_nil_or_concat H.sponges).resolve_left someTree
  rw [List.concat_eq_append] at last
  have idx : H.spongeRows.1.getD xs.length 0 = H.lead + chainRows H.calls.length + cost xs := by
    let a : List Nat × Nat := ([], H.lead + chainRows H.calls.length)
    change (offsets H.sponges a).1.getD xs.length 0 = _
    rw [last, show offsets (xs ++ [p]) a =
        ((offsets xs a).1 ++ [(offsets xs a).2], (offsets xs a).2 + chainRows p.1.length) by
          simp [offsets, List.foldl_append]]
    have l : (offsets xs a).1.length = xs.length := by simp [(offsets_size xs a).1, a]
    have e : (offsets xs a).2 = H.lead + chainRows H.calls.length + cost xs := (offsets_size xs a).2
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : (offsets xs a).1.length ≤ xs.length), l, Nat.sub_self, e]
    rfl
  simp only [Hashing.ok, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at ok
  have test := ok.1.2 xs.length (by rw [last]; simp)
  have loc := test.2
  have len := test.1.1.1.1.1.1
  have atLast : H.sponges.getD xs.length ([], 0) = p := by simp [last, List.getD_eq_getElem?_getD]
  rw [atLast, idx] at loc
  rw [atLast] at len
  rw [last, show cost (xs ++ [p]) = cost xs + chainRows p.1.length by simp [cost]]
  rw [show chainRows p.1.length = 27 * p.1.length - 1 by simp [chainRows, Nat.ne_of_gt len]]
  omega

end Hashing

/-- The common canopy, followed by identical path lengths at each draw.
The formula includes the address word of each leaf and sponge padding. -/
def treeRows (sh : Shape) : Nat :=
  sh.folds.length * (2 ^ sh.canopy - 1) * 26 +
    sh.queries * (((List.range sh.folds.length).map fun s =>
      chainRows ((symWords bin192 sh s + 1) / 17 + 1) + pathLen sh s * 26).sum)

private theorem cost_append (xs ys : Hashing.Sponges) :
    Hashing.cost (xs ++ ys) = Hashing.cost xs + Hashing.cost ys := by simp [Hashing.cost]

private theorem repeated (n : Nat) (x : List Nat × Nat) :
    Hashing.cost (List.replicate n x) = n * chainRows x.1.length := by
  induction n with
  | zero => simp [Hashing.cost]
  | succ n ih =>
    rw [List.replicate_succ, Nat.succ_mul, ← ih, Nat.add_comm]
    simp [Hashing.cost]

private theorem stages (sh : Shape) (ss : List Nat) :
    Hashing.cost (ss.flatMap (stageSponges bin192 sh)) =
      (ss.map fun s => chainRows ((symWords bin192 sh s + 1) / 17 + 1) + pathLen sh s * 26).sum := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    rw [List.flatMap_cons, cost_append, ih, List.map_cons, List.sum_cons]
    congr 1
    rw [stageSponges, show ∀ (x : List Nat × Nat) xs, Hashing.cost (x :: xs) =
      chainRows x.1.length + Hashing.cost xs by intro x xs; simp [Hashing.cost], repeated]
    simp only [leafSponge, blocksOf, List.length_append, List.length_replicate, List.length_cons, List.length_nil]
    rfl

theorem treeRows_eq (sh : Shape) : Hashing.cost (sponges bin192 sh) = treeRows sh := by
  have each (qs : List Nat) :
      Hashing.cost (qs.flatMap fun _ => (List.range sh.folds.length).flatMap (stageSponges bin192 sh)) =
      qs.length * Hashing.cost ((List.range sh.folds.length).flatMap (stageSponges bin192 sh)) := by
    induction qs with
    | nil => simp [Hashing.cost]
    | cons q qs ih => rw [List.flatMap_cons, cost_append, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]
  rw [sponges, cost_append, repeated, each, List.length_range, stages]
  rfl

/-- A necessary test for any LPROWS04 circuit using this opening. -/
theorem required_rows (C : Circuit) (H : Hashing) (sh : Shape)
    (h : H.ok C.base C.k = true) (hs : H.sponges = sponges bin192 sh) (pos : 0 < treeRows sh) :
    C.base + (H.lead + chainRows H.calls.length) + treeRows sh ≤ 2 ^ C.k := by
  rw [← treeRows_eq, ← hs] at pos ⊢
  exact Hashing.budget h (fun e => by rw [e] at pos; exact Nat.lt_irrefl _ pos)

theorem custody_tree_counts :
    treeRows custodyShape25 = 37276 ∧ treeRows {custodyShape25 with canopy := 6} = 37510 ∧
    treeRows {custodyShape25 with canopy := 7} = 40240 := by decide +kernel

/-- Even with *zero* arithmetic rows, the direct opening with the
recorded transcript cannot fit a 65,536-row table. This also bounds
shorter transcripts down to the first call count that no longer fits. -/
theorem custody_minimum (C : Circuit) (H : Hashing)
    (h : H.ok C.base C.k = true) (hs : H.sponges = sponges bin192 custodyShape25)
    (calls : 1047 ≤ H.calls.length) : 17 ≤ C.k := by
  have trees := custody_tree_counts.1
  have fit := required_rows C H custodyShape25 h hs (by rw [trees]; decide)
  rw [trees, chainRows, ite_eq_right (by omega : H.calls.length ≠ 0)] at fit
  by_cases hk : C.k ≤ 16
  · have small : 2 ^ C.k ≤ (65536 : Nat) := Nat.pow_le_pow_right (by decide : 0 < 2) hk
    omega
  · omega

#assert_std_axioms custody_minimum Hashing.rows_eq Hashing.budget treeRows_eq required_rows custody_tree_counts

end PanZk.Zkvm.LastProofSteps
