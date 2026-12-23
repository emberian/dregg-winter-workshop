-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Spine.BinPcsPaths

/-!
# A way up a tree and a canopy, digest by digest

The verifier climbs a leaf's digest through its siblings (`BinPcsPaths.climbPath`) and hashes a canopy level by level to its root
(`pairUp`, `canopyRootAt`). A table holds the digests of every block on the way instead. Here, for digests given by level:

* `climb_levels`: where the digest at each level is the half its index's low bit names of the block above (`Lf l`, `Rt l`), and the
  block's digest is `hashNode` of its halves at its level and index, the climb through the other halves ends at the top digest;
* `pairUp_range`, `canopy_levels`: where each digest of a level is `hashNode` of two adjacent digests of the level below, the canopy's
  root is the top level's one digest.
-/

namespace PanZk.Zkvm.TransparentOpeningClimbTrue

open Dsig.Spine.BinPcsVerify (Bytes MerkleSuite hashNode)
open Dsig.Spine.BinPcsPaths (climbPath pairUp canopyRootAt canopyRoot)
open Dsig.Emit.Duplex (Permutation)

set_option autoImplicit false

variable [Permutation]

/-- The sibling of the digest at level `l` on the way up from index `i0`: the other half of the block above. -/
def sibOf (i0 : Nat) (Lf Rt : Nat → Bytes) (l : Nat) : Bytes := if (i0 / 2 ^ l) % 2 = 1 then Lf l else Rt l

/-- **The climb through the siblings is the digest at the top.** -/
theorem climb_levels (ms : MerkleSuite) (tree : Nat) (D Lf Rt : Nat → Bytes) (i0 : Nat) : ∀ (n l0 : Nat),
    (∀ l, l0 ≤ l → l < l0 + n → D l = if (i0 / 2 ^ l) % 2 = 1 then Rt l else Lf l) →
    (∀ l, l0 ≤ l → l < l0 + n → D (l + 1) = hashNode ms tree (l + 1) (i0 / 2 ^ (l + 1)) (Lf l) (Rt l)) →
    climbPath ms tree l0 (i0 / 2 ^ l0) (D l0) ((List.range n).map fun j => sibOf i0 Lf Rt (l0 + j)) = D (l0 + n)
  | 0, l0, _, _ => by simp [climbPath]
  | n + 1, l0, hD, hN => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, climbPath]
    simp only [Nat.add_zero]
    have e : ((fun j => sibOf i0 Lf Rt (l0 + j)) ∘ Nat.succ) = fun j => sibOf i0 Lf Rt (l0 + 1 + j) :=
      funext fun j => by show sibOf i0 Lf Rt (l0 + (j + 1)) = _; rw [show l0 + (j + 1) = l0 + 1 + j by omega]
    have hhalf : i0 / 2 ^ l0 / 2 = i0 / 2 ^ (l0 + 1) := by rw [Nat.div_div_eq_div_mul, Nat.pow_succ]
    have hstep : (if i0 / 2 ^ l0 % 2 == 0 then hashNode ms tree (l0 + 1) (i0 / 2 ^ l0 / 2) (D l0) (sibOf i0 Lf Rt l0)
        else hashNode ms tree (l0 + 1) (i0 / 2 ^ l0 / 2) (sibOf i0 Lf Rt l0) (D l0)) = D (l0 + 1) := by
      rw [hN l0 (Nat.le_refl _) (by omega), hD l0 (Nat.le_refl _) (by omega), hhalf]
      unfold sibOf
      by_cases h1 : i0 / 2 ^ l0 % 2 = 1
      · simp only [h1, ite_true]
        rfl
      · have h0 : (i0 / 2 ^ l0 % 2 == 0) = true := by simp; omega
        simp only [h0, h1, ite_true, ite_false]
    rw [e, hstep, hhalf, climb_levels ms tree D Lf Rt i0 n (l0 + 1) (fun l h1 h2 => hD l (by omega) (by omega))
      (fun l h1 h2 => hN l (by omega) (by omega)), show l0 + 1 + n = l0 + (n + 1) by omega]

omit [Permutation] in
theorem range_map_two {α : Type} (f : Nat → α) (n : Nat) :
    (List.range (n + 2)).map f = f 0 :: f 1 :: (List.range n).map fun i => f (i + 2) := by
  rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.range_succ_eq_map, List.map_cons, List.map_map]
  rfl

/-- A level of digests paired from index `idx` on. -/
theorem pairUp_range (ms : MerkleSuite) (tree lvl : Nat) (A : Nat → Bytes) : ∀ (m idx : Nat),
    pairUp ms tree lvl idx ((List.range (2 * m)).map fun n => A (2 * idx + n)) =
      (List.range m).map fun i => hashNode ms tree lvl (idx + i) (A (2 * (idx + i))) (A (2 * (idx + i) + 1))
  | 0, _ => by simp [pairUp]
  | m + 1, idx => by
    rw [show 2 * (m + 1) = 2 * m + 2 by omega, range_map_two, pairUp, List.range_succ_eq_map, List.map_cons, List.map_map]
    have e : (fun i => A (2 * idx + (i + 2))) = fun n => A (2 * (idx + 1) + n) :=
      funext fun n => by rw [show 2 * idx + (n + 2) = 2 * (idx + 1) + n by omega]
    have e2 : ((fun i => hashNode ms tree lvl (idx + i) (A (2 * (idx + i))) (A (2 * (idx + i) + 1))) ∘ Nat.succ) =
        fun i => hashNode ms tree lvl (idx + 1 + i) (A (2 * (idx + 1 + i))) (A (2 * (idx + 1 + i) + 1)) :=
      funext fun i => by
        show hashNode ms tree lvl (idx + (i + 1)) (A (2 * (idx + (i + 1)))) (A (2 * (idx + (i + 1)) + 1)) = _
        rw [show idx + (i + 1) = idx + 1 + i by omega]
    rw [e, e2, pairUp_range ms tree lvl A m (idx + 1)]
    simp only [Nat.add_zero]

/-- **A canopy hashes to the top level's digest**, the digests `G j i` of each level `j` the nodes of the level below hashed in pairs at
level `b + j`. -/
theorem canopy_levels (ms : MerkleSuite) (tree : Nat) : ∀ (k b : Nat) (G : Nat → Nat → Bytes),
    (∀ j i, j < k → i < 2 ^ (k - j - 1) → G (j + 1) i = hashNode ms tree (b + j + 1) i (G j (2 * i)) (G j (2 * i + 1))) →
    canopyRootAt ms tree b 0 k ((List.range (2 ^ k)).map (G 0)) = G k 0
  | 0, b, G, _ => by simp [canopyRootAt]
  | k + 1, b, G, hG => by
    rw [canopyRootAt, Nat.mul_zero, Nat.pow_succ, Nat.mul_comm (2 ^ k) 2]
    have hp := pairUp_range ms tree (b + 1) (G 0) (2 ^ k) 0
    simp only [Nat.mul_zero, Nat.zero_add] at hp
    rw [hp]
    have e : (List.range (2 ^ k)).map (fun i => hashNode ms tree (b + 1) i (G 0 (2 * i)) (G 0 (2 * i + 1))) =
        (List.range (2 ^ k)).map (G 1) :=
      List.map_congr_left fun i hi => by
        rw [List.mem_range] at hi
        exact (hG 0 i (by omega) (by rw [show k + 1 - 0 - 1 = k by omega]; exact hi)).symm
    rw [e]
    exact canopy_levels ms tree k (b + 1) (fun j i => G (j + 1) i) fun j i hj hi => by
      have := hG (j + 1) i (by omega) (by rw [show k + 1 - (j + 1) - 1 = k - j - 1 by omega]; exact hi)
      rw [show b + (j + 1) + 1 = b + 1 + j + 1 by omega] at this
      exact this

#assert_std_axioms climb_levels pairUp_range canopy_levels

end PanZk.Zkvm.TransparentOpeningClimbTrue
