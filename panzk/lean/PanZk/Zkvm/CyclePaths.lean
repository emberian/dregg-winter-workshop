-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Sheetpan.PathsSound
import PanZk.Zkvm.CycleFibers
import PanZk.Zkvm.TransparentOpeningClimbLane

/-!
# A draw's path in a cycle key is the verifier's opening of one leaf

`path_root`: in a table that satisfies `Dsig.Sheetpan.Paths.paths` and whose
Keccak segment holds `Keccak-p[1600, 12]` instances, the root in a draw's lane
is `BinPcsVerify.rootFromOpening` of the draw's leaf digest at its place in
the tree, with the siblings that the path rows hold. The verifier runs the
same function on all opened leaves at once.
-/

namespace PanZk.Zkvm.CyclePaths

open Dsig.Sheetpan Dsig.Sheetpan.Fibers Dsig.Sheetpan.FibersSound Dsig.Sheetpan.PathsSound
open Dsig.Sheetpan.Route (height)
open Dsig.Spine.BinPcsVerify (MerkleSuite hashNode climb climbOne climbAll rootFromOpening Bytes)
open PanZk.Zkvm.TransparentDuplex (perm)
open PanZk.Zkvm.TransparentOpeningClimb (digW digW_congr nodeBlock perm_hashNode)

set_option autoImplicit false

/-! ## One leaf's climb -/

section climb
variable [Dsig.Emit.Duplex.Permutation]

/-- A single node climbs through `n` levels with one sibling a level. -/
theorem climbAll_one (ms : MerkleSuite) (tree : Nat) (D S : Nat → Bytes) (i : Nat) : ∀ n lvl,
    (∀ l, l < n → D (l + 1) = if i / 2 ^ l % 2 = 0 then hashNode ms tree (lvl + l) (i / 2 ^ (l + 1)) (D l) (S l)
      else hashNode ms tree (lvl + l) (i / 2 ^ (l + 1)) (S l) (D l)) →
    climbAll ms tree n lvl [(2 ^ n + i, D 0)] ((List.range n).map S) = some ([(1 + i / 2 ^ n, D n)], [])
  | 0, lvl, _ => by simp [climbAll]
  | n + 1, lvl, h => by
    rw [climbAll, List.range_succ_eq_map, List.map_cons, List.map_map]
    have h0 := h 0 (by omega)
    simp only [Nat.pow_zero, Nat.div_one, Nat.add_zero, Nat.zero_add, Nat.pow_one] at h0
    have hp : (2 ^ (n + 1) + i) / 2 = 2 ^ n + i / 2 := by rw [Nat.pow_succ]; omega
    have hm : (2 ^ (n + 1) + i) % 2 = i % 2 := by rw [Nat.pow_succ]; omega
    have one : climb ms tree lvl (2 ^ n) [(2 ^ (n + 1) + i, D 0)] (S 0 :: (List.range n).map (S ∘ Nat.succ)) =
        some ([(2 ^ n + i / 2, D 1)], (List.range n).map (S ∘ Nat.succ)) := by
      simp only [climb, climbOne, Option.map_some, hp, hm, Nat.add_sub_cancel_left, h0]
      rcases show i % 2 = 0 ∨ i % 2 = 1 by omega with e | e <;> simp [e]
    rw [one]
    have ih := climbAll_one ms tree (D ∘ Nat.succ) (S ∘ Nat.succ) (i / 2) n (lvl + 1) (fun l hl => by
      have := h (l + 1) (by omega)
      rw [show i / 2 ^ (l + 1) = i / 2 / 2 ^ l by rw [Nat.pow_succ', Nat.div_div_eq_div_mul],
        show i / 2 ^ (l + 1 + 1) = i / 2 / 2 ^ (l + 1) by rw [Nat.pow_succ' (n := l + 1), Nat.div_div_eq_div_mul],
        show lvl + (l + 1) = lvl + 1 + l by omega] at this
      exact this)
    simp only [Function.comp_apply] at ih
    dsimp only
    rw [ih, Nat.pow_succ', Nat.div_div_eq_div_mul]

/-- `rootFromOpening` of one leaf at place `i < 2 ^ n`. -/
theorem root_one (ms : MerkleSuite) (tree : Nat) (D S : Nat → Bytes) (i n : Nat) (hn : 0 < n) (hn' : n < 64)
    (hi : i < 2 ^ n)
    (h : ∀ l, l < n → D (l + 1) = if i / 2 ^ l % 2 = 0 then hashNode ms tree (l + 1) (i / 2 ^ (l + 1)) (D l) (S l)
      else hashNode ms tree (l + 1) (i / 2 ^ (l + 1)) (S l) (D l)) :
    rootFromOpening ms tree n [(i, D 0)] ((List.range n).map S) = some (D n) := by
  have key := climbAll_one ms tree D S i n 1 (fun l hl => by rw [Nat.add_comm 1 l]; exact h l hl)
  simp [rootFromOpening, Dsig.Spine.BinPcsVerify.increasing, show n ≠ 0 by omega, show ¬ 64 ≤ n by omega,
    Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hi, key]

end climb

/-! ## The table -/

/-- The digest in the first six words from word `at'` of a segment. -/
def digestAt (w : Seg) (at' : Nat) : Bytes := digW 6 fun i => (w (at' + i)).toBitVec

/-- Every instance's output is the permutation of its input: what a key's
    Keccak coprocessor checks on the whole segment. -/
def Permuted (w : Seg) (inst : Nat) : Prop :=
  ∀ r, r < inst → ∀ j, j < 25 →
    (w (32 * (inst + r) + j)).toBitVec = (perm 12 ((List.range 25).map fun i => (w (32 * r + i)).toBitVec)).getD j 0#64

/-- `Keccak-p[1600, 12]` on a list of table words. -/
def permWords (l : List UInt64) : List UInt64 := (perm 12 (l.map UInt64.toBitVec)).map UInt64.ofBitVec

/-- The whole segment as one run of instances (`Dsig.Sheetpan.Perm`), which is
    how a piece states what the coprocessor checks. -/
theorem permuted_of_run {w : Seg} {inst : Nat}
    (h : (Dsig.Sheetpan.Perm.mk 2 0 (32 * inst) 5 inst).Holds permWords w) : Permuted w inst := by
  intro r hr j hj
  have h := congrArg (fun l => (l.getD j 0).toBitVec) (h r hr)
  have left : (state25 w (32 * inst + r * 2 ^ 5)).getD j 0 = w (32 * (inst + r) + j) := by
    simp only [state25, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj, Option.map_some,
      Option.getD_some]
    congr 1; omega
  have input : (state25 w (0 + r * 2 ^ 5)).map UInt64.toBitVec = (List.range 25).map fun i => (w (32 * r + i)).toBitVec := by
    simp only [state25, List.map_map]
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply]
    congr 2; omega
  have h : ((state25 w (32 * inst + r * 2 ^ 5)).getD j 0).toBitVec =
    ((permWords (state25 w (0 + r * 2 ^ 5))).getD j 0).toBitVec := h
  rw [left, permWords, input] at h
  rw [h]
  have hlen : j < (perm 12 ((List.range 25).map fun i => (w (32 * r + i)).toBitVec)).length := by
    rw [TransparentDuplex.perm_length]; exact hj
  simp [List.getD_eq_getElem?_getD, hlen]

/-- The sibling in path row `r`: the half that the child is not in. -/
def siblingAt (w : Seg) (r i l : Nat) : Bytes := digestAt w (32 * r + if i / 2 ^ l % 2 = 1 then 0 else 6)

attribute [local instance] Dsig.Emit.Duplex.Permutation.keccak

/-- **A draw's path.** `leaf st + q` is the row whose output starts with the
    digest of the draw's leaf in the tree of stage `st`. -/
theorem path_root {seg : Nat → Seg} {t draws inst first l0 l1 l2 bv tv sel : Nat} (ht : t = 1 ∨ t = 3) (h2 : sel < 2)
    (hw : ((Paths.paths t).piece [draws, inst, first, l0, l1, l2, bv, tv, sel]).WordsHold CycleWork.ops seg)
    (hl : ((Paths.paths t).piece [draws, inst, first, l0, l1, l2, bv, tv, sel]).Linked seg)
    (hadj : [l0, l1, l2].getD (t - 1) 0 + draws = first) (hperm : Permuted (seg 2) inst)
    (hroom : first + (Paths.before (.of sel) t 0 + height (.of sel) 0) * draws ≤ inst)
    (q : Nat) (hq : q < draws) (st : Nat) (hst : st < t)
    (hplace : (seg 0 (q * 32 + (1 + st))).toNat < 2 ^ height (.of sel) st) :
    rootFromOpening (.turboShake 48) st (height (.of sel) st)
        [((seg 0 (q * 32 + (1 + st))).toNat, digestAt (seg 2) (32 * (inst + ([l0, l1, l2].getD st 0 + q))))]
        ((List.range (height (.of sel) st)).map fun l =>
          siblingAt (seg 2) (row (.of sel) t draws first st l q) (seg 0 (q * 32 + (1 + st))).toNat l) =
      some (digestAt (seg 0) (q * 32 + (4 + 6 * st))) := by
  have h := paths_sound CycleFibers.shifts ht h2 rfl hw hl hadj q hq st hst
  have facts : ∀ st, st < t → 0 < height (.of sel) st ∧ height (.of sel) st < 64 ∧
      Paths.before (.of sel) t st + height (.of sel) st ≤ Paths.before (.of sel) t 0 + height (.of sel) 0 := by
    rcases ht with rfl | rfl <;> rcases show sel = 0 ∨ sel = 1 by omega with rfl | rfl <;> decide
  obtain ⟨hpos, hsmall, hall⟩ := facts st hst
  have hst3 : st < 3 := by rcases ht with rfl | rfl <;> omega
  generalize Sched.of sel = s at *
  generalize hi : (seg 0 (q * 32 + (1 + st))).toNat = i at *
  generalize hleaf : [l0, l1, l2].getD st 0 = leaf at *
  have hrow : ∀ l, l < height s st → row s t draws first st l q < inst := by
    intro l hl'
    have : (Paths.before s t st + l) * draws + q < (Paths.before s t 0 + height s 0) * draws := by
      calc (Paths.before s t st + l) * draws + q < (Paths.before s t st + l + 1) * draws := by
            rw [Nat.add_mul _ 1]; omega
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    simp only [row]; omega
  let D : Nat → Bytes := fun l => digestAt (seg 2) (32 * (inst + below s t draws first leaf st l q))
  have step : ∀ l, l < height s st → D (l + 1) =
      if i / 2 ^ l % 2 = 0 then hashNode (.turboShake 48) st (l + 1) (i / 2 ^ (l + 1)) (D l)
          (siblingAt (seg 2) (row s t draws first st l q) i l)
        else hashNode (.turboShake 48) st (l + 1) (i / 2 ^ (l + 1)) (siblingAt (seg 2) (row s t draws first st l q) i l) (D l) := by
    intro l hl'
    let w := fun j => (seg 2 (32 * row s t draws first st l q + j)).toBitVec
    have block : (List.range 25).map w = nodeBlock 6 ((List.range 6).map w) ((List.range 6).map fun j => w (6 + j))
        (BitVec.ofNat 64 st) (BitVec.ofNat 64 (l + 1)) (w 14) := by
      have c12 : w 12 = BitVec.ofNat 64 st := by simp only [w, h.tree l hl']; rfl
      have c13 : w 13 = BitVec.ofNat 64 (l + 1) := by simp only [w, h.level l hl']; rfl
      have c15 : w 15 = 0x1B#64 := by simp only [w, h.domain l hl']; rfl
      have c16 : w 16 = 0x8000000000000000#64 := by simp only [w, h.top l hl']; rfl
      have cz : ∀ j, j < 8 → w (17 + j) = 0#64 := fun j hj => by simp only [w, h.zeros l hl' j hj]; rfl
      have z0 := cz 0 (by decide); have z1 := cz 1 (by decide); have z2 := cz 2 (by decide); have z3 := cz 3 (by decide)
      have z4 := cz 4 (by decide); have z5 := cz 5 (by decide); have z6 := cz 6 (by decide); have z7 := cz 7 (by decide)
      simp only [nodeBlock, ← c12, ← c13, ← c15, ← c16]
      show [w 0, w 1, w 2, w 3, w 4, w 5, w 6, w 7, w 8, w 9, w 10, w 11, w 12, w 13, w 14, w 15, w 16, w 17, w 18, w 19,
          w 20, w 21, w 22, w 23, w 24] = [w 0, w 1, w 2, w 3, w 4, w 5, w 6, w 7, w 8, w 9, w 10, w 11, w 12, w 13, w 14,
          w 15, w 16, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64]
      rw [z0, z1, z2, z3, z4, z5, z6, z7]
    have out : D (l + 1) = digW 6 fun j => (perm 12 ((List.range 25).map w)).getD j 0#64 := by
      refine digW_congr 6 _ _ fun j hj => ?_
      have := hperm (row s t draws first st l q) (hrow l hl') j (by omega)
      simpa [below, w] using this
    have half : ∀ k, digW 6 (((List.range 6).map fun j => w (k + j)).getD · 0#64) = digestAt (seg 2) (32 * row s t draws first st l q + k) := by
      intro k
      refine digW_congr 6 _ _ fun j hj => ?_
      simp [List.getD_eq_getElem?_getD, hj, w, Nat.add_assoc]
    have low := half 0
    simp only [Nat.zero_add] at low
    have child : digestAt (seg 2) (32 * row s t draws first st l q + if i / 2 ^ l % 2 = 1 then 6 else 0) = D l := by
      refine digW_congr 6 _ _ fun j hj => ?_
      have := h.child l hl' j hj
      rw [hi, hleaf] at this
      rw [Nat.add_assoc, this]
    have hpar : (w 14).toNat = i / 2 ^ (l + 1) := by
      have := h.parent l hl'; rw [hi] at this; exact this
    have hlv : (BitVec.ofNat 64 (l + 1)).toNat = l + 1 := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    have hstn : (BitVec.ofNat 64 st).toNat = st := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    rw [out, block, perm_hashNode 6 (by decide) _ _ (by simp) (by simp), low, half 6, hpar, hlv, hstn]
    rcases show i / 2 ^ l % 2 = 0 ∨ i / 2 ^ l % 2 = 1 by omega with e | e
    · simp only [e, Nat.zero_ne_one, ite_false, ite_true, Nat.add_zero, siblingAt] at child ⊢
      rw [child]
    · simp only [e, Nat.one_ne_zero, ite_false, ite_true, Nat.add_zero, siblingAt] at child ⊢
      rw [child]
  have key := root_one (.turboShake 48) st D
    (fun l => siblingAt (seg 2) (row s t draws first st l q) i l) i (height s st) hpos hsmall hplace step
  have first' : D 0 = digestAt (seg 2) (32 * (inst + (leaf + q))) := by simp [D, below]
  have last : D (height s st) = digestAt (seg 0) (q * 32 + (4 + 6 * st)) := by
    refine digW_congr 6 _ _ fun j hj => ?_
    have := h.root j hj
    simp only [below, show height s st ≠ 0 by omega, ite_false]
    rw [this]
  rw [← first', ← last]
  exact key

#assert_std_axioms permuted_of_run path_root

end PanZk.Zkvm.CyclePaths
