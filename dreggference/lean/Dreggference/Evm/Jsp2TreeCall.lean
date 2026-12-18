-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.Jsp2Tree
import Dreggference.Evm.Zku1KeccakCall

/-!
# The merged opening of `Jsp2Tree`, from the first byte

`Jsp2Tree.prog`'s one route, `binVerifyJsp2Tree(bytes)`, checks a merged Merkle opening of tree 0,
height 17, in the Keccak suite at 32-byte digests. This module relates the bytecode to
`BinPcsVerify.rootFromOpening (.keccak 32) 0 17`.

The pure half: the program compacts each level in place over rows `(index, digest)` with plain
indices; `passRows` is that pass as a list function and `levels` the 17 passes.
`climb_rows` and `climbAll_rows` show they are `BinPcsVerify.climb` / `climbAll` on the heap
indices `2^r + index` the specification uses, and `rootFromOpening_rows` reduces
`rootFromOpening` to `levels`.
-/

namespace Dreggference.Evm.Jsp2TreeCall
open Jaune Dreggference.Evm
open Dsig.Spine.BinPcsVerify (hashNode hashLeaf climbOne climb climbAll rootFromOpening increasing)
set_option autoImplicit false

/-! ## The compaction as a list function -/

theorem xor_one (x : Nat) : x ^^^ 1 = 2 * (x / 2) + (1 - x % 2) := by
  have h1 : (x ^^^ 1) / 2 = x / 2 := by rw [Nat.xor_div_two]; simp
  have h2 : (x ^^^ 1) % 2 = 1 - x % 2 := by
    by_cases hx : x % 2 = 1
    · have : ¬ ((x ^^^ 1) % 2 = 1) := by rw [Nat.xor_mod_two_eq_one]; simp [hx]
      omega
    · have : (x ^^^ 1) % 2 = 1 := by rw [Nat.xor_mod_two_eq_one]; simp [hx]
      omega
  have := Nat.div_add_mod (x ^^^ 1) 2
  omega

theorem heap_xor {H : Nat} (hH : H % 2 = 0) (i : Nat) : (H + i) ^^^ 1 = H + (i ^^^ 1) := by
  rw [xor_one, xor_one]; omega

/-- The parent of a row and a calldata sibling, on the side the row's low bit names. -/
def one (lvl i : Nat) (d s : Bytes) : Nat × Bytes :=
  (i / 2, if i % 2 = 0 then hashNode (.keccak 32) 0 lvl (i / 2) d s
    else hashNode (.keccak 32) 0 lvl (i / 2) s d)

/-- One level of the program's in-place compaction: a row and the next one pair when the next
index is its own with the low bit flipped, otherwise the next sibling joins it. -/
def passRows (lvl : Nat) : List (Nat × Bytes) → List Bytes → Option (List (Nat × Bytes) × List Bytes)
  | [], sibs => some ([], sibs)
  | [(_, _)], [] => none
  | [(i, d)], s :: ss => some ([one lvl i d s], ss)
  | (i, d) :: (j, e) :: rest, sibs =>
    if j = i ^^^ 1 then
      (passRows lvl rest sibs).map fun (l, s) => ((i / 2, hashNode (.keccak 32) 0 lvl (i / 2) d e) :: l, s)
    else match sibs with
      | [] => none
      | s :: ss => (passRows lvl ((j, e) :: rest) ss).map fun (l, s') => (one lvl i d s :: l, s')

/-- `r` levels from level `lvl`. -/
def levels : Nat → Nat → List (Nat × Bytes) → List Bytes → Option (List (Nat × Bytes) × List Bytes)
  | 0, _, L, S => some (L, S)
  | r + 1, lvl, L, S => match passRows lvl L S with
    | some (L', S') => levels r (lvl + 1) L' S'
    | none => none

/-- Rows at heap offset `H`. -/
def hp (H : Nat) (L : List (Nat × Bytes)) : List (Nat × Bytes) := L.map fun (i, d) => (H + i, d)

theorem climbOne_rows (lvl half i : Nat) (d : Bytes) (S : List Bytes) :
    climbOne (.keccak 32) 0 lvl half (2 * half + i) d S =
      match S with
      | [] => none
      | s :: ss => some ((half + (one lvl i d s).1, (one lvl i d s).2), ss) := by
  cases S with
  | nil => rfl
  | cons s ss =>
    have e1 : (2 * half + i) / 2 = half + i / 2 := by omega
    have e2 : (2 * half + i) % 2 = i % 2 := by omega
    simp only [climbOne, one, e1, e2, Nat.add_sub_cancel_left]
    by_cases h : i % 2 = 0 <;> simp [h]

theorem climb_rows (lvl half : Nat) :
    ∀ L S, climb (.keccak 32) 0 lvl half (hp (2 * half) L) S =
      (passRows lvl L S).map fun (l, s) => (hp half l, s)
  | [], S => by simp only [hp, List.map_nil, climb, passRows]; rfl
  | [(i, d)], S => by
    cases S with
    | nil => simp only [hp, List.map_cons, List.map_nil, climb, climbOne_rows, passRows]; rfl
    | cons s ss => simp only [hp, List.map_cons, List.map_nil, climb, climbOne_rows, passRows]; rfl
  | (i, d) :: (j, e) :: rest, S => by
    have hx : ((2 * half + j) == (2 * half + i) ^^^ 1) = decide (j = i ^^^ 1) := by
      rw [heap_xor (by omega)]
      by_cases h : j = i ^^^ 1 <;> simp [h]
    have e1 : (2 * half + i) / 2 = half + i / 2 := by omega
    simp only [hp, List.map_cons] at *
    simp only [climb, passRows, hx]
    by_cases h : j = i ^^^ 1
    · simp only [h, decide_true, ↓reduceIte, e1, Nat.add_sub_cancel_left]
      have ih := climb_rows lvl half rest S
      simp only [hp] at ih
      rw [ih]
      cases passRows lvl rest S <;> rfl
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, climbOne_rows]
      cases S with
      | nil => rfl
      | cons s ss =>
        have ih := climb_rows lvl half ((j, e) :: rest) ss
        simp only [hp, List.map_cons] at ih
        simp only [ih]
        cases passRows lvl ((j, e) :: rest) ss <;> rfl

theorem climbAll_rows : ∀ (r lvl : Nat) (L : List (Nat × Bytes)) (S : List Bytes),
    climbAll (.keccak 32) 0 r lvl (hp (2 ^ r) L) S = (levels r lvl L S).map fun (l, s) => (hp 1 l, s)
  | 0, lvl, L, S => rfl
  | r + 1, lvl, L, S => by
    simp only [climbAll, levels]
    rw [show 2 ^ (r + 1) = 2 * 2 ^ r by rw [Nat.pow_succ, Nat.mul_comm], climb_rows]
    cases passRows lvl L S with
    | none => rfl
    | some p => obtain ⟨L', S'⟩ := p; exact climbAll_rows r (lvl + 1) L' S'

/-- **`rootFromOpening` of tree 0 at height 17 is the 17 compaction passes**: for a nonempty
opening with strictly increasing indices below `2^17`, the root is the one digest the passes leave
when they use up the siblings, and `none` otherwise. -/
theorem rootFromOpening_rows (L : List (Nat × Bytes)) (S : List Bytes) (hne : L ≠ [])
    (hinc : increasing (L.map (·.1)) = true)
    (hlast : ((L.getLast?.map (·.1)).getD 0) < 2 ^ 17) :
    rootFromOpening (.keccak 32) 0 17 L S =
      match levels 17 1 L S with
      | some (l, []) => some (l.headD (0, [])).2
      | _ => none := by
  unfold rootFromOpening
  have hs : ((L.getLast?.map (·.1)).getD 0) >>> 17 = 0 := by
    rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt hlast
  have he : L.isEmpty = false := by cases L with | nil => exact absurd rfl hne | cons _ _ => rfl
  simp only [he, hinc, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
    show (17 : Nat) ≠ 0 by decide, show ¬ (64 ≤ 17) by decide, hs, ne_eq, not_true_eq_false,
    or_false]
  have h := climbAll_rows 17 1 L S
  simp only [hp] at h
  rw [h]
  cases levels 17 1 L S with
  | none => rfl
  | some p =>
    obtain ⟨l, s⟩ := p
    cases s with
    | nil => cases l <;> rfl
    | cons _ _ => rfl

#assert_std_axioms climb_rows climbAll_rows rootFromOpening_rows

end Dreggference.Evm.Jsp2TreeCall
