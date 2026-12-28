-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Sheetpan.MachinePaths
import PanZk.Zkvm.CycleVerifiedStep

/-! # Three continuation links of the D12 Machine opening

The first block absorbs 17 words. The following three blocks also read
the previous 25-word state. The installed table retains the routing
region and replaces exactly those three regions by XOR links. Check the
strict shape including each cross word before reading the installed links.
All addresses refer to the same two segments as the original piece.
-/
namespace PanZk.Zkvm.CycleRenewPcsLinks

open Dsig.Sheetpan CycleWork
open CycleVerifiedStep (Recording)

set_option autoImplicit false

def paths (lv : Nat) := MachinePaths.template.piece [lv]

def instances (lv : Nat) := 2^(lv-1)
def start (b : Nat) := 158 + b*45

def segments (w tree : Seg) (s : Nat) : Seg := if s = 0 then w else tree

/-- The last continuation carries 13 symbols, address, delimiter and final bit.
The remaining positions, including the capacity, use the pinned zero. -/
def source (b j : Nat) : Nat :=
  let u := 17*b + j
  if j < 17 ∧ u < 64 then 8*(u/5)+u%5
  else if b = 3 ∧ j = 13 then 8*471
  else if b = 3 ∧ j = 14 then 8*474
  else if b = 3 ∧ j = 16 then 8*476
  else 8*480

def continuation (lv b j : Nat) : WRow :=
  { start := start b, count := 45, a := { const := 2^64-1 },
    cross := some { seg := 0, word := source b j, wordVars := 12, laneVars := 8, laneBase := 4 },
    c := { terms := [{ word := j }, { word := j, lane := .shift ((instances lv : Int) - 45) }] } }

def strict (lv b : Nat) (r : WRegion) : Bool :=
  decide (r.seg = 1 ∧ r.laneVars = lv ∧ r.wordVars = 5 ∧
    start b + 45 ≤ instances lv ∧ instances lv - 45 < 2^31 ∧
    r.rows = (List.range 25).map (continuation lv b))

/-- The A, B, C addresses in continued_link. The previous block is
45 lanes earlier, in the output half of the stacked permutation table. -/
def triple (lv b : Nat) (seg : Nat → Seg) (j i : Nat) : Prop :=
  seg 1 (start b * 32 + i * 32 + j) =
    seg 1 ((start b + (instances lv - 45)) * 32 + i * 32 + j) ^^^
    seg 0 (4 * 4096 + i * 4096 + source b j)

instance (lv b : Nat) (seg : Nat → Seg) (j i : Nat) : Decidable (triple lv b seg j i) := by
  unfold triple
  infer_instance

def lowered (lv b : Nat) (seg : Nat → Seg) : Bool :=
  (List.range 25).all fun j => (List.range 45).all fun i => decide (triple lv b seg j i)

private theorem xor_iff (x a b : UInt64) : x ^^^ (a ^^^ b) = 0 ↔ a = b ^^^ x := by
  refine ⟨WorkSound.xor_solve, ?_⟩
  rintro rfl
  rw [UInt64.xor_comm b x, UInt64.xor_assoc, UInt64.xor_self, UInt64.xor_zero, UInt64.xor_self]

private theorem at_lane (lv b : Nat) (seg : Nat → Seg) (j i : Nat)
    (fit : start b + 45 ≤ instances lv) :
    let r := continuation lv b j
    let l := start b + i
    ((r.a.eval ops 5 (seg 1) l &&& (r.b.eval ops 5 (seg 1) l ^^^ r.crossVal ops seg l)) ^^^
      r.c.eval ops 5 (seg 1) l = 0) ↔ triple lv b seg j i := by
  have prev : LaneRef.resolve (.shift ((instances lv : Int) - 45)) (start b + i) =
      start b + (instances lv - 45) + i := by
    simp only [LaneRef.resolve]
    omega
  simp only [continuation, WLin.eval, WRow.crossVal, List.foldl_cons, List.foldl_nil,
    ops_zero, WorkSound.ofNat_zero, UInt64.zero_xor, WorkSound.ones_and, prev, Nat.add_sub_cancel_left,
    xor_iff, triple]
  simp only [LaneRef.resolve, Nat.add_mul]
  <;> rfl

/-- Both directions, including the capacity words and the last query. -/
theorem lowered_iff (lv b : Nat) (seg : Nat → Seg) (r : WRegion) (ok : strict lv b r = true) :
    lowered lv b seg = true ↔ r.Holds ops seg := by
  obtain ⟨s, _, width, fit, _, rows⟩ := of_decide_eq_true ok
  simp only [lowered, List.all_eq_true, List.mem_range, decide_eq_true_eq, WRegion.Holds,
    s, width, rows]
  constructor
  · intro h row hr l hl he
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hr
    change start b ≤ l at hl
    change l < start b + 45 at he
    obtain ⟨i, rfl⟩ : ∃ i, l = start b + i := ⟨l - start b, by omega⟩
    exact (at_lane lv b seg j i fit).mpr (h j (List.mem_range.mp hj) i (by omega))
  · intro h j hj i hi
    exact (at_lane lv b seg j i fit).mp (h _ (List.mem_map.mpr
      ⟨j, List.mem_range.mpr hj, rfl⟩) (start b + i) (Nat.le_add_right _ _)
        (show start b + i < start b + 45 by omega))

def wordCheck (lv : Nat) (seg : Nat → Seg) : List WRegion → Bool
  | [route, a, b, c] =>
    Recording.checked ⟨[.word route]⟩ seg (fun _ => 0) &&
    (strict lv 1 a && lowered lv 1 seg) &&
    (strict lv 2 b && lowered lv 2 seg) &&
    (strict lv 3 c && lowered lv 3 seg)
  | _ => false

theorem restore (lv : Nat) (seg : Nat → Seg) (p : Piece)
    (h : wordCheck lv seg p.words = true) : p.WordsHold ops seg := by
  unfold wordCheck at h
  split at h
  · rename_i route a b c eq
    simp only [Bool.and_eq_true] at h
    have e := (Recording.checked_sound h.1.1.1).1 route (by simp [Piece.words])
    have x := (lowered_iff lv 1 seg a h.1.1.2.1).mp h.1.1.2.2
    have y := (lowered_iff lv 2 seg b h.1.2.1).mp h.1.2.2
    have z := (lowered_iff lv 3 seg c h.2.1).mp h.2.2
    intro r hr
    rw [eq] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact e
    · exact x
    · exact y
    · exact z
  · contradiction

/-- Check all 981 installed Keccak calls, including both shared canopies.
Lanes 0 through 157 belong to the caller. -/
def block (lv : Nat) : Perm :=
  { seg := 1, src := 158*32, dst := (instances lv + 158)*32, stride := 5, count := 981 }

def permutations (lv : Nat) (tree : Seg) : Bool :=
  (List.range 981).all fun i => decide (
    state25 tree ((instances lv + 158)*32 + i*32) =
    keccakP12 (state25 tree (158*32 + i*32)))

theorem permuted (lv : Nat) (tree : Seg) (h : permutations lv tree = true) :
    (block lv).Holds keccakP12 tree := by
  simp only [permutations, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact h

/-- Guards on the template itself, separate from the proof for arbitrary
tables. These exercise the actual emitted cross-word order. -/
def layout (lv : Nat) (p : Piece) : Bool :=
  decide (1139 ≤ instances lv) && p.links.length == 71 &&
    (p.regions.map (·.rows.length)) == [1007] &&
    match p.words with
    | [r,a,b,c] => r.rows.length == 238 && strict lv 1 a && strict lv 2 b && strict lv 3 c
    | _ => false

#guard layout 12 (paths 12)
#guard !(layout 11 (paths 11))

theorem reject_position {lv b j i : Nat} {seg : Nat → Seg} (hj : j < 25) (hi : i < 45)
    (bad : ¬ triple lv b seg j i) : lowered lv b seg = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  simp only [lowered, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact bad (h j hj i hi)

#assert_std_axioms lowered_iff restore permuted reject_position

end PanZk.Zkvm.CycleRenewPcsLinks
