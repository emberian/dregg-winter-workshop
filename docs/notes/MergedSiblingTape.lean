import Std

/-!
For sorted draws x, each adjacent pair contributes a fork width d, the
bit length of x[i] XOR x[i-1]. Equal draws have width zero. After s right
shifts the two remain distinct iff d > s. The shifted draws remain sorted,
so #occupied nodes is one plus the number of distinct transitions.

Here we prove the arithmetic reduction from adjacent fork widths to the
exact sibling cursor and a fixed capacity, conditional on the occupancy
constraints of a nonempty binary tree. Sorting, extraction of fork widths
from transcript words, and the implementation of the Merkle hash are
separate obligations. The Rust regression exercises these on BinPcs.

Run with `cd panzk/lean && lean ../../docs/notes/MergedSiblingTape.lean`.
-/
namespace MergedSiblingTape

def transitions (ds : List Nat) (s : Nat) : Nat :=
  (ds.filter (fun d => s < d)).length

def active (ds : List Nat) (s : Nat) := 1 + transitions ds s

def extraParents (ds : List Nat) (s : Nat) : Nat :=
  (ds.map (fun d => d - (s + 1))).sum

def forksCursor (ds : List Nat) (s h : Nat) : Nat :=
  h + extraParents ds s - transitions ds s

/-- Count missing children, starting at the leaves. Each occupied parent
supplies two child positions, each occupied child fills one of those. -/
def missing (ds : List Nat) (s : Nat) : Nat → Nat
  | 0 => 0
  | h + 1 => 2 * active ds (s+1) - active ds s + missing ds (s+1) h

def occupiedParents (ds : List Nat) (s : Nat) : Nat → Nat
  | 0 => 0
  | h + 1 => active ds (s+1) + occupiedParents ds (s+1) h

structure Tree (ds : List Nat) (s h : Nat) : Prop where
  root : ∀ d ∈ ds, d ≤ s+h
  binary : ∀ i, s ≤ i → i < s+h → active ds i ≤ 2 * active ds (i+1)

theorem Tree.up {ds : List Nat} {s h : Nat} (t : Tree ds s (h+1)) :
    Tree ds (s+1) h := by
  constructor
  · intro d hd
    have := t.root d hd
    omega
  · intro i hi hj
    exact t.binary i (by omega) (by omega)

theorem step (ds : List Nat) (s : Nat) :
    extraParents ds s = transitions ds (s+1) + extraParents ds (s+1) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    by_cases b : s + 1 < d <;>
      simp [extraParents, transitions, b] at ih ⊢ <;> omega

theorem atRoot {ds : List Nat} {s : Nat} (t : Tree ds s 0) :
    active ds s = 1 ∧ extraParents ds s = 0 := by
  have r := t.root
  clear t
  induction ds with
  | nil => exact ⟨rfl, rfl⟩
  | cons d ds ih =>
    have hd := r d (by simp)
    have tail := ih (by intro e he; exact r e (by simp [he]))
    simp [active, transitions, extraParents, show ¬ s < d by omega,
          show d - (s+1) = 0 by omega] at tail ⊢
    exact tail

theorem count {ds : List Nat} {s h : Nat} (t : Tree ds s h) :
    missing ds s h + active ds s = occupiedParents ds s h + 1 ∧
    occupiedParents ds s h = h + extraParents ds s := by
  induction h generalizing s with
  | zero => simp [missing, occupiedParents, (atRoot t).1, (atRoot t).2]
  | succ h ih =>
    obtain ⟨a,b⟩ := ih t.up
    have := t.binary s (by omega) (by omega)
    rw [missing, occupiedParents]
    constructor
    · omega
    · rw [step ds s, b]
      unfold active
      omega

theorem exactCursor {ds : List Nat} {s h : Nat} (t : Tree ds s h) :
    forksCursor ds s h = missing ds s h := by
  obtain ⟨a,b⟩ := count t
  unfold forksCursor
  unfold active at a
  omega

theorem monotone (ds : List Nat) (s : Nat) : active ds (s+1) ≤ active ds s := by
  induction ds with
  | nil => exact Nat.le_refl _
  | cons d ds ih =>
    by_cases a : s < d <;> by_cases b : s+1 < d <;>
      simp [active, transitions, a, b] at ih ⊢ <;> omega

theorem width {ds : List Nat} {s h : Nat} (t : Tree ds s h) :
    active ds s ≤ 2^h := by
  induction h generalizing s with
  | zero => simp [(atRoot t).1]
  | succ h ih =>
    have := t.binary s (by omega) (by omega)
    have := ih t.up
    rw [Nat.pow_succ]
    omega

def limit (q : Nat) : Nat → Nat
  | 0 => 0
  | h+1 => min q (2^h) + limit q h

theorem parentsBound {ds : List Nat} {q s h : Nat} (t : Tree ds s h) (k : active ds s ≤ q) :
    occupiedParents ds s h ≤ limit q h := by
  induction h generalizing s with
  | zero => exact Nat.le_refl _
  | succ h ih =>
    have a := Nat.le_trans (monotone ds s) k
    rw [occupiedParents, limit]
    exact Nat.add_le_add (Nat.le_min.mpr ⟨a, width t.up⟩) (ih t.up a)

def capacity (q : Nat) : Nat → Nat
  | 0 => 0
  | h+1 => 1 + limit q h

theorem fits {ds : List Nat} {q s h : Nat} (t : Tree ds s h) (k : active ds s ≤ q) :
    forksCursor ds s h ≤ capacity q h := by
  rw [exactCursor t]
  cases h with
  | zero => exact Nat.le_refl _
  | succ h =>
    have a := monotone ds s
    have b := parentsBound t.up (Nat.le_trans a k)
    have c := (count t).1
    rw [occupiedParents] at c
    rw [capacity]
    omega

example : capacity 190 14 + capacity 190 12 = 2032 := by decide
example : forksCursor [0,1,2,0,1] 0 2 = 0 := by decide

end MergedSiblingTape
