import PanZk.Authmesh.Pool5JoinSplitEvmPorts

/-!
# The JSP1 port table

The address function and offsets below are those used by `encode`. We characterize
the physical words read by all 48 ports and relate the equations on these words to
the logical checkpoint predicate. Serialization and decoding are separate concerns.
-/

namespace PanZk.Authmesh.Pool5JoinSplitEvm.Ports

open Dsig.Compiler.SlabKeccak
open PanZk.Authmesh.Keccak256Slab

set_option autoImplicit false

theorem layout_sizes : kCount = 42 ∧ evmJsTsSlots = 6 ∧ wordCount = 3926 := by decide

private theorem physical_k {s r : Nat} (hs : s < kCount) (hr : r < 625) :
    physical (kBase s + r) =
      if r < 17 then kStart s + r
      else if r < 25 then
        if kSecond s then kStart (s - 1) + 42 + r else zeroWord
      else if 300 ≤ r && r < 325 then kStart s + 17 + (r - 300)
      else if 600 ≤ r then kStart s + 42 + (r - 600)
      else wordCount := by
  have h₀ : ¬kBase s + r < kBase 0 := by unfold kBase; omega
  have h₁ : kBase s + r < tBase 0 := by unfold tBase kBase; omega
  have hd : (kBase s + r - kBase 0) / 625 = s := by unfold kBase; omega
  have hm : (kBase s + r - kBase 0) % 625 = r := by unfold kBase; omega
  simp only [physical, ite_eq_right h₀, ite_eq_left h₁, hd, hm]

private theorem physical_t {s r : Nat} (hr : r < 325) :
    physical (tBase s + r) =
      if r < 17 then tStart s + r
      else if r < 25 then zeroWord
      else if 300 ≤ r then tStart s + 17 + (r - 300)
      else wordCount := by
  have h₀ : ¬tBase s + r < kBase 0 := by unfold tBase kBase; omega
  have h₁ : ¬tBase s + r < tBase 0 := by unfold tBase; omega
  have hd : (tBase s + r - tBase 0) / 325 = s := by unfold tBase; omega
  have hm : (tBase s + r - tBase 0) % 325 = r := by unfold tBase; omega
  simp only [physical, ite_eq_right h₀, ite_eq_right h₁, hd, hm]

/-- Within the logical permutation region, the only in-bounds addresses are
those of input, midpoint (full permutations only), and output lanes. -/
theorem k_in_bounds_iff {s r : Nat} (hs : s < kCount) (hr : r < 625) :
    physical (kBase s + r) < wordCount ↔
      r < 25 ∨ (300 ≤ r ∧ r < 325) ∨ 600 ≤ r := by
  rw [physical_k hs hr]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  unfold wordCount tStart kStart
  repeat' first | omega | split

theorem t_in_bounds_iff {s r : Nat} (hs : s < evmJsTsSlots) (hr : r < 325) :
    physical (tBase s + r) < wordCount ↔ r < 25 ∨ 300 ≤ r := by
  rw [physical_t hr]
  unfold wordCount tStart kStart
  repeat' first | omega | split

private theorem k_indices {s j : Nat} (hs : s < kCount) (hj : j < 25) :
    portIndex s 0 j = (if j < 17 then kStart s + j
      else if kSecond s then kStart (s - 1) + 42 + j else zeroWord) ∧
    portIndex s 300 j = kStart s + 17 + j ∧
    portIndex s 600 j = kStart s + 42 + j := by
  simp only [portIndex, ite_eq_left hs, Nat.add_assoc, Nat.zero_add]
  rw [physical_k hs (by omega), physical_k hs (by omega), physical_k hs (by omega)]
  simp only [ite_eq_left hj, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨by simp only [Nat.add_assoc], ?_, ?_⟩ <;> repeat' first | omega | split

private theorem t_indices {s j : Nat} (hs : kCount ≤ s) (hj : j < 25) :
    portIndex s 0 j = (if j < 17 then tStart (s - kCount) + j else zeroWord) ∧
    portIndex s 300 j = tStart (s - kCount) + 17 + j := by
  simp only [portIndex, ite_eq_right (Nat.not_lt.mpr hs), Nat.add_assoc, Nat.zero_add]
  rw [physical_t (by omega), physical_t (by omega)]
  simp only [ite_eq_left hj]
  refine ⟨trivial, ?_⟩
  repeat' first | omega | split

theorem portIndex_bounds {s off j : Nat} (hs : s < kCount + evmJsTsSlots)
    (ho : off ∈ portOffsets s) (hj : j < 25) :
    zeroWord ≤ portIndex s off j ∧ portIndex s off j < wordCount := by
  by_cases hk : s < kCount
  · obtain ⟨hin, hmid, hout⟩ := k_indices hk hj
    simp [portOffsets, hk] at ho
    rcases ho with rfl | rfl | rfl <;> simp only [hin, hmid, hout, wordCount, tStart, kStart]
    all_goals repeat' first | omega | split
  · obtain ⟨hin, hout⟩ := t_indices (Nat.le_of_not_lt hk) hj
    simp [portOffsets, hk] at ho
    rcases ho with rfl | rfl <;> simp only [hin, hout, wordCount, tStart, kStart]
    all_goals repeat' first | omega | split

/-- Exactly the five second blocks inherit the preceding output's capacity.
Every other capacity read refers to the single reserved word. -/
theorem capacity_index {s j : Nat}
    (hlo : 17 ≤ j) (hj : j < 25) :
    portIndex s 0 j = if s ∈ [1, 19, 37, 39, 41] then
      portIndex (s - 1) 600 j else zeroWord := by
  have hk := layout_sizes.1
  by_cases h : s < kCount
  · rw [(k_indices h hj).1, (k_indices (s := s - 1) (by omega) hj).2.2]
    simp [kSecond, depth, Nat.not_lt.mpr hlo]
    split <;> split <;> omega
  · rw [(t_indices (Nat.le_of_not_lt h) hj).1]
    simp [Nat.not_lt.mpr hlo]
    omega

/-- There are no unused words in the compact permutation region. -/
theorem portIndex_range (i : Nat) :
    (∃ s, s < kCount + evmJsTsSlots ∧ ∃ off ∈ portOffsets s, ∃ j, j < 25 ∧
      portIndex s off j = i) ↔ zeroWord ≤ i ∧ i < wordCount := by
  constructor
  · rintro ⟨s, hs, off, ho, j, hj, rfl⟩
    exact portIndex_bounds hs ho hj
  rintro ⟨hi, hu⟩
  by_cases hz : i = zeroWord
  · subst i
    exact ⟨0, by decide, 0, by decide, 17, by decide, by decide⟩
  by_cases h : i < kStart kCount
  · let s := (i - (zeroWord + 1)) / 67
    unfold kStart at h
    have hs : s < kCount := by unfold s; omega
    have hb : kStart s ≤ i ∧ i < kStart s + 67 := by unfold kStart s; omega
    refine ⟨s, by omega, ?_⟩
    by_cases hr : i < kStart s + 17
    · refine ⟨0, by simp [portOffsets, hs], i - kStart s, by omega, ?_⟩
      rw [(k_indices hs (by omega)).1, ite_eq_left (by omega)]
      omega
    by_cases hm : i < kStart s + 42
    · refine ⟨300, by simp [portOffsets, hs], i - (kStart s + 17), by omega, ?_⟩
      rw [(k_indices hs (by omega)).2.1]
      omega
    · refine ⟨600, by simp [portOffsets, hs], i - (kStart s + 42), by omega, ?_⟩
      rw [(k_indices hs (by omega)).2.2]
      omega
  · let s := kCount + (i - kStart kCount) / 42
    have hs : kCount ≤ s := by unfold s; omega
    have hb : tStart (s - kCount) ≤ i ∧ i < tStart (s - kCount) + 42 := by
      unfold tStart s
      omega
    unfold wordCount tStart at hu
    refine ⟨s, by unfold s; omega, ?_⟩
    by_cases hr : i < tStart (s - kCount) + 17
    · refine ⟨0, by simp [portOffsets, Nat.not_lt.mpr hs],
        i - tStart (s - kCount), by omega, ?_⟩
      rw [(t_indices hs (by omega)).1, ite_eq_left (by omega)]
      omega
    · refine ⟨300, by simp [portOffsets, Nat.not_lt.mpr hs],
        i - (tStart (s - kCount) + 17), by omega, ?_⟩
      rw [(t_indices hs (by omega)).2]
      omega

/-- Equations indexed by the JSP1 slot number and its emitted port addresses. -/
def PortEquations (table : Nat → BitVec 64) : Prop :=
  ∀ s, s < kCount + evmJsTsSlots →
    let state := fun off j => table (portIndex s off j)
    if s < kCount then
      (∀ j, j < 25 → state 300 j = keccakFRounds 12 (state 0) j) ∧
      (∀ j, j < 25 → state 600 j = keccakP12 (state 300) j)
    else
      ∀ j, j < 25 → state 300 j = keccakP12 (state 0) j

theorem portEquations_iff (table : Nat → BitVec 64) :
    PortEquations table ↔ Checkpoints (table ∘ physical) := by
  constructor
  · intro h
    constructor
    · intro s hs
      simpa only [portIndex, ite_eq_left hs, Nat.add_zero, Function.comp_apply] using
        h s (by omega)
    · intro s hs
      have hk : ¬ kCount + s < kCount := by omega
      simpa only [portIndex, ite_eq_right hk, Nat.add_zero, Nat.add_sub_cancel_left,
        Function.comp_apply] using h (kCount + s) (by omega)
  · intro h s hs
    by_cases hk : s < kCount
    · simpa only [portIndex, ite_eq_left hk, Nat.add_zero, Function.comp_apply] using h.1 s hk
    · simpa only [portIndex, ite_eq_right hk, Nat.add_zero, Function.comp_apply] using
        h.2 (s - kCount) (by omega)

/-- Although Keccak states are total functions on naturals, only the 25
emitted lanes of each state can affect the checkpoint equations. -/
theorem PortEquations.transfer {a b : Nat → BitVec 64} (ha : PortEquations a)
    (he : ∀ s, s < kCount + evmJsTsSlots → ∀ off ∈ portOffsets s, ∀ j, j < 25 →
      a (portIndex s off j) = b (portIndex s off j)) : PortEquations b := by
  intro s hs
  have h := ha s hs
  have input := he s hs 0 (by unfold portOffsets; split <;> simp)
  have mid := he s hs 300 (by unfold portOffsets; split <;> simp)
  by_cases hk : s < kCount
  · simp only [ite_eq_left hk] at h ⊢
    have out := he s hs 600 (by simp [portOffsets, hk])
    exact ⟨fun j hj => (mid j hj).symm.trans ((h.1 j hj).trans
      (keccakFRounds_congr input 12 j hj)),
      fun j hj => (out j hj).symm.trans ((h.2 j hj).trans (keccakRounds_congr mid 12 j hj))⟩
  · simp only [ite_eq_right hk] at h ⊢
    exact fun j hj => (mid j hj).symm.trans ((h j hj).trans (keccakRounds_congr input 12 j hj))

theorem checkpoints_congr {a b : Nat → BitVec 64}
    (he : ∀ i, zeroWord ≤ i → i < wordCount → a i = b i) :
    Checkpoints (a ∘ physical) ↔ Checkpoints (b ∘ physical) := by
  rw [← portEquations_iff, ← portEquations_iff]
  constructor <;> intro h <;> apply h.transfer <;> intro s hs off ho j hj
  all_goals
    obtain ⟨hl, hu⟩ := portIndex_bounds hs ho hj
    first | exact he _ hl hu | exact (he _ hl hu).symm

end PanZk.Authmesh.Pool5JoinSplitEvm.Ports

open PanZk.Authmesh.Pool5JoinSplitEvm.Ports in
#assert_std_axioms layout_sizes k_in_bounds_iff t_in_bounds_iff capacity_index portIndex_range
  portEquations_iff checkpoints_congr
