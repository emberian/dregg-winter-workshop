import PanZk.Authmesh.Pool5JoinSplitEvmPortsLayout

/-!
# JSP2 six-round checkpoints

The two halves of a full permutation use rounds 0–11 and 12–23 respectively.
TurboSHAKE uses only the latter half. We compose each pair of six-round checks
on the lanes selected by the emitter and reuse the JSP1 soundness theorem.
-/

namespace PanZk.Authmesh.Pool5JoinSplitEvm.Ports

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabKeccak
open PanZk.Authmesh.Keccak256Slab

set_option autoImplicit false

theorem quarterWordCount_eq : quarterWordCount = 6176 := by decide

private theorem quarter_old {s off : Nat} (ho : off ∈ portOffsets s) (j : Nat) :
    off ∈ quarterOffsets s ∧ quarterIndex s off j = portIndex s off j := by
  by_cases h : s < kCount
  · simp [portOffsets, h] at ho
    rcases ho with rfl | rfl | rfl <;> simp [quarterOffsets, h, quarterIndex]
  · simp [portOffsets, h] at ho
    rcases ho with rfl | rfl <;> simp [quarterOffsets, h, quarterIndex]

theorem quarterIndex_bounds {s off j : Nat} (hs : s < kCount + evmJsTsSlots)
    (ho : off ∈ quarterOffsets s) (hj : j < 25) :
    zeroWord ≤ quarterIndex s off j ∧ quarterIndex s off j < quarterWordCount := by
  have hw : zeroWord ≤ wordCount := by decide
  unfold quarterWordCount
  by_cases old : off ∈ portOffsets s
  · rw [(quarter_old old j).2]
    have := portIndex_bounds hs old hj
    omega
  by_cases hk : s < kCount
  · simp [portOffsets, quarterOffsets, hk] at ho old
    have : off = 150 ∨ off = 450 := by omega
    rcases this with rfl | rfl <;> simp [quarterIndex, hk] <;> omega
  · simp [portOffsets, quarterOffsets, hk] at ho old
    have : off = 150 := by omega
    subst off
    simp [quarterIndex, hk]
    omega

/-- Every word in the extended port region is read, including each new
checkpoint. The old part of this region has exactly the JSP1 addresses. -/
theorem quarterIndex_range (i : Nat) :
    (∃ s, s < kCount + evmJsTsSlots ∧ ∃ off ∈ quarterOffsets s, ∃ j, j < 25 ∧
      quarterIndex s off j = i) ↔ zeroWord ≤ i ∧ i < quarterWordCount := by
  constructor
  · rintro ⟨s, hs, off, ho, j, hj, rfl⟩
    exact quarterIndex_bounds hs ho hj
  rintro ⟨hl, hu⟩
  by_cases old : i < wordCount
  · obtain ⟨s, hs, off, ho, j, hj, rfl⟩ := (portIndex_range i).mpr ⟨hl, old⟩
    exact ⟨s, hs, off, (quarter_old ho j).1, j, hj, (quarter_old ho j).2⟩
  by_cases hk : i < wordCount + 50 * kCount
  · let s := (i - wordCount) / 50
    have hs : s < kCount := by unfold s; omega
    have hb : wordCount + 50 * s ≤ i ∧ i < wordCount + 50 * s + 50 := by unfold s; omega
    refine ⟨s, by omega, ?_⟩
    by_cases h : i < wordCount + 50 * s + 25
    · refine ⟨150, by simp [quarterOffsets, hs], i - (wordCount + 50 * s), by omega, ?_⟩
      simp [quarterIndex, hs]
      omega
    · refine ⟨450, by simp [quarterOffsets, hs], i - (wordCount + 50 * s + 25), by omega, ?_⟩
      simp [quarterIndex]
      omega
  · unfold quarterWordCount at hu
    let s := kCount + (i - (wordCount + 50 * kCount)) / 25
    have hs : ¬ s < kCount := by unfold s; omega
    refine ⟨s, by unfold s; omega, 150, by simp [quarterOffsets, hs],
      (i - (wordCount + 50 * kCount)) % 25, by omega, ?_⟩
    simp [quarterIndex, hs]
    unfold s
    omega

/-- `first` is an absolute round number in Keccak-f[1600]. -/
def sixRounds (first : Nat) (v : Nat → BitVec 64) : Nat → BitVec 64 :=
  (List.range 6).foldl (fun st k => keccakRoundBV (rcF (first + k)) st) v

private theorem sixRounds_congr (first : Nat) {a b : Nat → BitVec 64}
    (h : ∀ j, j < 25 → a j = b j) (i : Nat) (hi : i < 25) :
    sixRounds first a i = sixRounds first b i := by
  unfold sixRounds
  generalize List.range 6 = ks
  induction ks generalizing a b with
  | nil => exact h i hi
  | cons k ks ih =>
    simp only [List.foldl_cons]
    exact ih fun j _ => keccakRoundBV_congr _ h j

private theorem splitFirst (v : Nat → BitVec 64) :
    keccakFRounds 12 v = sixRounds 6 (sixRounds 0 v) := by
  unfold keccakFRounds sixRounds
  rw [show List.range 12 = List.range 6 ++ (List.range 6).map (6 + ·) by decide,
    List.foldl_append, List.foldl_map]
  simp only [Nat.zero_add]

private theorem splitLast (v : Nat → BitVec 64) :
    keccakP12 v = sixRounds 18 (sixRounds 12 v) := by
  unfold keccakP12 keccakRounds sixRounds
  rw [show List.range 12 = List.range 6 ++ (List.range 6).map (6 + ·) by decide,
    List.foldl_append, List.foldl_map]
  rfl

/-- Two adjacent six-round transitions, checked on all 25 lanes. -/
def SixRoundPair (first : Nat) (src mid dst : Nat → BitVec 64) : Prop :=
  (∀ j, j < 25 → mid j = sixRounds first src j) ∧
  (∀ j, j < 25 → dst j = sixRounds (first + 6) mid j)

theorem SixRoundPair.compose {first : Nat} {src mid dst : Nat → BitVec 64}
    (h : SixRoundPair first src mid dst) (j : Nat) (hj : j < 25) :
    dst j = sixRounds (first + 6) (sixRounds first src) j :=
  (h.2 j hj).trans (sixRounds_congr _ h.1 j hj)

def QuarterEquations (table : Nat → BitVec 64) : Prop :=
  ∀ s, s < kCount + evmJsTsSlots →
    let state := fun off j => table (quarterIndex s off j)
    if s < kCount then
      SixRoundPair 0 (state 0) (state 150) (state 300) ∧
      SixRoundPair 12 (state 300) (state 450) (state 600)
    else
      SixRoundPair 12 (state 0) (state 150) (state 300)

theorem QuarterEquations.portEquations {table : Nat → BitVec 64}
    (h : QuarterEquations table) : PortEquations table := by
  intro s hs
  have hp := h s hs
  have in_eq := fun j => (quarter_old (s := s) (off := 0)
    (by unfold portOffsets; split <;> simp) j).2
  have mid_eq := fun j => (quarter_old (s := s) (off := 300)
    (by unfold portOffsets; split <;> simp) j).2
  by_cases hk : s < kCount
  · have out_eq := fun j => (quarter_old (s := s) (off := 600) (by simp [portOffsets, hk]) j).2
    simp only [ite_eq_left hk, in_eq, mid_eq, out_eq] at hp ⊢
    constructor
    · intro j hj
      rw [splitFirst]
      exact hp.1.compose j hj
    · intro j hj
      rw [splitLast]
      exact hp.2.compose j hj
  · simp only [ite_eq_right hk, in_eq, mid_eq] at hp ⊢
    intro j hj
    rw [splitLast]
    exact hp.compose j hj

/-- Only the table size changes in the glue circuit. Its constraints, public
addresses and public values are identical to JSP1. -/
theorem quarterCompact_sat_iff (c : SlabCircuit) (pubIo : List (BitVec 64))
    (table : Nat → BitVec 64) :
    (quarterCompact c).Sat pubIo table ↔ (compact c).Sat pubIo table := Iff.rfl

/-- JSP2 soundness given `QuarterEquations`, the six-round Keccak checks that
the Rust coprocessor proves on the port words; no Lean theorem discharges
them. The input openings are the table's words from `48` and `400`. -/
theorem quarterCompact_sat_implies_valid
    (poolScope poolRoot nf0 nf1 cmOut0 cmOut1 cmOut2 pubAsset pubOut recipient memoHash :
      List (BitVec 64))
    (h1 : poolScope.length = 4) (h2 : poolRoot.length = 4) (h3 : nf0.length = 4)
    (h4 : nf1.length = 4) (h5 : cmOut0.length = 4) (h6 : cmOut1.length = 4)
    (h7 : cmOut2.length = 4) (h8 : pubAsset.length = 4) (h9 : pubOut.length = 4)
    (h10 : recipient.length = 4)
    (table : Nat → BitVec 64) (checkpoints : QuarterEquations table)
    (hsat : (quarterCompact logical).Sat
      (mkEvmJsPubIo poolScope poolRoot nf0 nf1 cmOut0 cmOut1 cmOut2 pubAsset pubOut recipient
        memoHash) table) :
    ∃ V : ValidPool5JoinSplitEvm depth poolScope poolRoot nf0 nf1 cmOut0 cmOut1 cmOut2 pubAsset
      pubOut recipient memoHash,
      EvmJsInputAt table 48 V.in0 ∧ EvmJsInputAt table 400 V.in1 := by
  exact compact_sat_implies_valid poolScope poolRoot nf0 nf1 cmOut0 cmOut1 cmOut2 pubAsset
    pubOut recipient memoHash h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 table
    ((portEquations_iff table).mp checkpoints.portEquations)
    ((quarterCompact_sat_iff _ _ _).mp hsat)

end PanZk.Authmesh.Pool5JoinSplitEvm.Ports

open PanZk.Authmesh.Pool5JoinSplitEvm.Ports in
#assert_std_axioms quarterWordCount_eq quarterIndex_range QuarterEquations.portEquations
  quarterCompact_sat_implies_valid
