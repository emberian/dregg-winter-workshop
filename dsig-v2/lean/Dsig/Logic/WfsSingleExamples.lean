import Dsig.Logic.WfsSingleProof
import Dsig.Tooth

/-! # The undefined test, positive ties, negative cycles and the rank bound -/

namespace Dsig.Logic.WfsSingleRank
open Dsig.Logic.WfsDualRank
set_option autoImplicit false

def selfLoop : GroundProgram := ⟨1, [⟨0, [0], []⟩]⟩

/-- Without test 3, an undefined atom can justify itself. -/
#tooth selfLoop_needs_u_rank :
    DecidedCert selfLoop (fun _ => false) (fun _ => false) (fun _ => 0) ∧
    (¬ ∃ rank, SingleRankCert selfLoop (fun _ => false) (fun _ => false) rank) ∧
    SingleRankCert selfLoop (fun _ => false) (fun a => decide (a < 1)) (fun _ => 0) := by
  refine ⟨?_, ?_, ?_⟩
  · constructor <;> simp [selfLoop]
  · rintro ⟨rank, h⟩
    obtain ⟨r, hr, _, _, hp⟩ := h.u_rank 0 (by decide) rfl rfl
    have he : r = ⟨0, [0], []⟩ := List.mem_singleton.mp hr
    subst r
    exact Nat.lt_irrefl _ (hp 0 (by simp)).2
  · refine ⟨?_, ?_⟩
    · constructor <;> simp [selfLoop]
    · simp [selfLoop]

/-- Both atoms in a positive cycle are false. They must share a rank. -/
#tooth positiveCycle_forces_false :
    SingleRankCert circularAdminProgram (fun _ => false) (fun a => decide (a < 2)) (fun _ => 0) ∧
    ∀ t f rank, SingleRankCert circularAdminProgram t f rank →
      t 0 = false ∧ f 0 = true ∧ t 1 = false ∧ f 1 = true ∧ rank 0 = rank 1 := by
  constructor
  · refine ⟨?_, ?_⟩
    · constructor <;> simp [circularAdminProgram]
    · simp [circularAdminProgram]
  · intro t f rank h
    obtain ⟨ht, hf⟩ := (wfsSingleRank_iff circularAdminProgram_wf t f).mp ⟨_, h⟩
    have f0 : f 0 = true := (hf 0).trans (by decide)
    have f1 : f 1 = true := (hf 1).trans (by decide)
    refine ⟨(ht 0).trans (by decide), f0, (ht 1).trans (by decide), f1, ?_⟩
    have h0 := h.f_unfounded 0 f0 ⟨0, [1], []⟩ (by decide) rfl
    have h1 := h.f_unfounded 1 f1 ⟨1, [0], []⟩ (by decide) rfl
    simp [f0, f1] at h0 h1
    exact Nat.le_antisymm h1 h0

/-- Negation alone can sustain an undefined pair. A choice of either
winner would require incompatible strict inequalities. -/
#tooth negativeCycle_forces_undefined :
    SingleRankCert evenNegCycleProgram (fun _ => false) (fun _ => false) (fun _ => 0) ∧
    ∀ t f rank, SingleRankCert evenNegCycleProgram t f rank →
      t 0 = false ∧ f 0 = false ∧ t 1 = false ∧ f 1 = false := by
  constructor
  · refine ⟨?_, ?_⟩
    · constructor <;> simp [evenNegCycleProgram]
    · intro a ha _ _
      change a < 2 at ha
      rcases show a = 0 ∨ a = 1 by omega with rfl | rfl <;> simp [evenNegCycleProgram]
  · intro t f rank h
    obtain ⟨ht, hf⟩ := (wfsSingleRank_iff evenNegCycleProgram_wf t f).mp ⟨_, h⟩
    exact ⟨(ht 0).trans (by decide), (hf 0).trans (by decide),
      (ht 1).trans (by decide), (hf 1).trans (by decide)⟩

/-- A fact at 0 followed by one implication from each atom to its successor. -/
def factChain (n : Nat) : GroundProgram :=
  ⟨n, ⟨0, [], []⟩ :: (List.range (n-1)).map (fun i => ⟨i+1, [i], []⟩)⟩

theorem factChain_wf {n : Nat} (hn : 0 < n) (bound : n < 2^32) : (factChain n).WF := by
  refine ⟨hn, bound, ?_⟩
  intro r hr
  simp only [factChain, List.mem_cons, List.mem_map, List.mem_range] at hr
  rcases hr with rfl | ⟨i, hi, rfl⟩
  · simp [factChain, hn]
  · simp [factChain]; omega

/-- Every one of the n levels is necessary in this certificate format.
On the chain the only admissible rank at position i is i itself. -/
theorem factChain_tight {n : Nat} (hn : 0 < n) (bound : n < 2^32) :
    (∃ t f rank, SingleRankCert (factChain n) t f rank) ∧
    ∀ t f rank, SingleRankCert (factChain n) t f rank → ∀ i, i < n → t i = true ∧ rank i = i := by
  refine ⟨⟨_, _, _, (canonicalRanks_spec (factChain_wf hn bound)).2⟩, ?_⟩
  intro t f rank h
  have allTrue (i : Nat) (hi : i < n) : t i = true := by
    induction i with
    | zero => exact h.closed_t ⟨0, [], []⟩ (by simp [factChain]) (by simp) (by simp)
    | succ i ih =>
      have hi' : i < n-1 := by omega
      exact h.closed_t ⟨i+1, [i], []⟩ (by simp [factChain, hi']) (by simp [ih (by omega)]) (by simp)
  have step (i : Nat) (hi : i+1 < n) : rank i < rank (i+1) := by
    obtain ⟨r, hr, he, hp, _⟩ := h.t_rank (i+1) (allTrue _ hi)
    simp only [factChain, List.mem_cons, List.mem_map, List.mem_range] at hr
    rcases hr with rfl | ⟨j, _, rfl⟩
    · cases he
    · have eq : j = i := Nat.succ.inj he
      subst j
      exact (hp i (by simp)).2
  have dist (i j : Nat) (hij : i ≤ j) (hj : j < n) : rank i + j ≤ rank j + i := by
    induction hij with
    | refl => exact Nat.le_refl _
    | @step j _ ih =>
      change rank i + (j+1) ≤ rank (j+1) + i
      have := step j hj
      have := ih (by omega)
      omega
  intro i hi
  have := dist 0 i (Nat.zero_le i) hi
  have := dist i (n-1) (by omega) (by omega)
  have hlast : rank (n-1) < n := h.bounded_rank _ (show n-1 < n by omega)
  exact ⟨allTrue i hi, by omega⟩

#assert_std_axioms selfLoop_needs_u_rank positiveCycle_forces_false negativeCycle_forces_undefined
  factChain_tight

end Dsig.Logic.WfsSingleRank
