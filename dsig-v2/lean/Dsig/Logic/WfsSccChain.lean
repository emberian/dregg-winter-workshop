import Dsig.Logic.WfsRounds
import Dsig.Logic.WfsSingleSize

/-! A linear number of alternating rounds within one dependency component. -/
namespace Dsig.Logic.WfsSingleRank
open Dsig.Logic.WfsDualRank
set_option autoImplicit false

/-- Atom zero is the guard. Atom i+1 is cᵢ. -/
def singleSccChain (k : Nat) : GroundProgram :=
  ⟨k+1, ⟨0,[0],[]⟩ :: ⟨0,[k,0],[]⟩ ::
    ((List.range k).map (fun i => ⟨i+1,[],[i]⟩) ++
     (List.range k).map (fun i => ⟨i+1,[0],[]⟩))⟩

theorem singleSccChain_range (k : Nat) : InRange (singleSccChain k) := by
  intro r hr
  simp only [singleSccChain, List.mem_cons, List.mem_append, List.mem_map, List.mem_range] at hr
  rcases hr with rfl | rfl | ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩ <;> simp [singleSccChain] <;> omega

/-- Dependency edges go from the conclusion to a premise of either sign. -/
inductive Depends (P : GroundProgram) : Nat → Nat → Prop
  | edge (r : GroundRule) (hr : r ∈ P.rules) (b : Nat) (hb : b ∈ r.pos ∨ b ∈ r.neg) :
      Depends P r.head b
  | trans {a b c} : Depends P a b → Depends P b c → Depends P a c

/-- Even self-reachability uses a nonempty path. -/
theorem singleSccChain_stronglyConnected (k : Nat) (a b : Nat)
    (ha : a < (singleSccChain k).numAtoms) (hb : b < (singleSccChain k).numAtoms) :
    Depends (singleSccChain k) a b := by
  change a < k + 1 at ha
  change b < k + 1 at hb
  have back : Depends (singleSccChain k) a 0 := by
    cases a with
    | zero => exact .edge ⟨0,[0],[]⟩ (by simp [singleSccChain]) _ (by simp)
    | succ i =>
      have hi : i < k := by omega
      exact .edge ⟨i+1,[0],[]⟩ (by simp [singleSccChain,hi]) _ (by simp)
  apply back.trans
  suffices ∀ j, j ≤ k → Depends (singleSccChain k) 0 (k-j) by
    simpa [show k - (k-b) = b by omega] using this (k-b) (by omega)
  intro j
  induction j with
  | zero => exact fun _ => .edge ⟨0,[k,0],[]⟩ (by simp [singleSccChain]) _ (by simp)
  | succ j ih =>
    intro hj
    have lt : k-(j+1) < k := by omega
    have h := ih (by omega)
    rw [show k-j = k-(j+1)+1 by omega] at h
    exact h.trans (.edge ⟨k-(j+1)+1,[],[k-(j+1)]⟩ (by simp [singleSccChain,lt]) _ (by simp))

/-- Neither rule for the guard can introduce it in the least reduct model. -/
theorem singleSccChain_guard (k : Nat) (J : AtomSet) : gamma (singleSccChain k) J 0 = false := by
  have sub : SubSet (gamma (singleSccChain k) J) (fun a => decide (a ≠ 0)) := by
    apply gamma_least
    intro a ha
    obtain ⟨_, r, hr, rfl, hp, _⟩ := reductTp_iff.mp ha
    simp only [singleSccChain, List.mem_cons, List.mem_append, List.mem_map, List.mem_range] at hr
    rcases hr with rfl | rfl | ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩
    · exact hp 0 (by simp)
    · exact hp 0 (by simp)
    · simp
    · simp
  exact Bool.eq_false_iff.mpr (fun h => Bool.noConfusion (sub 0 h))

private theorem spine (k : Nat) (J : AtomSet) (i : Nat) :
    gamma (singleSccChain k) J (i+1) = true ↔ i < k ∧ J i = false := by
  rw [← gamma_fix _ J _, reductTp_iff]
  constructor
  · rintro ⟨ha,r,hr,he,hp,hn⟩
    simp only [singleSccChain, List.mem_cons, List.mem_append, List.mem_map, List.mem_range] at hr
    rcases hr with rfl | rfl | ⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩
    · cases he
    · cases he
    · obtain rfl := Nat.succ.inj he
      exact ⟨hj, hn _ (by simp)⟩
    · exact Bool.noConfusion ((singleSccChain_guard _ _).symm.trans (hp 0 (by simp)))
  · rintro ⟨hi,hj⟩
    exact ⟨Nat.succ_lt_succ hi, ⟨i+1,[],[i]⟩, by simp [singleSccChain,hi], rfl,
      by simp, by simp [hj]⟩

theorem singleSccChain_iterate (k i a : Nat) :
    alternating (singleSccChain k) i a = true ↔ a ≤ k ∧ a % 2 = 1 ∧ a ≤ 2*i := by
  induction i generalizing a with
  | zero => simp [alternating]; omega
  | succ i ih =>
    rw [alternating]
    match a with
    | 0 => simp [singleSccChain_guard]
    | 1 => simp [spine, singleSccChain_guard]; omega
    | a+2 =>
      rw [spine, ← Bool.not_eq_true, spine, ← Bool.not_eq_true, ih]
      omega

theorem singleSccChain_rounds (k : Nat) : Rounds (singleSccChain k) ((k+1)/2 + 1) := by
  refine ⟨Nat.succ_pos _, ?_, ?_⟩
  · intro a
    rw [Bool.eq_iff_iff, singleSccChain_iterate, singleSccChain_iterate]
    omega
  · intro i hi he
    have := he (2*i+1)
    rw [Bool.eq_iff_iff, singleSccChain_iterate, singleSccChain_iterate] at this
    omega

/-- The guard consumes rank zero. The spine consumes every remaining rank. -/
theorem singleSccChain_tight (k : Nat) :
    (∃ t f rank, SingleRankCert (singleSccChain k) t f rank) ∧
    ∀ t f rank, SingleRankCert (singleSccChain k) t f rank →
      ∀ i, i ≤ k → rank i = i := by
  have hr := singleSccChain_range k
  refine ⟨⟨_,_,_,modelRank_spec hr⟩, ?_⟩
  intro t f rank h
  obtain ⟨_, _, upper⟩ := (wfsSingleRank_gamma_iff hr t f).mp ⟨_,h⟩
  have fg : f 0 = true := (upper 0).trans (complGamma_iff.mpr ⟨Nat.succ_pos _, singleSccChain_guard _ _⟩)
  have tg : t 0 = false := Bool.eq_false_iff.mpr (fun ht => h.disjoint _ (h.bounded_f _ fg) ⟨ht,fg⟩)
  have step (i : Nat) (hi : i < k) : rank i < rank (i+1) := by
    have mem : (⟨i+1,[],[i]⟩ : GroundRule) ∈ (singleSccChain k).rules := by simp [singleSccChain,hi]
    have dec (j : Nat) (hj : j ≤ k) : f j = true ∨ t j = true := by
      induction j with
      | zero => exact .inl fg
      | succ j ih =>
        have hj' : j < k := by omega
        rcases ih (by omega) with hf | ht
        · exact .inr (h.closed_t ⟨j+1,[],[j]⟩ (by simp [singleSccChain,hj']) (by simp) (by simp [hf]))
        · exact .inl ((upper _).trans (complGamma_iff.mpr ⟨Nat.succ_lt_succ hj',
            Bool.eq_false_iff.mpr (by simp [spine,ht])⟩))
    rcases dec (i+1) hi with hf | ht
    · simpa using h.f_unfounded _ hf _ mem rfl |>.elim (by simp) (fun ⟨c,hc,_,hlt⟩ =>
        show rank i < rank (i+1) by simpa [show c = i from List.mem_singleton.mp hc] using hlt)
    · obtain ⟨r,hm,he,hp,hn⟩ := h.t_rank _ ht
      simp only [singleSccChain,List.mem_cons,List.mem_append,List.mem_map,List.mem_range] at hm
      rcases hm with rfl | rfl | ⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩
      · cases he
      · cases he
      · obtain rfl := Nat.succ.inj he
        exact (hn _ (by simp)).2
      · exact Bool.noConfusion (tg.symm.trans (hp 0 (by simp)).1)
  have dist (i j : Nat) (hij : i ≤ j) (hj : j ≤ k) : rank i + j ≤ rank j + i := by
    induction hij with
    | refl => exact Nat.le_refl _
    | @step j _ ih =>
      change rank i + (j+1) ≤ rank (j+1) + i
      have := step j hj
      have := ih (by omega)
      omega
  intro i hi
  have := dist 0 i (Nat.zero_le _) hi
  have := dist i k hi (Nat.le_refl _)
  have : rank k < k+1 := h.bounded_rank k (Nat.lt_succ_self k)
  omega

theorem singleSccChain_example :
    Rounds (singleSccChain 7) 5 ∧ Depends (singleSccChain 7) 0 2 :=
  ⟨singleSccChain_rounds 7, singleSccChain_stronglyConnected 7 0 2 (by decide) (by decide)⟩

#assert_std_axioms singleSccChain_stronglyConnected singleSccChain_guard singleSccChain_iterate
  singleSccChain_rounds singleSccChain_tight singleSccChain_example
end Dsig.Logic.WfsSingleRank
