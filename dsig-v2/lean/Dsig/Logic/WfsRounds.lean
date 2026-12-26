import Dsig.Logic.WfsSingleProof

/-!
# Rounds of the alternating fixpoint

A round applies the antimonotone operator twice. The count includes the round
that returns its argument.
-/

namespace Dsig.Logic.WfsSingleRank
open Dsig.Logic.WfsDualRank
set_option autoImplicit false

/-- The iterates of `Γ²` from the empty set. -/
def alternating (P : GroundProgram) : Nat → AtomSet
  | 0 => fun _ => false
  | i + 1 => gamma P (gamma P (alternating P i))

/-- Round `k` is the first that returns its argument. -/
def Rounds (P : GroundProgram) (k : Nat) : Prop :=
  0 < k ∧ SameSet (alternating P (k-1)) (alternating P k) ∧
  ∀ i, i + 1 < k → ¬ SameSet (alternating P i) (alternating P (i+1))

private theorem alternating_step (P : GroundProgram) :
    ∀ i, SubSet (alternating P i) (alternating P (i+1))
  | 0 => fun _ h => Bool.noConfusion h
  | i + 1 => gamma_anti P (gamma_anti P (alternating_step P i))

private theorem alternating_congr (P : GroundProgram) (i : Nat)
    (h : SameSet (alternating P i) (alternating P (i+1))) :
    SameSet (alternating P (i+1)) (alternating P (i+2)) :=
  gamma_congr P (gamma_congr P h)

theorem alternating_stable (P : GroundProgram) :
    SameSet (alternating P P.numAtoms) (alternating P (P.numAtoms + 1)) := by
  refine rising_stabilizes P.numAtoms _ (alternating_step P) ?_ (alternating_congr P)
  intro i a h
  cases i with
  | zero => exact Bool.noConfusion h
  | succ i => exact gamma_bounded P _ h

/-- The procedure stops after at most `n + 1` rounds. -/
theorem rounds_le (P : GroundProgram) : ∃ k, k ≤ P.numAtoms + 1 ∧ Rounds P k := by
  suffices ∀ m, SameSet (alternating P m) (alternating P (m+1)) → ∃ k, k ≤ m + 1 ∧ Rounds P k from
    this _ (alternating_stable P)
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro h
    by_cases hj : ∃ j, j < m ∧ SameSet (alternating P j) (alternating P (j+1))
    · obtain ⟨j, hlt, he⟩ := hj
      obtain ⟨k, hk, hr⟩ := ih j hlt he
      exact ⟨k, by omega, hr⟩
    · refine ⟨m+1, Nat.le_refl _, Nat.succ_pos m, h, ?_⟩
      intro i hi he
      exact hj ⟨i, by omega, he⟩

/-- When the procedure stops, it holds the true atoms of the model. -/
theorem rounds_model {P : GroundProgram} (hr : InRange P) {k : Nat} (h : Rounds P k) :
    SameSet (alternating P k) (wfsT P) := by
  obtain ⟨hk, he, _⟩ := h
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at he
  obtain ⟨_, least, _⟩ := (wfsSingleRank_gamma_iff hr _ _).mp ⟨_, modelRank_spec hr⟩
  have fixed := ((wfsSingleRank_gamma_iff hr _ _).mp ⟨_, modelRank_spec hr⟩).1
  have below : ∀ j, SubSet (alternating P j) (wfsT P) := by
    intro j
    induction j with
    | zero => exact fun _ h => Bool.noConfusion h
    | succ j ih => exact fun a ha => (fixed a).trans (gamma_anti P (gamma_anti P ih) a ha)
  have above := least (alternating P i) (fun a ha => (he a).trans ha)
  exact fun a => Bool.eq_iff_iff.mpr ⟨below _ a, fun ha => (he a).symm.trans (above a ha)⟩

/-- A fact at 0 followed by one rule per atom that negates the atom before. -/
def negChain (n : Nat) : GroundProgram :=
  ⟨n, ⟨0, [], []⟩ :: (List.range (n-1)).map (fun i => ⟨i+1, [], [i]⟩)⟩

theorem negChain_range {n : Nat} (hn : 0 < n) : InRange (negChain n) := by
  intro r hr
  simp only [negChain, List.mem_cons, List.mem_map, List.mem_range] at hr
  rcases hr with rfl | ⟨i, hi, rfl⟩
  · simp [negChain, hn]
  · simp [negChain]; omega

private theorem negChain_gamma (n : Nat) (J : AtomSet) (a : Nat) :
    gamma (negChain n) J a = true ↔ a < n ∧ (a = 0 ∨ ∃ b, a = b + 1 ∧ J b = false) := by
  rw [← gamma_fix (negChain n) J a, reductTp_iff]
  constructor
  · rintro ⟨ha, r, hr, he, _, hn⟩
    refine ⟨ha, ?_⟩
    simp only [negChain, List.mem_cons, List.mem_map, List.mem_range] at hr
    rcases hr with rfl | ⟨i, _, rfl⟩
    · exact Or.inl he.symm
    · exact Or.inr ⟨i, he.symm, hn i (by simp)⟩
  · rintro ⟨ha, rfl | ⟨b, rfl, hb⟩⟩
    · exact ⟨ha, ⟨0, [], []⟩, by simp [negChain], rfl, by simp, by simp⟩
    · have hb' : b < n - 1 := by omega
      exact ⟨ha, ⟨b+1, [], [b]⟩, by simp [negChain, hb'], rfl, by simp, by simp [hb]⟩

private theorem negChain_alternating (n i a : Nat) :
    alternating (negChain n) i a = true ↔ a < n ∧ a % 2 = 0 ∧ a < 2 * i := by
  induction i generalizing a with
  | zero => simp [alternating]
  | succ i ih =>
    have inner (b : Nat) (hb : b < n) : gamma (negChain n) (alternating (negChain n) i) b = false ↔
        b % 2 = 1 ∧ b < 2 * i + 1 := by
      rw [← Bool.not_eq_true, negChain_gamma]
      cases b with
      | zero => simp [hb]
      | succ c =>
        have hc := ih c
        constructor
        · intro h
          have : alternating (negChain n) i c = true := by
            cases ht : alternating (negChain n) i c with
            | true => rfl
            | false => exact False.elim (h ⟨hb, Or.inr ⟨c, rfl, ht⟩⟩)
          have := hc.mp this
          omega
        · rintro ⟨h1, h2⟩ ⟨_, h | ⟨d, hd, hf⟩⟩
          · omega
          · obtain rfl : c = d := by omega
            exact Bool.noConfusion (hf.symm.trans (hc.mpr ⟨by omega, by omega, by omega⟩))
    change gamma (negChain n) (gamma (negChain n) (alternating (negChain n) i)) a = true ↔ _
    rw [negChain_gamma]
    constructor
    · rintro ⟨ha, rfl | ⟨b, rfl, hb⟩⟩
      · omega
      · have := (inner b (by omega)).mp hb
        omega
    · rintro ⟨ha, he, hi⟩
      refine ⟨ha, ?_⟩
      cases a with
      | zero => exact Or.inl rfl
      | succ b => exact Or.inr ⟨b, rfl, (inner b (by omega)).mpr ⟨by omega, by omega⟩⟩

/-- The chain of `n - 1` negations takes `⌈n/2⌉ + 1` rounds. -/
theorem negChain_rounds (n : Nat) : Rounds (negChain n) ((n + 1) / 2 + 1) := by
  refine ⟨Nat.succ_pos _, ?_, ?_⟩
  · intro a
    rw [Bool.eq_iff_iff, negChain_alternating, negChain_alternating]
    omega
  · intro i hi he
    have := he (2 * i)
    rw [Bool.eq_iff_iff, negChain_alternating, negChain_alternating] at this
    omega

/-- On this chain, too, the only certificate has all `n` ranks: atoms at even
positions are true, the others are false, and the rank of atom `i` is `i`. -/
theorem negChain_tight {n : Nat} (hn : 0 < n) :
    (∃ t f rank, SingleRankCert (negChain n) t f rank) ∧
    ∀ t f rank, SingleRankCert (negChain n) t f rank →
      ∀ i, i < n → t i = decide (i % 2 = 0) ∧ f i = decide (i % 2 = 1) ∧ rank i = i := by
  refine ⟨⟨_, _, _, modelRank_spec (negChain_range hn)⟩, ?_⟩
  intro t f rank h
  have ruleOf {r : GroundRule} {i : Nat} (hr : r ∈ (negChain n).rules) (he : r.head = i+1) :
      r = ⟨i+1, [], [i]⟩ := by
    simp only [negChain, List.mem_cons, List.mem_map, List.mem_range] at hr
    rcases hr with rfl | ⟨j, _, rfl⟩
    · cases he
    · obtain rfl : j = i := Nat.succ.inj he
      rfl
  have mem {i : Nat} (hi : i + 1 < n) : (⟨i+1, [], [i]⟩ : GroundRule) ∈ (negChain n).rules := by
    have : i < n - 1 := by omega
    simp [negChain, this]
  have values (i : Nat) (hi : i < n) : t i = decide (i % 2 = 0) ∧ f i = decide (i % 2 = 1) := by
    induction i with
    | zero =>
      have ht := h.closed_t ⟨0, [], []⟩ (by simp [negChain]) (by simp) (by simp)
      refine ⟨ht, ?_⟩
      cases hf : f 0 with
      | false => rfl
      | true => exact False.elim (h.disjoint 0 hi ⟨ht, hf⟩)
    | succ i ih =>
      obtain ⟨ht, hf⟩ := ih (by omega)
      by_cases even : i % 2 = 0
      · have ti : t i = true := by simp [ht, even]
        have odd : (i+1) % 2 = 1 := by omega
        have nt : t (i+1) = false := by
          cases hh : t (i+1) with
          | false => rfl
          | true =>
            obtain ⟨r, hr, he, _, hneg⟩ := h.t_rank _ hh
            obtain rfl := ruleOf hr he
            exact False.elim (h.disjoint i (by change i < n; omega) ⟨ti, (hneg i (by simp)).1⟩)
        have hf' : f (i+1) = true := by
          cases hh : f (i+1) with
          | true => rfl
          | false =>
            obtain ⟨r, hr, he, hneg, _⟩ := h.u_rank (i+1) hi nt hh
            obtain rfl := ruleOf hr he
            exact Bool.noConfusion (ti.symm.trans (hneg i (by simp)))
        exact ⟨by simp [nt, odd], by simp [hf', odd]⟩
      · have fi : f i = true := by simp only [hf, decide_eq_true_eq]; omega
        have zero : (i+1) % 2 = 0 := by omega
        have ht' : t (i+1) = true := h.closed_t _ (mem hi) (by simp) (by simp [fi])
        have hf' : f (i+1) = false := by
          cases hh : f (i+1) with
          | false => rfl
          | true => exact False.elim (h.disjoint _ hi ⟨ht', hh⟩)
        exact ⟨by simp [ht', zero], by simp [hf', zero]⟩
  have step (i : Nat) (hi : i+1 < n) : rank i < rank (i+1) := by
    obtain ⟨ht, hf⟩ := values (i+1) hi
    by_cases even : (i+1) % 2 = 0
    · obtain ⟨r, hr, he, _, hneg⟩ := h.t_rank (i+1) (by simp [ht, even])
      obtain rfl := ruleOf hr he
      exact (hneg i (by simp)).2
    · have hf' : f (i+1) = true := by simp only [hf, decide_eq_true_eq]; omega
      rcases h.f_unfounded (i+1) hf' _ (mem hi) rfl with ⟨b, hb, _⟩ | ⟨c, hc, _, hlt⟩
      · simp at hb
      · obtain rfl : c = i := by simpa using hc
        exact hlt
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
  exact ⟨(values i hi).1, (values i hi).2, by omega⟩

#assert_std_axioms rounds_le rounds_model negChain_rounds negChain_tight

end Dsig.Logic.WfsSingleRank
