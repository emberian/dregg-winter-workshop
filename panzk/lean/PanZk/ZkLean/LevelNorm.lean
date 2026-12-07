/-
# PanZk.ZkLean.LevelNorm — a complete decision procedure for universe-level `≤` and `≡`

A level denotes a function of its parameters: `eval σ` with `imax u v = 0` when `v = 0` and
`max u v` otherwise. `Level.leq u v` decides `∀ σ, eval σ u ≤ eval σ v` exactly
(`leq_iff`), so `Level.equiv` decides semantic equality (`equiv_iff`) and every algebraic law of
`max`, `succ`, `imax` (associativity, absorption, distribution, the `imax` laws) holds as an
instance of arithmetic.

Procedure. For each set `Z` of the parameters occurring in `u` and `v`, read the parameters in
`Z` as `0` and every other parameter `p` as `τ p + 1` (the `= 0` / `≥ 1` case split). Under that
reading every `imax` resolves statically, and a level normalizes (`norm`) to
`max c (τ p₁ + k₁) … (τ pₙ + kₙ)` with every `kᵢ ≥ 1`. For such forms `a ≤ b` holds at all `τ`
iff `a.c ≤ b` at `τ = 0` and every term `τ p + k` of `a` is dominated by a term `τ p + l` of `b`
with `k ≤ l` (`nfLeq_sound`, `nfLeq_complete`).
-/
import PanZk.ZkLean.Syntax

namespace PanZk.ZkLean

set_option autoImplicit false

namespace Level

/-- The value of a level under a parameter assignment. -/
def eval (σ : Nat → Nat) : Level → Nat
  | .zero => 0
  | .succ l => eval σ l + 1
  | .max a b => Max.max (eval σ a) (eval σ b)
  | .imax a b => if eval σ b = 0 then 0 else Max.max (eval σ a) (eval σ b)
  | .param n => σ n

theorem eval_congr : ∀ (l : Level) (σ σ' : Nat → Nat), (∀ p ∈ params l, σ p = σ' p) →
    eval σ l = eval σ' l
  | .zero, _, _, _ => rfl
  | .succ l, σ, σ', h => by simp [eval, eval_congr l σ σ' (by simpa [params] using h)]
  | .max a b, σ, σ', h => by
      simp only [params, List.mem_append] at h
      simp [eval, eval_congr a σ σ' (fun p hp => h p (.inl hp)), eval_congr b σ σ' (fun p hp => h p (.inr hp))]
  | .imax a b, σ, σ', h => by
      simp only [params, List.mem_append] at h
      simp [eval, eval_congr a σ σ' (fun p hp => h p (.inl hp)), eval_congr b σ σ' (fun p hp => h p (.inr hp))]
  | .param n, σ, σ', h => by simpa [eval, params] using h

theorem eval_mono : ∀ (l : Level) (σ σ' : Nat → Nat), (∀ p, σ p ≤ σ' p) → eval σ l ≤ eval σ' l
  | .zero, _, _, _ => Nat.le_refl _
  | .succ l, σ, σ', h => by simp [eval]; exact eval_mono l σ σ' h
  | .max a b, σ, σ', h => by
      have := eval_mono a σ σ' h; have := eval_mono b σ σ' h
      simp only [eval]; omega
  | .imax a b, σ, σ', h => by
      have := eval_mono a σ σ' h; have := eval_mono b σ σ' h
      simp only [eval]; split <;> split <;> omega
  | .param n, σ, σ', h => h n

/-! ## Normal forms under a zero set -/

/-- `max c (τ p₁ + k₁) … (τ pₙ + kₙ)`. -/
structure NF where
  c : Nat
  xs : List (Nat × Nat)
  deriving DecidableEq, Repr

def termsMax (τ : Nat → Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (p, k) :: xs => Max.max (τ p + k) (termsMax τ xs)

def NF.eval (τ : Nat → Nat) (n : NF) : Nat := Max.max n.c (termsMax τ n.xs)

def shiftTerms (xs : List (Nat × Nat)) : List (Nat × Nat) := xs.map (fun pk => (pk.1, pk.2 + 1))

/-- Normalize `l` reading parameters in `Z` as `0` and the others as `τ p + 1`. -/
def norm (Z : List Nat) : Level → NF
  | .zero => ⟨0, []⟩
  | .succ l => let n := norm Z l; ⟨n.c + 1, shiftTerms n.xs⟩
  | .max a b => let na := norm Z a; let nb := norm Z b; ⟨Max.max na.c nb.c, na.xs ++ nb.xs⟩
  | .imax a b =>
    let na := norm Z a; let nb := norm Z b
    if nb.c = 0 ∧ nb.xs = [] then ⟨0, []⟩ else ⟨Max.max na.c nb.c, na.xs ++ nb.xs⟩
  | .param p => if p ∈ Z then ⟨0, []⟩ else ⟨0, [(p, 1)]⟩

/-- The assignment the pair `(Z, τ)` stands for. -/
def sig (Z : List Nat) (τ : Nat → Nat) (p : Nat) : Nat := if p ∈ Z then 0 else τ p + 1

theorem termsMax_le_iff (τ : Nat → Nat) (m : Nat) : ∀ xs : List (Nat × Nat),
    termsMax τ xs ≤ m ↔ ∀ pk ∈ xs, τ pk.1 + pk.2 ≤ m
  | [] => by simp [termsMax]
  | (p, k) :: xs => by
      simp only [termsMax, Nat.max_le, termsMax_le_iff τ m xs, List.mem_cons, forall_eq_or_imp]

theorem le_termsMax (τ : Nat → Nat) : ∀ (xs : List (Nat × Nat)) (pk : Nat × Nat), pk ∈ xs →
    τ pk.1 + pk.2 ≤ termsMax τ xs
  | [], _, h => by simp at h
  | (p, k) :: xs, pk, h => by
      simp only [List.mem_cons] at h
      rcases h with rfl | h
      · simp [termsMax]; omega
      · have := le_termsMax τ xs pk h; simp only [termsMax]; omega

theorem termsMax_append (τ : Nat → Nat) : ∀ xs ys : List (Nat × Nat),
    termsMax τ (xs ++ ys) = Max.max (termsMax τ xs) (termsMax τ ys)
  | [], ys => by simp [termsMax]
  | (p, k) :: xs, ys => by simp only [List.cons_append, termsMax, termsMax_append τ xs ys]; omega

theorem termsMax_shift (τ : Nat → Nat) : ∀ xs : List (Nat × Nat), xs ≠ [] →
    termsMax τ (shiftTerms xs) = termsMax τ xs + 1
  | [], h => absurd rfl h
  | [(p, k)], _ => by simp [shiftTerms, termsMax]; omega
  | (p, k) :: (q :: xs), _ => by
      have ih := termsMax_shift τ (q :: xs) (by simp)
      simp only [shiftTerms, List.map_cons] at ih ⊢
      simp only [termsMax] at ih ⊢
      omega

theorem termsMax_pos (τ : Nat → Nat) : ∀ xs : List (Nat × Nat), (∀ pk ∈ xs, 1 ≤ pk.2) →
    (termsMax τ xs = 0 ↔ xs = [])
  | [], _ => by simp [termsMax]
  | (p, k) :: xs, h => by
      have hk : 1 ≤ k := h (p, k) (by simp)
      simp only [termsMax, reduceCtorEq, iff_false]
      intro h0
      have := Nat.le_max_left (τ p + k) (termsMax τ xs)
      omega

/-- Every term of a normal form has offset `≥ 1`. -/
theorem norm_pos (Z : List Nat) : ∀ (l : Level), ∀ pk ∈ (norm Z l).xs, 1 ≤ pk.2
  | .zero => by simp [norm]
  | .succ l => by
      intro pk hpk
      simp only [norm, shiftTerms, List.mem_map] at hpk
      obtain ⟨q, _, rfl⟩ := hpk
      simp
  | .max a b => by
      intro pk hpk
      simp only [norm, List.mem_append] at hpk
      rcases hpk with h | h
      · exact norm_pos Z a pk h
      · exact norm_pos Z b pk h
  | .imax a b => by
      intro pk hpk
      simp only [norm] at hpk
      split at hpk
      · simp at hpk
      · simp only [List.mem_append] at hpk
        rcases hpk with h | h
        · exact norm_pos Z a pk h
        · exact norm_pos Z b pk h
  | .param p => by
      intro pk hpk
      simp only [norm] at hpk
      split at hpk
      · simp at hpk
      · simp at hpk; subst hpk; simp

theorem NF.eval_zero_iff (τ : Nat → Nat) (n : NF) (h : ∀ pk ∈ n.xs, 1 ≤ pk.2) :
    n.eval τ = 0 ↔ n.c = 0 ∧ n.xs = [] := by
  have hp := termsMax_pos τ n.xs h
  simp only [NF.eval]
  constructor
  · intro h0
    have h1 := Nat.le_max_left n.c (termsMax τ n.xs)
    have h2 := Nat.le_max_right n.c (termsMax τ n.xs)
    exact ⟨by omega, hp.1 (by omega)⟩
  · rintro ⟨h1, h2⟩; rw [h1, hp.2 h2]; rfl

/-- **Normalization is faithful**: the normal form under `Z` evaluates like the level under
`sig Z τ`. -/
theorem norm_eval (Z : List Nat) (τ : Nat → Nat) : ∀ l : Level, eval (sig Z τ) l = (norm Z l).eval τ
  | .zero => by simp [eval, norm, NF.eval, termsMax]
  | .succ l => by
      have ih := norm_eval Z τ l
      simp only [eval, norm, NF.eval] at ih ⊢
      by_cases hx : (norm Z l).xs = []
      · simp [hx, shiftTerms, termsMax] at ih ⊢; omega
      · rw [termsMax_shift τ _ hx]; omega
  | .max a b => by
      have iha := norm_eval Z τ a; have ihb := norm_eval Z τ b
      simp only [eval, norm, NF.eval, termsMax_append] at iha ihb ⊢
      omega
  | .imax a b => by
      have iha := norm_eval Z τ a; have ihb := norm_eval Z τ b
      have hz := NF.eval_zero_iff τ (norm Z b) (norm_pos Z b)
      by_cases h : (norm Z b).c = 0 ∧ (norm Z b).xs = []
      · have h0 : eval (sig Z τ) b = 0 := by rw [ihb]; exact hz.2 h
        simp only [eval, norm, h0, h, and_self, ite_true]; simp [NF.eval, termsMax]
      · have h0 : eval (sig Z τ) b ≠ 0 := by rw [ihb]; intro h'; exact h (hz.1 h')
        simp only [eval, norm, h0, h, ite_false]
        simp only [NF.eval, termsMax_append] at iha ihb ⊢
        omega
  | .param p => by
      simp only [eval, norm, sig]
      split <;> simp [NF.eval, termsMax]

/-! ## Deciding `≤` on normal forms -/

def nfLeq (a b : NF) : Bool :=
  decide (a.c ≤ b.eval (fun _ => 0)) &&
    a.xs.all (fun pk => b.xs.any (fun ql => ql.1 == pk.1 && decide (pk.2 ≤ ql.2)))

theorem nfLeq_sound (a b : NF) (h : nfLeq a b = true) (τ : Nat → Nat) : a.eval τ ≤ b.eval τ := by
  simp only [nfLeq, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true,
    Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨hc, hxs⟩ := h
  have h0 : termsMax (fun _ => 0) b.xs ≤ termsMax τ b.xs := by
    rw [termsMax_le_iff]
    intro pk hpk
    have := le_termsMax τ b.xs pk hpk
    omega
  have hterms : termsMax τ a.xs ≤ termsMax τ b.xs := by
    rw [termsMax_le_iff]
    intro pk hpk
    obtain ⟨ql, hql, hq, hk⟩ := hxs pk hpk
    have := le_termsMax τ b.xs ql hql
    rw [hq] at this; omega
  simp only [NF.eval] at hc ⊢
  omega

theorem nfLeq_complete (a b : NF) (hpos : ∀ pk ∈ a.xs, 1 ≤ pk.2)
    (h : ∀ τ, a.eval τ ≤ b.eval τ) : nfLeq a b = true := by
  simp only [nfLeq, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨?_, ?_⟩
  · have := h (fun _ => 0); simp only [NF.eval] at this ⊢; omega
  · intro pk hpk
    apply Classical.byContradiction
    intro hno
    simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, not_exists,
      not_and] at hno
    generalize hM : b.eval (fun _ => 0) = M
    obtain ⟨τ, hτ1, hτ2⟩ : ∃ τ : Nat → Nat, τ pk.1 = M ∧ ∀ q, q ≠ pk.1 → τ q = 0 :=
      ⟨fun q => if q = pk.1 then M else 0, by simp, fun q hq => by simp [hq]⟩
    have hk := hpos pk hpk
    have hl := le_termsMax τ a.xs pk hpk
    have hb : b.eval τ ≤ M + pk.2 - 1 := by
      simp only [NF.eval, Nat.max_le]
      refine ⟨?_, ?_⟩
      · have : b.c ≤ M := by rw [← hM]; exact Nat.le_max_left _ _
        omega
      · rw [termsMax_le_iff]
        intro ql hql
        by_cases hq : ql.1 = pk.1
        · have := hno ql hql hq
          rw [hq, hτ1]
          omega
        · rw [hτ2 _ hq]
          have h2 := le_termsMax (fun _ => 0) b.xs ql hql
          have h3 : termsMax (fun _ => 0) b.xs ≤ M := by rw [← hM]; exact Nat.le_max_right _ _
          omega
    have ha := h τ
    rw [hτ1] at hl
    have := Nat.le_max_right a.c (termsMax τ a.xs)
    simp only [NF.eval] at ha hb this
    omega

/-! ## Zero sets -/

def subsets : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs => let r := subsets xs; r ++ r.map (x :: ·)

theorem filter_mem_subsets (f : Nat → Bool) : ∀ xs : List Nat, xs.filter f ∈ subsets xs
  | [] => by simp [subsets]
  | x :: xs => by
      simp only [List.filter_cons, subsets, List.mem_append, List.mem_map]
      split
      · exact .inr ⟨_, filter_mem_subsets f xs, rfl⟩
      · exact .inl (filter_mem_subsets f xs)

def dedup : List Nat → List Nat
  | [] => []
  | x :: xs => if x ∈ dedup xs then dedup xs else x :: dedup xs

theorem mem_dedup (y : Nat) : ∀ xs : List Nat, y ∈ dedup xs ↔ y ∈ xs
  | [] => by simp [dedup]
  | x :: xs => by
      simp only [dedup]
      split
      · rename_i h
        rw [mem_dedup y xs, List.mem_cons]
        constructor
        · exact .inr
        · rintro (rfl | h'); · exact (mem_dedup _ xs).1 h
          · exact h'
      · simp [mem_dedup y xs]

/-! ## The decision procedure -/

/-- `u ≤ v` at every parameter assignment. -/
def leq (u v : Level) : Bool :=
  (subsets (dedup (params u ++ params v))).all (fun Z => nfLeq (norm Z u) (norm Z v))

def equiv (u v : Level) : Bool := leq u v && leq v u

/-- Reconstruct `σ` from its zero set and its predecessor. -/
theorem sig_agree (σ : Nat → Nat) (P : List Nat) (l : Level) (hl : ∀ p ∈ params l, p ∈ P) :
    eval σ l = eval (sig (P.filter (fun p => σ p == 0)) (fun p => σ p - 1)) l := by
  apply eval_congr
  intro p hp
  have hP := hl p hp
  simp only [sig, List.mem_filter, hP, true_and, beq_iff_eq]
  split <;> omega

theorem leq_iff (u v : Level) : leq u v = true ↔ ∀ σ, eval σ u ≤ eval σ v := by
  constructor
  · intro h σ
    let P := dedup (params u ++ params v)
    let Z := P.filter (fun p => σ p == 0)
    have hZ : Z ∈ subsets P := filter_mem_subsets _ P
    have hn := (List.all_eq_true.1 h) Z hZ
    have hu := sig_agree σ P u (fun p hp => (mem_dedup p _).2 (List.mem_append_left _ hp))
    have hv := sig_agree σ P v (fun p hp => (mem_dedup p _).2 (List.mem_append_right _ hp))
    rw [hu, hv, norm_eval, norm_eval]
    exact nfLeq_sound _ _ hn _
  · intro h
    apply List.all_eq_true.2
    intro Z _
    apply nfLeq_complete _ _ (norm_pos Z u)
    intro τ
    rw [← norm_eval, ← norm_eval]
    exact h _

theorem equiv_iff (u v : Level) : equiv u v = true ↔ ∀ σ, eval σ u = eval σ v := by
  simp only [equiv, Bool.and_eq_true, leq_iff]
  constructor
  · rintro ⟨h1, h2⟩ σ; exact Nat.le_antisymm (h1 σ) (h2 σ)
  · intro h; exact ⟨fun σ => Nat.le_of_eq (h σ), fun σ => Nat.le_of_eq (h σ).symm⟩

/-- Pointwise equivalence of universe argument lists. -/
def equivList : List Level → List Level → Bool
  | [], [] => true
  | u :: us, v :: vs => equiv u v && equivList us vs
  | _, _ => false

/-- `l` is `≥ 1` at every assignment (eval is monotone, so checking `σ = 0` suffices). -/
def isNeverZero (l : Level) : Bool := decide (1 ≤ eval (fun _ => 0) l)

theorem isNeverZero_iff (l : Level) : isNeverZero l = true ↔ ∀ σ, 1 ≤ eval σ l := by
  simp only [isNeverZero, decide_eq_true_eq]
  constructor
  · intro h σ; exact Nat.le_trans h (eval_mono l _ σ (fun _ => Nat.zero_le _))
  · intro h; exact h _

/-- `l` is `0` at every assignment. -/
def isZero (l : Level) : Bool := equiv l .zero

/-! ## Laws -/

theorem equiv_refl (u : Level) : equiv u u = true := (equiv_iff u u).2 (fun _ => rfl)

theorem equiv_symm {u v : Level} (h : equiv u v = true) : equiv v u = true :=
  (equiv_iff v u).2 (fun σ => ((equiv_iff u v).1 h σ).symm)

theorem equiv_trans {u v w : Level} (h₁ : equiv u v = true) (h₂ : equiv v w = true) :
    equiv u w = true :=
  (equiv_iff u w).2 (fun σ => ((equiv_iff u v).1 h₁ σ).trans ((equiv_iff v w).1 h₂ σ))

theorem leq_trans {u v w : Level} (h₁ : leq u v = true) (h₂ : leq v w = true) : leq u w = true :=
  (leq_iff u w).2 (fun σ => Nat.le_trans ((leq_iff u v).1 h₁ σ) ((leq_iff v w).1 h₂ σ))

theorem max_assoc (u v w : Level) : equiv (.max u (.max v w)) (.max (.max u v) w) = true :=
  (equiv_iff _ _).2 (fun σ => by simp only [eval]; omega)

theorem max_comm (u v : Level) : equiv (.max u v) (.max v u) = true :=
  (equiv_iff _ _).2 (fun σ => by simp only [eval]; omega)

theorem max_succ_absorb (u : Level) : equiv (.max u (.succ u)) (.succ u) = true :=
  (equiv_iff _ _).2 (fun σ => by simp only [eval]; omega)

theorem succ_max_distrib (u v : Level) :
    equiv (.succ (.max u v)) (.max (.succ u) (.succ v)) = true :=
  (equiv_iff _ _).2 (fun σ => by simp only [eval]; omega)

theorem max_zero (u : Level) : equiv (.max u .zero) u = true :=
  (equiv_iff _ _).2 (fun σ => by simp only [eval]; omega)

theorem imax_zero (u : Level) : equiv (.imax u .zero) .zero = true :=
  (equiv_iff _ _).2 (fun σ => by simp [eval])

theorem imax_succ (u v : Level) : equiv (.imax u (.succ v)) (.max u (.succ v)) = true :=
  (equiv_iff _ _).2 (fun σ => by simp [eval])

theorem zero_imax (u : Level) : equiv (.imax .zero u) u = true :=
  (equiv_iff _ _).2 (fun σ => by simp only [eval]; split <;> omega)

theorem imax_self (u : Level) : equiv (.imax u u) u = true :=
  (equiv_iff _ _).2 (fun σ => by simp only [eval]; split <;> omega)

theorem imax_imax (u v w : Level) : equiv (.imax u (.imax v w)) (.imax (.max u v) w) = true :=
  (equiv_iff _ _).2 (fun σ => by simp only [eval]; split <;> split <;> omega)

/-- `max u (Max.max (succ u) w) ≡ Max.max (succ u) w`: associativity then absorption. -/
theorem assoc_absorb (u w : Level) :
    equiv (.max u (.max (.succ u) w)) (.max (.succ u) w) = true :=
  (equiv_iff _ _).2 (fun σ => by simp only [eval]; omega)

end Level

end PanZk.ZkLean
