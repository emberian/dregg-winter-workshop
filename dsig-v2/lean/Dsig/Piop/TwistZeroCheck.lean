/-
# `Dsig.Piop.TwistZeroCheck` — batched zero-checks and the first step of the Twist verifier

1. `batched_zero_count`: for tables `v₀, v₁, …, v_k` on `n` variables that are not all
   identically zero, the challenges `(r, g₁, …, g_k) ∈ S^(n+k)` with
   `v₀~(r) + g₁ v₁~(r) + … + g_k v_k~(r) = 0` number at most `(n + k) · |S|^(n+k-1)`.
   This is the bound charged to a zero-check point followed by independent batching scalars.
2. `sum_eq_mul_eq_mle`: `Σ_x eq(r, x) v(x) = v~(r)`, the identity that turns a zero-check at a
   random point into a sum-check claim.
3. `twist_read_write_zero_check`: if a trace on `2^tau` cycles is not consistent, or its
   increment column is not the true one, then the batched defect of the read and write
   identities at `(r', g)` vanishes for at most `(tau + 1) · |S|^tau` challenges.
-/
import Dsig.Piop.TwistMultilinear

namespace Dsig.Piop.Twist

set_option autoImplicit false

open CommRingOps LawfulCommRing

/-! ## 1. Batched zero-check -/

section Batched

variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]

/-- `a₀ + Σ_c g_c a_c`, folding the scalars in from the left. -/
def linComb : R → List R → List R → R
  | a₀, a :: as, g :: gs => linComb (add a₀ (mul g a)) as gs
  | a₀, _, _ => a₀

/-- The state after the scalars `gs`: the partial combination vanishes and so does every value
that has no scalar yet. -/
def linLive : R → List R → List R → Bool
  | a₀, a :: as, g :: gs => linLive (add a₀ (mul g a)) as gs
  | a₀, as, _ => decide (a₀ = zero) && as.all (fun a => decide (a = zero))

theorem linLive_full : ∀ (as gs : List R) (a₀ : R), gs.length = as.length →
    linLive a₀ as gs = decide (linComb a₀ as gs = zero)
  | [], [], a₀, _ => by
    show (decide (a₀ = zero) && true) = decide (a₀ = zero)
    rw [Bool.and_true]
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | a :: as, g :: gs, a₀, h => by
    simp only [linLive, linComb]
    exact linLive_full as gs _ (by simpa using h)

theorem linLive_flip (S : List R) (hS : S.Nodup) : ∀ (as gs : List R) (a₀ : R),
    gs.length < as.length → linLive a₀ as gs = false →
    (S.filter (fun g => linLive a₀ as (gs ++ [g]))).length ≤ 1
  | [], _, _, h, _ => by simp at h
  | a :: as, [], a₀, _, hdead => by
    by_cases hrest : as.all (fun a => decide (a = zero)) = true
    · have hnz : ∃ c ∈ (⟨[a₀, a]⟩ : UniPoly R).coeffs, c ≠ zero := by
        by_cases h0 : a₀ = zero
        · refine ⟨a, by simp, fun ha => ?_⟩
          have : linLive a₀ (a :: as) [] = true := by
            simp only [linLive, List.all_cons, h0, ha, hrest, decide_true, Bool.and_self]
          rw [this] at hdead
          exact absurd hdead (by decide)
        · exact ⟨a₀, by simp, h0⟩
      have hroots := schwartzZippel_roots_le_deg 1 ⟨[a₀, a]⟩ S hS (Nat.le_refl 2) hnz
      refine Nat.le_trans (length_filter_mono S _ _ (fun g _ hg => ?_)) hroots
      have hg' : linLive (add a₀ (mul g a)) as [] = true := hg
      have h1 : add a₀ (mul g a) = zero := by
        cases as with
        | nil => simpa [linLive] using hg'
        | cons _ _ =>
          simp only [linLive, Bool.and_eq_true, decide_eq_true_eq] at hg'
          exact hg'.1
      apply decide_eq_true
      show add a₀ (mul g (add a (mul g zero))) = zero
      rw [LawfulCommRing.mul_zero, add_zero]
      exact h1
    · have : S.filter (fun g => linLive a₀ (a :: as) ([] ++ [g])) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro g _ hg
        have hg' : linLive (add a₀ (mul g a)) as [] = true := hg
        apply hrest
        cases as with
        | nil => rfl
        | cons _ _ =>
          simp only [linLive, Bool.and_eq_true] at hg'
          exact hg'.2
      rw [this]
      exact Nat.zero_le _
  | a :: as, g₀ :: gs, a₀, h, hdead =>
    linLive_flip S hS as gs (add a₀ (mul g₀ a)) (by simpa using h) hdead

/-- The state of a batched zero-check of the tables `v₀ :: vs` on `n` variables after the
challenges `pref`: while the point is incomplete, every partially bound table vanishes
identically; afterwards, the `linLive` state of the tables' values at the point. -/
def batchLive (v₀ : Nat → R) (vs : List (Nat → R)) (n : Nat) (pref : List R) : Bool :=
  if pref.length < n then
    (v₀ :: vs).all (fun v => zeroLive v n pref)
  else
    linLive (mle v₀ (pref.take n)) (vs.map (fun v => mle v (pref.take n))) (pref.drop n)

theorem zeroLive_full (v : Nat → R) (n : Nat) (pt : List R) (h : pt.length = n) :
    zeroLive v n pt = decide (mle v pt = zero) := by
  show allZero (foldAll v pt) (n - pt.length) = decide (mle v pt = zero)
  rw [h, Nat.sub_self]
  show (decide (foldAll v pt 0 = zero) && true) = _
  rw [Bool.and_true]
  rfl

theorem batchLive_flip (S : List R) (hS : S.Nodup) (v₀ : Nat → R) (vs : List (Nat → R))
    (n : Nat) (pref : List R) (hlen : pref.length < n + vs.length)
    (hdead : batchLive v₀ vs n pref = false) :
    (S.filter (fun r => batchLive v₀ vs n (pref ++ [r]))).length ≤ 1 := by
  by_cases hp : pref.length < n
  · -- some table is not identically zero after `pref`
    unfold batchLive at hdead
    rw [ite_eq_left hp] at hdead
    obtain ⟨v, hv, hvdead⟩ := List.all_eq_false.mp hdead
    have hvdead' : zeroLive v n pref = false := by
      cases h : zeroLive v n pref with
      | false => rfl
      | true => exact absurd h hvdead
    refine Nat.le_trans (length_filter_mono S _ _ (fun r _ hr => ?_))
      (zero_flip_bound S hS v n pref hp hvdead')
    unfold batchLive at hr
    have hl : (pref ++ [r]).length = pref.length + 1 := by simp
    by_cases hp' : (pref ++ [r]).length < n
    · rw [ite_eq_left hp'] at hr
      exact List.all_eq_true.mp hr v hv
    · rw [ite_eq_right hp'] at hr
      have hfull : (pref ++ [r]).length = n := by omega
      have htake : (pref ++ [r]).take n = pref ++ [r] := List.take_of_length_le (by omega)
      have hdrop : (pref ++ [r]).drop n = [] := List.drop_eq_nil_of_le (by omega)
      rw [htake, hdrop] at hr
      rw [zeroLive_full v n _ hfull]
      have hall : decide (mle v₀ (pref ++ [r]) = zero) = true
          ∧ (vs.map (fun v => mle v (pref ++ [r]))).all (fun a => decide (a = zero)) = true := by
        cases hvs : vs.map (fun v => mle v (pref ++ [r])) with
        | nil =>
          rw [hvs] at hr
          simpa [linLive] using hr
        | cons _ _ =>
          rw [hvs] at hr
          simpa only [linLive, Bool.and_eq_true] using hr
      rcases List.mem_cons.mp hv with rfl | hmem
      · exact hall.1
      · exact List.all_eq_true.mp hall.2 _ (List.mem_map.mpr ⟨v, hmem, rfl⟩)
  · unfold batchLive at hdead
    rw [ite_eq_right hp] at hdead
    have hge : n ≤ pref.length := by omega
    have key : ∀ r : R, batchLive v₀ vs n (pref ++ [r])
        = linLive (mle v₀ (pref.take n)) (vs.map (fun v => mle v (pref.take n)))
            (pref.drop n ++ [r]) := fun r => by
      unfold batchLive
      have hl : ¬ (pref ++ [r]).length < n := by simp; omega
      rw [ite_eq_right hl, List.take_append_of_le_length hge, List.drop_append_of_le_length hge]
    simp only [key]
    exact linLive_flip S hS _ _ _ (by simp; omega) hdead

/-- **Batched zero-check.**  If one of the tables `v₀ :: vs` on `n` variables is not
identically zero, the challenge tuples (a point of `n` coordinates followed by one scalar per
table of `vs`) on which `v₀~ + Σ_c g_c v_c~` vanishes are at most a `(n + |vs|) / |S|`
fraction. -/
theorem batched_zero_count (S : List R) (hS : S.Nodup) (v₀ : Nat → R) (vs : List (Nat → R))
    (n : Nat) (hne : ∃ v, v ∈ v₀ :: vs ∧ ∃ x, x < 2 ^ n ∧ v x ≠ zero) :
    ((tuples S (n + vs.length)).filter (fun rs => decide
        (linComb (mle v₀ (rs.take n)) (vs.map (fun v => mle v (rs.take n))) (rs.drop n)
          = zero))).length * S.length
      ≤ (n + vs.length) * S.length ^ (n + vs.length) := by
  obtain ⟨v, hv, x, hx, hxne⟩ := hne
  have hvdead : zeroLive v n [] = false := by
    cases h : zeroLive v n [] with
    | false => rfl
    | true => exact absurd ((allZero_iff _ _).mp h x hx) hxne
  have hdead : batchLive v₀ vs n [] = false := by
    unfold batchLive
    by_cases hn : ([] : List R).length < n
    · rw [ite_eq_left hn]
      exact List.all_eq_false.mpr ⟨v, hv, by rw [hvdead]; decide⟩
    · rw [ite_eq_right hn]
      have hn0 : n = 0 := by simpa using hn
      subst hn0
      have hmle : ∀ w : Nat → R, zeroLive w 0 [] = decide (mle w [] = zero) :=
        fun w => zeroLive_full w 0 [] rfl
      cases hl : linLive (mle v₀ (List.take 0 [])) (vs.map (fun v => mle v (List.take 0 [])))
          (List.drop 0 []) with
      | false => rfl
      | true =>
        exfalso
        have hall : decide (mle v₀ ([] : List R) = zero) = true
            ∧ (vs.map (fun v => mle v ([] : List R))).all (fun a => decide (a = zero)) = true := by
          simp only [List.take_nil, List.drop_nil] at hl
          cases hvs : vs.map (fun v => mle v ([] : List R)) with
          | nil =>
            rw [hvs] at hl
            simpa [linLive] using hl
          | cons _ _ =>
            rw [hvs] at hl
            simpa only [linLive, Bool.and_eq_true] using hl
        have hz : zeroLive v 0 [] = true := by
          rw [hmle]
          rcases List.mem_cons.mp hv with rfl | hmem
          · exact hall.1
          · exact List.all_eq_true.mp hall.2 _ (List.mem_map.mpr ⟨v, hmem, rfl⟩)
        rw [hz] at hvdead
        exact absurd hvdead (by decide)
  have h := rbr_count S (batchLive v₀ vs n) (fun _ => 1) (n + vs.length)
    (fun pref hlen hd => batchLive_flip S hS v₀ vs n pref hlen hd) (n + vs.length) []
    (by simp) hdead
  rw [countLive_eq_filter_length, degSum_const _ 1 _ _ (fun _ _ => rfl), Nat.mul_one] at h
  have hcongr : (tuples S (n + vs.length)).filter (fun rs => batchLive v₀ vs n ([] ++ rs))
      = (tuples S (n + vs.length)).filter (fun rs => decide
          (linComb (mle v₀ (rs.take n)) (vs.map (fun v => mle v (rs.take n))) (rs.drop n)
            = zero)) := by
    apply List.filter_congr
    intro rs hrs
    have hl := tuples_length S _ rs hrs
    show batchLive v₀ vs n rs = _
    unfold batchLive
    by_cases hk : vs.length = 0
    · have hvs : vs = [] := List.length_eq_zero_iff.mp hk
      subst hvs
      have hn : ¬ rs.length < n := by simp at hl; omega
      rw [ite_eq_right hn]
      simp [linLive, linComb]
    · have hn : ¬ rs.length < n := by omega
      rw [ite_eq_right hn]
      exact linLive_full _ _ _ (by simp; omega)
  rw [hcongr] at h
  exact h

end Batched

/-! ## 2. `Σ_x eq(r, x) v(x) = v~(r)` -/

section EqTable

variable {R : Type} [LawfulCommRing R]

/-- The table of `x ↦ eq(rs, x)` on `rs.length` variables, low variable first.  Only indices
below `2 ^ rs.length` are meaningful. -/
def eqTab : List R → Nat → R
  | [], _ => one
  | r :: rs, x => mul (if x % 2 = 1 then r else sub one r) (eqTab rs (x / 2))

theorem sumTo_add (f g : Nat → R) : ∀ n,
    sumTo (fun x => add (f x) (g x)) n = add (sumTo f n) (sumTo g n)
  | 0 => (add_zero _).symm
  | n + 1 => by
    show add (sumTo (fun x => add (f x) (g x)) n) (add (f n) (g n))
      = add (add (sumTo f n) (f n)) (add (sumTo g n) (g n))
    rw [sumTo_add f g n, add_add_add_comm]

theorem eq_fold_identity (r e a b : R) :
    add (mul (mul (sub one r) e) a) (mul (mul r e) b) = mul e (add a (mul r (sub b a))) := by
  have h1 : mul (mul (sub one r) e) a = sub (mul e a) (mul (mul r e) a) := by
    rw [LawfulCommRing.sub_mul, one_mul, LawfulCommRing.sub_mul]
  have h2 : mul e (mul r (sub b a)) = sub (mul (mul r e) b) (mul (mul r e) a) := by
    rw [← mul_assoc, mul_comm e r, LawfulCommRing.mul_sub]
  rw [h1, left_distrib, h2, sub_eq_add_neg, sub_eq_add_neg, add_assoc,
    add_comm (neg (mul (mul r e) a))]

/-- **`Σ_x eq(r, x) v(x) = v~(r)`.** -/
theorem sum_eq_mul_eq_mle : ∀ (rs : List R) (v : Nat → R),
    sumTo (fun x => mul (eqTab rs x) (v x)) (2 ^ rs.length) = mle v rs
  | [], v => by
    show add zero (mul one (v 0)) = v 0
    rw [zero_add, one_mul]
  | r :: rs, v => by
    have ih := sum_eq_mul_eq_mle rs (foldLow v r)
    show sumTo (fun x => mul (eqTab (r :: rs) x) (v x)) (2 ^ (rs.length + 1)) = mle (foldLow v r) rs
    rw [← ih, Nat.pow_succ, Nat.mul_comm, sumTo_double, ← sumTo_add]
    apply sumTo_congr
    intro y _
    have e0 : (2 * y) % 2 = 0 := by omega
    have e1 : (2 * y + 1) % 2 = 1 := by omega
    have d0 : (2 * y) / 2 = y := by omega
    have d1 : (2 * y + 1) / 2 = y := by omega
    show add (mul (mul (if (2 * y) % 2 = 1 then r else sub one r) (eqTab rs ((2 * y) / 2))) (v (2 * y)))
        (mul (mul (if (2 * y + 1) % 2 = 1 then r else sub one r) (eqTab rs ((2 * y + 1) / 2)))
          (v (2 * y + 1)))
      = mul (eqTab rs y) (foldLow v r y)
    rw [e0, e1, d0, d1, ite_eq_right (by decide), ite_eq_left rfl]
    exact eq_fold_identity r (eqTab rs y) (v (2 * y)) (v (2 * y + 1))

end EqTable

/-! ## 3. The read and write identities at a random point -/

section ReadWrite

variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]

/-- The defect of identity (R) at cycle `j`. -/
def readDefect (init : Nat → R) (tr : Nat → Cycle R) (inc : Nat → R) (j : Nat) : R :=
  sub (tr j).rv (val init tr inc (tr j).ra j)

/-- The defect of identity (W) at cycle `j`. -/
def writeDefect (init : Nat → R) (tr : Nat → Cycle R) (inc : Nat → R) (j : Nat) : R :=
  sub (tr j).wv (add (inc j) (val init tr inc (tr j).wa j))

/-- **The first step of the Twist verifier.**  If on `2^tau` cycles the increment column is not
the true one or some read does not return the last write, then the batched defect
`D_R~(r') + g · D_W~(r')` of the read and write identities vanishes for at most a
`(tau + 1) / |S|` fraction of the challenges `(r', g)`. -/
theorem twist_read_write_zero_check (S : List R) (hS : S.Nodup) (init : Nat → R)
    (tr : Nat → Cycle R) (inc : Nat → R) (tau : Nat)
    (hbad : ¬ (TrueInc init tr inc (2 ^ tau) ∧ Consistent init tr (2 ^ tau))) :
    ((tuples S (tau + 1)).filter (fun rs => decide
        (linComb (mle (readDefect init tr inc) (rs.take tau))
          [mle (writeDefect init tr inc) (rs.take tau)] (rs.drop tau) = zero))).length * S.length
      ≤ (tau + 1) * S.length ^ (tau + 1) := by
  have hne : ∃ v, v ∈ [readDefect init tr inc, writeDefect init tr inc] ∧
      ∃ x, x < 2 ^ tau ∧ v x ≠ zero := by
    apply Decidable.byContradiction
    intro hno
    apply hbad
    rw [← twist_identities_iff]
    constructor
    · intro j hj
      apply Decidable.byContradiction
      intro h
      exact hno ⟨_, List.mem_cons_self, j, hj, fun hz =>
        h (LawfulCommRing.eq_of_sub_eq_zero hz)⟩
    · intro j hj
      apply Decidable.byContradiction
      intro h
      exact hno ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, j, hj, fun hz =>
        h (LawfulCommRing.eq_of_sub_eq_zero hz)⟩
  exact batched_zero_count S hS (readDefect init tr inc) [writeDefect init tr inc] tau hne

end ReadWrite

end Dsig.Piop.Twist
