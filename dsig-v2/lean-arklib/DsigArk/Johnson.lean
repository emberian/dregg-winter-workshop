import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import ArkLib.Data.CodingTheory.ReedSolomon
import DsigArk.Field

/-!
# The Johnson list size of the Reed-Solomon codes of ArkLib over `E`

`arkList d rho theta` is the most codewords of ArkLib's `ReedSolomon.code dom k` (polynomials of
degree less than `k` evaluated on the `2^d` distinct points `dom` of `E`), over every domain and
every dimension `k ≤ rho 2^d`, that agree with one word on at least a `theta` fraction of the
points. `arkList_johnson` bounds it at agreement `sHi (1 + j / 1024)`, `rho ≤ sHi^2`, by
`johnsonList rho j = ceil (512 / (j rho))`: the list half of
`Dsig.ConcreteSecurity.Whir.DKT26_Thm5_12_JohnsonLinear_Preprint`.

The Johnson bound and its arithmetic are the proofs of `DsigReal.ReedSolomon.johnson` and
`DsigReal.WhirJohnson.johnson_arith` in `lean-real`, repeated here because that package is on
Lean v4.36.0 and this one on v4.33.1; `mem_code_iff` identifies ArkLib's code with the
`IsCodeword` predicate they are stated for.
-/

open Polynomial Finset Dsig.ConcreteSecurity Dsig.ConcreteSecurity.Whir

namespace DsigArk.Johnson

section

variable {F : Type*} [Field F] {n : ℕ}

/-- `c ∈ RS[F, dom, k]`. -/
def IsCodeword (dom : Fin n ↪ F) (k : ℕ) (c : Fin n → F) : Prop :=
  ∃ p : F[X], p.degree < k ∧ ∀ i, c i = p.eval (dom i)

/-- ArkLib's Reed-Solomon code is the set of `IsCodeword` words. -/
theorem mem_code_iff (dom : Fin n ↪ F) (k : ℕ) (c : Fin n → F) :
    c ∈ ReedSolomon.code dom k ↔ IsCodeword dom k c := by
  simp only [ReedSolomon.code, Submodule.mem_map, Polynomial.mem_degreeLT, IsCodeword]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, hp, fun i => rfl⟩
  · rintro ⟨p, hp, hc⟩
    exact ⟨p, hp, funext fun i => (hc i).symm⟩

variable [DecidableEq F]

/-- The points where two words agree. -/
def agreeSet (u v : Fin n → F) : Finset (Fin n) := univ.filter fun i => u i = v i

/-- Two codewords that agree on at least `k` points are equal. -/
theorem eq_of_card_agree {dom : Fin n ↪ F} {k : ℕ} {c c' : Fin n → F} (h : IsCodeword dom k c)
    (h' : IsCodeword dom k c') (hk : k ≤ #(agreeSet c c')) : c = c' := by
  obtain ⟨p, hp, hc⟩ := h
  obtain ⟨p', hp', hc'⟩ := h'
  have hd : (p - p').degree < k := lt_of_le_of_lt (degree_sub_le _ _) (max_lt hp hp')
  have h0 : p - p' = 0 := by
    by_contra hne
    have hnat : (p - p').natDegree < k := by
      rw [degree_eq_natDegree hne] at hd; exact_mod_cast hd
    refine hne (eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ ((agreeSet c c').map dom) ?_ ?_)
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
      have := (Finset.mem_filter.mp hi).2
      rw [hc, hc'] at this
      simp [this]
    · rw [Finset.card_map]; omega
  funext i
  rw [hc, hc', sub_eq_zero.mp h0]

theorem card_inter_ge (A B : Finset (Fin n)) : #A + #B ≤ n + #(A ∩ B) := by
  have h := card_union_add_card_inter A B
  have hu : #(A ∪ B) ≤ n := by simpa using card_le_univ (A ∪ B)
  omega

/-- **Johnson bound.** If every codeword of a set `cs` of `L` codewords of `RS[F, dom, k]`
agrees with a word `w` on at least `t` points, then `L t^2 ≤ n t + L n (k - 1)`; equivalently
`L ≤ n t / (t^2 - n (k - 1))` when `t^2 > n (k - 1)`. -/
theorem johnson {dom : Fin n ↪ F} {k t : ℕ} {w : Fin n → F} (cs : Finset (Fin n → F))
    (hcs : ∀ c ∈ cs, IsCodeword dom k c ∧ t ≤ #(agreeSet w c)) :
    #cs * t ^ 2 ≤ n * t + #cs * n * (k - 1) := by
  set L := #cs
  -- `m x`: codewords agreeing with `w` at `x`
  set m : Fin n → ℕ := fun x => #(cs.filter fun c => c x = w x)
  have hS : ∑ x, m x = ∑ c ∈ cs, #(agreeSet w c) := by
    simp only [m, card_eq_sum_ones, sum_filter, agreeSet]
    rw [sum_comm]
    refine sum_congr rfl fun c _ => sum_congr rfl fun x _ => ?_
    by_cases h : c x = w x
    · simp [h]
    · have h2 : ¬ w x = c x := fun e => h e.symm
      simp [h, h2]
  have hSge : L * t ≤ ∑ x, m x := by
    rw [hS]
    calc L * t = ∑ _c ∈ cs, t := by simp [L]
      _ ≤ _ := sum_le_sum fun c hc => (hcs c hc).2
  have hpair : ∀ c ∈ cs, ∀ c' ∈ cs, c ≠ c' → #(agreeSet w c ∩ agreeSet w c') ≤ k - 1 := by
    intro c hc c' hc' hne
    have hsub : agreeSet w c ∩ agreeSet w c' ⊆ agreeSet c c' := by
      intro i hi
      simp only [agreeSet, mem_inter, mem_filter, mem_univ, true_and] at hi ⊢
      rw [← hi.1, hi.2]
    have : #(agreeSet c c') < k := by
      by_contra h
      exact hne (eq_of_card_agree (hcs c hc).1 (hcs c' hc').1 (by omega))
    have := card_le_card hsub
    omega
  have hsq : ∑ x, m x ^ 2 ≤ ∑ x, m x + L * L * (k - 1) := by
    have e : ∑ x, m x ^ 2 = ∑ c ∈ cs, ∑ c' ∈ cs, #(agreeSet w c ∩ agreeSet w c') := by
      have hm : ∀ x, m x = ∑ c ∈ cs, if c x = w x then 1 else 0 := fun x => card_filter _ _
      have hi : ∀ c c' : Fin n → F, #(agreeSet w c ∩ agreeSet w c')
          = ∑ x, (if c x = w x then 1 else 0) * (if c' x = w x then 1 else 0) := by
        intro c c'
        rw [agreeSet, agreeSet, ← filter_and, card_filter]
        refine sum_congr rfl fun x _ => ?_
        simp only [@eq_comm F (w x)]
        by_cases h : c x = w x <;> by_cases h' : c' x = w x <;> simp [h, h']
      simp only [hm, sq, sum_mul_sum, hi]
      rw [sum_comm]
      exact sum_congr rfl fun c _ => sum_comm
    rw [e, hS]
    have : ∀ c ∈ cs, ∑ c' ∈ cs, #(agreeSet w c ∩ agreeSet w c') ≤ #(agreeSet w c) + L * (k - 1) := by
      intro c hc
      rw [← sum_erase_add _ _ hc, inter_self, Nat.add_comm]
      refine Nat.add_le_add_left ?_ _
      calc ∑ c' ∈ cs.erase c, #(agreeSet w c ∩ agreeSet w c') ≤ ∑ _c' ∈ cs.erase c, (k - 1) :=
            sum_le_sum fun c' hc' => hpair c hc c' (mem_of_mem_erase hc') (ne_of_mem_erase hc').symm
        _ = #(cs.erase c) * (k - 1) := by simp
        _ ≤ L * (k - 1) := Nat.mul_le_mul_right _ (card_erase_le)
    calc ∑ c ∈ cs, ∑ c' ∈ cs, #(agreeSet w c ∩ agreeSet w c')
        ≤ ∑ c ∈ cs, (#(agreeSet w c) + L * (k - 1)) := sum_le_sum this
      _ = ∑ c ∈ cs, #(agreeSet w c) + L * L * (k - 1) := by rw [sum_add_distrib]; simp [L, Nat.mul_assoc]
  have hcs2 : (∑ x, m x) ^ 2 ≤ n * ∑ x, m x ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin n))) (f := m)
    simpa using this
  set S := ∑ x, m x
  set k' := k - 1
  rcases Nat.eq_zero_or_pos L with hL | hL
  · rw [hL]; simp
  by_cases hcase : n ≤ S + L * t
  · -- `(S - L t)(S + L t - n) ≥ 0`
    have h1 : S ^ 2 ≤ n * S + n * (L * L * k') := by
      calc S ^ 2 ≤ n * ∑ x, m x ^ 2 := hcs2
        _ ≤ n * (S + L * L * k') := Nat.mul_le_mul_left _ hsq
        _ = n * S + n * (L * L * k') := Nat.mul_add _ _ _
    have h2 : L * (L * t ^ 2) ≤ L * (n * t + L * n * k') := by
      zify at *
      nlinarith [hSge, hcase, h1]
    exact Nat.le_of_mul_le_mul_left h2 hL
  · have htn : L * t ≤ n := by omega
    calc L * t ^ 2 = L * t * t := by ring
      _ ≤ n * t := Nat.mul_le_mul_right _ htn
      _ ≤ n * t + L * n * k' := Nat.le_add_right _ _

end

/-- The arithmetic of `arkList_johnson`: from the Johnson bound at agreement `t ≥ sHi (1 + J/1024) n`
with `rho ≤ sHi^2` and dimension `k ≤ rho n`, `L J rho ≤ 512`. -/
theorem johnson_arith (L t n k A B R D J : ℕ) (hθ : A * (1024 + J) * n ≤ t * (B * 1024))
    (hρ : R * (B * B) ≤ A * A * D) (hk : k * D ≤ R * n) (hjohn : L * t ^ 2 ≤ n * t + L * n * (k - 1))
    (htn : t ≤ n) (hB : 0 < B) (hn : 0 < n) : L * (J * R) ≤ 512 * D := by
  have s1 : L * t ^ 2 ≤ n * n + L * n * k := by
    have : n * t ≤ n * n := Nat.mul_le_mul_left _ htn
    have : L * n * (k - 1) ≤ L * n * k := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    omega
  have s2 : (A * (1024 + J) * n) ^ 2 ≤ (t * (B * 1024)) ^ 2 := Nat.pow_le_pow_left hθ 2
  have s3 : L * R * (B * B) * ((1024 + J) ^ 2 * n ^ 2) ≤ L * (A * A * D) * ((1024 + J) ^ 2 * n ^ 2) := by
    have := Nat.mul_le_mul_right ((1024 + J) ^ 2 * n ^ 2) (Nat.mul_le_mul_left L hρ)
    rwa [← Nat.mul_assoc L R] at this
  have s4 : L * (A * A * D) * ((1024 + J) ^ 2 * n ^ 2) = L * D * (A * (1024 + J) * n) ^ 2 := by ring
  have s5 : L * D * (A * (1024 + J) * n) ^ 2 ≤ L * D * (t * (B * 1024)) ^ 2 := Nat.mul_le_mul_left _ s2
  have s6 : L * D * (t * (B * 1024)) ^ 2 = D * (B * B * 1024 ^ 2) * (L * t ^ 2) := by ring
  have s7 : D * (B * B * 1024 ^ 2) * (L * t ^ 2) ≤ D * (B * B * 1024 ^ 2) * (n * n + L * n * k) :=
    Nat.mul_le_mul_left _ s1
  have s8 : D * (B * B * 1024 ^ 2) * (n * n + L * n * k)
      = D * (B * B * 1024 ^ 2) * (n * n) + B * B * 1024 ^ 2 * L * n * (k * D) := by ring
  have s9 : B * B * 1024 ^ 2 * L * n * (k * D) ≤ B * B * 1024 ^ 2 * L * n * (R * n) := Nat.mul_le_mul_left _ hk
  have s10 : L * R * (B * B) * ((1024 + J) ^ 2 * n ^ 2)
      = L * R * (B * B) * (n * n) * (2048 * J + J ^ 2) + B * B * 1024 ^ 2 * L * n * (R * n) := by ring
  have s11 : L * R * (B * B) * (n * n) * (2048 * J + J ^ 2) ≤ D * (B * B * 1024 ^ 2) * (n * n) := by
    have := le_trans s3 (le_of_eq s4) |>.trans s5 |>.trans (le_of_eq s6) |>.trans s7 |>.trans (le_of_eq s8)
    rw [s10] at this
    omega
  have s12 : (L * (J * R) * 2048) * (B * B * (n * n)) ≤ (512 * D * 2048) * (B * B * (n * n)) := by
    have e1 : L * R * (B * B) * (n * n) * (2048 * J) = (L * (J * R) * 2048) * (B * B * (n * n)) := by ring
    have e2 : D * (B * B * 1024 ^ 2) * (n * n) = (512 * D * 2048) * (B * B * (n * n)) := by ring
    have : L * R * (B * B) * (n * n) * (2048 * J) ≤ L * R * (B * B) * (n * n) * (2048 * J + J ^ 2) :=
      Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
    rw [← e1, ← e2]; exact le_trans this s11
  have hpos : 0 < B * B * (n * n) := by positivity
  have := Nat.le_of_mul_le_mul_right s12 hpos
  omega


/-- `ceil (theta * n)`: the least agreement size at relative agreement `theta`. -/
def agreeSize (theta : Frac) (n : ℕ) : ℕ := (theta.num * n + theta.den - 1) / theta.den

theorem le_agreeSize_mul (theta : Frac) (n : ℕ) : theta.num * n ≤ agreeSize theta n * theta.den := by
  unfold agreeSize
  have h := Nat.div_add_mod (theta.num * n + theta.den - 1) theta.den
  have hm := Nat.mod_lt (theta.num * n + theta.den - 1) theta.pos
  have hp := theta.pos
  generalize (theta.num * n + theta.den - 1) / theta.den = q at *
  generalize (theta.num * n + theta.den - 1) % theta.den = r at *
  rw [Nat.mul_comm q]
  generalize theta.num * n = x at *
  omega

theorem agreeSize_le {theta : Frac} {n a : ℕ} (h : theta.num * n ≤ a * theta.den) : agreeSize theta n ≤ a := by
  unfold agreeSize
  have hp := theta.pos
  rw [Nat.div_le_iff_le_mul_add_pred hp, Nat.mul_comm theta.den a]
  omega

open Classical in
/-- The most codewords of ArkLib's Reed-Solomon code on `2^d` points of `E` with rate at most
`rho`, over every domain and dimension, that agree with one word on at least a `theta` fraction
of the points. -/
noncomputable def arkList (d : ℕ) (rho theta : Frac) : ℕ :=
  sSup {m | ∃ (dom : Fin (2 ^ d) ↪ E) (k : ℕ) (w : Fin (2 ^ d) → E), k * rho.den ≤ rho.num * 2 ^ d ∧
    m = #(univ.filter fun c => c ∈ ReedSolomon.code dom k ∧
      theta.num * 2 ^ d ≤ #(agreeSet w c) * theta.den)}

/-- **Johnson list size.** At agreement `sHi (1 + j/1024)` with `rho ≤ sHi^2` and `rho > 0`, a
word has at most `ceil (512 / (j rho))` codewords of ArkLib's Reed-Solomon code on `2^d` points
of `E`, of any dimension at most `rho 2^d`. -/
theorem arkList_johnson (d : ℕ) (rho sHi : Frac) (j : ℕ) (h0 : 0 < rho.num) (hS : rho ≤ sHi * sHi)
    (hj : 1 ≤ j) : arkList d rho (johnsonTheta sHi j) ≤ johnsonList rho j := by
  classical
  apply csSup_le'
  rintro m ⟨dom, k, w, hk, rfl⟩
  set cs := univ.filter fun c => c ∈ ReedSolomon.code dom k ∧
    (johnsonTheta sHi j).num * 2 ^ d ≤ #(agreeSet w c) * (johnsonTheta sHi j).den
  set t := agreeSize (johnsonTheta sHi j) (2 ^ d)
  have hcs : ∀ c ∈ cs, IsCodeword dom k c ∧ t ≤ #(agreeSet w c) := by
    intro c hc
    simp only [cs, mem_filter, mem_univ, true_and] at hc
    exact ⟨(mem_code_iff dom k c).mp hc.1, agreeSize_le hc.2⟩
  rcases cs.eq_empty_or_nonempty with he | ⟨c, hc⟩
  · rw [he]; simp
  have htn : t ≤ 2 ^ d := le_trans (hcs c hc).2 (by simpa using card_le_univ (agreeSet w c))
  have hθ := le_agreeSize_mul (johnsonTheta sHi j) (2 ^ d)
  have hρ : rho.num * (sHi.den * sHi.den) ≤ sHi.num * sHi.num * rho.den := hS
  have hL := johnson_arith #cs t (2 ^ d) k sHi.num sHi.den rho.num rho.den j hθ hρ
    hk (johnson cs hcs) htn sHi.pos (Nat.pow_pos (by decide))
  have hJR : 0 < j * rho.num := Nat.mul_pos (by omega) h0
  unfold johnsonList ceilDiv
  rw [Nat.le_div_iff_mul_le hJR]
  omega

end DsigArk.Johnson
