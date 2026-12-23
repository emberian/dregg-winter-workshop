-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Piop.PointerLinkRows
import Dsig.Spine.Batch
import Dsig.Tactics.StdAxioms

/-!
# `Dsig.Piop.PointerLinkPowers` — a port's coordinates compressed by the powers of one coin

`PointerLinkCo::bind` draws one `g` and compresses a port's coordinates by `γ = (1, g, …, g^(C-1))`
(`pows`). A combination by powers is `Spine.rlc` (`linComb_pows`), so two different lists of `C`
values agree at most at `C - 1` values of `g` (`Spine.batch_bad_challenges_le`), and the lookup's
rejection holds with one coin where a coin a coordinate would be `C`:

* `port_defect_rejects_pows`: a misread port's defect vanishes on at most `(6 + C) · |S|^6` of the
  coins `(τ_b, g) ∈ S^7`;
* `rows_lookup_rejects_pows`: the lookup defect over the rows vanishes on at most
  `(6 + C + pv_k + m_k + K) · |S|^(n-1)` of the coins `(τ_b, g, τ_1 … τ_K, μ) ∈ S^n`,
  `n = 7 + Σ_k (pv_k + m_k) + K`;
* `exists_separating`: among `C` distinct values, one `g` tells two different lists apart.
-/

namespace Dsig.Piop.PointerLink

set_option autoImplicit false

open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing

section Pows

variable {R : Type} [LawfulIntegralDomain R]

/-- `1, g, …, g^(n-1)`. -/
def pows (g : R) : Nat → List R
  | 0 => []
  | n + 1 => one :: (pows g n).map (mul g)

theorem length_pows (g : R) : ∀ n, (pows g n).length = n
  | 0 => rfl
  | n + 1 => by simp [pows, length_pows g n]

theorem linComb_scale (g : R) : ∀ (xs gs : List R) (a : R),
    linComb a xs (gs.map (mul g)) = add a (mul g (linComb zero xs gs)) := by
  intro xs gs a
  rw [linComb_eq_dot, linComb_eq_dot, zero_add]
  congr 1
  induction gs generalizing xs with
  | nil => cases xs <;> exact (LawfulCommRing.mul_zero g).symm
  | cons h gs ih =>
    cases xs with
    | nil => exact (LawfulCommRing.mul_zero g).symm
    | cons x xs =>
      show add (mul (mul g h) x) (dotList (gs.map (mul g)) xs) = mul g (add (mul h x) (dotList gs xs))
      rw [ih, left_distrib, mul_assoc]

/-- **A combination by powers** is `Σ_i g^i x_i`. -/
theorem linComb_pows (g : R) : ∀ (xs : List R) (n : Nat), xs.length ≤ n → linComb zero xs (pows g n) = Spine.rlc g xs
  | [], n, _ => by cases n <;> rfl
  | x :: xs, 0, h => by simp at h
  | x :: xs, n + 1, h => by
    show linComb (add zero (mul one x)) xs ((pows g n).map (mul g)) = add x (mul g (Spine.rlc g xs))
    rw [linComb_scale, linComb_pows g xs n (by simpa using h), zero_add, one_mul]

theorem getD_pows_succ (g : R) (n c : Nat) : (pows g (n + 1)).getD (c + 1) zero = mul g ((pows g n).getD c zero) := by
  show ((pows g n).map (mul g)).getD c zero = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
  cases (pows g n)[c]?
  · exact (LawfulCommRing.mul_zero g).symm
  · rfl

end Pows

section Rejects

variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]

/-- **One coin tells lists apart.** Among at least as many distinct values as the lists are long,
some `g` gives two different lists different combinations. -/
theorem exists_separating (S : List R) (hS : S.Nodup) (as bs : List R) (hl : as.length = bs.length)
    (hS' : as.length ≤ S.length) (hne : as ≠ bs) : ∃ g ∈ S, Spine.rlc g as ≠ Spine.rlc g bs := by
  apply Classical.byContradiction
  intro h
  have hall : (S.filter fun g => decide (Spine.rlc g bs = Spine.rlc g as)) = S :=
    List.filter_eq_self.mpr fun g hg => decide_eq_true
      (Classical.byContradiction fun hg' => h ⟨g, hg, fun e => hg' e.symm⟩)
  have hb := Spine.batch_bad_challenges_le as bs hl hne S hS
  rw [hall] at hb
  have : 0 < as.length := by
    cases as with
    | nil => cases bs with
      | nil => exact absurd rfl hne
      | cons _ _ => simp at hl
    | cons _ _ => simp
  omega

omit [DecidableEq R] in
theorem portDefect_pows (τb : List R) (g : R) (e p : List Nat) (C : Nat) (he : e.length = C) (hp : p.length = C) :
    portDefect τb (pows g C) e p = zero ↔ Spine.rlc g (p.map (compress τb)) = Spine.rlc g (e.map (compress τb)) := by
  unfold portDefect coord
  rw [linComb_pows _ _ _ (by simp [he]), linComb_pows _ _ _ (by simp [hp]), LawfulIntegralDomain.sub_eq_zero_iff]
  exact eq_comm

/-- **The compression separates tuples**, with the powers of one coin: if the port's tuple `p` differs
from the entry's `e` (same length, 64-bit words), the compressed defect vanishes on at most
`(6 + C) · |S|^6` of the coins `(τ_b, g) ∈ S^7`. -/
theorem port_defect_rejects_pows (S : List R) (hS : S.Nodup) (e p : List Nat) (hl : e.length = p.length)
    (he : ∀ x ∈ e, x < 2 ^ 64) (hp : ∀ x ∈ p, x < 2 ^ 64) (hne : e ≠ p) :
    ((tuples S 7).filter (fun z => decide
        (portDefect (z.take 6) (pows (z.getD 6 zero) p.length) e p = zero))).length * S.length
      ≤ (6 + p.length) * S.length ^ 7 := by
  obtain ⟨c, hc, hcne⟩ : ∃ c, c < p.length ∧ e.getD c 0 ≠ p.getD c 0 := by
    apply Classical.byContradiction
    intro h
    apply hne
    apply List.ext_getElem hl
    intro i h1 h2
    have := Classical.byContradiction (fun hi => h ⟨i, h2, hi⟩)
    rwa [getD_lt _ _ h1, getD_lt _ _ h2] at this
  have hec : e.getD c 0 < 2 ^ 64 := he _ (by
    rw [getD_lt _ _ (show c < e.length by omega)]; exact List.getElem_mem _)
  have hpc : p.getD c 0 < 2 ^ 64 := hp _ (by
    rw [getD_lt _ _ hc]; exact List.getElem_mem _)
  obtain ⟨b, hb, hbne⟩ := wordBits_differ (R := R) hec hpc hcne
  let diff : Nat → R := fun x => sub (wordBits (e.getD c 0) x) (wordBits (p.getD c 0) x)
  refine count_compose S 6 1 6 p.length
    (fun τb => decide (mle diff τb = zero))
    (fun z => decide (portDefect (z.take 6) (pows (z.getD 6 zero) p.length) e p = zero))
    (mle_zero_count S hS diff 6 ⟨b, hb, hbne⟩) (fun τb hτ hA => ?_)
  have hlτ := tuples_length S 6 τb hτ
  have hmap : p.map (compress (R := R) τb) ≠ e.map (compress τb) := fun h => by
    have hc' : compress (R := R) τb (p.getD c 0) = compress τb (e.getD c 0) := by
      have := congrArg (·.getD c zero) h
      simpa [List.getD_eq_getElem?_getD, hc, show c < e.length by omega] using this
    have h0 : mle diff τb = zero := by
      show mle (fun x => sub (wordBits (e.getD c 0) x) (wordBits (p.getD c 0) x)) τb = zero
      rw [mle_sub]
      rw [LawfulIntegralDomain.sub_eq_zero_iff]
      exact hc'.symm
    rw [decide_eq_true h0] at hA
    exact absurd hA (by decide)
  have hb := Spine.batch_bad_challenges_le (e.map (compress (R := R) τb)) (p.map (compress τb)) (by simp [hl])
    (fun h => hmap h.symm) S hS
  have hcount : ((tuples S 1).filter fun s => decide
      (portDefect ((τb ++ s).take 6) (pows ((τb ++ s).getD 6 zero) p.length) e p = zero)).length ≤ p.length := by
    have e1 : tuples S 1 = S.map fun g => [g] := by simp [tuples, List.map_eq_flatMap]
    rw [e1, List.filter_map, List.length_map]
    refine Nat.le_trans (Nat.le_of_eq (congrArg List.length (List.filter_congr fun g _ => ?_)))
      (Nat.le_trans hb (by simp [hl]))
    show decide (portDefect ((τb ++ [g]).take 6) (pows ((τb ++ [g]).getD 6 zero) p.length) e p = zero) = _
    rw [List.take_left' hlτ, show (τb ++ [g]).getD 6 zero = g by simp [List.getD_eq_getElem?_getD, hlτ]]
    exact decide_eq_decide.mpr (portDefect_pows τb g e p p.length hl rfl)
  rw [Nat.pow_one]
  exact Nat.mul_le_mul_right _ hcount

/-- **The lookup over rows rejects**, the coordinates compressed by the powers of one coin
(`rows_lookup_rejects` with `7` coins for `τ_b` and `γ`). -/
theorem rows_lookup_rejects_pows (S : List R) (hS : S.Nodup) (K : Nat) (pv m P : Nat → Nat) (C : Nat)
    (en : Nat → Nat → Nat → R) (σ : Nat → Nat → Nat → Nat) (port : Nat → Nat → Nat → List Nat)
    (entry : Nat → List Nat) (k₀ p₀ u₀ : Nat) (hk : k₀ < K) (hp : p₀ < P k₀)
    (hP : P k₀ ≤ 2 ^ pv k₀) (hu : u₀ < 2 ^ m k₀) (hen : en k₀ p₀ u₀ ≠ zero)
    (hlp : (port k₀ p₀ u₀).length = C) (hle : (entry (σ k₀ p₀ u₀)).length = C)
    (hwp : ∀ x ∈ port k₀ p₀ u₀, x < 2 ^ 64) (hwe : ∀ x ∈ entry (σ k₀ p₀ u₀), x < 2 ^ 64)
    (hbad : entry (σ k₀ p₀ u₀) ≠ port k₀ p₀ u₀) :
    ((tuples S (7 + ((rowVars K pv m).sum + K))).filter (fun z => decide
        (rowsDefect K pv m P en σ port entry ((z.take 7).take 6) (pows ((z.take 7).getD 6 zero) C)
          ((z.drop 7).take (rowVars K pv m).sum) ((z.drop 7).drop (rowVars K pv m).sum)
          = zero))).length * S.length
      ≤ ((6 + C) + (pv k₀ + m k₀ + K)) * S.length ^ (7 + ((rowVars K pv m).sum + K)) := by
  refine rows_lookup_rejects_of 7 (6 + C) (·.take 6) (fun z => pows (z.getD 6 zero) C) S hS K pv m P en σ port entry
    k₀ p₀ u₀ hk hp hP hu hen ?_
  have := port_defect_rejects_pows S hS _ _ (hle.trans hlp.symm) hwe hwp hbad
  rwa [hlp] at this

end Rejects

#assert_std_axioms linComb_pows exists_separating port_defect_rejects_pows rows_lookup_rejects_pows

end Dsig.Piop.PointerLink
