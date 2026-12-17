import PanZk.Layerless.ChainBlock

/-!
# `PanZk.Layerless.ChainMath` — the chain's rules in the forms its program computes

The chain's program (`ChainProg`) computes `ChainBlock`'s rules without a sort, a signed
division or a variable shift. This file proves, once for all numbers, that those forms are the
rules.

* `median_lt_iff`: the median of the last times is below `t` exactly when at least
  `len / 2 + 1` of them are (the program counts them).
* `asert_pos`, `asert_neg`: `asertScale` of a drift `δ ≥ 0` and of `δ < 0` from the magnitude of
  the floored exponent, `m = |δ| · 2^16 / halflife`, plus one for a negative drift that does not
  divide: the integer part and the fraction read off `m` (`tgtN`), the saturations as bounds on
  `m`, and `min (scaled · 2^s) hi` as a comparison of `scaled` with `hi / 2^s`.
-/

namespace PanZk.Layerless.ChainMath

open PanZk.Layerless.ChainBlock

set_option autoImplicit false

/-! ## The median -/

theorem insertSorted_perm (x : Nat) : ∀ l : List Nat, (insertSorted x l).Perm (x :: l)
  | [] => List.Perm.refl _
  | y :: ys => by
    unfold insertSorted
    split
    · exact List.Perm.refl _
    · exact ((insertSorted_perm x ys).cons y).trans (List.Perm.swap x y ys)

theorem sortN_perm : ∀ l : List Nat, (sortN l).Perm l
  | [] => List.Perm.refl _
  | x :: xs => (insertSorted_perm x (sortN xs)).trans ((sortN_perm xs).cons x)

theorem insertSorted_sorted (x : Nat) : ∀ l : List Nat, l.Pairwise (· ≤ ·) →
    (insertSorted x l).Pairwise (· ≤ ·)
  | [], _ => List.pairwise_singleton _ _
  | y :: ys, h => by
    unfold insertSorted
    split
    · rename_i hxy
      refine List.pairwise_cons.mpr ⟨fun z hz => ?_, h⟩
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hxy
      · exact Nat.le_trans hxy ((List.pairwise_cons.mp h).1 z hz)
    · rename_i hxy
      obtain ⟨hy, hys⟩ := List.pairwise_cons.mp h
      refine List.pairwise_cons.mpr ⟨fun z hz => ?_, insertSorted_sorted x ys hys⟩
      rcases List.mem_cons.mp ((insertSorted_perm x ys).mem_iff.mp hz) with rfl | hz
      · omega
      · exact hy z hz

theorem sortN_sorted : ∀ l : List Nat, (sortN l).Pairwise (· ≤ ·)
  | [] => List.Pairwise.nil
  | x :: xs => insertSorted_sorted x _ (sortN_sorted xs)

private theorem countP_zero (t : Nat) (l : List Nat) (h : ∀ z ∈ l, t ≤ z) :
    l.countP (fun x => decide (x < t)) = 0 :=
  List.countP_eq_zero.mpr fun z hz => by have := h z hz; simp; omega

/-- In an ascending list, entry `k` is below `t` exactly when more than `k` entries are. -/
theorem sorted_getD_lt (t : Nat) : ∀ (s : List Nat), s.Pairwise (· ≤ ·) → ∀ k, k < s.length →
    (s.getD k 0 < t ↔ k + 1 ≤ s.countP (fun x => decide (x < t)))
  | [], _, k, hk => by simp at hk
  | a :: rest, hs, k, hk => by
    obtain ⟨ha, hrest⟩ := List.pairwise_cons.mp hs
    by_cases hat : a < t
    · rw [List.countP_cons_of_pos (by simpa using hat)]
      cases k with
      | zero => simp [hat]
      | succ k =>
        simp only [List.getD_cons_succ]
        have := sorted_getD_lt t rest hrest k (by simp at hk; omega)
        omega
    · rw [List.countP_cons_of_neg (by simpa using hat), countP_zero t rest fun z hz => by
        have := ha z hz; omega]
      cases k with
      | zero => simp; omega
      | succ k =>
        simp only [List.getD_cons_succ]
        have hk' : k < rest.length := by simp at hk; omega
        have := ha (rest.getD k 0) (by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk']
          exact List.getElem_mem hk')
        omega

/-- **The median is below `t` exactly when at least `len / 2 + 1` of the times are.** -/
theorem median_lt_iff (l : List Nat) (t : Nat) (h : l ≠ []) :
    median l < t ↔ l.length / 2 + 1 ≤ l.countP (fun x => decide (x < t)) := by
  have hp := sortN_perm l
  have hl : 0 < l.length := List.length_pos_iff.mpr h
  unfold median
  rw [sorted_getD_lt t (sortN l) (sortN_sorted l) _ (by rw [hp.length_eq]; omega),
    hp.countP_eq]

/-! ## The ASERT target -/

/-- The fraction of the exponent `±m`: `m mod 2^16` for a drift that is not negative, `-m mod 2^16`
for one that is. -/
def fracOf (pos : Bool) (m : Nat) : Nat := if pos then m % 65536 else (65536 - m % 65536) % 65536

/-- What the program's target computes from the exponent's sign `pos` and magnitude `m`. -/
def tgtN (pos : Bool) (m base lo hi : Nat) : Nat :=
  let sc := base * (65536 + asertPoly (fracOf pos m)) / 65536
  clampN
    (if pos then
      (if 2 ^ 22 ≤ m then hi else if hi / 2 ^ (m / 65536) < sc then hi else sc * 2 ^ (m / 65536))
    else (if 127 * 65536 < m then 0 else sc / 2 ^ (m / 65536 + (if m % 65536 = 0 then 0 else 1))))
    lo hi

private theorem min_shift (x s hi : Nat) :
    min (x * 2 ^ s) hi = if hi / 2 ^ s < x then hi else x * 2 ^ s := by
  have hp := Nat.two_pow_pos s
  split
  · rename_i h
    have : hi < x * 2 ^ s := (Nat.div_lt_iff_lt_mul hp).mp h
    omega
  · rename_i h
    have : x * 2 ^ s ≤ hi := (Nat.le_div_iff_mul_le hp).mp (by omega)
    omega

/-- **ASERT of a drift that is not negative**, from `m = δ · 2^16 / halflife`. -/
theorem asert_pos (d HL base lo hi : Nat) (hHL : 0 < HL) :
    tgtN true (d * 65536 / HL) base lo hi = asertScale base (d : Int) HL lo hi := by
  unfold asertScale tgtN fracOf
  generalize hm : d * 65536 / HL = m
  have he : (d : Int) * 65536 / (HL : Int) = (m : Int) := by
    rw [← hm, Int.natCast_ediv, Int.natCast_mul]; rfl
  simp only [he]
  have hs : (m : Int) / 65536 = ((m / 65536 : Nat) : Int) := by omega
  have hf : ((m : Int) % 65536).toNat = m % 65536 := by omega
  rw [hs, hf]
  simp only [↓reduceIte, Int.natCast_nonneg]
  have h64 : (64 ≤ ((m / 65536 : Nat) : Int)) ↔ 2 ^ 22 ≤ m := by omega
  by_cases hb : 2 ^ 22 ≤ m
  · simp only [hb, h64.mpr hb, ↓reduceIte]
  · have : ¬ (64 ≤ ((m / 65536 : Nat) : Int)) := fun h => hb (h64.mp h)
    simp only [hb, this, ↓reduceIte, Int.toNat_natCast]
    rw [min_shift]

/-- **ASERT of a negative drift**, from `m = |δ| · 2^16 / halflife` rounded up. -/
theorem asert_neg (d HL base lo hi : Nat) (hHL : 0 < HL) (hd : 0 < d) :
    tgtN false (d * 65536 / HL + (if d * 65536 % HL = 0 then 0 else 1)) base lo hi =
      asertScale base (-(d : Int)) HL lo hi := by
  unfold asertScale tgtN fracOf
  generalize hq : d * 65536 / HL = q
  generalize hr : d * 65536 % HL = r
  have hdm : HL * q + r = d * 65536 := by rw [← hq, ← hr]; exact Nat.div_add_mod _ _
  have hrl : r < HL := by rw [← hr]; exact Nat.mod_lt _ hHL
  generalize hm : q + (if r = 0 then 0 else 1) = m
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos q with h0 | h0
    · subst h0
      have : r ≠ 0 := by omega
      simp [this] at hm; omega
    · split at hm <;> omega
  have he : -(d : Int) * 65536 / (HL : Int) = -(m : Int) := by
    rw [Int.ediv_eq_iff_of_pos (by omega)]
    generalize hP : HL * q = P at hdm
    have hmP : (m : Int) * HL = P + (if r = 0 then 0 else HL) := by
      rw [← hm, ← hP]; split <;> push_cast <;> grind
    constructor
    · split at hmP <;> push_cast at * <;> grind
    · split at hmP <;> push_cast at * <;> grind
  simp only [he]
  have hneg : ¬ (0 ≤ -(m : Int) / 65536) := by omega
  have hf : ((-(m : Int)) % 65536).toNat = (65536 - m % 65536) % 65536 := by omega
  have h128 : (128 ≤ -(-(m : Int) / 65536)) ↔ 127 * 65536 < m := by omega
  have hsh : (-(-(m : Int) / 65536)).toNat = m / 65536 + (if m % 65536 = 0 then 0 else 1) := by
    split <;> omega
  rw [hf]
  simp only [hneg, ↓reduceIte, Bool.false_eq_true]
  by_cases hb : 127 * 65536 < m
  · simp only [hb, h128.mpr hb, ↓reduceIte, clampN]; omega
  · have : ¬ (128 ≤ -(-(m : Int) / 65536)) := fun h => hb (h128.mp h)
    simp only [hb, this, ↓reduceIte, hsh]

#assert_std_axioms median_lt_iff asert_pos asert_neg

end PanZk.Layerless.ChainMath
